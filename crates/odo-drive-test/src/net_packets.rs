// SPDX-License-Identifier: MIT
//! As much of the Internet's protocols as the test on a network needs: asking for an address (RFC 2131), saying where
//! it is (RFC 826) and pings (RFC 792).

/// The longest frame, without its checksum.
pub(crate) const MOST: usize = 1514;
/// Where this program is on the wire. The second bit says that nobody assigned the address.
const HERE: [u8; 6] = [0x02, 0x6f, 0x64, 0x6f, 0x00, 0x05];
/// Where a header for IP begins, and what follows it.
const IP: usize = 14;
const AFTER: usize = IP + 20;

/// What this program knows of itself and of whoever answers it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Me {
    pub(crate) address: [u8; 4],
    /// Who handed the address out, on the wire and by IP.
    server: ([u8; 6], [u8; 4]),
    /// Whether the address is ours.
    pub(crate) joined: bool,
}

/// What a frame says.
pub(crate) enum Heard {
    /// Nothing for us.
    Nothing,
    /// An address is offered, or is ours.
    Offer(Me),
    /// Somebody asks where we are, and this is the answer.
    Asks([u8; 60]),
    /// The answer to the ping with this number, with the right content.
    Pong(u16),
}

/// The sum that IP and pings protect themselves with.
fn checksum(bytes: &[u8]) -> u16 {
    let mut sum = 0_u32;
    for pair in bytes.chunks(2) {
        sum += u32::from(pair[0]) << 8 | u32::from(pair.get(1).copied().unwrap_or(0));
    }
    while sum > 0xffff {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    !(sum as u16)
}

/// Writes the headers for Ethernet and IP. `length` is that of the whole frame.
fn headers(
    frame: &mut [u8; MOST],
    to: [u8; 6],
    ip: ([u8; 4], [u8; 4]),
    protocol: u8,
    length: usize,
) {
    frame[..6].copy_from_slice(&to);
    frame[6..12].copy_from_slice(&HERE);
    frame[12..14].copy_from_slice(&[0x08, 0x00]);
    let [high, low] = ((length - IP) as u16).to_be_bytes();
    let head = [0x45, 0, high, low, 0, 0, 0, 0, 64, protocol, 0, 0];
    frame[IP..IP + 12].copy_from_slice(&head);
    frame[IP + 12..IP + 16].copy_from_slice(&ip.0);
    frame[IP + 16..AFTER].copy_from_slice(&ip.1);
    let sum = checksum(&frame[IP..AFTER]).to_be_bytes();
    frame[IP + 10..IP + 12].copy_from_slice(&sum);
}

/// Where the message about addresses begins, and how long its fixed part is.
const MESSAGE: usize = AFTER + 8;
const OPTIONS: usize = MESSAGE + 240;

/// A message to whoever hands out addresses.
fn message(frame: &mut [u8; MOST], number: u32, options: &[&[u8]]) -> usize {
    /// Enough for the options, and what old servers want at least.
    const LENGTH: usize = MESSAGE + 300;
    frame.fill(0);
    headers(frame, [0xff; 6], ([0; 4], [0xff; 4]), 17, LENGTH);
    let [high, low] = ((LENGTH - AFTER) as u16).to_be_bytes();
    frame[AFTER..MESSAGE].copy_from_slice(&[0, 68, 0, 67, high, low, 0, 0]);
    frame[MESSAGE..MESSAGE + 3].copy_from_slice(&[1, 1, 6]);
    frame[MESSAGE + 4..MESSAGE + 8].copy_from_slice(&number.to_be_bytes());
    // The answer goes to everybody, because we have no address yet.
    frame[MESSAGE + 10] = 0x80;
    frame[MESSAGE + 28..MESSAGE + 34].copy_from_slice(&HERE);
    frame[OPTIONS - 4..OPTIONS].copy_from_slice(&[0x63, 0x82, 0x53, 0x63]);
    let mut at = OPTIONS;
    for option in options {
        frame[at..at + option.len()].copy_from_slice(option);
        at += option.len();
    }
    frame[at] = 0xff;
    LENGTH
}

/// Asks who hands out addresses, and says how long the frame is.
pub(crate) fn discover(frame: &mut [u8; MOST], number: u32) -> usize {
    message(frame, number, &[&[53, 1, 1]])
}

/// Asks for the address that was offered.
pub(crate) fn request(frame: &mut [u8; MOST], me: &Me, number: u32) -> usize {
    let ([a, b, c, d], (_, [e, f, g, h])) = (me.address, me.server);
    let options: [&[u8]; 3] = [&[53, 1, 3], &[50, 4, a, b, c, d], &[54, 4, e, f, g, h]];
    message(frame, number, &options)
}

/// How long the ping with this number is: every length comes up, the shortest and the longest first.
fn length(number: u16) -> usize {
    match number {
        0 => MOST,
        1 => 60,
        n => 60 + usize::from(n) * 397 % (MOST - 59),
    }
}

/// What its bytes are.
fn content(number: u16, i: usize) -> u8 {
    (((usize::from(number) + 1) * (i + 3)) >> 2) as u8
}

/// Writes a ping, and says how long it is.
pub(crate) fn ping(frame: &mut [u8; MOST], me: &Me, number: u16) -> usize {
    let length = length(number);
    headers(frame, me.server.0, (me.address, me.server.1), 1, length);
    let [high, low] = number.to_be_bytes();
    frame[AFTER..AFTER + 8].copy_from_slice(&[8, 0, 0, 0, 0x6f, 0x64, high, low]);
    for (i, byte) in frame[AFTER + 8..length].iter_mut().enumerate() {
        *byte = content(number, i);
    }
    let sum = checksum(&frame[AFTER..length]).to_be_bytes();
    frame[AFTER + 2..AFTER + 4].copy_from_slice(&sum);
    length
}

/// Reads a frame. What is not for us is nothing, and an answer to us that is wrong is an error.
pub(crate) fn read(frame: &[u8], me: &Me) -> Result<Heard, &'static str> {
    let to = frame.get(..6);
    if to != Some(&HERE) && to != Some(&[0xff; 6]) {
        return Ok(Heard::Nothing);
    }
    Ok(match frame.get(12..14) {
        Some([0x08, 0x06]) => asks(frame, me).unwrap_or(Heard::Nothing),
        Some([0x08, 0x00]) => match frame.get(IP + 9) {
            Some(17) => offer(frame, me).unwrap_or(Heard::Nothing),
            Some(1) if me.joined => return pong(frame, me),
            _ => Heard::Nothing,
        },
        _ => Heard::Nothing,
    })
}

/// Whether somebody asks for the address that is ours, and the answer.
fn asks(frame: &[u8], me: &Me) -> Option<Heard> {
    let from: &[u8] = frame.get(22..32)?;
    let wanted = me.joined && frame.get(20..22)? == [0, 1] && frame.get(38..42)? == me.address;
    wanted.then(|| {
        let mut answer = [0; 60];
        answer[..6].copy_from_slice(&from[..6]);
        answer[6..12].copy_from_slice(&HERE);
        answer[12..22].copy_from_slice(&[8, 6, 0, 1, 8, 0, 6, 4, 0, 2]);
        answer[22..28].copy_from_slice(&HERE);
        answer[28..32].copy_from_slice(&me.address);
        answer[32..42].copy_from_slice(from);
        Heard::Asks(answer)
    })
}

/// What somebody who hands out addresses says to us.
fn offer(frame: &[u8], me: &Me) -> Option<Heard> {
    let ours = frame.get(AFTER..AFTER + 4)? == [0, 67, 0, 68]
        && frame.get(MESSAGE + 4..MESSAGE + 8)? == [0, 0, 0, 1]
        && frame.get(MESSAGE + 28..MESSAGE + 34)? == HERE;
    let mut found = Me {
        address: frame.get(MESSAGE + 16..MESSAGE + 20)?.try_into().ok()?,
        ..*me
    };
    let mut kind = 0;
    let mut at = OPTIONS;
    while *frame.get(at)? != 0xff {
        if frame[at] == 0 {
            at += 1;
            continue;
        }
        let length = usize::from(*frame.get(at + 1)?);
        let value = frame.get(at + 2..at + 2 + length)?;
        match frame[at] {
            53 => kind = *value.first()?,
            54 => found.server = (frame.get(6..12)?.try_into().ok()?, value.try_into().ok()?),
            _ => {}
        }
        at += 2 + length;
    }
    let first = me.address == [0; 4] && kind == 2;
    found.joined = kind == 5 && found.address == me.address;
    (ours && !me.joined && (first || found.joined)).then_some(Heard::Offer(found))
}

/// An answer to one of our pings. All of its bytes have to be those that were sent.
fn pong(frame: &[u8], me: &Me) -> Result<Heard, &'static str> {
    let Some(&[0, _, _, _, 0x6f, 0x64, high, low]) = frame.get(AFTER..AFTER + 8) else {
        return Ok(Heard::Nothing);
    };
    let number = u16::from_be_bytes([high, low]);
    let from = frame[IP + 12..IP + 16] == me.server.1 && frame[IP + 16..AFTER] == me.address;
    let mut bytes = frame[AFTER + 8..].iter().enumerate();
    let same = bytes.all(|(i, &byte)| byte == content(number, i));
    if !from || frame.len() != length(number) || !same {
        return Err("a ping came back as something else");
    }
    Ok(Heard::Pong(number))
}
