// SPDX-License-Identifier: MIT
//! A user with hubs, keyboards, mice and worse, for `usb_hostile`. It knows nothing of controllers: it has devices
//! that are asked something and answer, or do not.

use crate::dice::Dice;
use crate::usb_stick::Stick;

/// How many devices there can be at once.
pub(crate) const DEVICES: usize = 12;
/// How many ports a hub has.
const HUB_PORTS: usize = 4;
/// The keys of the keyboard that is there from the start, and of no other.
pub(crate) const FIRST_KEYS: core::ops::Range<u8> = 10..16;

/// What a device is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Kind {
    Hub,
    Keyboard,
    Mouse,
    /// A keyboard and a mouse in one.
    Both,
    Disk,
    /// A disk that breaks the rules of disks, and keeps those of devices.
    WildDisk,
    /// Something that the driver has to leave alone.
    Other,
    /// It answers with nonsense. It can say that it is a hub, with ports that change all the time.
    Wild,
    /// It never answers.
    Silent,
    /// It refuses every question.
    Refuses,
}

impl Kind {
    /// Whether it does what the standard says.
    pub(crate) fn good(self) -> bool {
        !matches!(
            self,
            Self::Wild | Self::WildDisk | Self::Silent | Self::Refuses
        )
    }

    fn typed(self) -> bool {
        matches!(self, Self::Keyboard | Self::Both)
    }

    fn clicked(self) -> bool {
        matches!(self, Self::Mouse | Self::Both)
    }
}

/// A device.
#[derive(Clone, Copy)]
pub(crate) struct Node {
    pub(crate) kind: Kind,
    /// Its number among all that ever were.
    pub(crate) serial: u64,
    /// The controller's port that it hangs from, from 0 on.
    pub(crate) root: usize,
    /// The way from there: four bits for the port of each hub.
    route: u32,
    /// The hub that it is plugged into, and the port of that.
    parent: Option<(usize, usize)>,
    /// What the keyboard holds, as its report, and what it last said.
    pub(crate) keys: [u8; 8],
    said_keys: [u8; 8],
    /// The mouse's buttons, what it last said, and whether it was moved.
    pub(crate) buttons: u8,
    said_buttons: u8,
    moved: bool,
    configured: bool,
    /// What a disk is and does.
    pub(crate) stick: Option<Stick>,
    /// For a hub, how its ports are, as it says it.
    ports: [u32; HUB_PORTS + 1],
}

/// All of them.
pub(crate) struct World {
    pub(crate) nodes: [Option<Node>; DEVICES],
    serial: u64,
    /// How many devices may hang from one port of the controller.
    each: usize,
    /// How many disks there may be at once.
    disks: usize,
}

/// A keyboard's or a mouse's part of a configuration.
const fn boot(number: u8, protocol: u8, packet: u8) -> [u8; 25] {
    [
        9,
        4,
        number,
        0,
        1,
        3,
        1,
        protocol,
        0,
        9,
        33,
        17,
        1,
        0,
        1,
        34,
        63,
        0,
        7,
        5,
        129 + number,
        3,
        packet,
        0,
        10,
    ]
}

/// Writes these bytes one after the other, and says how many.
fn put(into: &mut [u8], parts: &[&[u8]]) -> usize {
    let bytes = parts.iter().copied().flatten();
    into.iter_mut()
        .zip(bytes)
        .map(|(into, &byte)| *into = byte)
        .count()
}

impl World {
    /// It begins with a keyboard at the first port, which nobody takes out.
    pub(crate) fn new(each: usize, disks: usize) -> Self {
        let mut world = Self {
            nodes: [None; DEVICES],
            serial: 0,
            each,
            disks,
        };
        world.add(0, Kind::Keyboard, 0, 0, None);
        world
    }

    fn add(
        &mut self,
        place: usize,
        kind: Kind,
        root: usize,
        route: u32,
        parent: Option<(usize, usize)>,
    ) {
        self.serial += 1;
        self.nodes[place] = Some(Node {
            kind,
            serial: self.serial,
            root,
            route,
            parent,
            keys: [0; 8],
            said_keys: [0; 8],
            buttons: 0,
            said_buttons: 0,
            moved: false,
            configured: false,
            stick: match kind {
                Kind::Disk => Some(Stick::new(self.serial, false)),
                Kind::WildDisk => Some(Stick::new(self.serial, true)),
                _ => None,
            },
            ports: [0; HUB_PORTS + 1],
        });
    }

    /// A disk that keeps the rules is plugged into this port of the controller.
    pub(crate) fn add_disk(&mut self, root: usize) {
        self.add(1, Kind::Disk, root, 0, None);
    }

    fn all(&self) -> impl Iterator<Item = &Node> {
        self.nodes.iter().flatten()
    }

    /// Whether there is a device at this port of the controller.
    pub(crate) fn there(&self, root: usize) -> bool {
        self.all().any(|n| n.root == root)
    }

    /// Whether all devices at this port of the controller do what the standard says.
    pub(crate) fn good(&self, root: usize) -> bool {
        self.all().filter(|n| n.root == root).all(|n| n.kind.good())
    }

    /// The device at the end of a way.
    pub(crate) fn find(&self, root: usize, route: u32) -> Option<usize> {
        self.nodes
            .iter()
            .position(|n| n.is_some_and(|n| n.root == root && n.route == route))
    }

    /// The user does something. The answer is the port of the controller at which a device appeared or went.
    pub(crate) fn act(&mut self, dice: &mut Dice, roots: usize) -> Option<usize> {
        let place = dice.below(DEVICES as u64) as usize;
        match (dice.below(8), self.nodes[place]) {
            (0..3, None) => self.plug(place, dice, roots),
            (0, Some(node)) if place != 0 => {
                self.pull(place);
                node.parent.is_none().then_some(node.root)
            }
            (3..8, Some(_)) => {
                self.touch(place, dice);
                None
            }
            _ => None,
        }
    }

    /// Everything but the first keyboard goes. The answer has a bit for each port of the controller that is empty now.
    pub(crate) fn clear(&mut self) -> u32 {
        let mut roots = 0;
        for place in 1..DEVICES {
            if let Some(node) = self.nodes[place].filter(|n| n.parent.is_none()) {
                roots |= 1 << node.root;
                self.pull(place);
            }
        }
        roots
    }

    /// Something is plugged in, if there is a free port where the dice say.
    fn plug(&mut self, place: usize, dice: &mut Dice, roots: usize) -> Option<usize> {
        let kind = [
            Kind::Hub,
            Kind::Hub,
            Kind::Hub,
            Kind::Keyboard,
            Kind::Mouse,
            Kind::Both,
            Kind::Other,
            Kind::Wild,
            Kind::Silent,
            Kind::Refuses,
            Kind::Disk,
            Kind::Disk,
            Kind::WildDisk,
        ][dice.below(13) as usize];
        let disk = |kind| matches!(kind, Kind::Disk | Kind::WildDisk);
        if disk(kind) && self.all().filter(|n| disk(n.kind)).count() >= self.disks {
            return None;
        }
        let root = dice.below(roots as u64) as usize;
        if !self.there(root) {
            self.add(place, kind, root, 0, None);
            return Some(root);
        }
        let parent = dice.below(DEVICES as u64) as usize;
        let port = 1 + dice.below(HUB_PORTS as u64) as usize;
        let hub = self.nodes[parent].as_mut()?;
        let (root, route) = (hub.root, hub.route);
        let depth = (0..5).find(|d| route >> (4 * d) == 0)?;
        if hub.kind != Kind::Hub || hub.ports[port] & 1 != 0 {
            return None;
        }
        if self.all().filter(|n| n.root == root).count() >= self.each {
            return None;
        }
        let hub = self.nodes[parent].as_mut()?;
        hub.ports[port] |= 0x1_0001;
        let route = route | (port as u32) << (4 * depth);
        self.add(place, kind, root, route, Some((parent, port)));
        None
    }

    /// A device goes, with everything that is plugged into it.
    fn pull(&mut self, place: usize) {
        let Some(node) = self.nodes[place].take() else {
            return;
        };
        if let Some((parent, port)) = node.parent {
            if let Some(hub) = &mut self.nodes[parent] {
                // Only the power and the changes stay.
                hub.ports[port] = hub.ports[port] & 0x1f_0100 | 0x1_0000;
            }
        }
        for child in 0..DEVICES {
            let below = |n: Node| n.parent.is_some_and(|(parent, _)| parent == place);
            if self.nodes[child].is_some_and(below) {
                self.pull(child);
            }
        }
    }

    /// Keys and buttons go down or up, and the mouse is moved.
    fn touch(&mut self, place: usize, dice: &mut Dice) {
        let Some(node) = &mut self.nodes[place] else {
            return;
        };
        if node.kind.typed() {
            node.keys[0] = dice.one_of([0, 0, 2, 0x41]) as u8;
            // Other keys at each keyboard, and each at one place at most.
            let first = if place == 0 {
                FIRST_KEYS.start
            } else {
                FIRST_KEYS.end + 6 * (node.serial % 30) as u8
            };
            for (i, key) in node.keys[2..].iter_mut().enumerate() {
                *key = if dice.rarely(3) { first + i as u8 } else { 0 };
            }
        }
        if let Some(stick) = node.stick.as_mut().filter(|_| dice.rarely(8)) {
            stick.change();
        }
        if node.kind.clicked() {
            node.buttons = dice.below(8) as u8;
            node.moved = dice.rarely(2);
        }
    }

    /// The port of a device is reset.
    pub(crate) fn reset(&mut self, place: usize) {
        if let Some(node) = &mut self.nodes[place] {
            node.configured = false;
            if let Some(stick) = &mut node.stick {
                stick.reset();
            }
            // A hub finds what is plugged into it once more.
            node.ports = node.ports.map(|p| if p & 1 == 0 { 0 } else { 0x1_0001 });
        }
    }

    /// A question at the control endpoint: the bytes of the answer, or an error if it refuses. `None` if there is
    /// no answer.
    pub(crate) fn control(
        &mut self,
        place: usize,
        setup: u64,
        into: &mut [u8; 512],
        dice: &mut Dice,
    ) -> Option<Result<usize, ()>> {
        let node = self.nodes[place].as_mut()?;
        let request = setup as u16;
        let value = (setup >> 16) as u16;
        let index = usize::from((setup >> 32) as u16 & 0xff);
        let count = match (node.kind, request) {
            (Kind::Silent, _) => return None,
            (Kind::Refuses, _) => return Some(Err(())),
            (kind, 0x680) if value == 0x100 => {
                let class =
                    if kind == Kind::Hub || kind == Kind::Wild && node.serial.is_multiple_of(2) {
                        9
                    } else {
                        0
                    };
                put(into, &[&[18, 1, 0, 2, class, 0, 0, 64]])
            }
            (kind, 0x680) if value == 0x200 => {
                let head = |length, count| [9, 2, length, 0, count, 1, 0, 160, 50];
                let hub = [9, 4, 0, 0, 1, 9, 0, 0, 0, 7, 5, 129, 3, 1, 0, 12];
                match kind {
                    Kind::Hub => put(into, &[&head(25, 1), &hub]),
                    Kind::Wild if node.serial.is_multiple_of(2) => put(into, &[&head(25, 1), &hub]),
                    Kind::Keyboard => put(into, &[&head(34, 1), &boot(0, 1, 8)]),
                    Kind::Mouse => put(into, &[&head(34, 1), &boot(0, 2, 4)]),
                    Kind::Disk | Kind::WildDisk => {
                        let ends = [7, 5, 129, 2, 0, 2, 0, 7, 5, 2, 2, 0, 2, 0];
                        put(into, &[&head(32, 1), &[9, 4, 0, 0, 2, 8, 6, 80, 0], &ends])
                    }
                    Kind::Other => put(into, &[&head(18, 1), &[9, 4, 0, 0, 0, 8, 6, 80, 0]]),
                    _ => put(into, &[&head(59, 2), &boot(0, 1, 8), &boot(1, 2, 8)]),
                }
            }
            (_, 0x900) => {
                node.configured = true;
                (node.said_keys, node.said_buttons) = ([0; 8], 0);
                0
            }
            // The boot protocol.
            (_, 0xb21) => 0,
            (Kind::Hub | Kind::Wild, 0x6a0) => {
                put(into, &[&[9, 41, HUB_PORTS as u8, 0, 0, 50, 0, 0]])
            }
            (Kind::Hub, 0x323 | 0x123 | 0xa3) => return Some(self.port(place, setup, index, into)),
            // Its ports are always something else.
            (Kind::Wild, 0xa3) => put(into, &[&(dice.next() as u32).to_le_bytes()]),
            (Kind::Wild, _) => 0,
            _ => return Some(Err(())),
        };
        // It says less, or something else.
        if self.nodes[place].is_some_and(|n| n.kind == Kind::Wild) {
            if dice.rarely(8) {
                return Some(Err(()));
            }
            for byte in into.iter_mut().take(count) {
                if dice.rarely(40) {
                    *byte = dice.next() as u8;
                }
            }
            if dice.rarely(10) {
                return Some(Ok(dice.below(count as u64 + 1) as usize));
            }
        }
        Some(Ok(count))
    }

    /// A question about a port of a hub.
    fn port(
        &mut self,
        place: usize,
        setup: u64,
        port: usize,
        into: &mut [u8; 512],
    ) -> Result<usize, ()> {
        let child = self
            .nodes
            .iter()
            .position(|n| n.is_some_and(|n| n.parent == Some((place, port))));
        let hub = self.nodes[place].as_mut().ok_or(())?;
        let configured = hub.configured;
        let status = hub.ports.get_mut(port).filter(|_| port != 0 && configured);
        let status = status.ok_or(())?;
        match (setup as u16, (setup >> 16) as u16) {
            (0xa3, _) => return Ok(put(into, &[&status.to_le_bytes()])),
            // Power, and a reset.
            (0x323, 8) => *status |= 0x100,
            (0x323, 4) if *status & 0x101 == 0x101 => {
                *status |= 0x10_0402;
                if let Some(child) = child {
                    self.reset(child);
                }
            }
            (0x323, 4) => {}
            // A change was seen.
            (0x123, change @ 16..21) => *status &= !(1 << change),
            _ => return Err(()),
        }
        Ok(0)
    }

    /// A disk that takes data and sends it, if there is one.
    pub(crate) fn stick(&mut self, place: usize) -> Option<&mut Stick> {
        let node = self.nodes[place].as_mut().filter(|n| n.configured)?;
        node.stick.as_mut()
    }

    /// What a device has to say by itself, at its first or second endpoint.
    pub(crate) fn news(
        &mut self,
        place: usize,
        lane: usize,
        into: &mut [u8; 512],
        dice: &mut Dice,
    ) -> Option<Result<usize, ()>> {
        let node = self.nodes[place].as_mut()?;
        if !node.configured {
            return None;
        }
        match (node.kind, lane) {
            (Kind::Hub, 1) => {
                let changed = |port: &usize| node.ports[*port] >> 16 != 0;
                let bits = (1..=HUB_PORTS)
                    .filter(changed)
                    .fold(0_u8, |bits, port| bits | 1 << port);
                (bits != 0).then(|| Ok(put(into, &[&[bits]])))
            }
            (Kind::Keyboard | Kind::Both, 1) => (node.keys != node.said_keys).then(|| {
                node.said_keys = node.keys;
                Ok(put(into, &[&node.keys]))
            }),
            (Kind::Mouse, 1) | (Kind::Both, 2) => (node.buttons != node.said_buttons || node.moved)
                .then(|| {
                    let moved = if node.moved { [3, 0xfe] } else { [0, 0] };
                    (node.said_buttons, node.moved) = (node.buttons, false);
                    Ok(put(into, &[&[node.buttons], &moved, &[0]]))
                }),
            (Kind::Wild, _) if dice.rarely(20) => {
                if dice.rarely(10) {
                    return Some(Err(()));
                }
                // Any keys but those of the first keyboard.
                for byte in into.iter_mut().take(8) {
                    let any = dice.next() as u8;
                    *byte = if FIRST_KEYS.contains(&any) { 0 } else { any };
                }
                Some(Ok(dice.one_of([0, 1, 2, 3, 7, 8, 8, 8]) as usize))
            }
            _ => None,
        }
    }
}
