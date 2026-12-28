// SPDX-License-Identifier: MIT
//! Finds one thing in a board's device tree: where the devices of a bus see the memory. The format is that of the
//! Devicetree Specification, version 0.4, chapter 5.

use crate::vectors::{ensure, Failure};

/// How far the addresses of the devices on this bus are above the processor's, by the first of its `dma-ranges`. The bus
/// is directly below the root, and has two cells for an address and one for a length, as `emmc2bus` of a BCM2711 has.
/// `None` if this is no tree, or has no such bus.
pub(crate) fn above(tree: &[u8], bus: &[u8]) -> Option<u64> {
    let word = |at: usize| {
        let bytes = tree.get(at..at.checked_add(4)?)?;
        Some(u32::from_be_bytes(bytes.try_into().ok()?))
    };
    let place = |at| usize::try_from(word(at)?).ok();
    let text = |at: usize| tree.get(at..)?.split(|&byte| byte == 0).next();
    if word(0)? != 0xd00d_feed {
        return None;
    }
    let (mut at, names) = (place(8)?, place(12)?);
    let (mut depth, mut inside) = (0_u32, false);
    loop {
        let (kind, own) = (word(at)?, at.checked_add(4)?);
        // Each goes at least one word further, so this comes to an end.
        at = match kind {
            // A node begins.
            1 => {
                let name = text(own)?;
                depth = depth.checked_add(1)?;
                inside = depth == 2 && name == bus;
                own.checked_add(name.len() + 1)?
            }
            // It ends.
            2 => {
                depth = depth.checked_sub(1)?;
                inside = false;
                own
            }
            // A property.
            3 => {
                let (length, data) = (place(own)?, own.checked_add(8)?);
                let name = text(names.checked_add(place(own + 4)?)?)?;
                if inside && name == b"dma-ranges" && length >= 20 {
                    let long = |at| Some(u64::from(word(at)?) << 32 | u64::from(word(at + 4)?));
                    return long(data)?.checked_sub(long(data + 8)?);
                }
                data.checked_add(length)?
            }
            // Nothing.
            4 => own,
            _ => return None,
        }
        .checked_next_multiple_of(4)?;
    }
}

/// Reads a small tree, whole and cut off anywhere.
pub(crate) fn check() -> Result<(), Failure> {
    /// The root, a bus with another range, and the bus that is looked for.
    const WORDS: [u32; 46] = [
        0xd00d_feed,
        184,
        40,
        168,
        0,
        0,
        0,
        0,
        0,
        0,
        1,
        0,
        1,
        u32::from_be_bytes(*b"soc\0"),
        3,
        20,
        0,
        0,
        0x7e00_0000,
        0,
        0,
        0x10,
        4,
        2,
        1,
        u32::from_be_bytes(*b"emmc"),
        u32::from_be_bytes(*b"2bus"),
        0,
        3,
        1,
        11,
        0,
        3,
        20,
        0,
        0,
        0xc000_0000,
        0,
        0,
        0x4000_0000,
        2,
        9,
        u32::from_be_bytes(*b"dma-"),
        u32::from_be_bytes(*b"rang"),
        u32::from_be_bytes(*b"es\0x"),
        0,
    ];
    let mut tree = [0; 4 * WORDS.len()];
    for (into, word) in tree.chunks_exact_mut(4).zip(WORDS) {
        into.copy_from_slice(&word.to_be_bytes());
    }
    let found = above(&tree, b"emmc2bus");
    ensure(found == Some(0xc000_0000), "a bus was not found", 0)?;
    let other = above(&tree, b"soc");
    ensure(other == Some(0x7e00_0000), "another bus was not found", 0)?;
    ensure(above(&tree, b"emmc").is_none(), "half a name was found", 0)?;
    for end in 0..178 {
        let cut = tree.get(..end).unwrap_or_default();
        ensure(
            above(cut, b"emmc2bus").is_none(),
            "half a tree was read",
            end,
        )?;
    }
    Ok(())
}
