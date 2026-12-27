// SPDX-License-Identifier: MIT
//! Board parts: what differs from one board to the next, as data.
//!
//! None of it is an address of memory. `docs/ADDING_A_BOARD.md` says how to add one.

/// How many fixes a board can ask for.
pub const MOST_FIXES: usize = 4;

/// One thing that a board wants of its link chip before the first link: `ask` is written to a register, then it is read,
/// some bits are kept, others are set, and that is written back.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fix {
    /// The register, 0 to 31.
    pub register: u8,
    /// What is written first. It selects what the register shows.
    pub ask: u16,
    /// The bits that are kept.
    pub keep: u16,
    /// The bits that are set.
    pub set: u16,
}

/// What a board needs beside its controller.
#[derive(Clone, Copy, Debug)]
pub struct Board {
    /// The address of the link chip on its two wires, 0 to 31.
    pub chip: u8,
    /// The clock from which the controller makes the one for those wires, in MHz. The driver divides it to 2.5 MHz or less.
    pub clock: u64,
    /// What goes into the register for the pins to the link chip, if the controller has one. Bit 0 stands for RGMII.
    pub pins: u32,
    /// What the link chip needs once, before the first link. At most [`MOST_FIXES`].
    pub fixes: &'static [Fix],
}

/// The Raspberry Pi 5: `raspberrypi,rp1-gem` with a BCM54213PE as its link chip, connected by `rgmii-id`.
///
/// The caller has released the link chip from reset, which is a pin of RP1, and the clocks run. The clock for sending
/// follows the speed by itself.
pub mod rp1 {
    use super::{Board, Fix};

    /// The board part.
    pub const BOARD: Board = Board {
        chip: 1,
        // `RP1_CLK_SYS`.
        clock: 200,
        pins: 1,
        fixes: &[
            // The chip delays the clock of what it receives.
            Fix {
                register: 0x18,
                ask: 0x7007,
                keep: 0xffff,
                set: 0x8107,
            },
            // And that of what it sends.
            Fix {
                register: 0x1c,
                ask: 0x0c00,
                keep: 0x03ff,
                set: 0x8e00,
            },
        ],
    };
}
