// SPDX-License-Identifier: MIT
//! What a caller can know of a controller that the controller does not say.

/// What is known of one kind of controller.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Board {
    /// How many bits of an address the controller can really use, at most 64. The standard says 64. The judge refuses
    /// addresses with more.
    pub reach: u64,
}

/// A controller that does what the standard says.
pub const PLAIN: Board = Board { reach: 64 };

/// The controllers of Amazon's machines, with PCI vendor 0x1d0f and device 0x0061, 0x0065, 0x8061, 0xcd00, 0xcd01 or 0xcd02:
/// Linux gives them 48 bits.
pub const NITRO: Board = Board { reach: 48 };
