// SPDX-License-Identifier: MIT
//! Board parts: what differs from one board to the next, as data.
//!
//! A board part names registers of its own, which are of another type than the controller's. So it has no way
//! to give the controller an address. `docs/ADDING_A_BOARD.md` says how to add one.

/// What a board needs beside its controller.
#[derive(Clone, Copy, Debug)]
pub struct Board {
    /// The controller's clock in MHz, where the board knows better than the controller. Otherwise 0.
    pub clock: u64,
    /// Registers of the board, and what each gets after every reset of the controller, in this order. At
    /// most 8.
    pub writes: &'static [(u32, u32)],
    /// How many bits of an address the controller can really use, at most 64. Some say that they take long
    /// addresses and do not: these have 32, and `docs/SOURCES.md` lists them. The judge refuses addresses with more.
    pub reach: u64,
}

/// A board whose controller needs nothing more, and says its clock itself. With `BoardRegisters::none()`.
pub const PLAIN: Board = Board {
    clock: 0,
    writes: &[],
    reach: 64,
};

/// The Raspberry Pi 4: `brcm,bcm2711-emmc2`, the controller of its slot for a card. It needs nothing more, and says its clock
/// itself. The device tree gives it 32 bits of an address, which on most of these chips are not those that the
/// processor uses: see `dma-ranges` of its bus.
pub mod bcm2711 {
    /// The board part. Use it with `BoardRegisters::none()`.
    pub const BOARD: super::Board = super::Board {
        clock: 0,
        writes: &[],
        reach: 32,
    };
}

/// The Raspberry Pi 5: `brcm,bcm2712-sdhci`, as Raspberry Pi's Linux sets it up for a removable card. The device
/// tree calls the registers `cfg`.
pub mod bcm2712 {
    use odo_drive_core::{Layout, Place, Width};

    /// The registers that are used.
    #[derive(Clone, Copy, Debug)]
    pub struct Cfg;

    /// How many bytes the registers take.
    pub const LENGTH: usize = 0x200;

    /// Which of its pins the controller listens to for a card.
    const PIN_SELECT: u32 = 0x44;
    /// Which speeds the controller may use without a tuned clock.
    const SPEED_LIMIT: u32 = 0x1ac;

    impl Layout for Cfg {
        fn place(&self, register: u32) -> Option<Place> {
            let offset = match register {
                PIN_SELECT | SPEED_LIMIT => usize::try_from(register).ok()?,
                _ => return None,
            };
            let width = Width::Word;
            Some(Place { offset, width })
        }
    }

    /// The board part.
    pub const BOARD: super::Board = super::Board {
        // The controller says so too. It is stated because the slowest clock depends on it: writes to
        // registers may get lost if the card's clock is below 400 kHz.
        clock: 200,
        writes: &[
            // The pins for a card, not those for a chip that is soldered in.
            (PIN_SELECT, 2),
            // The limit is set here and not by the board's straps, and it is off.
            (SPEED_LIMIT, 0x8000_0000),
        ],
        reach: 64,
    };
}
