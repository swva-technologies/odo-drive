// SPDX-License-Identifier: MIT
//! Board parts: what differs from one board to the next, as data.

/// What the caller has to know of a board to serve its controller.
#[derive(Clone, Copy, Debug)]
pub struct Board<'a> {
    /// The controller's ports for devices of USB 2, from 1 on, each higher than the one before. A socket for
    /// USB 3 has two ports, one for each kind of device, and keyboards and mice are at that for USB 2.
    pub ports: &'a [u8],
    /// How many devices each of them can have at most, hubs included. The caller can allow fewer.
    pub devices: u8,
}

/// What the caller has to know of a controller's chip, because the controller does not say it, or says it wrongly.
/// The judge refuses memory that such a chip cannot be trusted with. Its device or vendor number tells the caller
/// which chip it is: this driver reads neither.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Chip {
    /// How many bits of an address it can really use: at most 64. The judge refuses addresses with more.
    pub reach: u64,
    /// It may keep the upper halves of old addresses over a reset, and put them before new lower halves. Then the
    /// judge refuses addresses of more than 32 bits, and the caller owes duty C12 of `docs/CALLER.md`: since the
    /// chip last had no power, nobody gave it an address of 4 GiB or above.
    pub keeps: bool,
}

impl Chip {
    /// One that does what it says of itself.
    pub const STANDARD: Self = Self {
        reach: 64,
        keeps: false,
    };
    /// One that says that it takes long addresses, and loses their upper halves. ASMedia's ASM1042A, ASM1142,
    /// ASM2142 and ASM3242 are such, and those in Renesas' R-Car.
    pub const SHORT: Self = Self {
        reach: 32,
        keeps: false,
    };
    /// VIA's VL805, as on the Raspberry Pi 4.
    pub const VL805: Self = Self {
        reach: 36,
        keeps: false,
    };
    /// Renesas' uPD720201 and uPD720202. Read duty C12 first.
    pub const UPD72020X: Self = Self {
        reach: 64,
        keeps: true,
    };
}

/// The DWC3 of Synopsys, which has an xHCI controller and a device side, and registers of its own beside those
/// of the standard.
pub mod dwc3 {
    use odo_drive_core::{BoardRegisters, Fault, Layout, Place, Width};

    /// Where the global registers begin, counted from the first register of the controller. Those of the xHCI
    /// standard end before.
    pub const START: usize = 0xc100;
    /// How many bytes they take.
    pub const LENGTH: usize = 0x600;

    /// The global registers that are used, by their distance from the first of the controller.
    #[derive(Clone, Copy, Debug)]
    pub struct Global;

    /// Core control.
    const CONTROL: u32 = 0xc110;
    /// User control 1.
    const USER_CONTROL1: u32 = 0xc11c;
    /// Of the first link for USB 2.
    const LINK2: u32 = 0xc200;
    /// Of the first link for USB 3.
    const LINK3: u32 = 0xc2c0;

    impl Layout for Global {
        fn place(&self, register: u32) -> Option<Place> {
            matches!(register, CONTROL | USER_CONTROL1 | LINK2 | LINK3).then_some(())?;
            let offset = usize::try_from(register).ok()?.checked_sub(START)?;
            let width = Width::Word;
            Some(Place { offset, width })
        }
    }

    /// What a board needs in these registers: which bits of which register, and their value.
    #[derive(Clone, Copy, Debug)]
    pub struct Bits {
        register: u32,
        mask: u32,
        value: u32,
    }

    /// Bits 12 and 13 say which side is used, and 1 is the host. Bits 4 and 5 are times for simulation.
    const HOST: Bits = Bits {
        register: CONTROL,
        mask: 0x3030,
        value: 0x1000,
    };

    /// Any board whose firmware or straps have done the rest. The emulated Versal is one.
    pub const PLAIN: &[Bits] = &[HOST];

    /// The Raspberry Pi 5: the two controllers in its RP1, by the properties that its device tree gives them.
    /// Between them they have the board's four sockets, so each has two ports for USB 2. That these
    /// come before the one for USB 3 is not confirmed: in the emulated board they are 2 and 3. The controller says it
    /// itself, in its Supported Protocol capabilities.
    pub mod rp1 {
        use super::{Bits, HOST, LINK2, LINK3, USER_CONTROL1};
        use crate::Board;

        /// The board part.
        pub const BOARD: Board<'static> = Board {
            ports: &[1, 2],
            devices: 16,
        };

        /// The same with the port for USB 3, which a caller needs who has a place for disks: a disk of USB 3 uses that port, and none for USB 2.
        /// All ports are named, so it does not matter which of them that is.
        pub const BOARD_WITH_DISKS: Board<'static> = Board {
            ports: &[1, 2, 3],
            devices: 10,
        };

        /// The global registers.
        pub const BITS: &[Bits] = &[
            // Neither link sleeps while the controller is set up.
            Bits {
                register: LINK2,
                mask: 1 << 6,
                value: 0,
            },
            // `snps,dis_rxdet_inp3_quirk`.
            Bits {
                register: LINK3,
                mask: 1 << 17 | 1 << 28,
                value: 1 << 28,
            },
            // `snps,parkmode-disable-fsls-quirk`, `snps,parkmode-disable-ss-quirk` and
            // `snps,enhanced-nak-fs-quirk`.
            Bits {
                register: USER_CONTROL1,
                mask: 1 << 15 | 1 << 17 | 1 << 19,
                value: 1 << 15 | 1 << 17 | 1 << 19,
            },
            HOST,
        ];
    }

    /// Makes the controller a host, as the board needs it. This comes once, before anything reads the registers
    /// of the xHCI standard. None of these registers tells the controller an address.
    pub fn prepare(registers: &BoardRegisters<Global>, bits: &[Bits]) -> Result<(), Fault> {
        bits.iter()
            .try_for_each(|b| registers.adjust(b.register, b.mask, b.value))
    }
}
