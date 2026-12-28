// SPDX-License-Identifier: MIT
//! Shutting an SMMU before a driver has it.

use odo_drive_core::{Fault, Machine};

use crate::cores::{close, Closing};
use crate::registers::CLOSING;

/// Goes on with shutting an SMMU, whatever firmware left there, and says whether it is shut. Then every new request of a device behind it is
/// refused. As long as the answer is `false`, the caller calls again soon. An SMMU that is not shut after a second is
/// broken, or there is none.
///
/// No device behind it may be at work: one that is loses its memory in the middle, and what is on its way already goes on. So this brings no memory
/// back. See duty C17 of `docs/CALLER.md`.
pub fn shut(machine: &mut impl Machine) -> Result<bool, Fault> {
    // At most three registers are written, and then it has to be seen that they took.
    for _ in 0..=3 {
        let mut says = [0; CLOSING.len()];
        for (into, register) in says.iter_mut().zip(CLOSING) {
            *into = machine.read(register)?;
        }
        match close(says).ok_or(Fault::List)? {
            Closing::Done => return Ok(true),
            Closing::Wait => return Ok(false),
            Closing::Write { register, value } => machine.write(register, value)?,
        }
    }
    Ok(false)
}
