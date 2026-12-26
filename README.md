<!-- SPDX-License-Identifier: MIT -->
# odo-drive

Proved device drivers for [Odo](https://github.com/swva-technologies/odo), a virtual machine monitor
for the seLe4n microkernel. Version `0.1.0`, MIT license.

**Status: rules, plan and theorem statements. There is no driver yet, and nothing is proved yet.**

| Driver | Controllers | First board |
|---|---|---|
| SD card | those that follow the SDHCI standard | Raspberry Pi 5, its own controller |
| USB hubs, keyboards and mice | those that follow the xHCI standard | Raspberry Pi 5, the two in RP1 |
| Ethernet | the Cadence GEM family | Raspberry Pi 5, the one in RP1 |

These devices read and write main memory by themselves, and some boards have nothing that confines them.
So every driver owes one theorem: every address and length it gives its device lies inside the memory it
was given for that device, whatever the device, the cable, the card or the network says.

## Where things are

| Path | Holds |
|---|---|
| [`lean/OdoDrive/Promises.lean`](lean/OdoDrive/Promises.lean) | **start here:** every promised theorem, in one file |
| [`lean/OdoDrive/Hardware/`](lean/OdoDrive/Hardware/) | what each kind of controller follows in memory, from its standard |
| [`lean/OdoDriveAudit/`](lean/OdoDriveAudit/) | the audit, and checks of the definitions |
| [`planning/PLAN.md`](planning/PLAN.md) | the order of work, and the machines for tests |
| [`docs/THREAT_MODEL.md`](docs/THREAT_MODEL.md) | attackers, assumptions, and where the proofs stop |
| [`docs/CALLER.md`](docs/CALLER.md) | the caller's duties, and what is assumed of a Raspberry Pi 5 |
| [`docs/DECISIONS.md`](docs/DECISIONS.md) | decisions and their reasons |
| [`CLAUDE.md`](CLAUDE.md) | the rules, for people and agents |

## Checks

```bash
cargo xtask setup   # install the pinned Lean toolchain
cargo xtask ci      # everything CI runs
```
