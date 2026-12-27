<!-- SPDX-License-Identifier: MIT -->
# Security policy

Only the latest version and `main` are supported.

**Please do not open a public issue for a vulnerability.** Use GitHub's "Report a vulnerability" on this
repository. Include the commit, a description, and a way to reproduce it if you have one.

These count, among others:

- a promise in `lean/OdoDrive/Promises/Spec.lean` that does not mean what its comment says;
- a controller that can touch memory in a way that `lean/OdoDrive/Hardware/` leaves out;
- a way past the audit or another gate;
- any input to a driver that makes it panic, run for ever, or give its device an address outside of its
  memory.
