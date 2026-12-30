-- SPDX-License-Identifier: MIT
import DmaIsolation.Bus.Spec

/-!
# What passes between a driver and its device

The words for this, traces of what a driver did and what a device follows, are `DmaIsolation.Bus.Spec` in the package `dma-isolation`
(decision D105), which the model of the Arm SMMU is written in too. This file only names them, and every declaration of the package about them, in `OdoDrive`, so that the models of
the other controllers and the drivers' proofs read as before. It defines nothing.
-/

namespace OdoDrive

export DmaIsolation (
  Event Event.board Event.board.inj Event.board.injEq Event.board.noConfusion Event.load Event.load.inj Event.load.injEq
  Event.load.noConfusion Event.noConfusion Event.read Event.read.inj Event.read.injEq Event.read.noConfusion Event.store
  Event.store.inj Event.store.injEq Event.store.noConfusion Event.write Event.write.inj Event.write.injEq Event.write.noConfusion
  Grant Grant.Covers Grant.buffers Grant.mk Grant.mk.inj Grant.mk.injEq Grant.mk.noConfusion Grant.noConfusion Grant.rings
  Hardware Hardware.At Hardware.At.begins Hardware.At.moves Hardware.At.stays Hardware.Begins Hardware.Confined Hardware.Done
  Hardware.Follows Hardware.Follows.begins Hardware.Follows.moves Hardware.Follows.stays Hardware.Known Hardware.Leaves
  Hardware.MayTouch Hardware.Moves Hardware.Owner Hardware.Place Hardware.Touches Hardware.Uses Hardware.Writes Hardware.mk
  Hardware.mk.inj Hardware.mk.injEq Hardware.mk.noConfusion Hardware.noConfusion Span Span.Apart Span.Holds Span.Past Span.Within
  Span.length Span.mk Span.mk.inj Span.mk.injEq Span.mk.noConfusion Span.noConfusion Span.start Trace Trace.Register Trace.Said
  Trace.Word Trace.Wrote bit bits wide)

end OdoDrive
