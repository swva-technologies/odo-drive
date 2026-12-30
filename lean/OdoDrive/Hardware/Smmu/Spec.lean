-- SPDX-License-Identifier: MIT
import OdoDrive.Hardware.Bus.Spec
import DmaIsolation.Arm.SmmuV3.Spec

/-!
# What an Arm SMMU, version 3, follows

The model is `DmaIsolation.Arm.SmmuV3.Spec` in the package `dma-isolation` (decision D105), shared with seLe4n, and `docs/SOURCES.md` there
gives the section of Arm's standard for each of its facts. This file only names it, and every declaration of the package about it, in `OdoDrive.Smmu`, so that the driver's
proofs read as before. It defines nothing.
-/

namespace OdoDrive.Smmu

export DmaIsolation.Arm.SmmuV3 (
  Act Act.Addresses Act.Entries Act.addressAt Act.addressAt.inj Act.addressAt.injEq Act.addressAt.noConfusion Act.addressesAll
  Act.addressesOf Act.addressesOf.inj Act.addressesOf.injEq Act.addressesOf.noConfusion Act.entries Act.entries.inj
  Act.entries.injEq Act.entries.noConfusion Act.noConfusion Act.other Act.sync Adds Asked Begin Begin.orders Begin.strange
  Begin.streams Begin.twoLevel BypassSettled Chip Chip.ats Chip.mk Chip.mk.inj Chip.mk.injEq Chip.mk.noConfusion Chip.noConfusion
  Chip.orderBits Chip.preset Chip.reach Chip.streamBits Clean Confirms Counts Cut Flushes Forgets ForgetsAddresses ForgetsEntry
  ForgetsTable Gave Guarded Harmless Hasty Held HeldDescriptor HeldEntry Idle Known Lost Named Odd Off Order Ordered Place
  Place.entry Place.entry.inj Place.entry.injEq Place.entry.noConfusion Place.noConfusion Place.orders Place.orders.inj
  Place.orders.injEq Place.orders.noConfusion Place.page Place.page.inj Place.page.injEq Place.page.noConfusion Place.streams
  Place.streams.inj Place.streams.injEq Place.streams.noConfusion Place.table Place.table.inj Place.table.injEq
  Place.table.noConfusion Plain Queue Reaches Register Settled Step Step.entry Step.odd Step.page Step.root Step.table Step.wild
  Strange StrangeNow Streams Synced Tame Unruly Writes Wrong abilities addresses attributes bypass control controlDone decode
  descriptorAddress flush flushOrder hardware interrupts interruptsDone options ordersDone ordersEnd ordersHigh ordersLow paths
  rootBase rootCount sizes span streamsHigh streamsLow streamsSize tableReach walks)

end OdoDrive.Smmu
