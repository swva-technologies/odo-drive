-- SPDX-License-Identifier: MIT
import OdoDrive

/-!
# The promises that are kept

One theorem for each core and each driver whose list of promises in `OdoDrive.Promises.Spec` is proved. A list
appears here whole or not at all. The audit in `OdoDriveAudit.Audit` reads these theorems, refuses one that
rests on an assumption, and holds every core that is linked to one of them.
-/

namespace OdoDriveAudit

open OdoDrive

/-- The reader of lists of actions. -/
theorem actions_reader : Core.Actions.reader.Promise := Core.Actions.reader_keeps

/-- The SD card driver, as every driver. -/
theorem sd_driver : Sdhci.card.driver.Promise := Sdhci.driver_keeps

/-- And its own promises. -/
theorem sd_card : Sdhci.card.Promise := Sdhci.card_keeps

/-- The judge of an SDHCI controller, as a judge. -/
theorem sd_judge : Judge.Promise Sdhci.Config.Valid Sdhci.Config.memory Sdhci.Config.Agrees Sdhci.judge :=
  Sdhci.judge_keeps

/-- The code of that judge. -/
theorem sd_judging : Core.Sdhci.judging.Promise := Core.Sdhci.judging_keeps

/-- The code of the SD card driver. -/
theorem sd_stepper : Core.Sdhci.stepper.Promise := Core.Sdhci.stepper_keeps

/-- The code that says how large the card is. -/
theorem sd_counter : Core.Sdhci.counter.Promise := Core.Sdhci.counter_keeps

/-- The code that says what the slot has to give the card. -/
theorem sd_supplier : Core.Sdhci.supplier.Promise := Core.Sdhci.supplier_keeps

/-- The xHCI driver, as every driver. -/
theorem xhci_driver : Xhci.host.driver.Promise := Xhci.driver_keeps

/-- And its own promise. -/
theorem xhci_host : Xhci.host.Promise := Xhci.host_keeps

/-- The judge of an xHCI controller, as a judge. -/
theorem xhci_judge : Judge.Promise Xhci.Config.Valid Xhci.Config.memory Xhci.Config.Agrees Xhci.judge :=
  Xhci.judge_keeps

/-- The code of that judge. -/
theorem xhci_judging : Core.Xhci.judger.Promise := Core.Xhci.judger_keeps

/-- The code of the xHCI driver. -/
theorem xhci_stepper : Core.Xhci.stepper.Promise := Core.Xhci.stepper_keeps

/-- What a report of a keyboard or a mouse means. -/
theorem usb_report : Usb.Report.Promise Usb.keyboard Usb.mouse Usb.unplugged := Usb.report_keeps

/-- The reader of what a device says of itself. -/
theorem usb_configuration : Usb.Configuration.Promise Usb.functions Usb.readBoots := Usb.configuration_keeps

/-- The hubs, keyboards and mice of one controller. -/
theorem usb_devices : ∀ perPort limit, (Usb.Devices.machine perPort limit).Promise perPort limit := Usb.Devices.machine_keeps

/-- The code of all three. -/
theorem usb_stepper : Core.Usb.devices.Promise := Core.Usb.devices_keeps

/-- The driver of a USB disk, whatever the disk says. -/
theorem usb_store : Usb.Disk.store.Promise := Usb.Disk.store_keeps

/-- Its code. -/
theorem usb_disk_stepper : Core.Usb.Disk.disk.Promise := Core.Usb.Disk.disk_keeps

/-- The GEM driver, as every driver. -/
theorem gem_driver : Gem.port.driver.Promise := Gem.driver_keeps

/-- And its own promises. -/
theorem gem_port : Gem.port.Promise := Gem.port_keeps

/-- Which frames are accepted. -/
theorem ethernet_frame : Ethernet.Frame.Promise Ethernet.accept := Ethernet.accept_keeps

/-- The judge of a GEM, as a judge. -/
theorem gem_judge : Judge.Promise Gem.Config.Valid Gem.Config.memory Gem.Config.Agrees Gem.judge := Gem.judge_keeps

/-- The code of that judge. -/
theorem gem_judging : Core.Gem.judger.Promise := Core.Gem.judger_keeps

/-- The code of the GEM driver. -/
theorem gem_stepper : Core.Gem.stepper.Promise := Core.Gem.stepper_keeps

/-- The NVMe driver, as every driver. -/
theorem nvme_driver : Nvme.disk.driver.Promise := Nvme.driver_keeps

/-- And its own promises. -/
theorem nvme_disk : Nvme.disk.Promise := Nvme.disk_keeps

/-- The judge of an NVMe controller, as a judge. -/
theorem nvme_judge : Judge.Promise Nvme.Config.Valid Nvme.Config.memory Nvme.Config.Agrees Nvme.judge := Nvme.judge_keeps

/-- The code of that judge. -/
theorem nvme_judging : Core.Nvme.judger.Promise := Core.Nvme.judger_keeps

/-- The code of the NVMe driver. -/
theorem nvme_stepper : Core.Nvme.stepper.Promise := Core.Nvme.stepper_keeps

/-- The windows of a bridge: a device reaches its own memory and nothing else. -/
theorem bridge_windows : Bridge.Promise Bridge.plan := Bridge.plan_keeps

/-- The code that says what to write for them. -/
theorem bridge_planner : Core.Bridge.planner.Promise := Core.Bridge.planner_keeps

/-- The driver of an SMMU, as every driver. -/
theorem smmu_driver : Smmu.guard.driver.Promise := Smmu.driver_keeps

/-- And its own promises: each device behind it reaches its own memory and nothing else. -/
theorem smmu_guard : Smmu.guard.Promise := Smmu.guard_keeps

/-- The judge of an SMMU, as a judge. -/
theorem smmu_judge : Judge.Promise Smmu.Config.Valid Smmu.Config.memory Smmu.Config.Agrees Smmu.judge := Smmu.judge_keeps

/-- The code of that judge. -/
theorem smmu_judging : Core.Smmu.judger.Promise := Core.Smmu.judger_keeps

/-- The code of the driver of an SMMU. -/
theorem smmu_stepper : Core.Smmu.stepper.Promise := Core.Smmu.stepper_keeps

/-- The code that says whether a device behind it has its memory. -/
theorem smmu_viewer : Core.Smmu.viewer.Promise := Core.Smmu.viewer_keeps

/-- How an SMMU is shut. -/
theorem smmu_closing : Smmu.Closing.Promise Smmu.close := Smmu.close_keeps

/-- The code that says it. -/
theorem smmu_closer : Core.Smmu.Closing.closer.Promise := Core.Smmu.Closing.closer_keeps

/-- The driver of a serial port, as every driver of a device that reaches no memory. -/
theorem serial_driver : Pl011.line.driver.Promise := Pl011.driver_keeps

/-- And its own promises. -/
theorem serial_line : Pl011.line.Promise := Pl011.line_keeps

/-- The judge of a serial port. -/
theorem serial_judge : Pl011.Judge.Promise Pl011.judge := Pl011.judge_keeps

/-- The code of that judge. -/
theorem serial_judging : Core.Pl011.judger.Promise := Core.Pl011.judger_keeps

/-- The code of the driver of a serial port. -/
theorem serial_stepper : Core.Pl011.stepper.Promise := Core.Pl011.stepper_keeps

/-- The driver of a random number generator, as every driver of a device that reaches no memory. -/
theorem random_driver : Rng200.source.driver.Promise := Rng200.driver_keeps

/-- And its own promises. -/
theorem random_source : Rng200.source.Promise := Rng200.source_keeps

/-- The code of the driver of a random number generator. -/
theorem random_stepper : Core.Rng200.stepper.Promise := Core.Rng200.stepper_keeps

end OdoDriveAudit
