-- SPDX-License-Identifier: MIT
import OdoDrive

/-!
# The promises that are kept

One theorem for each core and each driver whose list of promises in `OdoDrive.Promises` is proved. A list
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

end OdoDriveAudit
