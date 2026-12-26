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

end OdoDriveAudit
