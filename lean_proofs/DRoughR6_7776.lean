import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert7776 : Cert := stop
theorem rough7776 : Cover 7776 [1,2,4,8,16,32,3,6,12,24,48,96,9,18,36,72,144,288,27,54,108,216,432,864,81,162,324,648,1296,2592,243,486,972,1944,3888,7776] → Big [1,2,4,8,16,32,3,6,12,24,48,96,9,18,36,72,144,288,27,54,108,216,432,864,81,162,324,648,1296,2592,243,486,972,1944,3888,7776] 7869679722 → Goal 7776 11 :=
 accept _ _ _ cert7776 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
