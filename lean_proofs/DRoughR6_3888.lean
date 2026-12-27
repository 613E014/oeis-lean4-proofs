import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert3888 : Cert := stop
theorem rough3888 : Cover 3888 [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144,27,54,108,216,432,81,162,324,648,1296,243,486,972,1944,3888] → Big [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144,27,54,108,216,432,81,162,324,648,1296,243,486,972,1944,3888] 3928141242 → Goal 3888 11 :=
 accept _ _ _ cert3888 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
