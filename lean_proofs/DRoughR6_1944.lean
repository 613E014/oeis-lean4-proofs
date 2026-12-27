import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert1944 : Cert := (node 21395103906 stop stop)
theorem rough1944 : Cover 1944 [1,2,4,8,3,6,12,24,9,18,36,72,27,54,108,216,81,162,324,648,243,486,972,1944] → Big [1,2,4,8,3,6,12,24,9,18,36,72,27,54,108,216,81,162,324,648,243,486,972,1944] 1969343088 → Goal 1944 11 :=
 accept _ _ _ cert1944 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
