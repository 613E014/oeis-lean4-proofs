import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert1458 : Cert := (node 16233522117 stop (skip stop))
theorem rough1458 : Cover 1458 [1,2,3,6,9,18,27,54,81,162,243,486,729,1458] → Big [1,2,3,6,9,18,27,54,81,162,243,486,729,1458] 1494237874 → Goal 1458 11 :=
 accept _ _ _ cert1458 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
