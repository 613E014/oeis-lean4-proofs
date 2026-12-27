import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert1 : Cert := stop
theorem rough1 : Cover 1 [1] → Big [1] 1008233 → Goal 1 11 :=
 accept _ _ _ cert1 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
