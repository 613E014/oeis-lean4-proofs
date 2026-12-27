import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert27 : Cert := stop
theorem rough27 : Cover 27 [1,3,9,27] → Big [1,3,9,27] 25487717 → Goal 27 11 :=
 accept _ _ _ cert27 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
