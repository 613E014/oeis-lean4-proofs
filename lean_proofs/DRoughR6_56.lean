import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert56 : Cert := (node 634253588 (node 6890582703 (node 74859852403 stop stop) (skip stop)) (skip (node 733809434 stop (skip (skip stop)))))
theorem rough56 : Cover 56 [1,2,4,8,7,14,28,56] → Big [1,2,4,8,7,14,28,56] 58380783 → Goal 56 11 :=
 accept _ _ _ cert56 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
