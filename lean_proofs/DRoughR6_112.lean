import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert112 : Cert := stop
theorem rough112 : Cover 112 [1,2,4,8,16,7,14,28,56,112] → Big [1,2,4,8,16,7,14,28,56,112] 112897951 → Goal 112 11 :=
 accept _ _ _ cert112 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
