import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert196 : Cert := stop
theorem rough196 : Cover 196 [1,2,4,7,14,28,49,98,196] → Big [1,2,4,7,14,28,49,98,196] 186250369 → Goal 196 11 :=
 accept _ _ _ cert196 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
