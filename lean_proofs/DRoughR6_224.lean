import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert224 : Cert := stop
theorem rough224 : Cover 224 [1,2,4,8,16,32,7,14,28,56,112,224] → Big [1,2,4,8,16,32,7,14,28,56,112,224] 224583097 → Goal 224 11 :=
 accept _ _ _ cert224 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
