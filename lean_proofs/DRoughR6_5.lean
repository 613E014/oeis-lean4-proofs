import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert5 : Cert := stop
theorem rough5 : Cover 5 [1,5] → Big [1,5] 3249117 → Goal 5 11 :=
 accept _ _ _ cert5 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
