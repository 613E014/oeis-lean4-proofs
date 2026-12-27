import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert7 : Cert := stop
theorem rough7 : Cover 7 [1,7] → Big [1,7] 6857803 → Goal 7 11 :=
 accept _ _ _ cert7 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
