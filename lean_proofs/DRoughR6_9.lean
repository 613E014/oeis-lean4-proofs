import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert9 : Cert := (node 100225401 (node 1088856930 stop stop) (skip (node 115957317 stop (skip (skip stop)))))
theorem rough9 : Cover 9 [1,3,9] → Big [1,3,9] 9225391 → Goal 9 11 :=
 accept _ _ _ cert9 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
