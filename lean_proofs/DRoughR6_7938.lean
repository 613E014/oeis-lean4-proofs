import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert7938 : Cert := (node 89304471038 (node 970211056014 stop stop) (skip (node 103322180032 stop stop)))
theorem rough7938 : Cover 7938 [1,2,3,6,9,18,27,54,81,162,7,14,21,42,63,126,189,378,567,1134,49,98,147,294,441,882,1323,2646,3969,7938] → Big [1,2,3,6,9,18,27,54,81,162,7,14,21,42,63,126,189,378,567,1134,49,98,147,294,441,882,1323,2646,3969,7938] 8220158385 → Goal 7938 11 :=
 accept _ _ _ cert7938 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
