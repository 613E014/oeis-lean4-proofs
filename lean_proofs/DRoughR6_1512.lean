import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert1512 : Cert := (node 17707797636 (node 192378957565 (node 2090020683226 (node 22706155140883 (node 246681521106306 (node 2679968161838008 stop stop) (skip stop)) (skip (node 26270235096112 stop stop))) (skip (node 2418081545001 stop (skip stop)))) (skip (node 222575791075 stop (skip (skip (skip stop)))))) (skip (node 20487308575 (node 257512481610 stop stop) (skip (skip (skip (node 25990706702 stop (skip stop))))))))
theorem rough1512 : Cover 1512 [1,2,4,8,3,6,12,24,9,18,36,72,27,54,108,216,7,14,28,56,21,42,84,168,63,126,252,504,189,378,756,1512] → Big [1,2,4,8,3,6,12,24,9,18,36,72,27,54,108,216,7,14,28,56,21,42,84,168,63,126,252,504,189,378,756,1512] 1629939683 → Goal 1512 11 :=
 accept _ _ _ cert1512 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
