import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert3 : Cert := (node 34733219 (node 377344524 (node 4099501681 (node 44537320572 (node 483857082652 stop stop) (skip stop)) (skip (node 4742981463 stop stop))) (skip (node 436574545 stop (skip (skip stop))))) (skip (node 40185131 stop (skip (skip (skip (node 50979852 stop (skip (node 56332040 stop stop)))))))))
theorem rough3 : Cover 3 [1,3] → Big [1,3] 3197069 → Goal 3 11 :=
 accept _ _ _ cert3 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
