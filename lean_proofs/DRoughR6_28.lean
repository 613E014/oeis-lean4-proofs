import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert28 : Cert := (node 320089685 (node 3477480441 (node 37779631095 (node 410440993094 stop stop) (skip stop)) (skip (node 4023324432 stop stop))) (skip (node 370332679 stop (skip (skip (skip stop))))))
theorem rough28 : Cover 28 [1,2,4,7,14,28] → Big [1,2,4,7,14,28] 29463115 → Goal 28 11 :=
 accept _ _ _ cert28 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
