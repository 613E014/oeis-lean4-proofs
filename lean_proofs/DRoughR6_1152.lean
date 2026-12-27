import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert1152 : Cert := (node 13231174884 (node 143744562924 (node 1561652653778 (node 16965921781273 stop stop) (skip stop)) (skip (node 166307480874 stop (skip stop)))) (skip (node 15308011094 stop (skip (skip stop)))))
theorem rough1152 : Cover 1152 [1,2,4,8,16,32,64,128,3,6,12,24,48,96,192,384,9,18,36,72,144,288,576,1152] → Big [1,2,4,8,16,32,64,128,3,6,12,24,48,96,192,384,9,18,36,72,144,288,576,1152] 1217882508 → Goal 1152 11 :=
 accept _ _ _ cert1152 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
