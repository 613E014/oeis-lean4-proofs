import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert64 : Cert := (node 731306991 (node 7944978788 (node 86314897455 (node 937732084813 stop stop) (skip stop)) (skip (node 9192065292 stop stop))) (skip (node 846096861 stop (skip (skip stop)))))
theorem rough64 : Cover 64 [1,2,4,8,16,32,64] → Big [1,2,4,8,16,32,64] 67314203 → Goal 64 11 :=
 accept _ _ _ cert64 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
