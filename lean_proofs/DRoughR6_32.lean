import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert32 : Cert := (node 378402740 (node 4110998226 (node 44662219974 (node 485213999941 (node 5271404463895 (node 57268967971547 stop stop) (skip (node 6098832395621 stop stop))) (skip (node 561375793096 stop (skip stop)))) (skip (node 51672641685 stop (skip (skip (skip stop)))))) (skip (node 4756282568 (node 59783456809 stop stop) (skip (skip (skip (node 6033937779 stop (skip stop)))))))) (skip (node 437798865 (node 5502854207 stop (skip (skip stop))) (skip (skip (skip (node 555402475 stop (skip (node 613712154 stop (skip stop))))))))))
theorem rough32 : Cover 32 [1,2,4,8,16,32] → Big [1,2,4,8,16,32] 34830624 → Goal 32 11 :=
 accept _ _ _ cert32 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
