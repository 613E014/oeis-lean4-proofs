import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert2016 : Cert := (node 24415940621 (node 265256769993 (node 2881771180530 (node 31307797109759 (node 340130460908259 (node 3695205064479065 (node 40145009159396261 (node 436138653278017621 stop stop) (skip (node 46446385220633951 stop stop))) (skip (node 4275224280372621 stop (skip stop)))) (skip (node 393519163238730 stop (skip (skip (skip stop)))))) (skip (node 36222036946003 (node 455288042778018 stop stop) (skip (skip (skip (node 45952172535233 stop (skip stop)))))))) (skip (node 3334109449001 (node 41907642237411 stop (skip stop)) (skip (skip (skip (node 4229733763462 stop (skip (node 4673798075434 stop (skip stop)))))))))) (skip (node 306892896015 (node 3857449159401 stop (skip (skip (skip stop)))) (skip (skip (skip (node 389331923231 stop (skip (node 430206461036 stop (skip (skip (skip (node 511388597125 stop stop))))))))))))) (skip (node 28248397680 (node 355064451801 (node 4462935079038 stop stop) (skip (skip (skip (node 450443551107 stop (skip stop)))))) (skip (skip (skip (node 35836616421 stop (skip (node 39598971998 stop (skip (skip (skip (node 47071498390 stop (skip (skip (skip (skip stop)))))))))))))))))
theorem rough2016 : Cover 2016 [1,2,4,8,16,32,3,6,12,24,48,96,9,18,36,72,144,288,7,14,28,56,112,224,21,42,84,168,336,672,63,126,252,504,1008,2016] → Big [1,2,4,8,16,32,3,6,12,24,48,96,9,18,36,72,144,288,7,14,28,56,112,224,21,42,84,168,336,672,63,126,252,504,1008,2016] 2247400345 → Goal 2016 11 :=
 accept _ _ _ cert2016 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
