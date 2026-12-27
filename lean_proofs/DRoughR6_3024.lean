import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert3024 : Cert := (node 36495583265 (node 396490992756 (node 4307510478597 (node 46797145111039 (node 508408000729211 (node 5523385979896042 (node 60006515710127982 (node 651915680123736014 stop stop) (skip stop)) (skip (node 6390366282540871 stop (skip stop)))) (skip (node 588210448710144 stop (skip (skip stop))))) (skip (node 54142676127513 (node 680539117156955 stop stop) (skip (skip (skip (node 68686738921932 stop stop))))))) (skip (node 4983640438005 (node 62641201109455 stop (skip stop)) (skip (skip (skip (node 6322369600643 stop (skip (node 6986132112364 stop stop))))))))) (skip (node 458726346604 (node 5765899384052 stop (skip (skip (skip stop)))) (skip (skip (skip (node 581951596400 stop (skip (node 643048570751 stop (skip (skip (skip stop)))))))))))) (skip (node 42224125854 (node 530730495548 (node 6670945891886 stop stop) (skip (skip (skip (node 673297841794 stop (skip stop)))))) (skip (skip (skip (node 53566571071 stop (skip (node 59190329883 stop (skip (skip (skip (node 70359844642 stop (skip (skip (skip stop))))))))))))))))
theorem rough3024 : Cover 3024 [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144,27,54,108,216,432,7,14,28,56,112,21,42,84,168,336,63,126,252,504,1008,189,378,756,1512,3024] → Big [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144,27,54,108,216,432,7,14,28,56,112,21,42,84,168,336,63,126,252,504,1008,189,378,756,1512,3024] 3359288413 → Goal 3024 11 :=
 accept _ _ _ cert3024 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
