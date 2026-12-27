import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert192 : Cert := (node 2344606729 (node 25471998704 (node 276729871127 (node 3006415886865 (node 32661947363987 (node 354842059699284 (node 3855033073455428 (node 41881393682669993 (node 455002876338635480 stop stop) (skip stop)) (skip (node 4460139751296747 stop stop))) (skip (node 410539973520435 stop (skip (skip stop))))) (skip (node 37788741890689 stop (skip (skip (skip (node 47939733202717 stop stop))))))) (skip (node 3478319057304 (node 43720265597382 stop (skip stop)) (skip (skip (skip (node 4412681641623 stop (skip (node 4875952983679 stop stop))))))))) (skip (node 320166876669 (node 4024294681668 stop (skip (skip (skip stop)))) (skip (skip (skip (node 406171623609 stop (skip (node 448814100102 stop (skip (skip (skip stop)))))))))))) (skip (node 29470220306 (node 370421987680 (node 4655969569690 stop stop) (skip (skip (skip (node 469926501210 stop (skip stop)))))) (skip (skip (skip (node 37386650844 stop (skip (node 41311738879 stop (skip (skip (skip (node 49107473047 stop (skip (skip (skip stop)))))))))))))))) (skip (node 2712628783 (node 34096024231 (node 428565410659 stop (skip stop)) (skip (skip (skip (node 43255060188 stop (skip (node 47796251103 stop (skip stop)))))))) (skip (skip (skip (node 3441308009 stop (skip (node 3802598378 stop (skip (skip (skip (node 4520167934 stop (skip (skip (skip (skip (skip (node 5586159741 stop (skip stop))))))))))))))))))))
theorem rough192 : Cover 192 [1,2,4,8,16,32,64,3,6,12,24,48,96,192] → Big [1,2,4,8,16,32,64,3,6,12,24,48,96,192] 215812696 → Goal 192 11 :=
 accept _ _ _ cert192 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
