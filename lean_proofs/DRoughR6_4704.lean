import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert4704 : Cert := (node 56629247873 (node 615224766930 (node 6683852038662 (node 72613913606974 (node 788883478991047 (node 8570494448122500 (node 93110550596448998 (node 1011560614717286689 stop stop) (skip stop)) (skip (node 9915765247138600 stop stop))) (skip (node 912710863109518 stop (skip (skip stop))))) (skip (node 84011783142861 stop (skip (skip (skip (node 106579427317361 stop stop))))))) (skip (node 7732985321110 (node 97198723443625 stop (skip stop)) (skip (skip (skip (node 9810256563367 stop (skip (node 10840199598723 stop stop))))))))) (skip (node 711793747727 (node 8946796193361 stop (skip (skip stop))) (skip (skip (skip (node 902999164675 stop (skip (node 997801751598 stop (skip (skip (skip stop)))))))))))) (skip (node 65518078500 (node 823520713960 (node 10351133333693 stop stop) (skip (skip (skip (node 1044738759188 stop stop))))) (skip (skip (skip (node 83117855903 stop (skip (node 91844096267 stop (skip (skip (skip (node 109175541973 stop (skip (skip stop)))))))))))))))
theorem rough4704 : Cover 4704 [1,2,4,8,16,32,3,6,12,24,48,96,7,14,28,56,112,224,21,42,84,168,336,672,49,98,196,392,784,1568,147,294,588,1176,2352,4704] → Big [1,2,4,8,16,32,3,6,12,24,48,96,7,14,28,56,112,224,21,42,84,168,336,672,49,98,196,392,784,1568,147,294,588,1176,2352,4704] 5212520508 → Goal 4704 11 :=
 accept _ _ _ cert4704 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
