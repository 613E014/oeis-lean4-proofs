import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert3402 : Cert := (node 40772727443 (node 442958235901 (node 4812334397464 (node 52281593333307 (node 567991493465148 (node 6170705903931225 (node 67039052152896581 stop stop) (skip (node 7139293015459364 stop stop))) (skip (node 657146486199038 stop (skip stop)))) (skip (node 60487992773043 stop (skip (skip (skip stop)))))) (skip (node 5567704228131 (node 69982512705498 stop stop) (skip (skip (skip (node 7063327379894 stop (skip stop)))))))) (skip (node 512487337582 (node 6441640960835 stop (skip (skip stop))) (skip (skip (skip (node 650154120096 stop (skip (node 718411428513 stop (skip (skip stop))))))))))) (skip (node 47172633534 (node 592930100160 stop (skip (skip (skip (node 752205799594 stop stop))))) (skip (skip (skip (node 59844370385 stop (skip (node 66127212438 stop (skip (skip (skip (node 78605752036 stop (skip stop))))))))))))))
theorem rough3402 : Cover 3402 [1,2,3,6,9,18,27,54,81,162,243,486,7,14,21,42,63,126,189,378,567,1134,1701,3402] → Big [1,2,3,6,9,18,27,54,81,162,243,486,7,14,21,42,63,126,189,378,567,1134,1701,3402] 3752984296 → Goal 3402 11 :=
 accept _ _ _ cert3402 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
