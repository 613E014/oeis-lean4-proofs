import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert972 : Cert := (node 11340091087 (node 123199674339 (node 1338451308784 (node 14541044167495 (node 157975089637838 stop stop) (skip (node 16823484489246 stop stop))) (skip (node 1548541808522 stop (skip stop)))) (skip (node 142537756329 stop (skip (skip (skip stop)))))) (skip (node 13120092636 (node 164911247433 stop stop) (skip (skip (skip (node 16644474229 stop (skip stop))))))))
theorem rough972 : Cover 972 [1,2,4,3,6,12,9,18,36,27,54,108,81,162,324,243,486,972] → Big [1,2,4,3,6,12,9,18,36,27,54,108,81,162,324,243,486,972] 1043814982 → Goal 972 11 :=
 accept _ _ _ cert972 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
