import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert1728 : Cert := (node 19800364941 (node 215112779412 (node 2337002777684 (node 25389388756125 stop stop) (skip stop)) (skip (node 248878035593 stop stop))) (skip (node 22908336473 stop (skip (skip stop)))))
theorem rough1728 : Cover 1728 [1,2,4,8,16,32,64,3,6,12,24,48,96,192,9,18,36,72,144,288,576,27,54,108,216,432,864,1728] → Big [1,2,4,8,16,32,64,3,6,12,24,48,96,192,9,18,36,72,144,288,576,27,54,108,216,432,864,1728] 1822553048 → Goal 1728 11 :=
 accept _ _ _ cert1728 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
