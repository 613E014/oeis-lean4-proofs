import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert1296 : Cert := (node 14873672102 (node 161588786644 (node 1755513755444 (node 19072044598879 stop stop) (skip stop)) (skip (node 186952629703 stop stop))) (skip (node 17208323489 stop (skip (skip stop)))))
theorem rough1296 : Cover 1296 [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144,27,54,108,216,432,81,162,324,648,1296] → Big [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144,27,54,108,216,432,81,162,324,648,1296] 1369068525 → Goal 1296 11 :=
 accept _ _ _ cert1296 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
