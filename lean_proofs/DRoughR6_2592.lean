import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert2592 : Cert := (node 29818169812 (node 323947028469 (node 3519386934723 (node 38234906660000 stop stop) (skip stop)) (skip (node 374795492401 stop (skip stop)))) (skip (node 34498589754 stop (skip (skip stop)))))
theorem rough2592 : Cover 2592 [1,2,4,8,16,32,3,6,12,24,48,96,9,18,36,72,144,288,27,54,108,216,432,864,81,162,324,648,1296,2592] → Big [1,2,4,8,16,32,3,6,12,24,48,96,9,18,36,72,144,288,27,54,108,216,432,864,81,162,324,648,1296,2592] 2744656295 → Goal 2592 11 :=
 accept _ _ _ cert2592 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
