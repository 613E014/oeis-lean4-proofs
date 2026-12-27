import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert5184 : Cert := (node 57238940499 stop stop)
theorem rough5184 : Cover 5184 [1,2,4,8,16,32,64,3,6,12,24,48,96,192,9,18,36,72,144,288,576,27,54,108,216,432,864,1728,81,162,324,648,1296,2592,5184] → Big [1,2,4,8,16,32,64,3,6,12,24,48,96,192,9,18,36,72,144,288,576,27,54,108,216,432,864,1728,81,162,324,648,1296,2592,5184] 5268640542 → Goal 5184 11 :=
 accept _ _ _ cert5184 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
