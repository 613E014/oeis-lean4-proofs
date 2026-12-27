import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert2916 : Cert := (node 32441609082 stop (skip stop))
theorem rough2916 : Cover 2916 [1,2,4,3,6,12,9,18,36,27,54,108,81,162,324,243,486,972,729,1458,2916] → Big [1,2,4,3,6,12,9,18,36,27,54,108,81,162,324,243,486,972,729,1458,2916] 2986134533 → Goal 2916 11 :=
 accept _ _ _ cert2916 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
