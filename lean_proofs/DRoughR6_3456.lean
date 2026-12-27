import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert3456 : Cert := (node 39130162824 (node 425113279931 (node 4618465340575 stop stop) (skip stop)) (skip (node 45272243159 stop stop)))
theorem rough3456 : Cover 3456 [1,2,4,8,16,32,64,128,3,6,12,24,48,96,192,384,9,18,36,72,144,288,576,1152,27,54,108,216,432,864,1728,3456] → Big [1,2,4,8,16,32,64,128,3,6,12,24,48,96,192,384,9,18,36,72,144,288,576,1152,27,54,108,216,432,864,1728,3456] 3601792075 → Goal 3456 11 :=
 accept _ _ _ cert3456 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
