import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert648 : Cert := (node 7648063971 (node 83089190671 (node 902687743260 (node 9806873255722 (node 106542670787203 (node 1157488263840584 stop stop) (skip stop)) (skip (node 11346212706956 stop (skip stop)))) (skip (node 1044378455387 stop (skip (skip (skip stop)))))) (skip (node 96131315906 (node 1208309702013 stop stop) (skip (skip (skip (node 121954566529 stop (skip stop)))))))) (skip (node 8848545133 (node 111220603111 stop (skip stop)) (skip (skip (skip (node 11225483350 stop (skip (node 12404005880 stop (skip stop))))))))))
theorem rough648 : Cover 648 [1,2,4,8,3,6,12,24,9,18,36,72,27,54,108,216,81,162,324,648] → Big [1,2,4,8,3,6,12,24,9,18,36,72,27,54,108,216,81,162,324,648] 703977040 → Goal 648 11 :=
 accept _ _ _ cert648 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
