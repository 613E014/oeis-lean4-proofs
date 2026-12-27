import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert16 : Cert := (node 189336400 (node 2056966090 (node 22347047345 (node 242780144728 (node 2637583290713 (node 28654919961600 stop stop) (skip (node 3051592517654 stop stop))) (skip (node 280888219035 stop (skip stop)))) (skip (node 25854759814 stop (skip (skip (skip stop)))))) (skip (node 2379838526 (node 29913061661 stop stop) (skip (skip (skip (node 3019122053 stop (skip stop)))))))) (skip (node 219055657 (node 2753390747 stop (skip (skip stop))) (skip (skip (skip (node 277899428 stop (skip (node 307075075 stop (skip (skip (skip (node 365021695 stop stop)))))))))))))
theorem rough16 : Cover 16 [1,2,4,8,16] → Big [1,2,4,8,16] 17427741 → Goal 16 11 :=
 accept _ _ _ cert16 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
