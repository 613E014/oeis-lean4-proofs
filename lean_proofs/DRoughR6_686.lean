import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert686 : Cert := (node 8108517687 (node 88091597391 (node 957034297805 (node 10397298656186 (node 112957100486224 (node 1227175151178677 stop stop) (skip (node 130687453121705 stop stop))) (skip (node 12029314446580 stop (skip stop)))) (skip (node 1107255536765 stop (skip (skip (skip stop)))))) (skip (node 101918927228 (node 1281056307487 stop stop) (skip (skip (skip (node 129296873491 stop (skip stop)))))))) (skip (node 9381274134 (node 117916668950 stop (skip (skip stop))) (skip (skip (skip (node 11901316545 stop (skip (node 13150792337 stop (skip stop))))))))))
theorem rough686 : Cover 686 [1,2,7,14,49,98,343,686] → Big [1,2,7,14,49,98,343,686] 746360164 → Goal 686 11 :=
 accept _ _ _ cert686 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
