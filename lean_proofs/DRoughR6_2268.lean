import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert2268 : Cert := (node 27161056898 (node 295079937087 (node 3205772499877 (node 34827773865007 (node 378371775426541 (node 4110661823932335 (node 44658565274024471 stop stop) (skip (node 4755893362187150 stop stop))) (skip (node 437763039691896 stop (skip stop)))) (skip (node 40294528141429 stop (skip (skip (skip stop)))))) (skip (node 3708967754069 (node 46619373504427 stop stop) (skip (skip (skip (node 4705288286704 stop (skip stop)))))))) (skip (node 341397267451 (node 4291147235570 stop (skip (skip stop))) (skip (skip (skip (node 433105022790 stop (skip (node 478575138573 stop (skip stop)))))))))) (skip (node 31424402139 (node 394984814539 stop (skip (skip (skip stop)))) (skip (skip (skip (node 39865774281 stop (skip (node 44051136438 stop (skip (skip (skip (node 52363808787 stop stop)))))))))))))
theorem rough2268 : Cover 2268 [1,2,4,3,6,12,9,18,36,27,54,108,81,162,324,7,14,28,21,42,84,63,126,252,189,378,756,567,1134,2268] → Big [1,2,4,3,6,12,9,18,36,27,54,108,81,162,324,7,14,28,21,42,84,63,126,252,189,378,756,567,1134,2268] 2500078518 → Goal 2268 11 :=
 accept _ _ _ cert2268 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
