import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert216 : Cert := (node 2622791945 (node 28494225576 (node 309563590323 (node 3363124089755 (node 36537254369247 (node 396943711030391 (node 4312428846848392 (node 46850578664808000 stop (skip stop)) (skip (node 4989330819729396 stop stop))) (skip (node 459250125967658 stop (skip stop)))) (skip (node 42272337878920 stop (skip (skip (skip stop)))))) (skip (node 3891018093864 (node 48907630871507 stop stop) (skip (skip (skip (node 4936241853364 stop (skip stop)))))))) (skip (node 358154352620 (node 4501773173604 stop (skip (skip stop))) (skip (skip (skip (node 454363475759 stop (skip (node 502065438940 stop (skip (skip stop))))))))))) (skip (node 32966832126 (node 414372181709 stop (skip (skip (skip (node 525682805085 stop stop))))) (skip (skip (skip (node 41822539137 stop (skip (node 46213334895 stop (skip (skip (skip (node 54934025035 stop (skip stop)))))))))))))) (skip (node 3034479443 (node 38141483002 (node 479414262940 stop (skip stop)) (skip (skip (skip (node 48387229306 stop (skip (node 53467227928 stop stop))))))) (skip (skip (skip (node 3849615722 stop (skip (node 4253772828 stop (skip (skip (skip (node 5056481285 stop (skip (skip (skip (skip (skip stop))))))))))))))))))
theorem rough216 : Cover 216 [1,2,4,8,3,6,12,24,9,18,36,72,27,54,108,216] → Big [1,2,4,8,3,6,12,24,9,18,36,72,27,54,108,216] 241418654 → Goal 216 11 :=
 accept _ _ _ cert216 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
