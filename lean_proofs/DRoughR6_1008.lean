import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert1008 : Cert := (node 12125941199 (node 131737214040 (node 1431203836320 (node 15548715190487 (node 168922509805811 (node 1835187921928902 (node 19937631240889028 (node 216604051687451261 stop stop) (skip stop)) (skip (node 2123248866022836 stop stop))) (skip (node 195437493406092 stop (skip (skip stop))))) (skip (node 17989324963306 stop (skip (skip (skip (node 22821702869403 stop stop))))))) (skip (node 1655853270503 (node 20813025942709 stop (skip stop)) (skip (skip (skip (node 2100656439962 stop (skip (node 2321196693527 stop stop))))))))) (skip (node 152415394076 (node 1915764885381 stop (skip (skip stop))) (skip (skip (skip (node 193357941080 stop (skip (node 213657885679 stop (skip (skip stop))))))))))) (skip (node 14029293999 (node 176339332211 (node 2216473622034 stop stop) (skip (skip (skip (node 223708441096 stop stop))))) (skip (skip (skip (node 17797909580 stop (skip (node 19666447156 stop (skip (skip (skip (node 23377605248 stop (skip (skip stop)))))))))))))))
theorem rough1008 : Cover 1008 [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144,7,14,28,56,112,21,42,84,168,336,63,126,252,504,1008] → Big [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144,7,14,28,56,112,21,42,84,168,336,63,126,252,504,1008] 1116149685 → Goal 1008 11 :=
 accept _ _ _ cert1008 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
