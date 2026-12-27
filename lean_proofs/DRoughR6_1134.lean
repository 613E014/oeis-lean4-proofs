import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert1134 : Cert := (node 13616747070 (node 147933450596 (node 1607161071045 (node 17460328937610 (node 189690437444029 (node 2060812381386465 (node 22388833767800647 (node 243234115832017142 stop stop) (skip stop)) (skip (node 2384288551368393 stop stop))) (skip (node 219465266409929 stop (skip stop)))) (skip (node 20200995862157 stop (skip (skip (skip stop)))))) (skip (node 1859429697001 (node 23371852573971 stop stop) (skip (skip (skip (node 2358918532967 stop (skip stop)))))))) (skip (node 171153878832 (node 2151295760188 stop (skip (skip stop))) (skip (skip (skip (node 217130046604 stop (skip (node 239925737810 stop (skip (skip stop))))))))))) (skip (node 15754104759 (node 198019110084 stop (skip (skip (skip (node 251211943862 stop stop))))) (skip (skip (skip (node 19986047199 stop (skip (node 22084309358 stop (skip (skip (skip (node 26251730282 stop (skip stop))))))))))))))
theorem rough1134 : Cover 1134 [1,2,3,6,9,18,27,54,81,162,7,14,21,42,63,126,189,378,567,1134] → Big [1,2,3,6,9,18,27,54,81,162,7,14,21,42,63,126,189,378,567,1134] 1253373054 → Goal 1134 11 :=
 accept _ _ _ cert1134 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
