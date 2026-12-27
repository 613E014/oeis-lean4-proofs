import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert3528 : Cert := (node 42378961312 (node 460408491640 (node 5001915398857 (node 54341216792511 (node 590367410685403 (node 6413799693337380 (node 69680042904969558 (node 757009668431345952 stop stop) (skip stop)) (skip (node 7420544110525043 stop stop))) (skip (node 683034647458399 stop (skip (skip stop))))) (skip (node 62870905782623 stop (skip (skip (skip stop)))))) (skip (node 5787042880820 (node 72739460528096 stop stop) (skip (skip (skip (node 7341585823146 stop (skip (node 8112352126573 stop stop))))))))) (skip (node 532676679102 (node 6695408185448 stop (skip (skip stop))) (skip (skip (skip (node 675766818418 stop (skip (node 746713110562 stop (skip (skip stop))))))))))) (skip (node 49030990491 (node 616288469072 stop (skip (skip (skip (node 781838804496 stop stop))))) (skip (skip (skip (node 62201928014 stop (skip (node 68732281438 stop (skip (skip (skip (node 81702410738 stop (skip stop))))))))))))))
theorem rough3528 : Cover 3528 [1,2,4,8,3,6,12,24,9,18,36,72,7,14,28,56,21,42,84,168,63,126,252,504,49,98,196,392,147,294,588,1176,441,882,1764,3528] → Big [1,2,4,8,3,6,12,24,9,18,36,72,7,14,28,56,21,42,84,168,63,126,252,504,49,98,196,392,147,294,588,1176,441,882,1764,3528] 3900832401 → Goal 3528 11 :=
 accept _ _ _ cert3528 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
