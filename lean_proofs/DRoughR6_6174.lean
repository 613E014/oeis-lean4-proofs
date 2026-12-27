import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert6174 : Cert := (node 69600483266 (node 756145326026 stop (skip stop)) (skip (node 80525348605 stop stop)))
theorem rough6174 : Cover 6174 [1,2,3,6,9,18,7,14,21,42,63,126,49,98,147,294,441,882,343,686,1029,2058,3087,6174] → Big [1,2,3,6,9,18,7,14,21,42,63,126,49,98,147,294,441,882,343,686,1029,2058,3087,6174] 6406476512 → Goal 6174 11 :=
 accept _ _ _ cert6174 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
