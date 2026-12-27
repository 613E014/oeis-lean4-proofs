import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert4116 : Cert := (node 47993926484 (node 521409931161 (node 5664640012397 (node 61541111038291 (node 668587648913040 stop stop) (skip stop)) (skip (node 6553792305972 stop (skip stop)))) (skip (node 603253231913 stop (skip (skip (skip stop)))))) (skip (node 55527310726 (node 697943096322 stop stop) (skip (skip (skip (node 70443320642 stop (skip stop))))))))
theorem rough4116 : Cover 4116 [1,2,4,3,6,12,7,14,28,21,42,84,49,98,196,147,294,588,343,686,1372,1029,2058,4116] → Big [1,2,4,3,6,12,7,14,28,21,42,84,49,98,196,147,294,588,343,686,1372,1029,2058,4116] 4417669940 → Goal 4116 11 :=
 accept _ _ _ cert4116 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
