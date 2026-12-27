import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert5292 : Cert := (node 64198349309 (node 697456102181 (node 7577219970682 (node 82319535673367 (node 894326148600485 (node 9716032209464260 (node 105555766252696317 (node 1146766452496994273 stop stop) (skip (node 122124365750316780 stop stop))) (skip (node 11241112762611982 stop (skip stop)))) (skip (node 1034704379960558 stop (skip (skip (skip stop)))))) (skip (node 95240851730483 (node 1197117131803595 stop stop) (skip (skip (skip (node 120824901637802 stop (skip stop)))))))) (skip (node 8766581077673 (node 110190366893461 stop (skip (skip stop))) (skip (skip (skip (node 11121501720785 stop (skip (node 12289107600003 stop (skip (skip stop))))))))))) (skip (node 806932554623 (node 10142630686283 stop (skip (skip (skip (node 12867192310360 stop stop))))) (skip (skip (skip (node 1023694609710 stop (skip (node 1131168570945 stop (skip (skip (skip (node 1344625804121 stop (skip stop)))))))))))))) (skip (node 74275266714 (node 933593018511 (node 11734672425594 stop (skip stop)) (skip (skip (skip (node 1184379208940 stop (skip (node 1308722859852 stop stop))))))) (skip (skip (skip (node 94227441605 stop (skip (node 104120036828 stop (skip (skip (skip (node 123768014637 stop (skip (skip (skip (skip stop)))))))))))))))))
theorem rough5292 : Cover 5292 [1,2,4,3,6,12,9,18,36,27,54,108,7,14,28,21,42,84,63,126,252,189,378,756,49,98,196,147,294,588,441,882,1764,1323,2646,5292] → Big [1,2,4,3,6,12,9,18,36,27,54,108,7,14,28,21,42,84,63,126,252,189,378,756,49,98,196,147,294,588,441,882,1764,1323,2646,5292] 5909229328 → Goal 5292 11 :=
 accept _ _ _ cert5292 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
