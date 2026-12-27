import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert8064 : Cert := (node 96232683649 (node 1045479722806 (node 11358176966000 (node 123396160802350 (node 1340585953744095 (node 14564235124418376 (node 158227038085043988 stop stop) (skip stop)) (skip (node 1551011518810315 stop (skip stop)))) (skip (node 142765084362467 stop (skip (skip stop))))) (skip (node 13141017372105 (node 165174258100850 stop stop) (skip (skip (skip (node 16671019867592 stop stop))))))) (skip (node 1209583830284 (node 15203701975317 stop (skip stop)) (skip (skip (skip (node 1534507983301 stop (skip (node 1695610376484 stop (skip stop)))))))))) (skip (node 111337882072 (node 1399446599074 stop (skip (skip (skip stop)))) (skip (skip (skip (node 141245992717 stop (skip (node 156074894034 stop (skip (skip (skip (node 185527016294 stop stop)))))))))))))
theorem rough8064 : Cover 8064 [1,2,4,8,16,32,64,128,3,6,12,24,48,96,192,384,9,18,36,72,144,288,576,1152,7,14,28,56,112,224,448,896,21,42,84,168,336,672,1344,2688,63,126,252,504,1008,2016,4032,8064] → Big [1,2,4,8,16,32,64,128,3,6,12,24,48,96,192,384,9,18,36,72,144,288,576,1152,7,14,28,56,112,224,448,896,21,42,84,168,336,672,1344,2688,63,126,252,504,1008,2016,4032,8064] 8857875672 → Goal 8064 11 :=
 accept _ _ _ cert8064 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
