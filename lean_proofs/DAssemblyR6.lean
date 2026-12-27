import DSmoothR6
import DPrefixR6_0
import DPrefixR6_1
import DPrefixR6_10
import DPrefixR6_11
import DPrefixR6_12
import DPrefixR6_13
import DPrefixR6_14
import DPrefixR6_15
import DPrefixR6_16
import DPrefixR6_17
import DPrefixR6_18
import DPrefixR6_19
import DPrefixR6_2
import DPrefixR6_20
import DPrefixR6_21
import DPrefixR6_22
import DPrefixR6_23
import DPrefixR6_3
import DPrefixR6_4
import DPrefixR6_5
import DPrefixR6_6
import DPrefixR6_7
import DPrefixR6_8
import DPrefixR6_9
import DRoughR6_1
import DRoughR6_1008
import DRoughR6_108
import DRoughR6_112
import DRoughR6_1134
import DRoughR6_1152
import DRoughR6_1176
import DRoughR6_12
import DRoughR6_12096
import DRoughR6_126
import DRoughR6_1296
import DRoughR6_1344
import DRoughR6_14
import DRoughR6_14112
import DRoughR6_144
import DRoughR6_1458
import DRoughR6_1512
import DRoughR6_1536
import DRoughR6_15876
import DRoughR6_16
import DRoughR6_16128
import DRoughR6_162
import DRoughR6_168
import DRoughR6_1728
import DRoughR6_1764
import DRoughR6_18
import DRoughR6_18144
import DRoughR6_192
import DRoughR6_1944
import DRoughR6_196
import DRoughR6_2
import DRoughR6_2016
import DRoughR6_2058
import DRoughR6_21168
import DRoughR6_216
import DRoughR6_224
import DRoughR6_2268
import DRoughR6_2304
import DRoughR6_2352
import DRoughR6_24
import DRoughR6_24192
import DRoughR6_252
import DRoughR6_2592
import DRoughR6_2646
import DRoughR6_2688
import DRoughR6_27
import DRoughR6_27216
import DRoughR6_28
import DRoughR6_28224
import DRoughR6_288
import DRoughR6_2916
import DRoughR6_294
import DRoughR6_3
import DRoughR6_3024
import DRoughR6_3072
import DRoughR6_32
import DRoughR6_32256
import DRoughR6_324
import DRoughR6_336
import DRoughR6_3402
import DRoughR6_3456
import DRoughR6_3528
import DRoughR6_36
import DRoughR6_36288
import DRoughR6_378
import DRoughR6_384
import DRoughR6_3888
import DRoughR6_4
import DRoughR6_4032
import DRoughR6_4116
import DRoughR6_42
import DRoughR6_42336
import DRoughR6_43008
import DRoughR6_432
import DRoughR6_4536
import DRoughR6_4608
import DRoughR6_4704
import DRoughR6_47628
import DRoughR6_48
import DRoughR6_48384
import DRoughR6_486
import DRoughR6_5
import DRoughR6_504
import DRoughR6_5184
import DRoughR6_5292
import DRoughR6_5376
import DRoughR6_54
import DRoughR6_54432
import DRoughR6_56
import DRoughR6_56448
import DRoughR6_576
import DRoughR6_588
import DRoughR6_6
import DRoughR6_6048
import DRoughR6_6174
import DRoughR6_63504
import DRoughR6_64
import DRoughR6_64512
import DRoughR6_648
import DRoughR6_672
import DRoughR6_6804
import DRoughR6_686
import DRoughR6_6912
import DRoughR6_7
import DRoughR6_7056
import DRoughR6_72
import DRoughR6_72576
import DRoughR6_756
import DRoughR6_768
import DRoughR6_7776
import DRoughR6_7938
import DRoughR6_8
import DRoughR6_8064
import DRoughR6_84
import DRoughR6_864
import DRoughR6_882
import DRoughR6_9
import DRoughR6_9072
import DRoughR6_9216
import DRoughR6_9408
import DRoughR6_96
import DRoughR6_972
import DRoughR6_98
namespace DigProd
open SRSTriangle
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
theorem stage7x1 (A : Base 1 [1] 1105032) : Tower 7 Last 1 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=1) (f:=Last) ((rough1 g.base.cover pref1.2)) ?_
 have g : Stage 7 [1] 1105032 7 [1,7] 8185458 := moveUp g (by decide)
 have g := improve g pref7.1
 refine join (p:=7) (s:=7) (f:=Last) ((rough7 g.base.cover pref7.2)) ?_
 have g : Stage 7 [1] 1105032 49 [1,7,49] 52364546 := moveUp g (by decide)
 have g := improve g pref49.1
 exact stay okLast g (by decide) (by decide)
theorem stage7x3 (A : Base 3 [1,3] 4204820) : Tower 7 Last 3 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=3) (f:=Last) ((rough3 g.base.cover pref3.2)) ?_
 have g : Stage 7 [1,3] 4204820 21 [1,3,7,21] 31146949 := moveUp g (by decide)
 have g := improve g pref21.1
 exact stay okLast g (by decide) (by decide)
theorem stage7x9 (A : Base 9 [1,3,9] 13000000) : Tower 7 Last 9 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=9) (f:=Last) ((rough9 g.base.cover pref9.2)) ?_
 have g : Stage 7 [1,3,9] 13000000 63 [1,3,9,7,21,63] 96296710 := moveUp g (by decide)
 have g := improve g pref63.1
 exact stay okLast g (by decide) (by decide)
theorem stage7x27 (A : Base 27 [1,3,9,27] 27000000) : Tower 7 Last 27 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=27) (f:=Last) ((rough27 g.base.cover pref27.2)) ?_
 have g : Stage 7 [1,3,9,27] 27000000 189 [1,3,9,27,7,21,63,189] 200000858 := moveUp g (by decide)
 have g := improve g pref189.1
 exact stay okLast g (by decide) (by decide)
theorem stage3x1 (A : Base 1 [1] 1105032) : Tower 3 (Tower 7 Last) 1 := by
 have g := start A isPrime_3
 refine join (p:=3) (s:=1) (f:=(Tower 7 Last)) (stage7x1 g.base) ?_
 have g : Stage 3 [1] 1105032 3 [1,3] 4258648 := moveUp g (by decide)
 have g := improve g pref3.1
 refine join (p:=3) (s:=3) (f:=(Tower 7 Last)) (stage7x3 g.base) ?_
 have g : Stage 3 [1] 1105032 9 [1,3,9] 13105035 := moveUp g (by decide)
 have g := improve g pref9.1
 refine join (p:=3) (s:=9) (f:=(Tower 7 Last)) (stage7x9 g.base) ?_
 have g : Stage 3 [1] 1105032 27 [1,3,9,27] 38205320 := moveUp g (by decide)
 have g := improve g pref27.1
 refine join (p:=3) (s:=27) (f:=(Tower 7 Last)) (stage7x27 g.base) ?_
 have g : Stage 3 [1] 1105032 81 [1,3,9,27,81] 78159476 := moveUp g (by decide)
 have g := improve g pref81.1
 exact stay okSeven g (by decide) (by decide)
theorem stage7x2 (A : Base 2 [1,2] 3195124) : Tower 7 Last 2 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=2) (f:=Last) ((rough2 g.base.cover pref2.2)) ?_
 have g : Stage 7 [1,2] 3195124 14 [1,2,7,14] 23667687 := moveUp g (by decide)
 have g := improve g pref14.1
 refine join (p:=7) (s:=14) (f:=Last) ((rough14 g.base.cover pref14.2)) ?_
 have g : Stage 7 [1,2] 3195124 98 [1,2,7,14,49,98] 122195129 := moveUp g (by decide)
 have g := improve g pref98.1
 refine join (p:=7) (s:=98) (f:=Last) ((rough98 g.base.cover pref98.2)) ?_
 have g : Stage 7 [1,2] 3195124 686 [1,2,7,14,49,98,343,686] 784902705 := moveUp g (by decide)
 have g := improve g pref686.1
 refine join (p:=7) (s:=686) (f:=Last) ((rough686 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2] 3195124 4802 [1,2,7,14,49,98,343,686,2401,4802] 4785452484 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x6 (A : Base 6 [1,2,3,6] 12000000) : Tower 7 Last 6 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=6) (f:=Last) ((rough6 g.base.cover pref6.2)) ?_
 have g : Stage 7 [1,2,3,6] 12000000 42 [1,2,3,6,7,14,21,42] 88889271 := moveUp g (by decide)
 have g := improve g pref42.1
 refine join (p:=7) (s:=42) (f:=Last) ((rough42 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,3,6] 12000000 294 [1,2,3,6,7,14,21,42,49,98,147,294] 367348479 := moveUp g (by decide)
 have g := improve g pref294.1
 refine join (p:=7) (s:=294) (f:=Last) ((rough294 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,3,6] 12000000 2058 [1,2,3,6,7,14,21,42,49,98,147,294,343,686,1029,2058] 2213583949 := moveUp g (by decide)
 have g := improve g pref2058.1
 refine join (p:=7) (s:=2058) (f:=Last) ((rough2058 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,3,6] 12000000 14406 [1,2,3,6,7,14,21,42,49,98,147,294,343,686,1029,2058,2401,4802,7203,14406] 13772190559 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x18 (A : Base 18 [1,2,3,6,9,18] 29000000) : Tower 7 Last 18 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=18) (f:=Last) ((rough18 g.base.cover pref18.2)) ?_
 have g : Stage 7 [1,2,3,6,9,18] 29000000 126 [1,2,3,6,9,18,7,14,21,42,63,126] 214815737 := moveUp g (by decide)
 have g := improve g pref126.1
 refine join (p:=7) (s:=126) (f:=Last) ((rough126 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,3,6,9,18] 29000000 882 [1,2,3,6,9,18,7,14,21,42,63,126,49,98,147,294,441,882] 995323768 := moveUp g (by decide)
 refine join (p:=7) (s:=882) (f:=Last) ((rough882 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,3,6,9,18] 29000000 6174 [1,2,3,6,9,18,7,14,21,42,63,126,49,98,147,294,441,882,343,686,1029,2058,3087,6174] 6406476512 := moveUp g (by decide)
 refine join (p:=7) (s:=6174) (f:=Last) ((rough6174 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,3,6,9,18] 29000000 43218 [1,2,3,6,9,18,7,14,21,42,63,126,49,98,147,294,441,882,343,686,1029,2058,3087,6174,2401,4802,7203,14406,21609,43218] 41078108631 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x54 (A : Base 54 [1,2,3,6,9,18,27,54] 68717463) : Tower 7 Last 54 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=54) (f:=Last) ((rough54 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,3,6,9,18,27,54] 68717463 378 [1,2,3,6,9,18,27,54,7,14,21,42,63,126,189,378] 509020429 := moveUp g (by decide)
 have g := improve g pref378.1
 refine join (p:=7) (s:=378) (f:=Last) ((rough378 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,3,6,9,18,27,54] 68717463 2646 [1,2,3,6,9,18,27,54,7,14,21,42,63,126,189,378,49,98,147,294,441,882,1323,2646] 2973233013 := moveUp g (by decide)
 have g := improve g pref2646.1
 refine join (p:=7) (s:=2646) (f:=Last) ((rough2646 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,3,6,9,18,27,54] 68717463 18522 [1,2,3,6,9,18,27,54,7,14,21,42,63,126,189,378,49,98,147,294,441,882,1323,2646,343,686,1029,2058,3087,6174,9261,18522] 18675320603 := moveUp g (by decide)
 have g := improve g pref18522.1
 exact stay okLast g (by decide) (by decide)
theorem stage7x162 (A : Base 162 [1,2,3,6,9,18,27,54,81,162] 189246767) : Tower 7 Last 162 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=162) (f:=Last) ((rough162 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,3,6,9,18,27,54,81,162] 189246767 1134 [1,2,3,6,9,18,27,54,81,162,7,14,21,42,63,126,189,378,567,1134] 1401833918 := moveUp g (by decide)
 have g := improve g pref1134.1
 refine join (p:=7) (s:=1134) (f:=Last) ((rough1134 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,3,6,9,18,27,54,81,162] 189246767 7938 [1,2,3,6,9,18,27,54,81,162,7,14,21,42,63,126,189,378,567,1134,49,98,147,294,441,882,1323,2646,3969,7938] 8220158385 := moveUp g (by decide)
 refine join (p:=7) (s:=7938) (f:=Last) ((rough7938 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,3,6,9,18,27,54,81,162] 189246767 55566 [1,2,3,6,9,18,27,54,81,162,7,14,21,42,63,126,189,378,567,1134,49,98,147,294,441,882,1323,2646,3969,7938,343,686,1029,2058,3087,6174,9261,18522,27783,55566] 52859411697 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x486 (A : Base 486 [1,2,3,6,9,18,27,54,81,162,243,486] 543280471) : Tower 7 Last 486 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=486) (f:=Last) ((rough486 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,3,6,9,18,27,54,81,162,243,486] 543280471 3402 [1,2,3,6,9,18,27,54,81,162,243,486,7,14,21,42,63,126,189,378,567,1134,1701,3402] 4024317049 := moveUp g (by decide)
 have g := improve g pref3402.1
 refine join (p:=7) (s:=3402) (f:=Last) ((rough3402 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,3,6,9,18,27,54,81,162,243,486] 543280471 23814 [1,2,3,6,9,18,27,54,81,162,243,486,7,14,21,42,63,126,189,378,567,1134,1701,3402,49,98,147,294,441,882,1323,2646,3969,7938,11907,23814] 24590299104 := moveUp g (by decide)
 have g := improve g pref23814.1
 exact stay okLast g (by decide) (by decide)
theorem stage7x1458 (A : Base 1458 [1,2,3,6,9,18,27,54,81,162,243,486,729,1458] 1494237874) : Tower 7 Last 1458 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=1458) (f:=Last) ((rough1458 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,3,6,9,18,27,54,81,162,243,486,729,1458] 1494237874 10206 [1,2,3,6,9,18,27,54,81,162,243,486,729,1458,7,14,21,42,63,126,189,378,567,1134,1701,3402,5103,10206] 11068476178 := moveUp g (by decide)
 have g := improve g pref10206.1
 exact stay okLast g (by decide) (by decide)
theorem stage7x4374 (A : Base 4374 [1,2,3,6,9,18,27,54,81,162,243,486,729,1458,2187,4374] 4267553201) : Tower 7 Last 4374 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=4374) (f:=Last) ((okLast g.base (by decide))) ?_
 have g : Stage 7 [1,2,3,6,9,18,27,54,81,162,243,486,729,1458,2187,4374] 4267553201 30618 [1,2,3,6,9,18,27,54,81,162,243,486,729,1458,2187,4374,7,14,21,42,63,126,189,378,567,1134,1701,3402,5103,10206,15309,30618] 31611640799 := moveUp g (by decide)
 have g := improve g pref30618.1
 exact stay okLast g (by decide) (by decide)
theorem stage3x2 (A : Base 2 [1,2] 3195124) : Tower 3 (Tower 7 Last) 2 := by
 have g := start A isPrime_3
 refine join (p:=3) (s:=2) (f:=(Tower 7 Last)) (stage7x2 g.base) ?_
 have g : Stage 3 [1,2] 3195124 6 [1,2,3,6] 12313588 := moveUp g (by decide)
 have g := improve g pref6.1
 refine join (p:=3) (s:=6) (f:=(Tower 7 Last)) (stage7x6 g.base) ?_
 have g : Stage 3 [1,2] 3195124 18 [1,2,3,6,9,18] 37441544 := moveUp g (by decide)
 have g := improve g pref18.1
 refine join (p:=3) (s:=18) (f:=(Tower 7 Last)) (stage7x18 g.base) ?_
 have g : Stage 3 [1,2] 3195124 54 [1,2,3,6,9,18,27,54] 85957305 := moveUp g (by decide)
 have g := improve g pref54.1
 refine join (p:=3) (s:=54) (f:=(Tower 7 Last)) (stage7x54 g.base) ?_
 have g : Stage 3 [1,2] 3195124 162 [1,2,3,6,9,18,27,54,81,162] 199305713 := moveUp g (by decide)
 have g := improve g pref162.1
 refine join (p:=3) (s:=162) (f:=(Tower 7 Last)) (stage7x162 g.base) ?_
 have g : Stage 3 [1,2] 3195124 486 [1,2,3,6,9,18,27,54,81,162,243,486] 543280471 := moveUp g (by decide)
 refine join (p:=3) (s:=486) (f:=(Tower 7 Last)) (stage7x486 g.base) ?_
 have g : Stage 3 [1,2] 3195124 1458 [1,2,3,6,9,18,27,54,81,162,243,486,729,1458] 1553646030 := moveUp g (by decide)
 have g := improve g pref1458.1
 refine join (p:=3) (s:=1458) (f:=(Tower 7 Last)) (stage7x1458 g.base) ?_
 have g : Stage 3 [1,2] 3195124 4374 [1,2,3,6,9,18,27,54,81,162,243,486,729,1458,2187,4374] 4267553201 := moveUp g (by decide)
 refine join (p:=3) (s:=4374) (f:=(Tower 7 Last)) (stage7x4374 g.base) ?_
 have g : Stage 3 [1,2] 3195124 13122 [1,2,3,6,9,18,27,54,81,162,243,486,729,1458,2187,4374,6561,13122] 12182229853 := moveUp g (by decide)
 exact stay okSeven g (by decide) (by decide)
theorem stage7x4 (A : Base 4 [1,2,4] 7224062) : Tower 7 Last 4 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=4) (f:=Last) ((rough4 g.base.cover pref4.2)) ?_
 have g : Stage 7 [1,2,4] 7224062 28 [1,2,4,7,14,28] 53511800 := moveUp g (by decide)
 have g := improve g pref28.1
 refine join (p:=7) (s:=28) (f:=Last) ((rough28 g.base.cover pref28.2)) ?_
 have g : Stage 7 [1,2,4] 7224062 196 [1,2,4,7,14,28,49,98,196] 225076995 := moveUp g (by decide)
 have g := improve g pref196.1
 refine join (p:=7) (s:=196) (f:=Last) ((rough196 g.base.cover pref196.2)) ?_
 have g : Stage 7 [1,2,4] 7224062 1372 [1,2,4,7,14,28,49,98,196,343,686,1372] 1263082142 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x12 (A : Base 12 [1,2,4,3,6,12] 18000000) : Tower 7 Last 12 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=12) (f:=Last) ((rough12 g.base.cover pref12.2)) ?_
 have g : Stage 7 [1,2,4,3,6,12] 18000000 84 [1,2,4,3,6,12,7,14,28,21,42,84] 133333906 := moveUp g (by decide)
 have g := improve g pref84.1
 refine join (p:=7) (s:=84) (f:=Last) ((rough84 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,3,6,12] 18000000 588 [1,2,4,3,6,12,7,14,28,21,42,84,49,98,196,147,294,588] 693733778 := moveUp g (by decide)
 have g := improve g pref588.1
 refine join (p:=7) (s:=588) (f:=Last) ((rough588 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,3,6,12] 18000000 4116 [1,2,4,3,6,12,7,14,28,21,42,84,49,98,196,147,294,588,343,686,1372,1029,2058,4116] 4438261952 := moveUp g (by decide)
 have g := improve g pref4116.1
 refine join (p:=7) (s:=4116) (f:=Last) ((rough4116 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,3,6,12] 18000000 28812 [1,2,4,3,6,12,7,14,28,21,42,84,49,98,196,147,294,588,343,686,1372,1029,2058,4116,2401,4802,9604,7203,14406,28812] 28323951473 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x36 (A : Base 36 [1,2,4,3,6,12,9,18,36] 53000000) : Tower 7 Last 36 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=36) (f:=Last) ((rough36 g.base.cover pref36.2)) ?_
 have g : Stage 7 [1,2,4,3,6,12,9,18,36] 53000000 252 [1,2,4,3,6,12,9,18,36,7,14,28,21,42,84,63,126,252] 392594277 := moveUp g (by decide)
 have g := improve g pref252.1
 refine join (p:=7) (s:=252) (f:=Last) ((rough252 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,3,6,12,9,18,36] 53000000 1764 [1,2,4,3,6,12,9,18,36,7,14,28,21,42,84,63,126,252,49,98,196,147,294,588,441,882,1764] 2019009514 := moveUp g (by decide)
 have g := improve g pref1764.1
 refine join (p:=7) (s:=1764) (f:=Last) ((rough1764 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,3,6,12,9,18,36] 53000000 12348 [1,2,4,3,6,12,9,18,36,7,14,28,21,42,84,63,126,252,49,98,196,147,294,588,441,882,1764,343,686,1372,1029,2058,4116,3087,6174,12348] 12485414299 := moveUp g (by decide)
 have g := improve g pref12348.1
 exact stay okLast g (by decide) (by decide)
theorem stage7x108 (A : Base 108 [1,2,4,3,6,12,9,18,36,27,54,108] 124742635) : Tower 7 Last 108 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=108) (f:=Last) ((rough108 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,3,6,12,9,18,36,27,54,108] 124742635 756 [1,2,4,3,6,12,9,18,36,27,54,108,7,14,28,21,42,84,63,126,252,189,378,756] 924023483 := moveUp g (by decide)
 have g := improve g pref756.1
 refine join (p:=7) (s:=756) (f:=Last) ((rough756 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,3,6,12,9,18,36,27,54,108] 124742635 5292 [1,2,4,3,6,12,9,18,36,27,54,108,7,14,28,21,42,84,63,126,252,189,378,756,49,98,196,147,294,588,441,882,1764,1323,2646,5292] 5909229328 := moveUp g (by decide)
 refine join (p:=7) (s:=5292) (f:=Last) ((rough5292 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,3,6,12,9,18,36,27,54,108] 124742635 37044 [1,2,4,3,6,12,9,18,36,27,54,108,7,14,28,21,42,84,63,126,252,189,378,756,49,98,196,147,294,588,441,882,1764,1323,2646,5292,343,686,1372,1029,2058,4116,3087,6174,12348,9261,18522,37044] 37987770175 := moveUp g (by decide)
 have g := improve g pref37044.1
 exact stay okLast g (by decide) (by decide)
theorem stage7x324 (A : Base 324 [1,2,4,3,6,12,9,18,36,27,54,108,81,162,324] 363223112) : Tower 7 Last 324 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=324) (f:=Last) ((rough324 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,3,6,12,9,18,36,27,54,108,81,162,324] 363223112 2268 [1,2,4,3,6,12,9,18,36,27,54,108,81,162,324,7,14,28,21,42,84,63,126,252,189,378,756,567,1134,2268] 2690553113 := moveUp g (by decide)
 have g := improve g pref2268.1
 refine join (p:=7) (s:=2268) (f:=Last) ((rough2268 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,3,6,12,9,18,36,27,54,108,81,162,324] 363223112 15876 [1,2,4,3,6,12,9,18,36,27,54,108,81,162,324,7,14,28,21,42,84,63,126,252,189,378,756,567,1134,2268,49,98,196,147,294,588,441,882,1764,1323,2646,5292,3969,7938,15876] 16382324170 := moveUp g (by decide)
 have g := improve g pref15876.1
 refine join (p:=7) (s:=15876) (f:=Last) ((rough15876 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,3,6,12,9,18,36,27,54,108,81,162,324] 363223112 111132 [1,2,4,3,6,12,9,18,36,27,54,108,81,162,324,7,14,28,21,42,84,63,126,252,189,378,756,567,1134,2268,49,98,196,147,294,588,441,882,1764,1323,2646,5292,3969,7938,15876,343,686,1372,1029,2058,4116,3087,6174,12348,9261,18522,37044,27783,55566,111132] 103059460746 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x972 (A : Base 972 [1,2,4,3,6,12,9,18,36,27,54,108,81,162,324,243,486,972] 1043814982) : Tower 7 Last 972 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=972) (f:=Last) ((rough972 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,3,6,12,9,18,36,27,54,108,81,162,324,243,486,972] 1043814982 6804 [1,2,4,3,6,12,9,18,36,27,54,108,81,162,324,243,486,972,7,14,28,21,42,84,63,126,252,189,378,756,567,1134,2268,1701,3402,6804] 7731995998 := moveUp g (by decide)
 have g := improve g pref6804.1
 refine join (p:=7) (s:=6804) (f:=Last) ((rough6804 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,3,6,12,9,18,36,27,54,108,81,162,324,243,486,972] 1043814982 47628 [1,2,4,3,6,12,9,18,36,27,54,108,81,162,324,243,486,972,7,14,28,21,42,84,63,126,252,189,378,756,567,1134,2268,1701,3402,6804,49,98,196,147,294,588,441,882,1764,1323,2646,5292,3969,7938,15876,11907,23814,47628] 48592493711 := moveUp g (by decide)
 have g := improve g pref47628.1
 refine join (p:=7) (s:=47628) (f:=Last) ((rough47628 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,3,6,12,9,18,36,27,54,108,81,162,324,243,486,972] 1043814982 333396 [1,2,4,3,6,12,9,18,36,27,54,108,81,162,324,243,486,972,7,14,28,21,42,84,63,126,252,189,378,756,567,1134,2268,1701,3402,6804,49,98,196,147,294,588,441,882,1764,1323,2646,5292,3969,7938,15876,11907,23814,47628,343,686,1372,1029,2058,4116,3087,6174,12348,9261,18522,37044,27783,55566,111132,83349,166698,333396] 311251348790 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x2916 (A : Base 2916 [1,2,4,3,6,12,9,18,36,27,54,108,81,162,324,243,486,972,729,1458,2916] 2986134533) : Tower 7 Last 2916 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=2916) (f:=Last) ((rough2916 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,3,6,12,9,18,36,27,54,108,81,162,324,243,486,972,729,1458,2916] 2986134533 20412 [1,2,4,3,6,12,9,18,36,27,54,108,81,162,324,243,486,972,729,1458,2916,7,14,28,21,42,84,63,126,252,189,378,756,567,1134,2268,1701,3402,6804,5103,10206,20412] 22119609947 := moveUp g (by decide)
 have g := improve g pref20412.1
 exact stay okLast g (by decide) (by decide)
theorem stage7x8748 (A : Base 8748 [1,2,4,3,6,12,9,18,36,27,54,108,81,162,324,243,486,972,729,1458,2916,2187,4374,8748] 8529258697) : Tower 7 Last 8748 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=8748) (f:=Last) ((okLast g.base (by decide))) ?_
 have g : Stage 7 [1,2,4,3,6,12,9,18,36,27,54,108,81,162,324,243,486,972,729,1458,2916,2187,4374,8748] 8529258697 61236 [1,2,4,3,6,12,9,18,36,27,54,108,81,162,324,243,486,972,729,1458,2916,2187,4374,8748,7,14,28,21,42,84,63,126,252,189,378,756,567,1134,2268,1701,3402,6804,5103,10206,20412,15309,30618,61236] 63179965078 := moveUp g (by decide)
 have g := improve g pref61236.1
 exact stay okLast g (by decide) (by decide)
theorem stage3x4 (A : Base 4 [1,2,4] 7224062) : Tower 3 (Tower 7 Last) 4 := by
 have g := start A isPrime_3
 refine join (p:=3) (s:=4) (f:=(Tower 7 Last)) (stage7x4 g.base) ?_
 have g : Stage 3 [1,2,4] 7224062 12 [1,2,4,3,6,12] 27840584 := moveUp g (by decide)
 have g := improve g pref12.1
 refine join (p:=3) (s:=12) (f:=(Tower 7 Last)) (stage7x12 g.base) ?_
 have g : Stage 3 [1,2,4] 7224062 36 [1,2,4,3,6,12,9,18,36] 58593692 := moveUp g (by decide)
 have g := improve g pref36.1
 refine join (p:=3) (s:=36) (f:=(Tower 7 Last)) (stage7x36 g.base) ?_
 have g : Stage 3 [1,2,4] 7224062 108 [1,2,4,3,6,12,9,18,36,27,54,108] 158479082 := moveUp g (by decide)
 have g := improve g pref108.1
 refine join (p:=3) (s:=108) (f:=(Tower 7 Last)) (stage7x108 g.base) ?_
 have g : Stage 3 [1,2,4] 7224062 324 [1,2,4,3,6,12,9,18,36,27,54,108,81,162,324] 363223112 := moveUp g (by decide)
 refine join (p:=3) (s:=324) (f:=(Tower 7 Last)) (stage7x324 g.base) ?_
 have g : Stage 3 [1,2,4] 7224062 972 [1,2,4,3,6,12,9,18,36,27,54,108,81,162,324,243,486,972] 1043814982 := moveUp g (by decide)
 refine join (p:=3) (s:=972) (f:=(Tower 7 Last)) (stage7x972 g.base) ?_
 have g : Stage 3 [1,2,4] 7224062 2916 [1,2,4,3,6,12,9,18,36,27,54,108,81,162,324,243,486,972,729,1458,2916] 2986134533 := moveUp g (by decide)
 refine join (p:=3) (s:=2916) (f:=(Tower 7 Last)) (stage7x2916 g.base) ?_
 have g : Stage 3 [1,2,4] 7224062 8748 [1,2,4,3,6,12,9,18,36,27,54,108,81,162,324,243,486,972,729,1458,2916,2187,4374,8748] 8529258697 := moveUp g (by decide)
 refine join (p:=3) (s:=8748) (f:=(Tower 7 Last)) (stage7x8748 g.base) ?_
 have g : Stage 3 [1,2,4] 7224062 26244 [1,2,4,3,6,12,9,18,36,27,54,108,81,162,324,243,486,972,729,1458,2916,2187,4374,8748,6561,13122,26244] 24348604940 := moveUp g (by decide)
 exact stay okSeven g (by decide) (by decide)
theorem stage7x8 (A : Base 8 [1,2,4,8] 15000000) : Tower 7 Last 8 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=8) (f:=Last) ((rough8 g.base.cover pref8.2)) ?_
 have g : Stage 7 [1,2,4,8] 15000000 56 [1,2,4,8,7,14,28,56] 111111588 := moveUp g (by decide)
 have g := improve g pref56.1
 refine join (p:=7) (s:=56) (f:=Last) ((rough56 g.base.cover pref56.2)) ?_
 have g : Stage 7 [1,2,4,8] 15000000 392 [1,2,4,8,7,14,28,56,49,98,196,392] 476335622 := moveUp g (by decide)
 have g := improve g pref392.1
 exact stay okLast g (by decide) (by decide)
theorem stage7x24 (A : Base 24 [1,2,4,8,3,6,12,24] 35088299) : Tower 7 Last 24 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=24) (f:=Last) ((rough24 g.base.cover pref24.2)) ?_
 have g : Stage 7 [1,2,4,8,3,6,12,24] 35088299 168 [1,2,4,8,3,6,12,24,7,14,28,56,21,42,84,168] 259914441 := moveUp g (by decide)
 have g := improve g pref168.1
 refine join (p:=7) (s:=168) (f:=Last) ((rough168 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,3,6,12,24] 35088299 1176 [1,2,4,8,3,6,12,24,7,14,28,56,21,42,84,168,49,98,196,392,147,294,588,1176] 1265297010 := moveUp g (by decide)
 have g := improve g pref1176.1
 refine join (p:=7) (s:=1176) (f:=Last) ((rough1176 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,3,6,12,24] 35088299 8232 [1,2,4,8,3,6,12,24,7,14,28,56,21,42,84,168,49,98,196,392,147,294,588,1176,343,686,1372,2744,1029,2058,4116,8232] 7921504462 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x72 (A : Base 72 [1,2,4,8,3,6,12,24,9,18,36,72] 87101698) : Tower 7 Last 72 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=72) (f:=Last) ((rough72 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,3,6,12,24,9,18,36,72] 87101698 504 [1,2,4,8,3,6,12,24,9,18,36,72,7,14,28,56,21,42,84,168,63,126,252,504] 645200531 := moveUp g (by decide)
 refine join (p:=7) (s:=504) (f:=Last) ((rough504 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,3,6,12,24,9,18,36,72] 87101698 3528 [1,2,4,8,3,6,12,24,9,18,36,72,7,14,28,56,21,42,84,168,63,126,252,504,49,98,196,392,147,294,588,1176,441,882,1764,3528] 4221184862 := moveUp g (by decide)
 have g := improve g pref3528.1
 refine join (p:=7) (s:=3528) (f:=Last) ((rough3528 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,3,6,12,24,9,18,36,72] 87101698 24696 [1,2,4,8,3,6,12,24,9,18,36,72,7,14,28,56,21,42,84,168,63,126,252,504,49,98,196,392,147,294,588,1176,441,882,1764,3528,343,686,1372,2744,1029,2058,4116,8232,3087,6174,12348,24696] 25081448072 := moveUp g (by decide)
 have g := improve g pref24696.1
 exact stay okLast g (by decide) (by decide)
theorem stage7x216 (A : Base 216 [1,2,4,8,3,6,12,24,9,18,36,72,27,54,108,216] 241418654) : Tower 7 Last 216 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=216) (f:=Last) ((rough216 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,3,6,12,24,9,18,36,72,27,54,108,216] 241418654 1512 [1,2,4,8,3,6,12,24,9,18,36,72,27,54,108,216,7,14,28,56,21,42,84,168,63,126,252,504,189,378,756,1512] 1788293998 := moveUp g (by decide)
 have g := improve g pref1512.1
 refine join (p:=7) (s:=1512) (f:=Last) ((rough1512 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,3,6,12,24,9,18,36,72,27,54,108,216] 241418654 10584 [1,2,4,8,3,6,12,24,9,18,36,72,27,54,108,216,7,14,28,56,21,42,84,168,63,126,252,504,189,378,756,1512,49,98,196,392,147,294,588,1176,441,882,1764,3528,1323,2646,5292,10584] 10685158046 := moveUp g (by decide)
 have g := improve g pref10584.1
 exact stay okLast g (by decide) (by decide)
theorem stage7x648 (A : Base 648 [1,2,4,8,3,6,12,24,9,18,36,72,27,54,108,216,81,162,324,648] 703977040) : Tower 7 Last 648 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=648) (f:=Last) ((rough648 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,3,6,12,24,9,18,36,72,27,54,108,216,81,162,324,648] 703977040 4536 [1,2,4,8,3,6,12,24,9,18,36,72,27,54,108,216,81,162,324,648,7,14,28,56,21,42,84,168,63,126,252,504,189,378,756,1512,567,1134,2268,4536] 5214667111 := moveUp g (by decide)
 have g := improve g pref4536.1
 refine join (p:=7) (s:=4536) (f:=Last) ((rough4536 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,3,6,12,24,9,18,36,72,27,54,108,216,81,162,324,648] 703977040 31752 [1,2,4,8,3,6,12,24,9,18,36,72,27,54,108,216,81,162,324,648,7,14,28,56,21,42,84,168,63,126,252,504,189,378,756,1512,567,1134,2268,4536,49,98,196,392,147,294,588,1176,441,882,1764,3528,1323,2646,5292,10584,3969,7938,15876,31752] 33477818806 := moveUp g (by decide)
 have g := improve g pref31752.1
 exact stay okLast g (by decide) (by decide)
theorem stage7x1944 (A : Base 1944 [1,2,4,8,3,6,12,24,9,18,36,72,27,54,108,216,81,162,324,648,243,486,972,1944] 1969343088) : Tower 7 Last 1944 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=1944) (f:=Last) ((rough1944 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,3,6,12,24,9,18,36,72,27,54,108,216,81,162,324,648,243,486,972,1944] 1969343088 13608 [1,2,4,8,3,6,12,24,9,18,36,72,27,54,108,216,81,162,324,648,243,486,972,1944,7,14,28,56,21,42,84,168,63,126,252,504,189,378,756,1512,567,1134,2268,4536,1701,3402,6804,13608] 14587789156 := moveUp g (by decide)
 have g := improve g pref13608.1
 exact stay okLast g (by decide) (by decide)
theorem stage7x5832 (A : Base 5832 [1,2,4,8,3,6,12,24,9,18,36,72,27,54,108,216,81,162,324,648,243,486,972,1944,729,1458,2916,5832] 5635245779) : Tower 7 Last 5832 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=5832) (f:=Last) ((okLast g.base (by decide))) ?_
 have g : Stage 7 [1,2,4,8,3,6,12,24,9,18,36,72,27,54,108,216,81,162,324,648,243,486,972,1944,729,1458,2916,5832] 5635245779 40824 [1,2,4,8,3,6,12,24,9,18,36,72,27,54,108,216,81,162,324,648,243,486,972,1944,729,1458,2916,5832,7,14,28,56,21,42,84,168,63,126,252,504,189,378,756,1512,567,1134,2268,4536,1701,3402,6804,13608,5103,10206,20412,40824] 41742740392 := moveUp g (by decide)
 have g := improve g pref40824.1
 exact stay okLast g (by decide) (by decide)
theorem stage3x8 (A : Base 8 [1,2,4,8] 15000000) : Tower 3 (Tower 7 Last) 8 := by
 have g := start A isPrime_3
 refine join (p:=3) (s:=8) (f:=(Tower 7 Last)) (stage7x8 g.base) ?_
 have g : Stage 3 [1,2,4,8] 15000000 24 [1,2,4,8,3,6,12,24] 57808025 := moveUp g (by decide)
 have g := improve g pref24.1
 refine join (p:=3) (s:=24) (f:=(Tower 7 Last)) (stage7x24 g.base) ?_
 have g : Stage 3 [1,2,4,8] 15000000 72 [1,2,4,8,3,6,12,24,9,18,36,72] 115137384 := moveUp g (by decide)
 have g := improve g pref72.1
 refine join (p:=3) (s:=72) (f:=(Tower 7 Last)) (stage7x72 g.base) ?_
 have g : Stage 3 [1,2,4,8] 15000000 216 [1,2,4,8,3,6,12,24,9,18,36,72,27,54,108,216] 263576774 := moveUp g (by decide)
 have g := improve g pref216.1
 refine join (p:=3) (s:=216) (f:=(Tower 7 Last)) (stage7x216 g.base) ?_
 have g : Stage 3 [1,2,4,8] 15000000 648 [1,2,4,8,3,6,12,24,9,18,36,72,27,54,108,216,81,162,324,648] 703977040 := moveUp g (by decide)
 refine join (p:=3) (s:=648) (f:=(Tower 7 Last)) (stage7x648 g.base) ?_
 have g : Stage 3 [1,2,4,8] 15000000 1944 [1,2,4,8,3,6,12,24,9,18,36,72,27,54,108,216,81,162,324,648,243,486,972,1944] 2024057747 := moveUp g (by decide)
 have g := improve g pref1944.1
 refine join (p:=3) (s:=1944) (f:=(Tower 7 Last)) (stage7x1944 g.base) ?_
 have g : Stage 3 [1,2,4,8] 15000000 5832 [1,2,4,8,3,6,12,24,9,18,36,72,27,54,108,216,81,162,324,648,243,486,972,1944,729,1458,2916,5832] 5635245779 := moveUp g (by decide)
 refine join (p:=3) (s:=5832) (f:=(Tower 7 Last)) (stage7x5832 g.base) ?_
 have g : Stage 3 [1,2,4,8] 15000000 17496 [1,2,4,8,3,6,12,24,9,18,36,72,27,54,108,216,81,162,324,648,243,486,972,1944,729,1458,2916,5832,2187,4374,8748,17496] 16097249199 := moveUp g (by decide)
 exact stay okSeven g (by decide) (by decide)
theorem stage7x16 (A : Base 16 [1,2,4,8,16] 21000000) : Tower 7 Last 16 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=16) (f:=Last) ((rough16 g.base.cover pref16.2)) ?_
 have g : Stage 7 [1,2,4,8,16] 21000000 112 [1,2,4,8,16,7,14,28,56,112] 155556223 := moveUp g (by decide)
 have g := improve g pref112.1
 refine join (p:=7) (s:=112) (f:=Last) ((rough112 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16] 21000000 784 [1,2,4,8,16,7,14,28,56,112,49,98,196,392,784] 744386755 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x48 (A : Base 48 [1,2,4,8,16,3,6,12,24,48] 72000000) : Tower 7 Last 48 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=48) (f:=Last) ((rough48 g.base.cover pref48.2)) ?_
 have g : Stage 7 [1,2,4,8,16,3,6,12,24,48] 72000000 336 [1,2,4,8,16,3,6,12,24,48,7,14,28,56,112,21,42,84,168,336] 533335622 := moveUp g (by decide)
 have g := improve g pref336.1
 refine join (p:=7) (s:=336) (f:=Last) ((rough336 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,3,6,12,24,48] 72000000 2352 [1,2,4,8,16,3,6,12,24,48,7,14,28,56,112,21,42,84,168,336,49,98,196,392,784,147,294,588,1176,2352] 2605726681 := moveUp g (by decide)
 have g := improve g pref2352.1
 refine join (p:=7) (s:=2352) (f:=Last) ((rough2352 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,3,6,12,24,48] 72000000 16464 [1,2,4,8,16,3,6,12,24,48,7,14,28,56,112,21,42,84,168,336,49,98,196,392,784,147,294,588,1176,2352,343,686,1372,2744,5488,1029,2058,4116,8232,16464] 16155825267 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x144 (A : Base 144 [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144] 165326508) : Tower 7 Last 144 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=144) (f:=Last) ((rough144 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144] 165326508 1008 [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144,7,14,28,56,112,21,42,84,168,336,63,126,252,504,1008] 1224646054 := moveUp g (by decide)
 have g := improve g pref1008.1
 refine join (p:=7) (s:=1008) (f:=Last) ((rough1008 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144] 165326508 7056 [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144,7,14,28,56,112,21,42,84,168,336,63,126,252,504,1008,49,98,196,392,784,147,294,588,1176,2352,441,882,1764,3528,7056] 7316987735 := moveUp g (by decide)
 refine join (p:=7) (s:=7056) (f:=Last) ((rough7056 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144] 165326508 49392 [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144,7,14,28,56,112,21,42,84,168,336,63,126,252,504,1008,49,98,196,392,784,147,294,588,1176,2352,441,882,1764,3528,7056,343,686,1372,2744,5488,1029,2058,4116,8232,16464,3087,6174,12348,24696,49392] 47048480426 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x432 (A : Base 432 [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144,27,54,108,216,432] 492820078) : Tower 7 Last 432 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=432) (f:=Last) ((rough432 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144,27,54,108,216,432] 492820078 3024 [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144,27,54,108,216,432,7,14,28,56,112,21,42,84,168,336,63,126,252,504,1008,189,378,756,1512,3024] 3650534757 := moveUp g (by decide)
 have g := improve g pref3024.1
 refine join (p:=7) (s:=3024) (f:=Last) ((rough3024 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144,27,54,108,216,432] 492820078 21168 [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144,27,54,108,216,432,7,14,28,56,112,21,42,84,168,336,63,126,252,504,1008,189,378,756,1512,3024,49,98,196,392,784,147,294,588,1176,2352,441,882,1764,3528,7056,1323,2646,5292,10584,21168] 22017256284 := moveUp g (by decide)
 have g := improve g pref21168.1
 refine join (p:=7) (s:=21168) (f:=Last) ((rough21168 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144,27,54,108,216,432] 492820078 148176 [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144,27,54,108,216,432,7,14,28,56,112,21,42,84,168,336,63,126,252,504,1008,189,378,756,1512,3024,49,98,196,392,784,147,294,588,1176,2352,441,882,1764,3528,7056,1323,2646,5292,10584,21168,343,686,1372,2744,5488,1029,2058,4116,8232,16464,3087,6174,12348,24696,49392,9261,18522,37044,74088,148176] 137685144367 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x1296 (A : Base 1296 [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144,27,54,108,216,432,81,162,324,648,1296] 1369068525) : Tower 7 Last 1296 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=1296) (f:=Last) ((rough1296 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144,27,54,108,216,432,81,162,324,648,1296] 1369068525 9072 [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144,27,54,108,216,432,81,162,324,648,1296,7,14,28,56,112,21,42,84,168,336,63,126,252,504,1008,189,378,756,1512,3024,567,1134,2268,4536,9072] 10141291837 := moveUp g (by decide)
 have g := improve g pref9072.1
 refine join (p:=7) (s:=9072) (f:=Last) ((rough9072 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144,27,54,108,216,432,81,162,324,648,1296] 1369068525 63504 [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144,27,54,108,216,432,81,162,324,648,1296,7,14,28,56,112,21,42,84,168,336,63,126,252,504,1008,189,378,756,1512,3024,567,1134,2268,4536,9072,49,98,196,392,784,147,294,588,1176,2352,441,882,1764,3528,7056,1323,2646,5292,10584,21168,3969,7938,15876,31752,63504] 66325050235 := moveUp g (by decide)
 have g := improve g pref63504.1
 refine join (p:=7) (s:=63504) (f:=Last) ((rough63504 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144,27,54,108,216,432,81,162,324,648,1296] 1369068525 444528 [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144,27,54,108,216,432,81,162,324,648,1296,7,14,28,56,112,21,42,84,168,336,63,126,252,504,1008,189,378,756,1512,3024,567,1134,2268,4536,9072,49,98,196,392,784,147,294,588,1176,2352,441,882,1764,3528,7056,1323,2646,5292,10584,21168,3969,7938,15876,31752,63504,343,686,1372,2744,5488,1029,2058,4116,8232,16464,3087,6174,12348,24696,49392,9261,18522,37044,74088,148176,27783,55566,111132,222264,444528] 419014424216 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x3888 (A : Base 3888 [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144,27,54,108,216,432,81,162,324,648,1296,243,486,972,1944,3888] 3928141242) : Tower 7 Last 3888 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=3888) (f:=Last) ((rough3888 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144,27,54,108,216,432,81,162,324,648,1296,243,486,972,1944,3888] 3928141242 27216 [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144,27,54,108,216,432,81,162,324,648,1296,243,486,972,1944,3888,7,14,28,56,112,21,42,84,168,336,63,126,252,504,1008,189,378,756,1512,3024,567,1134,2268,4536,9072,1701,3402,6804,13608,27216] 29097467354 := moveUp g (by decide)
 have g := improve g pref27216.1
 refine join (p:=7) (s:=27216) (f:=Last) ((rough27216 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144,27,54,108,216,432,81,162,324,648,1296,243,486,972,1944,3888] 3928141242 190512 [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144,27,54,108,216,432,81,162,324,648,1296,243,486,972,1944,3888,7,14,28,56,112,21,42,84,168,336,63,126,252,504,1008,189,378,756,1512,3024,567,1134,2268,4536,9072,1701,3402,6804,13608,27216,49,98,196,392,784,147,294,588,1176,2352,441,882,1764,3528,7056,1323,2646,5292,10584,21168,3969,7938,15876,31752,63504,11907,23814,47628,95256,190512] 184482446333 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x11664 (A : Base 11664 [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144,27,54,108,216,432,81,162,324,648,1296,243,486,972,1944,3888,729,1458,2916,5832,11664] 11016519117) : Tower 7 Last 11664 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=11664) (f:=Last) ((okLast g.base (by decide))) ?_
 have g : Stage 7 [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144,27,54,108,216,432,81,162,324,648,1296,243,486,972,1944,3888,729,1458,2916,5832,11664] 11016519117 81648 [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144,27,54,108,216,432,81,162,324,648,1296,243,486,972,1944,3888,729,1458,2916,5832,11664,7,14,28,56,112,21,42,84,168,336,63,126,252,504,1008,189,378,756,1512,3024,567,1134,2268,4536,9072,1701,3402,6804,13608,27216,5103,10206,20412,40824,81648] 81604195372 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage3x16 (A : Base 16 [1,2,4,8,16] 21000000) : Tower 3 (Tower 7 Last) 16 := by
 have g := start A isPrime_3
 refine join (p:=3) (s:=16) (f:=(Tower 7 Last)) (stage7x16 g.base) ?_
 have g : Stage 3 [1,2,4,8,16] 21000000 48 [1,2,4,8,16,3,6,12,24,48] 80931234 := moveUp g (by decide)
 have g := improve g pref48.1
 refine join (p:=3) (s:=48) (f:=(Tower 7 Last)) (stage7x48 g.base) ?_
 have g : Stage 3 [1,2,4,8,16] 21000000 144 [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144] 226478517 := moveUp g (by decide)
 have g := improve g pref144.1
 refine join (p:=3) (s:=144) (f:=(Tower 7 Last)) (stage7x144 g.base) ?_
 have g : Stage 3 [1,2,4,8,16] 21000000 432 [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144,27,54,108,216,432] 492820078 := moveUp g (by decide)
 refine join (p:=3) (s:=432) (f:=(Tower 7 Last)) (stage7x432 g.base) ?_
 have g : Stage 3 [1,2,4,8,16] 21000000 1296 [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144,27,54,108,216,432,81,162,324,648,1296] 1427443591 := moveUp g (by decide)
 have g := improve g pref1296.1
 refine join (p:=3) (s:=1296) (f:=(Tower 7 Last)) (stage7x1296 g.base) ?_
 have g : Stage 3 [1,2,4,8,16] 21000000 3888 [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144,27,54,108,216,432,81,162,324,648,1296,243,486,972,1944,3888] 3928141242 := moveUp g (by decide)
 refine join (p:=3) (s:=3888) (f:=(Tower 7 Last)) (stage7x3888 g.base) ?_
 have g : Stage 3 [1,2,4,8,16] 21000000 11664 [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144,27,54,108,216,432,81,162,324,648,1296,243,486,972,1944,3888,729,1458,2916,5832,11664] 11231397704 := moveUp g (by decide)
 have g := improve g pref11664.1
 refine join (p:=3) (s:=11664) (f:=(Tower 7 Last)) (stage7x11664 g.base) ?_
 have g : Stage 3 [1,2,4,8,16] 21000000 34992 [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144,27,54,108,216,432,81,162,324,648,1296,243,486,972,1944,3888,729,1458,2916,5832,11664,2187,4374,8748,17496,34992] 31460694503 := moveUp g (by decide)
 exact stay okSeven g (by decide) (by decide)
theorem stage7x32 (A : Base 32 [1,2,4,8,16,32] 36792172) : Tower 7 Last 32 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=32) (f:=Last) ((rough32 g.base.cover pref32.2)) ?_
 have g : Stage 7 [1,2,4,8,16,32] 36792172 224 [1,2,4,8,16,32,7,14,28,56,112,224] 272535777 := moveUp g (by decide)
 have g := improve g pref224.1
 refine join (p:=7) (s:=224) (f:=Last) ((rough224 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32] 36792172 1568 [1,2,4,8,16,32,7,14,28,56,112,224,49,98,196,392,784,1568] 1475794708 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x96 (A : Base 96 [1,2,4,8,16,32,3,6,12,24,48,96] 132000000) : Tower 7 Last 96 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=96) (f:=Last) ((rough96 g.base.cover pref96.2)) ?_
 have g : Stage 7 [1,2,4,8,16,32,3,6,12,24,48,96] 132000000 672 [1,2,4,8,16,32,3,6,12,24,48,96,7,14,28,56,112,224,21,42,84,168,336,672] 977781973 := moveUp g (by decide)
 have g := improve g pref672.1
 refine join (p:=7) (s:=672) (f:=Last) ((rough672 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,3,6,12,24,48,96] 132000000 4704 [1,2,4,8,16,32,3,6,12,24,48,96,7,14,28,56,112,224,21,42,84,168,336,672,49,98,196,392,784,1568,147,294,588,1176,2352,4704] 5239058673 := moveUp g (by decide)
 have g := improve g pref4704.1
 refine join (p:=7) (s:=4704) (f:=Last) ((rough4704 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,3,6,12,24,48,96] 132000000 32928 [1,2,4,8,16,32,3,6,12,24,48,96,7,14,28,56,112,224,21,42,84,168,336,672,49,98,196,392,784,1568,147,294,588,1176,2352,4704,343,686,1372,2744,5488,10976,1029,2058,4116,8232,16464,32928] 33530908148 := moveUp g (by decide)
 have g := improve g pref32928.1
 exact stay okLast g (by decide) (by decide)
theorem stage7x288 (A : Base 288 [1,2,4,8,16,32,3,6,12,24,48,96,9,18,36,72,144,288] 331932446) : Tower 7 Last 288 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=288) (f:=Last) ((rough288 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,3,6,12,24,48,96,9,18,36,72,144,288] 331932446 2016 [1,2,4,8,16,32,3,6,12,24,48,96,9,18,36,72,144,288,7,14,28,56,112,224,21,42,84,168,336,672,63,126,252,504,1008,2016] 2458769407 := moveUp g (by decide)
 have g := improve g pref2016.1
 refine join (p:=7) (s:=2016) (f:=Last) ((rough2016 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,3,6,12,24,48,96,9,18,36,72,144,288] 331932446 14112 [1,2,4,8,16,32,3,6,12,24,48,96,9,18,36,72,144,288,7,14,28,56,112,224,21,42,84,168,336,672,63,126,252,504,1008,2016,49,98,196,392,784,1568,147,294,588,1176,2352,4704,441,882,1764,3528,7056,14112] 14732013478 := moveUp g (by decide)
 have g := improve g pref14112.1
 refine join (p:=7) (s:=14112) (f:=Last) ((rough14112 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,3,6,12,24,48,96,9,18,36,72,144,288] 331932446 98784 [1,2,4,8,16,32,3,6,12,24,48,96,9,18,36,72,144,288,7,14,28,56,112,224,21,42,84,168,336,672,63,126,252,504,1008,2016,49,98,196,392,784,1568,147,294,588,1176,2352,4704,441,882,1764,3528,7056,14112,343,686,1372,2744,5488,10976,1029,2058,4116,8232,16464,32928,3087,6174,12348,24696,49392,98784] 91193856296 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x864 (A : Base 864 [1,2,4,8,16,32,3,6,12,24,48,96,9,18,36,72,144,288,27,54,108,216,432,864] 983997039) : Tower 7 Last 864 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=864) (f:=Last) ((rough864 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,3,6,12,24,48,96,9,18,36,72,144,288,27,54,108,216,432,864] 983997039 6048 [1,2,4,8,16,32,3,6,12,24,48,96,9,18,36,72,144,288,27,54,108,216,432,864,7,14,28,56,112,224,21,42,84,168,336,672,63,126,252,504,1008,2016,189,378,756,1512,3024,6048] 7288898224 := moveUp g (by decide)
 have g := improve g pref6048.1
 refine join (p:=7) (s:=6048) (f:=Last) ((rough6048 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,3,6,12,24,48,96,9,18,36,72,144,288,27,54,108,216,432,864] 983997039 42336 [1,2,4,8,16,32,3,6,12,24,48,96,9,18,36,72,144,288,27,54,108,216,432,864,7,14,28,56,112,224,21,42,84,168,336,672,63,126,252,504,1008,2016,189,378,756,1512,3024,6048,49,98,196,392,784,1568,147,294,588,1176,2352,4704,441,882,1764,3528,7056,14112,1323,2646,5292,10584,21168,42336] 45463195173 := moveUp g (by decide)
 have g := improve g pref42336.1
 refine join (p:=7) (s:=42336) (f:=Last) ((rough42336 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,3,6,12,24,48,96,9,18,36,72,144,288,27,54,108,216,432,864] 983997039 296352 [1,2,4,8,16,32,3,6,12,24,48,96,9,18,36,72,144,288,27,54,108,216,432,864,7,14,28,56,112,224,21,42,84,168,336,672,63,126,252,504,1008,2016,189,378,756,1512,3024,6048,49,98,196,392,784,1568,147,294,588,1176,2352,4704,441,882,1764,3528,7056,14112,1323,2646,5292,10584,21168,42336,343,686,1372,2744,5488,10976,1029,2058,4116,8232,16464,32928,3087,6174,12348,24696,49392,98784,9261,18522,37044,74088,148176,296352] 288831784937 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x2592 (A : Base 2592 [1,2,4,8,16,32,3,6,12,24,48,96,9,18,36,72,144,288,27,54,108,216,432,864,81,162,324,648,1296,2592] 2744656295) : Tower 7 Last 2592 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=2592) (f:=Last) ((rough2592 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,3,6,12,24,48,96,9,18,36,72,144,288,27,54,108,216,432,864,81,162,324,648,1296,2592] 2744656295 18144 [1,2,4,8,16,32,3,6,12,24,48,96,9,18,36,72,144,288,27,54,108,216,432,864,81,162,324,648,1296,2592,7,14,28,56,112,224,21,42,84,168,336,672,63,126,252,504,1008,2016,189,378,756,1512,3024,6048,567,1134,2268,4536,9072,18144] 20330874585 := moveUp g (by decide)
 have g := improve g pref18144.1
 refine join (p:=7) (s:=18144) (f:=Last) ((rough18144 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,3,6,12,24,48,96,9,18,36,72,144,288,27,54,108,216,432,864,81,162,324,648,1296,2592] 2744656295 127008 [1,2,4,8,16,32,3,6,12,24,48,96,9,18,36,72,144,288,27,54,108,216,432,864,81,162,324,648,1296,2592,7,14,28,56,112,224,21,42,84,168,336,672,63,126,252,504,1008,2016,189,378,756,1512,3024,6048,567,1134,2268,4536,9072,18144,49,98,196,392,784,1568,147,294,588,1176,2352,4704,441,882,1764,3528,7056,14112,1323,2646,5292,10584,21168,42336,3969,7938,15876,31752,63504,127008] 124119750409 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x7776 (A : Base 7776 [1,2,4,8,16,32,3,6,12,24,48,96,9,18,36,72,144,288,27,54,108,216,432,864,81,162,324,648,1296,2592,243,486,972,1944,3888,7776] 7869679722) : Tower 7 Last 7776 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=7776) (f:=Last) ((rough7776 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,3,6,12,24,48,96,9,18,36,72,144,288,27,54,108,216,432,864,81,162,324,648,1296,2592,243,486,972,1944,3888,7776] 7869679722 54432 [1,2,4,8,16,32,3,6,12,24,48,96,9,18,36,72,144,288,27,54,108,216,432,864,81,162,324,648,1296,2592,243,486,972,1944,3888,7776,7,14,28,56,112,224,21,42,84,168,336,672,63,126,252,504,1008,2016,189,378,756,1512,3024,6048,567,1134,2268,4536,9072,18144,1701,3402,6804,13608,27216,54432] 58294173934 := moveUp g (by decide)
 refine join (p:=7) (s:=54432) (f:=Last) ((rough54432 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,3,6,12,24,48,96,9,18,36,72,144,288,27,54,108,216,432,864,81,162,324,648,1296,2592,243,486,972,1944,3888,7776] 7869679722 381024 [1,2,4,8,16,32,3,6,12,24,48,96,9,18,36,72,144,288,27,54,108,216,432,864,81,162,324,648,1296,2592,243,486,972,1944,3888,7776,7,14,28,56,112,224,21,42,84,168,336,672,63,126,252,504,1008,2016,189,378,756,1512,3024,6048,567,1134,2268,4536,9072,18144,1701,3402,6804,13608,27216,54432,49,98,196,392,784,1568,147,294,588,1176,2352,4704,441,882,1764,3528,7056,14112,1323,2646,5292,10584,21168,42336,3969,7938,15876,31752,63504,127008,11907,23814,47628,95256,190512,381024] 381386053949 := moveUp g (by decide)
 have g := improve g pref381024.1
 exact stay okLast g (by decide) (by decide)
theorem stage7x23328 (A : Base 23328 [1,2,4,8,16,32,3,6,12,24,48,96,9,18,36,72,144,288,27,54,108,216,432,864,81,162,324,648,1296,2592,243,486,972,1944,3888,7776,729,1458,2916,5832,11664,23328] 22377453498) : Tower 7 Last 23328 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=23328) (f:=Last) ((okLast g.base (by decide))) ?_
 have g : Stage 7 [1,2,4,8,16,32,3,6,12,24,48,96,9,18,36,72,144,288,27,54,108,216,432,864,81,162,324,648,1296,2592,243,486,972,1944,3888,7776,729,1458,2916,5832,11664,23328] 22377453498 163296 [1,2,4,8,16,32,3,6,12,24,48,96,9,18,36,72,144,288,27,54,108,216,432,864,81,162,324,648,1296,2592,243,486,972,1944,3888,7776,729,1458,2916,5832,11664,23328,7,14,28,56,112,224,21,42,84,168,336,672,63,126,252,504,1008,2016,189,378,756,1512,3024,6048,567,1134,2268,4536,9072,18144,1701,3402,6804,13608,27216,54432,5103,10206,20412,40824,81648,163296] 165759625866 := moveUp g (by decide)
 have g := improve g pref163296.1
 exact stay okLast g (by decide) (by decide)
theorem stage3x32 (A : Base 32 [1,2,4,8,16,32] 36792172) : Tower 3 (Tower 7 Last) 32 := by
 have g := start A isPrime_3
 refine join (p:=3) (s:=32) (f:=(Tower 7 Last)) (stage7x32 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32] 36792172 96 [1,2,4,8,16,32,3,6,12,24,48,96] 141792185 := moveUp g (by decide)
 have g := improve g pref96.1
 refine join (p:=3) (s:=96) (f:=(Tower 7 Last)) (stage7x96 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32] 36792172 288 [1,2,4,8,16,32,3,6,12,24,48,96,9,18,36,72,144,288] 413502786 := moveUp g (by decide)
 have g := improve g pref288.1
 refine join (p:=3) (s:=288) (f:=(Tower 7 Last)) (stage7x288 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32] 36792172 864 [1,2,4,8,16,32,3,6,12,24,48,96,9,18,36,72,144,288,27,54,108,216,432,864] 984083652 := moveUp g (by decide)
 have g := improve g pref864.1
 refine join (p:=3) (s:=864) (f:=(Tower 7 Last)) (stage7x864 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32] 36792172 2592 [1,2,4,8,16,32,3,6,12,24,48,96,9,18,36,72,144,288,27,54,108,216,432,864,81,162,324,648,1296,2592] 2844990113 := moveUp g (by decide)
 have g := improve g pref2592.1
 refine join (p:=3) (s:=2592) (f:=(Tower 7 Last)) (stage7x2592 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32] 36792172 7776 [1,2,4,8,16,32,3,6,12,24,48,96,9,18,36,72,144,288,27,54,108,216,432,864,81,162,324,648,1296,2592,243,486,972,1944,3888,7776] 7869679722 := moveUp g (by decide)
 refine join (p:=3) (s:=7776) (f:=(Tower 7 Last)) (stage7x7776 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32] 36792172 23328 [1,2,4,8,16,32,3,6,12,24,48,96,9,18,36,72,144,288,27,54,108,216,432,864,81,162,324,648,1296,2592,243,486,972,1944,3888,7776,729,1458,2916,5832,11664,23328] 22495821533 := moveUp g (by decide)
 have g := improve g pref23328.1
 refine join (p:=3) (s:=23328) (f:=(Tower 7 Last)) (stage7x23328 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32] 36792172 69984 [1,2,4,8,16,32,3,6,12,24,48,96,9,18,36,72,144,288,27,54,108,216,432,864,81,162,324,648,1296,2592,243,486,972,1944,3888,7776,729,1458,2916,5832,11664,23328,2187,4374,8748,17496,34992,69984] 63899096976 := moveUp g (by decide)
 exact stay okSeven g (by decide) (by decide)
theorem stage7x64 (A : Base 64 [1,2,4,8,16,32,64] 67314203) : Tower 7 Last 64 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=64) (f:=Last) ((rough64 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64] 67314203 448 [1,2,4,8,16,32,64,7,14,28,56,112,224,448] 498625865 := moveUp g (by decide)
 have g := improve g pref448.1
 exact stay okLast g (by decide) (by decide)
theorem stage7x192 (A : Base 192 [1,2,4,8,16,32,64,3,6,12,24,48,96,192] 215812696) : Tower 7 Last 192 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=192) (f:=Last) ((rough192 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,3,6,12,24,48,96,192] 215812696 1344 [1,2,4,8,16,32,64,3,6,12,24,48,96,192,7,14,28,56,112,224,448,21,42,84,168,336,672,1344] 1598619421 := moveUp g (by decide)
 have g := improve g pref1344.1
 refine join (p:=7) (s:=1344) (f:=Last) ((rough1344 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,3,6,12,24,48,96,192] 215812696 9408 [1,2,4,8,16,32,64,3,6,12,24,48,96,192,7,14,28,56,112,224,448,21,42,84,168,336,672,1344,49,98,196,392,784,1568,3136,147,294,588,1176,2352,4704,9408] 9477128650 := moveUp g (by decide)
 refine join (p:=7) (s:=9408) (f:=Last) ((rough9408 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,3,6,12,24,48,96,192] 215812696 65856 [1,2,4,8,16,32,64,3,6,12,24,48,96,192,7,14,28,56,112,224,448,21,42,84,168,336,672,1344,49,98,196,392,784,1568,3136,147,294,588,1176,2352,4704,9408,343,686,1372,2744,5488,10976,21952,1029,2058,4116,8232,16464,32928,65856] 60939938154 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x576 (A : Base 576 [1,2,4,8,16,32,64,3,6,12,24,48,96,192,9,18,36,72,144,288,576] 683215212) : Tower 7 Last 576 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=576) (f:=Last) ((rough576 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,3,6,12,24,48,96,192,9,18,36,72,144,288,576] 683215212 4032 [1,2,4,8,16,32,64,3,6,12,24,48,96,192,9,18,36,72,144,288,576,7,14,28,56,112,224,448,21,42,84,168,336,672,1344,63,126,252,504,1008,2016,4032] 5060875133 := moveUp g (by decide)
 have g := improve g pref4032.1
 refine join (p:=7) (s:=4032) (f:=Last) ((rough4032 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,3,6,12,24,48,96,192,9,18,36,72,144,288,576] 683215212 28224 [1,2,4,8,16,32,64,3,6,12,24,48,96,192,9,18,36,72,144,288,576,7,14,28,56,112,224,448,21,42,84,168,336,672,1344,63,126,252,504,1008,2016,4032,49,98,196,392,784,1568,3136,147,294,588,1176,2352,4704,9408,441,882,1764,3528,7056,14112,28224] 30091155899 := moveUp g (by decide)
 have g := improve g pref28224.1
 refine join (p:=7) (s:=28224) (f:=Last) ((rough28224 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,3,6,12,24,48,96,192,9,18,36,72,144,288,576] 683215212 197568 [1,2,4,8,16,32,64,3,6,12,24,48,96,192,9,18,36,72,144,288,576,7,14,28,56,112,224,448,21,42,84,168,336,672,1344,63,126,252,504,1008,2016,4032,49,98,196,392,784,1568,3136,147,294,588,1176,2352,4704,9408,441,882,1764,3528,7056,14112,28224,343,686,1372,2744,5488,10976,21952,1029,2058,4116,8232,16464,32928,65856,3087,6174,12348,24696,49392,98784,197568] 185824896713 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x1728 (A : Base 1728 [1,2,4,8,16,32,64,3,6,12,24,48,96,192,9,18,36,72,144,288,576,27,54,108,216,432,864,1728] 1822553048) : Tower 7 Last 1728 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=1728) (f:=Last) ((rough1728 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,3,6,12,24,48,96,192,9,18,36,72,144,288,576,27,54,108,216,432,864,1728] 1822553048 12096 [1,2,4,8,16,32,64,3,6,12,24,48,96,192,9,18,36,72,144,288,576,27,54,108,216,432,864,1728,7,14,28,56,112,224,448,21,42,84,168,336,672,1344,63,126,252,504,1008,2016,4032,189,378,756,1512,3024,6048,12096] 13500450862 := moveUp g (by decide)
 have g := improve g pref12096.1
 refine join (p:=7) (s:=12096) (f:=Last) ((rough12096 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,3,6,12,24,48,96,192,9,18,36,72,144,288,576,27,54,108,216,432,864,1728] 1822553048 84672 [1,2,4,8,16,32,64,3,6,12,24,48,96,192,9,18,36,72,144,288,576,27,54,108,216,432,864,1728,7,14,28,56,112,224,448,21,42,84,168,336,672,1344,63,126,252,504,1008,2016,4032,189,378,756,1512,3024,6048,12096,49,98,196,392,784,1568,3136,147,294,588,1176,2352,4704,9408,441,882,1764,3528,7056,14112,28224,1323,2646,5292,10584,21168,42336,84672] 80316009349 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x5184 (A : Base 5184 [1,2,4,8,16,32,64,3,6,12,24,48,96,192,9,18,36,72,144,288,576,27,54,108,216,432,864,1728,81,162,324,648,1296,2592,5184] 5268640542) : Tower 7 Last 5184 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=5184) (f:=Last) ((rough5184 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,3,6,12,24,48,96,192,9,18,36,72,144,288,576,27,54,108,216,432,864,1728,81,162,324,648,1296,2592,5184] 5268640542 36288 [1,2,4,8,16,32,64,3,6,12,24,48,96,192,9,18,36,72,144,288,576,27,54,108,216,432,864,1728,81,162,324,648,1296,2592,5184,7,14,28,56,112,224,448,21,42,84,168,336,672,1344,63,126,252,504,1008,2016,4032,189,378,756,1512,3024,6048,12096,567,1134,2268,4536,9072,18144,36288] 39027134394 := moveUp g (by decide)
 have g := improve g pref36288.1
 refine join (p:=7) (s:=36288) (f:=Last) ((rough36288 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,3,6,12,24,48,96,192,9,18,36,72,144,288,576,27,54,108,216,432,864,1728,81,162,324,648,1296,2592,5184] 5268640542 254016 [1,2,4,8,16,32,64,3,6,12,24,48,96,192,9,18,36,72,144,288,576,27,54,108,216,432,864,1728,81,162,324,648,1296,2592,5184,7,14,28,56,112,224,448,21,42,84,168,336,672,1344,63,126,252,504,1008,2016,4032,189,378,756,1512,3024,6048,12096,567,1134,2268,4536,9072,18144,36288,49,98,196,392,784,1568,3136,147,294,588,1176,2352,4704,9408,441,882,1764,3528,7056,14112,28224,1323,2646,5292,10584,21168,42336,84672,3969,7938,15876,31752,63504,127008,254016] 247962008547 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x15552 (A : Base 15552 [1,2,4,8,16,32,64,3,6,12,24,48,96,192,9,18,36,72,144,288,576,27,54,108,216,432,864,1728,81,162,324,648,1296,2592,5184,243,486,972,1944,3888,7776,15552] 14765458571) : Tower 7 Last 15552 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=15552) (f:=Last) ((okLast g.base (by decide))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,3,6,12,24,48,96,192,9,18,36,72,144,288,576,27,54,108,216,432,864,1728,81,162,324,648,1296,2592,5184,243,486,972,1944,3888,7776,15552] 14765458571 108864 [1,2,4,8,16,32,64,3,6,12,24,48,96,192,9,18,36,72,144,288,576,27,54,108,216,432,864,1728,81,162,324,648,1296,2592,5184,243,486,972,1944,3888,7776,15552,7,14,28,56,112,224,448,21,42,84,168,336,672,1344,63,126,252,504,1008,2016,4032,189,378,756,1512,3024,6048,12096,567,1134,2268,4536,9072,18144,36288,1701,3402,6804,13608,27216,54432,108864] 109374236380 := moveUp g (by decide)
 have g := improve g pref108864.1
 exact stay okLast g (by decide) (by decide)
theorem stage3x64 (A : Base 64 [1,2,4,8,16,32,64] 67314203) : Tower 3 (Tower 7 Last) 64 := by
 have g := start A isPrime_3
 refine join (p:=3) (s:=64) (f:=(Tower 7 Last)) (stage7x64 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64] 67314203 192 [1,2,4,8,16,32,64,3,6,12,24,48,96,192] 259420072 := moveUp g (by decide)
 have g := improve g pref192.1
 refine join (p:=3) (s:=192) (f:=(Tower 7 Last)) (stage7x192 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64] 67314203 576 [1,2,4,8,16,32,64,3,6,12,24,48,96,192,9,18,36,72,144,288,576] 683215212 := moveUp g (by decide)
 refine join (p:=3) (s:=576) (f:=(Tower 7 Last)) (stage7x576 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64] 67314203 1728 [1,2,4,8,16,32,64,3,6,12,24,48,96,192,9,18,36,72,144,288,576,27,54,108,216,432,864,1728] 2017120428 := moveUp g (by decide)
 have g := improve g pref1728.1
 refine join (p:=3) (s:=1728) (f:=(Tower 7 Last)) (stage7x1728 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64] 67314203 5184 [1,2,4,8,16,32,64,3,6,12,24,48,96,192,9,18,36,72,144,288,576,27,54,108,216,432,864,1728,81,162,324,648,1296,2592,5184] 5268640542 := moveUp g (by decide)
 refine join (p:=3) (s:=5184) (f:=(Tower 7 Last)) (stage7x5184 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64] 67314203 15552 [1,2,4,8,16,32,64,3,6,12,24,48,96,192,9,18,36,72,144,288,576,27,54,108,216,432,864,1728,81,162,324,648,1296,2592,5184,243,486,972,1944,3888,7776,15552] 15103320344 := moveUp g (by decide)
 have g := improve g pref15552.1
 refine join (p:=3) (s:=15552) (f:=(Tower 7 Last)) (stage7x15552 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64] 67314203 46656 [1,2,4,8,16,32,64,3,6,12,24,48,96,192,9,18,36,72,144,288,576,27,54,108,216,432,864,1728,81,162,324,648,1296,2592,5184,243,486,972,1944,3888,7776,15552,729,1458,2916,5832,11664,23328,46656] 42205988111 := moveUp g (by decide)
 exact stay okSeven g (by decide) (by decide)
theorem stage7x128 (A : Base 128 [1,2,4,8,16,32,64,128] 126115812) : Tower 7 Last 128 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=128) (f:=Last) ((okLast g.base (by decide))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128] 126115812 896 [1,2,4,8,16,32,64,128,7,14,28,56,112,224,448,896] 934195208 := moveUp g (by decide)
 have g := improve g pref896.1
 exact stay okLast g (by decide) (by decide)
theorem stage7x384 (A : Base 384 [1,2,4,8,16,32,64,128,3,6,12,24,48,96,192,384] 431016866) : Tower 7 Last 384 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=384) (f:=Last) ((rough384 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,3,6,12,24,48,96,192,384] 431016866 2688 [1,2,4,8,16,32,64,128,3,6,12,24,48,96,192,384,7,14,28,56,112,224,448,896,21,42,84,168,336,672,1344,2688] 3192731222 := moveUp g (by decide)
 have g := improve g pref2688.1
 refine join (p:=7) (s:=2688) (f:=Last) ((rough2688 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,3,6,12,24,48,96,192,384] 431016866 18816 [1,2,4,8,16,32,64,128,3,6,12,24,48,96,192,384,7,14,28,56,112,224,448,896,21,42,84,168,336,672,1344,2688,49,98,196,392,784,1568,3136,6272,147,294,588,1176,2352,4704,9408,18816] 19129109408 := moveUp g (by decide)
 have g := improve g pref18816.1
 exact stay okLast g (by decide) (by decide)
theorem stage7x1152 (A : Base 1152 [1,2,4,8,16,32,64,128,3,6,12,24,48,96,192,384,9,18,36,72,144,288,576,1152] 1217882508) : Tower 7 Last 1152 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=1152) (f:=Last) ((rough1152 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,3,6,12,24,48,96,192,384,9,18,36,72,144,288,576,1152] 1217882508 8064 [1,2,4,8,16,32,64,128,3,6,12,24,48,96,192,384,9,18,36,72,144,288,576,1152,7,14,28,56,112,224,448,896,21,42,84,168,336,672,1344,2688,63,126,252,504,1008,2016,4032,8064] 9021390611 := moveUp g (by decide)
 have g := improve g pref8064.1
 refine join (p:=7) (s:=8064) (f:=Last) ((rough8064 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,3,6,12,24,48,96,192,384,9,18,36,72,144,288,576,1152] 1217882508 56448 [1,2,4,8,16,32,64,128,3,6,12,24,48,96,192,384,9,18,36,72,144,288,576,1152,7,14,28,56,112,224,448,896,21,42,84,168,336,672,1344,2688,63,126,252,504,1008,2016,4032,8064,49,98,196,392,784,1568,3136,6272,147,294,588,1176,2352,4704,9408,18816,441,882,1764,3528,7056,14112,28224,56448] 57974182171 := moveUp g (by decide)
 refine join (p:=7) (s:=56448) (f:=Last) ((rough56448 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,3,6,12,24,48,96,192,384,9,18,36,72,144,288,576,1152] 1217882508 395136 [1,2,4,8,16,32,64,128,3,6,12,24,48,96,192,384,9,18,36,72,144,288,576,1152,7,14,28,56,112,224,448,896,21,42,84,168,336,672,1344,2688,63,126,252,504,1008,2016,4032,8064,49,98,196,392,784,1568,3136,6272,147,294,588,1176,2352,4704,9408,18816,441,882,1764,3528,7056,14112,28224,56448,343,686,1372,2744,5488,10976,21952,43904,1029,2058,4116,8232,16464,32928,65856,131712,3087,6174,12348,24696,49392,98784,197568,395136] 372683928974 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x3456 (A : Base 3456 [1,2,4,8,16,32,64,128,3,6,12,24,48,96,192,384,9,18,36,72,144,288,576,1152,27,54,108,216,432,864,1728,3456] 3601792075) : Tower 7 Last 3456 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=3456) (f:=Last) ((rough3456 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,3,6,12,24,48,96,192,384,9,18,36,72,144,288,576,1152,27,54,108,216,432,864,1728,3456] 3601792075 24192 [1,2,4,8,16,32,64,128,3,6,12,24,48,96,192,384,9,18,36,72,144,288,576,1152,27,54,108,216,432,864,1728,3456,7,14,28,56,112,224,448,896,21,42,84,168,336,672,1344,2688,63,126,252,504,1008,2016,4032,8064,189,378,756,1512,3024,6048,12096,24192] 26680055747 := moveUp g (by decide)
 have g := improve g pref24192.1
 refine join (p:=7) (s:=24192) (f:=Last) ((rough24192 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,3,6,12,24,48,96,192,384,9,18,36,72,144,288,576,1152,27,54,108,216,432,864,1728,3456] 3601792075 169344 [1,2,4,8,16,32,64,128,3,6,12,24,48,96,192,384,9,18,36,72,144,288,576,1152,27,54,108,216,432,864,1728,3456,7,14,28,56,112,224,448,896,21,42,84,168,336,672,1344,2688,63,126,252,504,1008,2016,4032,8064,189,378,756,1512,3024,6048,12096,24192,49,98,196,392,784,1568,3136,6272,147,294,588,1176,2352,4704,9408,18816,441,882,1764,3528,7056,14112,28224,56448,1323,2646,5292,10584,21168,42336,84672,169344] 159979039843 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x10368 (A : Base 10368 [1,2,4,8,16,32,64,128,3,6,12,24,48,96,192,384,9,18,36,72,144,288,576,1152,27,54,108,216,432,864,1728,3456,81,162,324,648,1296,2592,5184,10368] 9953497511) : Tower 7 Last 10368 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=10368) (f:=Last) ((okLast g.base (by decide))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,3,6,12,24,48,96,192,384,9,18,36,72,144,288,576,1152,27,54,108,216,432,864,1728,3456,81,162,324,648,1296,2592,5184,10368] 9953497511 72576 [1,2,4,8,16,32,64,128,3,6,12,24,48,96,192,384,9,18,36,72,144,288,576,1152,27,54,108,216,432,864,1728,3456,81,162,324,648,1296,2592,5184,10368,7,14,28,56,112,224,448,896,21,42,84,168,336,672,1344,2688,63,126,252,504,1008,2016,4032,8064,189,378,756,1512,3024,6048,12096,24192,567,1134,2268,4536,9072,18144,36288,72576] 73729927475 := moveUp g (by decide)
 refine join (p:=7) (s:=72576) (f:=Last) ((rough72576 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,3,6,12,24,48,96,192,384,9,18,36,72,144,288,576,1152,27,54,108,216,432,864,1728,3456,81,162,324,648,1296,2592,5184,10368] 9953497511 508032 [1,2,4,8,16,32,64,128,3,6,12,24,48,96,192,384,9,18,36,72,144,288,576,1152,27,54,108,216,432,864,1728,3456,81,162,324,648,1296,2592,5184,10368,7,14,28,56,112,224,448,896,21,42,84,168,336,672,1344,2688,63,126,252,504,1008,2016,4032,8064,189,378,756,1512,3024,6048,12096,24192,567,1134,2268,4536,9072,18144,36288,72576,49,98,196,392,784,1568,3136,6272,147,294,588,1176,2352,4704,9408,18816,441,882,1764,3528,7056,14112,28224,56448,1323,2646,5292,10584,21168,42336,84672,169344,3969,7938,15876,31752,63504,127008,254016,508032] 482373523801 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage3x128 (A : Base 128 [1,2,4,8,16,32,64,128] 126115812) : Tower 3 (Tower 7 Last) 128 := by
 have g := start A isPrime_3
 refine join (p:=3) (s:=128) (f:=(Tower 7 Last)) (stage7x128 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64,128] 126115812 384 [1,2,4,8,16,32,64,128,3,6,12,24,48,96,192,384] 486033728 := moveUp g (by decide)
 have g := improve g pref384.1
 refine join (p:=3) (s:=384) (f:=(Tower 7 Last)) (stage7x384 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64,128] 126115812 1152 [1,2,4,8,16,32,64,128,3,6,12,24,48,96,192,384,9,18,36,72,144,288,576,1152] 1356181176 := moveUp g (by decide)
 have g := improve g pref1152.1
 refine join (p:=3) (s:=1152) (f:=(Tower 7 Last)) (stage7x1152 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64,128] 126115812 3456 [1,2,4,8,16,32,64,128,3,6,12,24,48,96,192,384,9,18,36,72,144,288,576,1152,27,54,108,216,432,864,1728,3456] 3601792075 := moveUp g (by decide)
 refine join (p:=3) (s:=3456) (f:=(Tower 7 Last)) (stage7x3456 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64,128] 126115812 10368 [1,2,4,8,16,32,64,128,3,6,12,24,48,96,192,384,9,18,36,72,144,288,576,1152,27,54,108,216,432,864,1728,3456,81,162,324,648,1296,2592,5184,10368] 10405155979 := moveUp g (by decide)
 have g := improve g pref10368.1
 refine join (p:=3) (s:=10368) (f:=(Tower 7 Last)) (stage7x10368 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64,128] 126115812 31104 [1,2,4,8,16,32,64,128,3,6,12,24,48,96,192,384,9,18,36,72,144,288,576,1152,27,54,108,216,432,864,1728,3456,81,162,324,648,1296,2592,5184,10368,243,486,972,1944,3888,7776,15552,31104] 28532086669 := moveUp g (by decide)
 exact stay okSeven g (by decide) (by decide)
theorem stage7x256 (A : Base 256 [1,2,4,8,16,32,64,128,256] 244693230) : Tower 7 Last 256 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=256) (f:=Last) ((okLast g.base (by decide))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,256] 244693230 1792 [1,2,4,8,16,32,64,128,256,7,14,28,56,112,224,448,896,1792] 1812550220 := moveUp g (by decide)
 have g := improve g pref1792.1
 exact stay okLast g (by decide) (by decide)
theorem stage7x768 (A : Base 768 [1,2,4,8,16,32,64,128,256,3,6,12,24,48,96,192,384,768] 867332339) : Tower 7 Last 768 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=768) (f:=Last) ((rough768 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,256,3,6,12,24,48,96,192,384,768] 867332339 5376 [1,2,4,8,16,32,64,128,256,3,6,12,24,48,96,192,384,768,7,14,28,56,112,224,448,896,1792,21,42,84,168,336,672,1344,2688,5376] 6424711553 := moveUp g (by decide)
 have g := improve g pref5376.1
 refine join (p:=7) (s:=5376) (f:=Last) ((rough5376 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,256,3,6,12,24,48,96,192,384,768] 867332339 37632 [1,2,4,8,16,32,64,128,256,3,6,12,24,48,96,192,384,768,7,14,28,56,112,224,448,896,1792,21,42,84,168,336,672,1344,2688,5376,49,98,196,392,784,1568,3136,6272,12544,147,294,588,1176,2352,4704,9408,18816,37632] 39315855525 := moveUp g (by decide)
 have g := improve g pref37632.1
 exact stay okLast g (by decide) (by decide)
theorem stage7x2304 (A : Base 2304 [1,2,4,8,16,32,64,128,256,3,6,12,24,48,96,192,384,768,9,18,36,72,144,288,576,1152,2304] 2405758918) : Tower 7 Last 2304 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=2304) (f:=Last) ((rough2304 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,256,3,6,12,24,48,96,192,384,768,9,18,36,72,144,288,576,1152,2304] 2405758918 16128 [1,2,4,8,16,32,64,128,256,3,6,12,24,48,96,192,384,768,9,18,36,72,144,288,576,1152,2304,7,14,28,56,112,224,448,896,1792,21,42,84,168,336,672,1344,2688,5376,63,126,252,504,1008,2016,4032,8064,16128] 17820512875 := moveUp g (by decide)
 have g := improve g pref16128.1
 refine join (p:=7) (s:=16128) (f:=Last) ((rough16128 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,256,3,6,12,24,48,96,192,384,768,9,18,36,72,144,288,576,1152,2304] 2405758918 112896 [1,2,4,8,16,32,64,128,256,3,6,12,24,48,96,192,384,768,9,18,36,72,144,288,576,1152,2304,7,14,28,56,112,224,448,896,1792,21,42,84,168,336,672,1344,2688,5376,63,126,252,504,1008,2016,4032,8064,16128,49,98,196,392,784,1568,3136,6272,12544,147,294,588,1176,2352,4704,9408,18816,37632,441,882,1764,3528,7056,14112,28224,56448,112896] 107827920400 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x6912 (A : Base 6912 [1,2,4,8,16,32,64,128,256,3,6,12,24,48,96,192,384,768,9,18,36,72,144,288,576,1152,2304,27,54,108,216,432,864,1728,3456,6912] 7110412304) : Tower 7 Last 6912 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=6912) (f:=Last) ((rough6912 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,256,3,6,12,24,48,96,192,384,768,9,18,36,72,144,288,576,1152,2304,27,54,108,216,432,864,1728,3456,6912] 7110412304 48384 [1,2,4,8,16,32,64,128,256,3,6,12,24,48,96,192,384,768,9,18,36,72,144,288,576,1152,2304,27,54,108,216,432,864,1728,3456,6912,7,14,28,56,112,224,448,896,1792,21,42,84,168,336,672,1344,2688,5376,63,126,252,504,1008,2016,4032,8064,16128,189,378,756,1512,3024,6048,12096,24192,48384] 52669946711 := moveUp g (by decide)
 have g := improve g pref48384.1
 refine join (p:=7) (s:=48384) (f:=Last) ((rough48384 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,256,3,6,12,24,48,96,192,384,768,9,18,36,72,144,288,576,1152,2304,27,54,108,216,432,864,1728,3456,6912] 7110412304 338688 [1,2,4,8,16,32,64,128,256,3,6,12,24,48,96,192,384,768,9,18,36,72,144,288,576,1152,2304,27,54,108,216,432,864,1728,3456,6912,7,14,28,56,112,224,448,896,1792,21,42,84,168,336,672,1344,2688,5376,63,126,252,504,1008,2016,4032,8064,16128,189,378,756,1512,3024,6048,12096,24192,48384,49,98,196,392,784,1568,3136,6272,12544,147,294,588,1176,2352,4704,9408,18816,37632,441,882,1764,3528,7056,14112,28224,56448,112896,1323,2646,5292,10584,21168,42336,84672,169344,338688] 333519612906 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x20736 (A : Base 20736 [1,2,4,8,16,32,64,128,256,3,6,12,24,48,96,192,384,768,9,18,36,72,144,288,576,1152,2304,27,54,108,216,432,864,1728,3456,6912,81,162,324,648,1296,2592,5184,10368,20736] 19627958767) : Tower 7 Last 20736 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=20736) (f:=Last) ((okLast g.base (by decide))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,256,3,6,12,24,48,96,192,384,768,9,18,36,72,144,288,576,1152,2304,27,54,108,216,432,864,1728,3456,6912,81,162,324,648,1296,2592,5184,10368,20736] 19627958767 145152 [1,2,4,8,16,32,64,128,256,3,6,12,24,48,96,192,384,768,9,18,36,72,144,288,576,1152,2304,27,54,108,216,432,864,1728,3456,6912,81,162,324,648,1296,2592,5184,10368,20736,7,14,28,56,112,224,448,896,1792,21,42,84,168,336,672,1344,2688,5376,63,126,252,504,1008,2016,4032,8064,16128,189,378,756,1512,3024,6048,12096,24192,48384,567,1134,2268,4536,9072,18144,36288,72576,145152] 145392910861 := moveUp g (by decide)
 have g := improve g pref145152.1
 exact stay okLast g (by decide) (by decide)
theorem stage3x256 (A : Base 256 [1,2,4,8,16,32,64,128,256] 244693230) : Tower 3 (Tower 7 Last) 256 := by
 have g := start A isPrime_3
 refine join (p:=3) (s:=256) (f:=(Tower 7 Last)) (stage7x256 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64,128,256] 244693230 768 [1,2,4,8,16,32,64,128,256,3,6,12,24,48,96,192,384,768] 943015479 := moveUp g (by decide)
 have g := improve g pref768.1
 refine join (p:=3) (s:=768) (f:=(Tower 7 Last)) (stage7x768 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64,128,256] 244693230 2304 [1,2,4,8,16,32,64,128,256,3,6,12,24,48,96,192,384,768,9,18,36,72,144,288,576,1152,2304] 2719945484 := moveUp g (by decide)
 have g := improve g pref2304.1
 refine join (p:=3) (s:=2304) (f:=(Tower 7 Last)) (stage7x2304 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64,128,256] 244693230 6912 [1,2,4,8,16,32,64,128,256,3,6,12,24,48,96,192,384,768,9,18,36,72,144,288,576,1152,2304,27,54,108,216,432,864,1728,3456,6912] 7110412304 := moveUp g (by decide)
 refine join (p:=3) (s:=6912) (f:=(Tower 7 Last)) (stage7x6912 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64,128,256] 244693230 20736 [1,2,4,8,16,32,64,128,256,3,6,12,24,48,96,192,384,768,9,18,36,72,144,288,576,1152,2304,27,54,108,216,432,864,1728,3456,6912,81,162,324,648,1296,2592,5184,10368,20736] 20536873388 := moveUp g (by decide)
 have g := improve g pref20736.1
 refine join (p:=3) (s:=20736) (f:=(Tower 7 Last)) (stage7x20736 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64,128,256] 244693230 62208 [1,2,4,8,16,32,64,128,256,3,6,12,24,48,96,192,384,768,9,18,36,72,144,288,576,1152,2304,27,54,108,216,432,864,1728,3456,6912,81,162,324,648,1296,2592,5184,10368,20736,243,486,972,1944,3888,7776,15552,31104,62208] 56260302226 := moveUp g (by decide)
 exact stay okSeven g (by decide) (by decide)
theorem stage7x512 (A : Base 512 [1,2,4,8,16,32,64,128,256,512] 475317882) : Tower 7 Last 512 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=512) (f:=Last) ((okLast g.base (by decide))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,256,512] 475317882 3584 [1,2,4,8,16,32,64,128,256,512,7,14,28,56,112,224,448,896,1792,3584] 3520888304 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x1536 (A : Base 1536 [1,2,4,8,16,32,64,128,256,512,3,6,12,24,48,96,192,384,768,1536] 1561780881) : Tower 7 Last 1536 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=1536) (f:=Last) ((rough1536 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,256,512,3,6,12,24,48,96,192,384,768,1536] 1561780881 10752 [1,2,4,8,16,32,64,128,256,512,3,6,12,24,48,96,192,384,768,1536,7,14,28,56,112,224,448,896,1792,3584,21,42,84,168,336,672,1344,2688,5376,10752] 11568796894 := moveUp g (by decide)
 have g := improve g pref10752.1
 exact stay okLast g (by decide) (by decide)
theorem stage7x4608 (A : Base 4608 [1,2,4,8,16,32,64,128,256,512,3,6,12,24,48,96,192,384,768,1536,9,18,36,72,144,288,576,1152,2304,4608] 4877973782) : Tower 7 Last 4608 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=4608) (f:=Last) ((rough4608 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,256,512,3,6,12,24,48,96,192,384,768,1536,9,18,36,72,144,288,576,1152,2304,4608] 4877973782 32256 [1,2,4,8,16,32,64,128,256,512,3,6,12,24,48,96,192,384,768,1536,9,18,36,72,144,288,576,1152,2304,4608,7,14,28,56,112,224,448,896,1792,3584,21,42,84,168,336,672,1344,2688,5376,10752,63,126,252,504,1008,2016,4032,8064,16128,32256] 36133294129 := moveUp g (by decide)
 have g := improve g pref32256.1
 refine join (p:=7) (s:=32256) (f:=Last) ((rough32256 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,256,512,3,6,12,24,48,96,192,384,768,1536,9,18,36,72,144,288,576,1152,2304,4608] 4877973782 225792 [1,2,4,8,16,32,64,128,256,512,3,6,12,24,48,96,192,384,768,1536,9,18,36,72,144,288,576,1152,2304,4608,7,14,28,56,112,224,448,896,1792,3584,21,42,84,168,336,672,1344,2688,5376,10752,63,126,252,504,1008,2016,4032,8064,16128,32256,49,98,196,392,784,1568,3136,6272,12544,25088,147,294,588,1176,2352,4704,9408,18816,37632,75264,441,882,1764,3528,7056,14112,28224,56448,112896,225792] 215150954589 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x13824 (A : Base 13824 [1,2,4,8,16,32,64,128,256,512,3,6,12,24,48,96,192,384,768,1536,9,18,36,72,144,288,576,1152,2304,4608,27,54,108,216,432,864,1728,3456,6912,13824] 13216498410) : Tower 7 Last 13824 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=13824) (f:=Last) ((okLast g.base (by decide))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,256,512,3,6,12,24,48,96,192,384,768,1536,9,18,36,72,144,288,576,1152,2304,4608,27,54,108,216,432,864,1728,3456,6912,13824] 13216498410 96768 [1,2,4,8,16,32,64,128,256,512,3,6,12,24,48,96,192,384,768,1536,9,18,36,72,144,288,576,1152,2304,4608,27,54,108,216,432,864,1728,3456,6912,13824,7,14,28,56,112,224,448,896,1792,3584,21,42,84,168,336,672,1344,2688,5376,10752,63,126,252,504,1008,2016,4032,8064,16128,32256,189,378,756,1512,3024,6048,12096,24192,48384,96768] 97900408190 := moveUp g (by decide)
 have g := improve g pref96768.1
 exact stay okLast g (by decide) (by decide)
theorem stage3x512 (A : Base 512 [1,2,4,8,16,32,64,128,256,512] 475317882) : Tower 3 (Tower 7 Last) 512 := by
 have g := start A isPrime_3
 refine join (p:=3) (s:=512) (f:=(Tower 7 Last)) (stage7x512 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64,128,256,512] 475317882 1536 [1,2,4,8,16,32,64,128,256,512,3,6,12,24,48,96,192,384,768,1536] 1831812511 := moveUp g (by decide)
 have g := improve g pref1536.1
 refine join (p:=3) (s:=1536) (f:=(Tower 7 Last)) (stage7x1536 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64,128,256,512] 475317882 4608 [1,2,4,8,16,32,64,128,256,512,3,6,12,24,48,96,192,384,768,1536,9,18,36,72,144,288,576,1152,2304,4608] 4932434805 := moveUp g (by decide)
 have g := improve g pref4608.1
 refine join (p:=3) (s:=4608) (f:=(Tower 7 Last)) (stage7x4608 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64,128,256,512] 475317882 13824 [1,2,4,8,16,32,64,128,256,512,3,6,12,24,48,96,192,384,768,1536,9,18,36,72,144,288,576,1152,2304,4608,27,54,108,216,432,864,1728,3456,6912,13824] 14396412547 := moveUp g (by decide)
 have g := improve g pref13824.1
 refine join (p:=3) (s:=13824) (f:=(Tower 7 Last)) (stage7x13824 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64,128,256,512] 475317882 41472 [1,2,4,8,16,32,64,128,256,512,3,6,12,24,48,96,192,384,768,1536,9,18,36,72,144,288,576,1152,2304,4608,27,54,108,216,432,864,1728,3456,6912,13824,81,162,324,648,1296,2592,5184,10368,20736,41472] 38193463514 := moveUp g (by decide)
 exact stay okSeven g (by decide) (by decide)
theorem stage7x1024 (A : Base 1024 [1,2,4,8,16,32,64,128,256,512,1024] 912808572) : Tower 7 Last 1024 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=1024) (f:=Last) ((okLast g.base (by decide))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,256,512,1024] 912808572 7168 [1,2,4,8,16,32,64,128,256,512,1024,7,14,28,56,112,224,448,896,1792,3584,7168] 6761573984 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x3072 (A : Base 3072 [1,2,4,8,16,32,64,128,256,512,1024,3,6,12,24,48,96,192,384,768,1536,3072] 3105312500) : Tower 7 Last 3072 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=3072) (f:=Last) ((rough3072 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,256,512,1024,3,6,12,24,48,96,192,384,768,1536,3072] 3105312500 21504 [1,2,4,8,16,32,64,128,256,512,1024,3,6,12,24,48,96,192,384,768,1536,3072,7,14,28,56,112,224,448,896,1792,3584,7168,21,42,84,168,336,672,1344,2688,5376,10752,21504] 23002413490 := moveUp g (by decide)
 have g := improve g pref21504.1
 exact stay okLast g (by decide) (by decide)
theorem stage7x9216 (A : Base 9216 [1,2,4,8,16,32,64,128,256,512,1024,3,6,12,24,48,96,192,384,768,1536,3072,9,18,36,72,144,288,576,1152,2304,4608,9216] 9283434585) : Tower 7 Last 9216 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=9216) (f:=Last) ((rough9216 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,256,512,1024,3,6,12,24,48,96,192,384,768,1536,3072,9,18,36,72,144,288,576,1152,2304,4608,9216] 9283434585 64512 [1,2,4,8,16,32,64,128,256,512,1024,3,6,12,24,48,96,192,384,768,1536,3072,9,18,36,72,144,288,576,1152,2304,4608,9216,7,14,28,56,112,224,448,896,1792,3584,7168,21,42,84,168,336,672,1344,2688,5376,10752,21504,63,126,252,504,1008,2016,4032,8064,16128,32256,64512] 68766477102 := moveUp g (by decide)
 have g := improve g pref64512.1
 refine join (p:=7) (s:=64512) (f:=Last) ((rough64512 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,256,512,1024,3,6,12,24,48,96,192,384,768,1536,3072,9,18,36,72,144,288,576,1152,2304,4608,9216] 9283434585 451584 [1,2,4,8,16,32,64,128,256,512,1024,3,6,12,24,48,96,192,384,768,1536,3072,9,18,36,72,144,288,576,1152,2304,4608,9216,7,14,28,56,112,224,448,896,1792,3584,7168,21,42,84,168,336,672,1344,2688,5376,10752,21504,63,126,252,504,1008,2016,4032,8064,16128,32256,64512,49,98,196,392,784,1568,3136,6272,12544,25088,50176,147,294,588,1176,2352,4704,9408,18816,37632,75264,150528,441,882,1764,3528,7056,14112,28224,56448,112896,225792,451584] 425457963098 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x27648 (A : Base 27648 [1,2,4,8,16,32,64,128,256,512,1024,3,6,12,24,48,96,192,384,768,1536,3072,9,18,36,72,144,288,576,1152,2304,4608,9216,27,54,108,216,432,864,1728,3456,6912,13824,27648] 26219621130) : Tower 7 Last 27648 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=27648) (f:=Last) ((okLast g.base (by decide))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,256,512,1024,3,6,12,24,48,96,192,384,768,1536,3072,9,18,36,72,144,288,576,1152,2304,4608,9216,27,54,108,216,432,864,1728,3456,6912,13824,27648] 26219621130 193536 [1,2,4,8,16,32,64,128,256,512,1024,3,6,12,24,48,96,192,384,768,1536,3072,9,18,36,72,144,288,576,1152,2304,4608,9216,27,54,108,216,432,864,1728,3456,6912,13824,27648,7,14,28,56,112,224,448,896,1792,3584,7168,21,42,84,168,336,672,1344,2688,5376,10752,21504,63,126,252,504,1008,2016,4032,8064,16128,32256,64512,189,378,756,1512,3024,6048,12096,24192,48384,96768,193536] 194220248932 := moveUp g (by decide)
 have g := improve g pref193536.1
 exact stay okLast g (by decide) (by decide)
theorem stage3x1024 (A : Base 1024 [1,2,4,8,16,32,64,128,256,512,1024] 912808572) : Tower 3 (Tower 7 Last) 1024 := by
 have g := start A isPrime_3
 refine join (p:=3) (s:=1024) (f:=(Tower 7 Last)) (stage7x1024 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64,128,256,512,1024] 912808572 3072 [1,2,4,8,16,32,64,128,256,512,1024,3,6,12,24,48,96,192,384,768,1536,3072] 3517844005 := moveUp g (by decide)
 have g := improve g pref3072.1
 refine join (p:=3) (s:=3072) (f:=(Tower 7 Last)) (stage7x3072 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64,128,256,512,1024] 912808572 9216 [1,2,4,8,16,32,64,128,256,512,1024,3,6,12,24,48,96,192,384,768,1536,3072,9,18,36,72,144,288,576,1152,2304,4608,9216] 9774961427 := moveUp g (by decide)
 have g := improve g pref9216.1
 refine join (p:=3) (s:=9216) (f:=(Tower 7 Last)) (stage7x9216 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64,128,256,512,1024] 912808572 27648 [1,2,4,8,16,32,64,128,256,512,1024,3,6,12,24,48,96,192,384,768,1536,3072,9,18,36,72,144,288,576,1152,2304,4608,9216,27,54,108,216,432,864,1728,3456,6912,13824,27648] 27406508097 := moveUp g (by decide)
 have g := improve g pref27648.1
 refine join (p:=3) (s:=27648) (f:=(Tower 7 Last)) (stage7x27648 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64,128,256,512,1024] 912808572 82944 [1,2,4,8,16,32,64,128,256,512,1024,3,6,12,24,48,96,192,384,768,1536,3072,9,18,36,72,144,288,576,1152,2304,4608,9216,27,54,108,216,432,864,1728,3456,6912,13824,27648,81,162,324,648,1296,2592,5184,10368,20736,41472,82944] 75740153721 := moveUp g (by decide)
 exact stay okSeven g (by decide) (by decide)
theorem stage7x2048 (A : Base 2048 [1,2,4,8,16,32,64,128,256,512,1024,2048] 1770104668) : Tower 7 Last 2048 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=2048) (f:=Last) ((okLast g.base (by decide))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,256,512,1024,2048] 1770104668 14336 [1,2,4,8,16,32,64,128,256,512,1024,2048,7,14,28,56,112,224,448,896,1792,3584,7168,14336] 13111942677 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x6144 (A : Base 6144 [1,2,4,8,16,32,64,128,256,512,1024,2048,3,6,12,24,48,96,192,384,768,1536,3072,6144] 6093537170) : Tower 7 Last 6144 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=6144) (f:=Last) ((okLast g.base (by decide))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,256,512,1024,2048,3,6,12,24,48,96,192,384,768,1536,3072,6144] 6093537170 43008 [1,2,4,8,16,32,64,128,256,512,1024,2048,3,6,12,24,48,96,192,384,768,1536,3072,6144,7,14,28,56,112,224,448,896,1792,3584,7168,14336,21,42,84,168,336,672,1344,2688,5376,10752,21504,43008] 45137505999 := moveUp g (by decide)
 refine join (p:=7) (s:=43008) (f:=Last) ((rough43008 g.base.cover (fun x hx => g.base.bd x (by omega)))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,256,512,1024,2048,3,6,12,24,48,96,192,384,768,1536,3072,6144] 6093537170 301056 [1,2,4,8,16,32,64,128,256,512,1024,2048,3,6,12,24,48,96,192,384,768,1536,3072,6144,7,14,28,56,112,224,448,896,1792,3584,7168,14336,21,42,84,168,336,672,1344,2688,5376,10752,21504,43008,49,98,196,392,784,1568,3136,6272,12544,25088,50176,100352,147,294,588,1176,2352,4704,9408,18816,37632,75264,150528,301056] 295309361748 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x18432 (A : Base 18432 [1,2,4,8,16,32,64,128,256,512,1024,2048,3,6,12,24,48,96,192,384,768,1536,3072,6144,9,18,36,72,144,288,576,1152,2304,4608,9216,18432] 17411202878) : Tower 7 Last 18432 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=18432) (f:=Last) ((okLast g.base (by decide))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,256,512,1024,2048,3,6,12,24,48,96,192,384,768,1536,3072,6144,9,18,36,72,144,288,576,1152,2304,4608,9216,18432] 17411202878 129024 [1,2,4,8,16,32,64,128,256,512,1024,2048,3,6,12,24,48,96,192,384,768,1536,3072,6144,9,18,36,72,144,288,576,1152,2304,4608,9216,18432,7,14,28,56,112,224,448,896,1792,3584,7168,14336,21,42,84,168,336,672,1344,2688,5376,10752,21504,43008,63,126,252,504,1008,2016,4032,8064,16128,32256,64512,129024] 128972426429 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage3x2048 (A : Base 2048 [1,2,4,8,16,32,64,128,256,512,1024,2048] 1770104668) : Tower 3 (Tower 7 Last) 2048 := by
 have g := start A isPrime_3
 refine join (p:=3) (s:=2048) (f:=(Tower 7 Last)) (stage7x2048 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64,128,256,512,1024,2048] 1770104668 6144 [1,2,4,8,16,32,64,128,256,512,1024,2048,3,6,12,24,48,96,192,384,768,1536,3072,6144] 6821750239 := moveUp g (by decide)
 have g := improve g pref6144.1
 refine join (p:=3) (s:=6144) (f:=(Tower 7 Last)) (stage7x6144 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64,128,256,512,1024,2048] 1770104668 18432 [1,2,4,8,16,32,64,128,256,512,1024,2048,3,6,12,24,48,96,192,384,768,1536,3072,6144,9,18,36,72,144,288,576,1152,2304,4608,9216,18432] 19160257132 := moveUp g (by decide)
 have g := improve g pref18432.1
 refine join (p:=3) (s:=18432) (f:=(Tower 7 Last)) (stage7x18432 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64,128,256,512,1024,2048] 1770104668 55296 [1,2,4,8,16,32,64,128,256,512,1024,2048,3,6,12,24,48,96,192,384,768,1536,3072,6144,9,18,36,72,144,288,576,1152,2304,4608,9216,18432,27,54,108,216,432,864,1728,3456,6912,13824,27648,55296] 51459384340 := moveUp g (by decide)
 exact stay okSeven g (by decide) (by decide)
theorem stage7x4096 (A : Base 4096 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096] 3431517881) : Tower 7 Last 4096 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=4096) (f:=Last) ((okLast g.base (by decide))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096] 3431517881 28672 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,7,14,28,56,112,224,448,896,1792,3584,7168,14336,28672] 25418760011 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x12288 (A : Base 12288 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,3,6,12,24,48,96,192,384,768,1536,3072,6144,12288] 11336499965) : Tower 7 Last 12288 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=12288) (f:=Last) ((okLast g.base (by decide))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,3,6,12,24,48,96,192,384,768,1536,3072,6144,12288] 11336499965 86016 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,3,6,12,24,48,96,192,384,768,1536,3072,6144,12288,7,14,28,56,112,224,448,896,1792,3584,7168,14336,28672,21,42,84,168,336,672,1344,2688,5376,10752,21504,43008,86016] 83974434043 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x36864 (A : Base 36864 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,3,6,12,24,48,96,192,384,768,1536,3072,6144,12288,9,18,36,72,144,288,576,1152,2304,4608,9216,18432,36864] 34923988131) : Tower 7 Last 36864 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=36864) (f:=Last) ((okLast g.base (by decide))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,3,6,12,24,48,96,192,384,768,1536,3072,6144,12288,9,18,36,72,144,288,576,1152,2304,4608,9216,18432,36864] 34923988131 258048 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,3,6,12,24,48,96,192,384,768,1536,3072,6144,12288,9,18,36,72,144,288,576,1152,2304,4608,9216,18432,36864,7,14,28,56,112,224,448,896,1792,3584,7168,14336,28672,21,42,84,168,336,672,1344,2688,5376,10752,21504,43008,86016,63,126,252,504,1008,2016,4032,8064,16128,32256,64512,129024,258048] 258697318121 := moveUp g (by decide)
 have g := improve g pref258048.1
 exact stay okLast g (by decide) (by decide)
theorem stage3x4096 (A : Base 4096 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096] 3431517881) : Tower 3 (Tower 7 Last) 4096 := by
 have g := start A isPrime_3
 refine join (p:=3) (s:=4096) (f:=(Tower 7 Last)) (stage7x4096 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096] 3431517881 12288 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,3,6,12,24,48,96,192,384,768,1536,3072,6144,12288] 13224617926 := moveUp g (by decide)
 have g := improve g pref12288.1
 refine join (p:=3) (s:=12288) (f:=(Tower 7 Last)) (stage7x12288 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096] 3431517881 36864 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,3,6,12,24,48,96,192,384,768,1536,3072,6144,12288,9,18,36,72,144,288,576,1152,2304,4608,9216,18432,36864] 35784395578 := moveUp g (by decide)
 have g := improve g pref36864.1
 refine join (p:=3) (s:=36864) (f:=(Tower 7 Last)) (stage7x36864 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096] 3431517881 110592 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,3,6,12,24,48,96,192,384,768,1536,3072,6144,12288,9,18,36,72,144,288,576,1152,2304,4608,9216,18432,36864,27,54,108,216,432,864,1728,3456,6912,13824,27648,55296,110592] 103099979943 := moveUp g (by decide)
 exact stay okSeven g (by decide) (by decide)
theorem stage7x8192 (A : Base 8192 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192] 6651285098) : Tower 7 Last 8192 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=8192) (f:=Last) ((okLast g.base (by decide))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192] 6651285098 57344 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,7,14,28,56,112,224,448,896,1792,3584,7168,14336,28672,57344] 49268989855 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x24576 (A : Base 24576 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,3,6,12,24,48,96,192,384,768,1536,3072,6144,12288,24576] 22358791006) : Tower 7 Last 24576 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=24576) (f:=Last) ((okLast g.base (by decide))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,3,6,12,24,48,96,192,384,768,1536,3072,6144,12288,24576] 22358791006 172032 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,3,6,12,24,48,96,192,384,768,1536,3072,6144,12288,24576,7,14,28,56,112,224,448,896,1792,3584,7168,14336,28672,57344,21,42,84,168,336,672,1344,2688,5376,10752,21504,43008,86016,172032] 165621384591 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x73728 (A : Base 73728 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,3,6,12,24,48,96,192,384,768,1536,3072,6144,12288,24576,9,18,36,72,144,288,576,1152,2304,4608,9216,18432,36864,73728] 70460329608) : Tower 7 Last 73728 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=73728) (f:=Last) ((okLast g.base (by decide))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,3,6,12,24,48,96,192,384,768,1536,3072,6144,12288,24576,9,18,36,72,144,288,576,1152,2304,4608,9216,18432,36864,73728] 70460329608 516096 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,3,6,12,24,48,96,192,384,768,1536,3072,6144,12288,24576,9,18,36,72,144,288,576,1152,2304,4608,9216,18432,36864,73728,7,14,28,56,112,224,448,896,1792,3584,7168,14336,28672,57344,21,42,84,168,336,672,1344,2688,5376,10752,21504,43008,86016,172032,63,126,252,504,1008,2016,4032,8064,16128,32256,64512,129024,258048,516096] 521930606412 := moveUp g (by decide)
 have g := improve g pref516096.1
 exact stay okLast g (by decide) (by decide)
theorem stage3x8192 (A : Base 8192 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192] 6651285098) : Tower 3 (Tower 7 Last) 8192 := by
 have g := start A isPrime_3
 refine join (p:=3) (s:=8192) (f:=(Tower 7 Last)) (stage7x8192 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192] 6651285098 24576 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,3,6,12,24,48,96,192,384,768,1536,3072,6144,12288,24576] 25633176684 := moveUp g (by decide)
 have g := improve g pref24576.1
 refine join (p:=3) (s:=24576) (f:=(Tower 7 Last)) (stage7x24576 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192] 6651285098 73728 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,3,6,12,24,48,96,192,384,768,1536,3072,6144,12288,24576,9,18,36,72,144,288,576,1152,2304,4608,9216,18432,36864,73728] 70460329608 := moveUp g (by decide)
 refine join (p:=3) (s:=73728) (f:=(Tower 7 Last)) (stage7x73728 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192] 6651285098 221184 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,3,6,12,24,48,96,192,384,768,1536,3072,6144,12288,24576,9,18,36,72,144,288,576,1152,2304,4608,9216,18432,36864,73728,27,54,108,216,432,864,1728,3456,6912,13824,27648,55296,110592,221184] 207735785013 := moveUp g (by decide)
 exact stay okSeven g (by decide) (by decide)
theorem stage7x16384 (A : Base 16384 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384] 12891093983) : Tower 7 Last 16384 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=16384) (f:=Last) ((okLast g.base (by decide))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384] 12891093983 114688 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,7,14,28,56,112,224,448,896,1792,3584,7168,14336,28672,57344,114688] 95489994687 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x49152 (A : Base 49152 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,3,6,12,24,48,96,192,384,768,1536,3072,6144,12288,24576,49152] 44739641657) : Tower 7 Last 49152 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=49152) (f:=Last) ((okLast g.base (by decide))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,3,6,12,24,48,96,192,384,768,1536,3072,6144,12288,24576,49152] 44739641657 344064 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,3,6,12,24,48,96,192,384,768,1536,3072,6144,12288,24576,49152,7,14,28,56,112,224,448,896,1792,3584,7168,14336,28672,57344,114688,21,42,84,168,336,672,1344,2688,5376,10752,21504,43008,86016,172032,344064] 331406174660 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage3x16384 (A : Base 16384 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384] 12891093983) : Tower 3 (Tower 7 Last) 16384 := by
 have g := start A isPrime_3
 refine join (p:=3) (s:=16384) (f:=(Tower 7 Last)) (stage7x16384 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384] 12891093983 49152 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,3,6,12,24,48,96,192,384,768,1536,3072,6144,12288,24576,49152] 49680578241 := moveUp g (by decide)
 have g := improve g pref49152.1
 refine join (p:=3) (s:=49152) (f:=(Tower 7 Last)) (stage7x49152 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384] 12891093983 147456 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,3,6,12,24,48,96,192,384,768,1536,3072,6144,12288,24576,49152,9,18,36,72,144,288,576,1152,2304,4608,9216,18432,36864,73728,147456] 140572138325 := moveUp g (by decide)
 have g := improve g pref147456.1
 exact stay okSeven g (by decide) (by decide)
theorem stage7x32768 (A : Base 32768 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768] 24983649843) : Tower 7 Last 32768 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=32768) (f:=Last) ((okLast g.base (by decide))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768] 24983649843 229376 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,7,14,28,56,112,224,448,896,1792,3584,7168,14336,28672,57344,114688,229376] 185064866791 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x98304 (A : Base 98304 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,3,6,12,24,48,96,192,384,768,1536,3072,6144,12288,24576,49152,98304] 85566492400) : Tower 7 Last 98304 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=98304) (f:=Last) ((okLast g.base (by decide))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,3,6,12,24,48,96,192,384,768,1536,3072,6144,12288,24576,49152,98304] 85566492400 688128 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,3,6,12,24,48,96,192,384,768,1536,3072,6144,12288,24576,49152,98304,7,14,28,56,112,224,448,896,1792,3584,7168,14336,28672,57344,114688,229376,21,42,84,168,336,672,1344,2688,5376,10752,21504,43008,86016,172032,344064,688128] 633828588587 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage3x32768 (A : Base 32768 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768] 24983649843) : Tower 3 (Tower 7 Last) 32768 := by
 have g := start A isPrime_3
 refine join (p:=3) (s:=32768) (f:=(Tower 7 Last)) (stage7x32768 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768] 24983649843 98304 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,3,6,12,24,48,96,192,384,768,1536,3072,6144,12288,24576,49152,98304] 96283695737 := moveUp g (by decide)
 have g := improve g pref98304.1
 refine join (p:=3) (s:=98304) (f:=(Tower 7 Last)) (stage7x98304 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768] 24983649843 294912 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,3,6,12,24,48,96,192,384,768,1536,3072,6144,12288,24576,49152,98304,9,18,36,72,144,288,576,1152,2304,4608,9216,18432,36864,73728,147456,294912] 269179148636 := moveUp g (by decide)
 exact stay okSeven g (by decide) (by decide)
theorem stage7x65536 (A : Base 65536 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536] 48418647599) : Tower 7 Last 65536 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=65536) (f:=Last) ((okLast g.base (by decide))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536] 48418647599 458752 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,7,14,28,56,112,224,448,896,1792,3584,7168,14336,28672,57344,114688,229376,458752] 358658187431 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x196608 (A : Base 196608 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,3,6,12,24,48,96,192,384,768,1536,3072,6144,12288,24576,49152,98304,196608] 162183411006) : Tower 7 Last 196608 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=196608) (f:=Last) ((okLast g.base (by decide))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,3,6,12,24,48,96,192,384,768,1536,3072,6144,12288,24576,49152,98304,196608] 162183411006 1376256 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,3,6,12,24,48,96,192,384,768,1536,3072,6144,12288,24576,49152,98304,196608,7,14,28,56,112,224,448,896,1792,3584,7168,14336,28672,57344,114688,229376,458752,21,42,84,168,336,672,1344,2688,5376,10752,21504,43008,86016,172032,344064,688128,1376256] 1201363753578 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage3x65536 (A : Base 65536 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536] 48418647599) : Tower 3 (Tower 7 Last) 65536 := by
 have g := start A isPrime_3
 refine join (p:=3) (s:=65536) (f:=(Tower 7 Last)) (stage7x65536 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536] 48418647599 196608 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,3,6,12,24,48,96,192,384,768,1536,3072,6144,12288,24576,49152,98304,196608] 186599090313 := moveUp g (by decide)
 have g := improve g pref196608.1
 refine join (p:=3) (s:=196608) (f:=(Tower 7 Last)) (stage7x196608 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536] 48418647599 589824 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,3,6,12,24,48,96,192,384,768,1536,3072,6144,12288,24576,49152,98304,196608,9,18,36,72,144,288,576,1152,2304,4608,9216,18432,36864,73728,147456,294912,589824] 511268740383 := moveUp g (by decide)
 exact stay okSeven g (by decide) (by decide)
theorem stage7x131072 (A : Base 131072 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072] 93482947298) : Tower 7 Last 131072 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=131072) (f:=Last) ((okLast g.base (by decide))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072] 93482947298 917504 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,7,14,28,56,112,224,448,896,1792,3584,7168,14336,28672,57344,114688,229376,458752,917504] 692469246792 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x393216 (A : Base 393216 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,3,6,12,24,48,96,192,384,768,1536,3072,6144,12288,24576,49152,98304,196608,393216] 360270965642) : Tower 7 Last 393216 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=393216) (f:=Last) ((okLast g.base (by decide))) ?_
 have g : Stage 7 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,3,6,12,24,48,96,192,384,768,1536,3072,6144,12288,24576,49152,98304,196608,393216] 360270965642 2752512 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,3,6,12,24,48,96,192,384,768,1536,3072,6144,12288,24576,49152,98304,196608,393216,7,14,28,56,112,224,448,896,1792,3584,7168,14336,28672,57344,114688,229376,458752,917504,21,42,84,168,336,672,1344,2688,5376,10752,21504,43008,86016,172032,344064,688128,1376256,2752512] 2668685267526 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage3x131072 (A : Base 131072 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072] 93482947298) : Tower 3 (Tower 7 Last) 131072 := by
 have g := start A isPrime_3
 refine join (p:=3) (s:=131072) (f:=(Tower 7 Last)) (stage7x131072 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072] 93482947298 393216 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,3,6,12,24,48,96,192,384,768,1536,3072,6144,12288,24576,49152,98304,196608,393216] 360270965642 := moveUp g (by decide)
 refine join (p:=3) (s:=393216) (f:=(Tower 7 Last)) (stage7x393216 g.base) ?_
 have g : Stage 3 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072] 93482947298 1179648 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,3,6,12,24,48,96,192,384,768,1536,3072,6144,12288,24576,49152,98304,196608,393216,9,18,36,72,144,288,576,1152,2304,4608,9216,18432,36864,73728,147456,294912,589824,1179648] 1121648829618 := moveUp g (by decide)
 have g := improve g pref1179648.1
 exact stay okSeven g (by decide) (by decide)
theorem stage2x1 (A : Base 1 [1] 1110000) : Tower 2 (Tower 3 (Tower 7 Last)) 1 := by
 have g := start A two
 have g := improve g pref1.1
 refine join (p:=2) (s:=1) (f:=(Tower 3 (Tower 7 Last))) (stage3x1 g.base) ?_
 have g : Stage 2 [1] 1110000 2 [1,2] 3251518 := moveUp g (by decide)
 have g := improve g pref2.1
 refine join (p:=2) (s:=2) (f:=(Tower 3 (Tower 7 Last))) (stage3x2 g.base) ?_
 have g : Stage 2 [1] 1110000 4 [1,2,4] 7302052 := moveUp g (by decide)
 have g := improve g pref4.1
 refine join (p:=2) (s:=4) (f:=(Tower 3 (Tower 7 Last))) (stage3x4 g.base) ?_
 have g : Stage 2 [1] 1110000 8 [1,2,4,8] 15110008 := moveUp g (by decide)
 have g := improve g pref8.1
 refine join (p:=2) (s:=8) (f:=(Tower 3 (Tower 7 Last))) (stage3x8 g.base) ?_
 have g : Stage 2 [1] 1110000 16 [1,2,4,8,16] 30179535 := moveUp g (by decide)
 have g := improve g pref16.1
 refine join (p:=2) (s:=16) (f:=(Tower 3 (Tower 7 Last))) (stage3x16 g.base) ?_
 have g : Stage 2 [1] 1110000 32 [1,2,4,8,16,32] 41807348 := moveUp g (by decide)
 have g := improve g pref32.1
 refine join (p:=2) (s:=32) (f:=(Tower 3 (Tower 7 Last))) (stage3x32 g.base) ?_
 have g : Stage 2 [1] 1110000 64 [1,2,4,8,16,32,64] 72412087 := moveUp g (by decide)
 have g := improve g pref64.1
 refine join (p:=2) (s:=64) (f:=(Tower 3 (Tower 7 Last))) (stage3x64 g.base) ?_
 have g : Stage 2 [1] 1110000 128 [1,2,4,8,16,32,64,128] 131562836 := moveUp g (by decide)
 have g := improve g pref128.1
 refine join (p:=2) (s:=128) (f:=(Tower 3 (Tower 7 Last))) (stage3x128 g.base) ?_
 have g : Stage 2 [1] 1110000 256 [1,2,4,8,16,32,64,128,256] 245518528 := moveUp g (by decide)
 have g := improve g pref256.1
 refine join (p:=2) (s:=256) (f:=(Tower 3 (Tower 7 Last))) (stage3x256 g.base) ?_
 have g : Stage 2 [1] 1110000 512 [1,2,4,8,16,32,64,128,256,512] 475317882 := moveUp g (by decide)
 refine join (p:=2) (s:=512) (f:=(Tower 3 (Tower 7 Last))) (stage3x512 g.base) ?_
 have g : Stage 2 [1] 1110000 1024 [1,2,4,8,16,32,64,128,256,512,1024] 922261296 := moveUp g (by decide)
 have g := improve g pref1024.1
 refine join (p:=2) (s:=1024) (f:=(Tower 3 (Tower 7 Last))) (stage3x1024 g.base) ?_
 have g : Stage 2 [1] 1110000 2048 [1,2,4,8,16,32,64,128,256,512,1024,2048] 1770104668 := moveUp g (by decide)
 refine join (p:=2) (s:=2048) (f:=(Tower 3 (Tower 7 Last))) (stage3x2048 g.base) ?_
 have g : Stage 2 [1] 1110000 4096 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096] 3431517881 := moveUp g (by decide)
 refine join (p:=2) (s:=4096) (f:=(Tower 3 (Tower 7 Last))) (stage3x4096 g.base) ?_
 have g : Stage 2 [1] 1110000 8192 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192] 6651285098 := moveUp g (by decide)
 refine join (p:=2) (s:=8192) (f:=(Tower 3 (Tower 7 Last))) (stage3x8192 g.base) ?_
 have g : Stage 2 [1] 1110000 16384 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384] 12891093983 := moveUp g (by decide)
 refine join (p:=2) (s:=16384) (f:=(Tower 3 (Tower 7 Last))) (stage3x16384 g.base) ?_
 have g : Stage 2 [1] 1110000 32768 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768] 24983649843 := moveUp g (by decide)
 refine join (p:=2) (s:=32768) (f:=(Tower 3 (Tower 7 Last))) (stage3x32768 g.base) ?_
 have g : Stage 2 [1] 1110000 65536 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536] 48418647599 := moveUp g (by decide)
 refine join (p:=2) (s:=65536) (f:=(Tower 3 (Tower 7 Last))) (stage3x65536 g.base) ?_
 have g : Stage 2 [1] 1110000 131072 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072] 93834945542 := moveUp g (by decide)
 have g := improve g pref131072.1
 refine join (p:=2) (s:=131072) (f:=(Tower 3 (Tower 7 Last))) (stage3x131072 g.base) ?_
 have g : Stage 2 [1] 1110000 262144 [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144] 181168159013 := moveUp g (by decide)
 exact stay okThree g (by decide) (by decide)
theorem stage7x5 (A : Base 5 [1,5] 6000000) : Tower 7 Last 5 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=5) (f:=Last) ((rough5 g.base.cover pref5.2)) ?_
 have g : Stage 7 [1,5] 6000000 35 [1,5,7,35] 44444636 := moveUp g (by decide)
 have g := improve g pref35.1
 exact stay okLast g (by decide) (by decide)
theorem stage7x15 (A : Base 15 [1,5,3,15] 14000000) : Tower 7 Last 15 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=15) (f:=Last) ((okLast g.base (by decide))) ?_
 have g : Stage 7 [1,5,3,15] 14000000 105 [1,5,3,15,7,35,21,105] 103704149 := moveUp g (by decide)
 exact stay okLast g (by decide) (by decide)
theorem stage7x45 (A : Base 45 [1,5,3,15,9,45] 43000000) : Tower 7 Last 45 := by
 have g := start A isPrime_7
 refine join (p:=7) (s:=45) (f:=Last) ((okLast g.base (by decide))) ?_
 have g : Stage 7 [1,5,3,15,9,45] 43000000 315 [1,5,3,15,9,45,7,35,21,105,63,315] 318519885 := moveUp g (by decide)
 have g := improve g pref315.1
 exact stay okLast g (by decide) (by decide)
theorem stage3x5 (A : Base 5 [1,5] 6000000) : Tower 3 (Tower 7 Last) 5 := by
 have g := start A isPrime_3
 refine join (p:=3) (s:=5) (f:=(Tower 7 Last)) (stage7x5 g.base) ?_
 have g : Stage 3 [1,5] 6000000 15 [1,5,3,15] 23123210 := moveUp g (by decide)
 have g := improve g pref15.1
 refine join (p:=3) (s:=15) (f:=(Tower 7 Last)) (stage7x15 g.base) ?_
 have g : Stage 3 [1,5] 6000000 45 [1,5,3,15,9,45] 45954156 := moveUp g (by decide)
 have g := improve g pref45.1
 refine join (p:=3) (s:=45) (f:=(Tower 7 Last)) (stage7x45 g.base) ?_
 have g : Stage 3 [1,5] 6000000 135 [1,5,3,15,9,45,27,135] 128716337 := moveUp g (by decide)
 have g := improve g pref135.1
 exact stay okSeven g (by decide) (by decide)
theorem stage5x1 (A : Base 1 [1] 1110000) : Tower 5 (Tower 3 (Tower 7 Last)) 1 := by
 have g := start A isPrime_5
 have g := improve g pref1.1
 refine join (p:=5) (s:=1) (f:=(Tower 3 (Tower 7 Last))) (stage3x1 g.base) ?_
 have g : Stage 5 [1] 1110000 5 [1,5] 6245391 := moveUp g (by decide)
 have g := improve g pref5.1
 refine join (p:=5) (s:=5) (f:=(Tower 3 (Tower 7 Last))) (stage3x5 g.base) ?_
 have g : Stage 5 [1] 1110000 25 [1,5,25] 28993668 := moveUp g (by decide)
 have g := improve g pref25.1
 exact stay okThree g (by decide) (by decide)
end DigProd
