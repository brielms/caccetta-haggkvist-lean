import checkpoints.compromise_generic_20261201.cg_BudgetTable

namespace CH.CompromiseGeneric.Cases.n38_d13_h15_rpooled
open BudgetTable Four

def shape : Shape := ⟨13,15,9,9,false⟩

private def w0 : Row := ⟨0,1068,0,-4103,0,975,0⟩
private def w1 : Row := ⟨0,0,0,0,0,1110,0⟩
private def w2 : Row := ⟨0,0,0,0,0,1780,0⟩
private def w4 : Row := ⟨0,0,0,0,0,2450,0⟩
private def w5 : Row := ⟨0,0,0,-3846,0,0,0⟩
private def w8 : Row := ⟨0,0,0,0,0,1615,0⟩
private def w9 : Row := ⟨2711,0,0,0,0,1441,0⟩
private def w10 : Row := ⟨0,3913,0,-190,0,28,0⟩
private def w11 : Row := ⟨0,0,0,0,0,1343,0⟩
private def w12 : Row := ⟨0,0,0,0,0,515,0⟩
private def w13 : Row := ⟨-5334,0,0,-2960,0,0,0⟩
private def w14 : Row := ⟨0,0,0,0,0,2622,0⟩
private def w15 : Row := ⟨0,0,0,-589,0,456,0⟩
private def w17 : Row := ⟨0,0,0,-4499,0,0,0⟩
private def w27 : Row := ⟨1316,2579,0,-2099,0,1765,0⟩
private def w29 : Row := ⟨0,0,0,-813,0,270,0⟩
private def w30 : Row := ⟨0,0,0,-5476,0,1376,0⟩
private def w31 : Row := ⟨0,0,0,-1363,0,0,0⟩
private def w32 : Row := ⟨0,0,0,-10225,0,1055,0⟩
private def w33 : Row := ⟨0,0,0,0,0,2555,0⟩
private def w34 : Row := ⟨0,0,0,0,0,106,0⟩
private def w35 : Row := ⟨0,0,0,0,0,630,0⟩
private def w36 : Row := ⟨0,2459,0,-6326,0,2225,0⟩
private def w37 : Row := ⟨-1970,0,0,-2347,2640,0,0⟩
private def w38 : Row := ⟨0,0,0,-8834,0,1811,0⟩
private def w39 : Row := ⟨-1848,0,0,-9155,0,733,0⟩
private def w40 : Row := ⟨-443,0,0,-7270,0,0,0⟩
private def w41 : Row := ⟨0,0,0,-10662,0,1723,0⟩
private def w42 : Row := ⟨0,0,0,-9507,0,2132,0⟩
private def w44 : Row := ⟨0,0,0,-11665,0,2548,0⟩
private def w45 : Row := ⟨0,0,0,0,0,1364,0⟩
private def w47 : Row := ⟨0,0,0,0,0,32,0⟩
private def w48 : Row := ⟨2123,18410,0,-548,0,0,0⟩
private def w49 : Row := ⟨0,13916,0,0,0,0,0⟩
private def w51 : Row := ⟨0,0,0,0,0,443,0⟩
private def w52 : Row := ⟨0,0,0,0,0,18,0⟩
private def w81 : Row := ⟨0,22802,0,-37729,0,11886,0⟩
private def w82 : Row := ⟨-20959,73034,0,-39633,0,11364,0⟩
private def w83 : Row := ⟨0,0,0,-45451,0,11475,0⟩
private def w87 : Row := ⟨0,0,0,-70602,0,15842,0⟩
private def w88 : Row := ⟨0,46987,0,-56971,0,7861,0⟩
private def w89 : Row := ⟨0,0,0,-71145,0,13746,0⟩
private def w99 : Row := ⟨0,61128,0,-13736,0,7163,0⟩
private def w100 : Row := ⟨-12880,65243,0,0,0,0,0⟩
private def w101 : Row := ⟨0,0,0,-15488,0,6090,0⟩
private def w105 : Row := ⟨0,6076,0,-14060,0,5464,0⟩
private def w106 : Row := ⟨-3333,2553,0,-5437,0,0,0⟩
private def w107 : Row := ⟨0,0,0,-15844,0,3907,0⟩
private def w135 : Row := ⟨0,0,0,0,0,1949,0⟩
private def w136 : Row := ⟨0,10175,0,0,0,0,0⟩
private def w137 : Row := ⟨0,0,0,-943,0,891,0⟩
private def w140 : Row := ⟨2275,0,0,-12160,0,0,0⟩
private def w143 : Row := ⟨0,0,0,0,0,713,0⟩
private def w144 : Row := ⟨0,3578,0,0,0,863,0⟩
private def w145 : Row := ⟨-3135,7606,0,-7664,0,1713,0⟩
private def w146 : Row := ⟨0,0,0,0,0,1107,0⟩
private def w147 : Row := ⟨0,2964,0,0,0,1339,0⟩
private def w148 : Row := ⟨0,6599,0,-11654,0,2876,0⟩
private def w149 : Row := ⟨3556,0,0,0,0,1539,0⟩
private def w150 : Row := ⟨0,490,0,-3768,0,2129,0⟩
private def w152 : Row := ⟨0,0,0,0,0,1332,0⟩
private def w189 : Row := ⟨0,0,0,-20839,5154,190,0⟩
private def w190 : Row := ⟨0,35099,0,-37967,0,3090,0⟩
private def w191 : Row := ⟨0,0,0,0,0,2072,0⟩
private def w195 : Row := ⟨-727,2743,0,-10594,5597,0,0⟩
private def w196 : Row := ⟨0,15344,0,-20229,0,3116,0⟩
private def w197 : Row := ⟨0,0,0,0,0,1855,0⟩
private def w198 : Row := ⟨-32767,0,0,-8068,2887,804,0⟩
private def w199 : Row := ⟨-61352,0,0,-49064,0,5867,0⟩
private def w200 : Row := ⟨0,0,0,-17224,0,1911,0⟩
private def w204 : Row := ⟨-14233,-1472,0,-20594,2279,3425,0⟩
private def w206 : Row := ⟨0,0,0,-35263,0,5523,0⟩
private def w207 : Row := ⟨-4936,24332,0,0,0,0,0⟩
private def w208 : Row := ⟨0,50357,0,0,0,1163,0⟩
private def w209 : Row := ⟨0,1944,0,-14400,0,1002,0⟩
private def w213 : Row := ⟨0,2358,0,0,0,1325,0⟩
private def w214 : Row := ⟨3344,14588,0,0,0,62,0⟩
private def w215 : Row := ⟨0,0,0,-9198,0,800,0⟩
private def w405 : Row := ⟨0,0,0,-11672,0,299,0⟩
private def w407 : Row := ⟨0,13216,0,-13934,0,0,0⟩
private def w413 : Row := ⟨0,0,0,-15667,0,18,0⟩
private def w414 : Row := ⟨-2192,24181,0,-26126,0,3610,0⟩
private def w416 : Row := ⟨-1703,14761,0,-20427,0,2769,0⟩
private def w420 : Row := ⟨-489,23506,0,-28123,0,3470,0⟩
private def w422 : Row := ⟨0,14085,0,-22424,0,2628,0⟩
private def w437 : Row := ⟨0,0,0,-2107,0,0,0⟩
private def w440 : Row := ⟨0,0,0,-1095,0,0,0⟩
private def w446 : Row := ⟨0,0,0,-47,0,0,0⟩
private def w449 : Row := ⟨0,0,0,-3879,57,0,0⟩
private def w459 : Row := ⟨0,590,0,-2123,0,0,0⟩
private def w461 : Row := ⟨0,0,0,-8448,0,0,0⟩
private def w462 : Row := ⟨0,0,0,-448,0,0,0⟩
private def w464 : Row := ⟨0,0,0,-14792,0,0,0⟩
private def w465 : Row := ⟨0,0,0,-844,0,0,0⟩
private def w466 : Row := ⟨0,0,0,-3913,0,0,0⟩
private def w467 : Row := ⟨0,0,0,-3375,0,0,0⟩
private def w468 : Row := ⟨0,0,0,0,5129,0,0⟩
private def w470 : Row := ⟨0,19786,0,-27257,0,0,0⟩
private def w472 : Row := ⟨0,0,0,0,2138,0,0⟩
private def w473 : Row := ⟨0,0,0,3534,0,0,0⟩
private def w474 : Row := ⟨0,0,0,-11013,1810,0,0⟩
private def w476 : Row := ⟨0,0,0,-26823,6103,0,0⟩
private def w477 : Row := ⟨0,0,0,39,0,0,0⟩
private def w479 : Row := ⟨0,0,0,-9755,2081,0,0⟩
private def w513 : Row := ⟨0,0,0,0,2549,0,0⟩
private def w515 : Row := ⟨0,0,0,-6977,11863,0,0⟩
private def w518 : Row := ⟨0,0,0,-55825,0,0,0⟩
private def w519 : Row := ⟨0,0,0,0,22304,0,0⟩
private def w520 : Row := ⟨0,0,0,-3929,0,0,0⟩
private def w521 : Row := ⟨0,0,0,-47421,10837,0,0⟩
private def w533 : Row := ⟨0,0,0,-6977,3052,0,0⟩
private def w534 : Row := ⟨0,0,0,-2743,0,0,0⟩
private def w538 : Row := ⟨0,0,0,-477,535,0,0⟩
private def w539 : Row := ⟨0,0,0,-20097,0,0,0⟩
private def w567 : Row := ⟨0,298,0,0,0,0,0⟩
private def w575 : Row := ⟨0,0,0,-1168,0,0,0⟩
private def w576 : Row := ⟨0,893,0,0,0,0,0⟩
private def w577 : Row := ⟨-2171,1925,0,-2137,0,0,0⟩
private def w578 : Row := ⟨-680,0,0,-538,0,0,0⟩
private def w579 : Row := ⟨0,133,0,-98,0,0,0⟩
private def w580 : Row := ⟨0,0,0,-676,0,0,0⟩
private def w581 : Row := ⟨0,0,0,-1360,0,0,0⟩
private def w582 : Row := ⟨0,0,0,-3942,0,0,0⟩
private def w584 : Row := ⟨0,0,0,-9243,0,0,0⟩
private def w621 : Row := ⟨-4111,1390,0,0,0,0,0⟩
private def w622 : Row := ⟨-4716,0,0,910,0,0,0⟩
private def w623 : Row := ⟨0,0,0,0,2316,0,0⟩
private def w624 : Row := ⟨0,0,0,-2849,0,0,0⟩
private def w626 : Row := ⟨0,0,0,-11502,0,0,0⟩
private def w628 : Row := ⟨0,5705,0,-6008,1752,0,0⟩
private def w629 : Row := ⟨0,0,0,-394,0,0,0⟩
private def w630 : Row := ⟨-3401,28016,0,0,3396,0,0⟩
private def w631 : Row := ⟨0,0,0,-639,1932,0,0⟩
private def w632 : Row := ⟨0,0,0,-12270,9493,0,0⟩
private def w633 : Row := ⟨-1642,24293,0,-5308,0,0,0⟩
private def w634 : Row := ⟨-3441,-9363,0,-1233,0,0,0⟩
private def w635 : Row := ⟨0,0,0,-12922,28515,0,0⟩
private def w636 : Row := ⟨0,0,0,-19512,0,0,0⟩
private def w638 : Row := ⟨0,0,0,-31654,0,0,0⟩
private def w639 : Row := ⟨0,1855,0,0,0,0,0⟩
private def w640 : Row := ⟨0,294,0,0,0,0,0⟩
private def w642 : Row := ⟨-13518,3586,0,4231,0,0,0⟩
private def w643 : Row := ⟨0,4302,0,3034,0,0,0⟩
private def w645 : Row := ⟨0,782,0,0,0,0,0⟩
private def w646 : Row := ⟨0,35,0,0,0,0,0⟩
private def w647 : Row := ⟨0,0,0,-1536,0,0,0⟩
private def w837 : Row := ⟨0,0,0,-3014,0,0,0⟩
private def w838 : Row := ⟨-24896,571,0,0,0,0,0⟩
private def w839 : Row := ⟨-888,1439,0,-1078,0,0,0⟩
private def w841 : Row := ⟨0,0,0,14014,0,0,0⟩
private def w842 : Row := ⟨-13532,840,0,-3827,0,0,0⟩
private def w846 : Row := ⟨0,0,0,0,1494,0,0⟩
private def w847 : Row := ⟨-35686,-21069,0,3395,0,0,0⟩
private def w848 : Row := ⟨0,9980,0,-6624,0,0,0⟩
private def w849 : Row := ⟨-19529,0,0,0,0,0,0⟩
private def w850 : Row := ⟨-2892,0,0,-7233,0,0,0⟩
private def w851 : Row := ⟨-22835,27672,0,-10653,0,0,0⟩
private def w852 : Row := ⟨-441,31315,0,-18478,0,0,0⟩
private def w854 : Row := ⟨0,12908,0,-13145,3183,0,0⟩
private def w1296 : Row := ⟨0,0,0,978,0,0,0⟩
private def w1300 : Row := ⟨0,0,0,298,0,0,0⟩
private def w1305 : Row := ⟨0,0,0,-1125,0,0,0⟩
private def w1306 : Row := ⟨0,0,0,-8397,0,0,0⟩
private def w1309 : Row := ⟨0,0,0,-5996,0,0,0⟩
private def w1323 : Row := ⟨0,0,0,928,0,0,0⟩
private def w1327 : Row := ⟨0,0,0,983,0,0,0⟩
private def w1332 : Row := ⟨0,0,0,0,41,0,0⟩
private def w1338 : Row := ⟨0,0,0,-56308,0,0,0⟩
private def w1377 : Row := ⟨-165,5933,0,-298,0,0,0⟩
private def w1378 : Row := ⟨0,0,0,-53,0,0,0⟩
private def w1381 : Row := ⟨0,0,0,-340,0,0,0⟩
private def w1383 : Row := ⟨0,0,0,-2549,0,0,0⟩
private def w1384 : Row := ⟨0,0,0,-2251,0,0,0⟩
private def w1396 : Row := ⟨0,7836,0,0,470,0,0⟩
private def w1398 : Row := ⟨0,0,0,-1335,0,0,0⟩
private def w1399 : Row := ⟨0,0,0,-1675,0,0,0⟩
private def w1401 : Row := ⟨0,0,0,-1214,0,0,0⟩
private def w1402 : Row := ⟨0,0,0,-915,0,0,0⟩
private def w1433 : Row := ⟨0,0,0,2935,0,0,0⟩
private def w1436 : Row := ⟨0,0,0,906,0,0,0⟩
private def w1439 : Row := ⟨0,0,0,-5710,0,0,0⟩
private def w1440 : Row := ⟨0,0,0,8811,0,0,0⟩
private def w1442 : Row := ⟨0,0,0,-6941,0,0,0⟩
private def w1446 : Row := ⟨0,0,0,-2074,0,0,0⟩
private def w1448 : Row := ⟨0,0,0,-6659,0,0,0⟩
private def w1485 : Row := ⟨-855,2090,0,-788,0,0,0⟩
private def w1488 : Row := ⟨0,0,0,1364,0,0,0⟩
private def w1490 : Row := ⟨0,0,0,-25337,0,0,0⟩
private def w1495 : Row := ⟨0,0,0,-538,6329,0,0⟩
private def w1496 : Row := ⟨-25639,0,0,0,0,0,0⟩
private def w1498 : Row := ⟨0,0,0,0,8009,0,0⟩
private def w1499 : Row := ⟨0,0,0,6833,0,0,0⟩
private def w1502 : Row := ⟨0,0,0,-63820,0,0,0⟩
private def w1504 : Row := ⟨-1931,207,0,0,0,0,0⟩
private def w1511 : Row := ⟨0,0,0,-331,0,0,0⟩
private def w1701 : Row := ⟨-641,0,0,0,0,0,0⟩
private def w1706 : Row := ⟨0,0,0,-1335,0,0,0⟩
private def w1709 : Row := ⟨0,0,0,-1394,0,0,0⟩
private def w1710 : Row := ⟨-3416,1076,0,0,59,0,0⟩
private def w1711 : Row := ⟨-3427,2490,0,-1714,0,0,0⟩
private def w1712 : Row := ⟨-2415,1497,0,0,0,0,0⟩
private def w1713 : Row := ⟨-2961,1483,0,-622,0,0,0⟩
private def w1714 : Row := ⟨-4720,1762,0,-1335,0,0,0⟩
private def w1716 : Row := ⟨0,0,0,-1395,0,0,0⟩
private def w1718 : Row := ⟨0,0,0,-59,0,0,0⟩

private def part0 (code : Nat) : Row :=
  if code < 15 then (if code < 9 then (if code < 4 then (if code < 1 then (if code == 0 then w0 else default) else (if code < 2 then (if code == 1 then w1 else default) else (if code == 2 then w2 else default))) else (if code < 5 then (if code == 4 then w4 else default) else (if code < 8 then (if code == 5 then w5 else default) else (if code == 8 then w8 else default)))) else (if code < 12 then (if code < 10 then (if code == 9 then w9 else default) else (if code < 11 then (if code == 10 then w10 else default) else (if code == 11 then w11 else default))) else (if code < 13 then (if code == 12 then w12 else default) else (if code < 14 then (if code == 13 then w13 else default) else (if code == 14 then w14 else default))))) else (if code < 32 then (if code < 29 then (if code < 17 then (if code == 15 then w15 else default) else (if code < 27 then (if code == 17 then w17 else default) else (if code == 27 then w27 else default))) else (if code < 30 then (if code == 29 then w29 else default) else (if code < 31 then (if code == 30 then w30 else default) else (if code == 31 then w31 else default)))) else (if code < 35 then (if code < 33 then (if code == 32 then w32 else default) else (if code < 34 then (if code == 33 then w33 else default) else (if code == 34 then w34 else default))) else (if code < 36 then (if code == 35 then w35 else default) else (if code < 37 then (if code == 36 then w36 else default) else (if code == 37 then w37 else default)))))

private def part38 (code : Nat) : Row :=
  if code < 81 then (if code < 45 then (if code < 41 then (if code < 39 then (if code == 38 then w38 else default) else (if code < 40 then (if code == 39 then w39 else default) else (if code == 40 then w40 else default))) else (if code < 42 then (if code == 41 then w41 else default) else (if code < 44 then (if code == 42 then w42 else default) else (if code == 44 then w44 else default)))) else (if code < 49 then (if code < 47 then (if code == 45 then w45 else default) else (if code < 48 then (if code == 47 then w47 else default) else (if code == 48 then w48 else default))) else (if code < 51 then (if code == 49 then w49 else default) else (if code < 52 then (if code == 51 then w51 else default) else (if code == 52 then w52 else default))))) else (if code < 99 then (if code < 87 then (if code < 82 then (if code == 81 then w81 else default) else (if code < 83 then (if code == 82 then w82 else default) else (if code == 83 then w83 else default))) else (if code < 88 then (if code == 87 then w87 else default) else (if code < 89 then (if code == 88 then w88 else default) else (if code == 89 then w89 else default)))) else (if code < 105 then (if code < 100 then (if code == 99 then w99 else default) else (if code < 101 then (if code == 100 then w100 else default) else (if code == 101 then w101 else default))) else (if code < 106 then (if code == 105 then w105 else default) else (if code < 107 then (if code == 106 then w106 else default) else (if code == 107 then w107 else default)))))

private def part135 (code : Nat) : Row :=
  if code < 152 then (if code < 145 then (if code < 140 then (if code < 136 then (if code == 135 then w135 else default) else (if code < 137 then (if code == 136 then w136 else default) else (if code == 137 then w137 else default))) else (if code < 143 then (if code == 140 then w140 else default) else (if code < 144 then (if code == 143 then w143 else default) else (if code == 144 then w144 else default)))) else (if code < 148 then (if code < 146 then (if code == 145 then w145 else default) else (if code < 147 then (if code == 146 then w146 else default) else (if code == 147 then w147 else default))) else (if code < 149 then (if code == 148 then w148 else default) else (if code < 150 then (if code == 149 then w149 else default) else (if code == 150 then w150 else default))))) else (if code < 197 then (if code < 191 then (if code < 189 then (if code == 152 then w152 else default) else (if code < 190 then (if code == 189 then w189 else default) else (if code == 190 then w190 else default))) else (if code < 195 then (if code == 191 then w191 else default) else (if code < 196 then (if code == 195 then w195 else default) else (if code == 196 then w196 else default)))) else (if code < 200 then (if code < 198 then (if code == 197 then w197 else default) else (if code < 199 then (if code == 198 then w198 else default) else (if code == 199 then w199 else default))) else (if code < 204 then (if code == 200 then w200 else default) else (if code < 206 then (if code == 204 then w204 else default) else (if code == 206 then w206 else default)))))

private def part207 (code : Nat) : Row :=
  if code < 422 then (if code < 405 then (if code < 213 then (if code < 208 then (if code == 207 then w207 else default) else (if code < 209 then (if code == 208 then w208 else default) else (if code == 209 then w209 else default))) else (if code < 214 then (if code == 213 then w213 else default) else (if code < 215 then (if code == 214 then w214 else default) else (if code == 215 then w215 else default)))) else (if code < 414 then (if code < 407 then (if code == 405 then w405 else default) else (if code < 413 then (if code == 407 then w407 else default) else (if code == 413 then w413 else default))) else (if code < 416 then (if code == 414 then w414 else default) else (if code < 420 then (if code == 416 then w416 else default) else (if code == 420 then w420 else default))))) else (if code < 461 then (if code < 446 then (if code < 437 then (if code == 422 then w422 else default) else (if code < 440 then (if code == 437 then w437 else default) else (if code == 440 then w440 else default))) else (if code < 449 then (if code == 446 then w446 else default) else (if code < 459 then (if code == 449 then w449 else default) else (if code == 459 then w459 else default)))) else (if code < 465 then (if code < 462 then (if code == 461 then w461 else default) else (if code < 464 then (if code == 462 then w462 else default) else (if code == 464 then w464 else default))) else (if code < 466 then (if code == 465 then w465 else default) else (if code < 467 then (if code == 466 then w466 else default) else (if code == 467 then w467 else default)))))

private def part468 (code : Nat) : Row :=
  if code < 520 then (if code < 477 then (if code < 473 then (if code < 470 then (if code == 468 then w468 else default) else (if code < 472 then (if code == 470 then w470 else default) else (if code == 472 then w472 else default))) else (if code < 474 then (if code == 473 then w473 else default) else (if code < 476 then (if code == 474 then w474 else default) else (if code == 476 then w476 else default)))) else (if code < 515 then (if code < 479 then (if code == 477 then w477 else default) else (if code < 513 then (if code == 479 then w479 else default) else (if code == 513 then w513 else default))) else (if code < 518 then (if code == 515 then w515 else default) else (if code < 519 then (if code == 518 then w518 else default) else (if code == 519 then w519 else default))))) else (if code < 567 then (if code < 534 then (if code < 521 then (if code == 520 then w520 else default) else (if code < 533 then (if code == 521 then w521 else default) else (if code == 533 then w533 else default))) else (if code < 538 then (if code == 534 then w534 else default) else (if code < 539 then (if code == 538 then w538 else default) else (if code == 539 then w539 else default)))) else (if code < 577 then (if code < 575 then (if code == 567 then w567 else default) else (if code < 576 then (if code == 575 then w575 else default) else (if code == 576 then w576 else default))) else (if code < 578 then (if code == 577 then w577 else default) else (if code < 579 then (if code == 578 then w578 else default) else (if code == 579 then w579 else default)))))

private def part580 (code : Nat) : Row :=
  if code < 631 then (if code < 623 then (if code < 584 then (if code < 581 then (if code == 580 then w580 else default) else (if code < 582 then (if code == 581 then w581 else default) else (if code == 582 then w582 else default))) else (if code < 621 then (if code == 584 then w584 else default) else (if code < 622 then (if code == 621 then w621 else default) else (if code == 622 then w622 else default)))) else (if code < 628 then (if code < 624 then (if code == 623 then w623 else default) else (if code < 626 then (if code == 624 then w624 else default) else (if code == 626 then w626 else default))) else (if code < 629 then (if code == 628 then w628 else default) else (if code < 630 then (if code == 629 then w629 else default) else (if code == 630 then w630 else default))))) else (if code < 638 then (if code < 634 then (if code < 632 then (if code == 631 then w631 else default) else (if code < 633 then (if code == 632 then w632 else default) else (if code == 633 then w633 else default))) else (if code < 635 then (if code == 634 then w634 else default) else (if code < 636 then (if code == 635 then w635 else default) else (if code == 636 then w636 else default)))) else (if code < 642 then (if code < 639 then (if code == 638 then w638 else default) else (if code < 640 then (if code == 639 then w639 else default) else (if code == 640 then w640 else default))) else (if code < 643 then (if code == 642 then w642 else default) else (if code < 645 then (if code == 643 then w643 else default) else (if code == 645 then w645 else default)))))

private def part646 (code : Nat) : Row :=
  if code < 851 then (if code < 842 then (if code < 838 then (if code < 647 then (if code == 646 then w646 else default) else (if code < 837 then (if code == 647 then w647 else default) else (if code == 837 then w837 else default))) else (if code < 839 then (if code == 838 then w838 else default) else (if code < 841 then (if code == 839 then w839 else default) else (if code == 841 then w841 else default)))) else (if code < 848 then (if code < 846 then (if code == 842 then w842 else default) else (if code < 847 then (if code == 846 then w846 else default) else (if code == 847 then w847 else default))) else (if code < 849 then (if code == 848 then w848 else default) else (if code < 850 then (if code == 849 then w849 else default) else (if code == 850 then w850 else default))))) else (if code < 1306 then (if code < 1296 then (if code < 852 then (if code == 851 then w851 else default) else (if code < 854 then (if code == 852 then w852 else default) else (if code == 854 then w854 else default))) else (if code < 1300 then (if code == 1296 then w1296 else default) else (if code < 1305 then (if code == 1300 then w1300 else default) else (if code == 1305 then w1305 else default)))) else (if code < 1327 then (if code < 1309 then (if code == 1306 then w1306 else default) else (if code < 1323 then (if code == 1309 then w1309 else default) else (if code == 1323 then w1323 else default))) else (if code < 1332 then (if code == 1327 then w1327 else default) else (if code < 1338 then (if code == 1332 then w1332 else default) else (if code == 1338 then w1338 else default)))))

private def part1377 (code : Nat) : Row :=
  if code < 1439 then (if code < 1398 then (if code < 1383 then (if code < 1378 then (if code == 1377 then w1377 else default) else (if code < 1381 then (if code == 1378 then w1378 else default) else (if code == 1381 then w1381 else default))) else (if code < 1384 then (if code == 1383 then w1383 else default) else (if code < 1396 then (if code == 1384 then w1384 else default) else (if code == 1396 then w1396 else default)))) else (if code < 1402 then (if code < 1399 then (if code == 1398 then w1398 else default) else (if code < 1401 then (if code == 1399 then w1399 else default) else (if code == 1401 then w1401 else default))) else (if code < 1433 then (if code == 1402 then w1402 else default) else (if code < 1436 then (if code == 1433 then w1433 else default) else (if code == 1436 then w1436 else default))))) else (if code < 1488 then (if code < 1446 then (if code < 1440 then (if code == 1439 then w1439 else default) else (if code < 1442 then (if code == 1440 then w1440 else default) else (if code == 1442 then w1442 else default))) else (if code < 1448 then (if code == 1446 then w1446 else default) else (if code < 1485 then (if code == 1448 then w1448 else default) else (if code == 1485 then w1485 else default)))) else (if code < 1496 then (if code < 1490 then (if code == 1488 then w1488 else default) else (if code < 1495 then (if code == 1490 then w1490 else default) else (if code == 1495 then w1495 else default))) else (if code < 1498 then (if code == 1496 then w1496 else default) else (if code < 1499 then (if code == 1498 then w1498 else default) else (if code == 1499 then w1499 else default)))))

private def part1502 (code : Nat) : Row :=
  if code < 1710 then (if code < 1701 then (if code < 1504 then (if code == 1502 then w1502 else default) else (if code < 1511 then (if code == 1504 then w1504 else default) else (if code == 1511 then w1511 else default))) else (if code < 1706 then (if code == 1701 then w1701 else default) else (if code < 1709 then (if code == 1706 then w1706 else default) else (if code == 1709 then w1709 else default)))) else (if code < 1713 then (if code < 1711 then (if code == 1710 then w1710 else default) else (if code < 1712 then (if code == 1711 then w1711 else default) else (if code == 1712 then w1712 else default))) else (if code < 1716 then (if code < 1714 then (if code == 1713 then w1713 else default) else (if code == 1714 then w1714 else default)) else (if code < 1718 then (if code == 1716 then w1716 else default) else (if code == 1718 then w1718 else default))))

def weights (code : Nat) : Row :=
  if code < 468 then (if code < 135 then (if code < 38 then (part0 code) else (part38 code)) else (if code < 207 then (part135 code) else (part207 code))) else (if code < 646 then (if code < 580 then (part468 code) else (part580 code)) else (if code < 1377 then (part646 code) else (if code < 1502 then (part1377 code) else (part1502 code))))

end CH.CompromiseGeneric.Cases.n38_d13_h15_rpooled
