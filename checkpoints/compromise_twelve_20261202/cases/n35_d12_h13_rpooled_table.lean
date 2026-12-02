import checkpoints.compromise_generic_20261201.cg_BudgetTable

namespace CH.CompromiseGeneric.Cases.n35_d12_h13_rpooled
open BudgetTable Four

def shape : Shape := ⟨12,13,9,9,false⟩

private def w0 : Row := ⟨546,461,0,-3165,0,963,0⟩
private def w2 : Row := ⟨0,0,0,-3265,0,1827,0⟩
private def w4 : Row := ⟨0,0,0,0,0,154,0⟩
private def w5 : Row := ⟨0,0,0,-5232,0,0,0⟩
private def w8 : Row := ⟨0,0,0,0,0,2030,0⟩
private def w9 : Row := ⟨0,0,0,0,0,2144,0⟩
private def w10 : Row := ⟨0,8271,0,-8249,0,136,0⟩
private def w11 : Row := ⟨0,0,0,0,0,727,0⟩
private def w12 : Row := ⟨0,0,0,0,0,2529,0⟩
private def w13 : Row := ⟨-3079,0,0,-5891,0,0,0⟩
private def w14 : Row := ⟨0,0,0,0,0,2870,0⟩
private def w15 : Row := ⟨0,0,0,-5494,0,1088,0⟩
private def w27 : Row := ⟨1843,2272,0,-5866,0,1463,0⟩
private def w28 : Row := ⟨0,3012,0,0,0,0,0⟩
private def w29 : Row := ⟨0,0,0,-2943,10907,0,0⟩
private def w30 : Row := ⟨0,0,0,-6003,0,1187,0⟩
private def w31 : Row := ⟨0,8260,0,-1791,0,0,0⟩
private def w32 : Row := ⟨0,0,0,-14668,0,1576,0⟩
private def w33 : Row := ⟨0,0,0,-383,0,1759,0⟩
private def w34 : Row := ⟨3576,0,0,-9058,2548,0,0⟩
private def w35 : Row := ⟨0,0,0,0,0,1943,0⟩
private def w36 : Row := ⟨3654,14255,0,-12065,0,3691,0⟩
private def w37 : Row := ⟨-5182,0,0,-7226,3512,0,0⟩
private def w38 : Row := ⟨0,0,0,-8034,0,3733,0⟩
private def w39 : Row := ⟨-3901,0,0,-13842,0,1803,0⟩
private def w40 : Row := ⟨-3878,0,0,-15522,0,0,0⟩
private def w41 : Row := ⟨0,0,0,-15139,0,2848,0⟩
private def w42 : Row := ⟨0,0,0,-23296,0,3563,0⟩
private def w44 : Row := ⟨0,0,0,-30839,0,3883,0⟩
private def w45 : Row := ⟨0,0,0,0,0,1404,0⟩
private def w46 : Row := ⟨0,0,0,0,0,31,0⟩
private def w47 : Row := ⟨0,0,0,-3177,0,1304,0⟩
private def w48 : Row := ⟨0,19048,0,-2604,0,0,0⟩
private def w49 : Row := ⟨0,16812,0,0,0,0,0⟩
private def w51 : Row := ⟨0,0,0,0,0,413,0⟩
private def w52 : Row := ⟨0,0,0,0,0,1246,0⟩
private def w81 : Row := ⟨0,18669,0,-51104,0,17934,0⟩
private def w82 : Row := ⟨-42782,50208,0,-36007,0,10273,0⟩
private def w83 : Row := ⟨0,0,0,-35794,0,18080,0⟩
private def w87 : Row := ⟨0,0,0,-77919,0,17653,0⟩
private def w88 : Row := ⟨0,39755,0,-71501,0,0,0⟩
private def w89 : Row := ⟨0,0,0,-78707,0,17664,0⟩
private def w99 : Row := ⟨0,59780,0,-35563,0,14118,0⟩
private def w100 : Row := ⟨-24700,62484,0,-12282,0,0,0⟩
private def w101 : Row := ⟨0,0,0,-20123,0,16091,0⟩
private def w105 : Row := ⟨0,12294,0,-24552,0,9115,0⟩
private def w106 : Row := ⟨-8634,8496,0,-17908,0,0,0⟩
private def w107 : Row := ⟨0,0,0,-29568,0,11336,0⟩
private def w135 : Row := ⟨0,0,0,-3386,0,316,0⟩
private def w136 : Row := ⟨0,9209,0,0,0,0,0⟩
private def w137 : Row := ⟨0,0,0,-1476,0,1769,0⟩
private def w140 : Row := ⟨4079,0,0,-17378,0,0,0⟩
private def w144 : Row := ⟨0,2519,0,0,0,1949,0⟩
private def w145 : Row := ⟨-8703,11012,0,-8167,0,0,0⟩
private def w146 : Row := ⟨0,2436,0,0,0,309,0⟩
private def w147 : Row := ⟨0,1781,0,0,0,2019,0⟩
private def w148 : Row := ⟨-12981,3861,0,-17029,0,4878,0⟩
private def w149 : Row := ⟨11828,0,0,-5064,0,4809,0⟩
private def w150 : Row := ⟨0,1133,0,-9209,0,2718,0⟩
private def w152 : Row := ⟨0,0,0,-2838,0,2609,0⟩
private def w189 : Row := ⟨0,13221,0,-45227,25892,0,0⟩
private def w190 : Row := ⟨-2008,69973,0,-69785,0,3431,0⟩
private def w191 : Row := ⟨0,0,0,0,0,6682,0⟩
private def w195 : Row := ⟨-16060,168,0,-32556,19194,0,0⟩
private def w196 : Row := ⟨-14265,25735,0,-46137,0,8016,0⟩
private def w197 : Row := ⟨0,0,0,-3290,0,3916,0⟩
private def w198 : Row := ⟨-20842,6632,0,-24257,12926,2762,0⟩
private def w199 : Row := ⟨-59280,10184,0,-73010,0,5548,0⟩
private def w200 : Row := ⟨0,0,0,-32505,24391,0,0⟩
private def w204 : Row := ⟨-18604,-4497,0,-57210,0,9484,0⟩
private def w206 : Row := ⟨0,0,0,-86253,0,7782,0⟩
private def w207 : Row := ⟨0,20621,0,0,0,2308,0⟩
private def w208 : Row := ⟨0,50333,0,0,0,0,0⟩
private def w209 : Row := ⟨0,6124,0,-23802,0,3252,0⟩
private def w213 : Row := ⟨0,0,0,0,0,2939,0⟩
private def w214 : Row := ⟨2747,32618,0,0,0,0,0⟩
private def w215 : Row := ⟨0,0,0,-36138,0,0,0⟩
private def w405 : Row := ⟨0,0,0,-23209,0,2091,0⟩
private def w407 : Row := ⟨0,14753,0,-21346,0,0,0⟩
private def w413 : Row := ⟨0,0,0,-37077,0,399,0⟩
private def w414 : Row := ⟨-10366,32837,0,-36388,0,5435,0⟩
private def w416 : Row := ⟨0,12951,0,-28372,0,953,0⟩
private def w420 : Row := ⟨-1770,21984,0,-41834,0,4291,0⟩
private def w422 : Row := ⟨0,1462,0,-30954,0,2674,0⟩
private def w440 : Row := ⟨0,0,0,-4386,0,0,0⟩
private def w441 : Row := ⟨0,0,0,1550,0,0,0⟩
private def w443 : Row := ⟨0,0,0,-5148,0,0,0⟩
private def w447 : Row := ⟨0,0,0,0,462,0,0⟩
private def w449 : Row := ⟨0,0,0,-11748,0,0,0⟩
private def w459 : Row := ⟨0,0,0,-3276,0,0,0⟩
private def w461 : Row := ⟨0,0,0,-5846,0,0,0⟩
private def w464 : Row := ⟨0,0,0,-27296,0,0,0⟩
private def w465 : Row := ⟨0,0,0,0,2387,0,0⟩
private def w466 : Row := ⟨0,0,0,-7701,3088,0,0⟩
private def w467 : Row := ⟨0,0,0,-470,5576,0,0⟩
private def w468 : Row := ⟨0,0,0,0,1578,0,0⟩
private def w469 : Row := ⟨0,0,0,-9458,6102,0,0⟩
private def w470 : Row := ⟨0,23801,0,-37049,0,0,0⟩
private def w472 : Row := ⟨0,0,0,0,4264,0,0⟩
private def w473 : Row := ⟨0,0,0,1252,10812,0,0⟩
private def w474 : Row := ⟨0,0,0,-11278,6272,0,0⟩
private def w476 : Row := ⟨0,0,0,-40126,8966,0,0⟩
private def w478 : Row := ⟨0,736,0,0,0,0,0⟩
private def w479 : Row := ⟨0,0,0,-20247,0,0,0⟩
private def w485 : Row := ⟨0,0,0,-16731,0,0,0⟩
private def w513 : Row := ⟨0,0,0,6623,37800,0,0⟩
private def w515 : Row := ⟨0,0,0,-21666,33135,0,0⟩
private def w516 : Row := ⟨0,0,0,0,13857,0,0⟩
private def w518 : Row := ⟨0,0,0,-74454,0,0,0⟩
private def w519 : Row := ⟨0,0,0,0,31580,0,0⟩
private def w520 : Row := ⟨0,0,0,-26423,0,0,0⟩
private def w521 : Row := ⟨0,0,0,-60796,24218,0,0⟩
private def w531 : Row := ⟨0,0,0,9560,4674,0,0⟩
private def w533 : Row := ⟨0,0,0,-19438,12183,0,0⟩
private def w534 : Row := ⟨0,0,0,-1008,0,0,0⟩
private def w538 : Row := ⟨0,0,0,-6185,1008,0,0⟩
private def w539 : Row := ⟨0,0,0,-58023,0,0,0⟩
private def w567 : Row := ⟨0,333,0,0,0,0,0⟩
private def w575 : Row := ⟨0,0,0,-5417,0,0,0⟩
private def w576 : Row := ⟨0,1566,0,0,0,0,0⟩
private def w577 : Row := ⟨-2843,3820,0,-7048,0,0,0⟩
private def w578 : Row := ⟨0,4482,0,-9113,0,0,0⟩
private def w579 : Row := ⟨0,0,0,-189,0,0,0⟩
private def w580 : Row := ⟨275,0,0,0,8874,0,0⟩
private def w582 : Row := ⟨0,0,0,-9587,0,0,0⟩
private def w584 : Row := ⟨0,0,0,-11213,3031,0,0⟩
private def w621 : Row := ⟨-708,9285,0,-10094,0,0,0⟩
private def w622 : Row := ⟨-20555,0,0,2145,4515,0,0⟩
private def w623 : Row := ⟨0,0,0,8616,15026,0,0⟩
private def w624 : Row := ⟨0,0,0,-2364,0,0,0⟩
private def w625 : Row := ⟨-16151,0,0,13273,0,0,0⟩
private def w626 : Row := ⟨0,0,0,-10502,0,0,0⟩
private def w627 : Row := ⟨0,0,0,-2789,0,0,0⟩
private def w628 : Row := ⟨0,10055,0,-21544,0,0,0⟩
private def w630 : Row := ⟨0,36332,0,-6529,1296,0,0⟩
private def w631 : Row := ⟨0,1547,0,-8722,23663,0,0⟩
private def w632 : Row := ⟨0,0,0,-24938,4138,0,0⟩
private def w633 : Row := ⟨-17045,23323,0,-27634,0,0,0⟩
private def w634 : Row := ⟨-19725,-30067,0,-4802,17175,0,0⟩
private def w635 : Row := ⟨0,0,0,-12066,48103,0,0⟩
private def w636 : Row := ⟨0,0,0,-54723,0,0,0⟩
private def w638 : Row := ⟨0,0,0,-67251,0,0,0⟩
private def w639 : Row := ⟨-1668,1045,0,0,0,0,0⟩
private def w641 : Row := ⟨0,0,0,-613,0,0,0⟩
private def w642 : Row := ⟨-14983,6630,0,2798,0,0,0⟩
private def w643 : Row := ⟨-15807,4688,0,0,0,0,0⟩
private def w645 : Row := ⟨0,736,0,0,0,0,0⟩
private def w647 : Row := ⟨0,0,0,-3227,0,0,0⟩
private def w837 : Row := ⟨0,0,0,-7298,0,0,0⟩
private def w838 : Row := ⟨-35045,2547,0,656,0,0,0⟩
private def w839 : Row := ⟨0,0,0,-319,0,0,0⟩
private def w841 : Row := ⟨0,0,0,73539,0,0,0⟩
private def w842 : Row := ⟨-22327,30917,0,-737,0,0,0⟩
private def w846 : Row := ⟨-880,0,0,7274,0,0,0⟩
private def w847 : Row := ⟨-39095,-17272,0,1140,0,0,0⟩
private def w848 : Row := ⟨-5828,10391,0,0,0,0,0⟩
private def w849 : Row := ⟨-19010,14752,0,0,0,0,0⟩
private def w850 : Row := ⟨-10232,0,0,-27633,0,0,0⟩
private def w851 : Row := ⟨-28911,64944,0,-14854,0,0,0⟩
private def w852 : Row := ⟨-9171,42536,0,-19141,0,0,0⟩
private def w854 : Row := ⟨0,988,0,-8245,3869,0,0⟩
private def w1296 : Row := ⟨0,0,0,3540,0,0,0⟩
private def w1297 : Row := ⟨0,0,0,0,892,0,0⟩
private def w1300 : Row := ⟨0,0,0,3540,0,0,0⟩
private def w1306 : Row := ⟨0,0,0,-19812,0,0,0⟩
private def w1308 : Row := ⟨0,0,0,-218,0,0,0⟩
private def w1309 : Row := ⟨0,0,0,-13959,0,0,0⟩
private def w1323 : Row := ⟨0,0,0,0,1070,0,0⟩
private def w1324 : Row := ⟨0,0,0,23326,0,0,0⟩
private def w1327 : Row := ⟨0,0,0,4854,0,0,0⟩
private def w1329 : Row := ⟨0,0,0,-3225,0,0,0⟩
private def w1330 : Row := ⟨0,0,0,-20620,0,0,0⟩
private def w1332 : Row := ⟨0,0,0,5410,4054,0,0⟩
private def w1333 : Row := ⟨0,0,0,-58,0,0,0⟩
private def w1336 : Row := ⟨0,0,0,-3286,0,0,0⟩
private def w1338 : Row := ⟨0,0,0,-64243,0,0,0⟩
private def w1377 : Row := ⟨-1012,13815,0,-3736,0,0,0⟩
private def w1378 : Row := ⟨0,0,0,-2146,0,0,0⟩
private def w1383 : Row := ⟨0,0,0,-14525,0,0,0⟩
private def w1384 : Row := ⟨0,0,0,-10092,0,0,0⟩
private def w1396 : Row := ⟨234,10907,0,-195,4130,0,0⟩
private def w1398 : Row := ⟨0,0,0,-6533,0,0,0⟩
private def w1399 : Row := ⟨0,0,0,-6533,0,0,0⟩
private def w1401 : Row := ⟨0,0,0,-7992,0,0,0⟩
private def w1402 : Row := ⟨0,0,0,-3559,0,0,0⟩
private def w1433 : Row := ⟨0,0,0,3426,0,0,0⟩
private def w1439 : Row := ⟨0,0,0,-50817,0,0,0⟩
private def w1440 : Row := ⟨0,0,0,30188,0,0,0⟩
private def w1442 : Row := ⟨0,0,0,-12153,0,0,0⟩
private def w1446 : Row := ⟨0,0,0,-10807,0,0,0⟩
private def w1448 : Row := ⟨0,0,0,-28366,0,0,0⟩
private def w1485 : Row := ⟨0,8712,0,-5736,0,0,0⟩
private def w1488 : Row := ⟨0,0,0,252,0,0,0⟩
private def w1490 : Row := ⟨0,0,0,-40186,0,0,0⟩
private def w1492 : Row := ⟨0,0,0,-2257,0,0,0⟩
private def w1496 : Row := ⟨-22414,0,0,-27460,2819,0,0⟩
private def w1498 : Row := ⟨0,0,0,0,10866,0,0⟩
private def w1499 : Row := ⟨0,0,0,25325,0,0,0⟩
private def w1502 : Row := ⟨0,0,0,-105056,0,0,0⟩
private def w1504 : Row := ⟨-2806,0,0,0,0,0,0⟩
private def w1511 : Row := ⟨0,0,0,-2635,0,0,0⟩
private def w1701 : Row := ⟨-694,0,0,0,0,0,0⟩
private def w1706 : Row := ⟨0,0,0,-7699,0,0,0⟩
private def w1709 : Row := ⟨0,0,0,-6533,0,0,0⟩
private def w1710 : Row := ⟨-9709,4962,0,0,1335,0,0⟩
private def w1711 : Row := ⟨-9699,9977,0,-10015,0,0,0⟩
private def w1712 : Row := ⟨-7683,10587,0,-4540,0,0,0⟩
private def w1713 : Row := ⟨-11884,2216,0,-4259,0,0,0⟩
private def w1714 : Row := ⟨-16594,8291,0,-6533,0,0,0⟩
private def w1715 : Row := ⟨0,0,0,-1166,0,0,0⟩
private def w1716 : Row := ⟨0,0,0,-8894,70,0,0⟩

private def part0 (code : Nat) : Row :=
  if code < 27 then (if code < 10 then (if code < 5 then (if code < 2 then (if code == 0 then w0 else default) else (if code < 4 then (if code == 2 then w2 else default) else (if code == 4 then w4 else default))) else (if code < 8 then (if code == 5 then w5 else default) else (if code < 9 then (if code == 8 then w8 else default) else (if code == 9 then w9 else default)))) else (if code < 13 then (if code < 11 then (if code == 10 then w10 else default) else (if code < 12 then (if code == 11 then w11 else default) else (if code == 12 then w12 else default))) else (if code < 14 then (if code == 13 then w13 else default) else (if code < 15 then (if code == 14 then w14 else default) else (if code == 15 then w15 else default))))) else (if code < 33 then (if code < 30 then (if code < 28 then (if code == 27 then w27 else default) else (if code < 29 then (if code == 28 then w28 else default) else (if code == 29 then w29 else default))) else (if code < 31 then (if code == 30 then w30 else default) else (if code < 32 then (if code == 31 then w31 else default) else (if code == 32 then w32 else default)))) else (if code < 36 then (if code < 34 then (if code == 33 then w33 else default) else (if code < 35 then (if code == 34 then w34 else default) else (if code == 35 then w35 else default))) else (if code < 37 then (if code == 36 then w36 else default) else (if code < 38 then (if code == 37 then w37 else default) else (if code == 38 then w38 else default)))))

private def part39 (code : Nat) : Row :=
  if code < 81 then (if code < 46 then (if code < 42 then (if code < 40 then (if code == 39 then w39 else default) else (if code < 41 then (if code == 40 then w40 else default) else (if code == 41 then w41 else default))) else (if code < 44 then (if code == 42 then w42 else default) else (if code < 45 then (if code == 44 then w44 else default) else (if code == 45 then w45 else default)))) else (if code < 49 then (if code < 47 then (if code == 46 then w46 else default) else (if code < 48 then (if code == 47 then w47 else default) else (if code == 48 then w48 else default))) else (if code < 51 then (if code == 49 then w49 else default) else (if code < 52 then (if code == 51 then w51 else default) else (if code == 52 then w52 else default))))) else (if code < 99 then (if code < 87 then (if code < 82 then (if code == 81 then w81 else default) else (if code < 83 then (if code == 82 then w82 else default) else (if code == 83 then w83 else default))) else (if code < 88 then (if code == 87 then w87 else default) else (if code < 89 then (if code == 88 then w88 else default) else (if code == 89 then w89 else default)))) else (if code < 105 then (if code < 100 then (if code == 99 then w99 else default) else (if code < 101 then (if code == 100 then w100 else default) else (if code == 101 then w101 else default))) else (if code < 106 then (if code == 105 then w105 else default) else (if code < 107 then (if code == 106 then w106 else default) else (if code == 107 then w107 else default)))))

private def part135 (code : Nat) : Row :=
  if code < 189 then (if code < 146 then (if code < 140 then (if code < 136 then (if code == 135 then w135 else default) else (if code < 137 then (if code == 136 then w136 else default) else (if code == 137 then w137 else default))) else (if code < 144 then (if code == 140 then w140 else default) else (if code < 145 then (if code == 144 then w144 else default) else (if code == 145 then w145 else default)))) else (if code < 149 then (if code < 147 then (if code == 146 then w146 else default) else (if code < 148 then (if code == 147 then w147 else default) else (if code == 148 then w148 else default))) else (if code < 150 then (if code == 149 then w149 else default) else (if code < 152 then (if code == 150 then w150 else default) else (if code == 152 then w152 else default))))) else (if code < 198 then (if code < 195 then (if code < 190 then (if code == 189 then w189 else default) else (if code < 191 then (if code == 190 then w190 else default) else (if code == 191 then w191 else default))) else (if code < 196 then (if code == 195 then w195 else default) else (if code < 197 then (if code == 196 then w196 else default) else (if code == 197 then w197 else default)))) else (if code < 204 then (if code < 199 then (if code == 198 then w198 else default) else (if code < 200 then (if code == 199 then w199 else default) else (if code == 200 then w200 else default))) else (if code < 206 then (if code == 204 then w204 else default) else (if code < 207 then (if code == 206 then w206 else default) else (if code == 207 then w207 else default)))))

private def part208 (code : Nat) : Row :=
  if code < 440 then (if code < 407 then (if code < 214 then (if code < 209 then (if code == 208 then w208 else default) else (if code < 213 then (if code == 209 then w209 else default) else (if code == 213 then w213 else default))) else (if code < 215 then (if code == 214 then w214 else default) else (if code < 405 then (if code == 215 then w215 else default) else (if code == 405 then w405 else default)))) else (if code < 416 then (if code < 413 then (if code == 407 then w407 else default) else (if code < 414 then (if code == 413 then w413 else default) else (if code == 414 then w414 else default))) else (if code < 420 then (if code == 416 then w416 else default) else (if code < 422 then (if code == 420 then w420 else default) else (if code == 422 then w422 else default))))) else (if code < 461 then (if code < 447 then (if code < 441 then (if code == 440 then w440 else default) else (if code < 443 then (if code == 441 then w441 else default) else (if code == 443 then w443 else default))) else (if code < 449 then (if code == 447 then w447 else default) else (if code < 459 then (if code == 449 then w449 else default) else (if code == 459 then w459 else default)))) else (if code < 466 then (if code < 464 then (if code == 461 then w461 else default) else (if code < 465 then (if code == 464 then w464 else default) else (if code == 465 then w465 else default))) else (if code < 467 then (if code == 466 then w466 else default) else (if code < 468 then (if code == 467 then w467 else default) else (if code == 468 then w468 else default)))))

private def part469 (code : Nat) : Row :=
  if code < 518 then (if code < 478 then (if code < 473 then (if code < 470 then (if code == 469 then w469 else default) else (if code < 472 then (if code == 470 then w470 else default) else (if code == 472 then w472 else default))) else (if code < 474 then (if code == 473 then w473 else default) else (if code < 476 then (if code == 474 then w474 else default) else (if code == 476 then w476 else default)))) else (if code < 513 then (if code < 479 then (if code == 478 then w478 else default) else (if code < 485 then (if code == 479 then w479 else default) else (if code == 485 then w485 else default))) else (if code < 515 then (if code == 513 then w513 else default) else (if code < 516 then (if code == 515 then w515 else default) else (if code == 516 then w516 else default))))) else (if code < 534 then (if code < 521 then (if code < 519 then (if code == 518 then w518 else default) else (if code < 520 then (if code == 519 then w519 else default) else (if code == 520 then w520 else default))) else (if code < 531 then (if code == 521 then w521 else default) else (if code < 533 then (if code == 531 then w531 else default) else (if code == 533 then w533 else default)))) else (if code < 567 then (if code < 538 then (if code == 534 then w534 else default) else (if code < 539 then (if code == 538 then w538 else default) else (if code == 539 then w539 else default))) else (if code < 575 then (if code == 567 then w567 else default) else (if code < 576 then (if code == 575 then w575 else default) else (if code == 576 then w576 else default)))))

private def part577 (code : Nat) : Row :=
  if code < 627 then (if code < 621 then (if code < 580 then (if code < 578 then (if code == 577 then w577 else default) else (if code < 579 then (if code == 578 then w578 else default) else (if code == 579 then w579 else default))) else (if code < 582 then (if code == 580 then w580 else default) else (if code < 584 then (if code == 582 then w582 else default) else (if code == 584 then w584 else default)))) else (if code < 624 then (if code < 622 then (if code == 621 then w621 else default) else (if code < 623 then (if code == 622 then w622 else default) else (if code == 623 then w623 else default))) else (if code < 625 then (if code == 624 then w624 else default) else (if code < 626 then (if code == 625 then w625 else default) else (if code == 626 then w626 else default))))) else (if code < 634 then (if code < 631 then (if code < 628 then (if code == 627 then w627 else default) else (if code < 630 then (if code == 628 then w628 else default) else (if code == 630 then w630 else default))) else (if code < 632 then (if code == 631 then w631 else default) else (if code < 633 then (if code == 632 then w632 else default) else (if code == 633 then w633 else default)))) else (if code < 638 then (if code < 635 then (if code == 634 then w634 else default) else (if code < 636 then (if code == 635 then w635 else default) else (if code == 636 then w636 else default))) else (if code < 639 then (if code == 638 then w638 else default) else (if code < 641 then (if code == 639 then w639 else default) else (if code == 641 then w641 else default)))))

private def part642 (code : Nat) : Row :=
  if code < 849 then (if code < 839 then (if code < 647 then (if code < 643 then (if code == 642 then w642 else default) else (if code < 645 then (if code == 643 then w643 else default) else (if code == 645 then w645 else default))) else (if code < 837 then (if code == 647 then w647 else default) else (if code < 838 then (if code == 837 then w837 else default) else (if code == 838 then w838 else default)))) else (if code < 846 then (if code < 841 then (if code == 839 then w839 else default) else (if code < 842 then (if code == 841 then w841 else default) else (if code == 842 then w842 else default))) else (if code < 847 then (if code == 846 then w846 else default) else (if code < 848 then (if code == 847 then w847 else default) else (if code == 848 then w848 else default))))) else (if code < 1297 then (if code < 852 then (if code < 850 then (if code == 849 then w849 else default) else (if code < 851 then (if code == 850 then w850 else default) else (if code == 851 then w851 else default))) else (if code < 854 then (if code == 852 then w852 else default) else (if code < 1296 then (if code == 854 then w854 else default) else (if code == 1296 then w1296 else default)))) else (if code < 1308 then (if code < 1300 then (if code == 1297 then w1297 else default) else (if code < 1306 then (if code == 1300 then w1300 else default) else (if code == 1306 then w1306 else default))) else (if code < 1309 then (if code == 1308 then w1308 else default) else (if code < 1323 then (if code == 1309 then w1309 else default) else (if code == 1323 then w1323 else default)))))

private def part1324 (code : Nat) : Row :=
  if code < 1396 then (if code < 1336 then (if code < 1330 then (if code < 1327 then (if code == 1324 then w1324 else default) else (if code < 1329 then (if code == 1327 then w1327 else default) else (if code == 1329 then w1329 else default))) else (if code < 1332 then (if code == 1330 then w1330 else default) else (if code < 1333 then (if code == 1332 then w1332 else default) else (if code == 1333 then w1333 else default)))) else (if code < 1378 then (if code < 1338 then (if code == 1336 then w1336 else default) else (if code < 1377 then (if code == 1338 then w1338 else default) else (if code == 1377 then w1377 else default))) else (if code < 1383 then (if code == 1378 then w1378 else default) else (if code < 1384 then (if code == 1383 then w1383 else default) else (if code == 1384 then w1384 else default))))) else (if code < 1439 then (if code < 1401 then (if code < 1398 then (if code == 1396 then w1396 else default) else (if code < 1399 then (if code == 1398 then w1398 else default) else (if code == 1399 then w1399 else default))) else (if code < 1402 then (if code == 1401 then w1401 else default) else (if code < 1433 then (if code == 1402 then w1402 else default) else (if code == 1433 then w1433 else default)))) else (if code < 1446 then (if code < 1440 then (if code == 1439 then w1439 else default) else (if code < 1442 then (if code == 1440 then w1440 else default) else (if code == 1442 then w1442 else default))) else (if code < 1448 then (if code == 1446 then w1446 else default) else (if code < 1485 then (if code == 1448 then w1448 else default) else (if code == 1485 then w1485 else default)))))

private def part1488 (code : Nat) : Row :=
  if code < 1701 then (if code < 1498 then (if code < 1492 then (if code < 1490 then (if code == 1488 then w1488 else default) else (if code == 1490 then w1490 else default)) else (if code < 1496 then (if code == 1492 then w1492 else default) else (if code == 1496 then w1496 else default))) else (if code < 1502 then (if code < 1499 then (if code == 1498 then w1498 else default) else (if code == 1499 then w1499 else default)) else (if code < 1504 then (if code == 1502 then w1502 else default) else (if code < 1511 then (if code == 1504 then w1504 else default) else (if code == 1511 then w1511 else default))))) else (if code < 1712 then (if code < 1709 then (if code < 1706 then (if code == 1701 then w1701 else default) else (if code == 1706 then w1706 else default)) else (if code < 1710 then (if code == 1709 then w1709 else default) else (if code < 1711 then (if code == 1710 then w1710 else default) else (if code == 1711 then w1711 else default)))) else (if code < 1714 then (if code < 1713 then (if code == 1712 then w1712 else default) else (if code == 1713 then w1713 else default)) else (if code < 1715 then (if code == 1714 then w1714 else default) else (if code < 1716 then (if code == 1715 then w1715 else default) else (if code == 1716 then w1716 else default)))))

def weights (code : Nat) : Row :=
  if code < 469 then (if code < 135 then (if code < 39 then (part0 code) else (part39 code)) else (if code < 208 then (part135 code) else (part208 code))) else (if code < 642 then (if code < 577 then (part469 code) else (part577 code)) else (if code < 1324 then (part642 code) else (if code < 1488 then (part1324 code) else (part1488 code))))

end CH.CompromiseGeneric.Cases.n35_d12_h13_rpooled
