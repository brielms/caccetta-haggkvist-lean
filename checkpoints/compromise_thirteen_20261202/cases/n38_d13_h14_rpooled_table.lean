import checkpoints.compromise_generic_20261201.cg_BudgetTable

namespace CH.CompromiseGeneric.Cases.n38_d13_h14_rpooled
open BudgetTable Four

def shape : Shape := ⟨13,14,10,10,false⟩

private def w0 : Row := ⟨1423,1830,0,0,0,289,0⟩
private def w1 : Row := ⟨0,0,0,-7369,0,4297,0⟩
private def w2 : Row := ⟨0,0,0,-6645,0,2613,0⟩
private def w4 : Row := ⟨0,0,0,0,0,1780,0⟩
private def w5 : Row := ⟨0,0,0,-10873,0,0,0⟩
private def w8 : Row := ⟨0,0,0,0,0,4936,0⟩
private def w9 : Row := ⟨3510,0,0,0,0,3670,0⟩
private def w10 : Row := ⟨0,3248,0,-8255,0,0,0⟩
private def w11 : Row := ⟨0,543,0,0,0,392,0⟩
private def w12 : Row := ⟨0,0,0,0,0,8321,0⟩
private def w13 : Row := ⟨-19032,0,0,-834,0,0,0⟩
private def w14 : Row := ⟨0,0,0,0,0,7717,0⟩
private def w15 : Row := ⟨0,0,0,-11515,0,1550,0⟩
private def w27 : Row := ⟨2970,5110,0,-4223,0,2731,0⟩
private def w28 : Row := ⟨0,0,0,0,2609,656,0⟩
private def w29 : Row := ⟨0,0,0,-18905,7315,1261,0⟩
private def w30 : Row := ⟨0,0,0,0,0,3202,0⟩
private def w31 : Row := ⟨-3696,12322,0,-9049,0,0,0⟩
private def w32 : Row := ⟨0,0,0,-21205,0,2403,0⟩
private def w33 : Row := ⟨0,0,0,-7680,0,4301,0⟩
private def w34 : Row := ⟨2403,0,0,-18279,13011,0,0⟩
private def w35 : Row := ⟨0,0,0,0,0,5178,0⟩
private def w36 : Row := ⟨6284,21462,0,-5830,0,3068,0⟩
private def w37 : Row := ⟨-3185,1206,0,-10358,13482,0,0⟩
private def w38 : Row := ⟨0,0,0,-25319,0,628,0⟩
private def w39 : Row := ⟨-5723,0,0,-14495,0,3229,0⟩
private def w40 : Row := ⟨-13610,0,0,-26068,0,0,0⟩
private def w41 : Row := ⟨0,0,0,-22903,0,2910,0⟩
private def w42 : Row := ⟨0,0,0,-33619,0,4864,0⟩
private def w44 : Row := ⟨0,0,0,-53031,0,4571,0⟩
private def w45 : Row := ⟨0,0,0,0,0,197,0⟩
private def w46 : Row := ⟨0,0,0,0,0,2268,0⟩
private def w47 : Row := ⟨0,0,0,-12959,0,1048,0⟩
private def w48 : Row := ⟨0,7516,0,0,0,468,0⟩
private def w49 : Row := ⟨0,14809,0,0,0,0,0⟩
private def w51 : Row := ⟨0,0,0,0,0,371,0⟩
private def w52 : Row := ⟨0,0,0,0,0,5917,0⟩
private def w81 : Row := ⟨0,38682,0,-94065,0,26513,0⟩
private def w82 : Row := ⟨-34918,68302,0,-43938,0,2416,0⟩
private def w83 : Row := ⟨0,0,0,-47413,0,26053,0⟩
private def w87 : Row := ⟨0,0,0,-97886,0,22725,0⟩
private def w88 : Row := ⟨0,31190,0,-116408,0,0,0⟩
private def w89 : Row := ⟨0,0,0,-103319,0,16883,0⟩
private def w99 : Row := ⟨-5943,59542,0,-43186,0,17386,0⟩
private def w100 : Row := ⟨-29122,65414,0,-9144,0,0,0⟩
private def w101 : Row := ⟨0,0,0,-10484,0,26189,0⟩
private def w105 : Row := ⟨0,3179,0,-17738,0,9335,0⟩
private def w106 : Row := ⟨-8404,0,0,-22870,0,0,0⟩
private def w107 : Row := ⟨0,0,0,-59362,0,14771,0⟩
private def w135 : Row := ⟨0,0,0,-22,0,1254,0⟩
private def w136 : Row := ⟨2781,16230,0,0,16594,0,0⟩
private def w137 : Row := ⟨0,4028,0,-10450,0,3023,0⟩
private def w140 : Row := ⟨0,0,0,-18461,0,0,0⟩
private def w143 : Row := ⟨0,0,0,0,0,433,0⟩
private def w144 : Row := ⟨0,1929,0,0,894,0,0⟩
private def w145 : Row := ⟨-4294,3617,0,-21791,0,0,0⟩
private def w146 : Row := ⟨0,6224,0,0,0,2361,0⟩
private def w147 : Row := ⟨0,0,0,0,20445,1777,0⟩
private def w148 : Row := ⟨-13792,12594,0,-30207,0,11285,0⟩
private def w149 : Row := ⟨6633,0,0,-22730,0,13619,0⟩
private def w150 : Row := ⟨0,1466,0,-37248,0,3023,0⟩
private def w152 : Row := ⟨0,0,0,-9784,0,6593,0⟩
private def w189 : Row := ⟨0,4186,0,-76579,21809,0,0⟩
private def w190 : Row := ⟨-724,113884,0,-113253,0,1920,0⟩
private def w191 : Row := ⟨0,0,0,-17563,0,9122,0⟩
private def w195 : Row := ⟨-12254,0,0,-46215,17745,0,0⟩
private def w196 : Row := ⟨-9153,38060,0,-59646,0,11376,0⟩
private def w197 : Row := ⟨0,0,0,-21772,0,3345,0⟩
private def w198 : Row := ⟨-33572,31744,0,-33810,21820,0,0⟩
private def w199 : Row := ⟨-60438,0,0,-84837,0,0,0⟩
private def w200 : Row := ⟨0,0,0,-90638,5660,0,0⟩
private def w204 : Row := ⟨-5809,0,0,-97333,0,8034,0⟩
private def w206 : Row := ⟨0,0,0,-111321,11611,8267,0⟩
private def w207 : Row := ⟨0,50846,0,0,20400,3054,0⟩
private def w208 : Row := ⟨0,87036,0,-3438,0,0,0⟩
private def w209 : Row := ⟨0,4885,0,-3531,14106,9902,0⟩
private def w214 : Row := ⟨25826,62964,0,-12970,0,0,0⟩
private def w215 : Row := ⟨0,4621,0,-51459,0,0,0⟩
private def w405 : Row := ⟨0,0,0,-35823,0,5822,0⟩
private def w407 : Row := ⟨0,30345,0,-38743,0,0,0⟩
private def w413 : Row := ⟨0,0,0,-71805,0,0,0⟩
private def w414 : Row := ⟨-25614,35459,0,-42632,0,10851,0⟩
private def w416 : Row := ⟨0,14265,0,-36194,0,0,0⟩
private def w420 : Row := ⟨-9301,22825,0,-51808,0,6177,0⟩
private def w422 : Row := ⟨0,0,0,-38405,0,0,0⟩
private def w434 : Row := ⟨0,0,0,-11307,0,0,0⟩
private def w437 : Row := ⟨0,0,0,-11343,0,0,0⟩
private def w440 : Row := ⟨0,0,0,-7265,0,0,0⟩
private def w441 : Row := ⟨0,0,0,15846,0,0,0⟩
private def w442 : Row := ⟨0,0,0,-4050,0,0,0⟩
private def w443 : Row := ⟨0,0,0,-26306,0,0,0⟩
private def w446 : Row := ⟨0,0,0,-7356,981,0,0⟩
private def w447 : Row := ⟨0,0,0,0,889,0,0⟩
private def w449 : Row := ⟨0,0,0,-33483,0,0,0⟩
private def w459 : Row := ⟨0,0,0,-17334,0,0,0⟩
private def w461 : Row := ⟨0,0,0,-2555,9233,0,0⟩
private def w464 : Row := ⟨0,0,0,-34551,0,0,0⟩
private def w465 : Row := ⟨0,0,0,0,6218,0,0⟩
private def w466 : Row := ⟨0,0,0,-17595,0,0,0⟩
private def w467 : Row := ⟨0,0,0,-37036,0,0,0⟩
private def w468 : Row := ⟨0,0,0,-1643,3544,0,0⟩
private def w469 : Row := ⟨0,0,0,-9406,31552,0,0⟩
private def w470 : Row := ⟨0,27035,0,-41074,0,0,0⟩
private def w472 : Row := ⟨0,0,0,0,21284,0,0⟩
private def w473 : Row := ⟨0,0,0,0,20011,0,0⟩
private def w474 : Row := ⟨0,0,0,-21681,0,0,0⟩
private def w476 : Row := ⟨0,0,0,-42948,6620,0,0⟩
private def w479 : Row := ⟨0,0,0,-12683,0,0,0⟩
private def w485 : Row := ⟨0,0,0,-11170,0,0,0⟩
private def w513 : Row := ⟨0,0,0,9313,64300,0,0⟩
private def w515 : Row := ⟨0,0,0,-38979,50395,0,0⟩
private def w516 : Row := ⟨0,0,0,0,24191,0,0⟩
private def w517 : Row := ⟨0,0,0,16489,0,0,0⟩
private def w518 : Row := ⟨0,0,0,-98679,0,0,0⟩
private def w519 : Row := ⟨0,0,0,0,55119,0,0⟩
private def w520 : Row := ⟨0,0,0,-63271,0,0,0⟩
private def w521 : Row := ⟨0,0,0,-101769,35625,0,0⟩
private def w531 : Row := ⟨0,0,0,19037,1717,0,0⟩
private def w533 : Row := ⟨0,0,0,-33646,5184,0,0⟩
private def w534 : Row := ⟨0,0,0,-5426,0,0,0⟩
private def w538 : Row := ⟨0,0,0,-25431,6002,0,0⟩
private def w539 : Row := ⟨0,0,0,-101578,0,0,0⟩
private def w567 : Row := ⟨0,309,0,0,0,0,0⟩
private def w568 : Row := ⟨0,0,0,5910,0,0,0⟩
private def w572 : Row := ⟨0,0,0,-11347,0,0,0⟩
private def w575 : Row := ⟨0,0,0,-32872,0,0,0⟩
private def w576 : Row := ⟨-262,3563,0,-3681,3681,0,0⟩
private def w577 : Row := ⟨-11411,0,0,-15361,0,0,0⟩
private def w578 : Row := ⟨-13553,1781,0,-16116,0,0,0⟩
private def w579 : Row := ⟨252,3164,0,-5354,0,0,0⟩
private def w580 : Row := ⟨0,0,0,0,29600,0,0⟩
private def w581 : Row := ⟨0,0,0,0,13196,0,0⟩
private def w582 : Row := ⟨0,0,0,-21135,0,0,0⟩
private def w584 : Row := ⟨0,0,0,-30003,0,0,0⟩
private def w621 : Row := ⟨-7172,11763,0,-11822,0,0,0⟩
private def w622 : Row := ⟨-28664,0,0,9062,11324,0,0⟩
private def w623 : Row := ⟨0,0,0,18706,32514,0,0⟩
private def w624 : Row := ⟨0,0,0,0,1699,0,0⟩
private def w625 : Row := ⟨-23140,0,0,23703,0,0,0⟩
private def w626 : Row := ⟨0,0,0,-18413,0,0,0⟩
private def w627 : Row := ⟨0,0,0,-4543,8224,0,0⟩
private def w628 : Row := ⟨0,0,0,-1948,0,0,0⟩
private def w630 : Row := ⟨0,45275,0,0,6590,0,0⟩
private def w631 : Row := ⟨-7314,7580,0,-16474,50149,0,0⟩
private def w632 : Row := ⟨0,0,0,-45679,0,0,0⟩
private def w633 : Row := ⟨-21664,37247,0,-35465,0,0,0⟩
private def w634 : Row := ⟨-45465,-44330,0,-7276,45100,0,0⟩
private def w635 : Row := ⟨0,0,0,-8493,81983,0,0⟩
private def w636 : Row := ⟨0,0,0,-57872,0,0,0⟩
private def w638 : Row := ⟨0,0,0,-87711,0,0,0⟩
private def w639 : Row := ⟨0,3206,0,0,0,0,0⟩
private def w640 : Row := ⟨0,249,0,0,0,0,0⟩
private def w641 : Row := ⟨0,0,0,-22773,0,0,0⟩
private def w642 : Row := ⟨-28575,6284,0,11893,0,0,0⟩
private def w643 : Row := ⟨-32618,10130,0,0,0,0,0⟩
private def w645 : Row := ⟨0,683,0,0,0,0,0⟩
private def w837 : Row := ⟨0,0,0,-5732,23010,0,0⟩
private def w838 : Row := ⟨-73664,3071,0,0,0,0,0⟩
private def w839 : Row := ⟨0,5474,0,0,0,0,0⟩
private def w841 : Row := ⟨0,0,0,118977,0,0,0⟩
private def w842 : Row := ⟨-12340,35776,0,-8993,0,0,0⟩
private def w846 : Row := ⟨-17005,0,0,22624,13043,0,0⟩
private def w847 : Row := ⟨-41656,-13734,0,4924,0,0,0⟩
private def w848 : Row := ⟨0,15674,0,0,0,0,0⟩
private def w849 : Row := ⟨-48185,20253,0,0,13107,0,0⟩
private def w850 : Row := ⟨-13066,3959,0,-41536,0,0,0⟩
private def w851 : Row := ⟨-10257,89003,0,-4148,11328,0,0⟩
private def w852 : Row := ⟨-977,65195,0,-19652,15104,0,0⟩
private def w854 : Row := ⟨0,255,0,-9720,401,0,0⟩
private def w1296 : Row := ⟨0,0,0,18335,0,0,0⟩
private def w1297 : Row := ⟨0,0,0,7689,3445,0,0⟩
private def w1300 : Row := ⟨0,0,0,6717,0,0,0⟩
private def w1306 : Row := ⟨0,0,0,-33663,0,0,0⟩
private def w1308 : Row := ⟨0,0,0,-9582,0,0,0⟩
private def w1309 : Row := ⟨0,0,0,-26682,0,0,0⟩
private def w1323 : Row := ⟨0,0,0,-11373,0,0,0⟩
private def w1324 : Row := ⟨0,0,0,30139,0,0,0⟩
private def w1330 : Row := ⟨0,0,0,-38242,0,0,0⟩
private def w1332 : Row := ⟨0,0,0,6617,4117,0,0⟩
private def w1335 : Row := ⟨0,0,0,-1804,0,0,0⟩
private def w1336 : Row := ⟨0,0,0,-6969,0,0,0⟩
private def w1338 : Row := ⟨0,0,0,-78929,0,0,0⟩
private def w1344 : Row := ⟨0,0,0,17450,0,0,0⟩
private def w1345 : Row := ⟨0,0,0,6854,0,0,0⟩
private def w1348 : Row := ⟨0,0,0,-6775,0,0,0⟩
private def w1377 : Row := ⟨-4237,20538,0,-10812,0,0,0⟩
private def w1378 : Row := ⟨0,0,0,-5841,0,0,0⟩
private def w1380 : Row := ⟨0,0,0,-134,0,0,0⟩
private def w1383 : Row := ⟨0,0,0,-25790,0,0,0⟩
private def w1384 : Row := ⟨0,0,0,-17374,0,0,0⟩
private def w1395 : Row := ⟨0,0,0,-2078,0,0,0⟩
private def w1396 : Row := ⟨1356,20152,0,-7685,1127,0,0⟩
private def w1398 : Row := ⟨0,0,0,-8974,0,0,0⟩
private def w1399 : Row := ⟨0,0,0,-8840,0,0,0⟩
private def w1401 : Row := ⟨0,0,0,-16950,0,0,0⟩
private def w1402 : Row := ⟨0,0,0,-8534,0,0,0⟩
private def w1433 : Row := ⟨0,0,0,8450,0,0,0⟩
private def w1439 : Row := ⟨0,0,0,-77673,0,0,0⟩
private def w1440 : Row := ⟨0,0,0,51965,0,0,0⟩
private def w1442 : Row := ⟨0,0,0,-34430,0,0,0⟩
private def w1446 : Row := ⟨0,0,0,-16399,0,0,0⟩
private def w1448 : Row := ⟨0,0,0,-33932,0,0,0⟩
private def w1485 : Row := ⟨-17498,13102,0,-3249,0,0,0⟩
private def w1487 : Row := ⟨0,0,0,0,2098,0,0⟩
private def w1490 : Row := ⟨0,0,0,-55019,0,0,0⟩
private def w1492 : Row := ⟨0,0,0,-1672,0,0,0⟩
private def w1493 : Row := ⟨0,0,0,-6864,0,0,0⟩
private def w1496 : Row := ⟨-30784,0,0,-50808,0,0,0⟩
private def w1498 : Row := ⟨0,0,0,-1445,8387,0,0⟩
private def w1499 : Row := ⟨0,0,0,39107,0,0,0⟩
private def w1502 : Row := ⟨0,0,0,-144660,0,0,0⟩
private def w1504 : Row := ⟨-6674,0,0,0,0,0,0⟩
private def w1505 : Row := ⟨0,0,0,-3450,0,0,0⟩
private def w1510 : Row := ⟨0,0,0,3500,0,0,0⟩
private def w1511 : Row := ⟨0,0,0,-28494,0,0,0⟩
private def w1701 : Row := ⟨-641,0,0,0,0,0,0⟩
private def w1705 : Row := ⟨0,0,0,0,2918,0,0⟩
private def w1706 : Row := ⟨0,0,0,-12701,0,0,0⟩
private def w1709 : Row := ⟨0,0,0,-8840,0,0,0⟩
private def w1710 : Row := ⟨-14907,7345,0,0,207,0,0⟩
private def w1711 : Row := ⟨-14377,15153,0,-14402,0,0,0⟩
private def w1712 : Row := ⟨-13904,19836,0,-8010,0,0,0⟩
private def w1713 : Row := ⟨-18882,0,0,-8443,0,0,0⟩
private def w1714 : Row := ⟨-27575,17329,0,-8840,0,0,0⟩
private def w1715 : Row := ⟨0,0,0,-3861,0,0,0⟩
private def w1716 : Row := ⟨0,0,0,-13879,244,0,0⟩

private def part0 (code : Nat) : Row :=
  if code < 15 then (if code < 9 then (if code < 4 then (if code < 1 then (if code == 0 then w0 else default) else (if code < 2 then (if code == 1 then w1 else default) else (if code == 2 then w2 else default))) else (if code < 5 then (if code == 4 then w4 else default) else (if code < 8 then (if code == 5 then w5 else default) else (if code == 8 then w8 else default)))) else (if code < 12 then (if code < 10 then (if code == 9 then w9 else default) else (if code < 11 then (if code == 10 then w10 else default) else (if code == 11 then w11 else default))) else (if code < 13 then (if code == 12 then w12 else default) else (if code < 14 then (if code == 13 then w13 else default) else (if code == 14 then w14 else default))))) else (if code < 32 then (if code < 29 then (if code < 27 then (if code == 15 then w15 else default) else (if code < 28 then (if code == 27 then w27 else default) else (if code == 28 then w28 else default))) else (if code < 30 then (if code == 29 then w29 else default) else (if code < 31 then (if code == 30 then w30 else default) else (if code == 31 then w31 else default)))) else (if code < 35 then (if code < 33 then (if code == 32 then w32 else default) else (if code < 34 then (if code == 33 then w33 else default) else (if code == 34 then w34 else default))) else (if code < 36 then (if code == 35 then w35 else default) else (if code < 37 then (if code == 36 then w36 else default) else (if code == 37 then w37 else default)))))

private def part38 (code : Nat) : Row :=
  if code < 52 then (if code < 45 then (if code < 41 then (if code < 39 then (if code == 38 then w38 else default) else (if code < 40 then (if code == 39 then w39 else default) else (if code == 40 then w40 else default))) else (if code < 42 then (if code == 41 then w41 else default) else (if code < 44 then (if code == 42 then w42 else default) else (if code == 44 then w44 else default)))) else (if code < 48 then (if code < 46 then (if code == 45 then w45 else default) else (if code < 47 then (if code == 46 then w46 else default) else (if code == 47 then w47 else default))) else (if code < 49 then (if code == 48 then w48 else default) else (if code < 51 then (if code == 49 then w49 else default) else (if code == 51 then w51 else default))))) else (if code < 89 then (if code < 83 then (if code < 81 then (if code == 52 then w52 else default) else (if code < 82 then (if code == 81 then w81 else default) else (if code == 82 then w82 else default))) else (if code < 87 then (if code == 83 then w83 else default) else (if code < 88 then (if code == 87 then w87 else default) else (if code == 88 then w88 else default)))) else (if code < 101 then (if code < 99 then (if code == 89 then w89 else default) else (if code < 100 then (if code == 99 then w99 else default) else (if code == 100 then w100 else default))) else (if code < 105 then (if code == 101 then w101 else default) else (if code < 106 then (if code == 105 then w105 else default) else (if code == 106 then w106 else default)))))

private def part107 (code : Nat) : Row :=
  if code < 150 then (if code < 144 then (if code < 137 then (if code < 135 then (if code == 107 then w107 else default) else (if code < 136 then (if code == 135 then w135 else default) else (if code == 136 then w136 else default))) else (if code < 140 then (if code == 137 then w137 else default) else (if code < 143 then (if code == 140 then w140 else default) else (if code == 143 then w143 else default)))) else (if code < 147 then (if code < 145 then (if code == 144 then w144 else default) else (if code < 146 then (if code == 145 then w145 else default) else (if code == 146 then w146 else default))) else (if code < 148 then (if code == 147 then w147 else default) else (if code < 149 then (if code == 148 then w148 else default) else (if code == 149 then w149 else default))))) else (if code < 196 then (if code < 190 then (if code < 152 then (if code == 150 then w150 else default) else (if code < 189 then (if code == 152 then w152 else default) else (if code == 189 then w189 else default))) else (if code < 191 then (if code == 190 then w190 else default) else (if code < 195 then (if code == 191 then w191 else default) else (if code == 195 then w195 else default)))) else (if code < 199 then (if code < 197 then (if code == 196 then w196 else default) else (if code < 198 then (if code == 197 then w197 else default) else (if code == 198 then w198 else default))) else (if code < 200 then (if code == 199 then w199 else default) else (if code < 204 then (if code == 200 then w200 else default) else (if code == 204 then w204 else default)))))

private def part206 (code : Nat) : Row :=
  if code < 422 then (if code < 405 then (if code < 209 then (if code < 207 then (if code == 206 then w206 else default) else (if code < 208 then (if code == 207 then w207 else default) else (if code == 208 then w208 else default))) else (if code < 214 then (if code == 209 then w209 else default) else (if code < 215 then (if code == 214 then w214 else default) else (if code == 215 then w215 else default)))) else (if code < 414 then (if code < 407 then (if code == 405 then w405 else default) else (if code < 413 then (if code == 407 then w407 else default) else (if code == 413 then w413 else default))) else (if code < 416 then (if code == 414 then w414 else default) else (if code < 420 then (if code == 416 then w416 else default) else (if code == 420 then w420 else default))))) else (if code < 443 then (if code < 440 then (if code < 434 then (if code == 422 then w422 else default) else (if code < 437 then (if code == 434 then w434 else default) else (if code == 437 then w437 else default))) else (if code < 441 then (if code == 440 then w440 else default) else (if code < 442 then (if code == 441 then w441 else default) else (if code == 442 then w442 else default)))) else (if code < 449 then (if code < 446 then (if code == 443 then w443 else default) else (if code < 447 then (if code == 446 then w446 else default) else (if code == 447 then w447 else default))) else (if code < 459 then (if code == 449 then w449 else default) else (if code < 461 then (if code == 459 then w459 else default) else (if code == 461 then w461 else default)))))

private def part464 (code : Nat) : Row :=
  if code < 485 then (if code < 470 then (if code < 467 then (if code < 465 then (if code == 464 then w464 else default) else (if code < 466 then (if code == 465 then w465 else default) else (if code == 466 then w466 else default))) else (if code < 468 then (if code == 467 then w467 else default) else (if code < 469 then (if code == 468 then w468 else default) else (if code == 469 then w469 else default)))) else (if code < 474 then (if code < 472 then (if code == 470 then w470 else default) else (if code < 473 then (if code == 472 then w472 else default) else (if code == 473 then w473 else default))) else (if code < 476 then (if code == 474 then w474 else default) else (if code < 479 then (if code == 476 then w476 else default) else (if code == 479 then w479 else default))))) else (if code < 519 then (if code < 516 then (if code < 513 then (if code == 485 then w485 else default) else (if code < 515 then (if code == 513 then w513 else default) else (if code == 515 then w515 else default))) else (if code < 517 then (if code == 516 then w516 else default) else (if code < 518 then (if code == 517 then w517 else default) else (if code == 518 then w518 else default)))) else (if code < 531 then (if code < 520 then (if code == 519 then w519 else default) else (if code < 521 then (if code == 520 then w520 else default) else (if code == 521 then w521 else default))) else (if code < 533 then (if code == 531 then w531 else default) else (if code < 534 then (if code == 533 then w533 else default) else (if code == 534 then w534 else default)))))

private def part538 (code : Nat) : Row :=
  if code < 582 then (if code < 576 then (if code < 568 then (if code < 539 then (if code == 538 then w538 else default) else (if code < 567 then (if code == 539 then w539 else default) else (if code == 567 then w567 else default))) else (if code < 572 then (if code == 568 then w568 else default) else (if code < 575 then (if code == 572 then w572 else default) else (if code == 575 then w575 else default)))) else (if code < 579 then (if code < 577 then (if code == 576 then w576 else default) else (if code < 578 then (if code == 577 then w577 else default) else (if code == 578 then w578 else default))) else (if code < 580 then (if code == 579 then w579 else default) else (if code < 581 then (if code == 580 then w580 else default) else (if code == 581 then w581 else default))))) else (if code < 625 then (if code < 622 then (if code < 584 then (if code == 582 then w582 else default) else (if code < 621 then (if code == 584 then w584 else default) else (if code == 621 then w621 else default))) else (if code < 623 then (if code == 622 then w622 else default) else (if code < 624 then (if code == 623 then w623 else default) else (if code == 624 then w624 else default)))) else (if code < 628 then (if code < 626 then (if code == 625 then w625 else default) else (if code < 627 then (if code == 626 then w626 else default) else (if code == 627 then w627 else default))) else (if code < 630 then (if code == 628 then w628 else default) else (if code < 631 then (if code == 630 then w630 else default) else (if code == 631 then w631 else default)))))

private def part632 (code : Nat) : Row :=
  if code < 837 then (if code < 639 then (if code < 635 then (if code < 633 then (if code == 632 then w632 else default) else (if code < 634 then (if code == 633 then w633 else default) else (if code == 634 then w634 else default))) else (if code < 636 then (if code == 635 then w635 else default) else (if code < 638 then (if code == 636 then w636 else default) else (if code == 638 then w638 else default)))) else (if code < 642 then (if code < 640 then (if code == 639 then w639 else default) else (if code < 641 then (if code == 640 then w640 else default) else (if code == 641 then w641 else default))) else (if code < 643 then (if code == 642 then w642 else default) else (if code < 645 then (if code == 643 then w643 else default) else (if code == 645 then w645 else default))))) else (if code < 847 then (if code < 841 then (if code < 838 then (if code == 837 then w837 else default) else (if code < 839 then (if code == 838 then w838 else default) else (if code == 839 then w839 else default))) else (if code < 842 then (if code == 841 then w841 else default) else (if code < 846 then (if code == 842 then w842 else default) else (if code == 846 then w846 else default)))) else (if code < 850 then (if code < 848 then (if code == 847 then w847 else default) else (if code < 849 then (if code == 848 then w848 else default) else (if code == 849 then w849 else default))) else (if code < 851 then (if code == 850 then w850 else default) else (if code < 852 then (if code == 851 then w851 else default) else (if code == 852 then w852 else default)))))

private def part854 (code : Nat) : Row :=
  if code < 1336 then (if code < 1309 then (if code < 1300 then (if code < 1296 then (if code == 854 then w854 else default) else (if code < 1297 then (if code == 1296 then w1296 else default) else (if code == 1297 then w1297 else default))) else (if code < 1306 then (if code == 1300 then w1300 else default) else (if code < 1308 then (if code == 1306 then w1306 else default) else (if code == 1308 then w1308 else default)))) else (if code < 1330 then (if code < 1323 then (if code == 1309 then w1309 else default) else (if code < 1324 then (if code == 1323 then w1323 else default) else (if code == 1324 then w1324 else default))) else (if code < 1332 then (if code == 1330 then w1330 else default) else (if code < 1335 then (if code == 1332 then w1332 else default) else (if code == 1335 then w1335 else default))))) else (if code < 1378 then (if code < 1345 then (if code < 1338 then (if code == 1336 then w1336 else default) else (if code < 1344 then (if code == 1338 then w1338 else default) else (if code == 1344 then w1344 else default))) else (if code < 1348 then (if code == 1345 then w1345 else default) else (if code < 1377 then (if code == 1348 then w1348 else default) else (if code == 1377 then w1377 else default)))) else (if code < 1384 then (if code < 1380 then (if code == 1378 then w1378 else default) else (if code < 1383 then (if code == 1380 then w1380 else default) else (if code == 1383 then w1383 else default))) else (if code < 1395 then (if code == 1384 then w1384 else default) else (if code < 1396 then (if code == 1395 then w1395 else default) else (if code == 1396 then w1396 else default)))))

private def part1398 (code : Nat) : Row :=
  if code < 1490 then (if code < 1440 then (if code < 1402 then (if code < 1399 then (if code == 1398 then w1398 else default) else (if code < 1401 then (if code == 1399 then w1399 else default) else (if code == 1401 then w1401 else default))) else (if code < 1433 then (if code == 1402 then w1402 else default) else (if code < 1439 then (if code == 1433 then w1433 else default) else (if code == 1439 then w1439 else default)))) else (if code < 1448 then (if code < 1442 then (if code == 1440 then w1440 else default) else (if code < 1446 then (if code == 1442 then w1442 else default) else (if code == 1446 then w1446 else default))) else (if code < 1485 then (if code == 1448 then w1448 else default) else (if code < 1487 then (if code == 1485 then w1485 else default) else (if code == 1487 then w1487 else default))))) else (if code < 1502 then (if code < 1496 then (if code < 1492 then (if code == 1490 then w1490 else default) else (if code < 1493 then (if code == 1492 then w1492 else default) else (if code == 1493 then w1493 else default))) else (if code < 1498 then (if code == 1496 then w1496 else default) else (if code < 1499 then (if code == 1498 then w1498 else default) else (if code == 1499 then w1499 else default)))) else (if code < 1510 then (if code < 1504 then (if code == 1502 then w1502 else default) else (if code < 1505 then (if code == 1504 then w1504 else default) else (if code == 1505 then w1505 else default))) else (if code < 1511 then (if code == 1510 then w1510 else default) else (if code < 1701 then (if code == 1511 then w1511 else default) else (if code == 1701 then w1701 else default)))))

private def part1705 (code : Nat) : Row :=
  if code < 1712 then (if code < 1709 then (if code < 1706 then (if code == 1705 then w1705 else default) else (if code == 1706 then w1706 else default)) else (if code < 1710 then (if code == 1709 then w1709 else default) else (if code < 1711 then (if code == 1710 then w1710 else default) else (if code == 1711 then w1711 else default)))) else (if code < 1714 then (if code < 1713 then (if code == 1712 then w1712 else default) else (if code == 1713 then w1713 else default)) else (if code < 1715 then (if code == 1714 then w1714 else default) else (if code < 1716 then (if code == 1715 then w1715 else default) else (if code == 1716 then w1716 else default))))

def weights (code : Nat) : Row :=
  if code < 538 then (if code < 107 then (if code < 38 then (part0 code) else (part38 code)) else (if code < 206 then (part107 code) else (if code < 464 then (part206 code) else (part464 code)))) else (if code < 854 then (if code < 632 then (part538 code) else (part632 code)) else (if code < 1398 then (part854 code) else (if code < 1705 then (part1398 code) else (part1705 code))))

end CH.CompromiseGeneric.Cases.n38_d13_h14_rpooled
