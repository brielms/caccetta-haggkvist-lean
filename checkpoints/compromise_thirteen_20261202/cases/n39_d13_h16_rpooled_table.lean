import checkpoints.compromise_generic_20261201.cg_BudgetTable

namespace CH.CompromiseGeneric.Cases.n39_d13_h16_rpooled
open BudgetTable Four

def shape : Shape := ⟨13,16,9,9,false⟩

private def w0 : Row := ⟨0,4281,0,-14602,0,0,0⟩
private def w1 : Row := ⟨0,0,0,0,0,2108,0⟩
private def w2 : Row := ⟨0,0,0,0,0,12967,0⟩
private def w4 : Row := ⟨0,0,0,0,0,11185,0⟩
private def w5 : Row := ⟨0,0,0,-10974,0,0,0⟩
private def w8 : Row := ⟨0,0,0,0,0,11709,0⟩
private def w9 : Row := ⟨7172,0,0,-2562,0,2494,0⟩
private def w10 : Row := ⟨-2118,5277,0,0,0,264,0⟩
private def w11 : Row := ⟨0,0,0,0,0,3496,0⟩
private def w12 : Row := ⟨0,0,0,0,0,1325,0⟩
private def w13 : Row := ⟨-31871,0,0,-5715,0,0,0⟩
private def w14 : Row := ⟨0,0,0,0,0,12350,0⟩
private def w15 : Row := ⟨0,0,0,-3479,0,963,0⟩
private def w17 : Row := ⟨0,0,0,-11910,0,0,0⟩
private def w27 : Row := ⟨5911,5735,0,-5995,0,3702,0⟩
private def w29 : Row := ⟨0,0,0,-3704,0,0,0⟩
private def w30 : Row := ⟨0,0,0,-9547,0,2286,0⟩
private def w31 : Row := ⟨0,10,0,0,0,0,0⟩
private def w32 : Row := ⟨0,0,0,-15700,0,1543,0⟩
private def w33 : Row := ⟨0,0,0,0,0,3499,0⟩
private def w34 : Row := ⟨0,0,0,-5742,471,0,0⟩
private def w35 : Row := ⟨0,0,0,0,0,229,0⟩
private def w36 : Row := ⟨5111,8411,0,-5997,0,5443,0⟩
private def w37 : Row := ⟨-6480,149,0,0,1732,0,0⟩
private def w38 : Row := ⟨0,0,0,-8008,0,3348,0⟩
private def w39 : Row := ⟨-3522,0,0,-12221,0,1354,0⟩
private def w40 : Row := ⟨-5481,0,0,-9454,0,0,0⟩
private def w41 : Row := ⟨0,0,0,-14852,0,2517,0⟩
private def w42 : Row := ⟨0,0,0,-19145,0,2899,0⟩
private def w44 : Row := ⟨0,0,0,-31077,0,3212,0⟩
private def w45 : Row := ⟨0,0,0,0,0,2436,0⟩
private def w48 : Row := ⟨14216,41432,0,0,0,0,0⟩
private def w49 : Row := ⟨0,30419,0,0,0,0,0⟩
private def w51 : Row := ⟨0,0,0,0,0,653,0⟩
private def w81 : Row := ⟨887,34706,0,-52940,0,19204,0⟩
private def w82 : Row := ⟨-33063,92061,0,-43905,0,8256,0⟩
private def w83 : Row := ⟨0,0,0,-58136,0,18531,0⟩
private def w87 : Row := ⟨0,0,0,-99519,0,20854,0⟩
private def w88 : Row := ⟨0,67295,0,-86809,0,9071,0⟩
private def w89 : Row := ⟨0,0,0,-109745,0,18662,0⟩
private def w99 : Row := ⟨0,98830,0,-26047,0,15354,0⟩
private def w100 : Row := ⟨-25809,95697,0,-5923,0,0,0⟩
private def w101 : Row := ⟨0,0,0,-21004,0,13435,0⟩
private def w105 : Row := ⟨-361,14075,0,-20446,0,9109,0⟩
private def w106 : Row := ⟨-1173,0,0,-15089,0,0,0⟩
private def w107 : Row := ⟨0,0,0,-31158,0,8437,0⟩
private def w135 : Row := ⟨0,0,0,0,0,5257,0⟩
private def w136 : Row := ⟨0,66043,0,0,0,0,0⟩
private def w137 : Row := ⟨0,593,0,0,0,3782,0⟩
private def w140 : Row := ⟨0,12791,0,-26566,0,2068,0⟩
private def w143 : Row := ⟨0,0,0,0,0,709,0⟩
private def w144 : Row := ⟨0,12177,0,0,0,1302,0⟩
private def w145 : Row := ⟨-12989,10741,0,-12612,0,2049,0⟩
private def w146 : Row := ⟨0,247,0,0,0,1064,0⟩
private def w147 : Row := ⟨0,3980,0,0,0,0,0⟩
private def w148 : Row := ⟨0,0,0,-19240,0,4026,0⟩
private def w149 : Row := ⟨7404,0,0,0,0,4739,0⟩
private def w150 : Row := ⟨0,1121,0,-10362,0,4184,0⟩
private def w152 : Row := ⟨0,0,0,0,0,3591,0⟩
private def w189 : Row := ⟨0,0,0,-44390,14122,0,0⟩
private def w190 : Row := ⟨8480,59371,0,-64788,0,4460,0⟩
private def w191 : Row := ⟨0,0,0,0,0,2819,0⟩
private def w195 : Row := ⟨-14334,0,0,-25052,16024,0,0⟩
private def w196 : Row := ⟨-4738,31128,0,-40722,0,10346,0⟩
private def w197 : Row := ⟨0,0,0,0,0,1840,0⟩
private def w198 : Row := ⟨-41844,0,0,-12105,379,5225,0⟩
private def w199 : Row := ⟨-103581,0,0,-87298,0,9140,0⟩
private def w200 : Row := ⟨0,0,0,-43740,9996,0,0⟩
private def w204 : Row := ⟨-10757,-4631,0,-52474,0,9887,0⟩
private def w206 : Row := ⟨28405,0,0,-97712,0,9060,0⟩
private def w207 : Row := ⟨-1028,63683,0,0,0,0,0⟩
private def w208 : Row := ⟨6036,87333,0,0,0,0,0⟩
private def w209 : Row := ⟨0,3907,0,-15297,0,7254,0⟩
private def w213 : Row := ⟨0,0,0,-18020,0,1480,0⟩
private def w214 : Row := ⟨19966,45756,0,0,0,3090,0⟩
private def w215 : Row := ⟨0,3808,0,-29952,0,2760,0⟩
private def w405 : Row := ⟨0,0,0,-62025,0,5951,0⟩
private def w407 : Row := ⟨0,55470,0,-64603,0,5167,0⟩
private def w413 : Row := ⟨0,0,0,-74343,0,5815,0⟩
private def w414 : Row := ⟨0,62239,0,-73287,0,10533,0⟩
private def w416 : Row := ⟨0,32870,0,-45673,0,5961,0⟩
private def w420 : Row := ⟨0,64829,0,-76342,0,9845,0⟩
private def w422 : Row := ⟨0,35459,0,-48728,0,5273,0⟩
private def w437 : Row := ⟨0,0,0,-2600,0,0,0⟩
private def w440 : Row := ⟨0,0,0,-13949,0,0,0⟩
private def w441 : Row := ⟨0,0,0,686,0,0,0⟩
private def w447 : Row := ⟨0,0,0,961,0,0,0⟩
private def w449 : Row := ⟨0,0,0,-14839,0,0,0⟩
private def w459 : Row := ⟨0,0,0,-5677,0,0,0⟩
private def w461 : Row := ⟨0,0,0,-35347,0,0,0⟩
private def w464 : Row := ⟨0,0,0,-33385,0,0,0⟩
private def w466 : Row := ⟨0,0,0,-8487,958,0,0⟩
private def w467 : Row := ⟨0,0,0,-7851,0,0,0⟩
private def w468 : Row := ⟨0,0,0,0,4055,0,0⟩
private def w469 : Row := ⟨0,0,0,-1730,0,0,0⟩
private def w470 : Row := ⟨-286,56424,0,-46872,0,0,0⟩
private def w473 : Row := ⟨0,0,0,29914,0,0,0⟩
private def w474 : Row := ⟨0,0,0,-18570,0,0,0⟩
private def w476 : Row := ⟨0,0,0,-62394,4216,0,0⟩
private def w479 : Row := ⟨0,0,0,-30589,0,0,0⟩
private def w485 : Row := ⟨0,0,0,-13968,0,0,0⟩
private def w513 : Row := ⟨0,0,0,3222,0,0,0⟩
private def w515 : Row := ⟨0,0,0,-9272,890,0,0⟩
private def w518 : Row := ⟨0,0,0,-90351,0,0,0⟩
private def w519 : Row := ⟨0,0,0,0,21887,0,0⟩
private def w520 : Row := ⟨0,0,0,-15380,0,0,0⟩
private def w521 : Row := ⟨0,0,0,-80848,0,0,0⟩
private def w531 : Row := ⟨0,0,0,2021,0,0,0⟩
private def w533 : Row := ⟨0,0,0,-16140,0,0,0⟩
private def w534 : Row := ⟨0,0,0,-6524,0,0,0⟩
private def w538 : Row := ⟨0,0,0,-3427,12384,0,0⟩
private def w539 : Row := ⟨0,0,0,-64125,0,0,0⟩
private def w567 : Row := ⟨0,48,0,-534,0,0,0⟩
private def w575 : Row := ⟨0,0,0,0,1523,0,0⟩
private def w576 : Row := ⟨0,2103,0,0,0,0,0⟩
private def w577 : Row := ⟨-13817,0,0,-3883,0,0,0⟩
private def w578 : Row := ⟨-1184,1154,0,-2710,0,0,0⟩
private def w579 : Row := ⟨0,0,0,-488,0,0,0⟩
private def w580 : Row := ⟨4951,0,0,0,0,0,0⟩
private def w582 : Row := ⟨0,0,0,-9146,0,0,0⟩
private def w584 : Row := ⟨0,0,0,-20349,235,0,0⟩
private def w621 : Row := ⟨-6370,2128,0,0,0,0,0⟩
private def w622 : Row := ⟨-2606,0,0,3682,0,0,0⟩
private def w623 : Row := ⟨0,0,0,0,5067,0,0⟩
private def w624 : Row := ⟨0,0,0,-3671,5020,0,0⟩
private def w625 : Row := ⟨-2634,-1098,0,17905,0,0,0⟩
private def w626 : Row := ⟨0,0,0,-25452,0,0,0⟩
private def w628 : Row := ⟨0,10094,0,-14188,0,0,0⟩
private def w630 : Row := ⟨0,36497,0,-6262,219,0,0⟩
private def w631 : Row := ⟨10618,0,0,0,0,0,0⟩
private def w632 : Row := ⟨0,0,0,-32874,0,0,0⟩
private def w633 : Row := ⟨-8024,27518,0,-21510,0,0,0⟩
private def w634 : Row := ⟨-22148,-25839,0,-1769,0,0,0⟩
private def w635 : Row := ⟨0,0,0,-28542,41461,0,0⟩
private def w636 : Row := ⟨0,0,0,-35074,0,0,0⟩
private def w638 : Row := ⟨0,0,0,-65252,0,0,0⟩
private def w639 : Row := ⟨0,2011,0,0,0,0,0⟩
private def w642 : Row := ⟨-3944,19537,0,0,0,0,0⟩
private def w643 : Row := ⟨0,9716,0,0,0,0,0⟩
private def w645 : Row := ⟨0,1006,0,0,0,0,0⟩
private def w837 : Row := ⟨0,0,0,9108,1729,0,0⟩
private def w838 : Row := ⟨-64289,0,0,13588,0,0,0⟩
private def w839 : Row := ⟨0,2946,0,0,0,0,0⟩
private def w841 : Row := ⟨0,0,0,186884,0,0,0⟩
private def w842 : Row := ⟨-69778,0,0,0,0,0,0⟩
private def w846 : Row := ⟨0,0,0,10255,0,0,0⟩
private def w847 : Row := ⟨-57272,-38202,0,0,0,0,0⟩
private def w848 : Row := ⟨0,37377,0,-30018,0,0,0⟩
private def w849 : Row := ⟨-58461,0,0,0,0,0,0⟩
private def w850 : Row := ⟨-10194,-2035,0,-38389,0,0,0⟩
private def w851 : Row := ⟨-68789,60943,0,-2326,0,0,0⟩
private def w852 : Row := ⟨0,99725,0,-52757,0,0,0⟩
private def w854 : Row := ⟨0,40527,0,-24852,7365,0,0⟩
private def w1296 : Row := ⟨0,0,0,2406,0,0,0⟩
private def w1300 : Row := ⟨0,0,0,1605,0,0,0⟩
private def w1305 : Row := ⟨0,0,0,-9244,0,0,0⟩
private def w1306 : Row := ⟨0,0,0,-34552,0,0,0⟩
private def w1309 : Row := ⟨0,0,0,-21298,0,0,0⟩
private def w1323 : Row := ⟨0,0,0,0,6447,0,0⟩
private def w1324 : Row := ⟨0,0,0,10004,0,0,0⟩
private def w1326 : Row := ⟨0,0,0,12477,0,0,0⟩
private def w1327 : Row := ⟨0,0,0,12498,0,0,0⟩
private def w1330 : Row := ⟨0,0,0,-23865,0,0,0⟩
private def w1336 : Row := ⟨0,0,0,-4915,0,0,0⟩
private def w1338 : Row := ⟨0,0,0,-103183,0,0,0⟩
private def w1345 : Row := ⟨0,0,0,6053,0,0,0⟩
private def w1348 : Row := ⟨0,0,0,-5769,0,0,0⟩
private def w1377 : Row := ⟨0,27276,0,-2149,0,0,0⟩
private def w1378 : Row := ⟨0,0,0,-304,0,0,0⟩
private def w1380 : Row := ⟨0,0,0,-126,0,0,0⟩
private def w1383 : Row := ⟨0,0,0,-3021,0,0,0⟩
private def w1384 : Row := ⟨0,0,0,-890,0,0,0⟩
private def w1396 : Row := ⟨0,30200,0,-1879,0,0,0⟩
private def w1398 : Row := ⟨0,0,0,-1016,0,0,0⟩
private def w1399 : Row := ⟨0,0,0,-890,0,0,0⟩
private def w1401 : Row := ⟨0,0,0,-2131,0,0,0⟩
private def w1431 : Row := ⟨0,0,0,4753,0,0,0⟩
private def w1433 : Row := ⟨0,0,0,2304,0,0,0⟩
private def w1439 : Row := ⟨0,0,0,-39410,0,0,0⟩
private def w1440 : Row := ⟨0,0,0,12510,0,0,0⟩
private def w1442 : Row := ⟨0,0,0,-10732,0,0,0⟩
private def w1446 : Row := ⟨0,0,0,-16172,0,0,0⟩
private def w1448 : Row := ⟨0,0,0,-25623,0,0,0⟩
private def w1485 : Row := ⟨-3352,2884,0,0,0,0,0⟩
private def w1490 : Row := ⟨0,0,0,-58363,0,0,0⟩
private def w1491 : Row := ⟨0,0,0,-1780,0,0,0⟩
private def w1496 : Row := ⟨-3142,41037,0,-20882,0,0,0⟩
private def w1498 : Row := ⟨0,0,0,-386,0,0,0⟩
private def w1499 : Row := ⟨0,0,0,47952,0,0,0⟩
private def w1500 : Row := ⟨0,0,0,5087,0,0,0⟩
private def w1502 : Row := ⟨0,0,0,-145200,0,0,0⟩
private def w1504 : Row := ⟨0,1438,0,0,0,0,0⟩
private def w1511 : Row := ⟨0,0,0,-34939,0,0,0⟩
private def w1701 : Row := ⟨-3214,3716,0,0,0,0,0⟩
private def w1702 : Row := ⟨0,0,0,924,0,0,0⟩
private def w1703 : Row := ⟨0,0,0,0,1001,0,0⟩
private def w1705 : Row := ⟨0,0,0,-162,0,0,0⟩
private def w1706 : Row := ⟨0,0,0,-2532,0,0,0⟩
private def w1709 : Row := ⟨0,0,0,-890,0,0,0⟩
private def w1710 : Row := ⟨-12832,12961,0,0,0,0,0⟩
private def w1711 : Row := ⟨-12452,14451,0,-1976,0,0,0⟩
private def w1712 : Row := ⟨-6466,9196,0,-2565,0,0,0⟩
private def w1713 : Row := ⟨-7730,3477,0,-1659,0,0,0⟩
private def w1714 : Row := ⟨-12304,11909,0,-1052,0,0,0⟩
private def w1715 : Row := ⟨0,0,0,-1641,0,0,0⟩
private def w1716 : Row := ⟨0,0,0,-2452,0,0,0⟩

private def part0 (code : Nat) : Row :=
  if code < 15 then (if code < 9 then (if code < 4 then (if code < 1 then (if code == 0 then w0 else default) else (if code < 2 then (if code == 1 then w1 else default) else (if code == 2 then w2 else default))) else (if code < 5 then (if code == 4 then w4 else default) else (if code < 8 then (if code == 5 then w5 else default) else (if code == 8 then w8 else default)))) else (if code < 12 then (if code < 10 then (if code == 9 then w9 else default) else (if code < 11 then (if code == 10 then w10 else default) else (if code == 11 then w11 else default))) else (if code < 13 then (if code == 12 then w12 else default) else (if code < 14 then (if code == 13 then w13 else default) else (if code == 14 then w14 else default))))) else (if code < 32 then (if code < 29 then (if code < 17 then (if code == 15 then w15 else default) else (if code < 27 then (if code == 17 then w17 else default) else (if code == 27 then w27 else default))) else (if code < 30 then (if code == 29 then w29 else default) else (if code < 31 then (if code == 30 then w30 else default) else (if code == 31 then w31 else default)))) else (if code < 35 then (if code < 33 then (if code == 32 then w32 else default) else (if code < 34 then (if code == 33 then w33 else default) else (if code == 34 then w34 else default))) else (if code < 36 then (if code == 35 then w35 else default) else (if code < 37 then (if code == 36 then w36 else default) else (if code == 37 then w37 else default)))))

private def part38 (code : Nat) : Row :=
  if code < 83 then (if code < 45 then (if code < 41 then (if code < 39 then (if code == 38 then w38 else default) else (if code < 40 then (if code == 39 then w39 else default) else (if code == 40 then w40 else default))) else (if code < 42 then (if code == 41 then w41 else default) else (if code < 44 then (if code == 42 then w42 else default) else (if code == 44 then w44 else default)))) else (if code < 51 then (if code < 48 then (if code == 45 then w45 else default) else (if code < 49 then (if code == 48 then w48 else default) else (if code == 49 then w49 else default))) else (if code < 81 then (if code == 51 then w51 else default) else (if code < 82 then (if code == 81 then w81 else default) else (if code == 82 then w82 else default))))) else (if code < 101 then (if code < 89 then (if code < 87 then (if code == 83 then w83 else default) else (if code < 88 then (if code == 87 then w87 else default) else (if code == 88 then w88 else default))) else (if code < 99 then (if code == 89 then w89 else default) else (if code < 100 then (if code == 99 then w99 else default) else (if code == 100 then w100 else default)))) else (if code < 107 then (if code < 105 then (if code == 101 then w101 else default) else (if code < 106 then (if code == 105 then w105 else default) else (if code == 106 then w106 else default))) else (if code < 135 then (if code == 107 then w107 else default) else (if code < 136 then (if code == 135 then w135 else default) else (if code == 136 then w136 else default)))))

private def part137 (code : Nat) : Row :=
  if code < 190 then (if code < 147 then (if code < 144 then (if code < 140 then (if code == 137 then w137 else default) else (if code < 143 then (if code == 140 then w140 else default) else (if code == 143 then w143 else default))) else (if code < 145 then (if code == 144 then w144 else default) else (if code < 146 then (if code == 145 then w145 else default) else (if code == 146 then w146 else default)))) else (if code < 150 then (if code < 148 then (if code == 147 then w147 else default) else (if code < 149 then (if code == 148 then w148 else default) else (if code == 149 then w149 else default))) else (if code < 152 then (if code == 150 then w150 else default) else (if code < 189 then (if code == 152 then w152 else default) else (if code == 189 then w189 else default))))) else (if code < 199 then (if code < 196 then (if code < 191 then (if code == 190 then w190 else default) else (if code < 195 then (if code == 191 then w191 else default) else (if code == 195 then w195 else default))) else (if code < 197 then (if code == 196 then w196 else default) else (if code < 198 then (if code == 197 then w197 else default) else (if code == 198 then w198 else default)))) else (if code < 206 then (if code < 200 then (if code == 199 then w199 else default) else (if code < 204 then (if code == 200 then w200 else default) else (if code == 204 then w204 else default))) else (if code < 207 then (if code == 206 then w206 else default) else (if code < 208 then (if code == 207 then w207 else default) else (if code == 208 then w208 else default)))))

private def part209 (code : Nat) : Row :=
  if code < 440 then (if code < 413 then (if code < 215 then (if code < 213 then (if code == 209 then w209 else default) else (if code < 214 then (if code == 213 then w213 else default) else (if code == 214 then w214 else default))) else (if code < 405 then (if code == 215 then w215 else default) else (if code < 407 then (if code == 405 then w405 else default) else (if code == 407 then w407 else default)))) else (if code < 420 then (if code < 414 then (if code == 413 then w413 else default) else (if code < 416 then (if code == 414 then w414 else default) else (if code == 416 then w416 else default))) else (if code < 422 then (if code == 420 then w420 else default) else (if code < 437 then (if code == 422 then w422 else default) else (if code == 437 then w437 else default))))) else (if code < 464 then (if code < 449 then (if code < 441 then (if code == 440 then w440 else default) else (if code < 447 then (if code == 441 then w441 else default) else (if code == 447 then w447 else default))) else (if code < 459 then (if code == 449 then w449 else default) else (if code < 461 then (if code == 459 then w459 else default) else (if code == 461 then w461 else default)))) else (if code < 468 then (if code < 466 then (if code == 464 then w464 else default) else (if code < 467 then (if code == 466 then w466 else default) else (if code == 467 then w467 else default))) else (if code < 469 then (if code == 468 then w468 else default) else (if code < 470 then (if code == 469 then w469 else default) else (if code == 470 then w470 else default)))))

private def part473 (code : Nat) : Row :=
  if code < 533 then (if code < 515 then (if code < 479 then (if code < 474 then (if code == 473 then w473 else default) else (if code < 476 then (if code == 474 then w474 else default) else (if code == 476 then w476 else default))) else (if code < 485 then (if code == 479 then w479 else default) else (if code < 513 then (if code == 485 then w485 else default) else (if code == 513 then w513 else default)))) else (if code < 520 then (if code < 518 then (if code == 515 then w515 else default) else (if code < 519 then (if code == 518 then w518 else default) else (if code == 519 then w519 else default))) else (if code < 521 then (if code == 520 then w520 else default) else (if code < 531 then (if code == 521 then w521 else default) else (if code == 531 then w531 else default))))) else (if code < 576 then (if code < 539 then (if code < 534 then (if code == 533 then w533 else default) else (if code < 538 then (if code == 534 then w534 else default) else (if code == 538 then w538 else default))) else (if code < 567 then (if code == 539 then w539 else default) else (if code < 575 then (if code == 567 then w567 else default) else (if code == 575 then w575 else default)))) else (if code < 579 then (if code < 577 then (if code == 576 then w576 else default) else (if code < 578 then (if code == 577 then w577 else default) else (if code == 578 then w578 else default))) else (if code < 580 then (if code == 579 then w579 else default) else (if code < 582 then (if code == 580 then w580 else default) else (if code == 582 then w582 else default)))))

private def part584 (code : Nat) : Row :=
  if code < 634 then (if code < 626 then (if code < 623 then (if code < 621 then (if code == 584 then w584 else default) else (if code < 622 then (if code == 621 then w621 else default) else (if code == 622 then w622 else default))) else (if code < 624 then (if code == 623 then w623 else default) else (if code < 625 then (if code == 624 then w624 else default) else (if code == 625 then w625 else default)))) else (if code < 631 then (if code < 628 then (if code == 626 then w626 else default) else (if code < 630 then (if code == 628 then w628 else default) else (if code == 630 then w630 else default))) else (if code < 632 then (if code == 631 then w631 else default) else (if code < 633 then (if code == 632 then w632 else default) else (if code == 633 then w633 else default))))) else (if code < 643 then (if code < 638 then (if code < 635 then (if code == 634 then w634 else default) else (if code < 636 then (if code == 635 then w635 else default) else (if code == 636 then w636 else default))) else (if code < 639 then (if code == 638 then w638 else default) else (if code < 642 then (if code == 639 then w639 else default) else (if code == 642 then w642 else default)))) else (if code < 838 then (if code < 645 then (if code == 643 then w643 else default) else (if code < 837 then (if code == 645 then w645 else default) else (if code == 837 then w837 else default))) else (if code < 839 then (if code == 838 then w838 else default) else (if code < 841 then (if code == 839 then w839 else default) else (if code == 841 then w841 else default)))))

private def part842 (code : Nat) : Row :=
  if code < 1306 then (if code < 851 then (if code < 848 then (if code < 846 then (if code == 842 then w842 else default) else (if code < 847 then (if code == 846 then w846 else default) else (if code == 847 then w847 else default))) else (if code < 849 then (if code == 848 then w848 else default) else (if code < 850 then (if code == 849 then w849 else default) else (if code == 850 then w850 else default)))) else (if code < 1296 then (if code < 852 then (if code == 851 then w851 else default) else (if code < 854 then (if code == 852 then w852 else default) else (if code == 854 then w854 else default))) else (if code < 1300 then (if code == 1296 then w1296 else default) else (if code < 1305 then (if code == 1300 then w1300 else default) else (if code == 1305 then w1305 else default))))) else (if code < 1330 then (if code < 1324 then (if code < 1309 then (if code == 1306 then w1306 else default) else (if code < 1323 then (if code == 1309 then w1309 else default) else (if code == 1323 then w1323 else default))) else (if code < 1326 then (if code == 1324 then w1324 else default) else (if code < 1327 then (if code == 1326 then w1326 else default) else (if code == 1327 then w1327 else default)))) else (if code < 1345 then (if code < 1336 then (if code == 1330 then w1330 else default) else (if code < 1338 then (if code == 1336 then w1336 else default) else (if code == 1338 then w1338 else default))) else (if code < 1348 then (if code == 1345 then w1345 else default) else (if code < 1377 then (if code == 1348 then w1348 else default) else (if code == 1377 then w1377 else default)))))

private def part1378 (code : Nat) : Row :=
  if code < 1442 then (if code < 1399 then (if code < 1384 then (if code < 1380 then (if code == 1378 then w1378 else default) else (if code < 1383 then (if code == 1380 then w1380 else default) else (if code == 1383 then w1383 else default))) else (if code < 1396 then (if code == 1384 then w1384 else default) else (if code < 1398 then (if code == 1396 then w1396 else default) else (if code == 1398 then w1398 else default)))) else (if code < 1433 then (if code < 1401 then (if code == 1399 then w1399 else default) else (if code < 1431 then (if code == 1401 then w1401 else default) else (if code == 1431 then w1431 else default))) else (if code < 1439 then (if code == 1433 then w1433 else default) else (if code < 1440 then (if code == 1439 then w1439 else default) else (if code == 1440 then w1440 else default))))) else (if code < 1496 then (if code < 1485 then (if code < 1446 then (if code == 1442 then w1442 else default) else (if code < 1448 then (if code == 1446 then w1446 else default) else (if code == 1448 then w1448 else default))) else (if code < 1490 then (if code == 1485 then w1485 else default) else (if code < 1491 then (if code == 1490 then w1490 else default) else (if code == 1491 then w1491 else default)))) else (if code < 1500 then (if code < 1498 then (if code == 1496 then w1496 else default) else (if code < 1499 then (if code == 1498 then w1498 else default) else (if code == 1499 then w1499 else default))) else (if code < 1502 then (if code == 1500 then w1500 else default) else (if code < 1504 then (if code == 1502 then w1502 else default) else (if code == 1504 then w1504 else default)))))

private def part1511 (code : Nat) : Row :=
  if code < 1710 then (if code < 1703 then (if code < 1701 then (if code == 1511 then w1511 else default) else (if code < 1702 then (if code == 1701 then w1701 else default) else (if code == 1702 then w1702 else default))) else (if code < 1706 then (if code < 1705 then (if code == 1703 then w1703 else default) else (if code == 1705 then w1705 else default)) else (if code < 1709 then (if code == 1706 then w1706 else default) else (if code == 1709 then w1709 else default)))) else (if code < 1713 then (if code < 1711 then (if code == 1710 then w1710 else default) else (if code < 1712 then (if code == 1711 then w1711 else default) else (if code == 1712 then w1712 else default))) else (if code < 1715 then (if code < 1714 then (if code == 1713 then w1713 else default) else (if code == 1714 then w1714 else default)) else (if code < 1716 then (if code == 1715 then w1715 else default) else (if code == 1716 then w1716 else default))))

def weights (code : Nat) : Row :=
  if code < 473 then (if code < 137 then (if code < 38 then (part0 code) else (part38 code)) else (if code < 209 then (part137 code) else (part209 code))) else (if code < 842 then (if code < 584 then (part473 code) else (part584 code)) else (if code < 1378 then (part842 code) else (if code < 1511 then (part1378 code) else (part1511 code))))

end CH.CompromiseGeneric.Cases.n39_d13_h16_rpooled
