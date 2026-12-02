import checkpoints.compromise_generic_20261201.cg_BudgetTable

namespace CH.CompromiseGeneric.Cases.n35_d12_h12_rpooled
open BudgetTable Four

def shape : Shape := ⟨12,12,10,10,false⟩

private def w0 : Row := ⟨1476,947,0,-2686,0,1373,0⟩
private def w1 : Row := ⟨0,0,0,0,0,376,0⟩
private def w2 : Row := ⟨0,0,0,-6297,0,2295,0⟩
private def w5 : Row := ⟨0,0,0,-23274,0,0,0⟩
private def w8 : Row := ⟨0,0,0,0,0,2736,0⟩
private def w9 : Row := ⟨0,0,0,0,0,3350,0⟩
private def w10 : Row := ⟨-3838,0,0,-18039,0,4220,0⟩
private def w11 : Row := ⟨0,11388,0,-6320,0,822,0⟩
private def w12 : Row := ⟨0,0,0,0,0,3913,0⟩
private def w13 : Row := ⟨0,0,0,0,27458,0,0⟩
private def w14 : Row := ⟨0,0,0,0,0,81,0⟩
private def w15 : Row := ⟨0,0,0,-33484,0,0,0⟩
private def w17 : Row := ⟨0,0,0,-25809,0,0,0⟩
private def w27 : Row := ⟨0,4836,0,-12728,0,1935,0⟩
private def w28 : Row := ⟨0,0,0,-10410,0,0,0⟩
private def w29 : Row := ⟨0,0,0,-32716,20989,0,0⟩
private def w30 : Row := ⟨0,0,0,-6243,0,9804,0⟩
private def w31 : Row := ⟨-8752,12076,0,0,10608,0,0⟩
private def w32 : Row := ⟨0,0,0,-47456,0,15619,0⟩
private def w33 : Row := ⟨0,0,0,-9021,0,8126,0⟩
private def w34 : Row := ⟨0,2297,0,-49185,0,0,0⟩
private def w35 : Row := ⟨0,0,0,-8260,0,10897,0⟩
private def w36 : Row := ⟨4152,11430,0,-36664,0,6394,0⟩
private def w37 : Row := ⟨-10905,5794,0,-52342,43093,0,0⟩
private def w38 : Row := ⟨0,0,0,-59470,0,9148,0⟩
private def w39 : Row := ⟨-9774,0,0,-41898,0,7844,0⟩
private def w40 : Row := ⟨-34574,0,0,-65039,0,0,0⟩
private def w41 : Row := ⟨0,0,0,-47642,0,11548,0⟩
private def w42 : Row := ⟨0,0,0,-77978,5930,7256,0⟩
private def w44 : Row := ⟨0,0,0,-88464,0,9705,0⟩
private def w45 : Row := ⟨0,0,0,-98,0,0,0⟩
private def w46 : Row := ⟨0,0,0,0,0,6769,0⟩
private def w47 : Row := ⟨0,0,0,-23898,2025,576,0⟩
private def w48 : Row := ⟨0,7252,0,0,0,0,0⟩
private def w51 : Row := ⟨0,0,0,0,0,215,0⟩
private def w53 : Row := ⟨0,0,0,0,0,590,0⟩
private def w81 : Row := ⟨-4184,19199,0,-74267,0,21379,0⟩
private def w82 : Row := ⟨-53333,16276,0,-32462,14216,0,0⟩
private def w83 : Row := ⟨0,0,0,-63947,0,25656,0⟩
private def w87 : Row := ⟨0,0,0,-100290,286,29108,0⟩
private def w88 : Row := ⟨4647,0,0,-125492,0,0,0⟩
private def w89 : Row := ⟨0,0,0,-87465,0,20016,0⟩
private def w99 : Row := ⟨-4978,18776,0,-30778,0,9617,0⟩
private def w100 : Row := ⟨-37075,20635,0,-10804,0,0,0⟩
private def w101 : Row := ⟨0,0,0,-35791,0,15469,0⟩
private def w105 : Row := ⟨0,0,0,-10962,0,9679,0⟩
private def w106 : Row := ⟨-23844,0,0,0,1096,0,0⟩
private def w107 : Row := ⟨0,0,0,-65396,0,7165,0⟩
private def w136 : Row := ⟨748,8895,0,0,24506,0,0⟩
private def w137 : Row := ⟨0,2491,0,-19554,0,0,0⟩
private def w140 : Row := ⟨0,-2627,0,-27875,0,2294,0⟩
private def w143 : Row := ⟨0,0,0,0,0,2472,0⟩
private def w144 : Row := ⟨1449,-3684,0,-9372,0,0,0⟩
private def w145 : Row := ⟨-12176,876,0,-20300,0,0,0⟩
private def w146 : Row := ⟨0,0,0,-7538,0,2873,0⟩
private def w147 : Row := ⟨0,0,0,-21215,0,4517,0⟩
private def w148 : Row := ⟨-31812,0,0,-31268,0,11406,0⟩
private def w149 : Row := ⟨3996,0,0,-16721,0,0,0⟩
private def w150 : Row := ⟨4126,0,0,-70411,0,1935,0⟩
private def w152 : Row := ⟨0,0,0,-16461,0,4626,0⟩
private def w189 : Row := ⟨0,5484,0,-41639,0,358,0⟩
private def w190 : Row := ⟨0,79022,0,-95216,13985,1696,0⟩
private def w191 : Row := ⟨0,0,0,-32202,0,5442,0⟩
private def w195 : Row := ⟨0,-5065,0,-49929,9431,0,0⟩
private def w196 : Row := ⟨-2333,0,0,-51346,0,4616,0⟩
private def w197 : Row := ⟨0,0,0,-10283,0,4825,0⟩
private def w198 : Row := ⟨-10676,24591,0,-17,7216,0,0⟩
private def w199 : Row := ⟨-47836,-2287,0,-26447,0,0,0⟩
private def w200 : Row := ⟨-6355,0,0,-42706,0,0,0⟩
private def w204 : Row := ⟨-5750,0,0,-64902,0,0,0⟩
private def w206 : Row := ⟨0,14171,0,-46442,19873,0,0⟩
private def w207 : Row := ⟨0,27343,0,-325,0,0,0⟩
private def w208 : Row := ⟨8572,33848,0,0,0,0,0⟩
private def w209 : Row := ⟨0,9548,0,-42641,24298,0,0⟩
private def w214 : Row := ⟨0,13978,0,-14591,0,0,0⟩
private def w215 : Row := ⟨0,0,0,-38603,0,0,0⟩
private def w405 : Row := ⟨0,0,0,-28671,0,191,0⟩
private def w407 : Row := ⟨0,11969,0,-52954,0,0,0⟩
private def w413 : Row := ⟨0,0,0,-86290,0,0,0⟩
private def w414 : Row := ⟨0,25375,0,-23039,0,0,0⟩
private def w416 : Row := ⟨-9427,0,0,-31362,0,0,0⟩
private def w420 : Row := ⟨-6151,0,0,-66737,0,98,0⟩
private def w422 : Row := ⟨10385,13553,0,-61151,0,0,0⟩
private def w437 : Row := ⟨0,0,0,-6074,0,0,0⟩
private def w440 : Row := ⟨0,0,0,-842,0,0,0⟩
private def w441 : Row := ⟨0,0,0,0,12203,0,0⟩
private def w442 : Row := ⟨0,0,0,-24198,0,0,0⟩
private def w443 : Row := ⟨0,0,0,-45576,0,0,0⟩
private def w446 : Row := ⟨0,0,0,-11336,0,0,0⟩
private def w447 : Row := ⟨0,0,0,0,40143,0,0⟩
private def w449 : Row := ⟨0,0,0,-47143,20540,0,0⟩
private def w459 : Row := ⟨0,5629,0,-17229,17675,0,0⟩
private def w461 : Row := ⟨0,0,0,-30671,5771,0,0⟩
private def w462 : Row := ⟨0,0,0,-5376,8678,0,0⟩
private def w464 : Row := ⟨0,0,0,-50544,0,0,0⟩
private def w465 : Row := ⟨0,0,0,0,24597,0,0⟩
private def w466 : Row := ⟨0,0,0,-14485,0,0,0⟩
private def w467 : Row := ⟨0,0,0,-49424,0,0,0⟩
private def w468 : Row := ⟨0,0,0,-14979,38453,0,0⟩
private def w469 : Row := ⟨0,0,0,-39497,52226,0,0⟩
private def w470 : Row := ⟨14070,26246,0,-74389,0,0,0⟩
private def w471 : Row := ⟨0,0,0,-30938,0,0,0⟩
private def w472 : Row := ⟨0,0,0,-22386,50551,0,0⟩
private def w473 : Row := ⟨0,0,0,-26633,39087,0,0⟩
private def w474 : Row := ⟨0,0,0,-38916,27629,0,0⟩
private def w476 : Row := ⟨0,0,0,-83933,22832,0,0⟩
private def w478 : Row := ⟨0,0,0,1733,0,0,0⟩
private def w479 : Row := ⟨0,0,0,-8960,0,0,0⟩
private def w480 : Row := ⟨0,0,0,-306,0,0,0⟩
private def w485 : Row := ⟨0,0,0,-22289,0,0,0⟩
private def w513 : Row := ⟨0,0,0,-15399,57211,0,0⟩
private def w514 : Row := ⟨0,0,0,0,14589,0,0⟩
private def w515 : Row := ⟨0,0,0,-32933,39454,0,0⟩
private def w516 : Row := ⟨0,0,0,-9432,29439,0,0⟩
private def w517 : Row := ⟨0,0,0,0,9396,0,0⟩
private def w518 : Row := ⟨0,0,0,-89699,14520,0,0⟩
private def w519 : Row := ⟨0,0,0,-13074,63297,0,0⟩
private def w520 : Row := ⟨0,0,0,-62235,0,0,0⟩
private def w521 : Row := ⟨0,0,0,-111415,9060,0,0⟩
private def w531 : Row := ⟨0,0,0,0,14539,0,0⟩
private def w533 : Row := ⟨0,0,0,-31431,7806,0,0⟩
private def w534 : Row := ⟨0,0,0,-10564,18678,0,0⟩
private def w535 : Row := ⟨0,0,0,-18437,0,0,0⟩
private def w538 : Row := ⟨0,0,0,-18528,0,0,0⟩
private def w539 : Row := ⟨0,0,0,-81259,0,0,0⟩
private def w567 : Row := ⟨0,347,0,0,0,0,0⟩
private def w568 : Row := ⟨0,0,0,1063,0,0,0⟩
private def w571 : Row := ⟨0,0,0,3075,0,0,0⟩
private def w572 : Row := ⟨0,0,0,-4506,920,0,0⟩
private def w575 : Row := ⟨0,0,0,0,17215,0,0⟩
private def w576 : Row := ⟨0,5715,0,-4669,3311,0,0⟩
private def w577 : Row := ⟨0,0,0,-7127,26805,0,0⟩
private def w578 : Row := ⟨-9405,4069,0,-5912,0,0,0⟩
private def w579 : Row := ⟨0,335,0,-8152,0,0,0⟩
private def w580 : Row := ⟨-1880,0,0,-4472,45257,0,0⟩
private def w581 : Row := ⟨0,0,0,0,15666,0,0⟩
private def w582 : Row := ⟨0,0,0,-31691,0,0,0⟩
private def w584 : Row := ⟨0,0,0,-26005,5511,0,0⟩
private def w621 : Row := ⟨-872,14999,0,-12149,0,0,0⟩
private def w622 : Row := ⟨-23372,-1216,0,0,8061,0,0⟩
private def w623 : Row := ⟨0,0,0,7424,28785,0,0⟩
private def w624 : Row := ⟨0,0,0,0,1603,0,0⟩
private def w625 : Row := ⟨-7182,3417,0,0,0,0,0⟩
private def w626 : Row := ⟨0,0,0,-12051,0,0,0⟩
private def w627 : Row := ⟨0,0,0,-2576,0,0,0⟩
private def w628 : Row := ⟨0,0,0,0,9900,0,0⟩
private def w629 : Row := ⟨0,0,0,0,4793,0,0⟩
private def w630 : Row := ⟨0,20140,0,-12149,7714,0,0⟩
private def w631 : Row := ⟨-22349,2605,0,-4362,61952,0,0⟩
private def w632 : Row := ⟨0,0,0,-23999,8907,0,0⟩
private def w633 : Row := ⟨-4138,5141,0,-22144,0,0,0⟩
private def w634 : Row := ⟨-14754,-4096,0,-4468,58808,0,0⟩
private def w635 : Row := ⟨0,0,0,-7689,25928,0,0⟩
private def w636 : Row := ⟨0,0,0,-31553,2904,0,0⟩
private def w638 : Row := ⟨0,0,0,-56285,2413,0,0⟩
private def w639 : Row := ⟨0,0,0,-692,0,0,0⟩
private def w640 : Row := ⟨0,2387,0,6512,0,0,0⟩
private def w641 : Row := ⟨0,0,0,-23682,0,0,0⟩
private def w642 : Row := ⟨-23033,0,0,5771,0,0,0⟩
private def w643 : Row := ⟨-20311,4592,0,0,0,0,0⟩
private def w645 : Row := ⟨0,777,0,0,0,0,0⟩
private def w646 : Row := ⟨0,2133,0,0,0,0,0⟩
private def w838 : Row := ⟨-15216,16155,0,0,0,0,0⟩
private def w839 : Row := ⟨-2640,0,0,0,0,0,0⟩
private def w841 : Row := ⟨0,0,0,17280,0,0,0⟩
private def w842 : Row := ⟨-6656,18535,0,0,0,0,0⟩
private def w845 : Row := ⟨0,0,0,-14984,0,0,0⟩
private def w846 : Row := ⟨-4613,0,0,0,9441,0,0⟩
private def w847 : Row := ⟨-43570,-5185,0,0,15525,0,0⟩
private def w848 : Row := ⟨-5307,0,0,-1081,0,0,0⟩
private def w849 : Row := ⟨-2991,9112,0,-11893,0,0,0⟩
private def w850 : Row := ⟨0,9492,0,-9633,18445,0,0⟩
private def w851 : Row := ⟨0,30379,0,-24529,9129,0,0⟩
private def w852 : Row := ⟨-1475,25733,0,-17334,0,0,0⟩
private def w854 : Row := ⟨-6382,0,0,-6790,2589,0,0⟩
private def w1296 : Row := ⟨0,0,0,4679,0,0,0⟩
private def w1300 : Row := ⟨0,0,0,13627,0,0,0⟩
private def w1306 : Row := ⟨0,0,0,-35494,0,0,0⟩
private def w1309 : Row := ⟨0,0,0,-13114,0,0,0⟩
private def w1323 : Row := ⟨0,0,0,-16541,12959,0,0⟩
private def w1324 : Row := ⟨0,0,0,12777,0,0,0⟩
private def w1326 : Row := ⟨0,0,0,5448,0,0,0⟩
private def w1330 : Row := ⟨0,0,0,-18255,0,0,0⟩
private def w1332 : Row := ⟨0,0,0,-2441,9286,0,0⟩
private def w1333 : Row := ⟨0,0,0,-34279,0,0,0⟩
private def w1336 : Row := ⟨0,0,0,-26030,0,0,0⟩
private def w1338 : Row := ⟨0,0,0,-60489,4206,0,0⟩
private def w1344 : Row := ⟨0,0,0,47805,0,0,0⟩
private def w1348 : Row := ⟨0,0,0,-4406,0,0,0⟩
private def w1377 : Row := ⟨-31683,0,0,-29968,0,0,0⟩
private def w1378 : Row := ⟨0,0,0,0,3534,0,0⟩
private def w1380 : Row := ⟨0,0,0,0,27192,0,0⟩
private def w1381 : Row := ⟨0,0,0,-3991,32405,0,0⟩
private def w1383 : Row := ⟨0,0,0,-26496,29939,0,0⟩
private def w1384 : Row := ⟨0,0,0,-12074,0,0,0⟩
private def w1395 : Row := ⟨0,0,0,-8177,782,0,0⟩
private def w1396 : Row := ⟨0,-917,0,-15260,0,0,0⟩
private def w1398 : Row := ⟨0,0,0,-13170,46164,0,0⟩
private def w1399 : Row := ⟨0,0,0,-17161,0,0,0⟩
private def w1401 : Row := ⟨0,0,0,-13600,0,0,0⟩
private def w1402 : Row := ⟨0,0,0,0,20616,0,0⟩
private def w1432 : Row := ⟨0,0,0,2090,0,0,0⟩
private def w1433 : Row := ⟨0,0,0,472,0,0,0⟩
private def w1439 : Row := ⟨0,0,0,-37868,5475,0,0⟩
private def w1440 : Row := ⟨0,0,0,30147,799,0,0⟩
private def w1442 : Row := ⟨0,0,0,-10816,0,0,0⟩
private def w1445 : Row := ⟨0,0,0,837,0,0,0⟩
private def w1446 : Row := ⟨0,0,0,-14447,0,0,0⟩
private def w1448 : Row := ⟨0,0,0,-25975,0,0,0⟩
private def w1485 : Row := ⟨-17367,4242,0,0,0,0,0⟩
private def w1487 : Row := ⟨0,0,0,0,2294,0,0⟩
private def w1488 : Row := ⟨0,0,0,-3541,0,0,0⟩
private def w1490 : Row := ⟨0,0,0,-25048,0,0,0⟩
private def w1492 : Row := ⟨0,0,0,-13742,0,0,0⟩
private def w1493 : Row := ⟨0,0,0,-17433,0,0,0⟩
private def w1494 : Row := ⟨0,0,0,0,12056,0,0⟩
private def w1495 : Row := ⟨0,0,0,-24563,1976,0,0⟩
private def w1496 : Row := ⟨-20417,-16067,0,-43029,0,0,0⟩
private def w1498 : Row := ⟨0,0,0,0,13367,0,0⟩
private def w1500 : Row := ⟨0,0,0,-6488,0,0,0⟩
private def w1502 : Row := ⟨0,0,0,-88652,0,0,0⟩
private def w1504 : Row := ⟨-3408,6641,0,0,0,0,0⟩
private def w1505 : Row := ⟨0,0,0,-15114,0,0,0⟩
private def w1511 : Row := ⟨0,0,0,-10751,0,0,0⟩
private def w1701 : Row := ⟨-694,0,0,0,0,0,0⟩
private def w1706 : Row := ⟨0,0,0,-12137,0,0,0⟩
private def w1709 : Row := ⟨0,0,0,0,25620,0,0⟩
private def w1710 : Row := ⟨-23006,0,0,0,0,0,0⟩
private def w1711 : Row := ⟨-18084,18770,0,-22502,0,0,0⟩
private def w1712 : Row := ⟨-8367,-4143,0,-5311,5432,0,0⟩
private def w1713 : Row := ⟨-21870,-11049,0,0,0,0,0⟩
private def w1714 : Row := ⟨-20844,15947,0,-14857,2561,0,0⟩
private def w1715 : Row := ⟨0,0,0,0,31721,0,0⟩
private def w1716 : Row := ⟨0,0,0,-17114,765,0,0⟩
private def w1718 : Row := ⟨0,0,0,-4369,0,0,0⟩

private def part0 (code : Nat) : Row :=
  if code < 17 then (if code < 10 then (if code < 5 then (if code < 1 then (if code == 0 then w0 else default) else (if code < 2 then (if code == 1 then w1 else default) else (if code == 2 then w2 else default))) else (if code < 8 then (if code == 5 then w5 else default) else (if code < 9 then (if code == 8 then w8 else default) else (if code == 9 then w9 else default)))) else (if code < 13 then (if code < 11 then (if code == 10 then w10 else default) else (if code < 12 then (if code == 11 then w11 else default) else (if code == 12 then w12 else default))) else (if code < 14 then (if code == 13 then w13 else default) else (if code < 15 then (if code == 14 then w14 else default) else (if code == 15 then w15 else default))))) else (if code < 32 then (if code < 29 then (if code < 27 then (if code == 17 then w17 else default) else (if code < 28 then (if code == 27 then w27 else default) else (if code == 28 then w28 else default))) else (if code < 30 then (if code == 29 then w29 else default) else (if code < 31 then (if code == 30 then w30 else default) else (if code == 31 then w31 else default)))) else (if code < 35 then (if code < 33 then (if code == 32 then w32 else default) else (if code < 34 then (if code == 33 then w33 else default) else (if code == 34 then w34 else default))) else (if code < 36 then (if code == 35 then w35 else default) else (if code < 37 then (if code == 36 then w36 else default) else (if code == 37 then w37 else default)))))

private def part38 (code : Nat) : Row :=
  if code < 81 then (if code < 45 then (if code < 41 then (if code < 39 then (if code == 38 then w38 else default) else (if code < 40 then (if code == 39 then w39 else default) else (if code == 40 then w40 else default))) else (if code < 42 then (if code == 41 then w41 else default) else (if code < 44 then (if code == 42 then w42 else default) else (if code == 44 then w44 else default)))) else (if code < 48 then (if code < 46 then (if code == 45 then w45 else default) else (if code < 47 then (if code == 46 then w46 else default) else (if code == 47 then w47 else default))) else (if code < 51 then (if code == 48 then w48 else default) else (if code < 53 then (if code == 51 then w51 else default) else (if code == 53 then w53 else default))))) else (if code < 99 then (if code < 87 then (if code < 82 then (if code == 81 then w81 else default) else (if code < 83 then (if code == 82 then w82 else default) else (if code == 83 then w83 else default))) else (if code < 88 then (if code == 87 then w87 else default) else (if code < 89 then (if code == 88 then w88 else default) else (if code == 89 then w89 else default)))) else (if code < 105 then (if code < 100 then (if code == 99 then w99 else default) else (if code < 101 then (if code == 100 then w100 else default) else (if code == 101 then w101 else default))) else (if code < 106 then (if code == 105 then w105 else default) else (if code < 107 then (if code == 106 then w106 else default) else (if code == 107 then w107 else default)))))

private def part136 (code : Nat) : Row :=
  if code < 189 then (if code < 146 then (if code < 143 then (if code < 137 then (if code == 136 then w136 else default) else (if code < 140 then (if code == 137 then w137 else default) else (if code == 140 then w140 else default))) else (if code < 144 then (if code == 143 then w143 else default) else (if code < 145 then (if code == 144 then w144 else default) else (if code == 145 then w145 else default)))) else (if code < 149 then (if code < 147 then (if code == 146 then w146 else default) else (if code < 148 then (if code == 147 then w147 else default) else (if code == 148 then w148 else default))) else (if code < 150 then (if code == 149 then w149 else default) else (if code < 152 then (if code == 150 then w150 else default) else (if code == 152 then w152 else default))))) else (if code < 198 then (if code < 195 then (if code < 190 then (if code == 189 then w189 else default) else (if code < 191 then (if code == 190 then w190 else default) else (if code == 191 then w191 else default))) else (if code < 196 then (if code == 195 then w195 else default) else (if code < 197 then (if code == 196 then w196 else default) else (if code == 197 then w197 else default)))) else (if code < 204 then (if code < 199 then (if code == 198 then w198 else default) else (if code < 200 then (if code == 199 then w199 else default) else (if code == 200 then w200 else default))) else (if code < 206 then (if code == 204 then w204 else default) else (if code < 207 then (if code == 206 then w206 else default) else (if code == 207 then w207 else default)))))

private def part208 (code : Nat) : Row :=
  if code < 440 then (if code < 413 then (if code < 215 then (if code < 209 then (if code == 208 then w208 else default) else (if code < 214 then (if code == 209 then w209 else default) else (if code == 214 then w214 else default))) else (if code < 405 then (if code == 215 then w215 else default) else (if code < 407 then (if code == 405 then w405 else default) else (if code == 407 then w407 else default)))) else (if code < 420 then (if code < 414 then (if code == 413 then w413 else default) else (if code < 416 then (if code == 414 then w414 else default) else (if code == 416 then w416 else default))) else (if code < 422 then (if code == 420 then w420 else default) else (if code < 437 then (if code == 422 then w422 else default) else (if code == 437 then w437 else default))))) else (if code < 449 then (if code < 443 then (if code < 441 then (if code == 440 then w440 else default) else (if code < 442 then (if code == 441 then w441 else default) else (if code == 442 then w442 else default))) else (if code < 446 then (if code == 443 then w443 else default) else (if code < 447 then (if code == 446 then w446 else default) else (if code == 447 then w447 else default)))) else (if code < 462 then (if code < 459 then (if code == 449 then w449 else default) else (if code < 461 then (if code == 459 then w459 else default) else (if code == 461 then w461 else default))) else (if code < 464 then (if code == 462 then w462 else default) else (if code < 465 then (if code == 464 then w464 else default) else (if code == 465 then w465 else default)))))

private def part466 (code : Nat) : Row :=
  if code < 480 then (if code < 472 then (if code < 469 then (if code < 467 then (if code == 466 then w466 else default) else (if code < 468 then (if code == 467 then w467 else default) else (if code == 468 then w468 else default))) else (if code < 470 then (if code == 469 then w469 else default) else (if code < 471 then (if code == 470 then w470 else default) else (if code == 471 then w471 else default)))) else (if code < 476 then (if code < 473 then (if code == 472 then w472 else default) else (if code < 474 then (if code == 473 then w473 else default) else (if code == 474 then w474 else default))) else (if code < 478 then (if code == 476 then w476 else default) else (if code < 479 then (if code == 478 then w478 else default) else (if code == 479 then w479 else default))))) else (if code < 517 then (if code < 514 then (if code < 485 then (if code == 480 then w480 else default) else (if code < 513 then (if code == 485 then w485 else default) else (if code == 513 then w513 else default))) else (if code < 515 then (if code == 514 then w514 else default) else (if code < 516 then (if code == 515 then w515 else default) else (if code == 516 then w516 else default)))) else (if code < 520 then (if code < 518 then (if code == 517 then w517 else default) else (if code < 519 then (if code == 518 then w518 else default) else (if code == 519 then w519 else default))) else (if code < 521 then (if code == 520 then w520 else default) else (if code < 531 then (if code == 521 then w521 else default) else (if code == 531 then w531 else default)))))

private def part533 (code : Nat) : Row :=
  if code < 578 then (if code < 568 then (if code < 538 then (if code < 534 then (if code == 533 then w533 else default) else (if code < 535 then (if code == 534 then w534 else default) else (if code == 535 then w535 else default))) else (if code < 539 then (if code == 538 then w538 else default) else (if code < 567 then (if code == 539 then w539 else default) else (if code == 567 then w567 else default)))) else (if code < 575 then (if code < 571 then (if code == 568 then w568 else default) else (if code < 572 then (if code == 571 then w571 else default) else (if code == 572 then w572 else default))) else (if code < 576 then (if code == 575 then w575 else default) else (if code < 577 then (if code == 576 then w576 else default) else (if code == 577 then w577 else default))))) else (if code < 621 then (if code < 581 then (if code < 579 then (if code == 578 then w578 else default) else (if code < 580 then (if code == 579 then w579 else default) else (if code == 580 then w580 else default))) else (if code < 582 then (if code == 581 then w581 else default) else (if code < 584 then (if code == 582 then w582 else default) else (if code == 584 then w584 else default)))) else (if code < 624 then (if code < 622 then (if code == 621 then w621 else default) else (if code < 623 then (if code == 622 then w622 else default) else (if code == 623 then w623 else default))) else (if code < 625 then (if code == 624 then w624 else default) else (if code < 626 then (if code == 625 then w625 else default) else (if code == 626 then w626 else default)))))

private def part627 (code : Nat) : Row :=
  if code < 640 then (if code < 633 then (if code < 630 then (if code < 628 then (if code == 627 then w627 else default) else (if code < 629 then (if code == 628 then w628 else default) else (if code == 629 then w629 else default))) else (if code < 631 then (if code == 630 then w630 else default) else (if code < 632 then (if code == 631 then w631 else default) else (if code == 632 then w632 else default)))) else (if code < 636 then (if code < 634 then (if code == 633 then w633 else default) else (if code < 635 then (if code == 634 then w634 else default) else (if code == 635 then w635 else default))) else (if code < 638 then (if code == 636 then w636 else default) else (if code < 639 then (if code == 638 then w638 else default) else (if code == 639 then w639 else default))))) else (if code < 838 then (if code < 643 then (if code < 641 then (if code == 640 then w640 else default) else (if code < 642 then (if code == 641 then w641 else default) else (if code == 642 then w642 else default))) else (if code < 645 then (if code == 643 then w643 else default) else (if code < 646 then (if code == 645 then w645 else default) else (if code == 646 then w646 else default)))) else (if code < 842 then (if code < 839 then (if code == 838 then w838 else default) else (if code < 841 then (if code == 839 then w839 else default) else (if code == 841 then w841 else default))) else (if code < 845 then (if code == 842 then w842 else default) else (if code < 846 then (if code == 845 then w845 else default) else (if code == 846 then w846 else default)))))

private def part847 (code : Nat) : Row :=
  if code < 1324 then (if code < 854 then (if code < 850 then (if code < 848 then (if code == 847 then w847 else default) else (if code < 849 then (if code == 848 then w848 else default) else (if code == 849 then w849 else default))) else (if code < 851 then (if code == 850 then w850 else default) else (if code < 852 then (if code == 851 then w851 else default) else (if code == 852 then w852 else default)))) else (if code < 1306 then (if code < 1296 then (if code == 854 then w854 else default) else (if code < 1300 then (if code == 1296 then w1296 else default) else (if code == 1300 then w1300 else default))) else (if code < 1309 then (if code == 1306 then w1306 else default) else (if code < 1323 then (if code == 1309 then w1309 else default) else (if code == 1323 then w1323 else default))))) else (if code < 1338 then (if code < 1332 then (if code < 1326 then (if code == 1324 then w1324 else default) else (if code < 1330 then (if code == 1326 then w1326 else default) else (if code == 1330 then w1330 else default))) else (if code < 1333 then (if code == 1332 then w1332 else default) else (if code < 1336 then (if code == 1333 then w1333 else default) else (if code == 1336 then w1336 else default)))) else (if code < 1377 then (if code < 1344 then (if code == 1338 then w1338 else default) else (if code < 1348 then (if code == 1344 then w1344 else default) else (if code == 1348 then w1348 else default))) else (if code < 1378 then (if code == 1377 then w1377 else default) else (if code < 1380 then (if code == 1378 then w1378 else default) else (if code == 1380 then w1380 else default)))))

private def part1381 (code : Nat) : Row :=
  if code < 1440 then (if code < 1399 then (if code < 1395 then (if code < 1383 then (if code == 1381 then w1381 else default) else (if code < 1384 then (if code == 1383 then w1383 else default) else (if code == 1384 then w1384 else default))) else (if code < 1396 then (if code == 1395 then w1395 else default) else (if code < 1398 then (if code == 1396 then w1396 else default) else (if code == 1398 then w1398 else default)))) else (if code < 1432 then (if code < 1401 then (if code == 1399 then w1399 else default) else (if code < 1402 then (if code == 1401 then w1401 else default) else (if code == 1402 then w1402 else default))) else (if code < 1433 then (if code == 1432 then w1432 else default) else (if code < 1439 then (if code == 1433 then w1433 else default) else (if code == 1439 then w1439 else default))))) else (if code < 1487 then (if code < 1446 then (if code < 1442 then (if code == 1440 then w1440 else default) else (if code < 1445 then (if code == 1442 then w1442 else default) else (if code == 1445 then w1445 else default))) else (if code < 1448 then (if code == 1446 then w1446 else default) else (if code < 1485 then (if code == 1448 then w1448 else default) else (if code == 1485 then w1485 else default)))) else (if code < 1492 then (if code < 1488 then (if code == 1487 then w1487 else default) else (if code < 1490 then (if code == 1488 then w1488 else default) else (if code == 1490 then w1490 else default))) else (if code < 1493 then (if code == 1492 then w1492 else default) else (if code < 1494 then (if code == 1493 then w1493 else default) else (if code == 1494 then w1494 else default)))))

private def part1495 (code : Nat) : Row :=
  if code < 1706 then (if code < 1502 then (if code < 1498 then (if code < 1496 then (if code == 1495 then w1495 else default) else (if code == 1496 then w1496 else default)) else (if code < 1500 then (if code == 1498 then w1498 else default) else (if code == 1500 then w1500 else default))) else (if code < 1505 then (if code < 1504 then (if code == 1502 then w1502 else default) else (if code == 1504 then w1504 else default)) else (if code < 1511 then (if code == 1505 then w1505 else default) else (if code < 1701 then (if code == 1511 then w1511 else default) else (if code == 1701 then w1701 else default))))) else (if code < 1713 then (if code < 1710 then (if code < 1709 then (if code == 1706 then w1706 else default) else (if code == 1709 then w1709 else default)) else (if code < 1711 then (if code == 1710 then w1710 else default) else (if code < 1712 then (if code == 1711 then w1711 else default) else (if code == 1712 then w1712 else default)))) else (if code < 1715 then (if code < 1714 then (if code == 1713 then w1713 else default) else (if code == 1714 then w1714 else default)) else (if code < 1716 then (if code == 1715 then w1715 else default) else (if code < 1718 then (if code == 1716 then w1716 else default) else (if code == 1718 then w1718 else default)))))

def weights (code : Nat) : Row :=
  if code < 533 then (if code < 136 then (if code < 38 then (part0 code) else (part38 code)) else (if code < 208 then (part136 code) else (if code < 466 then (part208 code) else (part466 code)))) else (if code < 847 then (if code < 627 then (part533 code) else (part627 code)) else (if code < 1381 then (part847 code) else (if code < 1495 then (part1381 code) else (part1495 code))))

end CH.CompromiseGeneric.Cases.n35_d12_h12_rpooled
