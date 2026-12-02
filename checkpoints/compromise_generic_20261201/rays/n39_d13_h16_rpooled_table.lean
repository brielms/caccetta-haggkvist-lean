import checkpoints.compromise_generic_20261201.cg_MomentScore

namespace CH.CompromiseGeneric.Rays.d13_h16_step3_4
open BudgetTable Four

def shape : Shape := ⟨13,16,9,9,false⟩

private def w0 : Row := ⟨299571,2006481,0,-2101421,0,341473,0⟩
private def w1 : Row := ⟨-549936,489810,0,-794817,0,0,0⟩
private def w2 : Row := ⟨0,0,0,-912351,0,650650,0⟩
private def w4 : Row := ⟨0,0,0,-1731569,0,258816,0⟩
private def w5 : Row := ⟨218121,235293,0,-1447300,0,0,0⟩
private def w8 : Row := ⟨0,0,0,-1061022,0,631604,0⟩
private def w9 : Row := ⟨0,0,0,397741,0,181737,0⟩
private def w10 : Row := ⟨0,0,0,319736,0,0,0⟩
private def w11 : Row := ⟨18017,0,0,351093,0,182424,0⟩
private def w12 : Row := ⟨0,402141,0,-534887,24707,0,0⟩
private def w13 : Row := ⟨0,0,0,115643,0,0,0⟩
private def w14 : Row := ⟨0,0,0,266286,0,245583,0⟩
private def w15 : Row := ⟨0,0,0,-587581,0,93799,0⟩
private def w17 : Row := ⟨-1014065,-337528,0,-720483,0,0,0⟩
private def w27 : Row := ⟨0,382155,0,-101127,0,0,0⟩
private def w28 : Row := ⟨0,0,0,84385,0,46463,0⟩
private def w29 : Row := ⟨0,0,0,-165111,0,0,0⟩
private def w30 : Row := ⟨0,0,0,-862401,0,317762,0⟩
private def w31 : Row := ⟨0,0,0,0,0,197328,0⟩
private def w32 : Row := ⟨-518374,-123300,0,-128237,0,302700,0⟩
private def w33 : Row := ⟨0,0,0,0,0,163714,0⟩
private def w34 : Row := ⟨0,0,0,-504920,8760,0,0⟩
private def w35 : Row := ⟨0,0,0,-2127,0,69263,0⟩
private def w36 : Row := ⟨418604,1031535,0,0,0,0,0⟩
private def w37 : Row := ⟨0,0,0,-150954,0,0,0⟩
private def w38 : Row := ⟨538888,748304,0,-1104765,0,0,0⟩
private def w39 : Row := ⟨139236,21049,0,125385,0,109509,0⟩
private def w40 : Row := ⟨0,195492,0,0,0,0,0⟩
private def w41 : Row := ⟨0,0,0,-397410,0,0,0⟩
private def w42 : Row := ⟨0,0,0,-708501,0,0,0⟩
private def w44 : Row := ⟨0,271777,0,-658522,0,0,0⟩
private def w45 : Row := ⟨0,0,0,0,0,31907,0⟩
private def w46 : Row := ⟨0,0,0,-132576,0,85248,0⟩
private def w47 : Row := ⟨0,-73227,0,0,0,91489,0⟩
private def w48 : Row := ⟨-194674,526394,0,0,0,370027,0⟩
private def w49 : Row := ⟨0,0,0,-19940,0,34310,0⟩
private def w51 : Row := ⟨0,0,0,0,0,107771,0⟩
private def w52 : Row := ⟨-313695,0,0,0,0,0,0⟩
private def w81 : Row := ⟨29897,168724,0,-147254,0,7200,0⟩
private def w82 : Row := ⟨0,535681,0,-64833,0,0,0⟩
private def w83 : Row := ⟨0,0,0,-452402,0,5169,0⟩
private def w87 : Row := ⟨0,0,0,-361562,0,0,0⟩
private def w88 : Row := ⟨0,0,0,-243384,0,912,0⟩
private def w89 : Row := ⟨0,0,0,-585065,0,0,0⟩
private def w99 : Row := ⟨137115,554166,0,-96624,0,0,0⟩
private def w100 : Row := ⟨0,632090,0,0,0,0,0⟩
private def w101 : Row := ⟨9274,306866,0,-339784,0,0,0⟩
private def w105 : Row := ⟨20121,98533,0,-34456,0,4255,0⟩
private def w106 : Row := ⟨0,0,0,59613,0,0,0⟩
private def w107 : Row := ⟨0,0,0,-277350,0,0,0⟩
private def w135 : Row := ⟨0,0,0,-317405,181142,179827,0⟩
private def w136 : Row := ⟨74218,156612,0,-60804,105960,13806,0⟩
private def w137 : Row := ⟨0,0,0,-356475,313542,79997,0⟩
private def w139 : Row := ⟨0,0,0,-180216,0,30125,0⟩
private def w140 : Row := ⟨-594309,40840,0,-292515,0,26973,0⟩
private def w143 : Row := ⟨0,0,0,0,0,73621,0⟩
private def w144 : Row := ⟨-48524,0,0,147940,0,0,0⟩
private def w145 : Row := ⟨0,430386,0,33854,0,0,0⟩
private def w146 : Row := ⟨0,72148,0,0,0,64994,0⟩
private def w147 : Row := ⟨0,189043,0,0,0,190682,0⟩
private def w148 : Row := ⟨0,-42476,0,-38068,0,0,0⟩
private def w149 : Row := ⟨0,44952,0,0,0,0,0⟩
private def w150 : Row := ⟨0,80953,0,-351052,0,0,0⟩
private def w152 : Row := ⟨0,41042,0,0,0,84869,0⟩
private def w189 : Row := ⟨-61239,226930,0,-306201,0,0,0⟩
private def w190 : Row := ⟨0,511307,0,-536733,0,11678,0⟩
private def w191 : Row := ⟨-164038,199893,0,-229181,0,0,0⟩
private def w195 : Row := ⟨-75992,-15213,0,-123579,0,0,0⟩
private def w196 : Row := ⟨6150,0,0,-358612,0,0,0⟩
private def w197 : Row := ⟨-306400,117017,0,-536807,0,40975,0⟩
private def w198 : Row := ⟨-314669,320487,0,-285010,0,0,0⟩
private def w199 : Row := ⟨-71133,201324,0,-361352,0,0,0⟩
private def w200 : Row := ⟨-231591,0,0,-478389,85927,0,0⟩
private def w204 : Row := ⟨0,-97813,0,-366404,0,0,0⟩
private def w206 : Row := ⟨-59893,50269,0,-630455,0,12488,0⟩
private def w207 : Row := ⟨0,949033,0,-330329,3313,0,0⟩
private def w208 : Row := ⟨0,780769,0,-548001,0,16975,0⟩
private def w209 : Row := ⟨0,432626,0,-481033,0,0,0⟩
private def w213 : Row := ⟨0,335626,0,-113729,0,35779,0⟩
private def w214 : Row := ⟨0,326021,0,-317889,0,57920,0⟩
private def w215 : Row := ⟨0,227512,0,-285713,0,53087,0⟩
private def w405 : Row := ⟨0,0,0,-228319,0,6281,0⟩
private def w407 : Row := ⟨26257,369838,0,-339627,0,12287,0⟩
private def w413 : Row := ⟨0,0,0,-517308,0,0,0⟩
private def w414 : Row := ⟨-24064,169976,0,-145947,0,0,0⟩
private def w416 : Row := ⟨47011,73769,0,-90667,0,0,0⟩
private def w420 : Row := ⟨0,249196,0,-276134,0,13661,0⟩
private def w422 : Row := ⟨109410,146386,0,-211720,0,0,0⟩
private def w432 : Row := ⟨0,0,0,179986,0,0,0⟩
private def w434 : Row := ⟨0,0,0,-50272,0,0,0⟩
private def w437 : Row := ⟨0,0,0,-76785,0,0,0⟩
private def w440 : Row := ⟨0,0,0,-375418,0,0,0⟩
private def w441 : Row := ⟨0,0,0,291874,0,0,0⟩
private def w442 : Row := ⟨0,0,0,-2549,0,0,0⟩
private def w443 : Row := ⟨0,0,0,-341260,0,0,0⟩
private def w447 : Row := ⟨0,0,0,-20621,0,0,0⟩
private def w449 : Row := ⟨0,0,0,-465883,0,0,0⟩
private def w459 : Row := ⟨-111678,0,0,-201593,0,0,0⟩
private def w460 : Row := ⟨0,0,0,-48361,0,0,0⟩
private def w461 : Row := ⟨0,0,0,-557288,0,0,0⟩
private def w462 : Row := ⟨0,0,0,-51093,0,0,0⟩
private def w464 : Row := ⟨0,0,0,-817397,0,0,0⟩
private def w465 : Row := ⟨0,0,0,-111163,73330,0,0⟩
private def w466 : Row := ⟨0,0,0,-189150,0,0,0⟩
private def w467 : Row := ⟨0,0,0,-667613,0,0,0⟩
private def w468 : Row := ⟨0,0,0,75861,0,0,0⟩
private def w469 : Row := ⟨0,0,0,155205,0,0,0⟩
private def w470 : Row := ⟨22811,38150,0,-221580,0,0,0⟩
private def w472 : Row := ⟨0,0,0,0,46182,0,0⟩
private def w476 : Row := ⟨0,0,0,-722792,0,0,0⟩
private def w477 : Row := ⟨0,0,0,206231,0,0,0⟩
private def w479 : Row := ⟨0,0,0,-511792,0,0,0⟩
private def w480 : Row := ⟨0,0,0,28946,0,0,0⟩
private def w485 : Row := ⟨0,0,0,-354712,0,0,0⟩
private def w513 : Row := ⟨0,0,0,172447,0,0,0⟩
private def w514 : Row := ⟨0,0,0,-19702,0,0,0⟩
private def w516 : Row := ⟨0,0,0,208897,0,0,0⟩
private def w518 : Row := ⟨0,0,0,-343363,0,0,0⟩
private def w519 : Row := ⟨0,0,0,-295070,0,0,0⟩
private def w520 : Row := ⟨0,0,0,-203634,0,0,0⟩
private def w521 : Row := ⟨0,0,0,-410650,0,0,0⟩
private def w531 : Row := ⟨0,0,0,243621,0,0,0⟩
private def w533 : Row := ⟨0,0,0,-10445,0,0,0⟩
private def w534 : Row := ⟨0,0,0,162734,0,0,0⟩
private def w537 : Row := ⟨0,0,0,-140809,0,0,0⟩
private def w538 : Row := ⟨0,0,0,-79480,0,0,0⟩
private def w539 : Row := ⟨0,0,0,-278694,0,0,0⟩
private def w567 : Row := ⟨-189816,-89477,0,-79841,0,0,0⟩
private def w568 : Row := ⟨453890,634731,0,-8158,0,0,0⟩
private def w569 : Row := ⟨0,0,0,-331938,77911,0,0⟩
private def w571 : Row := ⟨0,0,0,-206675,0,0,0⟩
private def w572 : Row := ⟨-115178,0,0,-420657,0,0,0⟩
private def w575 : Row := ⟨0,0,0,-673044,0,0,0⟩
private def w576 : Row := ⟨0,0,0,341843,0,0,0⟩
private def w578 : Row := ⟨143662,374469,0,-11332,0,0,0⟩
private def w579 : Row := ⟨-40450,223025,0,-11442,0,0,0⟩
private def w581 : Row := ⟨0,0,0,446814,0,0,0⟩
private def w582 : Row := ⟨0,0,0,-427302,0,0,0⟩
private def w584 : Row := ⟨249740,-9296,0,-418353,0,0,0⟩
private def w621 : Row := ⟨-283264,0,0,54988,0,0,0⟩
private def w622 : Row := ⟨-280465,213411,0,260851,0,0,0⟩
private def w623 : Row := ⟨0,0,0,65715,0,0,0⟩
private def w624 : Row := ⟨0,0,0,-97507,0,0,0⟩
private def w625 : Row := ⟨0,0,0,306136,0,0,0⟩
private def w626 : Row := ⟨48654,0,0,-227084,0,0,0⟩
private def w627 : Row := ⟨0,0,0,-342562,0,0,0⟩
private def w628 : Row := ⟨0,0,0,-264460,0,0,0⟩
private def w630 : Row := ⟨-407551,-68248,0,-300887,0,0,0⟩
private def w631 : Row := ⟨0,0,0,-338399,0,0,0⟩
private def w632 : Row := ⟨54219,0,0,-684441,0,0,0⟩
private def w633 : Row := ⟨6982,142492,0,55392,0,0,0⟩
private def w634 : Row := ⟨-87053,0,0,-62404,0,0,0⟩
private def w635 : Row := ⟨0,0,0,-344918,0,0,0⟩
private def w636 : Row := ⟨0,0,0,-311576,0,0,0⟩
private def w638 : Row := ⟨0,-43334,0,-799123,0,0,0⟩
private def w639 : Row := ⟨0,575065,0,0,0,0,0⟩
private def w640 : Row := ⟨0,420114,0,0,0,0,0⟩
private def w641 : Row := ⟨16098,301450,0,204198,0,0,0⟩
private def w642 : Row := ⟨-207380,101619,0,182645,0,0,0⟩
private def w643 : Row := ⟨0,0,0,-55311,0,0,0⟩
private def w646 : Row := ⟨0,528378,0,0,0,0,0⟩
private def w647 : Row := ⟨0,0,0,0,47360,0,0⟩
private def w837 : Row := ⟨0,0,0,189109,0,0,0⟩
private def w838 : Row := ⟨-476195,-2233,0,324604,0,0,0⟩
private def w839 : Row := ⟨-52951,412309,0,-114597,0,0,0⟩
private def w841 : Row := ⟨0,0,0,490562,0,0,0⟩
private def w842 : Row := ⟨-397766,36371,0,-403830,0,0,0⟩
private def w846 : Row := ⟨-193593,-46538,0,193887,0,0,0⟩
private def w847 : Row := ⟨-279924,-223580,0,218339,0,0,0⟩
private def w848 : Row := ⟨-129522,181723,0,0,0,0,0⟩
private def w849 : Row := ⟨-400051,886036,0,118974,0,0,0⟩
private def w850 : Row := ⟨202747,0,0,0,0,0,0⟩
private def w851 : Row := ⟨-303555,-2197,0,-323291,0,0,0⟩
private def w852 : Row := ⟨-205725,586398,0,-339168,0,0,0⟩
private def w854 : Row := ⟨0,279079,0,-170583,0,0,0⟩
private def w1296 : Row := ⟨0,0,0,4598,0,0,0⟩
private def w1297 : Row := ⟨0,0,0,57005,0,0,0⟩
private def w1300 : Row := ⟨0,0,0,94186,0,0,0⟩
private def w1305 : Row := ⟨0,0,0,-34343,0,0,0⟩
private def w1306 : Row := ⟨0,0,0,-233303,0,0,0⟩
private def w1308 : Row := ⟨0,0,0,-18592,0,0,0⟩
private def w1309 : Row := ⟨0,0,0,-211402,0,0,0⟩
private def w1324 : Row := ⟨0,0,0,274083,0,0,0⟩
private def w1326 : Row := ⟨0,0,0,53116,0,0,0⟩
private def w1327 : Row := ⟨0,0,0,116105,0,0,0⟩
private def w1329 : Row := ⟨0,0,0,-307903,0,0,0⟩
private def w1330 : Row := ⟨0,0,0,-144546,0,0,0⟩
private def w1332 : Row := ⟨0,0,0,-106932,0,0,0⟩
private def w1333 : Row := ⟨0,0,0,-41705,0,0,0⟩
private def w1335 : Row := ⟨0,0,0,-15737,0,0,0⟩
private def w1336 : Row := ⟨0,0,0,-63798,0,0,0⟩
private def w1338 : Row := ⟨0,0,0,-503985,0,0,0⟩
private def w1341 : Row := ⟨0,0,0,2034,0,0,0⟩
private def w1342 : Row := ⟨0,0,0,207693,0,0,0⟩
private def w1344 : Row := ⟨0,0,0,-38157,0,0,0⟩
private def w1345 : Row := ⟨0,0,0,124020,0,0,0⟩
private def w1348 : Row := ⟨0,0,0,-51159,0,0,0⟩
private def w1377 : Row := ⟨6100,132990,0,-27067,0,0,0⟩
private def w1378 : Row := ⟨0,0,0,-8807,0,0,0⟩
private def w1380 : Row := ⟨0,0,0,-39511,0,0,0⟩
private def w1381 : Row := ⟨0,0,0,-20565,0,0,0⟩
private def w1383 : Row := ⟨0,0,0,-77873,0,0,0⟩
private def w1384 : Row := ⟨0,0,0,-42943,0,0,0⟩
private def w1395 : Row := ⟨0,0,0,-18280,0,0,0⟩
private def w1396 : Row := ⟨49148,271167,0,0,0,0,0⟩
private def w1398 : Row := ⟨0,0,0,-60383,0,0,0⟩
private def w1399 : Row := ⟨0,0,0,-32799,0,0,0⟩
private def w1401 : Row := ⟨0,0,0,-51917,0,0,0⟩
private def w1402 : Row := ⟨0,0,0,-27710,0,0,0⟩
private def w1431 : Row := ⟨0,0,0,543560,0,0,0⟩
private def w1433 : Row := ⟨0,0,0,-117996,0,0,0⟩
private def w1436 : Row := ⟨0,0,0,-155194,0,0,0⟩
private def w1439 : Row := ⟨0,0,0,122266,0,0,0⟩
private def w1440 : Row := ⟨0,0,0,658802,0,0,0⟩
private def w1441 : Row := ⟨0,0,0,208517,0,0,0⟩
private def w1442 : Row := ⟨0,0,0,-171218,0,0,0⟩
private def w1445 : Row := ⟨0,0,0,130466,0,0,0⟩
private def w1446 : Row := ⟨0,0,0,-432957,0,0,0⟩
private def w1448 : Row := ⟨0,0,0,-300486,0,0,0⟩
private def w1485 : Row := ⟨-100949,125356,0,-70496,0,0,0⟩
private def w1487 : Row := ⟨0,0,0,30923,0,0,0⟩
private def w1488 : Row := ⟨0,0,0,69302,0,0,0⟩
private def w1489 : Row := ⟨0,0,0,45508,0,0,0⟩
private def w1490 : Row := ⟨0,0,0,-103626,0,0,0⟩
private def w1491 : Row := ⟨0,0,0,-24841,0,0,0⟩
private def w1492 : Row := ⟨0,0,0,57978,0,0,0⟩
private def w1493 : Row := ⟨0,0,0,-338888,0,0,0⟩
private def w1494 : Row := ⟨0,0,0,84176,315845,0,0⟩
private def w1495 : Row := ⟨0,0,0,-86124,0,0,0⟩
private def w1496 : Row := ⟨-379794,-205283,0,-224460,0,0,0⟩
private def w1497 : Row := ⟨0,0,0,-31648,0,0,0⟩
private def w1498 : Row := ⟨0,0,0,-18609,0,0,0⟩
private def w1499 : Row := ⟨0,0,0,487153,0,0,0⟩
private def w1500 : Row := ⟨0,0,0,-67831,0,0,0⟩
private def w1502 : Row := ⟨0,0,0,-1410306,0,0,0⟩
private def w1504 : Row := ⟨-63314,110144,0,0,0,0,0⟩
private def w1505 : Row := ⟨0,0,0,-104861,0,0,0⟩
private def w1506 : Row := ⟨0,0,0,-67169,0,0,0⟩
private def w1510 : Row := ⟨0,0,0,0,26184,0,0⟩
private def w1701 : Row := ⟨-26326,23089,0,5850,0,0,0⟩
private def w1702 : Row := ⟨-84339,80566,0,14528,0,0,0⟩
private def w1703 : Row := ⟨0,0,0,2368,0,0,0⟩
private def w1705 : Row := ⟨0,0,0,21104,0,0,0⟩
private def w1706 : Row := ⟨-36927,47350,0,5628,0,0,0⟩
private def w1710 : Row := ⟨0,0,0,8921,0,0,0⟩
private def w1712 : Row := ⟨-15965,30288,0,17741,0,0,0⟩
private def w1713 : Row := ⟨-42704,53702,0,15157,0,0,0⟩
private def w1714 : Row := ⟨0,0,0,7624,0,0,0⟩
private def w1715 : Row := ⟨0,0,0,26279,0,0,0⟩
private def w1716 : Row := ⟨0,0,0,-3891,0,0,0⟩
private def w1718 : Row := ⟨5815,18925,0,10401,0,0,0⟩

private def part0 (code : Nat) : Row :=
  if code < 15 then (if code < 9 then (if code < 4 then (if code < 1 then (if code == 0 then w0 else default) else (if code < 2 then (if code == 1 then w1 else default) else (if code == 2 then w2 else default))) else (if code < 5 then (if code == 4 then w4 else default) else (if code < 8 then (if code == 5 then w5 else default) else (if code == 8 then w8 else default)))) else (if code < 12 then (if code < 10 then (if code == 9 then w9 else default) else (if code < 11 then (if code == 10 then w10 else default) else (if code == 11 then w11 else default))) else (if code < 13 then (if code == 12 then w12 else default) else (if code < 14 then (if code == 13 then w13 else default) else (if code == 14 then w14 else default))))) else (if code < 31 then (if code < 28 then (if code < 17 then (if code == 15 then w15 else default) else (if code < 27 then (if code == 17 then w17 else default) else (if code == 27 then w27 else default))) else (if code < 29 then (if code == 28 then w28 else default) else (if code < 30 then (if code == 29 then w29 else default) else (if code == 30 then w30 else default)))) else (if code < 34 then (if code < 32 then (if code == 31 then w31 else default) else (if code < 33 then (if code == 32 then w32 else default) else (if code == 33 then w33 else default))) else (if code < 35 then (if code == 34 then w34 else default) else (if code < 36 then (if code == 35 then w35 else default) else (if code == 36 then w36 else default)))))

private def part37 (code : Nat) : Row :=
  if code < 51 then (if code < 44 then (if code < 40 then (if code < 38 then (if code == 37 then w37 else default) else (if code < 39 then (if code == 38 then w38 else default) else (if code == 39 then w39 else default))) else (if code < 41 then (if code == 40 then w40 else default) else (if code < 42 then (if code == 41 then w41 else default) else (if code == 42 then w42 else default)))) else (if code < 47 then (if code < 45 then (if code == 44 then w44 else default) else (if code < 46 then (if code == 45 then w45 else default) else (if code == 46 then w46 else default))) else (if code < 48 then (if code == 47 then w47 else default) else (if code < 49 then (if code == 48 then w48 else default) else (if code == 49 then w49 else default))))) else (if code < 88 then (if code < 82 then (if code < 52 then (if code == 51 then w51 else default) else (if code < 81 then (if code == 52 then w52 else default) else (if code == 81 then w81 else default))) else (if code < 83 then (if code == 82 then w82 else default) else (if code < 87 then (if code == 83 then w83 else default) else (if code == 87 then w87 else default)))) else (if code < 100 then (if code < 89 then (if code == 88 then w88 else default) else (if code < 99 then (if code == 89 then w89 else default) else (if code == 99 then w99 else default))) else (if code < 101 then (if code == 100 then w100 else default) else (if code < 105 then (if code == 101 then w101 else default) else (if code == 105 then w105 else default)))))

private def part106 (code : Nat) : Row :=
  if code < 148 then (if code < 140 then (if code < 136 then (if code < 107 then (if code == 106 then w106 else default) else (if code < 135 then (if code == 107 then w107 else default) else (if code == 135 then w135 else default))) else (if code < 137 then (if code == 136 then w136 else default) else (if code < 139 then (if code == 137 then w137 else default) else (if code == 139 then w139 else default)))) else (if code < 145 then (if code < 143 then (if code == 140 then w140 else default) else (if code < 144 then (if code == 143 then w143 else default) else (if code == 144 then w144 else default))) else (if code < 146 then (if code == 145 then w145 else default) else (if code < 147 then (if code == 146 then w146 else default) else (if code == 147 then w147 else default))))) else (if code < 191 then (if code < 152 then (if code < 149 then (if code == 148 then w148 else default) else (if code < 150 then (if code == 149 then w149 else default) else (if code == 150 then w150 else default))) else (if code < 189 then (if code == 152 then w152 else default) else (if code < 190 then (if code == 189 then w189 else default) else (if code == 190 then w190 else default)))) else (if code < 197 then (if code < 195 then (if code == 191 then w191 else default) else (if code < 196 then (if code == 195 then w195 else default) else (if code == 196 then w196 else default))) else (if code < 198 then (if code == 197 then w197 else default) else (if code < 199 then (if code == 198 then w198 else default) else (if code == 199 then w199 else default)))))

private def part200 (code : Nat) : Row :=
  if code < 414 then (if code < 213 then (if code < 207 then (if code < 204 then (if code == 200 then w200 else default) else (if code < 206 then (if code == 204 then w204 else default) else (if code == 206 then w206 else default))) else (if code < 208 then (if code == 207 then w207 else default) else (if code < 209 then (if code == 208 then w208 else default) else (if code == 209 then w209 else default)))) else (if code < 405 then (if code < 214 then (if code == 213 then w213 else default) else (if code < 215 then (if code == 214 then w214 else default) else (if code == 215 then w215 else default))) else (if code < 407 then (if code == 405 then w405 else default) else (if code < 413 then (if code == 407 then w407 else default) else (if code == 413 then w413 else default))))) else (if code < 437 then (if code < 422 then (if code < 416 then (if code == 414 then w414 else default) else (if code < 420 then (if code == 416 then w416 else default) else (if code == 420 then w420 else default))) else (if code < 432 then (if code == 422 then w422 else default) else (if code < 434 then (if code == 432 then w432 else default) else (if code == 434 then w434 else default)))) else (if code < 442 then (if code < 440 then (if code == 437 then w437 else default) else (if code < 441 then (if code == 440 then w440 else default) else (if code == 441 then w441 else default))) else (if code < 443 then (if code == 442 then w442 else default) else (if code < 447 then (if code == 443 then w443 else default) else (if code == 447 then w447 else default)))))

private def part449 (code : Nat) : Row :=
  if code < 472 then (if code < 465 then (if code < 461 then (if code < 459 then (if code == 449 then w449 else default) else (if code < 460 then (if code == 459 then w459 else default) else (if code == 460 then w460 else default))) else (if code < 462 then (if code == 461 then w461 else default) else (if code < 464 then (if code == 462 then w462 else default) else (if code == 464 then w464 else default)))) else (if code < 468 then (if code < 466 then (if code == 465 then w465 else default) else (if code < 467 then (if code == 466 then w466 else default) else (if code == 467 then w467 else default))) else (if code < 469 then (if code == 468 then w468 else default) else (if code < 470 then (if code == 469 then w469 else default) else (if code == 470 then w470 else default))))) else (if code < 513 then (if code < 479 then (if code < 476 then (if code == 472 then w472 else default) else (if code < 477 then (if code == 476 then w476 else default) else (if code == 477 then w477 else default))) else (if code < 480 then (if code == 479 then w479 else default) else (if code < 485 then (if code == 480 then w480 else default) else (if code == 485 then w485 else default)))) else (if code < 518 then (if code < 514 then (if code == 513 then w513 else default) else (if code < 516 then (if code == 514 then w514 else default) else (if code == 516 then w516 else default))) else (if code < 519 then (if code == 518 then w518 else default) else (if code < 520 then (if code == 519 then w519 else default) else (if code == 520 then w520 else default)))))

private def part521 (code : Nat) : Row :=
  if code < 575 then (if code < 539 then (if code < 534 then (if code < 531 then (if code == 521 then w521 else default) else (if code < 533 then (if code == 531 then w531 else default) else (if code == 533 then w533 else default))) else (if code < 537 then (if code == 534 then w534 else default) else (if code < 538 then (if code == 537 then w537 else default) else (if code == 538 then w538 else default)))) else (if code < 569 then (if code < 567 then (if code == 539 then w539 else default) else (if code < 568 then (if code == 567 then w567 else default) else (if code == 568 then w568 else default))) else (if code < 571 then (if code == 569 then w569 else default) else (if code < 572 then (if code == 571 then w571 else default) else (if code == 572 then w572 else default))))) else (if code < 584 then (if code < 579 then (if code < 576 then (if code == 575 then w575 else default) else (if code < 578 then (if code == 576 then w576 else default) else (if code == 578 then w578 else default))) else (if code < 581 then (if code == 579 then w579 else default) else (if code < 582 then (if code == 581 then w581 else default) else (if code == 582 then w582 else default)))) else (if code < 623 then (if code < 621 then (if code == 584 then w584 else default) else (if code < 622 then (if code == 621 then w621 else default) else (if code == 622 then w622 else default))) else (if code < 624 then (if code == 623 then w623 else default) else (if code < 625 then (if code == 624 then w624 else default) else (if code == 625 then w625 else default)))))

private def part626 (code : Nat) : Row :=
  if code < 640 then (if code < 633 then (if code < 630 then (if code < 627 then (if code == 626 then w626 else default) else (if code < 628 then (if code == 627 then w627 else default) else (if code == 628 then w628 else default))) else (if code < 631 then (if code == 630 then w630 else default) else (if code < 632 then (if code == 631 then w631 else default) else (if code == 632 then w632 else default)))) else (if code < 636 then (if code < 634 then (if code == 633 then w633 else default) else (if code < 635 then (if code == 634 then w634 else default) else (if code == 635 then w635 else default))) else (if code < 638 then (if code == 636 then w636 else default) else (if code < 639 then (if code == 638 then w638 else default) else (if code == 639 then w639 else default))))) else (if code < 837 then (if code < 643 then (if code < 641 then (if code == 640 then w640 else default) else (if code < 642 then (if code == 641 then w641 else default) else (if code == 642 then w642 else default))) else (if code < 646 then (if code == 643 then w643 else default) else (if code < 647 then (if code == 646 then w646 else default) else (if code == 647 then w647 else default)))) else (if code < 841 then (if code < 838 then (if code == 837 then w837 else default) else (if code < 839 then (if code == 838 then w838 else default) else (if code == 839 then w839 else default))) else (if code < 842 then (if code == 841 then w841 else default) else (if code < 846 then (if code == 842 then w842 else default) else (if code == 846 then w846 else default)))))

private def part847 (code : Nat) : Row :=
  if code < 1308 then (if code < 854 then (if code < 850 then (if code < 848 then (if code == 847 then w847 else default) else (if code < 849 then (if code == 848 then w848 else default) else (if code == 849 then w849 else default))) else (if code < 851 then (if code == 850 then w850 else default) else (if code < 852 then (if code == 851 then w851 else default) else (if code == 852 then w852 else default)))) else (if code < 1300 then (if code < 1296 then (if code == 854 then w854 else default) else (if code < 1297 then (if code == 1296 then w1296 else default) else (if code == 1297 then w1297 else default))) else (if code < 1305 then (if code == 1300 then w1300 else default) else (if code < 1306 then (if code == 1305 then w1305 else default) else (if code == 1306 then w1306 else default))))) else (if code < 1330 then (if code < 1326 then (if code < 1309 then (if code == 1308 then w1308 else default) else (if code < 1324 then (if code == 1309 then w1309 else default) else (if code == 1324 then w1324 else default))) else (if code < 1327 then (if code == 1326 then w1326 else default) else (if code < 1329 then (if code == 1327 then w1327 else default) else (if code == 1329 then w1329 else default)))) else (if code < 1335 then (if code < 1332 then (if code == 1330 then w1330 else default) else (if code < 1333 then (if code == 1332 then w1332 else default) else (if code == 1333 then w1333 else default))) else (if code < 1336 then (if code == 1335 then w1335 else default) else (if code < 1338 then (if code == 1336 then w1336 else default) else (if code == 1338 then w1338 else default)))))

private def part1341 (code : Nat) : Row :=
  if code < 1396 then (if code < 1378 then (if code < 1345 then (if code < 1342 then (if code == 1341 then w1341 else default) else (if code < 1344 then (if code == 1342 then w1342 else default) else (if code == 1344 then w1344 else default))) else (if code < 1348 then (if code == 1345 then w1345 else default) else (if code < 1377 then (if code == 1348 then w1348 else default) else (if code == 1377 then w1377 else default)))) else (if code < 1383 then (if code < 1380 then (if code == 1378 then w1378 else default) else (if code < 1381 then (if code == 1380 then w1380 else default) else (if code == 1381 then w1381 else default))) else (if code < 1384 then (if code == 1383 then w1383 else default) else (if code < 1395 then (if code == 1384 then w1384 else default) else (if code == 1395 then w1395 else default))))) else (if code < 1433 then (if code < 1401 then (if code < 1398 then (if code == 1396 then w1396 else default) else (if code < 1399 then (if code == 1398 then w1398 else default) else (if code == 1399 then w1399 else default))) else (if code < 1402 then (if code == 1401 then w1401 else default) else (if code < 1431 then (if code == 1402 then w1402 else default) else (if code == 1431 then w1431 else default)))) else (if code < 1440 then (if code < 1436 then (if code == 1433 then w1433 else default) else (if code < 1439 then (if code == 1436 then w1436 else default) else (if code == 1439 then w1439 else default))) else (if code < 1441 then (if code == 1440 then w1440 else default) else (if code < 1442 then (if code == 1441 then w1441 else default) else (if code == 1442 then w1442 else default)))))

private def part1445 (code : Nat) : Row :=
  if code < 1495 then (if code < 1489 then (if code < 1485 then (if code < 1446 then (if code == 1445 then w1445 else default) else (if code < 1448 then (if code == 1446 then w1446 else default) else (if code == 1448 then w1448 else default))) else (if code < 1487 then (if code == 1485 then w1485 else default) else (if code < 1488 then (if code == 1487 then w1487 else default) else (if code == 1488 then w1488 else default)))) else (if code < 1492 then (if code < 1490 then (if code == 1489 then w1489 else default) else (if code < 1491 then (if code == 1490 then w1490 else default) else (if code == 1491 then w1491 else default))) else (if code < 1493 then (if code == 1492 then w1492 else default) else (if code < 1494 then (if code == 1493 then w1493 else default) else (if code == 1494 then w1494 else default))))) else (if code < 1502 then (if code < 1498 then (if code < 1496 then (if code == 1495 then w1495 else default) else (if code < 1497 then (if code == 1496 then w1496 else default) else (if code == 1497 then w1497 else default))) else (if code < 1499 then (if code == 1498 then w1498 else default) else (if code < 1500 then (if code == 1499 then w1499 else default) else (if code == 1500 then w1500 else default)))) else (if code < 1506 then (if code < 1504 then (if code == 1502 then w1502 else default) else (if code < 1505 then (if code == 1504 then w1504 else default) else (if code == 1505 then w1505 else default))) else (if code < 1510 then (if code == 1506 then w1506 else default) else (if code < 1701 then (if code == 1510 then w1510 else default) else (if code == 1701 then w1701 else default)))))

private def part1702 (code : Nat) : Row :=
  if code < 1712 then (if code < 1705 then (if code < 1703 then (if code == 1702 then w1702 else default) else (if code == 1703 then w1703 else default)) else (if code < 1706 then (if code == 1705 then w1705 else default) else (if code < 1710 then (if code == 1706 then w1706 else default) else (if code == 1710 then w1710 else default)))) else (if code < 1715 then (if code < 1713 then (if code == 1712 then w1712 else default) else (if code < 1714 then (if code == 1713 then w1713 else default) else (if code == 1714 then w1714 else default))) else (if code < 1716 then (if code == 1715 then w1715 else default) else (if code < 1718 then (if code == 1716 then w1716 else default) else (if code == 1718 then w1718 else default))))

def weights (code : Nat) : Row :=
  if code < 521 then (if code < 106 then (if code < 37 then (part0 code) else (part37 code)) else (if code < 200 then (part106 code) else (if code < 449 then (part200 code) else (part449 code)))) else (if code < 1341 then (if code < 626 then (part521 code) else (if code < 847 then (part626 code) else (part847 code))) else (if code < 1445 then (part1341 code) else (if code < 1702 then (part1445 code) else (part1702 code))))

open PairMoment

private def v0 : Array Int := #[0,-1,-1,-1,0,4,-1,4,-3,2,0,0,0,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2]
private def v1 : Array Int := #[0,4,2,-4,0,-1,-2,1,0,0,-1,0,1,0,4,0,-4,0,0,0,0,0,0,0,0,0,0,0,0,-3,0,0,0,3,0,0]
private def v2 : Array Int := #[1,-1,-2,-1,0,4,-2,4,-3,3,-1,0,-1,-4,1,0,1,-1,0,0,0,0,0,0,0,0,0,3,0,-1,0,0,0,-1,0,-3]
private def v3 : Array Int := #[2,-2,-1,-2,2,1,-1,1,0,-2,1,1,1,-2,1,1,1,-1,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,-1,0,4]
private def v4 : Array Int := #[3,-2,-2,-2,0,4,-2,4,0,0,1,0,1,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,1,0,0,0,1,0,0]
private def v5 : Array Int := #[0,-1,-1,2,0,0,0,0,-1,1,3,0,-1,-2,0,-1,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,-2,0,-2]
private def v6 : Array Int := #[0,-2,0,4,-1,-1,-1,0,-1,0,3,0,-2,-2,0,-1,0,0,0,0,0,0,0,0,0,0,0,2,0,-3,0,0,0,-2,0,1]
private def v7 : Array Int := #[0,-3,1,-1,1,-2,4,0,-1,-2,0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,-2,0,0,0,1,0,1]
private def v8 : Array Int := #[1,4,-2,-1,0,1,-3,0,1,1,-1,0,2,-2,1,-1,0,1,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,1,0,-1]
private def v9 : Array Int := #[-1,0,-1,1,0,1,1,0,0,2,0,1,-1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,-1,4,0,0,0,0,1,-3,0]
private def v10 : Array Int := #[-1,0,-2,1,0,2,1,0,0,0,1,1,1,0,-3,0,0,0,0,0,0,0,0,0,0,0,0,2,4,0,0,0,0,1,-4,0]
private def v11 : Array Int := #[-1,0,0,-1,0,3,-1,0,0,4,-2,0,-1,0,-2,0,0,0,0,0,0,0,0,0,0,0,0,-2,2,4,0,0,0,-3,-1,-1]
private def v12 : Array Int := #[0,0,-1,0,0,2,1,0,0,-2,2,2,2,0,-3,0,0,0,0,0,0,0,0,0,0,0,0,-2,4,1,0,0,0,2,-3,0]
private def v13 : Array Int := #[0,0,-2,1,0,2,0,0,-1,3,-1,1,1,1,-3,0,-1,0,0,0,0,0,0,0,0,0,0,-3,4,1,0,0,0,1,-2,0]
private def v14 : Array Int := #[-1,0,-2,0,0,2,-3,0,4,1,1,0,3,-4,-2,0,0,0,0,0,0,0,0,0,0,0,0,-1,2,0,0,0,0,-3,0,0]
private def v15 : Array Int := #[-1,0,-1,2,-2,0,0,-3,4,-3,1,1,-1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,-4,3,2,0,0,0,0,0,-1]
private def v16 : Array Int := #[0,-1,2,1,1,0,0,1,-3,2,1,0,-3,1,0,0,0,0,0,0,0,0,0,0,0,0,0,-3,-1,4,0,0,0,0,-1,1]
private def v17 : Array Int := #[0,0,-1,0,2,0,1,2,-2,-2,0,4,1,-3,0,0,0,0,0,0,0,0,0,0,0,0,0,4,1,-1,0,0,0,0,-1,-2]
private def v18 : Array Int := #[0,2,-1,-1,-1,0,0,-1,2,1,-3,0,-2,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-3,1,0,0,0,0,2,-1]
private def v19 : Array Int := #[1,-1,2,0,-1,0,-2,-1,2,-2,1,2,1,1,0,0,0,-2,0,0,0,0,0,0,0,0,0,-3,4,0,0,0,0,0,-3,2]
private def v20 : Array Int := #[1,1,0,1,-1,0,0,2,-2,4,-3,-1,1,1,0,1,0,-1,0,0,0,0,0,0,0,0,0,-1,3,-1,0,0,0,3,-1,-1]
private def v21 : Array Int := #[1,-1,0,-3,0,0,-2,3,0,1,-1,-1,-2,0,3,0,-1,0,0,0,0,0,0,0,0,0,0,4,-2,-3,0,0,0,0,0,-1]
private def v22 : Array Int := #[3,-2,0,-3,4,0,-1,0,0,0,0,2,0,-1,1,0,0,0,0,0,0,0,0,0,0,0,0,3,0,-1,0,0,0,3,1,-4]
private def v23 : Array Int := #[4,1,0,-1,-1,0,0,-1,0,1,0,-3,4,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,-2,0,0,0,0,3,0]
private def v24 : Array Int := #[-2,0,-1,0,0,3,-1,3,0,1,-1,-2,-1,0,2,-2,2,4,0,0,0,0,0,0,0,0,0,2,2,1,2,-2,-2,1,-2,0]
private def v25 : Array Int := #[-2,0,0,0,0,0,0,0,4,-2,2,2,2,2,-4,2,-4,2,0,0,0,0,0,0,0,0,0,-1,4,0,4,0,-2,0,-2,0]
private def v26 : Array Int := #[-3,0,4,0,0,-2,4,-2,0,0,-2,-1,-2,4,0,-1,0,2,0,0,0,0,0,0,0,0,0,0,0,-1,0,1,1,-1,1,0]
private def v27 : Array Int := #[0,0,4,0,0,0,-4,0,0,0,0,1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def v28 : Array Int := #[0,1,-3,-1,0,0,3,0,0,0,4,4,-4,0,1,-4,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,-3,0]
private def v29 : Array Int := #[1,0,-2,0,0,-1,-2,-1,4,0,1,1,1,2,-3,1,-3,-1,0,0,0,0,0,0,0,0,0,-2,1,0,1,-1,0,0,0,0]
private def v30 : Array Int := #[1,0,1,0,0,1,1,1,-3,0,-1,-1,-1,2,1,-1,1,0,0,0,0,0,0,0,0,0,0,4,-2,0,-2,-1,1,0,1,0]
private def v31 : Array Int := #[4,0,-1,0,0,1,-1,1,-3,0,-1,-1,-1,1,2,-1,2,-3,0,0,0,0,0,0,0,0,0,4,0,0,0,-3,0,0,0,0]
private def v32 : Array Int := #[-1,0,1,0,0,0,4,0,-3,0,2,0,-1,0,0,-2,0,1,0,0,0,0,0,0,0,0,0,3,-4,0,-2,2,0,0,0,0]
private def v33 : Array Int := #[0,-1,0,0,0,1,1,0,-1,0,-3,0,-1,2,-1,4,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,-1,1,-1,0,0,0]
private def v34 : Array Int := #[2,0,1,0,0,0,0,0,-2,0,-3,0,-2,4,1,4,0,-3,0,0,0,0,0,0,0,0,0,2,1,0,-1,0,0,1,0,0]
private def v35 : Array Int := #[-1,0,0,1,0,0,-1,1,0,-1,0,-1,0,0,-1,2,-2,4,0,0,0,0,0,0,0,0,0,-1,3,-1,3,-1,-2,0,-1,0]
private def v36 : Array Int := #[0,-3,0,1,0,0,2,-1,0,0,0,0,-1,0,0,-1,4,-2,0,0,0,0,0,0,0,0,0,1,-2,1,-4,1,2,0,0,0]
private def v37 : Array Int := #[3,1,0,0,0,0,0,-1,0,-2,0,-1,4,0,-1,4,0,-2,0,0,0,0,0,0,0,0,0,1,1,-1,3,0,-2,0,1,0]
private def v38 : Array Int := #[4,1,0,0,0,0,-2,-1,0,-2,0,-2,2,0,2,4,0,-3,0,0,0,0,0,0,0,0,0,1,2,1,0,0,-2,0,0,0]
private def v39 : Array Int := #[0,-1,0,-1,1,0,2,0,0,-3,1,-3,-1,4,2,0,0,0,0,0,0,0,0,0,0,0,0,1,-3,1,-4,-1,1,3,0,2]
private def v40 : Array Int := #[1,-1,0,0,0,0,1,0,0,1,1,-2,0,0,-1,3,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,4,0,-2,0,0,-1]
private def v41 : Array Int := #[1,2,0,0,0,0,-2,0,0,0,-1,-3,0,0,3,-1,0,4,0,0,0,0,0,0,0,0,0,0,3,0,3,-3,-2,0,0,0]
private def v42 : Array Int := #[2,-1,0,0,0,0,0,0,0,4,1,-1,-2,0,0,1,0,-2,0,0,0,0,0,0,0,0,0,0,0,3,1,1,1,0,0,-4]
private def v43 : Array Int := #[2,1,0,0,0,0,-2,0,0,0,1,-2,1,0,1,0,0,2,0,0,0,0,0,0,0,0,0,0,3,-1,4,-3,-1,0,0,0]
private def v44 : Array Int := #[-1,0,0,0,1,0,-1,1,0,0,0,0,-3,-1,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,-2,4,-1,0,0,0,0]
private def v45 : Array Int := #[-2,2,0,2,0,0,-2,0,0,0,0,-2,-1,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,1,-2,0,0,1,0]
private def v46 : Array Int := #[0,-1,0,0,2,0,-3,0,0,1,0,1,-2,1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,1,4,0,-1,0,-1,-2,-1]
private def v47 : Array Int := #[2,1,0,4,-3,0,-4,0,0,1,1,-4,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,-2,-1,0,-2,2,2]
private def v48 : Array Int := #[3,0,0,3,-2,0,-2,-2,0,0,1,-1,2,0,0,0,0,-3,0,0,0,0,0,0,0,0,0,0,4,2,-3,0,0,-1,-1,-1]
private def v49 : Array Int := #[4,-2,0,-1,-2,0,2,0,0,2,0,-1,2,1,0,0,1,-4,0,0,0,0,0,0,0,0,0,-1,1,-2,-1,2,0,-1,1,2]
private def v50 : Array Int := #[-1,0,0,0,1,0,0,0,0,-2,0,2,0,0,-1,2,-1,2,0,0,0,0,0,0,0,0,0,0,0,1,0,4,-3,1,-3,2]
private def v51 : Array Int := #[0,0,0,0,0,0,0,0,0,-1,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,4,0,-1,0,-1,0,-1,0,0]
private def v52 : Array Int := #[0,2,0,-2,0,0,0,0,0,0,0,4,0,0,-1,-4,1,0,0,0,0,0,0,0,0,0,0,0,-1,-1,1,0,1,1,-1,0]
private def v53 : Array Int := #[1,-1,0,1,-1,0,0,0,0,1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,4,-2,1,-2,1,-3,0,1]
private def v54 : Array Int := #[1,-3,0,0,1,0,0,0,0,-2,0,-1,0,0,-1,4,0,-2,0,0,0,0,0,0,0,0,0,0,1,-2,-1,0,-1,1,0,1]
private def v55 : Array Int := #[2,-3,0,-1,2,0,0,0,0,-2,0,0,0,0,0,4,0,-2,0,0,0,0,0,0,0,0,0,0,0,1,-1,0,-1,1,0,-1]
private def v56 : Array Int := #[3,-1,0,0,-2,0,0,0,0,3,-1,-2,1,1,-1,1,0,-2,0,0,0,0,0,0,0,0,0,0,4,-2,2,-1,0,-3,0,0]

def factors : Nat → Factors
  | 0 => [(2338, fun x => v0[x]?.getD 0),(408, fun x => v1[x]?.getD 0),(1231, fun x => v2[x]?.getD 0),(144, fun x => v3[x]?.getD 0),(3237, fun x => v4[x]?.getD 0)]
  | 1 => [(130, fun x => v5[x]?.getD 0),(19, fun x => v6[x]?.getD 0),(448, fun x => v7[x]?.getD 0),(190, fun x => v8[x]?.getD 0)]
  | 3 => [(849, fun x => v9[x]?.getD 0),(4887, fun x => v10[x]?.getD 0),(1125, fun x => v11[x]?.getD 0),(1030, fun x => v12[x]?.getD 0),(515, fun x => v13[x]?.getD 0)]
  | 4 => [(412, fun x => v14[x]?.getD 0)]
  | 5 => [(238, fun x => v15[x]?.getD 0),(5382, fun x => v16[x]?.getD 0),(254, fun x => v17[x]?.getD 0),(8158, fun x => v18[x]?.getD 0),(195, fun x => v19[x]?.getD 0),(5762, fun x => v20[x]?.getD 0)]
  | 9 => [(17, fun x => v21[x]?.getD 0),(64, fun x => v22[x]?.getD 0),(47, fun x => v23[x]?.getD 0)]
  | 15 => [(5574, fun x => v24[x]?.getD 0),(1131, fun x => v25[x]?.getD 0),(2294, fun x => v26[x]?.getD 0),(5336, fun x => v27[x]?.getD 0),(1264, fun x => v28[x]?.getD 0),(2953, fun x => v29[x]?.getD 0),(2136, fun x => v30[x]?.getD 0),(2357, fun x => v31[x]?.getD 0)]
  | 16 => [(6227, fun x => v32[x]?.getD 0),(8426, fun x => v33[x]?.getD 0),(377, fun x => v34[x]?.getD 0)]
  | 21 => [(4774, fun x => v35[x]?.getD 0),(3455, fun x => v36[x]?.getD 0),(1724, fun x => v37[x]?.getD 0),(427, fun x => v38[x]?.getD 0)]
  | 22 => [(5057, fun x => v39[x]?.getD 0),(6459, fun x => v40[x]?.getD 0),(434, fun x => v41[x]?.getD 0),(3426, fun x => v42[x]?.getD 0),(7013, fun x => v43[x]?.getD 0)]
  | 23 => [(528, fun x => v44[x]?.getD 0),(609, fun x => v45[x]?.getD 0),(150, fun x => v46[x]?.getD 0),(94, fun x => v47[x]?.getD 0),(1961, fun x => v48[x]?.getD 0),(1850, fun x => v49[x]?.getD 0)]
  | 45 => [(54, fun x => v50[x]?.getD 0),(50, fun x => v51[x]?.getD 0),(714, fun x => v52[x]?.getD 0)]
  | 46 => [(103, fun x => v53[x]?.getD 0),(184, fun x => v54[x]?.getD 0),(8, fun x => v55[x]?.getD 0),(20, fun x => v56[x]?.getD 0)]
  | _ => []

def gram : Gram := fun p => dot (factors p)

def score := netScore shape weights gram

def nextShape : Shape := ⟨16,20,11,11,false⟩

def difference : FullFour.Score := fun a b c d ab ac ad bc bd cd =>
  netScore nextShape weights gram a b c d ab ac ad bc bd cd -
    score a b c d ab ac ad bc bd cd

end CH.CompromiseGeneric.Rays.d13_h16_step3_4
