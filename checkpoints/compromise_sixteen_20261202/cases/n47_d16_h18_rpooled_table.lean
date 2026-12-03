import checkpoints.compromise_generic_20261201.cg_MomentScore

namespace CH.CompromiseGeneric.Cases.n47_d16_h18_rpooled
open BudgetTable Four

def shape : Shape := ⟨16,18,12,12,false⟩

private def w0 : Row := ⟨0,214707265,0,-844830907,0,0,0⟩
private def w1 : Row := ⟨0,0,0,-1884425612,0,1221176129,0⟩
private def w2 : Row := ⟨0,0,0,-349853850,0,439822027,0⟩
private def w4 : Row := ⟨0,0,0,0,561868206,510592029,0⟩
private def w5 : Row := ⟨0,0,0,-1356799473,0,0,0⟩
private def w8 : Row := ⟨0,0,0,0,0,1584583194,0⟩
private def w9 : Row := ⟨649084862,0,0,-842649353,0,846481753,0⟩
private def w10 : Row := ⟨0,736011272,0,-1103261801,0,0,0⟩
private def w11 : Row := ⟨0,0,0,0,0,476516075,0⟩
private def w12 : Row := ⟨0,0,0,-2707188211,0,1128410846,0⟩
private def w13 : Row := ⟨-6395430699,0,0,0,0,0,0⟩
private def w14 : Row := ⟨0,0,0,-688860357,0,1646414020,0⟩
private def w15 : Row := ⟨0,0,0,-2356269985,0,656637883,0⟩
private def w17 : Row := ⟨0,0,0,0,0,725205475,0⟩
private def w27 : Row := ⟨371734092,414082374,0,-668945862,0,0,0⟩
private def w28 : Row := ⟨-219584532,40862355,0,0,0,0,0⟩
private def w29 : Row := ⟨0,0,0,-2347568687,391795481,0,0⟩
private def w30 : Row := ⟨0,0,0,-1505281537,0,540873097,0⟩
private def w31 : Row := ⟨0,392139652,0,-2346526777,0,0,0⟩
private def w32 : Row := ⟨0,0,0,-3468660401,0,328000927,0⟩
private def w33 : Row := ⟨0,0,0,-773480568,0,321207133,0⟩
private def w34 : Row := ⟨1218334742,0,0,-2659341202,471513190,0,0⟩
private def w35 : Row := ⟨0,0,0,0,0,97237733,0⟩
private def w36 : Row := ⟨1391399078,2438896318,0,-281468506,0,686672365,0⟩
private def w37 : Row := ⟨-1385437030,0,0,-243023981,270438037,0,0⟩
private def w38 : Row := ⟨0,0,0,-2423131191,0,94195560,0⟩
private def w39 : Row := ⟨0,0,0,-661571952,0,319149704,0⟩
private def w40 : Row := ⟨-844903398,782447978,0,-2805450268,0,0,0⟩
private def w41 : Row := ⟨0,0,0,-3336079221,0,261304758,0⟩
private def w42 : Row := ⟨0,0,0,-2833124944,0,276720990,0⟩
private def w44 : Row := ⟨0,0,0,-6621391559,0,140219890,0⟩
private def w45 : Row := ⟨0,7120840,0,0,0,0,0⟩
private def w46 : Row := ⟨0,134427634,0,0,0,0,0⟩
private def w47 : Row := ⟨0,0,0,-865373555,0,135879190,0⟩
private def w48 : Row := ⟨595342889,2329460831,0,0,0,129774703,0⟩
private def w49 : Row := ⟨0,2067656498,0,0,0,0,0⟩
private def w52 : Row := ⟨0,0,0,0,0,219122111,0⟩
private def w81 : Row := ⟨86215446,3778150504,0,-5774652777,0,1667519479,0⟩
private def w82 : Row := ⟨-3716864502,0,0,-2086439681,0,0,0⟩
private def w83 : Row := ⟨0,0,0,-3777647543,0,1355215544,0⟩
private def w87 : Row := ⟨0,0,0,-8164370196,0,1269261667,0⟩
private def w88 : Row := ⟨-1749336407,890295318,0,-6739810220,0,105337760,0⟩
private def w89 : Row := ⟨0,0,0,-7672015579,0,1150660983,0⟩
private def w99 : Row := ⟨0,9600600598,0,-5134998471,0,1743306506,0⟩
private def w100 : Row := ⟨-2666381526,4732474598,0,-2308442501,0,0,0⟩
private def w101 : Row := ⟨0,0,0,-3294502913,0,1844838924,0⟩
private def w105 : Row := ⟨0,2852177449,0,-4067129860,0,1293564342,0⟩
private def w106 : Row := ⟨0,0,0,-2797307695,0,0,0⟩
private def w107 : Row := ⟨0,0,0,-4870233431,0,1458733009,0⟩
private def w135 : Row := ⟨0,0,0,0,0,415574795,0⟩
private def w136 : Row := ⟨132828823,3640481172,0,0,0,0,0⟩
private def w137 : Row := ⟨0,0,0,-914167652,0,335902303,0⟩
private def w139 : Row := ⟨0,0,0,0,0,531316865,0⟩
private def w140 : Row := ⟨0,0,0,-3858863739,0,0,0⟩
private def w143 : Row := ⟨0,0,0,0,0,194378020,0⟩
private def w144 : Row := ⟨-937973202,0,0,0,0,0,0⟩
private def w145 : Row := ⟨-1405496038,277761829,0,-327605044,0,0,0⟩
private def w146 : Row := ⟨0,6627767,0,-267535998,0,0,0⟩
private def w147 : Row := ⟨0,0,0,0,0,254507394,0⟩
private def w148 : Row := ⟨0,0,0,-616852450,0,1055458969,0⟩
private def w149 : Row := ⟨0,0,0,0,0,961834062,0⟩
private def w150 : Row := ⟨0,1436894640,0,-1790629251,0,273497485,0⟩
private def w152 : Row := ⟨0,0,0,-2482937677,0,367712869,0⟩
private def w189 : Row := ⟨-324470477,2089099067,0,-5750749143,586305744,969273382,0⟩
private def w190 : Row := ⟨-299424998,10245353582,0,-8962064229,0,1016094614,0⟩
private def w191 : Row := ⟨0,0,0,-3613915188,0,1057441930,0⟩
private def w195 : Row := ⟨-486319528,0,0,-2872931677,1409444520,0,0⟩
private def w196 : Row := ⟨0,3477179652,0,-6166614002,0,1044449368,0⟩
private def w197 : Row := ⟨0,0,0,-2406397213,17397015,347290177,0⟩
private def w198 : Row := ⟨-991461720,6334682184,0,-4555920188,8184510309,0,0⟩
private def w199 : Row := ⟨-6254437891,0,0,-7578935633,0,1140240509,0⟩
private def w200 : Row := ⟨0,-1109800581,0,-9458282654,5120148379,0,0⟩
private def w204 : Row := ⟨-4000687358,-388322789,0,-7126064196,0,1605698499,0⟩
private def w206 : Row := ⟨2013425885,0,0,-11687690590,2834293409,96030231,0⟩
private def w207 : Row := ⟨0,3659407901,0,0,54564514,535560297,0⟩
private def w208 : Row := ⟨1133389058,7230022672,0,0,0,0,0⟩
private def w209 : Row := ⟨0,0,0,-1716012819,707892213,787072019,0⟩
private def w214 : Row := ⟨475231826,4212066621,0,0,0,491094011,0⟩
private def w215 : Row := ⟨0,2294020192,0,-3346750710,0,517446316,0⟩
private def w405 : Row := ⟨0,0,0,-5869966073,0,0,0⟩
private def w407 : Row := ⟨0,6401982425,0,-6739046950,84315626,45736362,0⟩
private def w413 : Row := ⟨0,0,0,-8027769423,0,223727209,0⟩
private def w414 : Row := ⟨-1002554416,5171980571,0,-5339480493,0,0,0⟩
private def w416 : Row := ⟨-483318452,1746933949,0,-3402909607,0,0,0⟩
private def w420 : Row := ⟨-239162815,4307372558,0,-6534266482,0,127740510,0⟩
private def w422 : Row := ⟨0,832637780,0,-4318643145,0,249540172,0⟩
private def w432 : Row := ⟨0,0,0,218130020,0,0,0⟩
private def w437 : Row := ⟨0,0,0,-232989815,0,0,0⟩
private def w440 : Row := ⟨0,0,0,-1254141566,0,0,0⟩
private def w441 : Row := ⟨0,0,0,554648058,0,0,0⟩
private def w442 : Row := ⟨0,0,0,-175030151,0,0,0⟩
private def w443 : Row := ⟨0,0,0,-3244577866,0,0,0⟩
private def w447 : Row := ⟨0,0,0,714041357,0,0,0⟩
private def w449 : Row := ⟨0,0,0,-3257999635,0,0,0⟩
private def w459 : Row := ⟨259235343,190188766,0,-1696515527,303786361,0,0⟩
private def w461 : Row := ⟨0,0,0,-1110340871,843709584,0,0⟩
private def w464 : Row := ⟨0,0,0,-3093058500,0,0,0⟩
private def w465 : Row := ⟨0,0,0,0,436711258,0,0⟩
private def w466 : Row := ⟨0,0,0,-822997938,0,0,0⟩
private def w467 : Row := ⟨0,0,0,-2098004325,0,0,0⟩
private def w469 : Row := ⟨0,0,0,-1946915340,0,0,0⟩
private def w470 : Row := ⟨0,3265733113,0,-3897629601,0,0,0⟩
private def w472 : Row := ⟨0,0,0,0,1696732286,0,0⟩
private def w473 : Row := ⟨0,0,0,0,102424731,0,0⟩
private def w474 : Row := ⟨0,0,0,-1731862129,0,0,0⟩
private def w476 : Row := ⟨0,0,0,-5667183142,114512417,0,0⟩
private def w478 : Row := ⟨548900482,0,0,0,0,0,0⟩
private def w479 : Row := ⟨0,0,0,-2178922516,0,0,0⟩
private def w483 : Row := ⟨0,0,0,-242768883,0,0,0⟩
private def w485 : Row := ⟨0,0,0,-1037890189,0,0,0⟩
private def w513 : Row := ⟨0,0,0,4141880818,2917646504,0,0⟩
private def w515 : Row := ⟨0,0,0,-2598626119,2546365897,0,0⟩
private def w516 : Row := ⟨0,0,0,1337717917,0,0,0⟩
private def w517 : Row := ⟨0,0,0,4676942605,0,0,0⟩
private def w518 : Row := ⟨0,0,0,-9645554392,0,0,0⟩
private def w519 : Row := ⟨0,0,0,-87846613,1318201361,0,0⟩
private def w520 : Row := ⟨0,0,0,-3235871256,0,0,0⟩
private def w521 : Row := ⟨0,0,0,-8667528101,1838216085,0,0⟩
private def w531 : Row := ⟨0,0,0,4025274303,0,0,0⟩
private def w533 : Row := ⟨0,0,0,-2508686507,0,0,0⟩
private def w534 : Row := ⟨0,0,0,703681376,0,0,0⟩
private def w538 : Row := ⟨0,0,0,-2538189246,0,0,0⟩
private def w539 : Row := ⟨0,0,0,-8332989447,0,0,0⟩
private def w567 : Row := ⟨0,24509804,0,0,0,0,0⟩
private def w572 : Row := ⟨0,0,0,-2179201425,0,0,0⟩
private def w575 : Row := ⟨0,0,0,-1437086647,0,0,0⟩
private def w576 : Row := ⟨0,712919978,0,0,0,0,0⟩
private def w577 : Row := ⟨-1528341036,-189942966,0,0,0,0,0⟩
private def w578 : Row := ⟨-996704512,251492797,0,-1674181464,0,0,0⟩
private def w579 : Row := ⟨1323880627,1347747931,0,0,0,0,0⟩
private def w580 : Row := ⟨68122889,-286203273,0,1270096926,3593375170,0,0⟩
private def w581 : Row := ⟨0,0,0,0,613118883,0,0⟩
private def w582 : Row := ⟨0,0,0,-1784418022,0,0,0⟩
private def w584 : Row := ⟨0,0,0,-2561837312,0,0,0⟩
private def w621 : Row := ⟨-646132452,2942990126,0,-1694609550,0,0,0⟩
private def w622 : Row := ⟨-5096563502,-251101537,0,1074676293,1507852121,0,0⟩
private def w623 : Row := ⟨0,0,0,2231357386,4229129378,0,0⟩
private def w625 : Row := ⟨0,292315056,0,3710817557,0,0,0⟩
private def w626 : Row := ⟨0,0,0,-1962326475,0,0,0⟩
private def w627 : Row := ⟨0,0,0,-513638325,0,0,0⟩
private def w628 : Row := ⟨1560168408,2322150501,0,-5120632904,668013150,0,0⟩
private def w630 : Row := ⟨-932318659,3582723764,0,-3628444061,784213854,0,0⟩
private def w631 : Row := ⟨-1400986713,16039338,0,-1624807261,5355836925,0,0⟩
private def w632 : Row := ⟨0,0,0,-7091436358,0,0,0⟩
private def w633 : Row := ⟨-201242760,0,0,-3375697202,0,0,0⟩
private def w634 : Row := ⟨0,-1671402799,0,-1503857884,0,0,0⟩
private def w635 : Row := ⟨0,0,0,-5366310071,4320134346,0,0⟩
private def w636 : Row := ⟨0,0,0,-6365433510,85842428,0,0⟩
private def w638 : Row := ⟨0,0,0,-13869948998,0,0,0⟩
private def w640 : Row := ⟨0,1804868114,0,0,0,0,0⟩
private def w641 : Row := ⟨0,0,0,-3000068036,0,0,0⟩
private def w642 : Row := ⟨-2452247685,590208231,0,1953228336,0,0,0⟩
private def w643 : Row := ⟨-3147972873,62287743,0,0,0,0,0⟩
private def w645 : Row := ⟨-62060187,0,0,-48999862,0,0,0⟩
private def w646 : Row := ⟨0,822580653,0,0,0,0,0⟩
private def w837 : Row := ⟨0,0,0,1057876534,4097808904,0,0⟩
private def w838 : Row := ⟨-12301030077,0,0,3454124295,0,0,0⟩
private def w839 : Row := ⟨-80482318,501527422,0,-436422567,0,0,0⟩
private def w841 : Row := ⟨0,0,0,16032294573,0,0,0⟩
private def w842 : Row := ⟨-2812853941,3525590871,0,-1118434240,0,0,0⟩
private def w846 : Row := ⟨-686620030,0,0,1957886081,1042025628,0,0⟩
private def w847 : Row := ⟨-6058332866,-237981322,0,1461453263,0,0,0⟩
private def w848 : Row := ⟨0,2334785241,0,-966581665,0,0,0⟩
private def w849 : Row := ⟨-5266226118,4393262307,0,0,0,0,0⟩
private def w850 : Row := ⟨-415501352,0,0,-3831089521,0,0,0⟩
private def w851 : Row := ⟨-1114903580,8316154153,0,-1008337017,0,0,0⟩
private def w852 : Row := ⟨-331114859,12115076836,0,-3724955265,580411123,0,0⟩
private def w854 : Row := ⟨0,613552748,0,-1041008713,0,0,0⟩
private def w1297 : Row := ⟨0,0,0,48393634,29296142,0,0⟩
private def w1300 : Row := ⟨0,0,0,449491572,0,0,0⟩
private def w1305 : Row := ⟨0,0,0,-530485581,0,0,0⟩
private def w1306 : Row := ⟨0,0,0,-3767898360,0,0,0⟩
private def w1308 : Row := ⟨0,0,0,-463038450,0,0,0⟩
private def w1309 : Row := ⟨0,0,0,-3388699520,0,0,0⟩
private def w1323 : Row := ⟨0,0,0,-2851002807,0,0,0⟩
private def w1324 : Row := ⟨0,0,0,644131730,0,0,0⟩
private def w1326 : Row := ⟨0,0,0,0,1773116321,0,0⟩
private def w1327 : Row := ⟨0,0,0,1133846484,0,0,0⟩
private def w1329 : Row := ⟨0,0,0,-2928261665,0,0,0⟩
private def w1330 : Row := ⟨0,0,0,-1216524160,0,0,0⟩
private def w1338 : Row := ⟨0,0,0,-6078822800,0,0,0⟩
private def w1342 : Row := ⟨0,0,0,415797468,0,0,0⟩
private def w1348 : Row := ⟨0,0,0,-69866936,0,0,0⟩
private def w1377 : Row := ⟨-167361309,3695731018,0,-805744098,0,0,0⟩
private def w1378 : Row := ⟨0,0,0,-450831389,0,0,0⟩
private def w1380 : Row := ⟨0,0,0,-210349118,0,0,0⟩
private def w1381 : Row := ⟨0,0,0,-8891712,0,0,0⟩
private def w1383 : Row := ⟨0,0,0,-1458783376,0,0,0⟩
private def w1384 : Row := ⟨0,0,0,-914045269,0,0,0⟩
private def w1395 : Row := ⟨0,0,0,-724304585,0,0,0⟩
private def w1396 : Row := ⟨1606169,2858000228,0,-343148226,26243649,0,0⟩
private def w1398 : Row := ⟨0,0,0,-788717132,0,0,0⟩
private def w1399 : Row := ⟨0,0,0,-449627319,0,0,0⟩
private def w1401 : Row := ⟨0,0,0,-943644022,0,0,0⟩
private def w1402 : Row := ⟨0,0,0,-526205374,0,0,0⟩
private def w1431 : Row := ⟨0,0,0,4159777921,0,0,0⟩
private def w1439 : Row := ⟨0,0,0,-9322958940,0,0,0⟩
private def w1440 : Row := ⟨0,0,0,7194030939,0,0,0⟩
private def w1441 : Row := ⟨0,0,0,112333286,0,0,0⟩
private def w1442 : Row := ⟨0,0,0,-4337265476,0,0,0⟩
private def w1446 : Row := ⟨0,0,0,-3563883187,0,0,0⟩
private def w1448 : Row := ⟨0,0,0,-7813754384,0,0,0⟩
private def w1485 : Row := ⟨-2419453786,1304751495,0,0,0,0,0⟩
private def w1486 : Row := ⟨0,0,0,71725765,0,0,0⟩
private def w1487 : Row := ⟨0,0,0,-286905008,0,0,0⟩
private def w1488 : Row := ⟨0,0,0,-101310941,0,0,0⟩
private def w1490 : Row := ⟨0,0,0,-4692587437,0,0,0⟩
private def w1494 : Row := ⟨0,0,0,-89939612,0,0,0⟩
private def w1496 : Row := ⟨-1416671435,0,0,-4125683476,0,0,0⟩
private def w1498 : Row := ⟨0,0,0,0,567057220,0,0⟩
private def w1499 : Row := ⟨0,0,0,5361890040,0,0,0⟩
private def w1502 : Row := ⟨0,0,0,-22171188977,0,0,0⟩
private def w1504 : Row := ⟨-895039225,0,0,0,0,0,0⟩
private def w1506 : Row := ⟨0,0,0,2089362011,0,0,0⟩
private def w1507 : Row := ⟨0,0,0,0,37907417,0,0⟩
private def w1511 : Row := ⟨0,0,0,-4270123605,0,0,0⟩
private def w1701 : Row := ⟨-742211046,1034153408,0,-91186500,0,0,0⟩
private def w1703 : Row := ⟨0,0,0,-555878224,142589492,0,0⟩
private def w1705 : Row := ⟨0,0,0,-142961215,39883139,0,0⟩
private def w1706 : Row := ⟨0,0,0,-662683640,0,0,0⟩
private def w1709 : Row := ⟨0,0,0,-634625177,0,0,0⟩
private def w1710 : Row := ⟨-2146724568,2947193476,0,0,0,0,0⟩
private def w1711 : Row := ⟨-1937383208,2463261356,0,-798024659,0,0,0⟩
private def w1712 : Row := ⟨-1584200294,1894513202,0,-138104725,0,0,0⟩
private def w1713 : Row := ⟨-1542275698,873318402,0,-483587540,0,0,0⟩
private def w1714 : Row := ⟨-2762237990,2615479253,0,-530801109,0,0,0⟩
private def w1716 : Row := ⟨0,0,0,-637317737,90790620,0,0⟩

private def part0 (code : Nat) : Row :=
  if code < 15 then (if code < 9 then (if code < 4 then (if code < 1 then (if code == 0 then w0 else default) else (if code < 2 then (if code == 1 then w1 else default) else (if code == 2 then w2 else default))) else (if code < 5 then (if code == 4 then w4 else default) else (if code < 8 then (if code == 5 then w5 else default) else (if code == 8 then w8 else default)))) else (if code < 12 then (if code < 10 then (if code == 9 then w9 else default) else (if code < 11 then (if code == 10 then w10 else default) else (if code == 11 then w11 else default))) else (if code < 13 then (if code == 12 then w12 else default) else (if code < 14 then (if code == 13 then w13 else default) else (if code == 14 then w14 else default))))) else (if code < 31 then (if code < 28 then (if code < 17 then (if code == 15 then w15 else default) else (if code < 27 then (if code == 17 then w17 else default) else (if code == 27 then w27 else default))) else (if code < 29 then (if code == 28 then w28 else default) else (if code < 30 then (if code == 29 then w29 else default) else (if code == 30 then w30 else default)))) else (if code < 34 then (if code < 32 then (if code == 31 then w31 else default) else (if code < 33 then (if code == 32 then w32 else default) else (if code == 33 then w33 else default))) else (if code < 35 then (if code == 34 then w34 else default) else (if code < 36 then (if code == 35 then w35 else default) else (if code == 36 then w36 else default)))))

private def part37 (code : Nat) : Row :=
  if code < 52 then (if code < 44 then (if code < 40 then (if code < 38 then (if code == 37 then w37 else default) else (if code < 39 then (if code == 38 then w38 else default) else (if code == 39 then w39 else default))) else (if code < 41 then (if code == 40 then w40 else default) else (if code < 42 then (if code == 41 then w41 else default) else (if code == 42 then w42 else default)))) else (if code < 47 then (if code < 45 then (if code == 44 then w44 else default) else (if code < 46 then (if code == 45 then w45 else default) else (if code == 46 then w46 else default))) else (if code < 48 then (if code == 47 then w47 else default) else (if code < 49 then (if code == 48 then w48 else default) else (if code == 49 then w49 else default))))) else (if code < 89 then (if code < 83 then (if code < 81 then (if code == 52 then w52 else default) else (if code < 82 then (if code == 81 then w81 else default) else (if code == 82 then w82 else default))) else (if code < 87 then (if code == 83 then w83 else default) else (if code < 88 then (if code == 87 then w87 else default) else (if code == 88 then w88 else default)))) else (if code < 101 then (if code < 99 then (if code == 89 then w89 else default) else (if code < 100 then (if code == 99 then w99 else default) else (if code == 100 then w100 else default))) else (if code < 105 then (if code == 101 then w101 else default) else (if code < 106 then (if code == 105 then w105 else default) else (if code == 106 then w106 else default)))))

private def part107 (code : Nat) : Row :=
  if code < 149 then (if code < 143 then (if code < 137 then (if code < 135 then (if code == 107 then w107 else default) else (if code < 136 then (if code == 135 then w135 else default) else (if code == 136 then w136 else default))) else (if code < 139 then (if code == 137 then w137 else default) else (if code < 140 then (if code == 139 then w139 else default) else (if code == 140 then w140 else default)))) else (if code < 146 then (if code < 144 then (if code == 143 then w143 else default) else (if code < 145 then (if code == 144 then w144 else default) else (if code == 145 then w145 else default))) else (if code < 147 then (if code == 146 then w146 else default) else (if code < 148 then (if code == 147 then w147 else default) else (if code == 148 then w148 else default))))) else (if code < 195 then (if code < 189 then (if code < 150 then (if code == 149 then w149 else default) else (if code < 152 then (if code == 150 then w150 else default) else (if code == 152 then w152 else default))) else (if code < 190 then (if code == 189 then w189 else default) else (if code < 191 then (if code == 190 then w190 else default) else (if code == 191 then w191 else default)))) else (if code < 198 then (if code < 196 then (if code == 195 then w195 else default) else (if code < 197 then (if code == 196 then w196 else default) else (if code == 197 then w197 else default))) else (if code < 199 then (if code == 198 then w198 else default) else (if code < 200 then (if code == 199 then w199 else default) else (if code == 200 then w200 else default)))))

private def part204 (code : Nat) : Row :=
  if code < 420 then (if code < 215 then (if code < 208 then (if code < 206 then (if code == 204 then w204 else default) else (if code < 207 then (if code == 206 then w206 else default) else (if code == 207 then w207 else default))) else (if code < 209 then (if code == 208 then w208 else default) else (if code < 214 then (if code == 209 then w209 else default) else (if code == 214 then w214 else default)))) else (if code < 413 then (if code < 405 then (if code == 215 then w215 else default) else (if code < 407 then (if code == 405 then w405 else default) else (if code == 407 then w407 else default))) else (if code < 414 then (if code == 413 then w413 else default) else (if code < 416 then (if code == 414 then w414 else default) else (if code == 416 then w416 else default))))) else (if code < 442 then (if code < 437 then (if code < 422 then (if code == 420 then w420 else default) else (if code < 432 then (if code == 422 then w422 else default) else (if code == 432 then w432 else default))) else (if code < 440 then (if code == 437 then w437 else default) else (if code < 441 then (if code == 440 then w440 else default) else (if code == 441 then w441 else default)))) else (if code < 449 then (if code < 443 then (if code == 442 then w442 else default) else (if code < 447 then (if code == 443 then w443 else default) else (if code == 447 then w447 else default))) else (if code < 459 then (if code == 449 then w449 else default) else (if code < 461 then (if code == 459 then w459 else default) else (if code == 461 then w461 else default)))))

private def part464 (code : Nat) : Row :=
  if code < 483 then (if code < 472 then (if code < 467 then (if code < 465 then (if code == 464 then w464 else default) else (if code < 466 then (if code == 465 then w465 else default) else (if code == 466 then w466 else default))) else (if code < 469 then (if code == 467 then w467 else default) else (if code < 470 then (if code == 469 then w469 else default) else (if code == 470 then w470 else default)))) else (if code < 476 then (if code < 473 then (if code == 472 then w472 else default) else (if code < 474 then (if code == 473 then w473 else default) else (if code == 474 then w474 else default))) else (if code < 478 then (if code == 476 then w476 else default) else (if code < 479 then (if code == 478 then w478 else default) else (if code == 479 then w479 else default))))) else (if code < 518 then (if code < 515 then (if code < 485 then (if code == 483 then w483 else default) else (if code < 513 then (if code == 485 then w485 else default) else (if code == 513 then w513 else default))) else (if code < 516 then (if code == 515 then w515 else default) else (if code < 517 then (if code == 516 then w516 else default) else (if code == 517 then w517 else default)))) else (if code < 521 then (if code < 519 then (if code == 518 then w518 else default) else (if code < 520 then (if code == 519 then w519 else default) else (if code == 520 then w520 else default))) else (if code < 531 then (if code == 521 then w521 else default) else (if code < 533 then (if code == 531 then w531 else default) else (if code == 533 then w533 else default)))))

private def part534 (code : Nat) : Row :=
  if code < 582 then (if code < 576 then (if code < 567 then (if code < 538 then (if code == 534 then w534 else default) else (if code < 539 then (if code == 538 then w538 else default) else (if code == 539 then w539 else default))) else (if code < 572 then (if code == 567 then w567 else default) else (if code < 575 then (if code == 572 then w572 else default) else (if code == 575 then w575 else default)))) else (if code < 579 then (if code < 577 then (if code == 576 then w576 else default) else (if code < 578 then (if code == 577 then w577 else default) else (if code == 578 then w578 else default))) else (if code < 580 then (if code == 579 then w579 else default) else (if code < 581 then (if code == 580 then w580 else default) else (if code == 581 then w581 else default))))) else (if code < 626 then (if code < 622 then (if code < 584 then (if code == 582 then w582 else default) else (if code < 621 then (if code == 584 then w584 else default) else (if code == 621 then w621 else default))) else (if code < 623 then (if code == 622 then w622 else default) else (if code < 625 then (if code == 623 then w623 else default) else (if code == 625 then w625 else default)))) else (if code < 630 then (if code < 627 then (if code == 626 then w626 else default) else (if code < 628 then (if code == 627 then w627 else default) else (if code == 628 then w628 else default))) else (if code < 631 then (if code == 630 then w630 else default) else (if code < 632 then (if code == 631 then w631 else default) else (if code == 632 then w632 else default)))))

private def part633 (code : Nat) : Row :=
  if code < 838 then (if code < 641 then (if code < 636 then (if code < 634 then (if code == 633 then w633 else default) else (if code < 635 then (if code == 634 then w634 else default) else (if code == 635 then w635 else default))) else (if code < 638 then (if code == 636 then w636 else default) else (if code < 640 then (if code == 638 then w638 else default) else (if code == 640 then w640 else default)))) else (if code < 645 then (if code < 642 then (if code == 641 then w641 else default) else (if code < 643 then (if code == 642 then w642 else default) else (if code == 643 then w643 else default))) else (if code < 646 then (if code == 645 then w645 else default) else (if code < 837 then (if code == 646 then w646 else default) else (if code == 837 then w837 else default))))) else (if code < 848 then (if code < 842 then (if code < 839 then (if code == 838 then w838 else default) else (if code < 841 then (if code == 839 then w839 else default) else (if code == 841 then w841 else default))) else (if code < 846 then (if code == 842 then w842 else default) else (if code < 847 then (if code == 846 then w846 else default) else (if code == 847 then w847 else default)))) else (if code < 851 then (if code < 849 then (if code == 848 then w848 else default) else (if code < 850 then (if code == 849 then w849 else default) else (if code == 850 then w850 else default))) else (if code < 852 then (if code == 851 then w851 else default) else (if code < 854 then (if code == 852 then w852 else default) else (if code == 854 then w854 else default)))))

private def part1297 (code : Nat) : Row :=
  if code < 1338 then (if code < 1323 then (if code < 1306 then (if code < 1300 then (if code == 1297 then w1297 else default) else (if code < 1305 then (if code == 1300 then w1300 else default) else (if code == 1305 then w1305 else default))) else (if code < 1308 then (if code == 1306 then w1306 else default) else (if code < 1309 then (if code == 1308 then w1308 else default) else (if code == 1309 then w1309 else default)))) else (if code < 1327 then (if code < 1324 then (if code == 1323 then w1323 else default) else (if code < 1326 then (if code == 1324 then w1324 else default) else (if code == 1326 then w1326 else default))) else (if code < 1329 then (if code == 1327 then w1327 else default) else (if code < 1330 then (if code == 1329 then w1329 else default) else (if code == 1330 then w1330 else default))))) else (if code < 1381 then (if code < 1377 then (if code < 1342 then (if code == 1338 then w1338 else default) else (if code < 1348 then (if code == 1342 then w1342 else default) else (if code == 1348 then w1348 else default))) else (if code < 1378 then (if code == 1377 then w1377 else default) else (if code < 1380 then (if code == 1378 then w1378 else default) else (if code == 1380 then w1380 else default)))) else (if code < 1395 then (if code < 1383 then (if code == 1381 then w1381 else default) else (if code < 1384 then (if code == 1383 then w1383 else default) else (if code == 1384 then w1384 else default))) else (if code < 1396 then (if code == 1395 then w1395 else default) else (if code < 1398 then (if code == 1396 then w1396 else default) else (if code == 1398 then w1398 else default)))))

private def part1399 (code : Nat) : Row :=
  if code < 1487 then (if code < 1441 then (if code < 1431 then (if code < 1401 then (if code == 1399 then w1399 else default) else (if code < 1402 then (if code == 1401 then w1401 else default) else (if code == 1402 then w1402 else default))) else (if code < 1439 then (if code == 1431 then w1431 else default) else (if code < 1440 then (if code == 1439 then w1439 else default) else (if code == 1440 then w1440 else default)))) else (if code < 1448 then (if code < 1442 then (if code == 1441 then w1441 else default) else (if code < 1446 then (if code == 1442 then w1442 else default) else (if code == 1446 then w1446 else default))) else (if code < 1485 then (if code == 1448 then w1448 else default) else (if code < 1486 then (if code == 1485 then w1485 else default) else (if code == 1486 then w1486 else default))))) else (if code < 1499 then (if code < 1494 then (if code < 1488 then (if code == 1487 then w1487 else default) else (if code < 1490 then (if code == 1488 then w1488 else default) else (if code == 1490 then w1490 else default))) else (if code < 1496 then (if code == 1494 then w1494 else default) else (if code < 1498 then (if code == 1496 then w1496 else default) else (if code == 1498 then w1498 else default)))) else (if code < 1506 then (if code < 1502 then (if code == 1499 then w1499 else default) else (if code < 1504 then (if code == 1502 then w1502 else default) else (if code == 1504 then w1504 else default))) else (if code < 1507 then (if code == 1506 then w1506 else default) else (if code < 1511 then (if code == 1507 then w1507 else default) else (if code == 1511 then w1511 else default)))))

private def part1701 (code : Nat) : Row :=
  if code < 1710 then (if code < 1705 then (if code < 1703 then (if code == 1701 then w1701 else default) else (if code == 1703 then w1703 else default)) else (if code < 1706 then (if code == 1705 then w1705 else default) else (if code < 1709 then (if code == 1706 then w1706 else default) else (if code == 1709 then w1709 else default)))) else (if code < 1713 then (if code < 1711 then (if code == 1710 then w1710 else default) else (if code < 1712 then (if code == 1711 then w1711 else default) else (if code == 1712 then w1712 else default))) else (if code < 1714 then (if code == 1713 then w1713 else default) else (if code < 1716 then (if code == 1714 then w1714 else default) else (if code == 1716 then w1716 else default))))

def weights (code : Nat) : Row :=
  if code < 534 then (if code < 107 then (if code < 37 then (part0 code) else (part37 code)) else (if code < 204 then (part107 code) else (if code < 464 then (part204 code) else (part464 code)))) else (if code < 1297 then (if code < 633 then (part534 code) else (part633 code)) else (if code < 1399 then (part1297 code) else (if code < 1701 then (part1399 code) else (part1701 code))))

open PairMoment

private def v0 : Array Int := #[0,-86,-6,-11,67,61,29,0,-41,-14,128,0,-10,-94,1,0,0,1,0,0,0,0,0,0,0,0,0,97,0,51,0,0,0,-117,0,-13]
private def v1 : Array Int := #[2,0,0,0,0,0,-32,0,26,0,-8,0,4,-3,1,0,0,3,0,0,0,0,0,0,0,0,0,-22,24,0,11,-18,1,0,0,0]
private def v2 : Array Int := #[19,21,0,1,0,0,-24,0,0,-5,-2,-24,2,0,21,-13,0,32,0,0,0,0,0,0,0,0,0,1,26,0,29,-29,-8,-2,0,1]
private def v3 : Array Int := #[2,-5,0,0,2,0,0,0,0,-4,0,0,0,0,0,8,0,-4,0,0,0,0,0,0,0,0,0,0,1,2,-1,1,-3,0,0,0]

def factors : Nat → Factors
  | 1 => [(3017, fun x => v0[x]?.getD 0)]
  | 16 => [(64540, fun x => v1[x]?.getD 0)]
  | 22 => [(882142, fun x => v2[x]?.getD 0)]
  | 46 => [(574053, fun x => v3[x]?.getD 0)]
  | _ => []

def gram : Gram := fun p => dot (factors p)

def score := netScore shape weights gram

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def g1_1 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 3 then (if code < 2 then (if code == 1 then (22313732 : Int) else default) else (if code == 2 then (1556772 : Int) else default)) else (if code < 4 then (if code == 3 then (2854082 : Int) else default) else (if code == 4 then (-17383954 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (-15827182 : Int) else default) else (if code == 6 then (-7524398 : Int) else default)) else (if code < 9 then (if code == 8 then (10637942 : Int) else default) else (if code == 9 then (3632468 : Int) else default)))) else (if code < 17 then (if code < 13 then (if code < 12 then (if code == 10 then (-33211136 : Int) else default) else (if code == 12 then (2594620 : Int) else default)) else (if code < 14 then (if code == 13 then (24389428 : Int) else default) else (if code == 14 then (-259462 : Int) else default))) else (if code < 29 then (if code < 27 then (if code == 17 then (-259462 : Int) else default) else (if code == 27 then (-25167814 : Int) else default)) else (if code < 33 then (if code == 29 then (-13232562 : Int) else default) else (if code < 35 then (if code == 33 then (30357054 : Int) else default) else (if code == 35 then (3373006 : Int) else default)))))

private def g1_2 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 3 then (if code < 2 then (if code == 1 then (1556772 : Int) else default) else (if code == 2 then (108612 : Int) else default)) else (if code < 4 then (if code == 3 then (199122 : Int) else default) else (if code == 4 then (-1212834 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (-1104222 : Int) else default) else (if code == 6 then (-524958 : Int) else default)) else (if code < 9 then (if code == 8 then (742182 : Int) else default) else (if code == 9 then (253428 : Int) else default)))) else (if code < 17 then (if code < 13 then (if code < 12 then (if code == 10 then (-2317056 : Int) else default) else (if code == 12 then (181020 : Int) else default)) else (if code < 14 then (if code == 13 then (1701588 : Int) else default) else (if code == 14 then (-18102 : Int) else default))) else (if code < 29 then (if code < 27 then (if code == 17 then (-18102 : Int) else default) else (if code == 27 then (-1755894 : Int) else default)) else (if code < 33 then (if code == 29 then (-923202 : Int) else default) else (if code < 35 then (if code == 33 then (2117934 : Int) else default) else (if code == 35 then (235326 : Int) else default)))))

private def g1_3 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 3 then (if code < 2 then (if code == 1 then (2854082 : Int) else default) else (if code == 2 then (199122 : Int) else default)) else (if code < 4 then (if code == 3 then (365057 : Int) else default) else (if code == 4 then (-2223529 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (-2024407 : Int) else default) else (if code == 6 then (-962423 : Int) else default)) else (if code < 9 then (if code == 8 then (1360667 : Int) else default) else (if code == 9 then (464618 : Int) else default)))) else (if code < 17 then (if code < 13 then (if code < 12 then (if code == 10 then (-4247936 : Int) else default) else (if code == 12 then (331870 : Int) else default)) else (if code < 14 then (if code == 13 then (3119578 : Int) else default) else (if code == 14 then (-33187 : Int) else default))) else (if code < 29 then (if code < 27 then (if code == 17 then (-33187 : Int) else default) else (if code == 27 then (-3219139 : Int) else default)) else (if code < 33 then (if code == 29 then (-1692537 : Int) else default) else (if code < 35 then (if code == 33 then (3882879 : Int) else default) else (if code == 35 then (431431 : Int) else default)))))

private def g1_4 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 3 then (if code < 2 then (if code == 1 then (-17383954 : Int) else default) else (if code == 2 then (-1212834 : Int) else default)) else (if code < 4 then (if code == 3 then (-2223529 : Int) else default) else (if code == 4 then (13543313 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (12330479 : Int) else default) else (if code == 6 then (5862031 : Int) else default)) else (if code < 9 then (if code == 8 then (-8287699 : Int) else default) else (if code == 9 then (-2829946 : Int) else default)))) else (if code < 17 then (if code < 13 then (if code < 12 then (if code == 10 then (25873792 : Int) else default) else (if code == 12 then (-2021390 : Int) else default)) else (if code < 14 then (if code == 13 then (-19001066 : Int) else default) else (if code == 14 then (202139 : Int) else default))) else (if code < 29 then (if code < 27 then (if code == 17 then (202139 : Int) else default) else (if code == 27 then (19607483 : Int) else default)) else (if code < 33 then (if code == 29 then (10309089 : Int) else default) else (if code < 35 then (if code == 33 then (-23650263 : Int) else default) else (if code == 35 then (-2627807 : Int) else default)))))

private def g1_5 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 3 then (if code < 2 then (if code == 1 then (-15827182 : Int) else default) else (if code == 2 then (-1104222 : Int) else default)) else (if code < 4 then (if code == 3 then (-2024407 : Int) else default) else (if code == 4 then (12330479 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (11226257 : Int) else default) else (if code == 6 then (5337073 : Int) else default)) else (if code < 9 then (if code == 8 then (-7545517 : Int) else default) else (if code == 9 then (-2576518 : Int) else default)))) else (if code < 17 then (if code < 13 then (if code < 12 then (if code == 10 then (23556736 : Int) else default) else (if code == 12 then (-1840370 : Int) else default)) else (if code < 14 then (if code == 13 then (-17299478 : Int) else default) else (if code == 14 then (184037 : Int) else default))) else (if code < 29 then (if code < 27 then (if code == 17 then (184037 : Int) else default) else (if code == 27 then (17851589 : Int) else default)) else (if code < 33 then (if code == 29 then (9385887 : Int) else default) else (if code < 35 then (if code == 33 then (-21532329 : Int) else default) else (if code == 35 then (-2392481 : Int) else default)))))

private def g1_6 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 3 then (if code < 2 then (if code == 1 then (-7524398 : Int) else default) else (if code == 2 then (-524958 : Int) else default)) else (if code < 4 then (if code == 3 then (-962423 : Int) else default) else (if code == 4 then (5862031 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (5337073 : Int) else default) else (if code == 6 then (2537297 : Int) else default)) else (if code < 9 then (if code == 8 then (-3587213 : Int) else default) else (if code == 9 then (-1224902 : Int) else default)))) else (if code < 17 then (if code < 13 then (if code < 12 then (if code == 10 then (11199104 : Int) else default) else (if code == 12 then (-874930 : Int) else default)) else (if code < 14 then (if code == 13 then (-8224342 : Int) else default) else (if code == 14 then (87493 : Int) else default))) else (if code < 29 then (if code < 27 then (if code == 17 then (87493 : Int) else default) else (if code == 27 then (8486821 : Int) else default)) else (if code < 33 then (if code == 29 then (4462143 : Int) else default) else (if code < 35 then (if code == 33 then (-10236681 : Int) else default) else (if code == 35 then (-1137409 : Int) else default)))))

private def g1_8 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 3 then (if code < 2 then (if code == 1 then (10637942 : Int) else default) else (if code == 2 then (742182 : Int) else default)) else (if code < 4 then (if code == 3 then (1360667 : Int) else default) else (if code == 4 then (-8287699 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (-7545517 : Int) else default) else (if code == 6 then (-3587213 : Int) else default)) else (if code < 9 then (if code == 8 then (5071577 : Int) else default) else (if code == 9 then (1731758 : Int) else default)))) else (if code < 17 then (if code < 13 then (if code < 12 then (if code == 10 then (-15833216 : Int) else default) else (if code == 12 then (1236970 : Int) else default)) else (if code < 14 then (if code == 13 then (11627518 : Int) else default) else (if code == 14 then (-123697 : Int) else default))) else (if code < 29 then (if code < 27 then (if code == 17 then (-123697 : Int) else default) else (if code == 27 then (-11998609 : Int) else default)) else (if code < 33 then (if code == 29 then (-6308547 : Int) else default) else (if code < 35 then (if code == 33 then (14472549 : Int) else default) else (if code == 35 then (1608061 : Int) else default)))))

private def g1_9 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 3 then (if code < 2 then (if code == 1 then (3632468 : Int) else default) else (if code == 2 then (253428 : Int) else default)) else (if code < 4 then (if code == 3 then (464618 : Int) else default) else (if code == 4 then (-2829946 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (-2576518 : Int) else default) else (if code == 6 then (-1224902 : Int) else default)) else (if code < 9 then (if code == 8 then (1731758 : Int) else default) else (if code == 9 then (591332 : Int) else default)))) else (if code < 17 then (if code < 13 then (if code < 12 then (if code == 10 then (-5406464 : Int) else default) else (if code == 12 then (422380 : Int) else default)) else (if code < 14 then (if code == 13 then (3970372 : Int) else default) else (if code == 14 then (-42238 : Int) else default))) else (if code < 29 then (if code < 27 then (if code == 17 then (-42238 : Int) else default) else (if code == 27 then (-4097086 : Int) else default)) else (if code < 33 then (if code == 29 then (-2154138 : Int) else default) else (if code < 35 then (if code == 33 then (4941846 : Int) else default) else (if code == 35 then (549094 : Int) else default)))))

private def g1_10 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 3 then (if code < 2 then (if code == 1 then (-33211136 : Int) else default) else (if code == 2 then (-2317056 : Int) else default)) else (if code < 4 then (if code == 3 then (-4247936 : Int) else default) else (if code == 4 then (25873792 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (23556736 : Int) else default) else (if code == 6 then (11199104 : Int) else default)) else (if code < 9 then (if code == 8 then (-15833216 : Int) else default) else (if code == 9 then (-5406464 : Int) else default)))) else (if code < 17 then (if code < 13 then (if code < 12 then (if code == 10 then (49430528 : Int) else default) else (if code == 12 then (-3861760 : Int) else default)) else (if code < 14 then (if code == 13 then (-36300544 : Int) else default) else (if code == 14 then (386176 : Int) else default))) else (if code < 29 then (if code < 27 then (if code == 17 then (386176 : Int) else default) else (if code == 27 then (37459072 : Int) else default)) else (if code < 33 then (if code == 29 then (19694976 : Int) else default) else (if code < 35 then (if code == 33 then (-45182592 : Int) else default) else (if code == 35 then (-5020288 : Int) else default)))))

private def g1_12 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 3 then (if code < 2 then (if code == 1 then (2594620 : Int) else default) else (if code == 2 then (181020 : Int) else default)) else (if code < 4 then (if code == 3 then (331870 : Int) else default) else (if code == 4 then (-2021390 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (-1840370 : Int) else default) else (if code == 6 then (-874930 : Int) else default)) else (if code < 9 then (if code == 8 then (1236970 : Int) else default) else (if code == 9 then (422380 : Int) else default)))) else (if code < 17 then (if code < 13 then (if code < 12 then (if code == 10 then (-3861760 : Int) else default) else (if code == 12 then (301700 : Int) else default)) else (if code < 14 then (if code == 13 then (2835980 : Int) else default) else (if code == 14 then (-30170 : Int) else default))) else (if code < 29 then (if code < 27 then (if code == 17 then (-30170 : Int) else default) else (if code == 27 then (-2926490 : Int) else default)) else (if code < 33 then (if code == 29 then (-1538670 : Int) else default) else (if code < 35 then (if code == 33 then (3529890 : Int) else default) else (if code == 35 then (392210 : Int) else default)))))

private def g1_13 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 3 then (if code < 2 then (if code == 1 then (24389428 : Int) else default) else (if code == 2 then (1701588 : Int) else default)) else (if code < 4 then (if code == 3 then (3119578 : Int) else default) else (if code == 4 then (-19001066 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (-17299478 : Int) else default) else (if code == 6 then (-8224342 : Int) else default)) else (if code < 9 then (if code == 8 then (11627518 : Int) else default) else (if code == 9 then (3970372 : Int) else default)))) else (if code < 17 then (if code < 13 then (if code < 12 then (if code == 10 then (-36300544 : Int) else default) else (if code == 12 then (2835980 : Int) else default)) else (if code < 14 then (if code == 13 then (26658212 : Int) else default) else (if code == 14 then (-283598 : Int) else default))) else (if code < 29 then (if code < 27 then (if code == 17 then (-283598 : Int) else default) else (if code == 27 then (-27509006 : Int) else default)) else (if code < 33 then (if code == 29 then (-14463498 : Int) else default) else (if code < 35 then (if code == 33 then (33180966 : Int) else default) else (if code == 35 then (3686774 : Int) else default)))))

private def g1_14 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 3 then (if code < 2 then (if code == 1 then (-259462 : Int) else default) else (if code == 2 then (-18102 : Int) else default)) else (if code < 4 then (if code == 3 then (-33187 : Int) else default) else (if code == 4 then (202139 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (184037 : Int) else default) else (if code == 6 then (87493 : Int) else default)) else (if code < 9 then (if code == 8 then (-123697 : Int) else default) else (if code == 9 then (-42238 : Int) else default)))) else (if code < 17 then (if code < 13 then (if code < 12 then (if code == 10 then (386176 : Int) else default) else (if code == 12 then (-30170 : Int) else default)) else (if code < 14 then (if code == 13 then (-283598 : Int) else default) else (if code == 14 then (3017 : Int) else default))) else (if code < 29 then (if code < 27 then (if code == 17 then (3017 : Int) else default) else (if code == 27 then (292649 : Int) else default)) else (if code < 33 then (if code == 29 then (153867 : Int) else default) else (if code < 35 then (if code == 33 then (-352989 : Int) else default) else (if code == 35 then (-39221 : Int) else default)))))

private def g1_17 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 3 then (if code < 2 then (if code == 1 then (-259462 : Int) else default) else (if code == 2 then (-18102 : Int) else default)) else (if code < 4 then (if code == 3 then (-33187 : Int) else default) else (if code == 4 then (202139 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (184037 : Int) else default) else (if code == 6 then (87493 : Int) else default)) else (if code < 9 then (if code == 8 then (-123697 : Int) else default) else (if code == 9 then (-42238 : Int) else default)))) else (if code < 17 then (if code < 13 then (if code < 12 then (if code == 10 then (386176 : Int) else default) else (if code == 12 then (-30170 : Int) else default)) else (if code < 14 then (if code == 13 then (-283598 : Int) else default) else (if code == 14 then (3017 : Int) else default))) else (if code < 29 then (if code < 27 then (if code == 17 then (3017 : Int) else default) else (if code == 27 then (292649 : Int) else default)) else (if code < 33 then (if code == 29 then (153867 : Int) else default) else (if code < 35 then (if code == 33 then (-352989 : Int) else default) else (if code == 35 then (-39221 : Int) else default)))))

private def g1_27 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 3 then (if code < 2 then (if code == 1 then (-25167814 : Int) else default) else (if code == 2 then (-1755894 : Int) else default)) else (if code < 4 then (if code == 3 then (-3219139 : Int) else default) else (if code == 4 then (19607483 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (17851589 : Int) else default) else (if code == 6 then (8486821 : Int) else default)) else (if code < 9 then (if code == 8 then (-11998609 : Int) else default) else (if code == 9 then (-4097086 : Int) else default)))) else (if code < 17 then (if code < 13 then (if code < 12 then (if code == 10 then (37459072 : Int) else default) else (if code == 12 then (-2926490 : Int) else default)) else (if code < 14 then (if code == 13 then (-27509006 : Int) else default) else (if code == 14 then (292649 : Int) else default))) else (if code < 29 then (if code < 27 then (if code == 17 then (292649 : Int) else default) else (if code == 27 then (28386953 : Int) else default)) else (if code < 33 then (if code == 29 then (14925099 : Int) else default) else (if code < 35 then (if code == 33 then (-34239933 : Int) else default) else (if code == 35 then (-3804437 : Int) else default)))))

private def g1_29 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 3 then (if code < 2 then (if code == 1 then (-13232562 : Int) else default) else (if code == 2 then (-923202 : Int) else default)) else (if code < 4 then (if code == 3 then (-1692537 : Int) else default) else (if code == 4 then (10309089 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (9385887 : Int) else default) else (if code == 6 then (4462143 : Int) else default)) else (if code < 9 then (if code == 8 then (-6308547 : Int) else default) else (if code == 9 then (-2154138 : Int) else default)))) else (if code < 17 then (if code < 13 then (if code < 12 then (if code == 10 then (19694976 : Int) else default) else (if code == 12 then (-1538670 : Int) else default)) else (if code < 14 then (if code == 13 then (-14463498 : Int) else default) else (if code == 14 then (153867 : Int) else default))) else (if code < 29 then (if code < 27 then (if code == 17 then (153867 : Int) else default) else (if code == 27 then (14925099 : Int) else default)) else (if code < 33 then (if code == 29 then (7847217 : Int) else default) else (if code < 35 then (if code == 33 then (-18002439 : Int) else default) else (if code == 35 then (-2000271 : Int) else default)))))

private def g1_33 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 3 then (if code < 2 then (if code == 1 then (30357054 : Int) else default) else (if code == 2 then (2117934 : Int) else default)) else (if code < 4 then (if code == 3 then (3882879 : Int) else default) else (if code == 4 then (-23650263 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (-21532329 : Int) else default) else (if code == 6 then (-10236681 : Int) else default)) else (if code < 9 then (if code == 8 then (14472549 : Int) else default) else (if code == 9 then (4941846 : Int) else default)))) else (if code < 17 then (if code < 13 then (if code < 12 then (if code == 10 then (-45182592 : Int) else default) else (if code == 12 then (3529890 : Int) else default)) else (if code < 14 then (if code == 13 then (33180966 : Int) else default) else (if code == 14 then (-352989 : Int) else default))) else (if code < 29 then (if code < 27 then (if code == 17 then (-352989 : Int) else default) else (if code == 27 then (-34239933 : Int) else default)) else (if code < 33 then (if code == 29 then (-18002439 : Int) else default) else (if code < 35 then (if code == 33 then (41299713 : Int) else default) else (if code == 35 then (4588857 : Int) else default)))))

private def g1_35 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 3 then (if code < 2 then (if code == 1 then (3373006 : Int) else default) else (if code == 2 then (235326 : Int) else default)) else (if code < 4 then (if code == 3 then (431431 : Int) else default) else (if code == 4 then (-2627807 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (-2392481 : Int) else default) else (if code == 6 then (-1137409 : Int) else default)) else (if code < 9 then (if code == 8 then (1608061 : Int) else default) else (if code == 9 then (549094 : Int) else default)))) else (if code < 17 then (if code < 13 then (if code < 12 then (if code == 10 then (-5020288 : Int) else default) else (if code == 12 then (392210 : Int) else default)) else (if code < 14 then (if code == 13 then (3686774 : Int) else default) else (if code == 14 then (-39221 : Int) else default))) else (if code < 29 then (if code < 27 then (if code == 17 then (-39221 : Int) else default) else (if code == 27 then (-3804437 : Int) else default)) else (if code < 33 then (if code == 29 then (-2000271 : Int) else default) else (if code < 35 then (if code == 33 then (4588857 : Int) else default) else (if code == 35 then (509873 : Int) else default)))))

private def pair1 (x y : Nat) : Int := match x with
  | 1 => g1_1 y
  | 2 => g1_2 y
  | 3 => g1_3 y
  | 4 => g1_4 y
  | 5 => g1_5 y
  | 6 => g1_6 y
  | 8 => g1_8 y
  | 9 => g1_9 y
  | 10 => g1_10 y
  | 12 => g1_12 y
  | 13 => g1_13 y
  | 14 => g1_14 y
  | 17 => g1_17 y
  | 27 => g1_27 y
  | 29 => g1_29 y
  | 33 => g1_33 y
  | 35 => g1_35 y
  | _ => 0

private def g16_0 (code : Nat) : Int :=
  if code < 14 then (if code < 10 then (if code < 6 then (if code == 0 then (258160 : Int) else default) else (if code < 8 then (if code == 6 then (-4130560 : Int) else default) else (if code == 8 then (3356080 : Int) else default))) else (if code < 12 then (if code == 10 then (-1032640 : Int) else default) else (if code < 13 then (if code == 12 then (516320 : Int) else default) else (if code == 13 then (-387240 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code == 14 then (129080 : Int) else default) else (if code < 27 then (if code == 17 then (387240 : Int) else default) else (if code == 27 then (-2839760 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (3097920 : Int) else default) else (if code == 30 then (1419880 : Int) else default)) else (if code < 32 then (if code == 31 then (-2323440 : Int) else default) else (if code == 32 then (129080 : Int) else default))))

private def g16_6 (code : Nat) : Int :=
  if code < 14 then (if code < 10 then (if code < 6 then (if code == 0 then (-4130560 : Int) else default) else (if code < 8 then (if code == 6 then (66088960 : Int) else default) else (if code == 8 then (-53697280 : Int) else default))) else (if code < 12 then (if code == 10 then (16522240 : Int) else default) else (if code < 13 then (if code == 12 then (-8261120 : Int) else default) else (if code == 13 then (6195840 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code == 14 then (-2065280 : Int) else default) else (if code < 27 then (if code == 17 then (-6195840 : Int) else default) else (if code == 27 then (45436160 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (-49566720 : Int) else default) else (if code == 30 then (-22718080 : Int) else default)) else (if code < 32 then (if code == 31 then (37175040 : Int) else default) else (if code == 32 then (-2065280 : Int) else default))))

private def g16_8 (code : Nat) : Int :=
  if code < 14 then (if code < 10 then (if code < 6 then (if code == 0 then (3356080 : Int) else default) else (if code < 8 then (if code == 6 then (-53697280 : Int) else default) else (if code == 8 then (43629040 : Int) else default))) else (if code < 12 then (if code == 10 then (-13424320 : Int) else default) else (if code < 13 then (if code == 12 then (6712160 : Int) else default) else (if code == 13 then (-5034120 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code == 14 then (1678040 : Int) else default) else (if code < 27 then (if code == 17 then (5034120 : Int) else default) else (if code == 27 then (-36916880 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (40272960 : Int) else default) else (if code == 30 then (18458440 : Int) else default)) else (if code < 32 then (if code == 31 then (-30204720 : Int) else default) else (if code == 32 then (1678040 : Int) else default))))

private def g16_10 (code : Nat) : Int :=
  if code < 14 then (if code < 10 then (if code < 6 then (if code == 0 then (-1032640 : Int) else default) else (if code < 8 then (if code == 6 then (16522240 : Int) else default) else (if code == 8 then (-13424320 : Int) else default))) else (if code < 12 then (if code == 10 then (4130560 : Int) else default) else (if code < 13 then (if code == 12 then (-2065280 : Int) else default) else (if code == 13 then (1548960 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code == 14 then (-516320 : Int) else default) else (if code < 27 then (if code == 17 then (-1548960 : Int) else default) else (if code == 27 then (11359040 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (-12391680 : Int) else default) else (if code == 30 then (-5679520 : Int) else default)) else (if code < 32 then (if code == 31 then (9293760 : Int) else default) else (if code == 32 then (-516320 : Int) else default))))

private def g16_12 (code : Nat) : Int :=
  if code < 14 then (if code < 10 then (if code < 6 then (if code == 0 then (516320 : Int) else default) else (if code < 8 then (if code == 6 then (-8261120 : Int) else default) else (if code == 8 then (6712160 : Int) else default))) else (if code < 12 then (if code == 10 then (-2065280 : Int) else default) else (if code < 13 then (if code == 12 then (1032640 : Int) else default) else (if code == 13 then (-774480 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code == 14 then (258160 : Int) else default) else (if code < 27 then (if code == 17 then (774480 : Int) else default) else (if code == 27 then (-5679520 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (6195840 : Int) else default) else (if code == 30 then (2839760 : Int) else default)) else (if code < 32 then (if code == 31 then (-4646880 : Int) else default) else (if code == 32 then (258160 : Int) else default))))

private def g16_13 (code : Nat) : Int :=
  if code < 14 then (if code < 10 then (if code < 6 then (if code == 0 then (-387240 : Int) else default) else (if code < 8 then (if code == 6 then (6195840 : Int) else default) else (if code == 8 then (-5034120 : Int) else default))) else (if code < 12 then (if code == 10 then (1548960 : Int) else default) else (if code < 13 then (if code == 12 then (-774480 : Int) else default) else (if code == 13 then (580860 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code == 14 then (-193620 : Int) else default) else (if code < 27 then (if code == 17 then (-580860 : Int) else default) else (if code == 27 then (4259640 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (-4646880 : Int) else default) else (if code == 30 then (-2129820 : Int) else default)) else (if code < 32 then (if code == 31 then (3485160 : Int) else default) else (if code == 32 then (-193620 : Int) else default))))

private def g16_14 (code : Nat) : Int :=
  if code < 14 then (if code < 10 then (if code < 6 then (if code == 0 then (129080 : Int) else default) else (if code < 8 then (if code == 6 then (-2065280 : Int) else default) else (if code == 8 then (1678040 : Int) else default))) else (if code < 12 then (if code == 10 then (-516320 : Int) else default) else (if code < 13 then (if code == 12 then (258160 : Int) else default) else (if code == 13 then (-193620 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code == 14 then (64540 : Int) else default) else (if code < 27 then (if code == 17 then (193620 : Int) else default) else (if code == 27 then (-1419880 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (1548960 : Int) else default) else (if code == 30 then (709940 : Int) else default)) else (if code < 32 then (if code == 31 then (-1161720 : Int) else default) else (if code == 32 then (64540 : Int) else default))))

private def g16_17 (code : Nat) : Int :=
  if code < 14 then (if code < 10 then (if code < 6 then (if code == 0 then (387240 : Int) else default) else (if code < 8 then (if code == 6 then (-6195840 : Int) else default) else (if code == 8 then (5034120 : Int) else default))) else (if code < 12 then (if code == 10 then (-1548960 : Int) else default) else (if code < 13 then (if code == 12 then (774480 : Int) else default) else (if code == 13 then (-580860 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code == 14 then (193620 : Int) else default) else (if code < 27 then (if code == 17 then (580860 : Int) else default) else (if code == 27 then (-4259640 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (4646880 : Int) else default) else (if code == 30 then (2129820 : Int) else default)) else (if code < 32 then (if code == 31 then (-3485160 : Int) else default) else (if code == 32 then (193620 : Int) else default))))

private def g16_27 (code : Nat) : Int :=
  if code < 14 then (if code < 10 then (if code < 6 then (if code == 0 then (-2839760 : Int) else default) else (if code < 8 then (if code == 6 then (45436160 : Int) else default) else (if code == 8 then (-36916880 : Int) else default))) else (if code < 12 then (if code == 10 then (11359040 : Int) else default) else (if code < 13 then (if code == 12 then (-5679520 : Int) else default) else (if code == 13 then (4259640 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code == 14 then (-1419880 : Int) else default) else (if code < 27 then (if code == 17 then (-4259640 : Int) else default) else (if code == 27 then (31237360 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (-34077120 : Int) else default) else (if code == 30 then (-15618680 : Int) else default)) else (if code < 32 then (if code == 31 then (25557840 : Int) else default) else (if code == 32 then (-1419880 : Int) else default))))

private def g16_28 (code : Nat) : Int :=
  if code < 14 then (if code < 10 then (if code < 6 then (if code == 0 then (3097920 : Int) else default) else (if code < 8 then (if code == 6 then (-49566720 : Int) else default) else (if code == 8 then (40272960 : Int) else default))) else (if code < 12 then (if code == 10 then (-12391680 : Int) else default) else (if code < 13 then (if code == 12 then (6195840 : Int) else default) else (if code == 13 then (-4646880 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code == 14 then (1548960 : Int) else default) else (if code < 27 then (if code == 17 then (4646880 : Int) else default) else (if code == 27 then (-34077120 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (37175040 : Int) else default) else (if code == 30 then (17038560 : Int) else default)) else (if code < 32 then (if code == 31 then (-27881280 : Int) else default) else (if code == 32 then (1548960 : Int) else default))))

private def g16_30 (code : Nat) : Int :=
  if code < 14 then (if code < 10 then (if code < 6 then (if code == 0 then (1419880 : Int) else default) else (if code < 8 then (if code == 6 then (-22718080 : Int) else default) else (if code == 8 then (18458440 : Int) else default))) else (if code < 12 then (if code == 10 then (-5679520 : Int) else default) else (if code < 13 then (if code == 12 then (2839760 : Int) else default) else (if code == 13 then (-2129820 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code == 14 then (709940 : Int) else default) else (if code < 27 then (if code == 17 then (2129820 : Int) else default) else (if code == 27 then (-15618680 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (17038560 : Int) else default) else (if code == 30 then (7809340 : Int) else default)) else (if code < 32 then (if code == 31 then (-12778920 : Int) else default) else (if code == 32 then (709940 : Int) else default))))

private def g16_31 (code : Nat) : Int :=
  if code < 14 then (if code < 10 then (if code < 6 then (if code == 0 then (-2323440 : Int) else default) else (if code < 8 then (if code == 6 then (37175040 : Int) else default) else (if code == 8 then (-30204720 : Int) else default))) else (if code < 12 then (if code == 10 then (9293760 : Int) else default) else (if code < 13 then (if code == 12 then (-4646880 : Int) else default) else (if code == 13 then (3485160 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code == 14 then (-1161720 : Int) else default) else (if code < 27 then (if code == 17 then (-3485160 : Int) else default) else (if code == 27 then (25557840 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (-27881280 : Int) else default) else (if code == 30 then (-12778920 : Int) else default)) else (if code < 32 then (if code == 31 then (20910960 : Int) else default) else (if code == 32 then (-1161720 : Int) else default))))

private def g16_32 (code : Nat) : Int :=
  if code < 14 then (if code < 10 then (if code < 6 then (if code == 0 then (129080 : Int) else default) else (if code < 8 then (if code == 6 then (-2065280 : Int) else default) else (if code == 8 then (1678040 : Int) else default))) else (if code < 12 then (if code == 10 then (-516320 : Int) else default) else (if code < 13 then (if code == 12 then (258160 : Int) else default) else (if code == 13 then (-193620 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code == 14 then (64540 : Int) else default) else (if code < 27 then (if code == 17 then (193620 : Int) else default) else (if code == 27 then (-1419880 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (1548960 : Int) else default) else (if code == 30 then (709940 : Int) else default)) else (if code < 32 then (if code == 31 then (-1161720 : Int) else default) else (if code == 32 then (64540 : Int) else default))))

private def pair16 (x y : Nat) : Int := match x with
  | 0 => g16_0 y
  | 6 => g16_6 y
  | 8 => g16_8 y
  | 10 => g16_10 y
  | 12 => g16_12 y
  | 13 => g16_13 y
  | 14 => g16_14 y
  | 17 => g16_17 y
  | 27 => g16_27 y
  | 28 => g16_28 y
  | 30 => g16_30 y
  | 31 => g16_31 y
  | 32 => g16_32 y
  | _ => 0

private def g22_0 (code : Nat) : Int :=
  if code < 15 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (318453262 : Int) else default) else (if code == 1 then (351974658 : Int) else default)) else (if code < 6 then (if code == 3 then (16760698 : Int) else default) else (if code == 6 then (-402256752 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-83803490 : Int) else default) else (if code == 10 then (-33521396 : Int) else default)) else (if code < 12 then (if code == 11 then (-402256752 : Int) else default) else (if code < 14 then (if code == 12 then (33521396 : Int) else default) else (if code == 14 then (351974658 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (-217889074 : Int) else default) else (if code == 17 then (536342336 : Int) else default)) else (if code < 28 then (if code == 27 then (16760698 : Int) else default) else (if code == 28 then (435778148 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (486060242 : Int) else default) else (if code == 31 then (-486060242 : Int) else default)) else (if code < 33 then (if code == 32 then (-134085584 : Int) else default) else (if code < 35 then (if code == 33 then (-33521396 : Int) else default) else (if code == 35 then (16760698 : Int) else default)))))

private def g22_1 (code : Nat) : Int :=
  if code < 15 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (351974658 : Int) else default) else (if code == 1 then (389024622 : Int) else default)) else (if code < 6 then (if code == 3 then (18524982 : Int) else default) else (if code == 6 then (-444599568 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-92624910 : Int) else default) else (if code == 10 then (-37049964 : Int) else default)) else (if code < 12 then (if code == 11 then (-444599568 : Int) else default) else (if code < 14 then (if code == 12 then (37049964 : Int) else default) else (if code == 14 then (389024622 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (-240824766 : Int) else default) else (if code == 17 then (592799424 : Int) else default)) else (if code < 28 then (if code == 27 then (18524982 : Int) else default) else (if code == 28 then (481649532 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (537224478 : Int) else default) else (if code == 31 then (-537224478 : Int) else default)) else (if code < 33 then (if code == 32 then (-148199856 : Int) else default) else (if code < 35 then (if code == 33 then (-37049964 : Int) else default) else (if code == 35 then (18524982 : Int) else default)))))

private def g22_3 (code : Nat) : Int :=
  if code < 15 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (16760698 : Int) else default) else (if code == 1 then (18524982 : Int) else default)) else (if code < 6 then (if code == 3 then (882142 : Int) else default) else (if code == 6 then (-21171408 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-4410710 : Int) else default) else (if code == 10 then (-1764284 : Int) else default)) else (if code < 12 then (if code == 11 then (-21171408 : Int) else default) else (if code < 14 then (if code == 12 then (1764284 : Int) else default) else (if code == 14 then (18524982 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (-11467846 : Int) else default) else (if code == 17 then (28228544 : Int) else default)) else (if code < 28 then (if code == 27 then (882142 : Int) else default) else (if code == 28 then (22935692 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (25582118 : Int) else default) else (if code == 31 then (-25582118 : Int) else default)) else (if code < 33 then (if code == 32 then (-7057136 : Int) else default) else (if code < 35 then (if code == 33 then (-1764284 : Int) else default) else (if code == 35 then (882142 : Int) else default)))))

private def g22_6 (code : Nat) : Int :=
  if code < 15 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-402256752 : Int) else default) else (if code == 1 then (-444599568 : Int) else default)) else (if code < 6 then (if code == 3 then (-21171408 : Int) else default) else (if code == 6 then (508113792 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (105857040 : Int) else default) else (if code == 10 then (42342816 : Int) else default)) else (if code < 12 then (if code == 11 then (508113792 : Int) else default) else (if code < 14 then (if code == 12 then (-42342816 : Int) else default) else (if code == 14 then (-444599568 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (275228304 : Int) else default) else (if code == 17 then (-677485056 : Int) else default)) else (if code < 28 then (if code == 27 then (-21171408 : Int) else default) else (if code == 28 then (-550456608 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (-613970832 : Int) else default) else (if code == 31 then (613970832 : Int) else default)) else (if code < 33 then (if code == 32 then (169371264 : Int) else default) else (if code < 35 then (if code == 33 then (42342816 : Int) else default) else (if code == 35 then (-21171408 : Int) else default)))))

private def g22_9 (code : Nat) : Int :=
  if code < 15 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-83803490 : Int) else default) else (if code == 1 then (-92624910 : Int) else default)) else (if code < 6 then (if code == 3 then (-4410710 : Int) else default) else (if code == 6 then (105857040 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (22053550 : Int) else default) else (if code == 10 then (8821420 : Int) else default)) else (if code < 12 then (if code == 11 then (105857040 : Int) else default) else (if code < 14 then (if code == 12 then (-8821420 : Int) else default) else (if code == 14 then (-92624910 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (57339230 : Int) else default) else (if code == 17 then (-141142720 : Int) else default)) else (if code < 28 then (if code == 27 then (-4410710 : Int) else default) else (if code == 28 then (-114678460 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (-127910590 : Int) else default) else (if code == 31 then (127910590 : Int) else default)) else (if code < 33 then (if code == 32 then (35285680 : Int) else default) else (if code < 35 then (if code == 33 then (8821420 : Int) else default) else (if code == 35 then (-4410710 : Int) else default)))))

private def g22_10 (code : Nat) : Int :=
  if code < 15 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-33521396 : Int) else default) else (if code == 1 then (-37049964 : Int) else default)) else (if code < 6 then (if code == 3 then (-1764284 : Int) else default) else (if code == 6 then (42342816 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (8821420 : Int) else default) else (if code == 10 then (3528568 : Int) else default)) else (if code < 12 then (if code == 11 then (42342816 : Int) else default) else (if code < 14 then (if code == 12 then (-3528568 : Int) else default) else (if code == 14 then (-37049964 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (22935692 : Int) else default) else (if code == 17 then (-56457088 : Int) else default)) else (if code < 28 then (if code == 27 then (-1764284 : Int) else default) else (if code == 28 then (-45871384 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (-51164236 : Int) else default) else (if code == 31 then (51164236 : Int) else default)) else (if code < 33 then (if code == 32 then (14114272 : Int) else default) else (if code < 35 then (if code == 33 then (3528568 : Int) else default) else (if code == 35 then (-1764284 : Int) else default)))))

private def g22_11 (code : Nat) : Int :=
  if code < 15 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-402256752 : Int) else default) else (if code == 1 then (-444599568 : Int) else default)) else (if code < 6 then (if code == 3 then (-21171408 : Int) else default) else (if code == 6 then (508113792 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (105857040 : Int) else default) else (if code == 10 then (42342816 : Int) else default)) else (if code < 12 then (if code == 11 then (508113792 : Int) else default) else (if code < 14 then (if code == 12 then (-42342816 : Int) else default) else (if code == 14 then (-444599568 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (275228304 : Int) else default) else (if code == 17 then (-677485056 : Int) else default)) else (if code < 28 then (if code == 27 then (-21171408 : Int) else default) else (if code == 28 then (-550456608 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (-613970832 : Int) else default) else (if code == 31 then (613970832 : Int) else default)) else (if code < 33 then (if code == 32 then (169371264 : Int) else default) else (if code < 35 then (if code == 33 then (42342816 : Int) else default) else (if code == 35 then (-21171408 : Int) else default)))))

private def g22_12 (code : Nat) : Int :=
  if code < 15 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (33521396 : Int) else default) else (if code == 1 then (37049964 : Int) else default)) else (if code < 6 then (if code == 3 then (1764284 : Int) else default) else (if code == 6 then (-42342816 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-8821420 : Int) else default) else (if code == 10 then (-3528568 : Int) else default)) else (if code < 12 then (if code == 11 then (-42342816 : Int) else default) else (if code < 14 then (if code == 12 then (3528568 : Int) else default) else (if code == 14 then (37049964 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (-22935692 : Int) else default) else (if code == 17 then (56457088 : Int) else default)) else (if code < 28 then (if code == 27 then (1764284 : Int) else default) else (if code == 28 then (45871384 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (51164236 : Int) else default) else (if code == 31 then (-51164236 : Int) else default)) else (if code < 33 then (if code == 32 then (-14114272 : Int) else default) else (if code < 35 then (if code == 33 then (-3528568 : Int) else default) else (if code == 35 then (1764284 : Int) else default)))))

private def g22_14 (code : Nat) : Int :=
  if code < 15 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (351974658 : Int) else default) else (if code == 1 then (389024622 : Int) else default)) else (if code < 6 then (if code == 3 then (18524982 : Int) else default) else (if code == 6 then (-444599568 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-92624910 : Int) else default) else (if code == 10 then (-37049964 : Int) else default)) else (if code < 12 then (if code == 11 then (-444599568 : Int) else default) else (if code < 14 then (if code == 12 then (37049964 : Int) else default) else (if code == 14 then (389024622 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (-240824766 : Int) else default) else (if code == 17 then (592799424 : Int) else default)) else (if code < 28 then (if code == 27 then (18524982 : Int) else default) else (if code == 28 then (481649532 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (537224478 : Int) else default) else (if code == 31 then (-537224478 : Int) else default)) else (if code < 33 then (if code == 32 then (-148199856 : Int) else default) else (if code < 35 then (if code == 33 then (-37049964 : Int) else default) else (if code == 35 then (18524982 : Int) else default)))))

private def g22_15 (code : Nat) : Int :=
  if code < 15 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-217889074 : Int) else default) else (if code == 1 then (-240824766 : Int) else default)) else (if code < 6 then (if code == 3 then (-11467846 : Int) else default) else (if code == 6 then (275228304 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (57339230 : Int) else default) else (if code == 10 then (22935692 : Int) else default)) else (if code < 12 then (if code == 11 then (275228304 : Int) else default) else (if code < 14 then (if code == 12 then (-22935692 : Int) else default) else (if code == 14 then (-240824766 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (149081998 : Int) else default) else (if code == 17 then (-366971072 : Int) else default)) else (if code < 28 then (if code == 27 then (-11467846 : Int) else default) else (if code == 28 then (-298163996 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (-332567534 : Int) else default) else (if code == 31 then (332567534 : Int) else default)) else (if code < 33 then (if code == 32 then (91742768 : Int) else default) else (if code < 35 then (if code == 33 then (22935692 : Int) else default) else (if code == 35 then (-11467846 : Int) else default)))))

private def g22_17 (code : Nat) : Int :=
  if code < 15 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (536342336 : Int) else default) else (if code == 1 then (592799424 : Int) else default)) else (if code < 6 then (if code == 3 then (28228544 : Int) else default) else (if code == 6 then (-677485056 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-141142720 : Int) else default) else (if code == 10 then (-56457088 : Int) else default)) else (if code < 12 then (if code == 11 then (-677485056 : Int) else default) else (if code < 14 then (if code == 12 then (56457088 : Int) else default) else (if code == 14 then (592799424 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (-366971072 : Int) else default) else (if code == 17 then (903313408 : Int) else default)) else (if code < 28 then (if code == 27 then (28228544 : Int) else default) else (if code == 28 then (733942144 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (818627776 : Int) else default) else (if code == 31 then (-818627776 : Int) else default)) else (if code < 33 then (if code == 32 then (-225828352 : Int) else default) else (if code < 35 then (if code == 33 then (-56457088 : Int) else default) else (if code == 35 then (28228544 : Int) else default)))))

private def g22_27 (code : Nat) : Int :=
  if code < 15 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (16760698 : Int) else default) else (if code == 1 then (18524982 : Int) else default)) else (if code < 6 then (if code == 3 then (882142 : Int) else default) else (if code == 6 then (-21171408 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-4410710 : Int) else default) else (if code == 10 then (-1764284 : Int) else default)) else (if code < 12 then (if code == 11 then (-21171408 : Int) else default) else (if code < 14 then (if code == 12 then (1764284 : Int) else default) else (if code == 14 then (18524982 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (-11467846 : Int) else default) else (if code == 17 then (28228544 : Int) else default)) else (if code < 28 then (if code == 27 then (882142 : Int) else default) else (if code == 28 then (22935692 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (25582118 : Int) else default) else (if code == 31 then (-25582118 : Int) else default)) else (if code < 33 then (if code == 32 then (-7057136 : Int) else default) else (if code < 35 then (if code == 33 then (-1764284 : Int) else default) else (if code == 35 then (882142 : Int) else default)))))

private def g22_28 (code : Nat) : Int :=
  if code < 15 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (435778148 : Int) else default) else (if code == 1 then (481649532 : Int) else default)) else (if code < 6 then (if code == 3 then (22935692 : Int) else default) else (if code == 6 then (-550456608 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-114678460 : Int) else default) else (if code == 10 then (-45871384 : Int) else default)) else (if code < 12 then (if code == 11 then (-550456608 : Int) else default) else (if code < 14 then (if code == 12 then (45871384 : Int) else default) else (if code == 14 then (481649532 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (-298163996 : Int) else default) else (if code == 17 then (733942144 : Int) else default)) else (if code < 28 then (if code == 27 then (22935692 : Int) else default) else (if code == 28 then (596327992 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (665135068 : Int) else default) else (if code == 31 then (-665135068 : Int) else default)) else (if code < 33 then (if code == 32 then (-183485536 : Int) else default) else (if code < 35 then (if code == 33 then (-45871384 : Int) else default) else (if code == 35 then (22935692 : Int) else default)))))

private def g22_30 (code : Nat) : Int :=
  if code < 15 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (486060242 : Int) else default) else (if code == 1 then (537224478 : Int) else default)) else (if code < 6 then (if code == 3 then (25582118 : Int) else default) else (if code == 6 then (-613970832 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-127910590 : Int) else default) else (if code == 10 then (-51164236 : Int) else default)) else (if code < 12 then (if code == 11 then (-613970832 : Int) else default) else (if code < 14 then (if code == 12 then (51164236 : Int) else default) else (if code == 14 then (537224478 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (-332567534 : Int) else default) else (if code == 17 then (818627776 : Int) else default)) else (if code < 28 then (if code == 27 then (25582118 : Int) else default) else (if code == 28 then (665135068 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (741881422 : Int) else default) else (if code == 31 then (-741881422 : Int) else default)) else (if code < 33 then (if code == 32 then (-204656944 : Int) else default) else (if code < 35 then (if code == 33 then (-51164236 : Int) else default) else (if code == 35 then (25582118 : Int) else default)))))

private def g22_31 (code : Nat) : Int :=
  if code < 15 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-486060242 : Int) else default) else (if code == 1 then (-537224478 : Int) else default)) else (if code < 6 then (if code == 3 then (-25582118 : Int) else default) else (if code == 6 then (613970832 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (127910590 : Int) else default) else (if code == 10 then (51164236 : Int) else default)) else (if code < 12 then (if code == 11 then (613970832 : Int) else default) else (if code < 14 then (if code == 12 then (-51164236 : Int) else default) else (if code == 14 then (-537224478 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (332567534 : Int) else default) else (if code == 17 then (-818627776 : Int) else default)) else (if code < 28 then (if code == 27 then (-25582118 : Int) else default) else (if code == 28 then (-665135068 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (-741881422 : Int) else default) else (if code == 31 then (741881422 : Int) else default)) else (if code < 33 then (if code == 32 then (204656944 : Int) else default) else (if code < 35 then (if code == 33 then (51164236 : Int) else default) else (if code == 35 then (-25582118 : Int) else default)))))

private def g22_32 (code : Nat) : Int :=
  if code < 15 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-134085584 : Int) else default) else (if code == 1 then (-148199856 : Int) else default)) else (if code < 6 then (if code == 3 then (-7057136 : Int) else default) else (if code == 6 then (169371264 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (35285680 : Int) else default) else (if code == 10 then (14114272 : Int) else default)) else (if code < 12 then (if code == 11 then (169371264 : Int) else default) else (if code < 14 then (if code == 12 then (-14114272 : Int) else default) else (if code == 14 then (-148199856 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (91742768 : Int) else default) else (if code == 17 then (-225828352 : Int) else default)) else (if code < 28 then (if code == 27 then (-7057136 : Int) else default) else (if code == 28 then (-183485536 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (-204656944 : Int) else default) else (if code == 31 then (204656944 : Int) else default)) else (if code < 33 then (if code == 32 then (56457088 : Int) else default) else (if code < 35 then (if code == 33 then (14114272 : Int) else default) else (if code == 35 then (-7057136 : Int) else default)))))

private def g22_33 (code : Nat) : Int :=
  if code < 15 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-33521396 : Int) else default) else (if code == 1 then (-37049964 : Int) else default)) else (if code < 6 then (if code == 3 then (-1764284 : Int) else default) else (if code == 6 then (42342816 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (8821420 : Int) else default) else (if code == 10 then (3528568 : Int) else default)) else (if code < 12 then (if code == 11 then (42342816 : Int) else default) else (if code < 14 then (if code == 12 then (-3528568 : Int) else default) else (if code == 14 then (-37049964 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (22935692 : Int) else default) else (if code == 17 then (-56457088 : Int) else default)) else (if code < 28 then (if code == 27 then (-1764284 : Int) else default) else (if code == 28 then (-45871384 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (-51164236 : Int) else default) else (if code == 31 then (51164236 : Int) else default)) else (if code < 33 then (if code == 32 then (14114272 : Int) else default) else (if code < 35 then (if code == 33 then (3528568 : Int) else default) else (if code == 35 then (-1764284 : Int) else default)))))

private def g22_35 (code : Nat) : Int :=
  if code < 15 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (16760698 : Int) else default) else (if code == 1 then (18524982 : Int) else default)) else (if code < 6 then (if code == 3 then (882142 : Int) else default) else (if code == 6 then (-21171408 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-4410710 : Int) else default) else (if code == 10 then (-1764284 : Int) else default)) else (if code < 12 then (if code == 11 then (-21171408 : Int) else default) else (if code < 14 then (if code == 12 then (1764284 : Int) else default) else (if code == 14 then (18524982 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (-11467846 : Int) else default) else (if code == 17 then (28228544 : Int) else default)) else (if code < 28 then (if code == 27 then (882142 : Int) else default) else (if code == 28 then (22935692 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (25582118 : Int) else default) else (if code == 31 then (-25582118 : Int) else default)) else (if code < 33 then (if code == 32 then (-7057136 : Int) else default) else (if code < 35 then (if code == 33 then (-1764284 : Int) else default) else (if code == 35 then (882142 : Int) else default)))))

private def pair22 (x y : Nat) : Int := match x with
  | 0 => g22_0 y
  | 1 => g22_1 y
  | 3 => g22_3 y
  | 6 => g22_6 y
  | 9 => g22_9 y
  | 10 => g22_10 y
  | 11 => g22_11 y
  | 12 => g22_12 y
  | 14 => g22_14 y
  | 15 => g22_15 y
  | 17 => g22_17 y
  | 27 => g22_27 y
  | 28 => g22_28 y
  | 30 => g22_30 y
  | 31 => g22_31 y
  | 32 => g22_32 y
  | 33 => g22_33 y
  | 35 => g22_35 y
  | _ => 0

private def g46_0 (code : Nat) : Int :=
  if code < 17 then (if code < 4 then (if code < 1 then (if code == 0 then (2296212 : Int) else default) else (if code == 1 then (-5740530 : Int) else default)) else (if code < 9 then (if code == 4 then (2296212 : Int) else default) else (if code < 15 then (if code == 9 then (-4592424 : Int) else default) else (if code == 15 then (9184848 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code == 17 then (-4592424 : Int) else default) else (if code < 29 then (if code == 28 then (1148106 : Int) else default) else (if code == 29 then (2296212 : Int) else default))) else (if code < 31 then (if code == 30 then (-1148106 : Int) else default) else (if code < 32 then (if code == 31 then (1148106 : Int) else default) else (if code == 32 then (-3444318 : Int) else default))))

private def g46_1 (code : Nat) : Int :=
  if code < 17 then (if code < 4 then (if code < 1 then (if code == 0 then (-5740530 : Int) else default) else (if code == 1 then (14351325 : Int) else default)) else (if code < 9 then (if code == 4 then (-5740530 : Int) else default) else (if code < 15 then (if code == 9 then (11481060 : Int) else default) else (if code == 15 then (-22962120 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code == 17 then (11481060 : Int) else default) else (if code < 29 then (if code == 28 then (-2870265 : Int) else default) else (if code == 29 then (-5740530 : Int) else default))) else (if code < 31 then (if code == 30 then (2870265 : Int) else default) else (if code < 32 then (if code == 31 then (-2870265 : Int) else default) else (if code == 32 then (8610795 : Int) else default))))

private def g46_4 (code : Nat) : Int :=
  if code < 17 then (if code < 4 then (if code < 1 then (if code == 0 then (2296212 : Int) else default) else (if code == 1 then (-5740530 : Int) else default)) else (if code < 9 then (if code == 4 then (2296212 : Int) else default) else (if code < 15 then (if code == 9 then (-4592424 : Int) else default) else (if code == 15 then (9184848 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code == 17 then (-4592424 : Int) else default) else (if code < 29 then (if code == 28 then (1148106 : Int) else default) else (if code == 29 then (2296212 : Int) else default))) else (if code < 31 then (if code == 30 then (-1148106 : Int) else default) else (if code < 32 then (if code == 31 then (1148106 : Int) else default) else (if code == 32 then (-3444318 : Int) else default))))

private def g46_9 (code : Nat) : Int :=
  if code < 17 then (if code < 4 then (if code < 1 then (if code == 0 then (-4592424 : Int) else default) else (if code == 1 then (11481060 : Int) else default)) else (if code < 9 then (if code == 4 then (-4592424 : Int) else default) else (if code < 15 then (if code == 9 then (9184848 : Int) else default) else (if code == 15 then (-18369696 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code == 17 then (9184848 : Int) else default) else (if code < 29 then (if code == 28 then (-2296212 : Int) else default) else (if code == 29 then (-4592424 : Int) else default))) else (if code < 31 then (if code == 30 then (2296212 : Int) else default) else (if code < 32 then (if code == 31 then (-2296212 : Int) else default) else (if code == 32 then (6888636 : Int) else default))))

private def g46_15 (code : Nat) : Int :=
  if code < 17 then (if code < 4 then (if code < 1 then (if code == 0 then (9184848 : Int) else default) else (if code == 1 then (-22962120 : Int) else default)) else (if code < 9 then (if code == 4 then (9184848 : Int) else default) else (if code < 15 then (if code == 9 then (-18369696 : Int) else default) else (if code == 15 then (36739392 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code == 17 then (-18369696 : Int) else default) else (if code < 29 then (if code == 28 then (4592424 : Int) else default) else (if code == 29 then (9184848 : Int) else default))) else (if code < 31 then (if code == 30 then (-4592424 : Int) else default) else (if code < 32 then (if code == 31 then (4592424 : Int) else default) else (if code == 32 then (-13777272 : Int) else default))))

private def g46_17 (code : Nat) : Int :=
  if code < 17 then (if code < 4 then (if code < 1 then (if code == 0 then (-4592424 : Int) else default) else (if code == 1 then (11481060 : Int) else default)) else (if code < 9 then (if code == 4 then (-4592424 : Int) else default) else (if code < 15 then (if code == 9 then (9184848 : Int) else default) else (if code == 15 then (-18369696 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code == 17 then (9184848 : Int) else default) else (if code < 29 then (if code == 28 then (-2296212 : Int) else default) else (if code == 29 then (-4592424 : Int) else default))) else (if code < 31 then (if code == 30 then (2296212 : Int) else default) else (if code < 32 then (if code == 31 then (-2296212 : Int) else default) else (if code == 32 then (6888636 : Int) else default))))

private def g46_28 (code : Nat) : Int :=
  if code < 17 then (if code < 4 then (if code < 1 then (if code == 0 then (1148106 : Int) else default) else (if code == 1 then (-2870265 : Int) else default)) else (if code < 9 then (if code == 4 then (1148106 : Int) else default) else (if code < 15 then (if code == 9 then (-2296212 : Int) else default) else (if code == 15 then (4592424 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code == 17 then (-2296212 : Int) else default) else (if code < 29 then (if code == 28 then (574053 : Int) else default) else (if code == 29 then (1148106 : Int) else default))) else (if code < 31 then (if code == 30 then (-574053 : Int) else default) else (if code < 32 then (if code == 31 then (574053 : Int) else default) else (if code == 32 then (-1722159 : Int) else default))))

private def g46_29 (code : Nat) : Int :=
  if code < 17 then (if code < 4 then (if code < 1 then (if code == 0 then (2296212 : Int) else default) else (if code == 1 then (-5740530 : Int) else default)) else (if code < 9 then (if code == 4 then (2296212 : Int) else default) else (if code < 15 then (if code == 9 then (-4592424 : Int) else default) else (if code == 15 then (9184848 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code == 17 then (-4592424 : Int) else default) else (if code < 29 then (if code == 28 then (1148106 : Int) else default) else (if code == 29 then (2296212 : Int) else default))) else (if code < 31 then (if code == 30 then (-1148106 : Int) else default) else (if code < 32 then (if code == 31 then (1148106 : Int) else default) else (if code == 32 then (-3444318 : Int) else default))))

private def g46_30 (code : Nat) : Int :=
  if code < 17 then (if code < 4 then (if code < 1 then (if code == 0 then (-1148106 : Int) else default) else (if code == 1 then (2870265 : Int) else default)) else (if code < 9 then (if code == 4 then (-1148106 : Int) else default) else (if code < 15 then (if code == 9 then (2296212 : Int) else default) else (if code == 15 then (-4592424 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code == 17 then (2296212 : Int) else default) else (if code < 29 then (if code == 28 then (-574053 : Int) else default) else (if code == 29 then (-1148106 : Int) else default))) else (if code < 31 then (if code == 30 then (574053 : Int) else default) else (if code < 32 then (if code == 31 then (-574053 : Int) else default) else (if code == 32 then (1722159 : Int) else default))))

private def g46_31 (code : Nat) : Int :=
  if code < 17 then (if code < 4 then (if code < 1 then (if code == 0 then (1148106 : Int) else default) else (if code == 1 then (-2870265 : Int) else default)) else (if code < 9 then (if code == 4 then (1148106 : Int) else default) else (if code < 15 then (if code == 9 then (-2296212 : Int) else default) else (if code == 15 then (4592424 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code == 17 then (-2296212 : Int) else default) else (if code < 29 then (if code == 28 then (574053 : Int) else default) else (if code == 29 then (1148106 : Int) else default))) else (if code < 31 then (if code == 30 then (-574053 : Int) else default) else (if code < 32 then (if code == 31 then (574053 : Int) else default) else (if code == 32 then (-1722159 : Int) else default))))

private def g46_32 (code : Nat) : Int :=
  if code < 17 then (if code < 4 then (if code < 1 then (if code == 0 then (-3444318 : Int) else default) else (if code == 1 then (8610795 : Int) else default)) else (if code < 9 then (if code == 4 then (-3444318 : Int) else default) else (if code < 15 then (if code == 9 then (6888636 : Int) else default) else (if code == 15 then (-13777272 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code == 17 then (6888636 : Int) else default) else (if code < 29 then (if code == 28 then (-1722159 : Int) else default) else (if code == 29 then (-3444318 : Int) else default))) else (if code < 31 then (if code == 30 then (1722159 : Int) else default) else (if code < 32 then (if code == 31 then (-1722159 : Int) else default) else (if code == 32 then (5166477 : Int) else default))))

private def pair46 (x y : Nat) : Int := match x with
  | 0 => g46_0 y
  | 1 => g46_1 y
  | 4 => g46_4 y
  | 9 => g46_9 y
  | 15 => g46_15 y
  | 17 => g46_17 y
  | 28 => g46_28 y
  | 29 => g46_29 y
  | 30 => g46_30 y
  | 31 => g46_31 y
  | 32 => g46_32 y
  | _ => 0

private def entry (p x y : Nat) : Int := match p with
  | 1 => pair1 x y
  | 16 => pair16 x y
  | 22 => pair22 x y
  | 46 => pair46 x y
  | _ => 0

private theorem ok1_0 : ∀ y : Fin 36, entry 1 0 y.val = gram 1 0 y.val := by decide +kernel
private theorem ok1_1 : ∀ y : Fin 36, entry 1 1 y.val = gram 1 1 y.val := by decide +kernel
private theorem ok1_2 : ∀ y : Fin 36, entry 1 2 y.val = gram 1 2 y.val := by decide +kernel
private theorem ok1_3 : ∀ y : Fin 36, entry 1 3 y.val = gram 1 3 y.val := by decide +kernel
private theorem ok1_4 : ∀ y : Fin 36, entry 1 4 y.val = gram 1 4 y.val := by decide +kernel
private theorem ok1_5 : ∀ y : Fin 36, entry 1 5 y.val = gram 1 5 y.val := by decide +kernel
private theorem ok1_6 : ∀ y : Fin 36, entry 1 6 y.val = gram 1 6 y.val := by decide +kernel
private theorem ok1_7 : ∀ y : Fin 36, entry 1 7 y.val = gram 1 7 y.val := by decide +kernel
private theorem ok1_8 : ∀ y : Fin 36, entry 1 8 y.val = gram 1 8 y.val := by decide +kernel
private theorem ok1_9 : ∀ y : Fin 36, entry 1 9 y.val = gram 1 9 y.val := by decide +kernel
private theorem ok1_10 : ∀ y : Fin 36, entry 1 10 y.val = gram 1 10 y.val := by decide +kernel
private theorem ok1_11 : ∀ y : Fin 36, entry 1 11 y.val = gram 1 11 y.val := by decide +kernel
private theorem ok1_12 : ∀ y : Fin 36, entry 1 12 y.val = gram 1 12 y.val := by decide +kernel
private theorem ok1_13 : ∀ y : Fin 36, entry 1 13 y.val = gram 1 13 y.val := by decide +kernel
private theorem ok1_14 : ∀ y : Fin 36, entry 1 14 y.val = gram 1 14 y.val := by decide +kernel
private theorem ok1_15 : ∀ y : Fin 36, entry 1 15 y.val = gram 1 15 y.val := by decide +kernel
private theorem ok1_16 : ∀ y : Fin 36, entry 1 16 y.val = gram 1 16 y.val := by decide +kernel
private theorem ok1_17 : ∀ y : Fin 36, entry 1 17 y.val = gram 1 17 y.val := by decide +kernel
private theorem ok1_18 : ∀ y : Fin 36, entry 1 18 y.val = gram 1 18 y.val := by decide +kernel
private theorem ok1_19 : ∀ y : Fin 36, entry 1 19 y.val = gram 1 19 y.val := by decide +kernel
private theorem ok1_20 : ∀ y : Fin 36, entry 1 20 y.val = gram 1 20 y.val := by decide +kernel
private theorem ok1_21 : ∀ y : Fin 36, entry 1 21 y.val = gram 1 21 y.val := by decide +kernel
private theorem ok1_22 : ∀ y : Fin 36, entry 1 22 y.val = gram 1 22 y.val := by decide +kernel
private theorem ok1_23 : ∀ y : Fin 36, entry 1 23 y.val = gram 1 23 y.val := by decide +kernel
private theorem ok1_24 : ∀ y : Fin 36, entry 1 24 y.val = gram 1 24 y.val := by decide +kernel
private theorem ok1_25 : ∀ y : Fin 36, entry 1 25 y.val = gram 1 25 y.val := by decide +kernel
private theorem ok1_26 : ∀ y : Fin 36, entry 1 26 y.val = gram 1 26 y.val := by decide +kernel
private theorem ok1_27 : ∀ y : Fin 36, entry 1 27 y.val = gram 1 27 y.val := by decide +kernel
private theorem ok1_28 : ∀ y : Fin 36, entry 1 28 y.val = gram 1 28 y.val := by decide +kernel
private theorem ok1_29 : ∀ y : Fin 36, entry 1 29 y.val = gram 1 29 y.val := by decide +kernel
private theorem ok1_30 : ∀ y : Fin 36, entry 1 30 y.val = gram 1 30 y.val := by decide +kernel
private theorem ok1_31 : ∀ y : Fin 36, entry 1 31 y.val = gram 1 31 y.val := by decide +kernel
private theorem ok1_32 : ∀ y : Fin 36, entry 1 32 y.val = gram 1 32 y.val := by decide +kernel
private theorem ok1_33 : ∀ y : Fin 36, entry 1 33 y.val = gram 1 33 y.val := by decide +kernel
private theorem ok1_34 : ∀ y : Fin 36, entry 1 34 y.val = gram 1 34 y.val := by decide +kernel
private theorem ok1_35 : ∀ y : Fin 36, entry 1 35 y.val = gram 1 35 y.val := by decide +kernel
private theorem ok1 : ∀ x y : Fin 36, entry 1 x.val y.val = gram 1 x.val y.val
  | ⟨0,_⟩ => ok1_0
  | ⟨1,_⟩ => ok1_1
  | ⟨2,_⟩ => ok1_2
  | ⟨3,_⟩ => ok1_3
  | ⟨4,_⟩ => ok1_4
  | ⟨5,_⟩ => ok1_5
  | ⟨6,_⟩ => ok1_6
  | ⟨7,_⟩ => ok1_7
  | ⟨8,_⟩ => ok1_8
  | ⟨9,_⟩ => ok1_9
  | ⟨10,_⟩ => ok1_10
  | ⟨11,_⟩ => ok1_11
  | ⟨12,_⟩ => ok1_12
  | ⟨13,_⟩ => ok1_13
  | ⟨14,_⟩ => ok1_14
  | ⟨15,_⟩ => ok1_15
  | ⟨16,_⟩ => ok1_16
  | ⟨17,_⟩ => ok1_17
  | ⟨18,_⟩ => ok1_18
  | ⟨19,_⟩ => ok1_19
  | ⟨20,_⟩ => ok1_20
  | ⟨21,_⟩ => ok1_21
  | ⟨22,_⟩ => ok1_22
  | ⟨23,_⟩ => ok1_23
  | ⟨24,_⟩ => ok1_24
  | ⟨25,_⟩ => ok1_25
  | ⟨26,_⟩ => ok1_26
  | ⟨27,_⟩ => ok1_27
  | ⟨28,_⟩ => ok1_28
  | ⟨29,_⟩ => ok1_29
  | ⟨30,_⟩ => ok1_30
  | ⟨31,_⟩ => ok1_31
  | ⟨32,_⟩ => ok1_32
  | ⟨33,_⟩ => ok1_33
  | ⟨34,_⟩ => ok1_34
  | ⟨35,_⟩ => ok1_35
  | ⟨n+36,h⟩ => by omega
private theorem ok16_0 : ∀ y : Fin 36, entry 16 0 y.val = gram 16 0 y.val := by decide +kernel
private theorem ok16_1 : ∀ y : Fin 36, entry 16 1 y.val = gram 16 1 y.val := by decide +kernel
private theorem ok16_2 : ∀ y : Fin 36, entry 16 2 y.val = gram 16 2 y.val := by decide +kernel
private theorem ok16_3 : ∀ y : Fin 36, entry 16 3 y.val = gram 16 3 y.val := by decide +kernel
private theorem ok16_4 : ∀ y : Fin 36, entry 16 4 y.val = gram 16 4 y.val := by decide +kernel
private theorem ok16_5 : ∀ y : Fin 36, entry 16 5 y.val = gram 16 5 y.val := by decide +kernel
private theorem ok16_6 : ∀ y : Fin 36, entry 16 6 y.val = gram 16 6 y.val := by decide +kernel
private theorem ok16_7 : ∀ y : Fin 36, entry 16 7 y.val = gram 16 7 y.val := by decide +kernel
private theorem ok16_8 : ∀ y : Fin 36, entry 16 8 y.val = gram 16 8 y.val := by decide +kernel
private theorem ok16_9 : ∀ y : Fin 36, entry 16 9 y.val = gram 16 9 y.val := by decide +kernel
private theorem ok16_10 : ∀ y : Fin 36, entry 16 10 y.val = gram 16 10 y.val := by decide +kernel
private theorem ok16_11 : ∀ y : Fin 36, entry 16 11 y.val = gram 16 11 y.val := by decide +kernel
private theorem ok16_12 : ∀ y : Fin 36, entry 16 12 y.val = gram 16 12 y.val := by decide +kernel
private theorem ok16_13 : ∀ y : Fin 36, entry 16 13 y.val = gram 16 13 y.val := by decide +kernel
private theorem ok16_14 : ∀ y : Fin 36, entry 16 14 y.val = gram 16 14 y.val := by decide +kernel
private theorem ok16_15 : ∀ y : Fin 36, entry 16 15 y.val = gram 16 15 y.val := by decide +kernel
private theorem ok16_16 : ∀ y : Fin 36, entry 16 16 y.val = gram 16 16 y.val := by decide +kernel
private theorem ok16_17 : ∀ y : Fin 36, entry 16 17 y.val = gram 16 17 y.val := by decide +kernel
private theorem ok16_18 : ∀ y : Fin 36, entry 16 18 y.val = gram 16 18 y.val := by decide +kernel
private theorem ok16_19 : ∀ y : Fin 36, entry 16 19 y.val = gram 16 19 y.val := by decide +kernel
private theorem ok16_20 : ∀ y : Fin 36, entry 16 20 y.val = gram 16 20 y.val := by decide +kernel
private theorem ok16_21 : ∀ y : Fin 36, entry 16 21 y.val = gram 16 21 y.val := by decide +kernel
private theorem ok16_22 : ∀ y : Fin 36, entry 16 22 y.val = gram 16 22 y.val := by decide +kernel
private theorem ok16_23 : ∀ y : Fin 36, entry 16 23 y.val = gram 16 23 y.val := by decide +kernel
private theorem ok16_24 : ∀ y : Fin 36, entry 16 24 y.val = gram 16 24 y.val := by decide +kernel
private theorem ok16_25 : ∀ y : Fin 36, entry 16 25 y.val = gram 16 25 y.val := by decide +kernel
private theorem ok16_26 : ∀ y : Fin 36, entry 16 26 y.val = gram 16 26 y.val := by decide +kernel
private theorem ok16_27 : ∀ y : Fin 36, entry 16 27 y.val = gram 16 27 y.val := by decide +kernel
private theorem ok16_28 : ∀ y : Fin 36, entry 16 28 y.val = gram 16 28 y.val := by decide +kernel
private theorem ok16_29 : ∀ y : Fin 36, entry 16 29 y.val = gram 16 29 y.val := by decide +kernel
private theorem ok16_30 : ∀ y : Fin 36, entry 16 30 y.val = gram 16 30 y.val := by decide +kernel
private theorem ok16_31 : ∀ y : Fin 36, entry 16 31 y.val = gram 16 31 y.val := by decide +kernel
private theorem ok16_32 : ∀ y : Fin 36, entry 16 32 y.val = gram 16 32 y.val := by decide +kernel
private theorem ok16_33 : ∀ y : Fin 36, entry 16 33 y.val = gram 16 33 y.val := by decide +kernel
private theorem ok16_34 : ∀ y : Fin 36, entry 16 34 y.val = gram 16 34 y.val := by decide +kernel
private theorem ok16_35 : ∀ y : Fin 36, entry 16 35 y.val = gram 16 35 y.val := by decide +kernel
private theorem ok16 : ∀ x y : Fin 36, entry 16 x.val y.val = gram 16 x.val y.val
  | ⟨0,_⟩ => ok16_0
  | ⟨1,_⟩ => ok16_1
  | ⟨2,_⟩ => ok16_2
  | ⟨3,_⟩ => ok16_3
  | ⟨4,_⟩ => ok16_4
  | ⟨5,_⟩ => ok16_5
  | ⟨6,_⟩ => ok16_6
  | ⟨7,_⟩ => ok16_7
  | ⟨8,_⟩ => ok16_8
  | ⟨9,_⟩ => ok16_9
  | ⟨10,_⟩ => ok16_10
  | ⟨11,_⟩ => ok16_11
  | ⟨12,_⟩ => ok16_12
  | ⟨13,_⟩ => ok16_13
  | ⟨14,_⟩ => ok16_14
  | ⟨15,_⟩ => ok16_15
  | ⟨16,_⟩ => ok16_16
  | ⟨17,_⟩ => ok16_17
  | ⟨18,_⟩ => ok16_18
  | ⟨19,_⟩ => ok16_19
  | ⟨20,_⟩ => ok16_20
  | ⟨21,_⟩ => ok16_21
  | ⟨22,_⟩ => ok16_22
  | ⟨23,_⟩ => ok16_23
  | ⟨24,_⟩ => ok16_24
  | ⟨25,_⟩ => ok16_25
  | ⟨26,_⟩ => ok16_26
  | ⟨27,_⟩ => ok16_27
  | ⟨28,_⟩ => ok16_28
  | ⟨29,_⟩ => ok16_29
  | ⟨30,_⟩ => ok16_30
  | ⟨31,_⟩ => ok16_31
  | ⟨32,_⟩ => ok16_32
  | ⟨33,_⟩ => ok16_33
  | ⟨34,_⟩ => ok16_34
  | ⟨35,_⟩ => ok16_35
  | ⟨n+36,h⟩ => by omega
private theorem ok22_0 : ∀ y : Fin 36, entry 22 0 y.val = gram 22 0 y.val := by decide +kernel
private theorem ok22_1 : ∀ y : Fin 36, entry 22 1 y.val = gram 22 1 y.val := by decide +kernel
private theorem ok22_2 : ∀ y : Fin 36, entry 22 2 y.val = gram 22 2 y.val := by decide +kernel
private theorem ok22_3 : ∀ y : Fin 36, entry 22 3 y.val = gram 22 3 y.val := by decide +kernel
private theorem ok22_4 : ∀ y : Fin 36, entry 22 4 y.val = gram 22 4 y.val := by decide +kernel
private theorem ok22_5 : ∀ y : Fin 36, entry 22 5 y.val = gram 22 5 y.val := by decide +kernel
private theorem ok22_6 : ∀ y : Fin 36, entry 22 6 y.val = gram 22 6 y.val := by decide +kernel
private theorem ok22_7 : ∀ y : Fin 36, entry 22 7 y.val = gram 22 7 y.val := by decide +kernel
private theorem ok22_8 : ∀ y : Fin 36, entry 22 8 y.val = gram 22 8 y.val := by decide +kernel
private theorem ok22_9 : ∀ y : Fin 36, entry 22 9 y.val = gram 22 9 y.val := by decide +kernel
private theorem ok22_10 : ∀ y : Fin 36, entry 22 10 y.val = gram 22 10 y.val := by decide +kernel
private theorem ok22_11 : ∀ y : Fin 36, entry 22 11 y.val = gram 22 11 y.val := by decide +kernel
private theorem ok22_12 : ∀ y : Fin 36, entry 22 12 y.val = gram 22 12 y.val := by decide +kernel
private theorem ok22_13 : ∀ y : Fin 36, entry 22 13 y.val = gram 22 13 y.val := by decide +kernel
private theorem ok22_14 : ∀ y : Fin 36, entry 22 14 y.val = gram 22 14 y.val := by decide +kernel
private theorem ok22_15 : ∀ y : Fin 36, entry 22 15 y.val = gram 22 15 y.val := by decide +kernel
private theorem ok22_16 : ∀ y : Fin 36, entry 22 16 y.val = gram 22 16 y.val := by decide +kernel
private theorem ok22_17 : ∀ y : Fin 36, entry 22 17 y.val = gram 22 17 y.val := by decide +kernel
private theorem ok22_18 : ∀ y : Fin 36, entry 22 18 y.val = gram 22 18 y.val := by decide +kernel
private theorem ok22_19 : ∀ y : Fin 36, entry 22 19 y.val = gram 22 19 y.val := by decide +kernel
private theorem ok22_20 : ∀ y : Fin 36, entry 22 20 y.val = gram 22 20 y.val := by decide +kernel
private theorem ok22_21 : ∀ y : Fin 36, entry 22 21 y.val = gram 22 21 y.val := by decide +kernel
private theorem ok22_22 : ∀ y : Fin 36, entry 22 22 y.val = gram 22 22 y.val := by decide +kernel
private theorem ok22_23 : ∀ y : Fin 36, entry 22 23 y.val = gram 22 23 y.val := by decide +kernel
private theorem ok22_24 : ∀ y : Fin 36, entry 22 24 y.val = gram 22 24 y.val := by decide +kernel
private theorem ok22_25 : ∀ y : Fin 36, entry 22 25 y.val = gram 22 25 y.val := by decide +kernel
private theorem ok22_26 : ∀ y : Fin 36, entry 22 26 y.val = gram 22 26 y.val := by decide +kernel
private theorem ok22_27 : ∀ y : Fin 36, entry 22 27 y.val = gram 22 27 y.val := by decide +kernel
private theorem ok22_28 : ∀ y : Fin 36, entry 22 28 y.val = gram 22 28 y.val := by decide +kernel
private theorem ok22_29 : ∀ y : Fin 36, entry 22 29 y.val = gram 22 29 y.val := by decide +kernel
private theorem ok22_30 : ∀ y : Fin 36, entry 22 30 y.val = gram 22 30 y.val := by decide +kernel
private theorem ok22_31 : ∀ y : Fin 36, entry 22 31 y.val = gram 22 31 y.val := by decide +kernel
private theorem ok22_32 : ∀ y : Fin 36, entry 22 32 y.val = gram 22 32 y.val := by decide +kernel
private theorem ok22_33 : ∀ y : Fin 36, entry 22 33 y.val = gram 22 33 y.val := by decide +kernel
private theorem ok22_34 : ∀ y : Fin 36, entry 22 34 y.val = gram 22 34 y.val := by decide +kernel
private theorem ok22_35 : ∀ y : Fin 36, entry 22 35 y.val = gram 22 35 y.val := by decide +kernel
private theorem ok22 : ∀ x y : Fin 36, entry 22 x.val y.val = gram 22 x.val y.val
  | ⟨0,_⟩ => ok22_0
  | ⟨1,_⟩ => ok22_1
  | ⟨2,_⟩ => ok22_2
  | ⟨3,_⟩ => ok22_3
  | ⟨4,_⟩ => ok22_4
  | ⟨5,_⟩ => ok22_5
  | ⟨6,_⟩ => ok22_6
  | ⟨7,_⟩ => ok22_7
  | ⟨8,_⟩ => ok22_8
  | ⟨9,_⟩ => ok22_9
  | ⟨10,_⟩ => ok22_10
  | ⟨11,_⟩ => ok22_11
  | ⟨12,_⟩ => ok22_12
  | ⟨13,_⟩ => ok22_13
  | ⟨14,_⟩ => ok22_14
  | ⟨15,_⟩ => ok22_15
  | ⟨16,_⟩ => ok22_16
  | ⟨17,_⟩ => ok22_17
  | ⟨18,_⟩ => ok22_18
  | ⟨19,_⟩ => ok22_19
  | ⟨20,_⟩ => ok22_20
  | ⟨21,_⟩ => ok22_21
  | ⟨22,_⟩ => ok22_22
  | ⟨23,_⟩ => ok22_23
  | ⟨24,_⟩ => ok22_24
  | ⟨25,_⟩ => ok22_25
  | ⟨26,_⟩ => ok22_26
  | ⟨27,_⟩ => ok22_27
  | ⟨28,_⟩ => ok22_28
  | ⟨29,_⟩ => ok22_29
  | ⟨30,_⟩ => ok22_30
  | ⟨31,_⟩ => ok22_31
  | ⟨32,_⟩ => ok22_32
  | ⟨33,_⟩ => ok22_33
  | ⟨34,_⟩ => ok22_34
  | ⟨35,_⟩ => ok22_35
  | ⟨n+36,h⟩ => by omega
private theorem ok46_0 : ∀ y : Fin 36, entry 46 0 y.val = gram 46 0 y.val := by decide +kernel
private theorem ok46_1 : ∀ y : Fin 36, entry 46 1 y.val = gram 46 1 y.val := by decide +kernel
private theorem ok46_2 : ∀ y : Fin 36, entry 46 2 y.val = gram 46 2 y.val := by decide +kernel
private theorem ok46_3 : ∀ y : Fin 36, entry 46 3 y.val = gram 46 3 y.val := by decide +kernel
private theorem ok46_4 : ∀ y : Fin 36, entry 46 4 y.val = gram 46 4 y.val := by decide +kernel
private theorem ok46_5 : ∀ y : Fin 36, entry 46 5 y.val = gram 46 5 y.val := by decide +kernel
private theorem ok46_6 : ∀ y : Fin 36, entry 46 6 y.val = gram 46 6 y.val := by decide +kernel
private theorem ok46_7 : ∀ y : Fin 36, entry 46 7 y.val = gram 46 7 y.val := by decide +kernel
private theorem ok46_8 : ∀ y : Fin 36, entry 46 8 y.val = gram 46 8 y.val := by decide +kernel
private theorem ok46_9 : ∀ y : Fin 36, entry 46 9 y.val = gram 46 9 y.val := by decide +kernel
private theorem ok46_10 : ∀ y : Fin 36, entry 46 10 y.val = gram 46 10 y.val := by decide +kernel
private theorem ok46_11 : ∀ y : Fin 36, entry 46 11 y.val = gram 46 11 y.val := by decide +kernel
private theorem ok46_12 : ∀ y : Fin 36, entry 46 12 y.val = gram 46 12 y.val := by decide +kernel
private theorem ok46_13 : ∀ y : Fin 36, entry 46 13 y.val = gram 46 13 y.val := by decide +kernel
private theorem ok46_14 : ∀ y : Fin 36, entry 46 14 y.val = gram 46 14 y.val := by decide +kernel
private theorem ok46_15 : ∀ y : Fin 36, entry 46 15 y.val = gram 46 15 y.val := by decide +kernel
private theorem ok46_16 : ∀ y : Fin 36, entry 46 16 y.val = gram 46 16 y.val := by decide +kernel
private theorem ok46_17 : ∀ y : Fin 36, entry 46 17 y.val = gram 46 17 y.val := by decide +kernel
private theorem ok46_18 : ∀ y : Fin 36, entry 46 18 y.val = gram 46 18 y.val := by decide +kernel
private theorem ok46_19 : ∀ y : Fin 36, entry 46 19 y.val = gram 46 19 y.val := by decide +kernel
private theorem ok46_20 : ∀ y : Fin 36, entry 46 20 y.val = gram 46 20 y.val := by decide +kernel
private theorem ok46_21 : ∀ y : Fin 36, entry 46 21 y.val = gram 46 21 y.val := by decide +kernel
private theorem ok46_22 : ∀ y : Fin 36, entry 46 22 y.val = gram 46 22 y.val := by decide +kernel
private theorem ok46_23 : ∀ y : Fin 36, entry 46 23 y.val = gram 46 23 y.val := by decide +kernel
private theorem ok46_24 : ∀ y : Fin 36, entry 46 24 y.val = gram 46 24 y.val := by decide +kernel
private theorem ok46_25 : ∀ y : Fin 36, entry 46 25 y.val = gram 46 25 y.val := by decide +kernel
private theorem ok46_26 : ∀ y : Fin 36, entry 46 26 y.val = gram 46 26 y.val := by decide +kernel
private theorem ok46_27 : ∀ y : Fin 36, entry 46 27 y.val = gram 46 27 y.val := by decide +kernel
private theorem ok46_28 : ∀ y : Fin 36, entry 46 28 y.val = gram 46 28 y.val := by decide +kernel
private theorem ok46_29 : ∀ y : Fin 36, entry 46 29 y.val = gram 46 29 y.val := by decide +kernel
private theorem ok46_30 : ∀ y : Fin 36, entry 46 30 y.val = gram 46 30 y.val := by decide +kernel
private theorem ok46_31 : ∀ y : Fin 36, entry 46 31 y.val = gram 46 31 y.val := by decide +kernel
private theorem ok46_32 : ∀ y : Fin 36, entry 46 32 y.val = gram 46 32 y.val := by decide +kernel
private theorem ok46_33 : ∀ y : Fin 36, entry 46 33 y.val = gram 46 33 y.val := by decide +kernel
private theorem ok46_34 : ∀ y : Fin 36, entry 46 34 y.val = gram 46 34 y.val := by decide +kernel
private theorem ok46_35 : ∀ y : Fin 36, entry 46 35 y.val = gram 46 35 y.val := by decide +kernel
private theorem ok46 : ∀ x y : Fin 36, entry 46 x.val y.val = gram 46 x.val y.val
  | ⟨0,_⟩ => ok46_0
  | ⟨1,_⟩ => ok46_1
  | ⟨2,_⟩ => ok46_2
  | ⟨3,_⟩ => ok46_3
  | ⟨4,_⟩ => ok46_4
  | ⟨5,_⟩ => ok46_5
  | ⟨6,_⟩ => ok46_6
  | ⟨7,_⟩ => ok46_7
  | ⟨8,_⟩ => ok46_8
  | ⟨9,_⟩ => ok46_9
  | ⟨10,_⟩ => ok46_10
  | ⟨11,_⟩ => ok46_11
  | ⟨12,_⟩ => ok46_12
  | ⟨13,_⟩ => ok46_13
  | ⟨14,_⟩ => ok46_14
  | ⟨15,_⟩ => ok46_15
  | ⟨16,_⟩ => ok46_16
  | ⟨17,_⟩ => ok46_17
  | ⟨18,_⟩ => ok46_18
  | ⟨19,_⟩ => ok46_19
  | ⟨20,_⟩ => ok46_20
  | ⟨21,_⟩ => ok46_21
  | ⟨22,_⟩ => ok46_22
  | ⟨23,_⟩ => ok46_23
  | ⟨24,_⟩ => ok46_24
  | ⟨25,_⟩ => ok46_25
  | ⟨26,_⟩ => ok46_26
  | ⟨27,_⟩ => ok46_27
  | ⟨28,_⟩ => ok46_28
  | ⟨29,_⟩ => ok46_29
  | ⟨30,_⟩ => ok46_30
  | ⟨31,_⟩ => ok46_31
  | ⟨32,_⟩ => ok46_32
  | ⟨33,_⟩ => ok46_33
  | ⟨34,_⟩ => ok46_34
  | ⟨35,_⟩ => ok46_35
  | ⟨n+36,h⟩ => by omega
private theorem ok0 (x y : Fin 36) : entry 0 x.val y.val = gram 0 x.val y.val := rfl
private theorem ok2 (x y : Fin 36) : entry 2 x.val y.val = gram 2 x.val y.val := rfl
private theorem ok3 (x y : Fin 36) : entry 3 x.val y.val = gram 3 x.val y.val := rfl
private theorem ok4 (x y : Fin 36) : entry 4 x.val y.val = gram 4 x.val y.val := rfl
private theorem ok5 (x y : Fin 36) : entry 5 x.val y.val = gram 5 x.val y.val := rfl
private theorem ok6 (x y : Fin 36) : entry 6 x.val y.val = gram 6 x.val y.val := rfl
private theorem ok7 (x y : Fin 36) : entry 7 x.val y.val = gram 7 x.val y.val := rfl
private theorem ok8 (x y : Fin 36) : entry 8 x.val y.val = gram 8 x.val y.val := rfl
private theorem ok9 (x y : Fin 36) : entry 9 x.val y.val = gram 9 x.val y.val := rfl
private theorem ok10 (x y : Fin 36) : entry 10 x.val y.val = gram 10 x.val y.val := rfl
private theorem ok11 (x y : Fin 36) : entry 11 x.val y.val = gram 11 x.val y.val := rfl
private theorem ok12 (x y : Fin 36) : entry 12 x.val y.val = gram 12 x.val y.val := rfl
private theorem ok13 (x y : Fin 36) : entry 13 x.val y.val = gram 13 x.val y.val := rfl
private theorem ok14 (x y : Fin 36) : entry 14 x.val y.val = gram 14 x.val y.val := rfl
private theorem ok15 (x y : Fin 36) : entry 15 x.val y.val = gram 15 x.val y.val := rfl
private theorem ok17 (x y : Fin 36) : entry 17 x.val y.val = gram 17 x.val y.val := rfl
private theorem ok18 (x y : Fin 36) : entry 18 x.val y.val = gram 18 x.val y.val := rfl
private theorem ok19 (x y : Fin 36) : entry 19 x.val y.val = gram 19 x.val y.val := rfl
private theorem ok20 (x y : Fin 36) : entry 20 x.val y.val = gram 20 x.val y.val := rfl
private theorem ok21 (x y : Fin 36) : entry 21 x.val y.val = gram 21 x.val y.val := rfl
private theorem ok23 (x y : Fin 36) : entry 23 x.val y.val = gram 23 x.val y.val := rfl
private theorem ok24 (x y : Fin 36) : entry 24 x.val y.val = gram 24 x.val y.val := rfl
private theorem ok25 (x y : Fin 36) : entry 25 x.val y.val = gram 25 x.val y.val := rfl
private theorem ok26 (x y : Fin 36) : entry 26 x.val y.val = gram 26 x.val y.val := rfl
private theorem ok27 (x y : Fin 36) : entry 27 x.val y.val = gram 27 x.val y.val := rfl
private theorem ok28 (x y : Fin 36) : entry 28 x.val y.val = gram 28 x.val y.val := rfl
private theorem ok29 (x y : Fin 36) : entry 29 x.val y.val = gram 29 x.val y.val := rfl
private theorem ok30 (x y : Fin 36) : entry 30 x.val y.val = gram 30 x.val y.val := rfl
private theorem ok31 (x y : Fin 36) : entry 31 x.val y.val = gram 31 x.val y.val := rfl
private theorem ok32 (x y : Fin 36) : entry 32 x.val y.val = gram 32 x.val y.val := rfl
private theorem ok33 (x y : Fin 36) : entry 33 x.val y.val = gram 33 x.val y.val := rfl
private theorem ok34 (x y : Fin 36) : entry 34 x.val y.val = gram 34 x.val y.val := rfl
private theorem ok35 (x y : Fin 36) : entry 35 x.val y.val = gram 35 x.val y.val := rfl
private theorem ok36 (x y : Fin 36) : entry 36 x.val y.val = gram 36 x.val y.val := rfl
private theorem ok37 (x y : Fin 36) : entry 37 x.val y.val = gram 37 x.val y.val := rfl
private theorem ok38 (x y : Fin 36) : entry 38 x.val y.val = gram 38 x.val y.val := rfl
private theorem ok39 (x y : Fin 36) : entry 39 x.val y.val = gram 39 x.val y.val := rfl
private theorem ok40 (x y : Fin 36) : entry 40 x.val y.val = gram 40 x.val y.val := rfl
private theorem ok41 (x y : Fin 36) : entry 41 x.val y.val = gram 41 x.val y.val := rfl
private theorem ok42 (x y : Fin 36) : entry 42 x.val y.val = gram 42 x.val y.val := rfl
private theorem ok43 (x y : Fin 36) : entry 43 x.val y.val = gram 43 x.val y.val := rfl
private theorem ok44 (x y : Fin 36) : entry 44 x.val y.val = gram 44 x.val y.val := rfl
private theorem ok45 (x y : Fin 36) : entry 45 x.val y.val = gram 45 x.val y.val := rfl
private theorem ok47 (x y : Fin 36) : entry 47 x.val y.val = gram 47 x.val y.val := rfl
private theorem exactEntry : ∀ (p : Fin 48) (x y : Fin 36), entry p.val x.val y.val = gram p.val x.val y.val
  | ⟨0,_⟩ => ok0
  | ⟨1,_⟩ => ok1
  | ⟨2,_⟩ => ok2
  | ⟨3,_⟩ => ok3
  | ⟨4,_⟩ => ok4
  | ⟨5,_⟩ => ok5
  | ⟨6,_⟩ => ok6
  | ⟨7,_⟩ => ok7
  | ⟨8,_⟩ => ok8
  | ⟨9,_⟩ => ok9
  | ⟨10,_⟩ => ok10
  | ⟨11,_⟩ => ok11
  | ⟨12,_⟩ => ok12
  | ⟨13,_⟩ => ok13
  | ⟨14,_⟩ => ok14
  | ⟨15,_⟩ => ok15
  | ⟨16,_⟩ => ok16
  | ⟨17,_⟩ => ok17
  | ⟨18,_⟩ => ok18
  | ⟨19,_⟩ => ok19
  | ⟨20,_⟩ => ok20
  | ⟨21,_⟩ => ok21
  | ⟨22,_⟩ => ok22
  | ⟨23,_⟩ => ok23
  | ⟨24,_⟩ => ok24
  | ⟨25,_⟩ => ok25
  | ⟨26,_⟩ => ok26
  | ⟨27,_⟩ => ok27
  | ⟨28,_⟩ => ok28
  | ⟨29,_⟩ => ok29
  | ⟨30,_⟩ => ok30
  | ⟨31,_⟩ => ok31
  | ⟨32,_⟩ => ok32
  | ⟨33,_⟩ => ok33
  | ⟨34,_⟩ => ok34
  | ⟨35,_⟩ => ok35
  | ⟨36,_⟩ => ok36
  | ⟨37,_⟩ => ok37
  | ⟨38,_⟩ => ok38
  | ⟨39,_⟩ => ok39
  | ⟨40,_⟩ => ok40
  | ⟨41,_⟩ => ok41
  | ⟨42,_⟩ => ok42
  | ⟨43,_⟩ => ok43
  | ⟨44,_⟩ => ok44
  | ⟨45,_⟩ => ok45
  | ⟨46,_⟩ => ok46
  | ⟨47,_⟩ => ok47
  | ⟨n+48,h⟩ => by omega

def cachedGram : Gram := fun p x y =>
  if p < 48 ∧ x < 36 ∧ y < 36 then entry p x y else gram p x y

theorem cachedGram_eq : cachedGram = gram := by
  funext p x y
  unfold cachedGram
  split
  · rename_i h
    exact exactEntry ⟨p,h.1⟩ ⟨x,h.2.1⟩ ⟨y,h.2.2⟩
  · rfl

def cachedScore := netScore shape weights cachedGram

theorem cachedScore_eq : cachedScore = score := by rw [cachedScore,cachedGram_eq]; rfl

end CH.CompromiseGeneric.Cases.n47_d16_h18_rpooled
