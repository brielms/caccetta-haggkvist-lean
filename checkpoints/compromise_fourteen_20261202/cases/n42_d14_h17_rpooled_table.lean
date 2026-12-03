import checkpoints.compromise_generic_20261201.cg_BudgetTable

namespace CH.CompromiseGeneric.Cases.n42_d14_h17_rpooled
open BudgetTable Four

def shape : Shape := ⟨14,17,10,10,false⟩

private def w0 : Row := ⟨1378903115,4896797199,0,-6247254431,0,0,0⟩
private def w1 : Row := ⟨0,0,0,-1582955146,0,1491382063,0⟩
private def w2 : Row := ⟨0,0,0,0,0,2992006624,0⟩
private def w4 : Row := ⟨0,0,0,0,2609336,1072947140,0⟩
private def w5 : Row := ⟨0,0,0,-2109316481,0,0,0⟩
private def w8 : Row := ⟨0,0,0,0,0,3660672934,0⟩
private def w9 : Row := ⟨0,0,0,-1086392203,0,1332795159,0⟩
private def w10 : Row := ⟨129566385,1817317667,0,-2906697449,0,183010564,0⟩
private def w11 : Row := ⟨-417542451,0,0,963854833,0,944074223,0⟩
private def w12 : Row := ⟨0,0,0,0,0,2543836838,0⟩
private def w13 : Row := ⟨-12049389965,0,0,0,0,0,0⟩
private def w14 : Row := ⟨0,0,0,-24267882,0,4432150491,0⟩
private def w15 : Row := ⟨0,0,0,-3690333234,0,454033020,0⟩
private def w27 : Row := ⟨1742394449,2524650086,0,0,0,852563733,0⟩
private def w28 : Row := ⟨0,340615771,0,0,0,0,0⟩
private def w29 : Row := ⟨0,0,0,-2129160013,968372456,445790184,0⟩
private def w30 : Row := ⟨0,0,0,-1200025104,0,82718249,0⟩
private def w31 : Row := ⟨0,0,0,-3074860644,0,0,0⟩
private def w32 : Row := ⟨0,0,0,-5382151233,0,414672376,0⟩
private def w33 : Row := ⟨0,0,0,0,0,897467421,0⟩
private def w34 : Row := ⟨0,0,0,-2710394482,2331451013,0,0⟩
private def w35 : Row := ⟨0,0,0,0,0,640127599,0⟩
private def w36 : Row := ⟨2138192272,3141242116,0,0,0,954613607,0⟩
private def w37 : Row := ⟨-2273939902,-700993718,0,-197053073,0,0,0⟩
private def w38 : Row := ⟨0,0,0,-999329984,0,502883734,0⟩
private def w39 : Row := ⟨-254781183,0,0,0,0,109293307,0⟩
private def w40 : Row := ⟨0,0,0,-3915892114,0,0,0⟩
private def w41 : Row := ⟨0,0,0,-3308789351,0,0,0⟩
private def w42 : Row := ⟨0,0,0,-3333851160,0,741193865,0⟩
private def w44 : Row := ⟨0,0,0,-2478017575,1509940847,451410562,0⟩
private def w45 : Row := ⟨0,243177274,0,0,0,645420449,0⟩
private def w46 : Row := ⟨0,0,0,0,0,229198058,0⟩
private def w47 : Row := ⟨0,0,0,-327158504,0,0,0⟩
private def w48 : Row := ⟨1312392463,8967523921,0,-154902865,0,267689681,0⟩
private def w49 : Row := ⟨0,8241124403,0,0,0,1045126895,0⟩
private def w51 : Row := ⟨0,0,0,0,0,162849421,0⟩
private def w81 : Row := ⟨399052840,7059687958,0,-9166374676,0,3003996190,0⟩
private def w82 : Row := ⟨-2866009365,16043300952,0,-5685344687,0,0,0⟩
private def w83 : Row := ⟨0,0,0,-10148663403,0,3272653650,0⟩
private def w87 : Row := ⟨0,0,0,-13224237005,0,2524717248,0⟩
private def w88 : Row := ⟨-155020155,14011393543,0,-11895922737,0,597494039,0⟩
private def w89 : Row := ⟨0,0,0,-17444988967,0,2792939819,0⟩
private def w99 : Row := ⟨0,16108241676,0,-7255325235,0,3009412539,0⟩
private def w100 : Row := ⟨-3498420334,15160022970,0,-3763462549,0,0,0⟩
private def w101 : Row := ⟨0,0,0,-8225792880,0,3277081614,0⟩
private def w105 : Row := ⟨0,3033903147,0,-4757274666,0,1924653408,0⟩
private def w106 : Row := ⟨0,1129177597,0,-3436234909,0,0,0⟩
private def w107 : Row := ⟨0,0,0,-8978461517,0,2193745758,0⟩
private def w135 : Row := ⟨0,0,0,-605953615,0,1599570577,0⟩
private def w136 : Row := ⟨1684879395,21828006739,0,0,2672545295,0,0⟩
private def w137 : Row := ⟨0,0,0,-387106500,0,1896820904,0⟩
private def w139 : Row := ⟨0,0,0,-2615892742,0,2562471847,0⟩
private def w140 : Row := ⟨0,4176043741,0,-6234193558,0,0,0⟩
private def w143 : Row := ⟨0,0,0,0,0,96251266,0⟩
private def w144 : Row := ⟨3518698214,8123958177,0,400021063,0,201606674,0⟩
private def w145 : Row := ⟨-3721677475,2347537696,0,-526056290,0,338672667,0⟩
private def w146 : Row := ⟨0,190377642,0,-2371378506,0,0,0⟩
private def w147 : Row := ⟨0,1353080343,0,-1913678929,0,0,0⟩
private def w148 : Row := ⟨0,-2333036596,0,0,0,1914029896,0⟩
private def w149 : Row := ⟨0,1112922651,0,0,0,114689675,0⟩
private def w150 : Row := ⟨0,3683046100,0,-2308790681,0,271582666,0⟩
private def w152 : Row := ⟨0,0,0,0,0,1231929732,0⟩
private def w189 : Row := ⟨0,3805199682,0,-9558708071,0,380311817,0⟩
private def w190 : Row := ⟨0,13562571370,0,-13271141694,0,869403389,0⟩
private def w191 : Row := ⟨0,0,0,-8056834702,0,0,0⟩
private def w195 : Row := ⟨0,2013838473,0,-9673483473,0,0,0⟩
private def w196 : Row := ⟨0,9545370442,0,-11820118134,0,2473197762,0⟩
private def w197 : Row := ⟨0,0,0,-5338002776,0,0,0⟩
private def w198 : Row := ⟨-3131581161,0,0,0,3106939089,50340460,0⟩
private def w199 : Row := ⟨-18539814287,773604663,0,-17088870311,0,1507685710,0⟩
private def w200 : Row := ⟨0,0,0,-15579737654,5952987289,0,0⟩
private def w204 : Row := ⟨-908769694,-3943229220,0,-15213435362,0,1630144436,0⟩
private def w206 : Row := ⟨9685453445,0,0,-30609468102,1112161310,1635036561,0⟩
private def w207 : Row := ⟨0,11787641413,0,0,0,0,0⟩
private def w208 : Row := ⟨0,15973616037,0,-1776776420,0,0,0⟩
private def w209 : Row := ⟨0,7237844493,0,-5466305198,0,853016578,0⟩
private def w213 : Row := ⟨0,0,0,0,0,52322815,0⟩
private def w214 : Row := ⟨1353697551,12899937412,0,0,0,738442195,0⟩
private def w215 : Row := ⟨0,7178333585,0,-10995921018,0,267013879,0⟩
private def w405 : Row := ⟨0,0,0,-12316576096,0,1513311126,0⟩
private def w407 : Row := ⟨0,11129056950,0,-12958035519,0,1083313678,0⟩
private def w413 : Row := ⟨0,0,0,-13604832218,0,654383685,0⟩
private def w414 : Row := ⟨-381892454,6140298614,0,-10429987060,0,1524473520,0⟩
private def w416 : Row := ⟨0,1428730343,0,-4541132748,0,493522686,0⟩
private def w420 : Row := ⟨-381892454,7421870971,0,-11074115121,0,1095009799,0⟩
private def w422 : Row := ⟨0,2710302700,0,-5185260809,0,64058965,0⟩
private def w434 : Row := ⟨0,0,0,-2306627100,0,0,0⟩
private def w437 : Row := ⟨0,0,0,-210638033,0,0,0⟩
private def w440 : Row := ⟨0,0,0,-3589780417,0,0,0⟩
private def w441 : Row := ⟨0,0,0,3723710679,0,0,0⟩
private def w443 : Row := ⟨0,0,0,-1953862180,0,0,0⟩
private def w447 : Row := ⟨0,0,0,1428651880,0,0,0⟩
private def w449 : Row := ⟨0,0,0,-2963463404,0,0,0⟩
private def w459 : Row := ⟨-975402444,-1059146849,0,-1396400143,0,0,0⟩
private def w461 : Row := ⟨0,0,0,-7497558268,1200025104,0,0⟩
private def w462 : Row := ⟨0,0,0,3502971038,1286707185,0,0⟩
private def w464 : Row := ⟨0,0,0,-7752858939,0,0,0⟩
private def w466 : Row := ⟨0,0,0,-2779717730,0,0,0⟩
private def w467 : Row := ⟨0,0,0,-653865342,0,0,0⟩
private def w468 : Row := ⟨0,0,0,0,387485147,0,0⟩
private def w470 : Row := ⟨0,15460782920,0,-8461344984,0,0,0⟩
private def w471 : Row := ⟨0,0,0,114708888,0,0,0⟩
private def w473 : Row := ⟨0,0,0,6447562663,0,0,0⟩
private def w474 : Row := ⟨0,0,0,-3246315720,0,0,0⟩
private def w476 : Row := ⟨0,0,0,-9816871769,0,0,0⟩
private def w479 : Row := ⟨0,0,0,-9091436972,0,0,0⟩
private def w485 : Row := ⟨0,0,0,-3633983505,0,0,0⟩
private def w513 : Row := ⟨0,0,0,10300666500,496018288,0,0⟩
private def w515 : Row := ⟨0,0,0,-4072345837,0,0,0⟩
private def w516 : Row := ⟨0,0,0,2210640973,0,0,0⟩
private def w517 : Row := ⟨0,0,0,1783100619,0,0,0⟩
private def w518 : Row := ⟨0,0,0,-17205456667,0,0,0⟩
private def w519 : Row := ⟨0,0,0,0,119187756,0,0⟩
private def w520 : Row := ⟨0,0,0,-7570749174,0,0,0⟩
private def w521 : Row := ⟨0,0,0,-15451457768,0,0,0⟩
private def w531 : Row := ⟨0,0,0,13628398292,0,0,0⟩
private def w533 : Row := ⟨0,0,0,-4072345837,0,0,0⟩
private def w534 : Row := ⟨0,0,0,-718289599,0,0,0⟩
private def w538 : Row := ⟨0,0,0,-4312067693,1578198324,0,0⟩
private def w539 : Row := ⟨0,0,0,-14518990500,0,0,0⟩
private def w567 : Row := ⟨847227047,0,0,-1085322285,0,0,0⟩
private def w569 : Row := ⟨0,0,0,-949273091,59697196,0,0⟩
private def w575 : Row := ⟨0,0,0,-2417398731,0,0,0⟩
private def w576 : Row := ⟨0,657594512,0,0,0,0,0⟩
private def w577 : Row := ⟨-9545336377,-3126201366,0,283597943,0,0,0⟩
private def w578 : Row := ⟨553263632,2179375792,0,-4722829205,0,0,0⟩
private def w579 : Row := ⟨0,625898386,0,0,0,0,0⟩
private def w580 : Row := ⟨1821895231,0,0,0,0,0,0⟩
private def w582 : Row := ⟨0,0,0,-1272320570,0,0,0⟩
private def w584 : Row := ⟨0,0,0,0,2074558018,0,0⟩
private def w621 : Row := ⟨-160605103,1229736582,0,-1610423802,0,0,0⟩
private def w622 : Row := ⟨-1539012519,1416155419,0,350690084,0,0,0⟩
private def w623 : Row := ⟨0,0,0,116876112,4010181651,0,0⟩
private def w625 : Row := ⟨-2046439576,-1553399878,0,5076713082,0,0,0⟩
private def w626 : Row := ⟨0,0,0,-4405093941,0,0,0⟩
private def w628 : Row := ⟨0,7086608416,0,-5958738890,0,0,0⟩
private def w630 : Row := ⟨0,4351374049,0,-4352088018,835627683,0,0⟩
private def w631 : Row := ⟨4280100830,1360950873,0,-78399321,0,0,0⟩
private def w632 : Row := ⟨0,0,0,-9998201512,0,0,0⟩
private def w633 : Row := ⟨-2575931093,0,0,-6572360464,0,0,0⟩
private def w634 : Row := ⟨-4130865795,-6408420657,0,-1097978294,0,0,0⟩
private def w635 : Row := ⟨0,0,0,-6275459765,6161545397,0,0⟩
private def w636 : Row := ⟨0,0,0,-13987138601,230890703,0,0⟩
private def w638 : Row := ⟨0,0,0,-18680227268,0,0,0⟩
private def w641 : Row := ⟨0,0,0,-1830796330,0,0,0⟩
private def w642 : Row := ⟨-1735025562,0,0,0,0,0,0⟩
private def w643 : Row := ⟨0,1003723466,0,1066739975,0,0,0⟩
private def w837 : Row := ⟨0,0,0,3835704940,0,0,0⟩
private def w838 : Row := ⟨-13383226099,0,0,0,0,0,0⟩
private def w839 : Row := ⟨0,2290265626,0,0,0,0,0⟩
private def w841 : Row := ⟨0,0,0,34088866583,0,0,0⟩
private def w842 : Row := ⟨-4887835216,13911845118,0,0,0,0,0⟩
private def w845 : Row := ⟨0,0,0,-607331924,0,0,0⟩
private def w846 : Row := ⟨-528064089,0,0,3849332789,0,0,0⟩
private def w847 : Row := ⟨-10441728153,-5885611562,0,0,0,0,0⟩
private def w848 : Row := ⟨0,5653787316,0,-429271017,0,0,0⟩
private def w849 : Row := ⟨-13090730157,380280133,0,0,0,0,0⟩
private def w850 : Row := ⟨-1498841913,0,0,-8165625458,0,0,0⟩
private def w851 : Row := ⟨-2163305231,21341557360,0,0,0,0,0⟩
private def w852 : Row := ⟨0,14932857690,0,-6263009920,0,0,0⟩
private def w854 : Row := ⟨0,2867095427,0,0,0,0,0⟩
private def w1297 : Row := ⟨0,0,0,137939665,0,0,0⟩
private def w1300 : Row := ⟨0,0,0,280149151,0,0,0⟩
private def w1305 : Row := ⟨0,0,0,-1942401005,0,0,0⟩
private def w1306 : Row := ⟨0,0,0,-7134469486,0,0,0⟩
private def w1309 : Row := ⟨0,0,0,-5187798659,0,0,0⟩
private def w1323 : Row := ⟨0,0,0,611377290,4606786379,0,0⟩
private def w1324 : Row := ⟨0,0,0,6333708036,0,0,0⟩
private def w1327 : Row := ⟨0,0,0,2829914252,0,0,0⟩
private def w1330 : Row := ⟨0,0,0,-8534000324,0,0,0⟩
private def w1336 : Row := ⟨0,0,0,-69671443,0,0,0⟩
private def w1338 : Row := ⟨0,0,0,-16685173700,0,0,0⟩
private def w1341 : Row := ⟨0,0,0,0,196363646,0,0⟩
private def w1345 : Row := ⟨0,0,0,3986632579,0,0,0⟩
private def w1377 : Row := ⟨-1601183,4932977155,0,-806690942,0,0,0⟩
private def w1378 : Row := ⟨0,0,0,-267029799,0,0,0⟩
private def w1380 : Row := ⟨0,0,0,-785080133,0,0,0⟩
private def w1381 : Row := ⟨0,0,0,-245952717,0,0,0⟩
private def w1383 : Row := ⟨0,0,0,-805089759,0,0,0⟩
private def w1384 : Row := ⟨0,0,0,-263827432,0,0,0⟩
private def w1395 : Row := ⟨0,0,0,-805089759,0,0,0⟩
private def w1396 : Row := ⟨0,6200669853,0,-265428615,0,0,0⟩
private def w1398 : Row := ⟨0,0,0,-794778468,0,0,0⟩
private def w1399 : Row := ⟨0,0,0,-255651052,0,0,0⟩
private def w1401 : Row := ⟨0,0,0,-795391423,0,0,0⟩
private def w1402 : Row := ⟨0,0,0,-254129097,0,0,0⟩
private def w1431 : Row := ⟨0,0,0,3597456295,0,0,0⟩
private def w1436 : Row := ⟨0,0,0,1728948578,0,0,0⟩
private def w1439 : Row := ⟨0,0,0,-13561269423,0,0,0⟩
private def w1440 : Row := ⟨0,0,0,6416941665,0,0,0⟩
private def w1442 : Row := ⟨0,0,0,-2241353227,0,0,0⟩
private def w1445 : Row := ⟨0,0,0,2184469221,1709134831,0,0⟩
private def w1446 : Row := ⟨0,0,0,-2430732891,0,0,0⟩
private def w1448 : Row := ⟨0,0,0,-8589917953,0,0,0⟩
private def w1485 : Row := ⟨-703425082,1896516208,0,11958239,0,0,0⟩
private def w1487 : Row := ⟨0,0,0,2222953073,0,0,0⟩
private def w1490 : Row := ⟨0,0,0,-12261145500,0,0,0⟩
private def w1492 : Row := ⟨0,0,0,-11958239,11663092,0,0⟩
private def w1495 : Row := ⟨0,0,0,0,7997249,0,0⟩
private def w1496 : Row := ⟨-3535027110,2321246469,0,-10024953647,0,0,0⟩
private def w1498 : Row := ⟨0,0,0,-29854984,0,0,0⟩
private def w1499 : Row := ⟨0,0,0,10113777350,0,0,0⟩
private def w1502 : Row := ⟨0,0,0,-29923045928,0,0,0⟩
private def w1504 : Row := ⟨-180573734,4556160240,0,0,0,0,0⟩
private def w1511 : Row := ⟨0,0,0,-9798293452,0,0,0⟩
private def w1701 : Row := ⟨-1393211269,1867162443,0,0,0,0,0⟩
private def w1702 : Row := ⟨0,0,0,-4714184,0,0,0⟩
private def w1703 : Row := ⟨0,0,0,-1432398,0,0,0⟩
private def w1705 : Row := ⟨0,0,0,-8269678,0,0,0⟩
private def w1706 : Row := ⟨0,0,0,-11118918,0,0,0⟩
private def w1709 : Row := ⟨0,0,0,-9698335,0,0,0⟩
private def w1710 : Row := ⟨-3753279752,5010134630,0,-3293602,0,0,0⟩
private def w1711 : Row := ⟨-3336532798,4429299106,0,-19216069,0,0,0⟩
private def w1712 : Row := ⟨-1688095424,2225141364,0,0,0,0,0⟩
private def w1713 : Row := ⟨-1669066991,2203786824,0,-11118918,0,0,0⟩
private def w1714 : Row := ⟨-2954640345,3854058052,0,-17968013,0,0,0⟩
private def w1715 : Row := ⟨0,0,0,-1420582,0,0,0⟩
private def w1716 : Row := ⟨0,0,0,-11299519,0,0,0⟩

private def part0 (code : Nat) : Row :=
  if code < 15 then (if code < 9 then (if code < 4 then (if code < 1 then (if code == 0 then w0 else default) else (if code < 2 then (if code == 1 then w1 else default) else (if code == 2 then w2 else default))) else (if code < 5 then (if code == 4 then w4 else default) else (if code < 8 then (if code == 5 then w5 else default) else (if code == 8 then w8 else default)))) else (if code < 12 then (if code < 10 then (if code == 9 then w9 else default) else (if code < 11 then (if code == 10 then w10 else default) else (if code == 11 then w11 else default))) else (if code < 13 then (if code == 12 then w12 else default) else (if code < 14 then (if code == 13 then w13 else default) else (if code == 14 then w14 else default))))) else (if code < 32 then (if code < 29 then (if code < 27 then (if code == 15 then w15 else default) else (if code < 28 then (if code == 27 then w27 else default) else (if code == 28 then w28 else default))) else (if code < 30 then (if code == 29 then w29 else default) else (if code < 31 then (if code == 30 then w30 else default) else (if code == 31 then w31 else default)))) else (if code < 35 then (if code < 33 then (if code == 32 then w32 else default) else (if code < 34 then (if code == 33 then w33 else default) else (if code == 34 then w34 else default))) else (if code < 36 then (if code == 35 then w35 else default) else (if code < 37 then (if code == 36 then w36 else default) else (if code == 37 then w37 else default)))))

private def part38 (code : Nat) : Row :=
  if code < 81 then (if code < 45 then (if code < 41 then (if code < 39 then (if code == 38 then w38 else default) else (if code < 40 then (if code == 39 then w39 else default) else (if code == 40 then w40 else default))) else (if code < 42 then (if code == 41 then w41 else default) else (if code < 44 then (if code == 42 then w42 else default) else (if code == 44 then w44 else default)))) else (if code < 48 then (if code < 46 then (if code == 45 then w45 else default) else (if code < 47 then (if code == 46 then w46 else default) else (if code == 47 then w47 else default))) else (if code < 49 then (if code == 48 then w48 else default) else (if code < 51 then (if code == 49 then w49 else default) else (if code == 51 then w51 else default))))) else (if code < 99 then (if code < 87 then (if code < 82 then (if code == 81 then w81 else default) else (if code < 83 then (if code == 82 then w82 else default) else (if code == 83 then w83 else default))) else (if code < 88 then (if code == 87 then w87 else default) else (if code < 89 then (if code == 88 then w88 else default) else (if code == 89 then w89 else default)))) else (if code < 105 then (if code < 100 then (if code == 99 then w99 else default) else (if code < 101 then (if code == 100 then w100 else default) else (if code == 101 then w101 else default))) else (if code < 106 then (if code == 105 then w105 else default) else (if code < 107 then (if code == 106 then w106 else default) else (if code == 107 then w107 else default)))))

private def part135 (code : Nat) : Row :=
  if code < 150 then (if code < 144 then (if code < 139 then (if code < 136 then (if code == 135 then w135 else default) else (if code < 137 then (if code == 136 then w136 else default) else (if code == 137 then w137 else default))) else (if code < 140 then (if code == 139 then w139 else default) else (if code < 143 then (if code == 140 then w140 else default) else (if code == 143 then w143 else default)))) else (if code < 147 then (if code < 145 then (if code == 144 then w144 else default) else (if code < 146 then (if code == 145 then w145 else default) else (if code == 146 then w146 else default))) else (if code < 148 then (if code == 147 then w147 else default) else (if code < 149 then (if code == 148 then w148 else default) else (if code == 149 then w149 else default))))) else (if code < 196 then (if code < 190 then (if code < 152 then (if code == 150 then w150 else default) else (if code < 189 then (if code == 152 then w152 else default) else (if code == 189 then w189 else default))) else (if code < 191 then (if code == 190 then w190 else default) else (if code < 195 then (if code == 191 then w191 else default) else (if code == 195 then w195 else default)))) else (if code < 199 then (if code < 197 then (if code == 196 then w196 else default) else (if code < 198 then (if code == 197 then w197 else default) else (if code == 198 then w198 else default))) else (if code < 200 then (if code == 199 then w199 else default) else (if code < 204 then (if code == 200 then w200 else default) else (if code == 204 then w204 else default)))))

private def part206 (code : Nat) : Row :=
  if code < 420 then (if code < 215 then (if code < 209 then (if code < 207 then (if code == 206 then w206 else default) else (if code < 208 then (if code == 207 then w207 else default) else (if code == 208 then w208 else default))) else (if code < 213 then (if code == 209 then w209 else default) else (if code < 214 then (if code == 213 then w213 else default) else (if code == 214 then w214 else default)))) else (if code < 413 then (if code < 405 then (if code == 215 then w215 else default) else (if code < 407 then (if code == 405 then w405 else default) else (if code == 407 then w407 else default))) else (if code < 414 then (if code == 413 then w413 else default) else (if code < 416 then (if code == 414 then w414 else default) else (if code == 416 then w416 else default))))) else (if code < 443 then (if code < 437 then (if code < 422 then (if code == 420 then w420 else default) else (if code < 434 then (if code == 422 then w422 else default) else (if code == 434 then w434 else default))) else (if code < 440 then (if code == 437 then w437 else default) else (if code < 441 then (if code == 440 then w440 else default) else (if code == 441 then w441 else default)))) else (if code < 459 then (if code < 447 then (if code == 443 then w443 else default) else (if code < 449 then (if code == 447 then w447 else default) else (if code == 449 then w449 else default))) else (if code < 461 then (if code == 459 then w459 else default) else (if code < 462 then (if code == 461 then w461 else default) else (if code == 462 then w462 else default)))))

private def part464 (code : Nat) : Row :=
  if code < 515 then (if code < 473 then (if code < 468 then (if code < 466 then (if code == 464 then w464 else default) else (if code < 467 then (if code == 466 then w466 else default) else (if code == 467 then w467 else default))) else (if code < 470 then (if code == 468 then w468 else default) else (if code < 471 then (if code == 470 then w470 else default) else (if code == 471 then w471 else default)))) else (if code < 479 then (if code < 474 then (if code == 473 then w473 else default) else (if code < 476 then (if code == 474 then w474 else default) else (if code == 476 then w476 else default))) else (if code < 485 then (if code == 479 then w479 else default) else (if code < 513 then (if code == 485 then w485 else default) else (if code == 513 then w513 else default))))) else (if code < 521 then (if code < 518 then (if code < 516 then (if code == 515 then w515 else default) else (if code < 517 then (if code == 516 then w516 else default) else (if code == 517 then w517 else default))) else (if code < 519 then (if code == 518 then w518 else default) else (if code < 520 then (if code == 519 then w519 else default) else (if code == 520 then w520 else default)))) else (if code < 534 then (if code < 531 then (if code == 521 then w521 else default) else (if code < 533 then (if code == 531 then w531 else default) else (if code == 533 then w533 else default))) else (if code < 538 then (if code == 534 then w534 else default) else (if code < 539 then (if code == 538 then w538 else default) else (if code == 539 then w539 else default)))))

private def part567 (code : Nat) : Row :=
  if code < 623 then (if code < 579 then (if code < 576 then (if code < 569 then (if code == 567 then w567 else default) else (if code < 575 then (if code == 569 then w569 else default) else (if code == 575 then w575 else default))) else (if code < 577 then (if code == 576 then w576 else default) else (if code < 578 then (if code == 577 then w577 else default) else (if code == 578 then w578 else default)))) else (if code < 584 then (if code < 580 then (if code == 579 then w579 else default) else (if code < 582 then (if code == 580 then w580 else default) else (if code == 582 then w582 else default))) else (if code < 621 then (if code == 584 then w584 else default) else (if code < 622 then (if code == 621 then w621 else default) else (if code == 622 then w622 else default))))) else (if code < 632 then (if code < 628 then (if code < 625 then (if code == 623 then w623 else default) else (if code < 626 then (if code == 625 then w625 else default) else (if code == 626 then w626 else default))) else (if code < 630 then (if code == 628 then w628 else default) else (if code < 631 then (if code == 630 then w630 else default) else (if code == 631 then w631 else default)))) else (if code < 635 then (if code < 633 then (if code == 632 then w632 else default) else (if code < 634 then (if code == 633 then w633 else default) else (if code == 634 then w634 else default))) else (if code < 636 then (if code == 635 then w635 else default) else (if code < 638 then (if code == 636 then w636 else default) else (if code == 638 then w638 else default)))))

private def part641 (code : Nat) : Row :=
  if code < 849 then (if code < 841 then (if code < 837 then (if code < 642 then (if code == 641 then w641 else default) else (if code < 643 then (if code == 642 then w642 else default) else (if code == 643 then w643 else default))) else (if code < 838 then (if code == 837 then w837 else default) else (if code < 839 then (if code == 838 then w838 else default) else (if code == 839 then w839 else default)))) else (if code < 846 then (if code < 842 then (if code == 841 then w841 else default) else (if code < 845 then (if code == 842 then w842 else default) else (if code == 845 then w845 else default))) else (if code < 847 then (if code == 846 then w846 else default) else (if code < 848 then (if code == 847 then w847 else default) else (if code == 848 then w848 else default))))) else (if code < 1300 then (if code < 852 then (if code < 850 then (if code == 849 then w849 else default) else (if code < 851 then (if code == 850 then w850 else default) else (if code == 851 then w851 else default))) else (if code < 854 then (if code == 852 then w852 else default) else (if code < 1297 then (if code == 854 then w854 else default) else (if code == 1297 then w1297 else default)))) else (if code < 1309 then (if code < 1305 then (if code == 1300 then w1300 else default) else (if code < 1306 then (if code == 1305 then w1305 else default) else (if code == 1306 then w1306 else default))) else (if code < 1323 then (if code == 1309 then w1309 else default) else (if code < 1324 then (if code == 1323 then w1323 else default) else (if code == 1324 then w1324 else default)))))

private def part1327 (code : Nat) : Row :=
  if code < 1395 then (if code < 1377 then (if code < 1338 then (if code < 1330 then (if code == 1327 then w1327 else default) else (if code < 1336 then (if code == 1330 then w1330 else default) else (if code == 1336 then w1336 else default))) else (if code < 1341 then (if code == 1338 then w1338 else default) else (if code < 1345 then (if code == 1341 then w1341 else default) else (if code == 1345 then w1345 else default)))) else (if code < 1381 then (if code < 1378 then (if code == 1377 then w1377 else default) else (if code < 1380 then (if code == 1378 then w1378 else default) else (if code == 1380 then w1380 else default))) else (if code < 1383 then (if code == 1381 then w1381 else default) else (if code < 1384 then (if code == 1383 then w1383 else default) else (if code == 1384 then w1384 else default))))) else (if code < 1431 then (if code < 1399 then (if code < 1396 then (if code == 1395 then w1395 else default) else (if code < 1398 then (if code == 1396 then w1396 else default) else (if code == 1398 then w1398 else default))) else (if code < 1401 then (if code == 1399 then w1399 else default) else (if code < 1402 then (if code == 1401 then w1401 else default) else (if code == 1402 then w1402 else default)))) else (if code < 1440 then (if code < 1436 then (if code == 1431 then w1431 else default) else (if code < 1439 then (if code == 1436 then w1436 else default) else (if code == 1439 then w1439 else default))) else (if code < 1442 then (if code == 1440 then w1440 else default) else (if code < 1445 then (if code == 1442 then w1442 else default) else (if code == 1445 then w1445 else default)))))

private def part1446 (code : Nat) : Row :=
  if code < 1511 then (if code < 1495 then (if code < 1487 then (if code < 1448 then (if code == 1446 then w1446 else default) else (if code < 1485 then (if code == 1448 then w1448 else default) else (if code == 1485 then w1485 else default))) else (if code < 1490 then (if code == 1487 then w1487 else default) else (if code < 1492 then (if code == 1490 then w1490 else default) else (if code == 1492 then w1492 else default)))) else (if code < 1499 then (if code < 1496 then (if code == 1495 then w1495 else default) else (if code < 1498 then (if code == 1496 then w1496 else default) else (if code == 1498 then w1498 else default))) else (if code < 1502 then (if code == 1499 then w1499 else default) else (if code < 1504 then (if code == 1502 then w1502 else default) else (if code == 1504 then w1504 else default))))) else (if code < 1709 then (if code < 1703 then (if code < 1701 then (if code == 1511 then w1511 else default) else (if code < 1702 then (if code == 1701 then w1701 else default) else (if code == 1702 then w1702 else default))) else (if code < 1705 then (if code == 1703 then w1703 else default) else (if code < 1706 then (if code == 1705 then w1705 else default) else (if code == 1706 then w1706 else default)))) else (if code < 1712 then (if code < 1710 then (if code == 1709 then w1709 else default) else (if code < 1711 then (if code == 1710 then w1710 else default) else (if code == 1711 then w1711 else default))) else (if code < 1713 then (if code == 1712 then w1712 else default) else (if code < 1714 then (if code == 1713 then w1713 else default) else (if code == 1714 then w1714 else default)))))

private def part1715 (code : Nat) : Row :=
  if code < 1716 then (if code == 1715 then w1715 else default) else (if code == 1716 then w1716 else default)

def weights (code : Nat) : Row :=
  if code < 567 then (if code < 135 then (if code < 38 then (part0 code) else (part38 code)) else (if code < 206 then (part135 code) else (if code < 464 then (part206 code) else (part464 code)))) else (if code < 1327 then (if code < 641 then (part567 code) else (part641 code)) else (if code < 1446 then (part1327 code) else (if code < 1715 then (part1446 code) else (part1715 code))))

end CH.CompromiseGeneric.Cases.n42_d14_h17_rpooled
