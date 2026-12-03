import checkpoints.compromise_generic_20261201.cg_MomentScore

namespace CH.CompromiseGeneric.Cases.n47_d16_h17_rpooled
open BudgetTable Four

def shape : Shape := ⟨16,17,13,13,false⟩

private def w0 : Row := ⟨0,2431464457,0,-3813865453,0,643915306,0⟩
private def w1 : Row := ⟨0,0,0,-6584884626,0,1075851112,0⟩
private def w2 : Row := ⟨0,0,0,-4873705482,0,3158425703,0⟩
private def w4 : Row := ⟨0,0,0,-6807676215,3840419534,0,0⟩
private def w5 : Row := ⟨0,0,0,-9273525555,0,0,0⟩
private def w8 : Row := ⟨0,0,0,-6877172526,0,540884516,0⟩
private def w9 : Row := ⟨0,778989227,0,0,0,880536863,0⟩
private def w10 : Row := ⟨0,2092227828,0,-350818469,0,0,0⟩
private def w11 : Row := ⟨4819775991,89175332,0,3581443524,0,0,0⟩
private def w12 : Row := ⟨0,0,0,0,0,894638698,0⟩
private def w13 : Row := ⟨-7444903870,0,0,62497729,0,0,0⟩
private def w14 : Row := ⟨0,0,0,0,0,610339806,0⟩
private def w15 : Row := ⟨0,0,0,-7536539776,0,1573107931,0⟩
private def w17 : Row := ⟨0,0,0,-6458976919,0,1666509155,0⟩
private def w27 : Row := ⟨1302613483,4014585035,0,-2808379182,2508941788,0,0⟩
private def w28 : Row := ⟨2933503718,3627152301,0,943983947,0,0,0⟩
private def w29 : Row := ⟨0,0,0,-9476134412,0,135427216,0⟩
private def w30 : Row := ⟨0,0,0,-1005951640,444355470,263714679,0⟩
private def w31 : Row := ⟨-38331394,0,0,-5132355617,0,0,0⟩
private def w32 : Row := ⟨0,0,0,-12805283103,0,1639027948,0⟩
private def w33 : Row := ⟨0,0,0,0,0,3119557335,0⟩
private def w34 : Row := ⟨0,200219664,0,-3081443871,7266665784,0,0⟩
private def w35 : Row := ⟨0,0,0,-2556697432,0,1506128323,0⟩
private def w36 : Row := ⟨2473833488,0,0,-641802264,0,1222957522,0⟩
private def w37 : Row := ⟨-1661216700,-494344821,0,-7507251535,856542011,0,0⟩
private def w38 : Row := ⟨0,0,0,-11370969805,0,0,0⟩
private def w39 : Row := ⟨0,0,0,0,0,265796580,0⟩
private def w40 : Row := ⟨0,2080678575,0,-8058824429,0,0,0⟩
private def w41 : Row := ⟨0,0,0,-10165446858,0,795937391,0⟩
private def w42 : Row := ⟨0,0,0,-7747839238,0,1425182798,0⟩
private def w44 : Row := ⟨0,0,0,-12560873110,0,0,0⟩
private def w45 : Row := ⟨0,0,0,0,0,2639370851,0⟩
private def w46 : Row := ⟨0,0,0,0,0,50130980,0⟩
private def w47 : Row := ⟨0,0,0,-8412374955,0,0,0⟩
private def w48 : Row := ⟨606056362,12031705618,0,-8798672500,0,3203145294,0⟩
private def w49 : Row := ⟨0,0,0,-4888764968,0,0,0⟩
private def w51 : Row := ⟨0,0,0,-1177552041,0,2245162829,0⟩
private def w52 : Row := ⟨-4515109912,0,0,0,0,0,0⟩
private def w53 : Row := ⟨0,0,0,-13890505785,0,0,0⟩
private def w81 : Row := ⟨350130672,2746987388,0,-6085797274,0,1968687806,0⟩
private def w82 : Row := ⟨-3419037468,5393445604,0,0,0,0,0⟩
private def w83 : Row := ⟨0,0,0,-5710255460,0,1622448688,0⟩
private def w87 : Row := ⟨0,0,0,-11485306106,0,1792740069,0⟩
private def w88 : Row := ⟨2287797758,-850208499,0,-13245233120,0,0,0⟩
private def w89 : Row := ⟨0,0,0,-12373756532,0,0,0⟩
private def w99 : Row := ⟨0,6125288386,0,-3872728210,0,1361093931,0⟩
private def w100 : Row := ⟨-476786325,8639553580,0,0,0,0,0⟩
private def w101 : Row := ⟨0,0,0,-3293342915,0,1521863841,0⟩
private def w105 : Row := ⟨-69161108,0,0,-105996030,0,472491110,0⟩
private def w106 : Row := ⟨0,2906343510,0,-1616194060,0,0,0⟩
private def w107 : Row := ⟨0,0,0,-9907353744,0,943972914,0⟩
private def w135 : Row := ⟨0,0,0,-5824814477,1637076836,0,0⟩
private def w136 : Row := ⟨1793346441,2000468035,0,134611022,0,262366394,0⟩
private def w137 : Row := ⟨0,261422546,0,-7507460422,0,1582928951,0⟩
private def w139 : Row := ⟨0,0,0,0,0,3300148531,0⟩
private def w140 : Row := ⟨-2540499335,-2313210980,0,-14392437925,0,0,0⟩
private def w143 : Row := ⟨0,0,0,0,0,2257161613,0⟩
private def w144 : Row := ⟨0,596671487,0,-831531247,2854523530,0,0⟩
private def w145 : Row := ⟨0,1983449390,0,-161108761,0,0,0⟩
private def w147 : Row := ⟨-1446564383,0,0,-689153341,0,0,0⟩
private def w148 : Row := ⟨-72337093,1341643578,0,0,0,4279505813,0⟩
private def w149 : Row := ⟨0,856351087,0,-7407011069,0,0,0⟩
private def w150 : Row := ⟨6859242074,4106561713,0,-9220825136,1444309891,0,0⟩
private def w152 : Row := ⟨-4100988629,2168908639,0,-5611314544,0,0,0⟩
private def w189 : Row := ⟨0,916696843,0,-12020424214,0,0,0⟩
private def w190 : Row := ⟨-1645973863,19395053754,0,-18418663970,0,0,0⟩
private def w191 : Row := ⟨-4606501117,1042877526,0,-7104674073,0,903159932,0⟩
private def w195 : Row := ⟨-1510168941,0,0,-4705569699,600141529,0,0⟩
private def w196 : Row := ⟨0,5118792374,0,-7224692934,0,0,0⟩
private def w197 : Row := ⟨0,2215037858,0,-20136383929,0,0,0⟩
private def w198 : Row := ⟨-3032422086,4482668640,0,-3040990030,4750046624,0,0⟩
private def w199 : Row := ⟨-8070980853,-59033457,0,-8454894933,0,0,0⟩
private def w200 : Row := ⟨0,103684929,0,-15456050297,413092188,0,0⟩
private def w204 : Row := ⟨423252983,-1150697469,0,-15696235073,0,0,0⟩
private def w206 : Row := ⟨-185415923,0,0,-24240764726,0,0,0⟩
private def w207 : Row := ⟨-1339357496,6775194161,0,0,0,0,0⟩
private def w208 : Row := ⟨3222127287,12961255630,0,-4540792850,0,0,0⟩
private def w209 : Row := ⟨0,105163969,0,-5022524445,0,471534366,0⟩
private def w214 : Row := ⟨1159747827,7484594900,0,-2923537116,781316852,606528713,0⟩
private def w215 : Row := ⟨3599471485,0,0,-14360701449,0,361349103,0⟩
private def w405 : Row := ⟨0,0,0,-8527460607,0,1380110248,0⟩
private def w407 : Row := ⟨-737698600,2171283811,0,-8946187169,299547397,526460976,0⟩
private def w413 : Row := ⟨0,0,0,-15430620387,0,0,0⟩
private def w414 : Row := ⟨-2162782247,0,0,0,0,273547291,0⟩
private def w416 : Row := ⟨0,1429659797,0,-2501656575,0,0,0⟩
private def w420 : Row := ⟨-488910311,1856310917,0,-5940357734,0,0,0⟩
private def w422 : Row := ⟨807603282,0,0,-5197054460,0,0,0⟩
private def w432 : Row := ⟨0,0,0,1040356515,2309231967,0,0⟩
private def w437 : Row := ⟨0,0,0,-2650802617,0,0,0⟩
private def w440 : Row := ⟨0,0,0,0,3359342038,0,0⟩
private def w441 : Row := ⟨0,0,0,5198280262,0,0,0⟩
private def w442 : Row := ⟨0,0,0,-128992245,0,0,0⟩
private def w443 : Row := ⟨0,0,0,-6002595735,0,0,0⟩
private def w446 : Row := ⟨0,0,0,-1575065251,0,0,0⟩
private def w447 : Row := ⟨0,0,0,-1739646539,2952481218,0,0⟩
private def w449 : Row := ⟨0,0,0,-8516842887,0,0,0⟩
private def w459 : Row := ⟨34686293,913858622,0,-3779430863,5580233168,0,0⟩
private def w460 : Row := ⟨0,0,0,-3862984782,0,0,0⟩
private def w461 : Row := ⟨0,0,0,-6448568317,1354546733,0,0⟩
private def w462 : Row := ⟨0,0,0,4480717394,6159247460,0,0⟩
private def w463 : Row := ⟨0,0,0,0,2220549866,0,0⟩
private def w464 : Row := ⟨0,0,0,-9284055560,0,0,0⟩
private def w465 : Row := ⟨0,0,0,-6959542458,5865792139,0,0⟩
private def w466 : Row := ⟨0,0,0,-5992399778,0,0,0⟩
private def w467 : Row := ⟨0,0,0,-14799385713,0,0,0⟩
private def w469 : Row := ⟨0,0,0,-4858587570,0,0,0⟩
private def w470 : Row := ⟨797090931,2593314798,0,-5238597508,0,0,0⟩
private def w472 : Row := ⟨0,0,0,-5497557296,0,0,0⟩
private def w473 : Row := ⟨0,0,0,0,2593479496,0,0⟩
private def w474 : Row := ⟨0,0,0,-1414635786,0,0,0⟩
private def w476 : Row := ⟨0,0,0,-8887640744,1056551704,0,0⟩
private def w477 : Row := ⟨0,0,0,968109062,0,0,0⟩
private def w479 : Row := ⟨0,0,0,-6379926656,2327691035,0,0⟩
private def w484 : Row := ⟨0,0,0,-3870556972,0,0,0⟩
private def w485 : Row := ⟨0,0,0,-7458138367,0,0,0⟩
private def w513 : Row := ⟨0,0,0,145547432,2762219716,0,0⟩
private def w514 : Row := ⟨0,0,0,0,9417165439,0,0⟩
private def w515 : Row := ⟨0,0,0,-5319830396,6710128640,0,0⟩
private def w518 : Row := ⟨0,0,0,-13394557162,0,0,0⟩
private def w519 : Row := ⟨0,0,0,-5056251732,0,0,0⟩
private def w520 : Row := ⟨0,0,0,-10898807364,0,0,0⟩
private def w521 : Row := ⟨0,0,0,-12793423657,1156960996,0,0⟩
private def w531 : Row := ⟨0,0,0,1973935687,228204656,0,0⟩
private def w533 : Row := ⟨0,0,0,-6594621134,0,0,0⟩
private def w534 : Row := ⟨0,0,0,790696573,0,0,0⟩
private def w535 : Row := ⟨0,0,0,263232292,0,0,0⟩
private def w537 : Row := ⟨0,0,0,-185020689,0,0,0⟩
private def w538 : Row := ⟨0,0,0,-4926039127,1756942791,0,0⟩
private def w539 : Row := ⟨0,0,0,-11862356544,0,0,0⟩
private def w567 : Row := ⟨-96279535,-21428461,0,0,0,0,0⟩
private def w568 : Row := ⟨0,0,0,-3434253394,0,0,0⟩
private def w569 : Row := ⟨0,0,0,-7874417416,134333018,0,0⟩
private def w571 : Row := ⟨0,0,0,-3538428068,0,0,0⟩
private def w572 : Row := ⟨0,0,0,-9590958101,0,0,0⟩
private def w575 : Row := ⟨0,0,0,-10026172713,1038435970,0,0⟩
private def w576 : Row := ⟨0,6932451326,0,5295052762,425178049,0,0⟩
private def w577 : Row := ⟨-582929623,0,0,-3068609024,935720534,0,0⟩
private def w578 : Row := ⟨-1780935027,581342842,0,-1851378882,0,0,0⟩
private def w579 : Row := ⟨3837673164,10020874632,0,-12544029,0,0,0⟩
private def w580 : Row := ⟨0,-1088704078,0,754533740,6484954872,0,0⟩
private def w581 : Row := ⟨0,0,0,2991882611,6591093429,0,0⟩
private def w582 : Row := ⟨0,0,0,-8172913073,0,0,0⟩
private def w584 : Row := ⟨0,0,0,-2411460442,0,0,0⟩
private def w621 : Row := ⟨-2713980250,786494681,0,0,0,0,0⟩
private def w622 : Row := ⟨-3187647439,0,0,4236758581,0,0,0⟩
private def w623 : Row := ⟨0,0,0,1803773614,6444812134,0,0⟩
private def w624 : Row := ⟨0,0,0,2396476892,0,0,0⟩
private def w625 : Row := ⟨796245813,0,0,3597865097,0,0,0⟩
private def w626 : Row := ⟨0,0,0,-6592841321,0,0,0⟩
private def w627 : Row := ⟨0,0,0,-1984181081,0,0,0⟩
private def w628 : Row := ⟨-581035216,7914218527,0,-2270812225,0,0,0⟩
private def w629 : Row := ⟨0,0,0,-2394485923,2800729466,0,0⟩
private def w630 : Row := ⟨-2008919739,286220740,0,-5178818460,0,0,0⟩
private def w631 : Row := ⟨-1050246311,215409984,0,-9478573214,5406342282,0,0⟩
private def w632 : Row := ⟨0,0,0,-10957461786,0,0,0⟩
private def w633 : Row := ⟨-3473590120,-1097764775,0,-3561038070,3802646176,0,0⟩
private def w634 : Row := ⟨-4758560553,0,0,-4479982881,0,0,0⟩
private def w635 : Row := ⟨0,0,0,-10418785468,3091051619,0,0⟩
private def w636 : Row := ⟨0,0,0,-6928090117,0,0,0⟩
private def w638 : Row := ⟨0,0,0,-20265281500,0,0,0⟩
private def w639 : Row := ⟨0,6306317531,0,0,0,0,0⟩
private def w640 : Row := ⟨0,11644767768,0,0,0,0,0⟩
private def w641 : Row := ⟨0,0,0,-11422364608,0,0,0⟩
private def w642 : Row := ⟨-2822504716,0,0,234637703,0,0,0⟩
private def w643 : Row := ⟨0,1083630428,0,-3815426794,0,0,0⟩
private def w645 : Row := ⟨0,24665253,0,0,0,0,0⟩
private def w646 : Row := ⟨0,1938238824,0,0,5163943892,0,0⟩
private def w647 : Row := ⟨0,0,0,-2146157825,2040631477,0,0⟩
private def w837 : Row := ⟨0,0,0,-165972369,8483879391,0,0⟩
private def w838 : Row := ⟨-11123244663,1583178566,0,9219442504,2776919102,0,0⟩
private def w839 : Row := ⟨0,1374922437,0,0,0,0,0⟩
private def w841 : Row := ⟨0,0,0,16665077135,0,0,0⟩
private def w842 : Row := ⟨-2830380859,2251874778,0,-8633136057,0,0,0⟩
private def w845 : Row := ⟨0,0,0,-11787272774,0,0,0⟩
private def w846 : Row := ⟨-6172675151,0,0,5501609242,3070247002,0,0⟩
private def w847 : Row := ⟨-5141977785,-1059333336,0,6207750097,0,0,0⟩
private def w848 : Row := ⟨-400198462,498540998,0,0,0,0,0⟩
private def w849 : Row := ⟨-7825611647,11589683987,0,0,1615962894,0,0⟩
private def w850 : Row := ⟨0,0,0,-2431377341,0,0,0⟩
private def w851 : Row := ⟨-4893771914,1716457804,0,-7606765741,0,0,0⟩
private def w852 : Row := ⟨0,13210219824,0,-9703817777,0,0,0⟩
private def w854 : Row := ⟨0,4793986546,0,-11613144096,0,0,0⟩
private def w1296 : Row := ⟨0,0,0,514136019,0,0,0⟩
private def w1297 : Row := ⟨0,0,0,0,2211770787,0,0⟩
private def w1300 : Row := ⟨0,0,0,1005046957,0,0,0⟩
private def w1306 : Row := ⟨0,0,0,-3984007875,0,0,0⟩
private def w1309 : Row := ⟨0,0,0,-2519990695,0,0,0⟩
private def w1323 : Row := ⟨0,0,0,-2100233497,0,0,0⟩
private def w1324 : Row := ⟨0,0,0,174712026,0,0,0⟩
private def w1326 : Row := ⟨0,0,0,3145501370,0,0,0⟩
private def w1327 : Row := ⟨0,0,0,2743244367,0,0,0⟩
private def w1329 : Row := ⟨0,0,0,-2896704613,0,0,0⟩
private def w1330 : Row := ⟨0,0,0,-3916166793,0,0,0⟩
private def w1332 : Row := ⟨0,0,0,125907761,0,0,0⟩
private def w1333 : Row := ⟨0,0,0,-1991478732,0,0,0⟩
private def w1335 : Row := ⟨0,0,0,-691988107,0,0,0⟩
private def w1336 : Row := ⟨0,0,0,-5561105116,0,0,0⟩
private def w1338 : Row := ⟨0,0,0,-9262348488,0,0,0⟩
private def w1344 : Row := ⟨0,0,0,4853903904,0,0,0⟩
private def w1345 : Row := ⟨0,0,0,2140689311,0,0,0⟩
private def w1348 : Row := ⟨0,0,0,-6476733310,420739448,0,0⟩
private def w1377 : Row := ⟨-1152675043,1623538016,0,-2075952032,0,0,0⟩
private def w1378 : Row := ⟨0,0,0,-1140570162,0,0,0⟩
private def w1381 : Row := ⟨0,0,0,-1016136381,0,0,0⟩
private def w1383 : Row := ⟨0,0,0,-5715718366,0,0,0⟩
private def w1384 : Row := ⟨0,0,0,-2026206654,0,0,0⟩
private def w1395 : Row := ⟨0,0,0,-413274721,130016880,0,0⟩
private def w1396 : Row := ⟨560499906,2958798067,0,-171992767,0,0,0⟩
private def w1398 : Row := ⟨0,0,0,-2891434191,0,0,0⟩
private def w1399 : Row := ⟨0,0,0,-2148748225,0,0,0⟩
private def w1401 : Row := ⟨0,0,0,-2011472359,0,0,0⟩
private def w1402 : Row := ⟨0,0,0,-559325462,0,0,0⟩
private def w1431 : Row := ⟨0,0,0,840684372,0,0,0⟩
private def w1433 : Row := ⟨0,0,0,-3550272883,0,0,0⟩
private def w1436 : Row := ⟨0,0,0,-2561243690,0,0,0⟩
private def w1439 : Row := ⟨0,0,0,-11406526221,0,0,0⟩
private def w1440 : Row := ⟨0,0,0,7112303514,0,0,0⟩
private def w1441 : Row := ⟨0,0,0,276280080,0,0,0⟩
private def w1442 : Row := ⟨0,0,0,-8977204507,0,0,0⟩
private def w1445 : Row := ⟨0,0,0,37229390,0,0,0⟩
private def w1446 : Row := ⟨0,0,0,-9055270907,0,0,0⟩
private def w1448 : Row := ⟨0,0,0,-8122511217,0,0,0⟩
private def w1485 : Row := ⟨-4434688918,1160683120,0,-168715163,0,0,0⟩
private def w1487 : Row := ⟨0,0,0,-2758644161,0,0,0⟩
private def w1488 : Row := ⟨0,0,0,1929790630,0,0,0⟩
private def w1489 : Row := ⟨0,0,0,3573783330,0,0,0⟩
private def w1490 : Row := ⟨0,0,0,-2212083776,0,0,0⟩
private def w1492 : Row := ⟨0,0,0,-1526444571,0,0,0⟩
private def w1493 : Row := ⟨0,0,0,-9886952652,0,0,0⟩
private def w1494 : Row := ⟨0,0,0,424247782,250444892,0,0⟩
private def w1495 : Row := ⟨0,0,0,-2624468048,0,0,0⟩
private def w1496 : Row := ⟨-1589630207,-2497812398,0,-10933904146,0,0,0⟩
private def w1498 : Row := ⟨0,0,0,-1774307101,0,0,0⟩
private def w1499 : Row := ⟨0,0,0,5729393013,0,0,0⟩
private def w1502 : Row := ⟨0,0,0,-30017202234,0,0,0⟩
private def w1504 : Row := ⟨0,5830088374,0,0,0,0,0⟩
private def w1505 : Row := ⟨0,0,0,-1664634934,0,0,0⟩
private def w1506 : Row := ⟨0,0,0,-1146943138,3105276500,0,0⟩
private def w1507 : Row := ⟨0,0,0,0,655447491,0,0⟩
private def w1510 : Row := ⟨0,0,0,0,2075626495,0,0⟩
private def w1511 : Row := ⟨0,0,0,-6153726077,0,0,0⟩
private def w1701 : Row := ⟨-2454503419,0,0,0,292940720,0,0⟩
private def w1702 : Row := ⟨0,0,0,0,63892810,0,0⟩
private def w1705 : Row := ⟨0,0,0,0,2470132172,0,0⟩
private def w1706 : Row := ⟨0,0,0,-3377472278,0,0,0⟩
private def w1709 : Row := ⟨0,0,0,-1972394817,0,0,0⟩
private def w1710 : Row := ⟨-8824156868,0,0,0,0,0,0⟩
private def w1711 : Row := ⟨-2907902291,3316494672,0,-1414945963,0,0,0⟩
private def w1712 : Row := ⟨-1243694618,1935676469,0,-302379307,0,0,0⟩
private def w1713 : Row := ⟨-3656949121,0,0,-1606827530,0,0,0⟩
private def w1714 : Row := ⟨-1366461509,0,0,-1098376178,0,0,0⟩
private def w1715 : Row := ⟨0,0,0,-171248447,0,0,0⟩
private def w1716 : Row := ⟨0,0,0,-2464176491,0,0,0⟩
private def w1718 : Row := ⟨0,0,0,-753802993,0,0,0⟩

private def part0 (code : Nat) : Row :=
  if code < 15 then (if code < 9 then (if code < 4 then (if code < 1 then (if code == 0 then w0 else default) else (if code < 2 then (if code == 1 then w1 else default) else (if code == 2 then w2 else default))) else (if code < 5 then (if code == 4 then w4 else default) else (if code < 8 then (if code == 5 then w5 else default) else (if code == 8 then w8 else default)))) else (if code < 12 then (if code < 10 then (if code == 9 then w9 else default) else (if code < 11 then (if code == 10 then w10 else default) else (if code == 11 then w11 else default))) else (if code < 13 then (if code == 12 then w12 else default) else (if code < 14 then (if code == 13 then w13 else default) else (if code == 14 then w14 else default))))) else (if code < 31 then (if code < 28 then (if code < 17 then (if code == 15 then w15 else default) else (if code < 27 then (if code == 17 then w17 else default) else (if code == 27 then w27 else default))) else (if code < 29 then (if code == 28 then w28 else default) else (if code < 30 then (if code == 29 then w29 else default) else (if code == 30 then w30 else default)))) else (if code < 34 then (if code < 32 then (if code == 31 then w31 else default) else (if code < 33 then (if code == 32 then w32 else default) else (if code == 33 then w33 else default))) else (if code < 35 then (if code == 34 then w34 else default) else (if code < 36 then (if code == 35 then w35 else default) else (if code == 36 then w36 else default)))))

private def part37 (code : Nat) : Row :=
  if code < 51 then (if code < 44 then (if code < 40 then (if code < 38 then (if code == 37 then w37 else default) else (if code < 39 then (if code == 38 then w38 else default) else (if code == 39 then w39 else default))) else (if code < 41 then (if code == 40 then w40 else default) else (if code < 42 then (if code == 41 then w41 else default) else (if code == 42 then w42 else default)))) else (if code < 47 then (if code < 45 then (if code == 44 then w44 else default) else (if code < 46 then (if code == 45 then w45 else default) else (if code == 46 then w46 else default))) else (if code < 48 then (if code == 47 then w47 else default) else (if code < 49 then (if code == 48 then w48 else default) else (if code == 49 then w49 else default))))) else (if code < 87 then (if code < 81 then (if code < 52 then (if code == 51 then w51 else default) else (if code < 53 then (if code == 52 then w52 else default) else (if code == 53 then w53 else default))) else (if code < 82 then (if code == 81 then w81 else default) else (if code < 83 then (if code == 82 then w82 else default) else (if code == 83 then w83 else default)))) else (if code < 99 then (if code < 88 then (if code == 87 then w87 else default) else (if code < 89 then (if code == 88 then w88 else default) else (if code == 89 then w89 else default))) else (if code < 100 then (if code == 99 then w99 else default) else (if code < 101 then (if code == 100 then w100 else default) else (if code == 101 then w101 else default)))))

private def part105 (code : Nat) : Row :=
  if code < 148 then (if code < 139 then (if code < 135 then (if code < 106 then (if code == 105 then w105 else default) else (if code < 107 then (if code == 106 then w106 else default) else (if code == 107 then w107 else default))) else (if code < 136 then (if code == 135 then w135 else default) else (if code < 137 then (if code == 136 then w136 else default) else (if code == 137 then w137 else default)))) else (if code < 144 then (if code < 140 then (if code == 139 then w139 else default) else (if code < 143 then (if code == 140 then w140 else default) else (if code == 143 then w143 else default))) else (if code < 145 then (if code == 144 then w144 else default) else (if code < 147 then (if code == 145 then w145 else default) else (if code == 147 then w147 else default))))) else (if code < 191 then (if code < 152 then (if code < 149 then (if code == 148 then w148 else default) else (if code < 150 then (if code == 149 then w149 else default) else (if code == 150 then w150 else default))) else (if code < 189 then (if code == 152 then w152 else default) else (if code < 190 then (if code == 189 then w189 else default) else (if code == 190 then w190 else default)))) else (if code < 197 then (if code < 195 then (if code == 191 then w191 else default) else (if code < 196 then (if code == 195 then w195 else default) else (if code == 196 then w196 else default))) else (if code < 198 then (if code == 197 then w197 else default) else (if code < 199 then (if code == 198 then w198 else default) else (if code == 199 then w199 else default)))))

private def part200 (code : Nat) : Row :=
  if code < 416 then (if code < 214 then (if code < 207 then (if code < 204 then (if code == 200 then w200 else default) else (if code < 206 then (if code == 204 then w204 else default) else (if code == 206 then w206 else default))) else (if code < 208 then (if code == 207 then w207 else default) else (if code < 209 then (if code == 208 then w208 else default) else (if code == 209 then w209 else default)))) else (if code < 407 then (if code < 215 then (if code == 214 then w214 else default) else (if code < 405 then (if code == 215 then w215 else default) else (if code == 405 then w405 else default))) else (if code < 413 then (if code == 407 then w407 else default) else (if code < 414 then (if code == 413 then w413 else default) else (if code == 414 then w414 else default))))) else (if code < 441 then (if code < 432 then (if code < 420 then (if code == 416 then w416 else default) else (if code < 422 then (if code == 420 then w420 else default) else (if code == 422 then w422 else default))) else (if code < 437 then (if code == 432 then w432 else default) else (if code < 440 then (if code == 437 then w437 else default) else (if code == 440 then w440 else default)))) else (if code < 446 then (if code < 442 then (if code == 441 then w441 else default) else (if code < 443 then (if code == 442 then w442 else default) else (if code == 443 then w443 else default))) else (if code < 447 then (if code == 446 then w446 else default) else (if code < 449 then (if code == 447 then w447 else default) else (if code == 449 then w449 else default)))))

private def part459 (code : Nat) : Row :=
  if code < 473 then (if code < 465 then (if code < 462 then (if code < 460 then (if code == 459 then w459 else default) else (if code < 461 then (if code == 460 then w460 else default) else (if code == 461 then w461 else default))) else (if code < 463 then (if code == 462 then w462 else default) else (if code < 464 then (if code == 463 then w463 else default) else (if code == 464 then w464 else default)))) else (if code < 469 then (if code < 466 then (if code == 465 then w465 else default) else (if code < 467 then (if code == 466 then w466 else default) else (if code == 467 then w467 else default))) else (if code < 470 then (if code == 469 then w469 else default) else (if code < 472 then (if code == 470 then w470 else default) else (if code == 472 then w472 else default))))) else (if code < 485 then (if code < 477 then (if code < 474 then (if code == 473 then w473 else default) else (if code < 476 then (if code == 474 then w474 else default) else (if code == 476 then w476 else default))) else (if code < 479 then (if code == 477 then w477 else default) else (if code < 484 then (if code == 479 then w479 else default) else (if code == 484 then w484 else default)))) else (if code < 515 then (if code < 513 then (if code == 485 then w485 else default) else (if code < 514 then (if code == 513 then w513 else default) else (if code == 514 then w514 else default))) else (if code < 518 then (if code == 515 then w515 else default) else (if code < 519 then (if code == 518 then w518 else default) else (if code == 519 then w519 else default)))))

private def part520 (code : Nat) : Row :=
  if code < 571 then (if code < 537 then (if code < 533 then (if code < 521 then (if code == 520 then w520 else default) else (if code < 531 then (if code == 521 then w521 else default) else (if code == 531 then w531 else default))) else (if code < 534 then (if code == 533 then w533 else default) else (if code < 535 then (if code == 534 then w534 else default) else (if code == 535 then w535 else default)))) else (if code < 567 then (if code < 538 then (if code == 537 then w537 else default) else (if code < 539 then (if code == 538 then w538 else default) else (if code == 539 then w539 else default))) else (if code < 568 then (if code == 567 then w567 else default) else (if code < 569 then (if code == 568 then w568 else default) else (if code == 569 then w569 else default))))) else (if code < 579 then (if code < 576 then (if code < 572 then (if code == 571 then w571 else default) else (if code < 575 then (if code == 572 then w572 else default) else (if code == 575 then w575 else default))) else (if code < 577 then (if code == 576 then w576 else default) else (if code < 578 then (if code == 577 then w577 else default) else (if code == 578 then w578 else default)))) else (if code < 582 then (if code < 580 then (if code == 579 then w579 else default) else (if code < 581 then (if code == 580 then w580 else default) else (if code == 581 then w581 else default))) else (if code < 584 then (if code == 582 then w582 else default) else (if code < 621 then (if code == 584 then w584 else default) else (if code == 621 then w621 else default)))))

private def part622 (code : Nat) : Row :=
  if code < 634 then (if code < 628 then (if code < 625 then (if code < 623 then (if code == 622 then w622 else default) else (if code < 624 then (if code == 623 then w623 else default) else (if code == 624 then w624 else default))) else (if code < 626 then (if code == 625 then w625 else default) else (if code < 627 then (if code == 626 then w626 else default) else (if code == 627 then w627 else default)))) else (if code < 631 then (if code < 629 then (if code == 628 then w628 else default) else (if code < 630 then (if code == 629 then w629 else default) else (if code == 630 then w630 else default))) else (if code < 632 then (if code == 631 then w631 else default) else (if code < 633 then (if code == 632 then w632 else default) else (if code == 633 then w633 else default))))) else (if code < 641 then (if code < 638 then (if code < 635 then (if code == 634 then w634 else default) else (if code < 636 then (if code == 635 then w635 else default) else (if code == 636 then w636 else default))) else (if code < 639 then (if code == 638 then w638 else default) else (if code < 640 then (if code == 639 then w639 else default) else (if code == 640 then w640 else default)))) else (if code < 645 then (if code < 642 then (if code == 641 then w641 else default) else (if code < 643 then (if code == 642 then w642 else default) else (if code == 643 then w643 else default))) else (if code < 646 then (if code == 645 then w645 else default) else (if code < 647 then (if code == 646 then w646 else default) else (if code == 647 then w647 else default)))))

private def part837 (code : Nat) : Row :=
  if code < 852 then (if code < 846 then (if code < 841 then (if code < 838 then (if code == 837 then w837 else default) else (if code < 839 then (if code == 838 then w838 else default) else (if code == 839 then w839 else default))) else (if code < 842 then (if code == 841 then w841 else default) else (if code < 845 then (if code == 842 then w842 else default) else (if code == 845 then w845 else default)))) else (if code < 849 then (if code < 847 then (if code == 846 then w846 else default) else (if code < 848 then (if code == 847 then w847 else default) else (if code == 848 then w848 else default))) else (if code < 850 then (if code == 849 then w849 else default) else (if code < 851 then (if code == 850 then w850 else default) else (if code == 851 then w851 else default))))) else (if code < 1309 then (if code < 1297 then (if code < 854 then (if code == 852 then w852 else default) else (if code < 1296 then (if code == 854 then w854 else default) else (if code == 1296 then w1296 else default))) else (if code < 1300 then (if code == 1297 then w1297 else default) else (if code < 1306 then (if code == 1300 then w1300 else default) else (if code == 1306 then w1306 else default)))) else (if code < 1326 then (if code < 1323 then (if code == 1309 then w1309 else default) else (if code < 1324 then (if code == 1323 then w1323 else default) else (if code == 1324 then w1324 else default))) else (if code < 1327 then (if code == 1326 then w1326 else default) else (if code < 1329 then (if code == 1327 then w1327 else default) else (if code == 1329 then w1329 else default)))))

private def part1330 (code : Nat) : Row :=
  if code < 1383 then (if code < 1344 then (if code < 1335 then (if code < 1332 then (if code == 1330 then w1330 else default) else (if code < 1333 then (if code == 1332 then w1332 else default) else (if code == 1333 then w1333 else default))) else (if code < 1336 then (if code == 1335 then w1335 else default) else (if code < 1338 then (if code == 1336 then w1336 else default) else (if code == 1338 then w1338 else default)))) else (if code < 1377 then (if code < 1345 then (if code == 1344 then w1344 else default) else (if code < 1348 then (if code == 1345 then w1345 else default) else (if code == 1348 then w1348 else default))) else (if code < 1378 then (if code == 1377 then w1377 else default) else (if code < 1381 then (if code == 1378 then w1378 else default) else (if code == 1381 then w1381 else default))))) else (if code < 1401 then (if code < 1396 then (if code < 1384 then (if code == 1383 then w1383 else default) else (if code < 1395 then (if code == 1384 then w1384 else default) else (if code == 1395 then w1395 else default))) else (if code < 1398 then (if code == 1396 then w1396 else default) else (if code < 1399 then (if code == 1398 then w1398 else default) else (if code == 1399 then w1399 else default)))) else (if code < 1433 then (if code < 1402 then (if code == 1401 then w1401 else default) else (if code < 1431 then (if code == 1402 then w1402 else default) else (if code == 1431 then w1431 else default))) else (if code < 1436 then (if code == 1433 then w1433 else default) else (if code < 1439 then (if code == 1436 then w1436 else default) else (if code == 1439 then w1439 else default)))))

private def part1440 (code : Nat) : Row :=
  if code < 1493 then (if code < 1485 then (if code < 1445 then (if code < 1441 then (if code == 1440 then w1440 else default) else (if code < 1442 then (if code == 1441 then w1441 else default) else (if code == 1442 then w1442 else default))) else (if code < 1446 then (if code == 1445 then w1445 else default) else (if code < 1448 then (if code == 1446 then w1446 else default) else (if code == 1448 then w1448 else default)))) else (if code < 1489 then (if code < 1487 then (if code == 1485 then w1485 else default) else (if code < 1488 then (if code == 1487 then w1487 else default) else (if code == 1488 then w1488 else default))) else (if code < 1490 then (if code == 1489 then w1489 else default) else (if code < 1492 then (if code == 1490 then w1490 else default) else (if code == 1492 then w1492 else default))))) else (if code < 1502 then (if code < 1496 then (if code < 1494 then (if code == 1493 then w1493 else default) else (if code < 1495 then (if code == 1494 then w1494 else default) else (if code == 1495 then w1495 else default))) else (if code < 1498 then (if code == 1496 then w1496 else default) else (if code < 1499 then (if code == 1498 then w1498 else default) else (if code == 1499 then w1499 else default)))) else (if code < 1506 then (if code < 1504 then (if code == 1502 then w1502 else default) else (if code < 1505 then (if code == 1504 then w1504 else default) else (if code == 1505 then w1505 else default))) else (if code < 1507 then (if code == 1506 then w1506 else default) else (if code < 1510 then (if code == 1507 then w1507 else default) else (if code == 1510 then w1510 else default)))))

private def part1511 (code : Nat) : Row :=
  if code < 1711 then (if code < 1705 then (if code < 1701 then (if code == 1511 then w1511 else default) else (if code < 1702 then (if code == 1701 then w1701 else default) else (if code == 1702 then w1702 else default))) else (if code < 1709 then (if code < 1706 then (if code == 1705 then w1705 else default) else (if code == 1706 then w1706 else default)) else (if code < 1710 then (if code == 1709 then w1709 else default) else (if code == 1710 then w1710 else default)))) else (if code < 1714 then (if code < 1712 then (if code == 1711 then w1711 else default) else (if code < 1713 then (if code == 1712 then w1712 else default) else (if code == 1713 then w1713 else default))) else (if code < 1716 then (if code < 1715 then (if code == 1714 then w1714 else default) else (if code == 1715 then w1715 else default)) else (if code < 1718 then (if code == 1716 then w1716 else default) else (if code == 1718 then w1718 else default))))

def weights (code : Nat) : Row :=
  if code < 520 then (if code < 105 then (if code < 37 then (part0 code) else (part37 code)) else (if code < 200 then (part105 code) else (if code < 459 then (part200 code) else (part459 code)))) else (if code < 1330 then (if code < 622 then (part520 code) else (if code < 837 then (part622 code) else (part837 code))) else (if code < 1440 then (part1330 code) else (if code < 1511 then (part1440 code) else (part1511 code))))

open PairMoment

private def v0 : Array Int := #[2,-4,0,0,3,3,1,0,-4,0,6,0,0,-5,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,-1,0,0,0,-6,0,-2]
private def v1 : Array Int := #[-33,0,-6,56,0,36,25,-17,0,3,44,39,19,0,-46,0,-9,0,0,0,0,0,0,0,0,0,0,-14,128,16,0,0,0,20,-79,0]
private def v2 : Array Int := #[5,82,98,1,0,-54,72,0,-128,-9,-21,0,-90,122,97,0,0,-39,0,0,0,0,0,0,0,0,0,44,-102,22,0,0,0,93,0,29]
private def v3 : Array Int := #[2,0,0,-8,-1,0,0,4,0,1,-3,-5,2,-1,5,1,0,-1,0,0,0,0,0,0,0,0,0,4,-7,-7,0,0,0,1,6,1]
private def v4 : Array Int := #[4,0,0,0,-4,0,-1,2,0,0,0,-4,8,-1,0,0,-1,1,0,0,0,0,0,0,0,0,0,2,3,-8,0,0,0,0,2,3]
private def v5 : Array Int := #[20,51,0,0,0,7,-128,0,76,-12,-12,1,28,-26,5,-3,0,37,0,0,0,0,0,0,0,0,0,-49,85,0,47,-72,35,-18,0,-1]
private def v6 : Array Int := #[20,-4,0,-1,0,0,-32,15,0,5,0,-4,-12,0,23,-2,-7,-5,0,0,0,0,0,0,0,0,0,9,3,-2,8,-9,-11,0,0,0]
private def v7 : Array Int := #[80,-14,0,-3,0,0,-128,60,0,20,0,-16,-48,0,92,-8,-26,-18,0,0,0,0,0,0,0,0,0,37,12,-6,31,-35,-43,0,-1,0]
private def v8 : Array Int := #[-1,-30,0,-5,9,0,22,0,0,11,7,21,-25,7,-12,20,0,-32,0,0,0,0,0,0,0,0,0,-5,-19,14,-4,22,4,0,0,-17]
private def v9 : Array Int := #[3,-8,0,-3,4,0,0,0,0,-4,1,-1,0,0,-3,8,0,-4,0,0,0,0,0,0,0,0,0,1,2,-2,-1,-2,1,-5,0,2]

def factors : Nat → Factors
  | 1 => [(11842652, fun x => v0[x]?.getD 0)]
  | 3 => [(257071, fun x => v1[x]?.getD 0)]
  | 4 => [(23138, fun x => v2[x]?.getD 0)]
  | 9 => [(4697935, fun x => v3[x]?.getD 0)]
  | 11 => [(3089834, fun x => v4[x]?.getD 0)]
  | 16 => [(117101, fun x => v5[x]?.getD 0)]
  | 21 => [(583741, fun x => v6[x]?.getD 0),(36046, fun x => v7[x]?.getD 0)]
  | 22 => [(2703906, fun x => v8[x]?.getD 0)]
  | 46 => [(1192636, fun x => v9[x]?.getD 0)]
  | _ => []

def gram : Gram := fun p => dot (factors p)

def score := netScore shape weights gram

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def g1_0 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 1 then (if code == 0 then (47370608 : Int) else default) else (if code < 4 then (if code == 1 then (-94741216 : Int) else default) else (if code == 4 then (71055912 : Int) else default))) else (if code < 6 then (if code == 5 then (71055912 : Int) else default) else (if code < 8 then (if code == 6 then (23685304 : Int) else default) else (if code == 8 then (-94741216 : Int) else default)))) else (if code < 29 then (if code < 13 then (if code == 10 then (142111824 : Int) else default) else (if code < 27 then (if code == 13 then (-118426520 : Int) else default) else (if code == 27 then (189482432 : Int) else default))) else (if code < 33 then (if code == 29 then (-23685304 : Int) else default) else (if code < 35 then (if code == 33 then (-142111824 : Int) else default) else (if code == 35 then (-47370608 : Int) else default))))

private def g1_1 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 1 then (if code == 0 then (-94741216 : Int) else default) else (if code < 4 then (if code == 1 then (189482432 : Int) else default) else (if code == 4 then (-142111824 : Int) else default))) else (if code < 6 then (if code == 5 then (-142111824 : Int) else default) else (if code < 8 then (if code == 6 then (-47370608 : Int) else default) else (if code == 8 then (189482432 : Int) else default)))) else (if code < 29 then (if code < 13 then (if code == 10 then (-284223648 : Int) else default) else (if code < 27 then (if code == 13 then (236853040 : Int) else default) else (if code == 27 then (-378964864 : Int) else default))) else (if code < 33 then (if code == 29 then (47370608 : Int) else default) else (if code < 35 then (if code == 33 then (284223648 : Int) else default) else (if code == 35 then (94741216 : Int) else default))))

private def g1_4 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 1 then (if code == 0 then (71055912 : Int) else default) else (if code < 4 then (if code == 1 then (-142111824 : Int) else default) else (if code == 4 then (106583868 : Int) else default))) else (if code < 6 then (if code == 5 then (106583868 : Int) else default) else (if code < 8 then (if code == 6 then (35527956 : Int) else default) else (if code == 8 then (-142111824 : Int) else default)))) else (if code < 29 then (if code < 13 then (if code == 10 then (213167736 : Int) else default) else (if code < 27 then (if code == 13 then (-177639780 : Int) else default) else (if code == 27 then (284223648 : Int) else default))) else (if code < 33 then (if code == 29 then (-35527956 : Int) else default) else (if code < 35 then (if code == 33 then (-213167736 : Int) else default) else (if code == 35 then (-71055912 : Int) else default))))

private def g1_5 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 1 then (if code == 0 then (71055912 : Int) else default) else (if code < 4 then (if code == 1 then (-142111824 : Int) else default) else (if code == 4 then (106583868 : Int) else default))) else (if code < 6 then (if code == 5 then (106583868 : Int) else default) else (if code < 8 then (if code == 6 then (35527956 : Int) else default) else (if code == 8 then (-142111824 : Int) else default)))) else (if code < 29 then (if code < 13 then (if code == 10 then (213167736 : Int) else default) else (if code < 27 then (if code == 13 then (-177639780 : Int) else default) else (if code == 27 then (284223648 : Int) else default))) else (if code < 33 then (if code == 29 then (-35527956 : Int) else default) else (if code < 35 then (if code == 33 then (-213167736 : Int) else default) else (if code == 35 then (-71055912 : Int) else default))))

private def g1_6 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 1 then (if code == 0 then (23685304 : Int) else default) else (if code < 4 then (if code == 1 then (-47370608 : Int) else default) else (if code == 4 then (35527956 : Int) else default))) else (if code < 6 then (if code == 5 then (35527956 : Int) else default) else (if code < 8 then (if code == 6 then (11842652 : Int) else default) else (if code == 8 then (-47370608 : Int) else default)))) else (if code < 29 then (if code < 13 then (if code == 10 then (71055912 : Int) else default) else (if code < 27 then (if code == 13 then (-59213260 : Int) else default) else (if code == 27 then (94741216 : Int) else default))) else (if code < 33 then (if code == 29 then (-11842652 : Int) else default) else (if code < 35 then (if code == 33 then (-71055912 : Int) else default) else (if code == 35 then (-23685304 : Int) else default))))

private def g1_8 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 1 then (if code == 0 then (-94741216 : Int) else default) else (if code < 4 then (if code == 1 then (189482432 : Int) else default) else (if code == 4 then (-142111824 : Int) else default))) else (if code < 6 then (if code == 5 then (-142111824 : Int) else default) else (if code < 8 then (if code == 6 then (-47370608 : Int) else default) else (if code == 8 then (189482432 : Int) else default)))) else (if code < 29 then (if code < 13 then (if code == 10 then (-284223648 : Int) else default) else (if code < 27 then (if code == 13 then (236853040 : Int) else default) else (if code == 27 then (-378964864 : Int) else default))) else (if code < 33 then (if code == 29 then (47370608 : Int) else default) else (if code < 35 then (if code == 33 then (284223648 : Int) else default) else (if code == 35 then (94741216 : Int) else default))))

private def g1_10 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 1 then (if code == 0 then (142111824 : Int) else default) else (if code < 4 then (if code == 1 then (-284223648 : Int) else default) else (if code == 4 then (213167736 : Int) else default))) else (if code < 6 then (if code == 5 then (213167736 : Int) else default) else (if code < 8 then (if code == 6 then (71055912 : Int) else default) else (if code == 8 then (-284223648 : Int) else default)))) else (if code < 29 then (if code < 13 then (if code == 10 then (426335472 : Int) else default) else (if code < 27 then (if code == 13 then (-355279560 : Int) else default) else (if code == 27 then (568447296 : Int) else default))) else (if code < 33 then (if code == 29 then (-71055912 : Int) else default) else (if code < 35 then (if code == 33 then (-426335472 : Int) else default) else (if code == 35 then (-142111824 : Int) else default))))

private def g1_13 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 1 then (if code == 0 then (-118426520 : Int) else default) else (if code < 4 then (if code == 1 then (236853040 : Int) else default) else (if code == 4 then (-177639780 : Int) else default))) else (if code < 6 then (if code == 5 then (-177639780 : Int) else default) else (if code < 8 then (if code == 6 then (-59213260 : Int) else default) else (if code == 8 then (236853040 : Int) else default)))) else (if code < 29 then (if code < 13 then (if code == 10 then (-355279560 : Int) else default) else (if code < 27 then (if code == 13 then (296066300 : Int) else default) else (if code == 27 then (-473706080 : Int) else default))) else (if code < 33 then (if code == 29 then (59213260 : Int) else default) else (if code < 35 then (if code == 33 then (355279560 : Int) else default) else (if code == 35 then (118426520 : Int) else default))))

private def g1_27 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 1 then (if code == 0 then (189482432 : Int) else default) else (if code < 4 then (if code == 1 then (-378964864 : Int) else default) else (if code == 4 then (284223648 : Int) else default))) else (if code < 6 then (if code == 5 then (284223648 : Int) else default) else (if code < 8 then (if code == 6 then (94741216 : Int) else default) else (if code == 8 then (-378964864 : Int) else default)))) else (if code < 29 then (if code < 13 then (if code == 10 then (568447296 : Int) else default) else (if code < 27 then (if code == 13 then (-473706080 : Int) else default) else (if code == 27 then (757929728 : Int) else default))) else (if code < 33 then (if code == 29 then (-94741216 : Int) else default) else (if code < 35 then (if code == 33 then (-568447296 : Int) else default) else (if code == 35 then (-189482432 : Int) else default))))

private def g1_29 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 1 then (if code == 0 then (-23685304 : Int) else default) else (if code < 4 then (if code == 1 then (47370608 : Int) else default) else (if code == 4 then (-35527956 : Int) else default))) else (if code < 6 then (if code == 5 then (-35527956 : Int) else default) else (if code < 8 then (if code == 6 then (-11842652 : Int) else default) else (if code == 8 then (47370608 : Int) else default)))) else (if code < 29 then (if code < 13 then (if code == 10 then (-71055912 : Int) else default) else (if code < 27 then (if code == 13 then (59213260 : Int) else default) else (if code == 27 then (-94741216 : Int) else default))) else (if code < 33 then (if code == 29 then (11842652 : Int) else default) else (if code < 35 then (if code == 33 then (71055912 : Int) else default) else (if code == 35 then (23685304 : Int) else default))))

private def g1_33 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 1 then (if code == 0 then (-142111824 : Int) else default) else (if code < 4 then (if code == 1 then (284223648 : Int) else default) else (if code == 4 then (-213167736 : Int) else default))) else (if code < 6 then (if code == 5 then (-213167736 : Int) else default) else (if code < 8 then (if code == 6 then (-71055912 : Int) else default) else (if code == 8 then (284223648 : Int) else default)))) else (if code < 29 then (if code < 13 then (if code == 10 then (-426335472 : Int) else default) else (if code < 27 then (if code == 13 then (355279560 : Int) else default) else (if code == 27 then (-568447296 : Int) else default))) else (if code < 33 then (if code == 29 then (71055912 : Int) else default) else (if code < 35 then (if code == 33 then (426335472 : Int) else default) else (if code == 35 then (142111824 : Int) else default))))

private def g1_35 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 1 then (if code == 0 then (-47370608 : Int) else default) else (if code < 4 then (if code == 1 then (94741216 : Int) else default) else (if code == 4 then (-71055912 : Int) else default))) else (if code < 6 then (if code == 5 then (-71055912 : Int) else default) else (if code < 8 then (if code == 6 then (-23685304 : Int) else default) else (if code == 8 then (94741216 : Int) else default)))) else (if code < 29 then (if code < 13 then (if code == 10 then (-142111824 : Int) else default) else (if code < 27 then (if code == 13 then (118426520 : Int) else default) else (if code == 27 then (-189482432 : Int) else default))) else (if code < 33 then (if code == 29 then (23685304 : Int) else default) else (if code < 35 then (if code == 33 then (142111824 : Int) else default) else (if code == 35 then (47370608 : Int) else default))))

private def pair1 (x y : Nat) : Int := match x with
  | 0 => g1_0 y
  | 1 => g1_1 y
  | 4 => g1_4 y
  | 5 => g1_5 y
  | 6 => g1_6 y
  | 8 => g1_8 y
  | 10 => g1_10 y
  | 13 => g1_13 y
  | 27 => g1_27 y
  | 29 => g1_29 y
  | 33 => g1_33 y
  | 35 => g1_35 y
  | _ => 0

private def g3_0 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (279950319 : Int) else default) else (if code == 2 then (50900058 : Int) else default)) else (if code < 5 then (if code == 3 then (-475067208 : Int) else default) else (if code == 5 then (-305400348 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-212083575 : Int) else default) else (if code == 7 then (144216831 : Int) else default)) else (if code < 10 then (if code == 9 then (-25450029 : Int) else default) else (if code == 10 then (-373267092 : Int) else default)))) else (if code < 27 then (if code < 14 then (if code < 12 then (if code == 11 then (-330850377 : Int) else default) else (if code == 12 then (-161183517 : Int) else default)) else (if code < 16 then (if code == 14 then (390233778 : Int) else default) else (if code == 16 then (76350087 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (118766802 : Int) else default) else (if code == 28 then (-1085867904 : Int) else default)) else (if code < 33 then (if code == 29 then (-135733488 : Int) else default) else (if code < 34 then (if code == 33 then (-169666860 : Int) else default) else (if code == 34 then (670184097 : Int) else default)))))

private def g3_2 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (50900058 : Int) else default) else (if code == 2 then (9254556 : Int) else default)) else (if code < 5 then (if code == 3 then (-86375856 : Int) else default) else (if code == 5 then (-55527336 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-38560650 : Int) else default) else (if code == 7 then (26221242 : Int) else default)) else (if code < 10 then (if code == 9 then (-4627278 : Int) else default) else (if code == 10 then (-67866744 : Int) else default)))) else (if code < 27 then (if code < 14 then (if code < 12 then (if code == 11 then (-60154614 : Int) else default) else (if code == 12 then (-29306094 : Int) else default)) else (if code < 16 then (if code == 14 then (70951596 : Int) else default) else (if code == 16 then (13881834 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (21593964 : Int) else default) else (if code == 28 then (-197430528 : Int) else default)) else (if code < 33 then (if code == 29 then (-24678816 : Int) else default) else (if code < 34 then (if code == 33 then (-30848520 : Int) else default) else (if code == 34 then (121851654 : Int) else default)))))

private def g3_3 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-475067208 : Int) else default) else (if code == 2 then (-86375856 : Int) else default)) else (if code < 5 then (if code == 3 then (806174656 : Int) else default) else (if code == 5 then (518255136 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (359899400 : Int) else default) else (if code == 7 then (-244731592 : Int) else default)) else (if code < 10 then (if code == 9 then (43187928 : Int) else default) else (if code == 10 then (633422944 : Int) else default)))) else (if code < 27 then (if code < 14 then (if code < 12 then (if code == 11 then (561443064 : Int) else default) else (if code == 12 then (273523544 : Int) else default)) else (if code < 16 then (if code == 14 then (-662214896 : Int) else default) else (if code == 16 then (-129563784 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (-201543664 : Int) else default) else (if code == 28 then (1842684928 : Int) else default)) else (if code < 33 then (if code == 29 then (230335616 : Int) else default) else (if code < 34 then (if code == 33 then (287919520 : Int) else default) else (if code == 34 then (-1137282104 : Int) else default)))))

private def g3_5 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-305400348 : Int) else default) else (if code == 2 then (-55527336 : Int) else default)) else (if code < 5 then (if code == 3 then (518255136 : Int) else default) else (if code == 5 then (333164016 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (231363900 : Int) else default) else (if code == 7 then (-157327452 : Int) else default)) else (if code < 10 then (if code == 9 then (27763668 : Int) else default) else (if code == 10 then (407200464 : Int) else default)))) else (if code < 27 then (if code < 14 then (if code < 12 then (if code == 11 then (360927684 : Int) else default) else (if code == 12 then (175836564 : Int) else default)) else (if code < 16 then (if code == 14 then (-425709576 : Int) else default) else (if code == 16 then (-83291004 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (-129563784 : Int) else default) else (if code == 28 then (1184583168 : Int) else default)) else (if code < 33 then (if code == 29 then (148072896 : Int) else default) else (if code < 34 then (if code == 33 then (185091120 : Int) else default) else (if code == 34 then (-731109924 : Int) else default)))))

private def g3_6 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-212083575 : Int) else default) else (if code == 2 then (-38560650 : Int) else default)) else (if code < 5 then (if code == 3 then (359899400 : Int) else default) else (if code == 5 then (231363900 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (160669375 : Int) else default) else (if code == 7 then (-109255175 : Int) else default)) else (if code < 10 then (if code == 9 then (19280325 : Int) else default) else (if code == 10 then (282778100 : Int) else default)))) else (if code < 27 then (if code < 14 then (if code < 12 then (if code == 11 then (250644225 : Int) else default) else (if code == 12 then (122108725 : Int) else default)) else (if code < 16 then (if code == 14 then (-295631650 : Int) else default) else (if code == 16 then (-57840975 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (-89974850 : Int) else default) else (if code == 28 then (822627200 : Int) else default)) else (if code < 33 then (if code == 29 then (102828400 : Int) else default) else (if code < 34 then (if code == 33 then (128535500 : Int) else default) else (if code == 34 then (-507715225 : Int) else default)))))

private def g3_7 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (144216831 : Int) else default) else (if code == 2 then (26221242 : Int) else default)) else (if code < 5 then (if code == 3 then (-244731592 : Int) else default) else (if code == 5 then (-157327452 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-109255175 : Int) else default) else (if code == 7 then (74293519 : Int) else default)) else (if code < 10 then (if code == 9 then (-13110621 : Int) else default) else (if code == 10 then (-192289108 : Int) else default)))) else (if code < 27 then (if code < 14 then (if code < 12 then (if code == 11 then (-170438073 : Int) else default) else (if code == 12 then (-83033933 : Int) else default)) else (if code < 16 then (if code == 14 then (201029522 : Int) else default) else (if code == 16 then (39331863 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (61182898 : Int) else default) else (if code == 28 then (-559386496 : Int) else default)) else (if code < 33 then (if code == 29 then (-69923312 : Int) else default) else (if code < 34 then (if code == 33 then (-87404140 : Int) else default) else (if code == 34 then (345246353 : Int) else default)))))

private def g3_9 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-25450029 : Int) else default) else (if code == 2 then (-4627278 : Int) else default)) else (if code < 5 then (if code == 3 then (43187928 : Int) else default) else (if code == 5 then (27763668 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (19280325 : Int) else default) else (if code == 7 then (-13110621 : Int) else default)) else (if code < 10 then (if code == 9 then (2313639 : Int) else default) else (if code == 10 then (33933372 : Int) else default)))) else (if code < 27 then (if code < 14 then (if code < 12 then (if code == 11 then (30077307 : Int) else default) else (if code == 12 then (14653047 : Int) else default)) else (if code < 16 then (if code == 14 then (-35475798 : Int) else default) else (if code == 16 then (-6940917 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (-10796982 : Int) else default) else (if code == 28 then (98715264 : Int) else default)) else (if code < 33 then (if code == 29 then (12339408 : Int) else default) else (if code < 34 then (if code == 33 then (15424260 : Int) else default) else (if code == 34 then (-60925827 : Int) else default)))))

private def g3_10 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-373267092 : Int) else default) else (if code == 2 then (-67866744 : Int) else default)) else (if code < 5 then (if code == 3 then (633422944 : Int) else default) else (if code == 5 then (407200464 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (282778100 : Int) else default) else (if code == 7 then (-192289108 : Int) else default)) else (if code < 10 then (if code == 9 then (33933372 : Int) else default) else (if code == 10 then (497689456 : Int) else default)))) else (if code < 27 then (if code < 14 then (if code < 12 then (if code == 11 then (441133836 : Int) else default) else (if code == 12 then (214911356 : Int) else default)) else (if code < 16 then (if code == 14 then (-520311704 : Int) else default) else (if code == 16 then (-101800116 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (-158355736 : Int) else default) else (if code == 28 then (1447823872 : Int) else default)) else (if code < 33 then (if code == 29 then (180977984 : Int) else default) else (if code < 34 then (if code == 33 then (226222480 : Int) else default) else (if code == 34 then (-893578796 : Int) else default)))))

private def g3_11 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-330850377 : Int) else default) else (if code == 2 then (-60154614 : Int) else default)) else (if code < 5 then (if code == 3 then (561443064 : Int) else default) else (if code == 5 then (360927684 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (250644225 : Int) else default) else (if code == 7 then (-170438073 : Int) else default)) else (if code < 10 then (if code == 9 then (30077307 : Int) else default) else (if code == 10 then (441133836 : Int) else default)))) else (if code < 27 then (if code < 14 then (if code < 12 then (if code == 11 then (391004991 : Int) else default) else (if code == 12 then (190489611 : Int) else default)) else (if code < 16 then (if code == 14 then (-461185374 : Int) else default) else (if code == 16 then (-90231921 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (-140360766 : Int) else default) else (if code == 28 then (1283298432 : Int) else default)) else (if code < 33 then (if code == 29 then (160412304 : Int) else default) else (if code < 34 then (if code == 33 then (200515380 : Int) else default) else (if code == 34 then (-792035751 : Int) else default)))))

private def g3_12 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-161183517 : Int) else default) else (if code == 2 then (-29306094 : Int) else default)) else (if code < 5 then (if code == 3 then (273523544 : Int) else default) else (if code == 5 then (175836564 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (122108725 : Int) else default) else (if code == 7 then (-83033933 : Int) else default)) else (if code < 10 then (if code == 9 then (14653047 : Int) else default) else (if code == 10 then (214911356 : Int) else default)))) else (if code < 27 then (if code < 14 then (if code < 12 then (if code == 11 then (190489611 : Int) else default) else (if code == 12 then (92802631 : Int) else default)) else (if code < 16 then (if code == 14 then (-224680054 : Int) else default) else (if code == 16 then (-43959141 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (-68380886 : Int) else default) else (if code == 28 then (625196672 : Int) else default)) else (if code < 33 then (if code == 29 then (78149584 : Int) else default) else (if code < 34 then (if code == 33 then (97686980 : Int) else default) else (if code == 34 then (-385863571 : Int) else default)))))

private def g3_14 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (390233778 : Int) else default) else (if code == 2 then (70951596 : Int) else default)) else (if code < 5 then (if code == 3 then (-662214896 : Int) else default) else (if code == 5 then (-425709576 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-295631650 : Int) else default) else (if code == 7 then (201029522 : Int) else default)) else (if code < 10 then (if code == 9 then (-35475798 : Int) else default) else (if code == 10 then (-520311704 : Int) else default)))) else (if code < 27 then (if code < 14 then (if code < 12 then (if code == 11 then (-461185374 : Int) else default) else (if code == 12 then (-224680054 : Int) else default)) else (if code < 16 then (if code == 14 then (543962236 : Int) else default) else (if code == 16 then (106427394 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (165553724 : Int) else default) else (if code == 28 then (-1513634048 : Int) else default)) else (if code < 33 then (if code == 29 then (-189204256 : Int) else default) else (if code < 34 then (if code == 33 then (-236505320 : Int) else default) else (if code == 34 then (934196014 : Int) else default)))))

private def g3_16 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (76350087 : Int) else default) else (if code == 2 then (13881834 : Int) else default)) else (if code < 5 then (if code == 3 then (-129563784 : Int) else default) else (if code == 5 then (-83291004 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-57840975 : Int) else default) else (if code == 7 then (39331863 : Int) else default)) else (if code < 10 then (if code == 9 then (-6940917 : Int) else default) else (if code == 10 then (-101800116 : Int) else default)))) else (if code < 27 then (if code < 14 then (if code < 12 then (if code == 11 then (-90231921 : Int) else default) else (if code == 12 then (-43959141 : Int) else default)) else (if code < 16 then (if code == 14 then (106427394 : Int) else default) else (if code == 16 then (20822751 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (32390946 : Int) else default) else (if code == 28 then (-296145792 : Int) else default)) else (if code < 33 then (if code == 29 then (-37018224 : Int) else default) else (if code < 34 then (if code == 33 then (-46272780 : Int) else default) else (if code == 34 then (182777481 : Int) else default)))))

private def g3_27 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (118766802 : Int) else default) else (if code == 2 then (21593964 : Int) else default)) else (if code < 5 then (if code == 3 then (-201543664 : Int) else default) else (if code == 5 then (-129563784 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-89974850 : Int) else default) else (if code == 7 then (61182898 : Int) else default)) else (if code < 10 then (if code == 9 then (-10796982 : Int) else default) else (if code == 10 then (-158355736 : Int) else default)))) else (if code < 27 then (if code < 14 then (if code < 12 then (if code == 11 then (-140360766 : Int) else default) else (if code == 12 then (-68380886 : Int) else default)) else (if code < 16 then (if code == 14 then (165553724 : Int) else default) else (if code == 16 then (32390946 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (50385916 : Int) else default) else (if code == 28 then (-460671232 : Int) else default)) else (if code < 33 then (if code == 29 then (-57583904 : Int) else default) else (if code < 34 then (if code == 33 then (-71979880 : Int) else default) else (if code == 34 then (284320526 : Int) else default)))))

private def g3_28 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-1085867904 : Int) else default) else (if code == 2 then (-197430528 : Int) else default)) else (if code < 5 then (if code == 3 then (1842684928 : Int) else default) else (if code == 5 then (1184583168 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (822627200 : Int) else default) else (if code == 7 then (-559386496 : Int) else default)) else (if code < 10 then (if code == 9 then (98715264 : Int) else default) else (if code == 10 then (1447823872 : Int) else default)))) else (if code < 27 then (if code < 14 then (if code < 12 then (if code == 11 then (1283298432 : Int) else default) else (if code == 12 then (625196672 : Int) else default)) else (if code < 16 then (if code == 14 then (-1513634048 : Int) else default) else (if code == 16 then (-296145792 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (-460671232 : Int) else default) else (if code == 28 then (4211851264 : Int) else default)) else (if code < 33 then (if code == 29 then (526481408 : Int) else default) else (if code < 34 then (if code == 33 then (658101760 : Int) else default) else (if code == 34 then (-2599501952 : Int) else default)))))

private def g3_29 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-135733488 : Int) else default) else (if code == 2 then (-24678816 : Int) else default)) else (if code < 5 then (if code == 3 then (230335616 : Int) else default) else (if code == 5 then (148072896 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (102828400 : Int) else default) else (if code == 7 then (-69923312 : Int) else default)) else (if code < 10 then (if code == 9 then (12339408 : Int) else default) else (if code == 10 then (180977984 : Int) else default)))) else (if code < 27 then (if code < 14 then (if code < 12 then (if code == 11 then (160412304 : Int) else default) else (if code == 12 then (78149584 : Int) else default)) else (if code < 16 then (if code == 14 then (-189204256 : Int) else default) else (if code == 16 then (-37018224 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (-57583904 : Int) else default) else (if code == 28 then (526481408 : Int) else default)) else (if code < 33 then (if code == 29 then (65810176 : Int) else default) else (if code < 34 then (if code == 33 then (82262720 : Int) else default) else (if code == 34 then (-324937744 : Int) else default)))))

private def g3_33 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-169666860 : Int) else default) else (if code == 2 then (-30848520 : Int) else default)) else (if code < 5 then (if code == 3 then (287919520 : Int) else default) else (if code == 5 then (185091120 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (128535500 : Int) else default) else (if code == 7 then (-87404140 : Int) else default)) else (if code < 10 then (if code == 9 then (15424260 : Int) else default) else (if code == 10 then (226222480 : Int) else default)))) else (if code < 27 then (if code < 14 then (if code < 12 then (if code == 11 then (200515380 : Int) else default) else (if code == 12 then (97686980 : Int) else default)) else (if code < 16 then (if code == 14 then (-236505320 : Int) else default) else (if code == 16 then (-46272780 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (-71979880 : Int) else default) else (if code == 28 then (658101760 : Int) else default)) else (if code < 33 then (if code == 29 then (82262720 : Int) else default) else (if code < 34 then (if code == 33 then (102828400 : Int) else default) else (if code == 34 then (-406172180 : Int) else default)))))

private def g3_34 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (670184097 : Int) else default) else (if code == 2 then (121851654 : Int) else default)) else (if code < 5 then (if code == 3 then (-1137282104 : Int) else default) else (if code == 5 then (-731109924 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-507715225 : Int) else default) else (if code == 7 then (345246353 : Int) else default)) else (if code < 10 then (if code == 9 then (-60925827 : Int) else default) else (if code == 10 then (-893578796 : Int) else default)))) else (if code < 27 then (if code < 14 then (if code < 12 then (if code == 11 then (-792035751 : Int) else default) else (if code == 12 then (-385863571 : Int) else default)) else (if code < 16 then (if code == 14 then (934196014 : Int) else default) else (if code == 16 then (182777481 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (284320526 : Int) else default) else (if code == 28 then (-2599501952 : Int) else default)) else (if code < 33 then (if code == 29 then (-324937744 : Int) else default) else (if code < 34 then (if code == 33 then (-406172180 : Int) else default) else (if code == 34 then (1604380111 : Int) else default)))))

private def pair3 (x y : Nat) : Int := match x with
  | 0 => g3_0 y
  | 2 => g3_2 y
  | 3 => g3_3 y
  | 5 => g3_5 y
  | 6 => g3_6 y
  | 7 => g3_7 y
  | 9 => g3_9 y
  | 10 => g3_10 y
  | 11 => g3_11 y
  | 12 => g3_12 y
  | 14 => g3_14 y
  | 16 => g3_16 y
  | 27 => g3_27 y
  | 28 => g3_28 y
  | 29 => g3_29 y
  | 33 => g3_33 y
  | 34 => g3_34 y
  | _ => 0

private def g4_0 (code : Nat) : Int :=
  if code < 12 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (578450 : Int) else default) else (if code == 1 then (9486580 : Int) else default)) else (if code < 3 then (if code == 2 then (11337620 : Int) else default) else (if code == 3 then (115690 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (-6247260 : Int) else default) else (if code == 6 then (8329680 : Int) else default)) else (if code < 9 then (if code == 8 then (-14808320 : Int) else default) else (if code < 10 then (if code == 9 then (-1041210 : Int) else default) else (if code == 10 then (-2429490 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (-10412100 : Int) else default) else (if code == 13 then (14114180 : Int) else default)) else (if code < 17 then (if code == 14 then (11221930 : Int) else default) else (if code == 17 then (-4511910 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (5090360 : Int) else default) else (if code == 28 then (-11800380 : Int) else default)) else (if code < 33 then (if code == 29 then (2545180 : Int) else default) else (if code < 35 then (if code == 33 then (10759170 : Int) else default) else (if code == 35 then (3355010 : Int) else default)))))

private def g4_1 (code : Nat) : Int :=
  if code < 12 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (9486580 : Int) else default) else (if code == 1 then (155579912 : Int) else default)) else (if code < 3 then (if code == 2 then (185936968 : Int) else default) else (if code == 3 then (1897316 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (-102455064 : Int) else default) else (if code == 6 then (136606752 : Int) else default)) else (if code < 9 then (if code == 8 then (-242856448 : Int) else default) else (if code < 10 then (if code == 9 then (-17075844 : Int) else default) else (if code == 10 then (-39843636 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (-170758440 : Int) else default) else (if code == 13 then (231472552 : Int) else default)) else (if code < 17 then (if code == 14 then (184039652 : Int) else default) else (if code == 17 then (-73995324 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (83481904 : Int) else default) else (if code == 28 then (-193526232 : Int) else default)) else (if code < 33 then (if code == 29 then (41740952 : Int) else default) else (if code < 35 then (if code == 33 then (176450388 : Int) else default) else (if code == 35 then (55022164 : Int) else default)))))

private def g4_2 (code : Nat) : Int :=
  if code < 12 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (11337620 : Int) else default) else (if code == 1 then (185936968 : Int) else default)) else (if code < 3 then (if code == 2 then (222217352 : Int) else default) else (if code == 3 then (2267524 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (-122446296 : Int) else default) else (if code == 6 then (163261728 : Int) else default)) else (if code < 9 then (if code == 8 then (-290243072 : Int) else default) else (if code < 10 then (if code == 9 then (-20407716 : Int) else default) else (if code == 10 then (-47618004 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (-204077160 : Int) else default) else (if code == 13 then (276637928 : Int) else default)) else (if code < 17 then (if code == 14 then (219949828 : Int) else default) else (if code == 17 then (-88433436 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (99771056 : Int) else default) else (if code == 28 then (-231287448 : Int) else default)) else (if code < 33 then (if code == 29 then (49885528 : Int) else default) else (if code < 35 then (if code == 33 then (210879732 : Int) else default) else (if code == 35 then (65758196 : Int) else default)))))

private def g4_3 (code : Nat) : Int :=
  if code < 12 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (115690 : Int) else default) else (if code == 1 then (1897316 : Int) else default)) else (if code < 3 then (if code == 2 then (2267524 : Int) else default) else (if code == 3 then (23138 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (-1249452 : Int) else default) else (if code == 6 then (1665936 : Int) else default)) else (if code < 9 then (if code == 8 then (-2961664 : Int) else default) else (if code < 10 then (if code == 9 then (-208242 : Int) else default) else (if code == 10 then (-485898 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (-2082420 : Int) else default) else (if code == 13 then (2822836 : Int) else default)) else (if code < 17 then (if code == 14 then (2244386 : Int) else default) else (if code == 17 then (-902382 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (1018072 : Int) else default) else (if code == 28 then (-2360076 : Int) else default)) else (if code < 33 then (if code == 29 then (509036 : Int) else default) else (if code < 35 then (if code == 33 then (2151834 : Int) else default) else (if code == 35 then (671002 : Int) else default)))))

private def g4_5 (code : Nat) : Int :=
  if code < 12 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (-6247260 : Int) else default) else (if code == 1 then (-102455064 : Int) else default)) else (if code < 3 then (if code == 2 then (-122446296 : Int) else default) else (if code == 3 then (-1249452 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (67470408 : Int) else default) else (if code == 6 then (-89960544 : Int) else default)) else (if code < 9 then (if code == 8 then (159929856 : Int) else default) else (if code < 10 then (if code == 9 then (11245068 : Int) else default) else (if code == 10 then (26238492 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (112450680 : Int) else default) else (if code == 13 then (-152433144 : Int) else default)) else (if code < 17 then (if code == 14 then (-121196844 : Int) else default) else (if code == 17 then (48728628 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (-54975888 : Int) else default) else (if code == 28 then (127444104 : Int) else default)) else (if code < 33 then (if code == 29 then (-27487944 : Int) else default) else (if code < 35 then (if code == 33 then (-116199036 : Int) else default) else (if code == 35 then (-36234108 : Int) else default)))))

private def g4_6 (code : Nat) : Int :=
  if code < 12 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (8329680 : Int) else default) else (if code == 1 then (136606752 : Int) else default)) else (if code < 3 then (if code == 2 then (163261728 : Int) else default) else (if code == 3 then (1665936 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (-89960544 : Int) else default) else (if code == 6 then (119947392 : Int) else default)) else (if code < 9 then (if code == 8 then (-213239808 : Int) else default) else (if code < 10 then (if code == 9 then (-14993424 : Int) else default) else (if code == 10 then (-34984656 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (-149934240 : Int) else default) else (if code == 13 then (203244192 : Int) else default)) else (if code < 17 then (if code == 14 then (161595792 : Int) else default) else (if code == 17 then (-64971504 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (73301184 : Int) else default) else (if code == 28 then (-169925472 : Int) else default)) else (if code < 33 then (if code == 29 then (36650592 : Int) else default) else (if code < 35 then (if code == 33 then (154932048 : Int) else default) else (if code == 35 then (48312144 : Int) else default)))))

private def g4_8 (code : Nat) : Int :=
  if code < 12 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (-14808320 : Int) else default) else (if code == 1 then (-242856448 : Int) else default)) else (if code < 3 then (if code == 2 then (-290243072 : Int) else default) else (if code == 3 then (-2961664 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (159929856 : Int) else default) else (if code == 6 then (-213239808 : Int) else default)) else (if code < 9 then (if code == 8 then (379092992 : Int) else default) else (if code < 10 then (if code == 9 then (26654976 : Int) else default) else (if code == 10 then (62194944 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (266549760 : Int) else default) else (if code == 13 then (-361323008 : Int) else default)) else (if code < 17 then (if code == 14 then (-287281408 : Int) else default) else (if code == 17 then (115504896 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (-130313216 : Int) else default) else (if code == 28 then (302089728 : Int) else default)) else (if code < 33 then (if code == 29 then (-65156608 : Int) else default) else (if code < 35 then (if code == 33 then (-275434752 : Int) else default) else (if code == 35 then (-85888256 : Int) else default)))))

private def g4_9 (code : Nat) : Int :=
  if code < 12 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (-1041210 : Int) else default) else (if code == 1 then (-17075844 : Int) else default)) else (if code < 3 then (if code == 2 then (-20407716 : Int) else default) else (if code == 3 then (-208242 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (11245068 : Int) else default) else (if code == 6 then (-14993424 : Int) else default)) else (if code < 9 then (if code == 8 then (26654976 : Int) else default) else (if code < 10 then (if code == 9 then (1874178 : Int) else default) else (if code == 10 then (4373082 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (18741780 : Int) else default) else (if code == 13 then (-25405524 : Int) else default)) else (if code < 17 then (if code == 14 then (-20199474 : Int) else default) else (if code == 17 then (8121438 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (-9162648 : Int) else default) else (if code == 28 then (21240684 : Int) else default)) else (if code < 33 then (if code == 29 then (-4581324 : Int) else default) else (if code < 35 then (if code == 33 then (-19366506 : Int) else default) else (if code == 35 then (-6039018 : Int) else default)))))

private def g4_10 (code : Nat) : Int :=
  if code < 12 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (-2429490 : Int) else default) else (if code == 1 then (-39843636 : Int) else default)) else (if code < 3 then (if code == 2 then (-47618004 : Int) else default) else (if code == 3 then (-485898 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (26238492 : Int) else default) else (if code == 6 then (-34984656 : Int) else default)) else (if code < 9 then (if code == 8 then (62194944 : Int) else default) else (if code < 10 then (if code == 9 then (4373082 : Int) else default) else (if code == 10 then (10203858 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (43730820 : Int) else default) else (if code == 13 then (-59279556 : Int) else default)) else (if code < 17 then (if code == 14 then (-47132106 : Int) else default) else (if code == 17 then (18950022 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (-21379512 : Int) else default) else (if code == 28 then (49561596 : Int) else default)) else (if code < 33 then (if code == 29 then (-10689756 : Int) else default) else (if code < 35 then (if code == 33 then (-45188514 : Int) else default) else (if code == 35 then (-14091042 : Int) else default)))))

private def g4_12 (code : Nat) : Int :=
  if code < 12 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (-10412100 : Int) else default) else (if code == 1 then (-170758440 : Int) else default)) else (if code < 3 then (if code == 2 then (-204077160 : Int) else default) else (if code == 3 then (-2082420 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (112450680 : Int) else default) else (if code == 6 then (-149934240 : Int) else default)) else (if code < 9 then (if code == 8 then (266549760 : Int) else default) else (if code < 10 then (if code == 9 then (18741780 : Int) else default) else (if code == 10 then (43730820 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (187417800 : Int) else default) else (if code == 13 then (-254055240 : Int) else default)) else (if code < 17 then (if code == 14 then (-201994740 : Int) else default) else (if code == 17 then (81214380 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (-91626480 : Int) else default) else (if code == 28 then (212406840 : Int) else default)) else (if code < 33 then (if code == 29 then (-45813240 : Int) else default) else (if code < 35 then (if code == 33 then (-193665060 : Int) else default) else (if code == 35 then (-60390180 : Int) else default)))))

private def g4_13 (code : Nat) : Int :=
  if code < 12 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (14114180 : Int) else default) else (if code == 1 then (231472552 : Int) else default)) else (if code < 3 then (if code == 2 then (276637928 : Int) else default) else (if code == 3 then (2822836 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (-152433144 : Int) else default) else (if code == 6 then (203244192 : Int) else default)) else (if code < 9 then (if code == 8 then (-361323008 : Int) else default) else (if code < 10 then (if code == 9 then (-25405524 : Int) else default) else (if code == 10 then (-59279556 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (-254055240 : Int) else default) else (if code == 13 then (344385992 : Int) else default)) else (if code < 17 then (if code == 14 then (273815092 : Int) else default) else (if code == 17 then (-110090604 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (124204784 : Int) else default) else (if code == 28 then (-287929272 : Int) else default)) else (if code < 33 then (if code == 29 then (62102392 : Int) else default) else (if code < 35 then (if code == 33 then (262523748 : Int) else default) else (if code == 35 then (81862244 : Int) else default)))))

private def g4_14 (code : Nat) : Int :=
  if code < 12 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (11221930 : Int) else default) else (if code == 1 then (184039652 : Int) else default)) else (if code < 3 then (if code == 2 then (219949828 : Int) else default) else (if code == 3 then (2244386 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (-121196844 : Int) else default) else (if code == 6 then (161595792 : Int) else default)) else (if code < 9 then (if code == 8 then (-287281408 : Int) else default) else (if code < 10 then (if code == 9 then (-20199474 : Int) else default) else (if code == 10 then (-47132106 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (-201994740 : Int) else default) else (if code == 13 then (273815092 : Int) else default)) else (if code < 17 then (if code == 14 then (217705442 : Int) else default) else (if code == 17 then (-87531054 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (98752984 : Int) else default) else (if code == 28 then (-228927372 : Int) else default)) else (if code < 33 then (if code == 29 then (49376492 : Int) else default) else (if code < 35 then (if code == 33 then (208727898 : Int) else default) else (if code == 35 then (65087194 : Int) else default)))))

private def g4_17 (code : Nat) : Int :=
  if code < 12 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (-4511910 : Int) else default) else (if code == 1 then (-73995324 : Int) else default)) else (if code < 3 then (if code == 2 then (-88433436 : Int) else default) else (if code == 3 then (-902382 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (48728628 : Int) else default) else (if code == 6 then (-64971504 : Int) else default)) else (if code < 9 then (if code == 8 then (115504896 : Int) else default) else (if code < 10 then (if code == 9 then (8121438 : Int) else default) else (if code == 10 then (18950022 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (81214380 : Int) else default) else (if code == 13 then (-110090604 : Int) else default)) else (if code < 17 then (if code == 14 then (-87531054 : Int) else default) else (if code == 17 then (35192898 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (-39704808 : Int) else default) else (if code == 28 then (92042964 : Int) else default)) else (if code < 33 then (if code == 29 then (-19852404 : Int) else default) else (if code < 35 then (if code == 33 then (-83921526 : Int) else default) else (if code == 35 then (-26169078 : Int) else default)))))

private def g4_27 (code : Nat) : Int :=
  if code < 12 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (5090360 : Int) else default) else (if code == 1 then (83481904 : Int) else default)) else (if code < 3 then (if code == 2 then (99771056 : Int) else default) else (if code == 3 then (1018072 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (-54975888 : Int) else default) else (if code == 6 then (73301184 : Int) else default)) else (if code < 9 then (if code == 8 then (-130313216 : Int) else default) else (if code < 10 then (if code == 9 then (-9162648 : Int) else default) else (if code == 10 then (-21379512 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (-91626480 : Int) else default) else (if code == 13 then (124204784 : Int) else default)) else (if code < 17 then (if code == 14 then (98752984 : Int) else default) else (if code == 17 then (-39704808 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (44795168 : Int) else default) else (if code == 28 then (-103843344 : Int) else default)) else (if code < 33 then (if code == 29 then (22397584 : Int) else default) else (if code < 35 then (if code == 33 then (94680696 : Int) else default) else (if code == 35 then (29524088 : Int) else default)))))

private def g4_28 (code : Nat) : Int :=
  if code < 12 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (-11800380 : Int) else default) else (if code == 1 then (-193526232 : Int) else default)) else (if code < 3 then (if code == 2 then (-231287448 : Int) else default) else (if code == 3 then (-2360076 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (127444104 : Int) else default) else (if code == 6 then (-169925472 : Int) else default)) else (if code < 9 then (if code == 8 then (302089728 : Int) else default) else (if code < 10 then (if code == 9 then (21240684 : Int) else default) else (if code == 10 then (49561596 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (212406840 : Int) else default) else (if code == 13 then (-287929272 : Int) else default)) else (if code < 17 then (if code == 14 then (-228927372 : Int) else default) else (if code == 17 then (92042964 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (-103843344 : Int) else default) else (if code == 28 then (240727752 : Int) else default)) else (if code < 33 then (if code == 29 then (-51921672 : Int) else default) else (if code < 35 then (if code == 33 then (-219487068 : Int) else default) else (if code == 35 then (-68442204 : Int) else default)))))

private def g4_29 (code : Nat) : Int :=
  if code < 12 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (2545180 : Int) else default) else (if code == 1 then (41740952 : Int) else default)) else (if code < 3 then (if code == 2 then (49885528 : Int) else default) else (if code == 3 then (509036 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (-27487944 : Int) else default) else (if code == 6 then (36650592 : Int) else default)) else (if code < 9 then (if code == 8 then (-65156608 : Int) else default) else (if code < 10 then (if code == 9 then (-4581324 : Int) else default) else (if code == 10 then (-10689756 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (-45813240 : Int) else default) else (if code == 13 then (62102392 : Int) else default)) else (if code < 17 then (if code == 14 then (49376492 : Int) else default) else (if code == 17 then (-19852404 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (22397584 : Int) else default) else (if code == 28 then (-51921672 : Int) else default)) else (if code < 33 then (if code == 29 then (11198792 : Int) else default) else (if code < 35 then (if code == 33 then (47340348 : Int) else default) else (if code == 35 then (14762044 : Int) else default)))))

private def g4_33 (code : Nat) : Int :=
  if code < 12 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (10759170 : Int) else default) else (if code == 1 then (176450388 : Int) else default)) else (if code < 3 then (if code == 2 then (210879732 : Int) else default) else (if code == 3 then (2151834 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (-116199036 : Int) else default) else (if code == 6 then (154932048 : Int) else default)) else (if code < 9 then (if code == 8 then (-275434752 : Int) else default) else (if code < 10 then (if code == 9 then (-19366506 : Int) else default) else (if code == 10 then (-45188514 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (-193665060 : Int) else default) else (if code == 13 then (262523748 : Int) else default)) else (if code < 17 then (if code == 14 then (208727898 : Int) else default) else (if code == 17 then (-83921526 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (94680696 : Int) else default) else (if code == 28 then (-219487068 : Int) else default)) else (if code < 33 then (if code == 29 then (47340348 : Int) else default) else (if code < 35 then (if code == 33 then (200120562 : Int) else default) else (if code == 35 then (62403186 : Int) else default)))))

private def g4_35 (code : Nat) : Int :=
  if code < 12 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (3355010 : Int) else default) else (if code == 1 then (55022164 : Int) else default)) else (if code < 3 then (if code == 2 then (65758196 : Int) else default) else (if code == 3 then (671002 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (-36234108 : Int) else default) else (if code == 6 then (48312144 : Int) else default)) else (if code < 9 then (if code == 8 then (-85888256 : Int) else default) else (if code < 10 then (if code == 9 then (-6039018 : Int) else default) else (if code == 10 then (-14091042 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (-60390180 : Int) else default) else (if code == 13 then (81862244 : Int) else default)) else (if code < 17 then (if code == 14 then (65087194 : Int) else default) else (if code == 17 then (-26169078 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (29524088 : Int) else default) else (if code == 28 then (-68442204 : Int) else default)) else (if code < 33 then (if code == 29 then (14762044 : Int) else default) else (if code < 35 then (if code == 33 then (62403186 : Int) else default) else (if code == 35 then (19459058 : Int) else default)))))

private def pair4 (x y : Nat) : Int := match x with
  | 0 => g4_0 y
  | 1 => g4_1 y
  | 2 => g4_2 y
  | 3 => g4_3 y
  | 5 => g4_5 y
  | 6 => g4_6 y
  | 8 => g4_8 y
  | 9 => g4_9 y
  | 10 => g4_10 y
  | 12 => g4_12 y
  | 13 => g4_13 y
  | 14 => g4_14 y
  | 17 => g4_17 y
  | 27 => g4_27 y
  | 28 => g4_28 y
  | 29 => g4_29 y
  | 33 => g4_33 y
  | 35 => g4_35 y
  | _ => 0

private def g9_0 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 4 then (if code < 3 then (if code == 0 then (18791740 : Int) else default) else (if code == 3 then (-75166960 : Int) else default)) else (if code < 7 then (if code == 4 then (-9395870 : Int) else default) else (if code == 7 then (37583480 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (9395870 : Int) else default) else (if code == 10 then (-28187610 : Int) else default)) else (if code < 12 then (if code == 11 then (-46979350 : Int) else default) else (if code < 13 then (if code == 12 then (18791740 : Int) else default) else (if code == 13 then (-9395870 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (46979350 : Int) else default) else (if code == 15 then (9395870 : Int) else default)) else (if code < 27 then (if code == 17 then (-9395870 : Int) else default) else (if code == 27 then (37583480 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (-65771090 : Int) else default) else (if code == 29 then (-65771090 : Int) else default)) else (if code < 34 then (if code == 33 then (9395870 : Int) else default) else (if code < 35 then (if code == 34 then (56375220 : Int) else default) else (if code == 35 then (9395870 : Int) else default)))))

private def g9_3 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 4 then (if code < 3 then (if code == 0 then (-75166960 : Int) else default) else (if code == 3 then (300667840 : Int) else default)) else (if code < 7 then (if code == 4 then (37583480 : Int) else default) else (if code == 7 then (-150333920 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-37583480 : Int) else default) else (if code == 10 then (112750440 : Int) else default)) else (if code < 12 then (if code == 11 then (187917400 : Int) else default) else (if code < 13 then (if code == 12 then (-75166960 : Int) else default) else (if code == 13 then (37583480 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (-187917400 : Int) else default) else (if code == 15 then (-37583480 : Int) else default)) else (if code < 27 then (if code == 17 then (37583480 : Int) else default) else (if code == 27 then (-150333920 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (263084360 : Int) else default) else (if code == 29 then (263084360 : Int) else default)) else (if code < 34 then (if code == 33 then (-37583480 : Int) else default) else (if code < 35 then (if code == 34 then (-225500880 : Int) else default) else (if code == 35 then (-37583480 : Int) else default)))))

private def g9_4 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 4 then (if code < 3 then (if code == 0 then (-9395870 : Int) else default) else (if code == 3 then (37583480 : Int) else default)) else (if code < 7 then (if code == 4 then (4697935 : Int) else default) else (if code == 7 then (-18791740 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-4697935 : Int) else default) else (if code == 10 then (14093805 : Int) else default)) else (if code < 12 then (if code == 11 then (23489675 : Int) else default) else (if code < 13 then (if code == 12 then (-9395870 : Int) else default) else (if code == 13 then (4697935 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (-23489675 : Int) else default) else (if code == 15 then (-4697935 : Int) else default)) else (if code < 27 then (if code == 17 then (4697935 : Int) else default) else (if code == 27 then (-18791740 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (32885545 : Int) else default) else (if code == 29 then (32885545 : Int) else default)) else (if code < 34 then (if code == 33 then (-4697935 : Int) else default) else (if code < 35 then (if code == 34 then (-28187610 : Int) else default) else (if code == 35 then (-4697935 : Int) else default)))))

private def g9_7 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 4 then (if code < 3 then (if code == 0 then (37583480 : Int) else default) else (if code == 3 then (-150333920 : Int) else default)) else (if code < 7 then (if code == 4 then (-18791740 : Int) else default) else (if code == 7 then (75166960 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (18791740 : Int) else default) else (if code == 10 then (-56375220 : Int) else default)) else (if code < 12 then (if code == 11 then (-93958700 : Int) else default) else (if code < 13 then (if code == 12 then (37583480 : Int) else default) else (if code == 13 then (-18791740 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (93958700 : Int) else default) else (if code == 15 then (18791740 : Int) else default)) else (if code < 27 then (if code == 17 then (-18791740 : Int) else default) else (if code == 27 then (75166960 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (-131542180 : Int) else default) else (if code == 29 then (-131542180 : Int) else default)) else (if code < 34 then (if code == 33 then (18791740 : Int) else default) else (if code < 35 then (if code == 34 then (112750440 : Int) else default) else (if code == 35 then (18791740 : Int) else default)))))

private def g9_9 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 4 then (if code < 3 then (if code == 0 then (9395870 : Int) else default) else (if code == 3 then (-37583480 : Int) else default)) else (if code < 7 then (if code == 4 then (-4697935 : Int) else default) else (if code == 7 then (18791740 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (4697935 : Int) else default) else (if code == 10 then (-14093805 : Int) else default)) else (if code < 12 then (if code == 11 then (-23489675 : Int) else default) else (if code < 13 then (if code == 12 then (9395870 : Int) else default) else (if code == 13 then (-4697935 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (23489675 : Int) else default) else (if code == 15 then (4697935 : Int) else default)) else (if code < 27 then (if code == 17 then (-4697935 : Int) else default) else (if code == 27 then (18791740 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (-32885545 : Int) else default) else (if code == 29 then (-32885545 : Int) else default)) else (if code < 34 then (if code == 33 then (4697935 : Int) else default) else (if code < 35 then (if code == 34 then (28187610 : Int) else default) else (if code == 35 then (4697935 : Int) else default)))))

private def g9_10 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 4 then (if code < 3 then (if code == 0 then (-28187610 : Int) else default) else (if code == 3 then (112750440 : Int) else default)) else (if code < 7 then (if code == 4 then (14093805 : Int) else default) else (if code == 7 then (-56375220 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-14093805 : Int) else default) else (if code == 10 then (42281415 : Int) else default)) else (if code < 12 then (if code == 11 then (70469025 : Int) else default) else (if code < 13 then (if code == 12 then (-28187610 : Int) else default) else (if code == 13 then (14093805 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (-70469025 : Int) else default) else (if code == 15 then (-14093805 : Int) else default)) else (if code < 27 then (if code == 17 then (14093805 : Int) else default) else (if code == 27 then (-56375220 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (98656635 : Int) else default) else (if code == 29 then (98656635 : Int) else default)) else (if code < 34 then (if code == 33 then (-14093805 : Int) else default) else (if code < 35 then (if code == 34 then (-84562830 : Int) else default) else (if code == 35 then (-14093805 : Int) else default)))))

private def g9_11 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 4 then (if code < 3 then (if code == 0 then (-46979350 : Int) else default) else (if code == 3 then (187917400 : Int) else default)) else (if code < 7 then (if code == 4 then (23489675 : Int) else default) else (if code == 7 then (-93958700 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-23489675 : Int) else default) else (if code == 10 then (70469025 : Int) else default)) else (if code < 12 then (if code == 11 then (117448375 : Int) else default) else (if code < 13 then (if code == 12 then (-46979350 : Int) else default) else (if code == 13 then (23489675 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (-117448375 : Int) else default) else (if code == 15 then (-23489675 : Int) else default)) else (if code < 27 then (if code == 17 then (23489675 : Int) else default) else (if code == 27 then (-93958700 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (164427725 : Int) else default) else (if code == 29 then (164427725 : Int) else default)) else (if code < 34 then (if code == 33 then (-23489675 : Int) else default) else (if code < 35 then (if code == 34 then (-140938050 : Int) else default) else (if code == 35 then (-23489675 : Int) else default)))))

private def g9_12 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 4 then (if code < 3 then (if code == 0 then (18791740 : Int) else default) else (if code == 3 then (-75166960 : Int) else default)) else (if code < 7 then (if code == 4 then (-9395870 : Int) else default) else (if code == 7 then (37583480 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (9395870 : Int) else default) else (if code == 10 then (-28187610 : Int) else default)) else (if code < 12 then (if code == 11 then (-46979350 : Int) else default) else (if code < 13 then (if code == 12 then (18791740 : Int) else default) else (if code == 13 then (-9395870 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (46979350 : Int) else default) else (if code == 15 then (9395870 : Int) else default)) else (if code < 27 then (if code == 17 then (-9395870 : Int) else default) else (if code == 27 then (37583480 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (-65771090 : Int) else default) else (if code == 29 then (-65771090 : Int) else default)) else (if code < 34 then (if code == 33 then (9395870 : Int) else default) else (if code < 35 then (if code == 34 then (56375220 : Int) else default) else (if code == 35 then (9395870 : Int) else default)))))

private def g9_13 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 4 then (if code < 3 then (if code == 0 then (-9395870 : Int) else default) else (if code == 3 then (37583480 : Int) else default)) else (if code < 7 then (if code == 4 then (4697935 : Int) else default) else (if code == 7 then (-18791740 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-4697935 : Int) else default) else (if code == 10 then (14093805 : Int) else default)) else (if code < 12 then (if code == 11 then (23489675 : Int) else default) else (if code < 13 then (if code == 12 then (-9395870 : Int) else default) else (if code == 13 then (4697935 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (-23489675 : Int) else default) else (if code == 15 then (-4697935 : Int) else default)) else (if code < 27 then (if code == 17 then (4697935 : Int) else default) else (if code == 27 then (-18791740 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (32885545 : Int) else default) else (if code == 29 then (32885545 : Int) else default)) else (if code < 34 then (if code == 33 then (-4697935 : Int) else default) else (if code < 35 then (if code == 34 then (-28187610 : Int) else default) else (if code == 35 then (-4697935 : Int) else default)))))

private def g9_14 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 4 then (if code < 3 then (if code == 0 then (46979350 : Int) else default) else (if code == 3 then (-187917400 : Int) else default)) else (if code < 7 then (if code == 4 then (-23489675 : Int) else default) else (if code == 7 then (93958700 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (23489675 : Int) else default) else (if code == 10 then (-70469025 : Int) else default)) else (if code < 12 then (if code == 11 then (-117448375 : Int) else default) else (if code < 13 then (if code == 12 then (46979350 : Int) else default) else (if code == 13 then (-23489675 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (117448375 : Int) else default) else (if code == 15 then (23489675 : Int) else default)) else (if code < 27 then (if code == 17 then (-23489675 : Int) else default) else (if code == 27 then (93958700 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (-164427725 : Int) else default) else (if code == 29 then (-164427725 : Int) else default)) else (if code < 34 then (if code == 33 then (23489675 : Int) else default) else (if code < 35 then (if code == 34 then (140938050 : Int) else default) else (if code == 35 then (23489675 : Int) else default)))))

private def g9_15 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 4 then (if code < 3 then (if code == 0 then (9395870 : Int) else default) else (if code == 3 then (-37583480 : Int) else default)) else (if code < 7 then (if code == 4 then (-4697935 : Int) else default) else (if code == 7 then (18791740 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (4697935 : Int) else default) else (if code == 10 then (-14093805 : Int) else default)) else (if code < 12 then (if code == 11 then (-23489675 : Int) else default) else (if code < 13 then (if code == 12 then (9395870 : Int) else default) else (if code == 13 then (-4697935 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (23489675 : Int) else default) else (if code == 15 then (4697935 : Int) else default)) else (if code < 27 then (if code == 17 then (-4697935 : Int) else default) else (if code == 27 then (18791740 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (-32885545 : Int) else default) else (if code == 29 then (-32885545 : Int) else default)) else (if code < 34 then (if code == 33 then (4697935 : Int) else default) else (if code < 35 then (if code == 34 then (28187610 : Int) else default) else (if code == 35 then (4697935 : Int) else default)))))

private def g9_17 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 4 then (if code < 3 then (if code == 0 then (-9395870 : Int) else default) else (if code == 3 then (37583480 : Int) else default)) else (if code < 7 then (if code == 4 then (4697935 : Int) else default) else (if code == 7 then (-18791740 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-4697935 : Int) else default) else (if code == 10 then (14093805 : Int) else default)) else (if code < 12 then (if code == 11 then (23489675 : Int) else default) else (if code < 13 then (if code == 12 then (-9395870 : Int) else default) else (if code == 13 then (4697935 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (-23489675 : Int) else default) else (if code == 15 then (-4697935 : Int) else default)) else (if code < 27 then (if code == 17 then (4697935 : Int) else default) else (if code == 27 then (-18791740 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (32885545 : Int) else default) else (if code == 29 then (32885545 : Int) else default)) else (if code < 34 then (if code == 33 then (-4697935 : Int) else default) else (if code < 35 then (if code == 34 then (-28187610 : Int) else default) else (if code == 35 then (-4697935 : Int) else default)))))

private def g9_27 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 4 then (if code < 3 then (if code == 0 then (37583480 : Int) else default) else (if code == 3 then (-150333920 : Int) else default)) else (if code < 7 then (if code == 4 then (-18791740 : Int) else default) else (if code == 7 then (75166960 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (18791740 : Int) else default) else (if code == 10 then (-56375220 : Int) else default)) else (if code < 12 then (if code == 11 then (-93958700 : Int) else default) else (if code < 13 then (if code == 12 then (37583480 : Int) else default) else (if code == 13 then (-18791740 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (93958700 : Int) else default) else (if code == 15 then (18791740 : Int) else default)) else (if code < 27 then (if code == 17 then (-18791740 : Int) else default) else (if code == 27 then (75166960 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (-131542180 : Int) else default) else (if code == 29 then (-131542180 : Int) else default)) else (if code < 34 then (if code == 33 then (18791740 : Int) else default) else (if code < 35 then (if code == 34 then (112750440 : Int) else default) else (if code == 35 then (18791740 : Int) else default)))))

private def g9_28 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 4 then (if code < 3 then (if code == 0 then (-65771090 : Int) else default) else (if code == 3 then (263084360 : Int) else default)) else (if code < 7 then (if code == 4 then (32885545 : Int) else default) else (if code == 7 then (-131542180 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-32885545 : Int) else default) else (if code == 10 then (98656635 : Int) else default)) else (if code < 12 then (if code == 11 then (164427725 : Int) else default) else (if code < 13 then (if code == 12 then (-65771090 : Int) else default) else (if code == 13 then (32885545 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (-164427725 : Int) else default) else (if code == 15 then (-32885545 : Int) else default)) else (if code < 27 then (if code == 17 then (32885545 : Int) else default) else (if code == 27 then (-131542180 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (230198815 : Int) else default) else (if code == 29 then (230198815 : Int) else default)) else (if code < 34 then (if code == 33 then (-32885545 : Int) else default) else (if code < 35 then (if code == 34 then (-197313270 : Int) else default) else (if code == 35 then (-32885545 : Int) else default)))))

private def g9_29 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 4 then (if code < 3 then (if code == 0 then (-65771090 : Int) else default) else (if code == 3 then (263084360 : Int) else default)) else (if code < 7 then (if code == 4 then (32885545 : Int) else default) else (if code == 7 then (-131542180 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-32885545 : Int) else default) else (if code == 10 then (98656635 : Int) else default)) else (if code < 12 then (if code == 11 then (164427725 : Int) else default) else (if code < 13 then (if code == 12 then (-65771090 : Int) else default) else (if code == 13 then (32885545 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (-164427725 : Int) else default) else (if code == 15 then (-32885545 : Int) else default)) else (if code < 27 then (if code == 17 then (32885545 : Int) else default) else (if code == 27 then (-131542180 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (230198815 : Int) else default) else (if code == 29 then (230198815 : Int) else default)) else (if code < 34 then (if code == 33 then (-32885545 : Int) else default) else (if code < 35 then (if code == 34 then (-197313270 : Int) else default) else (if code == 35 then (-32885545 : Int) else default)))))

private def g9_33 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 4 then (if code < 3 then (if code == 0 then (9395870 : Int) else default) else (if code == 3 then (-37583480 : Int) else default)) else (if code < 7 then (if code == 4 then (-4697935 : Int) else default) else (if code == 7 then (18791740 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (4697935 : Int) else default) else (if code == 10 then (-14093805 : Int) else default)) else (if code < 12 then (if code == 11 then (-23489675 : Int) else default) else (if code < 13 then (if code == 12 then (9395870 : Int) else default) else (if code == 13 then (-4697935 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (23489675 : Int) else default) else (if code == 15 then (4697935 : Int) else default)) else (if code < 27 then (if code == 17 then (-4697935 : Int) else default) else (if code == 27 then (18791740 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (-32885545 : Int) else default) else (if code == 29 then (-32885545 : Int) else default)) else (if code < 34 then (if code == 33 then (4697935 : Int) else default) else (if code < 35 then (if code == 34 then (28187610 : Int) else default) else (if code == 35 then (4697935 : Int) else default)))))

private def g9_34 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 4 then (if code < 3 then (if code == 0 then (56375220 : Int) else default) else (if code == 3 then (-225500880 : Int) else default)) else (if code < 7 then (if code == 4 then (-28187610 : Int) else default) else (if code == 7 then (112750440 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (28187610 : Int) else default) else (if code == 10 then (-84562830 : Int) else default)) else (if code < 12 then (if code == 11 then (-140938050 : Int) else default) else (if code < 13 then (if code == 12 then (56375220 : Int) else default) else (if code == 13 then (-28187610 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (140938050 : Int) else default) else (if code == 15 then (28187610 : Int) else default)) else (if code < 27 then (if code == 17 then (-28187610 : Int) else default) else (if code == 27 then (112750440 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (-197313270 : Int) else default) else (if code == 29 then (-197313270 : Int) else default)) else (if code < 34 then (if code == 33 then (28187610 : Int) else default) else (if code < 35 then (if code == 34 then (169125660 : Int) else default) else (if code == 35 then (28187610 : Int) else default)))))

private def g9_35 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 4 then (if code < 3 then (if code == 0 then (9395870 : Int) else default) else (if code == 3 then (-37583480 : Int) else default)) else (if code < 7 then (if code == 4 then (-4697935 : Int) else default) else (if code == 7 then (18791740 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (4697935 : Int) else default) else (if code == 10 then (-14093805 : Int) else default)) else (if code < 12 then (if code == 11 then (-23489675 : Int) else default) else (if code < 13 then (if code == 12 then (9395870 : Int) else default) else (if code == 13 then (-4697935 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (23489675 : Int) else default) else (if code == 15 then (4697935 : Int) else default)) else (if code < 27 then (if code == 17 then (-4697935 : Int) else default) else (if code == 27 then (18791740 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (-32885545 : Int) else default) else (if code == 29 then (-32885545 : Int) else default)) else (if code < 34 then (if code == 33 then (4697935 : Int) else default) else (if code < 35 then (if code == 34 then (28187610 : Int) else default) else (if code == 35 then (4697935 : Int) else default)))))

private def pair9 (x y : Nat) : Int := match x with
  | 0 => g9_0 y
  | 3 => g9_3 y
  | 4 => g9_4 y
  | 7 => g9_7 y
  | 9 => g9_9 y
  | 10 => g9_10 y
  | 11 => g9_11 y
  | 12 => g9_12 y
  | 13 => g9_13 y
  | 14 => g9_14 y
  | 15 => g9_15 y
  | 17 => g9_17 y
  | 27 => g9_27 y
  | 28 => g9_28 y
  | 29 => g9_29 y
  | 33 => g9_33 y
  | 34 => g9_34 y
  | 35 => g9_35 y
  | _ => 0

private def g11_0 (code : Nat) : Int :=
  if code < 16 then (if code < 7 then (if code < 4 then (if code == 0 then (49437344 : Int) else default) else (if code < 6 then (if code == 4 then (-49437344 : Int) else default) else (if code == 6 then (-12359336 : Int) else default))) else (if code < 12 then (if code < 11 then (if code == 7 then (24718672 : Int) else default) else (if code == 11 then (-49437344 : Int) else default)) else (if code < 13 then (if code == 12 then (98874688 : Int) else default) else (if code == 13 then (-12359336 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code == 16 then (-12359336 : Int) else default) else (if code < 27 then (if code == 17 then (12359336 : Int) else default) else (if code == 27 then (24718672 : Int) else default))) else (if code < 34 then (if code < 29 then (if code == 28 then (37078008 : Int) else default) else (if code == 29 then (-98874688 : Int) else default)) else (if code < 35 then (if code == 34 then (24718672 : Int) else default) else (if code == 35 then (37078008 : Int) else default))))

private def g11_4 (code : Nat) : Int :=
  if code < 16 then (if code < 7 then (if code < 4 then (if code == 0 then (-49437344 : Int) else default) else (if code < 6 then (if code == 4 then (49437344 : Int) else default) else (if code == 6 then (12359336 : Int) else default))) else (if code < 12 then (if code < 11 then (if code == 7 then (-24718672 : Int) else default) else (if code == 11 then (49437344 : Int) else default)) else (if code < 13 then (if code == 12 then (-98874688 : Int) else default) else (if code == 13 then (12359336 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code == 16 then (12359336 : Int) else default) else (if code < 27 then (if code == 17 then (-12359336 : Int) else default) else (if code == 27 then (-24718672 : Int) else default))) else (if code < 34 then (if code < 29 then (if code == 28 then (-37078008 : Int) else default) else (if code == 29 then (98874688 : Int) else default)) else (if code < 35 then (if code == 34 then (-24718672 : Int) else default) else (if code == 35 then (-37078008 : Int) else default))))

private def g11_6 (code : Nat) : Int :=
  if code < 16 then (if code < 7 then (if code < 4 then (if code == 0 then (-12359336 : Int) else default) else (if code < 6 then (if code == 4 then (12359336 : Int) else default) else (if code == 6 then (3089834 : Int) else default))) else (if code < 12 then (if code < 11 then (if code == 7 then (-6179668 : Int) else default) else (if code == 11 then (12359336 : Int) else default)) else (if code < 13 then (if code == 12 then (-24718672 : Int) else default) else (if code == 13 then (3089834 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code == 16 then (3089834 : Int) else default) else (if code < 27 then (if code == 17 then (-3089834 : Int) else default) else (if code == 27 then (-6179668 : Int) else default))) else (if code < 34 then (if code < 29 then (if code == 28 then (-9269502 : Int) else default) else (if code == 29 then (24718672 : Int) else default)) else (if code < 35 then (if code == 34 then (-6179668 : Int) else default) else (if code == 35 then (-9269502 : Int) else default))))

private def g11_7 (code : Nat) : Int :=
  if code < 16 then (if code < 7 then (if code < 4 then (if code == 0 then (24718672 : Int) else default) else (if code < 6 then (if code == 4 then (-24718672 : Int) else default) else (if code == 6 then (-6179668 : Int) else default))) else (if code < 12 then (if code < 11 then (if code == 7 then (12359336 : Int) else default) else (if code == 11 then (-24718672 : Int) else default)) else (if code < 13 then (if code == 12 then (49437344 : Int) else default) else (if code == 13 then (-6179668 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code == 16 then (-6179668 : Int) else default) else (if code < 27 then (if code == 17 then (6179668 : Int) else default) else (if code == 27 then (12359336 : Int) else default))) else (if code < 34 then (if code < 29 then (if code == 28 then (18539004 : Int) else default) else (if code == 29 then (-49437344 : Int) else default)) else (if code < 35 then (if code == 34 then (12359336 : Int) else default) else (if code == 35 then (18539004 : Int) else default))))

private def g11_11 (code : Nat) : Int :=
  if code < 16 then (if code < 7 then (if code < 4 then (if code == 0 then (-49437344 : Int) else default) else (if code < 6 then (if code == 4 then (49437344 : Int) else default) else (if code == 6 then (12359336 : Int) else default))) else (if code < 12 then (if code < 11 then (if code == 7 then (-24718672 : Int) else default) else (if code == 11 then (49437344 : Int) else default)) else (if code < 13 then (if code == 12 then (-98874688 : Int) else default) else (if code == 13 then (12359336 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code == 16 then (12359336 : Int) else default) else (if code < 27 then (if code == 17 then (-12359336 : Int) else default) else (if code == 27 then (-24718672 : Int) else default))) else (if code < 34 then (if code < 29 then (if code == 28 then (-37078008 : Int) else default) else (if code == 29 then (98874688 : Int) else default)) else (if code < 35 then (if code == 34 then (-24718672 : Int) else default) else (if code == 35 then (-37078008 : Int) else default))))

private def g11_12 (code : Nat) : Int :=
  if code < 16 then (if code < 7 then (if code < 4 then (if code == 0 then (98874688 : Int) else default) else (if code < 6 then (if code == 4 then (-98874688 : Int) else default) else (if code == 6 then (-24718672 : Int) else default))) else (if code < 12 then (if code < 11 then (if code == 7 then (49437344 : Int) else default) else (if code == 11 then (-98874688 : Int) else default)) else (if code < 13 then (if code == 12 then (197749376 : Int) else default) else (if code == 13 then (-24718672 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code == 16 then (-24718672 : Int) else default) else (if code < 27 then (if code == 17 then (24718672 : Int) else default) else (if code == 27 then (49437344 : Int) else default))) else (if code < 34 then (if code < 29 then (if code == 28 then (74156016 : Int) else default) else (if code == 29 then (-197749376 : Int) else default)) else (if code < 35 then (if code == 34 then (49437344 : Int) else default) else (if code == 35 then (74156016 : Int) else default))))

private def g11_13 (code : Nat) : Int :=
  if code < 16 then (if code < 7 then (if code < 4 then (if code == 0 then (-12359336 : Int) else default) else (if code < 6 then (if code == 4 then (12359336 : Int) else default) else (if code == 6 then (3089834 : Int) else default))) else (if code < 12 then (if code < 11 then (if code == 7 then (-6179668 : Int) else default) else (if code == 11 then (12359336 : Int) else default)) else (if code < 13 then (if code == 12 then (-24718672 : Int) else default) else (if code == 13 then (3089834 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code == 16 then (3089834 : Int) else default) else (if code < 27 then (if code == 17 then (-3089834 : Int) else default) else (if code == 27 then (-6179668 : Int) else default))) else (if code < 34 then (if code < 29 then (if code == 28 then (-9269502 : Int) else default) else (if code == 29 then (24718672 : Int) else default)) else (if code < 35 then (if code == 34 then (-6179668 : Int) else default) else (if code == 35 then (-9269502 : Int) else default))))

private def g11_16 (code : Nat) : Int :=
  if code < 16 then (if code < 7 then (if code < 4 then (if code == 0 then (-12359336 : Int) else default) else (if code < 6 then (if code == 4 then (12359336 : Int) else default) else (if code == 6 then (3089834 : Int) else default))) else (if code < 12 then (if code < 11 then (if code == 7 then (-6179668 : Int) else default) else (if code == 11 then (12359336 : Int) else default)) else (if code < 13 then (if code == 12 then (-24718672 : Int) else default) else (if code == 13 then (3089834 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code == 16 then (3089834 : Int) else default) else (if code < 27 then (if code == 17 then (-3089834 : Int) else default) else (if code == 27 then (-6179668 : Int) else default))) else (if code < 34 then (if code < 29 then (if code == 28 then (-9269502 : Int) else default) else (if code == 29 then (24718672 : Int) else default)) else (if code < 35 then (if code == 34 then (-6179668 : Int) else default) else (if code == 35 then (-9269502 : Int) else default))))

private def g11_17 (code : Nat) : Int :=
  if code < 16 then (if code < 7 then (if code < 4 then (if code == 0 then (12359336 : Int) else default) else (if code < 6 then (if code == 4 then (-12359336 : Int) else default) else (if code == 6 then (-3089834 : Int) else default))) else (if code < 12 then (if code < 11 then (if code == 7 then (6179668 : Int) else default) else (if code == 11 then (-12359336 : Int) else default)) else (if code < 13 then (if code == 12 then (24718672 : Int) else default) else (if code == 13 then (-3089834 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code == 16 then (-3089834 : Int) else default) else (if code < 27 then (if code == 17 then (3089834 : Int) else default) else (if code == 27 then (6179668 : Int) else default))) else (if code < 34 then (if code < 29 then (if code == 28 then (9269502 : Int) else default) else (if code == 29 then (-24718672 : Int) else default)) else (if code < 35 then (if code == 34 then (6179668 : Int) else default) else (if code == 35 then (9269502 : Int) else default))))

private def g11_27 (code : Nat) : Int :=
  if code < 16 then (if code < 7 then (if code < 4 then (if code == 0 then (24718672 : Int) else default) else (if code < 6 then (if code == 4 then (-24718672 : Int) else default) else (if code == 6 then (-6179668 : Int) else default))) else (if code < 12 then (if code < 11 then (if code == 7 then (12359336 : Int) else default) else (if code == 11 then (-24718672 : Int) else default)) else (if code < 13 then (if code == 12 then (49437344 : Int) else default) else (if code == 13 then (-6179668 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code == 16 then (-6179668 : Int) else default) else (if code < 27 then (if code == 17 then (6179668 : Int) else default) else (if code == 27 then (12359336 : Int) else default))) else (if code < 34 then (if code < 29 then (if code == 28 then (18539004 : Int) else default) else (if code == 29 then (-49437344 : Int) else default)) else (if code < 35 then (if code == 34 then (12359336 : Int) else default) else (if code == 35 then (18539004 : Int) else default))))

private def g11_28 (code : Nat) : Int :=
  if code < 16 then (if code < 7 then (if code < 4 then (if code == 0 then (37078008 : Int) else default) else (if code < 6 then (if code == 4 then (-37078008 : Int) else default) else (if code == 6 then (-9269502 : Int) else default))) else (if code < 12 then (if code < 11 then (if code == 7 then (18539004 : Int) else default) else (if code == 11 then (-37078008 : Int) else default)) else (if code < 13 then (if code == 12 then (74156016 : Int) else default) else (if code == 13 then (-9269502 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code == 16 then (-9269502 : Int) else default) else (if code < 27 then (if code == 17 then (9269502 : Int) else default) else (if code == 27 then (18539004 : Int) else default))) else (if code < 34 then (if code < 29 then (if code == 28 then (27808506 : Int) else default) else (if code == 29 then (-74156016 : Int) else default)) else (if code < 35 then (if code == 34 then (18539004 : Int) else default) else (if code == 35 then (27808506 : Int) else default))))

private def g11_29 (code : Nat) : Int :=
  if code < 16 then (if code < 7 then (if code < 4 then (if code == 0 then (-98874688 : Int) else default) else (if code < 6 then (if code == 4 then (98874688 : Int) else default) else (if code == 6 then (24718672 : Int) else default))) else (if code < 12 then (if code < 11 then (if code == 7 then (-49437344 : Int) else default) else (if code == 11 then (98874688 : Int) else default)) else (if code < 13 then (if code == 12 then (-197749376 : Int) else default) else (if code == 13 then (24718672 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code == 16 then (24718672 : Int) else default) else (if code < 27 then (if code == 17 then (-24718672 : Int) else default) else (if code == 27 then (-49437344 : Int) else default))) else (if code < 34 then (if code < 29 then (if code == 28 then (-74156016 : Int) else default) else (if code == 29 then (197749376 : Int) else default)) else (if code < 35 then (if code == 34 then (-49437344 : Int) else default) else (if code == 35 then (-74156016 : Int) else default))))

private def g11_34 (code : Nat) : Int :=
  if code < 16 then (if code < 7 then (if code < 4 then (if code == 0 then (24718672 : Int) else default) else (if code < 6 then (if code == 4 then (-24718672 : Int) else default) else (if code == 6 then (-6179668 : Int) else default))) else (if code < 12 then (if code < 11 then (if code == 7 then (12359336 : Int) else default) else (if code == 11 then (-24718672 : Int) else default)) else (if code < 13 then (if code == 12 then (49437344 : Int) else default) else (if code == 13 then (-6179668 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code == 16 then (-6179668 : Int) else default) else (if code < 27 then (if code == 17 then (6179668 : Int) else default) else (if code == 27 then (12359336 : Int) else default))) else (if code < 34 then (if code < 29 then (if code == 28 then (18539004 : Int) else default) else (if code == 29 then (-49437344 : Int) else default)) else (if code < 35 then (if code == 34 then (12359336 : Int) else default) else (if code == 35 then (18539004 : Int) else default))))

private def g11_35 (code : Nat) : Int :=
  if code < 16 then (if code < 7 then (if code < 4 then (if code == 0 then (37078008 : Int) else default) else (if code < 6 then (if code == 4 then (-37078008 : Int) else default) else (if code == 6 then (-9269502 : Int) else default))) else (if code < 12 then (if code < 11 then (if code == 7 then (18539004 : Int) else default) else (if code == 11 then (-37078008 : Int) else default)) else (if code < 13 then (if code == 12 then (74156016 : Int) else default) else (if code == 13 then (-9269502 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code == 16 then (-9269502 : Int) else default) else (if code < 27 then (if code == 17 then (9269502 : Int) else default) else (if code == 27 then (18539004 : Int) else default))) else (if code < 34 then (if code < 29 then (if code == 28 then (27808506 : Int) else default) else (if code == 29 then (-74156016 : Int) else default)) else (if code < 35 then (if code == 34 then (18539004 : Int) else default) else (if code == 35 then (27808506 : Int) else default))))

private def pair11 (x y : Nat) : Int := match x with
  | 0 => g11_0 y
  | 4 => g11_4 y
  | 6 => g11_6 y
  | 7 => g11_7 y
  | 11 => g11_11 y
  | 12 => g11_12 y
  | 13 => g11_13 y
  | 16 => g11_16 y
  | 17 => g11_17 y
  | 27 => g11_27 y
  | 28 => g11_28 y
  | 29 => g11_29 y
  | 34 => g11_34 y
  | 35 => g11_35 y
  | _ => 0

private def g16_0 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 5 then (if code < 1 then (if code == 0 then (46840400 : Int) else default) else (if code == 1 then (119443020 : Int) else default)) else (if code < 6 then (if code == 5 then (16394140 : Int) else default) else (if code < 8 then (if code == 6 then (-299778560 : Int) else default) else (if code == 8 then (177993520 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-28104240 : Int) else default) else (if code == 10 then (-28104240 : Int) else default)) else (if code < 12 then (if code == 11 then (2342020 : Int) else default) else (if code < 13 then (if code == 12 then (65576560 : Int) else default) else (if code == 13 then (-60892520 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (11710100 : Int) else default) else (if code == 15 then (-7026060 : Int) else default)) else (if code < 27 then (if code == 17 then (86654740 : Int) else default) else (if code < 28 then (if code == 27 then (-114758980 : Int) else default) else (if code == 28 then (199071700 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (110074940 : Int) else default) else (if code == 31 then (-168625440 : Int) else default)) else (if code < 33 then (if code == 32 then (81970700 : Int) else default) else (if code < 35 then (if code == 33 then (-42156360 : Int) else default) else (if code == 35 then (-2342020 : Int) else default)))))

private def g16_1 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 5 then (if code < 1 then (if code == 0 then (119443020 : Int) else default) else (if code == 1 then (304579701 : Int) else default)) else (if code < 6 then (if code == 5 then (41805057 : Int) else default) else (if code < 8 then (if code == 6 then (-764435328 : Int) else default) else (if code == 8 then (453883476 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-71665812 : Int) else default) else (if code == 10 then (-71665812 : Int) else default)) else (if code < 12 then (if code == 11 then (5972151 : Int) else default) else (if code < 13 then (if code == 12 then (167220228 : Int) else default) else (if code == 13 then (-155275926 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (29860755 : Int) else default) else (if code == 15 then (-17916453 : Int) else default)) else (if code < 27 then (if code == 17 then (220969587 : Int) else default) else (if code < 28 then (if code == 27 then (-292635399 : Int) else default) else (if code == 28 then (507632835 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (280691097 : Int) else default) else (if code == 31 then (-429994872 : Int) else default)) else (if code < 33 then (if code == 32 then (209025285 : Int) else default) else (if code < 35 then (if code == 33 then (-107498718 : Int) else default) else (if code == 35 then (-5972151 : Int) else default)))))

private def g16_5 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 5 then (if code < 1 then (if code == 0 then (16394140 : Int) else default) else (if code == 1 then (41805057 : Int) else default)) else (if code < 6 then (if code == 5 then (5737949 : Int) else default) else (if code < 8 then (if code == 6 then (-104922496 : Int) else default) else (if code == 8 then (62297732 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-9836484 : Int) else default) else (if code == 10 then (-9836484 : Int) else default)) else (if code < 12 then (if code == 11 then (819707 : Int) else default) else (if code < 13 then (if code == 12 then (22951796 : Int) else default) else (if code == 13 then (-21312382 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (4098535 : Int) else default) else (if code == 15 then (-2459121 : Int) else default)) else (if code < 27 then (if code == 17 then (30329159 : Int) else default) else (if code < 28 then (if code == 27 then (-40165643 : Int) else default) else (if code == 28 then (69675095 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (38526229 : Int) else default) else (if code == 31 then (-59018904 : Int) else default)) else (if code < 33 then (if code == 32 then (28689745 : Int) else default) else (if code < 35 then (if code == 33 then (-14754726 : Int) else default) else (if code == 35 then (-819707 : Int) else default)))))

private def g16_6 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 5 then (if code < 1 then (if code == 0 then (-299778560 : Int) else default) else (if code == 1 then (-764435328 : Int) else default)) else (if code < 6 then (if code == 5 then (-104922496 : Int) else default) else (if code < 8 then (if code == 6 then (1918582784 : Int) else default) else (if code == 8 then (-1139158528 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (179867136 : Int) else default) else (if code == 10 then (179867136 : Int) else default)) else (if code < 12 then (if code == 11 then (-14988928 : Int) else default) else (if code < 13 then (if code == 12 then (-419689984 : Int) else default) else (if code == 13 then (389712128 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (-74944640 : Int) else default) else (if code == 15 then (44966784 : Int) else default)) else (if code < 27 then (if code == 17 then (-554590336 : Int) else default) else (if code < 28 then (if code == 27 then (734457472 : Int) else default) else (if code == 28 then (-1274058880 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (-704479616 : Int) else default) else (if code == 31 then (1079202816 : Int) else default)) else (if code < 33 then (if code == 32 then (-524612480 : Int) else default) else (if code < 35 then (if code == 33 then (269800704 : Int) else default) else (if code == 35 then (14988928 : Int) else default)))))

private def g16_8 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 5 then (if code < 1 then (if code == 0 then (177993520 : Int) else default) else (if code == 1 then (453883476 : Int) else default)) else (if code < 6 then (if code == 5 then (62297732 : Int) else default) else (if code < 8 then (if code == 6 then (-1139158528 : Int) else default) else (if code == 8 then (676375376 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-106796112 : Int) else default) else (if code == 10 then (-106796112 : Int) else default)) else (if code < 12 then (if code == 11 then (8899676 : Int) else default) else (if code < 13 then (if code == 12 then (249190928 : Int) else default) else (if code == 13 then (-231391576 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (44498380 : Int) else default) else (if code == 15 then (-26699028 : Int) else default)) else (if code < 27 then (if code == 17 then (329288012 : Int) else default) else (if code < 28 then (if code == 27 then (-436084124 : Int) else default) else (if code == 28 then (756472460 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (418284772 : Int) else default) else (if code == 31 then (-640776672 : Int) else default)) else (if code < 33 then (if code == 32 then (311488660 : Int) else default) else (if code < 35 then (if code == 33 then (-160194168 : Int) else default) else (if code == 35 then (-8899676 : Int) else default)))))

private def g16_9 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 5 then (if code < 1 then (if code == 0 then (-28104240 : Int) else default) else (if code == 1 then (-71665812 : Int) else default)) else (if code < 6 then (if code == 5 then (-9836484 : Int) else default) else (if code < 8 then (if code == 6 then (179867136 : Int) else default) else (if code == 8 then (-106796112 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (16862544 : Int) else default) else (if code == 10 then (16862544 : Int) else default)) else (if code < 12 then (if code == 11 then (-1405212 : Int) else default) else (if code < 13 then (if code == 12 then (-39345936 : Int) else default) else (if code == 13 then (36535512 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (-7026060 : Int) else default) else (if code == 15 then (4215636 : Int) else default)) else (if code < 27 then (if code == 17 then (-51992844 : Int) else default) else (if code < 28 then (if code == 27 then (68855388 : Int) else default) else (if code == 28 then (-119443020 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (-66044964 : Int) else default) else (if code == 31 then (101175264 : Int) else default)) else (if code < 33 then (if code == 32 then (-49182420 : Int) else default) else (if code < 35 then (if code == 33 then (25293816 : Int) else default) else (if code == 35 then (1405212 : Int) else default)))))

private def g16_10 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 5 then (if code < 1 then (if code == 0 then (-28104240 : Int) else default) else (if code == 1 then (-71665812 : Int) else default)) else (if code < 6 then (if code == 5 then (-9836484 : Int) else default) else (if code < 8 then (if code == 6 then (179867136 : Int) else default) else (if code == 8 then (-106796112 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (16862544 : Int) else default) else (if code == 10 then (16862544 : Int) else default)) else (if code < 12 then (if code == 11 then (-1405212 : Int) else default) else (if code < 13 then (if code == 12 then (-39345936 : Int) else default) else (if code == 13 then (36535512 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (-7026060 : Int) else default) else (if code == 15 then (4215636 : Int) else default)) else (if code < 27 then (if code == 17 then (-51992844 : Int) else default) else (if code < 28 then (if code == 27 then (68855388 : Int) else default) else (if code == 28 then (-119443020 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (-66044964 : Int) else default) else (if code == 31 then (101175264 : Int) else default)) else (if code < 33 then (if code == 32 then (-49182420 : Int) else default) else (if code < 35 then (if code == 33 then (25293816 : Int) else default) else (if code == 35 then (1405212 : Int) else default)))))

private def g16_11 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 5 then (if code < 1 then (if code == 0 then (2342020 : Int) else default) else (if code == 1 then (5972151 : Int) else default)) else (if code < 6 then (if code == 5 then (819707 : Int) else default) else (if code < 8 then (if code == 6 then (-14988928 : Int) else default) else (if code == 8 then (8899676 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-1405212 : Int) else default) else (if code == 10 then (-1405212 : Int) else default)) else (if code < 12 then (if code == 11 then (117101 : Int) else default) else (if code < 13 then (if code == 12 then (3278828 : Int) else default) else (if code == 13 then (-3044626 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (585505 : Int) else default) else (if code == 15 then (-351303 : Int) else default)) else (if code < 27 then (if code == 17 then (4332737 : Int) else default) else (if code < 28 then (if code == 27 then (-5737949 : Int) else default) else (if code == 28 then (9953585 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (5503747 : Int) else default) else (if code == 31 then (-8431272 : Int) else default)) else (if code < 33 then (if code == 32 then (4098535 : Int) else default) else (if code < 35 then (if code == 33 then (-2107818 : Int) else default) else (if code == 35 then (-117101 : Int) else default)))))

private def g16_12 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 5 then (if code < 1 then (if code == 0 then (65576560 : Int) else default) else (if code == 1 then (167220228 : Int) else default)) else (if code < 6 then (if code == 5 then (22951796 : Int) else default) else (if code < 8 then (if code == 6 then (-419689984 : Int) else default) else (if code == 8 then (249190928 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-39345936 : Int) else default) else (if code == 10 then (-39345936 : Int) else default)) else (if code < 12 then (if code == 11 then (3278828 : Int) else default) else (if code < 13 then (if code == 12 then (91807184 : Int) else default) else (if code == 13 then (-85249528 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (16394140 : Int) else default) else (if code == 15 then (-9836484 : Int) else default)) else (if code < 27 then (if code == 17 then (121316636 : Int) else default) else (if code < 28 then (if code == 27 then (-160662572 : Int) else default) else (if code == 28 then (278700380 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (154104916 : Int) else default) else (if code == 31 then (-236075616 : Int) else default)) else (if code < 33 then (if code == 32 then (114758980 : Int) else default) else (if code < 35 then (if code == 33 then (-59018904 : Int) else default) else (if code == 35 then (-3278828 : Int) else default)))))

private def g16_13 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 5 then (if code < 1 then (if code == 0 then (-60892520 : Int) else default) else (if code == 1 then (-155275926 : Int) else default)) else (if code < 6 then (if code == 5 then (-21312382 : Int) else default) else (if code < 8 then (if code == 6 then (389712128 : Int) else default) else (if code == 8 then (-231391576 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (36535512 : Int) else default) else (if code == 10 then (36535512 : Int) else default)) else (if code < 12 then (if code == 11 then (-3044626 : Int) else default) else (if code < 13 then (if code == 12 then (-85249528 : Int) else default) else (if code == 13 then (79160276 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (-15223130 : Int) else default) else (if code == 15 then (9133878 : Int) else default)) else (if code < 27 then (if code == 17 then (-112651162 : Int) else default) else (if code < 28 then (if code == 27 then (149186674 : Int) else default) else (if code == 28 then (-258793210 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (-143097422 : Int) else default) else (if code == 31 then (219213072 : Int) else default)) else (if code < 33 then (if code == 32 then (-106561910 : Int) else default) else (if code < 35 then (if code == 33 then (54803268 : Int) else default) else (if code == 35 then (3044626 : Int) else default)))))

private def g16_14 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 5 then (if code < 1 then (if code == 0 then (11710100 : Int) else default) else (if code == 1 then (29860755 : Int) else default)) else (if code < 6 then (if code == 5 then (4098535 : Int) else default) else (if code < 8 then (if code == 6 then (-74944640 : Int) else default) else (if code == 8 then (44498380 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-7026060 : Int) else default) else (if code == 10 then (-7026060 : Int) else default)) else (if code < 12 then (if code == 11 then (585505 : Int) else default) else (if code < 13 then (if code == 12 then (16394140 : Int) else default) else (if code == 13 then (-15223130 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (2927525 : Int) else default) else (if code == 15 then (-1756515 : Int) else default)) else (if code < 27 then (if code == 17 then (21663685 : Int) else default) else (if code < 28 then (if code == 27 then (-28689745 : Int) else default) else (if code == 28 then (49767925 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (27518735 : Int) else default) else (if code == 31 then (-42156360 : Int) else default)) else (if code < 33 then (if code == 32 then (20492675 : Int) else default) else (if code < 35 then (if code == 33 then (-10539090 : Int) else default) else (if code == 35 then (-585505 : Int) else default)))))

private def g16_15 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 5 then (if code < 1 then (if code == 0 then (-7026060 : Int) else default) else (if code == 1 then (-17916453 : Int) else default)) else (if code < 6 then (if code == 5 then (-2459121 : Int) else default) else (if code < 8 then (if code == 6 then (44966784 : Int) else default) else (if code == 8 then (-26699028 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (4215636 : Int) else default) else (if code == 10 then (4215636 : Int) else default)) else (if code < 12 then (if code == 11 then (-351303 : Int) else default) else (if code < 13 then (if code == 12 then (-9836484 : Int) else default) else (if code == 13 then (9133878 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (-1756515 : Int) else default) else (if code == 15 then (1053909 : Int) else default)) else (if code < 27 then (if code == 17 then (-12998211 : Int) else default) else (if code < 28 then (if code == 27 then (17213847 : Int) else default) else (if code == 28 then (-29860755 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (-16511241 : Int) else default) else (if code == 31 then (25293816 : Int) else default)) else (if code < 33 then (if code == 32 then (-12295605 : Int) else default) else (if code < 35 then (if code == 33 then (6323454 : Int) else default) else (if code == 35 then (351303 : Int) else default)))))

private def g16_17 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 5 then (if code < 1 then (if code == 0 then (86654740 : Int) else default) else (if code == 1 then (220969587 : Int) else default)) else (if code < 6 then (if code == 5 then (30329159 : Int) else default) else (if code < 8 then (if code == 6 then (-554590336 : Int) else default) else (if code == 8 then (329288012 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-51992844 : Int) else default) else (if code == 10 then (-51992844 : Int) else default)) else (if code < 12 then (if code == 11 then (4332737 : Int) else default) else (if code < 13 then (if code == 12 then (121316636 : Int) else default) else (if code == 13 then (-112651162 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (21663685 : Int) else default) else (if code == 15 then (-12998211 : Int) else default)) else (if code < 27 then (if code == 17 then (160311269 : Int) else default) else (if code < 28 then (if code == 27 then (-212304113 : Int) else default) else (if code == 28 then (368282645 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (203638639 : Int) else default) else (if code == 31 then (-311957064 : Int) else default)) else (if code < 33 then (if code == 32 then (151645795 : Int) else default) else (if code < 35 then (if code == 33 then (-77989266 : Int) else default) else (if code == 35 then (-4332737 : Int) else default)))))

private def g16_27 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 5 then (if code < 1 then (if code == 0 then (-114758980 : Int) else default) else (if code == 1 then (-292635399 : Int) else default)) else (if code < 6 then (if code == 5 then (-40165643 : Int) else default) else (if code < 8 then (if code == 6 then (734457472 : Int) else default) else (if code == 8 then (-436084124 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (68855388 : Int) else default) else (if code == 10 then (68855388 : Int) else default)) else (if code < 12 then (if code == 11 then (-5737949 : Int) else default) else (if code < 13 then (if code == 12 then (-160662572 : Int) else default) else (if code == 13 then (149186674 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (-28689745 : Int) else default) else (if code == 15 then (17213847 : Int) else default)) else (if code < 27 then (if code == 17 then (-212304113 : Int) else default) else (if code < 28 then (if code == 27 then (281159501 : Int) else default) else (if code == 28 then (-487725665 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (-269683603 : Int) else default) else (if code == 31 then (413132328 : Int) else default)) else (if code < 33 then (if code == 32 then (-200828215 : Int) else default) else (if code < 35 then (if code == 33 then (103283082 : Int) else default) else (if code == 35 then (5737949 : Int) else default)))))

private def g16_28 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 5 then (if code < 1 then (if code == 0 then (199071700 : Int) else default) else (if code == 1 then (507632835 : Int) else default)) else (if code < 6 then (if code == 5 then (69675095 : Int) else default) else (if code < 8 then (if code == 6 then (-1274058880 : Int) else default) else (if code == 8 then (756472460 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-119443020 : Int) else default) else (if code == 10 then (-119443020 : Int) else default)) else (if code < 12 then (if code == 11 then (9953585 : Int) else default) else (if code < 13 then (if code == 12 then (278700380 : Int) else default) else (if code == 13 then (-258793210 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (49767925 : Int) else default) else (if code == 15 then (-29860755 : Int) else default)) else (if code < 27 then (if code == 17 then (368282645 : Int) else default) else (if code < 28 then (if code == 27 then (-487725665 : Int) else default) else (if code == 28 then (846054725 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (467818495 : Int) else default) else (if code == 31 then (-716658120 : Int) else default)) else (if code < 33 then (if code == 32 then (348375475 : Int) else default) else (if code < 35 then (if code == 33 then (-179164530 : Int) else default) else (if code == 35 then (-9953585 : Int) else default)))))

private def g16_30 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 5 then (if code < 1 then (if code == 0 then (110074940 : Int) else default) else (if code == 1 then (280691097 : Int) else default)) else (if code < 6 then (if code == 5 then (38526229 : Int) else default) else (if code < 8 then (if code == 6 then (-704479616 : Int) else default) else (if code == 8 then (418284772 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-66044964 : Int) else default) else (if code == 10 then (-66044964 : Int) else default)) else (if code < 12 then (if code == 11 then (5503747 : Int) else default) else (if code < 13 then (if code == 12 then (154104916 : Int) else default) else (if code == 13 then (-143097422 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (27518735 : Int) else default) else (if code == 15 then (-16511241 : Int) else default)) else (if code < 27 then (if code == 17 then (203638639 : Int) else default) else (if code < 28 then (if code == 27 then (-269683603 : Int) else default) else (if code == 28 then (467818495 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (258676109 : Int) else default) else (if code == 31 then (-396269784 : Int) else default)) else (if code < 33 then (if code == 32 then (192631145 : Int) else default) else (if code < 35 then (if code == 33 then (-99067446 : Int) else default) else (if code == 35 then (-5503747 : Int) else default)))))

private def g16_31 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 5 then (if code < 1 then (if code == 0 then (-168625440 : Int) else default) else (if code == 1 then (-429994872 : Int) else default)) else (if code < 6 then (if code == 5 then (-59018904 : Int) else default) else (if code < 8 then (if code == 6 then (1079202816 : Int) else default) else (if code == 8 then (-640776672 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (101175264 : Int) else default) else (if code == 10 then (101175264 : Int) else default)) else (if code < 12 then (if code == 11 then (-8431272 : Int) else default) else (if code < 13 then (if code == 12 then (-236075616 : Int) else default) else (if code == 13 then (219213072 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (-42156360 : Int) else default) else (if code == 15 then (25293816 : Int) else default)) else (if code < 27 then (if code == 17 then (-311957064 : Int) else default) else (if code < 28 then (if code == 27 then (413132328 : Int) else default) else (if code == 28 then (-716658120 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (-396269784 : Int) else default) else (if code == 31 then (607051584 : Int) else default)) else (if code < 33 then (if code == 32 then (-295094520 : Int) else default) else (if code < 35 then (if code == 33 then (151762896 : Int) else default) else (if code == 35 then (8431272 : Int) else default)))))

private def g16_32 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 5 then (if code < 1 then (if code == 0 then (81970700 : Int) else default) else (if code == 1 then (209025285 : Int) else default)) else (if code < 6 then (if code == 5 then (28689745 : Int) else default) else (if code < 8 then (if code == 6 then (-524612480 : Int) else default) else (if code == 8 then (311488660 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-49182420 : Int) else default) else (if code == 10 then (-49182420 : Int) else default)) else (if code < 12 then (if code == 11 then (4098535 : Int) else default) else (if code < 13 then (if code == 12 then (114758980 : Int) else default) else (if code == 13 then (-106561910 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (20492675 : Int) else default) else (if code == 15 then (-12295605 : Int) else default)) else (if code < 27 then (if code == 17 then (151645795 : Int) else default) else (if code < 28 then (if code == 27 then (-200828215 : Int) else default) else (if code == 28 then (348375475 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (192631145 : Int) else default) else (if code == 31 then (-295094520 : Int) else default)) else (if code < 33 then (if code == 32 then (143448725 : Int) else default) else (if code < 35 then (if code == 33 then (-73773630 : Int) else default) else (if code == 35 then (-4098535 : Int) else default)))))

private def g16_33 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 5 then (if code < 1 then (if code == 0 then (-42156360 : Int) else default) else (if code == 1 then (-107498718 : Int) else default)) else (if code < 6 then (if code == 5 then (-14754726 : Int) else default) else (if code < 8 then (if code == 6 then (269800704 : Int) else default) else (if code == 8 then (-160194168 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (25293816 : Int) else default) else (if code == 10 then (25293816 : Int) else default)) else (if code < 12 then (if code == 11 then (-2107818 : Int) else default) else (if code < 13 then (if code == 12 then (-59018904 : Int) else default) else (if code == 13 then (54803268 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (-10539090 : Int) else default) else (if code == 15 then (6323454 : Int) else default)) else (if code < 27 then (if code == 17 then (-77989266 : Int) else default) else (if code < 28 then (if code == 27 then (103283082 : Int) else default) else (if code == 28 then (-179164530 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (-99067446 : Int) else default) else (if code == 31 then (151762896 : Int) else default)) else (if code < 33 then (if code == 32 then (-73773630 : Int) else default) else (if code < 35 then (if code == 33 then (37940724 : Int) else default) else (if code == 35 then (2107818 : Int) else default)))))

private def g16_35 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 5 then (if code < 1 then (if code == 0 then (-2342020 : Int) else default) else (if code == 1 then (-5972151 : Int) else default)) else (if code < 6 then (if code == 5 then (-819707 : Int) else default) else (if code < 8 then (if code == 6 then (14988928 : Int) else default) else (if code == 8 then (-8899676 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (1405212 : Int) else default) else (if code == 10 then (1405212 : Int) else default)) else (if code < 12 then (if code == 11 then (-117101 : Int) else default) else (if code < 13 then (if code == 12 then (-3278828 : Int) else default) else (if code == 13 then (3044626 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (-585505 : Int) else default) else (if code == 15 then (351303 : Int) else default)) else (if code < 27 then (if code == 17 then (-4332737 : Int) else default) else (if code < 28 then (if code == 27 then (5737949 : Int) else default) else (if code == 28 then (-9953585 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (-5503747 : Int) else default) else (if code == 31 then (8431272 : Int) else default)) else (if code < 33 then (if code == 32 then (-4098535 : Int) else default) else (if code < 35 then (if code == 33 then (2107818 : Int) else default) else (if code == 35 then (117101 : Int) else default)))))

private def pair16 (x y : Nat) : Int := match x with
  | 0 => g16_0 y
  | 1 => g16_1 y
  | 5 => g16_5 y
  | 6 => g16_6 y
  | 8 => g16_8 y
  | 9 => g16_9 y
  | 10 => g16_10 y
  | 11 => g16_11 y
  | 12 => g16_12 y
  | 13 => g16_13 y
  | 14 => g16_14 y
  | 15 => g16_15 y
  | 17 => g16_17 y
  | 27 => g16_27 y
  | 28 => g16_28 y
  | 30 => g16_30 y
  | 31 => g16_31 y
  | 32 => g16_32 y
  | 33 => g16_33 y
  | 35 => g16_35 y
  | _ => 0

private def g21_0 (code : Nat) : Int :=
  if code < 15 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (464190800 : Int) else default) else (if code == 1 then (-87070800 : Int) else default)) else (if code < 6 then (if code == 3 then (-20325860 : Int) else default) else (if code == 6 then (-742705280 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (348143100 : Int) else default) else (if code == 9 then (116047700 : Int) else default)) else (if code < 12 then (if code == 11 then (-92838160 : Int) else default) else (if code < 14 then (if code == 12 then (-278514480 : Int) else default) else (if code == 14 then (533819420 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 15 then (-46419080 : Int) else default) else (if code == 16 then (-156699420 : Int) else default)) else (if code < 27 then (if code == 17 then (-110280340 : Int) else default) else (if code < 28 then (if code == 27 then (211769540 : Int) else default) else (if code == 28 then (69628620 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (-40651720 : Int) else default) else (if code == 30 then (182792640 : Int) else default)) else (if code < 32 then (if code == 31 then (-206002180 : Int) else default) else (if code < 34 then (if code == 32 then (-252421260 : Int) else default) else (if code == 34 then (-2883680 : Int) else default)))))

private def g21_1 (code : Nat) : Int :=
  if code < 15 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-87070800 : Int) else default) else (if code == 1 then (16404872 : Int) else default)) else (if code < 6 then (if code == 3 then (3848896 : Int) else default) else (if code == 6 then (139313280 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (-65303100 : Int) else default) else (if code == 9 then (-21767700 : Int) else default)) else (if code < 12 then (if code == 11 then (17414160 : Int) else default) else (if code < 14 then (if code == 12 then (52242480 : Int) else default) else (if code == 14 then (-100131420 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 15 then (8707080 : Int) else default) else (if code == 16 then (29465492 : Int) else default)) else (if code < 27 then (if code == 17 then (20758412 : Int) else default) else (if code < 28 then (if code == 27 then (-39686504 : Int) else default) else (if code == 28 then (-13060620 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (7697792 : Int) else default) else (if code == 30 then (-34323676 : Int) else default)) else (if code < 32 then (if code == 31 then (38677216 : Int) else default) else (if code < 34 then (if code == 32 then (47384296 : Int) else default) else (if code == 34 then (504644 : Int) else default)))))

private def g21_3 (code : Nat) : Int :=
  if code < 15 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-20325860 : Int) else default) else (if code == 1 then (3848896 : Int) else default)) else (if code < 6 then (if code == 3 then (908155 : Int) else default) else (if code == 6 then (32521376 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (-15244395 : Int) else default) else (if code == 9 then (-5081465 : Int) else default)) else (if code < 12 then (if code == 11 then (4065172 : Int) else default) else (if code < 14 then (if code == 12 then (12195516 : Int) else default) else (if code == 14 then (-23374739 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 15 then (2032586 : Int) else default) else (if code == 16 then (6897775 : Int) else default)) else (if code < 27 then (if code == 17 then (4865189 : Int) else default) else (if code < 28 then (if code == 27 then (-9254775 : Int) else default) else (if code == 28 then (-3048879 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (1816310 : Int) else default) else (if code == 30 then (-8022206 : Int) else default)) else (if code < 32 then (if code == 31 then (9038499 : Int) else default) else (if code < 34 then (if code == 32 then (11071085 : Int) else default) else (if code == 34 then (108138 : Int) else default)))))

private def g21_6 (code : Nat) : Int :=
  if code < 15 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-742705280 : Int) else default) else (if code == 1 then (139313280 : Int) else default)) else (if code < 6 then (if code == 3 then (32521376 : Int) else default) else (if code == 6 then (1188328448 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (-557028960 : Int) else default) else (if code == 9 then (-185676320 : Int) else default)) else (if code < 12 then (if code == 11 then (148541056 : Int) else default) else (if code < 14 then (if code == 12 then (445623168 : Int) else default) else (if code == 14 then (-854111072 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 15 then (74270528 : Int) else default) else (if code == 16 then (250719072 : Int) else default)) else (if code < 27 then (if code == 17 then (176448544 : Int) else default) else (if code < 28 then (if code == 27 then (-338831264 : Int) else default) else (if code == 28 then (-111405792 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (65042752 : Int) else default) else (if code == 30 then (-292468224 : Int) else default)) else (if code < 32 then (if code == 31 then (329603488 : Int) else default) else (if code < 34 then (if code == 32 then (403874016 : Int) else default) else (if code == 34 then (4613888 : Int) else default)))))

private def g21_7 (code : Nat) : Int :=
  if code < 15 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (348143100 : Int) else default) else (if code == 1 then (-65303100 : Int) else default)) else (if code < 6 then (if code == 3 then (-15244395 : Int) else default) else (if code == 6 then (-557028960 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (261107325 : Int) else default) else (if code == 9 then (87035775 : Int) else default)) else (if code < 12 then (if code == 11 then (-69628620 : Int) else default) else (if code < 14 then (if code == 12 then (-208885860 : Int) else default) else (if code == 14 then (400364565 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 15 then (-34814310 : Int) else default) else (if code == 16 then (-117524565 : Int) else default)) else (if code < 27 then (if code == 17 then (-82710255 : Int) else default) else (if code < 28 then (if code == 27 then (158827155 : Int) else default) else (if code == 28 then (52221465 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (-30488790 : Int) else default) else (if code == 30 then (137094480 : Int) else default)) else (if code < 32 then (if code == 31 then (-154501635 : Int) else default) else (if code < 34 then (if code == 32 then (-189315945 : Int) else default) else (if code == 34 then (-2162760 : Int) else default)))))

private def g21_9 (code : Nat) : Int :=
  if code < 15 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (116047700 : Int) else default) else (if code == 1 then (-21767700 : Int) else default)) else (if code < 6 then (if code == 3 then (-5081465 : Int) else default) else (if code == 6 then (-185676320 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (87035775 : Int) else default) else (if code == 9 then (29011925 : Int) else default)) else (if code < 12 then (if code == 11 then (-23209540 : Int) else default) else (if code < 14 then (if code == 12 then (-69628620 : Int) else default) else (if code == 14 then (133454855 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 15 then (-11604770 : Int) else default) else (if code == 16 then (-39174855 : Int) else default)) else (if code < 27 then (if code == 17 then (-27570085 : Int) else default) else (if code < 28 then (if code == 27 then (52942385 : Int) else default) else (if code == 28 then (17407155 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (-10162930 : Int) else default) else (if code == 30 then (45698160 : Int) else default)) else (if code < 32 then (if code == 31 then (-51500545 : Int) else default) else (if code < 34 then (if code == 32 then (-63105315 : Int) else default) else (if code == 34 then (-720920 : Int) else default)))))

private def g21_11 (code : Nat) : Int :=
  if code < 15 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-92838160 : Int) else default) else (if code == 1 then (17414160 : Int) else default)) else (if code < 6 then (if code == 3 then (4065172 : Int) else default) else (if code == 6 then (148541056 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (-69628620 : Int) else default) else (if code == 9 then (-23209540 : Int) else default)) else (if code < 12 then (if code == 11 then (18567632 : Int) else default) else (if code < 14 then (if code == 12 then (55702896 : Int) else default) else (if code == 14 then (-106763884 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 15 then (9283816 : Int) else default) else (if code == 16 then (31339884 : Int) else default)) else (if code < 27 then (if code == 17 then (22056068 : Int) else default) else (if code < 28 then (if code == 27 then (-42353908 : Int) else default) else (if code == 28 then (-13925724 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (8130344 : Int) else default) else (if code == 30 then (-36558528 : Int) else default)) else (if code < 32 then (if code == 31 then (41200436 : Int) else default) else (if code < 34 then (if code == 32 then (50484252 : Int) else default) else (if code == 34 then (576736 : Int) else default)))))

private def g21_12 (code : Nat) : Int :=
  if code < 15 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-278514480 : Int) else default) else (if code == 1 then (52242480 : Int) else default)) else (if code < 6 then (if code == 3 then (12195516 : Int) else default) else (if code == 6 then (445623168 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (-208885860 : Int) else default) else (if code == 9 then (-69628620 : Int) else default)) else (if code < 12 then (if code == 11 then (55702896 : Int) else default) else (if code < 14 then (if code == 12 then (167108688 : Int) else default) else (if code == 14 then (-320291652 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 15 then (27851448 : Int) else default) else (if code == 16 then (94019652 : Int) else default)) else (if code < 27 then (if code == 17 then (66168204 : Int) else default) else (if code < 28 then (if code == 27 then (-127061724 : Int) else default) else (if code == 28 then (-41777172 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (24391032 : Int) else default) else (if code == 30 then (-109675584 : Int) else default)) else (if code < 32 then (if code == 31 then (123601308 : Int) else default) else (if code < 34 then (if code == 32 then (151452756 : Int) else default) else (if code == 34 then (1730208 : Int) else default)))))

private def g21_14 (code : Nat) : Int :=
  if code < 15 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (533819420 : Int) else default) else (if code == 1 then (-100131420 : Int) else default)) else (if code < 6 then (if code == 3 then (-23374739 : Int) else default) else (if code == 6 then (-854111072 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (400364565 : Int) else default) else (if code == 9 then (133454855 : Int) else default)) else (if code < 12 then (if code == 11 then (-106763884 : Int) else default) else (if code < 14 then (if code == 12 then (-320291652 : Int) else default) else (if code == 14 then (613892333 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 15 then (-53381942 : Int) else default) else (if code == 16 then (-180204333 : Int) else default)) else (if code < 27 then (if code == 17 then (-126822391 : Int) else default) else (if code < 28 then (if code == 27 then (243534971 : Int) else default) else (if code == 28 then (80072913 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (-46749478 : Int) else default) else (if code == 30 then (210211536 : Int) else default)) else (if code < 32 then (if code == 31 then (-236902507 : Int) else default) else (if code < 34 then (if code == 32 then (-290284449 : Int) else default) else (if code == 34 then (-3316232 : Int) else default)))))

private def g21_15 (code : Nat) : Int :=
  if code < 15 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-46419080 : Int) else default) else (if code == 1 then (8707080 : Int) else default)) else (if code < 6 then (if code == 3 then (2032586 : Int) else default) else (if code == 6 then (74270528 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (-34814310 : Int) else default) else (if code == 9 then (-11604770 : Int) else default)) else (if code < 12 then (if code == 11 then (9283816 : Int) else default) else (if code < 14 then (if code == 12 then (27851448 : Int) else default) else (if code == 14 then (-53381942 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 15 then (4641908 : Int) else default) else (if code == 16 then (15669942 : Int) else default)) else (if code < 27 then (if code == 17 then (11028034 : Int) else default) else (if code < 28 then (if code == 27 then (-21176954 : Int) else default) else (if code == 28 then (-6962862 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (4065172 : Int) else default) else (if code == 30 then (-18279264 : Int) else default)) else (if code < 32 then (if code == 31 then (20600218 : Int) else default) else (if code < 34 then (if code == 32 then (25242126 : Int) else default) else (if code == 34 then (288368 : Int) else default)))))

private def g21_16 (code : Nat) : Int :=
  if code < 15 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-156699420 : Int) else default) else (if code == 1 then (29465492 : Int) else default)) else (if code < 6 then (if code == 3 then (6897775 : Int) else default) else (if code == 6 then (250719072 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (-117524565 : Int) else default) else (if code == 9 then (-39174855 : Int) else default)) else (if code < 12 then (if code == 11 then (31339884 : Int) else default) else (if code < 14 then (if code == 12 then (94019652 : Int) else default) else (if code == 14 then (-180204333 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 15 then (15669942 : Int) else default) else (if code == 16 then (52970405 : Int) else default)) else (if code < 27 then (if code == 17 then (37300463 : Int) else default) else (if code < 28 then (if code == 27 then (-71451935 : Int) else default) else (if code == 28 then (-23504913 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (13795550 : Int) else default) else (if code == 30 then (-61742572 : Int) else default)) else (if code < 32 then (if code == 31 then (69577543 : Int) else default) else (if code < 34 then (if code == 32 then (85247485 : Int) else default) else (if code == 34 then (937196 : Int) else default)))))

private def g21_17 (code : Nat) : Int :=
  if code < 15 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-110280340 : Int) else default) else (if code == 1 then (20758412 : Int) else default)) else (if code < 6 then (if code == 3 then (4865189 : Int) else default) else (if code == 6 then (176448544 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (-82710255 : Int) else default) else (if code == 9 then (-27570085 : Int) else default)) else (if code < 12 then (if code == 11 then (22056068 : Int) else default) else (if code < 14 then (if code == 12 then (66168204 : Int) else default) else (if code == 14 then (-126822391 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 15 then (11028034 : Int) else default) else (if code == 16 then (37300463 : Int) else default)) else (if code < 27 then (if code == 17 then (26272429 : Int) else default) else (if code < 28 then (if code == 27 then (-50274981 : Int) else default) else (if code == 28 then (-16542051 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (9730378 : Int) else default) else (if code == 30 then (-43463308 : Int) else default)) else (if code < 32 then (if code == 31 then (48977325 : Int) else default) else (if code < 34 then (if code == 32 then (60005359 : Int) else default) else (if code == 34 then (648828 : Int) else default)))))

private def g21_27 (code : Nat) : Int :=
  if code < 15 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (211769540 : Int) else default) else (if code == 1 then (-39686504 : Int) else default)) else (if code < 6 then (if code == 3 then (-9254775 : Int) else default) else (if code == 6 then (-338831264 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (158827155 : Int) else default) else (if code == 9 then (52942385 : Int) else default)) else (if code < 12 then (if code == 11 then (-42353908 : Int) else default) else (if code < 14 then (if code == 12 then (-127061724 : Int) else default) else (if code == 14 then (243534971 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 15 then (-21176954 : Int) else default) else (if code == 16 then (-71451935 : Int) else default)) else (if code < 27 then (if code == 17 then (-50274981 : Int) else default) else (if code < 28 then (if code == 27 then (96629995 : Int) else default) else (if code == 28 then (31765431 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (-18509550 : Int) else default) else (if code == 30 then (83374114 : Int) else default)) else (if code < 32 then (if code == 31 then (-93962591 : Int) else default) else (if code < 34 then (if code == 32 then (-115139545 : Int) else default) else (if code == 34 then (-1333702 : Int) else default)))))

private def g21_28 (code : Nat) : Int :=
  if code < 15 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (69628620 : Int) else default) else (if code == 1 then (-13060620 : Int) else default)) else (if code < 6 then (if code == 3 then (-3048879 : Int) else default) else (if code == 6 then (-111405792 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (52221465 : Int) else default) else (if code == 9 then (17407155 : Int) else default)) else (if code < 12 then (if code == 11 then (-13925724 : Int) else default) else (if code < 14 then (if code == 12 then (-41777172 : Int) else default) else (if code == 14 then (80072913 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 15 then (-6962862 : Int) else default) else (if code == 16 then (-23504913 : Int) else default)) else (if code < 27 then (if code == 17 then (-16542051 : Int) else default) else (if code < 28 then (if code == 27 then (31765431 : Int) else default) else (if code == 28 then (10444293 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (-6097758 : Int) else default) else (if code == 30 then (27418896 : Int) else default)) else (if code < 32 then (if code == 31 then (-30900327 : Int) else default) else (if code < 34 then (if code == 32 then (-37863189 : Int) else default) else (if code == 34 then (-432552 : Int) else default)))))

private def g21_29 (code : Nat) : Int :=
  if code < 15 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-40651720 : Int) else default) else (if code == 1 then (7697792 : Int) else default)) else (if code < 6 then (if code == 3 then (1816310 : Int) else default) else (if code == 6 then (65042752 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (-30488790 : Int) else default) else (if code == 9 then (-10162930 : Int) else default)) else (if code < 12 then (if code == 11 then (8130344 : Int) else default) else (if code < 14 then (if code == 12 then (24391032 : Int) else default) else (if code == 14 then (-46749478 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 15 then (4065172 : Int) else default) else (if code == 16 then (13795550 : Int) else default)) else (if code < 27 then (if code == 17 then (9730378 : Int) else default) else (if code < 28 then (if code == 27 then (-18509550 : Int) else default) else (if code == 28 then (-6097758 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (3632620 : Int) else default) else (if code == 30 then (-16044412 : Int) else default)) else (if code < 32 then (if code == 31 then (18076998 : Int) else default) else (if code < 34 then (if code == 32 then (22142170 : Int) else default) else (if code == 34 then (216276 : Int) else default)))))

private def g21_30 (code : Nat) : Int :=
  if code < 15 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (182792640 : Int) else default) else (if code == 1 then (-34323676 : Int) else default)) else (if code < 6 then (if code == 3 then (-8022206 : Int) else default) else (if code == 6 then (-292468224 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (137094480 : Int) else default) else (if code == 9 then (45698160 : Int) else default)) else (if code < 12 then (if code == 11 then (-36558528 : Int) else default) else (if code < 14 then (if code == 12 then (-109675584 : Int) else default) else (if code == 14 then (210211536 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 15 then (-18279264 : Int) else default) else (if code == 16 then (-61742572 : Int) else default)) else (if code < 27 then (if code == 17 then (-43463308 : Int) else default) else (if code < 28 then (if code == 27 then (83374114 : Int) else default) else (if code == 28 then (27418896 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (-16044412 : Int) else default) else (if code == 30 then (71999630 : Int) else default)) else (if code < 32 then (if code == 31 then (-81139262 : Int) else default) else (if code < 34 then (if code == 32 then (-99418526 : Int) else default) else (if code == 34 then (-1117426 : Int) else default)))))

private def g21_31 (code : Nat) : Int :=
  if code < 15 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-206002180 : Int) else default) else (if code == 1 then (38677216 : Int) else default)) else (if code < 6 then (if code == 3 then (9038499 : Int) else default) else (if code == 6 then (329603488 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (-154501635 : Int) else default) else (if code == 9 then (-51500545 : Int) else default)) else (if code < 12 then (if code == 11 then (41200436 : Int) else default) else (if code < 14 then (if code == 12 then (123601308 : Int) else default) else (if code == 14 then (-236902507 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 15 then (20600218 : Int) else default) else (if code == 16 then (69577543 : Int) else default)) else (if code < 27 then (if code == 17 then (48977325 : Int) else default) else (if code < 28 then (if code == 27 then (-93962591 : Int) else default) else (if code == 28 then (-30900327 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (18076998 : Int) else default) else (if code == 30 then (-81139262 : Int) else default)) else (if code < 32 then (if code == 31 then (91439371 : Int) else default) else (if code < 34 then (if code == 32 then (112039589 : Int) else default) else (if code == 34 then (1261610 : Int) else default)))))

private def g21_32 (code : Nat) : Int :=
  if code < 15 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-252421260 : Int) else default) else (if code == 1 then (47384296 : Int) else default)) else (if code < 6 then (if code == 3 then (11071085 : Int) else default) else (if code == 6 then (403874016 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (-189315945 : Int) else default) else (if code == 9 then (-63105315 : Int) else default)) else (if code < 12 then (if code == 11 then (50484252 : Int) else default) else (if code < 14 then (if code == 12 then (151452756 : Int) else default) else (if code == 14 then (-290284449 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 15 then (25242126 : Int) else default) else (if code == 16 then (85247485 : Int) else default)) else (if code < 27 then (if code == 17 then (60005359 : Int) else default) else (if code < 28 then (if code == 27 then (-115139545 : Int) else default) else (if code == 28 then (-37863189 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (22142170 : Int) else default) else (if code == 30 then (-99418526 : Int) else default)) else (if code < 32 then (if code == 31 then (112039589 : Int) else default) else (if code < 34 then (if code == 32 then (137281715 : Int) else default) else (if code == 34 then (1549978 : Int) else default)))))

private def g21_34 (code : Nat) : Int :=
  if code < 15 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-2883680 : Int) else default) else (if code == 1 then (504644 : Int) else default)) else (if code < 6 then (if code == 3 then (108138 : Int) else default) else (if code == 6 then (4613888 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (-2162760 : Int) else default) else (if code == 9 then (-720920 : Int) else default)) else (if code < 12 then (if code == 11 then (576736 : Int) else default) else (if code < 14 then (if code == 12 then (1730208 : Int) else default) else (if code == 14 then (-3316232 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 16 then (if code == 15 then (288368 : Int) else default) else (if code == 16 then (937196 : Int) else default)) else (if code < 27 then (if code == 17 then (648828 : Int) else default) else (if code < 28 then (if code == 27 then (-1333702 : Int) else default) else (if code == 28 then (-432552 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (216276 : Int) else default) else (if code == 30 then (-1117426 : Int) else default)) else (if code < 32 then (if code == 31 then (1261610 : Int) else default) else (if code < 34 then (if code == 32 then (1549978 : Int) else default) else (if code == 34 then (36046 : Int) else default)))))

private def pair21 (x y : Nat) : Int := match x with
  | 0 => g21_0 y
  | 1 => g21_1 y
  | 3 => g21_3 y
  | 6 => g21_6 y
  | 7 => g21_7 y
  | 9 => g21_9 y
  | 11 => g21_11 y
  | 12 => g21_12 y
  | 14 => g21_14 y
  | 15 => g21_15 y
  | 16 => g21_16 y
  | 17 => g21_17 y
  | 27 => g21_27 y
  | 28 => g21_28 y
  | 29 => g21_29 y
  | 30 => g21_30 y
  | 31 => g21_31 y
  | 32 => g21_32 y
  | 34 => g21_34 y
  | _ => 0

private def g22_0 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (2703906 : Int) else default) else (if code == 1 then (81117180 : Int) else default)) else (if code < 4 then (if code == 3 then (13519530 : Int) else default) else (if code < 6 then (if code == 4 then (-24335154 : Int) else default) else (if code == 6 then (-59485932 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-29742966 : Int) else default) else (if code == 10 then (-18927342 : Int) else default)) else (if code < 12 then (if code == 11 then (-56782026 : Int) else default) else (if code < 13 then (if code == 12 then (67597650 : Int) else default) else (if code == 13 then (-18927342 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (32446872 : Int) else default) else (if code == 15 then (-54078120 : Int) else default)) else (if code < 27 then (if code == 17 then (86524992 : Int) else default) else (if code < 28 then (if code == 27 then (13519530 : Int) else default) else (if code == 28 then (51374214 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (-37854684 : Int) else default) else (if code == 30 then (10815624 : Int) else default)) else (if code < 32 then (if code == 31 then (-59485932 : Int) else default) else (if code < 35 then (if code == 32 then (-10815624 : Int) else default) else (if code == 35 then (45966402 : Int) else default)))))

private def g22_1 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (81117180 : Int) else default) else (if code == 1 then (2433515400 : Int) else default)) else (if code < 4 then (if code == 3 then (405585900 : Int) else default) else (if code < 6 then (if code == 4 then (-730054620 : Int) else default) else (if code == 6 then (-1784577960 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-892288980 : Int) else default) else (if code == 10 then (-567820260 : Int) else default)) else (if code < 12 then (if code == 11 then (-1703460780 : Int) else default) else (if code < 13 then (if code == 12 then (2027929500 : Int) else default) else (if code == 13 then (-567820260 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (973406160 : Int) else default) else (if code == 15 then (-1622343600 : Int) else default)) else (if code < 27 then (if code == 17 then (2595749760 : Int) else default) else (if code < 28 then (if code == 27 then (405585900 : Int) else default) else (if code == 28 then (1541226420 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (-1135640520 : Int) else default) else (if code == 30 then (324468720 : Int) else default)) else (if code < 32 then (if code == 31 then (-1784577960 : Int) else default) else (if code < 35 then (if code == 32 then (-324468720 : Int) else default) else (if code == 35 then (1378992060 : Int) else default)))))

private def g22_3 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (13519530 : Int) else default) else (if code == 1 then (405585900 : Int) else default)) else (if code < 4 then (if code == 3 then (67597650 : Int) else default) else (if code < 6 then (if code == 4 then (-121675770 : Int) else default) else (if code == 6 then (-297429660 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-148714830 : Int) else default) else (if code == 10 then (-94636710 : Int) else default)) else (if code < 12 then (if code == 11 then (-283910130 : Int) else default) else (if code < 13 then (if code == 12 then (337988250 : Int) else default) else (if code == 13 then (-94636710 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (162234360 : Int) else default) else (if code == 15 then (-270390600 : Int) else default)) else (if code < 27 then (if code == 17 then (432624960 : Int) else default) else (if code < 28 then (if code == 27 then (67597650 : Int) else default) else (if code == 28 then (256871070 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (-189273420 : Int) else default) else (if code == 30 then (54078120 : Int) else default)) else (if code < 32 then (if code == 31 then (-297429660 : Int) else default) else (if code < 35 then (if code == 32 then (-54078120 : Int) else default) else (if code == 35 then (229832010 : Int) else default)))))

private def g22_4 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-24335154 : Int) else default) else (if code == 1 then (-730054620 : Int) else default)) else (if code < 4 then (if code == 3 then (-121675770 : Int) else default) else (if code < 6 then (if code == 4 then (219016386 : Int) else default) else (if code == 6 then (535373388 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (267686694 : Int) else default) else (if code == 10 then (170346078 : Int) else default)) else (if code < 12 then (if code == 11 then (511038234 : Int) else default) else (if code < 13 then (if code == 12 then (-608378850 : Int) else default) else (if code == 13 then (170346078 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (-292021848 : Int) else default) else (if code == 15 then (486703080 : Int) else default)) else (if code < 27 then (if code == 17 then (-778724928 : Int) else default) else (if code < 28 then (if code == 27 then (-121675770 : Int) else default) else (if code == 28 then (-462367926 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (340692156 : Int) else default) else (if code == 30 then (-97340616 : Int) else default)) else (if code < 32 then (if code == 31 then (535373388 : Int) else default) else (if code < 35 then (if code == 32 then (97340616 : Int) else default) else (if code == 35 then (-413697618 : Int) else default)))))

private def g22_6 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-59485932 : Int) else default) else (if code == 1 then (-1784577960 : Int) else default)) else (if code < 4 then (if code == 3 then (-297429660 : Int) else default) else (if code < 6 then (if code == 4 then (535373388 : Int) else default) else (if code == 6 then (1308690504 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (654345252 : Int) else default) else (if code == 10 then (416401524 : Int) else default)) else (if code < 12 then (if code == 11 then (1249204572 : Int) else default) else (if code < 13 then (if code == 12 then (-1487148300 : Int) else default) else (if code == 13 then (416401524 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (-713831184 : Int) else default) else (if code == 15 then (1189718640 : Int) else default)) else (if code < 27 then (if code == 17 then (-1903549824 : Int) else default) else (if code < 28 then (if code == 27 then (-297429660 : Int) else default) else (if code == 28 then (-1130232708 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (832803048 : Int) else default) else (if code == 30 then (-237943728 : Int) else default)) else (if code < 32 then (if code == 31 then (1308690504 : Int) else default) else (if code < 35 then (if code == 32 then (237943728 : Int) else default) else (if code == 35 then (-1011260844 : Int) else default)))))

private def g22_9 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-29742966 : Int) else default) else (if code == 1 then (-892288980 : Int) else default)) else (if code < 4 then (if code == 3 then (-148714830 : Int) else default) else (if code < 6 then (if code == 4 then (267686694 : Int) else default) else (if code == 6 then (654345252 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (327172626 : Int) else default) else (if code == 10 then (208200762 : Int) else default)) else (if code < 12 then (if code == 11 then (624602286 : Int) else default) else (if code < 13 then (if code == 12 then (-743574150 : Int) else default) else (if code == 13 then (208200762 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (-356915592 : Int) else default) else (if code == 15 then (594859320 : Int) else default)) else (if code < 27 then (if code == 17 then (-951774912 : Int) else default) else (if code < 28 then (if code == 27 then (-148714830 : Int) else default) else (if code == 28 then (-565116354 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (416401524 : Int) else default) else (if code == 30 then (-118971864 : Int) else default)) else (if code < 32 then (if code == 31 then (654345252 : Int) else default) else (if code < 35 then (if code == 32 then (118971864 : Int) else default) else (if code == 35 then (-505630422 : Int) else default)))))

private def g22_10 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-18927342 : Int) else default) else (if code == 1 then (-567820260 : Int) else default)) else (if code < 4 then (if code == 3 then (-94636710 : Int) else default) else (if code < 6 then (if code == 4 then (170346078 : Int) else default) else (if code == 6 then (416401524 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (208200762 : Int) else default) else (if code == 10 then (132491394 : Int) else default)) else (if code < 12 then (if code == 11 then (397474182 : Int) else default) else (if code < 13 then (if code == 12 then (-473183550 : Int) else default) else (if code == 13 then (132491394 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (-227128104 : Int) else default) else (if code == 15 then (378546840 : Int) else default)) else (if code < 27 then (if code == 17 then (-605674944 : Int) else default) else (if code < 28 then (if code == 27 then (-94636710 : Int) else default) else (if code == 28 then (-359619498 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (264982788 : Int) else default) else (if code == 30 then (-75709368 : Int) else default)) else (if code < 32 then (if code == 31 then (416401524 : Int) else default) else (if code < 35 then (if code == 32 then (75709368 : Int) else default) else (if code == 35 then (-321764814 : Int) else default)))))

private def g22_11 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-56782026 : Int) else default) else (if code == 1 then (-1703460780 : Int) else default)) else (if code < 4 then (if code == 3 then (-283910130 : Int) else default) else (if code < 6 then (if code == 4 then (511038234 : Int) else default) else (if code == 6 then (1249204572 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (624602286 : Int) else default) else (if code == 10 then (397474182 : Int) else default)) else (if code < 12 then (if code == 11 then (1192422546 : Int) else default) else (if code < 13 then (if code == 12 then (-1419550650 : Int) else default) else (if code == 13 then (397474182 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (-681384312 : Int) else default) else (if code == 15 then (1135640520 : Int) else default)) else (if code < 27 then (if code == 17 then (-1817024832 : Int) else default) else (if code < 28 then (if code == 27 then (-283910130 : Int) else default) else (if code == 28 then (-1078858494 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (794948364 : Int) else default) else (if code == 30 then (-227128104 : Int) else default)) else (if code < 32 then (if code == 31 then (1249204572 : Int) else default) else (if code < 35 then (if code == 32 then (227128104 : Int) else default) else (if code == 35 then (-965294442 : Int) else default)))))

private def g22_12 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (67597650 : Int) else default) else (if code == 1 then (2027929500 : Int) else default)) else (if code < 4 then (if code == 3 then (337988250 : Int) else default) else (if code < 6 then (if code == 4 then (-608378850 : Int) else default) else (if code == 6 then (-1487148300 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-743574150 : Int) else default) else (if code == 10 then (-473183550 : Int) else default)) else (if code < 12 then (if code == 11 then (-1419550650 : Int) else default) else (if code < 13 then (if code == 12 then (1689941250 : Int) else default) else (if code == 13 then (-473183550 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (811171800 : Int) else default) else (if code == 15 then (-1351953000 : Int) else default)) else (if code < 27 then (if code == 17 then (2163124800 : Int) else default) else (if code < 28 then (if code == 27 then (337988250 : Int) else default) else (if code == 28 then (1284355350 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (-946367100 : Int) else default) else (if code == 30 then (270390600 : Int) else default)) else (if code < 32 then (if code == 31 then (-1487148300 : Int) else default) else (if code < 35 then (if code == 32 then (-270390600 : Int) else default) else (if code == 35 then (1149160050 : Int) else default)))))

private def g22_13 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-18927342 : Int) else default) else (if code == 1 then (-567820260 : Int) else default)) else (if code < 4 then (if code == 3 then (-94636710 : Int) else default) else (if code < 6 then (if code == 4 then (170346078 : Int) else default) else (if code == 6 then (416401524 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (208200762 : Int) else default) else (if code == 10 then (132491394 : Int) else default)) else (if code < 12 then (if code == 11 then (397474182 : Int) else default) else (if code < 13 then (if code == 12 then (-473183550 : Int) else default) else (if code == 13 then (132491394 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (-227128104 : Int) else default) else (if code == 15 then (378546840 : Int) else default)) else (if code < 27 then (if code == 17 then (-605674944 : Int) else default) else (if code < 28 then (if code == 27 then (-94636710 : Int) else default) else (if code == 28 then (-359619498 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (264982788 : Int) else default) else (if code == 30 then (-75709368 : Int) else default)) else (if code < 32 then (if code == 31 then (416401524 : Int) else default) else (if code < 35 then (if code == 32 then (75709368 : Int) else default) else (if code == 35 then (-321764814 : Int) else default)))))

private def g22_14 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (32446872 : Int) else default) else (if code == 1 then (973406160 : Int) else default)) else (if code < 4 then (if code == 3 then (162234360 : Int) else default) else (if code < 6 then (if code == 4 then (-292021848 : Int) else default) else (if code == 6 then (-713831184 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-356915592 : Int) else default) else (if code == 10 then (-227128104 : Int) else default)) else (if code < 12 then (if code == 11 then (-681384312 : Int) else default) else (if code < 13 then (if code == 12 then (811171800 : Int) else default) else (if code == 13 then (-227128104 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (389362464 : Int) else default) else (if code == 15 then (-648937440 : Int) else default)) else (if code < 27 then (if code == 17 then (1038299904 : Int) else default) else (if code < 28 then (if code == 27 then (162234360 : Int) else default) else (if code == 28 then (616490568 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (-454256208 : Int) else default) else (if code == 30 then (129787488 : Int) else default)) else (if code < 32 then (if code == 31 then (-713831184 : Int) else default) else (if code < 35 then (if code == 32 then (-129787488 : Int) else default) else (if code == 35 then (551596824 : Int) else default)))))

private def g22_15 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-54078120 : Int) else default) else (if code == 1 then (-1622343600 : Int) else default)) else (if code < 4 then (if code == 3 then (-270390600 : Int) else default) else (if code < 6 then (if code == 4 then (486703080 : Int) else default) else (if code == 6 then (1189718640 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (594859320 : Int) else default) else (if code == 10 then (378546840 : Int) else default)) else (if code < 12 then (if code == 11 then (1135640520 : Int) else default) else (if code < 13 then (if code == 12 then (-1351953000 : Int) else default) else (if code == 13 then (378546840 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (-648937440 : Int) else default) else (if code == 15 then (1081562400 : Int) else default)) else (if code < 27 then (if code == 17 then (-1730499840 : Int) else default) else (if code < 28 then (if code == 27 then (-270390600 : Int) else default) else (if code == 28 then (-1027484280 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (757093680 : Int) else default) else (if code == 30 then (-216312480 : Int) else default)) else (if code < 32 then (if code == 31 then (1189718640 : Int) else default) else (if code < 35 then (if code == 32 then (216312480 : Int) else default) else (if code == 35 then (-919328040 : Int) else default)))))

private def g22_17 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (86524992 : Int) else default) else (if code == 1 then (2595749760 : Int) else default)) else (if code < 4 then (if code == 3 then (432624960 : Int) else default) else (if code < 6 then (if code == 4 then (-778724928 : Int) else default) else (if code == 6 then (-1903549824 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-951774912 : Int) else default) else (if code == 10 then (-605674944 : Int) else default)) else (if code < 12 then (if code == 11 then (-1817024832 : Int) else default) else (if code < 13 then (if code == 12 then (2163124800 : Int) else default) else (if code == 13 then (-605674944 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (1038299904 : Int) else default) else (if code == 15 then (-1730499840 : Int) else default)) else (if code < 27 then (if code == 17 then (2768799744 : Int) else default) else (if code < 28 then (if code == 27 then (432624960 : Int) else default) else (if code == 28 then (1643974848 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (-1211349888 : Int) else default) else (if code == 30 then (346099968 : Int) else default)) else (if code < 32 then (if code == 31 then (-1903549824 : Int) else default) else (if code < 35 then (if code == 32 then (-346099968 : Int) else default) else (if code == 35 then (1470924864 : Int) else default)))))

private def g22_27 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (13519530 : Int) else default) else (if code == 1 then (405585900 : Int) else default)) else (if code < 4 then (if code == 3 then (67597650 : Int) else default) else (if code < 6 then (if code == 4 then (-121675770 : Int) else default) else (if code == 6 then (-297429660 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-148714830 : Int) else default) else (if code == 10 then (-94636710 : Int) else default)) else (if code < 12 then (if code == 11 then (-283910130 : Int) else default) else (if code < 13 then (if code == 12 then (337988250 : Int) else default) else (if code == 13 then (-94636710 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (162234360 : Int) else default) else (if code == 15 then (-270390600 : Int) else default)) else (if code < 27 then (if code == 17 then (432624960 : Int) else default) else (if code < 28 then (if code == 27 then (67597650 : Int) else default) else (if code == 28 then (256871070 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (-189273420 : Int) else default) else (if code == 30 then (54078120 : Int) else default)) else (if code < 32 then (if code == 31 then (-297429660 : Int) else default) else (if code < 35 then (if code == 32 then (-54078120 : Int) else default) else (if code == 35 then (229832010 : Int) else default)))))

private def g22_28 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (51374214 : Int) else default) else (if code == 1 then (1541226420 : Int) else default)) else (if code < 4 then (if code == 3 then (256871070 : Int) else default) else (if code < 6 then (if code == 4 then (-462367926 : Int) else default) else (if code == 6 then (-1130232708 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-565116354 : Int) else default) else (if code == 10 then (-359619498 : Int) else default)) else (if code < 12 then (if code == 11 then (-1078858494 : Int) else default) else (if code < 13 then (if code == 12 then (1284355350 : Int) else default) else (if code == 13 then (-359619498 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (616490568 : Int) else default) else (if code == 15 then (-1027484280 : Int) else default)) else (if code < 27 then (if code == 17 then (1643974848 : Int) else default) else (if code < 28 then (if code == 27 then (256871070 : Int) else default) else (if code == 28 then (976110066 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (-719238996 : Int) else default) else (if code == 30 then (205496856 : Int) else default)) else (if code < 32 then (if code == 31 then (-1130232708 : Int) else default) else (if code < 35 then (if code == 32 then (-205496856 : Int) else default) else (if code == 35 then (873361638 : Int) else default)))))

private def g22_29 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-37854684 : Int) else default) else (if code == 1 then (-1135640520 : Int) else default)) else (if code < 4 then (if code == 3 then (-189273420 : Int) else default) else (if code < 6 then (if code == 4 then (340692156 : Int) else default) else (if code == 6 then (832803048 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (416401524 : Int) else default) else (if code == 10 then (264982788 : Int) else default)) else (if code < 12 then (if code == 11 then (794948364 : Int) else default) else (if code < 13 then (if code == 12 then (-946367100 : Int) else default) else (if code == 13 then (264982788 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (-454256208 : Int) else default) else (if code == 15 then (757093680 : Int) else default)) else (if code < 27 then (if code == 17 then (-1211349888 : Int) else default) else (if code < 28 then (if code == 27 then (-189273420 : Int) else default) else (if code == 28 then (-719238996 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (529965576 : Int) else default) else (if code == 30 then (-151418736 : Int) else default)) else (if code < 32 then (if code == 31 then (832803048 : Int) else default) else (if code < 35 then (if code == 32 then (151418736 : Int) else default) else (if code == 35 then (-643529628 : Int) else default)))))

private def g22_30 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (10815624 : Int) else default) else (if code == 1 then (324468720 : Int) else default)) else (if code < 4 then (if code == 3 then (54078120 : Int) else default) else (if code < 6 then (if code == 4 then (-97340616 : Int) else default) else (if code == 6 then (-237943728 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-118971864 : Int) else default) else (if code == 10 then (-75709368 : Int) else default)) else (if code < 12 then (if code == 11 then (-227128104 : Int) else default) else (if code < 13 then (if code == 12 then (270390600 : Int) else default) else (if code == 13 then (-75709368 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (129787488 : Int) else default) else (if code == 15 then (-216312480 : Int) else default)) else (if code < 27 then (if code == 17 then (346099968 : Int) else default) else (if code < 28 then (if code == 27 then (54078120 : Int) else default) else (if code == 28 then (205496856 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (-151418736 : Int) else default) else (if code == 30 then (43262496 : Int) else default)) else (if code < 32 then (if code == 31 then (-237943728 : Int) else default) else (if code < 35 then (if code == 32 then (-43262496 : Int) else default) else (if code == 35 then (183865608 : Int) else default)))))

private def g22_31 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-59485932 : Int) else default) else (if code == 1 then (-1784577960 : Int) else default)) else (if code < 4 then (if code == 3 then (-297429660 : Int) else default) else (if code < 6 then (if code == 4 then (535373388 : Int) else default) else (if code == 6 then (1308690504 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (654345252 : Int) else default) else (if code == 10 then (416401524 : Int) else default)) else (if code < 12 then (if code == 11 then (1249204572 : Int) else default) else (if code < 13 then (if code == 12 then (-1487148300 : Int) else default) else (if code == 13 then (416401524 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (-713831184 : Int) else default) else (if code == 15 then (1189718640 : Int) else default)) else (if code < 27 then (if code == 17 then (-1903549824 : Int) else default) else (if code < 28 then (if code == 27 then (-297429660 : Int) else default) else (if code == 28 then (-1130232708 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (832803048 : Int) else default) else (if code == 30 then (-237943728 : Int) else default)) else (if code < 32 then (if code == 31 then (1308690504 : Int) else default) else (if code < 35 then (if code == 32 then (237943728 : Int) else default) else (if code == 35 then (-1011260844 : Int) else default)))))

private def g22_32 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-10815624 : Int) else default) else (if code == 1 then (-324468720 : Int) else default)) else (if code < 4 then (if code == 3 then (-54078120 : Int) else default) else (if code < 6 then (if code == 4 then (97340616 : Int) else default) else (if code == 6 then (237943728 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (118971864 : Int) else default) else (if code == 10 then (75709368 : Int) else default)) else (if code < 12 then (if code == 11 then (227128104 : Int) else default) else (if code < 13 then (if code == 12 then (-270390600 : Int) else default) else (if code == 13 then (75709368 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (-129787488 : Int) else default) else (if code == 15 then (216312480 : Int) else default)) else (if code < 27 then (if code == 17 then (-346099968 : Int) else default) else (if code < 28 then (if code == 27 then (-54078120 : Int) else default) else (if code == 28 then (-205496856 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (151418736 : Int) else default) else (if code == 30 then (-43262496 : Int) else default)) else (if code < 32 then (if code == 31 then (237943728 : Int) else default) else (if code < 35 then (if code == 32 then (43262496 : Int) else default) else (if code == 35 then (-183865608 : Int) else default)))))

private def g22_35 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (45966402 : Int) else default) else (if code == 1 then (1378992060 : Int) else default)) else (if code < 4 then (if code == 3 then (229832010 : Int) else default) else (if code < 6 then (if code == 4 then (-413697618 : Int) else default) else (if code == 6 then (-1011260844 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-505630422 : Int) else default) else (if code == 10 then (-321764814 : Int) else default)) else (if code < 12 then (if code == 11 then (-965294442 : Int) else default) else (if code < 13 then (if code == 12 then (1149160050 : Int) else default) else (if code == 13 then (-321764814 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (551596824 : Int) else default) else (if code == 15 then (-919328040 : Int) else default)) else (if code < 27 then (if code == 17 then (1470924864 : Int) else default) else (if code < 28 then (if code == 27 then (229832010 : Int) else default) else (if code == 28 then (873361638 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 29 then (-643529628 : Int) else default) else (if code == 30 then (183865608 : Int) else default)) else (if code < 32 then (if code == 31 then (-1011260844 : Int) else default) else (if code < 35 then (if code == 32 then (-183865608 : Int) else default) else (if code == 35 then (781428834 : Int) else default)))))

private def pair22 (x y : Nat) : Int := match x with
  | 0 => g22_0 y
  | 1 => g22_1 y
  | 3 => g22_3 y
  | 4 => g22_4 y
  | 6 => g22_6 y
  | 9 => g22_9 y
  | 10 => g22_10 y
  | 11 => g22_11 y
  | 12 => g22_12 y
  | 13 => g22_13 y
  | 14 => g22_14 y
  | 15 => g22_15 y
  | 17 => g22_17 y
  | 27 => g22_27 y
  | 28 => g22_28 y
  | 29 => g22_29 y
  | 30 => g22_30 y
  | 31 => g22_31 y
  | 32 => g22_32 y
  | 35 => g22_35 y
  | _ => 0

private def g46_0 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (10733724 : Int) else default) else (if code == 1 then (-28623264 : Int) else default)) else (if code < 4 then (if code == 3 then (-10733724 : Int) else default) else (if code == 4 then (14311632 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-14311632 : Int) else default) else (if code == 10 then (3577908 : Int) else default)) else (if code < 14 then (if code == 11 then (-3577908 : Int) else default) else (if code < 15 then (if code == 14 then (-10733724 : Int) else default) else (if code == 15 then (28623264 : Int) else default))))) else (if code < 30 then (if code < 28 then (if code < 27 then (if code == 17 then (-14311632 : Int) else default) else (if code == 27 then (3577908 : Int) else default)) else (if code < 29 then (if code == 28 then (7155816 : Int) else default) else (if code == 29 then (-7155816 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (-3577908 : Int) else default) else (if code == 31 then (-7155816 : Int) else default)) else (if code < 33 then (if code == 32 then (3577908 : Int) else default) else (if code < 35 then (if code == 33 then (-17889540 : Int) else default) else (if code == 35 then (7155816 : Int) else default)))))

private def g46_1 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-28623264 : Int) else default) else (if code == 1 then (76328704 : Int) else default)) else (if code < 4 then (if code == 3 then (28623264 : Int) else default) else (if code == 4 then (-38164352 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (38164352 : Int) else default) else (if code == 10 then (-9541088 : Int) else default)) else (if code < 14 then (if code == 11 then (9541088 : Int) else default) else (if code < 15 then (if code == 14 then (28623264 : Int) else default) else (if code == 15 then (-76328704 : Int) else default))))) else (if code < 30 then (if code < 28 then (if code < 27 then (if code == 17 then (38164352 : Int) else default) else (if code == 27 then (-9541088 : Int) else default)) else (if code < 29 then (if code == 28 then (-19082176 : Int) else default) else (if code == 29 then (19082176 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (9541088 : Int) else default) else (if code == 31 then (19082176 : Int) else default)) else (if code < 33 then (if code == 32 then (-9541088 : Int) else default) else (if code < 35 then (if code == 33 then (47705440 : Int) else default) else (if code == 35 then (-19082176 : Int) else default)))))

private def g46_3 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-10733724 : Int) else default) else (if code == 1 then (28623264 : Int) else default)) else (if code < 4 then (if code == 3 then (10733724 : Int) else default) else (if code == 4 then (-14311632 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (14311632 : Int) else default) else (if code == 10 then (-3577908 : Int) else default)) else (if code < 14 then (if code == 11 then (3577908 : Int) else default) else (if code < 15 then (if code == 14 then (10733724 : Int) else default) else (if code == 15 then (-28623264 : Int) else default))))) else (if code < 30 then (if code < 28 then (if code < 27 then (if code == 17 then (14311632 : Int) else default) else (if code == 27 then (-3577908 : Int) else default)) else (if code < 29 then (if code == 28 then (-7155816 : Int) else default) else (if code == 29 then (7155816 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (3577908 : Int) else default) else (if code == 31 then (7155816 : Int) else default)) else (if code < 33 then (if code == 32 then (-3577908 : Int) else default) else (if code < 35 then (if code == 33 then (17889540 : Int) else default) else (if code == 35 then (-7155816 : Int) else default)))))

private def g46_4 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (14311632 : Int) else default) else (if code == 1 then (-38164352 : Int) else default)) else (if code < 4 then (if code == 3 then (-14311632 : Int) else default) else (if code == 4 then (19082176 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-19082176 : Int) else default) else (if code == 10 then (4770544 : Int) else default)) else (if code < 14 then (if code == 11 then (-4770544 : Int) else default) else (if code < 15 then (if code == 14 then (-14311632 : Int) else default) else (if code == 15 then (38164352 : Int) else default))))) else (if code < 30 then (if code < 28 then (if code < 27 then (if code == 17 then (-19082176 : Int) else default) else (if code == 27 then (4770544 : Int) else default)) else (if code < 29 then (if code == 28 then (9541088 : Int) else default) else (if code == 29 then (-9541088 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (-4770544 : Int) else default) else (if code == 31 then (-9541088 : Int) else default)) else (if code < 33 then (if code == 32 then (4770544 : Int) else default) else (if code < 35 then (if code == 33 then (-23852720 : Int) else default) else (if code == 35 then (9541088 : Int) else default)))))

private def g46_9 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-14311632 : Int) else default) else (if code == 1 then (38164352 : Int) else default)) else (if code < 4 then (if code == 3 then (14311632 : Int) else default) else (if code == 4 then (-19082176 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (19082176 : Int) else default) else (if code == 10 then (-4770544 : Int) else default)) else (if code < 14 then (if code == 11 then (4770544 : Int) else default) else (if code < 15 then (if code == 14 then (14311632 : Int) else default) else (if code == 15 then (-38164352 : Int) else default))))) else (if code < 30 then (if code < 28 then (if code < 27 then (if code == 17 then (19082176 : Int) else default) else (if code == 27 then (-4770544 : Int) else default)) else (if code < 29 then (if code == 28 then (-9541088 : Int) else default) else (if code == 29 then (9541088 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (4770544 : Int) else default) else (if code == 31 then (9541088 : Int) else default)) else (if code < 33 then (if code == 32 then (-4770544 : Int) else default) else (if code < 35 then (if code == 33 then (23852720 : Int) else default) else (if code == 35 then (-9541088 : Int) else default)))))

private def g46_10 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (3577908 : Int) else default) else (if code == 1 then (-9541088 : Int) else default)) else (if code < 4 then (if code == 3 then (-3577908 : Int) else default) else (if code == 4 then (4770544 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-4770544 : Int) else default) else (if code == 10 then (1192636 : Int) else default)) else (if code < 14 then (if code == 11 then (-1192636 : Int) else default) else (if code < 15 then (if code == 14 then (-3577908 : Int) else default) else (if code == 15 then (9541088 : Int) else default))))) else (if code < 30 then (if code < 28 then (if code < 27 then (if code == 17 then (-4770544 : Int) else default) else (if code == 27 then (1192636 : Int) else default)) else (if code < 29 then (if code == 28 then (2385272 : Int) else default) else (if code == 29 then (-2385272 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (-1192636 : Int) else default) else (if code == 31 then (-2385272 : Int) else default)) else (if code < 33 then (if code == 32 then (1192636 : Int) else default) else (if code < 35 then (if code == 33 then (-5963180 : Int) else default) else (if code == 35 then (2385272 : Int) else default)))))

private def g46_11 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-3577908 : Int) else default) else (if code == 1 then (9541088 : Int) else default)) else (if code < 4 then (if code == 3 then (3577908 : Int) else default) else (if code == 4 then (-4770544 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (4770544 : Int) else default) else (if code == 10 then (-1192636 : Int) else default)) else (if code < 14 then (if code == 11 then (1192636 : Int) else default) else (if code < 15 then (if code == 14 then (3577908 : Int) else default) else (if code == 15 then (-9541088 : Int) else default))))) else (if code < 30 then (if code < 28 then (if code < 27 then (if code == 17 then (4770544 : Int) else default) else (if code == 27 then (-1192636 : Int) else default)) else (if code < 29 then (if code == 28 then (-2385272 : Int) else default) else (if code == 29 then (2385272 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (1192636 : Int) else default) else (if code == 31 then (2385272 : Int) else default)) else (if code < 33 then (if code == 32 then (-1192636 : Int) else default) else (if code < 35 then (if code == 33 then (5963180 : Int) else default) else (if code == 35 then (-2385272 : Int) else default)))))

private def g46_14 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-10733724 : Int) else default) else (if code == 1 then (28623264 : Int) else default)) else (if code < 4 then (if code == 3 then (10733724 : Int) else default) else (if code == 4 then (-14311632 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (14311632 : Int) else default) else (if code == 10 then (-3577908 : Int) else default)) else (if code < 14 then (if code == 11 then (3577908 : Int) else default) else (if code < 15 then (if code == 14 then (10733724 : Int) else default) else (if code == 15 then (-28623264 : Int) else default))))) else (if code < 30 then (if code < 28 then (if code < 27 then (if code == 17 then (14311632 : Int) else default) else (if code == 27 then (-3577908 : Int) else default)) else (if code < 29 then (if code == 28 then (-7155816 : Int) else default) else (if code == 29 then (7155816 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (3577908 : Int) else default) else (if code == 31 then (7155816 : Int) else default)) else (if code < 33 then (if code == 32 then (-3577908 : Int) else default) else (if code < 35 then (if code == 33 then (17889540 : Int) else default) else (if code == 35 then (-7155816 : Int) else default)))))

private def g46_15 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (28623264 : Int) else default) else (if code == 1 then (-76328704 : Int) else default)) else (if code < 4 then (if code == 3 then (-28623264 : Int) else default) else (if code == 4 then (38164352 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-38164352 : Int) else default) else (if code == 10 then (9541088 : Int) else default)) else (if code < 14 then (if code == 11 then (-9541088 : Int) else default) else (if code < 15 then (if code == 14 then (-28623264 : Int) else default) else (if code == 15 then (76328704 : Int) else default))))) else (if code < 30 then (if code < 28 then (if code < 27 then (if code == 17 then (-38164352 : Int) else default) else (if code == 27 then (9541088 : Int) else default)) else (if code < 29 then (if code == 28 then (19082176 : Int) else default) else (if code == 29 then (-19082176 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (-9541088 : Int) else default) else (if code == 31 then (-19082176 : Int) else default)) else (if code < 33 then (if code == 32 then (9541088 : Int) else default) else (if code < 35 then (if code == 33 then (-47705440 : Int) else default) else (if code == 35 then (19082176 : Int) else default)))))

private def g46_17 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-14311632 : Int) else default) else (if code == 1 then (38164352 : Int) else default)) else (if code < 4 then (if code == 3 then (14311632 : Int) else default) else (if code == 4 then (-19082176 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (19082176 : Int) else default) else (if code == 10 then (-4770544 : Int) else default)) else (if code < 14 then (if code == 11 then (4770544 : Int) else default) else (if code < 15 then (if code == 14 then (14311632 : Int) else default) else (if code == 15 then (-38164352 : Int) else default))))) else (if code < 30 then (if code < 28 then (if code < 27 then (if code == 17 then (19082176 : Int) else default) else (if code == 27 then (-4770544 : Int) else default)) else (if code < 29 then (if code == 28 then (-9541088 : Int) else default) else (if code == 29 then (9541088 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (4770544 : Int) else default) else (if code == 31 then (9541088 : Int) else default)) else (if code < 33 then (if code == 32 then (-4770544 : Int) else default) else (if code < 35 then (if code == 33 then (23852720 : Int) else default) else (if code == 35 then (-9541088 : Int) else default)))))

private def g46_27 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (3577908 : Int) else default) else (if code == 1 then (-9541088 : Int) else default)) else (if code < 4 then (if code == 3 then (-3577908 : Int) else default) else (if code == 4 then (4770544 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-4770544 : Int) else default) else (if code == 10 then (1192636 : Int) else default)) else (if code < 14 then (if code == 11 then (-1192636 : Int) else default) else (if code < 15 then (if code == 14 then (-3577908 : Int) else default) else (if code == 15 then (9541088 : Int) else default))))) else (if code < 30 then (if code < 28 then (if code < 27 then (if code == 17 then (-4770544 : Int) else default) else (if code == 27 then (1192636 : Int) else default)) else (if code < 29 then (if code == 28 then (2385272 : Int) else default) else (if code == 29 then (-2385272 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (-1192636 : Int) else default) else (if code == 31 then (-2385272 : Int) else default)) else (if code < 33 then (if code == 32 then (1192636 : Int) else default) else (if code < 35 then (if code == 33 then (-5963180 : Int) else default) else (if code == 35 then (2385272 : Int) else default)))))

private def g46_28 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (7155816 : Int) else default) else (if code == 1 then (-19082176 : Int) else default)) else (if code < 4 then (if code == 3 then (-7155816 : Int) else default) else (if code == 4 then (9541088 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-9541088 : Int) else default) else (if code == 10 then (2385272 : Int) else default)) else (if code < 14 then (if code == 11 then (-2385272 : Int) else default) else (if code < 15 then (if code == 14 then (-7155816 : Int) else default) else (if code == 15 then (19082176 : Int) else default))))) else (if code < 30 then (if code < 28 then (if code < 27 then (if code == 17 then (-9541088 : Int) else default) else (if code == 27 then (2385272 : Int) else default)) else (if code < 29 then (if code == 28 then (4770544 : Int) else default) else (if code == 29 then (-4770544 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (-2385272 : Int) else default) else (if code == 31 then (-4770544 : Int) else default)) else (if code < 33 then (if code == 32 then (2385272 : Int) else default) else (if code < 35 then (if code == 33 then (-11926360 : Int) else default) else (if code == 35 then (4770544 : Int) else default)))))

private def g46_29 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-7155816 : Int) else default) else (if code == 1 then (19082176 : Int) else default)) else (if code < 4 then (if code == 3 then (7155816 : Int) else default) else (if code == 4 then (-9541088 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (9541088 : Int) else default) else (if code == 10 then (-2385272 : Int) else default)) else (if code < 14 then (if code == 11 then (2385272 : Int) else default) else (if code < 15 then (if code == 14 then (7155816 : Int) else default) else (if code == 15 then (-19082176 : Int) else default))))) else (if code < 30 then (if code < 28 then (if code < 27 then (if code == 17 then (9541088 : Int) else default) else (if code == 27 then (-2385272 : Int) else default)) else (if code < 29 then (if code == 28 then (-4770544 : Int) else default) else (if code == 29 then (4770544 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (2385272 : Int) else default) else (if code == 31 then (4770544 : Int) else default)) else (if code < 33 then (if code == 32 then (-2385272 : Int) else default) else (if code < 35 then (if code == 33 then (11926360 : Int) else default) else (if code == 35 then (-4770544 : Int) else default)))))

private def g46_30 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-3577908 : Int) else default) else (if code == 1 then (9541088 : Int) else default)) else (if code < 4 then (if code == 3 then (3577908 : Int) else default) else (if code == 4 then (-4770544 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (4770544 : Int) else default) else (if code == 10 then (-1192636 : Int) else default)) else (if code < 14 then (if code == 11 then (1192636 : Int) else default) else (if code < 15 then (if code == 14 then (3577908 : Int) else default) else (if code == 15 then (-9541088 : Int) else default))))) else (if code < 30 then (if code < 28 then (if code < 27 then (if code == 17 then (4770544 : Int) else default) else (if code == 27 then (-1192636 : Int) else default)) else (if code < 29 then (if code == 28 then (-2385272 : Int) else default) else (if code == 29 then (2385272 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (1192636 : Int) else default) else (if code == 31 then (2385272 : Int) else default)) else (if code < 33 then (if code == 32 then (-1192636 : Int) else default) else (if code < 35 then (if code == 33 then (5963180 : Int) else default) else (if code == 35 then (-2385272 : Int) else default)))))

private def g46_31 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-7155816 : Int) else default) else (if code == 1 then (19082176 : Int) else default)) else (if code < 4 then (if code == 3 then (7155816 : Int) else default) else (if code == 4 then (-9541088 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (9541088 : Int) else default) else (if code == 10 then (-2385272 : Int) else default)) else (if code < 14 then (if code == 11 then (2385272 : Int) else default) else (if code < 15 then (if code == 14 then (7155816 : Int) else default) else (if code == 15 then (-19082176 : Int) else default))))) else (if code < 30 then (if code < 28 then (if code < 27 then (if code == 17 then (9541088 : Int) else default) else (if code == 27 then (-2385272 : Int) else default)) else (if code < 29 then (if code == 28 then (-4770544 : Int) else default) else (if code == 29 then (4770544 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (2385272 : Int) else default) else (if code == 31 then (4770544 : Int) else default)) else (if code < 33 then (if code == 32 then (-2385272 : Int) else default) else (if code < 35 then (if code == 33 then (11926360 : Int) else default) else (if code == 35 then (-4770544 : Int) else default)))))

private def g46_32 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (3577908 : Int) else default) else (if code == 1 then (-9541088 : Int) else default)) else (if code < 4 then (if code == 3 then (-3577908 : Int) else default) else (if code == 4 then (4770544 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-4770544 : Int) else default) else (if code == 10 then (1192636 : Int) else default)) else (if code < 14 then (if code == 11 then (-1192636 : Int) else default) else (if code < 15 then (if code == 14 then (-3577908 : Int) else default) else (if code == 15 then (9541088 : Int) else default))))) else (if code < 30 then (if code < 28 then (if code < 27 then (if code == 17 then (-4770544 : Int) else default) else (if code == 27 then (1192636 : Int) else default)) else (if code < 29 then (if code == 28 then (2385272 : Int) else default) else (if code == 29 then (-2385272 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (-1192636 : Int) else default) else (if code == 31 then (-2385272 : Int) else default)) else (if code < 33 then (if code == 32 then (1192636 : Int) else default) else (if code < 35 then (if code == 33 then (-5963180 : Int) else default) else (if code == 35 then (2385272 : Int) else default)))))

private def g46_33 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-17889540 : Int) else default) else (if code == 1 then (47705440 : Int) else default)) else (if code < 4 then (if code == 3 then (17889540 : Int) else default) else (if code == 4 then (-23852720 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (23852720 : Int) else default) else (if code == 10 then (-5963180 : Int) else default)) else (if code < 14 then (if code == 11 then (5963180 : Int) else default) else (if code < 15 then (if code == 14 then (17889540 : Int) else default) else (if code == 15 then (-47705440 : Int) else default))))) else (if code < 30 then (if code < 28 then (if code < 27 then (if code == 17 then (23852720 : Int) else default) else (if code == 27 then (-5963180 : Int) else default)) else (if code < 29 then (if code == 28 then (-11926360 : Int) else default) else (if code == 29 then (11926360 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (5963180 : Int) else default) else (if code == 31 then (11926360 : Int) else default)) else (if code < 33 then (if code == 32 then (-5963180 : Int) else default) else (if code < 35 then (if code == 33 then (29815900 : Int) else default) else (if code == 35 then (-11926360 : Int) else default)))))

private def g46_35 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (7155816 : Int) else default) else (if code == 1 then (-19082176 : Int) else default)) else (if code < 4 then (if code == 3 then (-7155816 : Int) else default) else (if code == 4 then (9541088 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-9541088 : Int) else default) else (if code == 10 then (2385272 : Int) else default)) else (if code < 14 then (if code == 11 then (-2385272 : Int) else default) else (if code < 15 then (if code == 14 then (-7155816 : Int) else default) else (if code == 15 then (19082176 : Int) else default))))) else (if code < 30 then (if code < 28 then (if code < 27 then (if code == 17 then (-9541088 : Int) else default) else (if code == 27 then (2385272 : Int) else default)) else (if code < 29 then (if code == 28 then (4770544 : Int) else default) else (if code == 29 then (-4770544 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (-2385272 : Int) else default) else (if code == 31 then (-4770544 : Int) else default)) else (if code < 33 then (if code == 32 then (2385272 : Int) else default) else (if code < 35 then (if code == 33 then (-11926360 : Int) else default) else (if code == 35 then (4770544 : Int) else default)))))

private def pair46 (x y : Nat) : Int := match x with
  | 0 => g46_0 y
  | 1 => g46_1 y
  | 3 => g46_3 y
  | 4 => g46_4 y
  | 9 => g46_9 y
  | 10 => g46_10 y
  | 11 => g46_11 y
  | 14 => g46_14 y
  | 15 => g46_15 y
  | 17 => g46_17 y
  | 27 => g46_27 y
  | 28 => g46_28 y
  | 29 => g46_29 y
  | 30 => g46_30 y
  | 31 => g46_31 y
  | 32 => g46_32 y
  | 33 => g46_33 y
  | 35 => g46_35 y
  | _ => 0

private def entry (p x y : Nat) : Int := match p with
  | 1 => pair1 x y
  | 3 => pair3 x y
  | 4 => pair4 x y
  | 9 => pair9 x y
  | 11 => pair11 x y
  | 16 => pair16 x y
  | 21 => pair21 x y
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
private theorem ok3_0 : ∀ y : Fin 36, entry 3 0 y.val = gram 3 0 y.val := by decide +kernel
private theorem ok3_1 : ∀ y : Fin 36, entry 3 1 y.val = gram 3 1 y.val := by decide +kernel
private theorem ok3_2 : ∀ y : Fin 36, entry 3 2 y.val = gram 3 2 y.val := by decide +kernel
private theorem ok3_3 : ∀ y : Fin 36, entry 3 3 y.val = gram 3 3 y.val := by decide +kernel
private theorem ok3_4 : ∀ y : Fin 36, entry 3 4 y.val = gram 3 4 y.val := by decide +kernel
private theorem ok3_5 : ∀ y : Fin 36, entry 3 5 y.val = gram 3 5 y.val := by decide +kernel
private theorem ok3_6 : ∀ y : Fin 36, entry 3 6 y.val = gram 3 6 y.val := by decide +kernel
private theorem ok3_7 : ∀ y : Fin 36, entry 3 7 y.val = gram 3 7 y.val := by decide +kernel
private theorem ok3_8 : ∀ y : Fin 36, entry 3 8 y.val = gram 3 8 y.val := by decide +kernel
private theorem ok3_9 : ∀ y : Fin 36, entry 3 9 y.val = gram 3 9 y.val := by decide +kernel
private theorem ok3_10 : ∀ y : Fin 36, entry 3 10 y.val = gram 3 10 y.val := by decide +kernel
private theorem ok3_11 : ∀ y : Fin 36, entry 3 11 y.val = gram 3 11 y.val := by decide +kernel
private theorem ok3_12 : ∀ y : Fin 36, entry 3 12 y.val = gram 3 12 y.val := by decide +kernel
private theorem ok3_13 : ∀ y : Fin 36, entry 3 13 y.val = gram 3 13 y.val := by decide +kernel
private theorem ok3_14 : ∀ y : Fin 36, entry 3 14 y.val = gram 3 14 y.val := by decide +kernel
private theorem ok3_15 : ∀ y : Fin 36, entry 3 15 y.val = gram 3 15 y.val := by decide +kernel
private theorem ok3_16 : ∀ y : Fin 36, entry 3 16 y.val = gram 3 16 y.val := by decide +kernel
private theorem ok3_17 : ∀ y : Fin 36, entry 3 17 y.val = gram 3 17 y.val := by decide +kernel
private theorem ok3_18 : ∀ y : Fin 36, entry 3 18 y.val = gram 3 18 y.val := by decide +kernel
private theorem ok3_19 : ∀ y : Fin 36, entry 3 19 y.val = gram 3 19 y.val := by decide +kernel
private theorem ok3_20 : ∀ y : Fin 36, entry 3 20 y.val = gram 3 20 y.val := by decide +kernel
private theorem ok3_21 : ∀ y : Fin 36, entry 3 21 y.val = gram 3 21 y.val := by decide +kernel
private theorem ok3_22 : ∀ y : Fin 36, entry 3 22 y.val = gram 3 22 y.val := by decide +kernel
private theorem ok3_23 : ∀ y : Fin 36, entry 3 23 y.val = gram 3 23 y.val := by decide +kernel
private theorem ok3_24 : ∀ y : Fin 36, entry 3 24 y.val = gram 3 24 y.val := by decide +kernel
private theorem ok3_25 : ∀ y : Fin 36, entry 3 25 y.val = gram 3 25 y.val := by decide +kernel
private theorem ok3_26 : ∀ y : Fin 36, entry 3 26 y.val = gram 3 26 y.val := by decide +kernel
private theorem ok3_27 : ∀ y : Fin 36, entry 3 27 y.val = gram 3 27 y.val := by decide +kernel
private theorem ok3_28 : ∀ y : Fin 36, entry 3 28 y.val = gram 3 28 y.val := by decide +kernel
private theorem ok3_29 : ∀ y : Fin 36, entry 3 29 y.val = gram 3 29 y.val := by decide +kernel
private theorem ok3_30 : ∀ y : Fin 36, entry 3 30 y.val = gram 3 30 y.val := by decide +kernel
private theorem ok3_31 : ∀ y : Fin 36, entry 3 31 y.val = gram 3 31 y.val := by decide +kernel
private theorem ok3_32 : ∀ y : Fin 36, entry 3 32 y.val = gram 3 32 y.val := by decide +kernel
private theorem ok3_33 : ∀ y : Fin 36, entry 3 33 y.val = gram 3 33 y.val := by decide +kernel
private theorem ok3_34 : ∀ y : Fin 36, entry 3 34 y.val = gram 3 34 y.val := by decide +kernel
private theorem ok3_35 : ∀ y : Fin 36, entry 3 35 y.val = gram 3 35 y.val := by decide +kernel
private theorem ok3 : ∀ x y : Fin 36, entry 3 x.val y.val = gram 3 x.val y.val
  | ⟨0,_⟩ => ok3_0
  | ⟨1,_⟩ => ok3_1
  | ⟨2,_⟩ => ok3_2
  | ⟨3,_⟩ => ok3_3
  | ⟨4,_⟩ => ok3_4
  | ⟨5,_⟩ => ok3_5
  | ⟨6,_⟩ => ok3_6
  | ⟨7,_⟩ => ok3_7
  | ⟨8,_⟩ => ok3_8
  | ⟨9,_⟩ => ok3_9
  | ⟨10,_⟩ => ok3_10
  | ⟨11,_⟩ => ok3_11
  | ⟨12,_⟩ => ok3_12
  | ⟨13,_⟩ => ok3_13
  | ⟨14,_⟩ => ok3_14
  | ⟨15,_⟩ => ok3_15
  | ⟨16,_⟩ => ok3_16
  | ⟨17,_⟩ => ok3_17
  | ⟨18,_⟩ => ok3_18
  | ⟨19,_⟩ => ok3_19
  | ⟨20,_⟩ => ok3_20
  | ⟨21,_⟩ => ok3_21
  | ⟨22,_⟩ => ok3_22
  | ⟨23,_⟩ => ok3_23
  | ⟨24,_⟩ => ok3_24
  | ⟨25,_⟩ => ok3_25
  | ⟨26,_⟩ => ok3_26
  | ⟨27,_⟩ => ok3_27
  | ⟨28,_⟩ => ok3_28
  | ⟨29,_⟩ => ok3_29
  | ⟨30,_⟩ => ok3_30
  | ⟨31,_⟩ => ok3_31
  | ⟨32,_⟩ => ok3_32
  | ⟨33,_⟩ => ok3_33
  | ⟨34,_⟩ => ok3_34
  | ⟨35,_⟩ => ok3_35
  | ⟨n+36,h⟩ => by omega
private theorem ok4_0 : ∀ y : Fin 36, entry 4 0 y.val = gram 4 0 y.val := by decide +kernel
private theorem ok4_1 : ∀ y : Fin 36, entry 4 1 y.val = gram 4 1 y.val := by decide +kernel
private theorem ok4_2 : ∀ y : Fin 36, entry 4 2 y.val = gram 4 2 y.val := by decide +kernel
private theorem ok4_3 : ∀ y : Fin 36, entry 4 3 y.val = gram 4 3 y.val := by decide +kernel
private theorem ok4_4 : ∀ y : Fin 36, entry 4 4 y.val = gram 4 4 y.val := by decide +kernel
private theorem ok4_5 : ∀ y : Fin 36, entry 4 5 y.val = gram 4 5 y.val := by decide +kernel
private theorem ok4_6 : ∀ y : Fin 36, entry 4 6 y.val = gram 4 6 y.val := by decide +kernel
private theorem ok4_7 : ∀ y : Fin 36, entry 4 7 y.val = gram 4 7 y.val := by decide +kernel
private theorem ok4_8 : ∀ y : Fin 36, entry 4 8 y.val = gram 4 8 y.val := by decide +kernel
private theorem ok4_9 : ∀ y : Fin 36, entry 4 9 y.val = gram 4 9 y.val := by decide +kernel
private theorem ok4_10 : ∀ y : Fin 36, entry 4 10 y.val = gram 4 10 y.val := by decide +kernel
private theorem ok4_11 : ∀ y : Fin 36, entry 4 11 y.val = gram 4 11 y.val := by decide +kernel
private theorem ok4_12 : ∀ y : Fin 36, entry 4 12 y.val = gram 4 12 y.val := by decide +kernel
private theorem ok4_13 : ∀ y : Fin 36, entry 4 13 y.val = gram 4 13 y.val := by decide +kernel
private theorem ok4_14 : ∀ y : Fin 36, entry 4 14 y.val = gram 4 14 y.val := by decide +kernel
private theorem ok4_15 : ∀ y : Fin 36, entry 4 15 y.val = gram 4 15 y.val := by decide +kernel
private theorem ok4_16 : ∀ y : Fin 36, entry 4 16 y.val = gram 4 16 y.val := by decide +kernel
private theorem ok4_17 : ∀ y : Fin 36, entry 4 17 y.val = gram 4 17 y.val := by decide +kernel
private theorem ok4_18 : ∀ y : Fin 36, entry 4 18 y.val = gram 4 18 y.val := by decide +kernel
private theorem ok4_19 : ∀ y : Fin 36, entry 4 19 y.val = gram 4 19 y.val := by decide +kernel
private theorem ok4_20 : ∀ y : Fin 36, entry 4 20 y.val = gram 4 20 y.val := by decide +kernel
private theorem ok4_21 : ∀ y : Fin 36, entry 4 21 y.val = gram 4 21 y.val := by decide +kernel
private theorem ok4_22 : ∀ y : Fin 36, entry 4 22 y.val = gram 4 22 y.val := by decide +kernel
private theorem ok4_23 : ∀ y : Fin 36, entry 4 23 y.val = gram 4 23 y.val := by decide +kernel
private theorem ok4_24 : ∀ y : Fin 36, entry 4 24 y.val = gram 4 24 y.val := by decide +kernel
private theorem ok4_25 : ∀ y : Fin 36, entry 4 25 y.val = gram 4 25 y.val := by decide +kernel
private theorem ok4_26 : ∀ y : Fin 36, entry 4 26 y.val = gram 4 26 y.val := by decide +kernel
private theorem ok4_27 : ∀ y : Fin 36, entry 4 27 y.val = gram 4 27 y.val := by decide +kernel
private theorem ok4_28 : ∀ y : Fin 36, entry 4 28 y.val = gram 4 28 y.val := by decide +kernel
private theorem ok4_29 : ∀ y : Fin 36, entry 4 29 y.val = gram 4 29 y.val := by decide +kernel
private theorem ok4_30 : ∀ y : Fin 36, entry 4 30 y.val = gram 4 30 y.val := by decide +kernel
private theorem ok4_31 : ∀ y : Fin 36, entry 4 31 y.val = gram 4 31 y.val := by decide +kernel
private theorem ok4_32 : ∀ y : Fin 36, entry 4 32 y.val = gram 4 32 y.val := by decide +kernel
private theorem ok4_33 : ∀ y : Fin 36, entry 4 33 y.val = gram 4 33 y.val := by decide +kernel
private theorem ok4_34 : ∀ y : Fin 36, entry 4 34 y.val = gram 4 34 y.val := by decide +kernel
private theorem ok4_35 : ∀ y : Fin 36, entry 4 35 y.val = gram 4 35 y.val := by decide +kernel
private theorem ok4 : ∀ x y : Fin 36, entry 4 x.val y.val = gram 4 x.val y.val
  | ⟨0,_⟩ => ok4_0
  | ⟨1,_⟩ => ok4_1
  | ⟨2,_⟩ => ok4_2
  | ⟨3,_⟩ => ok4_3
  | ⟨4,_⟩ => ok4_4
  | ⟨5,_⟩ => ok4_5
  | ⟨6,_⟩ => ok4_6
  | ⟨7,_⟩ => ok4_7
  | ⟨8,_⟩ => ok4_8
  | ⟨9,_⟩ => ok4_9
  | ⟨10,_⟩ => ok4_10
  | ⟨11,_⟩ => ok4_11
  | ⟨12,_⟩ => ok4_12
  | ⟨13,_⟩ => ok4_13
  | ⟨14,_⟩ => ok4_14
  | ⟨15,_⟩ => ok4_15
  | ⟨16,_⟩ => ok4_16
  | ⟨17,_⟩ => ok4_17
  | ⟨18,_⟩ => ok4_18
  | ⟨19,_⟩ => ok4_19
  | ⟨20,_⟩ => ok4_20
  | ⟨21,_⟩ => ok4_21
  | ⟨22,_⟩ => ok4_22
  | ⟨23,_⟩ => ok4_23
  | ⟨24,_⟩ => ok4_24
  | ⟨25,_⟩ => ok4_25
  | ⟨26,_⟩ => ok4_26
  | ⟨27,_⟩ => ok4_27
  | ⟨28,_⟩ => ok4_28
  | ⟨29,_⟩ => ok4_29
  | ⟨30,_⟩ => ok4_30
  | ⟨31,_⟩ => ok4_31
  | ⟨32,_⟩ => ok4_32
  | ⟨33,_⟩ => ok4_33
  | ⟨34,_⟩ => ok4_34
  | ⟨35,_⟩ => ok4_35
  | ⟨n+36,h⟩ => by omega
private theorem ok9_0 : ∀ y : Fin 36, entry 9 0 y.val = gram 9 0 y.val := by decide +kernel
private theorem ok9_1 : ∀ y : Fin 36, entry 9 1 y.val = gram 9 1 y.val := by decide +kernel
private theorem ok9_2 : ∀ y : Fin 36, entry 9 2 y.val = gram 9 2 y.val := by decide +kernel
private theorem ok9_3 : ∀ y : Fin 36, entry 9 3 y.val = gram 9 3 y.val := by decide +kernel
private theorem ok9_4 : ∀ y : Fin 36, entry 9 4 y.val = gram 9 4 y.val := by decide +kernel
private theorem ok9_5 : ∀ y : Fin 36, entry 9 5 y.val = gram 9 5 y.val := by decide +kernel
private theorem ok9_6 : ∀ y : Fin 36, entry 9 6 y.val = gram 9 6 y.val := by decide +kernel
private theorem ok9_7 : ∀ y : Fin 36, entry 9 7 y.val = gram 9 7 y.val := by decide +kernel
private theorem ok9_8 : ∀ y : Fin 36, entry 9 8 y.val = gram 9 8 y.val := by decide +kernel
private theorem ok9_9 : ∀ y : Fin 36, entry 9 9 y.val = gram 9 9 y.val := by decide +kernel
private theorem ok9_10 : ∀ y : Fin 36, entry 9 10 y.val = gram 9 10 y.val := by decide +kernel
private theorem ok9_11 : ∀ y : Fin 36, entry 9 11 y.val = gram 9 11 y.val := by decide +kernel
private theorem ok9_12 : ∀ y : Fin 36, entry 9 12 y.val = gram 9 12 y.val := by decide +kernel
private theorem ok9_13 : ∀ y : Fin 36, entry 9 13 y.val = gram 9 13 y.val := by decide +kernel
private theorem ok9_14 : ∀ y : Fin 36, entry 9 14 y.val = gram 9 14 y.val := by decide +kernel
private theorem ok9_15 : ∀ y : Fin 36, entry 9 15 y.val = gram 9 15 y.val := by decide +kernel
private theorem ok9_16 : ∀ y : Fin 36, entry 9 16 y.val = gram 9 16 y.val := by decide +kernel
private theorem ok9_17 : ∀ y : Fin 36, entry 9 17 y.val = gram 9 17 y.val := by decide +kernel
private theorem ok9_18 : ∀ y : Fin 36, entry 9 18 y.val = gram 9 18 y.val := by decide +kernel
private theorem ok9_19 : ∀ y : Fin 36, entry 9 19 y.val = gram 9 19 y.val := by decide +kernel
private theorem ok9_20 : ∀ y : Fin 36, entry 9 20 y.val = gram 9 20 y.val := by decide +kernel
private theorem ok9_21 : ∀ y : Fin 36, entry 9 21 y.val = gram 9 21 y.val := by decide +kernel
private theorem ok9_22 : ∀ y : Fin 36, entry 9 22 y.val = gram 9 22 y.val := by decide +kernel
private theorem ok9_23 : ∀ y : Fin 36, entry 9 23 y.val = gram 9 23 y.val := by decide +kernel
private theorem ok9_24 : ∀ y : Fin 36, entry 9 24 y.val = gram 9 24 y.val := by decide +kernel
private theorem ok9_25 : ∀ y : Fin 36, entry 9 25 y.val = gram 9 25 y.val := by decide +kernel
private theorem ok9_26 : ∀ y : Fin 36, entry 9 26 y.val = gram 9 26 y.val := by decide +kernel
private theorem ok9_27 : ∀ y : Fin 36, entry 9 27 y.val = gram 9 27 y.val := by decide +kernel
private theorem ok9_28 : ∀ y : Fin 36, entry 9 28 y.val = gram 9 28 y.val := by decide +kernel
private theorem ok9_29 : ∀ y : Fin 36, entry 9 29 y.val = gram 9 29 y.val := by decide +kernel
private theorem ok9_30 : ∀ y : Fin 36, entry 9 30 y.val = gram 9 30 y.val := by decide +kernel
private theorem ok9_31 : ∀ y : Fin 36, entry 9 31 y.val = gram 9 31 y.val := by decide +kernel
private theorem ok9_32 : ∀ y : Fin 36, entry 9 32 y.val = gram 9 32 y.val := by decide +kernel
private theorem ok9_33 : ∀ y : Fin 36, entry 9 33 y.val = gram 9 33 y.val := by decide +kernel
private theorem ok9_34 : ∀ y : Fin 36, entry 9 34 y.val = gram 9 34 y.val := by decide +kernel
private theorem ok9_35 : ∀ y : Fin 36, entry 9 35 y.val = gram 9 35 y.val := by decide +kernel
private theorem ok9 : ∀ x y : Fin 36, entry 9 x.val y.val = gram 9 x.val y.val
  | ⟨0,_⟩ => ok9_0
  | ⟨1,_⟩ => ok9_1
  | ⟨2,_⟩ => ok9_2
  | ⟨3,_⟩ => ok9_3
  | ⟨4,_⟩ => ok9_4
  | ⟨5,_⟩ => ok9_5
  | ⟨6,_⟩ => ok9_6
  | ⟨7,_⟩ => ok9_7
  | ⟨8,_⟩ => ok9_8
  | ⟨9,_⟩ => ok9_9
  | ⟨10,_⟩ => ok9_10
  | ⟨11,_⟩ => ok9_11
  | ⟨12,_⟩ => ok9_12
  | ⟨13,_⟩ => ok9_13
  | ⟨14,_⟩ => ok9_14
  | ⟨15,_⟩ => ok9_15
  | ⟨16,_⟩ => ok9_16
  | ⟨17,_⟩ => ok9_17
  | ⟨18,_⟩ => ok9_18
  | ⟨19,_⟩ => ok9_19
  | ⟨20,_⟩ => ok9_20
  | ⟨21,_⟩ => ok9_21
  | ⟨22,_⟩ => ok9_22
  | ⟨23,_⟩ => ok9_23
  | ⟨24,_⟩ => ok9_24
  | ⟨25,_⟩ => ok9_25
  | ⟨26,_⟩ => ok9_26
  | ⟨27,_⟩ => ok9_27
  | ⟨28,_⟩ => ok9_28
  | ⟨29,_⟩ => ok9_29
  | ⟨30,_⟩ => ok9_30
  | ⟨31,_⟩ => ok9_31
  | ⟨32,_⟩ => ok9_32
  | ⟨33,_⟩ => ok9_33
  | ⟨34,_⟩ => ok9_34
  | ⟨35,_⟩ => ok9_35
  | ⟨n+36,h⟩ => by omega
private theorem ok11_0 : ∀ y : Fin 36, entry 11 0 y.val = gram 11 0 y.val := by decide +kernel
private theorem ok11_1 : ∀ y : Fin 36, entry 11 1 y.val = gram 11 1 y.val := by decide +kernel
private theorem ok11_2 : ∀ y : Fin 36, entry 11 2 y.val = gram 11 2 y.val := by decide +kernel
private theorem ok11_3 : ∀ y : Fin 36, entry 11 3 y.val = gram 11 3 y.val := by decide +kernel
private theorem ok11_4 : ∀ y : Fin 36, entry 11 4 y.val = gram 11 4 y.val := by decide +kernel
private theorem ok11_5 : ∀ y : Fin 36, entry 11 5 y.val = gram 11 5 y.val := by decide +kernel
private theorem ok11_6 : ∀ y : Fin 36, entry 11 6 y.val = gram 11 6 y.val := by decide +kernel
private theorem ok11_7 : ∀ y : Fin 36, entry 11 7 y.val = gram 11 7 y.val := by decide +kernel
private theorem ok11_8 : ∀ y : Fin 36, entry 11 8 y.val = gram 11 8 y.val := by decide +kernel
private theorem ok11_9 : ∀ y : Fin 36, entry 11 9 y.val = gram 11 9 y.val := by decide +kernel
private theorem ok11_10 : ∀ y : Fin 36, entry 11 10 y.val = gram 11 10 y.val := by decide +kernel
private theorem ok11_11 : ∀ y : Fin 36, entry 11 11 y.val = gram 11 11 y.val := by decide +kernel
private theorem ok11_12 : ∀ y : Fin 36, entry 11 12 y.val = gram 11 12 y.val := by decide +kernel
private theorem ok11_13 : ∀ y : Fin 36, entry 11 13 y.val = gram 11 13 y.val := by decide +kernel
private theorem ok11_14 : ∀ y : Fin 36, entry 11 14 y.val = gram 11 14 y.val := by decide +kernel
private theorem ok11_15 : ∀ y : Fin 36, entry 11 15 y.val = gram 11 15 y.val := by decide +kernel
private theorem ok11_16 : ∀ y : Fin 36, entry 11 16 y.val = gram 11 16 y.val := by decide +kernel
private theorem ok11_17 : ∀ y : Fin 36, entry 11 17 y.val = gram 11 17 y.val := by decide +kernel
private theorem ok11_18 : ∀ y : Fin 36, entry 11 18 y.val = gram 11 18 y.val := by decide +kernel
private theorem ok11_19 : ∀ y : Fin 36, entry 11 19 y.val = gram 11 19 y.val := by decide +kernel
private theorem ok11_20 : ∀ y : Fin 36, entry 11 20 y.val = gram 11 20 y.val := by decide +kernel
private theorem ok11_21 : ∀ y : Fin 36, entry 11 21 y.val = gram 11 21 y.val := by decide +kernel
private theorem ok11_22 : ∀ y : Fin 36, entry 11 22 y.val = gram 11 22 y.val := by decide +kernel
private theorem ok11_23 : ∀ y : Fin 36, entry 11 23 y.val = gram 11 23 y.val := by decide +kernel
private theorem ok11_24 : ∀ y : Fin 36, entry 11 24 y.val = gram 11 24 y.val := by decide +kernel
private theorem ok11_25 : ∀ y : Fin 36, entry 11 25 y.val = gram 11 25 y.val := by decide +kernel
private theorem ok11_26 : ∀ y : Fin 36, entry 11 26 y.val = gram 11 26 y.val := by decide +kernel
private theorem ok11_27 : ∀ y : Fin 36, entry 11 27 y.val = gram 11 27 y.val := by decide +kernel
private theorem ok11_28 : ∀ y : Fin 36, entry 11 28 y.val = gram 11 28 y.val := by decide +kernel
private theorem ok11_29 : ∀ y : Fin 36, entry 11 29 y.val = gram 11 29 y.val := by decide +kernel
private theorem ok11_30 : ∀ y : Fin 36, entry 11 30 y.val = gram 11 30 y.val := by decide +kernel
private theorem ok11_31 : ∀ y : Fin 36, entry 11 31 y.val = gram 11 31 y.val := by decide +kernel
private theorem ok11_32 : ∀ y : Fin 36, entry 11 32 y.val = gram 11 32 y.val := by decide +kernel
private theorem ok11_33 : ∀ y : Fin 36, entry 11 33 y.val = gram 11 33 y.val := by decide +kernel
private theorem ok11_34 : ∀ y : Fin 36, entry 11 34 y.val = gram 11 34 y.val := by decide +kernel
private theorem ok11_35 : ∀ y : Fin 36, entry 11 35 y.val = gram 11 35 y.val := by decide +kernel
private theorem ok11 : ∀ x y : Fin 36, entry 11 x.val y.val = gram 11 x.val y.val
  | ⟨0,_⟩ => ok11_0
  | ⟨1,_⟩ => ok11_1
  | ⟨2,_⟩ => ok11_2
  | ⟨3,_⟩ => ok11_3
  | ⟨4,_⟩ => ok11_4
  | ⟨5,_⟩ => ok11_5
  | ⟨6,_⟩ => ok11_6
  | ⟨7,_⟩ => ok11_7
  | ⟨8,_⟩ => ok11_8
  | ⟨9,_⟩ => ok11_9
  | ⟨10,_⟩ => ok11_10
  | ⟨11,_⟩ => ok11_11
  | ⟨12,_⟩ => ok11_12
  | ⟨13,_⟩ => ok11_13
  | ⟨14,_⟩ => ok11_14
  | ⟨15,_⟩ => ok11_15
  | ⟨16,_⟩ => ok11_16
  | ⟨17,_⟩ => ok11_17
  | ⟨18,_⟩ => ok11_18
  | ⟨19,_⟩ => ok11_19
  | ⟨20,_⟩ => ok11_20
  | ⟨21,_⟩ => ok11_21
  | ⟨22,_⟩ => ok11_22
  | ⟨23,_⟩ => ok11_23
  | ⟨24,_⟩ => ok11_24
  | ⟨25,_⟩ => ok11_25
  | ⟨26,_⟩ => ok11_26
  | ⟨27,_⟩ => ok11_27
  | ⟨28,_⟩ => ok11_28
  | ⟨29,_⟩ => ok11_29
  | ⟨30,_⟩ => ok11_30
  | ⟨31,_⟩ => ok11_31
  | ⟨32,_⟩ => ok11_32
  | ⟨33,_⟩ => ok11_33
  | ⟨34,_⟩ => ok11_34
  | ⟨35,_⟩ => ok11_35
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
private theorem ok21_0 : ∀ y : Fin 36, entry 21 0 y.val = gram 21 0 y.val := by decide +kernel
private theorem ok21_1 : ∀ y : Fin 36, entry 21 1 y.val = gram 21 1 y.val := by decide +kernel
private theorem ok21_2 : ∀ y : Fin 36, entry 21 2 y.val = gram 21 2 y.val := by decide +kernel
private theorem ok21_3 : ∀ y : Fin 36, entry 21 3 y.val = gram 21 3 y.val := by decide +kernel
private theorem ok21_4 : ∀ y : Fin 36, entry 21 4 y.val = gram 21 4 y.val := by decide +kernel
private theorem ok21_5 : ∀ y : Fin 36, entry 21 5 y.val = gram 21 5 y.val := by decide +kernel
private theorem ok21_6 : ∀ y : Fin 36, entry 21 6 y.val = gram 21 6 y.val := by decide +kernel
private theorem ok21_7 : ∀ y : Fin 36, entry 21 7 y.val = gram 21 7 y.val := by decide +kernel
private theorem ok21_8 : ∀ y : Fin 36, entry 21 8 y.val = gram 21 8 y.val := by decide +kernel
private theorem ok21_9 : ∀ y : Fin 36, entry 21 9 y.val = gram 21 9 y.val := by decide +kernel
private theorem ok21_10 : ∀ y : Fin 36, entry 21 10 y.val = gram 21 10 y.val := by decide +kernel
private theorem ok21_11 : ∀ y : Fin 36, entry 21 11 y.val = gram 21 11 y.val := by decide +kernel
private theorem ok21_12 : ∀ y : Fin 36, entry 21 12 y.val = gram 21 12 y.val := by decide +kernel
private theorem ok21_13 : ∀ y : Fin 36, entry 21 13 y.val = gram 21 13 y.val := by decide +kernel
private theorem ok21_14 : ∀ y : Fin 36, entry 21 14 y.val = gram 21 14 y.val := by decide +kernel
private theorem ok21_15 : ∀ y : Fin 36, entry 21 15 y.val = gram 21 15 y.val := by decide +kernel
private theorem ok21_16 : ∀ y : Fin 36, entry 21 16 y.val = gram 21 16 y.val := by decide +kernel
private theorem ok21_17 : ∀ y : Fin 36, entry 21 17 y.val = gram 21 17 y.val := by decide +kernel
private theorem ok21_18 : ∀ y : Fin 36, entry 21 18 y.val = gram 21 18 y.val := by decide +kernel
private theorem ok21_19 : ∀ y : Fin 36, entry 21 19 y.val = gram 21 19 y.val := by decide +kernel
private theorem ok21_20 : ∀ y : Fin 36, entry 21 20 y.val = gram 21 20 y.val := by decide +kernel
private theorem ok21_21 : ∀ y : Fin 36, entry 21 21 y.val = gram 21 21 y.val := by decide +kernel
private theorem ok21_22 : ∀ y : Fin 36, entry 21 22 y.val = gram 21 22 y.val := by decide +kernel
private theorem ok21_23 : ∀ y : Fin 36, entry 21 23 y.val = gram 21 23 y.val := by decide +kernel
private theorem ok21_24 : ∀ y : Fin 36, entry 21 24 y.val = gram 21 24 y.val := by decide +kernel
private theorem ok21_25 : ∀ y : Fin 36, entry 21 25 y.val = gram 21 25 y.val := by decide +kernel
private theorem ok21_26 : ∀ y : Fin 36, entry 21 26 y.val = gram 21 26 y.val := by decide +kernel
private theorem ok21_27 : ∀ y : Fin 36, entry 21 27 y.val = gram 21 27 y.val := by decide +kernel
private theorem ok21_28 : ∀ y : Fin 36, entry 21 28 y.val = gram 21 28 y.val := by decide +kernel
private theorem ok21_29 : ∀ y : Fin 36, entry 21 29 y.val = gram 21 29 y.val := by decide +kernel
private theorem ok21_30 : ∀ y : Fin 36, entry 21 30 y.val = gram 21 30 y.val := by decide +kernel
private theorem ok21_31 : ∀ y : Fin 36, entry 21 31 y.val = gram 21 31 y.val := by decide +kernel
private theorem ok21_32 : ∀ y : Fin 36, entry 21 32 y.val = gram 21 32 y.val := by decide +kernel
private theorem ok21_33 : ∀ y : Fin 36, entry 21 33 y.val = gram 21 33 y.val := by decide +kernel
private theorem ok21_34 : ∀ y : Fin 36, entry 21 34 y.val = gram 21 34 y.val := by decide +kernel
private theorem ok21_35 : ∀ y : Fin 36, entry 21 35 y.val = gram 21 35 y.val := by decide +kernel
private theorem ok21 : ∀ x y : Fin 36, entry 21 x.val y.val = gram 21 x.val y.val
  | ⟨0,_⟩ => ok21_0
  | ⟨1,_⟩ => ok21_1
  | ⟨2,_⟩ => ok21_2
  | ⟨3,_⟩ => ok21_3
  | ⟨4,_⟩ => ok21_4
  | ⟨5,_⟩ => ok21_5
  | ⟨6,_⟩ => ok21_6
  | ⟨7,_⟩ => ok21_7
  | ⟨8,_⟩ => ok21_8
  | ⟨9,_⟩ => ok21_9
  | ⟨10,_⟩ => ok21_10
  | ⟨11,_⟩ => ok21_11
  | ⟨12,_⟩ => ok21_12
  | ⟨13,_⟩ => ok21_13
  | ⟨14,_⟩ => ok21_14
  | ⟨15,_⟩ => ok21_15
  | ⟨16,_⟩ => ok21_16
  | ⟨17,_⟩ => ok21_17
  | ⟨18,_⟩ => ok21_18
  | ⟨19,_⟩ => ok21_19
  | ⟨20,_⟩ => ok21_20
  | ⟨21,_⟩ => ok21_21
  | ⟨22,_⟩ => ok21_22
  | ⟨23,_⟩ => ok21_23
  | ⟨24,_⟩ => ok21_24
  | ⟨25,_⟩ => ok21_25
  | ⟨26,_⟩ => ok21_26
  | ⟨27,_⟩ => ok21_27
  | ⟨28,_⟩ => ok21_28
  | ⟨29,_⟩ => ok21_29
  | ⟨30,_⟩ => ok21_30
  | ⟨31,_⟩ => ok21_31
  | ⟨32,_⟩ => ok21_32
  | ⟨33,_⟩ => ok21_33
  | ⟨34,_⟩ => ok21_34
  | ⟨35,_⟩ => ok21_35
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
private theorem ok5 (x y : Fin 36) : entry 5 x.val y.val = gram 5 x.val y.val := rfl
private theorem ok6 (x y : Fin 36) : entry 6 x.val y.val = gram 6 x.val y.val := rfl
private theorem ok7 (x y : Fin 36) : entry 7 x.val y.val = gram 7 x.val y.val := rfl
private theorem ok8 (x y : Fin 36) : entry 8 x.val y.val = gram 8 x.val y.val := rfl
private theorem ok10 (x y : Fin 36) : entry 10 x.val y.val = gram 10 x.val y.val := rfl
private theorem ok12 (x y : Fin 36) : entry 12 x.val y.val = gram 12 x.val y.val := rfl
private theorem ok13 (x y : Fin 36) : entry 13 x.val y.val = gram 13 x.val y.val := rfl
private theorem ok14 (x y : Fin 36) : entry 14 x.val y.val = gram 14 x.val y.val := rfl
private theorem ok15 (x y : Fin 36) : entry 15 x.val y.val = gram 15 x.val y.val := rfl
private theorem ok17 (x y : Fin 36) : entry 17 x.val y.val = gram 17 x.val y.val := rfl
private theorem ok18 (x y : Fin 36) : entry 18 x.val y.val = gram 18 x.val y.val := rfl
private theorem ok19 (x y : Fin 36) : entry 19 x.val y.val = gram 19 x.val y.val := rfl
private theorem ok20 (x y : Fin 36) : entry 20 x.val y.val = gram 20 x.val y.val := rfl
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

end CH.CompromiseGeneric.Cases.n47_d16_h17_rpooled
