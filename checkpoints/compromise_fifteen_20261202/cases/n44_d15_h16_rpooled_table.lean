import checkpoints.compromise_generic_20261201.cg_BudgetTable

namespace CH.CompromiseGeneric.Cases.n44_d15_h16_rpooled
open BudgetTable Four

def shape : Shape := ⟨15,16,12,12,false⟩

private def w0 : Row := ⟨850147197,163228817,0,-20179066,0,666085261,0⟩
private def w1 : Row := ⟨0,0,0,-7595976809,0,2335159033,0⟩
private def w2 : Row := ⟨0,0,0,-9119630800,0,1480097577,0⟩
private def w4 : Row := ⟨0,0,0,-3674714594,0,418981974,0⟩
private def w5 : Row := ⟨0,0,0,-10890746903,0,0,0⟩
private def w8 : Row := ⟨0,0,0,-16499522437,10456735810,362174520,0⟩
private def w9 : Row := ⟨0,1878528413,0,0,0,2649749204,0⟩
private def w10 : Row := ⟨0,1322489541,0,-3193269223,0,0,0⟩
private def w12 : Row := ⟨0,2788453977,0,-5941936047,0,2558231467,0⟩
private def w13 : Row := ⟨-7807223778,0,0,0,0,0,0⟩
private def w14 : Row := ⟨0,0,0,0,0,2675591756,0⟩
private def w15 : Row := ⟨0,0,0,-9014822368,0,913023685,0⟩
private def w17 : Row := ⟨0,0,0,-5156813513,0,0,0⟩
private def w27 : Row := ⟨1652138712,3267692009,0,-2950679475,0,671330433,0⟩
private def w28 : Row := ⟨120471779,3918040386,0,0,3006054611,333300681,0⟩
private def w29 : Row := ⟨0,0,0,-7080223966,4512504889,178355133,0⟩
private def w30 : Row := ⟨0,0,0,-1023408592,3761326304,1193286722,0⟩
private def w31 : Row := ⟨-6662373811,0,0,-827046594,6857266822,0,0⟩
private def w32 : Row := ⟨0,0,0,-10503428150,0,2267613563,0⟩
private def w33 : Row := ⟨0,0,0,-7124889930,0,2053665038,0⟩
private def w34 : Row := ⟨1141395181,0,0,-6425307663,8652543997,0,0⟩
private def w35 : Row := ⟨0,0,0,-3720364829,0,2601404914,0⟩
private def w36 : Row := ⟨7424813634,7887545707,0,0,0,525068718,0⟩
private def w37 : Row := ⟨-5409000875,-2383598119,0,-5413899563,4961388852,0,0⟩
private def w38 : Row := ⟨0,0,0,-8842744009,0,0,0⟩
private def w39 : Row := ⟨0,0,0,-1162807998,0,1305558281,0⟩
private def w40 : Row := ⟨0,0,0,-10401859069,0,0,0⟩
private def w41 : Row := ⟨0,0,0,-9079946108,0,1247974236,0⟩
private def w42 : Row := ⟨0,0,0,-5989201730,0,1482003142,0⟩
private def w44 : Row := ⟨0,0,0,-13077571551,1238040762,0,0⟩
private def w45 : Row := ⟨0,0,0,0,0,1784213302,0⟩
private def w46 : Row := ⟨0,0,0,0,0,2720794818,0⟩
private def w47 : Row := ⟨0,0,0,-4280569381,0,0,0⟩
private def w48 : Row := ⟨1984529476,5321863665,0,0,0,274956273,0⟩
private def w49 : Row := ⟨0,776969114,0,-3342988355,0,0,0⟩
private def w51 : Row := ⟨1014952691,0,0,-2139653883,0,135705069,0⟩
private def w53 : Row := ⟨0,0,0,-9185266,0,918309853,0⟩
private def w81 : Row := ⟨0,16620651923,0,-21478463509,0,3443306058,0⟩
private def w82 : Row := ⟨0,16988514353,0,-11885313546,0,0,0⟩
private def w83 : Row := ⟨0,0,0,-15579517240,0,3847780835,0⟩
private def w87 : Row := ⟨0,0,0,-26200476829,0,3807095973,0⟩
private def w88 : Row := ⟨14137909006,-39183103,0,-32435300568,0,0,0⟩
private def w89 : Row := ⟨0,0,0,-18330399251,0,2214118456,0⟩
private def w99 : Row := ⟨0,21682516942,0,-4334166888,0,306816438,0⟩
private def w100 : Row := ⟨0,13543921239,0,-920483576,0,0,0⟩
private def w101 : Row := ⟨0,0,0,0,0,1105709304,0⟩
private def w105 : Row := ⟨443622074,-522928996,0,0,0,0,0⟩
private def w106 : Row := ⟨-3823823490,0,0,-1782037633,327380765,0,0⟩
private def w107 : Row := ⟨0,0,0,-12994347199,0,1376305515,0⟩
private def w135 : Row := ⟨0,0,0,-658600867,9362784514,0,0⟩
private def w136 : Row := ⟨0,4296720524,0,1466591183,6941086705,0,0⟩
private def w137 : Row := ⟨0,168639483,0,-9076713987,3248195154,273615658,0⟩
private def w139 : Row := ⟨0,0,0,841447238,0,3957127055,0⟩
private def w140 : Row := ⟨-3600370703,-7600527136,0,-10131721581,0,890016776,0⟩
private def w143 : Row := ⟨0,0,0,-1008531275,0,598701143,0⟩
private def w145 : Row := ⟨-3687765594,0,0,-2719842644,0,0,0⟩
private def w146 : Row := ⟨0,124822904,0,-2117095000,0,0,0⟩
private def w147 : Row := ⟨0,1715904910,0,-5125843093,3045971192,2602624961,0⟩
private def w148 : Row := ⟨-1806490021,5655690403,0,-6050147415,0,5289534657,0⟩
private def w149 : Row := ⟨5288689610,5804337937,0,-16544981114,5404534895,1148099475,0⟩
private def w150 : Row := ⟨144202793,389204453,0,-9778186870,2958131644,0,0⟩
private def w152 : Row := ⟨0,1979722854,0,0,0,1285903668,0⟩
private def w189 : Row := ⟨1456566831,6781830362,0,-21211329407,1482611639,0,0⟩
private def w190 : Row := ⟨-9176093508,25666201993,0,-26529448828,0,5046025935,0⟩
private def w191 : Row := ⟨0,0,0,-18738675692,0,5932852561,0⟩
private def w195 : Row := ⟨-2053040048,-739912090,0,-11997928101,1003508153,0,0⟩
private def w196 : Row := ⟨-1771526534,1451550009,0,-8347126337,0,1857876172,0⟩
private def w197 : Row := ⟨0,0,0,-21325466315,131619622,0,0⟩
private def w198 : Row := ⟨-9544666424,13675644400,0,-1141035208,14063664902,0,0⟩
private def w199 : Row := ⟨-14353361410,-3604442264,0,-7514847404,0,0,0⟩
private def w200 : Row := ⟨-11116825070,-3930235622,0,-12203383232,4943361850,0,0⟩
private def w204 : Row := ⟨0,0,0,-16636865587,0,0,0⟩
private def w206 : Row := ⟨-4194832265,0,0,-19024461700,1771965103,1945476660,0⟩
private def w207 : Row := ⟨-8899553966,16521069984,0,0,2291649769,2499659716,0⟩
private def w208 : Row := ⟨2103799927,19866526081,0,-3174011656,0,2427517499,0⟩
private def w209 : Row := ⟨0,11712224881,0,-15950954497,9754845805,4412330200,0⟩
private def w214 : Row := ⟨1767924226,7256517517,0,-3794003222,0,0,0⟩
private def w215 : Row := ⟨12390041496,1817490047,0,-21263498844,0,0,0⟩
private def w405 : Row := ⟨0,0,0,-12743690017,0,2067403564,0⟩
private def w407 : Row := ⟨-1606741803,4400195435,0,-14985507272,163690383,1534571280,0⟩
private def w413 : Row := ⟨0,0,0,-25605193238,0,0,0⟩
private def w414 : Row := ⟨-2273277505,6040379765,0,-3222330517,0,0,0⟩
private def w416 : Row := ⟨-1860221687,2979441461,0,-6001973142,0,0,0⟩
private def w420 : Row := ⟨0,2578961066,0,-8510253423,0,109126922,0⟩
private def w422 : Row := ⟨576746201,0,0,-11399022970,0,0,0⟩
private def w432 : Row := ⟨0,0,0,792164642,0,0,0⟩
private def w434 : Row := ⟨0,0,0,-916859970,0,0,0⟩
private def w437 : Row := ⟨0,0,0,-4739529262,0,0,0⟩
private def w440 : Row := ⟨0,0,0,-5452066924,0,0,0⟩
private def w441 : Row := ⟨0,0,0,4653736535,1178594915,0,0⟩
private def w442 : Row := ⟨0,0,0,-2364723393,0,0,0⟩
private def w443 : Row := ⟨0,0,0,-11541149399,0,0,0⟩
private def w446 : Row := ⟨0,0,0,-3562884424,0,0,0⟩
private def w447 : Row := ⟨0,0,0,-1852419487,1634133311,0,0⟩
private def w449 : Row := ⟨0,0,0,-5222510280,0,0,0⟩
private def w459 : Row := ⟨1138315365,3989825151,0,-3670915448,4193871926,0,0⟩
private def w461 : Row := ⟨0,0,0,-6551361421,1535079526,0,0⟩
private def w462 : Row := ⟨0,0,0,820486178,5453143249,0,0⟩
private def w463 : Row := ⟨0,0,0,0,4134047322,0,0⟩
private def w464 : Row := ⟨0,0,0,-11951125803,0,0,0⟩
private def w465 : Row := ⟨0,0,0,-2834274287,4105551255,0,0⟩
private def w466 : Row := ⟨0,0,0,-8810424098,0,0,0⟩
private def w467 : Row := ⟨0,0,0,-15618666593,1619117275,0,0⟩
private def w468 : Row := ⟨0,0,0,-3232130303,0,0,0⟩
private def w469 : Row := ⟨0,0,0,-8677087296,0,0,0⟩
private def w470 : Row := ⟨0,6342376890,0,-11055171990,0,0,0⟩
private def w472 : Row := ⟨0,0,0,-5832579622,0,0,0⟩
private def w473 : Row := ⟨0,0,0,-1628500406,8095968775,0,0⟩
private def w474 : Row := ⟨0,0,0,-1136217820,0,0,0⟩
private def w476 : Row := ⟨0,0,0,-6779082694,1674478933,0,0⟩
private def w478 : Row := ⟨151695761,0,0,66338204,0,0,0⟩
private def w479 : Row := ⟨0,0,0,-1395383238,392260352,0,0⟩
private def w483 : Row := ⟨0,0,0,-3041351599,0,0,0⟩
private def w484 : Row := ⟨0,0,0,-164170965,0,0,0⟩
private def w513 : Row := ⟨0,0,0,-423519543,7757283275,0,0⟩
private def w515 : Row := ⟨0,0,0,-7972672003,13739052877,0,0⟩
private def w516 : Row := ⟨0,0,0,0,4622362475,0,0⟩
private def w518 : Row := ⟨0,0,0,-22086453746,0,0,0⟩
private def w519 : Row := ⟨0,0,0,-8534009086,8281649878,0,0⟩
private def w520 : Row := ⟨0,0,0,-24097254393,0,0,0⟩
private def w521 : Row := ⟨0,0,0,-26007245214,7207028919,0,0⟩
private def w531 : Row := ⟨0,0,0,1219908726,2274127342,0,0⟩
private def w533 : Row := ⟨0,0,0,-7436131304,0,0,0⟩
private def w538 : Row := ⟨0,0,0,-1279863201,0,0,0⟩
private def w539 : Row := ⟨0,0,0,-20001056778,0,0,0⟩
private def w567 : Row := ⟨0,26881720,0,0,0,0,0⟩
private def w569 : Row := ⟨0,0,0,-895206346,0,0,0⟩
private def w571 : Row := ⟨0,0,0,2440904649,0,0,0⟩
private def w572 : Row := ⟨0,0,0,-4702594880,1007241650,0,0⟩
private def w575 : Row := ⟨0,0,0,-10629576412,5013448002,0,0⟩
private def w576 : Row := ⟨0,1743787648,0,-226601043,0,0,0⟩
private def w577 : Row := ⟨-3826204390,-1641572504,0,-2873930492,0,0,0⟩
private def w578 : Row := ⟨-2551921346,0,0,-7174786630,0,0,0⟩
private def w579 : Row := ⟨2177714218,2874954674,0,-1981489108,1372170014,0,0⟩
private def w580 : Row := ⟨1678046163,892387768,0,0,8357128906,0,0⟩
private def w581 : Row := ⟨0,0,0,0,5274678216,0,0⟩
private def w582 : Row := ⟨0,0,0,-3798681947,0,0,0⟩
private def w584 : Row := ⟨0,0,0,-3318690308,448912654,0,0⟩
private def w621 : Row := ⟨-5123157417,1871836363,0,-3688561061,4759549571,0,0⟩
private def w622 : Row := ⟨-7360282822,0,0,1377251623,6757570039,0,0⟩
private def w623 : Row := ⟨0,0,0,5444026359,13279393015,0,0⟩
private def w624 : Row := ⟨0,0,0,-388497505,0,0,0⟩
private def w625 : Row := ⟨-37471528,0,0,3041760287,0,0,0⟩
private def w626 : Row := ⟨0,0,0,-11241502153,0,0,0⟩
private def w628 : Row := ⟨0,4480636601,0,0,7915769339,0,0⟩
private def w629 : Row := ⟨0,0,0,-7711506698,1446590389,0,0⟩
private def w630 : Row := ⟨-2013682154,7451265150,0,-8028249380,0,0,0⟩
private def w631 : Row := ⟨-2128519579,667056099,0,-7223901325,3971960818,0,0⟩
private def w632 : Row := ⟨0,0,0,-19577001861,0,0,0⟩
private def w633 : Row := ⟨-5850226649,5929550701,0,-8928338166,0,0,0⟩
private def w634 : Row := ⟨-6741908328,-3647741184,0,-214244205,12656388566,0,0⟩
private def w635 : Row := ⟨0,0,0,-3691017582,13510067729,0,0⟩
private def w636 : Row := ⟨0,0,0,-5099396478,0,0,0⟩
private def w638 : Row := ⟨0,0,0,-20470262430,0,0,0⟩
private def w639 : Row := ⟨0,119175627,0,0,0,0,0⟩
private def w640 : Row := ⟨0,14556577225,0,0,5053701763,0,0⟩
private def w641 : Row := ⟨0,0,0,-7744763178,4219405230,0,0⟩
private def w642 : Row := ⟨-7499228252,0,0,2142826061,0,0,0⟩
private def w643 : Row := ⟨-3380937423,0,0,0,0,0,0⟩
private def w645 : Row := ⟨0,59587814,0,0,0,0,0⟩
private def w646 : Row := ⟨0,0,0,0,1830647629,0,0⟩
private def w647 : Row := ⟨0,0,0,-1945076986,0,0,0⟩
private def w837 : Row := ⟨0,0,0,-6809607517,15311366471,0,0⟩
private def w838 : Row := ⟨-12729968669,0,0,4591226652,0,0,0⟩
private def w839 : Row := ⟨0,1025419474,0,-4801490031,0,0,0⟩
private def w841 : Row := ⟨0,0,0,19569480279,0,0,0⟩
private def w842 : Row := ⟨0,0,0,-8515372389,0,0,0⟩
private def w845 : Row := ⟨0,0,0,-8880521563,0,0,0⟩
private def w846 : Row := ⟨-10710759005,0,0,4324461603,10337731365,0,0⟩
private def w847 : Row := ⟨-9156936281,-2486867452,0,4370312542,0,0,0⟩
private def w848 : Row := ⟨0,197386111,0,0,0,0,0⟩
private def w849 : Row := ⟨-7078011934,11066727258,0,-6672957132,0,0,0⟩
private def w850 : Row := ⟨0,1124823469,0,-5763084845,0,0,0⟩
private def w851 : Row := ⟨-1297948227,9526036421,0,-1851437124,0,0,0⟩
private def w852 : Row := ⟨0,19005709611,0,-4894130484,5419249424,0,0⟩
private def w854 : Row := ⟨-942408845,0,0,-6243265897,0,0,0⟩
private def w1296 : Row := ⟨0,0,0,-815658322,0,0,0⟩
private def w1297 : Row := ⟨0,0,0,1028092383,0,0,0⟩
private def w1306 : Row := ⟨0,0,0,-5002557112,0,0,0⟩
private def w1308 : Row := ⟨0,0,0,-2057769143,0,0,0⟩
private def w1309 : Row := ⟨0,0,0,-1146987350,0,0,0⟩
private def w1323 : Row := ⟨0,0,0,0,3042014547,0,0⟩
private def w1326 : Row := ⟨0,0,0,7498552324,0,0,0⟩
private def w1327 : Row := ⟨0,0,0,2356968955,0,0,0⟩
private def w1329 : Row := ⟨0,0,0,-932455618,0,0,0⟩
private def w1330 : Row := ⟨0,0,0,-7385227626,0,0,0⟩
private def w1332 : Row := ⟨0,0,0,-969169148,0,0,0⟩
private def w1333 : Row := ⟨0,0,0,-3589104106,0,0,0⟩
private def w1336 : Row := ⟨0,0,0,-5135025522,0,0,0⟩
private def w1338 : Row := ⟨0,0,0,-13844944624,0,0,0⟩
private def w1341 : Row := ⟨0,0,0,4455482125,0,0,0⟩
private def w1344 : Row := ⟨0,0,0,10213409473,0,0,0⟩
private def w1345 : Row := ⟨0,0,0,581083332,0,0,0⟩
private def w1348 : Row := ⟨0,0,0,-3200103502,0,0,0⟩
private def w1377 : Row := ⟨-2818786166,4505880056,0,-3507631353,0,0,0⟩
private def w1378 : Row := ⟨0,0,0,-4418367356,0,0,0⟩
private def w1381 : Row := ⟨0,0,0,-2268908600,327380765,0,0⟩
private def w1383 : Row := ⟨0,0,0,-4861578080,0,0,0⟩
private def w1384 : Row := ⟨0,0,0,-4010126845,0,0,0⟩
private def w1395 : Row := ⟨0,0,0,-1909134499,0,0,0⟩
private def w1396 : Row := ⟨3096038388,4300944884,0,-2819870501,762771065,0,0⟩
private def w1398 : Row := ⟨0,0,0,-1354721481,0,0,0⟩
private def w1399 : Row := ⟨0,0,0,-3623630081,0,0,0⟩
private def w1401 : Row := ⟨0,0,0,-3506856599,0,0,0⟩
private def w1402 : Row := ⟨0,0,0,-2982786129,0,0,0⟩
private def w1433 : Row := ⟨0,0,0,-2233359709,0,0,0⟩
private def w1439 : Row := ⟨0,0,0,-12867024102,0,0,0⟩
private def w1440 : Row := ⟨0,0,0,13202512178,0,0,0⟩
private def w1442 : Row := ⟨0,0,0,-17878709372,0,0,0⟩
private def w1445 : Row := ⟨0,0,0,220914110,0,0,0⟩
private def w1446 : Row := ⟨0,0,0,-6835439698,0,0,0⟩
private def w1485 : Row := ⟨-7673549662,3965482122,0,-10106461,0,0,0⟩
private def w1487 : Row := ⟨0,0,0,-6111657755,3970985184,0,0⟩
private def w1489 : Row := ⟨0,0,0,1381634465,0,0,0⟩
private def w1490 : Row := ⟨0,0,0,-9615691981,0,0,0⟩
private def w1492 : Row := ⟨0,0,0,-2046707989,0,0,0⟩
private def w1493 : Row := ⟨0,0,0,-12000955879,4294480079,0,0⟩
private def w1494 : Row := ⟨0,0,0,-4717730773,0,0,0⟩
private def w1495 : Row := ⟨0,0,0,-6628196414,0,0,0⟩
private def w1496 : Row := ⟨-4787424575,-2316053297,0,-17047537835,0,0,0⟩
private def w1497 : Row := ⟨0,0,0,-3385103802,0,0,0⟩
private def w1498 : Row := ⟨0,0,0,-4231093269,0,0,0⟩
private def w1499 : Row := ⟨0,0,0,5612297704,0,0,0⟩
private def w1502 : Row := ⟨0,0,0,-32498559311,0,0,0⟩
private def w1503 : Row := ⟨0,0,0,0,664469401,0,0⟩
private def w1504 : Row := ⟨-1426526997,9947293815,0,3874954100,0,0,0⟩
private def w1505 : Row := ⟨0,0,0,-5976373608,0,0,0⟩
private def w1506 : Row := ⟨0,0,0,165727098,0,0,0⟩
private def w1511 : Row := ⟨0,0,0,-10461382721,0,0,0⟩
private def w1701 : Row := ⟨-4506064747,2833142833,0,0,0,0,0⟩
private def w1705 : Row := ⟨0,0,0,427145045,4594665646,0,0⟩
private def w1706 : Row := ⟨0,0,0,-5250949108,0,0,0⟩
private def w1709 : Row := ⟨0,0,0,-4688323592,1051207531,0,0⟩
private def w1710 : Row := ⟨-5279418176,0,0,0,0,0,0⟩
private def w1711 : Row := ⟨-4690261808,2930669955,0,-3166790074,0,0,0⟩
private def w1712 : Row := ⟨-3056524550,5721615412,0,-2747060664,0,0,0⟩
private def w1713 : Row := ⟨-4713194377,-2320895512,0,-3356560680,0,0,0⟩
private def w1714 : Row := ⟨-3699271039,2340222349,0,-600195670,0,0,0⟩
private def w1715 : Row := ⟨0,0,0,-3732537245,0,0,0⟩
private def w1716 : Row := ⟨0,0,0,-4610127169,1483546043,0,0⟩
private def w1718 : Row := ⟨0,0,0,-3006221346,0,0,0⟩

private def part0 (code : Nat) : Row :=
  if code < 17 then (if code < 9 then (if code < 4 then (if code < 1 then (if code == 0 then w0 else default) else (if code < 2 then (if code == 1 then w1 else default) else (if code == 2 then w2 else default))) else (if code < 5 then (if code == 4 then w4 else default) else (if code < 8 then (if code == 5 then w5 else default) else (if code == 8 then w8 else default)))) else (if code < 13 then (if code < 10 then (if code == 9 then w9 else default) else (if code < 12 then (if code == 10 then w10 else default) else (if code == 12 then w12 else default))) else (if code < 14 then (if code == 13 then w13 else default) else (if code < 15 then (if code == 14 then w14 else default) else (if code == 15 then w15 else default))))) else (if code < 32 then (if code < 29 then (if code < 27 then (if code == 17 then w17 else default) else (if code < 28 then (if code == 27 then w27 else default) else (if code == 28 then w28 else default))) else (if code < 30 then (if code == 29 then w29 else default) else (if code < 31 then (if code == 30 then w30 else default) else (if code == 31 then w31 else default)))) else (if code < 35 then (if code < 33 then (if code == 32 then w32 else default) else (if code < 34 then (if code == 33 then w33 else default) else (if code == 34 then w34 else default))) else (if code < 36 then (if code == 35 then w35 else default) else (if code < 37 then (if code == 36 then w36 else default) else (if code == 37 then w37 else default)))))

private def part38 (code : Nat) : Row :=
  if code < 53 then (if code < 45 then (if code < 41 then (if code < 39 then (if code == 38 then w38 else default) else (if code < 40 then (if code == 39 then w39 else default) else (if code == 40 then w40 else default))) else (if code < 42 then (if code == 41 then w41 else default) else (if code < 44 then (if code == 42 then w42 else default) else (if code == 44 then w44 else default)))) else (if code < 48 then (if code < 46 then (if code == 45 then w45 else default) else (if code < 47 then (if code == 46 then w46 else default) else (if code == 47 then w47 else default))) else (if code < 49 then (if code == 48 then w48 else default) else (if code < 51 then (if code == 49 then w49 else default) else (if code == 51 then w51 else default))))) else (if code < 89 then (if code < 83 then (if code < 81 then (if code == 53 then w53 else default) else (if code < 82 then (if code == 81 then w81 else default) else (if code == 82 then w82 else default))) else (if code < 87 then (if code == 83 then w83 else default) else (if code < 88 then (if code == 87 then w87 else default) else (if code == 88 then w88 else default)))) else (if code < 101 then (if code < 99 then (if code == 89 then w89 else default) else (if code < 100 then (if code == 99 then w99 else default) else (if code == 100 then w100 else default))) else (if code < 105 then (if code == 101 then w101 else default) else (if code < 106 then (if code == 105 then w105 else default) else (if code == 106 then w106 else default)))))

private def part107 (code : Nat) : Row :=
  if code < 150 then (if code < 143 then (if code < 137 then (if code < 135 then (if code == 107 then w107 else default) else (if code < 136 then (if code == 135 then w135 else default) else (if code == 136 then w136 else default))) else (if code < 139 then (if code == 137 then w137 else default) else (if code < 140 then (if code == 139 then w139 else default) else (if code == 140 then w140 else default)))) else (if code < 147 then (if code < 145 then (if code == 143 then w143 else default) else (if code < 146 then (if code == 145 then w145 else default) else (if code == 146 then w146 else default))) else (if code < 148 then (if code == 147 then w147 else default) else (if code < 149 then (if code == 148 then w148 else default) else (if code == 149 then w149 else default))))) else (if code < 196 then (if code < 190 then (if code < 152 then (if code == 150 then w150 else default) else (if code < 189 then (if code == 152 then w152 else default) else (if code == 189 then w189 else default))) else (if code < 191 then (if code == 190 then w190 else default) else (if code < 195 then (if code == 191 then w191 else default) else (if code == 195 then w195 else default)))) else (if code < 199 then (if code < 197 then (if code == 196 then w196 else default) else (if code < 198 then (if code == 197 then w197 else default) else (if code == 198 then w198 else default))) else (if code < 200 then (if code == 199 then w199 else default) else (if code < 204 then (if code == 200 then w200 else default) else (if code == 204 then w204 else default)))))

private def part206 (code : Nat) : Row :=
  if code < 422 then (if code < 405 then (if code < 209 then (if code < 207 then (if code == 206 then w206 else default) else (if code < 208 then (if code == 207 then w207 else default) else (if code == 208 then w208 else default))) else (if code < 214 then (if code == 209 then w209 else default) else (if code < 215 then (if code == 214 then w214 else default) else (if code == 215 then w215 else default)))) else (if code < 414 then (if code < 407 then (if code == 405 then w405 else default) else (if code < 413 then (if code == 407 then w407 else default) else (if code == 413 then w413 else default))) else (if code < 416 then (if code == 414 then w414 else default) else (if code < 420 then (if code == 416 then w416 else default) else (if code == 420 then w420 else default))))) else (if code < 442 then (if code < 437 then (if code < 432 then (if code == 422 then w422 else default) else (if code < 434 then (if code == 432 then w432 else default) else (if code == 434 then w434 else default))) else (if code < 440 then (if code == 437 then w437 else default) else (if code < 441 then (if code == 440 then w440 else default) else (if code == 441 then w441 else default)))) else (if code < 447 then (if code < 443 then (if code == 442 then w442 else default) else (if code < 446 then (if code == 443 then w443 else default) else (if code == 446 then w446 else default))) else (if code < 449 then (if code == 447 then w447 else default) else (if code < 459 then (if code == 449 then w449 else default) else (if code == 459 then w459 else default)))))

private def part461 (code : Nat) : Row :=
  if code < 474 then (if code < 467 then (if code < 464 then (if code < 462 then (if code == 461 then w461 else default) else (if code < 463 then (if code == 462 then w462 else default) else (if code == 463 then w463 else default))) else (if code < 465 then (if code == 464 then w464 else default) else (if code < 466 then (if code == 465 then w465 else default) else (if code == 466 then w466 else default)))) else (if code < 470 then (if code < 468 then (if code == 467 then w467 else default) else (if code < 469 then (if code == 468 then w468 else default) else (if code == 469 then w469 else default))) else (if code < 472 then (if code == 470 then w470 else default) else (if code < 473 then (if code == 472 then w472 else default) else (if code == 473 then w473 else default))))) else (if code < 513 then (if code < 479 then (if code < 476 then (if code == 474 then w474 else default) else (if code < 478 then (if code == 476 then w476 else default) else (if code == 478 then w478 else default))) else (if code < 483 then (if code == 479 then w479 else default) else (if code < 484 then (if code == 483 then w483 else default) else (if code == 484 then w484 else default)))) else (if code < 518 then (if code < 515 then (if code == 513 then w513 else default) else (if code < 516 then (if code == 515 then w515 else default) else (if code == 516 then w516 else default))) else (if code < 519 then (if code == 518 then w518 else default) else (if code < 520 then (if code == 519 then w519 else default) else (if code == 520 then w520 else default)))))

private def part521 (code : Nat) : Row :=
  if code < 578 then (if code < 569 then (if code < 538 then (if code < 531 then (if code == 521 then w521 else default) else (if code < 533 then (if code == 531 then w531 else default) else (if code == 533 then w533 else default))) else (if code < 539 then (if code == 538 then w538 else default) else (if code < 567 then (if code == 539 then w539 else default) else (if code == 567 then w567 else default)))) else (if code < 575 then (if code < 571 then (if code == 569 then w569 else default) else (if code < 572 then (if code == 571 then w571 else default) else (if code == 572 then w572 else default))) else (if code < 576 then (if code == 575 then w575 else default) else (if code < 577 then (if code == 576 then w576 else default) else (if code == 577 then w577 else default))))) else (if code < 621 then (if code < 581 then (if code < 579 then (if code == 578 then w578 else default) else (if code < 580 then (if code == 579 then w579 else default) else (if code == 580 then w580 else default))) else (if code < 582 then (if code == 581 then w581 else default) else (if code < 584 then (if code == 582 then w582 else default) else (if code == 584 then w584 else default)))) else (if code < 624 then (if code < 622 then (if code == 621 then w621 else default) else (if code < 623 then (if code == 622 then w622 else default) else (if code == 623 then w623 else default))) else (if code < 625 then (if code == 624 then w624 else default) else (if code < 626 then (if code == 625 then w625 else default) else (if code == 626 then w626 else default)))))

private def part628 (code : Nat) : Row :=
  if code < 641 then (if code < 634 then (if code < 631 then (if code < 629 then (if code == 628 then w628 else default) else (if code < 630 then (if code == 629 then w629 else default) else (if code == 630 then w630 else default))) else (if code < 632 then (if code == 631 then w631 else default) else (if code < 633 then (if code == 632 then w632 else default) else (if code == 633 then w633 else default)))) else (if code < 638 then (if code < 635 then (if code == 634 then w634 else default) else (if code < 636 then (if code == 635 then w635 else default) else (if code == 636 then w636 else default))) else (if code < 639 then (if code == 638 then w638 else default) else (if code < 640 then (if code == 639 then w639 else default) else (if code == 640 then w640 else default))))) else (if code < 837 then (if code < 645 then (if code < 642 then (if code == 641 then w641 else default) else (if code < 643 then (if code == 642 then w642 else default) else (if code == 643 then w643 else default))) else (if code < 646 then (if code == 645 then w645 else default) else (if code < 647 then (if code == 646 then w646 else default) else (if code == 647 then w647 else default)))) else (if code < 841 then (if code < 838 then (if code == 837 then w837 else default) else (if code < 839 then (if code == 838 then w838 else default) else (if code == 839 then w839 else default))) else (if code < 842 then (if code == 841 then w841 else default) else (if code < 845 then (if code == 842 then w842 else default) else (if code == 845 then w845 else default)))))

private def part846 (code : Nat) : Row :=
  if code < 1309 then (if code < 852 then (if code < 849 then (if code < 847 then (if code == 846 then w846 else default) else (if code < 848 then (if code == 847 then w847 else default) else (if code == 848 then w848 else default))) else (if code < 850 then (if code == 849 then w849 else default) else (if code < 851 then (if code == 850 then w850 else default) else (if code == 851 then w851 else default)))) else (if code < 1297 then (if code < 854 then (if code == 852 then w852 else default) else (if code < 1296 then (if code == 854 then w854 else default) else (if code == 1296 then w1296 else default))) else (if code < 1306 then (if code == 1297 then w1297 else default) else (if code < 1308 then (if code == 1306 then w1306 else default) else (if code == 1308 then w1308 else default))))) else (if code < 1332 then (if code < 1327 then (if code < 1323 then (if code == 1309 then w1309 else default) else (if code < 1326 then (if code == 1323 then w1323 else default) else (if code == 1326 then w1326 else default))) else (if code < 1329 then (if code == 1327 then w1327 else default) else (if code < 1330 then (if code == 1329 then w1329 else default) else (if code == 1330 then w1330 else default)))) else (if code < 1338 then (if code < 1333 then (if code == 1332 then w1332 else default) else (if code < 1336 then (if code == 1333 then w1333 else default) else (if code == 1336 then w1336 else default))) else (if code < 1341 then (if code == 1338 then w1338 else default) else (if code < 1344 then (if code == 1341 then w1341 else default) else (if code == 1344 then w1344 else default)))))

private def part1345 (code : Nat) : Row :=
  if code < 1402 then (if code < 1384 then (if code < 1378 then (if code < 1348 then (if code == 1345 then w1345 else default) else (if code < 1377 then (if code == 1348 then w1348 else default) else (if code == 1377 then w1377 else default))) else (if code < 1381 then (if code == 1378 then w1378 else default) else (if code < 1383 then (if code == 1381 then w1381 else default) else (if code == 1383 then w1383 else default)))) else (if code < 1398 then (if code < 1395 then (if code == 1384 then w1384 else default) else (if code < 1396 then (if code == 1395 then w1395 else default) else (if code == 1396 then w1396 else default))) else (if code < 1399 then (if code == 1398 then w1398 else default) else (if code < 1401 then (if code == 1399 then w1399 else default) else (if code == 1401 then w1401 else default))))) else (if code < 1446 then (if code < 1440 then (if code < 1433 then (if code == 1402 then w1402 else default) else (if code < 1439 then (if code == 1433 then w1433 else default) else (if code == 1439 then w1439 else default))) else (if code < 1442 then (if code == 1440 then w1440 else default) else (if code < 1445 then (if code == 1442 then w1442 else default) else (if code == 1445 then w1445 else default)))) else (if code < 1489 then (if code < 1485 then (if code == 1446 then w1446 else default) else (if code < 1487 then (if code == 1485 then w1485 else default) else (if code == 1487 then w1487 else default))) else (if code < 1490 then (if code == 1489 then w1489 else default) else (if code < 1492 then (if code == 1490 then w1490 else default) else (if code == 1492 then w1492 else default)))))

private def part1493 (code : Nat) : Row :=
  if code < 1511 then (if code < 1499 then (if code < 1496 then (if code < 1494 then (if code == 1493 then w1493 else default) else (if code < 1495 then (if code == 1494 then w1494 else default) else (if code == 1495 then w1495 else default))) else (if code < 1497 then (if code == 1496 then w1496 else default) else (if code < 1498 then (if code == 1497 then w1497 else default) else (if code == 1498 then w1498 else default)))) else (if code < 1504 then (if code < 1502 then (if code == 1499 then w1499 else default) else (if code < 1503 then (if code == 1502 then w1502 else default) else (if code == 1503 then w1503 else default))) else (if code < 1505 then (if code == 1504 then w1504 else default) else (if code < 1506 then (if code == 1505 then w1505 else default) else (if code == 1506 then w1506 else default))))) else (if code < 1711 then (if code < 1706 then (if code < 1701 then (if code == 1511 then w1511 else default) else (if code < 1705 then (if code == 1701 then w1701 else default) else (if code == 1705 then w1705 else default))) else (if code < 1709 then (if code == 1706 then w1706 else default) else (if code < 1710 then (if code == 1709 then w1709 else default) else (if code == 1710 then w1710 else default)))) else (if code < 1714 then (if code < 1712 then (if code == 1711 then w1711 else default) else (if code < 1713 then (if code == 1712 then w1712 else default) else (if code == 1713 then w1713 else default))) else (if code < 1715 then (if code == 1714 then w1714 else default) else (if code < 1716 then (if code == 1715 then w1715 else default) else (if code == 1716 then w1716 else default)))))

private def part1718 (code : Nat) : Row :=
  if code == 1718 then w1718 else default

def weights (code : Nat) : Row :=
  if code < 521 then (if code < 107 then (if code < 38 then (part0 code) else (part38 code)) else (if code < 206 then (part107 code) else (if code < 461 then (part206 code) else (part461 code)))) else (if code < 1345 then (if code < 628 then (part521 code) else (if code < 846 then (part628 code) else (part846 code))) else (if code < 1493 then (part1345 code) else (if code < 1718 then (part1493 code) else (part1718 code))))

end CH.CompromiseGeneric.Cases.n44_d15_h16_rpooled
