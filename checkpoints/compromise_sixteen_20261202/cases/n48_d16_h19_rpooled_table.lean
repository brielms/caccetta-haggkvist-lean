import checkpoints.compromise_generic_20261201.cg_MomentScore

namespace CH.CompromiseGeneric.Cases.n48_d16_h19_rpooled
open BudgetTable Four

def shape : Shape := ⟨16,19,12,12,false⟩

private def w0 : Row := ⟨11562436400,53159493488,0,-45674079991,0,3088045833,0⟩
private def w1 : Row := ⟨0,0,0,-7555354793,0,2671877927,0⟩
private def w2 : Row := ⟨0,0,0,-3953078668,0,12983971847,0⟩
private def w4 : Row := ⟨0,0,0,-23821794018,0,0,0⟩
private def w5 : Row := ⟨0,0,0,-10119982641,0,0,0⟩
private def w8 : Row := ⟨0,0,0,-13645489559,161852170,17472424560,0⟩
private def w9 : Row := ⟨0,-515967641,0,0,0,3543850373,0⟩
private def w10 : Row := ⟨0,1630299782,0,0,0,0,0⟩
private def w11 : Row := ⟨9643981965,0,0,10218951919,0,5397323039,0⟩
private def w12 : Row := ⟨7815666947,17829489043,0,-26368842344,0,0,0⟩
private def w13 : Row := ⟨-56536903101,-8388704509,0,5912537745,0,0,0⟩
private def w14 : Row := ⟨0,0,0,0,0,8474727778,0⟩
private def w15 : Row := ⟨0,0,0,-18407841358,0,6537007048,0⟩
private def w17 : Row := ⟨0,0,0,0,0,8828830730,0⟩
private def w27 : Row := ⟨13307372523,29638180380,0,-21850776325,0,0,0⟩
private def w28 : Row := ⟨-1181590142,0,0,539140695,0,2958584114,0⟩
private def w29 : Row := ⟨0,0,0,0,0,899137955,0⟩
private def w30 : Row := ⟨0,0,0,-3259974291,0,2715724522,0⟩
private def w31 : Row := ⟨2806125142,3683331021,0,0,0,705537855,0⟩
private def w32 : Row := ⟨0,0,0,-1591266065,0,1480299307,0⟩
private def w33 : Row := ⟨0,0,0,0,0,5888646129,0⟩
private def w34 : Row := ⟨-4168476408,0,0,-3560624947,2202810457,0,0⟩
private def w35 : Row := ⟨0,0,0,0,0,1210113426,0⟩
private def w36 : Row := ⟨9674523762,15705946127,0,-4169209880,0,2459911681,0⟩
private def w37 : Row := ⟨0,-9267866868,0,-9947137701,0,0,0⟩
private def w38 : Row := ⟨0,0,0,-3669029679,0,0,0⟩
private def w39 : Row := ⟨0,-158929138,0,3489738188,0,2144483098,0⟩
private def w40 : Row := ⟨-5658688793,1646911922,0,-8572312234,0,0,0⟩
private def w41 : Row := ⟨0,0,0,-11678035140,0,1255847762,0⟩
private def w42 : Row := ⟨0,0,0,-11067775219,0,4132914786,0⟩
private def w44 : Row := ⟨0,0,0,-21771001745,0,0,0⟩
private def w45 : Row := ⟨0,0,0,0,0,6293575499,0⟩
private def w46 : Row := ⟨0,283594689,0,0,0,0,0⟩
private def w47 : Row := ⟨0,0,0,-8761442248,0,0,0⟩
private def w48 : Row := ⟨0,6169463404,0,-6487898765,0,4681167791,0⟩
private def w49 : Row := ⟨0,25882777696,0,-8340609027,0,0,0⟩
private def w51 : Row := ⟨0,0,0,0,0,4812220082,0⟩
private def w52 : Row := ⟨-24555210918,0,0,0,0,0,0⟩
private def w53 : Row := ⟨0,0,0,-2625210252,0,0,0⟩
private def w81 : Row := ⟨2380789078,3305654603,0,-5034535450,0,988498968,0⟩
private def w82 : Row := ⟨0,10222651243,0,-90601598,0,0,0⟩
private def w83 : Row := ⟨0,0,0,-12580072748,0,142157653,0⟩
private def w87 : Row := ⟨0,0,0,-9633621827,0,881427032,0⟩
private def w88 : Row := ⟨0,1426418567,0,-5049749237,0,51495914,0⟩
private def w89 : Row := ⟨0,0,0,-17432605317,0,0,0⟩
private def w99 : Row := ⟨3505138337,9165468358,0,-4832408229,0,976166828,0⟩
private def w100 : Row := ⟨-906166030,13145034060,0,0,0,0,0⟩
private def w101 : Row := ⟨0,0,0,-12524654494,0,117232258,0⟩
private def w105 : Row := ⟨1554985958,4318173466,0,-6692442981,0,912458195,0⟩
private def w106 : Row := ⟨0,1096553004,0,-2068664353,0,0,0⟩
private def w107 : Row := ⟨0,0,0,-14865798623,0,73228657,0⟩
private def w135 : Row := ⟨0,0,0,-15728098822,0,6018047843,0⟩
private def w136 : Row := ⟨0,2145494476,0,-5969302781,2322407505,3715021524,0⟩
private def w137 : Row := ⟨0,11708639379,0,-13142933424,0,3523594919,0⟩
private def w139 : Row := ⟨0,0,0,0,0,7597554079,0⟩
private def w140 : Row := ⟨-2191552107,8158448952,0,-30513113669,0,0,0⟩
private def w143 : Row := ⟨0,0,0,0,0,6714835073,0⟩
private def w144 : Row := ⟨0,0,0,2275383521,0,0,0⟩
private def w145 : Row := ⟨4893582255,13563778513,0,-1428816119,0,0,0⟩
private def w146 : Row := ⟨0,0,0,-2128618022,0,0,0⟩
private def w147 : Row := ⟨0,10289501276,0,0,16992470092,888356330,0⟩
private def w148 : Row := ⟨0,0,0,-820920008,0,2255589763,0⟩
private def w149 : Row := ⟨0,5896178290,0,-6319722743,0,3666889232,0⟩
private def w150 : Row := ⟨8340903572,2311918880,0,-14154520548,0,732773962,0⟩
private def w152 : Row := ⟨-1169808721,4597044556,0,0,114982395,0,0⟩
private def w189 : Row := ⟨171148418,1461047950,0,-7205447087,9477369,0,0⟩
private def w190 : Row := ⟨0,22254132071,0,-21595240530,0,0,0⟩
private def w191 : Row := ⟨-4274083571,0,0,-12106956496,0,977631338,0⟩
private def w195 : Row := ⟨1323620240,-117618799,0,0,0,0,0⟩
private def w196 : Row := ⟨1493528027,8869717393,0,-13229412117,0,0,0⟩
private def w197 : Row := ⟨0,17366901138,0,-21160067008,0,0,0⟩
private def w198 : Row := ⟨-3111196144,2790864137,0,-8377272512,927821571,0,0⟩
private def w199 : Row := ⟨-4005389964,0,0,-10880742125,0,2052111,0⟩
private def w200 : Row := ⟨-4158225564,0,0,-22367738906,23794574,0,0⟩
private def w204 : Row := ⟨-477249135,-1858393365,0,-23184623295,0,1007365750,0⟩
private def w206 : Row := ⟨0,0,0,-29961678638,0,0,0⟩
private def w207 : Row := ⟨-847523708,16346601043,0,-5286981467,0,0,0⟩
private def w208 : Row := ⟨203372711,24073831365,0,-13518645312,0,0,0⟩
private def w209 : Row := ⟨2070209556,10642576593,0,-15999911462,44857887,0,0⟩
private def w213 : Row := ⟨0,1176575846,0,0,0,876808016,0⟩
private def w214 : Row := ⟨0,11607730624,0,-10532516259,0,576797160,0⟩
private def w215 : Row := ⟨0,0,0,-19676911335,0,5743433330,0⟩
private def w405 : Row := ⟨0,0,0,-5899509280,0,0,0⟩
private def w407 : Row := ⟨0,8561853012,0,-9349353028,26219812,0,0⟩
private def w413 : Row := ⟨0,0,0,-12958884989,0,15727718,0⟩
private def w414 : Row := ⟨-1961436996,3789316946,0,-5357143015,0,0,0⟩
private def w416 : Row := ⟨-1077126456,5751714911,0,-6585527717,0,0,0⟩
private def w420 : Row := ⟨-249944967,5004945058,0,-9072021812,0,0,0⟩
private def w422 : Row := ⟨494301978,6917997072,0,-10131385880,0,17914626,0⟩
private def w432 : Row := ⟨0,0,0,-552547080,0,0,0⟩
private def w433 : Row := ⟨0,0,0,0,2089495823,0,0⟩
private def w434 : Row := ⟨0,0,0,-6989992416,0,0,0⟩
private def w437 : Row := ⟨0,0,0,-2911372895,0,0,0⟩
private def w440 : Row := ⟨0,0,0,-13396626410,0,0,0⟩
private def w441 : Row := ⟨0,0,0,11297697505,0,0,0⟩
private def w443 : Row := ⟨0,0,0,-14871827051,0,0,0⟩
private def w446 : Row := ⟨0,0,0,-6554093305,1317751753,0,0⟩
private def w447 : Row := ⟨0,0,0,4816219285,0,0,0⟩
private def w449 : Row := ⟨0,0,0,-14374270787,0,0,0⟩
private def w459 : Row := ⟨0,4939808540,0,-6107236136,0,0,0⟩
private def w460 : Row := ⟨0,0,0,-3783039985,0,0,0⟩
private def w461 : Row := ⟨0,0,0,-9477335050,0,0,0⟩
private def w462 : Row := ⟨0,0,0,11060751525,0,0,0⟩
private def w464 : Row := ⟨0,0,0,-17198207341,0,0,0⟩
private def w465 : Row := ⟨0,0,0,-20386664320,0,0,0⟩
private def w466 : Row := ⟨0,0,0,-5523489279,0,0,0⟩
private def w467 : Row := ⟨0,0,0,-22655183094,0,0,0⟩
private def w469 : Row := ⟨0,0,0,-4889030972,0,0,0⟩
private def w470 : Row := ⟨-2714948626,112588864,0,-312021190,0,0,0⟩
private def w472 : Row := ⟨0,0,0,-8436077118,0,0,0⟩
private def w473 : Row := ⟨0,0,0,-226141230,0,0,0⟩
private def w476 : Row := ⟨0,0,0,-23152985354,0,0,0⟩
private def w478 : Row := ⟨0,577561979,0,3730429104,0,0,0⟩
private def w480 : Row := ⟨0,0,0,167152208,0,0,0⟩
private def w485 : Row := ⟨0,0,0,-12618640466,0,0,0⟩
private def w513 : Row := ⟨0,0,0,3032195735,0,0,0⟩
private def w514 : Row := ⟨0,0,0,0,3621246608,0,0⟩
private def w515 : Row := ⟨0,0,0,-6383149481,0,0,0⟩
private def w516 : Row := ⟨0,0,0,3218914206,0,0,0⟩
private def w517 : Row := ⟨0,0,0,2756804205,0,0,0⟩
private def w518 : Row := ⟨0,0,0,-16620717645,0,0,0⟩
private def w519 : Row := ⟨0,0,0,-9894090122,0,0,0⟩
private def w520 : Row := ⟨0,0,0,-10537034582,0,0,0⟩
private def w521 : Row := ⟨0,0,0,-14935842235,0,0,0⟩
private def w531 : Row := ⟨0,0,0,6329122884,479001002,0,0⟩
private def w532 : Row := ⟨0,0,0,0,3224776507,0,0⟩
private def w533 : Row := ⟨0,0,0,-3292722911,0,0,0⟩
private def w534 : Row := ⟨0,0,0,8283692066,0,0,0⟩
private def w535 : Row := ⟨0,0,0,4956917102,0,0,0⟩
private def w538 : Row := ⟨0,0,0,-2451892762,0,0,0⟩
private def w539 : Row := ⟨0,0,0,-11141821970,0,0,0⟩
private def w567 : Row := ⟨0,1179570120,0,-4579386044,5427434411,0,0⟩
private def w568 : Row := ⟨0,0,0,-11395411788,3616959976,0,0⟩
private def w569 : Row := ⟨0,0,0,-14555540982,15073735603,0,0⟩
private def w571 : Row := ⟨0,0,0,-13708583070,0,0,0⟩
private def w572 : Row := ⟨0,0,0,-21028711507,0,0,0⟩
private def w575 : Row := ⟨0,0,0,-27150104214,0,0,0⟩
private def w576 : Row := ⟨-13711309367,17269796365,0,288035273,0,0,0⟩
private def w577 : Row := ⟨0,649784481,0,-972362340,0,0,0⟩
private def w578 : Row := ⟨0,5201169408,0,0,0,0,0⟩
private def w579 : Row := ⟨-5783507756,12630092667,0,0,0,0,0⟩
private def w580 : Row := ⟨6363710308,0,0,0,0,0,0⟩
private def w581 : Row := ⟨0,0,0,7666812564,13124351093,0,0⟩
private def w582 : Row := ⟨0,0,0,-11885025355,0,0,0⟩
private def w621 : Row := ⟨-1051956301,3711443622,0,972088460,0,0,0⟩
private def w622 : Row := ⟨-4606721978,83586112,0,15645522527,0,0,0⟩
private def w625 : Row := ⟨1862063339,-3355994510,0,14184112559,0,0,0⟩
private def w626 : Row := ⟨0,0,0,-12983309802,0,0,0⟩
private def w627 : Row := ⟨0,0,0,-2010330925,0,0,0⟩
private def w628 : Row := ⟨-721842963,29448263894,0,0,0,0,0⟩
private def w629 : Row := ⟨0,0,0,-2313299203,47844859,0,0⟩
private def w630 : Row := ⟨-5187002174,3099356077,0,-10456457641,0,0,0⟩
private def w631 : Row := ⟨7950770715,-2954807007,0,-15979285038,1151610646,0,0⟩
private def w632 : Row := ⟨0,0,0,-25134184959,0,0,0⟩
private def w633 : Row := ⟨-4787340503,-755434987,0,-9682287663,0,0,0⟩
private def w634 : Row := ⟨-2021116969,2884380034,0,-6588899752,0,0,0⟩
private def w635 : Row := ⟨0,0,0,-17652809230,0,0,0⟩
private def w636 : Row := ⟨0,0,0,-10458704641,0,0,0⟩
private def w638 : Row := ⟨0,0,0,-36781516487,0,0,0⟩
private def w639 : Row := ⟨0,21473813189,0,0,0,0,0⟩
private def w640 : Row := ⟨0,32892501713,0,0,0,0,0⟩
private def w641 : Row := ⟨0,0,0,-3535666711,1499594507,0,0⟩
private def w642 : Row := ⟨-4956478553,2882169890,0,6727680725,0,0,0⟩
private def w643 : Row := ⟨0,0,0,-6326705898,0,0,0⟩
private def w646 : Row := ⟨0,19656121205,0,0,0,0,0⟩
private def w647 : Row := ⟨0,0,0,0,1968404416,0,0⟩
private def w837 : Row := ⟨0,0,0,4294680832,0,0,0⟩
private def w838 : Row := ⟨-15502116463,4026246718,0,14376244169,0,0,0⟩
private def w839 : Row := ⟨-4865700554,6653901558,0,0,0,0,0⟩
private def w841 : Row := ⟨0,0,0,22938164990,0,0,0⟩
private def w842 : Row := ⟨-7139675411,2925867026,0,-12237374540,0,0,0⟩
private def w845 : Row := ⟨0,0,0,-6914015332,0,0,0⟩
private def w846 : Row := ⟨-5602813924,3535773620,0,8164530790,0,0,0⟩
private def w847 : Row := ⟨-8998517995,-3059990837,0,12066995194,0,0,0⟩
private def w848 : Row := ⟨-4147722982,6490075621,0,0,0,0,0⟩
private def w849 : Row := ⟨-9866930076,40794995693,0,-4431991984,0,0,0⟩
private def w850 : Row := ⟨0,-3651245763,0,-2017404467,0,0,0⟩
private def w851 : Row := ⟨-8106879030,3231234920,0,-11616519984,0,0,0⟩
private def w852 : Row := ⟨-3223087718,29588481130,0,-11014640020,0,0,0⟩
private def w854 : Row := ⟨0,22526842109,0,-10707866850,0,0,0⟩
private def w1297 : Row := ⟨0,0,0,106486981,0,0,0⟩
private def w1300 : Row := ⟨0,0,0,478306188,0,0,0⟩
private def w1305 : Row := ⟨0,0,0,-110010529,0,0,0⟩
private def w1306 : Row := ⟨0,0,0,-2664465819,0,0,0⟩
private def w1309 : Row := ⟨0,0,0,-2501217054,0,0,0⟩
private def w1324 : Row := ⟨0,0,0,2365657153,0,0,0⟩
private def w1326 : Row := ⟨0,0,0,204257448,0,0,0⟩
private def w1327 : Row := ⟨0,0,0,1562071139,0,0,0⟩
private def w1329 : Row := ⟨0,0,0,-5310739541,0,0,0⟩
private def w1330 : Row := ⟨0,0,0,-955258927,0,0,0⟩
private def w1332 : Row := ⟨0,0,0,-138850917,0,0,0⟩
private def w1336 : Row := ⟨0,0,0,-1615658111,0,0,0⟩
private def w1338 : Row := ⟨0,0,0,-10477695768,0,0,0⟩
private def w1342 : Row := ⟨0,0,0,646063787,0,0,0⟩
private def w1348 : Row := ⟨0,0,0,-10348708336,491942160,0,0⟩
private def w1377 : Row := ⟨-608377567,3310512475,0,-2546632908,0,0,0⟩
private def w1378 : Row := ⟨0,0,0,-1835409528,0,0,0⟩
private def w1380 : Row := ⟨0,0,0,-1293938570,0,0,0⟩
private def w1381 : Row := ⟨0,0,0,-838846240,0,0,0⟩
private def w1383 : Row := ⟨0,0,0,-3251015777,0,0,0⟩
private def w1384 : Row := ⟨0,0,0,-2487940651,0,0,0⟩
private def w1395 : Row := ⟨0,0,0,-2537397367,0,0,0⟩
private def w1396 : Row := ⟨607740985,5336858681,0,-1851590469,0,0,0⟩
private def w1398 : Row := ⟨0,0,0,-1697270938,0,0,0⟩
private def w1399 : Row := ⟨0,0,0,-1028362791,0,0,0⟩
private def w1401 : Row := ⟨0,0,0,-2943102103,0,0,0⟩
private def w1402 : Row := ⟨0,0,0,-2239578312,0,0,0⟩
private def w1431 : Row := ⟨0,0,0,12817404757,0,0,0⟩
private def w1432 : Row := ⟨0,0,0,3713288594,0,0,0⟩
private def w1436 : Row := ⟨0,0,0,-981953152,0,0,0⟩
private def w1439 : Row := ⟨0,0,0,-13667954086,0,0,0⟩
private def w1440 : Row := ⟨0,0,0,8888465654,0,0,0⟩
private def w1441 : Row := ⟨0,0,0,7463604518,0,0,0⟩
private def w1442 : Row := ⟨0,0,0,-24245081488,0,0,0⟩
private def w1446 : Row := ⟨0,0,0,-19228505411,0,0,0⟩
private def w1448 : Row := ⟨0,0,0,-17527130165,0,0,0⟩
private def w1485 : Row := ⟨-4075973080,4423248727,0,2565142126,0,0,0⟩
private def w1488 : Row := ⟨0,0,0,1415781380,0,0,0⟩
private def w1489 : Row := ⟨0,0,0,391593480,0,0,0⟩
private def w1490 : Row := ⟨0,0,0,-2366175078,0,0,0⟩
private def w1491 : Row := ⟨0,0,0,3333100100,0,0,0⟩
private def w1492 : Row := ⟨0,0,0,811698070,0,0,0⟩
private def w1493 : Row := ⟨0,0,0,-8137752152,0,0,0⟩
private def w1494 : Row := ⟨0,0,0,-737892184,3347171986,0,0⟩
private def w1495 : Row := ⟨0,0,0,-9404475087,0,0,0⟩
private def w1496 : Row := ⟨-3235285556,-3948900662,0,-16565404770,0,0,0⟩
private def w1497 : Row := ⟨0,0,0,52569952,0,0,0⟩
private def w1498 : Row := ⟨0,0,0,-8046627103,0,0,0⟩
private def w1499 : Row := ⟨0,0,0,4369695239,0,0,0⟩
private def w1500 : Row := ⟨0,0,0,-209471405,0,0,0⟩
private def w1502 : Row := ⟨0,0,0,-57614387312,0,0,0⟩
private def w1504 : Row := ⟨-3183059240,5835271593,0,0,1543814122,0,0⟩
private def w1505 : Row := ⟨0,0,0,-305858521,0,0,0⟩
private def w1507 : Row := ⟨0,0,0,-292695214,1450466718,0,0⟩
private def w1510 : Row := ⟨0,0,0,-53468900,2934844300,0,0⟩
private def w1511 : Row := ⟨0,0,0,-6146954900,0,0,0⟩
private def w1701 : Row := ⟨-2828464406,2144737380,0,-71555076,0,0,0⟩
private def w1703 : Row := ⟨0,0,0,-223098014,0,0,0⟩
private def w1706 : Row := ⟨0,0,0,-382676845,0,0,0⟩
private def w1709 : Row := ⟨0,0,0,-356648050,0,0,0⟩
private def w1710 : Row := ⟨-6283911652,5094920084,0,0,0,0,0⟩
private def w1711 : Row := ⟨-2875804594,4299982230,0,-185037643,0,0,0⟩
private def w1712 : Row := ⟨-2615634100,3940305458,0,-23553921,0,0,0⟩
private def w1713 : Row := ⟨-1932914026,1807359716,0,-84658481,0,0,0⟩
private def w1714 : Row := ⟨-3297788768,3931159739,0,0,0,0,0⟩
private def w1716 : Row := ⟨0,0,0,-216711061,0,0,0⟩
private def w1718 : Row := ⟨0,0,0,-192885867,0,0,0⟩

private def part0 (code : Nat) : Row :=
  if code < 15 then (if code < 9 then (if code < 4 then (if code < 1 then (if code == 0 then w0 else default) else (if code < 2 then (if code == 1 then w1 else default) else (if code == 2 then w2 else default))) else (if code < 5 then (if code == 4 then w4 else default) else (if code < 8 then (if code == 5 then w5 else default) else (if code == 8 then w8 else default)))) else (if code < 12 then (if code < 10 then (if code == 9 then w9 else default) else (if code < 11 then (if code == 10 then w10 else default) else (if code == 11 then w11 else default))) else (if code < 13 then (if code == 12 then w12 else default) else (if code < 14 then (if code == 13 then w13 else default) else (if code == 14 then w14 else default))))) else (if code < 31 then (if code < 28 then (if code < 17 then (if code == 15 then w15 else default) else (if code < 27 then (if code == 17 then w17 else default) else (if code == 27 then w27 else default))) else (if code < 29 then (if code == 28 then w28 else default) else (if code < 30 then (if code == 29 then w29 else default) else (if code == 30 then w30 else default)))) else (if code < 34 then (if code < 32 then (if code == 31 then w31 else default) else (if code < 33 then (if code == 32 then w32 else default) else (if code == 33 then w33 else default))) else (if code < 35 then (if code == 34 then w34 else default) else (if code < 36 then (if code == 35 then w35 else default) else (if code == 36 then w36 else default)))))

private def part37 (code : Nat) : Row :=
  if code < 51 then (if code < 44 then (if code < 40 then (if code < 38 then (if code == 37 then w37 else default) else (if code < 39 then (if code == 38 then w38 else default) else (if code == 39 then w39 else default))) else (if code < 41 then (if code == 40 then w40 else default) else (if code < 42 then (if code == 41 then w41 else default) else (if code == 42 then w42 else default)))) else (if code < 47 then (if code < 45 then (if code == 44 then w44 else default) else (if code < 46 then (if code == 45 then w45 else default) else (if code == 46 then w46 else default))) else (if code < 48 then (if code == 47 then w47 else default) else (if code < 49 then (if code == 48 then w48 else default) else (if code == 49 then w49 else default))))) else (if code < 87 then (if code < 81 then (if code < 52 then (if code == 51 then w51 else default) else (if code < 53 then (if code == 52 then w52 else default) else (if code == 53 then w53 else default))) else (if code < 82 then (if code == 81 then w81 else default) else (if code < 83 then (if code == 82 then w82 else default) else (if code == 83 then w83 else default)))) else (if code < 99 then (if code < 88 then (if code == 87 then w87 else default) else (if code < 89 then (if code == 88 then w88 else default) else (if code == 89 then w89 else default))) else (if code < 100 then (if code == 99 then w99 else default) else (if code < 101 then (if code == 100 then w100 else default) else (if code == 101 then w101 else default)))))

private def part105 (code : Nat) : Row :=
  if code < 147 then (if code < 139 then (if code < 135 then (if code < 106 then (if code == 105 then w105 else default) else (if code < 107 then (if code == 106 then w106 else default) else (if code == 107 then w107 else default))) else (if code < 136 then (if code == 135 then w135 else default) else (if code < 137 then (if code == 136 then w136 else default) else (if code == 137 then w137 else default)))) else (if code < 144 then (if code < 140 then (if code == 139 then w139 else default) else (if code < 143 then (if code == 140 then w140 else default) else (if code == 143 then w143 else default))) else (if code < 145 then (if code == 144 then w144 else default) else (if code < 146 then (if code == 145 then w145 else default) else (if code == 146 then w146 else default))))) else (if code < 190 then (if code < 150 then (if code < 148 then (if code == 147 then w147 else default) else (if code < 149 then (if code == 148 then w148 else default) else (if code == 149 then w149 else default))) else (if code < 152 then (if code == 150 then w150 else default) else (if code < 189 then (if code == 152 then w152 else default) else (if code == 189 then w189 else default)))) else (if code < 196 then (if code < 191 then (if code == 190 then w190 else default) else (if code < 195 then (if code == 191 then w191 else default) else (if code == 195 then w195 else default))) else (if code < 197 then (if code == 196 then w196 else default) else (if code < 198 then (if code == 197 then w197 else default) else (if code == 198 then w198 else default)))))

private def part199 (code : Nat) : Row :=
  if code < 413 then (if code < 209 then (if code < 206 then (if code < 200 then (if code == 199 then w199 else default) else (if code < 204 then (if code == 200 then w200 else default) else (if code == 204 then w204 else default))) else (if code < 207 then (if code == 206 then w206 else default) else (if code < 208 then (if code == 207 then w207 else default) else (if code == 208 then w208 else default)))) else (if code < 215 then (if code < 213 then (if code == 209 then w209 else default) else (if code < 214 then (if code == 213 then w213 else default) else (if code == 214 then w214 else default))) else (if code < 405 then (if code == 215 then w215 else default) else (if code < 407 then (if code == 405 then w405 else default) else (if code == 407 then w407 else default))))) else (if code < 433 then (if code < 420 then (if code < 414 then (if code == 413 then w413 else default) else (if code < 416 then (if code == 414 then w414 else default) else (if code == 416 then w416 else default))) else (if code < 422 then (if code == 420 then w420 else default) else (if code < 432 then (if code == 422 then w422 else default) else (if code == 432 then w432 else default)))) else (if code < 440 then (if code < 434 then (if code == 433 then w433 else default) else (if code < 437 then (if code == 434 then w434 else default) else (if code == 437 then w437 else default))) else (if code < 441 then (if code == 440 then w440 else default) else (if code < 443 then (if code == 441 then w441 else default) else (if code == 443 then w443 else default)))))

private def part446 (code : Nat) : Row :=
  if code < 470 then (if code < 462 then (if code < 459 then (if code < 447 then (if code == 446 then w446 else default) else (if code < 449 then (if code == 447 then w447 else default) else (if code == 449 then w449 else default))) else (if code < 460 then (if code == 459 then w459 else default) else (if code < 461 then (if code == 460 then w460 else default) else (if code == 461 then w461 else default)))) else (if code < 466 then (if code < 464 then (if code == 462 then w462 else default) else (if code < 465 then (if code == 464 then w464 else default) else (if code == 465 then w465 else default))) else (if code < 467 then (if code == 466 then w466 else default) else (if code < 469 then (if code == 467 then w467 else default) else (if code == 469 then w469 else default))))) else (if code < 485 then (if code < 476 then (if code < 472 then (if code == 470 then w470 else default) else (if code < 473 then (if code == 472 then w472 else default) else (if code == 473 then w473 else default))) else (if code < 478 then (if code == 476 then w476 else default) else (if code < 480 then (if code == 478 then w478 else default) else (if code == 480 then w480 else default)))) else (if code < 515 then (if code < 513 then (if code == 485 then w485 else default) else (if code < 514 then (if code == 513 then w513 else default) else (if code == 514 then w514 else default))) else (if code < 516 then (if code == 515 then w515 else default) else (if code < 517 then (if code == 516 then w516 else default) else (if code == 517 then w517 else default)))))

private def part518 (code : Nat) : Row :=
  if code < 568 then (if code < 533 then (if code < 521 then (if code < 519 then (if code == 518 then w518 else default) else (if code < 520 then (if code == 519 then w519 else default) else (if code == 520 then w520 else default))) else (if code < 531 then (if code == 521 then w521 else default) else (if code < 532 then (if code == 531 then w531 else default) else (if code == 532 then w532 else default)))) else (if code < 538 then (if code < 534 then (if code == 533 then w533 else default) else (if code < 535 then (if code == 534 then w534 else default) else (if code == 535 then w535 else default))) else (if code < 539 then (if code == 538 then w538 else default) else (if code < 567 then (if code == 539 then w539 else default) else (if code == 567 then w567 else default))))) else (if code < 577 then (if code < 572 then (if code < 569 then (if code == 568 then w568 else default) else (if code < 571 then (if code == 569 then w569 else default) else (if code == 571 then w571 else default))) else (if code < 575 then (if code == 572 then w572 else default) else (if code < 576 then (if code == 575 then w575 else default) else (if code == 576 then w576 else default)))) else (if code < 580 then (if code < 578 then (if code == 577 then w577 else default) else (if code < 579 then (if code == 578 then w578 else default) else (if code == 579 then w579 else default))) else (if code < 581 then (if code == 580 then w580 else default) else (if code < 582 then (if code == 581 then w581 else default) else (if code == 582 then w582 else default)))))

private def part621 (code : Nat) : Row :=
  if code < 635 then (if code < 629 then (if code < 626 then (if code < 622 then (if code == 621 then w621 else default) else (if code < 625 then (if code == 622 then w622 else default) else (if code == 625 then w625 else default))) else (if code < 627 then (if code == 626 then w626 else default) else (if code < 628 then (if code == 627 then w627 else default) else (if code == 628 then w628 else default)))) else (if code < 632 then (if code < 630 then (if code == 629 then w629 else default) else (if code < 631 then (if code == 630 then w630 else default) else (if code == 631 then w631 else default))) else (if code < 633 then (if code == 632 then w632 else default) else (if code < 634 then (if code == 633 then w633 else default) else (if code == 634 then w634 else default))))) else (if code < 642 then (if code < 639 then (if code < 636 then (if code == 635 then w635 else default) else (if code < 638 then (if code == 636 then w636 else default) else (if code == 638 then w638 else default))) else (if code < 640 then (if code == 639 then w639 else default) else (if code < 641 then (if code == 640 then w640 else default) else (if code == 641 then w641 else default)))) else (if code < 647 then (if code < 643 then (if code == 642 then w642 else default) else (if code < 646 then (if code == 643 then w643 else default) else (if code == 646 then w646 else default))) else (if code < 837 then (if code == 647 then w647 else default) else (if code < 838 then (if code == 837 then w837 else default) else (if code == 838 then w838 else default)))))

private def part839 (code : Nat) : Row :=
  if code < 1297 then (if code < 848 then (if code < 845 then (if code < 841 then (if code == 839 then w839 else default) else (if code < 842 then (if code == 841 then w841 else default) else (if code == 842 then w842 else default))) else (if code < 846 then (if code == 845 then w845 else default) else (if code < 847 then (if code == 846 then w846 else default) else (if code == 847 then w847 else default)))) else (if code < 851 then (if code < 849 then (if code == 848 then w848 else default) else (if code < 850 then (if code == 849 then w849 else default) else (if code == 850 then w850 else default))) else (if code < 852 then (if code == 851 then w851 else default) else (if code < 854 then (if code == 852 then w852 else default) else (if code == 854 then w854 else default))))) else (if code < 1326 then (if code < 1306 then (if code < 1300 then (if code == 1297 then w1297 else default) else (if code < 1305 then (if code == 1300 then w1300 else default) else (if code == 1305 then w1305 else default))) else (if code < 1309 then (if code == 1306 then w1306 else default) else (if code < 1324 then (if code == 1309 then w1309 else default) else (if code == 1324 then w1324 else default)))) else (if code < 1330 then (if code < 1327 then (if code == 1326 then w1326 else default) else (if code < 1329 then (if code == 1327 then w1327 else default) else (if code == 1329 then w1329 else default))) else (if code < 1332 then (if code == 1330 then w1330 else default) else (if code < 1336 then (if code == 1332 then w1332 else default) else (if code == 1336 then w1336 else default)))))

private def part1338 (code : Nat) : Row :=
  if code < 1399 then (if code < 1381 then (if code < 1377 then (if code < 1342 then (if code == 1338 then w1338 else default) else (if code < 1348 then (if code == 1342 then w1342 else default) else (if code == 1348 then w1348 else default))) else (if code < 1378 then (if code == 1377 then w1377 else default) else (if code < 1380 then (if code == 1378 then w1378 else default) else (if code == 1380 then w1380 else default)))) else (if code < 1395 then (if code < 1383 then (if code == 1381 then w1381 else default) else (if code < 1384 then (if code == 1383 then w1383 else default) else (if code == 1384 then w1384 else default))) else (if code < 1396 then (if code == 1395 then w1395 else default) else (if code < 1398 then (if code == 1396 then w1396 else default) else (if code == 1398 then w1398 else default))))) else (if code < 1439 then (if code < 1431 then (if code < 1401 then (if code == 1399 then w1399 else default) else (if code < 1402 then (if code == 1401 then w1401 else default) else (if code == 1402 then w1402 else default))) else (if code < 1432 then (if code == 1431 then w1431 else default) else (if code < 1436 then (if code == 1432 then w1432 else default) else (if code == 1436 then w1436 else default)))) else (if code < 1442 then (if code < 1440 then (if code == 1439 then w1439 else default) else (if code < 1441 then (if code == 1440 then w1440 else default) else (if code == 1441 then w1441 else default))) else (if code < 1446 then (if code == 1442 then w1442 else default) else (if code < 1448 then (if code == 1446 then w1446 else default) else (if code == 1448 then w1448 else default)))))

private def part1485 (code : Nat) : Row :=
  if code < 1499 then (if code < 1493 then (if code < 1490 then (if code < 1488 then (if code == 1485 then w1485 else default) else (if code < 1489 then (if code == 1488 then w1488 else default) else (if code == 1489 then w1489 else default))) else (if code < 1491 then (if code == 1490 then w1490 else default) else (if code < 1492 then (if code == 1491 then w1491 else default) else (if code == 1492 then w1492 else default)))) else (if code < 1496 then (if code < 1494 then (if code == 1493 then w1493 else default) else (if code < 1495 then (if code == 1494 then w1494 else default) else (if code == 1495 then w1495 else default))) else (if code < 1497 then (if code == 1496 then w1496 else default) else (if code < 1498 then (if code == 1497 then w1497 else default) else (if code == 1498 then w1498 else default))))) else (if code < 1510 then (if code < 1504 then (if code < 1500 then (if code == 1499 then w1499 else default) else (if code < 1502 then (if code == 1500 then w1500 else default) else (if code == 1502 then w1502 else default))) else (if code < 1505 then (if code == 1504 then w1504 else default) else (if code < 1507 then (if code == 1505 then w1505 else default) else (if code == 1507 then w1507 else default)))) else (if code < 1703 then (if code < 1511 then (if code == 1510 then w1510 else default) else (if code < 1701 then (if code == 1511 then w1511 else default) else (if code == 1701 then w1701 else default))) else (if code < 1706 then (if code == 1703 then w1703 else default) else (if code < 1709 then (if code == 1706 then w1706 else default) else (if code == 1709 then w1709 else default)))))

private def part1710 (code : Nat) : Row :=
  if code < 1713 then (if code < 1711 then (if code == 1710 then w1710 else default) else (if code < 1712 then (if code == 1711 then w1711 else default) else (if code == 1712 then w1712 else default))) else (if code < 1716 then (if code < 1714 then (if code == 1713 then w1713 else default) else (if code == 1714 then w1714 else default)) else (if code < 1718 then (if code == 1716 then w1716 else default) else (if code == 1718 then w1718 else default)))

def weights (code : Nat) : Row :=
  if code < 518 then (if code < 105 then (if code < 37 then (part0 code) else (part37 code)) else (if code < 199 then (part105 code) else (if code < 446 then (part199 code) else (part446 code)))) else (if code < 1338 then (if code < 621 then (part518 code) else (if code < 839 then (part621 code) else (part839 code))) else (if code < 1485 then (part1338 code) else (if code < 1710 then (part1485 code) else (part1710 code))))

open PairMoment

private def v0 : Array Int := #[0,0,-1,3,0,3,0,-1,0,1,2,3,1,0,-3,0,0,0,0,0,0,0,0,0,0,0,0,0,8,1,0,0,0,0,-5,0]
private def v1 : Array Int := #[-7,0,-13,53,0,51,-2,-18,-2,8,28,42,9,0,-47,0,6,0,0,0,0,0,0,0,0,0,0,4,128,20,0,0,0,4,-78,0]
private def v2 : Array Int := #[2,47,107,-4,0,-22,52,0,-128,11,-23,-1,-66,85,60,-24,0,-3,0,0,0,0,0,0,0,0,0,45,-51,7,0,0,0,45,0,22]
private def v3 : Array Int := #[8,-22,0,-70,69,0,-43,22,0,7,10,7,-128,1,91,1,-2,-14,0,0,0,0,0,0,0,0,0,-61,-62,91,0,0,0,86,-52,-45]
private def v4 : Array Int := #[-5,-1,0,6,2,0,2,-3,0,-3,1,8,-3,0,-4,0,0,1,0,0,0,0,0,0,0,0,0,-4,4,5,0,0,0,-2,-2,0]
private def v5 : Array Int := #[-19,-5,0,24,8,0,8,-12,0,-11,4,32,-12,2,-17,0,1,4,0,0,0,0,0,0,0,0,0,-16,15,19,0,0,0,-6,-9,2]
private def v6 : Array Int := #[27,36,0,20,-76,0,-7,27,0,15,0,-102,128,-43,0,0,4,20,0,0,0,0,0,0,0,0,0,31,38,-122,0,0,0,-6,40,51]
private def v7 : Array Int := #[4,0,3,0,0,0,3,0,-8,4,-2,-2,-2,-2,7,-2,7,-5,0,0,0,0,0,0,0,0,0,3,-8,0,-8,0,8,0,8,0]
private def v8 : Array Int := #[7,5,0,0,0,1,-32,0,23,-1,-7,3,6,-1,-5,7,0,3,0,0,0,0,0,0,0,0,0,-21,25,0,15,-17,6,-3,0,0]
private def v9 : Array Int := #[70,-10,0,-2,0,0,20,-91,0,-25,0,-24,50,0,32,-11,89,-120,0,0,0,0,0,0,0,0,0,17,-51,22,-128,-38,74,0,89,2]
private def v10 : Array Int := #[-65,38,0,1,0,0,112,-70,0,-53,0,10,99,0,-128,64,0,18,0,0,0,0,0,0,0,0,0,-46,15,-3,13,23,7,0,8,0]
private def v11 : Array Int := #[4,-24,0,14,41,0,10,0,0,13,7,-50,-2,0,-37,95,0,5,0,0,0,0,0,0,0,0,0,34,43,1,128,-24,-78,-10,0,-44]
private def v12 : Array Int := #[-4,26,0,6,1,0,-20,0,0,-8,-10,-13,19,-7,9,-16,0,32,0,0,0,0,0,0,0,0,0,11,21,-7,3,-22,-1,-2,0,7]
private def v13 : Array Int := #[17,31,0,31,42,0,0,0,0,-82,0,91,0,0,-8,91,-8,8,0,0,0,0,0,0,0,0,0,63,43,41,43,128,-122,41,-122,15]
private def v14 : Array Int := #[6,-24,0,7,-1,0,0,0,0,-128,4,25,3,-2,72,-11,0,28,0,0,0,0,0,0,0,0,0,12,66,7,-52,-54,17,-122,0,113]

def factors : Nat → Factors
  | 3 => [(59139772, fun x => v0[x]?.getD 0),(505793, fun x => v1[x]?.getD 0)]
  | 4 => [(141371, fun x => v2[x]?.getD 0)]
  | 9 => [(1688, fun x => v3[x]?.getD 0),(5317, fun x => v4[x]?.getD 0),(53556, fun x => v5[x]?.getD 0)]
  | 11 => [(5660, fun x => v6[x]?.getD 0)]
  | 15 => [(7361489, fun x => v7[x]?.getD 0)]
  | 16 => [(3556315, fun x => v8[x]?.getD 0)]
  | 21 => [(30152, fun x => v9[x]?.getD 0),(4987, fun x => v10[x]?.getD 0)]
  | 22 => [(125391, fun x => v11[x]?.getD 0),(5843978, fun x => v12[x]?.getD 0)]
  | 45 => [(2992, fun x => v13[x]?.getD 0)]
  | 46 => [(15133, fun x => v14[x]?.getD 0)]
  | _ => []

def gram : Gram := fun p => dot (factors p)

def score := netScore shape weights gram

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def g3_0 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (24783857 : Int) else default) else (if code == 2 then (46027163 : Int) else default)) else (if code < 5 then (if code == 3 then (-187649203 : Int) else default) else (if code == 5 then (-180568101 : Int) else default))) else (if code < 8 then (if code < 7 then (if code == 6 then (7081102 : Int) else default) else (if code == 7 then (63729918 : Int) else default)) else (if code < 9 then (if code == 8 then (7081102 : Int) else default) else (if code < 10 then (if code == 9 then (-28324408 : Int) else default) else (if code == 10 then (-99135428 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 12 then (if code == 11 then (-148703142 : Int) else default) else (if code == 12 then (-31864959 : Int) else default)) else (if code < 16 then (if code == 14 then (166405897 : Int) else default) else (if code == 16 then (-21243306 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (-14162204 : Int) else default) else (if code == 28 then (-453190528 : Int) else default)) else (if code < 33 then (if code == 29 then (-70811020 : Int) else default) else (if code < 34 then (if code == 33 then (-14162204 : Int) else default) else (if code == 34 then (276162978 : Int) else default)))))

private def g3_2 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (46027163 : Int) else default) else (if code == 2 then (144618789 : Int) else default)) else (if code < 5 then (if code == 3 then (-525910693 : Int) else default) else (if code == 5 then (-512760075 : Int) else default))) else (if code < 8 then (if code < 7 then (if code == 6 then (13150618 : Int) else default) else (if code == 7 then (177495334 : Int) else default)) else (if code < 9 then (if code == 8 then (13150618 : Int) else default) else (if code < 10 then (if code == 9 then (-111742244 : Int) else default) else (if code == 10 then (-302388196 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 12 then (if code == 11 then (-453582294 : Int) else default) else (if code == 12 then (-118317553 : Int) else default)) else (if code < 16 then (if code == 14 then (486458839 : Int) else default) else (if code == 16 then (-39451854 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (-26301236 : Int) else default) else (if code == 28 then (-1314757728 : Int) else default)) else (if code < 33 then (if code == 29 then (-190645952 : Int) else default) else (if code < 34 then (if code == 33 then (-26301236 : Int) else default) else (if code == 34 then (808572962 : Int) else default)))))

private def g3_3 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-187649203 : Int) else default) else (if code == 2 then (-525910693 : Int) else default)) else (if code < 5 then (if code == 3 then (1953030485 : Int) else default) else (if code == 5 then (1899416427 : Int) else default))) else (if code < 8 then (if code < 7 then (if code == 6 then (-53614058 : Int) else default) else (if code == 7 then (-659945838 : Int) else default)) else (if code < 9 then (if code == 8 then (-53614058 : Int) else default) else (if code < 10 then (if code == 9 then (391875548 : Int) else default) else (if code == 10 then (1105435444 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 12 then (if code == 11 then (1658153166 : Int) else default) else (if code == 12 then (418682577 : Int) else default)) else (if code < 16 then (if code == 14 then (-1792188311 : Int) else default) else (if code == 16 then (160842174 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (107228116 : Int) else default) else (if code == 28 then (4850654240 : Int) else default)) else (if code < 33 then (if code == 29 then (713559896 : Int) else default) else (if code < 34 then (if code == 33 then (107228116 : Int) else default) else (if code == 34 then (-2978044842 : Int) else default)))))

private def g3_5 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-180568101 : Int) else default) else (if code == 2 then (-512760075 : Int) else default)) else (if code < 5 then (if code == 3 then (1899416427 : Int) else default) else (if code == 5 then (1847825541 : Int) else default))) else (if code < 8 then (if code < 7 then (if code == 6 then (-51590886 : Int) else default) else (if code == 7 then (-641737290 : Int) else default)) else (if code < 9 then (if code == 8 then (-51590886 : Int) else default) else (if code < 10 then (if code == 9 then (383782860 : Int) else default) else (if code == 10 then (1077111036 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 12 then (if code == 11 then (1615666554 : Int) else default) else (if code == 12 then (409578303 : Int) else default)) else (if code < 16 then (if code == 14 then (-1744643769 : Int) else default) else (if code == 16 then (154772658 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (103181772 : Int) else default) else (if code == 28 then (4721171232 : Int) else default)) else (if code < 33 then (if code == 29 then (693328176 : Int) else default) else (if code < 34 then (if code == 33 then (103181772 : Int) else default) else (if code == 34 then (-2899141134 : Int) else default)))))

private def g3_6 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (7081102 : Int) else default) else (if code == 2 then (13150618 : Int) else default)) else (if code < 5 then (if code == 3 then (-53614058 : Int) else default) else (if code == 5 then (-51590886 : Int) else default))) else (if code < 8 then (if code < 7 then (if code == 6 then (2023172 : Int) else default) else (if code == 7 then (18208548 : Int) else default)) else (if code < 9 then (if code == 8 then (2023172 : Int) else default) else (if code < 10 then (if code == 9 then (-8092688 : Int) else default) else (if code == 10 then (-28324408 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 12 then (if code == 11 then (-42486612 : Int) else default) else (if code == 12 then (-9104274 : Int) else default)) else (if code < 16 then (if code == 14 then (47544542 : Int) else default) else (if code == 16 then (-6069516 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (-4046344 : Int) else default) else (if code == 28 then (-129483008 : Int) else default)) else (if code < 33 then (if code == 29 then (-20231720 : Int) else default) else (if code < 34 then (if code == 33 then (-4046344 : Int) else default) else (if code == 34 then (78903708 : Int) else default)))))

private def g3_7 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (63729918 : Int) else default) else (if code == 2 then (177495334 : Int) else default)) else (if code < 5 then (if code == 3 then (-659945838 : Int) else default) else (if code == 5 then (-641737290 : Int) else default))) else (if code < 8 then (if code < 7 then (if code == 6 then (18208548 : Int) else default) else (if code == 7 then (223016704 : Int) else default)) else (if code < 9 then (if code == 8 then (18208548 : Int) else default) else (if code < 10 then (if code == 9 then (-131973964 : Int) else default) else (if code == 10 then (-373199216 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 12 then (if code == 11 then (-559798824 : Int) else default) else (if code == 12 then (-141078238 : Int) else default)) else (if code < 16 then (if code == 14 then (605320194 : Int) else default) else (if code == 16 then (-54625644 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (-36417096 : Int) else default) else (if code == 28 then (-1638465248 : Int) else default)) else (if code < 33 then (if code == 29 then (-241225252 : Int) else default) else (if code < 34 then (if code == 33 then (-36417096 : Int) else default) else (if code == 34 then (1005832232 : Int) else default)))))

private def g3_8 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (7081102 : Int) else default) else (if code == 2 then (13150618 : Int) else default)) else (if code < 5 then (if code == 3 then (-53614058 : Int) else default) else (if code == 5 then (-51590886 : Int) else default))) else (if code < 8 then (if code < 7 then (if code == 6 then (2023172 : Int) else default) else (if code == 7 then (18208548 : Int) else default)) else (if code < 9 then (if code == 8 then (2023172 : Int) else default) else (if code < 10 then (if code == 9 then (-8092688 : Int) else default) else (if code == 10 then (-28324408 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 12 then (if code == 11 then (-42486612 : Int) else default) else (if code == 12 then (-9104274 : Int) else default)) else (if code < 16 then (if code == 14 then (47544542 : Int) else default) else (if code == 16 then (-6069516 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (-4046344 : Int) else default) else (if code == 28 then (-129483008 : Int) else default)) else (if code < 33 then (if code == 29 then (-20231720 : Int) else default) else (if code < 34 then (if code == 33 then (-4046344 : Int) else default) else (if code == 34 then (78903708 : Int) else default)))))

private def g3_9 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-28324408 : Int) else default) else (if code == 2 then (-111742244 : Int) else default)) else (if code < 5 then (if code == 3 then (391875548 : Int) else default) else (if code == 5 then (383782860 : Int) else default))) else (if code < 8 then (if code < 7 then (if code == 6 then (-8092688 : Int) else default) else (if code == 7 then (-131973964 : Int) else default)) else (if code < 9 then (if code == 8 then (-8092688 : Int) else default) else (if code < 10 then (if code == 9 then (91510524 : Int) else default) else (if code == 10 then (231577176 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 12 then (if code == 11 then (347365764 : Int) else default) else (if code == 12 then (95556868 : Int) else default)) else (if code < 16 then (if code == 14 then (-367597484 : Int) else default) else (if code == 16 then (24278064 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (16185376 : Int) else default) else (if code == 28 then (991050208 : Int) else default)) else (if code < 33 then (if code == 29 then (140066652 : Int) else default) else (if code < 34 then (if code == 33 then (16185376 : Int) else default) else (if code == 34 then (-611313692 : Int) else default)))))

private def g3_10 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-99135428 : Int) else default) else (if code == 2 then (-302388196 : Int) else default)) else (if code < 5 then (if code == 3 then (1105435444 : Int) else default) else (if code == 5 then (1077111036 : Int) else default))) else (if code < 8 then (if code < 7 then (if code == 6 then (-28324408 : Int) else default) else (if code == 7 then (-373199216 : Int) else default)) else (if code < 9 then (if code == 8 then (-28324408 : Int) else default) else (if code < 10 then (if code == 9 then (231577176 : Int) else default) else (if code == 10 then (633100800 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 12 then (if code == 11 then (949651200 : Int) else default) else (if code == 12 then (245739380 : Int) else default)) else (if code < 16 then (if code == 14 then (-1020462220 : Int) else default) else (if code == 16 then (84973224 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (56648816 : Int) else default) else (if code == 28 then (2758998464 : Int) else default)) else (if code < 33 then (if code == 29 then (401523624 : Int) else default) else (if code < 34 then (if code == 33 then (56648816 : Int) else default) else (if code == 34 then (-1696049632 : Int) else default)))))

private def g3_11 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-148703142 : Int) else default) else (if code == 2 then (-453582294 : Int) else default)) else (if code < 5 then (if code == 3 then (1658153166 : Int) else default) else (if code == 5 then (1615666554 : Int) else default))) else (if code < 8 then (if code < 7 then (if code == 6 then (-42486612 : Int) else default) else (if code == 7 then (-559798824 : Int) else default)) else (if code < 9 then (if code == 8 then (-42486612 : Int) else default) else (if code < 10 then (if code == 9 then (347365764 : Int) else default) else (if code == 10 then (949651200 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 12 then (if code == 11 then (1424476800 : Int) else default) else (if code == 12 then (368609070 : Int) else default)) else (if code < 16 then (if code == 14 then (-1530693330 : Int) else default) else (if code == 16 then (127459836 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (84973224 : Int) else default) else (if code == 28 then (4138497696 : Int) else default)) else (if code < 33 then (if code == 29 then (602285436 : Int) else default) else (if code < 34 then (if code == 33 then (84973224 : Int) else default) else (if code == 34 then (-2544074448 : Int) else default)))))

private def g3_12 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-31864959 : Int) else default) else (if code == 2 then (-118317553 : Int) else default)) else (if code < 5 then (if code == 3 then (418682577 : Int) else default) else (if code == 5 then (409578303 : Int) else default))) else (if code < 8 then (if code < 7 then (if code == 6 then (-9104274 : Int) else default) else (if code == 7 then (-141078238 : Int) else default)) else (if code < 9 then (if code == 8 then (-9104274 : Int) else default) else (if code < 10 then (if code == 9 then (95556868 : Int) else default) else (if code == 10 then (245739380 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 12 then (if code == 11 then (368609070 : Int) else default) else (if code == 12 then (100109005 : Int) else default)) else (if code < 16 then (if code == 14 then (-391369755 : Int) else default) else (if code == 16 then (27312822 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (18208548 : Int) else default) else (if code == 28 then (1055791712 : Int) else default)) else (if code < 33 then (if code == 29 then (150182512 : Int) else default) else (if code < 34 then (if code == 33 then (18208548 : Int) else default) else (if code == 34 then (-650765546 : Int) else default)))))

private def g3_14 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (166405897 : Int) else default) else (if code == 2 then (486458839 : Int) else default)) else (if code < 5 then (if code == 3 then (-1792188311 : Int) else default) else (if code == 5 then (-1744643769 : Int) else default))) else (if code < 8 then (if code < 7 then (if code == 6 then (47544542 : Int) else default) else (if code == 7 then (605320194 : Int) else default)) else (if code < 9 then (if code == 8 then (47544542 : Int) else default) else (if code < 10 then (if code == 9 then (-367597484 : Int) else default) else (if code == 10 then (-1020462220 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 12 then (if code == 11 then (-1530693330 : Int) else default) else (if code == 12 then (-391369755 : Int) else default)) else (if code < 16 then (if code == 14 then (1649554685 : Int) else default) else (if code == 16 then (-142633626 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (-95089084 : Int) else default) else (if code == 28 then (-4462205216 : Int) else default)) else (if code < 33 then (if code == 29 then (-652864736 : Int) else default) else (if code < 34 then (if code == 33 then (-95089084 : Int) else default) else (if code == 34 then (2741333718 : Int) else default)))))

private def g3_16 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-21243306 : Int) else default) else (if code == 2 then (-39451854 : Int) else default)) else (if code < 5 then (if code == 3 then (160842174 : Int) else default) else (if code == 5 then (154772658 : Int) else default))) else (if code < 8 then (if code < 7 then (if code == 6 then (-6069516 : Int) else default) else (if code == 7 then (-54625644 : Int) else default)) else (if code < 9 then (if code == 8 then (-6069516 : Int) else default) else (if code < 10 then (if code == 9 then (24278064 : Int) else default) else (if code == 10 then (84973224 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 12 then (if code == 11 then (127459836 : Int) else default) else (if code == 12 then (27312822 : Int) else default)) else (if code < 16 then (if code == 14 then (-142633626 : Int) else default) else (if code == 16 then (18208548 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (12139032 : Int) else default) else (if code == 28 then (388449024 : Int) else default)) else (if code < 33 then (if code == 29 then (60695160 : Int) else default) else (if code < 34 then (if code == 33 then (12139032 : Int) else default) else (if code == 34 then (-236711124 : Int) else default)))))

private def g3_27 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-14162204 : Int) else default) else (if code == 2 then (-26301236 : Int) else default)) else (if code < 5 then (if code == 3 then (107228116 : Int) else default) else (if code == 5 then (103181772 : Int) else default))) else (if code < 8 then (if code < 7 then (if code == 6 then (-4046344 : Int) else default) else (if code == 7 then (-36417096 : Int) else default)) else (if code < 9 then (if code == 8 then (-4046344 : Int) else default) else (if code < 10 then (if code == 9 then (16185376 : Int) else default) else (if code == 10 then (56648816 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 12 then (if code == 11 then (84973224 : Int) else default) else (if code == 12 then (18208548 : Int) else default)) else (if code < 16 then (if code == 14 then (-95089084 : Int) else default) else (if code == 16 then (12139032 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (8092688 : Int) else default) else (if code == 28 then (258966016 : Int) else default)) else (if code < 33 then (if code == 29 then (40463440 : Int) else default) else (if code < 34 then (if code == 33 then (8092688 : Int) else default) else (if code == 34 then (-157807416 : Int) else default)))))

private def g3_28 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-453190528 : Int) else default) else (if code == 2 then (-1314757728 : Int) else default)) else (if code < 5 then (if code == 3 then (4850654240 : Int) else default) else (if code == 5 then (4721171232 : Int) else default))) else (if code < 8 then (if code < 7 then (if code == 6 then (-129483008 : Int) else default) else (if code == 7 then (-1638465248 : Int) else default)) else (if code < 9 then (if code == 8 then (-129483008 : Int) else default) else (if code < 10 then (if code == 9 then (991050208 : Int) else default) else (if code == 10 then (2758998464 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 12 then (if code == 11 then (4138497696 : Int) else default) else (if code == 12 then (1055791712 : Int) else default)) else (if code < 16 then (if code == 14 then (-4462205216 : Int) else default) else (if code == 16 then (388449024 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (258966016 : Int) else default) else (if code == 28 then (12071857920 : Int) else default)) else (if code < 33 then (if code == 29 then (1767948256 : Int) else default) else (if code < 34 then (if code == 33 then (258966016 : Int) else default) else (if code == 34 then (-7415428192 : Int) else default)))))

private def g3_29 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-70811020 : Int) else default) else (if code == 2 then (-190645952 : Int) else default)) else (if code < 5 then (if code == 3 then (713559896 : Int) else default) else (if code == 5 then (693328176 : Int) else default))) else (if code < 8 then (if code < 7 then (if code == 6 then (-20231720 : Int) else default) else (if code == 7 then (-241225252 : Int) else default)) else (if code < 9 then (if code == 8 then (-20231720 : Int) else default) else (if code < 10 then (if code == 9 then (140066652 : Int) else default) else (if code == 10 then (401523624 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 12 then (if code == 11 then (602285436 : Int) else default) else (if code == 12 then (150182512 : Int) else default)) else (if code < 16 then (if code == 14 then (-652864736 : Int) else default) else (if code == 16 then (60695160 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (40463440 : Int) else default) else (if code == 28 then (1767948256 : Int) else default)) else (if code < 33 then (if code == 29 then (261456972 : Int) else default) else (if code < 34 then (if code == 33 then (40463440 : Int) else default) else (if code == 34 then (-1084735940 : Int) else default)))))

private def g3_33 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-14162204 : Int) else default) else (if code == 2 then (-26301236 : Int) else default)) else (if code < 5 then (if code == 3 then (107228116 : Int) else default) else (if code == 5 then (103181772 : Int) else default))) else (if code < 8 then (if code < 7 then (if code == 6 then (-4046344 : Int) else default) else (if code == 7 then (-36417096 : Int) else default)) else (if code < 9 then (if code == 8 then (-4046344 : Int) else default) else (if code < 10 then (if code == 9 then (16185376 : Int) else default) else (if code == 10 then (56648816 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 12 then (if code == 11 then (84973224 : Int) else default) else (if code == 12 then (18208548 : Int) else default)) else (if code < 16 then (if code == 14 then (-95089084 : Int) else default) else (if code == 16 then (12139032 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (8092688 : Int) else default) else (if code == 28 then (258966016 : Int) else default)) else (if code < 33 then (if code == 29 then (40463440 : Int) else default) else (if code < 34 then (if code == 33 then (8092688 : Int) else default) else (if code == 34 then (-157807416 : Int) else default)))))

private def g3_34 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (276162978 : Int) else default) else (if code == 2 then (808572962 : Int) else default)) else (if code < 5 then (if code == 3 then (-2978044842 : Int) else default) else (if code == 5 then (-2899141134 : Int) else default))) else (if code < 8 then (if code < 7 then (if code == 6 then (78903708 : Int) else default) else (if code == 7 then (1005832232 : Int) else default)) else (if code < 9 then (if code == 8 then (78903708 : Int) else default) else (if code < 10 then (if code == 9 then (-611313692 : Int) else default) else (if code == 10 then (-1696049632 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 12 then (if code == 11 then (-2544074448 : Int) else default) else (if code == 12 then (-650765546 : Int) else default)) else (if code < 16 then (if code == 14 then (2741333718 : Int) else default) else (if code == 16 then (-236711124 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (-157807416 : Int) else default) else (if code == 28 then (-7415428192 : Int) else default)) else (if code < 33 then (if code == 29 then (-1084735940 : Int) else default) else (if code < 34 then (if code == 33 then (-157807416 : Int) else default) else (if code == 34 then (4555738912 : Int) else default)))))

private def pair3 (x y : Nat) : Int := match x with
  | 0 => g3_0 y
  | 2 => g3_2 y
  | 3 => g3_3 y
  | 5 => g3_5 y
  | 6 => g3_6 y
  | 7 => g3_7 y
  | 8 => g3_8 y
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
  if code < 12 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (565484 : Int) else default) else (if code == 1 then (13288874 : Int) else default)) else (if code < 3 then (if code == 2 then (30253394 : Int) else default) else (if code < 5 then (if code == 3 then (-1130968 : Int) else default) else (if code == 5 then (-6220324 : Int) else default)))) else (if code < 9 then (if code < 8 then (if code == 6 then (14702584 : Int) else default) else (if code == 8 then (-36190976 : Int) else default)) else (if code < 10 then (if code == 9 then (3110162 : Int) else default) else (if code < 11 then (if code == 10 then (-6503066 : Int) else default) else (if code == 11 then (-282742 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (-18660972 : Int) else default) else (if code == 13 then (24033070 : Int) else default)) else (if code < 15 then (if code == 14 then (16964520 : Int) else default) else (if code < 17 then (if code == 15 then (-6785808 : Int) else default) else (if code == 17 then (-848226 : Int) else default)))) else (if code < 29 then (if code < 28 then (if code == 27 then (12723390 : Int) else default) else (if code == 28 then (-14419842 : Int) else default)) else (if code < 33 then (if code == 29 then (1979194 : Int) else default) else (if code < 35 then (if code == 33 then (12723390 : Int) else default) else (if code == 35 then (6220324 : Int) else default)))))

private def g4_1 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (13288874 : Int) else default) else (if code == 1 then (312288539 : Int) else default)) else (if code < 3 then (if code == 2 then (710954759 : Int) else default) else (if code < 5 then (if code == 3 then (-26577748 : Int) else default) else (if code == 5 then (-146177614 : Int) else default)))) else (if code < 9 then (if code < 8 then (if code == 6 then (345510724 : Int) else default) else (if code == 8 then (-850487936 : Int) else default)) else (if code < 10 then (if code == 9 then (73088807 : Int) else default) else (if code < 11 then (if code == 10 then (-152822051 : Int) else default) else (if code == 11 then (-6644437 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (-438532842 : Int) else default) else (if code == 13 then (564777145 : Int) else default)) else (if code < 15 then (if code == 14 then (398666220 : Int) else default) else (if code < 17 then (if code == 15 then (-159466488 : Int) else default) else (if code == 17 then (-19933311 : Int) else default)))) else (if code < 29 then (if code < 28 then (if code == 27 then (298999665 : Int) else default) else (if code == 28 then (-338866287 : Int) else default)) else (if code < 33 then (if code == 29 then (46511059 : Int) else default) else (if code < 35 then (if code == 33 then (298999665 : Int) else default) else (if code == 35 then (146177614 : Int) else default)))))

private def g4_2 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (30253394 : Int) else default) else (if code == 1 then (710954759 : Int) else default)) else (if code < 3 then (if code == 2 then (1618556579 : Int) else default) else (if code < 5 then (if code == 3 then (-60506788 : Int) else default) else (if code == 5 then (-332787334 : Int) else default)))) else (if code < 9 then (if code < 8 then (if code == 6 then (786588244 : Int) else default) else (if code == 8 then (-1936217216 : Int) else default)) else (if code < 10 then (if code == 9 then (166393667 : Int) else default) else (if code < 11 then (if code == 10 then (-347914031 : Int) else default) else (if code == 11 then (-15126697 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (-998362002 : Int) else default) else (if code == 13 then (1285769245 : Int) else default)) else (if code < 15 then (if code == 14 then (907601820 : Int) else default) else (if code < 17 then (if code == 15 then (-363040728 : Int) else default) else (if code == 17 then (-45380091 : Int) else default)))) else (if code < 29 then (if code < 28 then (if code == 27 then (680701365 : Int) else default) else (if code == 28 then (-771461547 : Int) else default)) else (if code < 33 then (if code == 29 then (105886879 : Int) else default) else (if code < 35 then (if code == 33 then (680701365 : Int) else default) else (if code == 35 then (332787334 : Int) else default)))))

private def g4_3 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (-1130968 : Int) else default) else (if code == 1 then (-26577748 : Int) else default)) else (if code < 3 then (if code == 2 then (-60506788 : Int) else default) else (if code < 5 then (if code == 3 then (2261936 : Int) else default) else (if code == 5 then (12440648 : Int) else default)))) else (if code < 9 then (if code < 8 then (if code == 6 then (-29405168 : Int) else default) else (if code == 8 then (72381952 : Int) else default)) else (if code < 10 then (if code == 9 then (-6220324 : Int) else default) else (if code < 11 then (if code == 10 then (13006132 : Int) else default) else (if code == 11 then (565484 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (37321944 : Int) else default) else (if code == 13 then (-48066140 : Int) else default)) else (if code < 15 then (if code == 14 then (-33929040 : Int) else default) else (if code < 17 then (if code == 15 then (13571616 : Int) else default) else (if code == 17 then (1696452 : Int) else default)))) else (if code < 29 then (if code < 28 then (if code == 27 then (-25446780 : Int) else default) else (if code == 28 then (28839684 : Int) else default)) else (if code < 33 then (if code == 29 then (-3958388 : Int) else default) else (if code < 35 then (if code == 33 then (-25446780 : Int) else default) else (if code == 35 then (-12440648 : Int) else default)))))

private def g4_5 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (-6220324 : Int) else default) else (if code == 1 then (-146177614 : Int) else default)) else (if code < 3 then (if code == 2 then (-332787334 : Int) else default) else (if code < 5 then (if code == 3 then (12440648 : Int) else default) else (if code == 5 then (68423564 : Int) else default)))) else (if code < 9 then (if code < 8 then (if code == 6 then (-161728424 : Int) else default) else (if code == 8 then (398100736 : Int) else default)) else (if code < 10 then (if code == 9 then (-34211782 : Int) else default) else (if code < 11 then (if code == 10 then (71533726 : Int) else default) else (if code == 11 then (3110162 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (205270692 : Int) else default) else (if code == 13 then (-264363770 : Int) else default)) else (if code < 15 then (if code == 14 then (-186609720 : Int) else default) else (if code < 17 then (if code == 15 then (74643888 : Int) else default) else (if code == 17 then (9330486 : Int) else default)))) else (if code < 29 then (if code < 28 then (if code == 27 then (-139957290 : Int) else default) else (if code == 28 then (158618262 : Int) else default)) else (if code < 33 then (if code == 29 then (-21771134 : Int) else default) else (if code < 35 then (if code == 33 then (-139957290 : Int) else default) else (if code == 35 then (-68423564 : Int) else default)))))

private def g4_6 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (14702584 : Int) else default) else (if code == 1 then (345510724 : Int) else default)) else (if code < 3 then (if code == 2 then (786588244 : Int) else default) else (if code < 5 then (if code == 3 then (-29405168 : Int) else default) else (if code == 5 then (-161728424 : Int) else default)))) else (if code < 9 then (if code < 8 then (if code == 6 then (382267184 : Int) else default) else (if code == 8 then (-940965376 : Int) else default)) else (if code < 10 then (if code == 9 then (80864212 : Int) else default) else (if code < 11 then (if code == 10 then (-169079716 : Int) else default) else (if code == 11 then (-7351292 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (-485185272 : Int) else default) else (if code == 13 then (624859820 : Int) else default)) else (if code < 15 then (if code == 14 then (441077520 : Int) else default) else (if code < 17 then (if code == 15 then (-176431008 : Int) else default) else (if code == 17 then (-22053876 : Int) else default)))) else (if code < 29 then (if code < 28 then (if code == 27 then (330808140 : Int) else default) else (if code == 28 then (-374915892 : Int) else default)) else (if code < 33 then (if code == 29 then (51459044 : Int) else default) else (if code < 35 then (if code == 33 then (330808140 : Int) else default) else (if code == 35 then (161728424 : Int) else default)))))

private def g4_8 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (-36190976 : Int) else default) else (if code == 1 then (-850487936 : Int) else default)) else (if code < 3 then (if code == 2 then (-1936217216 : Int) else default) else (if code < 5 then (if code == 3 then (72381952 : Int) else default) else (if code == 5 then (398100736 : Int) else default)))) else (if code < 9 then (if code < 8 then (if code == 6 then (-940965376 : Int) else default) else (if code == 8 then (2316222464 : Int) else default)) else (if code < 10 then (if code == 9 then (-199050368 : Int) else default) else (if code < 11 then (if code == 10 then (416196224 : Int) else default) else (if code == 11 then (18095488 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (1194302208 : Int) else default) else (if code == 13 then (-1538116480 : Int) else default)) else (if code < 15 then (if code == 14 then (-1085729280 : Int) else default) else (if code < 17 then (if code == 15 then (434291712 : Int) else default) else (if code == 17 then (54286464 : Int) else default)))) else (if code < 29 then (if code < 28 then (if code == 27 then (-814296960 : Int) else default) else (if code == 28 then (922869888 : Int) else default)) else (if code < 33 then (if code == 29 then (-126668416 : Int) else default) else (if code < 35 then (if code == 33 then (-814296960 : Int) else default) else (if code == 35 then (-398100736 : Int) else default)))))

private def g4_9 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (3110162 : Int) else default) else (if code == 1 then (73088807 : Int) else default)) else (if code < 3 then (if code == 2 then (166393667 : Int) else default) else (if code < 5 then (if code == 3 then (-6220324 : Int) else default) else (if code == 5 then (-34211782 : Int) else default)))) else (if code < 9 then (if code < 8 then (if code == 6 then (80864212 : Int) else default) else (if code == 8 then (-199050368 : Int) else default)) else (if code < 10 then (if code == 9 then (17105891 : Int) else default) else (if code < 11 then (if code == 10 then (-35766863 : Int) else default) else (if code == 11 then (-1555081 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (-102635346 : Int) else default) else (if code == 13 then (132181885 : Int) else default)) else (if code < 15 then (if code == 14 then (93304860 : Int) else default) else (if code < 17 then (if code == 15 then (-37321944 : Int) else default) else (if code == 17 then (-4665243 : Int) else default)))) else (if code < 29 then (if code < 28 then (if code == 27 then (69978645 : Int) else default) else (if code == 28 then (-79309131 : Int) else default)) else (if code < 33 then (if code == 29 then (10885567 : Int) else default) else (if code < 35 then (if code == 33 then (69978645 : Int) else default) else (if code == 35 then (34211782 : Int) else default)))))

private def g4_10 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (-6503066 : Int) else default) else (if code == 1 then (-152822051 : Int) else default)) else (if code < 3 then (if code == 2 then (-347914031 : Int) else default) else (if code < 5 then (if code == 3 then (13006132 : Int) else default) else (if code == 5 then (71533726 : Int) else default)))) else (if code < 9 then (if code < 8 then (if code == 6 then (-169079716 : Int) else default) else (if code == 8 then (416196224 : Int) else default)) else (if code < 10 then (if code == 9 then (-35766863 : Int) else default) else (if code < 11 then (if code == 10 then (74785259 : Int) else default) else (if code == 11 then (3251533 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (214601178 : Int) else default) else (if code == 13 then (-276380305 : Int) else default)) else (if code < 15 then (if code == 14 then (-195091980 : Int) else default) else (if code < 17 then (if code == 15 then (78036792 : Int) else default) else (if code == 17 then (9754599 : Int) else default)))) else (if code < 29 then (if code < 28 then (if code == 27 then (-146318985 : Int) else default) else (if code == 28 then (165828183 : Int) else default)) else (if code < 33 then (if code == 29 then (-22760731 : Int) else default) else (if code < 35 then (if code == 33 then (-146318985 : Int) else default) else (if code == 35 then (-71533726 : Int) else default)))))

private def g4_11 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (-282742 : Int) else default) else (if code == 1 then (-6644437 : Int) else default)) else (if code < 3 then (if code == 2 then (-15126697 : Int) else default) else (if code < 5 then (if code == 3 then (565484 : Int) else default) else (if code == 5 then (3110162 : Int) else default)))) else (if code < 9 then (if code < 8 then (if code == 6 then (-7351292 : Int) else default) else (if code == 8 then (18095488 : Int) else default)) else (if code < 10 then (if code == 9 then (-1555081 : Int) else default) else (if code < 11 then (if code == 10 then (3251533 : Int) else default) else (if code == 11 then (141371 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (9330486 : Int) else default) else (if code == 13 then (-12016535 : Int) else default)) else (if code < 15 then (if code == 14 then (-8482260 : Int) else default) else (if code < 17 then (if code == 15 then (3392904 : Int) else default) else (if code == 17 then (424113 : Int) else default)))) else (if code < 29 then (if code < 28 then (if code == 27 then (-6361695 : Int) else default) else (if code == 28 then (7209921 : Int) else default)) else (if code < 33 then (if code == 29 then (-989597 : Int) else default) else (if code < 35 then (if code == 33 then (-6361695 : Int) else default) else (if code == 35 then (-3110162 : Int) else default)))))

private def g4_12 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (-18660972 : Int) else default) else (if code == 1 then (-438532842 : Int) else default)) else (if code < 3 then (if code == 2 then (-998362002 : Int) else default) else (if code < 5 then (if code == 3 then (37321944 : Int) else default) else (if code == 5 then (205270692 : Int) else default)))) else (if code < 9 then (if code < 8 then (if code == 6 then (-485185272 : Int) else default) else (if code == 8 then (1194302208 : Int) else default)) else (if code < 10 then (if code == 9 then (-102635346 : Int) else default) else (if code < 11 then (if code == 10 then (214601178 : Int) else default) else (if code == 11 then (9330486 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (615812076 : Int) else default) else (if code == 13 then (-793091310 : Int) else default)) else (if code < 15 then (if code == 14 then (-559829160 : Int) else default) else (if code < 17 then (if code == 15 then (223931664 : Int) else default) else (if code == 17 then (27991458 : Int) else default)))) else (if code < 29 then (if code < 28 then (if code == 27 then (-419871870 : Int) else default) else (if code == 28 then (475854786 : Int) else default)) else (if code < 33 then (if code == 29 then (-65313402 : Int) else default) else (if code < 35 then (if code == 33 then (-419871870 : Int) else default) else (if code == 35 then (-205270692 : Int) else default)))))

private def g4_13 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (24033070 : Int) else default) else (if code == 1 then (564777145 : Int) else default)) else (if code < 3 then (if code == 2 then (1285769245 : Int) else default) else (if code < 5 then (if code == 3 then (-48066140 : Int) else default) else (if code == 5 then (-264363770 : Int) else default)))) else (if code < 9 then (if code < 8 then (if code == 6 then (624859820 : Int) else default) else (if code == 8 then (-1538116480 : Int) else default)) else (if code < 10 then (if code == 9 then (132181885 : Int) else default) else (if code < 11 then (if code == 10 then (-276380305 : Int) else default) else (if code == 11 then (-12016535 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (-793091310 : Int) else default) else (if code == 13 then (1021405475 : Int) else default)) else (if code < 15 then (if code == 14 then (720992100 : Int) else default) else (if code < 17 then (if code == 15 then (-288396840 : Int) else default) else (if code == 17 then (-36049605 : Int) else default)))) else (if code < 29 then (if code < 28 then (if code == 27 then (540744075 : Int) else default) else (if code == 28 then (-612843285 : Int) else default)) else (if code < 33 then (if code == 29 then (84115745 : Int) else default) else (if code < 35 then (if code == 33 then (540744075 : Int) else default) else (if code == 35 then (264363770 : Int) else default)))))

private def g4_14 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (16964520 : Int) else default) else (if code == 1 then (398666220 : Int) else default)) else (if code < 3 then (if code == 2 then (907601820 : Int) else default) else (if code < 5 then (if code == 3 then (-33929040 : Int) else default) else (if code == 5 then (-186609720 : Int) else default)))) else (if code < 9 then (if code < 8 then (if code == 6 then (441077520 : Int) else default) else (if code == 8 then (-1085729280 : Int) else default)) else (if code < 10 then (if code == 9 then (93304860 : Int) else default) else (if code < 11 then (if code == 10 then (-195091980 : Int) else default) else (if code == 11 then (-8482260 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (-559829160 : Int) else default) else (if code == 13 then (720992100 : Int) else default)) else (if code < 15 then (if code == 14 then (508935600 : Int) else default) else (if code < 17 then (if code == 15 then (-203574240 : Int) else default) else (if code == 17 then (-25446780 : Int) else default)))) else (if code < 29 then (if code < 28 then (if code == 27 then (381701700 : Int) else default) else (if code == 28 then (-432595260 : Int) else default)) else (if code < 33 then (if code == 29 then (59375820 : Int) else default) else (if code < 35 then (if code == 33 then (381701700 : Int) else default) else (if code == 35 then (186609720 : Int) else default)))))

private def g4_15 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (-6785808 : Int) else default) else (if code == 1 then (-159466488 : Int) else default)) else (if code < 3 then (if code == 2 then (-363040728 : Int) else default) else (if code < 5 then (if code == 3 then (13571616 : Int) else default) else (if code == 5 then (74643888 : Int) else default)))) else (if code < 9 then (if code < 8 then (if code == 6 then (-176431008 : Int) else default) else (if code == 8 then (434291712 : Int) else default)) else (if code < 10 then (if code == 9 then (-37321944 : Int) else default) else (if code < 11 then (if code == 10 then (78036792 : Int) else default) else (if code == 11 then (3392904 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (223931664 : Int) else default) else (if code == 13 then (-288396840 : Int) else default)) else (if code < 15 then (if code == 14 then (-203574240 : Int) else default) else (if code < 17 then (if code == 15 then (81429696 : Int) else default) else (if code == 17 then (10178712 : Int) else default)))) else (if code < 29 then (if code < 28 then (if code == 27 then (-152680680 : Int) else default) else (if code == 28 then (173038104 : Int) else default)) else (if code < 33 then (if code == 29 then (-23750328 : Int) else default) else (if code < 35 then (if code == 33 then (-152680680 : Int) else default) else (if code == 35 then (-74643888 : Int) else default)))))

private def g4_17 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (-848226 : Int) else default) else (if code == 1 then (-19933311 : Int) else default)) else (if code < 3 then (if code == 2 then (-45380091 : Int) else default) else (if code < 5 then (if code == 3 then (1696452 : Int) else default) else (if code == 5 then (9330486 : Int) else default)))) else (if code < 9 then (if code < 8 then (if code == 6 then (-22053876 : Int) else default) else (if code == 8 then (54286464 : Int) else default)) else (if code < 10 then (if code == 9 then (-4665243 : Int) else default) else (if code < 11 then (if code == 10 then (9754599 : Int) else default) else (if code == 11 then (424113 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (27991458 : Int) else default) else (if code == 13 then (-36049605 : Int) else default)) else (if code < 15 then (if code == 14 then (-25446780 : Int) else default) else (if code < 17 then (if code == 15 then (10178712 : Int) else default) else (if code == 17 then (1272339 : Int) else default)))) else (if code < 29 then (if code < 28 then (if code == 27 then (-19085085 : Int) else default) else (if code == 28 then (21629763 : Int) else default)) else (if code < 33 then (if code == 29 then (-2968791 : Int) else default) else (if code < 35 then (if code == 33 then (-19085085 : Int) else default) else (if code == 35 then (-9330486 : Int) else default)))))

private def g4_27 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (12723390 : Int) else default) else (if code == 1 then (298999665 : Int) else default)) else (if code < 3 then (if code == 2 then (680701365 : Int) else default) else (if code < 5 then (if code == 3 then (-25446780 : Int) else default) else (if code == 5 then (-139957290 : Int) else default)))) else (if code < 9 then (if code < 8 then (if code == 6 then (330808140 : Int) else default) else (if code == 8 then (-814296960 : Int) else default)) else (if code < 10 then (if code == 9 then (69978645 : Int) else default) else (if code < 11 then (if code == 10 then (-146318985 : Int) else default) else (if code == 11 then (-6361695 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (-419871870 : Int) else default) else (if code == 13 then (540744075 : Int) else default)) else (if code < 15 then (if code == 14 then (381701700 : Int) else default) else (if code < 17 then (if code == 15 then (-152680680 : Int) else default) else (if code == 17 then (-19085085 : Int) else default)))) else (if code < 29 then (if code < 28 then (if code == 27 then (286276275 : Int) else default) else (if code == 28 then (-324446445 : Int) else default)) else (if code < 33 then (if code == 29 then (44531865 : Int) else default) else (if code < 35 then (if code == 33 then (286276275 : Int) else default) else (if code == 35 then (139957290 : Int) else default)))))

private def g4_28 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (-14419842 : Int) else default) else (if code == 1 then (-338866287 : Int) else default)) else (if code < 3 then (if code == 2 then (-771461547 : Int) else default) else (if code < 5 then (if code == 3 then (28839684 : Int) else default) else (if code == 5 then (158618262 : Int) else default)))) else (if code < 9 then (if code < 8 then (if code == 6 then (-374915892 : Int) else default) else (if code == 8 then (922869888 : Int) else default)) else (if code < 10 then (if code == 9 then (-79309131 : Int) else default) else (if code < 11 then (if code == 10 then (165828183 : Int) else default) else (if code == 11 then (7209921 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (475854786 : Int) else default) else (if code == 13 then (-612843285 : Int) else default)) else (if code < 15 then (if code == 14 then (-432595260 : Int) else default) else (if code < 17 then (if code == 15 then (173038104 : Int) else default) else (if code == 17 then (21629763 : Int) else default)))) else (if code < 29 then (if code < 28 then (if code == 27 then (-324446445 : Int) else default) else (if code == 28 then (367705971 : Int) else default)) else (if code < 33 then (if code == 29 then (-50469447 : Int) else default) else (if code < 35 then (if code == 33 then (-324446445 : Int) else default) else (if code == 35 then (-158618262 : Int) else default)))))

private def g4_29 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (1979194 : Int) else default) else (if code == 1 then (46511059 : Int) else default)) else (if code < 3 then (if code == 2 then (105886879 : Int) else default) else (if code < 5 then (if code == 3 then (-3958388 : Int) else default) else (if code == 5 then (-21771134 : Int) else default)))) else (if code < 9 then (if code < 8 then (if code == 6 then (51459044 : Int) else default) else (if code == 8 then (-126668416 : Int) else default)) else (if code < 10 then (if code == 9 then (10885567 : Int) else default) else (if code < 11 then (if code == 10 then (-22760731 : Int) else default) else (if code == 11 then (-989597 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (-65313402 : Int) else default) else (if code == 13 then (84115745 : Int) else default)) else (if code < 15 then (if code == 14 then (59375820 : Int) else default) else (if code < 17 then (if code == 15 then (-23750328 : Int) else default) else (if code == 17 then (-2968791 : Int) else default)))) else (if code < 29 then (if code < 28 then (if code == 27 then (44531865 : Int) else default) else (if code == 28 then (-50469447 : Int) else default)) else (if code < 33 then (if code == 29 then (6927179 : Int) else default) else (if code < 35 then (if code == 33 then (44531865 : Int) else default) else (if code == 35 then (21771134 : Int) else default)))))

private def g4_33 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (12723390 : Int) else default) else (if code == 1 then (298999665 : Int) else default)) else (if code < 3 then (if code == 2 then (680701365 : Int) else default) else (if code < 5 then (if code == 3 then (-25446780 : Int) else default) else (if code == 5 then (-139957290 : Int) else default)))) else (if code < 9 then (if code < 8 then (if code == 6 then (330808140 : Int) else default) else (if code == 8 then (-814296960 : Int) else default)) else (if code < 10 then (if code == 9 then (69978645 : Int) else default) else (if code < 11 then (if code == 10 then (-146318985 : Int) else default) else (if code == 11 then (-6361695 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (-419871870 : Int) else default) else (if code == 13 then (540744075 : Int) else default)) else (if code < 15 then (if code == 14 then (381701700 : Int) else default) else (if code < 17 then (if code == 15 then (-152680680 : Int) else default) else (if code == 17 then (-19085085 : Int) else default)))) else (if code < 29 then (if code < 28 then (if code == 27 then (286276275 : Int) else default) else (if code == 28 then (-324446445 : Int) else default)) else (if code < 33 then (if code == 29 then (44531865 : Int) else default) else (if code < 35 then (if code == 33 then (286276275 : Int) else default) else (if code == 35 then (139957290 : Int) else default)))))

private def g4_35 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (6220324 : Int) else default) else (if code == 1 then (146177614 : Int) else default)) else (if code < 3 then (if code == 2 then (332787334 : Int) else default) else (if code < 5 then (if code == 3 then (-12440648 : Int) else default) else (if code == 5 then (-68423564 : Int) else default)))) else (if code < 9 then (if code < 8 then (if code == 6 then (161728424 : Int) else default) else (if code == 8 then (-398100736 : Int) else default)) else (if code < 10 then (if code == 9 then (34211782 : Int) else default) else (if code < 11 then (if code == 10 then (-71533726 : Int) else default) else (if code == 11 then (-3110162 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (-205270692 : Int) else default) else (if code == 13 then (264363770 : Int) else default)) else (if code < 15 then (if code == 14 then (186609720 : Int) else default) else (if code < 17 then (if code == 15 then (-74643888 : Int) else default) else (if code == 17 then (-9330486 : Int) else default)))) else (if code < 29 then (if code < 28 then (if code == 27 then (139957290 : Int) else default) else (if code == 28 then (-158618262 : Int) else default)) else (if code < 33 then (if code == 29 then (21771134 : Int) else default) else (if code < 35 then (if code == 33 then (139957290 : Int) else default) else (if code == 35 then (68423564 : Int) else default)))))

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
  | 11 => g4_11 y
  | 12 => g4_12 y
  | 13 => g4_13 y
  | 14 => g4_14 y
  | 15 => g4_15 y
  | 17 => g4_17 y
  | 27 => g4_27 y
  | 28 => g4_28 y
  | 29 => g4_29 y
  | 33 => g4_33 y
  | 35 => g4_35 y
  | _ => 0

private def g9_0 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (19574673 : Int) else default) else (if code == 1 then (4817317 : Int) else default)) else (if code < 4 then (if code == 3 then (-25526326 : Int) else default) else (if code < 6 then (if code == 4 then (-7261906 : Int) else default) else (if code == 6 then (-8774354 : Int) else default)))) else (if code < 10 then (if code < 9 then (if code == 7 then (12587611 : Int) else default) else (if code == 9 then (11367487 : Int) else default)) else (if code < 11 then (if code == 10 then (-3961801 : Int) else default) else (if code < 12 then (if code == 11 then (-32680200 : Int) else default) else (if code == 12 then (10562011 : Int) else default))))) else (if code < 27 then (if code < 15 then (if code < 14 then (if code == 13 then (-2021624 : Int) else default) else (if code == 14 then (18633792 : Int) else default)) else (if code < 16 then (if code == 15 then (13504 : Int) else default) else (if code < 17 then (if code == 16 then (-1044572 : Int) else default) else (if code == 17 then (-4285897 : Int) else default)))) else (if code < 33 then (if code < 28 then (if code == 27 then (15563620 : Int) else default) else (if code < 29 then (if code == 28 then (-16207048 : Int) else default) else (if code == 29 then (-18237777 : Int) else default))) else (if code < 34 then (if code == 33 then (7319898 : Int) else default) else (if code < 35 then (if code == 34 then (8509038 : Int) else default) else (if code == 35 then (-2642808 : Int) else default)))))

private def g9_1 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (4817317 : Int) else default) else (if code == 1 then (2161209 : Int) else default)) else (if code < 4 then (if code == 3 then (-3859102 : Int) else default) else (if code < 6 then (if code == 4 then (-4715258 : Int) else default) else (if code == 6 then (-556026 : Int) else default)))) else (if code < 10 then (if code < 9 then (if code == 7 then (2412319 : Int) else default) else (if code == 9 then (2701579 : Int) else default)) else (if code < 11 then (if code == 10 then (-1447797 : Int) else default) else (if code < 12 then (if code == 11 then (-8871448 : Int) else default) else (if code == 12 then (7982719 : Int) else default))))) else (if code < 27 then (if code < 15 then (if code < 14 then (if code == 13 then (-572696 : Int) else default) else (if code == 14 then (1194152 : Int) else default)) else (if code < 16 then (if code == 15 then (-37136 : Int) else default) else (if code < 17 then (if code == 16 then (-193508 : Int) else default) else (if code == 17 then (-556533 : Int) else default)))) else (if code < 33 then (if code < 28 then (if code == 27 then (6571044 : Int) else default) else (if code < 29 then (if code == 28 then (-1735536 : Int) else default) else (if code == 29 then (-8493781 : Int) else default))) else (if code < 34 then (if code == 33 then (-1576382 : Int) else default) else (if code < 35 then (if code == 34 then (4351726 : Int) else default) else (if code == 35 then (1135560 : Int) else default)))))

private def g9_3 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-25526326 : Int) else default) else (if code == 1 then (-3859102 : Int) else default)) else (if code < 4 then (if code == 3 then (39310868 : Int) else default) else (if code < 6 then (if code == 4 then (2193516 : Int) else default) else (if code == 6 then (15427436 : Int) else default)))) else (if code < 10 then (if code < 9 then (if code == 7 then (-18119354 : Int) else default) else (if code == 9 then (-15061610 : Int) else default)) else (if code < 11 then (if code == 10 then (3991678 : Int) else default) else (if code < 12 then (if code == 11 then (40559104 : Int) else default) else (if code == 12 then (-395354 : Int) else default))))) else (if code < 27 then (if code < 15 then (if code < 14 then (if code == 13 then (2452528 : Int) else default) else (if code == 14 then (-32731016 : Int) else default)) else (if code < 16 then (if code == 15 then (-118160 : Int) else default) else (if code < 17 then (if code == 16 then (1521664 : Int) else default) else (if code == 17 then (6827518 : Int) else default)))) else (if code < 33 then (if code < 28 then (if code == 27 then (-13485352 : Int) else default) else (if code < 29 then (if code == 28 then (26733688 : Int) else default) else (if code == 29 then (13828486 : Int) else default))) else (if code < 34 then (if code == 33 then (-17937628 : Int) else default) else (if code < 35 then (if code == 34 then (-5487580 : Int) else default) else (if code == 35 then (7887888 : Int) else default)))))

private def g9_4 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-7261906 : Int) else default) else (if code == 1 then (-4715258 : Int) else default)) else (if code < 4 then (if code == 3 then (2193516 : Int) else default) else (if code < 6 then (if code == 4 then (11485420 : Int) else default) else (if code == 6 then (-1559444 : Int) else default)))) else (if code < 10 then (if code < 9 then (if code == 7 then (-2610894 : Int) else default) else (if code == 9 then (-3929526 : Int) else default)) else (if code < 11 then (if code == 10 then (2889146 : Int) else default) else (if code < 12 then (if code == 11 then (14610712 : Int) else default) else (if code == 12 then (-20081694 : Int) else default))))) else (if code < 27 then (if code < 15 then (if code < 14 then (if code == 13 then (973368 : Int) else default) else (if code == 14 then (3272800 : Int) else default)) else (if code < 16 then (if code == 15 then (116472 : Int) else default) else (if code < 17 then (if code == 16 then (195504 : Int) else default) else (if code == 17 then (93818 : Int) else default)))) else (if code < 33 then (if code < 28 then (if code == 27 then (-14002496 : Int) else default) else (if code < 29 then (if code == 28 then (-752008 : Int) else default) else (if code == 29 then (18792634 : Int) else default))) else (if code < 34 then (if code == 33 then (7424636 : Int) else default) else (if code < 35 then (if code == 34 then (-9933844 : Int) else default) else (if code == 35 then (-4384344 : Int) else default)))))

private def g9_6 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-8774354 : Int) else default) else (if code == 1 then (-556026 : Int) else default)) else (if code < 4 then (if code == 3 then (15427436 : Int) else default) else (if code < 6 then (if code == 4 then (-1559444 : Int) else default) else (if code == 6 then (6569964 : Int) else default)))) else (if code < 10 then (if code < 9 then (if code == 7 then (-6770126 : Int) else default) else (if code == 9 then (-5252918 : Int) else default)) else (if code < 11 then (if code == 10 then (998586 : Int) else default) else (if code < 12 then (if code == 11 then (13287320 : Int) else default) else (if code == 12 then (4117474 : Int) else default))))) else (if code < 27 then (if code < 15 then (if code < 14 then (if code == 13 then (784312 : Int) else default) else (if code == 14 then (-13931296 : Int) else default)) else (if code < 16 then (if code == 15 then (-72584 : Int) else default) else (if code < 17 then (if code == 16 then (573616 : Int) else default) else (if code == 17 then (2740602 : Int) else default)))) else (if code < 33 then (if code < 28 then (if code == 27 then (-2470080 : Int) else default) else (if code < 29 then (if code == 28 then (10969464 : Int) else default) else (if code == 29 then (1588538 : Int) else default))) else (if code < 34 then (if code == 33 then (-8834180 : Int) else default) else (if code < 35 then (if code == 34 then (-102932 : Int) else default) else (if code == 35 then (4123176 : Int) else default)))))

private def g9_7 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (12587611 : Int) else default) else (if code == 1 then (2412319 : Int) else default)) else (if code < 4 then (if code == 3 then (-18119354 : Int) else default) else (if code < 6 then (if code == 4 then (-2610894 : Int) else default) else (if code == 6 then (-6770126 : Int) else default)))) else (if code < 10 then (if code < 9 then (if code == 7 then (8576909 : Int) else default) else (if code == 9 then (7377197 : Int) else default)) else (if code < 11 then (if code == 10 then (-2215279 : Int) else default) else (if code < 12 then (if code == 11 then (-20433160 : Int) else default) else (if code == 12 then (3006509 : Int) else default))))) else (if code < 27 then (if code < 15 then (if code < 14 then (if code == 13 then (-1248208 : Int) else default) else (if code == 14 then (14368604 : Int) else default)) else (if code < 16 then (if code == 15 then (37136 : Int) else default) else (if code < 17 then (if code == 16 then (-716944 : Int) else default) else (if code == 17 then (-3106543 : Int) else default)))) else (if code < 33 then (if code < 28 then (if code == 27 then (8081260 : Int) else default) else (if code < 29 then (if code == 28 then (-12006316 : Int) else default) else (if code == 29 then (-8911147 : Int) else default))) else (if code < 34 then (if code == 33 then (7081630 : Int) else default) else (if code < 35 then (if code == 34 then (3884878 : Int) else default) else (if code == 35 then (-2956464 : Int) else default)))))

private def g9_9 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (11367487 : Int) else default) else (if code == 1 then (2701579 : Int) else default)) else (if code < 4 then (if code == 3 then (-15061610 : Int) else default) else (if code < 6 then (if code == 4 then (-3929526 : Int) else default) else (if code == 6 then (-5252918 : Int) else default)))) else (if code < 10 then (if code < 9 then (if code == 7 then (7377197 : Int) else default) else (if code == 9 then (6610841 : Int) else default)) else (if code < 11 then (if code == 10 then (-2254255 : Int) else default) else (if code < 12 then (if code == 11 then (-18896608 : Int) else default) else (if code == 12 then (5604797 : Int) else default))))) else (if code < 27 then (if code < 15 then (if code < 14 then (if code == 13 then (-1166416 : Int) else default) else (if code == 14 then (11154032 : Int) else default)) else (if code < 16 then (if code == 15 then (11816 : Int) else default) else (if code < 17 then (if code == 16 then (-612748 : Int) else default) else (if code == 17 then (-2537839 : Int) else default)))) else (if code < 33 then (if code < 28 then (if code == 27 then (8768884 : Int) else default) else (if code < 29 then (if code == 28 then (-9633136 : Int) else default) else (if code == 29 then (-10197703 : Int) else default))) else (if code < 34 then (if code == 33 then (4582774 : Int) else default) else (if code < 35 then (if code == 34 then (4719514 : Int) else default) else (if code == 35 then (-1709952 : Int) else default)))))

private def g9_10 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-3961801 : Int) else default) else (if code == 1 then (-1447797 : Int) else default)) else (if code < 4 then (if code == 3 then (3991678 : Int) else default) else (if code < 6 then (if code == 4 then (2889146 : Int) else default) else (if code == 6 then (998586 : Int) else default)))) else (if code < 10 then (if code < 9 then (if code == 7 then (-2215279 : Int) else default) else (if code == 9 then (-2254255 : Int) else default)) else (if code < 11 then (if code == 10 then (1031013 : Int) else default) else (if code < 12 then (if code == 11 then (7015864 : Int) else default) else (if code == 12 then (-4747279 : Int) else default))))) else (if code < 27 then (if code < 15 then (if code < 14 then (if code == 13 then (445328 : Int) else default) else (if code == 14 then (-2126996 : Int) else default)) else (if code < 16 then (if code == 15 then (16880 : Int) else default) else (if code < 17 then (if code == 16 then (180464 : Int) else default) else (if code == 17 then (625893 : Int) else default)))) else (if code < 33 then (if code < 28 then (if code == 27 then (-4478532 : Int) else default) else (if code < 29 then (if code == 28 then (2188068 : Int) else default) else (if code == 29 then (5632921 : Int) else default))) else (if code < 34 then (if code == 33 then (155702 : Int) else default) else (if code < 35 then (if code == 34 then (-2816410 : Int) else default) else (if code == 35 then (-331152 : Int) else default)))))

private def g9_11 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-32680200 : Int) else default) else (if code == 1 then (-8871448 : Int) else default)) else (if code < 4 then (if code == 3 then (40559104 : Int) else default) else (if code < 6 then (if code == 4 then (14610712 : Int) else default) else (if code == 6 then (13287320 : Int) else default)))) else (if code < 10 then (if code < 9 then (if code == 7 then (-20433160 : Int) else default) else (if code == 9 then (-18896608 : Int) else default)) else (if code < 11 then (if code == 10 then (7015864 : Int) else default) else (if code < 12 then (if code == 11 then (55264344 : Int) else default) else (if code == 12 then (-22205560 : Int) else default))))) else (if code < 27 then (if code < 15 then (if code < 14 then (if code == 13 then (3439400 : Int) else default) else (if code == 14 then (-28229352 : Int) else default)) else (if code < 16 then (if code == 15 then (11816 : Int) else default) else (if code < 17 then (if code == 16 then (1690160 : Int) else default) else (if code == 17 then (6732280 : Int) else default)))) else (if code < 33 then (if code < 28 then (if code == 27 then (-28311592 : Int) else default) else (if code < 29 then (if code == 28 then (25144432 : Int) else default) else (if code == 29 then (33849984 : Int) else default))) else (if code < 34 then (if code == 33 then (-9351648 : Int) else default) else (if code < 35 then (if code == 34 then (-16123632 : Int) else default) else (if code == 35 then (2895864 : Int) else default)))))

private def g9_12 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (10562011 : Int) else default) else (if code == 1 then (7982719 : Int) else default)) else (if code < 4 then (if code == 3 then (-395354 : Int) else default) else (if code < 6 then (if code == 4 then (-20081694 : Int) else default) else (if code == 6 then (4117474 : Int) else default)))) else (if code < 10 then (if code < 9 then (if code == 7 then (3006509 : Int) else default) else (if code == 9 then (5604797 : Int) else default)) else (if code < 11 then (if code == 10 then (-4747279 : Int) else default) else (if code < 12 then (if code == 11 then (-22205560 : Int) else default) else (if code == 12 then (35416109 : Int) else default))))) else (if code < 27 then (if code < 15 then (if code < 14 then (if code == 13 then (-1501408 : Int) else default) else (if code == 14 then (-8672596 : Int) else default)) else (if code < 16 then (if code == 15 then (-216064 : Int) else default) else (if code < 17 then (if code == 16 then (-210544 : Int) else default) else (if code == 17 then (438257 : Int) else default)))) else (if code < 33 then (if code < 28 then (if code == 27 then (23526460 : Int) else default) else (if code < 29 then (if code == 28 then (3692084 : Int) else default) else (if code == 29 then (-31952347 : Int) else default))) else (if code < 34 then (if code == 33 then (-14693570 : Int) else default) else (if code < 35 then (if code == 34 then (17051278 : Int) else default) else (if code == 35 then (8437536 : Int) else default)))))

private def g9_13 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-2021624 : Int) else default) else (if code == 1 then (-572696 : Int) else default)) else (if code < 4 then (if code == 3 then (2452528 : Int) else default) else (if code < 6 then (if code == 4 then (973368 : Int) else default) else (if code == 6 then (784312 : Int) else default)))) else (if code < 10 then (if code < 9 then (if code == 7 then (-1248208 : Int) else default) else (if code == 9 then (-1166416 : Int) else default)) else (if code < 11 then (if code == 10 then (445328 : Int) else default) else (if code < 12 then (if code == 11 then (3439400 : Int) else default) else (if code == 12 then (-1501408 : Int) else default))))) else (if code < 27 then (if code < 15 then (if code < 14 then (if code == 13 then (215912 : Int) else default) else (if code == 14 then (-1667296 : Int) else default)) else (if code < 16 then (if code == 15 then (1688 : Int) else default) else (if code < 17 then (if code == 16 then (103736 : Int) else default) else (if code == 17 then (404816 : Int) else default)))) else (if code < 33 then (if code < 28 then (if code == 27 then (-1816760 : Int) else default) else (if code < 29 then (if code == 28 then (1502024 : Int) else default) else (if code == 29 then (2188736 : Int) else default))) else (if code < 34 then (if code == 33 then (-497504 : Int) else default) else (if code < 35 then (if code == 34 then (-1051784 : Int) else default) else (if code == 35 then (138264 : Int) else default)))))

private def g9_14 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (18633792 : Int) else default) else (if code == 1 then (1194152 : Int) else default)) else (if code < 4 then (if code == 3 then (-32731016 : Int) else default) else (if code < 6 then (if code == 4 then (3272800 : Int) else default) else (if code == 6 then (-13931296 : Int) else default)))) else (if code < 10 then (if code < 9 then (if code == 7 then (14368604 : Int) else default) else (if code == 9 then (11154032 : Int) else default)) else (if code < 11 then (if code == 10 then (-2126996 : Int) else default) else (if code < 12 then (if code == 11 then (-28229352 : Int) else default) else (if code == 12 then (-8672596 : Int) else default))))) else (if code < 27 then (if code < 15 then (if code < 14 then (if code == 13 then (-1667296 : Int) else default) else (if code == 14 then (29541084 : Int) else default)) else (if code < 16 then (if code == 15 then (153608 : Int) else default) else (if code < 17 then (if code == 16 then (-1217668 : Int) else default) else (if code == 17 then (-5813588 : Int) else default)))) else (if code < 33 then (if code < 28 then (if code == 27 then (5282216 : Int) else default) else (if code < 29 then (if code == 28 then (-23265548 : Int) else default) else (if code == 29 then (-3426600 : Int) else default))) else (if code < 34 then (if code == 33 then (18715536 : Int) else default) else (if code < 35 then (if code == 34 then (248988 : Int) else default) else (if code == 35 then (-8733264 : Int) else default)))))

private def g9_15 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (13504 : Int) else default) else (if code == 1 then (-37136 : Int) else default)) else (if code < 4 then (if code == 3 then (-118160 : Int) else default) else (if code < 6 then (if code == 4 then (116472 : Int) else default) else (if code == 6 then (-72584 : Int) else default)))) else (if code < 10 then (if code < 9 then (if code == 7 then (37136 : Int) else default) else (if code == 9 then (11816 : Int) else default)) else (if code < 11 then (if code == 10 then (16880 : Int) else default) else (if code < 12 then (if code == 11 then (11816 : Int) else default) else (if code == 12 then (-216064 : Int) else default))))) else (if code < 27 then (if code < 15 then (if code < 14 then (if code == 13 then (1688 : Int) else default) else (if code == 14 then (153608 : Int) else default)) else (if code < 16 then (if code == 15 then (1688 : Int) else default) else (if code < 17 then (if code == 16 then (-3376 : Int) else default) else (if code == 17 then (-23632 : Int) else default)))) else (if code < 33 then (if code < 28 then (if code == 27 then (-102968 : Int) else default) else (if code < 29 then (if code == 28 then (-104656 : Int) else default) else (if code == 29 then (153608 : Int) else default))) else (if code < 34 then (if code == 33 then (145168 : Int) else default) else (if code < 35 then (if code == 34 then (-87776 : Int) else default) else (if code == 35 then (-75960 : Int) else default)))))

private def g9_16 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-1044572 : Int) else default) else (if code == 1 then (-193508 : Int) else default)) else (if code < 4 then (if code == 3 then (1521664 : Int) else default) else (if code < 6 then (if code == 4 then (195504 : Int) else default) else (if code == 6 then (573616 : Int) else default)))) else (if code < 10 then (if code < 9 then (if code == 7 then (-716944 : Int) else default) else (if code == 9 then (-612748 : Int) else default)) else (if code < 11 then (if code == 10 then (180464 : Int) else default) else (if code < 12 then (if code == 11 then (1690160 : Int) else default) else (if code == 12 then (-210544 : Int) else default))))) else (if code < 27 then (if code < 15 then (if code < 14 then (if code == 13 then (103736 : Int) else default) else (if code == 14 then (-1217668 : Int) else default)) else (if code < 16 then (if code == 15 then (-3376 : Int) else default) else (if code < 17 then (if code == 16 then (60308 : Int) else default) else (if code == 17 then (261488 : Int) else default)))) else (if code < 33 then (if code < 28 then (if code == 27 then (-650960 : Int) else default) else (if code < 29 then (if code == 28 then (1012652 : Int) else default) else (if code == 29 then (710348 : Int) else default))) else (if code < 34 then (if code == 33 then (-611672 : Int) else default) else (if code < 35 then (if code == 34 then (-306452 : Int) else default) else (if code == 35 then (259032 : Int) else default)))))

private def g9_17 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-4285897 : Int) else default) else (if code == 1 then (-556533 : Int) else default)) else (if code < 4 then (if code == 3 then (6827518 : Int) else default) else (if code < 6 then (if code == 4 then (93818 : Int) else default) else (if code == 6 then (2740602 : Int) else default)))) else (if code < 10 then (if code < 9 then (if code == 7 then (-3106543 : Int) else default) else (if code == 9 then (-2537839 : Int) else default)) else (if code < 11 then (if code == 10 then (625893 : Int) else default) else (if code < 12 then (if code == 11 then (6732280 : Int) else default) else (if code == 12 then (438257 : Int) else default))))) else (if code < 27 then (if code < 15 then (if code < 14 then (if code == 13 then (404816 : Int) else default) else (if code == 14 then (-5813588 : Int) else default)) else (if code < 16 then (if code == 15 then (-23632 : Int) else default) else (if code < 17 then (if code == 16 then (261488 : Int) else default) else (if code == 17 then (1193061 : Int) else default)))) else (if code < 33 then (if code < 28 then (if code == 27 then (-2007300 : Int) else default) else (if code < 29 then (if code == 28 then (4699812 : Int) else default) else (if code == 29 then (1946329 : Int) else default))) else (if code < 34 then (if code == 33 then (-3328330 : Int) else default) else (if code < 35 then (if code == 34 then (-709786 : Int) else default) else (if code == 35 then (1491888 : Int) else default)))))

private def g9_27 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (15563620 : Int) else default) else (if code == 1 then (6571044 : Int) else default)) else (if code < 4 then (if code == 3 then (-13485352 : Int) else default) else (if code < 6 then (if code == 4 then (-14002496 : Int) else default) else (if code == 6 then (-2470080 : Int) else default)))) else (if code < 10 then (if code < 9 then (if code == 7 then (8081260 : Int) else default) else (if code == 9 then (8768884 : Int) else default)) else (if code < 11 then (if code == 10 then (-4478532 : Int) else default) else (if code < 12 then (if code == 11 then (-28311592 : Int) else default) else (if code == 12 then (23526460 : Int) else default))))) else (if code < 27 then (if code < 15 then (if code < 14 then (if code == 13 then (-1816760 : Int) else default) else (if code == 14 then (5282216 : Int) else default)) else (if code < 16 then (if code == 15 then (-102968 : Int) else default) else (if code < 17 then (if code == 16 then (-650960 : Int) else default) else (if code == 17 then (-2007300 : Int) else default)))) else (if code < 33 then (if code < 28 then (if code == 27 then (20076456 : Int) else default) else (if code < 29 then (if code == 28 then (-6554496 : Int) else default) else (if code == 29 then (-25757452 : Int) else default))) else (if code < 34 then (if code == 33 then (-3671336 : Int) else default) else (if code < 35 then (if code == 34 then (13108936 : Int) else default) else (if code == 35 then (2919768 : Int) else default)))))

private def g9_28 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-16207048 : Int) else default) else (if code == 1 then (-1735536 : Int) else default)) else (if code < 4 then (if code == 3 then (26733688 : Int) else default) else (if code < 6 then (if code == 4 then (-752008 : Int) else default) else (if code == 6 then (10969464 : Int) else default)))) else (if code < 10 then (if code < 9 then (if code == 7 then (-12006316 : Int) else default) else (if code == 9 then (-9633136 : Int) else default)) else (if code < 11 then (if code == 10 then (2188068 : Int) else default) else (if code < 12 then (if code == 11 then (25144432 : Int) else default) else (if code == 12 then (3692084 : Int) else default))))) else (if code < 27 then (if code < 15 then (if code < 14 then (if code == 13 then (1502024 : Int) else default) else (if code == 14 then (-23265548 : Int) else default)) else (if code < 16 then (if code == 15 then (-104656 : Int) else default) else (if code < 17 then (if code == 16 then (1012652 : Int) else default) else (if code == 17 then (4699812 : Int) else default)))) else (if code < 33 then (if code < 28 then (if code == 27 then (-6554496 : Int) else default) else (if code < 29 then (if code == 28 then (18623844 : Int) else default) else (if code == 29 then (5846104 : Int) else default))) else (if code < 34 then (if code == 33 then (-13862992 : Int) else default) else (if code < 35 then (if code == 34 then (-1830484 : Int) else default) else (if code == 35 then (6316200 : Int) else default)))))

private def g9_29 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-18237777 : Int) else default) else (if code == 1 then (-8493781 : Int) else default)) else (if code < 4 then (if code == 3 then (13828486 : Int) else default) else (if code < 6 then (if code == 4 then (18792634 : Int) else default) else (if code == 6 then (1588538 : Int) else default)))) else (if code < 10 then (if code < 9 then (if code == 7 then (-8911147 : Int) else default) else (if code == 9 then (-10197703 : Int) else default)) else (if code < 11 then (if code == 10 then (5632921 : Int) else default) else (if code < 12 then (if code == 11 then (33849984 : Int) else default) else (if code == 12 then (-31952347 : Int) else default))))) else (if code < 27 then (if code < 15 then (if code < 14 then (if code == 13 then (2188736 : Int) else default) else (if code == 14 then (-3426600 : Int) else default)) else (if code < 16 then (if code == 15 then (153608 : Int) else default) else (if code < 17 then (if code == 16 then (710348 : Int) else default) else (if code == 17 then (1946329 : Int) else default)))) else (if code < 33 then (if code < 28 then (if code == 27 then (-25757452 : Int) else default) else (if code < 29 then (if code == 28 then (5846104 : Int) else default) else (if code == 29 then (33444969 : Int) else default))) else (if code < 34 then (if code == 33 then (7051734 : Int) else default) else (if code < 35 then (if code == 34 then (-17198862 : Int) else default) else (if code == 35 then (-4877232 : Int) else default)))))

private def g9_33 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (7319898 : Int) else default) else (if code == 1 then (-1576382 : Int) else default)) else (if code < 4 then (if code == 3 then (-17937628 : Int) else default) else (if code < 6 then (if code == 4 then (7424636 : Int) else default) else (if code == 6 then (-8834180 : Int) else default)))) else (if code < 10 then (if code < 9 then (if code == 7 then (7081630 : Int) else default) else (if code == 9 then (4582774 : Int) else default)) else (if code < 11 then (if code == 10 then (155702 : Int) else default) else (if code < 12 then (if code == 11 then (-9351648 : Int) else default) else (if code == 12 then (-14693570 : Int) else default))))) else (if code < 27 then (if code < 15 then (if code < 14 then (if code == 13 then (-497504 : Int) else default) else (if code == 14 then (18715536 : Int) else default)) else (if code < 16 then (if code == 15 then (145168 : Int) else default) else (if code < 17 then (if code == 16 then (-611672 : Int) else default) else (if code == 17 then (-3328330 : Int) else default)))) else (if code < 33 then (if code < 28 then (if code == 27 then (-3671336 : Int) else default) else (if code < 29 then (if code == 28 then (-13862992 : Int) else default) else (if code == 29 then (7051734 : Int) else default))) else (if code < 34 then (if code == 33 then (14433732 : Int) else default) else (if code < 35 then (if code == 34 then (-4635444 : Int) else default) else (if code == 35 then (-7175232 : Int) else default)))))

private def g9_34 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (8509038 : Int) else default) else (if code == 1 then (4351726 : Int) else default)) else (if code < 4 then (if code == 3 then (-5487580 : Int) else default) else (if code < 6 then (if code == 4 then (-9933844 : Int) else default) else (if code == 6 then (-102932 : Int) else default)))) else (if code < 10 then (if code < 9 then (if code == 7 then (3884878 : Int) else default) else (if code == 9 then (4719514 : Int) else default)) else (if code < 11 then (if code == 10 then (-2816410 : Int) else default) else (if code < 12 then (if code == 11 then (-16123632 : Int) else default) else (if code == 12 then (17051278 : Int) else default))))) else (if code < 27 then (if code < 15 then (if code < 14 then (if code == 13 then (-1051784 : Int) else default) else (if code == 14 then (248988 : Int) else default)) else (if code < 16 then (if code == 15 then (-87776 : Int) else default) else (if code < 17 then (if code == 16 then (-306452 : Int) else default) else (if code == 17 then (-709786 : Int) else default)))) else (if code < 33 then (if code < 28 then (if code == 27 then (13108936 : Int) else default) else (if code < 29 then (if code == 28 then (-1830484 : Int) else default) else (if code == 29 then (-17198862 : Int) else default))) else (if code < 34 then (if code == 33 then (-4635444 : Int) else default) else (if code < 35 then (if code == 34 then (8923656 : Int) else default) else (if code == 35 then (2985912 : Int) else default)))))

private def g9_35 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-2642808 : Int) else default) else (if code == 1 then (1135560 : Int) else default)) else (if code < 4 then (if code == 3 then (7887888 : Int) else default) else (if code < 6 then (if code == 4 then (-4384344 : Int) else default) else (if code == 6 then (4123176 : Int) else default)))) else (if code < 10 then (if code < 9 then (if code == 7 then (-2956464 : Int) else default) else (if code == 9 then (-1709952 : Int) else default)) else (if code < 11 then (if code == 10 then (-331152 : Int) else default) else (if code < 12 then (if code == 11 then (2895864 : Int) else default) else (if code == 12 then (8437536 : Int) else default))))) else (if code < 27 then (if code < 15 then (if code < 14 then (if code == 13 then (138264 : Int) else default) else (if code == 14 then (-8733264 : Int) else default)) else (if code < 16 then (if code == 15 then (-75960 : Int) else default) else (if code < 17 then (if code == 16 then (259032 : Int) else default) else (if code == 17 then (1491888 : Int) else default)))) else (if code < 33 then (if code < 28 then (if code == 27 then (2919768 : Int) else default) else (if code < 29 then (if code == 28 then (6316200 : Int) else default) else (if code == 29 then (-4877232 : Int) else default))) else (if code < 34 then (if code == 33 then (-7175232 : Int) else default) else (if code < 35 then (if code == 34 then (2985912 : Int) else default) else (if code == 35 then (3632424 : Int) else default)))))

private def pair9 (x y : Nat) : Int := match x with
  | 0 => g9_0 y
  | 1 => g9_1 y
  | 3 => g9_3 y
  | 4 => g9_4 y
  | 6 => g9_6 y
  | 7 => g9_7 y
  | 9 => g9_9 y
  | 10 => g9_10 y
  | 11 => g9_11 y
  | 12 => g9_12 y
  | 13 => g9_13 y
  | 14 => g9_14 y
  | 15 => g9_15 y
  | 16 => g9_16 y
  | 17 => g9_17 y
  | 27 => g9_27 y
  | 28 => g9_28 y
  | 29 => g9_29 y
  | 33 => g9_33 y
  | 34 => g9_34 y
  | 35 => g9_35 y
  | _ => 0

private def g11_0 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (4126140 : Int) else default) else (if code == 1 then (5501520 : Int) else default)) else (if code < 4 then (if code == 3 then (3056400 : Int) else default) else (if code == 4 then (-11614320 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-1069740 : Int) else default) else (if code == 7 then (4126140 : Int) else default)) else (if code < 11 then (if code == 9 then (2292300 : Int) else default) else (if code < 12 then (if code == 11 then (-15587640 : Int) else default) else (if code == 12 then (19560960 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 16 then (if code == 13 then (-6571260 : Int) else default) else (if code == 16 then (611280 : Int) else default)) else (if code < 27 then (if code == 17 then (3056400 : Int) else default) else (if code == 27 then (4737420 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (5807160 : Int) else default) else (if code == 29 then (-18644040 : Int) else default)) else (if code < 34 then (if code == 33 then (-916920 : Int) else default) else (if code < 35 then (if code == 34 then (6112800 : Int) else default) else (if code == 35 then (7793820 : Int) else default)))))

private def g11_1 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (5501520 : Int) else default) else (if code == 1 then (7335360 : Int) else default)) else (if code < 4 then (if code == 3 then (4075200 : Int) else default) else (if code == 4 then (-15485760 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-1426320 : Int) else default) else (if code == 7 then (5501520 : Int) else default)) else (if code < 11 then (if code == 9 then (3056400 : Int) else default) else (if code < 12 then (if code == 11 then (-20783520 : Int) else default) else (if code == 12 then (26081280 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 16 then (if code == 13 then (-8761680 : Int) else default) else (if code == 16 then (815040 : Int) else default)) else (if code < 27 then (if code == 17 then (4075200 : Int) else default) else (if code == 27 then (6316560 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (7742880 : Int) else default) else (if code == 29 then (-24858720 : Int) else default)) else (if code < 34 then (if code == 33 then (-1222560 : Int) else default) else (if code < 35 then (if code == 34 then (8150400 : Int) else default) else (if code == 35 then (10391760 : Int) else default)))))

private def g11_3 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (3056400 : Int) else default) else (if code == 1 then (4075200 : Int) else default)) else (if code < 4 then (if code == 3 then (2264000 : Int) else default) else (if code == 4 then (-8603200 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-792400 : Int) else default) else (if code == 7 then (3056400 : Int) else default)) else (if code < 11 then (if code == 9 then (1698000 : Int) else default) else (if code < 12 then (if code == 11 then (-11546400 : Int) else default) else (if code == 12 then (14489600 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 16 then (if code == 13 then (-4867600 : Int) else default) else (if code == 16 then (452800 : Int) else default)) else (if code < 27 then (if code == 17 then (2264000 : Int) else default) else (if code == 27 then (3509200 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (4301600 : Int) else default) else (if code == 29 then (-13810400 : Int) else default)) else (if code < 34 then (if code == 33 then (-679200 : Int) else default) else (if code < 35 then (if code == 34 then (4528000 : Int) else default) else (if code == 35 then (5773200 : Int) else default)))))

private def g11_4 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-11614320 : Int) else default) else (if code == 1 then (-15485760 : Int) else default)) else (if code < 4 then (if code == 3 then (-8603200 : Int) else default) else (if code == 4 then (32692160 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (3011120 : Int) else default) else (if code == 7 then (-11614320 : Int) else default)) else (if code < 11 then (if code == 9 then (-6452400 : Int) else default) else (if code < 12 then (if code == 11 then (43876320 : Int) else default) else (if code == 12 then (-55060480 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 16 then (if code == 13 then (18496880 : Int) else default) else (if code == 16 then (-1720640 : Int) else default)) else (if code < 27 then (if code == 17 then (-8603200 : Int) else default) else (if code == 27 then (-13334960 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (-16346080 : Int) else default) else (if code == 29 then (52479520 : Int) else default)) else (if code < 34 then (if code == 33 then (2580960 : Int) else default) else (if code < 35 then (if code == 34 then (-17206400 : Int) else default) else (if code == 35 then (-21938160 : Int) else default)))))

private def g11_6 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-1069740 : Int) else default) else (if code == 1 then (-1426320 : Int) else default)) else (if code < 4 then (if code == 3 then (-792400 : Int) else default) else (if code == 4 then (3011120 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (277340 : Int) else default) else (if code == 7 then (-1069740 : Int) else default)) else (if code < 11 then (if code == 9 then (-594300 : Int) else default) else (if code < 12 then (if code == 11 then (4041240 : Int) else default) else (if code == 12 then (-5071360 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 16 then (if code == 13 then (1703660 : Int) else default) else (if code == 16 then (-158480 : Int) else default)) else (if code < 27 then (if code == 17 then (-792400 : Int) else default) else (if code == 27 then (-1228220 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (-1505560 : Int) else default) else (if code == 29 then (4833640 : Int) else default)) else (if code < 34 then (if code == 33 then (237720 : Int) else default) else (if code < 35 then (if code == 34 then (-1584800 : Int) else default) else (if code == 35 then (-2020620 : Int) else default)))))

private def g11_7 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (4126140 : Int) else default) else (if code == 1 then (5501520 : Int) else default)) else (if code < 4 then (if code == 3 then (3056400 : Int) else default) else (if code == 4 then (-11614320 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-1069740 : Int) else default) else (if code == 7 then (4126140 : Int) else default)) else (if code < 11 then (if code == 9 then (2292300 : Int) else default) else (if code < 12 then (if code == 11 then (-15587640 : Int) else default) else (if code == 12 then (19560960 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 16 then (if code == 13 then (-6571260 : Int) else default) else (if code == 16 then (611280 : Int) else default)) else (if code < 27 then (if code == 17 then (3056400 : Int) else default) else (if code == 27 then (4737420 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (5807160 : Int) else default) else (if code == 29 then (-18644040 : Int) else default)) else (if code < 34 then (if code == 33 then (-916920 : Int) else default) else (if code < 35 then (if code == 34 then (6112800 : Int) else default) else (if code == 35 then (7793820 : Int) else default)))))

private def g11_9 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (2292300 : Int) else default) else (if code == 1 then (3056400 : Int) else default)) else (if code < 4 then (if code == 3 then (1698000 : Int) else default) else (if code == 4 then (-6452400 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-594300 : Int) else default) else (if code == 7 then (2292300 : Int) else default)) else (if code < 11 then (if code == 9 then (1273500 : Int) else default) else (if code < 12 then (if code == 11 then (-8659800 : Int) else default) else (if code == 12 then (10867200 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 16 then (if code == 13 then (-3650700 : Int) else default) else (if code == 16 then (339600 : Int) else default)) else (if code < 27 then (if code == 17 then (1698000 : Int) else default) else (if code == 27 then (2631900 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (3226200 : Int) else default) else (if code == 29 then (-10357800 : Int) else default)) else (if code < 34 then (if code == 33 then (-509400 : Int) else default) else (if code < 35 then (if code == 34 then (3396000 : Int) else default) else (if code == 35 then (4329900 : Int) else default)))))

private def g11_11 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-15587640 : Int) else default) else (if code == 1 then (-20783520 : Int) else default)) else (if code < 4 then (if code == 3 then (-11546400 : Int) else default) else (if code == 4 then (43876320 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (4041240 : Int) else default) else (if code == 7 then (-15587640 : Int) else default)) else (if code < 11 then (if code == 9 then (-8659800 : Int) else default) else (if code < 12 then (if code == 11 then (58886640 : Int) else default) else (if code == 12 then (-73896960 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 16 then (if code == 13 then (24824760 : Int) else default) else (if code == 16 then (-2309280 : Int) else default)) else (if code < 27 then (if code == 17 then (-11546400 : Int) else default) else (if code == 27 then (-17896920 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (-21938160 : Int) else default) else (if code == 29 then (70433040 : Int) else default)) else (if code < 34 then (if code == 33 then (3463920 : Int) else default) else (if code < 35 then (if code == 34 then (-23092800 : Int) else default) else (if code == 35 then (-29443320 : Int) else default)))))

private def g11_12 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (19560960 : Int) else default) else (if code == 1 then (26081280 : Int) else default)) else (if code < 4 then (if code == 3 then (14489600 : Int) else default) else (if code == 4 then (-55060480 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-5071360 : Int) else default) else (if code == 7 then (19560960 : Int) else default)) else (if code < 11 then (if code == 9 then (10867200 : Int) else default) else (if code < 12 then (if code == 11 then (-73896960 : Int) else default) else (if code == 12 then (92733440 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 16 then (if code == 13 then (-31152640 : Int) else default) else (if code == 16 then (2897920 : Int) else default)) else (if code < 27 then (if code == 17 then (14489600 : Int) else default) else (if code == 27 then (22458880 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (27530240 : Int) else default) else (if code == 29 then (-88386560 : Int) else default)) else (if code < 34 then (if code == 33 then (-4346880 : Int) else default) else (if code < 35 then (if code == 34 then (28979200 : Int) else default) else (if code == 35 then (36948480 : Int) else default)))))

private def g11_13 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-6571260 : Int) else default) else (if code == 1 then (-8761680 : Int) else default)) else (if code < 4 then (if code == 3 then (-4867600 : Int) else default) else (if code == 4 then (18496880 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (1703660 : Int) else default) else (if code == 7 then (-6571260 : Int) else default)) else (if code < 11 then (if code == 9 then (-3650700 : Int) else default) else (if code < 12 then (if code == 11 then (24824760 : Int) else default) else (if code == 12 then (-31152640 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 16 then (if code == 13 then (10465340 : Int) else default) else (if code == 16 then (-973520 : Int) else default)) else (if code < 27 then (if code == 17 then (-4867600 : Int) else default) else (if code == 27 then (-7544780 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (-9248440 : Int) else default) else (if code == 29 then (29692360 : Int) else default)) else (if code < 34 then (if code == 33 then (1460280 : Int) else default) else (if code < 35 then (if code == 34 then (-9735200 : Int) else default) else (if code == 35 then (-12412380 : Int) else default)))))

private def g11_16 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (611280 : Int) else default) else (if code == 1 then (815040 : Int) else default)) else (if code < 4 then (if code == 3 then (452800 : Int) else default) else (if code == 4 then (-1720640 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-158480 : Int) else default) else (if code == 7 then (611280 : Int) else default)) else (if code < 11 then (if code == 9 then (339600 : Int) else default) else (if code < 12 then (if code == 11 then (-2309280 : Int) else default) else (if code == 12 then (2897920 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 16 then (if code == 13 then (-973520 : Int) else default) else (if code == 16 then (90560 : Int) else default)) else (if code < 27 then (if code == 17 then (452800 : Int) else default) else (if code == 27 then (701840 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (860320 : Int) else default) else (if code == 29 then (-2762080 : Int) else default)) else (if code < 34 then (if code == 33 then (-135840 : Int) else default) else (if code < 35 then (if code == 34 then (905600 : Int) else default) else (if code == 35 then (1154640 : Int) else default)))))

private def g11_17 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (3056400 : Int) else default) else (if code == 1 then (4075200 : Int) else default)) else (if code < 4 then (if code == 3 then (2264000 : Int) else default) else (if code == 4 then (-8603200 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-792400 : Int) else default) else (if code == 7 then (3056400 : Int) else default)) else (if code < 11 then (if code == 9 then (1698000 : Int) else default) else (if code < 12 then (if code == 11 then (-11546400 : Int) else default) else (if code == 12 then (14489600 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 16 then (if code == 13 then (-4867600 : Int) else default) else (if code == 16 then (452800 : Int) else default)) else (if code < 27 then (if code == 17 then (2264000 : Int) else default) else (if code == 27 then (3509200 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (4301600 : Int) else default) else (if code == 29 then (-13810400 : Int) else default)) else (if code < 34 then (if code == 33 then (-679200 : Int) else default) else (if code < 35 then (if code == 34 then (4528000 : Int) else default) else (if code == 35 then (5773200 : Int) else default)))))

private def g11_27 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (4737420 : Int) else default) else (if code == 1 then (6316560 : Int) else default)) else (if code < 4 then (if code == 3 then (3509200 : Int) else default) else (if code == 4 then (-13334960 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-1228220 : Int) else default) else (if code == 7 then (4737420 : Int) else default)) else (if code < 11 then (if code == 9 then (2631900 : Int) else default) else (if code < 12 then (if code == 11 then (-17896920 : Int) else default) else (if code == 12 then (22458880 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 16 then (if code == 13 then (-7544780 : Int) else default) else (if code == 16 then (701840 : Int) else default)) else (if code < 27 then (if code == 17 then (3509200 : Int) else default) else (if code == 27 then (5439260 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (6667480 : Int) else default) else (if code == 29 then (-21406120 : Int) else default)) else (if code < 34 then (if code == 33 then (-1052760 : Int) else default) else (if code < 35 then (if code == 34 then (7018400 : Int) else default) else (if code == 35 then (8948460 : Int) else default)))))

private def g11_28 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (5807160 : Int) else default) else (if code == 1 then (7742880 : Int) else default)) else (if code < 4 then (if code == 3 then (4301600 : Int) else default) else (if code == 4 then (-16346080 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-1505560 : Int) else default) else (if code == 7 then (5807160 : Int) else default)) else (if code < 11 then (if code == 9 then (3226200 : Int) else default) else (if code < 12 then (if code == 11 then (-21938160 : Int) else default) else (if code == 12 then (27530240 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 16 then (if code == 13 then (-9248440 : Int) else default) else (if code == 16 then (860320 : Int) else default)) else (if code < 27 then (if code == 17 then (4301600 : Int) else default) else (if code == 27 then (6667480 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (8173040 : Int) else default) else (if code == 29 then (-26239760 : Int) else default)) else (if code < 34 then (if code == 33 then (-1290480 : Int) else default) else (if code < 35 then (if code == 34 then (8603200 : Int) else default) else (if code == 35 then (10969080 : Int) else default)))))

private def g11_29 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-18644040 : Int) else default) else (if code == 1 then (-24858720 : Int) else default)) else (if code < 4 then (if code == 3 then (-13810400 : Int) else default) else (if code == 4 then (52479520 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (4833640 : Int) else default) else (if code == 7 then (-18644040 : Int) else default)) else (if code < 11 then (if code == 9 then (-10357800 : Int) else default) else (if code < 12 then (if code == 11 then (70433040 : Int) else default) else (if code == 12 then (-88386560 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 16 then (if code == 13 then (29692360 : Int) else default) else (if code == 16 then (-2762080 : Int) else default)) else (if code < 27 then (if code == 17 then (-13810400 : Int) else default) else (if code == 27 then (-21406120 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (-26239760 : Int) else default) else (if code == 29 then (84243440 : Int) else default)) else (if code < 34 then (if code == 33 then (4143120 : Int) else default) else (if code < 35 then (if code == 34 then (-27620800 : Int) else default) else (if code == 35 then (-35216520 : Int) else default)))))

private def g11_33 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-916920 : Int) else default) else (if code == 1 then (-1222560 : Int) else default)) else (if code < 4 then (if code == 3 then (-679200 : Int) else default) else (if code == 4 then (2580960 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (237720 : Int) else default) else (if code == 7 then (-916920 : Int) else default)) else (if code < 11 then (if code == 9 then (-509400 : Int) else default) else (if code < 12 then (if code == 11 then (3463920 : Int) else default) else (if code == 12 then (-4346880 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 16 then (if code == 13 then (1460280 : Int) else default) else (if code == 16 then (-135840 : Int) else default)) else (if code < 27 then (if code == 17 then (-679200 : Int) else default) else (if code == 27 then (-1052760 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (-1290480 : Int) else default) else (if code == 29 then (4143120 : Int) else default)) else (if code < 34 then (if code == 33 then (203760 : Int) else default) else (if code < 35 then (if code == 34 then (-1358400 : Int) else default) else (if code == 35 then (-1731960 : Int) else default)))))

private def g11_34 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (6112800 : Int) else default) else (if code == 1 then (8150400 : Int) else default)) else (if code < 4 then (if code == 3 then (4528000 : Int) else default) else (if code == 4 then (-17206400 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-1584800 : Int) else default) else (if code == 7 then (6112800 : Int) else default)) else (if code < 11 then (if code == 9 then (3396000 : Int) else default) else (if code < 12 then (if code == 11 then (-23092800 : Int) else default) else (if code == 12 then (28979200 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 16 then (if code == 13 then (-9735200 : Int) else default) else (if code == 16 then (905600 : Int) else default)) else (if code < 27 then (if code == 17 then (4528000 : Int) else default) else (if code == 27 then (7018400 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (8603200 : Int) else default) else (if code == 29 then (-27620800 : Int) else default)) else (if code < 34 then (if code == 33 then (-1358400 : Int) else default) else (if code < 35 then (if code == 34 then (9056000 : Int) else default) else (if code == 35 then (11546400 : Int) else default)))))

private def g11_35 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (7793820 : Int) else default) else (if code == 1 then (10391760 : Int) else default)) else (if code < 4 then (if code == 3 then (5773200 : Int) else default) else (if code == 4 then (-21938160 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-2020620 : Int) else default) else (if code == 7 then (7793820 : Int) else default)) else (if code < 11 then (if code == 9 then (4329900 : Int) else default) else (if code < 12 then (if code == 11 then (-29443320 : Int) else default) else (if code == 12 then (36948480 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 16 then (if code == 13 then (-12412380 : Int) else default) else (if code == 16 then (1154640 : Int) else default)) else (if code < 27 then (if code == 17 then (5773200 : Int) else default) else (if code == 27 then (8948460 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (10969080 : Int) else default) else (if code == 29 then (-35216520 : Int) else default)) else (if code < 34 then (if code == 33 then (-1731960 : Int) else default) else (if code < 35 then (if code == 34 then (11546400 : Int) else default) else (if code == 35 then (14721660 : Int) else default)))))

private def pair11 (x y : Nat) : Int := match x with
  | 0 => g11_0 y
  | 1 => g11_1 y
  | 3 => g11_3 y
  | 4 => g11_4 y
  | 6 => g11_6 y
  | 7 => g11_7 y
  | 9 => g11_9 y
  | 11 => g11_11 y
  | 12 => g11_12 y
  | 13 => g11_13 y
  | 16 => g11_16 y
  | 17 => g11_17 y
  | 27 => g11_27 y
  | 28 => g11_28 y
  | 29 => g11_29 y
  | 33 => g11_33 y
  | 34 => g11_34 y
  | 35 => g11_35 y
  | _ => 0

private def g15_0 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 6 then (if code < 2 then (if code == 0 then (117783824 : Int) else default) else (if code == 2 then (88337868 : Int) else default)) else (if code < 8 then (if code == 6 then (88337868 : Int) else default) else (if code == 8 then (-235567648 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (117783824 : Int) else default) else (if code == 10 then (-58891912 : Int) else default)) else (if code < 12 then (if code == 11 then (-58891912 : Int) else default) else (if code < 13 then (if code == 12 then (-58891912 : Int) else default) else (if code == 13 then (-58891912 : Int) else default))))) else (if code < 27 then (if code < 16 then (if code < 15 then (if code == 14 then (206121692 : Int) else default) else (if code == 15 then (-58891912 : Int) else default)) else (if code < 17 then (if code == 16 then (206121692 : Int) else default) else (if code == 17 then (-147229780 : Int) else default))) else (if code < 30 then (if code < 28 then (if code == 27 then (88337868 : Int) else default) else (if code == 28 then (-235567648 : Int) else default)) else (if code < 32 then (if code == 30 then (-235567648 : Int) else default) else (if code < 34 then (if code == 32 then (235567648 : Int) else default) else (if code == 34 then (235567648 : Int) else default)))))

private def g15_2 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 6 then (if code < 2 then (if code == 0 then (88337868 : Int) else default) else (if code == 2 then (66253401 : Int) else default)) else (if code < 8 then (if code == 6 then (66253401 : Int) else default) else (if code == 8 then (-176675736 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (88337868 : Int) else default) else (if code == 10 then (-44168934 : Int) else default)) else (if code < 12 then (if code == 11 then (-44168934 : Int) else default) else (if code < 13 then (if code == 12 then (-44168934 : Int) else default) else (if code == 13 then (-44168934 : Int) else default))))) else (if code < 27 then (if code < 16 then (if code < 15 then (if code == 14 then (154591269 : Int) else default) else (if code == 15 then (-44168934 : Int) else default)) else (if code < 17 then (if code == 16 then (154591269 : Int) else default) else (if code == 17 then (-110422335 : Int) else default))) else (if code < 30 then (if code < 28 then (if code == 27 then (66253401 : Int) else default) else (if code == 28 then (-176675736 : Int) else default)) else (if code < 32 then (if code == 30 then (-176675736 : Int) else default) else (if code < 34 then (if code == 32 then (176675736 : Int) else default) else (if code == 34 then (176675736 : Int) else default)))))

private def g15_6 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 6 then (if code < 2 then (if code == 0 then (88337868 : Int) else default) else (if code == 2 then (66253401 : Int) else default)) else (if code < 8 then (if code == 6 then (66253401 : Int) else default) else (if code == 8 then (-176675736 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (88337868 : Int) else default) else (if code == 10 then (-44168934 : Int) else default)) else (if code < 12 then (if code == 11 then (-44168934 : Int) else default) else (if code < 13 then (if code == 12 then (-44168934 : Int) else default) else (if code == 13 then (-44168934 : Int) else default))))) else (if code < 27 then (if code < 16 then (if code < 15 then (if code == 14 then (154591269 : Int) else default) else (if code == 15 then (-44168934 : Int) else default)) else (if code < 17 then (if code == 16 then (154591269 : Int) else default) else (if code == 17 then (-110422335 : Int) else default))) else (if code < 30 then (if code < 28 then (if code == 27 then (66253401 : Int) else default) else (if code == 28 then (-176675736 : Int) else default)) else (if code < 32 then (if code == 30 then (-176675736 : Int) else default) else (if code < 34 then (if code == 32 then (176675736 : Int) else default) else (if code == 34 then (176675736 : Int) else default)))))

private def g15_8 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 6 then (if code < 2 then (if code == 0 then (-235567648 : Int) else default) else (if code == 2 then (-176675736 : Int) else default)) else (if code < 8 then (if code == 6 then (-176675736 : Int) else default) else (if code == 8 then (471135296 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-235567648 : Int) else default) else (if code == 10 then (117783824 : Int) else default)) else (if code < 12 then (if code == 11 then (117783824 : Int) else default) else (if code < 13 then (if code == 12 then (117783824 : Int) else default) else (if code == 13 then (117783824 : Int) else default))))) else (if code < 27 then (if code < 16 then (if code < 15 then (if code == 14 then (-412243384 : Int) else default) else (if code == 15 then (117783824 : Int) else default)) else (if code < 17 then (if code == 16 then (-412243384 : Int) else default) else (if code == 17 then (294459560 : Int) else default))) else (if code < 30 then (if code < 28 then (if code == 27 then (-176675736 : Int) else default) else (if code == 28 then (471135296 : Int) else default)) else (if code < 32 then (if code == 30 then (471135296 : Int) else default) else (if code < 34 then (if code == 32 then (-471135296 : Int) else default) else (if code == 34 then (-471135296 : Int) else default)))))

private def g15_9 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 6 then (if code < 2 then (if code == 0 then (117783824 : Int) else default) else (if code == 2 then (88337868 : Int) else default)) else (if code < 8 then (if code == 6 then (88337868 : Int) else default) else (if code == 8 then (-235567648 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (117783824 : Int) else default) else (if code == 10 then (-58891912 : Int) else default)) else (if code < 12 then (if code == 11 then (-58891912 : Int) else default) else (if code < 13 then (if code == 12 then (-58891912 : Int) else default) else (if code == 13 then (-58891912 : Int) else default))))) else (if code < 27 then (if code < 16 then (if code < 15 then (if code == 14 then (206121692 : Int) else default) else (if code == 15 then (-58891912 : Int) else default)) else (if code < 17 then (if code == 16 then (206121692 : Int) else default) else (if code == 17 then (-147229780 : Int) else default))) else (if code < 30 then (if code < 28 then (if code == 27 then (88337868 : Int) else default) else (if code == 28 then (-235567648 : Int) else default)) else (if code < 32 then (if code == 30 then (-235567648 : Int) else default) else (if code < 34 then (if code == 32 then (235567648 : Int) else default) else (if code == 34 then (235567648 : Int) else default)))))

private def g15_10 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 6 then (if code < 2 then (if code == 0 then (-58891912 : Int) else default) else (if code == 2 then (-44168934 : Int) else default)) else (if code < 8 then (if code == 6 then (-44168934 : Int) else default) else (if code == 8 then (117783824 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-58891912 : Int) else default) else (if code == 10 then (29445956 : Int) else default)) else (if code < 12 then (if code == 11 then (29445956 : Int) else default) else (if code < 13 then (if code == 12 then (29445956 : Int) else default) else (if code == 13 then (29445956 : Int) else default))))) else (if code < 27 then (if code < 16 then (if code < 15 then (if code == 14 then (-103060846 : Int) else default) else (if code == 15 then (29445956 : Int) else default)) else (if code < 17 then (if code == 16 then (-103060846 : Int) else default) else (if code == 17 then (73614890 : Int) else default))) else (if code < 30 then (if code < 28 then (if code == 27 then (-44168934 : Int) else default) else (if code == 28 then (117783824 : Int) else default)) else (if code < 32 then (if code == 30 then (117783824 : Int) else default) else (if code < 34 then (if code == 32 then (-117783824 : Int) else default) else (if code == 34 then (-117783824 : Int) else default)))))

private def g15_11 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 6 then (if code < 2 then (if code == 0 then (-58891912 : Int) else default) else (if code == 2 then (-44168934 : Int) else default)) else (if code < 8 then (if code == 6 then (-44168934 : Int) else default) else (if code == 8 then (117783824 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-58891912 : Int) else default) else (if code == 10 then (29445956 : Int) else default)) else (if code < 12 then (if code == 11 then (29445956 : Int) else default) else (if code < 13 then (if code == 12 then (29445956 : Int) else default) else (if code == 13 then (29445956 : Int) else default))))) else (if code < 27 then (if code < 16 then (if code < 15 then (if code == 14 then (-103060846 : Int) else default) else (if code == 15 then (29445956 : Int) else default)) else (if code < 17 then (if code == 16 then (-103060846 : Int) else default) else (if code == 17 then (73614890 : Int) else default))) else (if code < 30 then (if code < 28 then (if code == 27 then (-44168934 : Int) else default) else (if code == 28 then (117783824 : Int) else default)) else (if code < 32 then (if code == 30 then (117783824 : Int) else default) else (if code < 34 then (if code == 32 then (-117783824 : Int) else default) else (if code == 34 then (-117783824 : Int) else default)))))

private def g15_12 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 6 then (if code < 2 then (if code == 0 then (-58891912 : Int) else default) else (if code == 2 then (-44168934 : Int) else default)) else (if code < 8 then (if code == 6 then (-44168934 : Int) else default) else (if code == 8 then (117783824 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-58891912 : Int) else default) else (if code == 10 then (29445956 : Int) else default)) else (if code < 12 then (if code == 11 then (29445956 : Int) else default) else (if code < 13 then (if code == 12 then (29445956 : Int) else default) else (if code == 13 then (29445956 : Int) else default))))) else (if code < 27 then (if code < 16 then (if code < 15 then (if code == 14 then (-103060846 : Int) else default) else (if code == 15 then (29445956 : Int) else default)) else (if code < 17 then (if code == 16 then (-103060846 : Int) else default) else (if code == 17 then (73614890 : Int) else default))) else (if code < 30 then (if code < 28 then (if code == 27 then (-44168934 : Int) else default) else (if code == 28 then (117783824 : Int) else default)) else (if code < 32 then (if code == 30 then (117783824 : Int) else default) else (if code < 34 then (if code == 32 then (-117783824 : Int) else default) else (if code == 34 then (-117783824 : Int) else default)))))

private def g15_13 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 6 then (if code < 2 then (if code == 0 then (-58891912 : Int) else default) else (if code == 2 then (-44168934 : Int) else default)) else (if code < 8 then (if code == 6 then (-44168934 : Int) else default) else (if code == 8 then (117783824 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-58891912 : Int) else default) else (if code == 10 then (29445956 : Int) else default)) else (if code < 12 then (if code == 11 then (29445956 : Int) else default) else (if code < 13 then (if code == 12 then (29445956 : Int) else default) else (if code == 13 then (29445956 : Int) else default))))) else (if code < 27 then (if code < 16 then (if code < 15 then (if code == 14 then (-103060846 : Int) else default) else (if code == 15 then (29445956 : Int) else default)) else (if code < 17 then (if code == 16 then (-103060846 : Int) else default) else (if code == 17 then (73614890 : Int) else default))) else (if code < 30 then (if code < 28 then (if code == 27 then (-44168934 : Int) else default) else (if code == 28 then (117783824 : Int) else default)) else (if code < 32 then (if code == 30 then (117783824 : Int) else default) else (if code < 34 then (if code == 32 then (-117783824 : Int) else default) else (if code == 34 then (-117783824 : Int) else default)))))

private def g15_14 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 6 then (if code < 2 then (if code == 0 then (206121692 : Int) else default) else (if code == 2 then (154591269 : Int) else default)) else (if code < 8 then (if code == 6 then (154591269 : Int) else default) else (if code == 8 then (-412243384 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (206121692 : Int) else default) else (if code == 10 then (-103060846 : Int) else default)) else (if code < 12 then (if code == 11 then (-103060846 : Int) else default) else (if code < 13 then (if code == 12 then (-103060846 : Int) else default) else (if code == 13 then (-103060846 : Int) else default))))) else (if code < 27 then (if code < 16 then (if code < 15 then (if code == 14 then (360712961 : Int) else default) else (if code == 15 then (-103060846 : Int) else default)) else (if code < 17 then (if code == 16 then (360712961 : Int) else default) else (if code == 17 then (-257652115 : Int) else default))) else (if code < 30 then (if code < 28 then (if code == 27 then (154591269 : Int) else default) else (if code == 28 then (-412243384 : Int) else default)) else (if code < 32 then (if code == 30 then (-412243384 : Int) else default) else (if code < 34 then (if code == 32 then (412243384 : Int) else default) else (if code == 34 then (412243384 : Int) else default)))))

private def g15_15 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 6 then (if code < 2 then (if code == 0 then (-58891912 : Int) else default) else (if code == 2 then (-44168934 : Int) else default)) else (if code < 8 then (if code == 6 then (-44168934 : Int) else default) else (if code == 8 then (117783824 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-58891912 : Int) else default) else (if code == 10 then (29445956 : Int) else default)) else (if code < 12 then (if code == 11 then (29445956 : Int) else default) else (if code < 13 then (if code == 12 then (29445956 : Int) else default) else (if code == 13 then (29445956 : Int) else default))))) else (if code < 27 then (if code < 16 then (if code < 15 then (if code == 14 then (-103060846 : Int) else default) else (if code == 15 then (29445956 : Int) else default)) else (if code < 17 then (if code == 16 then (-103060846 : Int) else default) else (if code == 17 then (73614890 : Int) else default))) else (if code < 30 then (if code < 28 then (if code == 27 then (-44168934 : Int) else default) else (if code == 28 then (117783824 : Int) else default)) else (if code < 32 then (if code == 30 then (117783824 : Int) else default) else (if code < 34 then (if code == 32 then (-117783824 : Int) else default) else (if code == 34 then (-117783824 : Int) else default)))))

private def g15_16 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 6 then (if code < 2 then (if code == 0 then (206121692 : Int) else default) else (if code == 2 then (154591269 : Int) else default)) else (if code < 8 then (if code == 6 then (154591269 : Int) else default) else (if code == 8 then (-412243384 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (206121692 : Int) else default) else (if code == 10 then (-103060846 : Int) else default)) else (if code < 12 then (if code == 11 then (-103060846 : Int) else default) else (if code < 13 then (if code == 12 then (-103060846 : Int) else default) else (if code == 13 then (-103060846 : Int) else default))))) else (if code < 27 then (if code < 16 then (if code < 15 then (if code == 14 then (360712961 : Int) else default) else (if code == 15 then (-103060846 : Int) else default)) else (if code < 17 then (if code == 16 then (360712961 : Int) else default) else (if code == 17 then (-257652115 : Int) else default))) else (if code < 30 then (if code < 28 then (if code == 27 then (154591269 : Int) else default) else (if code == 28 then (-412243384 : Int) else default)) else (if code < 32 then (if code == 30 then (-412243384 : Int) else default) else (if code < 34 then (if code == 32 then (412243384 : Int) else default) else (if code == 34 then (412243384 : Int) else default)))))

private def g15_17 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 6 then (if code < 2 then (if code == 0 then (-147229780 : Int) else default) else (if code == 2 then (-110422335 : Int) else default)) else (if code < 8 then (if code == 6 then (-110422335 : Int) else default) else (if code == 8 then (294459560 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-147229780 : Int) else default) else (if code == 10 then (73614890 : Int) else default)) else (if code < 12 then (if code == 11 then (73614890 : Int) else default) else (if code < 13 then (if code == 12 then (73614890 : Int) else default) else (if code == 13 then (73614890 : Int) else default))))) else (if code < 27 then (if code < 16 then (if code < 15 then (if code == 14 then (-257652115 : Int) else default) else (if code == 15 then (73614890 : Int) else default)) else (if code < 17 then (if code == 16 then (-257652115 : Int) else default) else (if code == 17 then (184037225 : Int) else default))) else (if code < 30 then (if code < 28 then (if code == 27 then (-110422335 : Int) else default) else (if code == 28 then (294459560 : Int) else default)) else (if code < 32 then (if code == 30 then (294459560 : Int) else default) else (if code < 34 then (if code == 32 then (-294459560 : Int) else default) else (if code == 34 then (-294459560 : Int) else default)))))

private def g15_27 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 6 then (if code < 2 then (if code == 0 then (88337868 : Int) else default) else (if code == 2 then (66253401 : Int) else default)) else (if code < 8 then (if code == 6 then (66253401 : Int) else default) else (if code == 8 then (-176675736 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (88337868 : Int) else default) else (if code == 10 then (-44168934 : Int) else default)) else (if code < 12 then (if code == 11 then (-44168934 : Int) else default) else (if code < 13 then (if code == 12 then (-44168934 : Int) else default) else (if code == 13 then (-44168934 : Int) else default))))) else (if code < 27 then (if code < 16 then (if code < 15 then (if code == 14 then (154591269 : Int) else default) else (if code == 15 then (-44168934 : Int) else default)) else (if code < 17 then (if code == 16 then (154591269 : Int) else default) else (if code == 17 then (-110422335 : Int) else default))) else (if code < 30 then (if code < 28 then (if code == 27 then (66253401 : Int) else default) else (if code == 28 then (-176675736 : Int) else default)) else (if code < 32 then (if code == 30 then (-176675736 : Int) else default) else (if code < 34 then (if code == 32 then (176675736 : Int) else default) else (if code == 34 then (176675736 : Int) else default)))))

private def g15_28 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 6 then (if code < 2 then (if code == 0 then (-235567648 : Int) else default) else (if code == 2 then (-176675736 : Int) else default)) else (if code < 8 then (if code == 6 then (-176675736 : Int) else default) else (if code == 8 then (471135296 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-235567648 : Int) else default) else (if code == 10 then (117783824 : Int) else default)) else (if code < 12 then (if code == 11 then (117783824 : Int) else default) else (if code < 13 then (if code == 12 then (117783824 : Int) else default) else (if code == 13 then (117783824 : Int) else default))))) else (if code < 27 then (if code < 16 then (if code < 15 then (if code == 14 then (-412243384 : Int) else default) else (if code == 15 then (117783824 : Int) else default)) else (if code < 17 then (if code == 16 then (-412243384 : Int) else default) else (if code == 17 then (294459560 : Int) else default))) else (if code < 30 then (if code < 28 then (if code == 27 then (-176675736 : Int) else default) else (if code == 28 then (471135296 : Int) else default)) else (if code < 32 then (if code == 30 then (471135296 : Int) else default) else (if code < 34 then (if code == 32 then (-471135296 : Int) else default) else (if code == 34 then (-471135296 : Int) else default)))))

private def g15_30 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 6 then (if code < 2 then (if code == 0 then (-235567648 : Int) else default) else (if code == 2 then (-176675736 : Int) else default)) else (if code < 8 then (if code == 6 then (-176675736 : Int) else default) else (if code == 8 then (471135296 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-235567648 : Int) else default) else (if code == 10 then (117783824 : Int) else default)) else (if code < 12 then (if code == 11 then (117783824 : Int) else default) else (if code < 13 then (if code == 12 then (117783824 : Int) else default) else (if code == 13 then (117783824 : Int) else default))))) else (if code < 27 then (if code < 16 then (if code < 15 then (if code == 14 then (-412243384 : Int) else default) else (if code == 15 then (117783824 : Int) else default)) else (if code < 17 then (if code == 16 then (-412243384 : Int) else default) else (if code == 17 then (294459560 : Int) else default))) else (if code < 30 then (if code < 28 then (if code == 27 then (-176675736 : Int) else default) else (if code == 28 then (471135296 : Int) else default)) else (if code < 32 then (if code == 30 then (471135296 : Int) else default) else (if code < 34 then (if code == 32 then (-471135296 : Int) else default) else (if code == 34 then (-471135296 : Int) else default)))))

private def g15_32 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 6 then (if code < 2 then (if code == 0 then (235567648 : Int) else default) else (if code == 2 then (176675736 : Int) else default)) else (if code < 8 then (if code == 6 then (176675736 : Int) else default) else (if code == 8 then (-471135296 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (235567648 : Int) else default) else (if code == 10 then (-117783824 : Int) else default)) else (if code < 12 then (if code == 11 then (-117783824 : Int) else default) else (if code < 13 then (if code == 12 then (-117783824 : Int) else default) else (if code == 13 then (-117783824 : Int) else default))))) else (if code < 27 then (if code < 16 then (if code < 15 then (if code == 14 then (412243384 : Int) else default) else (if code == 15 then (-117783824 : Int) else default)) else (if code < 17 then (if code == 16 then (412243384 : Int) else default) else (if code == 17 then (-294459560 : Int) else default))) else (if code < 30 then (if code < 28 then (if code == 27 then (176675736 : Int) else default) else (if code == 28 then (-471135296 : Int) else default)) else (if code < 32 then (if code == 30 then (-471135296 : Int) else default) else (if code < 34 then (if code == 32 then (471135296 : Int) else default) else (if code == 34 then (471135296 : Int) else default)))))

private def g15_34 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 6 then (if code < 2 then (if code == 0 then (235567648 : Int) else default) else (if code == 2 then (176675736 : Int) else default)) else (if code < 8 then (if code == 6 then (176675736 : Int) else default) else (if code == 8 then (-471135296 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (235567648 : Int) else default) else (if code == 10 then (-117783824 : Int) else default)) else (if code < 12 then (if code == 11 then (-117783824 : Int) else default) else (if code < 13 then (if code == 12 then (-117783824 : Int) else default) else (if code == 13 then (-117783824 : Int) else default))))) else (if code < 27 then (if code < 16 then (if code < 15 then (if code == 14 then (412243384 : Int) else default) else (if code == 15 then (-117783824 : Int) else default)) else (if code < 17 then (if code == 16 then (412243384 : Int) else default) else (if code == 17 then (-294459560 : Int) else default))) else (if code < 30 then (if code < 28 then (if code == 27 then (176675736 : Int) else default) else (if code == 28 then (-471135296 : Int) else default)) else (if code < 32 then (if code == 30 then (-471135296 : Int) else default) else (if code < 34 then (if code == 32 then (471135296 : Int) else default) else (if code == 34 then (471135296 : Int) else default)))))

private def pair15 (x y : Nat) : Int := match x with
  | 0 => g15_0 y
  | 2 => g15_2 y
  | 6 => g15_6 y
  | 8 => g15_8 y
  | 9 => g15_9 y
  | 10 => g15_10 y
  | 11 => g15_11 y
  | 12 => g15_12 y
  | 13 => g15_13 y
  | 14 => g15_14 y
  | 15 => g15_15 y
  | 16 => g15_16 y
  | 17 => g15_17 y
  | 27 => g15_27 y
  | 28 => g15_28 y
  | 30 => g15_30 y
  | 32 => g15_32 y
  | 34 => g15_34 y
  | _ => 0

private def g16_0 (code : Nat) : Int :=
  if code < 13 then (if code < 8 then (if code < 5 then (if code < 1 then (if code == 0 then (174259435 : Int) else default) else (if code == 1 then (124471025 : Int) else default)) else (if code < 6 then (if code == 5 then (24894205 : Int) else default) else (if code == 6 then (-796614560 : Int) else default))) else (if code < 10 then (if code < 9 then (if code == 8 then (572566715 : Int) else default) else (if code == 9 then (-24894205 : Int) else default)) else (if code < 11 then (if code == 10 then (-174259435 : Int) else default) else (if code < 12 then (if code == 11 then (74682615 : Int) else default) else (if code == 12 then (149365230 : Int) else default))))) else (if code < 28 then (if code < 15 then (if code < 14 then (if code == 13 then (-24894205 : Int) else default) else (if code == 14 then (-124471025 : Int) else default)) else (if code < 17 then (if code == 15 then (174259435 : Int) else default) else (if code < 27 then (if code == 17 then (74682615 : Int) else default) else (if code == 27 then (-522778305 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 28 then (622355125 : Int) else default) else (if code == 30 then (373413075 : Int) else default)) else (if code < 32 then (if code == 31 then (-423201485 : Int) else default) else (if code < 33 then (if code == 32 then (149365230 : Int) else default) else (if code == 33 then (-74682615 : Int) else default)))))

private def g16_1 (code : Nat) : Int :=
  if code < 13 then (if code < 8 then (if code < 5 then (if code < 1 then (if code == 0 then (124471025 : Int) else default) else (if code == 1 then (88907875 : Int) else default)) else (if code < 6 then (if code == 5 then (17781575 : Int) else default) else (if code == 6 then (-569010400 : Int) else default))) else (if code < 10 then (if code < 9 then (if code == 8 then (408976225 : Int) else default) else (if code == 9 then (-17781575 : Int) else default)) else (if code < 11 then (if code == 10 then (-124471025 : Int) else default) else (if code < 12 then (if code == 11 then (53344725 : Int) else default) else (if code == 12 then (106689450 : Int) else default))))) else (if code < 28 then (if code < 15 then (if code < 14 then (if code == 13 then (-17781575 : Int) else default) else (if code == 14 then (-88907875 : Int) else default)) else (if code < 17 then (if code == 15 then (124471025 : Int) else default) else (if code < 27 then (if code == 17 then (53344725 : Int) else default) else (if code == 27 then (-373413075 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 28 then (444539375 : Int) else default) else (if code == 30 then (266723625 : Int) else default)) else (if code < 32 then (if code == 31 then (-302286775 : Int) else default) else (if code < 33 then (if code == 32 then (106689450 : Int) else default) else (if code == 33 then (-53344725 : Int) else default)))))

private def g16_5 (code : Nat) : Int :=
  if code < 13 then (if code < 8 then (if code < 5 then (if code < 1 then (if code == 0 then (24894205 : Int) else default) else (if code == 1 then (17781575 : Int) else default)) else (if code < 6 then (if code == 5 then (3556315 : Int) else default) else (if code == 6 then (-113802080 : Int) else default))) else (if code < 10 then (if code < 9 then (if code == 8 then (81795245 : Int) else default) else (if code == 9 then (-3556315 : Int) else default)) else (if code < 11 then (if code == 10 then (-24894205 : Int) else default) else (if code < 12 then (if code == 11 then (10668945 : Int) else default) else (if code == 12 then (21337890 : Int) else default))))) else (if code < 28 then (if code < 15 then (if code < 14 then (if code == 13 then (-3556315 : Int) else default) else (if code == 14 then (-17781575 : Int) else default)) else (if code < 17 then (if code == 15 then (24894205 : Int) else default) else (if code < 27 then (if code == 17 then (10668945 : Int) else default) else (if code == 27 then (-74682615 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 28 then (88907875 : Int) else default) else (if code == 30 then (53344725 : Int) else default)) else (if code < 32 then (if code == 31 then (-60457355 : Int) else default) else (if code < 33 then (if code == 32 then (21337890 : Int) else default) else (if code == 33 then (-10668945 : Int) else default)))))

private def g16_6 (code : Nat) : Int :=
  if code < 13 then (if code < 8 then (if code < 5 then (if code < 1 then (if code == 0 then (-796614560 : Int) else default) else (if code == 1 then (-569010400 : Int) else default)) else (if code < 6 then (if code == 5 then (-113802080 : Int) else default) else (if code == 6 then (3641666560 : Int) else default))) else (if code < 10 then (if code < 9 then (if code == 8 then (-2617447840 : Int) else default) else (if code == 9 then (113802080 : Int) else default)) else (if code < 11 then (if code == 10 then (796614560 : Int) else default) else (if code < 12 then (if code == 11 then (-341406240 : Int) else default) else (if code == 12 then (-682812480 : Int) else default))))) else (if code < 28 then (if code < 15 then (if code < 14 then (if code == 13 then (113802080 : Int) else default) else (if code == 14 then (569010400 : Int) else default)) else (if code < 17 then (if code == 15 then (-796614560 : Int) else default) else (if code < 27 then (if code == 17 then (-341406240 : Int) else default) else (if code == 27 then (2389843680 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 28 then (-2845052000 : Int) else default) else (if code == 30 then (-1707031200 : Int) else default)) else (if code < 32 then (if code == 31 then (1934635360 : Int) else default) else (if code < 33 then (if code == 32 then (-682812480 : Int) else default) else (if code == 33 then (341406240 : Int) else default)))))

private def g16_8 (code : Nat) : Int :=
  if code < 13 then (if code < 8 then (if code < 5 then (if code < 1 then (if code == 0 then (572566715 : Int) else default) else (if code == 1 then (408976225 : Int) else default)) else (if code < 6 then (if code == 5 then (81795245 : Int) else default) else (if code == 6 then (-2617447840 : Int) else default))) else (if code < 10 then (if code < 9 then (if code == 8 then (1881290635 : Int) else default) else (if code == 9 then (-81795245 : Int) else default)) else (if code < 11 then (if code == 10 then (-572566715 : Int) else default) else (if code < 12 then (if code == 11 then (245385735 : Int) else default) else (if code == 12 then (490771470 : Int) else default))))) else (if code < 28 then (if code < 15 then (if code < 14 then (if code == 13 then (-81795245 : Int) else default) else (if code == 14 then (-408976225 : Int) else default)) else (if code < 17 then (if code == 15 then (572566715 : Int) else default) else (if code < 27 then (if code == 17 then (245385735 : Int) else default) else (if code == 27 then (-1717700145 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 28 then (2044881125 : Int) else default) else (if code == 30 then (1226928675 : Int) else default)) else (if code < 32 then (if code == 31 then (-1390519165 : Int) else default) else (if code < 33 then (if code == 32 then (490771470 : Int) else default) else (if code == 33 then (-245385735 : Int) else default)))))

private def g16_9 (code : Nat) : Int :=
  if code < 13 then (if code < 8 then (if code < 5 then (if code < 1 then (if code == 0 then (-24894205 : Int) else default) else (if code == 1 then (-17781575 : Int) else default)) else (if code < 6 then (if code == 5 then (-3556315 : Int) else default) else (if code == 6 then (113802080 : Int) else default))) else (if code < 10 then (if code < 9 then (if code == 8 then (-81795245 : Int) else default) else (if code == 9 then (3556315 : Int) else default)) else (if code < 11 then (if code == 10 then (24894205 : Int) else default) else (if code < 12 then (if code == 11 then (-10668945 : Int) else default) else (if code == 12 then (-21337890 : Int) else default))))) else (if code < 28 then (if code < 15 then (if code < 14 then (if code == 13 then (3556315 : Int) else default) else (if code == 14 then (17781575 : Int) else default)) else (if code < 17 then (if code == 15 then (-24894205 : Int) else default) else (if code < 27 then (if code == 17 then (-10668945 : Int) else default) else (if code == 27 then (74682615 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 28 then (-88907875 : Int) else default) else (if code == 30 then (-53344725 : Int) else default)) else (if code < 32 then (if code == 31 then (60457355 : Int) else default) else (if code < 33 then (if code == 32 then (-21337890 : Int) else default) else (if code == 33 then (10668945 : Int) else default)))))

private def g16_10 (code : Nat) : Int :=
  if code < 13 then (if code < 8 then (if code < 5 then (if code < 1 then (if code == 0 then (-174259435 : Int) else default) else (if code == 1 then (-124471025 : Int) else default)) else (if code < 6 then (if code == 5 then (-24894205 : Int) else default) else (if code == 6 then (796614560 : Int) else default))) else (if code < 10 then (if code < 9 then (if code == 8 then (-572566715 : Int) else default) else (if code == 9 then (24894205 : Int) else default)) else (if code < 11 then (if code == 10 then (174259435 : Int) else default) else (if code < 12 then (if code == 11 then (-74682615 : Int) else default) else (if code == 12 then (-149365230 : Int) else default))))) else (if code < 28 then (if code < 15 then (if code < 14 then (if code == 13 then (24894205 : Int) else default) else (if code == 14 then (124471025 : Int) else default)) else (if code < 17 then (if code == 15 then (-174259435 : Int) else default) else (if code < 27 then (if code == 17 then (-74682615 : Int) else default) else (if code == 27 then (522778305 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 28 then (-622355125 : Int) else default) else (if code == 30 then (-373413075 : Int) else default)) else (if code < 32 then (if code == 31 then (423201485 : Int) else default) else (if code < 33 then (if code == 32 then (-149365230 : Int) else default) else (if code == 33 then (74682615 : Int) else default)))))

private def g16_11 (code : Nat) : Int :=
  if code < 13 then (if code < 8 then (if code < 5 then (if code < 1 then (if code == 0 then (74682615 : Int) else default) else (if code == 1 then (53344725 : Int) else default)) else (if code < 6 then (if code == 5 then (10668945 : Int) else default) else (if code == 6 then (-341406240 : Int) else default))) else (if code < 10 then (if code < 9 then (if code == 8 then (245385735 : Int) else default) else (if code == 9 then (-10668945 : Int) else default)) else (if code < 11 then (if code == 10 then (-74682615 : Int) else default) else (if code < 12 then (if code == 11 then (32006835 : Int) else default) else (if code == 12 then (64013670 : Int) else default))))) else (if code < 28 then (if code < 15 then (if code < 14 then (if code == 13 then (-10668945 : Int) else default) else (if code == 14 then (-53344725 : Int) else default)) else (if code < 17 then (if code == 15 then (74682615 : Int) else default) else (if code < 27 then (if code == 17 then (32006835 : Int) else default) else (if code == 27 then (-224047845 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 28 then (266723625 : Int) else default) else (if code == 30 then (160034175 : Int) else default)) else (if code < 32 then (if code == 31 then (-181372065 : Int) else default) else (if code < 33 then (if code == 32 then (64013670 : Int) else default) else (if code == 33 then (-32006835 : Int) else default)))))

private def g16_12 (code : Nat) : Int :=
  if code < 13 then (if code < 8 then (if code < 5 then (if code < 1 then (if code == 0 then (149365230 : Int) else default) else (if code == 1 then (106689450 : Int) else default)) else (if code < 6 then (if code == 5 then (21337890 : Int) else default) else (if code == 6 then (-682812480 : Int) else default))) else (if code < 10 then (if code < 9 then (if code == 8 then (490771470 : Int) else default) else (if code == 9 then (-21337890 : Int) else default)) else (if code < 11 then (if code == 10 then (-149365230 : Int) else default) else (if code < 12 then (if code == 11 then (64013670 : Int) else default) else (if code == 12 then (128027340 : Int) else default))))) else (if code < 28 then (if code < 15 then (if code < 14 then (if code == 13 then (-21337890 : Int) else default) else (if code == 14 then (-106689450 : Int) else default)) else (if code < 17 then (if code == 15 then (149365230 : Int) else default) else (if code < 27 then (if code == 17 then (64013670 : Int) else default) else (if code == 27 then (-448095690 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 28 then (533447250 : Int) else default) else (if code == 30 then (320068350 : Int) else default)) else (if code < 32 then (if code == 31 then (-362744130 : Int) else default) else (if code < 33 then (if code == 32 then (128027340 : Int) else default) else (if code == 33 then (-64013670 : Int) else default)))))

private def g16_13 (code : Nat) : Int :=
  if code < 13 then (if code < 8 then (if code < 5 then (if code < 1 then (if code == 0 then (-24894205 : Int) else default) else (if code == 1 then (-17781575 : Int) else default)) else (if code < 6 then (if code == 5 then (-3556315 : Int) else default) else (if code == 6 then (113802080 : Int) else default))) else (if code < 10 then (if code < 9 then (if code == 8 then (-81795245 : Int) else default) else (if code == 9 then (3556315 : Int) else default)) else (if code < 11 then (if code == 10 then (24894205 : Int) else default) else (if code < 12 then (if code == 11 then (-10668945 : Int) else default) else (if code == 12 then (-21337890 : Int) else default))))) else (if code < 28 then (if code < 15 then (if code < 14 then (if code == 13 then (3556315 : Int) else default) else (if code == 14 then (17781575 : Int) else default)) else (if code < 17 then (if code == 15 then (-24894205 : Int) else default) else (if code < 27 then (if code == 17 then (-10668945 : Int) else default) else (if code == 27 then (74682615 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 28 then (-88907875 : Int) else default) else (if code == 30 then (-53344725 : Int) else default)) else (if code < 32 then (if code == 31 then (60457355 : Int) else default) else (if code < 33 then (if code == 32 then (-21337890 : Int) else default) else (if code == 33 then (10668945 : Int) else default)))))

private def g16_14 (code : Nat) : Int :=
  if code < 13 then (if code < 8 then (if code < 5 then (if code < 1 then (if code == 0 then (-124471025 : Int) else default) else (if code == 1 then (-88907875 : Int) else default)) else (if code < 6 then (if code == 5 then (-17781575 : Int) else default) else (if code == 6 then (569010400 : Int) else default))) else (if code < 10 then (if code < 9 then (if code == 8 then (-408976225 : Int) else default) else (if code == 9 then (17781575 : Int) else default)) else (if code < 11 then (if code == 10 then (124471025 : Int) else default) else (if code < 12 then (if code == 11 then (-53344725 : Int) else default) else (if code == 12 then (-106689450 : Int) else default))))) else (if code < 28 then (if code < 15 then (if code < 14 then (if code == 13 then (17781575 : Int) else default) else (if code == 14 then (88907875 : Int) else default)) else (if code < 17 then (if code == 15 then (-124471025 : Int) else default) else (if code < 27 then (if code == 17 then (-53344725 : Int) else default) else (if code == 27 then (373413075 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 28 then (-444539375 : Int) else default) else (if code == 30 then (-266723625 : Int) else default)) else (if code < 32 then (if code == 31 then (302286775 : Int) else default) else (if code < 33 then (if code == 32 then (-106689450 : Int) else default) else (if code == 33 then (53344725 : Int) else default)))))

private def g16_15 (code : Nat) : Int :=
  if code < 13 then (if code < 8 then (if code < 5 then (if code < 1 then (if code == 0 then (174259435 : Int) else default) else (if code == 1 then (124471025 : Int) else default)) else (if code < 6 then (if code == 5 then (24894205 : Int) else default) else (if code == 6 then (-796614560 : Int) else default))) else (if code < 10 then (if code < 9 then (if code == 8 then (572566715 : Int) else default) else (if code == 9 then (-24894205 : Int) else default)) else (if code < 11 then (if code == 10 then (-174259435 : Int) else default) else (if code < 12 then (if code == 11 then (74682615 : Int) else default) else (if code == 12 then (149365230 : Int) else default))))) else (if code < 28 then (if code < 15 then (if code < 14 then (if code == 13 then (-24894205 : Int) else default) else (if code == 14 then (-124471025 : Int) else default)) else (if code < 17 then (if code == 15 then (174259435 : Int) else default) else (if code < 27 then (if code == 17 then (74682615 : Int) else default) else (if code == 27 then (-522778305 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 28 then (622355125 : Int) else default) else (if code == 30 then (373413075 : Int) else default)) else (if code < 32 then (if code == 31 then (-423201485 : Int) else default) else (if code < 33 then (if code == 32 then (149365230 : Int) else default) else (if code == 33 then (-74682615 : Int) else default)))))

private def g16_17 (code : Nat) : Int :=
  if code < 13 then (if code < 8 then (if code < 5 then (if code < 1 then (if code == 0 then (74682615 : Int) else default) else (if code == 1 then (53344725 : Int) else default)) else (if code < 6 then (if code == 5 then (10668945 : Int) else default) else (if code == 6 then (-341406240 : Int) else default))) else (if code < 10 then (if code < 9 then (if code == 8 then (245385735 : Int) else default) else (if code == 9 then (-10668945 : Int) else default)) else (if code < 11 then (if code == 10 then (-74682615 : Int) else default) else (if code < 12 then (if code == 11 then (32006835 : Int) else default) else (if code == 12 then (64013670 : Int) else default))))) else (if code < 28 then (if code < 15 then (if code < 14 then (if code == 13 then (-10668945 : Int) else default) else (if code == 14 then (-53344725 : Int) else default)) else (if code < 17 then (if code == 15 then (74682615 : Int) else default) else (if code < 27 then (if code == 17 then (32006835 : Int) else default) else (if code == 27 then (-224047845 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 28 then (266723625 : Int) else default) else (if code == 30 then (160034175 : Int) else default)) else (if code < 32 then (if code == 31 then (-181372065 : Int) else default) else (if code < 33 then (if code == 32 then (64013670 : Int) else default) else (if code == 33 then (-32006835 : Int) else default)))))

private def g16_27 (code : Nat) : Int :=
  if code < 13 then (if code < 8 then (if code < 5 then (if code < 1 then (if code == 0 then (-522778305 : Int) else default) else (if code == 1 then (-373413075 : Int) else default)) else (if code < 6 then (if code == 5 then (-74682615 : Int) else default) else (if code == 6 then (2389843680 : Int) else default))) else (if code < 10 then (if code < 9 then (if code == 8 then (-1717700145 : Int) else default) else (if code == 9 then (74682615 : Int) else default)) else (if code < 11 then (if code == 10 then (522778305 : Int) else default) else (if code < 12 then (if code == 11 then (-224047845 : Int) else default) else (if code == 12 then (-448095690 : Int) else default))))) else (if code < 28 then (if code < 15 then (if code < 14 then (if code == 13 then (74682615 : Int) else default) else (if code == 14 then (373413075 : Int) else default)) else (if code < 17 then (if code == 15 then (-522778305 : Int) else default) else (if code < 27 then (if code == 17 then (-224047845 : Int) else default) else (if code == 27 then (1568334915 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 28 then (-1867065375 : Int) else default) else (if code == 30 then (-1120239225 : Int) else default)) else (if code < 32 then (if code == 31 then (1269604455 : Int) else default) else (if code < 33 then (if code == 32 then (-448095690 : Int) else default) else (if code == 33 then (224047845 : Int) else default)))))

private def g16_28 (code : Nat) : Int :=
  if code < 13 then (if code < 8 then (if code < 5 then (if code < 1 then (if code == 0 then (622355125 : Int) else default) else (if code == 1 then (444539375 : Int) else default)) else (if code < 6 then (if code == 5 then (88907875 : Int) else default) else (if code == 6 then (-2845052000 : Int) else default))) else (if code < 10 then (if code < 9 then (if code == 8 then (2044881125 : Int) else default) else (if code == 9 then (-88907875 : Int) else default)) else (if code < 11 then (if code == 10 then (-622355125 : Int) else default) else (if code < 12 then (if code == 11 then (266723625 : Int) else default) else (if code == 12 then (533447250 : Int) else default))))) else (if code < 28 then (if code < 15 then (if code < 14 then (if code == 13 then (-88907875 : Int) else default) else (if code == 14 then (-444539375 : Int) else default)) else (if code < 17 then (if code == 15 then (622355125 : Int) else default) else (if code < 27 then (if code == 17 then (266723625 : Int) else default) else (if code == 27 then (-1867065375 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 28 then (2222696875 : Int) else default) else (if code == 30 then (1333618125 : Int) else default)) else (if code < 32 then (if code == 31 then (-1511433875 : Int) else default) else (if code < 33 then (if code == 32 then (533447250 : Int) else default) else (if code == 33 then (-266723625 : Int) else default)))))

private def g16_30 (code : Nat) : Int :=
  if code < 13 then (if code < 8 then (if code < 5 then (if code < 1 then (if code == 0 then (373413075 : Int) else default) else (if code == 1 then (266723625 : Int) else default)) else (if code < 6 then (if code == 5 then (53344725 : Int) else default) else (if code == 6 then (-1707031200 : Int) else default))) else (if code < 10 then (if code < 9 then (if code == 8 then (1226928675 : Int) else default) else (if code == 9 then (-53344725 : Int) else default)) else (if code < 11 then (if code == 10 then (-373413075 : Int) else default) else (if code < 12 then (if code == 11 then (160034175 : Int) else default) else (if code == 12 then (320068350 : Int) else default))))) else (if code < 28 then (if code < 15 then (if code < 14 then (if code == 13 then (-53344725 : Int) else default) else (if code == 14 then (-266723625 : Int) else default)) else (if code < 17 then (if code == 15 then (373413075 : Int) else default) else (if code < 27 then (if code == 17 then (160034175 : Int) else default) else (if code == 27 then (-1120239225 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 28 then (1333618125 : Int) else default) else (if code == 30 then (800170875 : Int) else default)) else (if code < 32 then (if code == 31 then (-906860325 : Int) else default) else (if code < 33 then (if code == 32 then (320068350 : Int) else default) else (if code == 33 then (-160034175 : Int) else default)))))

private def g16_31 (code : Nat) : Int :=
  if code < 13 then (if code < 8 then (if code < 5 then (if code < 1 then (if code == 0 then (-423201485 : Int) else default) else (if code == 1 then (-302286775 : Int) else default)) else (if code < 6 then (if code == 5 then (-60457355 : Int) else default) else (if code == 6 then (1934635360 : Int) else default))) else (if code < 10 then (if code < 9 then (if code == 8 then (-1390519165 : Int) else default) else (if code == 9 then (60457355 : Int) else default)) else (if code < 11 then (if code == 10 then (423201485 : Int) else default) else (if code < 12 then (if code == 11 then (-181372065 : Int) else default) else (if code == 12 then (-362744130 : Int) else default))))) else (if code < 28 then (if code < 15 then (if code < 14 then (if code == 13 then (60457355 : Int) else default) else (if code == 14 then (302286775 : Int) else default)) else (if code < 17 then (if code == 15 then (-423201485 : Int) else default) else (if code < 27 then (if code == 17 then (-181372065 : Int) else default) else (if code == 27 then (1269604455 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 28 then (-1511433875 : Int) else default) else (if code == 30 then (-906860325 : Int) else default)) else (if code < 32 then (if code == 31 then (1027775035 : Int) else default) else (if code < 33 then (if code == 32 then (-362744130 : Int) else default) else (if code == 33 then (181372065 : Int) else default)))))

private def g16_32 (code : Nat) : Int :=
  if code < 13 then (if code < 8 then (if code < 5 then (if code < 1 then (if code == 0 then (149365230 : Int) else default) else (if code == 1 then (106689450 : Int) else default)) else (if code < 6 then (if code == 5 then (21337890 : Int) else default) else (if code == 6 then (-682812480 : Int) else default))) else (if code < 10 then (if code < 9 then (if code == 8 then (490771470 : Int) else default) else (if code == 9 then (-21337890 : Int) else default)) else (if code < 11 then (if code == 10 then (-149365230 : Int) else default) else (if code < 12 then (if code == 11 then (64013670 : Int) else default) else (if code == 12 then (128027340 : Int) else default))))) else (if code < 28 then (if code < 15 then (if code < 14 then (if code == 13 then (-21337890 : Int) else default) else (if code == 14 then (-106689450 : Int) else default)) else (if code < 17 then (if code == 15 then (149365230 : Int) else default) else (if code < 27 then (if code == 17 then (64013670 : Int) else default) else (if code == 27 then (-448095690 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 28 then (533447250 : Int) else default) else (if code == 30 then (320068350 : Int) else default)) else (if code < 32 then (if code == 31 then (-362744130 : Int) else default) else (if code < 33 then (if code == 32 then (128027340 : Int) else default) else (if code == 33 then (-64013670 : Int) else default)))))

private def g16_33 (code : Nat) : Int :=
  if code < 13 then (if code < 8 then (if code < 5 then (if code < 1 then (if code == 0 then (-74682615 : Int) else default) else (if code == 1 then (-53344725 : Int) else default)) else (if code < 6 then (if code == 5 then (-10668945 : Int) else default) else (if code == 6 then (341406240 : Int) else default))) else (if code < 10 then (if code < 9 then (if code == 8 then (-245385735 : Int) else default) else (if code == 9 then (10668945 : Int) else default)) else (if code < 11 then (if code == 10 then (74682615 : Int) else default) else (if code < 12 then (if code == 11 then (-32006835 : Int) else default) else (if code == 12 then (-64013670 : Int) else default))))) else (if code < 28 then (if code < 15 then (if code < 14 then (if code == 13 then (10668945 : Int) else default) else (if code == 14 then (53344725 : Int) else default)) else (if code < 17 then (if code == 15 then (-74682615 : Int) else default) else (if code < 27 then (if code == 17 then (-32006835 : Int) else default) else (if code == 27 then (224047845 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 28 then (-266723625 : Int) else default) else (if code == 30 then (-160034175 : Int) else default)) else (if code < 32 then (if code == 31 then (181372065 : Int) else default) else (if code < 33 then (if code == 32 then (-64013670 : Int) else default) else (if code == 33 then (32006835 : Int) else default)))))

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
  | _ => 0

private def g21_0 (code : Nat) : Int :=
  if code < 16 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (168814875 : Int) else default) else (if code == 1 then (-33424290 : Int) else default)) else (if code < 6 then (if code == 3 then (-4545435 : Int) else default) else (if code < 7 then (if code == 6 then (5907440 : Int) else default) else (if code == 7 then (-169377390 : Int) else default)))) else (if code < 12 then (if code < 11 then (if code == 9 then (-35585785 : Int) else default) else (if code == 11 then (-53896910 : Int) else default)) else (if code < 14 then (if code == 12 then (73440655 : Int) else default) else (if code < 15 then (if code == 14 then (109032320 : Int) else default) else (if code == 15 then (-43962960 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (187846960 : Int) else default) else (if code == 17 then (-259111590 : Int) else default)) else (if code < 28 then (if code == 27 then (50792010 : Int) else default) else (if code < 29 then (if code == 28 then (-112504965 : Int) else default) else (if code == 29 then (47406545 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (-274375935 : Int) else default) else (if code == 31 then (-87659885 : Int) else default)) else (if code < 34 then (if code == 32 then (153918275 : Int) else default) else (if code < 35 then (if code == 34 then (185253720 : Int) else default) else (if code == 35 then (4221280 : Int) else default)))))

private def g21_1 (code : Nat) : Int :=
  if code < 16 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-33424290 : Int) else default) else (if code == 1 then (10216428 : Int) else default)) else (if code < 6 then (if code == 3 then (792546 : Int) else default) else (if code < 7 then (if code == 6 then (15194272 : Int) else default) else (if code == 7 then (14172900 : Int) else default)))) else (if code < 12 then (if code < 11 then (if code == 9 then (-2505818 : Int) else default) else (if code == 11 then (9131540 : Int) else default)) else (if code < 14 then (if code == 12 then (3685094 : Int) else default) else (if code < 15 then (if code == 14 then (-33905408 : Int) else default) else (if code == 15 then (15445104 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (-26835280 : Int) else default) else (if code == 17 then (39593508 : Int) else default)) else (if code < 28 then (if code == 27 then (-13843116 : Int) else default) else (if code < 29 then (if code == 28 then (18220110 : Int) else default) else (if code == 29 then (-7201958 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (41058138 : Int) else default) else (if code == 31 then (15816398 : Int) else default)) else (if code < 34 then (if code == 32 then (-20985938 : Int) else default) else (if code < 35 then (if code == 34 then (-25319232 : Int) else default) else (if code == 35 then (-603040 : Int) else default)))))

private def g21_3 (code : Nat) : Int :=
  if code < 16 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-4545435 : Int) else default) else (if code == 1 then (792546 : Int) else default)) else (if code < 6 then (if code == 3 then (125595 : Int) else default) else (if code < 7 then (if code == 6 then (-647536 : Int) else default) else (if code == 7 then (5138574 : Int) else default)))) else (if code < 12 then (if code < 11 then (if code == 9 then (1243289 : Int) else default) else (if code == 11 then (1497166 : Int) else default)) else (if code < 14 then (if code == 12 then (-2521487 : Int) else default) else (if code < 15 then (if code == 14 then (-2568064 : Int) else default) else (if code == 15 then (982512 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (-5367056 : Int) else default) else (if code == 17 then (7326246 : Int) else default)) else (if code < 28 then (if code == 27 then (-1254570 : Int) else default) else (if code < 29 then (if code == 28 then (3150309 : Int) else default) else (if code == 29 then (-1341649 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (7783743 : Int) else default) else (if code == 31 then (2406253 : Int) else default)) else (if code < 34 then (if code == 32 then (-4427587 : Int) else default) else (if code < 35 then (if code == 34 then (-5327160 : Int) else default) else (if code == 35 then (-120608 : Int) else default)))))

private def g21_6 (code : Nat) : Int :=
  if code < 16 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (5907440 : Int) else default) else (if code == 1 then (15194272 : Int) else default)) else (if code < 6 then (if code == 3 then (-647536 : Int) else default) else (if code < 7 then (if code == 6 then (74617728 : Int) else default) else (if code == 7 then (-93974720 : Int) else default)))) else (if code < 12 then (if code < 11 then (if code == 9 then (-44678832 : Int) else default) else (if code == 11 then (-8887520 : Int) else default)) else (if code < 14 then (if code == 12 then (85447856 : Int) else default) else (if code < 15 then (if code == 14 then (-52196352 : Int) else default) else (if code == 15 then (29113376 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (53670560 : Int) else default) else (if code == 17 then (-62311008 : Int) else default)) else (if code < 28 then (if code == 27 then (-15441344 : Int) else default) else (if code < 29 then (if code == 28 then (-22376880 : Int) else default) else (if code == 29 then (11591248 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (-69928048 : Int) else default) else (if code == 31 then (-10069008 : Int) else default)) else (if code < 34 then (if code == 32 then (48534768 : Int) else default) else (if code < 35 then (if code == 34 then (58138912 : Int) else default) else (if code == 35 then (1206080 : Int) else default)))))

private def g21_7 (code : Nat) : Int :=
  if code < 16 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-169377390 : Int) else default) else (if code == 1 then (14172900 : Int) else default)) else (if code < 6 then (if code == 3 then (5138574 : Int) else default) else (if code < 7 then (if code == 6 then (-93974720 : Int) else default) else (if code == 7 then (274125012 : Int) else default)))) else (if code < 12 then (if code < 11 then (if code == 9 then (87097570 : Int) else default) else (if code == 11 then (62361068 : Int) else default)) else (if code < 14 then (if code == 12 then (-171751510 : Int) else default) else (if code < 15 then (if code == 14 then (-43119104 : Int) else default) else (if code == 15 then (7840392 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (-244201048 : Int) else default) else (if code == 17 then (322976220 : Int) else default)) else (if code < 28 then (if code == 27 then (-30587004 : Int) else default) else (if code < 29 then (if code == 28 then (134699082 : Int) else default) else (if code == 29 then (-59317034 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (346672326 : Int) else default) else (if code == 31 then (96236546 : Int) else default)) else (if code < 34 then (if code == 32 then (-205487198 : Int) else default) else (if code < 35 then (if code == 34 then (-246993768 : Int) else default) else (if code == 35 then (-5487664 : Int) else default)))))

private def g21_9 (code : Nat) : Int :=
  if code < 16 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-35585785 : Int) else default) else (if code == 1 then (-2505818 : Int) else default)) else (if code < 6 then (if code == 3 then (1243289 : Int) else default) else (if code < 7 then (if code == 6 then (-44678832 : Int) else default) else (if code == 7 then (87097570 : Int) else default)))) else (if code < 12 then (if code < 11 then (if code == 9 then (32853483 : Int) else default) else (if code == 11 then (15448090 : Int) else default)) else (if code < 14 then (if code == 12 then (-63856789 : Int) else default) else (if code < 15 then (if code == 14 then (9710208 : Int) else default) else (if code == 15 then (-8624104 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (-67088200 : Int) else default) else (if code == 17 then (85698402 : Int) else default)) else (if code < 28 then (if code == 27 then (-656294 : Int) else default) else (if code < 29 then (if code == 28 then (34479135 : Int) else default) else (if code == 29 then (-15790667 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (93050357 : Int) else default) else (if code == 31 then (22565247 : Int) else default)) else (if code < 34 then (if code == 32 then (-57631377 : Int) else default) else (if code < 35 then (if code == 34 then (-69202688 : Int) else default) else (if code == 35 then (-1507600 : Int) else default)))))

private def g21_11 (code : Nat) : Int :=
  if code < 16 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-53896910 : Int) else default) else (if code == 1 then (9131540 : Int) else default)) else (if code < 6 then (if code == 3 then (1497166 : Int) else default) else (if code < 7 then (if code == 6 then (-8887520 : Int) else default) else (if code == 7 then (62361068 : Int) else default)))) else (if code < 12 then (if code < 11 then (if code == 9 then (15448090 : Int) else default) else (if code == 11 then (17866252 : Int) else default)) else (if code < 14 then (if code == 12 then (-31245270 : Int) else default) else (if code < 15 then (if code == 14 then (-29540096 : Int) else default) else (if code == 15 then (11151808 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (-64404672 : Int) else default) else (if code == 17 then (87735420 : Int) else default)) else (if code < 28 then (if code == 27 then (-14596036 : Int) else default) else (if code < 29 then (if code == 28 then (37654098 : Int) else default) else (if code == 29 then (-16069866 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (93275254 : Int) else default) else (if code == 31 then (28645634 : Int) else default)) else (if code < 34 then (if code == 32 then (-53200862 : Int) else default) else (if code < 35 then (if code == 34 then (-64005712 : Int) else default) else (if code == 35 then (-1447296 : Int) else default)))))

private def g21_12 (code : Nat) : Int :=
  if code < 16 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (73440655 : Int) else default) else (if code == 1 then (3685094 : Int) else default)) else (if code < 6 then (if code == 3 then (-2521487 : Int) else default) else (if code < 7 then (if code == 6 then (85447856 : Int) else default) else (if code == 7 then (-171751510 : Int) else default)))) else (if code < 12 then (if code < 11 then (if code == 9 then (-63856789 : Int) else default) else (if code == 11 then (-31245270 : Int) else default)) else (if code < 14 then (if code == 12 then (124257587 : Int) else default) else (if code < 15 then (if code == 14 then (-14952064 : Int) else default) else (if code == 15 then (15014032 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (134176400 : Int) else default) else (if code == 17 then (-172025166 : Int) else default)) else (if code < 28 then (if code == 27 then (2918402 : Int) else default) else (if code < 29 then (if code == 28 then (-69481905 : Int) else default) else (if code == 29 then (31686061 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (-186554531 : Int) else default) else (if code == 31 then (-45933401 : Int) else default)) else (if code < 34 then (if code == 32 then (115018391 : Int) else default) else (if code < 35 then (if code == 34 then (138126104 : Int) else default) else (if code == 35 then (3015200 : Int) else default)))))

private def g21_14 (code : Nat) : Int :=
  if code < 16 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (109032320 : Int) else default) else (if code == 1 then (-33905408 : Int) else default)) else (if code < 6 then (if code == 3 then (-2568064 : Int) else default) else (if code < 7 then (if code == 6 then (-52196352 : Int) else default) else (if code == 7 then (-43119104 : Int) else default)))) else (if code < 12 then (if code < 11 then (if code == 9 then (9710208 : Int) else default) else (if code == 11 then (-29540096 : Int) else default)) else (if code < 14 then (if code == 12 then (-14952064 : Int) else default) else (if code < 15 then (if code == 14 then (112582656 : Int) else default) else (if code == 15 then (-51467008 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (85872896 : Int) else default) else (if code == 17 then (-127273728 : Int) else default)) else (if code < 28 then (if code == 27 then (45766144 : Int) else default) else (if code < 29 then (if code == 28 then (-58783104 : Int) else default) else (if code == 29 then (23142016 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (-131800960 : Int) else default) else (if code == 31 then (-51346560 : Int) else default)) else (if code < 34 then (if code == 32 then (66931584 : Int) else default) else (if code < 35 then (if code == 34 then (80766208 : Int) else default) else (if code == 35 then (1929728 : Int) else default)))))

private def g21_15 (code : Nat) : Int :=
  if code < 16 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-43962960 : Int) else default) else (if code == 1 then (15445104 : Int) else default)) else (if code < 6 then (if code == 3 then (982512 : Int) else default) else (if code < 7 then (if code == 6 then (29113376 : Int) else default) else (if code == 7 then (7840392 : Int) else default)))) else (if code < 12 then (if code < 11 then (if code == 9 then (-8624104 : Int) else default) else (if code == 11 then (11151808 : Int) else default)) else (if code < 14 then (if code == 12 then (15014032 : Int) else default) else (if code < 15 then (if code == 14 then (-51467008 : Int) else default) else (if code == 15 then (24075144 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (-29518808 : Int) else default) else (if code == 17 then (45545664 : Int) else default)) else (if code < 28 then (if code == 27 then (-20320152 : Int) else default) else (if code < 29 then (if code == 28 then (21702792 : Int) else default) else (if code == 29 then (-8254288 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (46603200 : Int) else default) else (if code == 31 then (19944400 : Int) else default)) else (if code < 34 then (if code == 32 then (-22309552 : Int) else default) else (if code < 35 then (if code == 34 then (-26965464 : Int) else default) else (if code == 35 then (-663344 : Int) else default)))))

private def g21_16 (code : Nat) : Int :=
  if code < 16 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (187846960 : Int) else default) else (if code == 1 then (-26835280 : Int) else default)) else (if code < 6 then (if code == 3 then (-5367056 : Int) else default) else (if code < 7 then (if code == 6 then (53670560 : Int) else default) else (if code == 7 then (-244201048 : Int) else default)))) else (if code < 12 then (if code < 11 then (if code == 9 then (-67088200 : Int) else default) else (if code == 11 then (-64404672 : Int) else default)) else (if code < 14 then (if code == 12 then (134176400 : Int) else default) else (if code < 15 then (if code == 14 then (85872896 : Int) else default) else (if code == 15 then (-29518808 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (238833992 : Int) else default) else (if code == 17 then (-322023360 : Int) else default)) else (if code < 28 then (if code == 27 then (45619976 : Int) else default) else (if code < 29 then (if code == 28 then (-136859928 : Int) else default) else (if code == 29 then (59037616 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (-343491584 : Int) else default) else (if code == 31 then (-101974064 : Int) else default)) else (if code < 34 then (if code == 32 then (198581072 : Int) else default) else (if code < 35 then (if code == 34 then (238833992 : Int) else default) else (if code == 35 then (5367056 : Int) else default)))))

private def g21_17 (code : Nat) : Int :=
  if code < 16 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-259111590 : Int) else default) else (if code == 1 then (39593508 : Int) else default)) else (if code < 6 then (if code == 3 then (7326246 : Int) else default) else (if code < 7 then (if code == 6 then (-62311008 : Int) else default) else (if code == 7 then (322976220 : Int) else default)))) else (if code < 12 then (if code < 11 then (if code == 9 then (85698402 : Int) else default) else (if code == 11 then (87735420 : Int) else default)) else (if code < 14 then (if code == 12 then (-172025166 : Int) else default) else (if code < 15 then (if code == 14 then (-127273728 : Int) else default) else (if code == 15 then (45545664 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (-322023360 : Int) else default) else (if code == 17 then (435804588 : Int) else default)) else (if code < 28 then (if code == 27 then (-65639316 : Int) else default) else (if code < 29 then (if code == 28 then (185876730 : Int) else default) else (if code == 29 then (-79870578 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (464301678 : Int) else default) else (if code == 31 then (139557738 : Int) else default)) else (if code < 34 then (if code == 32 then (-267121398 : Int) else default) else (if code < 35 then (if code == 34 then (-321305232 : Int) else default) else (if code == 35 then (-7236480 : Int) else default)))))

private def g21_27 (code : Nat) : Int :=
  if code < 16 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (50792010 : Int) else default) else (if code == 1 then (-13843116 : Int) else default)) else (if code < 6 then (if code == 3 then (-1254570 : Int) else default) else (if code < 7 then (if code == 6 then (-15441344 : Int) else default) else (if code == 7 then (-30587004 : Int) else default)))) else (if code < 12 then (if code < 11 then (if code == 9 then (-656294 : Int) else default) else (if code == 11 then (-14596036 : Int) else default)) else (if code < 14 then (if code == 12 then (2918402 : Int) else default) else (if code < 15 then (if code == 14 then (45766144 : Int) else default) else (if code == 15 then (-20320152 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (45619976 : Int) else default) else (if code == 17 then (-65639316 : Int) else default)) else (if code < 28 then (if code == 27 then (19266420 : Int) else default) else (if code < 29 then (if code == 28 then (-29582814 : Int) else default) else (if code == 29 then (11965054 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (-68592978 : Int) else default) else (if code == 31 then (-24754438 : Int) else default)) else (if code < 34 then (if code == 32 then (36325402 : Int) else default) else (if code < 35 then (if code == 34 then (43784760 : Int) else default) else (if code == 35 then (1025168 : Int) else default)))))

private def g21_28 (code : Nat) : Int :=
  if code < 16 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-112504965 : Int) else default) else (if code == 1 then (18220110 : Int) else default)) else (if code < 6 then (if code == 3 then (3150309 : Int) else default) else (if code < 7 then (if code == 6 then (-22376880 : Int) else default) else (if code == 7 then (134699082 : Int) else default)))) else (if code < 12 then (if code < 11 then (if code == 9 then (34479135 : Int) else default) else (if code == 11 then (37654098 : Int) else default)) else (if code < 14 then (if code == 12 then (-69481905 : Int) else default) else (if code < 15 then (if code == 14 then (-58783104 : Int) else default) else (if code == 15 then (21702792 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (-136859928 : Int) else default) else (if code == 17 then (185876730 : Int) else default)) else (if code < 28 then (if code == 27 then (-29582814 : Int) else default) else (if code < 29 then (if code == 28 then (79547427 : Int) else default) else (if code == 29 then (-34054959 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (197804721 : Int) else default) else (if code == 31 then (60155091 : Int) else default)) else (if code < 34 then (if code == 32 then (-113270013 : Int) else default) else (if code < 35 then (if code == 34 then (-136261488 : Int) else default) else (if code == 35 then (-3075504 : Int) else default)))))

private def g21_29 (code : Nat) : Int :=
  if code < 16 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (47406545 : Int) else default) else (if code == 1 then (-7201958 : Int) else default)) else (if code < 6 then (if code == 3 then (-1341649 : Int) else default) else (if code < 7 then (if code == 6 then (11591248 : Int) else default) else (if code == 7 then (-59317034 : Int) else default)))) else (if code < 12 then (if code < 11 then (if code == 9 then (-15790667 : Int) else default) else (if code == 11 then (-16069866 : Int) else default)) else (if code < 14 then (if code == 12 then (31686061 : Int) else default) else (if code < 15 then (if code == 14 then (23142016 : Int) else default) else (if code == 15 then (-8254288 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (59037616 : Int) else default) else (if code == 17 then (-79870578 : Int) else default)) else (if code < 28 then (if code == 27 then (11965054 : Int) else default) else (if code < 29 then (if code == 28 then (-34054959 : Int) else default) else (if code == 29 then (14638451 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (-85102525 : Int) else default) else (if code == 31 then (-25551175 : Int) else default)) else (if code < 34 then (if code == 32 then (48982729 : Int) else default) else (if code < 35 then (if code == 34 then (58917928 : Int) else default) else (if code == 35 then (1326688 : Int) else default)))))

private def g21_30 (code : Nat) : Int :=
  if code < 16 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-274375935 : Int) else default) else (if code == 1 then (41058138 : Int) else default)) else (if code < 6 then (if code == 3 then (7783743 : Int) else default) else (if code < 7 then (if code == 6 then (-69928048 : Int) else default) else (if code == 7 then (346672326 : Int) else default)))) else (if code < 12 then (if code < 11 then (if code == 9 then (93050357 : Int) else default) else (if code == 11 then (93275254 : Int) else default)) else (if code < 14 then (if code == 12 then (-186554531 : Int) else default) else (if code < 15 then (if code == 14 then (-131800960 : Int) else default) else (if code == 15 then (46603200 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (-343491584 : Int) else default) else (if code == 17 then (464301678 : Int) else default)) else (if code < 28 then (if code == 27 then (-68592978 : Int) else default) else (if code < 29 then (if code == 28 then (197804721 : Int) else default) else (if code == 29 then (-85102525 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (494853171 : Int) else default) else (if code == 31 then (148150441 : Int) else default)) else (if code < 34 then (if code == 32 then (-285145927 : Int) else default) else (if code < 35 then (if code == 34 then (-342972936 : Int) else default) else (if code == 35 then (-7718912 : Int) else default)))))

private def g21_31 (code : Nat) : Int :=
  if code < 16 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-87659885 : Int) else default) else (if code == 1 then (15816398 : Int) else default)) else (if code < 6 then (if code == 3 then (2406253 : Int) else default) else (if code < 7 then (if code == 6 then (-10069008 : Int) else default) else (if code == 7 then (96236546 : Int) else default)))) else (if code < 12 then (if code < 11 then (if code == 9 then (22565247 : Int) else default) else (if code == 11 then (28645634 : Int) else default)) else (if code < 14 then (if code == 12 then (-45933401 : Int) else default) else (if code < 15 then (if code == 14 then (-51346560 : Int) else default) else (if code == 15 then (19944400 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (-101974064 : Int) else default) else (if code == 17 then (139557738 : Int) else default)) else (if code < 28 then (if code == 27 then (-24754438 : Int) else default) else (if code < 29 then (if code == 28 then (60155091 : Int) else default) else (if code == 29 then (-25551175 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (148150441 : Int) else default) else (if code == 31 then (46177611 : Int) else default)) else (if code < 34 then (if code == 32 then (-83984517 : Int) else default) else (if code < 35 then (if code == 34 then (-101056456 : Int) else default) else (if code == 35 then (-2291552 : Int) else default)))))

private def g21_32 (code : Nat) : Int :=
  if code < 16 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (153918275 : Int) else default) else (if code == 1 then (-20985938 : Int) else default)) else (if code < 6 then (if code == 3 then (-4427587 : Int) else default) else (if code < 7 then (if code == 6 then (48534768 : Int) else default) else (if code == 7 then (-205487198 : Int) else default)))) else (if code < 12 then (if code < 11 then (if code == 9 then (-57631377 : Int) else default) else (if code == 11 then (-53200862 : Int) else default)) else (if code < 14 then (if code == 12 then (115018391 : Int) else default) else (if code < 15 then (if code == 14 then (66931584 : Int) else default) else (if code == 15 then (-22309552 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (198581072 : Int) else default) else (if code == 17 then (-267121398 : Int) else default)) else (if code < 28 then (if code == 27 then (36325402 : Int) else default) else (if code < 29 then (if code == 28 then (-113270013 : Int) else default) else (if code == 29 then (48982729 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (-285145927 : Int) else default) else (if code == 31 then (-83984517 : Int) else default)) else (if code < 34 then (if code == 32 then (165356715 : Int) else default) else (if code < 35 then (if code == 34 then (198860344 : Int) else default) else (if code == 35 then (4462496 : Int) else default)))))

private def g21_34 (code : Nat) : Int :=
  if code < 16 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (185253720 : Int) else default) else (if code == 1 then (-25319232 : Int) else default)) else (if code < 6 then (if code == 3 then (-5327160 : Int) else default) else (if code < 7 then (if code == 6 then (58138912 : Int) else default) else (if code == 7 then (-246993768 : Int) else default)))) else (if code < 12 then (if code < 11 then (if code == 9 then (-69202688 : Int) else default) else (if code == 11 then (-64005712 : Int) else default)) else (if code < 14 then (if code == 12 then (138126104 : Int) else default) else (if code < 15 then (if code == 14 then (80766208 : Int) else default) else (if code == 15 then (-26965464 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (238833992 : Int) else default) else (if code == 17 then (-321305232 : Int) else default)) else (if code < 28 then (if code == 27 then (43784760 : Int) else default) else (if code < 29 then (if code == 28 then (-136261488 : Int) else default) else (if code == 29 then (58917928 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (-342972936 : Int) else default) else (if code == 31 then (-101056456 : Int) else default)) else (if code < 34 then (if code == 32 then (198860344 : Int) else default) else (if code < 35 then (if code == 34 then (239153160 : Int) else default) else (if code == 35 then (5367056 : Int) else default)))))

private def g21_35 (code : Nat) : Int :=
  if code < 16 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (4221280 : Int) else default) else (if code == 1 then (-603040 : Int) else default)) else (if code < 6 then (if code == 3 then (-120608 : Int) else default) else (if code < 7 then (if code == 6 then (1206080 : Int) else default) else (if code == 7 then (-5487664 : Int) else default)))) else (if code < 12 then (if code < 11 then (if code == 9 then (-1507600 : Int) else default) else (if code == 11 then (-1447296 : Int) else default)) else (if code < 14 then (if code == 12 then (3015200 : Int) else default) else (if code < 15 then (if code == 14 then (1929728 : Int) else default) else (if code == 15 then (-663344 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (5367056 : Int) else default) else (if code == 17 then (-7236480 : Int) else default)) else (if code < 28 then (if code == 27 then (1025168 : Int) else default) else (if code < 29 then (if code == 28 then (-3075504 : Int) else default) else (if code == 29 then (1326688 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (-7718912 : Int) else default) else (if code == 31 then (-2291552 : Int) else default)) else (if code < 34 then (if code == 32 then (4462496 : Int) else default) else (if code < 35 then (if code == 34 then (5367056 : Int) else default) else (if code == 35 then (120608 : Int) else default)))))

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
  | 35 => g21_35 y
  | _ => 0

private def g22_0 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (95509904 : Int) else default) else (if code == 1 then (-619811248 : Int) else default)) else (if code < 4 then (if code == 3 then (-133233576 : Int) else default) else (if code < 6 then (if code == 4 then (-2811788 : Int) else default) else (if code == 6 then (472533880 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (193527628 : Int) else default) else (if code == 10 then (237270068 : Int) else default)) else (if code < 12 then (if code == 11 then (278808656 : Int) else default) else (if code < 13 then (if code == 12 then (-445145456 : Int) else default) else (if code == 13 then (163631384 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (-228941076 : Int) else default) else (if code == 15 then (421663172 : Int) else default)) else (if code < 27 then (if code == 17 then (-745521364 : Int) else default) else (if code < 28 then (if code == 27 then (-240081856 : Int) else default) else (if code == 28 then (-469326900 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (164132948 : Int) else default) else (if code < 31 then (if code == 30 then (-5927544 : Int) else default) else (if code == 31 then (502232528 : Int) else default))) else (if code < 33 then (if code == 32 then (-15746080 : Int) else default) else (if code < 35 then (if code == 33 then (41736184 : Int) else default) else (if code == 35 then (-185700200 : Int) else default)))))

private def g22_1 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-619811248 : Int) else default) else (if code == 1 then (4022754344 : Int) else default)) else (if code < 4 then (if code == 3 then (869529192 : Int) else default) else (if code < 6 then (if code == 4 then (28558684 : Int) else default) else (if code == 6 then (-3068962400 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-1254669416 : Int) else default) else (if code == 10 then (-1540499968 : Int) else default)) else (if code < 12 then (if code == 11 then (-1824795364 : Int) else default) else (if code < 13 then (if code == 12 then (2892943900 : Int) else default) else (if code == 13 then (-1063603996 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (1478838060 : Int) else default) else (if code == 15 then (-2716986328 : Int) else default)) else (if code < 27 then (if code == 17 then (4847142776 : Int) else default) else (if code < 28 then (if code == 27 then (1569058652 : Int) else default) else (if code == 28 then (3061408476 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (-1066613380 : Int) else default) else (if code < 31 then (if code == 30 then (70629132 : Int) else default) else (if code == 31 then (-3270530200 : Int) else default))) else (if code < 33 then (if code == 32 then (82788524 : Int) else default) else (if code < 35 then (if code == 33 then (-273793016 : Int) else default) else (if code == 35 then (1196016892 : Int) else default)))))

private def g22_3 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-133233576 : Int) else default) else (if code == 1 then (869529192 : Int) else default)) else (if code < 4 then (if code == 3 then (234959844 : Int) else default) else (if code < 6 then (if code == 4 then (107038302 : Int) else default) else (if code == 6 then (-683722620 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-257689782 : Int) else default) else (if code == 10 then (-338350362 : Int) else default)) else (if code < 12 then (if code == 11 then (-543603984 : Int) else default) else (if code < 13 then (if code == 12 then (662702544 : Int) else default) else (if code == 13 then (-245447076 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (250622274 : Int) else default) else (if code == 15 then (-394251858 : Int) else default)) else (if code < 27 then (if code == 17 then (1130821146 : Int) else default) else (if code < 28 then (if code == 27 then (445388664 : Int) else default) else (if code == 28 then (811826610 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (-243691602 : Int) else default) else (if code < 31 then (if code == 30 then (329892276 : Int) else default) else (if code == 31 then (-813536472 : Int) else default))) else (if code < 33 then (if code == 32 then (-171990840 : Int) else default) else (if code < 35 then (if code == 33 then (-87682476 : Int) else default) else (if code == 35 then (168206220 : Int) else default)))))

private def g22_4 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-2811788 : Int) else default) else (if code == 1 then (28558684 : Int) else default)) else (if code < 4 then (if code == 3 then (107038302 : Int) else default) else (if code < 6 then (if code == 4 then (216626249 : Int) else default) else (if code == 6 then (-65469250 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (20081579 : Int) else default) else (if code == 10 then (-22452563 : Int) else default)) else (if code < 12 then (if code == 11 then (-333023264 : Int) else default) else (if code < 13 then (if code == 12 then (100753520 : Int) else default) else (if code == 13 then (-40907846 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (-137622345 : Int) else default) else (if code == 15 then (394894297 : Int) else default)) else (if code < 27 then (if code == 17 then (212712451 : Int) else default) else (if code < 28 then (if code == 27 then (239078812 : Int) else default) else (if code == 28 then (343787871 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (-35766815 : Int) else default) else (if code < 31 then (if code == 30 then (675583902 : Int) else default) else (if code == 31 then (-251952260 : Int) else default))) else (if code < 33 then (if code == 32 then (-406844396 : Int) else default) else (if code < 35 then (if code == 33 then (-63098266 : Int) else default) else (if code == 35 then (-185297518 : Int) else default)))))

private def g22_6 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (472533880 : Int) else default) else (if code == 1 then (-3068962400 : Int) else default)) else (if code < 4 then (if code == 3 then (-683722620 : Int) else default) else (if code < 6 then (if code == 4 then (-65469250 : Int) else default) else (if code == 6 then (2350130300 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (951337310 : Int) else default) else (if code == 10 then (1177572970 : Int) else default)) else (if code < 12 then (if code == 11 then (1456738780 : Int) else default) else (if code < 13 then (if code == 12 then (-2223219460 : Int) else default) else (if code == 13 then (818156920 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (-1098310710 : Int) else default) else (if code == 15 then (1989194410 : Int) else default)) else (if code < 27 then (if code == 17 then (-3733876370 : Int) else default) else (if code < 28 then (if code == 27 then (-1243042220 : Int) else default) else (if code == 28 then (-2400552630 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (819410830 : Int) else default) else (if code < 31 then (if code == 30 then (-190138200 : Int) else default) else (if code == 31 then (2541256480 : Int) else default))) else (if code < 33 then (if code == 32 then (19074580 : Int) else default) else (if code < 35 then (if code == 33 then (221220020 : Int) else default) else (if code == 35 then (-873328960 : Int) else default)))))

private def g22_9 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (193527628 : Int) else default) else (if code == 1 then (-1254669416 : Int) else default)) else (if code < 4 then (if code == 3 then (-257689782 : Int) else default) else (if code < 6 then (if code == 4 then (20081579 : Int) else default) else (if code == 6 then (951337310 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (395205671 : Int) else default) else (if code == 10 then (478928821 : Int) else default)) else (if code < 12 then (if code == 11 then (526269562 : Int) else default) else (if code < 13 then (if code == 12 then (-891544822 : Int) else default) else (if code == 13 then (327262768 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (-481079487 : Int) else default) else (if code == 15 then (902887069 : Int) else default)) else (if code < 27 then (if code == 17 then (-1487907953 : Int) else default) else (if code < 28 then (if code == 27 then (-458847242 : Int) else default) else (if code == 28 then (-911694735 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (328892851 : Int) else default) else (if code < 31 then (if code == 30 then (68395152 : Int) else default) else (if code == 31 then (989418136 : Int) else default))) else (if code < 33 then (if code == 32 then (-80394650 : Int) else default) else (if code < 35 then (if code == 33 then (77202818 : Int) else default) else (if code == 35 then (-398986420 : Int) else default)))))

private def g22_10 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (237270068 : Int) else default) else (if code == 1 then (-1540499968 : Int) else default)) else (if code < 4 then (if code == 3 then (-338350362 : Int) else default) else (if code < 6 then (if code == 4 then (-22452563 : Int) else default) else (if code == 6 then (1177572970 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (478928821 : Int) else default) else (if code == 10 then (590541959 : Int) else default)) else (if code < 12 then (if code == 11 then (715830290 : Int) else default) else (if code < 13 then (if code == 12 then (-1112111294 : Int) else default) else (if code == 13 then (409078460 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (-558434289 : Int) else default) else (if code == 15 then (1018421495 : Int) else default)) else (if code < 27 then (if code == 17 then (-1865684275 : Int) else default) else (if code < 28 then (if code == 27 then (-612994522 : Int) else default) else (if code == 28 then (-1189492689 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (409956197 : Int) else default) else (if code < 31 then (if code == 30 then (-62969004 : Int) else default) else (if code == 31 then (1264609472 : Int) else default))) else (if code < 33 then (if code == 32 then (-10023706 : Int) else default) else (if code < 35 then (if code == 33 then (108102190 : Int) else default) else (if code == 35 then (-447698888 : Int) else default)))))

private def g22_11 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (278808656 : Int) else default) else (if code == 1 then (-1824795364 : Int) else default)) else (if code < 4 then (if code == 3 then (-543603984 : Int) else default) else (if code < 6 then (if code == 4 then (-333023264 : Int) else default) else (if code == 6 then (1456738780 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (526269562 : Int) else default) else (if code == 10 then (715830290 : Int) else default)) else (if code < 12 then (if code == 11 then (1301109782 : Int) else default) else (if code < 13 then (if code == 12 then (-1430923466 : Int) else default) else (if code == 13 then (531801998 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (-451772076 : Int) else default) else (if code == 15 then (619940174 : Int) else default)) else (if code < 27 then (if code == 17 then (-2462442598 : Int) else default) else (if code < 28 then (if code == 27 then (-1048853554 : Int) else default) else (if code == 28 then (-1864996644 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (525532448 : Int) else default) else (if code < 31 then (if code == 30 then (-1030417542 : Int) else default) else (if code == 31 then (1821846908 : Int) else default))) else (if code < 33 then (if code == 32 then (564996614 : Int) else default) else (if code < 35 then (if code == 33 then (214638928 : Int) else default) else (if code == 35 then (-255941798 : Int) else default)))))

private def g22_12 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-445145456 : Int) else default) else (if code == 1 then (2892943900 : Int) else default)) else (if code < 4 then (if code == 3 then (662702544 : Int) else default) else (if code < 6 then (if code == 4 then (100753520 : Int) else default) else (if code == 6 then (-2223219460 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-891544822 : Int) else default) else (if code == 10 then (-1112111294 : Int) else default)) else (if code < 12 then (if code == 11 then (-1430923466 : Int) else default) else (if code < 13 then (if code == 12 then (2110177622 : Int) else default) else (if code == 13 then (-777249074 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (1008599172 : Int) else default) else (if code == 15 then (-1800393602 : Int) else default)) else (if code < 27 then (if code == 17 then (3551884714 : Int) else default) else (if code < 28 then (if code == 27 then (1212864814 : Int) else default) else (if code == 28 then (2320963596 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (-777499856 : Int) else default) else (if code < 31 then (if code == 30 then (301006650 : Int) else default) else (if code == 31 then (-2436764036 : Int) else default))) else (if code < 33 then (if code == 32 then (-91474586 : Int) else default) else (if code < 35 then (if code == 33 then (-219563344 : Int) else default) else (if code == 35 then (788283482 : Int) else default)))))

private def g22_13 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (163631384 : Int) else default) else (if code == 1 then (-1063603996 : Int) else default)) else (if code < 4 then (if code == 3 then (-245447076 : Int) else default) else (if code < 6 then (if code == 4 then (-40907846 : Int) else default) else (if code == 6 then (818156920 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (327262768 : Int) else default) else (if code == 10 then (409078460 : Int) else default)) else (if code < 12 then (if code == 11 then (531801998 : Int) else default) else (if code < 13 then (if code == 12 then (-777249074 : Int) else default) else (if code == 13 then (286354922 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (-368170614 : Int) else default) else (if code == 15 then (654525536 : Int) else default)) else (if code < 27 then (if code == 17 then (-1309051072 : Int) else default) else (if code < 28 then (if code == 27 then (-449986306 : Int) else default) else (if code == 28 then (-859064766 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (286354922 : Int) else default) else (if code < 31 then (if code == 30 then (-122723538 : Int) else default) else (if code == 31 then (899972612 : Int) else default))) else (if code < 33 then (if code == 32 then (40907846 : Int) else default) else (if code < 35 then (if code == 33 then (81815692 : Int) else default) else (if code == 35 then (-286354922 : Int) else default)))))

private def g22_14 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-228941076 : Int) else default) else (if code == 1 then (1478838060 : Int) else default)) else (if code < 4 then (if code == 3 then (250622274 : Int) else default) else (if code < 6 then (if code == 4 then (-137622345 : Int) else default) else (if code == 6 then (-1098310710 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-481079487 : Int) else default) else (if code == 10 then (-558434289 : Int) else default)) else (if code < 12 then (if code == 11 then (-451772076 : Int) else default) else (if code < 13 then (if code == 12 then (1008599172 : Int) else default) else (if code == 13 then (-368170614 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (645022497 : Int) else default) else (if code == 15 then (-1282282197 : Int) else default)) else (if code < 27 then (if code == 17 then (1659868329 : Int) else default) else (if code < 28 then (if code == 27 then (420811944 : Int) else default) else (if code == 28 then (905014761 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (-372810081 : Int) else default) else (if code < 31 then (if code == 30 then (-436064370 : Int) else default) else (if code == 31 then (-1045760436 : Int) else default))) else (if code < 33 then (if code == 32 then (309282624 : Int) else default) else (if code < 35 then (if code == 33 then (-58796934 : Int) else default) else (if code == 35 then (572307162 : Int) else default)))))

private def g22_15 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (421663172 : Int) else default) else (if code == 1 then (-2716986328 : Int) else default)) else (if code < 4 then (if code == 3 then (-394251858 : Int) else default) else (if code < 6 then (if code == 4 then (394894297 : Int) else default) else (if code == 6 then (1989194410 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (902887069 : Int) else default) else (if code == 10 then (1018421495 : Int) else default)) else (if code < 12 then (if code == 11 then (619940174 : Int) else default) else (if code < 13 then (if code == 12 then (-1800393602 : Int) else default) else (if code == 13 then (654525536 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (-1282282197 : Int) else default) else (if code == 15 then (2627712143 : Int) else default)) else (if code < 27 then (if code == 17 then (-2932556011 : Int) else default) else (if code < 28 then (if code == 27 then (-623527198 : Int) else default) else (if code == 28 then (-1451354373 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (666437681 : Int) else default) else (if code < 31 then (if code == 30 then (1244243616 : Int) else default) else (if code == 31 then (1771188776 : Int) else default))) else (if code < 33 then (if code == 32 then (-835643662 : Int) else default) else (if code < 35 then (if code == 33 then (67885846 : Int) else default) else (if code == 35 then (-1178659916 : Int) else default)))))

private def g22_17 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-745521364 : Int) else default) else (if code == 1 then (4847142776 : Int) else default)) else (if code < 4 then (if code == 3 then (1130821146 : Int) else default) else (if code < 6 then (if code == 4 then (212712451 : Int) else default) else (if code == 6 then (-3733876370 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-1487907953 : Int) else default) else (if code == 10 then (-1865684275 : Int) else default)) else (if code < 12 then (if code == 11 then (-2462442598 : Int) else default) else (if code < 13 then (if code == 12 then (3551884714 : Int) else default) else (if code == 13 then (-1309051072 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (1659868329 : Int) else default) else (if code == 15 then (-2932556011 : Int) else default)) else (if code < 27 then (if code == 17 then (5987368247 : Int) else default) else (if code < 28 then (if code == 27 then (2078396726 : Int) else default) else (if code == 28 then (3954112281 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (-1308424117 : Int) else default) else (if code < 31 then (if code == 30 then (641272128 : Int) else default) else (if code == 31 then (-4129207432 : Int) else default))) else (if code < 33 then (if code == 32 then (-235909786 : Int) else default) else (if code < 35 then (if code == 33 then (-380284142 : Int) else default) else (if code == 35 then (1281465052 : Int) else default)))))

private def g22_27 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-240081856 : Int) else default) else (if code == 1 then (1569058652 : Int) else default)) else (if code < 4 then (if code == 3 then (445388664 : Int) else default) else (if code < 6 then (if code == 4 then (239078812 : Int) else default) else (if code == 6 then (-1243042220 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-458847242 : Int) else default) else (if code == 10 then (-612994522 : Int) else default)) else (if code < 12 then (if code == 11 then (-1048853554 : Int) else default) else (if code < 13 then (if code == 12 then (1212864814 : Int) else default) else (if code == 13 then (-449986306 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (420811944 : Int) else default) else (if code == 15 then (-623527198 : Int) else default)) else (if code < 27 then (if code == 17 then (2078396726 : Int) else default) else (if code < 28 then (if code == 27 then (852073334 : Int) else default) else (if code == 28 then (1533280560 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (-445723012 : Int) else default) else (if code < 31 then (if code == 30 then (738552906 : Int) else default) else (if code == 31 then (-1516561732 : Int) else default))) else (if code < 33 then (if code == 32 then (-396820690 : Int) else default) else (if code < 35 then (if code == 33 then (-171200456 : Int) else default) else (if code == 35 then (262401370 : Int) else default)))))

private def g22_28 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-469326900 : Int) else default) else (if code == 1 then (3061408476 : Int) else default)) else (if code < 4 then (if code == 3 then (811826610 : Int) else default) else (if code < 6 then (if code == 4 then (343787871 : Int) else default) else (if code == 6 then (-2400552630 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-911694735 : Int) else default) else (if code == 10 then (-1189492689 : Int) else default)) else (if code < 12 then (if code == 11 then (-1864996644 : Int) else default) else (if code < 13 then (if code == 12 then (2320963596 : Int) else default) else (if code == 13 then (-859064766 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (905014761 : Int) else default) else (if code == 15 then (-1451354373 : Int) else default)) else (if code < 27 then (if code == 17 then (3954112281 : Int) else default) else (if code < 28 then (if code == 27 then (1533280560 : Int) else default) else (if code == 28 then (2809042257 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (-853672953 : Int) else default) else (if code < 31 then (if code == 30 then (1058322678 : Int) else default) else (if code == 31 then (-2829321348 : Int) else default))) else (if code < 33 then (if code == 32 then (-543284952 : Int) else default) else (if code < 35 then (if code == 33 then (-299365206 : Int) else default) else (if code == 35 then (621824994 : Int) else default)))))

private def g22_29 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (164132948 : Int) else default) else (if code == 1 then (-1066613380 : Int) else default)) else (if code < 4 then (if code == 3 then (-243691602 : Int) else default) else (if code < 6 then (if code == 4 then (-35766815 : Int) else default) else (if code == 6 then (819410830 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (328892851 : Int) else default) else (if code == 10 then (409956197 : Int) else default)) else (if code < 12 then (if code == 11 then (525532448 : Int) else default) else (if code < 13 then (if code == 12 then (-777499856 : Int) else default) else (if code == 13 then (286354922 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (-372810081 : Int) else default) else (if code == 15 then (666437681 : Int) else default)) else (if code < 27 then (if code == 17 then (-1308424117 : Int) else default) else (if code < 28 then (if code == 27 then (-445723012 : Int) else default) else (if code == 28 then (-853672953 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (286480313 : Int) else default) else (if code < 31 then (if code == 30 then (-106673490 : Int) else default) else (if code == 31 then (896963228 : Int) else default))) else (if code < 33 then (if code == 32 then (31127348 : Int) else default) else (if code < 35 then (if code == 33 then (80561782 : Int) else default) else (if code == 35 then (-291872126 : Int) else default)))))

private def g22_30 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-5927544 : Int) else default) else (if code == 1 then (70629132 : Int) else default)) else (if code < 4 then (if code == 3 then (329892276 : Int) else default) else (if code < 6 then (if code == 4 then (675583902 : Int) else default) else (if code == 6 then (-190138200 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (68395152 : Int) else default) else (if code == 10 then (-62969004 : Int) else default)) else (if code < 12 then (if code == 11 then (-1030417542 : Int) else default) else (if code < 13 then (if code == 12 then (301006650 : Int) else default) else (if code == 13 then (-122723538 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (-436064370 : Int) else default) else (if code == 15 then (1244243616 : Int) else default)) else (if code < 27 then (if code == 17 then (641272128 : Int) else default) else (if code < 28 then (if code == 27 then (738552906 : Int) else default) else (if code == 28 then (1058322678 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (-106673490 : Int) else default) else (if code < 31 then (if code == 30 then (2107001946 : Int) else default) else (if code == 31 then (-770903700 : Int) else default))) else (if code < 33 then (if code == 32 then (-1269435678 : Int) else default) else (if code < 35 then (if code == 33 then (-195564348 : Int) else default) else (if code == 35 then (-583478574 : Int) else default)))))

private def g22_31 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (502232528 : Int) else default) else (if code == 1 then (-3270530200 : Int) else default)) else (if code < 4 then (if code == 3 then (-813536472 : Int) else default) else (if code < 6 then (if code == 4 then (-251952260 : Int) else default) else (if code == 6 then (2541256480 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (989418136 : Int) else default) else (if code == 10 then (1264609472 : Int) else default)) else (if code < 12 then (if code == 11 then (1821846908 : Int) else default) else (if code < 13 then (if code == 12 then (-2436764036 : Int) else default) else (if code == 13 then (899972612 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (-1045760436 : Int) else default) else (if code == 15 then (1771188776 : Int) else default)) else (if code < 27 then (if code == 17 then (-4129207432 : Int) else default) else (if code < 28 then (if code == 27 then (-1516561732 : Int) else default) else (if code == 28 then (-2829321348 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (896963228 : Int) else default) else (if code < 31 then (if code == 30 then (-770903700 : Int) else default) else (if code == 31 then (2900710568 : Int) else default))) else (if code < 33 then (if code == 32 then (363299468 : Int) else default) else (if code < 35 then (if code == 33 then (287228872 : Int) else default) else (if code == 35 then (-767559716 : Int) else default)))))

private def g22_32 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-15746080 : Int) else default) else (if code == 1 then (82788524 : Int) else default)) else (if code < 4 then (if code == 3 then (-171990840 : Int) else default) else (if code < 6 then (if code == 4 then (-406844396 : Int) else default) else (if code == 6 then (19074580 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-80394650 : Int) else default) else (if code == 10 then (-10023706 : Int) else default)) else (if code < 12 then (if code == 11 then (564996614 : Int) else default) else (if code < 13 then (if code == 12 then (-91474586 : Int) else default) else (if code == 13 then (40907846 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (309282624 : Int) else default) else (if code == 15 then (-835643662 : Int) else default)) else (if code < 27 then (if code == 17 then (-235909786 : Int) else default) else (if code < 28 then (if code == 27 then (-396820690 : Int) else default) else (if code == 28 then (-543284952 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (31127348 : Int) else default) else (if code < 31 then (if code == 30 then (-1269435678 : Int) else default) else (if code == 31 then (363299468 : Int) else default))) else (if code < 33 then (if code == 32 then (768722822 : Int) else default) else (if code < 35 then (if code == 33 then (109492936 : Int) else default) else (if code == 35 then (389434066 : Int) else default)))))

private def g22_33 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (41736184 : Int) else default) else (if code == 1 then (-273793016 : Int) else default)) else (if code < 4 then (if code == 3 then (-87682476 : Int) else default) else (if code < 6 then (if code == 4 then (-63098266 : Int) else default) else (if code == 6 then (221220020 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (77202818 : Int) else default) else (if code == 10 then (108102190 : Int) else default)) else (if code < 12 then (if code == 11 then (214638928 : Int) else default) else (if code < 13 then (if code == 12 then (-219563344 : Int) else default) else (if code == 13 then (81815692 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (-58796934 : Int) else default) else (if code == 15 then (67885846 : Int) else default)) else (if code < 27 then (if code == 17 then (-380284142 : Int) else default) else (if code < 28 then (if code == 27 then (-171200456 : Int) else default) else (if code == 28 then (-299365206 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (80561782 : Int) else default) else (if code < 31 then (if code == 30 then (-195564348 : Int) else default) else (if code == 31 then (287228872 : Int) else default))) else (if code < 33 then (if code == 32 then (109492936 : Int) else default) else (if code < 35 then (if code == 33 then (35915012 : Int) else default) else (if code == 35 then (-26643652 : Int) else default)))))

private def g22_35 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-185700200 : Int) else default) else (if code == 1 then (1196016892 : Int) else default)) else (if code < 4 then (if code == 3 then (168206220 : Int) else default) else (if code < 6 then (if code == 4 then (-185297518 : Int) else default) else (if code == 6 then (-873328960 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-398986420 : Int) else default) else (if code == 10 then (-447698888 : Int) else default)) else (if code < 12 then (if code == 11 then (-255941798 : Int) else default) else (if code < 13 then (if code == 12 then (788283482 : Int) else default) else (if code == 13 then (-286354922 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (572307162 : Int) else default) else (if code == 15 then (-1178659916 : Int) else default)) else (if code < 27 then (if code == 17 then (1281465052 : Int) else default) else (if code < 28 then (if code == 27 then (262401370 : Int) else default) else (if code == 28 then (621824994 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (-291872126 : Int) else default) else (if code < 31 then (if code == 30 then (-583478574 : Int) else default) else (if code == 31 then (-767559716 : Int) else default))) else (if code < 33 then (if code == 32 then (389434066 : Int) else default) else (if code < 35 then (if code == 33 then (-26643652 : Int) else default) else (if code == 35 then (529111898 : Int) else default)))))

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
  | 33 => g22_33 y
  | 35 => g22_35 y
  | _ => 0

private def g45_0 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (864688 : Int) else default) else (if code == 1 then (1576784 : Int) else default)) else (if code < 4 then (if code == 3 then (1576784 : Int) else default) else (if code == 4 then (2136288 : Int) else default))) else (if code < 14 then (if code < 11 then (if code == 9 then (-4170848 : Int) else default) else (if code == 11 then (4628624 : Int) else default)) else (if code < 15 then (if code == 14 then (-406912 : Int) else default) else (if code < 16 then (if code == 15 then (4628624 : Int) else default) else (if code == 16 then (-406912 : Int) else default))))) else (if code < 31 then (if code < 28 then (if code < 27 then (if code == 17 then (406912 : Int) else default) else (if code == 27 then (3204432 : Int) else default)) else (if code < 29 then (if code == 28 then (2187152 : Int) else default) else (if code < 30 then (if code == 29 then (2085424 : Int) else default) else (if code == 30 then (2187152 : Int) else default)))) else (if code < 33 then (if code < 32 then (if code == 31 then (6510592 : Int) else default) else (if code == 32 then (-6205408 : Int) else default)) else (if code < 34 then (if code == 33 then (2085424 : Int) else default) else (if code < 35 then (if code == 34 then (-6205408 : Int) else default) else (if code == 35 then (762960 : Int) else default)))))

private def g45_1 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (1576784 : Int) else default) else (if code == 1 then (2875312 : Int) else default)) else (if code < 4 then (if code == 3 then (2875312 : Int) else default) else (if code == 4 then (3895584 : Int) else default))) else (if code < 14 then (if code < 11 then (if code == 9 then (-7605664 : Int) else default) else (if code == 11 then (8440432 : Int) else default)) else (if code < 15 then (if code == 14 then (-742016 : Int) else default) else (if code < 16 then (if code == 15 then (8440432 : Int) else default) else (if code == 16 then (-742016 : Int) else default))))) else (if code < 31 then (if code < 28 then (if code < 27 then (if code == 17 then (742016 : Int) else default) else (if code == 27 then (5843376 : Int) else default)) else (if code < 29 then (if code == 28 then (3988336 : Int) else default) else (if code < 30 then (if code == 29 then (3802832 : Int) else default) else (if code == 30 then (3988336 : Int) else default)))) else (if code < 33 then (if code < 32 then (if code == 31 then (11872256 : Int) else default) else (if code == 32 then (-11315744 : Int) else default)) else (if code < 34 then (if code == 33 then (3802832 : Int) else default) else (if code < 35 then (if code == 34 then (-11315744 : Int) else default) else (if code == 35 then (1391280 : Int) else default)))))

private def g45_3 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (1576784 : Int) else default) else (if code == 1 then (2875312 : Int) else default)) else (if code < 4 then (if code == 3 then (2875312 : Int) else default) else (if code == 4 then (3895584 : Int) else default))) else (if code < 14 then (if code < 11 then (if code == 9 then (-7605664 : Int) else default) else (if code == 11 then (8440432 : Int) else default)) else (if code < 15 then (if code == 14 then (-742016 : Int) else default) else (if code < 16 then (if code == 15 then (8440432 : Int) else default) else (if code == 16 then (-742016 : Int) else default))))) else (if code < 31 then (if code < 28 then (if code < 27 then (if code == 17 then (742016 : Int) else default) else (if code == 27 then (5843376 : Int) else default)) else (if code < 29 then (if code == 28 then (3988336 : Int) else default) else (if code < 30 then (if code == 29 then (3802832 : Int) else default) else (if code == 30 then (3988336 : Int) else default)))) else (if code < 33 then (if code < 32 then (if code == 31 then (11872256 : Int) else default) else (if code == 32 then (-11315744 : Int) else default)) else (if code < 34 then (if code == 33 then (3802832 : Int) else default) else (if code < 35 then (if code == 34 then (-11315744 : Int) else default) else (if code == 35 then (1391280 : Int) else default)))))

private def g45_4 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (2136288 : Int) else default) else (if code == 1 then (3895584 : Int) else default)) else (if code < 4 then (if code == 3 then (3895584 : Int) else default) else (if code == 4 then (5277888 : Int) else default))) else (if code < 14 then (if code < 11 then (if code == 9 then (-10304448 : Int) else default) else (if code == 11 then (11435424 : Int) else default)) else (if code < 15 then (if code == 14 then (-1005312 : Int) else default) else (if code < 16 then (if code == 15 then (11435424 : Int) else default) else (if code == 16 then (-1005312 : Int) else default))))) else (if code < 31 then (if code < 28 then (if code < 27 then (if code == 17 then (1005312 : Int) else default) else (if code == 27 then (7916832 : Int) else default)) else (if code < 29 then (if code == 28 then (5403552 : Int) else default) else (if code < 30 then (if code == 29 then (5152224 : Int) else default) else (if code == 30 then (5403552 : Int) else default)))) else (if code < 33 then (if code < 32 then (if code == 31 then (16084992 : Int) else default) else (if code == 32 then (-15331008 : Int) else default)) else (if code < 34 then (if code == 33 then (5152224 : Int) else default) else (if code < 35 then (if code == 34 then (-15331008 : Int) else default) else (if code == 35 then (1884960 : Int) else default)))))

private def g45_9 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-4170848 : Int) else default) else (if code == 1 then (-7605664 : Int) else default)) else (if code < 4 then (if code == 3 then (-7605664 : Int) else default) else (if code == 4 then (-10304448 : Int) else default))) else (if code < 14 then (if code < 11 then (if code == 9 then (20118208 : Int) else default) else (if code == 11 then (-22326304 : Int) else default)) else (if code < 15 then (if code == 14 then (1962752 : Int) else default) else (if code < 16 then (if code == 15 then (-22326304 : Int) else default) else (if code == 16 then (1962752 : Int) else default))))) else (if code < 31 then (if code < 28 then (if code < 27 then (if code == 17 then (-1962752 : Int) else default) else (if code == 27 then (-15456672 : Int) else default)) else (if code < 29 then (if code == 28 then (-10549792 : Int) else default) else (if code < 30 then (if code == 29 then (-10059104 : Int) else default) else (if code == 30 then (-10549792 : Int) else default)))) else (if code < 33 then (if code < 32 then (if code == 31 then (-31404032 : Int) else default) else (if code == 32 then (29931968 : Int) else default)) else (if code < 34 then (if code == 33 then (-10059104 : Int) else default) else (if code < 35 then (if code == 34 then (29931968 : Int) else default) else (if code == 35 then (-3680160 : Int) else default)))))

private def g45_11 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (4628624 : Int) else default) else (if code == 1 then (8440432 : Int) else default)) else (if code < 4 then (if code == 3 then (8440432 : Int) else default) else (if code == 4 then (11435424 : Int) else default))) else (if code < 14 then (if code < 11 then (if code == 9 then (-22326304 : Int) else default) else (if code == 11 then (24776752 : Int) else default)) else (if code < 15 then (if code == 14 then (-2178176 : Int) else default) else (if code < 16 then (if code == 15 then (24776752 : Int) else default) else (if code == 16 then (-2178176 : Int) else default))))) else (if code < 31 then (if code < 28 then (if code < 27 then (if code == 17 then (2178176 : Int) else default) else (if code == 27 then (17153136 : Int) else default)) else (if code < 29 then (if code == 28 then (11707696 : Int) else default) else (if code < 30 then (if code == 29 then (11163152 : Int) else default) else (if code == 30 then (11707696 : Int) else default)))) else (if code < 33 then (if code < 32 then (if code == 31 then (34850816 : Int) else default) else (if code == 32 then (-33217184 : Int) else default)) else (if code < 34 then (if code == 33 then (11163152 : Int) else default) else (if code < 35 then (if code == 34 then (-33217184 : Int) else default) else (if code == 35 then (4084080 : Int) else default)))))

private def g45_14 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-406912 : Int) else default) else (if code == 1 then (-742016 : Int) else default)) else (if code < 4 then (if code == 3 then (-742016 : Int) else default) else (if code == 4 then (-1005312 : Int) else default))) else (if code < 14 then (if code < 11 then (if code == 9 then (1962752 : Int) else default) else (if code == 11 then (-2178176 : Int) else default)) else (if code < 15 then (if code == 14 then (191488 : Int) else default) else (if code < 16 then (if code == 15 then (-2178176 : Int) else default) else (if code == 16 then (191488 : Int) else default))))) else (if code < 31 then (if code < 28 then (if code < 27 then (if code == 17 then (-191488 : Int) else default) else (if code == 27 then (-1507968 : Int) else default)) else (if code < 29 then (if code == 28 then (-1029248 : Int) else default) else (if code < 30 then (if code == 29 then (-981376 : Int) else default) else (if code == 30 then (-1029248 : Int) else default)))) else (if code < 33 then (if code < 32 then (if code == 31 then (-3063808 : Int) else default) else (if code == 32 then (2920192 : Int) else default)) else (if code < 34 then (if code == 33 then (-981376 : Int) else default) else (if code < 35 then (if code == 34 then (2920192 : Int) else default) else (if code == 35 then (-359040 : Int) else default)))))

private def g45_15 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (4628624 : Int) else default) else (if code == 1 then (8440432 : Int) else default)) else (if code < 4 then (if code == 3 then (8440432 : Int) else default) else (if code == 4 then (11435424 : Int) else default))) else (if code < 14 then (if code < 11 then (if code == 9 then (-22326304 : Int) else default) else (if code == 11 then (24776752 : Int) else default)) else (if code < 15 then (if code == 14 then (-2178176 : Int) else default) else (if code < 16 then (if code == 15 then (24776752 : Int) else default) else (if code == 16 then (-2178176 : Int) else default))))) else (if code < 31 then (if code < 28 then (if code < 27 then (if code == 17 then (2178176 : Int) else default) else (if code == 27 then (17153136 : Int) else default)) else (if code < 29 then (if code == 28 then (11707696 : Int) else default) else (if code < 30 then (if code == 29 then (11163152 : Int) else default) else (if code == 30 then (11707696 : Int) else default)))) else (if code < 33 then (if code < 32 then (if code == 31 then (34850816 : Int) else default) else (if code == 32 then (-33217184 : Int) else default)) else (if code < 34 then (if code == 33 then (11163152 : Int) else default) else (if code < 35 then (if code == 34 then (-33217184 : Int) else default) else (if code == 35 then (4084080 : Int) else default)))))

private def g45_16 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-406912 : Int) else default) else (if code == 1 then (-742016 : Int) else default)) else (if code < 4 then (if code == 3 then (-742016 : Int) else default) else (if code == 4 then (-1005312 : Int) else default))) else (if code < 14 then (if code < 11 then (if code == 9 then (1962752 : Int) else default) else (if code == 11 then (-2178176 : Int) else default)) else (if code < 15 then (if code == 14 then (191488 : Int) else default) else (if code < 16 then (if code == 15 then (-2178176 : Int) else default) else (if code == 16 then (191488 : Int) else default))))) else (if code < 31 then (if code < 28 then (if code < 27 then (if code == 17 then (-191488 : Int) else default) else (if code == 27 then (-1507968 : Int) else default)) else (if code < 29 then (if code == 28 then (-1029248 : Int) else default) else (if code < 30 then (if code == 29 then (-981376 : Int) else default) else (if code == 30 then (-1029248 : Int) else default)))) else (if code < 33 then (if code < 32 then (if code == 31 then (-3063808 : Int) else default) else (if code == 32 then (2920192 : Int) else default)) else (if code < 34 then (if code == 33 then (-981376 : Int) else default) else (if code < 35 then (if code == 34 then (2920192 : Int) else default) else (if code == 35 then (-359040 : Int) else default)))))

private def g45_17 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (406912 : Int) else default) else (if code == 1 then (742016 : Int) else default)) else (if code < 4 then (if code == 3 then (742016 : Int) else default) else (if code == 4 then (1005312 : Int) else default))) else (if code < 14 then (if code < 11 then (if code == 9 then (-1962752 : Int) else default) else (if code == 11 then (2178176 : Int) else default)) else (if code < 15 then (if code == 14 then (-191488 : Int) else default) else (if code < 16 then (if code == 15 then (2178176 : Int) else default) else (if code == 16 then (-191488 : Int) else default))))) else (if code < 31 then (if code < 28 then (if code < 27 then (if code == 17 then (191488 : Int) else default) else (if code == 27 then (1507968 : Int) else default)) else (if code < 29 then (if code == 28 then (1029248 : Int) else default) else (if code < 30 then (if code == 29 then (981376 : Int) else default) else (if code == 30 then (1029248 : Int) else default)))) else (if code < 33 then (if code < 32 then (if code == 31 then (3063808 : Int) else default) else (if code == 32 then (-2920192 : Int) else default)) else (if code < 34 then (if code == 33 then (981376 : Int) else default) else (if code < 35 then (if code == 34 then (-2920192 : Int) else default) else (if code == 35 then (359040 : Int) else default)))))

private def g45_27 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (3204432 : Int) else default) else (if code == 1 then (5843376 : Int) else default)) else (if code < 4 then (if code == 3 then (5843376 : Int) else default) else (if code == 4 then (7916832 : Int) else default))) else (if code < 14 then (if code < 11 then (if code == 9 then (-15456672 : Int) else default) else (if code == 11 then (17153136 : Int) else default)) else (if code < 15 then (if code == 14 then (-1507968 : Int) else default) else (if code < 16 then (if code == 15 then (17153136 : Int) else default) else (if code == 16 then (-1507968 : Int) else default))))) else (if code < 31 then (if code < 28 then (if code < 27 then (if code == 17 then (1507968 : Int) else default) else (if code == 27 then (11875248 : Int) else default)) else (if code < 29 then (if code == 28 then (8105328 : Int) else default) else (if code < 30 then (if code == 29 then (7728336 : Int) else default) else (if code == 30 then (8105328 : Int) else default)))) else (if code < 33 then (if code < 32 then (if code == 31 then (24127488 : Int) else default) else (if code == 32 then (-22996512 : Int) else default)) else (if code < 34 then (if code == 33 then (7728336 : Int) else default) else (if code < 35 then (if code == 34 then (-22996512 : Int) else default) else (if code == 35 then (2827440 : Int) else default)))))

private def g45_28 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (2187152 : Int) else default) else (if code == 1 then (3988336 : Int) else default)) else (if code < 4 then (if code == 3 then (3988336 : Int) else default) else (if code == 4 then (5403552 : Int) else default))) else (if code < 14 then (if code < 11 then (if code == 9 then (-10549792 : Int) else default) else (if code == 11 then (11707696 : Int) else default)) else (if code < 15 then (if code == 14 then (-1029248 : Int) else default) else (if code < 16 then (if code == 15 then (11707696 : Int) else default) else (if code == 16 then (-1029248 : Int) else default))))) else (if code < 31 then (if code < 28 then (if code < 27 then (if code == 17 then (1029248 : Int) else default) else (if code == 27 then (8105328 : Int) else default)) else (if code < 29 then (if code == 28 then (5532208 : Int) else default) else (if code < 30 then (if code == 29 then (5274896 : Int) else default) else (if code == 30 then (5532208 : Int) else default)))) else (if code < 33 then (if code < 32 then (if code == 31 then (16467968 : Int) else default) else (if code == 32 then (-15696032 : Int) else default)) else (if code < 34 then (if code == 33 then (5274896 : Int) else default) else (if code < 35 then (if code == 34 then (-15696032 : Int) else default) else (if code == 35 then (1929840 : Int) else default)))))

private def g45_29 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (2085424 : Int) else default) else (if code == 1 then (3802832 : Int) else default)) else (if code < 4 then (if code == 3 then (3802832 : Int) else default) else (if code == 4 then (5152224 : Int) else default))) else (if code < 14 then (if code < 11 then (if code == 9 then (-10059104 : Int) else default) else (if code == 11 then (11163152 : Int) else default)) else (if code < 15 then (if code == 14 then (-981376 : Int) else default) else (if code < 16 then (if code == 15 then (11163152 : Int) else default) else (if code == 16 then (-981376 : Int) else default))))) else (if code < 31 then (if code < 28 then (if code < 27 then (if code == 17 then (981376 : Int) else default) else (if code == 27 then (7728336 : Int) else default)) else (if code < 29 then (if code == 28 then (5274896 : Int) else default) else (if code < 30 then (if code == 29 then (5029552 : Int) else default) else (if code == 30 then (5274896 : Int) else default)))) else (if code < 33 then (if code < 32 then (if code == 31 then (15702016 : Int) else default) else (if code == 32 then (-14965984 : Int) else default)) else (if code < 34 then (if code == 33 then (5029552 : Int) else default) else (if code < 35 then (if code == 34 then (-14965984 : Int) else default) else (if code == 35 then (1840080 : Int) else default)))))

private def g45_30 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (2187152 : Int) else default) else (if code == 1 then (3988336 : Int) else default)) else (if code < 4 then (if code == 3 then (3988336 : Int) else default) else (if code == 4 then (5403552 : Int) else default))) else (if code < 14 then (if code < 11 then (if code == 9 then (-10549792 : Int) else default) else (if code == 11 then (11707696 : Int) else default)) else (if code < 15 then (if code == 14 then (-1029248 : Int) else default) else (if code < 16 then (if code == 15 then (11707696 : Int) else default) else (if code == 16 then (-1029248 : Int) else default))))) else (if code < 31 then (if code < 28 then (if code < 27 then (if code == 17 then (1029248 : Int) else default) else (if code == 27 then (8105328 : Int) else default)) else (if code < 29 then (if code == 28 then (5532208 : Int) else default) else (if code < 30 then (if code == 29 then (5274896 : Int) else default) else (if code == 30 then (5532208 : Int) else default)))) else (if code < 33 then (if code < 32 then (if code == 31 then (16467968 : Int) else default) else (if code == 32 then (-15696032 : Int) else default)) else (if code < 34 then (if code == 33 then (5274896 : Int) else default) else (if code < 35 then (if code == 34 then (-15696032 : Int) else default) else (if code == 35 then (1929840 : Int) else default)))))

private def g45_31 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (6510592 : Int) else default) else (if code == 1 then (11872256 : Int) else default)) else (if code < 4 then (if code == 3 then (11872256 : Int) else default) else (if code == 4 then (16084992 : Int) else default))) else (if code < 14 then (if code < 11 then (if code == 9 then (-31404032 : Int) else default) else (if code == 11 then (34850816 : Int) else default)) else (if code < 15 then (if code == 14 then (-3063808 : Int) else default) else (if code < 16 then (if code == 15 then (34850816 : Int) else default) else (if code == 16 then (-3063808 : Int) else default))))) else (if code < 31 then (if code < 28 then (if code < 27 then (if code == 17 then (3063808 : Int) else default) else (if code == 27 then (24127488 : Int) else default)) else (if code < 29 then (if code == 28 then (16467968 : Int) else default) else (if code < 30 then (if code == 29 then (15702016 : Int) else default) else (if code == 30 then (16467968 : Int) else default)))) else (if code < 33 then (if code < 32 then (if code == 31 then (49020928 : Int) else default) else (if code == 32 then (-46723072 : Int) else default)) else (if code < 34 then (if code == 33 then (15702016 : Int) else default) else (if code < 35 then (if code == 34 then (-46723072 : Int) else default) else (if code == 35 then (5744640 : Int) else default)))))

private def g45_32 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-6205408 : Int) else default) else (if code == 1 then (-11315744 : Int) else default)) else (if code < 4 then (if code == 3 then (-11315744 : Int) else default) else (if code == 4 then (-15331008 : Int) else default))) else (if code < 14 then (if code < 11 then (if code == 9 then (29931968 : Int) else default) else (if code == 11 then (-33217184 : Int) else default)) else (if code < 15 then (if code == 14 then (2920192 : Int) else default) else (if code < 16 then (if code == 15 then (-33217184 : Int) else default) else (if code == 16 then (2920192 : Int) else default))))) else (if code < 31 then (if code < 28 then (if code < 27 then (if code == 17 then (-2920192 : Int) else default) else (if code == 27 then (-22996512 : Int) else default)) else (if code < 29 then (if code == 28 then (-15696032 : Int) else default) else (if code < 30 then (if code == 29 then (-14965984 : Int) else default) else (if code == 30 then (-15696032 : Int) else default)))) else (if code < 33 then (if code < 32 then (if code == 31 then (-46723072 : Int) else default) else (if code == 32 then (44532928 : Int) else default)) else (if code < 34 then (if code == 33 then (-14965984 : Int) else default) else (if code < 35 then (if code == 34 then (44532928 : Int) else default) else (if code == 35 then (-5475360 : Int) else default)))))

private def g45_33 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (2085424 : Int) else default) else (if code == 1 then (3802832 : Int) else default)) else (if code < 4 then (if code == 3 then (3802832 : Int) else default) else (if code == 4 then (5152224 : Int) else default))) else (if code < 14 then (if code < 11 then (if code == 9 then (-10059104 : Int) else default) else (if code == 11 then (11163152 : Int) else default)) else (if code < 15 then (if code == 14 then (-981376 : Int) else default) else (if code < 16 then (if code == 15 then (11163152 : Int) else default) else (if code == 16 then (-981376 : Int) else default))))) else (if code < 31 then (if code < 28 then (if code < 27 then (if code == 17 then (981376 : Int) else default) else (if code == 27 then (7728336 : Int) else default)) else (if code < 29 then (if code == 28 then (5274896 : Int) else default) else (if code < 30 then (if code == 29 then (5029552 : Int) else default) else (if code == 30 then (5274896 : Int) else default)))) else (if code < 33 then (if code < 32 then (if code == 31 then (15702016 : Int) else default) else (if code == 32 then (-14965984 : Int) else default)) else (if code < 34 then (if code == 33 then (5029552 : Int) else default) else (if code < 35 then (if code == 34 then (-14965984 : Int) else default) else (if code == 35 then (1840080 : Int) else default)))))

private def g45_34 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-6205408 : Int) else default) else (if code == 1 then (-11315744 : Int) else default)) else (if code < 4 then (if code == 3 then (-11315744 : Int) else default) else (if code == 4 then (-15331008 : Int) else default))) else (if code < 14 then (if code < 11 then (if code == 9 then (29931968 : Int) else default) else (if code == 11 then (-33217184 : Int) else default)) else (if code < 15 then (if code == 14 then (2920192 : Int) else default) else (if code < 16 then (if code == 15 then (-33217184 : Int) else default) else (if code == 16 then (2920192 : Int) else default))))) else (if code < 31 then (if code < 28 then (if code < 27 then (if code == 17 then (-2920192 : Int) else default) else (if code == 27 then (-22996512 : Int) else default)) else (if code < 29 then (if code == 28 then (-15696032 : Int) else default) else (if code < 30 then (if code == 29 then (-14965984 : Int) else default) else (if code == 30 then (-15696032 : Int) else default)))) else (if code < 33 then (if code < 32 then (if code == 31 then (-46723072 : Int) else default) else (if code == 32 then (44532928 : Int) else default)) else (if code < 34 then (if code == 33 then (-14965984 : Int) else default) else (if code < 35 then (if code == 34 then (44532928 : Int) else default) else (if code == 35 then (-5475360 : Int) else default)))))

private def g45_35 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (762960 : Int) else default) else (if code == 1 then (1391280 : Int) else default)) else (if code < 4 then (if code == 3 then (1391280 : Int) else default) else (if code == 4 then (1884960 : Int) else default))) else (if code < 14 then (if code < 11 then (if code == 9 then (-3680160 : Int) else default) else (if code == 11 then (4084080 : Int) else default)) else (if code < 15 then (if code == 14 then (-359040 : Int) else default) else (if code < 16 then (if code == 15 then (4084080 : Int) else default) else (if code == 16 then (-359040 : Int) else default))))) else (if code < 31 then (if code < 28 then (if code < 27 then (if code == 17 then (359040 : Int) else default) else (if code == 27 then (2827440 : Int) else default)) else (if code < 29 then (if code == 28 then (1929840 : Int) else default) else (if code < 30 then (if code == 29 then (1840080 : Int) else default) else (if code == 30 then (1929840 : Int) else default)))) else (if code < 33 then (if code < 32 then (if code == 31 then (5744640 : Int) else default) else (if code == 32 then (-5475360 : Int) else default)) else (if code < 34 then (if code == 33 then (1840080 : Int) else default) else (if code < 35 then (if code == 34 then (-5475360 : Int) else default) else (if code == 35 then (673200 : Int) else default)))))

private def pair45 (x y : Nat) : Int := match x with
  | 0 => g45_0 y
  | 1 => g45_1 y
  | 3 => g45_3 y
  | 4 => g45_4 y
  | 9 => g45_9 y
  | 11 => g45_11 y
  | 14 => g45_14 y
  | 15 => g45_15 y
  | 16 => g45_16 y
  | 17 => g45_17 y
  | 27 => g45_27 y
  | 28 => g45_28 y
  | 29 => g45_29 y
  | 30 => g45_30 y
  | 31 => g45_31 y
  | 32 => g45_32 y
  | 33 => g45_33 y
  | 34 => g45_34 y
  | 35 => g45_35 y
  | _ => 0

private def g46_0 (code : Nat) : Int :=
  if code < 15 then (if code < 10 then (if code < 3 then (if code < 1 then (if code == 0 then (544788 : Int) else default) else (if code == 1 then (-2179152 : Int) else default)) else (if code < 4 then (if code == 3 then (635586 : Int) else default) else (if code < 9 then (if code == 4 then (-90798 : Int) else default) else (if code == 9 then (-11622144 : Int) else default)))) else (if code < 12 then (if code < 11 then (if code == 10 then (363192 : Int) else default) else (if code == 11 then (2269950 : Int) else default)) else (if code < 13 then (if code == 12 then (272394 : Int) else default) else (if code < 14 then (if code == 13 then (-181596 : Int) else default) else (if code == 14 then (6537456 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (-998778 : Int) else default) else (if code == 17 then (2542344 : Int) else default)) else (if code < 28 then (if code == 27 then (1089576 : Int) else default) else (if code < 29 then (if code == 28 then (5992668 : Int) else default) else (if code == 29 then (635586 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (-4721496 : Int) else default) else (if code == 31 then (-4903092 : Int) else default)) else (if code < 33 then (if code == 32 then (1543566 : Int) else default) else (if code < 35 then (if code == 33 then (-11077356 : Int) else default) else (if code == 35 then (10260174 : Int) else default)))))

private def g46_1 (code : Nat) : Int :=
  if code < 15 then (if code < 10 then (if code < 3 then (if code < 1 then (if code == 0 then (-2179152 : Int) else default) else (if code == 1 then (8716608 : Int) else default)) else (if code < 4 then (if code == 3 then (-2542344 : Int) else default) else (if code < 9 then (if code == 4 then (363192 : Int) else default) else (if code == 9 then (46488576 : Int) else default)))) else (if code < 12 then (if code < 11 then (if code == 10 then (-1452768 : Int) else default) else (if code == 11 then (-9079800 : Int) else default)) else (if code < 13 then (if code == 12 then (-1089576 : Int) else default) else (if code < 14 then (if code == 13 then (726384 : Int) else default) else (if code == 14 then (-26149824 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (3995112 : Int) else default) else (if code == 17 then (-10169376 : Int) else default)) else (if code < 28 then (if code == 27 then (-4358304 : Int) else default) else (if code < 29 then (if code == 28 then (-23970672 : Int) else default) else (if code == 29 then (-2542344 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (18885984 : Int) else default) else (if code == 31 then (19612368 : Int) else default)) else (if code < 33 then (if code == 32 then (-6174264 : Int) else default) else (if code < 35 then (if code == 33 then (44309424 : Int) else default) else (if code == 35 then (-41040696 : Int) else default)))))

private def g46_3 (code : Nat) : Int :=
  if code < 15 then (if code < 10 then (if code < 3 then (if code < 1 then (if code == 0 then (635586 : Int) else default) else (if code == 1 then (-2542344 : Int) else default)) else (if code < 4 then (if code == 3 then (741517 : Int) else default) else (if code < 9 then (if code == 4 then (-105931 : Int) else default) else (if code == 9 then (-13559168 : Int) else default)))) else (if code < 12 then (if code < 11 then (if code == 10 then (423724 : Int) else default) else (if code == 11 then (2648275 : Int) else default)) else (if code < 13 then (if code == 12 then (317793 : Int) else default) else (if code < 14 then (if code == 13 then (-211862 : Int) else default) else (if code == 14 then (7627032 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (-1165241 : Int) else default) else (if code == 17 then (2966068 : Int) else default)) else (if code < 28 then (if code == 27 then (1271172 : Int) else default) else (if code < 29 then (if code == 28 then (6991446 : Int) else default) else (if code == 29 then (741517 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (-5508412 : Int) else default) else (if code == 31 then (-5720274 : Int) else default)) else (if code < 33 then (if code == 32 then (1800827 : Int) else default) else (if code < 35 then (if code == 33 then (-12923582 : Int) else default) else (if code == 35 then (11970203 : Int) else default)))))

private def g46_4 (code : Nat) : Int :=
  if code < 15 then (if code < 10 then (if code < 3 then (if code < 1 then (if code == 0 then (-90798 : Int) else default) else (if code == 1 then (363192 : Int) else default)) else (if code < 4 then (if code == 3 then (-105931 : Int) else default) else (if code < 9 then (if code == 4 then (15133 : Int) else default) else (if code == 9 then (1937024 : Int) else default)))) else (if code < 12 then (if code < 11 then (if code == 10 then (-60532 : Int) else default) else (if code == 11 then (-378325 : Int) else default)) else (if code < 13 then (if code == 12 then (-45399 : Int) else default) else (if code < 14 then (if code == 13 then (30266 : Int) else default) else (if code == 14 then (-1089576 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (166463 : Int) else default) else (if code == 17 then (-423724 : Int) else default)) else (if code < 28 then (if code == 27 then (-181596 : Int) else default) else (if code < 29 then (if code == 28 then (-998778 : Int) else default) else (if code == 29 then (-105931 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (786916 : Int) else default) else (if code == 31 then (817182 : Int) else default)) else (if code < 33 then (if code == 32 then (-257261 : Int) else default) else (if code < 35 then (if code == 33 then (1846226 : Int) else default) else (if code == 35 then (-1710029 : Int) else default)))))

private def g46_9 (code : Nat) : Int :=
  if code < 15 then (if code < 10 then (if code < 3 then (if code < 1 then (if code == 0 then (-11622144 : Int) else default) else (if code == 1 then (46488576 : Int) else default)) else (if code < 4 then (if code == 3 then (-13559168 : Int) else default) else (if code < 9 then (if code == 4 then (1937024 : Int) else default) else (if code == 9 then (247939072 : Int) else default)))) else (if code < 12 then (if code < 11 then (if code == 10 then (-7748096 : Int) else default) else (if code == 11 then (-48425600 : Int) else default)) else (if code < 13 then (if code == 12 then (-5811072 : Int) else default) else (if code < 14 then (if code == 13 then (3874048 : Int) else default) else (if code == 14 then (-139465728 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (21307264 : Int) else default) else (if code == 17 then (-54236672 : Int) else default)) else (if code < 28 then (if code == 27 then (-23244288 : Int) else default) else (if code < 29 then (if code == 28 then (-127843584 : Int) else default) else (if code == 29 then (-13559168 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (100725248 : Int) else default) else (if code == 31 then (104599296 : Int) else default)) else (if code < 33 then (if code == 32 then (-32929408 : Int) else default) else (if code < 35 then (if code == 33 then (236316928 : Int) else default) else (if code == 35 then (-218883712 : Int) else default)))))

private def g46_10 (code : Nat) : Int :=
  if code < 15 then (if code < 10 then (if code < 3 then (if code < 1 then (if code == 0 then (363192 : Int) else default) else (if code == 1 then (-1452768 : Int) else default)) else (if code < 4 then (if code == 3 then (423724 : Int) else default) else (if code < 9 then (if code == 4 then (-60532 : Int) else default) else (if code == 9 then (-7748096 : Int) else default)))) else (if code < 12 then (if code < 11 then (if code == 10 then (242128 : Int) else default) else (if code == 11 then (1513300 : Int) else default)) else (if code < 13 then (if code == 12 then (181596 : Int) else default) else (if code < 14 then (if code == 13 then (-121064 : Int) else default) else (if code == 14 then (4358304 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (-665852 : Int) else default) else (if code == 17 then (1694896 : Int) else default)) else (if code < 28 then (if code == 27 then (726384 : Int) else default) else (if code < 29 then (if code == 28 then (3995112 : Int) else default) else (if code == 29 then (423724 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (-3147664 : Int) else default) else (if code == 31 then (-3268728 : Int) else default)) else (if code < 33 then (if code == 32 then (1029044 : Int) else default) else (if code < 35 then (if code == 33 then (-7384904 : Int) else default) else (if code == 35 then (6840116 : Int) else default)))))

private def g46_11 (code : Nat) : Int :=
  if code < 15 then (if code < 10 then (if code < 3 then (if code < 1 then (if code == 0 then (2269950 : Int) else default) else (if code == 1 then (-9079800 : Int) else default)) else (if code < 4 then (if code == 3 then (2648275 : Int) else default) else (if code < 9 then (if code == 4 then (-378325 : Int) else default) else (if code == 9 then (-48425600 : Int) else default)))) else (if code < 12 then (if code < 11 then (if code == 10 then (1513300 : Int) else default) else (if code == 11 then (9458125 : Int) else default)) else (if code < 13 then (if code == 12 then (1134975 : Int) else default) else (if code < 14 then (if code == 13 then (-756650 : Int) else default) else (if code == 14 then (27239400 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (-4161575 : Int) else default) else (if code == 17 then (10593100 : Int) else default)) else (if code < 28 then (if code == 27 then (4539900 : Int) else default) else (if code < 29 then (if code == 28 then (24969450 : Int) else default) else (if code == 29 then (2648275 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (-19672900 : Int) else default) else (if code == 31 then (-20429550 : Int) else default)) else (if code < 33 then (if code == 32 then (6431525 : Int) else default) else (if code < 35 then (if code == 33 then (-46155650 : Int) else default) else (if code == 35 then (42750725 : Int) else default)))))

private def g46_12 (code : Nat) : Int :=
  if code < 15 then (if code < 10 then (if code < 3 then (if code < 1 then (if code == 0 then (272394 : Int) else default) else (if code == 1 then (-1089576 : Int) else default)) else (if code < 4 then (if code == 3 then (317793 : Int) else default) else (if code < 9 then (if code == 4 then (-45399 : Int) else default) else (if code == 9 then (-5811072 : Int) else default)))) else (if code < 12 then (if code < 11 then (if code == 10 then (181596 : Int) else default) else (if code == 11 then (1134975 : Int) else default)) else (if code < 13 then (if code == 12 then (136197 : Int) else default) else (if code < 14 then (if code == 13 then (-90798 : Int) else default) else (if code == 14 then (3268728 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (-499389 : Int) else default) else (if code == 17 then (1271172 : Int) else default)) else (if code < 28 then (if code == 27 then (544788 : Int) else default) else (if code < 29 then (if code == 28 then (2996334 : Int) else default) else (if code == 29 then (317793 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (-2360748 : Int) else default) else (if code == 31 then (-2451546 : Int) else default)) else (if code < 33 then (if code == 32 then (771783 : Int) else default) else (if code < 35 then (if code == 33 then (-5538678 : Int) else default) else (if code == 35 then (5130087 : Int) else default)))))

private def g46_13 (code : Nat) : Int :=
  if code < 15 then (if code < 10 then (if code < 3 then (if code < 1 then (if code == 0 then (-181596 : Int) else default) else (if code == 1 then (726384 : Int) else default)) else (if code < 4 then (if code == 3 then (-211862 : Int) else default) else (if code < 9 then (if code == 4 then (30266 : Int) else default) else (if code == 9 then (3874048 : Int) else default)))) else (if code < 12 then (if code < 11 then (if code == 10 then (-121064 : Int) else default) else (if code == 11 then (-756650 : Int) else default)) else (if code < 13 then (if code == 12 then (-90798 : Int) else default) else (if code < 14 then (if code == 13 then (60532 : Int) else default) else (if code == 14 then (-2179152 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (332926 : Int) else default) else (if code == 17 then (-847448 : Int) else default)) else (if code < 28 then (if code == 27 then (-363192 : Int) else default) else (if code < 29 then (if code == 28 then (-1997556 : Int) else default) else (if code == 29 then (-211862 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (1573832 : Int) else default) else (if code == 31 then (1634364 : Int) else default)) else (if code < 33 then (if code == 32 then (-514522 : Int) else default) else (if code < 35 then (if code == 33 then (3692452 : Int) else default) else (if code == 35 then (-3420058 : Int) else default)))))

private def g46_14 (code : Nat) : Int :=
  if code < 15 then (if code < 10 then (if code < 3 then (if code < 1 then (if code == 0 then (6537456 : Int) else default) else (if code == 1 then (-26149824 : Int) else default)) else (if code < 4 then (if code == 3 then (7627032 : Int) else default) else (if code < 9 then (if code == 4 then (-1089576 : Int) else default) else (if code == 9 then (-139465728 : Int) else default)))) else (if code < 12 then (if code < 11 then (if code == 10 then (4358304 : Int) else default) else (if code == 11 then (27239400 : Int) else default)) else (if code < 13 then (if code == 12 then (3268728 : Int) else default) else (if code < 14 then (if code == 13 then (-2179152 : Int) else default) else (if code == 14 then (78449472 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (-11985336 : Int) else default) else (if code == 17 then (30508128 : Int) else default)) else (if code < 28 then (if code == 27 then (13074912 : Int) else default) else (if code < 29 then (if code == 28 then (71912016 : Int) else default) else (if code == 29 then (7627032 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (-56657952 : Int) else default) else (if code == 31 then (-58837104 : Int) else default)) else (if code < 33 then (if code == 32 then (18522792 : Int) else default) else (if code < 35 then (if code == 33 then (-132928272 : Int) else default) else (if code == 35 then (123122088 : Int) else default)))))

private def g46_15 (code : Nat) : Int :=
  if code < 15 then (if code < 10 then (if code < 3 then (if code < 1 then (if code == 0 then (-998778 : Int) else default) else (if code == 1 then (3995112 : Int) else default)) else (if code < 4 then (if code == 3 then (-1165241 : Int) else default) else (if code < 9 then (if code == 4 then (166463 : Int) else default) else (if code == 9 then (21307264 : Int) else default)))) else (if code < 12 then (if code < 11 then (if code == 10 then (-665852 : Int) else default) else (if code == 11 then (-4161575 : Int) else default)) else (if code < 13 then (if code == 12 then (-499389 : Int) else default) else (if code < 14 then (if code == 13 then (332926 : Int) else default) else (if code == 14 then (-11985336 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (1831093 : Int) else default) else (if code == 17 then (-4660964 : Int) else default)) else (if code < 28 then (if code == 27 then (-1997556 : Int) else default) else (if code < 29 then (if code == 28 then (-10986558 : Int) else default) else (if code == 29 then (-1165241 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (8656076 : Int) else default) else (if code == 31 then (8989002 : Int) else default)) else (if code < 33 then (if code == 32 then (-2829871 : Int) else default) else (if code < 35 then (if code == 33 then (20308486 : Int) else default) else (if code == 35 then (-18810319 : Int) else default)))))

private def g46_17 (code : Nat) : Int :=
  if code < 15 then (if code < 10 then (if code < 3 then (if code < 1 then (if code == 0 then (2542344 : Int) else default) else (if code == 1 then (-10169376 : Int) else default)) else (if code < 4 then (if code == 3 then (2966068 : Int) else default) else (if code < 9 then (if code == 4 then (-423724 : Int) else default) else (if code == 9 then (-54236672 : Int) else default)))) else (if code < 12 then (if code < 11 then (if code == 10 then (1694896 : Int) else default) else (if code == 11 then (10593100 : Int) else default)) else (if code < 13 then (if code == 12 then (1271172 : Int) else default) else (if code < 14 then (if code == 13 then (-847448 : Int) else default) else (if code == 14 then (30508128 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (-4660964 : Int) else default) else (if code == 17 then (11864272 : Int) else default)) else (if code < 28 then (if code == 27 then (5084688 : Int) else default) else (if code < 29 then (if code == 28 then (27965784 : Int) else default) else (if code == 29 then (2966068 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (-22033648 : Int) else default) else (if code == 31 then (-22881096 : Int) else default)) else (if code < 33 then (if code == 32 then (7203308 : Int) else default) else (if code < 35 then (if code == 33 then (-51694328 : Int) else default) else (if code == 35 then (47880812 : Int) else default)))))

private def g46_27 (code : Nat) : Int :=
  if code < 15 then (if code < 10 then (if code < 3 then (if code < 1 then (if code == 0 then (1089576 : Int) else default) else (if code == 1 then (-4358304 : Int) else default)) else (if code < 4 then (if code == 3 then (1271172 : Int) else default) else (if code < 9 then (if code == 4 then (-181596 : Int) else default) else (if code == 9 then (-23244288 : Int) else default)))) else (if code < 12 then (if code < 11 then (if code == 10 then (726384 : Int) else default) else (if code == 11 then (4539900 : Int) else default)) else (if code < 13 then (if code == 12 then (544788 : Int) else default) else (if code < 14 then (if code == 13 then (-363192 : Int) else default) else (if code == 14 then (13074912 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (-1997556 : Int) else default) else (if code == 17 then (5084688 : Int) else default)) else (if code < 28 then (if code == 27 then (2179152 : Int) else default) else (if code < 29 then (if code == 28 then (11985336 : Int) else default) else (if code == 29 then (1271172 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (-9442992 : Int) else default) else (if code == 31 then (-9806184 : Int) else default)) else (if code < 33 then (if code == 32 then (3087132 : Int) else default) else (if code < 35 then (if code == 33 then (-22154712 : Int) else default) else (if code == 35 then (20520348 : Int) else default)))))

private def g46_28 (code : Nat) : Int :=
  if code < 15 then (if code < 10 then (if code < 3 then (if code < 1 then (if code == 0 then (5992668 : Int) else default) else (if code == 1 then (-23970672 : Int) else default)) else (if code < 4 then (if code == 3 then (6991446 : Int) else default) else (if code < 9 then (if code == 4 then (-998778 : Int) else default) else (if code == 9 then (-127843584 : Int) else default)))) else (if code < 12 then (if code < 11 then (if code == 10 then (3995112 : Int) else default) else (if code == 11 then (24969450 : Int) else default)) else (if code < 13 then (if code == 12 then (2996334 : Int) else default) else (if code < 14 then (if code == 13 then (-1997556 : Int) else default) else (if code == 14 then (71912016 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (-10986558 : Int) else default) else (if code == 17 then (27965784 : Int) else default)) else (if code < 28 then (if code == 27 then (11985336 : Int) else default) else (if code < 29 then (if code == 28 then (65919348 : Int) else default) else (if code == 29 then (6991446 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (-51936456 : Int) else default) else (if code == 31 then (-53934012 : Int) else default)) else (if code < 33 then (if code == 32 then (16979226 : Int) else default) else (if code < 35 then (if code == 33 then (-121850916 : Int) else default) else (if code == 35 then (112861914 : Int) else default)))))

private def g46_29 (code : Nat) : Int :=
  if code < 15 then (if code < 10 then (if code < 3 then (if code < 1 then (if code == 0 then (635586 : Int) else default) else (if code == 1 then (-2542344 : Int) else default)) else (if code < 4 then (if code == 3 then (741517 : Int) else default) else (if code < 9 then (if code == 4 then (-105931 : Int) else default) else (if code == 9 then (-13559168 : Int) else default)))) else (if code < 12 then (if code < 11 then (if code == 10 then (423724 : Int) else default) else (if code == 11 then (2648275 : Int) else default)) else (if code < 13 then (if code == 12 then (317793 : Int) else default) else (if code < 14 then (if code == 13 then (-211862 : Int) else default) else (if code == 14 then (7627032 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (-1165241 : Int) else default) else (if code == 17 then (2966068 : Int) else default)) else (if code < 28 then (if code == 27 then (1271172 : Int) else default) else (if code < 29 then (if code == 28 then (6991446 : Int) else default) else (if code == 29 then (741517 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (-5508412 : Int) else default) else (if code == 31 then (-5720274 : Int) else default)) else (if code < 33 then (if code == 32 then (1800827 : Int) else default) else (if code < 35 then (if code == 33 then (-12923582 : Int) else default) else (if code == 35 then (11970203 : Int) else default)))))

private def g46_30 (code : Nat) : Int :=
  if code < 15 then (if code < 10 then (if code < 3 then (if code < 1 then (if code == 0 then (-4721496 : Int) else default) else (if code == 1 then (18885984 : Int) else default)) else (if code < 4 then (if code == 3 then (-5508412 : Int) else default) else (if code < 9 then (if code == 4 then (786916 : Int) else default) else (if code == 9 then (100725248 : Int) else default)))) else (if code < 12 then (if code < 11 then (if code == 10 then (-3147664 : Int) else default) else (if code == 11 then (-19672900 : Int) else default)) else (if code < 13 then (if code == 12 then (-2360748 : Int) else default) else (if code < 14 then (if code == 13 then (1573832 : Int) else default) else (if code == 14 then (-56657952 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (8656076 : Int) else default) else (if code == 17 then (-22033648 : Int) else default)) else (if code < 28 then (if code == 27 then (-9442992 : Int) else default) else (if code < 29 then (if code == 28 then (-51936456 : Int) else default) else (if code == 29 then (-5508412 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (40919632 : Int) else default) else (if code == 31 then (42493464 : Int) else default)) else (if code < 33 then (if code == 32 then (-13377572 : Int) else default) else (if code < 35 then (if code == 33 then (96003752 : Int) else default) else (if code == 35 then (-88921508 : Int) else default)))))

private def g46_31 (code : Nat) : Int :=
  if code < 15 then (if code < 10 then (if code < 3 then (if code < 1 then (if code == 0 then (-4903092 : Int) else default) else (if code == 1 then (19612368 : Int) else default)) else (if code < 4 then (if code == 3 then (-5720274 : Int) else default) else (if code < 9 then (if code == 4 then (817182 : Int) else default) else (if code == 9 then (104599296 : Int) else default)))) else (if code < 12 then (if code < 11 then (if code == 10 then (-3268728 : Int) else default) else (if code == 11 then (-20429550 : Int) else default)) else (if code < 13 then (if code == 12 then (-2451546 : Int) else default) else (if code < 14 then (if code == 13 then (1634364 : Int) else default) else (if code == 14 then (-58837104 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (8989002 : Int) else default) else (if code == 17 then (-22881096 : Int) else default)) else (if code < 28 then (if code == 27 then (-9806184 : Int) else default) else (if code < 29 then (if code == 28 then (-53934012 : Int) else default) else (if code == 29 then (-5720274 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (42493464 : Int) else default) else (if code == 31 then (44127828 : Int) else default)) else (if code < 33 then (if code == 32 then (-13892094 : Int) else default) else (if code < 35 then (if code == 33 then (99696204 : Int) else default) else (if code == 35 then (-92341566 : Int) else default)))))

private def g46_32 (code : Nat) : Int :=
  if code < 15 then (if code < 10 then (if code < 3 then (if code < 1 then (if code == 0 then (1543566 : Int) else default) else (if code == 1 then (-6174264 : Int) else default)) else (if code < 4 then (if code == 3 then (1800827 : Int) else default) else (if code < 9 then (if code == 4 then (-257261 : Int) else default) else (if code == 9 then (-32929408 : Int) else default)))) else (if code < 12 then (if code < 11 then (if code == 10 then (1029044 : Int) else default) else (if code == 11 then (6431525 : Int) else default)) else (if code < 13 then (if code == 12 then (771783 : Int) else default) else (if code < 14 then (if code == 13 then (-514522 : Int) else default) else (if code == 14 then (18522792 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (-2829871 : Int) else default) else (if code == 17 then (7203308 : Int) else default)) else (if code < 28 then (if code == 27 then (3087132 : Int) else default) else (if code < 29 then (if code == 28 then (16979226 : Int) else default) else (if code == 29 then (1800827 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (-13377572 : Int) else default) else (if code == 31 then (-13892094 : Int) else default)) else (if code < 33 then (if code == 32 then (4373437 : Int) else default) else (if code < 35 then (if code == 33 then (-31385842 : Int) else default) else (if code == 35 then (29070493 : Int) else default)))))

private def g46_33 (code : Nat) : Int :=
  if code < 15 then (if code < 10 then (if code < 3 then (if code < 1 then (if code == 0 then (-11077356 : Int) else default) else (if code == 1 then (44309424 : Int) else default)) else (if code < 4 then (if code == 3 then (-12923582 : Int) else default) else (if code < 9 then (if code == 4 then (1846226 : Int) else default) else (if code == 9 then (236316928 : Int) else default)))) else (if code < 12 then (if code < 11 then (if code == 10 then (-7384904 : Int) else default) else (if code == 11 then (-46155650 : Int) else default)) else (if code < 13 then (if code == 12 then (-5538678 : Int) else default) else (if code < 14 then (if code == 13 then (3692452 : Int) else default) else (if code == 14 then (-132928272 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (20308486 : Int) else default) else (if code == 17 then (-51694328 : Int) else default)) else (if code < 28 then (if code == 27 then (-22154712 : Int) else default) else (if code < 29 then (if code == 28 then (-121850916 : Int) else default) else (if code == 29 then (-12923582 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (96003752 : Int) else default) else (if code == 31 then (99696204 : Int) else default)) else (if code < 33 then (if code == 32 then (-31385842 : Int) else default) else (if code < 35 then (if code == 33 then (225239572 : Int) else default) else (if code == 35 then (-208623538 : Int) else default)))))

private def g46_35 (code : Nat) : Int :=
  if code < 15 then (if code < 10 then (if code < 3 then (if code < 1 then (if code == 0 then (10260174 : Int) else default) else (if code == 1 then (-41040696 : Int) else default)) else (if code < 4 then (if code == 3 then (11970203 : Int) else default) else (if code < 9 then (if code == 4 then (-1710029 : Int) else default) else (if code == 9 then (-218883712 : Int) else default)))) else (if code < 12 then (if code < 11 then (if code == 10 then (6840116 : Int) else default) else (if code == 11 then (42750725 : Int) else default)) else (if code < 13 then (if code == 12 then (5130087 : Int) else default) else (if code < 14 then (if code == 13 then (-3420058 : Int) else default) else (if code == 14 then (123122088 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (-18810319 : Int) else default) else (if code == 17 then (47880812 : Int) else default)) else (if code < 28 then (if code == 27 then (20520348 : Int) else default) else (if code < 29 then (if code == 28 then (112861914 : Int) else default) else (if code == 29 then (11970203 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (-88921508 : Int) else default) else (if code == 31 then (-92341566 : Int) else default)) else (if code < 33 then (if code == 32 then (29070493 : Int) else default) else (if code < 35 then (if code == 33 then (-208623538 : Int) else default) else (if code == 35 then (193233277 : Int) else default)))))

private def pair46 (x y : Nat) : Int := match x with
  | 0 => g46_0 y
  | 1 => g46_1 y
  | 3 => g46_3 y
  | 4 => g46_4 y
  | 9 => g46_9 y
  | 10 => g46_10 y
  | 11 => g46_11 y
  | 12 => g46_12 y
  | 13 => g46_13 y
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
  | 3 => pair3 x y
  | 4 => pair4 x y
  | 9 => pair9 x y
  | 11 => pair11 x y
  | 15 => pair15 x y
  | 16 => pair16 x y
  | 21 => pair21 x y
  | 22 => pair22 x y
  | 45 => pair45 x y
  | 46 => pair46 x y
  | _ => 0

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
private theorem ok15_0 : ∀ y : Fin 36, entry 15 0 y.val = gram 15 0 y.val := by decide +kernel
private theorem ok15_1 : ∀ y : Fin 36, entry 15 1 y.val = gram 15 1 y.val := by decide +kernel
private theorem ok15_2 : ∀ y : Fin 36, entry 15 2 y.val = gram 15 2 y.val := by decide +kernel
private theorem ok15_3 : ∀ y : Fin 36, entry 15 3 y.val = gram 15 3 y.val := by decide +kernel
private theorem ok15_4 : ∀ y : Fin 36, entry 15 4 y.val = gram 15 4 y.val := by decide +kernel
private theorem ok15_5 : ∀ y : Fin 36, entry 15 5 y.val = gram 15 5 y.val := by decide +kernel
private theorem ok15_6 : ∀ y : Fin 36, entry 15 6 y.val = gram 15 6 y.val := by decide +kernel
private theorem ok15_7 : ∀ y : Fin 36, entry 15 7 y.val = gram 15 7 y.val := by decide +kernel
private theorem ok15_8 : ∀ y : Fin 36, entry 15 8 y.val = gram 15 8 y.val := by decide +kernel
private theorem ok15_9 : ∀ y : Fin 36, entry 15 9 y.val = gram 15 9 y.val := by decide +kernel
private theorem ok15_10 : ∀ y : Fin 36, entry 15 10 y.val = gram 15 10 y.val := by decide +kernel
private theorem ok15_11 : ∀ y : Fin 36, entry 15 11 y.val = gram 15 11 y.val := by decide +kernel
private theorem ok15_12 : ∀ y : Fin 36, entry 15 12 y.val = gram 15 12 y.val := by decide +kernel
private theorem ok15_13 : ∀ y : Fin 36, entry 15 13 y.val = gram 15 13 y.val := by decide +kernel
private theorem ok15_14 : ∀ y : Fin 36, entry 15 14 y.val = gram 15 14 y.val := by decide +kernel
private theorem ok15_15 : ∀ y : Fin 36, entry 15 15 y.val = gram 15 15 y.val := by decide +kernel
private theorem ok15_16 : ∀ y : Fin 36, entry 15 16 y.val = gram 15 16 y.val := by decide +kernel
private theorem ok15_17 : ∀ y : Fin 36, entry 15 17 y.val = gram 15 17 y.val := by decide +kernel
private theorem ok15_18 : ∀ y : Fin 36, entry 15 18 y.val = gram 15 18 y.val := by decide +kernel
private theorem ok15_19 : ∀ y : Fin 36, entry 15 19 y.val = gram 15 19 y.val := by decide +kernel
private theorem ok15_20 : ∀ y : Fin 36, entry 15 20 y.val = gram 15 20 y.val := by decide +kernel
private theorem ok15_21 : ∀ y : Fin 36, entry 15 21 y.val = gram 15 21 y.val := by decide +kernel
private theorem ok15_22 : ∀ y : Fin 36, entry 15 22 y.val = gram 15 22 y.val := by decide +kernel
private theorem ok15_23 : ∀ y : Fin 36, entry 15 23 y.val = gram 15 23 y.val := by decide +kernel
private theorem ok15_24 : ∀ y : Fin 36, entry 15 24 y.val = gram 15 24 y.val := by decide +kernel
private theorem ok15_25 : ∀ y : Fin 36, entry 15 25 y.val = gram 15 25 y.val := by decide +kernel
private theorem ok15_26 : ∀ y : Fin 36, entry 15 26 y.val = gram 15 26 y.val := by decide +kernel
private theorem ok15_27 : ∀ y : Fin 36, entry 15 27 y.val = gram 15 27 y.val := by decide +kernel
private theorem ok15_28 : ∀ y : Fin 36, entry 15 28 y.val = gram 15 28 y.val := by decide +kernel
private theorem ok15_29 : ∀ y : Fin 36, entry 15 29 y.val = gram 15 29 y.val := by decide +kernel
private theorem ok15_30 : ∀ y : Fin 36, entry 15 30 y.val = gram 15 30 y.val := by decide +kernel
private theorem ok15_31 : ∀ y : Fin 36, entry 15 31 y.val = gram 15 31 y.val := by decide +kernel
private theorem ok15_32 : ∀ y : Fin 36, entry 15 32 y.val = gram 15 32 y.val := by decide +kernel
private theorem ok15_33 : ∀ y : Fin 36, entry 15 33 y.val = gram 15 33 y.val := by decide +kernel
private theorem ok15_34 : ∀ y : Fin 36, entry 15 34 y.val = gram 15 34 y.val := by decide +kernel
private theorem ok15_35 : ∀ y : Fin 36, entry 15 35 y.val = gram 15 35 y.val := by decide +kernel
private theorem ok15 : ∀ x y : Fin 36, entry 15 x.val y.val = gram 15 x.val y.val
  | ⟨0,_⟩ => ok15_0
  | ⟨1,_⟩ => ok15_1
  | ⟨2,_⟩ => ok15_2
  | ⟨3,_⟩ => ok15_3
  | ⟨4,_⟩ => ok15_4
  | ⟨5,_⟩ => ok15_5
  | ⟨6,_⟩ => ok15_6
  | ⟨7,_⟩ => ok15_7
  | ⟨8,_⟩ => ok15_8
  | ⟨9,_⟩ => ok15_9
  | ⟨10,_⟩ => ok15_10
  | ⟨11,_⟩ => ok15_11
  | ⟨12,_⟩ => ok15_12
  | ⟨13,_⟩ => ok15_13
  | ⟨14,_⟩ => ok15_14
  | ⟨15,_⟩ => ok15_15
  | ⟨16,_⟩ => ok15_16
  | ⟨17,_⟩ => ok15_17
  | ⟨18,_⟩ => ok15_18
  | ⟨19,_⟩ => ok15_19
  | ⟨20,_⟩ => ok15_20
  | ⟨21,_⟩ => ok15_21
  | ⟨22,_⟩ => ok15_22
  | ⟨23,_⟩ => ok15_23
  | ⟨24,_⟩ => ok15_24
  | ⟨25,_⟩ => ok15_25
  | ⟨26,_⟩ => ok15_26
  | ⟨27,_⟩ => ok15_27
  | ⟨28,_⟩ => ok15_28
  | ⟨29,_⟩ => ok15_29
  | ⟨30,_⟩ => ok15_30
  | ⟨31,_⟩ => ok15_31
  | ⟨32,_⟩ => ok15_32
  | ⟨33,_⟩ => ok15_33
  | ⟨34,_⟩ => ok15_34
  | ⟨35,_⟩ => ok15_35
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
private theorem ok45_0 : ∀ y : Fin 36, entry 45 0 y.val = gram 45 0 y.val := by decide +kernel
private theorem ok45_1 : ∀ y : Fin 36, entry 45 1 y.val = gram 45 1 y.val := by decide +kernel
private theorem ok45_2 : ∀ y : Fin 36, entry 45 2 y.val = gram 45 2 y.val := by decide +kernel
private theorem ok45_3 : ∀ y : Fin 36, entry 45 3 y.val = gram 45 3 y.val := by decide +kernel
private theorem ok45_4 : ∀ y : Fin 36, entry 45 4 y.val = gram 45 4 y.val := by decide +kernel
private theorem ok45_5 : ∀ y : Fin 36, entry 45 5 y.val = gram 45 5 y.val := by decide +kernel
private theorem ok45_6 : ∀ y : Fin 36, entry 45 6 y.val = gram 45 6 y.val := by decide +kernel
private theorem ok45_7 : ∀ y : Fin 36, entry 45 7 y.val = gram 45 7 y.val := by decide +kernel
private theorem ok45_8 : ∀ y : Fin 36, entry 45 8 y.val = gram 45 8 y.val := by decide +kernel
private theorem ok45_9 : ∀ y : Fin 36, entry 45 9 y.val = gram 45 9 y.val := by decide +kernel
private theorem ok45_10 : ∀ y : Fin 36, entry 45 10 y.val = gram 45 10 y.val := by decide +kernel
private theorem ok45_11 : ∀ y : Fin 36, entry 45 11 y.val = gram 45 11 y.val := by decide +kernel
private theorem ok45_12 : ∀ y : Fin 36, entry 45 12 y.val = gram 45 12 y.val := by decide +kernel
private theorem ok45_13 : ∀ y : Fin 36, entry 45 13 y.val = gram 45 13 y.val := by decide +kernel
private theorem ok45_14 : ∀ y : Fin 36, entry 45 14 y.val = gram 45 14 y.val := by decide +kernel
private theorem ok45_15 : ∀ y : Fin 36, entry 45 15 y.val = gram 45 15 y.val := by decide +kernel
private theorem ok45_16 : ∀ y : Fin 36, entry 45 16 y.val = gram 45 16 y.val := by decide +kernel
private theorem ok45_17 : ∀ y : Fin 36, entry 45 17 y.val = gram 45 17 y.val := by decide +kernel
private theorem ok45_18 : ∀ y : Fin 36, entry 45 18 y.val = gram 45 18 y.val := by decide +kernel
private theorem ok45_19 : ∀ y : Fin 36, entry 45 19 y.val = gram 45 19 y.val := by decide +kernel
private theorem ok45_20 : ∀ y : Fin 36, entry 45 20 y.val = gram 45 20 y.val := by decide +kernel
private theorem ok45_21 : ∀ y : Fin 36, entry 45 21 y.val = gram 45 21 y.val := by decide +kernel
private theorem ok45_22 : ∀ y : Fin 36, entry 45 22 y.val = gram 45 22 y.val := by decide +kernel
private theorem ok45_23 : ∀ y : Fin 36, entry 45 23 y.val = gram 45 23 y.val := by decide +kernel
private theorem ok45_24 : ∀ y : Fin 36, entry 45 24 y.val = gram 45 24 y.val := by decide +kernel
private theorem ok45_25 : ∀ y : Fin 36, entry 45 25 y.val = gram 45 25 y.val := by decide +kernel
private theorem ok45_26 : ∀ y : Fin 36, entry 45 26 y.val = gram 45 26 y.val := by decide +kernel
private theorem ok45_27 : ∀ y : Fin 36, entry 45 27 y.val = gram 45 27 y.val := by decide +kernel
private theorem ok45_28 : ∀ y : Fin 36, entry 45 28 y.val = gram 45 28 y.val := by decide +kernel
private theorem ok45_29 : ∀ y : Fin 36, entry 45 29 y.val = gram 45 29 y.val := by decide +kernel
private theorem ok45_30 : ∀ y : Fin 36, entry 45 30 y.val = gram 45 30 y.val := by decide +kernel
private theorem ok45_31 : ∀ y : Fin 36, entry 45 31 y.val = gram 45 31 y.val := by decide +kernel
private theorem ok45_32 : ∀ y : Fin 36, entry 45 32 y.val = gram 45 32 y.val := by decide +kernel
private theorem ok45_33 : ∀ y : Fin 36, entry 45 33 y.val = gram 45 33 y.val := by decide +kernel
private theorem ok45_34 : ∀ y : Fin 36, entry 45 34 y.val = gram 45 34 y.val := by decide +kernel
private theorem ok45_35 : ∀ y : Fin 36, entry 45 35 y.val = gram 45 35 y.val := by decide +kernel
private theorem ok45 : ∀ x y : Fin 36, entry 45 x.val y.val = gram 45 x.val y.val
  | ⟨0,_⟩ => ok45_0
  | ⟨1,_⟩ => ok45_1
  | ⟨2,_⟩ => ok45_2
  | ⟨3,_⟩ => ok45_3
  | ⟨4,_⟩ => ok45_4
  | ⟨5,_⟩ => ok45_5
  | ⟨6,_⟩ => ok45_6
  | ⟨7,_⟩ => ok45_7
  | ⟨8,_⟩ => ok45_8
  | ⟨9,_⟩ => ok45_9
  | ⟨10,_⟩ => ok45_10
  | ⟨11,_⟩ => ok45_11
  | ⟨12,_⟩ => ok45_12
  | ⟨13,_⟩ => ok45_13
  | ⟨14,_⟩ => ok45_14
  | ⟨15,_⟩ => ok45_15
  | ⟨16,_⟩ => ok45_16
  | ⟨17,_⟩ => ok45_17
  | ⟨18,_⟩ => ok45_18
  | ⟨19,_⟩ => ok45_19
  | ⟨20,_⟩ => ok45_20
  | ⟨21,_⟩ => ok45_21
  | ⟨22,_⟩ => ok45_22
  | ⟨23,_⟩ => ok45_23
  | ⟨24,_⟩ => ok45_24
  | ⟨25,_⟩ => ok45_25
  | ⟨26,_⟩ => ok45_26
  | ⟨27,_⟩ => ok45_27
  | ⟨28,_⟩ => ok45_28
  | ⟨29,_⟩ => ok45_29
  | ⟨30,_⟩ => ok45_30
  | ⟨31,_⟩ => ok45_31
  | ⟨32,_⟩ => ok45_32
  | ⟨33,_⟩ => ok45_33
  | ⟨34,_⟩ => ok45_34
  | ⟨35,_⟩ => ok45_35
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
private theorem ok1 (x y : Fin 36) : entry 1 x.val y.val = gram 1 x.val y.val := rfl
private theorem ok2 (x y : Fin 36) : entry 2 x.val y.val = gram 2 x.val y.val := rfl
private theorem ok5 (x y : Fin 36) : entry 5 x.val y.val = gram 5 x.val y.val := rfl
private theorem ok6 (x y : Fin 36) : entry 6 x.val y.val = gram 6 x.val y.val := rfl
private theorem ok7 (x y : Fin 36) : entry 7 x.val y.val = gram 7 x.val y.val := rfl
private theorem ok8 (x y : Fin 36) : entry 8 x.val y.val = gram 8 x.val y.val := rfl
private theorem ok10 (x y : Fin 36) : entry 10 x.val y.val = gram 10 x.val y.val := rfl
private theorem ok12 (x y : Fin 36) : entry 12 x.val y.val = gram 12 x.val y.val := rfl
private theorem ok13 (x y : Fin 36) : entry 13 x.val y.val = gram 13 x.val y.val := rfl
private theorem ok14 (x y : Fin 36) : entry 14 x.val y.val = gram 14 x.val y.val := rfl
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

end CH.CompromiseGeneric.Cases.n48_d16_h19_rpooled
