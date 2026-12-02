import checkpoints.compromise_generic_20261201.cg_BudgetTable

namespace CH.CompromiseGeneric.Cases.n44_d15_h17_rpooled
open BudgetTable Four

def shape : Shape := ⟨15,17,11,11,false⟩

private def w0 : Row := ⟨0,128572265,0,-640129741,0,10003433,0⟩
private def w1 : Row := ⟨0,0,0,-649756411,0,410889921,0⟩
private def w2 : Row := ⟨0,0,0,0,0,486302345,0⟩
private def w4 : Row := ⟨0,0,0,0,0,571596955,0⟩
private def w5 : Row := ⟨0,0,0,-977866243,0,0,0⟩
private def w8 : Row := ⟨0,0,0,0,0,841346207,0⟩
private def w9 : Row := ⟨882812259,0,0,0,0,585098192,0⟩
private def w10 : Row := ⟨0,1060687404,0,-620270034,0,0,0⟩
private def w11 : Row := ⟨0,0,0,0,0,34319667,0⟩
private def w12 : Row := ⟨0,0,0,0,0,882659596,0⟩
private def w13 : Row := ⟨-3074510267,0,0,0,0,0,0⟩
private def w14 : Row := ⟨0,0,0,-441258796,0,1200445267,0⟩
private def w15 : Row := ⟨0,0,0,-862067302,0,247135854,0⟩
private def w27 : Row := ⟨597470651,380839247,0,-635159891,0,140017758,0⟩
private def w28 : Row := ⟨0,101136825,0,0,0,0,0⟩
private def w29 : Row := ⟨0,0,0,-1126718736,1381550731,10125783,0⟩
private def w30 : Row := ⟨0,0,0,-1346838320,0,503951760,0⟩
private def w31 : Row := ⟨0,490661072,0,-1239507236,0,0,0⟩
private def w32 : Row := ⟨0,0,0,-2423453410,0,563869103,0⟩
private def w33 : Row := ⟨0,0,0,0,0,252708668,0⟩
private def w34 : Row := ⟨294197129,0,0,-2070626022,526273634,0,0⟩
private def w35 : Row := ⟨0,0,0,0,0,196256209,0⟩
private def w36 : Row := ⟨724805032,1493620175,0,-436742194,0,425183330,0⟩
private def w37 : Row := ⟨-2027694481,0,0,-289402890,82116620,0,0⟩
private def w38 : Row := ⟨0,0,0,-1498290043,0,319513715,0⟩
private def w39 : Row := ⟨-495165716,0,0,-1525816506,0,411721449,0⟩
private def w40 : Row := ⟨-1511035121,0,0,-1790572846,0,27740171,0⟩
private def w41 : Row := ⟨0,0,0,-2011445815,0,481467584,0⟩
private def w42 : Row := ⟨0,0,0,-2857253768,0,417903757,0⟩
private def w44 : Row := ⟨0,0,0,-4525196108,0,479506440,0⟩
private def w45 : Row := ⟨0,219320416,0,0,0,148700385,0⟩
private def w46 : Row := ⟨0,0,0,0,0,70283238,0⟩
private def w47 : Row := ⟨0,0,0,-169202781,0,176994488,0⟩
private def w48 : Row := ⟨556472048,3618593707,0,-1398302973,0,221437829,0⟩
private def w49 : Row := ⟨0,2761568910,0,0,0,0,0⟩
private def w51 : Row := ⟨0,0,0,0,0,103274409,0⟩
private def w52 : Row := ⟨0,0,0,0,0,437675228,0⟩
private def w81 : Row := ⟨195584321,2429686970,0,-5263270832,0,1891532597,0⟩
private def w82 : Row := ⟨-4216143220,5901470202,0,-3623850534,0,598146827,0⟩
private def w83 : Row := ⟨0,0,0,-4622897799,0,1945046408,0⟩
private def w87 : Row := ⟨0,0,0,-8229883003,0,1896728311,0⟩
private def w88 : Row := ⟨-1617070526,3974415624,0,-7378739447,0,682409630,0⟩
private def w89 : Row := ⟨0,0,0,-9481422127,0,2026562521,0⟩
private def w99 : Row := ⟨0,6892154365,0,-3802734516,0,1870160761,0⟩
private def w100 : Row := ⟨-3064266130,5635683592,0,-1238725435,0,0,0⟩
private def w101 : Row := ⟨0,0,0,-2184876004,0,1950240639,0⟩
private def w105 : Row := ⟨0,1734690450,0,-2774951291,0,856027020,0⟩
private def w106 : Row := ⟨-1478153053,0,0,-2213195951,0,0,0⟩
private def w107 : Row := ⟨0,0,0,-3581952814,0,977189983,0⟩
private def w135 : Row := ⟨0,0,0,0,0,167299740,0⟩
private def w136 : Row := ⟨0,2084458745,0,0,0,0,0⟩
private def w137 : Row := ⟨0,0,0,-404537607,0,561884087,0⟩
private def w140 : Row := ⟨0,558815345,0,-1592162590,0,0,0⟩
private def w143 : Row := ⟨0,0,0,0,0,36512027,0⟩
private def w144 : Row := ⟨0,1027041650,0,0,0,138155509,0⟩
private def w145 : Row := ⟨-1092436531,1962341327,0,-1656574706,0,0,0⟩
private def w146 : Row := ⟨0,577986237,0,0,0,205919144,0⟩
private def w147 : Row := ⟨0,0,0,0,388645464,0,0⟩
private def w148 : Row := ⟨0,0,0,-1657160113,0,383682016,0⟩
private def w149 : Row := ⟨476417260,0,0,0,0,776239962,0⟩
private def w150 : Row := ⟨0,713026102,0,-1474242327,239506594,20730231,0⟩
private def w152 : Row := ⟨0,0,0,0,0,626764734,0⟩
private def w189 : Row := ⟨0,1019195054,0,-5432053612,1571321012,0,0⟩
private def w190 : Row := ⟨0,7317859322,0,-7394763574,0,252435981,0⟩
private def w191 : Row := ⟨0,1214340756,0,0,0,814665986,0⟩
private def w195 : Row := ⟨-274463252,461946876,0,-3786761770,2240659288,0,0⟩
private def w196 : Row := ⟨-650931789,3787117807,0,-5727900245,0,1283835418,0⟩
private def w197 : Row := ⟨0,0,0,-387155532,123864749,530311654,0⟩
private def w198 : Row := ⟨-1343115549,685594748,0,-1008902648,954546196,336896883,0⟩
private def w199 : Row := ⟨-7853307135,1212976482,0,-8996515639,0,625036388,0⟩
private def w200 : Row := ⟨0,0,0,-5668106831,1681282377,0,0⟩
private def w204 : Row := ⟨-593931149,-594868420,0,-6992701135,0,1188763180,0⟩
private def w206 : Row := ⟨2677295080,0,0,-12376025639,433732020,740291771,0⟩
private def w207 : Row := ⟨0,2858224792,0,0,0,0,0⟩
private def w208 : Row := ⟨0,6179664705,0,0,0,0,0⟩
private def w209 : Row := ⟨0,2000308543,0,-1962058234,0,667997091,0⟩
private def w213 : Row := ⟨0,0,0,-1033477315,0,189255538,0⟩
private def w214 : Row := ⟨590112491,6128229010,0,0,0,0,0⟩
private def w215 : Row := ⟨0,1738578400,0,-5696440305,0,163994086,0⟩
private def w405 : Row := ⟨0,0,0,-5331559179,0,242188465,0⟩
private def w407 : Row := ⟨0,3509612217,0,-4703993939,0,96905153,0⟩
private def w413 : Row := ⟨0,0,0,-5184564508,0,127727067,0⟩
private def w414 : Row := ⟨-637248104,5167777393,0,-6064989202,0,800494077,0⟩
private def w416 : Row := ⟨-308929877,2847443121,0,-4024050584,0,0,0⟩
private def w420 : Row := ⟨-156626130,3851110886,0,-5991491866,0,743263378,0⟩
private def w422 : Row := ⟨0,1520371032,0,-3893322550,0,0,0⟩
private def w437 : Row := ⟨0,0,0,-730997619,0,0,0⟩
private def w440 : Row := ⟨0,0,0,-1586267420,0,0,0⟩
private def w441 : Row := ⟨0,0,0,1097195846,0,0,0⟩
private def w443 : Row := ⟨0,0,0,-726570060,0,0,0⟩
private def w449 : Row := ⟨0,0,0,-1847517388,0,0,0⟩
private def w459 : Row := ⟨0,-182204099,0,-792640738,0,0,0⟩
private def w461 : Row := ⟨0,0,0,-394474749,122604704,0,0⟩
private def w463 : Row := ⟨0,0,0,-235135917,0,0,0⟩
private def w464 : Row := ⟨0,0,0,-4580495728,0,0,0⟩
private def w466 : Row := ⟨0,0,0,-773796448,0,0,0⟩
private def w467 : Row := ⟨0,0,0,-2270007254,0,0,0⟩
private def w468 : Row := ⟨0,0,0,-228418593,0,0,0⟩
private def w469 : Row := ⟨0,0,0,-445568533,363193048,0,0⟩
private def w470 : Row := ⟨239658640,4270414667,0,-4531973238,0,0,0⟩
private def w473 : Row := ⟨0,0,0,651213865,807330384,0,0⟩
private def w474 : Row := ⟨0,0,0,-1490204126,0,0,0⟩
private def w476 : Row := ⟨0,0,0,-5186716662,192133712,0,0⟩
private def w479 : Row := ⟨0,0,0,-3833608843,0,0,0⟩
private def w485 : Row := ⟨0,0,0,-3158635928,0,0,0⟩
private def w513 : Row := ⟨0,0,0,2765939094,3657432792,0,0⟩
private def w515 : Row := ⟨0,0,0,-2392287263,2748987527,0,0⟩
private def w518 : Row := ⟨0,0,0,-8888994907,0,0,0⟩
private def w519 : Row := ⟨0,0,0,0,3670685647,0,0⟩
private def w520 : Row := ⟨0,0,0,-3685327139,796138570,0,0⟩
private def w521 : Row := ⟨0,0,0,-7664040091,2007984968,0,0⟩
private def w531 : Row := ⟨0,0,0,2962745727,0,0,0⟩
private def w533 : Row := ⟨0,0,0,-2198193472,0,0,0⟩
private def w535 : Row := ⟨0,0,0,-509320661,0,0,0⟩
private def w538 : Row := ⟨0,0,0,-1133002276,673599814,0,0⟩
private def w539 : Row := ⟨0,0,0,-7617214974,0,0,0⟩
private def w567 : Row := ⟨0,26041667,0,0,0,0,0⟩
private def w575 : Row := ⟨0,0,0,-674454712,0,0,0⟩
private def w576 : Row := ⟨0,717241134,0,-290001738,0,0,0⟩
private def w577 : Row := ⟨-1858630490,-133514931,0,-497528850,0,0,0⟩
private def w578 : Row := ⟨-438571162,1436852365,0,-1404316583,0,0,0⟩
private def w580 : Row := ⟨626619325,0,0,0,2086475372,0,0⟩
private def w581 : Row := ⟨0,0,0,0,891227714,0,0⟩
private def w582 : Row := ⟨0,0,0,-1122895337,0,0,0⟩
private def w584 : Row := ⟨0,0,0,-508174707,1359922205,0,0⟩
private def w621 : Row := ⟨0,1583876918,0,-1568093255,0,0,0⟩
private def w622 : Row := ⟨-2542433640,0,0,436933702,583102519,0,0⟩
private def w623 : Row := ⟨0,0,0,1347372735,3418422583,0,0⟩
private def w624 : Row := ⟨0,0,0,-713198858,0,0,0⟩
private def w625 : Row := ⟨-1588110412,-47602210,0,2305404212,0,0,0⟩
private def w626 : Row := ⟨0,0,0,-2029522347,0,0,0⟩
private def w628 : Row := ⟨0,2114138978,0,-3881584757,0,0,0⟩
private def w630 : Row := ⟨0,4082750436,0,-1409616474,0,0,0⟩
private def w631 : Row := ⟨0,0,0,-21066547,1943550235,0,0⟩
private def w632 : Row := ⟨0,0,0,-3936405244,0,0,0⟩
private def w633 : Row := ⟨-1917395025,1830237780,0,-3466149060,0,0,0⟩
private def w634 : Row := ⟨-2607662419,-4169663815,0,-700502136,0,0,0⟩
private def w635 : Row := ⟨0,0,0,-2442887152,4908849349,0,0⟩
private def w636 : Row := ⟨0,0,0,-6549755449,0,0,0⟩
private def w638 : Row := ⟨0,0,0,-9282644339,186391934,0,0⟩
private def w639 : Row := ⟨-102930705,133870675,0,0,0,0,0⟩
private def w641 : Row := ⟨0,0,0,-492796623,0,0,0⟩
private def w642 : Row := ⟨-929617249,977371122,0,0,0,0,0⟩
private def w643 : Row := ⟨-397152359,2050333874,0,0,0,0,0⟩
private def w645 : Row := ⟨0,91837927,0,0,0,0,0⟩
private def w837 : Row := ⟨0,0,0,16956225,2987980338,0,0⟩
private def w838 : Row := ⟨-4576352663,0,0,0,0,0,0⟩
private def w839 : Row := ⟨0,155362517,0,0,0,0,0⟩
private def w841 : Row := ⟨0,0,0,12877546020,0,0,0⟩
private def w842 : Row := ⟨-3388138962,3759129438,0,0,0,0,0⟩
private def w846 : Row := ⟨-1530525056,0,0,1529703566,998692363,0,0⟩
private def w847 : Row := ⟨-4779176404,-2415398087,0,0,0,0,0⟩
private def w848 : Row := ⟨0,2432777043,0,-1744808496,0,0,0⟩
private def w849 : Row := ⟨-4889296867,0,0,0,0,0,0⟩
private def w850 : Row := ⟨-888834671,0,0,-3603423114,0,0,0⟩
private def w851 : Row := ⟨-4078472268,9239345146,0,-1069604774,0,0,0⟩
private def w852 : Row := ⟨-68767515,8075164361,0,-2718443292,80182915,0,0⟩
private def w854 : Row := ⟨0,1456782351,0,-1389536612,268678375,0,0⟩
private def w1296 : Row := ⟨0,0,0,704420903,0,0,0⟩
private def w1305 : Row := ⟨0,0,0,-1353677134,0,0,0⟩
private def w1306 : Row := ⟨0,0,0,-2710704660,0,0,0⟩
private def w1309 : Row := ⟨0,0,0,-652606624,0,0,0⟩
private def w1323 : Row := ⟨0,0,0,-433154896,275550151,0,0⟩
private def w1324 : Row := ⟨0,0,0,909334725,0,0,0⟩
private def w1326 : Row := ⟨0,0,0,211428386,0,0,0⟩
private def w1327 : Row := ⟨0,0,0,57542614,0,0,0⟩
private def w1330 : Row := ⟨0,0,0,-4330360756,0,0,0⟩
private def w1332 : Row := ⟨0,0,0,1071034129,541165746,0,0⟩
private def w1336 : Row := ⟨0,0,0,-441691370,0,0,0⟩
private def w1338 : Row := ⟨0,0,0,-8318798127,0,0,0⟩
private def w1345 : Row := ⟨0,0,0,893347911,0,0,0⟩
private def w1377 : Row := ⟨-73362395,2604193636,0,-477433799,0,0,0⟩
private def w1378 : Row := ⟨0,0,0,-546007316,0,0,0⟩
private def w1381 : Row := ⟨0,0,0,-156626130,0,0,0⟩
private def w1383 : Row := ⟨0,0,0,-1198288443,0,0,0⟩
private def w1384 : Row := ⟨0,0,0,-1002704122,0,0,0⟩
private def w1395 : Row := ⟨0,0,0,-213275961,0,0,0⟩
private def w1396 : Row := ⟨0,1650281928,0,-281849478,381590886,0,0⟩
private def w1398 : Row := ⟨0,0,0,-652995653,0,0,0⟩
private def w1399 : Row := ⟨0,0,0,-809621783,0,0,0⟩
private def w1401 : Row := ⟨0,0,0,-545292790,0,0,0⟩
private def w1402 : Row := ⟨0,0,0,-349708469,0,0,0⟩
private def w1439 : Row := ⟨0,0,0,-5822853966,0,0,0⟩
private def w1440 : Row := ⟨0,0,0,3460626160,0,0,0⟩
private def w1442 : Row := ⟨0,0,0,-2281152070,0,0,0⟩
private def w1446 : Row := ⟨0,0,0,-2281152070,0,0,0⟩
private def w1448 : Row := ⟨0,0,0,-5700423223,0,0,0⟩
private def w1485 : Row := ⟨-1349518198,691585840,0,-543500363,0,0,0⟩
private def w1488 : Row := ⟨0,0,0,-264033438,0,0,0⟩
private def w1490 : Row := ⟨0,0,0,-5542460625,0,0,0⟩
private def w1496 : Row := ⟨-1801737497,1554036149,0,-3355956278,110192782,0,0⟩
private def w1499 : Row := ⟨0,0,0,3985612332,0,0,0⟩
private def w1500 : Row := ⟨0,0,0,-147268674,0,0,0⟩
private def w1502 : Row := ⟨0,0,0,-13373945998,0,0,0⟩
private def w1504 : Row := ⟨-221769423,0,0,0,0,0,0⟩
private def w1506 : Row := ⟨0,0,0,205554141,0,0,0⟩
private def w1511 : Row := ⟨0,0,0,-1830244010,0,0,0⟩
private def w1701 : Row := ⟨-269655336,291954245,0,0,0,0,0⟩
private def w1706 : Row := ⟨0,0,0,-678708278,0,0,0⟩
private def w1709 : Row := ⟨0,0,0,-652995653,0,0,0⟩
private def w1710 : Row := ⟨-1746251696,1755401366,0,0,115645592,0,0⟩
private def w1711 : Row := ⟨-1538754025,1912092862,0,-944746470,0,0,0⟩
private def w1712 : Row := ⟨-1107318368,1405522610,0,-258791265,0,0,0⟩
private def w1713 : Row := ⟨-1237164640,585765574,0,-365113213,0,0,0⟩
private def w1714 : Row := ⟨-1862749868,1227939809,0,-652995653,0,0,0⟩
private def w1715 : Row := ⟨0,0,0,-25712625,0,0,0⟩
private def w1716 : Row := ⟨0,0,0,-794353869,0,0,0⟩

private def part0 (code : Nat) : Row :=
  if code < 15 then (if code < 9 then (if code < 4 then (if code < 1 then (if code == 0 then w0 else default) else (if code < 2 then (if code == 1 then w1 else default) else (if code == 2 then w2 else default))) else (if code < 5 then (if code == 4 then w4 else default) else (if code < 8 then (if code == 5 then w5 else default) else (if code == 8 then w8 else default)))) else (if code < 12 then (if code < 10 then (if code == 9 then w9 else default) else (if code < 11 then (if code == 10 then w10 else default) else (if code == 11 then w11 else default))) else (if code < 13 then (if code == 12 then w12 else default) else (if code < 14 then (if code == 13 then w13 else default) else (if code == 14 then w14 else default))))) else (if code < 32 then (if code < 29 then (if code < 27 then (if code == 15 then w15 else default) else (if code < 28 then (if code == 27 then w27 else default) else (if code == 28 then w28 else default))) else (if code < 30 then (if code == 29 then w29 else default) else (if code < 31 then (if code == 30 then w30 else default) else (if code == 31 then w31 else default)))) else (if code < 35 then (if code < 33 then (if code == 32 then w32 else default) else (if code < 34 then (if code == 33 then w33 else default) else (if code == 34 then w34 else default))) else (if code < 36 then (if code == 35 then w35 else default) else (if code < 37 then (if code == 36 then w36 else default) else (if code == 37 then w37 else default)))))

private def part38 (code : Nat) : Row :=
  if code < 52 then (if code < 45 then (if code < 41 then (if code < 39 then (if code == 38 then w38 else default) else (if code < 40 then (if code == 39 then w39 else default) else (if code == 40 then w40 else default))) else (if code < 42 then (if code == 41 then w41 else default) else (if code < 44 then (if code == 42 then w42 else default) else (if code == 44 then w44 else default)))) else (if code < 48 then (if code < 46 then (if code == 45 then w45 else default) else (if code < 47 then (if code == 46 then w46 else default) else (if code == 47 then w47 else default))) else (if code < 49 then (if code == 48 then w48 else default) else (if code < 51 then (if code == 49 then w49 else default) else (if code == 51 then w51 else default))))) else (if code < 89 then (if code < 83 then (if code < 81 then (if code == 52 then w52 else default) else (if code < 82 then (if code == 81 then w81 else default) else (if code == 82 then w82 else default))) else (if code < 87 then (if code == 83 then w83 else default) else (if code < 88 then (if code == 87 then w87 else default) else (if code == 88 then w88 else default)))) else (if code < 101 then (if code < 99 then (if code == 89 then w89 else default) else (if code < 100 then (if code == 99 then w99 else default) else (if code == 100 then w100 else default))) else (if code < 105 then (if code == 101 then w101 else default) else (if code < 106 then (if code == 105 then w105 else default) else (if code == 106 then w106 else default)))))

private def part107 (code : Nat) : Row :=
  if code < 150 then (if code < 144 then (if code < 137 then (if code < 135 then (if code == 107 then w107 else default) else (if code < 136 then (if code == 135 then w135 else default) else (if code == 136 then w136 else default))) else (if code < 140 then (if code == 137 then w137 else default) else (if code < 143 then (if code == 140 then w140 else default) else (if code == 143 then w143 else default)))) else (if code < 147 then (if code < 145 then (if code == 144 then w144 else default) else (if code < 146 then (if code == 145 then w145 else default) else (if code == 146 then w146 else default))) else (if code < 148 then (if code == 147 then w147 else default) else (if code < 149 then (if code == 148 then w148 else default) else (if code == 149 then w149 else default))))) else (if code < 196 then (if code < 190 then (if code < 152 then (if code == 150 then w150 else default) else (if code < 189 then (if code == 152 then w152 else default) else (if code == 189 then w189 else default))) else (if code < 191 then (if code == 190 then w190 else default) else (if code < 195 then (if code == 191 then w191 else default) else (if code == 195 then w195 else default)))) else (if code < 199 then (if code < 197 then (if code == 196 then w196 else default) else (if code < 198 then (if code == 197 then w197 else default) else (if code == 198 then w198 else default))) else (if code < 200 then (if code == 199 then w199 else default) else (if code < 204 then (if code == 200 then w200 else default) else (if code == 204 then w204 else default)))))

private def part206 (code : Nat) : Row :=
  if code < 420 then (if code < 215 then (if code < 209 then (if code < 207 then (if code == 206 then w206 else default) else (if code < 208 then (if code == 207 then w207 else default) else (if code == 208 then w208 else default))) else (if code < 213 then (if code == 209 then w209 else default) else (if code < 214 then (if code == 213 then w213 else default) else (if code == 214 then w214 else default)))) else (if code < 413 then (if code < 405 then (if code == 215 then w215 else default) else (if code < 407 then (if code == 405 then w405 else default) else (if code == 407 then w407 else default))) else (if code < 414 then (if code == 413 then w413 else default) else (if code < 416 then (if code == 414 then w414 else default) else (if code == 416 then w416 else default))))) else (if code < 449 then (if code < 440 then (if code < 422 then (if code == 420 then w420 else default) else (if code < 437 then (if code == 422 then w422 else default) else (if code == 437 then w437 else default))) else (if code < 441 then (if code == 440 then w440 else default) else (if code < 443 then (if code == 441 then w441 else default) else (if code == 443 then w443 else default)))) else (if code < 463 then (if code < 459 then (if code == 449 then w449 else default) else (if code < 461 then (if code == 459 then w459 else default) else (if code == 461 then w461 else default))) else (if code < 464 then (if code == 463 then w463 else default) else (if code < 466 then (if code == 464 then w464 else default) else (if code == 466 then w466 else default)))))

private def part467 (code : Nat) : Row :=
  if code < 519 then (if code < 476 then (if code < 470 then (if code < 468 then (if code == 467 then w467 else default) else (if code < 469 then (if code == 468 then w468 else default) else (if code == 469 then w469 else default))) else (if code < 473 then (if code == 470 then w470 else default) else (if code < 474 then (if code == 473 then w473 else default) else (if code == 474 then w474 else default)))) else (if code < 513 then (if code < 479 then (if code == 476 then w476 else default) else (if code < 485 then (if code == 479 then w479 else default) else (if code == 485 then w485 else default))) else (if code < 515 then (if code == 513 then w513 else default) else (if code < 518 then (if code == 515 then w515 else default) else (if code == 518 then w518 else default))))) else (if code < 538 then (if code < 531 then (if code < 520 then (if code == 519 then w519 else default) else (if code < 521 then (if code == 520 then w520 else default) else (if code == 521 then w521 else default))) else (if code < 533 then (if code == 531 then w531 else default) else (if code < 535 then (if code == 533 then w533 else default) else (if code == 535 then w535 else default)))) else (if code < 575 then (if code < 539 then (if code == 538 then w538 else default) else (if code < 567 then (if code == 539 then w539 else default) else (if code == 567 then w567 else default))) else (if code < 576 then (if code == 575 then w575 else default) else (if code < 577 then (if code == 576 then w576 else default) else (if code == 577 then w577 else default)))))

private def part578 (code : Nat) : Row :=
  if code < 630 then (if code < 622 then (if code < 582 then (if code < 580 then (if code == 578 then w578 else default) else (if code < 581 then (if code == 580 then w580 else default) else (if code == 581 then w581 else default))) else (if code < 584 then (if code == 582 then w582 else default) else (if code < 621 then (if code == 584 then w584 else default) else (if code == 621 then w621 else default)))) else (if code < 625 then (if code < 623 then (if code == 622 then w622 else default) else (if code < 624 then (if code == 623 then w623 else default) else (if code == 624 then w624 else default))) else (if code < 626 then (if code == 625 then w625 else default) else (if code < 628 then (if code == 626 then w626 else default) else (if code == 628 then w628 else default))))) else (if code < 636 then (if code < 633 then (if code < 631 then (if code == 630 then w630 else default) else (if code < 632 then (if code == 631 then w631 else default) else (if code == 632 then w632 else default))) else (if code < 634 then (if code == 633 then w633 else default) else (if code < 635 then (if code == 634 then w634 else default) else (if code == 635 then w635 else default)))) else (if code < 641 then (if code < 638 then (if code == 636 then w636 else default) else (if code < 639 then (if code == 638 then w638 else default) else (if code == 639 then w639 else default))) else (if code < 642 then (if code == 641 then w641 else default) else (if code < 643 then (if code == 642 then w642 else default) else (if code == 643 then w643 else default)))))

private def part645 (code : Nat) : Row :=
  if code < 852 then (if code < 846 then (if code < 839 then (if code < 837 then (if code == 645 then w645 else default) else (if code < 838 then (if code == 837 then w837 else default) else (if code == 838 then w838 else default))) else (if code < 841 then (if code == 839 then w839 else default) else (if code < 842 then (if code == 841 then w841 else default) else (if code == 842 then w842 else default)))) else (if code < 849 then (if code < 847 then (if code == 846 then w846 else default) else (if code < 848 then (if code == 847 then w847 else default) else (if code == 848 then w848 else default))) else (if code < 850 then (if code == 849 then w849 else default) else (if code < 851 then (if code == 850 then w850 else default) else (if code == 851 then w851 else default))))) else (if code < 1323 then (if code < 1305 then (if code < 854 then (if code == 852 then w852 else default) else (if code < 1296 then (if code == 854 then w854 else default) else (if code == 1296 then w1296 else default))) else (if code < 1306 then (if code == 1305 then w1305 else default) else (if code < 1309 then (if code == 1306 then w1306 else default) else (if code == 1309 then w1309 else default)))) else (if code < 1327 then (if code < 1324 then (if code == 1323 then w1323 else default) else (if code < 1326 then (if code == 1324 then w1324 else default) else (if code == 1326 then w1326 else default))) else (if code < 1330 then (if code == 1327 then w1327 else default) else (if code < 1332 then (if code == 1330 then w1330 else default) else (if code == 1332 then w1332 else default)))))

private def part1336 (code : Nat) : Row :=
  if code < 1401 then (if code < 1383 then (if code < 1377 then (if code < 1338 then (if code == 1336 then w1336 else default) else (if code < 1345 then (if code == 1338 then w1338 else default) else (if code == 1345 then w1345 else default))) else (if code < 1378 then (if code == 1377 then w1377 else default) else (if code < 1381 then (if code == 1378 then w1378 else default) else (if code == 1381 then w1381 else default)))) else (if code < 1396 then (if code < 1384 then (if code == 1383 then w1383 else default) else (if code < 1395 then (if code == 1384 then w1384 else default) else (if code == 1395 then w1395 else default))) else (if code < 1398 then (if code == 1396 then w1396 else default) else (if code < 1399 then (if code == 1398 then w1398 else default) else (if code == 1399 then w1399 else default))))) else (if code < 1448 then (if code < 1440 then (if code < 1402 then (if code == 1401 then w1401 else default) else (if code < 1439 then (if code == 1402 then w1402 else default) else (if code == 1439 then w1439 else default))) else (if code < 1442 then (if code == 1440 then w1440 else default) else (if code < 1446 then (if code == 1442 then w1442 else default) else (if code == 1446 then w1446 else default)))) else (if code < 1490 then (if code < 1485 then (if code == 1448 then w1448 else default) else (if code < 1488 then (if code == 1485 then w1485 else default) else (if code == 1488 then w1488 else default))) else (if code < 1496 then (if code == 1490 then w1490 else default) else (if code < 1499 then (if code == 1496 then w1496 else default) else (if code == 1499 then w1499 else default)))))

private def part1500 (code : Nat) : Row :=
  if code < 1709 then (if code < 1506 then (if code < 1502 then (if code == 1500 then w1500 else default) else (if code < 1504 then (if code == 1502 then w1502 else default) else (if code == 1504 then w1504 else default))) else (if code < 1701 then (if code < 1511 then (if code == 1506 then w1506 else default) else (if code == 1511 then w1511 else default)) else (if code < 1706 then (if code == 1701 then w1701 else default) else (if code == 1706 then w1706 else default)))) else (if code < 1713 then (if code < 1711 then (if code < 1710 then (if code == 1709 then w1709 else default) else (if code == 1710 then w1710 else default)) else (if code < 1712 then (if code == 1711 then w1711 else default) else (if code == 1712 then w1712 else default))) else (if code < 1715 then (if code < 1714 then (if code == 1713 then w1713 else default) else (if code == 1714 then w1714 else default)) else (if code < 1716 then (if code == 1715 then w1715 else default) else (if code == 1716 then w1716 else default))))

def weights (code : Nat) : Row :=
  if code < 467 then (if code < 107 then (if code < 38 then (part0 code) else (part38 code)) else (if code < 206 then (part107 code) else (part206 code))) else (if code < 645 then (if code < 578 then (part467 code) else (part578 code)) else (if code < 1336 then (part645 code) else (if code < 1500 then (part1336 code) else (part1500 code))))

end CH.CompromiseGeneric.Cases.n44_d15_h17_rpooled
