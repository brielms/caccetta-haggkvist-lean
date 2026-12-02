import checkpoints.compromise_generic_20261201.cg_MomentScore

namespace CH.CompromiseGeneric.Cases.n39_d13_h15_rpooled
open BudgetTable Four

def shape : Shape := ⟨13,15,10,10,false⟩

private def w0 : Row := ⟨1931792945,29556480951,0,-30239648537,0,5577388914,0⟩
private def w1 : Row := ⟨0,0,0,-11489987693,0,2144915633,0⟩
private def w2 : Row := ⟨0,0,0,-15598178904,0,17993659961,0⟩
private def w4 : Row := ⟨0,0,0,-18536057131,0,0,0⟩
private def w5 : Row := ⟨0,0,0,-30134107145,0,0,0⟩
private def w8 : Row := ⟨0,0,0,-56621837169,0,19597357164,0⟩
private def w9 : Row := ⟨5510525763,0,0,-2352703966,0,0,0⟩
private def w10 : Row := ⟨4652066273,0,0,0,0,0,0⟩
private def w11 : Row := ⟨6465977219,0,0,16057308076,0,958028605,0⟩
private def w12 : Row := ⟨0,8846146621,0,-1149578461,0,0,0⟩
private def w13 : Row := ⟨-43649825258,0,0,9855885428,0,0,0⟩
private def w14 : Row := ⟨0,0,0,0,0,11198100997,0⟩
private def w15 : Row := ⟨0,0,0,-28390783766,0,3174176602,0⟩
private def w17 : Row := ⟨0,0,0,-29805164393,0,945543786,0⟩
private def w27 : Row := ⟨9278619753,17774214516,0,-12792604862,0,0,0⟩
private def w28 : Row := ⟨0,0,0,4364769364,0,0,0⟩
private def w29 : Row := ⟨0,0,0,-6996284750,0,0,0⟩
private def w30 : Row := ⟨0,0,0,-14553650545,0,1957992920,0⟩
private def w31 : Row := ⟨3220856009,17191910649,0,0,0,0,0⟩
private def w32 : Row := ⟨0,0,0,-11226861226,0,4991710755,0⟩
private def w33 : Row := ⟨0,0,0,-5675386077,0,10166557545,0⟩
private def w34 : Row := ⟨0,0,0,-15109438294,2306045031,0,0⟩
private def w35 : Row := ⟨0,0,0,0,0,3274148092,0⟩
private def w36 : Row := ⟨13037124176,23327306224,0,0,0,0,0⟩
private def w37 : Row := ⟨-5454583373,-21720611624,0,-19934673050,0,0,0⟩
private def w38 : Row := ⟨0,0,0,-11722231692,0,0,0⟩
private def w39 : Row := ⟨0,474018405,0,2755275928,0,338474545,0⟩
private def w40 : Row := ⟨0,0,0,-26959461794,0,0,0⟩
private def w41 : Row := ⟨0,0,0,-14527291040,0,888293831,0⟩
private def w42 : Row := ⟨0,0,0,-26177115658,0,2739698005,0⟩
private def w44 : Row := ⟨0,0,0,-20245785767,0,0,0⟩
private def w45 : Row := ⟨0,0,0,0,0,9313377700,0⟩
private def w47 : Row := ⟨0,0,0,-19125759790,0,445253208,0⟩
private def w48 : Row := ⟨0,18190318062,0,-12126931464,0,7796965051,0⟩
private def w49 : Row := ⟨0,39784928120,0,-6303990763,0,0,0⟩
private def w51 : Row := ⟨0,0,0,0,0,13521218277,0⟩
private def w53 : Row := ⟨0,0,0,0,435031286,0,0⟩
private def w81 : Row := ⟨367680128,11595337208,0,-13710217686,0,1386438630,0⟩
private def w82 : Row := ⟨-2300019764,12401719968,0,-3882020885,0,0,0⟩
private def w83 : Row := ⟨0,0,0,-27025114848,0,0,0⟩
private def w87 : Row := ⟨0,0,0,-19721071734,0,419538394,0⟩
private def w88 : Row := ⟨0,8761274161,0,-12192580430,0,0,0⟩
private def w89 : Row := ⟨0,0,0,-31293102076,0,0,0⟩
private def w99 : Row := ⟨1455507937,22256437811,0,-10041403065,0,1099765136,0⟩
private def w100 : Row := ⟨-3867875888,11820540829,0,-1523777531,0,0,0⟩
private def w101 : Row := ⟨0,0,0,-21905328625,0,745670945,0⟩
private def w105 : Row := ⟨0,3993032387,0,-7595914260,0,1273494012,0⟩
private def w106 : Row := ⟨2472211828,0,0,-921378573,0,0,0⟩
private def w107 : Row := ⟨0,0,0,-23199688451,0,853955618,0⟩
private def w135 : Row := ⟨0,0,0,-10785255909,19167502593,3850460863,0⟩
private def w136 : Row := ⟨-1456060319,10981870437,0,-9831209724,15816287793,5472988107,0⟩
private def w137 : Row := ⟨0,0,0,-21675065769,11313365801,4317763870,0⟩
private def w139 : Row := ⟨0,0,0,-9910587891,0,14031065541,0⟩
private def w140 : Row := ⟨-8614716217,0,0,-48751509532,0,0,0⟩
private def w143 : Row := ⟨0,0,0,0,0,7460743181,0⟩
private def w144 : Row := ⟨-13223502226,-151022085,0,9813859058,0,0,0⟩
private def w145 : Row := ⟨3890858566,17909717409,0,-3828033597,0,0,0⟩
private def w146 : Row := ⟨0,0,0,0,0,1428344143,0⟩
private def w147 : Row := ⟨0,16075004205,0,0,7901536147,7054071899,0⟩
private def w148 : Row := ⟨0,0,0,0,0,12585745466,0⟩
private def w149 : Row := ⟨7590879459,6876037228,0,-15382011503,0,4564834108,0⟩
private def w150 : Row := ⟨8321234801,2224868407,0,-39684901296,48620077,11771687838,0⟩
private def w152 : Row := ⟨0,0,0,0,0,4089799530,0⟩
private def w189 : Row := ⟨2439091030,22829376995,0,-4760968235,0,0,0⟩
private def w190 : Row := ⟨73401146,36434013348,0,-19181383318,0,920436192,0⟩
private def w191 : Row := ⟨0,2374008955,0,-18808457503,0,2410858260,0⟩
private def w195 : Row := ⟨-3645520674,0,0,-2575399859,324036567,0,0⟩
private def w196 : Row := ⟨0,14693511254,0,-16970086722,0,0,0⟩
private def w197 : Row := ⟨0,0,0,-30336778339,0,0,0⟩
private def w198 : Row := ⟨-12296134322,24316090256,0,-3597936490,4866991124,0,0⟩
private def w199 : Row := ⟨-10221678169,0,0,-4814680196,0,1302561624,0⟩
private def w200 : Row := ⟨0,0,0,-31509843241,0,2529925151,0⟩
private def w204 : Row := ⟨-4547338532,-9485365907,0,-28605910252,0,1129973944,0⟩
private def w206 : Row := ⟨909179469,-4998270718,0,-44409771119,0,1871367714,0⟩
private def w207 : Row := ⟨0,41583773630,0,0,0,347144359,0⟩
private def w208 : Row := ⟨0,40382421734,0,-14335608794,0,0,0⟩
private def w209 : Row := ⟨0,20687956884,0,-15575483621,2527057975,1294211267,0⟩
private def w214 : Row := ⟨-389954513,16888909933,0,-10925741692,0,1458371131,0⟩
private def w215 : Row := ⟨0,8264612413,0,-28085466562,0,6288420547,0⟩
private def w405 : Row := ⟨0,0,0,-18450763855,0,331947423,0⟩
private def w407 : Row := ⟨-2259242049,18610133385,0,-19705364410,242596325,0,0⟩
private def w413 : Row := ⟨0,0,0,-20795700726,0,295852532,0⟩
private def w414 : Row := ⟨-5868848852,17258491138,0,-13576445967,0,0,0⟩
private def w416 : Row := ⟨-665146984,8832579130,0,-10270383050,0,0,0⟩
private def w420 : Row := ⟨-3255860268,12002275233,0,-14795837760,0,0,0⟩
private def w422 : Row := ⟨0,4425154822,0,-9626163148,10807875,532421784,0⟩
private def w432 : Row := ⟨0,0,0,6970475999,0,0,0⟩
private def w433 : Row := ⟨0,0,0,0,3284944061,0,0⟩
private def w434 : Row := ⟨0,0,0,-3540051416,0,0,0⟩
private def w437 : Row := ⟨0,0,0,-9573879440,0,0,0⟩
private def w440 : Row := ⟨0,0,0,-14751735560,0,0,0⟩
private def w441 : Row := ⟨0,0,0,14356454639,0,0,0⟩
private def w442 : Row := ⟨0,0,0,-2684112063,0,0,0⟩
private def w443 : Row := ⟨0,0,0,-20346900114,0,0,0⟩
private def w446 : Row := ⟨0,0,0,-8439657267,17584553433,0,0⟩
private def w447 : Row := ⟨0,0,0,978378186,0,0,0⟩
private def w449 : Row := ⟨0,0,0,-28414350575,0,0,0⟩
private def w459 : Row := ⟨-5619876824,235914128,0,-13119668122,0,0,0⟩
private def w460 : Row := ⟨0,0,0,-6517980772,0,0,0⟩
private def w461 : Row := ⟨0,0,0,-12517797957,5619123504,0,0⟩
private def w464 : Row := ⟨0,0,0,-34465373869,0,0,0⟩
private def w465 : Row := ⟨0,0,0,-17111226137,386179842,0,0⟩
private def w466 : Row := ⟨0,0,0,-18037196905,0,0,0⟩
private def w467 : Row := ⟨0,0,0,-27556070590,0,0,0⟩
private def w469 : Row := ⟨0,0,0,-5870334640,412429427,0,0⟩
private def w470 : Row := ⟨3439426331,18098863374,0,-5293274011,0,0,0⟩
private def w472 : Row := ⟨0,0,0,-9787436638,0,0,0⟩
private def w476 : Row := ⟨0,0,0,-30673811048,0,0,0⟩
private def w479 : Row := ⟨0,0,0,-13085965544,0,0,0⟩
private def w484 : Row := ⟨0,0,0,-241190696,4192660330,0,0⟩
private def w485 : Row := ⟨0,0,0,-19223147635,0,0,0⟩
private def w513 : Row := ⟨0,0,0,2863457379,0,0,0⟩
private def w514 : Row := ⟨0,0,0,0,506234147,0,0⟩
private def w515 : Row := ⟨0,0,0,-8286060893,0,0,0⟩
private def w517 : Row := ⟨0,0,0,17642933076,0,0,0⟩
private def w518 : Row := ⟨0,0,0,-21744993399,0,0,0⟩
private def w519 : Row := ⟨0,0,0,-11666018908,0,0,0⟩
private def w520 : Row := ⟨0,0,0,-6765606664,0,0,0⟩
private def w521 : Row := ⟨0,0,0,-23377955564,0,0,0⟩
private def w531 : Row := ⟨0,0,0,14794762095,1986505887,0,0⟩
private def w533 : Row := ⟨0,0,0,-4071881799,0,0,0⟩
private def w534 : Row := ⟨0,0,0,5405873706,0,0,0⟩
private def w538 : Row := ⟨0,0,0,-1960092497,0,0,0⟩
private def w539 : Row := ⟨0,0,0,-18335591708,0,0,0⟩
private def w567 : Row := ⟨0,7896549569,0,0,0,0,0⟩
private def w568 : Row := ⟨0,0,0,-8892151438,0,0,0⟩
private def w569 : Row := ⟨0,0,0,-22245355722,30384340023,0,0⟩
private def w571 : Row := ⟨0,0,0,-1504270,0,0,0⟩
private def w572 : Row := ⟨0,0,0,-27624619833,0,0,0⟩
private def w575 : Row := ⟨0,0,0,-40750737863,0,0,0⟩
private def w576 : Row := ⟨-8266372654,35481625262,0,0,0,0,0⟩
private def w577 : Row := ⟨-3778575180,0,0,-1714613948,0,0,0⟩
private def w578 : Row := ⟨10027457387,7242292891,0,0,0,0,0⟩
private def w579 : Row := ⟨0,27010192653,0,-4920372192,0,0,0⟩
private def w580 : Row := ⟨20126887023,0,0,0,0,0,0⟩
private def w581 : Row := ⟨0,0,0,21376509906,30556449965,0,0⟩
private def w582 : Row := ⟨0,0,0,-19896454993,0,0,0⟩
private def w584 : Row := ⟨0,0,0,-10671702197,0,0,0⟩
private def w621 : Row := ⟨-11280686496,5219284196,0,2210320187,0,0,0⟩
private def w622 : Row := ⟨-26474847056,377586419,0,24231985875,0,0,0⟩
private def w623 : Row := ⟨0,0,0,4298860120,5441504607,0,0⟩
private def w624 : Row := ⟨0,0,0,-210676633,1293777661,0,0⟩
private def w625 : Row := ⟨7253538311,-639110942,0,30784973047,0,0,0⟩
private def w626 : Row := ⟨0,0,0,-10251731841,0,0,0⟩
private def w627 : Row := ⟨0,0,0,-4599444869,0,0,0⟩
private def w628 : Row := ⟨-18526360883,12562515529,0,-5211890350,8664869865,0,0⟩
private def w629 : Row := ⟨0,0,0,-165867048,1568263455,0,0⟩
private def w630 : Row := ⟨-14438696664,6350735935,0,-7069173070,0,0,0⟩
private def w631 : Row := ⟨2006894208,2275754554,0,-11750731721,0,0,0⟩
private def w632 : Row := ⟨0,0,0,-27197052782,0,0,0⟩
private def w633 : Row := ⟨-4309577159,-111229161,0,-6943989217,0,0,0⟩
private def w634 : Row := ⟨-386073179,0,0,-9401462517,0,0,0⟩
private def w635 : Row := ⟨0,0,0,-7827860370,7615776288,0,0⟩
private def w636 : Row := ⟨0,0,0,-19328962872,0,0,0⟩
private def w638 : Row := ⟨0,0,0,-56322551440,0,0,0⟩
private def w639 : Row := ⟨0,5829098974,0,0,0,0,0⟩
private def w640 : Row := ⟨0,36657304833,0,0,0,0,0⟩
private def w641 : Row := ⟨0,0,0,-7439527157,7287753592,0,0⟩
private def w642 : Row := ⟨-13002832664,15128271573,0,601820024,0,0,0⟩
private def w643 : Row := ⟨-9749641684,-1326744929,0,-17129030121,0,0,0⟩
private def w645 : Row := ⟨0,1085355191,0,0,0,0,0⟩
private def w646 : Row := ⟨0,5868873724,0,0,0,0,0⟩
private def w838 : Row := ⟨-29311263453,-6362352235,0,22741735342,0,0,0⟩
private def w839 : Row := ⟨0,14128518777,0,-15929498955,0,0,0⟩
private def w841 : Row := ⟨0,0,0,47322760135,0,0,0⟩
private def w842 : Row := ⟨-19729637870,10291912235,0,-21187686669,0,0,0⟩
private def w845 : Row := ⟨0,0,0,-19083332788,0,0,0⟩
private def w846 : Row := ⟨-3358157462,0,0,8274252344,0,0,0⟩
private def w847 : Row := ⟨-14314721246,-13097633919,0,3973239522,0,0,0⟩
private def w848 : Row := ⟨-2857723920,10048783665,0,-3430212524,0,0,0⟩
private def w849 : Row := ⟨-19667885673,41404561146,0,-3728886123,0,0,0⟩
private def w850 : Row := ⟨0,0,0,-9401524928,0,0,0⟩
private def w851 : Row := ⟨-11288667663,16550135547,0,-15417494948,0,0,0⟩
private def w852 : Row := ⟨-2514472437,36659451384,0,-17637074694,1117716854,0,0⟩
private def w854 : Row := ⟨-238824683,11183774404,0,-7259238867,0,0,0⟩
private def w1300 : Row := ⟨0,0,0,748052747,0,0,0⟩
private def w1305 : Row := ⟨0,0,0,-3127953036,0,0,0⟩
private def w1306 : Row := ⟨0,0,0,-10755118487,0,0,0⟩
private def w1308 : Row := ⟨0,0,0,-4909281741,0,0,0⟩
private def w1309 : Row := ⟨0,0,0,-11615138968,0,0,0⟩
private def w1323 : Row := ⟨0,0,0,3849875774,0,0,0⟩
private def w1324 : Row := ⟨0,0,0,10915460966,0,0,0⟩
private def w1326 : Row := ⟨0,0,0,4550115599,0,0,0⟩
private def w1327 : Row := ⟨0,0,0,4003661117,0,0,0⟩
private def w1329 : Row := ⟨0,0,0,-3065327053,0,0,0⟩
private def w1330 : Row := ⟨0,0,0,-12332284069,0,0,0⟩
private def w1332 : Row := ⟨0,0,0,-2041674723,0,0,0⟩
private def w1333 : Row := ⟨0,0,0,-1662879313,0,0,0⟩
private def w1335 : Row := ⟨0,0,0,-345859224,1064379561,0,0⟩
private def w1336 : Row := ⟨0,0,0,-3088247993,0,0,0⟩
private def w1338 : Row := ⟨0,0,0,-17242084560,0,0,0⟩
private def w1348 : Row := ⟨0,0,0,-9273942836,0,0,0⟩
private def w1377 : Row := ⟨-3171666196,13486315868,0,-6043340754,0,0,0⟩
private def w1378 : Row := ⟨0,0,0,-4227760737,0,0,0⟩
private def w1380 : Row := ⟨0,0,0,-2859038007,0,0,0⟩
private def w1381 : Row := ⟨0,0,0,-2063907953,0,0,0⟩
private def w1383 : Row := ⟨0,0,0,-5147480846,0,0,0⟩
private def w1384 : Row := ⟨0,0,0,-3035579501,0,0,0⟩
private def w1395 : Row := ⟨0,0,0,-6064997689,0,0,0⟩
private def w1396 : Row := ⟨0,4906528438,0,-4238589204,0,0,0⟩
private def w1398 : Row := ⟨0,0,0,-3611377961,0,0,0⟩
private def w1399 : Row := ⟨0,0,0,-1873502990,0,0,0⟩
private def w1401 : Row := ⟨0,0,0,-4197650922,0,0,0⟩
private def w1402 : Row := ⟨0,0,0,-2940853006,0,0,0⟩
private def w1431 : Row := ⟨0,0,0,27384205928,0,0,0⟩
private def w1436 : Row := ⟨0,0,0,-914038431,0,0,0⟩
private def w1439 : Row := ⟨0,0,0,-30875148813,0,0,0⟩
private def w1440 : Row := ⟨0,0,0,30776875523,0,0,0⟩
private def w1441 : Row := ⟨0,0,0,8906385297,0,0,0⟩
private def w1442 : Row := ⟨0,0,0,-20854215302,0,0,0⟩
private def w1445 : Row := ⟨0,0,0,15351037829,0,0,0⟩
private def w1446 : Row := ⟨0,0,0,-16661015702,0,0,0⟩
private def w1448 : Row := ⟨0,0,0,-22006631713,0,0,0⟩
private def w1485 : Row := ⟨-3010054664,12197189917,0,6537960727,0,0,0⟩
private def w1487 : Row := ⟨0,0,0,-8121315305,0,0,0⟩
private def w1488 : Row := ⟨0,0,0,2010068084,0,0,0⟩
private def w1490 : Row := ⟨0,0,0,-14376797951,0,0,0⟩
private def w1491 : Row := ⟨0,0,0,2523405625,0,0,0⟩
private def w1492 : Row := ⟨0,0,0,468856728,0,0,0⟩
private def w1493 : Row := ⟨0,0,0,-22648867991,0,0,0⟩
private def w1494 : Row := ⟨0,0,0,-3380848689,0,0,0⟩
private def w1495 : Row := ⟨0,0,0,-1412650439,0,0,0⟩
private def w1496 : Row := ⟨-8022513607,-10407735154,0,-20805902200,0,0,0⟩
private def w1497 : Row := ⟨0,0,0,1172935308,0,0,0⟩
private def w1499 : Row := ⟨0,0,0,19915076832,0,0,0⟩
private def w1500 : Row := ⟨0,0,0,-4431827890,0,0,0⟩
private def w1502 : Row := ⟨0,0,0,-69043005446,0,0,0⟩
private def w1504 : Row := ⟨0,18692390519,0,1905661858,0,0,0⟩
private def w1505 : Row := ⟨0,0,0,-8583849965,0,0,0⟩
private def w1510 : Row := ⟨0,0,0,0,788219276,0,0⟩
private def w1511 : Row := ⟨0,0,0,-11870920458,0,0,0⟩
private def w1701 : Row := ⟨-5224985914,8533508320,0,-2354444813,0,0,0⟩
private def w1702 : Row := ⟨0,0,0,-1241533359,0,0,0⟩
private def w1703 : Row := ⟨0,0,0,-1412038096,0,0,0⟩
private def w1705 : Row := ⟨0,0,0,0,545179756,0,0⟩
private def w1706 : Row := ⟨0,0,0,-854793496,0,0,0⟩
private def w1709 : Row := ⟨0,0,0,-1261105173,0,0,0⟩
private def w1710 : Row := ⟨-10689455016,12391102797,0,-1496467261,0,0,0⟩
private def w1711 : Row := ⟨-4784897374,4749950563,0,-1051313477,0,0,0⟩
private def w1712 : Row := ⟨-3821408942,6301868316,0,-1171189147,0,0,0⟩
private def w1713 : Row := ⟨-2356398790,0,0,-842449353,388042083,0,0⟩
private def w1714 : Row := ⟨-3359911166,4084651450,0,0,0,0,0⟩
private def w1715 : Row := ⟨0,0,0,37358716,0,0,0⟩
private def w1716 : Row := ⟨0,0,0,-1441773196,0,0,0⟩

private def part0 (code : Nat) : Row :=
  if code < 15 then (if code < 9 then (if code < 4 then (if code < 1 then (if code == 0 then w0 else default) else (if code < 2 then (if code == 1 then w1 else default) else (if code == 2 then w2 else default))) else (if code < 5 then (if code == 4 then w4 else default) else (if code < 8 then (if code == 5 then w5 else default) else (if code == 8 then w8 else default)))) else (if code < 12 then (if code < 10 then (if code == 9 then w9 else default) else (if code < 11 then (if code == 10 then w10 else default) else (if code == 11 then w11 else default))) else (if code < 13 then (if code == 12 then w12 else default) else (if code < 14 then (if code == 13 then w13 else default) else (if code == 14 then w14 else default))))) else (if code < 31 then (if code < 28 then (if code < 17 then (if code == 15 then w15 else default) else (if code < 27 then (if code == 17 then w17 else default) else (if code == 27 then w27 else default))) else (if code < 29 then (if code == 28 then w28 else default) else (if code < 30 then (if code == 29 then w29 else default) else (if code == 30 then w30 else default)))) else (if code < 34 then (if code < 32 then (if code == 31 then w31 else default) else (if code < 33 then (if code == 32 then w32 else default) else (if code == 33 then w33 else default))) else (if code < 35 then (if code == 34 then w34 else default) else (if code < 36 then (if code == 35 then w35 else default) else (if code == 36 then w36 else default)))))

private def part37 (code : Nat) : Row :=
  if code < 53 then (if code < 44 then (if code < 40 then (if code < 38 then (if code == 37 then w37 else default) else (if code < 39 then (if code == 38 then w38 else default) else (if code == 39 then w39 else default))) else (if code < 41 then (if code == 40 then w40 else default) else (if code < 42 then (if code == 41 then w41 else default) else (if code == 42 then w42 else default)))) else (if code < 48 then (if code < 45 then (if code == 44 then w44 else default) else (if code < 47 then (if code == 45 then w45 else default) else (if code == 47 then w47 else default))) else (if code < 49 then (if code == 48 then w48 else default) else (if code < 51 then (if code == 49 then w49 else default) else (if code == 51 then w51 else default))))) else (if code < 89 then (if code < 83 then (if code < 81 then (if code == 53 then w53 else default) else (if code < 82 then (if code == 81 then w81 else default) else (if code == 82 then w82 else default))) else (if code < 87 then (if code == 83 then w83 else default) else (if code < 88 then (if code == 87 then w87 else default) else (if code == 88 then w88 else default)))) else (if code < 101 then (if code < 99 then (if code == 89 then w89 else default) else (if code < 100 then (if code == 99 then w99 else default) else (if code == 100 then w100 else default))) else (if code < 105 then (if code == 101 then w101 else default) else (if code < 106 then (if code == 105 then w105 else default) else (if code == 106 then w106 else default)))))

private def part107 (code : Nat) : Row :=
  if code < 149 then (if code < 143 then (if code < 137 then (if code < 135 then (if code == 107 then w107 else default) else (if code < 136 then (if code == 135 then w135 else default) else (if code == 136 then w136 else default))) else (if code < 139 then (if code == 137 then w137 else default) else (if code < 140 then (if code == 139 then w139 else default) else (if code == 140 then w140 else default)))) else (if code < 146 then (if code < 144 then (if code == 143 then w143 else default) else (if code < 145 then (if code == 144 then w144 else default) else (if code == 145 then w145 else default))) else (if code < 147 then (if code == 146 then w146 else default) else (if code < 148 then (if code == 147 then w147 else default) else (if code == 148 then w148 else default))))) else (if code < 195 then (if code < 189 then (if code < 150 then (if code == 149 then w149 else default) else (if code < 152 then (if code == 150 then w150 else default) else (if code == 152 then w152 else default))) else (if code < 190 then (if code == 189 then w189 else default) else (if code < 191 then (if code == 190 then w190 else default) else (if code == 191 then w191 else default)))) else (if code < 198 then (if code < 196 then (if code == 195 then w195 else default) else (if code < 197 then (if code == 196 then w196 else default) else (if code == 197 then w197 else default))) else (if code < 199 then (if code == 198 then w198 else default) else (if code < 200 then (if code == 199 then w199 else default) else (if code == 200 then w200 else default)))))

private def part204 (code : Nat) : Row :=
  if code < 420 then (if code < 215 then (if code < 208 then (if code < 206 then (if code == 204 then w204 else default) else (if code < 207 then (if code == 206 then w206 else default) else (if code == 207 then w207 else default))) else (if code < 209 then (if code == 208 then w208 else default) else (if code < 214 then (if code == 209 then w209 else default) else (if code == 214 then w214 else default)))) else (if code < 413 then (if code < 405 then (if code == 215 then w215 else default) else (if code < 407 then (if code == 405 then w405 else default) else (if code == 407 then w407 else default))) else (if code < 414 then (if code == 413 then w413 else default) else (if code < 416 then (if code == 414 then w414 else default) else (if code == 416 then w416 else default))))) else (if code < 440 then (if code < 433 then (if code < 422 then (if code == 420 then w420 else default) else (if code < 432 then (if code == 422 then w422 else default) else (if code == 432 then w432 else default))) else (if code < 434 then (if code == 433 then w433 else default) else (if code < 437 then (if code == 434 then w434 else default) else (if code == 437 then w437 else default)))) else (if code < 443 then (if code < 441 then (if code == 440 then w440 else default) else (if code < 442 then (if code == 441 then w441 else default) else (if code == 442 then w442 else default))) else (if code < 446 then (if code == 443 then w443 else default) else (if code < 447 then (if code == 446 then w446 else default) else (if code == 447 then w447 else default)))))

private def part449 (code : Nat) : Row :=
  if code < 479 then (if code < 466 then (if code < 461 then (if code < 459 then (if code == 449 then w449 else default) else (if code < 460 then (if code == 459 then w459 else default) else (if code == 460 then w460 else default))) else (if code < 464 then (if code == 461 then w461 else default) else (if code < 465 then (if code == 464 then w464 else default) else (if code == 465 then w465 else default)))) else (if code < 470 then (if code < 467 then (if code == 466 then w466 else default) else (if code < 469 then (if code == 467 then w467 else default) else (if code == 469 then w469 else default))) else (if code < 472 then (if code == 470 then w470 else default) else (if code < 476 then (if code == 472 then w472 else default) else (if code == 476 then w476 else default))))) else (if code < 517 then (if code < 513 then (if code < 484 then (if code == 479 then w479 else default) else (if code < 485 then (if code == 484 then w484 else default) else (if code == 485 then w485 else default))) else (if code < 514 then (if code == 513 then w513 else default) else (if code < 515 then (if code == 514 then w514 else default) else (if code == 515 then w515 else default)))) else (if code < 520 then (if code < 518 then (if code == 517 then w517 else default) else (if code < 519 then (if code == 518 then w518 else default) else (if code == 519 then w519 else default))) else (if code < 521 then (if code == 520 then w520 else default) else (if code < 531 then (if code == 521 then w521 else default) else (if code == 531 then w531 else default)))))

private def part533 (code : Nat) : Row :=
  if code < 578 then (if code < 569 then (if code < 539 then (if code < 534 then (if code == 533 then w533 else default) else (if code < 538 then (if code == 534 then w534 else default) else (if code == 538 then w538 else default))) else (if code < 567 then (if code == 539 then w539 else default) else (if code < 568 then (if code == 567 then w567 else default) else (if code == 568 then w568 else default)))) else (if code < 575 then (if code < 571 then (if code == 569 then w569 else default) else (if code < 572 then (if code == 571 then w571 else default) else (if code == 572 then w572 else default))) else (if code < 576 then (if code == 575 then w575 else default) else (if code < 577 then (if code == 576 then w576 else default) else (if code == 577 then w577 else default))))) else (if code < 621 then (if code < 581 then (if code < 579 then (if code == 578 then w578 else default) else (if code < 580 then (if code == 579 then w579 else default) else (if code == 580 then w580 else default))) else (if code < 582 then (if code == 581 then w581 else default) else (if code < 584 then (if code == 582 then w582 else default) else (if code == 584 then w584 else default)))) else (if code < 624 then (if code < 622 then (if code == 621 then w621 else default) else (if code < 623 then (if code == 622 then w622 else default) else (if code == 623 then w623 else default))) else (if code < 625 then (if code == 624 then w624 else default) else (if code < 626 then (if code == 625 then w625 else default) else (if code == 626 then w626 else default)))))

private def part627 (code : Nat) : Row :=
  if code < 640 then (if code < 633 then (if code < 630 then (if code < 628 then (if code == 627 then w627 else default) else (if code < 629 then (if code == 628 then w628 else default) else (if code == 629 then w629 else default))) else (if code < 631 then (if code == 630 then w630 else default) else (if code < 632 then (if code == 631 then w631 else default) else (if code == 632 then w632 else default)))) else (if code < 636 then (if code < 634 then (if code == 633 then w633 else default) else (if code < 635 then (if code == 634 then w634 else default) else (if code == 635 then w635 else default))) else (if code < 638 then (if code == 636 then w636 else default) else (if code < 639 then (if code == 638 then w638 else default) else (if code == 639 then w639 else default))))) else (if code < 838 then (if code < 643 then (if code < 641 then (if code == 640 then w640 else default) else (if code < 642 then (if code == 641 then w641 else default) else (if code == 642 then w642 else default))) else (if code < 645 then (if code == 643 then w643 else default) else (if code < 646 then (if code == 645 then w645 else default) else (if code == 646 then w646 else default)))) else (if code < 842 then (if code < 839 then (if code == 838 then w838 else default) else (if code < 841 then (if code == 839 then w839 else default) else (if code == 841 then w841 else default))) else (if code < 845 then (if code == 842 then w842 else default) else (if code < 846 then (if code == 845 then w845 else default) else (if code == 846 then w846 else default)))))

private def part847 (code : Nat) : Row :=
  if code < 1323 then (if code < 854 then (if code < 850 then (if code < 848 then (if code == 847 then w847 else default) else (if code < 849 then (if code == 848 then w848 else default) else (if code == 849 then w849 else default))) else (if code < 851 then (if code == 850 then w850 else default) else (if code < 852 then (if code == 851 then w851 else default) else (if code == 852 then w852 else default)))) else (if code < 1306 then (if code < 1300 then (if code == 854 then w854 else default) else (if code < 1305 then (if code == 1300 then w1300 else default) else (if code == 1305 then w1305 else default))) else (if code < 1308 then (if code == 1306 then w1306 else default) else (if code < 1309 then (if code == 1308 then w1308 else default) else (if code == 1309 then w1309 else default))))) else (if code < 1332 then (if code < 1327 then (if code < 1324 then (if code == 1323 then w1323 else default) else (if code < 1326 then (if code == 1324 then w1324 else default) else (if code == 1326 then w1326 else default))) else (if code < 1329 then (if code == 1327 then w1327 else default) else (if code < 1330 then (if code == 1329 then w1329 else default) else (if code == 1330 then w1330 else default)))) else (if code < 1336 then (if code < 1333 then (if code == 1332 then w1332 else default) else (if code < 1335 then (if code == 1333 then w1333 else default) else (if code == 1335 then w1335 else default))) else (if code < 1338 then (if code == 1336 then w1336 else default) else (if code < 1348 then (if code == 1338 then w1338 else default) else (if code == 1348 then w1348 else default)))))

private def part1377 (code : Nat) : Row :=
  if code < 1431 then (if code < 1395 then (if code < 1381 then (if code < 1378 then (if code == 1377 then w1377 else default) else (if code < 1380 then (if code == 1378 then w1378 else default) else (if code == 1380 then w1380 else default))) else (if code < 1383 then (if code == 1381 then w1381 else default) else (if code < 1384 then (if code == 1383 then w1383 else default) else (if code == 1384 then w1384 else default)))) else (if code < 1399 then (if code < 1396 then (if code == 1395 then w1395 else default) else (if code < 1398 then (if code == 1396 then w1396 else default) else (if code == 1398 then w1398 else default))) else (if code < 1401 then (if code == 1399 then w1399 else default) else (if code < 1402 then (if code == 1401 then w1401 else default) else (if code == 1402 then w1402 else default))))) else (if code < 1445 then (if code < 1440 then (if code < 1436 then (if code == 1431 then w1431 else default) else (if code < 1439 then (if code == 1436 then w1436 else default) else (if code == 1439 then w1439 else default))) else (if code < 1441 then (if code == 1440 then w1440 else default) else (if code < 1442 then (if code == 1441 then w1441 else default) else (if code == 1442 then w1442 else default)))) else (if code < 1485 then (if code < 1446 then (if code == 1445 then w1445 else default) else (if code < 1448 then (if code == 1446 then w1446 else default) else (if code == 1448 then w1448 else default))) else (if code < 1487 then (if code == 1485 then w1485 else default) else (if code < 1488 then (if code == 1487 then w1487 else default) else (if code == 1488 then w1488 else default)))))

private def part1490 (code : Nat) : Row :=
  if code < 1505 then (if code < 1496 then (if code < 1493 then (if code < 1491 then (if code == 1490 then w1490 else default) else (if code < 1492 then (if code == 1491 then w1491 else default) else (if code == 1492 then w1492 else default))) else (if code < 1494 then (if code == 1493 then w1493 else default) else (if code < 1495 then (if code == 1494 then w1494 else default) else (if code == 1495 then w1495 else default)))) else (if code < 1500 then (if code < 1497 then (if code == 1496 then w1496 else default) else (if code < 1499 then (if code == 1497 then w1497 else default) else (if code == 1499 then w1499 else default))) else (if code < 1502 then (if code == 1500 then w1500 else default) else (if code < 1504 then (if code == 1502 then w1502 else default) else (if code == 1504 then w1504 else default))))) else (if code < 1705 then (if code < 1701 then (if code < 1510 then (if code == 1505 then w1505 else default) else (if code < 1511 then (if code == 1510 then w1510 else default) else (if code == 1511 then w1511 else default))) else (if code < 1702 then (if code == 1701 then w1701 else default) else (if code < 1703 then (if code == 1702 then w1702 else default) else (if code == 1703 then w1703 else default)))) else (if code < 1710 then (if code < 1706 then (if code == 1705 then w1705 else default) else (if code < 1709 then (if code == 1706 then w1706 else default) else (if code == 1709 then w1709 else default))) else (if code < 1711 then (if code == 1710 then w1710 else default) else (if code < 1712 then (if code == 1711 then w1711 else default) else (if code == 1712 then w1712 else default)))))

private def part1713 (code : Nat) : Row :=
  if code < 1715 then (if code < 1714 then (if code == 1713 then w1713 else default) else (if code == 1714 then w1714 else default)) else (if code < 1716 then (if code == 1715 then w1715 else default) else (if code == 1716 then w1716 else default))

def weights (code : Nat) : Row :=
  if code < 533 then (if code < 107 then (if code < 37 then (part0 code) else (part37 code)) else (if code < 204 then (part107 code) else (if code < 449 then (part204 code) else (part449 code)))) else (if code < 1377 then (if code < 627 then (part533 code) else (if code < 847 then (part627 code) else (part847 code))) else (if code < 1490 then (part1377 code) else (if code < 1713 then (part1490 code) else (part1713 code))))

open PairMoment

private def v0 : Array Int := #[-1,0,-2,1,0,2,1,0,0,0,1,1,1,0,-3,0,0,0,0,0,0,0,0,0,0,0,0,2,4,0,0,0,0,1,-4,0]
private def v1 : Array Int := #[0,0,1,0,0,-2,3,0,-2,-1,-1,0,-3,4,2,0,0,0,0,0,0,0,0,0,0,0,0,0,-3,0,0,0,0,4,0,0]
private def v2 : Array Int := #[0,0,0,1,-1,0,3,-3,0,2,0,-1,3,0,-3,0,0,0,0,0,0,0,0,0,0,0,0,-2,0,0,0,0,0,-1,4,-1]
private def v3 : Array Int := #[4,0,-1,0,0,1,-1,1,-3,0,-1,-1,-1,1,2,-1,2,-3,0,0,0,0,0,0,0,0,0,4,0,0,0,-3,0,0,0,0]
private def v4 : Array Int := #[-1,0,1,0,0,0,4,0,-3,0,2,0,-1,0,0,-2,0,1,0,0,0,0,0,0,0,0,0,3,-4,0,-2,2,0,0,0,0]
private def v5 : Array Int := #[0,0,0,0,0,0,4,-3,0,2,0,-1,2,0,-2,1,0,-1,0,0,0,0,0,0,0,0,0,-4,4,0,0,0,1,0,0,0]
private def v6 : Array Int := #[4,1,0,0,0,0,-2,-1,0,-2,0,-2,2,0,2,4,0,-3,0,0,0,0,0,0,0,0,0,1,2,1,0,0,-2,0,0,0]
private def v7 : Array Int := #[0,-1,0,0,0,0,1,0,0,0,0,4,0,0,-2,1,0,-3,0,0,0,0,0,0,0,0,0,0,-3,0,-4,3,3,0,0,0]
private def v8 : Array Int := #[-1,-2,0,0,0,0,2,0,0,3,0,-3,0,0,-2,4,0,-2,0,0,0,0,0,0,0,0,0,0,-1,0,2,2,-3,0,0,0]
private def v9 : Array Int := #[2,-3,0,-1,2,0,0,0,0,-2,0,0,0,0,0,4,0,-2,0,0,0,0,0,0,0,0,0,0,0,1,-1,0,-1,1,0,-1]

def factors : Nat → Factors
  | 3 => [(314653795, fun x => v0[x]?.getD 0)]
  | 4 => [(76240469, fun x => v1[x]?.getD 0)]
  | 9 => [(2707117, fun x => v2[x]?.getD 0)]
  | 15 => [(156675011, fun x => v3[x]?.getD 0)]
  | 16 => [(309382832, fun x => v4[x]?.getD 0)]
  | 21 => [(6306759, fun x => v5[x]?.getD 0),(9973454, fun x => v6[x]?.getD 0)]
  | 22 => [(130731218, fun x => v7[x]?.getD 0),(13480228, fun x => v8[x]?.getD 0)]
  | 46 => [(10553437, fun x => v9[x]?.getD 0)]
  | _ => []

def gram : Gram := fun p => dot (factors p)

def score := netScore shape weights gram

end CH.CompromiseGeneric.Cases.n39_d13_h15_rpooled
