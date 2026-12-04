import checkpoints.compromise_generic_20261201.cg_BudgetTable

namespace CH.CompromiseGeneric.Cases.n47_d16_h19_rpooled
open BudgetTable Four

def shape : Shape := ⟨16,19,11,11,false⟩

private def w0 : Row := ⟨0,221783890,0,-647183315,0,0,0⟩
private def w1 : Row := ⟨0,0,0,0,0,106663818,0⟩
private def w2 : Row := ⟨0,0,0,0,0,512893278,0⟩
private def w4 : Row := ⟨0,0,0,0,0,481407527,0⟩
private def w5 : Row := ⟨0,0,0,-447191091,0,0,0⟩
private def w8 : Row := ⟨0,0,0,0,0,518429492,0⟩
private def w9 : Row := ⟨387493703,0,0,-352496053,0,202796177,0⟩
private def w10 : Row := ⟨0,223180505,0,-12168828,0,9441904,0⟩
private def w11 : Row := ⟨0,0,0,0,0,199883467,0⟩
private def w12 : Row := ⟨0,0,0,0,0,67003089,0⟩
private def w13 : Row := ⟨-1536230243,0,0,-214845205,0,0,0⟩
private def w14 : Row := ⟨0,0,0,0,0,577493919,0⟩
private def w15 : Row := ⟨0,0,0,-232088031,0,56131490,0⟩
private def w17 : Row := ⟨0,0,0,-816588590,0,0,0⟩
private def w27 : Row := ⟨279536419,377002976,0,-80580055,0,182186986,0⟩
private def w29 : Row := ⟨0,0,0,-299250005,0,0,0⟩
private def w30 : Row := ⟨0,0,0,-530767447,0,168135278,0⟩
private def w31 : Row := ⟨0,0,0,-175712669,0,0,0⟩
private def w32 : Row := ⟨0,0,0,-1218590281,0,188515074,0⟩
private def w33 : Row := ⟨0,0,0,0,0,300591416,0⟩
private def w34 : Row := ⟨0,0,0,-88310979,0,0,0⟩
private def w35 : Row := ⟨0,0,0,0,0,24937712,0⟩
private def w36 : Row := ⟨245048250,496830308,0,-335516603,0,372282530,0⟩
private def w37 : Row := ⟨-306432075,314691220,0,-144105695,338252733,0,0⟩
private def w38 : Row := ⟨0,0,0,-956196604,0,96249617,0⟩
private def w39 : Row := ⟨-124804048,0,0,-806162464,0,142910131,0⟩
private def w40 : Row := ⟨-382606708,0,0,-749904697,0,0,0⟩
private def w41 : Row := ⟨0,0,0,-1215413303,0,230848719,0⟩
private def w42 : Row := ⟨0,0,0,-961004449,0,275366269,0⟩
private def w44 : Row := ⟨0,0,0,-1651441958,0,233748145,0⟩
private def w45 : Row := ⟨0,0,0,0,0,151678637,0⟩
private def w48 : Row := ⟨532133343,2111727754,0,0,0,0,0⟩
private def w49 : Row := ⟨0,1642667581,0,0,0,0,0⟩
private def w51 : Row := ⟨0,0,0,0,0,46715990,0⟩
private def w52 : Row := ⟨0,0,0,0,0,29096028,0⟩
private def w81 : Row := ⟨58860495,2645210625,0,-4099858525,0,1340569579,0⟩
private def w82 : Row := ⟨-2512097066,6594536982,0,-3716732848,0,1006110988,0⟩
private def w83 : Row := ⟨0,0,0,-4515800746,0,1199439742,0⟩
private def w87 : Row := ⟨0,0,0,-7675869251,0,1663163393,0⟩
private def w88 : Row := ⟨0,4519593517,0,-6197922753,0,726921627,0⟩
private def w89 : Row := ⟨0,0,0,-7547214044,0,1488562455,0⟩
private def w99 : Row := ⟨0,6977283396,0,-1451276650,0,865403997,0⟩
private def w100 : Row := ⟨-1826818123,6672839504,0,-54904053,0,0,0⟩
private def w101 : Row := ⟨0,0,0,-1194789712,0,729789374,0⟩
private def w105 : Row := ⟨0,778171730,0,-1389514694,0,563396611,0⟩
private def w106 : Row := ⟨-347633781,0,0,-746214065,0,0,0⟩
private def w107 : Row := ⟨0,0,0,-1250443580,0,488167137,0⟩
private def w135 : Row := ⟨0,0,0,0,0,176610329,0⟩
private def w136 : Row := ⟨0,1139882642,0,0,0,0,0⟩
private def w137 : Row := ⟨0,202714636,0,-107350960,0,86371943,0⟩
private def w140 : Row := ⟨0,0,0,-953357809,0,0,0⟩
private def w143 : Row := ⟨0,0,0,0,0,71655644,0⟩
private def w144 : Row := ⟨0,442834012,0,0,0,39803658,0⟩
private def w145 : Row := ⟨-171484842,1367839254,0,-409885884,0,0,0⟩
private def w146 : Row := ⟨0,47356626,0,0,0,105357786,0⟩
private def w147 : Row := ⟨0,366268931,0,0,0,0,0⟩
private def w148 : Row := ⟨0,0,0,-700109139,0,221084443,0⟩
private def w149 : Row := ⟨887560189,0,0,0,0,84330214,0⟩
private def w150 : Row := ⟨0,155825471,0,-484811142,0,210028449,0⟩
private def w152 : Row := ⟨0,0,0,0,0,201021479,0⟩
private def w189 : Row := ⟨0,341396981,0,-2164840187,712241563,0,0⟩
private def w190 : Row := ⟨0,3657838863,0,-3906093484,0,240577534,0⟩
private def w191 : Row := ⟨0,0,0,-46322528,0,217558292,0⟩
private def w195 : Row := ⟨-740796428,193137018,0,-1321357214,815272753,0,0⟩
private def w196 : Row := ⟨-95372064,1390802437,0,-2118250487,0,314059872,0⟩
private def w197 : Row := ⟨0,0,0,0,0,224754025,0⟩
private def w198 : Row := ⟨-3235465433,0,0,-613361305,0,240325984,0⟩
private def w199 : Row := ⟨-6311191509,0,0,-5247223484,0,589866149,0⟩
private def w200 : Row := ⟨0,0,0,-1003379948,400466163,189181764,0⟩
private def w204 : Row := ⟨-1385731249,0,0,-2543787110,0,495340798,0⟩
private def w206 : Row := ⟨0,0,0,-3789124887,0,611156401,0⟩
private def w207 : Row := ⟨-95154807,3231818522,0,0,0,0,0⟩
private def w208 : Row := ⟨0,5097931260,0,0,0,179322881,0⟩
private def w209 : Row := ⟨0,134743377,0,-960692679,0,382093359,0⟩
private def w213 : Row := ⟨0,113815580,0,0,0,181244494,0⟩
private def w214 : Row := ⟨0,929429309,0,0,0,62952557,0⟩
private def w215 : Row := ⟨0,0,0,-907146983,0,184714924,0⟩
private def w405 : Row := ⟨0,0,0,-2157827114,0,0,0⟩
private def w407 : Row := ⟨0,1814414956,0,-2337262557,0,18287832,0⟩
private def w413 : Row := ⟨0,0,0,-2575761493,0,104537854,0⟩
private def w414 : Row := ⟨-133593808,3400249834,0,-3698114826,0,410859752,0⟩
private def w416 : Row := ⟨-84331334,1717848437,0,-2531663759,0,296099983,0⟩
private def w420 : Row := ⟨-49262474,3196873000,0,-3871017275,0,467436999,0⟩
private def w422 : Row := ⟨0,1514471603,0,-2704566209,0,352677229,0⟩
private def w437 : Row := ⟨0,0,0,-270283199,0,0,0⟩
private def w440 : Row := ⟨0,0,0,-315796675,0,0,0⟩
private def w443 : Row := ⟨0,0,0,-38612779,0,0,0⟩
private def w447 : Row := ⟨0,0,0,18528321,0,0,0⟩
private def w449 : Row := ⟨0,0,0,-721109753,0,0,0⟩
private def w459 : Row := ⟨0,16953122,0,-234146774,0,0,0⟩
private def w461 : Row := ⟨0,0,0,-595148344,0,0,0⟩
private def w462 : Row := ⟨0,0,0,-71527927,0,0,0⟩
private def w464 : Row := ⟨0,0,0,-2369674094,0,0,0⟩
private def w466 : Row := ⟨0,0,0,-314011987,0,0,0⟩
private def w467 : Row := ⟨0,0,0,-71186071,0,0,0⟩
private def w468 : Row := ⟨0,0,0,0,397558276,0,0⟩
private def w469 : Row := ⟨0,0,0,-190693835,37918163,0,0⟩
private def w470 : Row := ⟨0,2568033646,0,-3003475970,0,0,0⟩
private def w473 : Row := ⟨0,0,0,763671501,0,0,0⟩
private def w474 : Row := ⟨0,0,0,-904454476,0,0,0⟩
private def w476 : Row := ⟨0,0,0,-3358229969,423444918,0,0⟩
private def w479 : Row := ⟨0,0,0,-1011024372,544684777,0,0⟩
private def w485 : Row := ⟨0,0,0,-671071562,0,0,0⟩
private def w513 : Row := ⟨0,0,0,103146611,674048545,0,0⟩
private def w515 : Row := ⟨0,0,0,-829805029,1273481223,0,0⟩
private def w518 : Row := ⟨0,0,0,-5763544208,0,0,0⟩
private def w519 : Row := ⟨0,0,0,0,3439508538,0,0⟩
private def w520 : Row := ⟨0,0,0,-983361687,226287860,0,0⟩
private def w521 : Row := ⟨0,0,0,-5610024859,843083343,0,0⟩
private def w533 : Row := ⟨0,0,0,-987951466,0,0,0⟩
private def w534 : Row := ⟨0,0,0,-270655553,0,0,0⟩
private def w538 : Row := ⟨0,0,0,0,416441998,0,0⟩
private def w539 : Row := ⟨0,0,0,-2457448215,0,0,0⟩
private def w567 : Row := ⟨0,23809524,0,0,0,0,0⟩
private def w576 : Row := ⟨0,71428571,0,0,0,0,0⟩
private def w577 : Row := ⟨-596486916,130916990,0,-265899624,0,0,0⟩
private def w578 : Row := ⟨-31613890,0,0,-46511110,0,0,0⟩
private def w579 : Row := ⟨0,35714286,0,0,0,0,0⟩
private def w580 : Row := ⟨215998812,0,0,0,0,0,0⟩
private def w581 : Row := ⟨0,0,0,-93022219,0,0,0⟩
private def w582 : Row := ⟨0,0,0,-578310358,0,0,0⟩
private def w584 : Row := ⟨0,0,0,-1249642936,0,0,0⟩
private def w621 : Row := ⟨-476996725,308025021,0,-62018071,0,0,0⟩
private def w622 : Row := ⟨-600759826,0,0,358711458,0,0,0⟩
private def w623 : Row := ⟨0,0,0,332047620,456443815,0,0⟩
private def w624 : Row := ⟨0,0,0,-17256345,153989367,0,0⟩
private def w625 : Row := ⟨-175646207,0,0,778630935,0,0,0⟩
private def w626 : Row := ⟨0,0,0,-1120760601,0,0,0⟩
private def w628 : Row := ⟨159087575,772291468,0,-1114314767,0,0,0⟩
private def w630 : Row := ⟨0,2512560844,0,-114922453,130562806,0,0⟩
private def w631 : Row := ⟨256759161,0,0,-78431240,374394363,0,0⟩
private def w632 : Row := ⟨0,0,0,-1686017417,90736661,0,0⟩
private def w633 : Row := ⟨-380723591,1762919266,0,-665625307,0,0,0⟩
private def w634 : Row := ⟨-763957987,-1321202944,0,-282161774,0,0,0⟩
private def w635 : Row := ⟨0,0,0,-1256235311,2713458292,0,0⟩
private def w636 : Row := ⟨0,0,0,-2389449014,0,0,0⟩
private def w638 : Row := ⟨0,0,0,-3796186257,0,0,0⟩
private def w639 : Row := ⟨0,118855794,0,0,0,0,0⟩
private def w640 : Row := ⟨0,28519659,0,0,0,0,0⟩
private def w642 : Row := ⟨-728673282,710778075,0,0,0,0,0⟩
private def w643 : Row := ⟨0,641792194,0,0,0,0,0⟩
private def w645 : Row := ⟨-71310864,6519339,0,-88606265,0,0,0⟩
private def w646 : Row := ⟨0,30591909,0,0,0,0,0⟩
private def w647 : Row := ⟨0,0,0,-329707949,0,0,0⟩
private def w838 : Row := ⟨-2520033266,0,0,0,0,0,0⟩
private def w839 : Row := ⟨0,244615092,0,0,0,0,0⟩
private def w841 : Row := ⟨0,0,0,3109177526,0,0,0⟩
private def w842 : Row := ⟨-1012553694,495977805,0,-424070919,0,0,0⟩
private def w846 : Row := ⟨0,0,0,474404466,69581977,0,0⟩
private def w847 : Row := ⟨-3384241969,-2170681458,0,153989367,0,0,0⟩
private def w848 : Row := ⟨0,1721058351,0,-894877782,0,0,0⟩
private def w849 : Row := ⟨-2816323220,0,0,0,0,0,0⟩
private def w850 : Row := ⟨-292394972,0,0,-1366309087,0,0,0⟩
private def w851 : Row := ⟨-2682898434,4142188483,0,-1560214714,0,0,0⟩
private def w852 : Row := ⟨-126774203,4288476437,0,-2253631006,0,0,0⟩
private def w854 : Row := ⟨0,2323613887,0,-863041909,243400231,0,0⟩
private def w1296 : Row := ⟨0,0,0,216245938,0,0,0⟩
private def w1300 : Row := ⟨0,0,0,25011147,0,0,0⟩
private def w1305 : Row := ⟨0,0,0,-297765111,0,0,0⟩
private def w1306 : Row := ⟨0,0,0,-1510690532,0,0,0⟩
private def w1309 : Row := ⟨0,0,0,-971668336,0,0,0⟩
private def w1324 : Row := ⟨0,0,0,438687108,0,0,0⟩
private def w1327 : Row := ⟨0,0,0,201120761,0,0,0⟩
private def w1330 : Row := ⟨0,0,0,-191380824,0,0,0⟩
private def w1336 : Row := ⟨0,0,0,-132064392,0,0,0⟩
private def w1338 : Row := ⟨0,0,0,-6373184659,0,0,0⟩
private def w1345 : Row := ⟨0,0,0,411222080,0,0,0⟩
private def w1377 : Row := ⟨0,996411695,0,-67993431,0,0,0⟩
private def w1381 : Row := ⟨0,0,0,-36756901,0,0,0⟩
private def w1383 : Row := ⟨0,0,0,-258877479,0,0,0⟩
private def w1384 : Row := ⟨0,0,0,-175005837,0,0,0⟩
private def w1396 : Row := ⟨0,946218631,0,0,111295986,0,0⟩
private def w1398 : Row := ⟨0,0,0,-88639165,0,0,0⟩
private def w1399 : Row := ⟨0,0,0,-125396066,0,0,0⟩
private def w1401 : Row := ⟨0,0,0,-170238314,0,0,0⟩
private def w1402 : Row := ⟨0,0,0,-86366672,0,0,0⟩
private def w1433 : Row := ⟨0,0,0,297128822,0,0,0⟩
private def w1439 : Row := ⟨0,0,0,-1690287334,0,0,0⟩
private def w1440 : Row := ⟨0,0,0,1431627660,0,0,0⟩
private def w1441 : Row := ⟨0,0,0,159715713,0,0,0⟩
private def w1442 : Row := ⟨0,0,0,-717288813,0,0,0⟩
private def w1446 : Row := ⟨0,0,0,-687038540,0,0,0⟩
private def w1448 : Row := ⟨0,0,0,-1577014697,0,0,0⟩
private def w1485 : Row := ⟨-96857983,415949769,0,-173984664,0,0,0⟩
private def w1490 : Row := ⟨0,0,0,-3230518016,0,0,0⟩
private def w1491 : Row := ⟨0,0,0,-147233729,0,0,0⟩
private def w1495 : Row := ⟨0,0,0,0,1055173461,0,0⟩
private def w1496 : Row := ⟨-2499955764,0,0,0,0,0,0⟩
private def w1498 : Row := ⟨0,0,0,-99824287,14852290,0,0⟩
private def w1499 : Row := ⟨0,0,0,1450657335,0,0,0⟩
private def w1500 : Row := ⟨0,0,0,10912708,0,0,0⟩
private def w1502 : Row := ⟨0,0,0,-7280944796,0,0,0⟩
private def w1511 : Row := ⟨0,0,0,-461301795,0,0,0⟩
private def w1701 : Row := ⟨-118127578,96064355,0,0,0,0,0⟩
private def w1706 : Row := ⟨0,0,0,-164948125,0,0,0⟩
private def w1709 : Row := ⟨0,0,0,-88639165,0,0,0⟩
private def w1710 : Row := ⟨-691897896,543350243,0,0,0,0,0⟩
private def w1711 : Row := ⟨-736273274,823313339,0,-148953436,0,0,0⟩
private def w1712 : Row := ⟨-438146042,529235132,0,-90533774,0,0,0⟩
private def w1713 : Row := ⟨-515175295,283030783,0,-87198580,0,0,0⟩
private def w1714 : Row := ⟨-769423272,684741021,0,-88639165,0,0,0⟩
private def w1715 : Row := ⟨0,0,0,-76308960,0,0,0⟩
private def w1716 : Row := ⟨0,0,0,-164948125,0,0,0⟩

private def part0 (code : Nat) : Row :=
  if code < 15 then (if code < 9 then (if code < 4 then (if code < 1 then (if code == 0 then w0 else default) else (if code < 2 then (if code == 1 then w1 else default) else (if code == 2 then w2 else default))) else (if code < 5 then (if code == 4 then w4 else default) else (if code < 8 then (if code == 5 then w5 else default) else (if code == 8 then w8 else default)))) else (if code < 12 then (if code < 10 then (if code == 9 then w9 else default) else (if code < 11 then (if code == 10 then w10 else default) else (if code == 11 then w11 else default))) else (if code < 13 then (if code == 12 then w12 else default) else (if code < 14 then (if code == 13 then w13 else default) else (if code == 14 then w14 else default))))) else (if code < 32 then (if code < 29 then (if code < 17 then (if code == 15 then w15 else default) else (if code < 27 then (if code == 17 then w17 else default) else (if code == 27 then w27 else default))) else (if code < 30 then (if code == 29 then w29 else default) else (if code < 31 then (if code == 30 then w30 else default) else (if code == 31 then w31 else default)))) else (if code < 35 then (if code < 33 then (if code == 32 then w32 else default) else (if code < 34 then (if code == 33 then w33 else default) else (if code == 34 then w34 else default))) else (if code < 36 then (if code == 35 then w35 else default) else (if code < 37 then (if code == 36 then w36 else default) else (if code == 37 then w37 else default)))))

private def part38 (code : Nat) : Row :=
  if code < 82 then (if code < 45 then (if code < 41 then (if code < 39 then (if code == 38 then w38 else default) else (if code < 40 then (if code == 39 then w39 else default) else (if code == 40 then w40 else default))) else (if code < 42 then (if code == 41 then w41 else default) else (if code < 44 then (if code == 42 then w42 else default) else (if code == 44 then w44 else default)))) else (if code < 51 then (if code < 48 then (if code == 45 then w45 else default) else (if code < 49 then (if code == 48 then w48 else default) else (if code == 49 then w49 else default))) else (if code < 52 then (if code == 51 then w51 else default) else (if code < 81 then (if code == 52 then w52 else default) else (if code == 81 then w81 else default))))) else (if code < 100 then (if code < 88 then (if code < 83 then (if code == 82 then w82 else default) else (if code < 87 then (if code == 83 then w83 else default) else (if code == 87 then w87 else default))) else (if code < 89 then (if code == 88 then w88 else default) else (if code < 99 then (if code == 89 then w89 else default) else (if code == 99 then w99 else default)))) else (if code < 106 then (if code < 101 then (if code == 100 then w100 else default) else (if code < 105 then (if code == 101 then w101 else default) else (if code == 105 then w105 else default))) else (if code < 107 then (if code == 106 then w106 else default) else (if code < 135 then (if code == 107 then w107 else default) else (if code == 135 then w135 else default)))))

private def part136 (code : Nat) : Row :=
  if code < 189 then (if code < 146 then (if code < 143 then (if code < 137 then (if code == 136 then w136 else default) else (if code < 140 then (if code == 137 then w137 else default) else (if code == 140 then w140 else default))) else (if code < 144 then (if code == 143 then w143 else default) else (if code < 145 then (if code == 144 then w144 else default) else (if code == 145 then w145 else default)))) else (if code < 149 then (if code < 147 then (if code == 146 then w146 else default) else (if code < 148 then (if code == 147 then w147 else default) else (if code == 148 then w148 else default))) else (if code < 150 then (if code == 149 then w149 else default) else (if code < 152 then (if code == 150 then w150 else default) else (if code == 152 then w152 else default))))) else (if code < 198 then (if code < 195 then (if code < 190 then (if code == 189 then w189 else default) else (if code < 191 then (if code == 190 then w190 else default) else (if code == 191 then w191 else default))) else (if code < 196 then (if code == 195 then w195 else default) else (if code < 197 then (if code == 196 then w196 else default) else (if code == 197 then w197 else default)))) else (if code < 204 then (if code < 199 then (if code == 198 then w198 else default) else (if code < 200 then (if code == 199 then w199 else default) else (if code == 200 then w200 else default))) else (if code < 206 then (if code == 204 then w204 else default) else (if code < 207 then (if code == 206 then w206 else default) else (if code == 207 then w207 else default)))))

private def part208 (code : Nat) : Row :=
  if code < 437 then (if code < 407 then (if code < 214 then (if code < 209 then (if code == 208 then w208 else default) else (if code < 213 then (if code == 209 then w209 else default) else (if code == 213 then w213 else default))) else (if code < 215 then (if code == 214 then w214 else default) else (if code < 405 then (if code == 215 then w215 else default) else (if code == 405 then w405 else default)))) else (if code < 416 then (if code < 413 then (if code == 407 then w407 else default) else (if code < 414 then (if code == 413 then w413 else default) else (if code == 414 then w414 else default))) else (if code < 420 then (if code == 416 then w416 else default) else (if code < 422 then (if code == 420 then w420 else default) else (if code == 422 then w422 else default))))) else (if code < 461 then (if code < 447 then (if code < 440 then (if code == 437 then w437 else default) else (if code < 443 then (if code == 440 then w440 else default) else (if code == 443 then w443 else default))) else (if code < 449 then (if code == 447 then w447 else default) else (if code < 459 then (if code == 449 then w449 else default) else (if code == 459 then w459 else default)))) else (if code < 466 then (if code < 462 then (if code == 461 then w461 else default) else (if code < 464 then (if code == 462 then w462 else default) else (if code == 464 then w464 else default))) else (if code < 467 then (if code == 466 then w466 else default) else (if code < 468 then (if code == 467 then w467 else default) else (if code == 468 then w468 else default)))))

private def part469 (code : Nat) : Row :=
  if code < 521 then (if code < 485 then (if code < 474 then (if code < 470 then (if code == 469 then w469 else default) else (if code < 473 then (if code == 470 then w470 else default) else (if code == 473 then w473 else default))) else (if code < 476 then (if code == 474 then w474 else default) else (if code < 479 then (if code == 476 then w476 else default) else (if code == 479 then w479 else default)))) else (if code < 518 then (if code < 513 then (if code == 485 then w485 else default) else (if code < 515 then (if code == 513 then w513 else default) else (if code == 515 then w515 else default))) else (if code < 519 then (if code == 518 then w518 else default) else (if code < 520 then (if code == 519 then w519 else default) else (if code == 520 then w520 else default))))) else (if code < 576 then (if code < 538 then (if code < 533 then (if code == 521 then w521 else default) else (if code < 534 then (if code == 533 then w533 else default) else (if code == 534 then w534 else default))) else (if code < 539 then (if code == 538 then w538 else default) else (if code < 567 then (if code == 539 then w539 else default) else (if code == 567 then w567 else default)))) else (if code < 579 then (if code < 577 then (if code == 576 then w576 else default) else (if code < 578 then (if code == 577 then w577 else default) else (if code == 578 then w578 else default))) else (if code < 580 then (if code == 579 then w579 else default) else (if code < 581 then (if code == 580 then w580 else default) else (if code == 581 then w581 else default)))))

private def part582 (code : Nat) : Row :=
  if code < 633 then (if code < 625 then (if code < 622 then (if code < 584 then (if code == 582 then w582 else default) else (if code < 621 then (if code == 584 then w584 else default) else (if code == 621 then w621 else default))) else (if code < 623 then (if code == 622 then w622 else default) else (if code < 624 then (if code == 623 then w623 else default) else (if code == 624 then w624 else default)))) else (if code < 630 then (if code < 626 then (if code == 625 then w625 else default) else (if code < 628 then (if code == 626 then w626 else default) else (if code == 628 then w628 else default))) else (if code < 631 then (if code == 630 then w630 else default) else (if code < 632 then (if code == 631 then w631 else default) else (if code == 632 then w632 else default))))) else (if code < 640 then (if code < 636 then (if code < 634 then (if code == 633 then w633 else default) else (if code < 635 then (if code == 634 then w634 else default) else (if code == 635 then w635 else default))) else (if code < 638 then (if code == 636 then w636 else default) else (if code < 639 then (if code == 638 then w638 else default) else (if code == 639 then w639 else default)))) else (if code < 645 then (if code < 642 then (if code == 640 then w640 else default) else (if code < 643 then (if code == 642 then w642 else default) else (if code == 643 then w643 else default))) else (if code < 646 then (if code == 645 then w645 else default) else (if code < 647 then (if code == 646 then w646 else default) else (if code == 647 then w647 else default)))))

private def part838 (code : Nat) : Row :=
  if code < 1296 then (if code < 848 then (if code < 842 then (if code < 839 then (if code == 838 then w838 else default) else (if code < 841 then (if code == 839 then w839 else default) else (if code == 841 then w841 else default))) else (if code < 846 then (if code == 842 then w842 else default) else (if code < 847 then (if code == 846 then w846 else default) else (if code == 847 then w847 else default)))) else (if code < 851 then (if code < 849 then (if code == 848 then w848 else default) else (if code < 850 then (if code == 849 then w849 else default) else (if code == 850 then w850 else default))) else (if code < 852 then (if code == 851 then w851 else default) else (if code < 854 then (if code == 852 then w852 else default) else (if code == 854 then w854 else default))))) else (if code < 1327 then (if code < 1306 then (if code < 1300 then (if code == 1296 then w1296 else default) else (if code < 1305 then (if code == 1300 then w1300 else default) else (if code == 1305 then w1305 else default))) else (if code < 1309 then (if code == 1306 then w1306 else default) else (if code < 1324 then (if code == 1309 then w1309 else default) else (if code == 1324 then w1324 else default)))) else (if code < 1338 then (if code < 1330 then (if code == 1327 then w1327 else default) else (if code < 1336 then (if code == 1330 then w1330 else default) else (if code == 1336 then w1336 else default))) else (if code < 1345 then (if code == 1338 then w1338 else default) else (if code < 1377 then (if code == 1345 then w1345 else default) else (if code == 1377 then w1377 else default)))))

private def part1381 (code : Nat) : Row :=
  if code < 1442 then (if code < 1401 then (if code < 1396 then (if code < 1383 then (if code == 1381 then w1381 else default) else (if code < 1384 then (if code == 1383 then w1383 else default) else (if code == 1384 then w1384 else default))) else (if code < 1398 then (if code == 1396 then w1396 else default) else (if code < 1399 then (if code == 1398 then w1398 else default) else (if code == 1399 then w1399 else default)))) else (if code < 1439 then (if code < 1402 then (if code == 1401 then w1401 else default) else (if code < 1433 then (if code == 1402 then w1402 else default) else (if code == 1433 then w1433 else default))) else (if code < 1440 then (if code == 1439 then w1439 else default) else (if code < 1441 then (if code == 1440 then w1440 else default) else (if code == 1441 then w1441 else default))))) else (if code < 1495 then (if code < 1485 then (if code < 1446 then (if code == 1442 then w1442 else default) else (if code < 1448 then (if code == 1446 then w1446 else default) else (if code == 1448 then w1448 else default))) else (if code < 1490 then (if code == 1485 then w1485 else default) else (if code < 1491 then (if code == 1490 then w1490 else default) else (if code == 1491 then w1491 else default)))) else (if code < 1499 then (if code < 1496 then (if code == 1495 then w1495 else default) else (if code < 1498 then (if code == 1496 then w1496 else default) else (if code == 1498 then w1498 else default))) else (if code < 1500 then (if code == 1499 then w1499 else default) else (if code < 1502 then (if code == 1500 then w1500 else default) else (if code == 1502 then w1502 else default)))))

private def part1511 (code : Nat) : Row :=
  if code < 1711 then (if code < 1706 then (if code < 1701 then (if code == 1511 then w1511 else default) else (if code == 1701 then w1701 else default)) else (if code < 1709 then (if code == 1706 then w1706 else default) else (if code < 1710 then (if code == 1709 then w1709 else default) else (if code == 1710 then w1710 else default)))) else (if code < 1714 then (if code < 1712 then (if code == 1711 then w1711 else default) else (if code < 1713 then (if code == 1712 then w1712 else default) else (if code == 1713 then w1713 else default))) else (if code < 1715 then (if code == 1714 then w1714 else default) else (if code < 1716 then (if code == 1715 then w1715 else default) else (if code == 1716 then w1716 else default))))

def weights (code : Nat) : Row :=
  if code < 469 then (if code < 136 then (if code < 38 then (part0 code) else (part38 code)) else (if code < 208 then (part136 code) else (part208 code))) else (if code < 838 then (if code < 582 then (part469 code) else (part582 code)) else (if code < 1381 then (part838 code) else (if code < 1511 then (part1381 code) else (part1511 code))))

end CH.CompromiseGeneric.Cases.n47_d16_h19_rpooled
