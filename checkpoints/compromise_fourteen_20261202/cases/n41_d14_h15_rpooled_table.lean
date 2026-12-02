import checkpoints.compromise_generic_20261201.cg_BudgetTable

namespace CH.CompromiseGeneric.Cases.n41_d14_h15_rpooled
open BudgetTable Four

def shape : Shape := ⟨14,15,11,11,false⟩

private def w0 : Row := ⟨226650945,0,0,-653034572,0,78516026,0⟩
private def w1 : Row := ⟨0,0,0,-1431625250,0,736894199,0⟩
private def w2 : Row := ⟨0,0,0,-2066889225,0,656751295,0⟩
private def w4 : Row := ⟨0,0,0,-1546035168,0,418581424,0⟩
private def w5 : Row := ⟨0,0,0,-3794845875,0,0,0⟩
private def w8 : Row := ⟨0,0,0,-4601751950,0,618966947,0⟩
private def w9 : Row := ⟨0,366685159,0,0,0,1206871998,0⟩
private def w10 : Row := ⟨-688596136,0,0,-2298894923,0,0,0⟩
private def w12 : Row := ⟨0,655710650,0,0,0,1692651251,0⟩
private def w13 : Row := ⟨-4076035804,0,0,-161114708,0,0,0⟩
private def w14 : Row := ⟨0,0,0,0,0,1354381953,0⟩
private def w15 : Row := ⟨0,0,0,-4076017529,0,727776507,0⟩
private def w17 : Row := ⟨0,0,0,-2236111625,0,96733886,0⟩
private def w27 : Row := ⟨690405790,804527538,0,-1672718239,0,509331709,0⟩
private def w28 : Row := ⟨0,1631757961,0,0,2210785542,276767214,0⟩
private def w29 : Row := ⟨0,0,0,-3936679277,2213349103,107191063,0⟩
private def w30 : Row := ⟨0,0,0,-1354950182,0,845685857,0⟩
private def w31 : Row := ⟨-2371764779,292624791,0,0,2898539648,0,0⟩
private def w32 : Row := ⟨0,0,0,-3970966007,0,1036958998,0⟩
private def w33 : Row := ⟨0,0,0,-2215710018,0,1400638662,0⟩
private def w34 : Row := ⟨996463860,0,0,-4203909961,4006007622,0,0⟩
private def w35 : Row := ⟨0,0,0,0,0,1215647586,0⟩
private def w36 : Row := ⟨1864355149,1836209755,0,0,0,420693727,0⟩
private def w37 : Row := ⟨-248590914,553836952,0,-2325791925,3288714216,0,0⟩
private def w38 : Row := ⟨0,0,0,-2603114338,0,0,0⟩
private def w39 : Row := ⟨0,-532884901,0,-740671159,0,525630231,0⟩
private def w40 : Row := ⟨-186993888,804764610,0,-3947234527,0,0,0⟩
private def w41 : Row := ⟨0,0,0,-1823407680,0,330463241,0⟩
private def w42 : Row := ⟨0,0,0,-5480255166,0,322137381,0⟩
private def w44 : Row := ⟨0,0,0,-8446779011,0,0,0⟩
private def w46 : Row := ⟨0,342649322,0,0,0,380850759,0⟩
private def w47 : Row := ⟨0,0,0,-2241928897,0,0,0⟩
private def w48 : Row := ⟨0,1672096512,0,0,0,849408726,0⟩
private def w49 : Row := ⟨0,2170102175,0,-933434276,0,0,0⟩
private def w51 : Row := ⟨0,0,0,0,0,187582777,0⟩
private def w81 : Row := ⟨-270813003,7541079657,0,-15403345854,0,3656443148,0⟩
private def w82 : Row := ⟨-2866091935,12610860812,0,-7751355963,0,198058792,0⟩
private def w83 : Row := ⟨0,0,0,-10167905373,0,3591621477,0⟩
private def w87 : Row := ⟨0,0,0,-12962095570,0,2566198465,0⟩
private def w88 : Row := ⟨0,0,0,-17877923596,0,0,0⟩
private def w89 : Row := ⟨0,0,0,-12971319408,0,1493519343,0⟩
private def w99 : Row := ⟨0,6169278575,0,-2794177426,0,1885069066,0⟩
private def w100 : Row := ⟨0,8495560110,0,-79698910,0,0,0⟩
private def w101 : Row := ⟨0,0,0,-630805276,0,3028470765,0⟩
private def w105 : Row := ⟨0,-282956709,0,-378637235,0,906009397,0⟩
private def w106 : Row := ⟨-1550560915,68998623,0,-1959782605,0,0,0⟩
private def w107 : Row := ⟨0,0,0,-10843830762,0,1688190951,0⟩
private def w135 : Row := ⟨0,0,0,-1390327850,1782771664,0,0⟩
private def w136 : Row := ⟨476216205,2227821161,0,214187819,2587611500,0,0⟩
private def w137 : Row := ⟨0,0,0,-4152327455,0,905139705,0⟩
private def w140 : Row := ⟨0,0,0,-5327843056,0,285207405,0⟩
private def w143 : Row := ⟨0,0,0,0,0,1258553928,0⟩
private def w144 : Row := ⟨0,-71323809,0,0,0,0,0⟩
private def w145 : Row := ⟨-197890720,0,0,-2109868349,0,0,0⟩
private def w146 : Row := ⟨0,281984344,0,0,0,231905877,0⟩
private def w147 : Row := ⟨0,0,0,-1986690092,2923467948,0,0⟩
private def w148 : Row := ⟨-1027750867,1188598559,0,-3522467242,0,1165172977,0⟩
private def w149 : Row := ⟨1692469167,1364380326,0,-2322219755,0,968841055,0⟩
private def w150 : Row := ⟨0,976828682,0,-5376012222,952730076,32925052,0⟩
private def w152 : Row := ⟨0,1231978480,0,0,0,687011559,0⟩
private def w189 : Row := ⟨0,1780786760,0,-14056554164,1103390376,125612261,0⟩
private def w190 : Row := ⟨-1988863931,18027396236,0,-19146553780,0,1727468399,0⟩
private def w191 : Row := ⟨0,0,0,-11763702643,0,1428414346,0⟩
private def w195 : Row := ⟨0,-86453740,0,-7277443074,1947488074,0,0⟩
private def w196 : Row := ⟨-1766566659,2830139797,0,-7378575119,0,1979674414,0⟩
private def w197 : Row := ⟨0,0,0,-9367493989,0,710141889,0⟩
private def w198 : Row := ⟨-6929233447,8817505989,0,-4876624377,5373142377,0,0⟩
private def w199 : Row := ⟨-6743749092,0,0,-11100717397,0,0,0⟩
private def w200 : Row := ⟨-11258235939,-4094861632,0,-8428879940,3115839414,0,0⟩
private def w204 : Row := ⟨-413105347,211577898,0,-12937473926,0,0,0⟩
private def w206 : Row := ⟨0,0,0,-14617541191,1563814582,994151389,0⟩
private def w207 : Row := ⟨-2391398161,6386229992,0,0,676257265,1163275414,0⟩
private def w208 : Row := ⟨516833340,11168285805,0,-1801738740,0,620303486,0⟩
private def w209 : Row := ⟨0,4984385935,0,-3914571585,6695178272,513544,0⟩
private def w214 : Row := ⟨2282336603,6803197991,0,-2788436241,0,0,0⟩
private def w215 : Row := ⟨913128491,0,0,-11146702697,0,0,0⟩
private def w405 : Row := ⟨0,0,0,-5777080056,0,927728935,0⟩
private def w407 : Row := ⟨-983833761,2854231060,0,-7740526936,0,139688963,0⟩
private def w413 : Row := ⟨0,0,0,-12945728856,0,0,0⟩
private def w414 : Row := ⟨-4009947785,1590768572,0,-887307704,0,577691453,0⟩
private def w416 : Row := ⟨0,1691617799,0,-6169158512,0,0,0⟩
private def w420 : Row := ⟨-1455868597,148881115,0,-3902497174,0,0,0⟩
private def w422 : Row := ⟨384736877,0,0,-8170388579,0,0,0⟩
private def w434 : Row := ⟨0,0,0,-136142034,0,0,0⟩
private def w437 : Row := ⟨0,0,0,-846237817,0,0,0⟩
private def w440 : Row := ⟨0,0,0,-1692475634,0,0,0⟩
private def w441 : Row := ⟨0,0,0,3122590388,266058997,0,0⟩
private def w443 : Row := ⟨0,0,0,-3704418131,0,0,0⟩
private def w446 : Row := ⟨0,0,0,-465898592,0,0,0⟩
private def w447 : Row := ⟨0,0,0,0,869652080,0,0⟩
private def w449 : Row := ⟨0,0,0,-3995873275,0,0,0⟩
private def w459 : Row := ⟨538754639,754520781,0,-3874369039,3060768010,0,0⟩
private def w461 : Row := ⟨0,0,0,-2885747584,2010585715,0,0⟩
private def w462 : Row := ⟨0,0,0,0,1755689879,0,0⟩
private def w464 : Row := ⟨0,0,0,-5749336674,0,0,0⟩
private def w465 : Row := ⟨0,0,0,-1706574662,2669159362,0,0⟩
private def w466 : Row := ⟨0,0,0,-3922426590,0,0,0⟩
private def w467 : Row := ⟨0,0,0,-5571027811,1413115651,0,0⟩
private def w468 : Row := ⟨0,0,0,-1472141441,444055607,0,0⟩
private def w469 : Row := ⟨0,0,0,-4777100431,310830748,0,0⟩
private def w470 : Row := ⟨64771510,2470258629,0,-4195554201,0,0,0⟩
private def w472 : Row := ⟨0,0,0,-3270632733,508135882,0,0⟩
private def w473 : Row := ⟨0,0,0,-44180587,2847392960,0,0⟩
private def w474 : Row := ⟨0,0,0,-1893262195,0,0,0⟩
private def w476 : Row := ⟨0,0,0,-4248610868,365398891,0,0⟩
private def w478 : Row := ⟨42868087,0,0,0,0,0,0⟩
private def w479 : Row := ⟨0,0,0,-2421317165,552466249,0,0⟩
private def w480 : Row := ⟨0,0,0,2074744666,0,0,0⟩
private def w485 : Row := ⟨0,0,0,-3241401465,0,0,0⟩
private def w513 : Row := ⟨0,0,0,186284224,9361101108,0,0⟩
private def w514 : Row := ⟨0,0,0,0,854741814,0,0⟩
private def w515 : Row := ⟨0,0,0,-5734878088,9728323566,0,0⟩
private def w516 : Row := ⟨0,0,0,0,960659466,0,0⟩
private def w518 : Row := ⟨0,0,0,-15245100341,0,0,0⟩
private def w519 : Row := ⟨0,0,0,0,9216630378,0,0⟩
private def w520 : Row := ⟨0,0,0,-13217215883,0,0,0⟩
private def w521 : Row := ⟨0,0,0,-15854245638,7204141078,0,0⟩
private def w531 : Row := ⟨0,0,0,287172996,1670755248,0,0⟩
private def w533 : Row := ⟨0,0,0,-5378783274,0,0,0⟩
private def w534 : Row := ⟨0,0,0,-1102681694,0,0,0⟩
private def w538 : Row := ⟨0,0,0,-3858778249,0,0,0⟩
private def w539 : Row := ⟨0,0,0,-14207862893,0,0,0⟩
private def w567 : Row := ⟨0,0,0,-59523810,0,0,0⟩
private def w571 : Row := ⟨0,0,0,401242038,0,0,0⟩
private def w572 : Row := ⟨0,0,0,-3186281398,0,0,0⟩
private def w575 : Row := ⟨0,0,0,-4833766320,417604967,0,0⟩
private def w576 : Row := ⟨0,582319576,0,-553510733,0,0,0⟩
private def w577 : Row := ⟨-1118636956,-158075178,0,-1678432808,0,0,0⟩
private def w578 : Row := ⟨-2960064357,0,0,-3552415112,0,0,0⟩
private def w579 : Row := ⟨1553791665,1877728963,0,-1527595300,0,0,0⟩
private def w580 : Row := ⟨0,0,0,0,5000113970,0,0⟩
private def w581 : Row := ⟨0,0,0,0,2257726501,0,0⟩
private def w582 : Row := ⟨0,0,0,-3122522691,0,0,0⟩
private def w584 : Row := ⟨0,0,0,-3370049442,344620422,0,0⟩
private def w621 : Row := ⟨-2722187608,995420989,0,-2879895852,2542460190,0,0⟩
private def w622 : Row := ⟨-6230796985,0,0,0,3795839773,0,0⟩
private def w623 : Row := ⟨0,0,0,3076581121,7437531839,0,0⟩
private def w624 : Row := ⟨0,0,0,-1020389330,0,0,0⟩
private def w625 : Row := ⟨-2484982579,0,0,3078480232,0,0,0⟩
private def w626 : Row := ⟨0,0,0,-4383984515,0,0,0⟩
private def w627 : Row := ⟨0,0,0,-815483254,636911826,0,0⟩
private def w628 : Row := ⟨0,0,0,-1718035079,3291945737,0,0⟩
private def w630 : Row := ⟨0,6885772172,0,-3614153294,0,0,0⟩
private def w631 : Row := ⟨-1237308829,1742415061,0,-4424808366,6756931260,0,0⟩
private def w632 : Row := ⟨0,0,0,-11209505884,0,0,0⟩
private def w633 : Row := ⟨-3078075836,6612205864,0,-5012450025,0,0,0⟩
private def w634 : Row := ⟨-5258258370,-4454091626,0,-298862015,8774053768,0,0⟩
private def w635 : Row := ⟨0,0,0,-1625614209,11037935999,0,0⟩
private def w636 : Row := ⟨0,0,0,-6342836345,0,0,0⟩
private def w638 : Row := ⟨0,0,0,-14168398245,0,0,0⟩
private def w640 : Row := ⟨0,4956436026,0,0,0,0,0⟩
private def w641 : Row := ⟨0,0,0,-5168274410,0,0,0⟩
private def w642 : Row := ⟨-4310135307,622379998,0,3060722581,0,0,0⟩
private def w643 : Row := ⟨-3424760935,0,0,0,0,0,0⟩
private def w645 : Row := ⟨0,44642857,0,0,0,0,0⟩
private def w647 : Row := ⟨0,0,0,-608324943,0,0,0⟩
private def w837 : Row := ⟨0,0,0,-4251615637,7433752862,0,0⟩
private def w838 : Row := ⟨-10357665927,4285714249,0,109516680,0,0,0⟩
private def w839 : Row := ⟨-354596524,0,0,0,0,0,0⟩
private def w841 : Row := ⟨0,0,0,12893932382,0,0,0⟩
private def w842 : Row := ⟨0,4319143309,0,-2786469661,0,0,0⟩
private def w845 : Row := ⟨0,0,0,-2222548000,0,0,0⟩
private def w846 : Row := ⟨-2489878104,0,0,3924512480,2995688359,0,0⟩
private def w847 : Row := ⟨-5303982209,-341406885,0,2749696561,0,0,0⟩
private def w848 : Row := ⟨0,496571168,0,0,0,0,0⟩
private def w849 : Row := ⟨-5199826410,4903613492,0,0,1146925434,0,0⟩
private def w850 : Row := ⟨0,935687546,0,-4407153538,0,0,0⟩
private def w851 : Row := ⟨-787267642,11062950948,0,-1900385705,546312475,0,0⟩
private def w852 : Row := ⟨0,6935873532,0,-6567670452,0,0,0⟩
private def w854 : Row := ⟨-601700201,0,0,-2201952064,0,0,0⟩
private def w1296 : Row := ⟨0,0,0,3139584945,0,0,0⟩
private def w1300 : Row := ⟨0,0,0,1333947282,0,0,0⟩
private def w1306 : Row := ⟨0,0,0,-3042265917,0,0,0⟩
private def w1308 : Row := ⟨0,0,0,-4872659304,0,0,0⟩
private def w1309 : Row := ⟨0,0,0,-3441392995,0,0,0⟩
private def w1323 : Row := ⟨0,0,0,-1213448887,900927674,0,0⟩
private def w1326 : Row := ⟨0,0,0,3172923132,156918712,0,0⟩
private def w1327 : Row := ⟨0,0,0,910446926,0,0,0⟩
private def w1330 : Row := ⟨0,0,0,-5403181796,0,0,0⟩
private def w1336 : Row := ⟨0,0,0,-650803045,0,0,0⟩
private def w1338 : Row := ⟨0,0,0,-9654369305,0,0,0⟩
private def w1344 : Row := ⟨0,0,0,7894090124,0,0,0⟩
private def w1348 : Row := ⟨0,0,0,-2087150999,0,0,0⟩
private def w1377 : Row := ⟨-1522342626,2404812711,0,-2230854129,0,0,0⟩
private def w1378 : Row := ⟨0,0,0,-1798765405,0,0,0⟩
private def w1381 : Row := ⟨0,0,0,-1173631834,0,0,0⟩
private def w1383 : Row := ⟨0,0,0,-3537268252,0,0,0⟩
private def w1384 : Row := ⟨0,0,0,-2474133973,0,0,0⟩
private def w1395 : Row := ⟨0,0,0,-1258327617,0,0,0⟩
private def w1396 : Row := ⟨140092708,1961444309,0,-1509200807,465258794,0,0⟩
private def w1398 : Row := ⟨0,0,0,-534297929,0,0,0⟩
private def w1399 : Row := ⟨0,0,0,-1707929763,0,0,0⟩
private def w1401 : Row := ⟨0,0,0,-3002970324,0,0,0⟩
private def w1402 : Row := ⟨0,0,0,-1939836044,0,0,0⟩
private def w1431 : Row := ⟨0,0,0,372274185,0,0,0⟩
private def w1439 : Row := ⟨0,0,0,-6887880694,0,0,0⟩
private def w1440 : Row := ⟨0,0,0,9744502937,0,0,0⟩
private def w1442 : Row := ⟨0,0,0,-7108969124,0,0,0⟩
private def w1445 : Row := ⟨0,0,0,14562931,0,0,0⟩
private def w1446 : Row := ⟨0,0,0,-3212347129,0,0,0⟩
private def w1448 : Row := ⟨0,0,0,-1973895759,0,0,0⟩
private def w1485 : Row := ⟨-4585160752,2098373940,0,0,0,0,0⟩
private def w1486 : Row := ⟨0,0,0,0,130794530,0,0⟩
private def w1487 : Row := ⟨0,0,0,-717875045,0,0,0⟩
private def w1490 : Row := ⟨0,0,0,-7271687614,0,0,0⟩
private def w1491 : Row := ⟨0,0,0,-408134248,0,0,0⟩
private def w1492 : Row := ⟨0,0,0,-1722141717,0,0,0⟩
private def w1493 : Row := ⟨0,0,0,-7617241833,0,0,0⟩
private def w1495 : Row := ⟨0,0,0,-2329344660,0,0,0⟩
private def w1496 : Row := ⟨-3039865471,0,0,-9942295760,0,0,0⟩
private def w1498 : Row := ⟨0,0,0,-1571753690,0,0,0⟩
private def w1499 : Row := ⟨0,0,0,3205378441,0,0,0⟩
private def w1502 : Row := ⟨0,0,0,-21279204791,0,0,0⟩
private def w1504 : Row := ⟨-1535937723,1628438631,0,1633813027,0,0,0⟩
private def w1505 : Row := ⟨0,0,0,-1869123153,0,0,0⟩
private def w1510 : Row := ⟨0,0,0,547264852,0,0,0⟩
private def w1511 : Row := ⟨0,0,0,-6246130548,0,0,0⟩
private def w1701 : Row := ⟨-439834717,0,0,0,344399711,0,0⟩
private def w1705 : Row := ⟨0,0,0,0,2934125376,0,0⟩
private def w1706 : Row := ⟨0,0,0,-3094607542,0,0,0⟩
private def w1709 : Row := ⟨0,0,0,-1715682858,0,0,0⟩
private def w1710 : Row := ⟨-1611503717,0,0,0,1447552474,0,0⟩
private def w1711 : Row := ⟨-3325011994,2755123960,0,-2815719044,0,0,0⟩
private def w1712 : Row := ⟨-2545082768,4249348507,0,-2147464766,0,0,0⟩
private def w1713 : Row := ⟨-4661691060,-2349072054,0,-2679837273,0,0,0⟩
private def w1714 : Row := ⟨-4421492171,3476325553,0,-534297929,0,0,0⟩
private def w1715 : Row := ⟨0,0,0,-2560309614,0,0,0⟩
private def w1716 : Row := ⟨0,0,0,-2506068498,1751577103,0,0⟩
private def w1718 : Row := ⟨0,0,0,-1181384929,0,0,0⟩

private def part0 (code : Nat) : Row :=
  if code < 17 then (if code < 9 then (if code < 4 then (if code < 1 then (if code == 0 then w0 else default) else (if code < 2 then (if code == 1 then w1 else default) else (if code == 2 then w2 else default))) else (if code < 5 then (if code == 4 then w4 else default) else (if code < 8 then (if code == 5 then w5 else default) else (if code == 8 then w8 else default)))) else (if code < 13 then (if code < 10 then (if code == 9 then w9 else default) else (if code < 12 then (if code == 10 then w10 else default) else (if code == 12 then w12 else default))) else (if code < 14 then (if code == 13 then w13 else default) else (if code < 15 then (if code == 14 then w14 else default) else (if code == 15 then w15 else default))))) else (if code < 32 then (if code < 29 then (if code < 27 then (if code == 17 then w17 else default) else (if code < 28 then (if code == 27 then w27 else default) else (if code == 28 then w28 else default))) else (if code < 30 then (if code == 29 then w29 else default) else (if code < 31 then (if code == 30 then w30 else default) else (if code == 31 then w31 else default)))) else (if code < 35 then (if code < 33 then (if code == 32 then w32 else default) else (if code < 34 then (if code == 33 then w33 else default) else (if code == 34 then w34 else default))) else (if code < 36 then (if code == 35 then w35 else default) else (if code < 37 then (if code == 36 then w36 else default) else (if code == 37 then w37 else default)))))

private def part38 (code : Nat) : Row :=
  if code < 82 then (if code < 46 then (if code < 41 then (if code < 39 then (if code == 38 then w38 else default) else (if code < 40 then (if code == 39 then w39 else default) else (if code == 40 then w40 else default))) else (if code < 42 then (if code == 41 then w41 else default) else (if code < 44 then (if code == 42 then w42 else default) else (if code == 44 then w44 else default)))) else (if code < 49 then (if code < 47 then (if code == 46 then w46 else default) else (if code < 48 then (if code == 47 then w47 else default) else (if code == 48 then w48 else default))) else (if code < 51 then (if code == 49 then w49 else default) else (if code < 81 then (if code == 51 then w51 else default) else (if code == 81 then w81 else default))))) else (if code < 100 then (if code < 88 then (if code < 83 then (if code == 82 then w82 else default) else (if code < 87 then (if code == 83 then w83 else default) else (if code == 87 then w87 else default))) else (if code < 89 then (if code == 88 then w88 else default) else (if code < 99 then (if code == 89 then w89 else default) else (if code == 99 then w99 else default)))) else (if code < 106 then (if code < 101 then (if code == 100 then w100 else default) else (if code < 105 then (if code == 101 then w101 else default) else (if code == 105 then w105 else default))) else (if code < 107 then (if code == 106 then w106 else default) else (if code < 135 then (if code == 107 then w107 else default) else (if code == 135 then w135 else default)))))

private def part136 (code : Nat) : Row :=
  if code < 189 then (if code < 146 then (if code < 143 then (if code < 137 then (if code == 136 then w136 else default) else (if code < 140 then (if code == 137 then w137 else default) else (if code == 140 then w140 else default))) else (if code < 144 then (if code == 143 then w143 else default) else (if code < 145 then (if code == 144 then w144 else default) else (if code == 145 then w145 else default)))) else (if code < 149 then (if code < 147 then (if code == 146 then w146 else default) else (if code < 148 then (if code == 147 then w147 else default) else (if code == 148 then w148 else default))) else (if code < 150 then (if code == 149 then w149 else default) else (if code < 152 then (if code == 150 then w150 else default) else (if code == 152 then w152 else default))))) else (if code < 198 then (if code < 195 then (if code < 190 then (if code == 189 then w189 else default) else (if code < 191 then (if code == 190 then w190 else default) else (if code == 191 then w191 else default))) else (if code < 196 then (if code == 195 then w195 else default) else (if code < 197 then (if code == 196 then w196 else default) else (if code == 197 then w197 else default)))) else (if code < 204 then (if code < 199 then (if code == 198 then w198 else default) else (if code < 200 then (if code == 199 then w199 else default) else (if code == 200 then w200 else default))) else (if code < 206 then (if code == 204 then w204 else default) else (if code < 207 then (if code == 206 then w206 else default) else (if code == 207 then w207 else default)))))

private def part208 (code : Nat) : Row :=
  if code < 437 then (if code < 413 then (if code < 215 then (if code < 209 then (if code == 208 then w208 else default) else (if code < 214 then (if code == 209 then w209 else default) else (if code == 214 then w214 else default))) else (if code < 405 then (if code == 215 then w215 else default) else (if code < 407 then (if code == 405 then w405 else default) else (if code == 407 then w407 else default)))) else (if code < 420 then (if code < 414 then (if code == 413 then w413 else default) else (if code < 416 then (if code == 414 then w414 else default) else (if code == 416 then w416 else default))) else (if code < 422 then (if code == 420 then w420 else default) else (if code < 434 then (if code == 422 then w422 else default) else (if code == 434 then w434 else default))))) else (if code < 449 then (if code < 443 then (if code < 440 then (if code == 437 then w437 else default) else (if code < 441 then (if code == 440 then w440 else default) else (if code == 441 then w441 else default))) else (if code < 446 then (if code == 443 then w443 else default) else (if code < 447 then (if code == 446 then w446 else default) else (if code == 447 then w447 else default)))) else (if code < 462 then (if code < 459 then (if code == 449 then w449 else default) else (if code < 461 then (if code == 459 then w459 else default) else (if code == 461 then w461 else default))) else (if code < 464 then (if code == 462 then w462 else default) else (if code < 465 then (if code == 464 then w464 else default) else (if code == 465 then w465 else default)))))

private def part466 (code : Nat) : Row :=
  if code < 485 then (if code < 473 then (if code < 469 then (if code < 467 then (if code == 466 then w466 else default) else (if code < 468 then (if code == 467 then w467 else default) else (if code == 468 then w468 else default))) else (if code < 470 then (if code == 469 then w469 else default) else (if code < 472 then (if code == 470 then w470 else default) else (if code == 472 then w472 else default)))) else (if code < 478 then (if code < 474 then (if code == 473 then w473 else default) else (if code < 476 then (if code == 474 then w474 else default) else (if code == 476 then w476 else default))) else (if code < 479 then (if code == 478 then w478 else default) else (if code < 480 then (if code == 479 then w479 else default) else (if code == 480 then w480 else default))))) else (if code < 519 then (if code < 515 then (if code < 513 then (if code == 485 then w485 else default) else (if code < 514 then (if code == 513 then w513 else default) else (if code == 514 then w514 else default))) else (if code < 516 then (if code == 515 then w515 else default) else (if code < 518 then (if code == 516 then w516 else default) else (if code == 518 then w518 else default)))) else (if code < 531 then (if code < 520 then (if code == 519 then w519 else default) else (if code < 521 then (if code == 520 then w520 else default) else (if code == 521 then w521 else default))) else (if code < 533 then (if code == 531 then w531 else default) else (if code < 534 then (if code == 533 then w533 else default) else (if code == 534 then w534 else default)))))

private def part538 (code : Nat) : Row :=
  if code < 582 then (if code < 576 then (if code < 571 then (if code < 539 then (if code == 538 then w538 else default) else (if code < 567 then (if code == 539 then w539 else default) else (if code == 567 then w567 else default))) else (if code < 572 then (if code == 571 then w571 else default) else (if code < 575 then (if code == 572 then w572 else default) else (if code == 575 then w575 else default)))) else (if code < 579 then (if code < 577 then (if code == 576 then w576 else default) else (if code < 578 then (if code == 577 then w577 else default) else (if code == 578 then w578 else default))) else (if code < 580 then (if code == 579 then w579 else default) else (if code < 581 then (if code == 580 then w580 else default) else (if code == 581 then w581 else default))))) else (if code < 625 then (if code < 622 then (if code < 584 then (if code == 582 then w582 else default) else (if code < 621 then (if code == 584 then w584 else default) else (if code == 621 then w621 else default))) else (if code < 623 then (if code == 622 then w622 else default) else (if code < 624 then (if code == 623 then w623 else default) else (if code == 624 then w624 else default)))) else (if code < 628 then (if code < 626 then (if code == 625 then w625 else default) else (if code < 627 then (if code == 626 then w626 else default) else (if code == 627 then w627 else default))) else (if code < 630 then (if code == 628 then w628 else default) else (if code < 631 then (if code == 630 then w630 else default) else (if code == 631 then w631 else default)))))

private def part632 (code : Nat) : Row :=
  if code < 837 then (if code < 640 then (if code < 635 then (if code < 633 then (if code == 632 then w632 else default) else (if code < 634 then (if code == 633 then w633 else default) else (if code == 634 then w634 else default))) else (if code < 636 then (if code == 635 then w635 else default) else (if code < 638 then (if code == 636 then w636 else default) else (if code == 638 then w638 else default)))) else (if code < 643 then (if code < 641 then (if code == 640 then w640 else default) else (if code < 642 then (if code == 641 then w641 else default) else (if code == 642 then w642 else default))) else (if code < 645 then (if code == 643 then w643 else default) else (if code < 647 then (if code == 645 then w645 else default) else (if code == 647 then w647 else default))))) else (if code < 846 then (if code < 841 then (if code < 838 then (if code == 837 then w837 else default) else (if code < 839 then (if code == 838 then w838 else default) else (if code == 839 then w839 else default))) else (if code < 842 then (if code == 841 then w841 else default) else (if code < 845 then (if code == 842 then w842 else default) else (if code == 845 then w845 else default)))) else (if code < 849 then (if code < 847 then (if code == 846 then w846 else default) else (if code < 848 then (if code == 847 then w847 else default) else (if code == 848 then w848 else default))) else (if code < 850 then (if code == 849 then w849 else default) else (if code < 851 then (if code == 850 then w850 else default) else (if code == 851 then w851 else default)))))

private def part852 (code : Nat) : Row :=
  if code < 1338 then (if code < 1309 then (if code < 1300 then (if code < 854 then (if code == 852 then w852 else default) else (if code < 1296 then (if code == 854 then w854 else default) else (if code == 1296 then w1296 else default))) else (if code < 1306 then (if code == 1300 then w1300 else default) else (if code < 1308 then (if code == 1306 then w1306 else default) else (if code == 1308 then w1308 else default)))) else (if code < 1327 then (if code < 1323 then (if code == 1309 then w1309 else default) else (if code < 1326 then (if code == 1323 then w1323 else default) else (if code == 1326 then w1326 else default))) else (if code < 1330 then (if code == 1327 then w1327 else default) else (if code < 1336 then (if code == 1330 then w1330 else default) else (if code == 1336 then w1336 else default))))) else (if code < 1383 then (if code < 1377 then (if code < 1344 then (if code == 1338 then w1338 else default) else (if code < 1348 then (if code == 1344 then w1344 else default) else (if code == 1348 then w1348 else default))) else (if code < 1378 then (if code == 1377 then w1377 else default) else (if code < 1381 then (if code == 1378 then w1378 else default) else (if code == 1381 then w1381 else default)))) else (if code < 1396 then (if code < 1384 then (if code == 1383 then w1383 else default) else (if code < 1395 then (if code == 1384 then w1384 else default) else (if code == 1395 then w1395 else default))) else (if code < 1398 then (if code == 1396 then w1396 else default) else (if code < 1399 then (if code == 1398 then w1398 else default) else (if code == 1399 then w1399 else default)))))

private def part1401 (code : Nat) : Row :=
  if code < 1490 then (if code < 1445 then (if code < 1439 then (if code < 1402 then (if code == 1401 then w1401 else default) else (if code < 1431 then (if code == 1402 then w1402 else default) else (if code == 1431 then w1431 else default))) else (if code < 1440 then (if code == 1439 then w1439 else default) else (if code < 1442 then (if code == 1440 then w1440 else default) else (if code == 1442 then w1442 else default)))) else (if code < 1485 then (if code < 1446 then (if code == 1445 then w1445 else default) else (if code < 1448 then (if code == 1446 then w1446 else default) else (if code == 1448 then w1448 else default))) else (if code < 1486 then (if code == 1485 then w1485 else default) else (if code < 1487 then (if code == 1486 then w1486 else default) else (if code == 1487 then w1487 else default))))) else (if code < 1498 then (if code < 1493 then (if code < 1491 then (if code == 1490 then w1490 else default) else (if code < 1492 then (if code == 1491 then w1491 else default) else (if code == 1492 then w1492 else default))) else (if code < 1495 then (if code == 1493 then w1493 else default) else (if code < 1496 then (if code == 1495 then w1495 else default) else (if code == 1496 then w1496 else default)))) else (if code < 1504 then (if code < 1499 then (if code == 1498 then w1498 else default) else (if code < 1502 then (if code == 1499 then w1499 else default) else (if code == 1502 then w1502 else default))) else (if code < 1505 then (if code == 1504 then w1504 else default) else (if code < 1510 then (if code == 1505 then w1505 else default) else (if code == 1510 then w1510 else default)))))

private def part1511 (code : Nat) : Row :=
  if code < 1711 then (if code < 1706 then (if code < 1701 then (if code == 1511 then w1511 else default) else (if code < 1705 then (if code == 1701 then w1701 else default) else (if code == 1705 then w1705 else default))) else (if code < 1709 then (if code == 1706 then w1706 else default) else (if code < 1710 then (if code == 1709 then w1709 else default) else (if code == 1710 then w1710 else default)))) else (if code < 1714 then (if code < 1712 then (if code == 1711 then w1711 else default) else (if code < 1713 then (if code == 1712 then w1712 else default) else (if code == 1713 then w1713 else default))) else (if code < 1716 then (if code < 1715 then (if code == 1714 then w1714 else default) else (if code == 1715 then w1715 else default)) else (if code < 1718 then (if code == 1716 then w1716 else default) else (if code == 1718 then w1718 else default))))

def weights (code : Nat) : Row :=
  if code < 538 then (if code < 136 then (if code < 38 then (part0 code) else (part38 code)) else (if code < 208 then (part136 code) else (if code < 466 then (part208 code) else (part466 code)))) else (if code < 852 then (if code < 632 then (part538 code) else (part632 code)) else (if code < 1401 then (part852 code) else (if code < 1511 then (part1401 code) else (part1511 code))))

end CH.CompromiseGeneric.Cases.n41_d14_h15_rpooled
