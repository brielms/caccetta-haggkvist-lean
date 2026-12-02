import checkpoints.compromise_generic_20261201.cg_BudgetTable

namespace CH.CompromiseGeneric.Cases.n36_d12_h14_rpooled
open BudgetTable Four

def shape : Shape := ⟨12,14,9,9,false⟩

private def w0 : Row := ⟨56401,199795,0,-178741,0,0,0⟩
private def w1 : Row := ⟨0,0,0,-4375,0,9967,0⟩
private def w2 : Row := ⟨0,0,0,-68625,0,104793,0⟩
private def w4 : Row := ⟨0,0,0,0,0,865,0⟩
private def w5 : Row := ⟨0,0,0,-79046,0,0,0⟩
private def w8 : Row := ⟨0,0,0,0,0,214814,0⟩
private def w9 : Row := ⟨0,0,0,0,0,25588,0⟩
private def w10 : Row := ⟨48704,87546,0,-102801,0,0,0⟩
private def w11 : Row := ⟨-8663,0,0,13400,0,23236,0⟩
private def w12 : Row := ⟨0,51834,0,-2655,0,22685,0⟩
private def w13 : Row := ⟨-343246,0,0,0,0,0,0⟩
private def w14 : Row := ⟨0,0,0,-39565,0,131725,0⟩
private def w15 : Row := ⟨0,0,0,-131777,0,7453,0⟩
private def w17 : Row := ⟨0,0,0,12372,0,0,0⟩
private def w27 : Row := ⟨34350,64532,0,-34442,0,10478,0⟩
private def w28 : Row := ⟨0,0,0,0,38193,0,0⟩
private def w29 : Row := ⟨0,0,0,-135511,0,13021,0⟩
private def w30 : Row := ⟨0,0,0,-184155,0,0,0⟩
private def w31 : Row := ⟨0,12460,0,-78640,18518,0,0⟩
private def w32 : Row := ⟨0,0,0,-136489,0,27294,0⟩
private def w33 : Row := ⟨0,0,0,0,0,42720,0⟩
private def w34 : Row := ⟨105963,0,0,-171369,95289,0,0⟩
private def w35 : Row := ⟨0,0,0,0,0,37083,0⟩
private def w36 : Row := ⟨93407,220006,0,-34442,0,1366,0⟩
private def w37 : Row := ⟨-96076,-51826,0,0,0,0,0⟩
private def w38 : Row := ⟨0,0,0,-63424,0,0,0⟩
private def w39 : Row := ⟨-48526,4303,0,22670,0,19648,0⟩
private def w40 : Row := ⟨0,0,0,-94296,0,0,0⟩
private def w41 : Row := ⟨0,0,0,-70687,0,14134,0⟩
private def w42 : Row := ⟨0,0,0,-149725,0,33608,0⟩
private def w44 : Row := ⟨0,0,0,-63068,141,45883,0⟩
private def w45 : Row := ⟨0,0,0,0,0,30325,0⟩
private def w46 : Row := ⟨0,0,0,0,0,15635,0⟩
private def w47 : Row := ⟨0,0,0,-129804,0,0,0⟩
private def w48 : Row := ⟨0,217200,0,-37706,0,1838,0⟩
private def w49 : Row := ⟨0,330454,0,0,0,0,0⟩
private def w51 : Row := ⟨0,0,0,0,0,13730,0⟩
private def w81 : Row := ⟨9684,90314,0,-123735,0,34258,0⟩
private def w82 : Row := ⟨-44504,188404,0,-90466,0,0,0⟩
private def w83 : Row := ⟨0,0,0,-221181,0,44247,0⟩
private def w87 : Row := ⟨0,0,0,-235116,0,36133,0⟩
private def w88 : Row := ⟨0,193138,0,-201481,0,386,0⟩
private def w89 : Row := ⟨0,0,0,-327781,0,46767,0⟩
private def w99 : Row := ⟨0,247713,0,-113468,0,34680,0⟩
private def w100 : Row := ⟨-66562,269060,0,-82387,0,0,0⟩
private def w101 : Row := ⟨0,0,0,-212004,0,45847,0⟩
private def w105 : Row := ⟨0,19289,0,-69471,0,36617,0⟩
private def w106 : Row := ⟨0,0,0,-36706,0,0,0⟩
private def w107 : Row := ⟨0,0,0,-166970,0,47981,0⟩
private def w135 : Row := ⟨0,0,0,-19831,46896,30268,0⟩
private def w136 : Row := ⟨0,376818,0,-66571,264697,0,0⟩
private def w137 : Row := ⟨0,0,0,-191673,0,24591,0⟩
private def w139 : Row := ⟨0,0,0,-257639,0,152576,0⟩
private def w140 : Row := ⟨0,0,0,-144231,0,0,0⟩
private def w143 : Row := ⟨0,0,0,-13251,0,1635,0⟩
private def w144 : Row := ⟨0,80269,0,61214,0,0,0⟩
private def w145 : Row := ⟨-58054,123219,0,-53278,0,0,0⟩
private def w146 : Row := ⟨0,0,0,-88185,0,0,0⟩
private def w147 : Row := ⟨0,0,0,0,64283,5233,0⟩
private def w148 : Row := ⟨0,-46898,0,0,0,50768,0⟩
private def w149 : Row := ⟨0,0,0,0,0,15309,0⟩
private def w150 : Row := ⟨0,75037,0,-133914,24606,19302,0⟩
private def w152 : Row := ⟨0,116751,0,0,0,24353,0⟩
private def w189 : Row := ⟨0,101104,0,-112062,0,0,0⟩
private def w190 : Row := ⟨-741,291270,0,-241281,0,53390,0⟩
private def w191 : Row := ⟨0,8403,0,-198429,0,12208,0⟩
private def w195 : Row := ⟨0,0,0,-159373,0,0,0⟩
private def w196 : Row := ⟨-4899,129711,0,-212865,0,49261,0⟩
private def w197 : Row := ⟨0,0,0,-225513,0,0,0⟩
private def w198 : Row := ⟨-77170,253488,0,-258658,65889,0,0⟩
private def w199 : Row := ⟨-168107,60055,0,-265799,0,8012,0⟩
private def w200 : Row := ⟨0,0,0,-372851,126343,0,0⟩
private def w204 : Row := ⟨-78620,-167940,0,-355533,0,26357,0⟩
private def w206 : Row := ⟨0,-47469,0,-530652,29530,29043,0⟩
private def w207 : Row := ⟨-26393,235037,0,0,0,0,0⟩
private def w208 : Row := ⟨56876,158589,0,0,0,0,0⟩
private def w209 : Row := ⟨0,285718,0,-134577,67981,4690,0⟩
private def w213 : Row := ⟨0,0,0,0,0,6243,0⟩
private def w214 : Row := ⟨0,101130,0,0,0,36822,0⟩
private def w215 : Row := ⟨0,103283,0,-266014,0,23525,0⟩
private def w405 : Row := ⟨0,0,0,-172713,0,8773,0⟩
private def w407 : Row := ⟨-1797,225054,0,-217620,0,9927,0⟩
private def w413 : Row := ⟨0,0,0,-263582,0,11292,0⟩
private def w414 : Row := ⟨-16737,119142,0,-117735,0,0,0⟩
private def w416 : Row := ⟨0,8459,0,-9877,0,0,0⟩
private def w420 : Row := ⟨-12352,143434,0,-163169,0,1259,0⟩
private def w422 : Row := ⟨0,32426,0,-53850,0,2721,0⟩
private def w434 : Row := ⟨0,0,0,-224424,0,0,0⟩
private def w437 : Row := ⟨0,0,0,-97320,0,0,0⟩
private def w440 : Row := ⟨0,0,0,-260584,0,0,0⟩
private def w441 : Row := ⟨0,0,0,80707,0,0,0⟩
private def w443 : Row := ⟨0,0,0,-125090,0,0,0⟩
private def w447 : Row := ⟨0,0,0,60493,0,0,0⟩
private def w449 : Row := ⟨0,0,0,-9180,0,0,0⟩
private def w459 : Row := ⟨-73574,-38826,0,-37883,0,0,0⟩
private def w461 : Row := ⟨0,0,0,-266160,25073,0,0⟩
private def w462 : Row := ⟨0,0,0,24857,75890,0,0⟩
private def w464 : Row := ⟨0,0,0,-362613,0,0,0⟩
private def w465 : Row := ⟨0,0,0,-42574,0,0,0⟩
private def w466 : Row := ⟨0,0,0,-117109,0,0,0⟩
private def w467 : Row := ⟨0,0,0,-189322,30518,0,0⟩
private def w469 : Row := ⟨0,0,0,-20647,0,0,0⟩
private def w470 : Row := ⟨-111841,315760,0,-239517,0,0,0⟩
private def w471 : Row := ⟨0,0,0,53651,0,0,0⟩
private def w473 : Row := ⟨0,0,0,59220,0,0,0⟩
private def w476 : Row := ⟨0,0,0,-113143,0,0,0⟩
private def w479 : Row := ⟨0,0,0,-246462,0,0,0⟩
private def w483 : Row := ⟨0,0,0,-68935,0,0,0⟩
private def w485 : Row := ⟨0,0,0,-108097,0,0,0⟩
private def w513 : Row := ⟨0,0,0,189073,0,0,0⟩
private def w514 : Row := ⟨0,0,0,24587,0,0,0⟩
private def w515 : Row := ⟨0,0,0,-78233,0,0,0⟩
private def w516 : Row := ⟨0,0,0,0,38477,0,0⟩
private def w518 : Row := ⟨0,0,0,-295192,0,0,0⟩
private def w519 : Row := ⟨0,0,0,-71733,0,0,0⟩
private def w520 : Row := ⟨0,0,0,-150962,0,0,0⟩
private def w521 : Row := ⟨0,0,0,-233457,38576,0,0⟩
private def w531 : Row := ⟨0,0,0,227832,0,0,0⟩
private def w532 : Row := ⟨0,0,0,0,63960,0,0⟩
private def w533 : Row := ⟨0,0,0,-38058,0,0,0⟩
private def w537 : Row := ⟨0,0,0,0,1029,0,0⟩
private def w538 : Row := ⟨0,0,0,-40391,0,0,0⟩
private def w539 : Row := ⟨0,0,0,-212775,0,0,0⟩
private def w567 : Row := ⟨15041,0,0,-17819,0,0,0⟩
private def w569 : Row := ⟨0,0,0,-239260,65561,0,0⟩
private def w572 : Row := ⟨0,0,0,-146054,0,0,0⟩
private def w575 : Row := ⟨0,0,0,-296888,67166,0,0⟩
private def w576 : Row := ⟨0,0,0,15925,0,0,0⟩
private def w577 : Row := ⟨-187265,-33896,0,0,0,0,0⟩
private def w578 : Row := ⟨31461,5323,0,-276701,0,0,0⟩
private def w579 : Row := ⟨0,53761,0,0,0,0,0⟩
private def w580 : Row := ⟨51214,0,0,29632,67779,0,0⟩
private def w581 : Row := ⟨0,0,0,-94739,0,0,0⟩
private def w582 : Row := ⟨0,0,0,-147374,0,0,0⟩
private def w584 : Row := ⟨0,0,0,0,92091,0,0⟩
private def w621 : Row := ⟨-26924,50105,0,30130,0,0,0⟩
private def w622 : Row := ⟨-89291,0,0,15124,0,0,0⟩
private def w623 : Row := ⟨0,0,0,0,183477,0,0⟩
private def w625 : Row := ⟨-3026,-55252,0,39409,0,0,0⟩
private def w626 : Row := ⟨0,0,0,-116353,0,0,0⟩
private def w628 : Row := ⟨0,103898,0,-235977,22167,0,0⟩
private def w629 : Row := ⟨0,0,0,0,23693,0,0⟩
private def w630 : Row := ⟨-46547,96114,0,-116767,0,0,0⟩
private def w631 : Row := ⟨2117,55252,0,-27874,27129,0,0⟩
private def w632 : Row := ⟨0,0,0,-353908,0,0,0⟩
private def w633 : Row := ⟨-36534,-4654,0,-187964,0,0,0⟩
private def w634 : Row := ⟨0,0,0,-63846,0,0,0⟩
private def w635 : Row := ⟨0,0,0,-199820,53835,0,0⟩
private def w636 : Row := ⟨0,0,0,-314949,0,0,0⟩
private def w638 : Row := ⟨0,0,0,-388446,0,0,0⟩
private def w640 : Row := ⟨0,136942,0,0,0,0,0⟩
private def w641 : Row := ⟨0,0,0,-90813,65550,0,0⟩
private def w642 : Row := ⟨-62659,-45196,0,0,0,0,0⟩
private def w643 : Row := ⟨0,23506,0,0,0,0,0⟩
private def w837 : Row := ⟨0,0,0,0,49447,0,0⟩
private def w838 : Row := ⟨-319561,0,0,8617,0,0,0⟩
private def w839 : Row := ⟨0,59821,0,0,0,0,0⟩
private def w841 : Row := ⟨0,0,0,563003,0,0,0⟩
private def w842 : Row := ⟨-118305,293151,0,-54607,0,0,0⟩
private def w845 : Row := ⟨0,0,0,-81813,0,0,0⟩
private def w846 : Row := ⟨-21583,7422,0,41311,0,0,0⟩
private def w847 : Row := ⟨-274639,-173062,0,25176,0,0,0⟩
private def w848 : Row := ⟨-11528,100598,0,-32085,0,0,0⟩
private def w849 : Row := ⟨-222643,128815,0,0,139062,0,0⟩
private def w850 : Row := ⟨-64771,45325,0,-105776,0,0,0⟩
private def w851 : Row := ⟨-90895,395635,0,-14687,0,0,0⟩
private def w852 : Row := ⟨0,282325,0,-163833,0,0,0⟩
private def w854 : Row := ⟨-12164,82111,0,-18193,0,0,0⟩
private def w1297 : Row := ⟨0,0,0,11719,0,0,0⟩
private def w1300 : Row := ⟨0,0,0,24281,0,0,0⟩
private def w1305 : Row := ⟨0,0,0,-11111,0,0,0⟩
private def w1306 : Row := ⟨0,0,0,-154551,0,0,0⟩
private def w1309 : Row := ⟨0,0,0,-142596,0,0,0⟩
private def w1323 : Row := ⟨0,0,0,-45387,50437,0,0⟩
private def w1324 : Row := ⟨0,0,0,99917,38075,0,0⟩
private def w1326 : Row := ⟨0,0,0,0,26148,0,0⟩
private def w1327 : Row := ⟨0,0,0,58895,0,0,0⟩
private def w1330 : Row := ⟨0,0,0,-133686,0,0,0⟩
private def w1333 : Row := ⟨0,0,0,4979,0,0,0⟩
private def w1336 : Row := ⟨0,0,0,-17058,0,0,0⟩
private def w1338 : Row := ⟨0,0,0,-201147,0,0,0⟩
private def w1344 : Row := ⟨0,0,0,28758,0,0,0⟩
private def w1345 : Row := ⟨0,0,0,22317,0,0,0⟩
private def w1348 : Row := ⟨0,0,0,-26440,0,0,0⟩
private def w1377 : Row := ⟨-2113,99771,0,-22246,0,0,0⟩
private def w1378 : Row := ⟨0,0,0,-316,0,0,0⟩
private def w1380 : Row := ⟨0,0,0,-21824,0,0,0⟩
private def w1383 : Row := ⟨0,0,0,-24386,0,0,0⟩
private def w1384 : Row := ⟨0,0,0,-2140,0,0,0⟩
private def w1395 : Row := ⟨0,0,0,-21930,0,0,0⟩
private def w1396 : Row := ⟨0,126138,0,0,0,0,0⟩
private def w1398 : Row := ⟨0,0,0,-22246,0,0,0⟩
private def w1399 : Row := ⟨0,0,0,-422,0,0,0⟩
private def w1401 : Row := ⟨0,0,0,-23964,0,0,0⟩
private def w1402 : Row := ⟨0,0,0,-1718,0,0,0⟩
private def w1431 : Row := ⟨0,0,0,181180,0,0,0⟩
private def w1433 : Row := ⟨0,0,0,-44086,0,0,0⟩
private def w1439 : Row := ⟨0,0,0,-351488,0,0,0⟩
private def w1440 : Row := ⟨0,0,0,189317,0,0,0⟩
private def w1442 : Row := ⟨0,0,0,-164238,0,0,0⟩
private def w1445 : Row := ⟨0,0,0,1362,0,0,0⟩
private def w1448 : Row := ⟨0,0,0,-143372,0,0,0⟩
private def w1485 : Row := ⟨-36032,55185,0,0,0,0,0⟩
private def w1488 : Row := ⟨0,0,0,350,0,0,0⟩
private def w1490 : Row := ⟨0,0,0,-234428,0,0,0⟩
private def w1491 : Row := ⟨0,0,0,1398,0,0,0⟩
private def w1495 : Row := ⟨0,0,0,-12910,0,0,0⟩
private def w1496 : Row := ⟨-89711,-15506,0,-334428,0,0,0⟩
private def w1498 : Row := ⟨0,0,0,-32166,0,0,0⟩
private def w1499 : Row := ⟨0,0,0,124001,0,0,0⟩
private def w1500 : Row := ⟨0,0,0,-37641,0,0,0⟩
private def w1502 : Row := ⟨0,0,0,-643378,0,0,0⟩
private def w1504 : Row := ⟨-39993,146784,0,15768,0,0,0⟩
private def w1505 : Row := ⟨0,0,0,-71135,0,0,0⟩
private def w1511 : Row := ⟨0,0,0,-194221,0,0,0⟩
private def w1701 : Row := ⟨-18411,23248,0,0,0,0,0⟩
private def w1705 : Row := ⟨0,0,0,422,633,0,0⟩
private def w1706 : Row := ⟨0,0,0,-422,0,0,0⟩
private def w1709 : Row := ⟨0,0,0,-422,0,0,0⟩
private def w1710 : Row := ⟨-45185,56247,0,0,0,0,0⟩
private def w1711 : Row := ⟨-34178,41963,0,-660,0,0,0⟩
private def w1712 : Row := ⟨-17881,22850,0,-133,0,0,0⟩
private def w1713 : Row := ⟨-18542,21298,0,-555,0,0,0⟩
private def w1714 : Row := ⟨-24415,29776,0,0,0,0,0⟩
private def w1716 : Row := ⟨0,0,0,-871,0,0,0⟩

private def part0 (code : Nat) : Row :=
  if code < 15 then (if code < 9 then (if code < 4 then (if code < 1 then (if code == 0 then w0 else default) else (if code < 2 then (if code == 1 then w1 else default) else (if code == 2 then w2 else default))) else (if code < 5 then (if code == 4 then w4 else default) else (if code < 8 then (if code == 5 then w5 else default) else (if code == 8 then w8 else default)))) else (if code < 12 then (if code < 10 then (if code == 9 then w9 else default) else (if code < 11 then (if code == 10 then w10 else default) else (if code == 11 then w11 else default))) else (if code < 13 then (if code == 12 then w12 else default) else (if code < 14 then (if code == 13 then w13 else default) else (if code == 14 then w14 else default))))) else (if code < 31 then (if code < 28 then (if code < 17 then (if code == 15 then w15 else default) else (if code < 27 then (if code == 17 then w17 else default) else (if code == 27 then w27 else default))) else (if code < 29 then (if code == 28 then w28 else default) else (if code < 30 then (if code == 29 then w29 else default) else (if code == 30 then w30 else default)))) else (if code < 34 then (if code < 32 then (if code == 31 then w31 else default) else (if code < 33 then (if code == 32 then w32 else default) else (if code == 33 then w33 else default))) else (if code < 35 then (if code == 34 then w34 else default) else (if code < 36 then (if code == 35 then w35 else default) else (if code == 36 then w36 else default)))))

private def part37 (code : Nat) : Row :=
  if code < 51 then (if code < 44 then (if code < 40 then (if code < 38 then (if code == 37 then w37 else default) else (if code < 39 then (if code == 38 then w38 else default) else (if code == 39 then w39 else default))) else (if code < 41 then (if code == 40 then w40 else default) else (if code < 42 then (if code == 41 then w41 else default) else (if code == 42 then w42 else default)))) else (if code < 47 then (if code < 45 then (if code == 44 then w44 else default) else (if code < 46 then (if code == 45 then w45 else default) else (if code == 46 then w46 else default))) else (if code < 48 then (if code == 47 then w47 else default) else (if code < 49 then (if code == 48 then w48 else default) else (if code == 49 then w49 else default))))) else (if code < 89 then (if code < 83 then (if code < 81 then (if code == 51 then w51 else default) else (if code < 82 then (if code == 81 then w81 else default) else (if code == 82 then w82 else default))) else (if code < 87 then (if code == 83 then w83 else default) else (if code < 88 then (if code == 87 then w87 else default) else (if code == 88 then w88 else default)))) else (if code < 101 then (if code < 99 then (if code == 89 then w89 else default) else (if code < 100 then (if code == 99 then w99 else default) else (if code == 100 then w100 else default))) else (if code < 105 then (if code == 101 then w101 else default) else (if code < 106 then (if code == 105 then w105 else default) else (if code == 106 then w106 else default)))))

private def part107 (code : Nat) : Row :=
  if code < 149 then (if code < 143 then (if code < 137 then (if code < 135 then (if code == 107 then w107 else default) else (if code < 136 then (if code == 135 then w135 else default) else (if code == 136 then w136 else default))) else (if code < 139 then (if code == 137 then w137 else default) else (if code < 140 then (if code == 139 then w139 else default) else (if code == 140 then w140 else default)))) else (if code < 146 then (if code < 144 then (if code == 143 then w143 else default) else (if code < 145 then (if code == 144 then w144 else default) else (if code == 145 then w145 else default))) else (if code < 147 then (if code == 146 then w146 else default) else (if code < 148 then (if code == 147 then w147 else default) else (if code == 148 then w148 else default))))) else (if code < 195 then (if code < 189 then (if code < 150 then (if code == 149 then w149 else default) else (if code < 152 then (if code == 150 then w150 else default) else (if code == 152 then w152 else default))) else (if code < 190 then (if code == 189 then w189 else default) else (if code < 191 then (if code == 190 then w190 else default) else (if code == 191 then w191 else default)))) else (if code < 198 then (if code < 196 then (if code == 195 then w195 else default) else (if code < 197 then (if code == 196 then w196 else default) else (if code == 197 then w197 else default))) else (if code < 199 then (if code == 198 then w198 else default) else (if code < 200 then (if code == 199 then w199 else default) else (if code == 200 then w200 else default)))))

private def part204 (code : Nat) : Row :=
  if code < 416 then (if code < 214 then (if code < 208 then (if code < 206 then (if code == 204 then w204 else default) else (if code < 207 then (if code == 206 then w206 else default) else (if code == 207 then w207 else default))) else (if code < 209 then (if code == 208 then w208 else default) else (if code < 213 then (if code == 209 then w209 else default) else (if code == 213 then w213 else default)))) else (if code < 407 then (if code < 215 then (if code == 214 then w214 else default) else (if code < 405 then (if code == 215 then w215 else default) else (if code == 405 then w405 else default))) else (if code < 413 then (if code == 407 then w407 else default) else (if code < 414 then (if code == 413 then w413 else default) else (if code == 414 then w414 else default))))) else (if code < 441 then (if code < 434 then (if code < 420 then (if code == 416 then w416 else default) else (if code < 422 then (if code == 420 then w420 else default) else (if code == 422 then w422 else default))) else (if code < 437 then (if code == 434 then w434 else default) else (if code < 440 then (if code == 437 then w437 else default) else (if code == 440 then w440 else default)))) else (if code < 449 then (if code < 443 then (if code == 441 then w441 else default) else (if code < 447 then (if code == 443 then w443 else default) else (if code == 447 then w447 else default))) else (if code < 459 then (if code == 449 then w449 else default) else (if code < 461 then (if code == 459 then w459 else default) else (if code == 461 then w461 else default)))))

private def part462 (code : Nat) : Row :=
  if code < 485 then (if code < 470 then (if code < 466 then (if code < 464 then (if code == 462 then w462 else default) else (if code < 465 then (if code == 464 then w464 else default) else (if code == 465 then w465 else default))) else (if code < 467 then (if code == 466 then w466 else default) else (if code < 469 then (if code == 467 then w467 else default) else (if code == 469 then w469 else default)))) else (if code < 476 then (if code < 471 then (if code == 470 then w470 else default) else (if code < 473 then (if code == 471 then w471 else default) else (if code == 473 then w473 else default))) else (if code < 479 then (if code == 476 then w476 else default) else (if code < 483 then (if code == 479 then w479 else default) else (if code == 483 then w483 else default))))) else (if code < 519 then (if code < 515 then (if code < 513 then (if code == 485 then w485 else default) else (if code < 514 then (if code == 513 then w513 else default) else (if code == 514 then w514 else default))) else (if code < 516 then (if code == 515 then w515 else default) else (if code < 518 then (if code == 516 then w516 else default) else (if code == 518 then w518 else default)))) else (if code < 531 then (if code < 520 then (if code == 519 then w519 else default) else (if code < 521 then (if code == 520 then w520 else default) else (if code == 521 then w521 else default))) else (if code < 532 then (if code == 531 then w531 else default) else (if code < 533 then (if code == 532 then w532 else default) else (if code == 533 then w533 else default)))))

private def part537 (code : Nat) : Row :=
  if code < 581 then (if code < 575 then (if code < 567 then (if code < 538 then (if code == 537 then w537 else default) else (if code < 539 then (if code == 538 then w538 else default) else (if code == 539 then w539 else default))) else (if code < 569 then (if code == 567 then w567 else default) else (if code < 572 then (if code == 569 then w569 else default) else (if code == 572 then w572 else default)))) else (if code < 578 then (if code < 576 then (if code == 575 then w575 else default) else (if code < 577 then (if code == 576 then w576 else default) else (if code == 577 then w577 else default))) else (if code < 579 then (if code == 578 then w578 else default) else (if code < 580 then (if code == 579 then w579 else default) else (if code == 580 then w580 else default))))) else (if code < 625 then (if code < 621 then (if code < 582 then (if code == 581 then w581 else default) else (if code < 584 then (if code == 582 then w582 else default) else (if code == 584 then w584 else default))) else (if code < 622 then (if code == 621 then w621 else default) else (if code < 623 then (if code == 622 then w622 else default) else (if code == 623 then w623 else default)))) else (if code < 629 then (if code < 626 then (if code == 625 then w625 else default) else (if code < 628 then (if code == 626 then w626 else default) else (if code == 628 then w628 else default))) else (if code < 630 then (if code == 629 then w629 else default) else (if code < 631 then (if code == 630 then w630 else default) else (if code == 631 then w631 else default)))))

private def part632 (code : Nat) : Row :=
  if code < 839 then (if code < 640 then (if code < 635 then (if code < 633 then (if code == 632 then w632 else default) else (if code < 634 then (if code == 633 then w633 else default) else (if code == 634 then w634 else default))) else (if code < 636 then (if code == 635 then w635 else default) else (if code < 638 then (if code == 636 then w636 else default) else (if code == 638 then w638 else default)))) else (if code < 643 then (if code < 641 then (if code == 640 then w640 else default) else (if code < 642 then (if code == 641 then w641 else default) else (if code == 642 then w642 else default))) else (if code < 837 then (if code == 643 then w643 else default) else (if code < 838 then (if code == 837 then w837 else default) else (if code == 838 then w838 else default))))) else (if code < 848 then (if code < 845 then (if code < 841 then (if code == 839 then w839 else default) else (if code < 842 then (if code == 841 then w841 else default) else (if code == 842 then w842 else default))) else (if code < 846 then (if code == 845 then w845 else default) else (if code < 847 then (if code == 846 then w846 else default) else (if code == 847 then w847 else default)))) else (if code < 851 then (if code < 849 then (if code == 848 then w848 else default) else (if code < 850 then (if code == 849 then w849 else default) else (if code == 850 then w850 else default))) else (if code < 852 then (if code == 851 then w851 else default) else (if code < 854 then (if code == 852 then w852 else default) else (if code == 854 then w854 else default)))))

private def part1297 (code : Nat) : Row :=
  if code < 1338 then (if code < 1324 then (if code < 1306 then (if code < 1300 then (if code == 1297 then w1297 else default) else (if code < 1305 then (if code == 1300 then w1300 else default) else (if code == 1305 then w1305 else default))) else (if code < 1309 then (if code == 1306 then w1306 else default) else (if code < 1323 then (if code == 1309 then w1309 else default) else (if code == 1323 then w1323 else default)))) else (if code < 1330 then (if code < 1326 then (if code == 1324 then w1324 else default) else (if code < 1327 then (if code == 1326 then w1326 else default) else (if code == 1327 then w1327 else default))) else (if code < 1333 then (if code == 1330 then w1330 else default) else (if code < 1336 then (if code == 1333 then w1333 else default) else (if code == 1336 then w1336 else default))))) else (if code < 1380 then (if code < 1348 then (if code < 1344 then (if code == 1338 then w1338 else default) else (if code < 1345 then (if code == 1344 then w1344 else default) else (if code == 1345 then w1345 else default))) else (if code < 1377 then (if code == 1348 then w1348 else default) else (if code < 1378 then (if code == 1377 then w1377 else default) else (if code == 1378 then w1378 else default)))) else (if code < 1395 then (if code < 1383 then (if code == 1380 then w1380 else default) else (if code < 1384 then (if code == 1383 then w1383 else default) else (if code == 1384 then w1384 else default))) else (if code < 1396 then (if code == 1395 then w1395 else default) else (if code < 1398 then (if code == 1396 then w1396 else default) else (if code == 1398 then w1398 else default)))))

private def part1399 (code : Nat) : Row :=
  if code < 1490 then (if code < 1440 then (if code < 1431 then (if code < 1401 then (if code == 1399 then w1399 else default) else (if code < 1402 then (if code == 1401 then w1401 else default) else (if code == 1402 then w1402 else default))) else (if code < 1433 then (if code == 1431 then w1431 else default) else (if code < 1439 then (if code == 1433 then w1433 else default) else (if code == 1439 then w1439 else default)))) else (if code < 1448 then (if code < 1442 then (if code == 1440 then w1440 else default) else (if code < 1445 then (if code == 1442 then w1442 else default) else (if code == 1445 then w1445 else default))) else (if code < 1485 then (if code == 1448 then w1448 else default) else (if code < 1488 then (if code == 1485 then w1485 else default) else (if code == 1488 then w1488 else default))))) else (if code < 1500 then (if code < 1496 then (if code < 1491 then (if code == 1490 then w1490 else default) else (if code < 1495 then (if code == 1491 then w1491 else default) else (if code == 1495 then w1495 else default))) else (if code < 1498 then (if code == 1496 then w1496 else default) else (if code < 1499 then (if code == 1498 then w1498 else default) else (if code == 1499 then w1499 else default)))) else (if code < 1505 then (if code < 1502 then (if code == 1500 then w1500 else default) else (if code < 1504 then (if code == 1502 then w1502 else default) else (if code == 1504 then w1504 else default))) else (if code < 1511 then (if code == 1505 then w1505 else default) else (if code < 1701 then (if code == 1511 then w1511 else default) else (if code == 1701 then w1701 else default)))))

private def part1705 (code : Nat) : Row :=
  if code < 1711 then (if code < 1709 then (if code < 1706 then (if code == 1705 then w1705 else default) else (if code == 1706 then w1706 else default)) else (if code < 1710 then (if code == 1709 then w1709 else default) else (if code == 1710 then w1710 else default))) else (if code < 1713 then (if code < 1712 then (if code == 1711 then w1711 else default) else (if code == 1712 then w1712 else default)) else (if code < 1714 then (if code == 1713 then w1713 else default) else (if code < 1716 then (if code == 1714 then w1714 else default) else (if code == 1716 then w1716 else default))))

def weights (code : Nat) : Row :=
  if code < 537 then (if code < 107 then (if code < 37 then (part0 code) else (part37 code)) else (if code < 204 then (part107 code) else (if code < 462 then (part204 code) else (part462 code)))) else (if code < 1297 then (if code < 632 then (part537 code) else (part632 code)) else (if code < 1399 then (part1297 code) else (if code < 1705 then (part1399 code) else (part1705 code))))

end CH.CompromiseGeneric.Cases.n36_d12_h14_rpooled
