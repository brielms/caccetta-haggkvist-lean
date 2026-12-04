import checkpoints.compromise_generic_20261201.cg_MomentScore

namespace CH.CompromiseGeneric.Cases.n39_d13_h14_rpooled
open BudgetTable Four

def shape : Shape := ⟨13,14,11,11,false⟩

private def w0 : Row := ⟨0,806225135264,0,-1500749674143,0,287858572773,0⟩
private def w1 : Row := ⟨0,0,0,-1308370320820,0,187290425599,0⟩
private def w2 : Row := ⟨0,0,0,-1044528990546,0,408017156336,0⟩
private def w4 : Row := ⟨0,0,0,-1661487578545,89565891253,0,0⟩
private def w5 : Row := ⟨0,0,0,-1523422900643,0,0,0⟩
private def w8 : Row := ⟨0,0,0,-818388546204,46540102709,356955960147,0⟩
private def w9 : Row := ⟨-390741967793,439041822154,0,337183674879,0,0,0⟩
private def w10 : Row := ⟨224036071098,0,0,514998890866,0,0,0⟩
private def w11 : Row := ⟨350939398508,-75667131585,0,404466098831,0,0,0⟩
private def w12 : Row := ⟨-301891591165,0,0,-173064480026,0,0,0⟩
private def w13 : Row := ⟨-278262348420,0,0,150997899454,0,0,0⟩
private def w15 : Row := ⟨0,0,0,-622111164249,0,0,0⟩
private def w17 : Row := ⟨0,0,0,-809669844405,0,24430222888,0⟩
private def w27 : Row := ⟨0,295041418680,0,-58245883077,150483506681,46983596989,0⟩
private def w28 : Row := ⟨87029328943,183963120430,0,32233875391,0,0,0⟩
private def w29 : Row := ⟨0,0,0,-385345270798,0,0,0⟩
private def w30 : Row := ⟨0,0,0,-834537154971,0,420958636740,0⟩
private def w31 : Row := ⟨277026941956,609286033623,0,-208113908235,0,0,0⟩
private def w32 : Row := ⟨0,0,0,0,0,287907552551,0⟩
private def w33 : Row := ⟨0,0,0,-1465783423144,0,508552461628,0⟩
private def w34 : Row := ⟨150824520159,-112453448506,0,-658152965367,0,0,0⟩
private def w35 : Row := ⟨0,0,0,-177542661928,12354783150,145269059398,0⟩
private def w36 : Row := ⟨-18708439338,873595209926,0,-142254006860,0,0,0⟩
private def w37 : Row := ⟨-452202287838,-117117128013,0,-141427652934,0,0,0⟩
private def w38 : Row := ⟨0,0,0,-849609414560,0,0,0⟩
private def w39 : Row := ⟨403210020664,18999018518,0,166288270465,0,0,0⟩
private def w40 : Row := ⟨-94482051328,0,0,0,0,0,0⟩
private def w41 : Row := ⟨0,0,0,-169272418808,0,0,0⟩
private def w42 : Row := ⟨0,0,0,-980399697257,30646084913,0,0⟩
private def w44 : Row := ⟨0,0,0,-600485208156,0,0,0⟩
private def w45 : Row := ⟨0,2254425164639,0,-684084132211,0,303172299860,0⟩
private def w46 : Row := ⟨0,0,0,0,240377062207,0,0⟩
private def w47 : Row := ⟨0,0,0,-57639439778,0,0,0⟩
private def w48 : Row := ⟨-111428180773,962005671503,0,-178805249809,0,533748773753,0⟩
private def w49 : Row := ⟨-175344301113,0,0,20892663070,0,0,0⟩
private def w51 : Row := ⟨-556629010222,737541375447,0,-440247912960,0,558338915577,0⟩
private def w52 : Row := ⟨-447763707770,-107724077139,0,584168312855,0,0,0⟩
private def w53 : Row := ⟨0,0,0,-588911620438,0,0,0⟩
private def w81 : Row := ⟨-30967852387,203560830614,0,-182978566079,0,0,0⟩
private def w82 : Row := ⟨0,360277862544,0,0,0,0,0⟩
private def w83 : Row := ⟨0,0,0,-355138410560,0,0,0⟩
private def w87 : Row := ⟨0,0,0,-450942676370,0,0,0⟩
private def w88 : Row := ⟨63437797664,68965940681,0,-337280930395,0,0,0⟩
private def w89 : Row := ⟨0,0,0,-423081590324,0,0,0⟩
private def w99 : Row := ⟨-20887636463,631823796529,0,-49317000777,0,0,0⟩
private def w100 : Row := ⟨0,407098015838,0,69866122688,0,0,0⟩
private def w101 : Row := ⟨0,0,0,-150118225478,0,0,0⟩
private def w105 : Row := ⟨-60111351069,251647429948,0,-167239503193,0,0,0⟩
private def w106 : Row := ⟨-75640491135,4061101947,0,-8054943540,0,0,0⟩
private def w107 : Row := ⟨0,0,0,-262870420084,0,0,0⟩
private def w135 : Row := ⟨0,0,0,-911034978817,512487752986,0,0⟩
private def w136 : Row := ⟨-43555074223,103193921482,0,-477043795460,291586796168,62887995626,0⟩
private def w137 : Row := ⟨293337858091,75907091274,0,-1183835219944,611343280182,213068901988,0⟩
private def w140 : Row := ⟨-23768022094,167041392161,0,-726427144770,0,0,0⟩
private def w143 : Row := ⟨0,0,0,0,646393822384,0,0⟩
private def w144 : Row := ⟨0,-9371900212,0,0,0,0,0⟩
private def w145 : Row := ⟨-88405287085,254317455071,0,9941534822,0,0,0⟩
private def w146 : Row := ⟨0,0,0,-1242858133963,92486756149,0,0⟩
private def w147 : Row := ⟨543674710171,862535483868,0,-447606001115,0,46531102521,0⟩
private def w148 : Row := ⟨297026256089,161192971729,0,-127110291431,0,0,0⟩
private def w149 : Row := ⟨-88948264500,941831488456,0,-622013645805,0,38469502351,0⟩
private def w150 : Row := ⟨713351836358,205742700731,0,-814457841411,458744910008,0,0⟩
private def w152 : Row := ⟨-1190841523294,-630843654252,0,0,266841603286,520374596116,0⟩
private def w189 : Row := ⟨-88230916241,143119672369,0,-307557312490,0,0,0⟩
private def w190 : Row := ⟨0,735101927973,0,-635880626497,0,34931002440,0⟩
private def w191 : Row := ⟨78010656132,725356142451,0,-677348773049,0,0,0⟩
private def w195 : Row := ⟨-89683022216,0,0,0,127759529234,0,0⟩
private def w196 : Row := ⟨0,-13923509111,0,-312386186065,0,0,0⟩
private def w197 : Row := ⟨0,359765133041,0,-390417827125,147714688150,0,0⟩
private def w198 : Row := ⟨-187841520303,1710770235,0,0,0,0,0⟩
private def w199 : Row := ⟨-151005808121,0,0,-259765236835,0,0,0⟩
private def w200 : Row := ⟨0,257905606097,0,-961701730408,26474010617,0,0⟩
private def w204 : Row := ⟨143511247688,-122794611934,0,-343394415585,0,0,0⟩
private def w206 : Row := ⟨4404135579,0,0,-477760012750,0,0,0⟩
private def w207 : Row := ⟨-146116776823,328560256338,0,-412725334127,123891920678,0,0⟩
private def w208 : Row := ⟨0,640312926001,0,-1079853985795,0,61992067180,0⟩
private def w209 : Row := ⟨-70692547470,321876134987,0,-850865448630,0,64932215077,0⟩
private def w213 : Row := ⟨130679470144,187121581394,0,-588559546482,42110508765,0,0⟩
private def w214 : Row := ⟨2878646258,74906879740,0,-685811913995,27842342126,0,0⟩
private def w215 : Row := ⟨0,0,0,-549058611770,71697557954,12517288436,0⟩
private def w405 : Row := ⟨0,0,0,-187614928259,0,36762506231,0⟩
private def w407 : Row := ⟨-26050782855,161341410658,0,-384746144652,0,19044314229,0⟩
private def w413 : Row := ⟨0,0,0,-570044708760,8950756112,0,0⟩
private def w414 : Row := ⟨-19093435853,0,0,0,0,0,0⟩
private def w416 : Row := ⟨12510401498,0,0,-167390554233,0,0,0⟩
private def w420 : Row := ⟨-4846193944,90719257250,0,-199850112980,0,0,0⟩
private def w422 : Row := ⟨59333614361,0,0,-242037555766,0,0,0⟩
private def w432 : Row := ⟨0,0,0,24891420910,368631075909,0,0⟩
private def w433 : Row := ⟨0,0,0,-3610327579,58559431978,0,0⟩
private def w434 : Row := ⟨0,0,0,-316645658534,423017692285,0,0⟩
private def w437 : Row := ⟨0,0,0,-323886539134,0,0,0⟩
private def w440 : Row := ⟨0,0,0,-433963836808,0,0,0⟩
private def w441 : Row := ⟨0,0,0,70911768917,167224338,0,0⟩
private def w443 : Row := ⟨0,0,0,-785591260327,0,0,0⟩
private def w445 : Row := ⟨0,0,0,-53015740859,0,0,0⟩
private def w446 : Row := ⟨0,0,0,0,121138908079,0,0⟩
private def w447 : Row := ⟨0,0,0,-119620654438,0,0,0⟩
private def w449 : Row := ⟨0,0,0,-509138169383,0,0,0⟩
private def w459 : Row := ⟨353415664064,163701823396,0,-138503421766,0,0,0⟩
private def w460 : Row := ⟨0,0,0,-288521567506,260983851370,0,0⟩
private def w461 : Row := ⟨0,0,0,-323170672062,134907763569,0,0⟩
private def w464 : Row := ⟨0,0,0,-780158382301,0,0,0⟩
private def w465 : Row := ⟨0,0,0,-387950011754,81444656808,0,0⟩
private def w466 : Row := ⟨0,0,0,-774551349366,0,0,0⟩
private def w467 : Row := ⟨0,0,0,-481419107562,0,0,0⟩
private def w468 : Row := ⟨0,0,0,-77915887379,53134191056,0,0⟩
private def w470 : Row := ⟨-124455182759,-202115238315,0,-279958021229,0,0,0⟩
private def w471 : Row := ⟨0,0,0,-60686835733,0,0,0⟩
private def w472 : Row := ⟨0,0,0,-76343329060,0,0,0⟩
private def w473 : Row := ⟨0,0,0,121325552349,0,0,0⟩
private def w476 : Row := ⟨0,0,0,-265664599733,33437926688,0,0⟩
private def w477 : Row := ⟨0,0,0,178068423455,390887305825,0,0⟩
private def w478 : Row := ⟨-116345293164,0,0,0,0,0,0⟩
private def w479 : Row := ⟨0,0,0,-345600282222,5316824081,0,0⟩
private def w481 : Row := ⟨0,0,0,108676572746,71412414556,0,0⟩
private def w483 : Row := ⟨0,0,0,-985282259699,0,0,0⟩
private def w484 : Row := ⟨0,0,0,-765771287402,0,0,0⟩
private def w485 : Row := ⟨0,0,0,-737326697490,0,0,0⟩
private def w513 : Row := ⟨0,0,0,-57144081734,0,0,0⟩
private def w515 : Row := ⟨0,0,0,-180005956380,0,0,0⟩
private def w516 : Row := ⟨0,0,0,40704972004,24039882565,0,0⟩
private def w517 : Row := ⟨0,0,0,382386898146,34633141722,0,0⟩
private def w518 : Row := ⟨0,0,0,-333467038653,0,0,0⟩
private def w519 : Row := ⟨0,0,0,-200686717036,0,0,0⟩
private def w520 : Row := ⟨0,0,0,-183741641154,0,0,0⟩
private def w521 : Row := ⟨0,0,0,-369013785825,0,0,0⟩
private def w531 : Row := ⟨0,0,0,273973446718,90844201531,0,0⟩
private def w532 : Row := ⟨0,0,0,61724523548,0,0,0⟩
private def w533 : Row := ⟨0,0,0,-123159324066,0,0,0⟩
private def w534 : Row := ⟨0,0,0,204253795550,0,0,0⟩
private def w535 : Row := ⟨0,0,0,205766954233,0,0,0⟩
private def w537 : Row := ⟨0,0,0,-238256342827,0,0,0⟩
private def w538 : Row := ⟨0,0,0,-42276093717,0,0,0⟩
private def w539 : Row := ⟨0,0,0,-350309715241,0,0,0⟩
private def w567 : Row := ⟨288770832040,150220852299,0,-207558440756,0,0,0⟩
private def w568 : Row := ⟨0,0,0,-42814993991,403091176056,0,0⟩
private def w569 : Row := ⟨0,0,0,-512379146103,394093474087,0,0⟩
private def w571 : Row := ⟨0,0,0,-733133198725,422294899208,0,0⟩
private def w572 : Row := ⟨0,0,0,-786503328426,0,0,0⟩
private def w575 : Row := ⟨0,0,0,0,625881363948,0,0⟩
private def w576 : Row := ⟨-53870499882,221583802401,0,192031878766,0,0,0⟩
private def w577 : Row := ⟨-318857257706,-246973940145,0,-64455900955,0,0,0⟩
private def w578 : Row := ⟨-419863589502,-39546699914,0,-411849779282,0,0,0⟩
private def w579 : Row := ⟨250147735204,349894505181,0,21783184462,86882585614,0,0⟩
private def w580 : Row := ⟨18881175591,104557497729,0,0,0,0,0⟩
private def w581 : Row := ⟨0,0,0,47291756461,37034815010,0,0⟩
private def w582 : Row := ⟨0,0,0,-397550552433,0,0,0⟩
private def w584 : Row := ⟨0,0,0,-58254835112,1113319551,0,0⟩
private def w621 : Row := ⟨-398817178102,59931205410,0,139129215638,0,0,0⟩
private def w622 : Row := ⟨-470583649661,-134247056342,0,166691563675,0,0,0⟩
private def w623 : Row := ⟨0,0,0,-78685024265,481368435638,0,0⟩
private def w624 : Row := ⟨0,0,0,142720569418,0,0,0⟩
private def w625 : Row := ⟨123670037446,-164806230505,0,115053726095,0,0,0⟩
private def w626 : Row := ⟨0,0,0,-249175100318,0,0,0⟩
private def w627 : Row := ⟨0,0,0,-470671679606,0,0,0⟩
private def w628 : Row := ⟨-708749141767,169120739160,0,-872811179304,14451247400,0,0⟩
private def w629 : Row := ⟨0,0,0,-91149504384,639473443564,0,0⟩
private def w630 : Row := ⟨-109034053803,235026228670,0,60438985871,0,0,0⟩
private def w631 : Row := ⟨0,0,0,-228165507138,0,0,0⟩
private def w632 : Row := ⟨0,0,0,-588797120789,0,0,0⟩
private def w633 : Row := ⟨-73035074508,75466832930,0,0,0,0,0⟩
private def w634 : Row := ⟨0,62673299161,0,0,0,0,0⟩
private def w635 : Row := ⟨0,0,0,-263436445126,1986176221,0,0⟩
private def w636 : Row := ⟨0,0,0,-459132515206,0,0,0⟩
private def w638 : Row := ⟨0,0,0,-1128148380731,0,0,0⟩
private def w639 : Row := ⟨0,368306678762,0,-50968435124,53303881720,0,0⟩
private def w640 : Row := ⟨0,0,0,0,416656203706,0,0⟩
private def w641 : Row := ⟨0,0,0,-281742172784,1178826461307,0,0⟩
private def w642 : Row := ⟨-18813781641,0,0,-46034200696,0,0,0⟩
private def w643 : Row := ⟨-63279658388,-467079877106,0,-442034221427,0,0,0⟩
private def w645 : Row := ⟨0,333536404797,0,-398778764833,53036989433,0,0⟩
private def w646 : Row := ⟨0,999776127125,0,134977763490,583078282083,0,0⟩
private def w647 : Row := ⟨0,0,0,-38403174798,1122146949314,0,0⟩
private def w837 : Row := ⟨0,0,0,-60912502986,13296968777,0,0⟩
private def w838 : Row := ⟨-523566792636,67098689465,0,222952830308,74469108198,0,0⟩
private def w839 : Row := ⟨-315222488020,215379124156,0,-92360896374,0,0,0⟩
private def w841 : Row := ⟨0,0,0,661080047716,48581012504,0,0⟩
private def w842 : Row := ⟨-366039812956,447451869721,0,-269740887329,0,0,0⟩
private def w845 : Row := ⟨0,0,0,-160899217986,0,0,0⟩
private def w846 : Row := ⟨-91938395304,0,0,147357038789,0,0,0⟩
private def w847 : Row := ⟨-36143642961,-52610505278,0,112049703817,0,0,0⟩
private def w848 : Row := ⟨-494848354748,0,0,3340194017,0,0,0⟩
private def w849 : Row := ⟨-299644330251,478537020604,0,-68461590665,0,0,0⟩
private def w850 : Row := ⟨0,0,0,-174004054987,0,0,0⟩
private def w851 : Row := ⟨-334421109905,371201911394,0,-292297661158,0,0,0⟩
private def w852 : Row := ⟨-235327335408,140648830299,0,-52617390460,76312635883,0,0⟩
private def w854 : Row := ⟨-300839315951,153576666399,0,0,0,0,0⟩
private def w1297 : Row := ⟨0,0,0,92491613773,0,0,0⟩
private def w1300 : Row := ⟨0,0,0,141577409230,0,0,0⟩
private def w1305 : Row := ⟨0,0,0,-3802397103,0,0,0⟩
private def w1306 : Row := ⟨0,0,0,-132721593235,0,0,0⟩
private def w1308 : Row := ⟨0,0,0,-47083255597,0,0,0⟩
private def w1309 : Row := ⟨0,0,0,-89869500202,0,0,0⟩
private def w1323 : Row := ⟨0,0,0,2112721472,0,0,0⟩
private def w1324 : Row := ⟨0,0,0,134129021510,0,0,0⟩
private def w1326 : Row := ⟨0,0,0,40913021470,0,0,0⟩
private def w1327 : Row := ⟨0,0,0,122117447403,0,0,0⟩
private def w1329 : Row := ⟨0,0,0,-306582224072,0,0,0⟩
private def w1330 : Row := ⟨0,0,0,-306744885420,0,0,0⟩
private def w1332 : Row := ⟨0,0,0,-111778953081,0,0,0⟩
private def w1333 : Row := ⟨0,0,0,-99238472429,0,0,0⟩
private def w1335 : Row := ⟨0,0,0,10140049430,0,0,0⟩
private def w1338 : Row := ⟨0,0,0,-384959469500,0,0,0⟩
private def w1342 : Row := ⟨0,0,0,43145955236,0,0,0⟩
private def w1344 : Row := ⟨0,0,0,-80851452908,0,0,0⟩
private def w1345 : Row := ⟨0,0,0,44300797141,0,0,0⟩
private def w1347 : Row := ⟨0,0,0,-414223282814,0,0,0⟩
private def w1348 : Row := ⟨0,0,0,-354962514442,0,0,0⟩
private def w1377 : Row := ⟨-23222848371,46854105411,0,-88403895394,0,0,0⟩
private def w1378 : Row := ⟨0,0,0,0,18561017428,0,0⟩
private def w1380 : Row := ⟨0,0,0,10433996501,0,0,0⟩
private def w1381 : Row := ⟨0,0,0,-88818759907,0,0,0⟩
private def w1383 : Row := ⟨0,0,0,-161493995637,0,0,0⟩
private def w1384 : Row := ⟨0,0,0,-77343041732,0,0,0⟩
private def w1395 : Row := ⟨0,0,0,-29801107140,0,0,0⟩
private def w1396 : Row := ⟨101804023624,131776937476,0,-69014686788,0,0,0⟩
private def w1398 : Row := ⟨0,0,0,-37132506912,0,0,0⟩
private def w1399 : Row := ⟨0,0,0,-63085374534,0,0,0⟩
private def w1401 : Row := ⟨0,0,0,-32926084401,0,0,0⟩
private def w1402 : Row := ⟨0,0,0,-52881022223,0,0,0⟩
private def w1431 : Row := ⟨0,0,0,562592641130,0,0,0⟩
private def w1432 : Row := ⟨0,0,0,873078515324,370437860523,0,0⟩
private def w1433 : Row := ⟨0,0,0,-118760254637,0,0,0⟩
private def w1436 : Row := ⟨0,0,0,-479510680097,0,0,0⟩
private def w1439 : Row := ⟨0,0,0,-423582795381,0,0,0⟩
private def w1440 : Row := ⟨0,0,0,496706329185,0,0,0⟩
private def w1441 : Row := ⟨0,0,0,322448111990,0,0,0⟩
private def w1442 : Row := ⟨0,0,0,-375736764760,0,0,0⟩
private def w1444 : Row := ⟨0,0,0,106495546122,0,0,0⟩
private def w1445 : Row := ⟨0,0,0,-168473716100,0,0,0⟩
private def w1446 : Row := ⟨0,0,0,-189009256841,0,0,0⟩
private def w1448 : Row := ⟨0,0,0,-156283294167,0,0,0⟩
private def w1485 : Row := ⟨-58504621051,143612937384,0,0,0,0,0⟩
private def w1489 : Row := ⟨0,0,0,88120843406,0,0,0⟩
private def w1490 : Row := ⟨0,0,0,-115005889389,0,0,0⟩
private def w1492 : Row := ⟨0,0,0,-63202986621,0,0,0⟩
private def w1493 : Row := ⟨0,0,0,-175717279223,0,0,0⟩
private def w1495 : Row := ⟨0,0,0,-23523674107,0,0,0⟩
private def w1496 : Row := ⟨-201481105897,-181949471766,0,-321480478686,0,0,0⟩
private def w1497 : Row := ⟨0,0,0,-70088095359,0,0,0⟩
private def w1499 : Row := ⟨0,0,0,358465880859,0,0,0⟩
private def w1500 : Row := ⟨0,0,0,-126258813298,0,0,0⟩
private def w1502 : Row := ⟨0,0,0,-941276648837,0,0,0⟩
private def w1504 : Row := ⟨-204775129354,141150882971,0,-67318305717,0,0,0⟩
private def w1505 : Row := ⟨0,0,0,-266493519795,0,0,0⟩
private def w1506 : Row := ⟨0,0,0,-112808980519,141984874092,0,0⟩
private def w1507 : Row := ⟨0,0,0,-15836229449,0,0,0⟩
private def w1509 : Row := ⟨0,0,0,4139676811,0,0,0⟩
private def w1510 : Row := ⟨0,0,0,-385446073026,0,0,0⟩
private def w1701 : Row := ⟨-101802241943,0,0,-49175724066,29945046085,0,0⟩
private def w1702 : Row := ⟨0,0,0,-110416701421,0,0,0⟩
private def w1703 : Row := ⟨0,0,0,-74807632903,114429527840,0,0⟩
private def w1705 : Row := ⟨0,0,0,-40001521870,87653662948,0,0⟩
private def w1706 : Row := ⟨0,0,0,-188135335873,0,0,0⟩
private def w1710 : Row := ⟨-172006615510,17412304613,0,117168790187,0,0,0⟩
private def w1711 : Row := ⟨-17376901805,0,0,32057267033,0,0,0⟩
private def w1712 : Row := ⟨-26054506446,59621012738,0,-81384140655,0,0,0⟩
private def w1713 : Row := ⟨-96283314316,-39913792863,0,0,0,0,0⟩
private def w1714 : Row := ⟨-66176914529,37488017394,0,0,0,0,0⟩
private def w1715 : Row := ⟨0,0,0,-49045426823,0,0,0⟩
private def w1716 : Row := ⟨0,0,0,-97301935708,0,0,0⟩
private def w1718 : Row := ⟨0,0,0,-22125902808,0,0,0⟩

private def part0 (code : Nat) : Row :=
  if code < 17 then (if code < 9 then (if code < 4 then (if code < 1 then (if code == 0 then w0 else default) else (if code < 2 then (if code == 1 then w1 else default) else (if code == 2 then w2 else default))) else (if code < 5 then (if code == 4 then w4 else default) else (if code < 8 then (if code == 5 then w5 else default) else (if code == 8 then w8 else default)))) else (if code < 12 then (if code < 10 then (if code == 9 then w9 else default) else (if code < 11 then (if code == 10 then w10 else default) else (if code == 11 then w11 else default))) else (if code < 13 then (if code == 12 then w12 else default) else (if code < 15 then (if code == 13 then w13 else default) else (if code == 15 then w15 else default))))) else (if code < 32 then (if code < 29 then (if code < 27 then (if code == 17 then w17 else default) else (if code < 28 then (if code == 27 then w27 else default) else (if code == 28 then w28 else default))) else (if code < 30 then (if code == 29 then w29 else default) else (if code < 31 then (if code == 30 then w30 else default) else (if code == 31 then w31 else default)))) else (if code < 35 then (if code < 33 then (if code == 32 then w32 else default) else (if code < 34 then (if code == 33 then w33 else default) else (if code == 34 then w34 else default))) else (if code < 36 then (if code == 35 then w35 else default) else (if code < 37 then (if code == 36 then w36 else default) else (if code == 37 then w37 else default)))))

private def part38 (code : Nat) : Row :=
  if code < 52 then (if code < 45 then (if code < 41 then (if code < 39 then (if code == 38 then w38 else default) else (if code < 40 then (if code == 39 then w39 else default) else (if code == 40 then w40 else default))) else (if code < 42 then (if code == 41 then w41 else default) else (if code < 44 then (if code == 42 then w42 else default) else (if code == 44 then w44 else default)))) else (if code < 48 then (if code < 46 then (if code == 45 then w45 else default) else (if code < 47 then (if code == 46 then w46 else default) else (if code == 47 then w47 else default))) else (if code < 49 then (if code == 48 then w48 else default) else (if code < 51 then (if code == 49 then w49 else default) else (if code == 51 then w51 else default))))) else (if code < 88 then (if code < 82 then (if code < 53 then (if code == 52 then w52 else default) else (if code < 81 then (if code == 53 then w53 else default) else (if code == 81 then w81 else default))) else (if code < 83 then (if code == 82 then w82 else default) else (if code < 87 then (if code == 83 then w83 else default) else (if code == 87 then w87 else default)))) else (if code < 100 then (if code < 89 then (if code == 88 then w88 else default) else (if code < 99 then (if code == 89 then w89 else default) else (if code == 99 then w99 else default))) else (if code < 101 then (if code == 100 then w100 else default) else (if code < 105 then (if code == 101 then w101 else default) else (if code == 105 then w105 else default)))))

private def part106 (code : Nat) : Row :=
  if code < 149 then (if code < 143 then (if code < 136 then (if code < 107 then (if code == 106 then w106 else default) else (if code < 135 then (if code == 107 then w107 else default) else (if code == 135 then w135 else default))) else (if code < 137 then (if code == 136 then w136 else default) else (if code < 140 then (if code == 137 then w137 else default) else (if code == 140 then w140 else default)))) else (if code < 146 then (if code < 144 then (if code == 143 then w143 else default) else (if code < 145 then (if code == 144 then w144 else default) else (if code == 145 then w145 else default))) else (if code < 147 then (if code == 146 then w146 else default) else (if code < 148 then (if code == 147 then w147 else default) else (if code == 148 then w148 else default))))) else (if code < 195 then (if code < 189 then (if code < 150 then (if code == 149 then w149 else default) else (if code < 152 then (if code == 150 then w150 else default) else (if code == 152 then w152 else default))) else (if code < 190 then (if code == 189 then w189 else default) else (if code < 191 then (if code == 190 then w190 else default) else (if code == 191 then w191 else default)))) else (if code < 198 then (if code < 196 then (if code == 195 then w195 else default) else (if code < 197 then (if code == 196 then w196 else default) else (if code == 197 then w197 else default))) else (if code < 199 then (if code == 198 then w198 else default) else (if code < 200 then (if code == 199 then w199 else default) else (if code == 200 then w200 else default)))))

private def part204 (code : Nat) : Row :=
  if code < 416 then (if code < 214 then (if code < 208 then (if code < 206 then (if code == 204 then w204 else default) else (if code < 207 then (if code == 206 then w206 else default) else (if code == 207 then w207 else default))) else (if code < 209 then (if code == 208 then w208 else default) else (if code < 213 then (if code == 209 then w209 else default) else (if code == 213 then w213 else default)))) else (if code < 407 then (if code < 215 then (if code == 214 then w214 else default) else (if code < 405 then (if code == 215 then w215 else default) else (if code == 405 then w405 else default))) else (if code < 413 then (if code == 407 then w407 else default) else (if code < 414 then (if code == 413 then w413 else default) else (if code == 414 then w414 else default))))) else (if code < 437 then (if code < 432 then (if code < 420 then (if code == 416 then w416 else default) else (if code < 422 then (if code == 420 then w420 else default) else (if code == 422 then w422 else default))) else (if code < 433 then (if code == 432 then w432 else default) else (if code < 434 then (if code == 433 then w433 else default) else (if code == 434 then w434 else default)))) else (if code < 443 then (if code < 440 then (if code == 437 then w437 else default) else (if code < 441 then (if code == 440 then w440 else default) else (if code == 441 then w441 else default))) else (if code < 445 then (if code == 443 then w443 else default) else (if code < 446 then (if code == 445 then w445 else default) else (if code == 446 then w446 else default)))))

private def part447 (code : Nat) : Row :=
  if code < 472 then (if code < 465 then (if code < 460 then (if code < 449 then (if code == 447 then w447 else default) else (if code < 459 then (if code == 449 then w449 else default) else (if code == 459 then w459 else default))) else (if code < 461 then (if code == 460 then w460 else default) else (if code < 464 then (if code == 461 then w461 else default) else (if code == 464 then w464 else default)))) else (if code < 468 then (if code < 466 then (if code == 465 then w465 else default) else (if code < 467 then (if code == 466 then w466 else default) else (if code == 467 then w467 else default))) else (if code < 470 then (if code == 468 then w468 else default) else (if code < 471 then (if code == 470 then w470 else default) else (if code == 471 then w471 else default))))) else (if code < 481 then (if code < 477 then (if code < 473 then (if code == 472 then w472 else default) else (if code < 476 then (if code == 473 then w473 else default) else (if code == 476 then w476 else default))) else (if code < 478 then (if code == 477 then w477 else default) else (if code < 479 then (if code == 478 then w478 else default) else (if code == 479 then w479 else default)))) else (if code < 485 then (if code < 483 then (if code == 481 then w481 else default) else (if code < 484 then (if code == 483 then w483 else default) else (if code == 484 then w484 else default))) else (if code < 513 then (if code == 485 then w485 else default) else (if code < 515 then (if code == 513 then w513 else default) else (if code == 515 then w515 else default)))))

private def part516 (code : Nat) : Row :=
  if code < 538 then (if code < 531 then (if code < 519 then (if code < 517 then (if code == 516 then w516 else default) else (if code < 518 then (if code == 517 then w517 else default) else (if code == 518 then w518 else default))) else (if code < 520 then (if code == 519 then w519 else default) else (if code < 521 then (if code == 520 then w520 else default) else (if code == 521 then w521 else default)))) else (if code < 534 then (if code < 532 then (if code == 531 then w531 else default) else (if code < 533 then (if code == 532 then w532 else default) else (if code == 533 then w533 else default))) else (if code < 535 then (if code == 534 then w534 else default) else (if code < 537 then (if code == 535 then w535 else default) else (if code == 537 then w537 else default))))) else (if code < 572 then (if code < 568 then (if code < 539 then (if code == 538 then w538 else default) else (if code < 567 then (if code == 539 then w539 else default) else (if code == 567 then w567 else default))) else (if code < 569 then (if code == 568 then w568 else default) else (if code < 571 then (if code == 569 then w569 else default) else (if code == 571 then w571 else default)))) else (if code < 577 then (if code < 575 then (if code == 572 then w572 else default) else (if code < 576 then (if code == 575 then w575 else default) else (if code == 576 then w576 else default))) else (if code < 578 then (if code == 577 then w577 else default) else (if code < 579 then (if code == 578 then w578 else default) else (if code == 579 then w579 else default)))))

private def part580 (code : Nat) : Row :=
  if code < 629 then (if code < 623 then (if code < 584 then (if code < 581 then (if code == 580 then w580 else default) else (if code < 582 then (if code == 581 then w581 else default) else (if code == 582 then w582 else default))) else (if code < 621 then (if code == 584 then w584 else default) else (if code < 622 then (if code == 621 then w621 else default) else (if code == 622 then w622 else default)))) else (if code < 626 then (if code < 624 then (if code == 623 then w623 else default) else (if code < 625 then (if code == 624 then w624 else default) else (if code == 625 then w625 else default))) else (if code < 627 then (if code == 626 then w626 else default) else (if code < 628 then (if code == 627 then w627 else default) else (if code == 628 then w628 else default))))) else (if code < 635 then (if code < 632 then (if code < 630 then (if code == 629 then w629 else default) else (if code < 631 then (if code == 630 then w630 else default) else (if code == 631 then w631 else default))) else (if code < 633 then (if code == 632 then w632 else default) else (if code < 634 then (if code == 633 then w633 else default) else (if code == 634 then w634 else default)))) else (if code < 639 then (if code < 636 then (if code == 635 then w635 else default) else (if code < 638 then (if code == 636 then w636 else default) else (if code == 638 then w638 else default))) else (if code < 640 then (if code == 639 then w639 else default) else (if code < 641 then (if code == 640 then w640 else default) else (if code == 641 then w641 else default)))))

private def part642 (code : Nat) : Row :=
  if code < 847 then (if code < 838 then (if code < 646 then (if code < 643 then (if code == 642 then w642 else default) else (if code < 645 then (if code == 643 then w643 else default) else (if code == 645 then w645 else default))) else (if code < 647 then (if code == 646 then w646 else default) else (if code < 837 then (if code == 647 then w647 else default) else (if code == 837 then w837 else default)))) else (if code < 842 then (if code < 839 then (if code == 838 then w838 else default) else (if code < 841 then (if code == 839 then w839 else default) else (if code == 841 then w841 else default))) else (if code < 845 then (if code == 842 then w842 else default) else (if code < 846 then (if code == 845 then w845 else default) else (if code == 846 then w846 else default))))) else (if code < 854 then (if code < 850 then (if code < 848 then (if code == 847 then w847 else default) else (if code < 849 then (if code == 848 then w848 else default) else (if code == 849 then w849 else default))) else (if code < 851 then (if code == 850 then w850 else default) else (if code < 852 then (if code == 851 then w851 else default) else (if code == 852 then w852 else default)))) else (if code < 1305 then (if code < 1297 then (if code == 854 then w854 else default) else (if code < 1300 then (if code == 1297 then w1297 else default) else (if code == 1300 then w1300 else default))) else (if code < 1306 then (if code == 1305 then w1305 else default) else (if code < 1308 then (if code == 1306 then w1306 else default) else (if code == 1308 then w1308 else default)))))

private def part1309 (code : Nat) : Row :=
  if code < 1344 then (if code < 1330 then (if code < 1326 then (if code < 1323 then (if code == 1309 then w1309 else default) else (if code < 1324 then (if code == 1323 then w1323 else default) else (if code == 1324 then w1324 else default))) else (if code < 1327 then (if code == 1326 then w1326 else default) else (if code < 1329 then (if code == 1327 then w1327 else default) else (if code == 1329 then w1329 else default)))) else (if code < 1335 then (if code < 1332 then (if code == 1330 then w1330 else default) else (if code < 1333 then (if code == 1332 then w1332 else default) else (if code == 1333 then w1333 else default))) else (if code < 1338 then (if code == 1335 then w1335 else default) else (if code < 1342 then (if code == 1338 then w1338 else default) else (if code == 1342 then w1342 else default))))) else (if code < 1380 then (if code < 1348 then (if code < 1345 then (if code == 1344 then w1344 else default) else (if code < 1347 then (if code == 1345 then w1345 else default) else (if code == 1347 then w1347 else default))) else (if code < 1377 then (if code == 1348 then w1348 else default) else (if code < 1378 then (if code == 1377 then w1377 else default) else (if code == 1378 then w1378 else default)))) else (if code < 1384 then (if code < 1381 then (if code == 1380 then w1380 else default) else (if code < 1383 then (if code == 1381 then w1381 else default) else (if code == 1383 then w1383 else default))) else (if code < 1395 then (if code == 1384 then w1384 else default) else (if code < 1396 then (if code == 1395 then w1395 else default) else (if code == 1396 then w1396 else default)))))

private def part1398 (code : Nat) : Row :=
  if code < 1444 then (if code < 1433 then (if code < 1402 then (if code < 1399 then (if code == 1398 then w1398 else default) else (if code < 1401 then (if code == 1399 then w1399 else default) else (if code == 1401 then w1401 else default))) else (if code < 1431 then (if code == 1402 then w1402 else default) else (if code < 1432 then (if code == 1431 then w1431 else default) else (if code == 1432 then w1432 else default)))) else (if code < 1440 then (if code < 1436 then (if code == 1433 then w1433 else default) else (if code < 1439 then (if code == 1436 then w1436 else default) else (if code == 1439 then w1439 else default))) else (if code < 1441 then (if code == 1440 then w1440 else default) else (if code < 1442 then (if code == 1441 then w1441 else default) else (if code == 1442 then w1442 else default))))) else (if code < 1490 then (if code < 1448 then (if code < 1445 then (if code == 1444 then w1444 else default) else (if code < 1446 then (if code == 1445 then w1445 else default) else (if code == 1446 then w1446 else default))) else (if code < 1485 then (if code == 1448 then w1448 else default) else (if code < 1489 then (if code == 1485 then w1485 else default) else (if code == 1489 then w1489 else default)))) else (if code < 1495 then (if code < 1492 then (if code == 1490 then w1490 else default) else (if code < 1493 then (if code == 1492 then w1492 else default) else (if code == 1493 then w1493 else default))) else (if code < 1496 then (if code == 1495 then w1495 else default) else (if code < 1497 then (if code == 1496 then w1496 else default) else (if code == 1497 then w1497 else default)))))

private def part1499 (code : Nat) : Row :=
  if code < 1703 then (if code < 1506 then (if code < 1502 then (if code < 1500 then (if code == 1499 then w1499 else default) else (if code == 1500 then w1500 else default)) else (if code < 1504 then (if code == 1502 then w1502 else default) else (if code < 1505 then (if code == 1504 then w1504 else default) else (if code == 1505 then w1505 else default)))) else (if code < 1510 then (if code < 1507 then (if code == 1506 then w1506 else default) else (if code < 1509 then (if code == 1507 then w1507 else default) else (if code == 1509 then w1509 else default))) else (if code < 1701 then (if code == 1510 then w1510 else default) else (if code < 1702 then (if code == 1701 then w1701 else default) else (if code == 1702 then w1702 else default))))) else (if code < 1712 then (if code < 1706 then (if code < 1705 then (if code == 1703 then w1703 else default) else (if code == 1705 then w1705 else default)) else (if code < 1710 then (if code == 1706 then w1706 else default) else (if code < 1711 then (if code == 1710 then w1710 else default) else (if code == 1711 then w1711 else default)))) else (if code < 1715 then (if code < 1713 then (if code == 1712 then w1712 else default) else (if code < 1714 then (if code == 1713 then w1713 else default) else (if code == 1714 then w1714 else default))) else (if code < 1716 then (if code == 1715 then w1715 else default) else (if code < 1718 then (if code == 1716 then w1716 else default) else (if code == 1718 then w1718 else default)))))

def weights (code : Nat) : Row :=
  if code < 516 then (if code < 106 then (if code < 38 then (part0 code) else (part38 code)) else (if code < 204 then (part106 code) else (if code < 447 then (part204 code) else (part447 code)))) else (if code < 1309 then (if code < 580 then (part516 code) else (if code < 642 then (part580 code) else (part642 code))) else (if code < 1398 then (part1309 code) else (if code < 1499 then (part1398 code) else (part1499 code))))

open PairMoment

private def v0 : Array Int := #[1,-1,0,-1,0,1,0,1,-3,1,-1,0,-1,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,-2,0,0,0,-2,0,-2]
private def v1 : Array Int := #[2,-2,-1,-2,2,1,-1,1,0,-2,1,1,1,-2,1,1,1,-1,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,-1,0,4]
private def v2 : Array Int := #[0,0,-1,0,0,2,1,0,0,-2,2,2,2,0,-3,0,0,0,0,0,0,0,0,0,0,0,0,-2,4,1,0,0,0,2,-3,0]
private def v3 : Array Int := #[-2,-1,0,-1,4,0,1,-1,0,0,0,3,-4,0,0,0,1,-2,0,0,0,0,0,0,0,0,0,2,-2,4,0,0,0,0,-1,-3]
private def v4 : Array Int := #[1,0,1,0,0,1,1,1,-3,0,-1,-1,-1,2,1,-1,1,0,0,0,0,0,0,0,0,0,0,4,-2,0,-2,-1,1,0,1,0]
private def v5 : Array Int := #[-3,-1,4,-1,0,-1,4,-1,-1,1,1,0,1,1,-2,0,-2,-1,0,0,0,0,0,0,0,0,0,0,-2,0,-2,4,0,0,0,0]
private def v6 : Array Int := #[0,1,4,-1,0,-2,-4,2,0,0,1,1,-1,0,1,-1,-1,0,0,0,0,0,0,0,0,0,0,0,-4,-1,4,0,-1,1,1,0]
private def v7 : Array Int := #[4,0,1,0,0,-2,1,-2,-1,2,0,0,0,1,1,0,1,-4,0,0,0,0,0,0,0,0,0,-2,0,0,0,0,1,0,1,0]
private def v8 : Array Int := #[4,-2,0,-1,-2,0,2,0,0,2,0,-1,2,1,0,0,1,-4,0,0,0,0,0,0,0,0,0,-1,1,-2,-1,2,0,-1,1,2]
private def v9 : Array Int := #[0,-1,0,1,0,0,0,0,0,0,1,4,-1,0,0,-4,0,0,0,0,0,0,0,0,0,0,0,0,1,0,-1,0,2,0,-2,0]
private def v10 : Array Int := #[3,-1,0,0,-2,0,0,0,0,3,-1,-2,1,1,-1,1,0,-2,0,0,0,0,0,0,0,0,0,0,4,-2,2,-1,0,-3,0,0]
private def v11 : Array Int := #[0,-1,-1,-1,0,4,-1,4,-3,2,0,0,0,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2]
private def v12 : Array Int := #[0,2,1,-2,0,3,-1,-3,0,0,-2,0,2,0,-3,0,3,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,-4,0,0]
private def v13 : Array Int := #[4,1,-2,1,-1,0,-2,0,3,-3,2,0,2,-2,3,0,3,-2,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,4]
private def v14 : Array Int := #[-1,0,-1,1,0,1,1,0,0,2,0,1,-1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,-1,4,0,0,0,0,1,-3,0]
private def v15 : Array Int := #[4,0,0,1,0,0,2,-4,-1,0,1,-1,-2,3,-2,1,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0]
private def v16 : Array Int := #[0,-1,2,1,1,0,0,1,-3,2,1,0,-3,1,0,0,0,0,0,0,0,0,0,0,0,0,0,-3,-1,4,0,0,0,0,-1,1]
private def v17 : Array Int := #[4,1,0,-1,-1,0,0,-1,0,1,0,-3,4,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,-2,0,0,0,0,3,0]
private def v18 : Array Int := #[-1,4,0,1,1,0,-3,-1,0,-1,0,2,-3,1,0,0,0,1,0,0,0,0,0,0,0,0,0,2,0,4,0,0,0,1,-4,-2]
private def v19 : Array Int := #[0,1,-3,-1,0,0,3,0,0,0,4,4,-4,0,1,-4,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,-3,0]
private def v20 : Array Int := #[-1,-3,1,0,0,0,4,0,-2,0,0,1,0,1,-1,-1,0,-1,0,0,0,0,0,0,0,0,0,1,-3,0,-3,3,-1,0,0,0]
private def v21 : Array Int := #[4,0,0,-2,0,-1,-1,0,1,1,-1,3,0,2,-1,1,0,-4,0,0,0,0,0,0,0,0,0,-3,1,1,-1,0,4,-1,0,1]
private def v22 : Array Int := #[-1,4,0,0,-1,0,-2,0,0,0,-1,-2,1,-1,2,-2,0,3,0,0,0,0,0,0,0,0,0,2,0,0,1,-1,-2,0,0,1]
private def v23 : Array Int := #[-1,0,0,0,1,0,0,0,0,-2,0,2,0,0,-1,2,-1,2,0,0,0,0,0,0,0,0,0,0,0,1,0,4,-3,1,-3,2]
private def v24 : Array Int := #[0,2,0,-2,0,0,0,0,0,0,0,4,0,0,-1,-4,1,0,0,0,0,0,0,0,0,0,0,0,-1,-1,1,0,1,1,-1,0]
private def v25 : Array Int := #[3,-2,-2,-2,0,4,-2,4,0,0,1,0,1,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,1,0,0,0,1,0,0]
private def v26 : Array Int := #[0,-3,0,1,2,1,0,0,-2,1,2,0,-2,-2,0,1,0,-1,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,-2,0,-3]
private def v27 : Array Int := #[0,-3,1,-1,1,-2,4,0,-1,-2,0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,-2,0,0,0,1,0,1]
private def v28 : Array Int := #[-2,0,-1,3,0,1,2,-1,0,-1,3,2,1,1,-3,0,0,0,0,0,0,0,0,0,0,0,0,2,4,-1,0,0,0,0,-4,0]
private def v29 : Array Int := #[4,0,1,-1,-2,0,2,-3,-2,-3,1,0,0,4,-2,1,-1,1,0,0,0,0,0,0,0,0,0,-3,0,2,0,0,0,-1,1,1]
private def v30 : Array Int := #[0,0,-2,0,0,0,-2,0,4,0,1,0,3,-4,0,-1,0,-1,0,0,0,0,0,0,0,0,0,-1,1,-1,0,0,0,-1,0,1]
private def v31 : Array Int := #[0,3,0,2,-1,0,0,-1,-3,0,0,1,-3,1,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,4,0,0,0,0,-2,-2]
private def v32 : Array Int := #[0,-2,-1,0,-1,0,0,-1,4,0,0,-1,-2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,-1,1,0,0,0,0,2,-2]
private def v33 : Array Int := #[0,-1,0,3,0,0,-3,2,0,4,0,-2,-3,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,3,0,0,0,2,-2,-3]
private def v34 : Array Int := #[-2,0,0,0,0,0,0,0,4,-2,2,2,2,2,-4,2,-4,2,0,0,0,0,0,0,0,0,0,-1,4,0,4,0,-2,0,-2,0]
private def v35 : Array Int := #[-2,0,-1,0,0,3,-1,3,0,1,-1,-2,-1,0,2,-2,2,4,0,0,0,0,0,0,0,0,0,2,2,1,2,-2,-2,1,-2,0]
private def v36 : Array Int := #[-3,0,4,0,0,-2,4,-2,0,0,-2,-1,-2,4,0,-1,0,2,0,0,0,0,0,0,0,0,0,0,0,-1,0,1,1,-1,1,0]
private def v37 : Array Int := #[-2,2,0,0,0,-2,-2,0,4,-1,-1,0,3,-2,-1,-1,0,2,0,0,0,0,0,0,0,0,0,-3,1,0,2,-1,0,0,0,0]
private def v38 : Array Int := #[-3,4,0,0,0,0,3,-3,0,-1,0,1,2,0,-2,1,0,0,0,0,0,0,0,0,0,0,0,1,-1,0,0,1,1,0,0,0]
private def v39 : Array Int := #[0,-3,0,1,0,0,2,-1,0,0,0,0,-1,0,0,-1,4,-2,0,0,0,0,0,0,0,0,0,1,-2,1,-4,1,2,0,0,0]
private def v40 : Array Int := #[2,1,0,0,0,0,-2,0,0,0,1,-2,1,0,1,0,0,2,0,0,0,0,0,0,0,0,0,0,3,-1,4,-3,-1,0,0,0]
private def v41 : Array Int := #[2,-1,0,0,0,0,0,0,0,4,1,-1,-2,0,0,1,0,-2,0,0,0,0,0,0,0,0,0,0,0,3,1,1,1,0,0,-4]
private def v42 : Array Int := #[-1,0,0,0,1,0,-1,1,0,0,0,0,-3,-1,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,-2,4,-1,0,0,0,0]
private def v43 : Array Int := #[2,-2,0,-2,-1,0,0,0,0,4,0,-1,0,0,-1,-1,-1,-4,0,0,0,0,0,0,0,0,0,1,-2,-1,-2,0,2,-1,2,-2]
private def v44 : Array Int := #[-1,0,0,0,1,0,0,0,0,0,0,4,0,0,-4,4,-4,-1,0,0,0,0,0,0,0,0,0,-1,0,0,0,3,0,0,0,-1]
private def v45 : Array Int := #[0,-2,0,2,0,0,0,0,0,0,0,4,0,0,-3,-4,3,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,-1,-1,0]
private def v46 : Array Int := #[0,1,0,0,0,0,0,0,0,2,-1,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,-1,0,0,2,-1,4,0,-2]
private def v47 : Array Int := #[1,-1,-2,-1,0,4,-2,4,-3,3,-1,0,-1,-4,1,0,1,-1,0,0,0,0,0,0,0,0,0,3,0,-1,0,0,0,-1,0,-3]
private def v48 : Array Int := #[-2,1,-1,1,1,-1,-1,-1,4,-2,1,0,1,-3,2,0,2,0,0,0,0,0,0,0,0,0,0,2,0,-1,0,0,0,-1,0,0]
private def v49 : Array Int := #[0,4,2,-4,0,-1,-2,1,0,0,-1,0,1,0,4,0,-4,0,0,0,0,0,0,0,0,0,0,0,0,-3,0,0,0,3,0,0]
private def v50 : Array Int := #[0,-2,0,4,-1,-1,-1,0,-1,0,3,0,-2,-2,0,-1,0,0,0,0,0,0,0,0,0,0,0,2,0,-3,0,0,0,-2,0,1]
private def v51 : Array Int := #[2,-3,1,-1,0,-2,4,0,0,-4,3,0,2,1,1,-2,0,-1,0,0,0,0,0,0,0,0,0,-2,0,2,0,0,0,-2,0,3]
private def v52 : Array Int := #[0,0,-2,1,0,2,0,0,-1,3,-1,1,1,1,-3,0,-1,0,0,0,0,0,0,0,0,0,0,-3,4,1,0,0,0,1,-2,0]
private def v53 : Array Int := #[0,0,3,0,0,-2,1,0,-3,0,-3,0,-3,4,1,1,0,0,0,0,0,0,0,0,0,0,0,-2,-2,0,0,0,0,4,0,0]
private def v54 : Array Int := #[2,-3,1,-2,0,1,1,0,0,0,1,4,0,2,-1,-3,0,-3,0,0,0,0,0,0,0,0,0,-2,0,4,0,0,0,-2,0,0]
private def v55 : Array Int := #[0,1,-2,0,-1,0,0,-1,4,0,1,-2,2,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,1,-3,0,0,0,1,2,1]
private def v56 : Array Int := #[1,1,0,1,-1,0,1,-1,0,0,0,-1,4,0,-2,0,1,0,0,0,0,0,0,0,0,0,0,4,1,-2,0,0,0,-1,1,0]
private def v57 : Array Int := #[1,2,0,2,-2,0,-2,1,0,4,0,-3,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,-1,0,0,0,2,1,-1]
private def v58 : Array Int := #[1,4,0,-1,-1,0,-1,-2,0,-3,1,0,4,-2,0,-1,0,2,0,0,0,0,0,0,0,0,0,2,0,-3,0,0,0,-2,0,3]
private def v59 : Array Int := #[1,0,-2,0,0,-1,-2,-1,4,0,1,1,1,2,-3,1,-3,-1,0,0,0,0,0,0,0,0,0,-2,1,0,1,-1,0,0,0,0]
private def v60 : Array Int := #[-2,0,0,0,0,-1,0,-1,3,0,-3,-3,-3,2,3,-3,3,4,0,0,0,0,0,0,0,0,0,-2,2,0,2,-4,1,0,1,0]
private def v61 : Array Int := #[4,-2,0,-2,-1,0,0,0,-1,1,0,-1,0,0,1,-1,1,-2,0,0,0,0,0,0,0,0,0,-1,0,0,0,-1,0,0,0,0]
private def v62 : Array Int := #[4,1,-3,0,0,0,-3,0,1,1,-2,0,3,0,-1,2,0,-1,0,0,0,0,0,0,0,0,0,0,4,0,1,-2,1,-2,0,0]
private def v63 : Array Int := #[0,-1,0,0,0,1,1,0,-1,0,-3,0,-1,2,-1,4,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,-1,1,-1,0,0,0]
private def v64 : Array Int := #[-3,0,-1,1,0,3,-1,0,0,-1,0,2,-3,-1,-1,2,0,3,0,0,0,0,0,0,0,0,0,1,1,0,4,0,-3,-3,0,0]
private def v65 : Array Int := #[-3,2,0,0,0,0,4,-2,0,1,0,1,3,0,-3,-1,0,1,0,0,0,0,0,0,0,0,0,1,0,-2,0,1,1,0,0,0]
private def v66 : Array Int := #[4,0,0,-1,0,0,1,-3,0,-1,0,0,4,0,-2,4,0,-4,0,0,0,0,0,0,0,0,0,-3,2,1,1,1,-2,0,1,0]
private def v67 : Array Int := #[1,-1,0,0,0,0,1,0,0,1,1,-2,0,0,-1,3,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,4,0,-2,0,0,-1]
private def v68 : Array Int := #[1,-2,0,0,0,0,1,0,0,1,-1,4,0,0,-1,2,0,-4,0,0,0,0,0,0,0,0,0,0,0,-1,-1,3,0,0,0,-1]
private def v69 : Array Int := #[-2,-1,0,2,4,0,-1,0,0,-4,-1,2,1,-2,-1,3,0,2,0,0,0,0,0,0,0,0,0,4,2,-3,-1,0,-1,1,0,0]
private def v70 : Array Int := #[-2,2,0,2,0,0,-2,0,0,0,0,-2,-1,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,1,-2,0,0,1,0]
private def v71 : Array Int := #[-1,0,0,0,1,0,-1,1,0,0,0,2,-2,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,2,1,0,1,0,4,-4,-4]
private def v72 : Array Int := #[-1,-1,0,-2,2,0,-2,4,0,0,1,1,1,-4,0,1,-1,0,0,0,0,0,0,0,0,0,0,4,-2,-4,1,1,0,-1,0,-1]
private def v73 : Array Int := #[0,-1,0,-1,1,0,0,0,0,0,0,0,0,-1,1,0,1,-2,0,0,0,0,0,0,0,0,0,0,-2,-1,-2,-3,4,-1,4,-1]
private def v74 : Array Int := #[2,-1,0,-1,-2,0,0,0,0,1,0,2,0,0,-1,2,-1,-3,0,0,0,0,0,0,0,0,0,0,-2,-1,-2,4,0,-1,0,1]
private def v75 : Array Int := #[1,-3,0,0,1,0,0,0,0,-2,0,-1,0,0,-1,4,0,-2,0,0,0,0,0,0,0,0,0,0,1,-2,-1,0,-1,1,0,1]

def factors : Nat → Factors
  | 0 => [(957780350, fun x => v0[x]?.getD 0),(568165632, fun x => v1[x]?.getD 0),(2181632725, fun x => v11[x]?.getD 0),(139279145, fun x => v12[x]?.getD 0),(393439853, fun x => v13[x]?.getD 0),(1732867211, fun x => v25[x]?.getD 0),(1369585223, fun x => v47[x]?.getD 0),(1337481409, fun x => v48[x]?.getD 0),(1219539181, fun x => v49[x]?.getD 0)]
  | 1 => [(1878097453, fun x => v26[x]?.getD 0),(2415536212, fun x => v27[x]?.getD 0),(1259526414, fun x => v50[x]?.getD 0),(420973360, fun x => v51[x]?.getD 0)]
  | 3 => [(1066472208, fun x => v2[x]?.getD 0),(1659062120, fun x => v14[x]?.getD 0),(3644725714, fun x => v15[x]?.getD 0),(5569375973, fun x => v28[x]?.getD 0),(2271378690, fun x => v29[x]?.getD 0),(1915720604, fun x => v52[x]?.getD 0)]
  | 4 => [(348595648, fun x => v30[x]?.getD 0),(597780132, fun x => v53[x]?.getD 0),(923264203, fun x => v54[x]?.getD 0)]
  | 5 => [(3419722065, fun x => v16[x]?.getD 0),(1166125543, fun x => v31[x]?.getD 0),(3264650168, fun x => v32[x]?.getD 0),(6327181612, fun x => v55[x]?.getD 0)]
  | 9 => [(1320267122, fun x => v17[x]?.getD 0),(185262782, fun x => v56[x]?.getD 0)]
  | 11 => [(110411805, fun x => v3[x]?.getD 0),(254284229, fun x => v18[x]?.getD 0),(30061068, fun x => v33[x]?.getD 0),(1865922664, fun x => v57[x]?.getD 0),(84382671, fun x => v58[x]?.getD 0)]
  | 15 => [(2611333622, fun x => v4[x]?.getD 0),(157157610, fun x => v5[x]?.getD 0),(159830913, fun x => v6[x]?.getD 0),(4434557081, fun x => v7[x]?.getD 0),(1128114254, fun x => v19[x]?.getD 0),(1698904141, fun x => v34[x]?.getD 0),(5214261997, fun x => v35[x]?.getD 0),(3035023780, fun x => v36[x]?.getD 0),(1754746446, fun x => v59[x]?.getD 0),(923775517, fun x => v60[x]?.getD 0),(11752632614, fun x => v61[x]?.getD 0)]
  | 16 => [(1629187832, fun x => v20[x]?.getD 0),(7589562961, fun x => v21[x]?.getD 0),(2419430330, fun x => v37[x]?.getD 0),(1994031619, fun x => v62[x]?.getD 0),(8210091080, fun x => v63[x]?.getD 0),(1976862255, fun x => v64[x]?.getD 0)]
  | 21 => [(519133532, fun x => v38[x]?.getD 0),(432392705, fun x => v39[x]?.getD 0),(1189363983, fun x => v65[x]?.getD 0),(774841970, fun x => v66[x]?.getD 0)]
  | 22 => [(2690753638, fun x => v22[x]?.getD 0),(286015836, fun x => v40[x]?.getD 0),(2087061943, fun x => v41[x]?.getD 0),(672967148, fun x => v67[x]?.getD 0),(2233521456, fun x => v68[x]?.getD 0),(1478441823, fun x => v69[x]?.getD 0)]
  | 23 => [(658668060, fun x => v8[x]?.getD 0),(4015621358, fun x => v42[x]?.getD 0),(2079697282, fun x => v70[x]?.getD 0),(1532608793, fun x => v71[x]?.getD 0),(1239369429, fun x => v72[x]?.getD 0)]
  | 45 => [(587919305, fun x => v9[x]?.getD 0),(320493281, fun x => v23[x]?.getD 0),(1957453444, fun x => v24[x]?.getD 0),(131450033, fun x => v43[x]?.getD 0),(4170380589, fun x => v44[x]?.getD 0),(718487959, fun x => v45[x]?.getD 0),(1291133465, fun x => v73[x]?.getD 0),(156255806, fun x => v74[x]?.getD 0)]
  | 46 => [(1551412493, fun x => v10[x]?.getD 0),(1697779439, fun x => v46[x]?.getD 0),(308141557, fun x => v75[x]?.getD 0)]
  | _ => []

def gram : Gram := fun p => dot (factors p)

def score := netScore shape weights gram

end CH.CompromiseGeneric.Cases.n39_d13_h14_rpooled
