import checkpoints.compromise_generic_20261201.cg_BudgetTable

namespace CH.CompromiseGeneric.Cases.n54_d18_h22_rpooled
open BudgetTable Four

def shape : Shape := ⟨18,22,13,13,false⟩

private def w0 : Row := ⟨57303431173,384861545725,0,-465368433222,0,60585165675,0⟩
private def w1 : Row := ⟨0,0,0,-223456253218,0,34620928675,0⟩
private def w2 : Row := ⟨0,0,0,-35042598171,0,93746955782,0⟩
private def w4 : Row := ⟨0,0,0,-224849702877,0,0,0⟩
private def w5 : Row := ⟨0,0,0,-174921687440,0,0,0⟩
private def w8 : Row := ⟨0,0,0,-341371533769,0,117569034767,0⟩
private def w9 : Row := ⟨-124545956762,0,0,3478892539,0,45001404426,0⟩
private def w10 : Row := ⟨10970493603,19386950686,0,330509752,0,0,0⟩
private def w11 : Row := ⟨0,21966646148,0,76271512240,0,21581490244,0⟩
private def w12 : Row := ⟨111128765242,196183318593,0,-163368978578,0,0,0⟩
private def w13 : Row := ⟨-223354303980,-92514679866,0,71414798146,0,0,0⟩
private def w14 : Row := ⟨0,0,0,0,0,50609914796,0⟩
private def w15 : Row := ⟨0,0,0,-135109489894,0,18029657923,0⟩
private def w17 : Row := ⟨0,0,0,-49790860956,0,0,0⟩
private def w27 : Row := ⟨27909249481,106519949508,0,-108516326931,0,0,0⟩
private def w28 : Row := ⟨0,-2466149863,0,-2972800971,0,0,0⟩
private def w29 : Row := ⟨0,0,0,-34968135532,0,25972487141,0⟩
private def w30 : Row := ⟨0,0,0,-116443995019,0,35138916786,0⟩
private def w31 : Row := ⟨137269473955,72521897879,0,0,0,402588758,0⟩
private def w32 : Row := ⟨0,0,0,-226312996,0,60502095892,0⟩
private def w33 : Row := ⟨0,0,0,-47554064721,546597835,20963070827,0⟩
private def w34 : Row := ⟨118340699096,37160807365,0,-130666208970,0,0,0⟩
private def w35 : Row := ⟨0,0,0,0,75717040659,0,0⟩
private def w36 : Row := ⟨95921894392,181543549672,0,-8449435207,0,0,0⟩
private def w37 : Row := ⟨-140909692738,-69914589899,0,0,0,0,0⟩
private def w38 : Row := ⟨0,0,0,-46654613128,0,0,0⟩
private def w39 : Row := ⟨60962593277,-11174446066,0,71641052325,0,0,0⟩
private def w40 : Row := ⟨0,0,0,-38875592224,0,0,0⟩
private def w41 : Row := ⟨0,0,0,0,0,1203933088,0⟩
private def w42 : Row := ⟨0,0,0,-42197794920,0,1539563790,0⟩
private def w44 : Row := ⟨0,0,0,-130441492713,0,0,0⟩
private def w45 : Row := ⟨-5478086204,0,0,0,0,0,0⟩
private def w46 : Row := ⟨-41751594495,0,0,0,0,0,0⟩
private def w47 : Row := ⟨0,0,0,-34968135532,0,0,0⟩
private def w48 : Row := ⟨-117938940073,83887068818,0,-18185366558,0,84839715789,0⟩
private def w49 : Row := ⟨-16990909437,144440187101,0,0,0,0,0⟩
private def w51 : Row := ⟨0,27999566795,0,0,0,22734957031,0⟩
private def w52 : Row := ⟨-51790807979,0,0,0,0,0,0⟩
private def w53 : Row := ⟨0,0,0,-11210625988,0,1863080694,0⟩
private def w81 : Row := ⟨0,40394111212,0,-18338355208,0,0,0⟩
private def w82 : Row := ⟨0,85479375334,0,-8782065202,0,0,0⟩
private def w83 : Row := ⟨0,0,0,-109366003043,0,0,0⟩
private def w87 : Row := ⟨0,0,0,-41448561056,0,0,0⟩
private def w88 : Row := ⟨10585617692,57786561325,0,-31892271049,0,0,0⟩
private def w89 : Row := ⟨0,0,0,-132476208890,0,0,0⟩
private def w99 : Row := ⟨0,90878629428,0,-7588430898,0,0,0⟩
private def w100 : Row := ⟨0,95569782339,0,1967859108,0,0,0⟩
private def w101 : Row := ⟨0,0,0,-98616078733,0,0,0⟩
private def w105 : Row := ⟨-5292808846,29756223670,0,-9556290006,0,0,0⟩
private def w106 : Row := ⟨0,26420379236,0,0,0,0,0⟩
private def w107 : Row := ⟨0,0,0,-100583937841,0,0,0⟩
private def w135 : Row := ⟨0,0,0,-81327277318,0,45743150234,0⟩
private def w136 : Row := ⟨-4149077566,240374017327,0,-191091833611,22136054334,32861758551,0⟩
private def w137 : Row := ⟨-4839616682,10862770113,0,-164230298009,0,42759479063,0⟩
private def w139 : Row := ⟨0,0,0,-159302084098,0,64970179754,0⟩
private def w140 : Row := ⟨-64304943102,0,0,-108155427897,0,0,0⟩
private def w143 : Row := ⟨0,0,0,-114960283005,0,4822691866,0⟩
private def w144 : Row := ⟨0,0,0,4217031398,0,0,0⟩
private def w145 : Row := ⟨29651381465,77787470843,0,-51878975680,0,0,0⟩
private def w147 : Row := ⟨23312272537,223607708194,0,-134509422228,0,0,0⟩
private def w148 : Row := ⟨0,-9259241828,0,0,0,23663365103,0⟩
private def w149 : Row := ⟨0,83012556081,0,0,0,0,0⟩
private def w150 : Row := ⟨12010976480,0,0,-37110048612,0,0,0⟩
private def w152 : Row := ⟨0,0,0,-28543851842,0,10586128997,0⟩
private def w189 : Row := ⟨-19776948629,44641299955,0,22041496560,0,0,0⟩
private def w190 : Row := ⟨0,64612966419,0,-31843514510,0,0,0⟩
private def w191 : Row := ⟨-13562482037,4893301898,0,0,0,0,0⟩
private def w195 : Row := ⟨35398491766,19267642063,0,-21626907440,0,1582989386,0⟩
private def w196 : Row := ⟨0,0,0,-6584881652,0,0,0⟩
private def w198 : Row := ⟨0,148245466044,0,-107820939146,0,0,0⟩
private def w199 : Row := ⟨-31837268881,11688531110,0,-79075503669,0,0,0⟩
private def w200 : Row := ⟨-20760094463,225396231821,0,-214599444702,8223136696,0,0⟩
private def w204 : Row := ⟨-13366615121,-23555558195,0,-82562306288,0,0,0⟩
private def w206 : Row := ⟨0,0,0,-90867896021,0,2741045565,0⟩
private def w207 : Row := ⟨-28268405709,177711199290,0,-56448718410,0,28049502400,0⟩
private def w208 : Row := ⟨25331386694,149141334403,0,-81475333919,0,0,0⟩
private def w209 : Row := ⟨14232214297,146651169820,0,-78649338613,0,0,0⟩
private def w213 : Row := ⟨0,62400065294,0,-3412735380,0,2222671521,0⟩
private def w214 : Row := ⟨6032123426,62973425901,0,-48944917566,0,6935281622,0⟩
private def w215 : Row := ⟨0,71534023244,0,-31701761180,0,0,0⟩
private def w405 : Row := ⟨0,0,0,-67910928462,0,946456883,0⟩
private def w407 : Row := ⟨-243015220,68522786681,0,-80435516618,0,946456883,0⟩
private def w413 : Row := ⟨0,0,0,-92960104774,0,946456883,0⟩
private def w414 : Row := ⟨-7998487596,39871981515,0,-52428719735,0,0,0⟩
private def w416 : Row := ⟨-7998487596,27649181125,0,-43810961152,0,0,0⟩
private def w420 : Row := ⟨0,43574301329,0,-64953307891,0,0,0⟩
private def w422 : Row := ⟨0,31351500939,0,-56335549307,0,0,0⟩
private def w432 : Row := ⟨0,0,0,-16321778888,0,0,0⟩
private def w434 : Row := ⟨0,0,0,-113745260824,0,0,0⟩
private def w436 : Row := ⟨0,0,0,-4959338400,19251310684,0,0⟩
private def w437 : Row := ⟨0,0,0,-4443668584,0,0,0⟩
private def w440 : Row := ⟨0,0,0,-92079500079,0,0,0⟩
private def w441 : Row := ⟨0,0,0,113540656819,0,0,0⟩
private def w442 : Row := ⟨0,0,0,105940279862,0,0,0⟩
private def w443 : Row := ⟨0,0,0,-43129537726,0,0,0⟩
private def w444 : Row := ⟨0,0,0,13327721708,0,0,0⟩
private def w445 : Row := ⟨0,0,0,-10680237789,0,0,0⟩
private def w446 : Row := ⟨0,0,0,-25816559840,0,0,0⟩
private def w447 : Row := ⟨0,0,0,16117174883,0,0,0⟩
private def w449 : Row := ⟨0,0,0,-44847510920,0,0,0⟩
private def w459 : Row := ⟨-21596511411,-7789919237,0,0,0,0,0⟩
private def w461 : Row := ⟨0,0,0,-148117803507,0,0,0⟩
private def w462 : Row := ⟨0,0,0,12448012169,39544857609,0,0⟩
private def w464 : Row := ⟨0,0,0,-141274931384,0,0,0⟩
private def w465 : Row := ⟨0,0,0,-60092066488,3199113967,0,0⟩
private def w466 : Row := ⟨0,0,0,-80981906198,0,0,0⟩
private def w467 : Row := ⟨0,0,0,-239312463983,0,0,0⟩
private def w469 : Row := ⟨0,0,0,-51115795114,0,0,0⟩
private def w470 : Row := ⟨-27960976760,116888608825,0,-15594923255,0,0,0⟩
private def w473 : Row := ⟨0,0,0,32489761676,0,0,0⟩
private def w474 : Row := ⟨0,0,0,-23009270376,0,0,0⟩
private def w477 : Row := ⟨0,0,0,61848035323,0,0,0⟩
private def w478 : Row := ⟨0,0,0,53624898627,0,0,0⟩
private def w479 : Row := ⟨0,0,0,-184019881761,9921442899,0,0⟩
private def w480 : Row := ⟨0,0,0,52009331701,22754354277,0,0⟩
private def w485 : Row := ⟨0,0,0,-88990087946,35504587425,0,0⟩
private def w513 : Row := ⟨0,0,0,25454795645,0,0,0⟩
private def w514 : Row := ⟨0,0,0,0,377273632,0,0⟩
private def w515 : Row := ⟨0,0,0,-31208423924,0,0,0⟩
private def w516 : Row := ⟨0,0,0,59987206743,57724511949,0,0⟩
private def w517 : Row := ⟨0,0,0,41384132143,0,0,0⟩
private def w518 : Row := ⟨0,0,0,-83856329262,0,0,0⟩
private def w519 : Row := ⟨0,0,0,-48903357208,0,0,0⟩
private def w520 : Row := ⟨0,0,0,-36087553570,0,0,0⟩
private def w521 : Row := ⟨0,0,0,-87224317172,3064636155,0,0⟩
private def w531 : Row := ⟨0,0,0,31817130269,0,0,0⟩
private def w532 : Row := ⟨0,0,0,0,16151144456,0,0⟩
private def w533 : Row := ⟨0,0,0,-18293695492,0,0,0⟩
private def w534 : Row := ⟨0,0,0,-24571850420,0,0,0⟩
private def w535 : Row := ⟨0,0,0,14472627023,0,0,0⟩
private def w537 : Row := ⟨0,0,0,-281161768,0,0,0⟩
private def w538 : Row := ⟨0,0,0,-19208830198,0,0,0⟩
private def w539 : Row := ⟨0,0,0,-68257051751,0,0,0⟩
private def w567 : Row := ⟨-308738690,3972948874,0,-3521891064,0,0,0⟩
private def w568 : Row := ⟨0,0,0,-24330939648,0,0,0⟩
private def w569 : Row := ⟨0,0,0,-127134108224,12064456473,0,0⟩
private def w572 : Row := ⟨0,0,0,-91630751766,0,0,0⟩
private def w575 : Row := ⟨0,0,0,-59158794386,42540360068,0,0⟩
private def w576 : Row := ⟨-26360750317,30229950527,0,62716990372,0,0,0⟩
private def w577 : Row := ⟨-50224269664,0,0,0,0,0,0⟩
private def w578 : Row := ⟨53534927391,5694019875,0,-67975313837,0,0,0⟩
private def w579 : Row := ⟨12664789378,36809353646,0,8876549724,0,0,0⟩
private def w580 : Row := ⟨40903207895,0,0,14224217717,0,0,0⟩
private def w581 : Row := ⟨0,0,0,-5290480159,0,0,0⟩
private def w582 : Row := ⟨0,0,0,-76851863562,0,0,0⟩
private def w584 : Row := ⟨0,0,0,0,27157765855,0,0⟩
private def w621 : Row := ⟨-8691414493,19151852053,0,18976193977,0,0,0⟩
private def w622 : Row := ⟨-15847471758,0,0,43879293623,0,0,0⟩
private def w623 : Row := ⟨0,0,0,0,41761545628,0,0⟩
private def w624 : Row := ⟨0,0,0,-11359455817,0,0,0⟩
private def w625 : Row := ⟨0,-46836971730,0,55112591515,0,0,0⟩
private def w626 : Row := ⟨0,0,0,-5765092316,0,0,0⟩
private def w628 : Row := ⟨0,70958414096,0,-38172860994,18539207347,0,0⟩
private def w629 : Row := ⟨0,0,0,0,22860703116,0,0⟩
private def w630 : Row := ⟨-38570421167,41587342333,0,-4124573464,0,0,0⟩
private def w631 : Row := ⟨8774117931,31921581335,0,-15279500763,0,0,0⟩
private def w632 : Row := ⟨0,0,0,-66092485276,0,0,0⟩
private def w633 : Row := ⟨-49038300050,0,0,-44566945189,0,0,0⟩
private def w634 : Row := ⟨5501271370,-14915390395,0,-14152924802,0,0,0⟩
private def w635 : Row := ⟨0,0,0,-19989310032,0,0,0⟩
private def w636 : Row := ⟨0,0,0,-78669240924,0,0,0⟩
private def w638 : Row := ⟨0,0,0,-107308092523,0,0,0⟩
private def w640 : Row := ⟨0,27756325053,0,0,0,0,0⟩
private def w641 : Row := ⟨0,0,0,-31942004763,36370679152,0,0⟩
private def w642 : Row := ⟨-15131056966,49183707229,0,0,0,0,0⟩
private def w647 : Row := ⟨0,0,0,0,36186501367,0,0⟩
private def w837 : Row := ⟨0,0,0,10964944709,6552393808,0,0⟩
private def w838 : Row := ⟨-47299064876,0,0,37731957029,0,0,0⟩
private def w839 : Row := ⟨0,92701516122,0,-13466145465,0,0,0⟩
private def w841 : Row := ⟨0,0,0,120471758943,0,0,0⟩
private def w842 : Row := ⟨-10696846633,87135132087,0,-32756963933,0,0,0⟩
private def w845 : Row := ⟨0,0,0,-40628911795,0,0,0⟩
private def w846 : Row := ⟨0,21365714919,0,23879673142,0,0,0⟩
private def w847 : Row := ⟨-12957370925,0,0,15962246707,0,0,0⟩
private def w848 : Row := ⟨-3318917033,57050909656,0,-8826277988,0,0,0⟩
private def w849 : Row := ⟨-8356264105,86195072307,0,0,26485033143,0,0⟩
private def w850 : Row := ⟨0,-176009505,0,-47991417752,0,0,0⟩
private def w851 : Row := ⟨-17280862848,89554540587,0,-26142853789,0,0,0⟩
private def w852 : Row := ⟨0,112121490858,0,-36010191580,2501818685,0,0⟩
private def w854 : Row := ⟨0,45211611195,0,0,0,0,0⟩
private def w1297 : Row := ⟨0,0,0,5706861038,0,0,0⟩
private def w1300 : Row := ⟨0,0,0,11413722077,0,0,0⟩
private def w1305 : Row := ⟨0,0,0,-10749924310,0,0,0⟩
private def w1306 : Row := ⟨0,0,0,-26185410011,0,0,0⟩
private def w1308 : Row := ⟨0,0,0,-5043063272,0,0,0⟩
private def w1309 : Row := ⟨0,0,0,-20478548972,0,0,0⟩
private def w1323 : Row := ⟨0,0,0,8929814919,0,0,0⟩
private def w1324 : Row := ⟨0,0,0,28252052267,4732284417,0,0⟩
private def w1326 : Row := ⟨0,0,0,2768000923,0,0,0⟩
private def w1327 : Row := ⟨0,0,0,17702214613,0,0,0⟩
private def w1329 : Row := ⟨0,0,0,-20050583535,0,0,0⟩
private def w1330 : Row := ⟨0,0,0,-87642497890,0,0,0⟩
private def w1335 : Row := ⟨0,0,0,2892398498,0,0,0⟩
private def w1336 : Row := ⟨0,0,0,-3315734552,0,0,0⟩
private def w1338 : Row := ⟨0,0,0,-61810256990,0,0,0⟩
private def w1342 : Row := ⟨0,0,0,9525082148,0,0,0⟩
private def w1345 : Row := ⟨0,0,0,17022755739,0,0,0⟩
private def w1347 : Row := ⟨0,0,0,-24148827560,0,0,0⟩
private def w1348 : Row := ⟨0,0,0,-49313935730,0,0,0⟩
private def w1377 : Row := ⟨-3480526434,30496275107,0,-6718037647,0,0,0⟩
private def w1378 : Row := ⟨0,0,0,-6303985455,0,0,0⟩
private def w1380 : Row := ⟨0,0,0,-5292808846,0,0,0⟩
private def w1381 : Row := ⟨0,0,0,-4878756653,0,0,0⟩
private def w1383 : Row := ⟨0,0,0,-8761768093,0,0,0⟩
private def w1384 : Row := ⟨0,0,0,-8347715901,0,0,0⟩
private def w1395 : Row := ⟨0,0,0,-6718037647,0,0,0⟩
private def w1396 : Row := ⟨3237511214,38026511574,0,-6303985455,0,0,0⟩
private def w1398 : Row := ⟨0,0,0,-6056089343,0,0,0⟩
private def w1399 : Row := ⟨0,0,0,-5642037151,0,0,0⟩
private def w1401 : Row := ⟨0,0,0,-7998487596,0,0,0⟩
private def w1402 : Row := ⟨0,0,0,-7584435403,0,0,0⟩
private def w1431 : Row := ⟨0,0,0,67616524246,0,0,0⟩
private def w1433 : Row := ⟨0,0,0,-10602514907,0,0,0⟩
private def w1436 : Row := ⟨0,0,0,-44113449237,0,0,0⟩
private def w1439 : Row := ⟨0,0,0,-133692534619,0,0,0⟩
private def w1440 : Row := ⟨0,0,0,61254189622,0,0,0⟩
private def w1441 : Row := ⟨0,0,0,24792072201,0,0,0⟩
private def w1442 : Row := ⟨0,0,0,-68912936964,0,0,0⟩
private def w1444 : Row := ⟨0,0,0,15021236287,0,0,0⟩
private def w1446 : Row := ⟨0,0,0,15101510136,0,0,0⟩
private def w1448 : Row := ⟨0,0,0,-73304070822,0,0,0⟩
private def w1485 : Row := ⟨-3505241024,29658407023,0,2724477156,0,0,0⟩
private def w1488 : Row := ⟨0,0,0,1749219466,0,0,0⟩
private def w1489 : Row := ⟨0,0,0,2168239205,0,0,0⟩
private def w1490 : Row := ⟨0,0,0,-31832285808,0,0,0⟩
private def w1491 : Row := ⟨0,0,0,5789113311,0,0,0⟩
private def w1493 : Row := ⟨0,0,0,-22344123052,0,0,0⟩
private def w1494 : Row := ⟨0,0,0,-5457966860,0,0,0⟩
private def w1495 : Row := ⟨0,0,0,-22031901576,2742938868,0,0⟩
private def w1496 : Row := ⟨-45571818161,-52041749625,0,-92658886852,0,0,0⟩
private def w1498 : Row := ⟨0,0,0,-16799026216,0,0,0⟩
private def w1499 : Row := ⟨0,0,0,52726771356,0,0,0⟩
private def w1500 : Row := ⟨0,0,0,-7125615122,0,0,0⟩
private def w1502 : Row := ⟨0,0,0,-173498370229,0,0,0⟩
private def w1504 : Row := ⟨-2565281022,76809896361,0,0,0,0,0⟩
private def w1511 : Row := ⟨0,0,0,-23912151027,0,0,0⟩
private def w1701 : Row := ⟨-14812374948,20445339671,0,0,0,0,0⟩
private def w1703 : Row := ⟨0,0,0,-763280498,0,0,0⟩
private def w1706 : Row := ⟨0,0,0,-763280498,0,0,0⟩
private def w1709 : Row := ⟨0,0,0,-1526560995,0,0,0⟩
private def w1710 : Row := ⟨-38756521924,54468704853,0,0,0,0,0⟩
private def w1711 : Row := ⟨-31795469056,43773474040,0,-763280498,0,0,0⟩
private def w1712 : Row := ⟨-17963188304,24775953036,0,0,0,0,0⟩
private def w1713 : Row := ⟨-16537959502,23800695346,0,0,0,0,0⟩
private def w1714 : Row := ⟨-28965323740,38856675259,0,-763280498,0,0,0⟩
private def w1716 : Row := ⟨0,0,0,-763280498,0,0,0⟩
private def w1718 : Row := ⟨0,0,0,-763280498,0,0,0⟩

private def part0 (code : Nat) : Row :=
  if code < 15 then (if code < 9 then (if code < 4 then (if code < 1 then (if code == 0 then w0 else default) else (if code < 2 then (if code == 1 then w1 else default) else (if code == 2 then w2 else default))) else (if code < 5 then (if code == 4 then w4 else default) else (if code < 8 then (if code == 5 then w5 else default) else (if code == 8 then w8 else default)))) else (if code < 12 then (if code < 10 then (if code == 9 then w9 else default) else (if code < 11 then (if code == 10 then w10 else default) else (if code == 11 then w11 else default))) else (if code < 13 then (if code == 12 then w12 else default) else (if code < 14 then (if code == 13 then w13 else default) else (if code == 14 then w14 else default))))) else (if code < 31 then (if code < 28 then (if code < 17 then (if code == 15 then w15 else default) else (if code < 27 then (if code == 17 then w17 else default) else (if code == 27 then w27 else default))) else (if code < 29 then (if code == 28 then w28 else default) else (if code < 30 then (if code == 29 then w29 else default) else (if code == 30 then w30 else default)))) else (if code < 34 then (if code < 32 then (if code == 31 then w31 else default) else (if code < 33 then (if code == 32 then w32 else default) else (if code == 33 then w33 else default))) else (if code < 35 then (if code == 34 then w34 else default) else (if code < 36 then (if code == 35 then w35 else default) else (if code == 36 then w36 else default)))))

private def part37 (code : Nat) : Row :=
  if code < 51 then (if code < 44 then (if code < 40 then (if code < 38 then (if code == 37 then w37 else default) else (if code < 39 then (if code == 38 then w38 else default) else (if code == 39 then w39 else default))) else (if code < 41 then (if code == 40 then w40 else default) else (if code < 42 then (if code == 41 then w41 else default) else (if code == 42 then w42 else default)))) else (if code < 47 then (if code < 45 then (if code == 44 then w44 else default) else (if code < 46 then (if code == 45 then w45 else default) else (if code == 46 then w46 else default))) else (if code < 48 then (if code == 47 then w47 else default) else (if code < 49 then (if code == 48 then w48 else default) else (if code == 49 then w49 else default))))) else (if code < 87 then (if code < 81 then (if code < 52 then (if code == 51 then w51 else default) else (if code < 53 then (if code == 52 then w52 else default) else (if code == 53 then w53 else default))) else (if code < 82 then (if code == 81 then w81 else default) else (if code < 83 then (if code == 82 then w82 else default) else (if code == 83 then w83 else default)))) else (if code < 99 then (if code < 88 then (if code == 87 then w87 else default) else (if code < 89 then (if code == 88 then w88 else default) else (if code == 89 then w89 else default))) else (if code < 100 then (if code == 99 then w99 else default) else (if code < 101 then (if code == 100 then w100 else default) else (if code == 101 then w101 else default)))))

private def part105 (code : Nat) : Row :=
  if code < 148 then (if code < 139 then (if code < 135 then (if code < 106 then (if code == 105 then w105 else default) else (if code < 107 then (if code == 106 then w106 else default) else (if code == 107 then w107 else default))) else (if code < 136 then (if code == 135 then w135 else default) else (if code < 137 then (if code == 136 then w136 else default) else (if code == 137 then w137 else default)))) else (if code < 144 then (if code < 140 then (if code == 139 then w139 else default) else (if code < 143 then (if code == 140 then w140 else default) else (if code == 143 then w143 else default))) else (if code < 145 then (if code == 144 then w144 else default) else (if code < 147 then (if code == 145 then w145 else default) else (if code == 147 then w147 else default))))) else (if code < 191 then (if code < 152 then (if code < 149 then (if code == 148 then w148 else default) else (if code < 150 then (if code == 149 then w149 else default) else (if code == 150 then w150 else default))) else (if code < 189 then (if code == 152 then w152 else default) else (if code < 190 then (if code == 189 then w189 else default) else (if code == 190 then w190 else default)))) else (if code < 198 then (if code < 195 then (if code == 191 then w191 else default) else (if code < 196 then (if code == 195 then w195 else default) else (if code == 196 then w196 else default))) else (if code < 199 then (if code == 198 then w198 else default) else (if code < 200 then (if code == 199 then w199 else default) else (if code == 200 then w200 else default)))))

private def part204 (code : Nat) : Row :=
  if code < 416 then (if code < 214 then (if code < 208 then (if code < 206 then (if code == 204 then w204 else default) else (if code < 207 then (if code == 206 then w206 else default) else (if code == 207 then w207 else default))) else (if code < 209 then (if code == 208 then w208 else default) else (if code < 213 then (if code == 209 then w209 else default) else (if code == 213 then w213 else default)))) else (if code < 407 then (if code < 215 then (if code == 214 then w214 else default) else (if code < 405 then (if code == 215 then w215 else default) else (if code == 405 then w405 else default))) else (if code < 413 then (if code == 407 then w407 else default) else (if code < 414 then (if code == 413 then w413 else default) else (if code == 414 then w414 else default))))) else (if code < 437 then (if code < 432 then (if code < 420 then (if code == 416 then w416 else default) else (if code < 422 then (if code == 420 then w420 else default) else (if code == 422 then w422 else default))) else (if code < 434 then (if code == 432 then w432 else default) else (if code < 436 then (if code == 434 then w434 else default) else (if code == 436 then w436 else default)))) else (if code < 442 then (if code < 440 then (if code == 437 then w437 else default) else (if code < 441 then (if code == 440 then w440 else default) else (if code == 441 then w441 else default))) else (if code < 443 then (if code == 442 then w442 else default) else (if code < 444 then (if code == 443 then w443 else default) else (if code == 444 then w444 else default)))))

private def part445 (code : Nat) : Row :=
  if code < 470 then (if code < 462 then (if code < 449 then (if code < 446 then (if code == 445 then w445 else default) else (if code < 447 then (if code == 446 then w446 else default) else (if code == 447 then w447 else default))) else (if code < 459 then (if code == 449 then w449 else default) else (if code < 461 then (if code == 459 then w459 else default) else (if code == 461 then w461 else default)))) else (if code < 466 then (if code < 464 then (if code == 462 then w462 else default) else (if code < 465 then (if code == 464 then w464 else default) else (if code == 465 then w465 else default))) else (if code < 467 then (if code == 466 then w466 else default) else (if code < 469 then (if code == 467 then w467 else default) else (if code == 469 then w469 else default))))) else (if code < 480 then (if code < 477 then (if code < 473 then (if code == 470 then w470 else default) else (if code < 474 then (if code == 473 then w473 else default) else (if code == 474 then w474 else default))) else (if code < 478 then (if code == 477 then w477 else default) else (if code < 479 then (if code == 478 then w478 else default) else (if code == 479 then w479 else default)))) else (if code < 514 then (if code < 485 then (if code == 480 then w480 else default) else (if code < 513 then (if code == 485 then w485 else default) else (if code == 513 then w513 else default))) else (if code < 515 then (if code == 514 then w514 else default) else (if code < 516 then (if code == 515 then w515 else default) else (if code == 516 then w516 else default)))))

private def part517 (code : Nat) : Row :=
  if code < 539 then (if code < 532 then (if code < 520 then (if code < 518 then (if code == 517 then w517 else default) else (if code < 519 then (if code == 518 then w518 else default) else (if code == 519 then w519 else default))) else (if code < 521 then (if code == 520 then w520 else default) else (if code < 531 then (if code == 521 then w521 else default) else (if code == 531 then w531 else default)))) else (if code < 535 then (if code < 533 then (if code == 532 then w532 else default) else (if code < 534 then (if code == 533 then w533 else default) else (if code == 534 then w534 else default))) else (if code < 537 then (if code == 535 then w535 else default) else (if code < 538 then (if code == 537 then w537 else default) else (if code == 538 then w538 else default))))) else (if code < 576 then (if code < 569 then (if code < 567 then (if code == 539 then w539 else default) else (if code < 568 then (if code == 567 then w567 else default) else (if code == 568 then w568 else default))) else (if code < 572 then (if code == 569 then w569 else default) else (if code < 575 then (if code == 572 then w572 else default) else (if code == 575 then w575 else default)))) else (if code < 579 then (if code < 577 then (if code == 576 then w576 else default) else (if code < 578 then (if code == 577 then w577 else default) else (if code == 578 then w578 else default))) else (if code < 580 then (if code == 579 then w579 else default) else (if code < 581 then (if code == 580 then w580 else default) else (if code == 581 then w581 else default)))))

private def part582 (code : Nat) : Row :=
  if code < 632 then (if code < 625 then (if code < 622 then (if code < 584 then (if code == 582 then w582 else default) else (if code < 621 then (if code == 584 then w584 else default) else (if code == 621 then w621 else default))) else (if code < 623 then (if code == 622 then w622 else default) else (if code < 624 then (if code == 623 then w623 else default) else (if code == 624 then w624 else default)))) else (if code < 629 then (if code < 626 then (if code == 625 then w625 else default) else (if code < 628 then (if code == 626 then w626 else default) else (if code == 628 then w628 else default))) else (if code < 630 then (if code == 629 then w629 else default) else (if code < 631 then (if code == 630 then w630 else default) else (if code == 631 then w631 else default))))) else (if code < 640 then (if code < 635 then (if code < 633 then (if code == 632 then w632 else default) else (if code < 634 then (if code == 633 then w633 else default) else (if code == 634 then w634 else default))) else (if code < 636 then (if code == 635 then w635 else default) else (if code < 638 then (if code == 636 then w636 else default) else (if code == 638 then w638 else default)))) else (if code < 647 then (if code < 641 then (if code == 640 then w640 else default) else (if code < 642 then (if code == 641 then w641 else default) else (if code == 642 then w642 else default))) else (if code < 837 then (if code == 647 then w647 else default) else (if code < 838 then (if code == 837 then w837 else default) else (if code == 838 then w838 else default)))))

private def part839 (code : Nat) : Row :=
  if code < 1297 then (if code < 848 then (if code < 845 then (if code < 841 then (if code == 839 then w839 else default) else (if code < 842 then (if code == 841 then w841 else default) else (if code == 842 then w842 else default))) else (if code < 846 then (if code == 845 then w845 else default) else (if code < 847 then (if code == 846 then w846 else default) else (if code == 847 then w847 else default)))) else (if code < 851 then (if code < 849 then (if code == 848 then w848 else default) else (if code < 850 then (if code == 849 then w849 else default) else (if code == 850 then w850 else default))) else (if code < 852 then (if code == 851 then w851 else default) else (if code < 854 then (if code == 852 then w852 else default) else (if code == 854 then w854 else default))))) else (if code < 1323 then (if code < 1306 then (if code < 1300 then (if code == 1297 then w1297 else default) else (if code < 1305 then (if code == 1300 then w1300 else default) else (if code == 1305 then w1305 else default))) else (if code < 1308 then (if code == 1306 then w1306 else default) else (if code < 1309 then (if code == 1308 then w1308 else default) else (if code == 1309 then w1309 else default)))) else (if code < 1327 then (if code < 1324 then (if code == 1323 then w1323 else default) else (if code < 1326 then (if code == 1324 then w1324 else default) else (if code == 1326 then w1326 else default))) else (if code < 1329 then (if code == 1327 then w1327 else default) else (if code < 1330 then (if code == 1329 then w1329 else default) else (if code == 1330 then w1330 else default)))))

private def part1335 (code : Nat) : Row :=
  if code < 1384 then (if code < 1348 then (if code < 1342 then (if code < 1336 then (if code == 1335 then w1335 else default) else (if code < 1338 then (if code == 1336 then w1336 else default) else (if code == 1338 then w1338 else default))) else (if code < 1345 then (if code == 1342 then w1342 else default) else (if code < 1347 then (if code == 1345 then w1345 else default) else (if code == 1347 then w1347 else default)))) else (if code < 1380 then (if code < 1377 then (if code == 1348 then w1348 else default) else (if code < 1378 then (if code == 1377 then w1377 else default) else (if code == 1378 then w1378 else default))) else (if code < 1381 then (if code == 1380 then w1380 else default) else (if code < 1383 then (if code == 1381 then w1381 else default) else (if code == 1383 then w1383 else default))))) else (if code < 1402 then (if code < 1398 then (if code < 1395 then (if code == 1384 then w1384 else default) else (if code < 1396 then (if code == 1395 then w1395 else default) else (if code == 1396 then w1396 else default))) else (if code < 1399 then (if code == 1398 then w1398 else default) else (if code < 1401 then (if code == 1399 then w1399 else default) else (if code == 1401 then w1401 else default)))) else (if code < 1436 then (if code < 1431 then (if code == 1402 then w1402 else default) else (if code < 1433 then (if code == 1431 then w1431 else default) else (if code == 1433 then w1433 else default))) else (if code < 1439 then (if code == 1436 then w1436 else default) else (if code < 1440 then (if code == 1439 then w1439 else default) else (if code == 1440 then w1440 else default)))))

private def part1441 (code : Nat) : Row :=
  if code < 1495 then (if code < 1488 then (if code < 1446 then (if code < 1442 then (if code == 1441 then w1441 else default) else (if code < 1444 then (if code == 1442 then w1442 else default) else (if code == 1444 then w1444 else default))) else (if code < 1448 then (if code == 1446 then w1446 else default) else (if code < 1485 then (if code == 1448 then w1448 else default) else (if code == 1485 then w1485 else default)))) else (if code < 1491 then (if code < 1489 then (if code == 1488 then w1488 else default) else (if code < 1490 then (if code == 1489 then w1489 else default) else (if code == 1490 then w1490 else default))) else (if code < 1493 then (if code == 1491 then w1491 else default) else (if code < 1494 then (if code == 1493 then w1493 else default) else (if code == 1494 then w1494 else default))))) else (if code < 1504 then (if code < 1499 then (if code < 1496 then (if code == 1495 then w1495 else default) else (if code < 1498 then (if code == 1496 then w1496 else default) else (if code == 1498 then w1498 else default))) else (if code < 1500 then (if code == 1499 then w1499 else default) else (if code < 1502 then (if code == 1500 then w1500 else default) else (if code == 1502 then w1502 else default)))) else (if code < 1703 then (if code < 1511 then (if code == 1504 then w1504 else default) else (if code < 1701 then (if code == 1511 then w1511 else default) else (if code == 1701 then w1701 else default))) else (if code < 1706 then (if code == 1703 then w1703 else default) else (if code < 1709 then (if code == 1706 then w1706 else default) else (if code == 1709 then w1709 else default)))))

private def part1710 (code : Nat) : Row :=
  if code < 1713 then (if code < 1711 then (if code == 1710 then w1710 else default) else (if code < 1712 then (if code == 1711 then w1711 else default) else (if code == 1712 then w1712 else default))) else (if code < 1716 then (if code < 1714 then (if code == 1713 then w1713 else default) else (if code == 1714 then w1714 else default)) else (if code < 1718 then (if code == 1716 then w1716 else default) else (if code == 1718 then w1718 else default)))

def weights (code : Nat) : Row :=
  if code < 517 then (if code < 105 then (if code < 37 then (part0 code) else (part37 code)) else (if code < 204 then (part105 code) else (if code < 445 then (part204 code) else (part445 code)))) else (if code < 1335 then (if code < 582 then (part517 code) else (if code < 839 then (part582 code) else (part839 code))) else (if code < 1441 then (part1335 code) else (if code < 1710 then (part1441 code) else (part1710 code))))

end CH.CompromiseGeneric.Cases.n54_d18_h22_rpooled
