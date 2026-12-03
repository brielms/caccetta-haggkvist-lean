import checkpoints.compromise_generic_20261201.cg_MomentScore

namespace CH.CompromiseGeneric.Cases.n42_d14_h16_rpooled
open BudgetTable Four

def shape : Shape := ⟨14,16,11,11,false⟩

private def w0 : Row := ⟨57934908884,204448446853,0,-314796550501,14153807647,92945884915,0⟩
private def w1 : Row := ⟨0,0,0,-266774399264,0,0,0⟩
private def w2 : Row := ⟨0,0,0,-52963564864,0,171371884021,0⟩
private def w4 : Row := ⟨0,0,0,-521488818584,2074232821,7348972880,0⟩
private def w5 : Row := ⟨0,0,0,-389412449951,0,0,0⟩
private def w8 : Row := ⟨0,0,0,-405108345938,46981090089,124725853255,0⟩
private def w9 : Row := ⟨0,0,0,-29744001663,0,16016594787,0⟩
private def w10 : Row := ⟨0,88073226697,0,138947189027,0,0,0⟩
private def w11 : Row := ⟨77468900639,-6012626882,0,166769396391,0,7782791347,0⟩
private def w12 : Row := ⟨0,110553923243,0,-103889533308,0,0,0⟩
private def w13 : Row := ⟨-209460230596,0,0,116571947895,0,0,0⟩
private def w14 : Row := ⟨0,0,0,0,0,32147700228,0⟩
private def w15 : Row := ⟨0,0,0,-163648352910,0,61957699584,0⟩
private def w17 : Row := ⟨0,0,0,-333061752780,0,0,0⟩
private def w27 : Row := ⟨64716555468,152365781613,0,-129885232300,0,0,0⟩
private def w28 : Row := ⟨-11904975422,25759247860,0,10247061521,33740173996,0,0⟩
private def w29 : Row := ⟨0,0,0,0,0,1444137970,0⟩
private def w30 : Row := ⟨0,0,0,-231948695517,0,43502005892,0⟩
private def w31 : Row := ⟨241283770555,257778625582,0,-52868442278,0,0,0⟩
private def w32 : Row := ⟨0,0,0,-89095214,0,106842716642,0⟩
private def w33 : Row := ⟨0,0,0,-215577969562,0,26254889662,0⟩
private def w34 : Row := ⟨42472565136,3849754200,0,-158115551449,0,0,0⟩
private def w35 : Row := ⟨0,0,0,-235216153569,0,0,0⟩
private def w36 : Row := ⟨214529255207,268023689989,0,-18613104953,0,0,0⟩
private def w37 : Row := ⟨-174137526427,-20107766672,0,-17212764838,0,0,0⟩
private def w38 : Row := ⟨0,0,0,-322447059928,0,0,0⟩
private def w39 : Row := ⟨91942131135,0,0,27107051755,0,0,0⟩
private def w40 : Row := ⟨0,41480369346,0,-21118424927,0,0,0⟩
private def w41 : Row := ⟨0,0,0,-75998235040,0,0,0⟩
private def w42 : Row := ⟨0,0,0,-107462169483,0,0,0⟩
private def w44 : Row := ⟨0,0,0,-324279934036,0,0,0⟩
private def w45 : Row := ⟨0,159644061862,0,-13382308068,3389886804,90027856588,0⟩
private def w47 : Row := ⟨0,0,0,-11273707524,0,0,0⟩
private def w48 : Row := ⟨20553776814,80740038824,0,-35138710256,9329220541,80290245440,0⟩
private def w49 : Row := ⟨0,170170421140,0,-6619143616,0,0,0⟩
private def w51 : Row := ⟨-217534186137,233350344594,0,-266620908515,0,204218037612,0⟩
private def w52 : Row := ⟨-440404178108,63031287286,0,0,46861059031,30524902277,0⟩
private def w53 : Row := ⟨0,0,0,-233191658960,0,115319074357,0⟩
private def w81 : Row := ⟨24500090928,74315597162,0,-80754871880,0,0,0⟩
private def w82 : Row := ⟨0,149369069961,0,-24063546166,0,0,0⟩
private def w83 : Row := ⟨0,0,0,-103684271352,0,3634344953,0⟩
private def w87 : Row := ⟨0,0,0,-115010669367,0,5424679706,0⟩
private def w88 : Row := ⟨25069031109,6024704624,0,-137700034187,0,0,0⟩
private def w89 : Row := ⟨0,0,0,-196374756642,0,0,0⟩
private def w99 : Row := ⟨34657605906,70303111475,0,-10876720576,0,83608439,0⟩
private def w100 : Row := ⟨-6147691786,223067721536,0,0,0,0,0⟩
private def w101 : Row := ⟨0,0,0,-87587255719,0,0,0⟩
private def w105 : Row := ⟨2267667596,6927618039,0,-11937158421,0,4825101988,0⟩
private def w106 : Row := ⟨0,0,0,-7842584265,0,0,0⟩
private def w107 : Row := ⟨0,0,0,-120582740286,0,0,0⟩
private def w135 : Row := ⟨0,0,0,-215120940513,105396969547,0,0⟩
private def w136 : Row := ⟨-74634378518,78188794003,0,-179194520398,0,38907886297,0⟩
private def w137 : Row := ⟨0,34306262216,0,-285058572615,0,13291523000,0⟩
private def w139 : Row := ⟨0,0,0,-67605689661,0,13726215653,0⟩
private def w140 : Row := ⟨0,74447204496,0,-264471878632,0,2232950298,0⟩
private def w143 : Row := ⟨0,0,0,0,0,65613977201,0⟩
private def w144 : Row := ⟨0,0,0,0,21235454201,0,0⟩
private def w145 : Row := ⟨0,77463218767,0,-69803242193,0,0,0⟩
private def w146 : Row := ⟨0,-22442169553,0,-149677513134,0,13410817540,0⟩
private def w147 : Row := ⟨23606280317,135260701733,0,-105968427899,0,21241148821,0⟩
private def w148 : Row := ⟨83200308307,-12616091779,0,0,0,0,0⟩
private def w149 : Row := ⟨187331403122,405585196550,0,-237162842974,102321815614,0,0⟩
private def w150 : Row := ⟨116185054339,117632870260,0,-175399828429,192301748153,38570404480,0⟩
private def w152 : Row := ⟨0,38508788656,0,0,120483937708,0,0⟩
private def w189 : Row := ⟨-4486468540,65001279556,0,-148194777424,0,0,0⟩
private def w190 : Row := ⟨3753128282,232364868022,0,-239055914432,0,7634493047,0⟩
private def w191 : Row := ⟨0,147582825046,0,-237248873939,0,0,0⟩
private def w195 : Row := ⟨-27781383779,18125729595,0,-66009701008,0,0,0⟩
private def w196 : Row := ⟨9461709792,0,0,-86650181750,0,0,0⟩
private def w197 : Row := ⟨0,160280596911,0,-203177306519,0,0,0⟩
private def w198 : Row := ⟨-133661507634,55818121203,0,12468191859,45363777760,0,0⟩
private def w199 : Row := ⟨-63000525183,16853610308,0,-105289532715,0,0,0⟩
private def w200 : Row := ⟨0,44471357723,0,-330831127817,0,57756453493,0⟩
private def w204 : Row := ⟨59549617441,-89044969896,0,-171842643663,0,0,0⟩
private def w206 : Row := ⟨39761368222,-70200490870,0,-154297242820,0,0,0⟩
private def w207 : Row := ⟨-77417392769,363252399257,0,-323177560270,0,69364796186,0⟩
private def w208 : Row := ⟨0,407568919572,0,-435938790335,50335894757,44916059388,0⟩
private def w209 : Row := ⟨0,194549264239,0,-300535748515,8432175009,16903469299,0⟩
private def w213 : Row := ⟨-24535907483,44943812142,0,-224110692052,0,27617968981,0⟩
private def w214 : Row := ⟨0,130405534872,0,-302796027926,23387858437,57054463101,0⟩
private def w215 : Row := ⟨52668581252,184314344262,0,-380893754785,0,74025670240,0⟩
private def w405 : Row := ⟨0,0,0,-63079250924,0,0,0⟩
private def w407 : Row := ⟨0,101048014760,0,-143996444901,4726649669,7834594910,0⟩
private def w413 : Row := ⟨0,0,0,-226009270657,2723136343,11253766909,0⟩
private def w414 : Row := ⟨-32053959940,0,0,0,0,2879383809,0⟩
private def w416 : Row := ⟨0,0,0,-13546937898,0,0,0⟩
private def w420 : Row := ⟨0,36684094410,0,-88694144804,0,0,0⟩
private def w422 : Row := ⟨22642498757,47078700520,0,-91265798069,0,0,0⟩
private def w432 : Row := ⟨0,0,0,37478958793,0,0,0⟩
private def w433 : Row := ⟨0,0,0,1662126397,0,0,0⟩
private def w434 : Row := ⟨0,0,0,-36099577853,0,0,0⟩
private def w436 : Row := ⟨0,0,0,63116378223,0,0,0⟩
private def w437 : Row := ⟨0,0,0,-20177007733,0,0,0⟩
private def w440 : Row := ⟨0,0,0,-74902551645,0,0,0⟩
private def w441 : Row := ⟨0,0,0,78966421530,0,0,0⟩
private def w442 : Row := ⟨0,0,0,32904712318,0,0,0⟩
private def w443 : Row := ⟨0,0,0,-74187237046,0,0,0⟩
private def w444 : Row := ⟨0,0,0,0,2335887832,0,0⟩
private def w445 : Row := ⟨0,0,0,-55349721557,32890769364,0,0⟩
private def w446 : Row := ⟨0,0,0,-186597473562,119099373090,0,0⟩
private def w447 : Row := ⟨0,0,0,-20897474278,0,0,0⟩
private def w449 : Row := ⟨0,0,0,-135340858616,0,0,0⟩
private def w459 : Row := ⟨0,16536543483,0,-112274776821,0,0,0⟩
private def w461 : Row := ⟨0,0,0,-239868750128,0,0,0⟩
private def w462 : Row := ⟨0,0,0,-23747603700,0,0,0⟩
private def w463 : Row := ⟨0,0,0,0,51260349445,0,0⟩
private def w464 : Row := ⟨0,0,0,-235731427458,0,0,0⟩
private def w465 : Row := ⟨0,0,0,-41341198315,74774346983,0,0⟩
private def w467 : Row := ⟨0,0,0,-237427587136,1266122713,0,0⟩
private def w468 : Row := ⟨0,0,0,5018448444,0,0,0⟩
private def w469 : Row := ⟨0,0,0,37501938881,0,0,0⟩
private def w470 : Row := ⟨0,-27647789501,0,-3931634774,0,0,0⟩
private def w474 : Row := ⟨0,0,0,19208838929,0,0,0⟩
private def w476 : Row := ⟨0,0,0,-16199782876,6302186568,0,0⟩
private def w477 : Row := ⟨0,0,0,-60513715003,2778810501,0,0⟩
private def w479 : Row := ⟨0,0,0,-46851091239,0,0,0⟩
private def w483 : Row := ⟨0,0,0,-102308183975,0,0,0⟩
private def w484 : Row := ⟨0,0,0,-12834229286,0,0,0⟩
private def w513 : Row := ⟨0,0,0,17184729152,0,0,0⟩
private def w514 : Row := ⟨0,0,0,35241434995,0,0,0⟩
private def w515 : Row := ⟨0,0,0,-74804883682,0,0,0⟩
private def w516 : Row := ⟨0,0,0,-9338061976,21921112294,0,0⟩
private def w517 : Row := ⟨0,0,0,168659795138,0,0,0⟩
private def w518 : Row := ⟨0,0,0,-120271239447,0,0,0⟩
private def w519 : Row := ⟨0,0,0,-143759303688,0,0,0⟩
private def w520 : Row := ⟨0,0,0,-123472297017,0,0,0⟩
private def w521 : Row := ⟨0,0,0,-191075936370,0,0,0⟩
private def w531 : Row := ⟨0,0,0,33687549020,92485024554,0,0⟩
private def w532 : Row := ⟨0,0,0,19151257448,0,0,0⟩
private def w533 : Row := ⟨0,0,0,-49868489910,0,0,0⟩
private def w535 : Row := ⟨0,0,0,9752451333,0,0,0⟩
private def w537 : Row := ⟨0,0,0,-81635724876,0,0,0⟩
private def w538 : Row := ⟨0,0,0,-83955240532,0,0,0⟩
private def w539 : Row := ⟨0,0,0,-129958237676,0,0,0⟩
private def w567 : Row := ⟨110067383248,106912893344,0,0,104100631345,0,0⟩
private def w568 : Row := ⟨0,0,0,-50827577754,170779956060,0,0⟩
private def w569 : Row := ⟨0,0,0,-89413856074,305526675530,0,0⟩
private def w571 : Row := ⟨0,0,0,0,321401211498,0,0⟩
private def w572 : Row := ⟨0,0,0,-265833195804,0,0,0⟩
private def w575 : Row := ⟨0,0,0,-48436311905,146381392834,0,0⟩
private def w576 : Row := ⟨-39911727545,174220961638,0,38006113141,0,0,0⟩
private def w577 : Row := ⟨-121489219836,-78071047582,0,-45444628005,0,0,0⟩
private def w578 : Row := ⟨0,4498813804,0,-52060521409,0,0,0⟩
private def w579 : Row := ⟨95950980016,265655949052,0,-54158632216,0,0,0⟩
private def w580 : Row := ⟨160660566624,67197991916,0,0,0,0,0⟩
private def w581 : Row := ⟨0,0,0,37943163816,106298788342,0,0⟩
private def w582 : Row := ⟨0,0,0,-162530161635,0,0,0⟩
private def w584 : Row := ⟨0,0,0,12355035429,0,0,0⟩
private def w621 : Row := ⟨-65997408147,75541669370,0,21799066144,0,0,0⟩
private def w622 : Row := ⟨-35709445177,0,0,94217538757,0,0,0⟩
private def w623 : Row := ⟨0,0,0,0,154910676308,0,0⟩
private def w624 : Row := ⟨0,0,0,-19763665651,0,0,0⟩
private def w625 : Row := ⟨65984801746,0,0,62876678883,0,0,0⟩
private def w626 : Row := ⟨0,0,0,-110967562601,0,0,0⟩
private def w627 : Row := ⟨0,0,0,-58213209443,0,0,0⟩
private def w628 : Row := ⟨-167412213549,0,0,-67293122470,3738458980,0,0⟩
private def w629 : Row := ⟨0,0,0,-71596393506,193435507378,0,0⟩
private def w630 : Row := ⟨-2629119195,148012710983,0,-17769606005,0,0,0⟩
private def w631 : Row := ⟨0,31197249726,0,-67192810932,0,0,0⟩
private def w632 : Row := ⟨0,0,0,-274932177664,0,0,0⟩
private def w633 : Row := ⟨0,88947667447,0,38989396955,0,0,0⟩
private def w634 : Row := ⟨-84049074439,0,0,-14653708881,0,0,0⟩
private def w635 : Row := ⟨0,0,0,-116692129945,37741057857,0,0⟩
private def w636 : Row := ⟨0,0,0,-69914460019,0,0,0⟩
private def w638 : Row := ⟨0,0,0,-285404626369,0,0,0⟩
private def w639 : Row := ⟨0,145587239458,0,4388771304,179098761733,0,0⟩
private def w640 : Row := ⟨0,175451335452,0,0,216296478992,0,0⟩
private def w641 : Row := ⟨0,0,0,47403588514,481229838021,0,0⟩
private def w642 : Row := ⟨-93808296664,65218683909,0,-126944855706,0,0,0⟩
private def w643 : Row := ⟨-54069958717,-15701886873,0,-225798831495,0,0,0⟩
private def w645 : Row := ⟨0,48882448611,0,-36639539794,162879489503,0,0⟩
private def w646 : Row := ⟨0,40225020355,0,0,260347824730,0,0⟩
private def w647 : Row := ⟨0,0,0,0,453462826474,0,0⟩
private def w837 : Row := ⟨0,0,0,0,6670894351,0,0⟩
private def w838 : Row := ⟨-172072068023,2975103423,0,89989496959,34431395959,0,0⟩
private def w839 : Row := ⟨-88335800286,143748110484,0,-3065902797,8344162818,0,0⟩
private def w841 : Row := ⟨0,0,0,157533184264,0,0,0⟩
private def w842 : Row := ⟨-89979653811,71083086935,0,-111043019220,0,0,0⟩
private def w845 : Row := ⟨0,0,0,-133854882467,0,0,0⟩
private def w846 : Row := ⟨-79346036143,91720590016,0,48956091238,0,0,0⟩
private def w847 : Row := ⟨-31427545859,-32877317073,0,28354615905,0,0,0⟩
private def w848 : Row := ⟨-135021860569,48776994610,0,-11770573580,0,0,0⟩
private def w849 : Row := ⟨-206785977067,246261154179,0,-50720924658,0,0,0⟩
private def w850 : Row := ⟨0,23182498668,0,-50615370417,0,0,0⟩
private def w851 : Row := ⟨-61036883837,65986104946,0,96923136,0,0,0⟩
private def w852 : Row := ⟨-51986647631,204243540780,0,-92286504130,0,0,0⟩
private def w854 : Row := ⟨-57741597588,153131109200,0,-58813131846,0,0,0⟩
private def w1297 : Row := ⟨0,0,0,25139197096,0,0,0⟩
private def w1300 : Row := ⟨0,0,0,12449345926,0,0,0⟩
private def w1305 : Row := ⟨0,0,0,-17029196717,0,0,0⟩
private def w1306 : Row := ⟨0,0,0,-84450474233,0,0,0⟩
private def w1309 : Row := ⟨0,0,0,-63302155777,0,0,0⟩
private def w1323 : Row := ⟨0,0,0,45542758927,0,0,0⟩
private def w1324 : Row := ⟨0,0,0,107284313742,0,0,0⟩
private def w1326 : Row := ⟨0,0,0,73324927476,0,0,0⟩
private def w1327 : Row := ⟨0,0,0,7126263955,0,0,0⟩
private def w1329 : Row := ⟨0,0,0,-88890826304,0,0,0⟩
private def w1330 : Row := ⟨0,0,0,-148661085195,0,0,0⟩
private def w1333 : Row := ⟨0,0,0,-27163619454,0,0,0⟩
private def w1335 : Row := ⟨0,0,0,-1834017904,0,0,0⟩
private def w1336 : Row := ⟨0,0,0,-54366106347,0,0,0⟩
private def w1338 : Row := ⟨0,0,0,-122382519215,0,0,0⟩
private def w1341 : Row := ⟨0,0,0,74817767692,0,0,0⟩
private def w1342 : Row := ⟨0,0,0,121535613720,0,0,0⟩
private def w1345 : Row := ⟨0,0,0,43671998849,0,0,0⟩
private def w1347 : Row := ⟨0,0,0,-179646896997,0,0,0⟩
private def w1348 : Row := ⟨0,0,0,-160365802050,0,0,0⟩
private def w1377 : Row := ⟨-5163088860,32483508713,0,-30862940184,0,0,0⟩
private def w1378 : Row := ⟨0,0,0,-19599444401,0,0,0⟩
private def w1380 : Row := ⟨0,0,0,-21382638544,0,0,0⟩
private def w1381 : Row := ⟨0,0,0,-10179847074,0,0,0⟩
private def w1383 : Row := ⟨0,0,0,-45801787313,0,0,0⟩
private def w1384 : Row := ⟨0,0,0,-25623360494,0,0,0⟩
private def w1395 : Row := ⟨0,0,0,-31808849424,0,0,0⟩
private def w1396 : Row := ⟨8364413571,75078554079,0,-15847934042,0,0,0⟩
private def w1398 : Row := ⟨0,0,0,-29492323671,0,0,0⟩
private def w1399 : Row := ⟨0,0,0,-14201366561,0,0,0⟩
private def w1401 : Row := ⟨0,0,0,-41027838984,0,0,0⟩
private def w1402 : Row := ⟨0,0,0,-16535376754,0,0,0⟩
private def w1431 : Row := ⟨0,0,0,112316979435,0,0,0⟩
private def w1432 : Row := ⟨0,0,0,40474481184,0,0,0⟩
private def w1433 : Row := ⟨0,0,0,-37532256795,0,0,0⟩
private def w1435 : Row := ⟨0,0,0,92312672013,0,0,0⟩
private def w1436 : Row := ⟨0,0,0,-102419842155,0,0,0⟩
private def w1439 : Row := ⟨0,0,0,-53246912392,0,0,0⟩
private def w1440 : Row := ⟨0,0,0,117303870325,0,0,0⟩
private def w1441 : Row := ⟨0,0,0,153425282283,0,0,0⟩
private def w1442 : Row := ⟨0,0,0,-175880082397,0,0,0⟩
private def w1445 : Row := ⟨0,0,0,-64188504782,0,0,0⟩
private def w1446 : Row := ⟨0,0,0,-85358352808,0,0,0⟩
private def w1485 : Row := ⟨-37634866516,87008251716,0,28351300813,0,0,0⟩
private def w1486 : Row := ⟨0,0,0,14741135295,0,0,0⟩
private def w1488 : Row := ⟨0,0,0,27915180760,0,0,0⟩
private def w1489 : Row := ⟨0,0,0,49278397119,0,0,0⟩
private def w1490 : Row := ⟨0,0,0,-26206093575,0,0,0⟩
private def w1491 : Row := ⟨0,0,0,37410311690,0,0,0⟩
private def w1492 : Row := ⟨0,0,0,-8199122781,0,0,0⟩
private def w1493 : Row := ⟨0,0,0,-122009464358,0,0,0⟩
private def w1494 : Row := ⟨0,0,0,0,17539851550,0,0⟩
private def w1495 : Row := ⟨0,0,0,-57974692138,0,0,0⟩
private def w1496 : Row := ⟨-118784960913,-85142197161,0,-152457763113,0,0,0⟩
private def w1498 : Row := ⟨0,0,0,-30031252434,0,0,0⟩
private def w1499 : Row := ⟨0,0,0,120381818648,0,0,0⟩
private def w1502 : Row := ⟨0,0,0,-289799990858,0,0,0⟩
private def w1503 : Row := ⟨0,0,0,-19034568828,22242692662,0,0⟩
private def w1504 : Row := ⟨-55261314615,139325089373,0,-31210349032,0,0,0⟩
private def w1505 : Row := ⟨0,0,0,-106072452829,36435462064,0,0⟩
private def w1506 : Row := ⟨0,0,0,-10807881409,63096750922,0,0⟩
private def w1507 : Row := ⟨0,0,0,0,55906472809,0,0⟩
private def w1509 : Row := ⟨0,0,0,-13858774588,0,0,0⟩
private def w1510 : Row := ⟨0,0,0,-14265874283,27343427379,0,0⟩
private def w1511 : Row := ⟨0,0,0,-126159750927,0,0,0⟩
private def w1701 : Row := ⟨-31092802651,37691837874,0,-10113024730,0,0,0⟩
private def w1702 : Row := ⟨0,0,0,-8500564493,0,0,0⟩
private def w1703 : Row := ⟨0,0,0,-10761986757,0,0,0⟩
private def w1705 : Row := ⟨0,0,0,0,5917335779,0,0⟩
private def w1706 : Row := ⟨0,0,0,-13473842933,0,0,0⟩
private def w1709 : Row := ⟨0,0,0,-16347742571,0,0,0⟩
private def w1710 : Row := ⟨-66480856135,77941266750,0,0,0,0,0⟩
private def w1711 : Row := ⟨-27724034805,30759308260,0,-6559374124,0,0,0⟩
private def w1712 : Row := ⟨-24072051661,33000023737,0,0,0,0,0⟩
private def w1713 : Row := ⟨-17734336006,20766598630,0,-2090676376,0,0,0⟩
private def w1714 : Row := ⟨-10219563247,6662609072,0,-5698828786,0,0,0⟩
private def w1715 : Row := ⟨0,0,0,-349003025,0,0,0⟩
private def w1716 : Row := ⟨0,0,0,-11506198013,0,0,0⟩
private def w1718 : Row := ⟨0,0,0,-10768619312,0,0,0⟩

private def part0 (code : Nat) : Row :=
  if code < 15 then (if code < 9 then (if code < 4 then (if code < 1 then (if code == 0 then w0 else default) else (if code < 2 then (if code == 1 then w1 else default) else (if code == 2 then w2 else default))) else (if code < 5 then (if code == 4 then w4 else default) else (if code < 8 then (if code == 5 then w5 else default) else (if code == 8 then w8 else default)))) else (if code < 12 then (if code < 10 then (if code == 9 then w9 else default) else (if code < 11 then (if code == 10 then w10 else default) else (if code == 11 then w11 else default))) else (if code < 13 then (if code == 12 then w12 else default) else (if code < 14 then (if code == 13 then w13 else default) else (if code == 14 then w14 else default))))) else (if code < 31 then (if code < 28 then (if code < 17 then (if code == 15 then w15 else default) else (if code < 27 then (if code == 17 then w17 else default) else (if code == 27 then w27 else default))) else (if code < 29 then (if code == 28 then w28 else default) else (if code < 30 then (if code == 29 then w29 else default) else (if code == 30 then w30 else default)))) else (if code < 34 then (if code < 32 then (if code == 31 then w31 else default) else (if code < 33 then (if code == 32 then w32 else default) else (if code == 33 then w33 else default))) else (if code < 35 then (if code == 34 then w34 else default) else (if code < 36 then (if code == 35 then w35 else default) else (if code == 36 then w36 else default)))))

private def part37 (code : Nat) : Row :=
  if code < 52 then (if code < 44 then (if code < 40 then (if code < 38 then (if code == 37 then w37 else default) else (if code < 39 then (if code == 38 then w38 else default) else (if code == 39 then w39 else default))) else (if code < 41 then (if code == 40 then w40 else default) else (if code < 42 then (if code == 41 then w41 else default) else (if code == 42 then w42 else default)))) else (if code < 48 then (if code < 45 then (if code == 44 then w44 else default) else (if code < 47 then (if code == 45 then w45 else default) else (if code == 47 then w47 else default))) else (if code < 49 then (if code == 48 then w48 else default) else (if code < 51 then (if code == 49 then w49 else default) else (if code == 51 then w51 else default))))) else (if code < 88 then (if code < 82 then (if code < 53 then (if code == 52 then w52 else default) else (if code < 81 then (if code == 53 then w53 else default) else (if code == 81 then w81 else default))) else (if code < 83 then (if code == 82 then w82 else default) else (if code < 87 then (if code == 83 then w83 else default) else (if code == 87 then w87 else default)))) else (if code < 100 then (if code < 89 then (if code == 88 then w88 else default) else (if code < 99 then (if code == 89 then w89 else default) else (if code == 99 then w99 else default))) else (if code < 101 then (if code == 100 then w100 else default) else (if code < 105 then (if code == 101 then w101 else default) else (if code == 105 then w105 else default)))))

private def part106 (code : Nat) : Row :=
  if code < 148 then (if code < 140 then (if code < 136 then (if code < 107 then (if code == 106 then w106 else default) else (if code < 135 then (if code == 107 then w107 else default) else (if code == 135 then w135 else default))) else (if code < 137 then (if code == 136 then w136 else default) else (if code < 139 then (if code == 137 then w137 else default) else (if code == 139 then w139 else default)))) else (if code < 145 then (if code < 143 then (if code == 140 then w140 else default) else (if code < 144 then (if code == 143 then w143 else default) else (if code == 144 then w144 else default))) else (if code < 146 then (if code == 145 then w145 else default) else (if code < 147 then (if code == 146 then w146 else default) else (if code == 147 then w147 else default))))) else (if code < 191 then (if code < 152 then (if code < 149 then (if code == 148 then w148 else default) else (if code < 150 then (if code == 149 then w149 else default) else (if code == 150 then w150 else default))) else (if code < 189 then (if code == 152 then w152 else default) else (if code < 190 then (if code == 189 then w189 else default) else (if code == 190 then w190 else default)))) else (if code < 197 then (if code < 195 then (if code == 191 then w191 else default) else (if code < 196 then (if code == 195 then w195 else default) else (if code == 196 then w196 else default))) else (if code < 198 then (if code == 197 then w197 else default) else (if code < 199 then (if code == 198 then w198 else default) else (if code == 199 then w199 else default)))))

private def part200 (code : Nat) : Row :=
  if code < 414 then (if code < 213 then (if code < 207 then (if code < 204 then (if code == 200 then w200 else default) else (if code < 206 then (if code == 204 then w204 else default) else (if code == 206 then w206 else default))) else (if code < 208 then (if code == 207 then w207 else default) else (if code < 209 then (if code == 208 then w208 else default) else (if code == 209 then w209 else default)))) else (if code < 405 then (if code < 214 then (if code == 213 then w213 else default) else (if code < 215 then (if code == 214 then w214 else default) else (if code == 215 then w215 else default))) else (if code < 407 then (if code == 405 then w405 else default) else (if code < 413 then (if code == 407 then w407 else default) else (if code == 413 then w413 else default))))) else (if code < 434 then (if code < 422 then (if code < 416 then (if code == 414 then w414 else default) else (if code < 420 then (if code == 416 then w416 else default) else (if code == 420 then w420 else default))) else (if code < 432 then (if code == 422 then w422 else default) else (if code < 433 then (if code == 432 then w432 else default) else (if code == 433 then w433 else default)))) else (if code < 440 then (if code < 436 then (if code == 434 then w434 else default) else (if code < 437 then (if code == 436 then w436 else default) else (if code == 437 then w437 else default))) else (if code < 441 then (if code == 440 then w440 else default) else (if code < 442 then (if code == 441 then w441 else default) else (if code == 442 then w442 else default)))))

private def part443 (code : Nat) : Row :=
  if code < 467 then (if code < 459 then (if code < 446 then (if code < 444 then (if code == 443 then w443 else default) else (if code < 445 then (if code == 444 then w444 else default) else (if code == 445 then w445 else default))) else (if code < 447 then (if code == 446 then w446 else default) else (if code < 449 then (if code == 447 then w447 else default) else (if code == 449 then w449 else default)))) else (if code < 463 then (if code < 461 then (if code == 459 then w459 else default) else (if code < 462 then (if code == 461 then w461 else default) else (if code == 462 then w462 else default))) else (if code < 464 then (if code == 463 then w463 else default) else (if code < 465 then (if code == 464 then w464 else default) else (if code == 465 then w465 else default))))) else (if code < 477 then (if code < 470 then (if code < 468 then (if code == 467 then w467 else default) else (if code < 469 then (if code == 468 then w468 else default) else (if code == 469 then w469 else default))) else (if code < 474 then (if code == 470 then w470 else default) else (if code < 476 then (if code == 474 then w474 else default) else (if code == 476 then w476 else default)))) else (if code < 484 then (if code < 479 then (if code == 477 then w477 else default) else (if code < 483 then (if code == 479 then w479 else default) else (if code == 483 then w483 else default))) else (if code < 513 then (if code == 484 then w484 else default) else (if code < 514 then (if code == 513 then w513 else default) else (if code == 514 then w514 else default)))))

private def part515 (code : Nat) : Row :=
  if code < 538 then (if code < 521 then (if code < 518 then (if code < 516 then (if code == 515 then w515 else default) else (if code < 517 then (if code == 516 then w516 else default) else (if code == 517 then w517 else default))) else (if code < 519 then (if code == 518 then w518 else default) else (if code < 520 then (if code == 519 then w519 else default) else (if code == 520 then w520 else default)))) else (if code < 533 then (if code < 531 then (if code == 521 then w521 else default) else (if code < 532 then (if code == 531 then w531 else default) else (if code == 532 then w532 else default))) else (if code < 535 then (if code == 533 then w533 else default) else (if code < 537 then (if code == 535 then w535 else default) else (if code == 537 then w537 else default))))) else (if code < 572 then (if code < 568 then (if code < 539 then (if code == 538 then w538 else default) else (if code < 567 then (if code == 539 then w539 else default) else (if code == 567 then w567 else default))) else (if code < 569 then (if code == 568 then w568 else default) else (if code < 571 then (if code == 569 then w569 else default) else (if code == 571 then w571 else default)))) else (if code < 577 then (if code < 575 then (if code == 572 then w572 else default) else (if code < 576 then (if code == 575 then w575 else default) else (if code == 576 then w576 else default))) else (if code < 578 then (if code == 577 then w577 else default) else (if code < 579 then (if code == 578 then w578 else default) else (if code == 579 then w579 else default)))))

private def part580 (code : Nat) : Row :=
  if code < 629 then (if code < 623 then (if code < 584 then (if code < 581 then (if code == 580 then w580 else default) else (if code < 582 then (if code == 581 then w581 else default) else (if code == 582 then w582 else default))) else (if code < 621 then (if code == 584 then w584 else default) else (if code < 622 then (if code == 621 then w621 else default) else (if code == 622 then w622 else default)))) else (if code < 626 then (if code < 624 then (if code == 623 then w623 else default) else (if code < 625 then (if code == 624 then w624 else default) else (if code == 625 then w625 else default))) else (if code < 627 then (if code == 626 then w626 else default) else (if code < 628 then (if code == 627 then w627 else default) else (if code == 628 then w628 else default))))) else (if code < 635 then (if code < 632 then (if code < 630 then (if code == 629 then w629 else default) else (if code < 631 then (if code == 630 then w630 else default) else (if code == 631 then w631 else default))) else (if code < 633 then (if code == 632 then w632 else default) else (if code < 634 then (if code == 633 then w633 else default) else (if code == 634 then w634 else default)))) else (if code < 639 then (if code < 636 then (if code == 635 then w635 else default) else (if code < 638 then (if code == 636 then w636 else default) else (if code == 638 then w638 else default))) else (if code < 640 then (if code == 639 then w639 else default) else (if code < 641 then (if code == 640 then w640 else default) else (if code == 641 then w641 else default)))))

private def part642 (code : Nat) : Row :=
  if code < 847 then (if code < 838 then (if code < 646 then (if code < 643 then (if code == 642 then w642 else default) else (if code < 645 then (if code == 643 then w643 else default) else (if code == 645 then w645 else default))) else (if code < 647 then (if code == 646 then w646 else default) else (if code < 837 then (if code == 647 then w647 else default) else (if code == 837 then w837 else default)))) else (if code < 842 then (if code < 839 then (if code == 838 then w838 else default) else (if code < 841 then (if code == 839 then w839 else default) else (if code == 841 then w841 else default))) else (if code < 845 then (if code == 842 then w842 else default) else (if code < 846 then (if code == 845 then w845 else default) else (if code == 846 then w846 else default))))) else (if code < 854 then (if code < 850 then (if code < 848 then (if code == 847 then w847 else default) else (if code < 849 then (if code == 848 then w848 else default) else (if code == 849 then w849 else default))) else (if code < 851 then (if code == 850 then w850 else default) else (if code < 852 then (if code == 851 then w851 else default) else (if code == 852 then w852 else default)))) else (if code < 1305 then (if code < 1297 then (if code == 854 then w854 else default) else (if code < 1300 then (if code == 1297 then w1297 else default) else (if code == 1300 then w1300 else default))) else (if code < 1306 then (if code == 1305 then w1305 else default) else (if code < 1309 then (if code == 1306 then w1306 else default) else (if code == 1309 then w1309 else default)))))

private def part1323 (code : Nat) : Row :=
  if code < 1345 then (if code < 1333 then (if code < 1327 then (if code < 1324 then (if code == 1323 then w1323 else default) else (if code < 1326 then (if code == 1324 then w1324 else default) else (if code == 1326 then w1326 else default))) else (if code < 1329 then (if code == 1327 then w1327 else default) else (if code < 1330 then (if code == 1329 then w1329 else default) else (if code == 1330 then w1330 else default)))) else (if code < 1338 then (if code < 1335 then (if code == 1333 then w1333 else default) else (if code < 1336 then (if code == 1335 then w1335 else default) else (if code == 1336 then w1336 else default))) else (if code < 1341 then (if code == 1338 then w1338 else default) else (if code < 1342 then (if code == 1341 then w1341 else default) else (if code == 1342 then w1342 else default))))) else (if code < 1381 then (if code < 1377 then (if code < 1347 then (if code == 1345 then w1345 else default) else (if code < 1348 then (if code == 1347 then w1347 else default) else (if code == 1348 then w1348 else default))) else (if code < 1378 then (if code == 1377 then w1377 else default) else (if code < 1380 then (if code == 1378 then w1378 else default) else (if code == 1380 then w1380 else default)))) else (if code < 1395 then (if code < 1383 then (if code == 1381 then w1381 else default) else (if code < 1384 then (if code == 1383 then w1383 else default) else (if code == 1384 then w1384 else default))) else (if code < 1396 then (if code == 1395 then w1395 else default) else (if code < 1398 then (if code == 1396 then w1396 else default) else (if code == 1398 then w1398 else default)))))

private def part1399 (code : Nat) : Row :=
  if code < 1445 then (if code < 1435 then (if code < 1431 then (if code < 1401 then (if code == 1399 then w1399 else default) else (if code < 1402 then (if code == 1401 then w1401 else default) else (if code == 1402 then w1402 else default))) else (if code < 1432 then (if code == 1431 then w1431 else default) else (if code < 1433 then (if code == 1432 then w1432 else default) else (if code == 1433 then w1433 else default)))) else (if code < 1440 then (if code < 1436 then (if code == 1435 then w1435 else default) else (if code < 1439 then (if code == 1436 then w1436 else default) else (if code == 1439 then w1439 else default))) else (if code < 1441 then (if code == 1440 then w1440 else default) else (if code < 1442 then (if code == 1441 then w1441 else default) else (if code == 1442 then w1442 else default))))) else (if code < 1490 then (if code < 1486 then (if code < 1446 then (if code == 1445 then w1445 else default) else (if code < 1485 then (if code == 1446 then w1446 else default) else (if code == 1485 then w1485 else default))) else (if code < 1488 then (if code == 1486 then w1486 else default) else (if code < 1489 then (if code == 1488 then w1488 else default) else (if code == 1489 then w1489 else default)))) else (if code < 1493 then (if code < 1491 then (if code == 1490 then w1490 else default) else (if code < 1492 then (if code == 1491 then w1491 else default) else (if code == 1492 then w1492 else default))) else (if code < 1494 then (if code == 1493 then w1493 else default) else (if code < 1495 then (if code == 1494 then w1494 else default) else (if code == 1495 then w1495 else default)))))

private def part1496 (code : Nat) : Row :=
  if code < 1701 then (if code < 1505 then (if code < 1502 then (if code < 1498 then (if code == 1496 then w1496 else default) else (if code < 1499 then (if code == 1498 then w1498 else default) else (if code == 1499 then w1499 else default))) else (if code < 1503 then (if code == 1502 then w1502 else default) else (if code < 1504 then (if code == 1503 then w1503 else default) else (if code == 1504 then w1504 else default)))) else (if code < 1509 then (if code < 1506 then (if code == 1505 then w1505 else default) else (if code < 1507 then (if code == 1506 then w1506 else default) else (if code == 1507 then w1507 else default))) else (if code < 1510 then (if code == 1509 then w1509 else default) else (if code < 1511 then (if code == 1510 then w1510 else default) else (if code == 1511 then w1511 else default))))) else (if code < 1710 then (if code < 1705 then (if code < 1702 then (if code == 1701 then w1701 else default) else (if code < 1703 then (if code == 1702 then w1702 else default) else (if code == 1703 then w1703 else default))) else (if code < 1706 then (if code == 1705 then w1705 else default) else (if code < 1709 then (if code == 1706 then w1706 else default) else (if code == 1709 then w1709 else default)))) else (if code < 1713 then (if code < 1711 then (if code == 1710 then w1710 else default) else (if code < 1712 then (if code == 1711 then w1711 else default) else (if code == 1712 then w1712 else default))) else (if code < 1714 then (if code == 1713 then w1713 else default) else (if code < 1715 then (if code == 1714 then w1714 else default) else (if code == 1715 then w1715 else default)))))

private def part1716 (code : Nat) : Row :=
  if code < 1718 then (if code == 1716 then w1716 else default) else (if code == 1718 then w1718 else default)

def weights (code : Nat) : Row :=
  if code < 580 then (if code < 200 then (if code < 37 then (part0 code) else (if code < 106 then (part37 code) else (part106 code))) else (if code < 443 then (part200 code) else (if code < 515 then (part443 code) else (part515 code)))) else (if code < 1399 then (if code < 642 then (part580 code) else (if code < 1323 then (part642 code) else (part1323 code))) else (if code < 1496 then (part1399 code) else (if code < 1716 then (part1496 code) else (part1716 code))))

open PairMoment

private def v0 : Array Int := #[0,0,-1,0,0,1,-1,1,1,-1,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-3,0,1,0,0,0,1,0,4]
private def v1 : Array Int := #[3,-2,-1,-2,-1,4,-1,4,-4,2,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,1,0,0,0,1,0,-1]
private def v2 : Array Int := #[0,4,-2,4,1,0,-2,0,-2,4,-1,0,-1,-3,1,0,1,0,0,0,0,0,0,0,0,0,0,2,0,-2,0,0,0,-2,0,4]
private def v3 : Array Int := #[4,0,0,-1,-2,-1,-1,0,0,-1,1,0,1,1,1,-2,0,-1,0,0,0,0,0,0,0,0,0,-1,0,-1,0,0,0,0,0,2]
private def v4 : Array Int := #[0,0,-2,0,0,3,1,0,0,-1,2,2,1,0,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,4,1,0,0,0,2,-4,0]
private def v5 : Array Int := #[3,0,0,2,0,0,-1,-2,-1,-3,4,0,1,-1,-1,0,1,0,0,0,0,0,0,0,0,0,0,1,-2,2,0,0,0,-2,0,1]
private def v6 : Array Int := #[0,0,1,0,0,-1,3,0,-2,-1,0,-1,-3,4,1,0,0,0,0,0,0,0,0,0,0,0,0,0,-3,1,0,0,0,3,0,0]
private def v7 : Array Int := #[-1,0,0,4,-1,0,2,-3,0,3,0,0,1,1,-4,0,0,0,0,0,0,0,0,0,0,0,0,-3,2,2,0,0,0,-1,2,-2]
private def v8 : Array Int := #[4,1,0,-2,0,0,-2,-1,0,3,0,-4,2,-1,1,0,-1,-1,0,0,0,0,0,0,0,0,0,1,0,-1,0,0,0,0,1,-3]
private def v9 : Array Int := #[1,0,-3,0,0,0,-3,0,4,0,0,0,0,0,-1,0,-1,0,0,0,0,0,0,0,0,0,0,-3,4,0,4,-3,-1,0,-1,0]
private def v10 : Array Int := #[3,0,-2,0,0,1,-2,1,-2,0,-1,-1,-1,1,3,-1,3,-1,0,0,0,0,0,0,0,0,0,4,0,0,0,-4,1,0,1,0]
private def v11 : Array Int := #[0,0,4,0,0,-3,-4,3,0,0,0,0,0,0,2,0,-2,0,0,0,0,0,0,0,0,0,0,0,-4,0,4,0,-2,0,2,0]
private def v12 : Array Int := #[-1,0,0,0,0,0,4,0,-3,0,2,0,0,-1,0,-1,0,1,0,0,0,0,0,0,0,0,0,3,-4,0,-1,2,0,0,0,0]
private def v13 : Array Int := #[1,0,2,0,0,0,0,0,-2,0,-3,1,-2,3,0,4,0,-3,0,0,0,0,0,0,0,0,0,1,0,0,-2,1,0,1,0,0]
private def v14 : Array Int := #[1,1,0,0,0,0,3,-3,0,-2,0,-1,2,0,0,2,0,0,0,0,0,0,0,0,0,0,0,-3,4,1,0,0,0,0,0,0]
private def v15 : Array Int := #[0,-2,0,0,0,0,1,0,0,0,0,4,0,0,-3,1,0,-3,0,0,0,0,0,0,0,0,0,0,-3,0,-4,3,3,0,0,0]
private def v16 : Array Int := #[0,-3,0,0,2,0,1,0,0,0,0,-2,1,-1,-2,4,0,0,0,0,0,0,0,0,0,0,0,0,2,-1,1,1,-2,-1,0,0]
private def v17 : Array Int := #[1,-2,0,0,0,0,3,-1,0,0,0,-1,1,2,0,0,2,-3,0,0,0,0,0,0,0,0,0,1,0,4,-4,2,0,1,-2,-2]
private def v18 : Array Int := #[4,1,0,1,-2,0,-1,-2,0,0,0,-1,4,1,0,0,1,-3,0,0,0,0,0,0,0,0,0,-2,3,-2,0,-3,0,2,1,2]
private def v19 : Array Int := #[-2,4,0,1,-2,0,0,0,0,1,0,0,0,0,0,-4,0,3,0,0,0,0,0,0,0,0,0,0,0,-2,1,-1,1,-1,0,2]

def factors : Nat → Factors
  | 0 => [(100160338, fun x => v0[x]?.getD 0),(1159387779, fun x => v1[x]?.getD 0),(188259168, fun x => v2[x]?.getD 0)]
  | 1 => [(338953028, fun x => v3[x]?.getD 0)]
  | 3 => [(1581438922, fun x => v4[x]?.getD 0),(135688569, fun x => v5[x]?.getD 0)]
  | 4 => [(558760869, fun x => v6[x]?.getD 0)]
  | 9 => [(13171557, fun x => v7[x]?.getD 0),(810271168, fun x => v8[x]?.getD 0)]
  | 15 => [(504953741, fun x => v9[x]?.getD 0),(1936469414, fun x => v10[x]?.getD 0),(384089706, fun x => v11[x]?.getD 0)]
  | 16 => [(1789080730, fun x => v12[x]?.getD 0),(1713638128, fun x => v13[x]?.getD 0)]
  | 21 => [(72447215, fun x => v14[x]?.getD 0)]
  | 22 => [(371896085, fun x => v15[x]?.getD 0),(759864752, fun x => v16[x]?.getD 0)]
  | 23 => [(371868145, fun x => v17[x]?.getD 0),(171821637, fun x => v18[x]?.getD 0)]
  | 46 => [(27750775, fun x => v19[x]?.getD 0)]
  | _ => []

def gram : Gram := fun p => dot (factors p)

def score := netScore shape weights gram

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def g0_0 (code : Nat) : Int :=
  if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (10434490011 : Int) else default) else (if code < 2 then (if code == 1 then (-6956326674 : Int) else default) else (if code == 2 then (-3478163337 : Int) else default))) else (if code < 5 then (if code < 4 then (if code == 3 then (-6956326674 : Int) else default) else (if code == 4 then (-3478163337 : Int) else default)) else (if code < 6 then (if code == 5 then (13912653348 : Int) else default) else (if code == 6 then (-3478163337 : Int) else default)))) else (if code < 27 then (if code < 9 then (if code < 8 then (if code == 7 then (13912653348 : Int) else default) else (if code == 8 then (-13912653348 : Int) else default)) else (if code < 13 then (if code == 9 then (6956326674 : Int) else default) else (if code == 13 then (-3478163337 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 27 then (-3478163337 : Int) else default) else (if code == 29 then (3478163337 : Int) else default)) else (if code < 35 then (if code == 33 then (3478163337 : Int) else default) else (if code == 35 then (-3478163337 : Int) else default))))

private def g0_1 (code : Nat) : Int :=
  if code < 9 then (if code < 4 then (if code < 2 then (if code < 1 then (if code == 0 then (-6956326674 : Int) else default) else (if code == 1 then (7649697804 : Int) else default)) else (if code < 3 then (if code == 2 then (812702214 : Int) else default) else (if code == 3 then (7649697804 : Int) else default))) else (if code < 6 then (if code < 5 then (if code == 4 then (3071812230 : Int) else default) else (if code == 5 then (-9275102232 : Int) else default)) else (if code < 7 then (if code == 6 then (812702214 : Int) else default) else (if code < 8 then (if code == 7 then (-9275102232 : Int) else default) else (if code == 8 then (7769028888 : Int) else default))))) else (if code < 16 then (if code < 12 then (if code < 10 then (if code == 9 then (-1625404428 : Int) else default) else (if code == 10 then (-753036672 : Int) else default)) else (if code < 13 then (if code == 12 then (-753036672 : Int) else default) else (if code < 14 then (if code == 13 then (59665542 : Int) else default) else (if code == 14 then (753036672 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 16 then (753036672 : Int) else default) else (if code == 27 then (3824848902 : Int) else default)) else (if code < 33 then (if code == 29 then (-3824848902 : Int) else default) else (if code < 35 then (if code == 33 then (-3824848902 : Int) else default) else (if code == 35 then (5330922246 : Int) else default)))))

private def g0_2 (code : Nat) : Int :=
  if code < 9 then (if code < 4 then (if code < 2 then (if code < 1 then (if code == 0 then (-3478163337 : Int) else default) else (if code == 1 then (812702214 : Int) else default)) else (if code < 3 then (if code == 2 then (2012584789 : Int) else default) else (if code == 3 then (812702214 : Int) else default))) else (if code < 6 then (if code < 5 then (if code == 4 then (782869443 : Int) else default) else (if code == 5 then (-4737711454 : Int) else default)) else (if code < 7 then (if code == 6 then (2012584789 : Int) else default) else (if code < 8 then (if code == 7 then (-4737711454 : Int) else default) else (if code == 8 then (5290427450 : Int) else default))))) else (if code < 16 then (if code < 12 then (if code < 10 then (if code == 9 then (-3724688564 : Int) else default) else (if code == 10 then (276357998 : Int) else default)) else (if code < 13 then (if code == 12 then (276357998 : Int) else default) else (if code < 14 then (if code == 13 then (2288942787 : Int) else default) else (if code == 14 then (-376518336 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 16 then (-376518336 : Int) else default) else (if code == 27 then (706832121 : Int) else default)) else (if code < 33 then (if code == 29 then (-506511445 : Int) else default) else (if code < 35 then (if code == 33 then (-506511445 : Int) else default) else (if code == 35 then (-747326917 : Int) else default)))))

private def g0_3 (code : Nat) : Int :=
  if code < 9 then (if code < 4 then (if code < 2 then (if code < 1 then (if code == 0 then (-6956326674 : Int) else default) else (if code == 1 then (7649697804 : Int) else default)) else (if code < 3 then (if code == 2 then (812702214 : Int) else default) else (if code == 3 then (7649697804 : Int) else default))) else (if code < 6 then (if code < 5 then (if code == 4 then (3071812230 : Int) else default) else (if code == 5 then (-9275102232 : Int) else default)) else (if code < 7 then (if code == 6 then (812702214 : Int) else default) else (if code < 8 then (if code == 7 then (-9275102232 : Int) else default) else (if code == 8 then (7769028888 : Int) else default))))) else (if code < 16 then (if code < 12 then (if code < 10 then (if code == 9 then (-1625404428 : Int) else default) else (if code == 10 then (-753036672 : Int) else default)) else (if code < 13 then (if code == 12 then (-753036672 : Int) else default) else (if code < 14 then (if code == 13 then (59665542 : Int) else default) else (if code == 14 then (753036672 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 16 then (753036672 : Int) else default) else (if code == 27 then (3824848902 : Int) else default)) else (if code < 33 then (if code == 29 then (-3824848902 : Int) else default) else (if code < 35 then (if code == 33 then (-3824848902 : Int) else default) else (if code == 35 then (5330922246 : Int) else default)))))

private def g0_4 (code : Nat) : Int :=
  if code < 9 then (if code < 4 then (if code < 2 then (if code < 1 then (if code == 0 then (-3478163337 : Int) else default) else (if code == 1 then (3071812230 : Int) else default)) else (if code < 3 then (if code == 2 then (782869443 : Int) else default) else (if code == 3 then (3071812230 : Int) else default))) else (if code < 6 then (if code < 5 then (if code == 4 then (1347646947 : Int) else default) else (if code == 5 then (-4637551116 : Int) else default)) else (if code < 7 then (if code == 6 then (782869443 : Int) else default) else (if code < 8 then (if code == 7 then (-4637551116 : Int) else default) else (if code == 8 then (4261032780 : Int) else default))))) else (if code < 16 then (if code < 12 then (if code < 10 then (if code == 9 then (-1565738886 : Int) else default) else (if code == 10 then (-188259168 : Int) else default)) else (if code < 13 then (if code == 12 then (-188259168 : Int) else default) else (if code < 14 then (if code == 13 then (594610275 : Int) else default) else (if code == 14 then (188259168 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 16 then (188259168 : Int) else default) else (if code == 27 then (1535906115 : Int) else default)) else (if code < 33 then (if code == 29 then (-1535906115 : Int) else default) else (if code < 35 then (if code == 33 then (-1535906115 : Int) else default) else (if code == 35 then (1912424451 : Int) else default)))))

private def g0_5 (code : Nat) : Int :=
  if code < 8 then (if code < 4 then (if code < 2 then (if code < 1 then (if code == 0 then (13912653348 : Int) else default) else (if code == 1 then (-9275102232 : Int) else default)) else (if code < 3 then (if code == 2 then (-4737711454 : Int) else default) else (if code == 3 then (-9275102232 : Int) else default))) else (if code < 6 then (if code < 5 then (if code == 4 then (-4637551116 : Int) else default) else (if code == 5 then (18650364802 : Int) else default)) else (if code < 7 then (if code == 6 then (-4737711454 : Int) else default) else (if code == 7 then (18650364802 : Int) else default)))) else (if code < 13 then (if code < 10 then (if code < 9 then (if code == 8 then (-18450044126 : Int) else default) else (if code == 9 then (9174941894 : Int) else default)) else (if code < 12 then (if code == 10 then (100160338 : Int) else default) else (if code == 12 then (100160338 : Int) else default))) else (if code < 29 then (if code < 27 then (if code == 13 then (-4637551116 : Int) else default) else (if code == 27 then (-4938032130 : Int) else default)) else (if code < 33 then (if code == 29 then (4737711454 : Int) else default) else (if code < 35 then (if code == 33 then (4737711454 : Int) else default) else (if code == 35 then (-4236909764 : Int) else default)))))

private def g0_6 (code : Nat) : Int :=
  if code < 9 then (if code < 4 then (if code < 2 then (if code < 1 then (if code == 0 then (-3478163337 : Int) else default) else (if code == 1 then (812702214 : Int) else default)) else (if code < 3 then (if code == 2 then (2012584789 : Int) else default) else (if code == 3 then (812702214 : Int) else default))) else (if code < 6 then (if code < 5 then (if code == 4 then (782869443 : Int) else default) else (if code == 5 then (-4737711454 : Int) else default)) else (if code < 7 then (if code == 6 then (2012584789 : Int) else default) else (if code < 8 then (if code == 7 then (-4737711454 : Int) else default) else (if code == 8 then (5290427450 : Int) else default))))) else (if code < 16 then (if code < 12 then (if code < 10 then (if code == 9 then (-3724688564 : Int) else default) else (if code == 10 then (276357998 : Int) else default)) else (if code < 13 then (if code == 12 then (276357998 : Int) else default) else (if code < 14 then (if code == 13 then (2288942787 : Int) else default) else (if code == 14 then (-376518336 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 16 then (-376518336 : Int) else default) else (if code == 27 then (706832121 : Int) else default)) else (if code < 33 then (if code == 29 then (-506511445 : Int) else default) else (if code < 35 then (if code == 33 then (-506511445 : Int) else default) else (if code == 35 then (-747326917 : Int) else default)))))

private def g0_7 (code : Nat) : Int :=
  if code < 8 then (if code < 4 then (if code < 2 then (if code < 1 then (if code == 0 then (13912653348 : Int) else default) else (if code == 1 then (-9275102232 : Int) else default)) else (if code < 3 then (if code == 2 then (-4737711454 : Int) else default) else (if code == 3 then (-9275102232 : Int) else default))) else (if code < 6 then (if code < 5 then (if code == 4 then (-4637551116 : Int) else default) else (if code == 5 then (18650364802 : Int) else default)) else (if code < 7 then (if code == 6 then (-4737711454 : Int) else default) else (if code == 7 then (18650364802 : Int) else default)))) else (if code < 13 then (if code < 10 then (if code < 9 then (if code == 8 then (-18450044126 : Int) else default) else (if code == 9 then (9174941894 : Int) else default)) else (if code < 12 then (if code == 10 then (100160338 : Int) else default) else (if code == 12 then (100160338 : Int) else default))) else (if code < 29 then (if code < 27 then (if code == 13 then (-4637551116 : Int) else default) else (if code == 27 then (-4938032130 : Int) else default)) else (if code < 33 then (if code == 29 then (4737711454 : Int) else default) else (if code < 35 then (if code == 33 then (4737711454 : Int) else default) else (if code == 35 then (-4236909764 : Int) else default)))))

private def g0_8 (code : Nat) : Int :=
  if code < 9 then (if code < 4 then (if code < 2 then (if code < 1 then (if code == 0 then (-13912653348 : Int) else default) else (if code == 1 then (7769028888 : Int) else default)) else (if code < 3 then (if code == 2 then (5290427450 : Int) else default) else (if code == 3 then (7769028888 : Int) else default))) else (if code < 6 then (if code < 5 then (if code == 4 then (4261032780 : Int) else default) else (if code == 5 then (-18450044126 : Int) else default)) else (if code < 7 then (if code == 6 then (5290427450 : Int) else default) else (if code < 8 then (if code == 7 then (-18450044126 : Int) else default) else (if code == 8 then (19403401474 : Int) else default))))) else (if code < 16 then (if code < 12 then (if code < 10 then (if code == 9 then (-10881335914 : Int) else default) else (if code == 10 then (476678674 : Int) else default)) else (if code < 13 then (if code == 12 then (476678674 : Int) else default) else (if code < 14 then (if code == 13 then (5767106124 : Int) else default) else (if code == 14 then (-376518336 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 16 then (-376518336 : Int) else default) else (if code == 27 then (3584033430 : Int) else default)) else (if code < 33 then (if code == 29 then (-3784354106 : Int) else default) else (if code < 35 then (if code == 33 then (-3784354106 : Int) else default) else (if code == 35 then (3532119124 : Int) else default)))))

private def g0_9 (code : Nat) : Int :=
  if code < 9 then (if code < 4 then (if code < 2 then (if code < 1 then (if code == 0 then (6956326674 : Int) else default) else (if code == 1 then (-1625404428 : Int) else default)) else (if code < 3 then (if code == 2 then (-3724688564 : Int) else default) else (if code == 3 then (-1625404428 : Int) else default))) else (if code < 6 then (if code < 5 then (if code == 4 then (-1565738886 : Int) else default) else (if code == 5 then (9174941894 : Int) else default)) else (if code < 7 then (if code == 6 then (-3724688564 : Int) else default) else (if code < 8 then (if code == 7 then (9174941894 : Int) else default) else (if code == 8 then (-10881335914 : Int) else default))))) else (if code < 16 then (if code < 12 then (if code < 10 then (if code == 9 then (7749858142 : Int) else default) else (if code == 10 then (-853197010 : Int) else default)) else (if code < 13 then (if code == 12 then (-853197010 : Int) else default) else (if code < 14 then (if code == 13 then (-4577885574 : Int) else default) else (if code == 14 then (753036672 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 16 then (753036672 : Int) else default) else (if code == 27 then (-512221200 : Int) else default)) else (if code < 33 then (if code == 29 then (712541876 : Int) else default) else (if code < 35 then (if code == 33 then (712541876 : Int) else default) else (if code == 35 then (292729778 : Int) else default)))))

private def g0_10 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 3 then (if code < 2 then (if code == 1 then (-753036672 : Int) else default) else (if code == 2 then (276357998 : Int) else default)) else (if code < 4 then (if code == 3 then (-753036672 : Int) else default) else (if code == 4 then (-188259168 : Int) else default))) else (if code < 7 then (if code < 6 then (if code == 5 then (100160338 : Int) else default) else (if code == 6 then (276357998 : Int) else default)) else (if code < 8 then (if code == 7 then (100160338 : Int) else default) else (if code < 9 then (if code == 8 then (476678674 : Int) else default) else (if code == 9 then (-853197010 : Int) else default))))) else (if code < 16 then (if code < 13 then (if code < 12 then (if code == 10 then (288419506 : Int) else default) else (if code == 12 then (288419506 : Int) else default)) else (if code < 14 then (if code == 13 then (564777504 : Int) else default) else (if code == 14 then (-188259168 : Int) else default))) else (if code < 29 then (if code < 27 then (if code == 16 then (-188259168 : Int) else default) else (if code == 27 then (-676999350 : Int) else default)) else (if code < 33 then (if code == 29 then (476678674 : Int) else default) else (if code < 35 then (if code == 33 then (476678674 : Int) else default) else (if code == 35 then (-352395320 : Int) else default)))))

private def g0_12 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 3 then (if code < 2 then (if code == 1 then (-753036672 : Int) else default) else (if code == 2 then (276357998 : Int) else default)) else (if code < 4 then (if code == 3 then (-753036672 : Int) else default) else (if code == 4 then (-188259168 : Int) else default))) else (if code < 7 then (if code < 6 then (if code == 5 then (100160338 : Int) else default) else (if code == 6 then (276357998 : Int) else default)) else (if code < 8 then (if code == 7 then (100160338 : Int) else default) else (if code < 9 then (if code == 8 then (476678674 : Int) else default) else (if code == 9 then (-853197010 : Int) else default))))) else (if code < 16 then (if code < 13 then (if code < 12 then (if code == 10 then (288419506 : Int) else default) else (if code == 12 then (288419506 : Int) else default)) else (if code < 14 then (if code == 13 then (564777504 : Int) else default) else (if code == 14 then (-188259168 : Int) else default))) else (if code < 29 then (if code < 27 then (if code == 16 then (-188259168 : Int) else default) else (if code == 27 then (-676999350 : Int) else default)) else (if code < 33 then (if code == 29 then (476678674 : Int) else default) else (if code < 35 then (if code == 33 then (476678674 : Int) else default) else (if code == 35 then (-352395320 : Int) else default)))))

private def g0_13 (code : Nat) : Int :=
  if code < 9 then (if code < 4 then (if code < 2 then (if code < 1 then (if code == 0 then (-3478163337 : Int) else default) else (if code == 1 then (59665542 : Int) else default)) else (if code < 3 then (if code == 2 then (2288942787 : Int) else default) else (if code == 3 then (59665542 : Int) else default))) else (if code < 6 then (if code < 5 then (if code == 4 then (594610275 : Int) else default) else (if code == 5 then (-4637551116 : Int) else default)) else (if code < 7 then (if code == 6 then (2288942787 : Int) else default) else (if code < 8 then (if code == 7 then (-4637551116 : Int) else default) else (if code == 8 then (5767106124 : Int) else default))))) else (if code < 16 then (if code < 12 then (if code < 10 then (if code == 9 then (-4577885574 : Int) else default) else (if code == 10 then (564777504 : Int) else default)) else (if code < 13 then (if code == 12 then (564777504 : Int) else default) else (if code < 14 then (if code == 13 then (2853720291 : Int) else default) else (if code == 14 then (-564777504 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 16 then (-564777504 : Int) else default) else (if code == 27 then (29832771 : Int) else default)) else (if code < 33 then (if code == 29 then (-29832771 : Int) else default) else (if code < 35 then (if code == 33 then (-29832771 : Int) else default) else (if code == 35 then (-1099722237 : Int) else default)))))

private def g0_14 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 1 then (753036672 : Int) else default) else (if code == 2 then (-376518336 : Int) else default)) else (if code < 4 then (if code == 3 then (753036672 : Int) else default) else (if code == 4 then (188259168 : Int) else default))) else (if code < 9 then (if code < 8 then (if code == 6 then (-376518336 : Int) else default) else (if code == 8 then (-376518336 : Int) else default)) else (if code < 10 then (if code == 9 then (753036672 : Int) else default) else (if code == 10 then (-188259168 : Int) else default)))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (-188259168 : Int) else default) else (if code == 13 then (-564777504 : Int) else default)) else (if code < 16 then (if code == 14 then (188259168 : Int) else default) else (if code == 16 then (188259168 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 27 then (376518336 : Int) else default) else (if code == 29 then (-376518336 : Int) else default)) else (if code < 35 then (if code == 33 then (-376518336 : Int) else default) else (if code == 35 then (753036672 : Int) else default))))

private def g0_16 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 1 then (753036672 : Int) else default) else (if code == 2 then (-376518336 : Int) else default)) else (if code < 4 then (if code == 3 then (753036672 : Int) else default) else (if code == 4 then (188259168 : Int) else default))) else (if code < 9 then (if code < 8 then (if code == 6 then (-376518336 : Int) else default) else (if code == 8 then (-376518336 : Int) else default)) else (if code < 10 then (if code == 9 then (753036672 : Int) else default) else (if code == 10 then (-188259168 : Int) else default)))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (-188259168 : Int) else default) else (if code == 13 then (-564777504 : Int) else default)) else (if code < 16 then (if code == 14 then (188259168 : Int) else default) else (if code == 16 then (188259168 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 27 then (376518336 : Int) else default) else (if code == 29 then (-376518336 : Int) else default)) else (if code < 35 then (if code == 33 then (-376518336 : Int) else default) else (if code == 35 then (753036672 : Int) else default))))

private def g0_27 (code : Nat) : Int :=
  if code < 9 then (if code < 4 then (if code < 2 then (if code < 1 then (if code == 0 then (-3478163337 : Int) else default) else (if code == 1 then (3824848902 : Int) else default)) else (if code < 3 then (if code == 2 then (706832121 : Int) else default) else (if code == 3 then (3824848902 : Int) else default))) else (if code < 6 then (if code < 5 then (if code == 4 then (1535906115 : Int) else default) else (if code == 5 then (-4938032130 : Int) else default)) else (if code < 7 then (if code == 6 then (706832121 : Int) else default) else (if code < 8 then (if code == 7 then (-4938032130 : Int) else default) else (if code == 8 then (3584033430 : Int) else default))))) else (if code < 16 then (if code < 12 then (if code < 10 then (if code == 9 then (-512221200 : Int) else default) else (if code == 10 then (-676999350 : Int) else default)) else (if code < 13 then (if code == 12 then (-676999350 : Int) else default) else (if code < 14 then (if code == 13 then (29832771 : Int) else default) else (if code == 14 then (376518336 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 16 then (376518336 : Int) else default) else (if code == 27 then (2813867493 : Int) else default)) else (if code < 33 then (if code == 29 then (-2212905465 : Int) else default) else (if code < 35 then (if code == 33 then (-2212905465 : Int) else default) else (if code == 35 then (1463537067 : Int) else default)))))

private def g0_29 (code : Nat) : Int :=
  if code < 9 then (if code < 4 then (if code < 2 then (if code < 1 then (if code == 0 then (3478163337 : Int) else default) else (if code == 1 then (-3824848902 : Int) else default)) else (if code < 3 then (if code == 2 then (-506511445 : Int) else default) else (if code == 3 then (-3824848902 : Int) else default))) else (if code < 6 then (if code < 5 then (if code == 4 then (-1535906115 : Int) else default) else (if code == 5 then (4737711454 : Int) else default)) else (if code < 7 then (if code == 6 then (-506511445 : Int) else default) else (if code < 8 then (if code == 7 then (4737711454 : Int) else default) else (if code == 8 then (-3784354106 : Int) else default))))) else (if code < 16 then (if code < 12 then (if code < 10 then (if code == 9 then (712541876 : Int) else default) else (if code == 10 then (476678674 : Int) else default)) else (if code < 13 then (if code == 12 then (476678674 : Int) else default) else (if code < 14 then (if code == 13 then (-29832771 : Int) else default) else (if code == 14 then (-376518336 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 16 then (-376518336 : Int) else default) else (if code == 27 then (-2212905465 : Int) else default)) else (if code < 33 then (if code == 29 then (2012584789 : Int) else default) else (if code < 35 then (if code == 33 then (2012584789 : Int) else default) else (if code == 35 then (-2264819771 : Int) else default)))))

private def g0_33 (code : Nat) : Int :=
  if code < 9 then (if code < 4 then (if code < 2 then (if code < 1 then (if code == 0 then (3478163337 : Int) else default) else (if code == 1 then (-3824848902 : Int) else default)) else (if code < 3 then (if code == 2 then (-506511445 : Int) else default) else (if code == 3 then (-3824848902 : Int) else default))) else (if code < 6 then (if code < 5 then (if code == 4 then (-1535906115 : Int) else default) else (if code == 5 then (4737711454 : Int) else default)) else (if code < 7 then (if code == 6 then (-506511445 : Int) else default) else (if code < 8 then (if code == 7 then (4737711454 : Int) else default) else (if code == 8 then (-3784354106 : Int) else default))))) else (if code < 16 then (if code < 12 then (if code < 10 then (if code == 9 then (712541876 : Int) else default) else (if code == 10 then (476678674 : Int) else default)) else (if code < 13 then (if code == 12 then (476678674 : Int) else default) else (if code < 14 then (if code == 13 then (-29832771 : Int) else default) else (if code == 14 then (-376518336 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 16 then (-376518336 : Int) else default) else (if code == 27 then (-2212905465 : Int) else default)) else (if code < 33 then (if code == 29 then (2012584789 : Int) else default) else (if code < 35 then (if code == 33 then (2012584789 : Int) else default) else (if code == 35 then (-2264819771 : Int) else default)))))

private def g0_35 (code : Nat) : Int :=
  if code < 9 then (if code < 4 then (if code < 2 then (if code < 1 then (if code == 0 then (-3478163337 : Int) else default) else (if code == 1 then (5330922246 : Int) else default)) else (if code < 3 then (if code == 2 then (-747326917 : Int) else default) else (if code == 3 then (5330922246 : Int) else default))) else (if code < 6 then (if code < 5 then (if code == 4 then (1912424451 : Int) else default) else (if code == 5 then (-4236909764 : Int) else default)) else (if code < 7 then (if code == 6 then (-747326917 : Int) else default) else (if code < 8 then (if code == 7 then (-4236909764 : Int) else default) else (if code == 8 then (3532119124 : Int) else default))))) else (if code < 16 then (if code < 12 then (if code < 10 then (if code == 9 then (292729778 : Int) else default) else (if code == 10 then (-352395320 : Int) else default)) else (if code < 13 then (if code == 12 then (-352395320 : Int) else default) else (if code < 14 then (if code == 13 then (-1099722237 : Int) else default) else (if code == 14 then (753036672 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 16 then (753036672 : Int) else default) else (if code == 27 then (1463537067 : Int) else default)) else (if code < 33 then (if code == 29 then (-2264819771 : Int) else default) else (if code < 35 then (if code == 33 then (-2264819771 : Int) else default) else (if code == 35 then (5774099875 : Int) else default)))))

private def pair0 (x y : Nat) : Int := match x with
  | 0 => g0_0 y
  | 1 => g0_1 y
  | 2 => g0_2 y
  | 3 => g0_3 y
  | 4 => g0_4 y
  | 5 => g0_5 y
  | 6 => g0_6 y
  | 7 => g0_7 y
  | 8 => g0_8 y
  | 9 => g0_9 y
  | 10 => g0_10 y
  | 12 => g0_12 y
  | 13 => g0_13 y
  | 14 => g0_14 y
  | 16 => g0_16 y
  | 27 => g0_27 y
  | 29 => g0_29 y
  | 33 => g0_33 y
  | 35 => g0_35 y
  | _ => 0

private def g1_0 (code : Nat) : Int :=
  if code < 12 then (if code < 5 then (if code < 3 then (if code == 0 then (5423248448 : Int) else default) else (if code < 4 then (if code == 3 then (-1355812112 : Int) else default) else (if code == 4 then (-2711624224 : Int) else default))) else (if code < 9 then (if code < 6 then (if code == 5 then (-1355812112 : Int) else default) else (if code == 6 then (-1355812112 : Int) else default)) else (if code < 10 then (if code == 9 then (-1355812112 : Int) else default) else (if code == 10 then (1355812112 : Int) else default)))) else (if code < 17 then (if code < 14 then (if code < 13 then (if code == 12 then (1355812112 : Int) else default) else (if code == 13 then (1355812112 : Int) else default)) else (if code < 15 then (if code == 14 then (1355812112 : Int) else default) else (if code == 15 then (-2711624224 : Int) else default))) else (if code < 29 then (if code < 27 then (if code == 17 then (-1355812112 : Int) else default) else (if code == 27 then (-1355812112 : Int) else default)) else (if code < 35 then (if code == 29 then (-1355812112 : Int) else default) else (if code == 35 then (2711624224 : Int) else default))))

private def g1_3 (code : Nat) : Int :=
  if code < 12 then (if code < 5 then (if code < 3 then (if code == 0 then (-1355812112 : Int) else default) else (if code < 4 then (if code == 3 then (338953028 : Int) else default) else (if code == 4 then (677906056 : Int) else default))) else (if code < 9 then (if code < 6 then (if code == 5 then (338953028 : Int) else default) else (if code == 6 then (338953028 : Int) else default)) else (if code < 10 then (if code == 9 then (338953028 : Int) else default) else (if code == 10 then (-338953028 : Int) else default)))) else (if code < 17 then (if code < 14 then (if code < 13 then (if code == 12 then (-338953028 : Int) else default) else (if code == 13 then (-338953028 : Int) else default)) else (if code < 15 then (if code == 14 then (-338953028 : Int) else default) else (if code == 15 then (677906056 : Int) else default))) else (if code < 29 then (if code < 27 then (if code == 17 then (338953028 : Int) else default) else (if code == 27 then (338953028 : Int) else default)) else (if code < 35 then (if code == 29 then (338953028 : Int) else default) else (if code == 35 then (-677906056 : Int) else default))))

private def g1_4 (code : Nat) : Int :=
  if code < 12 then (if code < 5 then (if code < 3 then (if code == 0 then (-2711624224 : Int) else default) else (if code < 4 then (if code == 3 then (677906056 : Int) else default) else (if code == 4 then (1355812112 : Int) else default))) else (if code < 9 then (if code < 6 then (if code == 5 then (677906056 : Int) else default) else (if code == 6 then (677906056 : Int) else default)) else (if code < 10 then (if code == 9 then (677906056 : Int) else default) else (if code == 10 then (-677906056 : Int) else default)))) else (if code < 17 then (if code < 14 then (if code < 13 then (if code == 12 then (-677906056 : Int) else default) else (if code == 13 then (-677906056 : Int) else default)) else (if code < 15 then (if code == 14 then (-677906056 : Int) else default) else (if code == 15 then (1355812112 : Int) else default))) else (if code < 29 then (if code < 27 then (if code == 17 then (677906056 : Int) else default) else (if code == 27 then (677906056 : Int) else default)) else (if code < 35 then (if code == 29 then (677906056 : Int) else default) else (if code == 35 then (-1355812112 : Int) else default))))

private def g1_5 (code : Nat) : Int :=
  if code < 12 then (if code < 5 then (if code < 3 then (if code == 0 then (-1355812112 : Int) else default) else (if code < 4 then (if code == 3 then (338953028 : Int) else default) else (if code == 4 then (677906056 : Int) else default))) else (if code < 9 then (if code < 6 then (if code == 5 then (338953028 : Int) else default) else (if code == 6 then (338953028 : Int) else default)) else (if code < 10 then (if code == 9 then (338953028 : Int) else default) else (if code == 10 then (-338953028 : Int) else default)))) else (if code < 17 then (if code < 14 then (if code < 13 then (if code == 12 then (-338953028 : Int) else default) else (if code == 13 then (-338953028 : Int) else default)) else (if code < 15 then (if code == 14 then (-338953028 : Int) else default) else (if code == 15 then (677906056 : Int) else default))) else (if code < 29 then (if code < 27 then (if code == 17 then (338953028 : Int) else default) else (if code == 27 then (338953028 : Int) else default)) else (if code < 35 then (if code == 29 then (338953028 : Int) else default) else (if code == 35 then (-677906056 : Int) else default))))

private def g1_6 (code : Nat) : Int :=
  if code < 12 then (if code < 5 then (if code < 3 then (if code == 0 then (-1355812112 : Int) else default) else (if code < 4 then (if code == 3 then (338953028 : Int) else default) else (if code == 4 then (677906056 : Int) else default))) else (if code < 9 then (if code < 6 then (if code == 5 then (338953028 : Int) else default) else (if code == 6 then (338953028 : Int) else default)) else (if code < 10 then (if code == 9 then (338953028 : Int) else default) else (if code == 10 then (-338953028 : Int) else default)))) else (if code < 17 then (if code < 14 then (if code < 13 then (if code == 12 then (-338953028 : Int) else default) else (if code == 13 then (-338953028 : Int) else default)) else (if code < 15 then (if code == 14 then (-338953028 : Int) else default) else (if code == 15 then (677906056 : Int) else default))) else (if code < 29 then (if code < 27 then (if code == 17 then (338953028 : Int) else default) else (if code == 27 then (338953028 : Int) else default)) else (if code < 35 then (if code == 29 then (338953028 : Int) else default) else (if code == 35 then (-677906056 : Int) else default))))

private def g1_9 (code : Nat) : Int :=
  if code < 12 then (if code < 5 then (if code < 3 then (if code == 0 then (-1355812112 : Int) else default) else (if code < 4 then (if code == 3 then (338953028 : Int) else default) else (if code == 4 then (677906056 : Int) else default))) else (if code < 9 then (if code < 6 then (if code == 5 then (338953028 : Int) else default) else (if code == 6 then (338953028 : Int) else default)) else (if code < 10 then (if code == 9 then (338953028 : Int) else default) else (if code == 10 then (-338953028 : Int) else default)))) else (if code < 17 then (if code < 14 then (if code < 13 then (if code == 12 then (-338953028 : Int) else default) else (if code == 13 then (-338953028 : Int) else default)) else (if code < 15 then (if code == 14 then (-338953028 : Int) else default) else (if code == 15 then (677906056 : Int) else default))) else (if code < 29 then (if code < 27 then (if code == 17 then (338953028 : Int) else default) else (if code == 27 then (338953028 : Int) else default)) else (if code < 35 then (if code == 29 then (338953028 : Int) else default) else (if code == 35 then (-677906056 : Int) else default))))

private def g1_10 (code : Nat) : Int :=
  if code < 12 then (if code < 5 then (if code < 3 then (if code == 0 then (1355812112 : Int) else default) else (if code < 4 then (if code == 3 then (-338953028 : Int) else default) else (if code == 4 then (-677906056 : Int) else default))) else (if code < 9 then (if code < 6 then (if code == 5 then (-338953028 : Int) else default) else (if code == 6 then (-338953028 : Int) else default)) else (if code < 10 then (if code == 9 then (-338953028 : Int) else default) else (if code == 10 then (338953028 : Int) else default)))) else (if code < 17 then (if code < 14 then (if code < 13 then (if code == 12 then (338953028 : Int) else default) else (if code == 13 then (338953028 : Int) else default)) else (if code < 15 then (if code == 14 then (338953028 : Int) else default) else (if code == 15 then (-677906056 : Int) else default))) else (if code < 29 then (if code < 27 then (if code == 17 then (-338953028 : Int) else default) else (if code == 27 then (-338953028 : Int) else default)) else (if code < 35 then (if code == 29 then (-338953028 : Int) else default) else (if code == 35 then (677906056 : Int) else default))))

private def g1_12 (code : Nat) : Int :=
  if code < 12 then (if code < 5 then (if code < 3 then (if code == 0 then (1355812112 : Int) else default) else (if code < 4 then (if code == 3 then (-338953028 : Int) else default) else (if code == 4 then (-677906056 : Int) else default))) else (if code < 9 then (if code < 6 then (if code == 5 then (-338953028 : Int) else default) else (if code == 6 then (-338953028 : Int) else default)) else (if code < 10 then (if code == 9 then (-338953028 : Int) else default) else (if code == 10 then (338953028 : Int) else default)))) else (if code < 17 then (if code < 14 then (if code < 13 then (if code == 12 then (338953028 : Int) else default) else (if code == 13 then (338953028 : Int) else default)) else (if code < 15 then (if code == 14 then (338953028 : Int) else default) else (if code == 15 then (-677906056 : Int) else default))) else (if code < 29 then (if code < 27 then (if code == 17 then (-338953028 : Int) else default) else (if code == 27 then (-338953028 : Int) else default)) else (if code < 35 then (if code == 29 then (-338953028 : Int) else default) else (if code == 35 then (677906056 : Int) else default))))

private def g1_13 (code : Nat) : Int :=
  if code < 12 then (if code < 5 then (if code < 3 then (if code == 0 then (1355812112 : Int) else default) else (if code < 4 then (if code == 3 then (-338953028 : Int) else default) else (if code == 4 then (-677906056 : Int) else default))) else (if code < 9 then (if code < 6 then (if code == 5 then (-338953028 : Int) else default) else (if code == 6 then (-338953028 : Int) else default)) else (if code < 10 then (if code == 9 then (-338953028 : Int) else default) else (if code == 10 then (338953028 : Int) else default)))) else (if code < 17 then (if code < 14 then (if code < 13 then (if code == 12 then (338953028 : Int) else default) else (if code == 13 then (338953028 : Int) else default)) else (if code < 15 then (if code == 14 then (338953028 : Int) else default) else (if code == 15 then (-677906056 : Int) else default))) else (if code < 29 then (if code < 27 then (if code == 17 then (-338953028 : Int) else default) else (if code == 27 then (-338953028 : Int) else default)) else (if code < 35 then (if code == 29 then (-338953028 : Int) else default) else (if code == 35 then (677906056 : Int) else default))))

private def g1_14 (code : Nat) : Int :=
  if code < 12 then (if code < 5 then (if code < 3 then (if code == 0 then (1355812112 : Int) else default) else (if code < 4 then (if code == 3 then (-338953028 : Int) else default) else (if code == 4 then (-677906056 : Int) else default))) else (if code < 9 then (if code < 6 then (if code == 5 then (-338953028 : Int) else default) else (if code == 6 then (-338953028 : Int) else default)) else (if code < 10 then (if code == 9 then (-338953028 : Int) else default) else (if code == 10 then (338953028 : Int) else default)))) else (if code < 17 then (if code < 14 then (if code < 13 then (if code == 12 then (338953028 : Int) else default) else (if code == 13 then (338953028 : Int) else default)) else (if code < 15 then (if code == 14 then (338953028 : Int) else default) else (if code == 15 then (-677906056 : Int) else default))) else (if code < 29 then (if code < 27 then (if code == 17 then (-338953028 : Int) else default) else (if code == 27 then (-338953028 : Int) else default)) else (if code < 35 then (if code == 29 then (-338953028 : Int) else default) else (if code == 35 then (677906056 : Int) else default))))

private def g1_15 (code : Nat) : Int :=
  if code < 12 then (if code < 5 then (if code < 3 then (if code == 0 then (-2711624224 : Int) else default) else (if code < 4 then (if code == 3 then (677906056 : Int) else default) else (if code == 4 then (1355812112 : Int) else default))) else (if code < 9 then (if code < 6 then (if code == 5 then (677906056 : Int) else default) else (if code == 6 then (677906056 : Int) else default)) else (if code < 10 then (if code == 9 then (677906056 : Int) else default) else (if code == 10 then (-677906056 : Int) else default)))) else (if code < 17 then (if code < 14 then (if code < 13 then (if code == 12 then (-677906056 : Int) else default) else (if code == 13 then (-677906056 : Int) else default)) else (if code < 15 then (if code == 14 then (-677906056 : Int) else default) else (if code == 15 then (1355812112 : Int) else default))) else (if code < 29 then (if code < 27 then (if code == 17 then (677906056 : Int) else default) else (if code == 27 then (677906056 : Int) else default)) else (if code < 35 then (if code == 29 then (677906056 : Int) else default) else (if code == 35 then (-1355812112 : Int) else default))))

private def g1_17 (code : Nat) : Int :=
  if code < 12 then (if code < 5 then (if code < 3 then (if code == 0 then (-1355812112 : Int) else default) else (if code < 4 then (if code == 3 then (338953028 : Int) else default) else (if code == 4 then (677906056 : Int) else default))) else (if code < 9 then (if code < 6 then (if code == 5 then (338953028 : Int) else default) else (if code == 6 then (338953028 : Int) else default)) else (if code < 10 then (if code == 9 then (338953028 : Int) else default) else (if code == 10 then (-338953028 : Int) else default)))) else (if code < 17 then (if code < 14 then (if code < 13 then (if code == 12 then (-338953028 : Int) else default) else (if code == 13 then (-338953028 : Int) else default)) else (if code < 15 then (if code == 14 then (-338953028 : Int) else default) else (if code == 15 then (677906056 : Int) else default))) else (if code < 29 then (if code < 27 then (if code == 17 then (338953028 : Int) else default) else (if code == 27 then (338953028 : Int) else default)) else (if code < 35 then (if code == 29 then (338953028 : Int) else default) else (if code == 35 then (-677906056 : Int) else default))))

private def g1_27 (code : Nat) : Int :=
  if code < 12 then (if code < 5 then (if code < 3 then (if code == 0 then (-1355812112 : Int) else default) else (if code < 4 then (if code == 3 then (338953028 : Int) else default) else (if code == 4 then (677906056 : Int) else default))) else (if code < 9 then (if code < 6 then (if code == 5 then (338953028 : Int) else default) else (if code == 6 then (338953028 : Int) else default)) else (if code < 10 then (if code == 9 then (338953028 : Int) else default) else (if code == 10 then (-338953028 : Int) else default)))) else (if code < 17 then (if code < 14 then (if code < 13 then (if code == 12 then (-338953028 : Int) else default) else (if code == 13 then (-338953028 : Int) else default)) else (if code < 15 then (if code == 14 then (-338953028 : Int) else default) else (if code == 15 then (677906056 : Int) else default))) else (if code < 29 then (if code < 27 then (if code == 17 then (338953028 : Int) else default) else (if code == 27 then (338953028 : Int) else default)) else (if code < 35 then (if code == 29 then (338953028 : Int) else default) else (if code == 35 then (-677906056 : Int) else default))))

private def g1_29 (code : Nat) : Int :=
  if code < 12 then (if code < 5 then (if code < 3 then (if code == 0 then (-1355812112 : Int) else default) else (if code < 4 then (if code == 3 then (338953028 : Int) else default) else (if code == 4 then (677906056 : Int) else default))) else (if code < 9 then (if code < 6 then (if code == 5 then (338953028 : Int) else default) else (if code == 6 then (338953028 : Int) else default)) else (if code < 10 then (if code == 9 then (338953028 : Int) else default) else (if code == 10 then (-338953028 : Int) else default)))) else (if code < 17 then (if code < 14 then (if code < 13 then (if code == 12 then (-338953028 : Int) else default) else (if code == 13 then (-338953028 : Int) else default)) else (if code < 15 then (if code == 14 then (-338953028 : Int) else default) else (if code == 15 then (677906056 : Int) else default))) else (if code < 29 then (if code < 27 then (if code == 17 then (338953028 : Int) else default) else (if code == 27 then (338953028 : Int) else default)) else (if code < 35 then (if code == 29 then (338953028 : Int) else default) else (if code == 35 then (-677906056 : Int) else default))))

private def g1_35 (code : Nat) : Int :=
  if code < 12 then (if code < 5 then (if code < 3 then (if code == 0 then (2711624224 : Int) else default) else (if code < 4 then (if code == 3 then (-677906056 : Int) else default) else (if code == 4 then (-1355812112 : Int) else default))) else (if code < 9 then (if code < 6 then (if code == 5 then (-677906056 : Int) else default) else (if code == 6 then (-677906056 : Int) else default)) else (if code < 10 then (if code == 9 then (-677906056 : Int) else default) else (if code == 10 then (677906056 : Int) else default)))) else (if code < 17 then (if code < 14 then (if code < 13 then (if code == 12 then (677906056 : Int) else default) else (if code == 13 then (677906056 : Int) else default)) else (if code < 15 then (if code == 14 then (677906056 : Int) else default) else (if code == 15 then (-1355812112 : Int) else default))) else (if code < 29 then (if code < 27 then (if code == 17 then (-677906056 : Int) else default) else (if code == 27 then (-677906056 : Int) else default)) else (if code < 35 then (if code == 29 then (-677906056 : Int) else default) else (if code == 35 then (1355812112 : Int) else default))))

private def pair1 (x y : Nat) : Int := match x with
  | 0 => g1_0 y
  | 3 => g1_3 y
  | 4 => g1_4 y
  | 5 => g1_5 y
  | 6 => g1_6 y
  | 9 => g1_9 y
  | 10 => g1_10 y
  | 12 => g1_12 y
  | 13 => g1_13 y
  | 14 => g1_14 y
  | 15 => g1_15 y
  | 17 => g1_17 y
  | 27 => g1_27 y
  | 29 => g1_29 y
  | 35 => g1_35 y
  | _ => 0

private def g3_0 (code : Nat) : Int :=
  if code < 13 then (if code < 8 then (if code < 6 then (if code < 3 then (if code == 0 then (1221197121 : Int) else default) else (if code == 3 then (814131414 : Int) else default)) else (if code < 7 then (if code == 6 then (-407065707 : Int) else default) else (if code == 7 then (-814131414 : Int) else default))) else (if code < 10 then (if code < 9 then (if code == 8 then (-407065707 : Int) else default) else (if code == 9 then (-1221197121 : Int) else default)) else (if code < 12 then (if code == 10 then (1628262828 : Int) else default) else (if code == 12 then (407065707 : Int) else default)))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (-407065707 : Int) else default) else (if code == 14 then (-407065707 : Int) else default)) else (if code < 27 then (if code == 16 then (407065707 : Int) else default) else (if code == 27 then (407065707 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (-814131414 : Int) else default) else (if code == 29 then (814131414 : Int) else default)) else (if code < 35 then (if code == 33 then (-814131414 : Int) else default) else (if code == 35 then (407065707 : Int) else default))))

private def g3_2 (code : Nat) : Int :=
  if code < 12 then (if code < 9 then (if code < 5 then (if code == 2 then (6325755688 : Int) else default) else (if code < 6 then (if code == 5 then (-9488633532 : Int) else default) else (if code == 6 then (-3162877844 : Int) else default))) else (if code < 10 then (if code == 9 then (3162877844 : Int) else default) else (if code < 11 then (if code == 10 then (-6325755688 : Int) else default) else (if code == 11 then (-6325755688 : Int) else default)))) else (if code < 29 then (if code < 14 then (if code == 12 then (-3162877844 : Int) else default) else (if code < 28 then (if code == 14 then (6325755688 : Int) else default) else (if code == 28 then (-12651511376 : Int) else default))) else (if code < 33 then (if code == 29 then (-3162877844 : Int) else default) else (if code < 34 then (if code == 33 then (-6325755688 : Int) else default) else (if code == 34 then (12651511376 : Int) else default))))

private def g3_3 (code : Nat) : Int :=
  if code < 13 then (if code < 8 then (if code < 6 then (if code < 3 then (if code == 0 then (814131414 : Int) else default) else (if code == 3 then (542754276 : Int) else default)) else (if code < 7 then (if code == 6 then (-271377138 : Int) else default) else (if code == 7 then (-542754276 : Int) else default))) else (if code < 10 then (if code < 9 then (if code == 8 then (-271377138 : Int) else default) else (if code == 9 then (-814131414 : Int) else default)) else (if code < 12 then (if code == 10 then (1085508552 : Int) else default) else (if code == 12 then (271377138 : Int) else default)))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (-271377138 : Int) else default) else (if code == 14 then (-271377138 : Int) else default)) else (if code < 27 then (if code == 16 then (271377138 : Int) else default) else (if code == 27 then (271377138 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (-542754276 : Int) else default) else (if code == 29 then (542754276 : Int) else default)) else (if code < 35 then (if code == 33 then (-542754276 : Int) else default) else (if code == 35 then (271377138 : Int) else default))))

private def g3_5 (code : Nat) : Int :=
  if code < 12 then (if code < 9 then (if code < 5 then (if code == 2 then (-9488633532 : Int) else default) else (if code < 6 then (if code == 5 then (14232950298 : Int) else default) else (if code == 6 then (4744316766 : Int) else default))) else (if code < 10 then (if code == 9 then (-4744316766 : Int) else default) else (if code < 11 then (if code == 10 then (9488633532 : Int) else default) else (if code == 11 then (9488633532 : Int) else default)))) else (if code < 29 then (if code < 14 then (if code == 12 then (4744316766 : Int) else default) else (if code < 28 then (if code == 14 then (-9488633532 : Int) else default) else (if code == 28 then (18977267064 : Int) else default))) else (if code < 33 then (if code == 29 then (4744316766 : Int) else default) else (if code < 34 then (if code == 33 then (9488633532 : Int) else default) else (if code == 34 then (-18977267064 : Int) else default))))

private def g3_6 (code : Nat) : Int :=
  if code < 12 then (if code < 7 then (if code < 3 then (if code < 2 then (if code == 0 then (-407065707 : Int) else default) else (if code == 2 then (-3162877844 : Int) else default)) else (if code < 5 then (if code == 3 then (-271377138 : Int) else default) else (if code < 6 then (if code == 5 then (4744316766 : Int) else default) else (if code == 6 then (1717127491 : Int) else default)))) else (if code < 9 then (if code < 8 then (if code == 7 then (271377138 : Int) else default) else (if code == 8 then (135688569 : Int) else default)) else (if code < 10 then (if code == 9 then (-1174373215 : Int) else default) else (if code < 11 then (if code == 10 then (2620123568 : Int) else default) else (if code == 11 then (3162877844 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (1445750353 : Int) else default) else (if code == 13 then (135688569 : Int) else default)) else (if code < 16 then (if code == 14 then (-3027189275 : Int) else default) else (if code < 27 then (if code == 16 then (-135688569 : Int) else default) else (if code == 27 then (-135688569 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (6597132826 : Int) else default) else (if code == 29 then (1310061784 : Int) else default)) else (if code < 34 then (if code == 33 then (3434254982 : Int) else default) else (if code < 35 then (if code == 34 then (-6325755688 : Int) else default) else (if code == 35 then (-135688569 : Int) else default)))))

private def g3_7 (code : Nat) : Int :=
  if code < 13 then (if code < 8 then (if code < 6 then (if code < 3 then (if code == 0 then (-814131414 : Int) else default) else (if code == 3 then (-542754276 : Int) else default)) else (if code < 7 then (if code == 6 then (271377138 : Int) else default) else (if code == 7 then (542754276 : Int) else default))) else (if code < 10 then (if code < 9 then (if code == 8 then (271377138 : Int) else default) else (if code == 9 then (814131414 : Int) else default)) else (if code < 12 then (if code == 10 then (-1085508552 : Int) else default) else (if code == 12 then (-271377138 : Int) else default)))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (271377138 : Int) else default) else (if code == 14 then (271377138 : Int) else default)) else (if code < 27 then (if code == 16 then (-271377138 : Int) else default) else (if code == 27 then (-271377138 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (542754276 : Int) else default) else (if code == 29 then (-542754276 : Int) else default)) else (if code < 35 then (if code == 33 then (542754276 : Int) else default) else (if code == 35 then (-271377138 : Int) else default))))

private def g3_8 (code : Nat) : Int :=
  if code < 13 then (if code < 8 then (if code < 6 then (if code < 3 then (if code == 0 then (-407065707 : Int) else default) else (if code == 3 then (-271377138 : Int) else default)) else (if code < 7 then (if code == 6 then (135688569 : Int) else default) else (if code == 7 then (271377138 : Int) else default))) else (if code < 10 then (if code < 9 then (if code == 8 then (135688569 : Int) else default) else (if code == 9 then (407065707 : Int) else default)) else (if code < 12 then (if code == 10 then (-542754276 : Int) else default) else (if code == 12 then (-135688569 : Int) else default)))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (135688569 : Int) else default) else (if code == 14 then (135688569 : Int) else default)) else (if code < 27 then (if code == 16 then (-135688569 : Int) else default) else (if code == 27 then (-135688569 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (271377138 : Int) else default) else (if code == 29 then (-271377138 : Int) else default)) else (if code < 35 then (if code == 33 then (271377138 : Int) else default) else (if code == 35 then (-135688569 : Int) else default))))

private def g3_9 (code : Nat) : Int :=
  if code < 12 then (if code < 7 then (if code < 3 then (if code < 2 then (if code == 0 then (-1221197121 : Int) else default) else (if code == 2 then (3162877844 : Int) else default)) else (if code < 5 then (if code == 3 then (-814131414 : Int) else default) else (if code < 6 then (if code == 5 then (-4744316766 : Int) else default) else (if code == 6 then (-1174373215 : Int) else default)))) else (if code < 9 then (if code < 8 then (if code == 7 then (814131414 : Int) else default) else (if code == 8 then (407065707 : Int) else default)) else (if code < 10 then (if code == 9 then (2802636043 : Int) else default) else (if code < 11 then (if code == 10 then (-4791140672 : Int) else default) else (if code == 11 then (-3162877844 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (-1988504629 : Int) else default) else (if code == 13 then (407065707 : Int) else default)) else (if code < 16 then (if code == 14 then (3569943551 : Int) else default) else (if code < 27 then (if code == 16 then (-407065707 : Int) else default) else (if code == 27 then (-407065707 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (-5511624274 : Int) else default) else (if code == 29 then (-2395570336 : Int) else default)) else (if code < 34 then (if code == 33 then (-2348746430 : Int) else default) else (if code < 35 then (if code == 34 then (6325755688 : Int) else default) else (if code == 35 then (-407065707 : Int) else default)))))

private def g3_10 (code : Nat) : Int :=
  if code < 12 then (if code < 7 then (if code < 3 then (if code < 2 then (if code == 0 then (1628262828 : Int) else default) else (if code == 2 then (-6325755688 : Int) else default)) else (if code < 5 then (if code == 3 then (1085508552 : Int) else default) else (if code < 6 then (if code == 5 then (9488633532 : Int) else default) else (if code == 6 then (2620123568 : Int) else default)))) else (if code < 9 then (if code < 8 then (if code == 7 then (-1085508552 : Int) else default) else (if code == 8 then (-542754276 : Int) else default)) else (if code < 10 then (if code == 9 then (-4791140672 : Int) else default) else (if code < 11 then (if code == 10 then (8496772792 : Int) else default) else (if code == 11 then (6325755688 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (3705632120 : Int) else default) else (if code == 13 then (-542754276 : Int) else default)) else (if code < 16 then (if code == 14 then (-6868509964 : Int) else default) else (if code < 27 then (if code == 16 then (542754276 : Int) else default) else (if code == 27 then (542754276 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (11566002824 : Int) else default) else (if code == 29 then (4248386396 : Int) else default)) else (if code < 34 then (if code == 33 then (5240247136 : Int) else default) else (if code < 35 then (if code == 34 then (-12651511376 : Int) else default) else (if code == 35 then (542754276 : Int) else default)))))

private def g3_11 (code : Nat) : Int :=
  if code < 12 then (if code < 9 then (if code < 5 then (if code == 2 then (-6325755688 : Int) else default) else (if code < 6 then (if code == 5 then (9488633532 : Int) else default) else (if code == 6 then (3162877844 : Int) else default))) else (if code < 10 then (if code == 9 then (-3162877844 : Int) else default) else (if code < 11 then (if code == 10 then (6325755688 : Int) else default) else (if code == 11 then (6325755688 : Int) else default)))) else (if code < 29 then (if code < 14 then (if code == 12 then (3162877844 : Int) else default) else (if code < 28 then (if code == 14 then (-6325755688 : Int) else default) else (if code == 28 then (12651511376 : Int) else default))) else (if code < 33 then (if code == 29 then (3162877844 : Int) else default) else (if code < 34 then (if code == 33 then (6325755688 : Int) else default) else (if code == 34 then (-12651511376 : Int) else default))))

private def g3_12 (code : Nat) : Int :=
  if code < 12 then (if code < 7 then (if code < 3 then (if code < 2 then (if code == 0 then (407065707 : Int) else default) else (if code == 2 then (-3162877844 : Int) else default)) else (if code < 5 then (if code == 3 then (271377138 : Int) else default) else (if code < 6 then (if code == 5 then (4744316766 : Int) else default) else (if code == 6 then (1445750353 : Int) else default)))) else (if code < 9 then (if code < 8 then (if code == 7 then (-271377138 : Int) else default) else (if code == 8 then (-135688569 : Int) else default)) else (if code < 10 then (if code == 9 then (-1988504629 : Int) else default) else (if code < 11 then (if code == 10 then (3705632120 : Int) else default) else (if code == 11 then (3162877844 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (1717127491 : Int) else default) else (if code == 13 then (-135688569 : Int) else default)) else (if code < 16 then (if code == 14 then (-3298566413 : Int) else default) else (if code < 27 then (if code == 16 then (135688569 : Int) else default) else (if code == 27 then (135688569 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (6054378550 : Int) else default) else (if code == 29 then (1852816060 : Int) else default)) else (if code < 34 then (if code == 33 then (2891500706 : Int) else default) else (if code < 35 then (if code == 34 then (-6325755688 : Int) else default) else (if code == 35 then (135688569 : Int) else default)))))

private def g3_13 (code : Nat) : Int :=
  if code < 13 then (if code < 8 then (if code < 6 then (if code < 3 then (if code == 0 then (-407065707 : Int) else default) else (if code == 3 then (-271377138 : Int) else default)) else (if code < 7 then (if code == 6 then (135688569 : Int) else default) else (if code == 7 then (271377138 : Int) else default))) else (if code < 10 then (if code < 9 then (if code == 8 then (135688569 : Int) else default) else (if code == 9 then (407065707 : Int) else default)) else (if code < 12 then (if code == 10 then (-542754276 : Int) else default) else (if code == 12 then (-135688569 : Int) else default)))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (135688569 : Int) else default) else (if code == 14 then (135688569 : Int) else default)) else (if code < 27 then (if code == 16 then (-135688569 : Int) else default) else (if code == 27 then (-135688569 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (271377138 : Int) else default) else (if code == 29 then (-271377138 : Int) else default)) else (if code < 35 then (if code == 33 then (271377138 : Int) else default) else (if code == 35 then (-135688569 : Int) else default))))

private def g3_14 (code : Nat) : Int :=
  if code < 12 then (if code < 7 then (if code < 3 then (if code < 2 then (if code == 0 then (-407065707 : Int) else default) else (if code == 2 then (6325755688 : Int) else default)) else (if code < 5 then (if code == 3 then (-271377138 : Int) else default) else (if code < 6 then (if code == 5 then (-9488633532 : Int) else default) else (if code == 6 then (-3027189275 : Int) else default)))) else (if code < 9 then (if code < 8 then (if code == 7 then (271377138 : Int) else default) else (if code == 8 then (135688569 : Int) else default)) else (if code < 10 then (if code == 9 then (3569943551 : Int) else default) else (if code < 11 then (if code == 10 then (-6868509964 : Int) else default) else (if code == 11 then (-6325755688 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (-3298566413 : Int) else default) else (if code == 13 then (135688569 : Int) else default)) else (if code < 16 then (if code == 14 then (6461444257 : Int) else default) else (if code < 27 then (if code == 16 then (-135688569 : Int) else default) else (if code == 27 then (-135688569 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (-12380134238 : Int) else default) else (if code == 29 then (-3434254982 : Int) else default)) else (if code < 34 then (if code == 33 then (-6054378550 : Int) else default) else (if code < 35 then (if code == 34 then (12651511376 : Int) else default) else (if code == 35 then (-135688569 : Int) else default)))))

private def g3_16 (code : Nat) : Int :=
  if code < 13 then (if code < 8 then (if code < 6 then (if code < 3 then (if code == 0 then (407065707 : Int) else default) else (if code == 3 then (271377138 : Int) else default)) else (if code < 7 then (if code == 6 then (-135688569 : Int) else default) else (if code == 7 then (-271377138 : Int) else default))) else (if code < 10 then (if code < 9 then (if code == 8 then (-135688569 : Int) else default) else (if code == 9 then (-407065707 : Int) else default)) else (if code < 12 then (if code == 10 then (542754276 : Int) else default) else (if code == 12 then (135688569 : Int) else default)))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (-135688569 : Int) else default) else (if code == 14 then (-135688569 : Int) else default)) else (if code < 27 then (if code == 16 then (135688569 : Int) else default) else (if code == 27 then (135688569 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (-271377138 : Int) else default) else (if code == 29 then (271377138 : Int) else default)) else (if code < 35 then (if code == 33 then (-271377138 : Int) else default) else (if code == 35 then (135688569 : Int) else default))))

private def g3_27 (code : Nat) : Int :=
  if code < 13 then (if code < 8 then (if code < 6 then (if code < 3 then (if code == 0 then (407065707 : Int) else default) else (if code == 3 then (271377138 : Int) else default)) else (if code < 7 then (if code == 6 then (-135688569 : Int) else default) else (if code == 7 then (-271377138 : Int) else default))) else (if code < 10 then (if code < 9 then (if code == 8 then (-135688569 : Int) else default) else (if code == 9 then (-407065707 : Int) else default)) else (if code < 12 then (if code == 10 then (542754276 : Int) else default) else (if code == 12 then (135688569 : Int) else default)))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (-135688569 : Int) else default) else (if code == 14 then (-135688569 : Int) else default)) else (if code < 27 then (if code == 16 then (135688569 : Int) else default) else (if code == 27 then (135688569 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (-271377138 : Int) else default) else (if code == 29 then (271377138 : Int) else default)) else (if code < 35 then (if code == 33 then (-271377138 : Int) else default) else (if code == 35 then (135688569 : Int) else default))))

private def g3_28 (code : Nat) : Int :=
  if code < 12 then (if code < 7 then (if code < 3 then (if code < 2 then (if code == 0 then (-814131414 : Int) else default) else (if code == 2 then (-12651511376 : Int) else default)) else (if code < 5 then (if code == 3 then (-542754276 : Int) else default) else (if code < 6 then (if code == 5 then (18977267064 : Int) else default) else (if code == 6 then (6597132826 : Int) else default)))) else (if code < 9 then (if code < 8 then (if code == 7 then (542754276 : Int) else default) else (if code == 8 then (271377138 : Int) else default)) else (if code < 10 then (if code == 9 then (-5511624274 : Int) else default) else (if code < 11 then (if code == 10 then (11566002824 : Int) else default) else (if code == 11 then (12651511376 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (6054378550 : Int) else default) else (if code == 13 then (271377138 : Int) else default)) else (if code < 16 then (if code == 14 then (-12380134238 : Int) else default) else (if code < 27 then (if code == 16 then (-271377138 : Int) else default) else (if code == 27 then (-271377138 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (25845777028 : Int) else default) else (if code == 29 then (5783001412 : Int) else default)) else (if code < 34 then (if code == 33 then (13194265652 : Int) else default) else (if code < 35 then (if code == 34 then (-25303022752 : Int) else default) else (if code == 35 then (-271377138 : Int) else default)))))

private def g3_29 (code : Nat) : Int :=
  if code < 12 then (if code < 7 then (if code < 3 then (if code < 2 then (if code == 0 then (814131414 : Int) else default) else (if code == 2 then (-3162877844 : Int) else default)) else (if code < 5 then (if code == 3 then (542754276 : Int) else default) else (if code < 6 then (if code == 5 then (4744316766 : Int) else default) else (if code == 6 then (1310061784 : Int) else default)))) else (if code < 9 then (if code < 8 then (if code == 7 then (-542754276 : Int) else default) else (if code == 8 then (-271377138 : Int) else default)) else (if code < 10 then (if code == 9 then (-2395570336 : Int) else default) else (if code < 11 then (if code == 10 then (4248386396 : Int) else default) else (if code == 11 then (3162877844 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (1852816060 : Int) else default) else (if code == 13 then (-271377138 : Int) else default)) else (if code < 16 then (if code == 14 then (-3434254982 : Int) else default) else (if code < 27 then (if code == 16 then (271377138 : Int) else default) else (if code == 27 then (271377138 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (5783001412 : Int) else default) else (if code == 29 then (2124193198 : Int) else default)) else (if code < 34 then (if code == 33 then (2620123568 : Int) else default) else (if code < 35 then (if code == 34 then (-6325755688 : Int) else default) else (if code == 35 then (271377138 : Int) else default)))))

private def g3_33 (code : Nat) : Int :=
  if code < 12 then (if code < 7 then (if code < 3 then (if code < 2 then (if code == 0 then (-814131414 : Int) else default) else (if code == 2 then (-6325755688 : Int) else default)) else (if code < 5 then (if code == 3 then (-542754276 : Int) else default) else (if code < 6 then (if code == 5 then (9488633532 : Int) else default) else (if code == 6 then (3434254982 : Int) else default)))) else (if code < 9 then (if code < 8 then (if code == 7 then (542754276 : Int) else default) else (if code == 8 then (271377138 : Int) else default)) else (if code < 10 then (if code == 9 then (-2348746430 : Int) else default) else (if code < 11 then (if code == 10 then (5240247136 : Int) else default) else (if code == 11 then (6325755688 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (2891500706 : Int) else default) else (if code == 13 then (271377138 : Int) else default)) else (if code < 16 then (if code == 14 then (-6054378550 : Int) else default) else (if code < 27 then (if code == 16 then (-271377138 : Int) else default) else (if code == 27 then (-271377138 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (13194265652 : Int) else default) else (if code == 29 then (2620123568 : Int) else default)) else (if code < 34 then (if code == 33 then (6868509964 : Int) else default) else (if code < 35 then (if code == 34 then (-12651511376 : Int) else default) else (if code == 35 then (-271377138 : Int) else default)))))

private def g3_34 (code : Nat) : Int :=
  if code < 12 then (if code < 9 then (if code < 5 then (if code == 2 then (12651511376 : Int) else default) else (if code < 6 then (if code == 5 then (-18977267064 : Int) else default) else (if code == 6 then (-6325755688 : Int) else default))) else (if code < 10 then (if code == 9 then (6325755688 : Int) else default) else (if code < 11 then (if code == 10 then (-12651511376 : Int) else default) else (if code == 11 then (-12651511376 : Int) else default)))) else (if code < 29 then (if code < 14 then (if code == 12 then (-6325755688 : Int) else default) else (if code < 28 then (if code == 14 then (12651511376 : Int) else default) else (if code == 28 then (-25303022752 : Int) else default))) else (if code < 33 then (if code == 29 then (-6325755688 : Int) else default) else (if code < 34 then (if code == 33 then (-12651511376 : Int) else default) else (if code == 34 then (25303022752 : Int) else default))))

private def g3_35 (code : Nat) : Int :=
  if code < 13 then (if code < 8 then (if code < 6 then (if code < 3 then (if code == 0 then (407065707 : Int) else default) else (if code == 3 then (271377138 : Int) else default)) else (if code < 7 then (if code == 6 then (-135688569 : Int) else default) else (if code == 7 then (-271377138 : Int) else default))) else (if code < 10 then (if code < 9 then (if code == 8 then (-135688569 : Int) else default) else (if code == 9 then (-407065707 : Int) else default)) else (if code < 12 then (if code == 10 then (542754276 : Int) else default) else (if code == 12 then (135688569 : Int) else default)))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (-135688569 : Int) else default) else (if code == 14 then (-135688569 : Int) else default)) else (if code < 27 then (if code == 16 then (135688569 : Int) else default) else (if code == 27 then (135688569 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (-271377138 : Int) else default) else (if code == 29 then (271377138 : Int) else default)) else (if code < 35 then (if code == 33 then (-271377138 : Int) else default) else (if code == 35 then (135688569 : Int) else default))))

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
  | 13 => g3_13 y
  | 14 => g3_14 y
  | 16 => g3_16 y
  | 27 => g3_27 y
  | 28 => g3_28 y
  | 29 => g3_29 y
  | 33 => g3_33 y
  | 34 => g3_34 y
  | 35 => g3_35 y
  | _ => 0

private def g4_2 (code : Nat) : Int :=
  if code < 12 then (if code < 8 then (if code < 5 then (if code == 2 then (558760869 : Int) else default) else (if code < 6 then (if code == 5 then (-558760869 : Int) else default) else (if code == 6 then (1676282607 : Int) else default))) else (if code < 9 then (if code == 8 then (-1117521738 : Int) else default) else (if code < 11 then (if code == 9 then (-558760869 : Int) else default) else (if code == 11 then (-558760869 : Int) else default)))) else (if code < 28 then (if code < 13 then (if code == 12 then (-1676282607 : Int) else default) else (if code < 14 then (if code == 13 then (2235043476 : Int) else default) else (if code == 14 then (558760869 : Int) else default))) else (if code < 29 then (if code == 28 then (-1676282607 : Int) else default) else (if code < 33 then (if code == 29 then (558760869 : Int) else default) else (if code == 33 then (1676282607 : Int) else default))))

private def g4_5 (code : Nat) : Int :=
  if code < 12 then (if code < 8 then (if code < 5 then (if code == 2 then (-558760869 : Int) else default) else (if code < 6 then (if code == 5 then (558760869 : Int) else default) else (if code == 6 then (-1676282607 : Int) else default))) else (if code < 9 then (if code == 8 then (1117521738 : Int) else default) else (if code < 11 then (if code == 9 then (558760869 : Int) else default) else (if code == 11 then (558760869 : Int) else default)))) else (if code < 28 then (if code < 13 then (if code == 12 then (1676282607 : Int) else default) else (if code < 14 then (if code == 13 then (-2235043476 : Int) else default) else (if code == 14 then (-558760869 : Int) else default))) else (if code < 29 then (if code == 28 then (1676282607 : Int) else default) else (if code < 33 then (if code == 29 then (-558760869 : Int) else default) else (if code == 33 then (-1676282607 : Int) else default))))

private def g4_6 (code : Nat) : Int :=
  if code < 12 then (if code < 8 then (if code < 5 then (if code == 2 then (1676282607 : Int) else default) else (if code < 6 then (if code == 5 then (-1676282607 : Int) else default) else (if code == 6 then (5028847821 : Int) else default))) else (if code < 9 then (if code == 8 then (-3352565214 : Int) else default) else (if code < 11 then (if code == 9 then (-1676282607 : Int) else default) else (if code == 11 then (-1676282607 : Int) else default)))) else (if code < 28 then (if code < 13 then (if code == 12 then (-5028847821 : Int) else default) else (if code < 14 then (if code == 13 then (6705130428 : Int) else default) else (if code == 14 then (1676282607 : Int) else default))) else (if code < 29 then (if code == 28 then (-5028847821 : Int) else default) else (if code < 33 then (if code == 29 then (1676282607 : Int) else default) else (if code == 33 then (5028847821 : Int) else default))))

private def g4_8 (code : Nat) : Int :=
  if code < 12 then (if code < 8 then (if code < 5 then (if code == 2 then (-1117521738 : Int) else default) else (if code < 6 then (if code == 5 then (1117521738 : Int) else default) else (if code == 6 then (-3352565214 : Int) else default))) else (if code < 9 then (if code == 8 then (2235043476 : Int) else default) else (if code < 11 then (if code == 9 then (1117521738 : Int) else default) else (if code == 11 then (1117521738 : Int) else default)))) else (if code < 28 then (if code < 13 then (if code == 12 then (3352565214 : Int) else default) else (if code < 14 then (if code == 13 then (-4470086952 : Int) else default) else (if code == 14 then (-1117521738 : Int) else default))) else (if code < 29 then (if code == 28 then (3352565214 : Int) else default) else (if code < 33 then (if code == 29 then (-1117521738 : Int) else default) else (if code == 33 then (-3352565214 : Int) else default))))

private def g4_9 (code : Nat) : Int :=
  if code < 12 then (if code < 8 then (if code < 5 then (if code == 2 then (-558760869 : Int) else default) else (if code < 6 then (if code == 5 then (558760869 : Int) else default) else (if code == 6 then (-1676282607 : Int) else default))) else (if code < 9 then (if code == 8 then (1117521738 : Int) else default) else (if code < 11 then (if code == 9 then (558760869 : Int) else default) else (if code == 11 then (558760869 : Int) else default)))) else (if code < 28 then (if code < 13 then (if code == 12 then (1676282607 : Int) else default) else (if code < 14 then (if code == 13 then (-2235043476 : Int) else default) else (if code == 14 then (-558760869 : Int) else default))) else (if code < 29 then (if code == 28 then (1676282607 : Int) else default) else (if code < 33 then (if code == 29 then (-558760869 : Int) else default) else (if code == 33 then (-1676282607 : Int) else default))))

private def g4_11 (code : Nat) : Int :=
  if code < 12 then (if code < 8 then (if code < 5 then (if code == 2 then (-558760869 : Int) else default) else (if code < 6 then (if code == 5 then (558760869 : Int) else default) else (if code == 6 then (-1676282607 : Int) else default))) else (if code < 9 then (if code == 8 then (1117521738 : Int) else default) else (if code < 11 then (if code == 9 then (558760869 : Int) else default) else (if code == 11 then (558760869 : Int) else default)))) else (if code < 28 then (if code < 13 then (if code == 12 then (1676282607 : Int) else default) else (if code < 14 then (if code == 13 then (-2235043476 : Int) else default) else (if code == 14 then (-558760869 : Int) else default))) else (if code < 29 then (if code == 28 then (1676282607 : Int) else default) else (if code < 33 then (if code == 29 then (-558760869 : Int) else default) else (if code == 33 then (-1676282607 : Int) else default))))

private def g4_12 (code : Nat) : Int :=
  if code < 12 then (if code < 8 then (if code < 5 then (if code == 2 then (-1676282607 : Int) else default) else (if code < 6 then (if code == 5 then (1676282607 : Int) else default) else (if code == 6 then (-5028847821 : Int) else default))) else (if code < 9 then (if code == 8 then (3352565214 : Int) else default) else (if code < 11 then (if code == 9 then (1676282607 : Int) else default) else (if code == 11 then (1676282607 : Int) else default)))) else (if code < 28 then (if code < 13 then (if code == 12 then (5028847821 : Int) else default) else (if code < 14 then (if code == 13 then (-6705130428 : Int) else default) else (if code == 14 then (-1676282607 : Int) else default))) else (if code < 29 then (if code == 28 then (5028847821 : Int) else default) else (if code < 33 then (if code == 29 then (-1676282607 : Int) else default) else (if code == 33 then (-5028847821 : Int) else default))))

private def g4_13 (code : Nat) : Int :=
  if code < 12 then (if code < 8 then (if code < 5 then (if code == 2 then (2235043476 : Int) else default) else (if code < 6 then (if code == 5 then (-2235043476 : Int) else default) else (if code == 6 then (6705130428 : Int) else default))) else (if code < 9 then (if code == 8 then (-4470086952 : Int) else default) else (if code < 11 then (if code == 9 then (-2235043476 : Int) else default) else (if code == 11 then (-2235043476 : Int) else default)))) else (if code < 28 then (if code < 13 then (if code == 12 then (-6705130428 : Int) else default) else (if code < 14 then (if code == 13 then (8940173904 : Int) else default) else (if code == 14 then (2235043476 : Int) else default))) else (if code < 29 then (if code == 28 then (-6705130428 : Int) else default) else (if code < 33 then (if code == 29 then (2235043476 : Int) else default) else (if code == 33 then (6705130428 : Int) else default))))

private def g4_14 (code : Nat) : Int :=
  if code < 12 then (if code < 8 then (if code < 5 then (if code == 2 then (558760869 : Int) else default) else (if code < 6 then (if code == 5 then (-558760869 : Int) else default) else (if code == 6 then (1676282607 : Int) else default))) else (if code < 9 then (if code == 8 then (-1117521738 : Int) else default) else (if code < 11 then (if code == 9 then (-558760869 : Int) else default) else (if code == 11 then (-558760869 : Int) else default)))) else (if code < 28 then (if code < 13 then (if code == 12 then (-1676282607 : Int) else default) else (if code < 14 then (if code == 13 then (2235043476 : Int) else default) else (if code == 14 then (558760869 : Int) else default))) else (if code < 29 then (if code == 28 then (-1676282607 : Int) else default) else (if code < 33 then (if code == 29 then (558760869 : Int) else default) else (if code == 33 then (1676282607 : Int) else default))))

private def g4_28 (code : Nat) : Int :=
  if code < 12 then (if code < 8 then (if code < 5 then (if code == 2 then (-1676282607 : Int) else default) else (if code < 6 then (if code == 5 then (1676282607 : Int) else default) else (if code == 6 then (-5028847821 : Int) else default))) else (if code < 9 then (if code == 8 then (3352565214 : Int) else default) else (if code < 11 then (if code == 9 then (1676282607 : Int) else default) else (if code == 11 then (1676282607 : Int) else default)))) else (if code < 28 then (if code < 13 then (if code == 12 then (5028847821 : Int) else default) else (if code < 14 then (if code == 13 then (-6705130428 : Int) else default) else (if code == 14 then (-1676282607 : Int) else default))) else (if code < 29 then (if code == 28 then (5028847821 : Int) else default) else (if code < 33 then (if code == 29 then (-1676282607 : Int) else default) else (if code == 33 then (-5028847821 : Int) else default))))

private def g4_29 (code : Nat) : Int :=
  if code < 12 then (if code < 8 then (if code < 5 then (if code == 2 then (558760869 : Int) else default) else (if code < 6 then (if code == 5 then (-558760869 : Int) else default) else (if code == 6 then (1676282607 : Int) else default))) else (if code < 9 then (if code == 8 then (-1117521738 : Int) else default) else (if code < 11 then (if code == 9 then (-558760869 : Int) else default) else (if code == 11 then (-558760869 : Int) else default)))) else (if code < 28 then (if code < 13 then (if code == 12 then (-1676282607 : Int) else default) else (if code < 14 then (if code == 13 then (2235043476 : Int) else default) else (if code == 14 then (558760869 : Int) else default))) else (if code < 29 then (if code == 28 then (-1676282607 : Int) else default) else (if code < 33 then (if code == 29 then (558760869 : Int) else default) else (if code == 33 then (1676282607 : Int) else default))))

private def g4_33 (code : Nat) : Int :=
  if code < 12 then (if code < 8 then (if code < 5 then (if code == 2 then (1676282607 : Int) else default) else (if code < 6 then (if code == 5 then (-1676282607 : Int) else default) else (if code == 6 then (5028847821 : Int) else default))) else (if code < 9 then (if code == 8 then (-3352565214 : Int) else default) else (if code < 11 then (if code == 9 then (-1676282607 : Int) else default) else (if code == 11 then (-1676282607 : Int) else default)))) else (if code < 28 then (if code < 13 then (if code == 12 then (-5028847821 : Int) else default) else (if code < 14 then (if code == 13 then (6705130428 : Int) else default) else (if code == 14 then (1676282607 : Int) else default))) else (if code < 29 then (if code == 28 then (-5028847821 : Int) else default) else (if code < 33 then (if code == 29 then (1676282607 : Int) else default) else (if code == 33 then (5028847821 : Int) else default))))

private def pair4 (x y : Nat) : Int := match x with
  | 2 => g4_2 y
  | 5 => g4_5 y
  | 6 => g4_6 y
  | 8 => g4_8 y
  | 9 => g4_9 y
  | 11 => g4_11 y
  | 12 => g4_12 y
  | 13 => g4_13 y
  | 14 => g4_14 y
  | 28 => g4_28 y
  | 29 => g4_29 y
  | 33 => g4_33 y
  | _ => 0

private def g9_0 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (12977510245 : Int) else default) else (if code == 1 then (3241084672 : Int) else default)) else (if code < 4 then (if code == 3 then (-6534855572 : Int) else default) else (if code == 4 then (13171557 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-6508512458 : Int) else default) else (if code == 7 then (-3201570001 : Int) else default)) else (if code < 11 then (if code == 9 then (9683739345 : Int) else default) else (if code < 12 then (if code == 11 then (-12964338688 : Int) else default) else (if code == 12 then (6468997787 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (-3254256229 : Int) else default) else (if code == 14 then (3293770900 : Int) else default)) else (if code < 17 then (if code == 16 then (-3241084672 : Int) else default) else (if code < 27 then (if code == 17 then (-3241084672 : Int) else default) else (if code == 27 then (3280599343 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (-26343114 : Int) else default) else (if code == 29 then (-3267427786 : Int) else default)) else (if code < 34 then (if code == 33 then (13171557 : Int) else default) else (if code < 35 then (if code == 34 then (3214741558 : Int) else default) else (if code == 35 then (-9696910902 : Int) else default)))))

private def g9_1 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (3241084672 : Int) else default) else (if code == 1 then (810271168 : Int) else default)) else (if code < 6 then (if code == 3 then (-1620542336 : Int) else default) else (if code == 6 then (-1620542336 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (-810271168 : Int) else default) else (if code == 9 then (2430813504 : Int) else default)) else (if code < 12 then (if code == 11 then (-3241084672 : Int) else default) else (if code == 12 then (1620542336 : Int) else default)))) else (if code < 27 then (if code < 16 then (if code < 14 then (if code == 13 then (-810271168 : Int) else default) else (if code == 14 then (810271168 : Int) else default)) else (if code < 17 then (if code == 16 then (-810271168 : Int) else default) else (if code == 17 then (-810271168 : Int) else default))) else (if code < 34 then (if code < 29 then (if code == 27 then (810271168 : Int) else default) else (if code == 29 then (-810271168 : Int) else default)) else (if code < 35 then (if code == 34 then (810271168 : Int) else default) else (if code == 35 then (-2430813504 : Int) else default))))

private def g9_3 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-6534855572 : Int) else default) else (if code == 1 then (-1620542336 : Int) else default)) else (if code < 4 then (if code == 3 then (3451829584 : Int) else default) else (if code == 4 then (-52686228 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (3346457128 : Int) else default) else (if code == 7 then (1462483652 : Int) else default)) else (if code < 11 then (if code == 9 then (-4703568324 : Int) else default) else (if code < 12 then (if code == 11 then (6482169344 : Int) else default) else (if code == 12 then (-3188398444 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (1673228564 : Int) else default) else (if code == 14 then (-1831287248 : Int) else default)) else (if code < 17 then (if code == 16 then (1620542336 : Int) else default) else (if code < 27 then (if code == 17 then (1620542336 : Int) else default) else (if code == 27 then (-1778601020 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (105372456 : Int) else default) else (if code == 29 then (1725914792 : Int) else default)) else (if code < 34 then (if code == 33 then (-52686228 : Int) else default) else (if code < 35 then (if code == 34 then (-1515169880 : Int) else default) else (if code == 35 then (4756254552 : Int) else default)))))

private def g9_4 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code == 0 then (13171557 : Int) else default) else (if code < 4 then (if code == 3 then (-52686228 : Int) else default) else (if code == 4 then (13171557 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-26343114 : Int) else default) else (if code == 7 then (39514671 : Int) else default)) else (if code < 12 then (if code == 9 then (-39514671 : Int) else default) else (if code == 12 then (-13171557 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code < 14 then (if code == 13 then (-13171557 : Int) else default) else (if code == 14 then (52686228 : Int) else default)) else (if code < 28 then (if code == 27 then (39514671 : Int) else default) else (if code == 28 then (-26343114 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 29 then (-26343114 : Int) else default) else (if code == 33 then (13171557 : Int) else default)) else (if code < 35 then (if code == 34 then (-26343114 : Int) else default) else (if code == 35 then (26343114 : Int) else default))))

private def g9_6 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-6508512458 : Int) else default) else (if code == 1 then (-1620542336 : Int) else default)) else (if code < 4 then (if code == 3 then (3346457128 : Int) else default) else (if code == 4 then (-26343114 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (3293770900 : Int) else default) else (if code == 7 then (1541512994 : Int) else default)) else (if code < 11 then (if code == 9 then (-4782597666 : Int) else default) else (if code < 12 then (if code == 11 then (6482169344 : Int) else default) else (if code == 12 then (-3214741558 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (1646885450 : Int) else default) else (if code == 14 then (-1725914792 : Int) else default)) else (if code < 17 then (if code == 16 then (1620542336 : Int) else default) else (if code < 27 then (if code == 17 then (1620542336 : Int) else default) else (if code == 27 then (-1699571678 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (52686228 : Int) else default) else (if code == 29 then (1673228564 : Int) else default)) else (if code < 34 then (if code == 33 then (-26343114 : Int) else default) else (if code < 35 then (if code == 34 then (-1567856108 : Int) else default) else (if code == 35 then (4808940780 : Int) else default)))))

private def g9_7 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-3201570001 : Int) else default) else (if code == 1 then (-810271168 : Int) else default)) else (if code < 4 then (if code == 3 then (1462483652 : Int) else default) else (if code == 4 then (39514671 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (1541512994 : Int) else default) else (if code == 7 then (928815181 : Int) else default)) else (if code < 11 then (if code == 9 then (-2549357517 : Int) else default) else (if code < 12 then (if code == 11 then (3241084672 : Int) else default) else (if code == 12 then (-1660057007 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (770756497 : Int) else default) else (if code == 14 then (-652212484 : Int) else default)) else (if code < 17 then (if code == 16 then (810271168 : Int) else default) else (if code < 27 then (if code == 17 then (810271168 : Int) else default) else (if code == 27 then (-691727155 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (-79029342 : Int) else default) else (if code == 29 then (731241826 : Int) else default)) else (if code < 34 then (if code == 33 then (39514671 : Int) else default) else (if code < 35 then (if code == 34 then (-889300510 : Int) else default) else (if code == 35 then (2509842846 : Int) else default)))))

private def g9_9 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (9683739345 : Int) else default) else (if code == 1 then (2430813504 : Int) else default)) else (if code < 4 then (if code == 3 then (-4703568324 : Int) else default) else (if code == 4 then (-39514671 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-4782597666 : Int) else default) else (if code == 7 then (-2549357517 : Int) else default)) else (if code < 11 then (if code == 9 then (7410984525 : Int) else default) else (if code < 12 then (if code == 11 then (-9723254016 : Int) else default) else (if code == 12 then (4901141679 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (-2391298833 : Int) else default) else (if code == 14 then (2272754820 : Int) else default)) else (if code < 17 then (if code == 16 then (-2430813504 : Int) else default) else (if code < 27 then (if code == 17 then (-2430813504 : Int) else default) else (if code == 27 then (2312269491 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (79029342 : Int) else default) else (if code == 29 then (-2351784162 : Int) else default)) else (if code < 34 then (if code == 33 then (-39514671 : Int) else default) else (if code < 35 then (if code == 34 then (2509842846 : Int) else default) else (if code == 35 then (-7371469854 : Int) else default)))))

private def g9_11 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-12964338688 : Int) else default) else (if code == 1 then (-3241084672 : Int) else default)) else (if code < 6 then (if code == 3 then (6482169344 : Int) else default) else (if code == 6 then (6482169344 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (3241084672 : Int) else default) else (if code == 9 then (-9723254016 : Int) else default)) else (if code < 12 then (if code == 11 then (12964338688 : Int) else default) else (if code == 12 then (-6482169344 : Int) else default)))) else (if code < 27 then (if code < 16 then (if code < 14 then (if code == 13 then (3241084672 : Int) else default) else (if code == 14 then (-3241084672 : Int) else default)) else (if code < 17 then (if code == 16 then (3241084672 : Int) else default) else (if code == 17 then (3241084672 : Int) else default))) else (if code < 34 then (if code < 29 then (if code == 27 then (-3241084672 : Int) else default) else (if code == 29 then (3241084672 : Int) else default)) else (if code < 35 then (if code == 34 then (-3241084672 : Int) else default) else (if code == 35 then (9723254016 : Int) else default))))

private def g9_12 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (6468997787 : Int) else default) else (if code == 1 then (1620542336 : Int) else default)) else (if code < 4 then (if code == 3 then (-3188398444 : Int) else default) else (if code == 4 then (-13171557 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-3214741558 : Int) else default) else (if code == 7 then (-1660057007 : Int) else default)) else (if code < 11 then (if code == 9 then (4901141679 : Int) else default) else (if code < 12 then (if code == 11 then (-6482169344 : Int) else default) else (if code == 12 then (3254256229 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (-1607370779 : Int) else default) else (if code == 14 then (1567856108 : Int) else default)) else (if code < 17 then (if code == 16 then (-1620542336 : Int) else default) else (if code < 27 then (if code == 17 then (-1620542336 : Int) else default) else (if code == 27 then (1581027665 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (26343114 : Int) else default) else (if code == 29 then (-1594199222 : Int) else default)) else (if code < 34 then (if code == 33 then (-13171557 : Int) else default) else (if code < 35 then (if code == 34 then (1646885450 : Int) else default) else (if code == 35 then (-4887970122 : Int) else default)))))

private def g9_13 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-3254256229 : Int) else default) else (if code == 1 then (-810271168 : Int) else default)) else (if code < 4 then (if code == 3 then (1673228564 : Int) else default) else (if code == 4 then (-13171557 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (1646885450 : Int) else default) else (if code == 7 then (770756497 : Int) else default)) else (if code < 11 then (if code == 9 then (-2391298833 : Int) else default) else (if code < 12 then (if code == 11 then (3241084672 : Int) else default) else (if code == 12 then (-1607370779 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (823442725 : Int) else default) else (if code == 14 then (-862957396 : Int) else default)) else (if code < 17 then (if code == 16 then (810271168 : Int) else default) else (if code < 27 then (if code == 17 then (810271168 : Int) else default) else (if code == 27 then (-849785839 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (26343114 : Int) else default) else (if code == 29 then (836614282 : Int) else default)) else (if code < 34 then (if code == 33 then (-13171557 : Int) else default) else (if code < 35 then (if code == 34 then (-783928054 : Int) else default) else (if code == 35 then (2404470390 : Int) else default)))))

private def g9_14 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (3293770900 : Int) else default) else (if code == 1 then (810271168 : Int) else default)) else (if code < 4 then (if code == 3 then (-1831287248 : Int) else default) else (if code == 4 then (52686228 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-1725914792 : Int) else default) else (if code == 7 then (-652212484 : Int) else default)) else (if code < 11 then (if code == 9 then (2272754820 : Int) else default) else (if code < 12 then (if code == 11 then (-3241084672 : Int) else default) else (if code == 12 then (1567856108 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (-862957396 : Int) else default) else (if code == 14 then (1021016080 : Int) else default)) else (if code < 17 then (if code == 16 then (-810271168 : Int) else default) else (if code < 27 then (if code == 17 then (-810271168 : Int) else default) else (if code == 27 then (968329852 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (-105372456 : Int) else default) else (if code == 29 then (-915643624 : Int) else default)) else (if code < 34 then (if code == 33 then (52686228 : Int) else default) else (if code < 35 then (if code == 34 then (704898712 : Int) else default) else (if code == 35 then (-2325441048 : Int) else default)))))

private def g9_16 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-3241084672 : Int) else default) else (if code == 1 then (-810271168 : Int) else default)) else (if code < 6 then (if code == 3 then (1620542336 : Int) else default) else (if code == 6 then (1620542336 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (810271168 : Int) else default) else (if code == 9 then (-2430813504 : Int) else default)) else (if code < 12 then (if code == 11 then (3241084672 : Int) else default) else (if code == 12 then (-1620542336 : Int) else default)))) else (if code < 27 then (if code < 16 then (if code < 14 then (if code == 13 then (810271168 : Int) else default) else (if code == 14 then (-810271168 : Int) else default)) else (if code < 17 then (if code == 16 then (810271168 : Int) else default) else (if code == 17 then (810271168 : Int) else default))) else (if code < 34 then (if code < 29 then (if code == 27 then (-810271168 : Int) else default) else (if code == 29 then (810271168 : Int) else default)) else (if code < 35 then (if code == 34 then (-810271168 : Int) else default) else (if code == 35 then (2430813504 : Int) else default))))

private def g9_17 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-3241084672 : Int) else default) else (if code == 1 then (-810271168 : Int) else default)) else (if code < 6 then (if code == 3 then (1620542336 : Int) else default) else (if code == 6 then (1620542336 : Int) else default))) else (if code < 11 then (if code < 9 then (if code == 7 then (810271168 : Int) else default) else (if code == 9 then (-2430813504 : Int) else default)) else (if code < 12 then (if code == 11 then (3241084672 : Int) else default) else (if code == 12 then (-1620542336 : Int) else default)))) else (if code < 27 then (if code < 16 then (if code < 14 then (if code == 13 then (810271168 : Int) else default) else (if code == 14 then (-810271168 : Int) else default)) else (if code < 17 then (if code == 16 then (810271168 : Int) else default) else (if code == 17 then (810271168 : Int) else default))) else (if code < 34 then (if code < 29 then (if code == 27 then (-810271168 : Int) else default) else (if code == 29 then (810271168 : Int) else default)) else (if code < 35 then (if code == 34 then (-810271168 : Int) else default) else (if code == 35 then (2430813504 : Int) else default))))

private def g9_27 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (3280599343 : Int) else default) else (if code == 1 then (810271168 : Int) else default)) else (if code < 4 then (if code == 3 then (-1778601020 : Int) else default) else (if code == 4 then (39514671 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-1699571678 : Int) else default) else (if code == 7 then (-691727155 : Int) else default)) else (if code < 11 then (if code == 9 then (2312269491 : Int) else default) else (if code < 12 then (if code == 11 then (-3241084672 : Int) else default) else (if code == 12 then (1581027665 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (-849785839 : Int) else default) else (if code == 14 then (968329852 : Int) else default)) else (if code < 17 then (if code == 16 then (-810271168 : Int) else default) else (if code < 27 then (if code == 17 then (-810271168 : Int) else default) else (if code == 27 then (928815181 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (-79029342 : Int) else default) else (if code == 29 then (-889300510 : Int) else default)) else (if code < 34 then (if code == 33 then (39514671 : Int) else default) else (if code < 35 then (if code == 34 then (731241826 : Int) else default) else (if code == 35 then (-2351784162 : Int) else default)))))

private def g9_28 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code == 0 then (-26343114 : Int) else default) else (if code < 4 then (if code == 3 then (105372456 : Int) else default) else (if code == 4 then (-26343114 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (52686228 : Int) else default) else (if code == 7 then (-79029342 : Int) else default)) else (if code < 12 then (if code == 9 then (79029342 : Int) else default) else (if code == 12 then (26343114 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code < 14 then (if code == 13 then (26343114 : Int) else default) else (if code == 14 then (-105372456 : Int) else default)) else (if code < 28 then (if code == 27 then (-79029342 : Int) else default) else (if code == 28 then (52686228 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 29 then (52686228 : Int) else default) else (if code == 33 then (-26343114 : Int) else default)) else (if code < 35 then (if code == 34 then (52686228 : Int) else default) else (if code == 35 then (-52686228 : Int) else default))))

private def g9_29 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-3267427786 : Int) else default) else (if code == 1 then (-810271168 : Int) else default)) else (if code < 4 then (if code == 3 then (1725914792 : Int) else default) else (if code == 4 then (-26343114 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (1673228564 : Int) else default) else (if code == 7 then (731241826 : Int) else default)) else (if code < 11 then (if code == 9 then (-2351784162 : Int) else default) else (if code < 12 then (if code == 11 then (3241084672 : Int) else default) else (if code == 12 then (-1594199222 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (836614282 : Int) else default) else (if code == 14 then (-915643624 : Int) else default)) else (if code < 17 then (if code == 16 then (810271168 : Int) else default) else (if code < 27 then (if code == 17 then (810271168 : Int) else default) else (if code == 27 then (-889300510 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (52686228 : Int) else default) else (if code == 29 then (862957396 : Int) else default)) else (if code < 34 then (if code == 33 then (-26343114 : Int) else default) else (if code < 35 then (if code == 34 then (-757584940 : Int) else default) else (if code == 35 then (2378127276 : Int) else default)))))

private def g9_33 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code == 0 then (13171557 : Int) else default) else (if code < 4 then (if code == 3 then (-52686228 : Int) else default) else (if code == 4 then (13171557 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-26343114 : Int) else default) else (if code == 7 then (39514671 : Int) else default)) else (if code < 12 then (if code == 9 then (-39514671 : Int) else default) else (if code == 12 then (-13171557 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code < 14 then (if code == 13 then (-13171557 : Int) else default) else (if code == 14 then (52686228 : Int) else default)) else (if code < 28 then (if code == 27 then (39514671 : Int) else default) else (if code == 28 then (-26343114 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 29 then (-26343114 : Int) else default) else (if code == 33 then (13171557 : Int) else default)) else (if code < 35 then (if code == 34 then (-26343114 : Int) else default) else (if code == 35 then (26343114 : Int) else default))))

private def g9_34 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (3214741558 : Int) else default) else (if code == 1 then (810271168 : Int) else default)) else (if code < 4 then (if code == 3 then (-1515169880 : Int) else default) else (if code == 4 then (-26343114 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-1567856108 : Int) else default) else (if code == 7 then (-889300510 : Int) else default)) else (if code < 11 then (if code == 9 then (2509842846 : Int) else default) else (if code < 12 then (if code == 11 then (-3241084672 : Int) else default) else (if code == 12 then (1646885450 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (-783928054 : Int) else default) else (if code == 14 then (704898712 : Int) else default)) else (if code < 17 then (if code == 16 then (-810271168 : Int) else default) else (if code < 27 then (if code == 17 then (-810271168 : Int) else default) else (if code == 27 then (731241826 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (52686228 : Int) else default) else (if code == 29 then (-757584940 : Int) else default)) else (if code < 34 then (if code == 33 then (-26343114 : Int) else default) else (if code < 35 then (if code == 34 then (862957396 : Int) else default) else (if code == 35 then (-2483499732 : Int) else default)))))

private def g9_35 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-9696910902 : Int) else default) else (if code == 1 then (-2430813504 : Int) else default)) else (if code < 4 then (if code == 3 then (4756254552 : Int) else default) else (if code == 4 then (26343114 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (4808940780 : Int) else default) else (if code == 7 then (2509842846 : Int) else default)) else (if code < 11 then (if code == 9 then (-7371469854 : Int) else default) else (if code < 12 then (if code == 11 then (9723254016 : Int) else default) else (if code == 12 then (-4887970122 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (2404470390 : Int) else default) else (if code == 14 then (-2325441048 : Int) else default)) else (if code < 17 then (if code == 16 then (2430813504 : Int) else default) else (if code < 27 then (if code == 17 then (2430813504 : Int) else default) else (if code == 27 then (-2351784162 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (-52686228 : Int) else default) else (if code == 29 then (2378127276 : Int) else default)) else (if code < 34 then (if code == 33 then (26343114 : Int) else default) else (if code < 35 then (if code == 34 then (-2483499732 : Int) else default) else (if code == 35 then (7345126740 : Int) else default)))))

private def pair9 (x y : Nat) : Int := match x with
  | 0 => g9_0 y
  | 1 => g9_1 y
  | 3 => g9_3 y
  | 4 => g9_4 y
  | 6 => g9_6 y
  | 7 => g9_7 y
  | 9 => g9_9 y
  | 11 => g9_11 y
  | 12 => g9_12 y
  | 13 => g9_13 y
  | 14 => g9_14 y
  | 16 => g9_16 y
  | 17 => g9_17 y
  | 27 => g9_27 y
  | 28 => g9_28 y
  | 29 => g9_29 y
  | 33 => g9_33 y
  | 34 => g9_34 y
  | 35 => g9_35 y
  | _ => 0

private def g15_0 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 5 then (if code < 2 then (if code == 0 then (17933178467 : Int) else default) else (if code == 2 then (-13133677707 : Int) else default)) else (if code < 6 then (if code == 5 then (5809408242 : Int) else default) else (if code < 7 then (if code == 6 then (-13133677707 : Int) else default) else (if code == 7 then (5809408242 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 8 then (-9599001520 : Int) else default) else (if code == 10 then (-5809408242 : Int) else default)) else (if code < 12 then (if code == 11 then (-5809408242 : Int) else default) else (if code < 13 then (if code == 12 then (-5809408242 : Int) else default) else (if code == 13 then (5809408242 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 15 then (if code == 14 then (16923270985 : Int) else default) else (if code == 15 then (-5809408242 : Int) else default)) else (if code < 17 then (if code == 16 then (16923270985 : Int) else default) else (if code < 27 then (if code == 17 then (-5809408242 : Int) else default) else (if code == 27 then (21722771745 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 28 then (2019814964 : Int) else default) else (if code == 30 then (2019814964 : Int) else default)) else (if code < 32 then (if code == 31 then (-24752494191 : Int) else default) else (if code < 34 then (if code == 32 then (5304454501 : Int) else default) else (if code == 34 then (5304454501 : Int) else default)))))

private def g15_2 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 5 then (if code < 2 then (if code == 0 then (-13133677707 : Int) else default) else (if code == 2 then (18435896621 : Int) else default)) else (if code < 6 then (if code == 5 then (-8482015300 : Int) else default) else (if code < 7 then (if code == 6 then (6145026029 : Int) else default) else (if code == 7 then (736137644 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 8 then (1686432764 : Int) else default) else (if code == 10 then (3872938828 : Int) else default)) else (if code < 12 then (if code == 11 then (3872938828 : Int) else default) else (if code < 13 then (if code == 12 then (3872938828 : Int) else default) else (if code == 13 then (-3872938828 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 15 then (if code == 14 then (-7031237613 : Int) else default) else (if code == 15 then (3872938828 : Int) else default)) else (if code < 17 then (if code == 16 then (-13176672909 : Int) else default) else (if code < 27 then (if code == 17 then (3872938828 : Int) else default) else (if code == 27 then (-10947171643 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 28 then (-12204880188 : Int) else default) else (if code == 30 then (85990404 : Int) else default)) else (if code < 32 then (if code == 31 then (20036338981 : Int) else default) else (if code < 34 then (if code == 32 then (-5430795253 : Int) else default) else (if code == 34 then (714640043 : Int) else default)))))

private def g15_5 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 5 then (if code < 2 then (if code == 0 then (5809408242 : Int) else default) else (if code == 2 then (-8482015300 : Int) else default)) else (if code < 6 then (if code == 5 then (5393276768 : Int) else default) else (if code < 7 then (if code == 6 then (736137644 : Int) else default) else (if code == 7 then (-1520337940 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 8 then (-3872938828 : Int) else default) else (if code == 10 then (-1936469414 : Int) else default)) else (if code < 12 then (if code == 11 then (-1936469414 : Int) else default) else (if code < 13 then (if code == 12 then (-1936469414 : Int) else default) else (if code == 13 then (1936469414 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 15 then (if code == 14 then (3504870006 : Int) else default) else (if code == 15 then (-1936469414 : Int) else default)) else (if code < 17 then (if code == 16 then (8113946478 : Int) else default) else (if code < 27 then (if code == 17 then (-1936469414 : Int) else default) else (if code == 27 then (7745877656 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 28 then (4609076472 : Int) else default) else (if code == 30 then (-4609076472 : Int) else default)) else (if code < 32 then (if code == 31 then (-7745877656 : Int) else default) else (if code < 34 then (if code == 32 then (4241007650 : Int) else default) else (if code == 34 then (-368068822 : Int) else default)))))

private def g15_6 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 5 then (if code < 2 then (if code == 0 then (-13133677707 : Int) else default) else (if code == 2 then (6145026029 : Int) else default)) else (if code < 6 then (if code == 5 then (736137644 : Int) else default) else (if code < 7 then (if code == 6 then (18435896621 : Int) else default) else (if code == 7 then (-8482015300 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 8 then (1686432764 : Int) else default) else (if code == 10 then (3872938828 : Int) else default)) else (if code < 12 then (if code == 11 then (3872938828 : Int) else default) else (if code < 13 then (if code == 12 then (3872938828 : Int) else default) else (if code == 13 then (-3872938828 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 15 then (if code == 14 then (-13176672909 : Int) else default) else (if code == 15 then (3872938828 : Int) else default)) else (if code < 17 then (if code == 16 then (-7031237613 : Int) else default) else (if code < 27 then (if code == 17 then (3872938828 : Int) else default) else (if code == 27 then (-10947171643 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 28 then (85990404 : Int) else default) else (if code == 30 then (-12204880188 : Int) else default)) else (if code < 32 then (if code == 31 then (20036338981 : Int) else default) else (if code < 34 then (if code == 32 then (714640043 : Int) else default) else (if code == 34 then (-5430795253 : Int) else default)))))

private def g15_7 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 5 then (if code < 2 then (if code == 0 then (5809408242 : Int) else default) else (if code == 2 then (736137644 : Int) else default)) else (if code < 6 then (if code == 5 then (-1520337940 : Int) else default) else (if code < 7 then (if code == 6 then (-8482015300 : Int) else default) else (if code == 7 then (5393276768 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 8 then (-3872938828 : Int) else default) else (if code == 10 then (-1936469414 : Int) else default)) else (if code < 12 then (if code == 11 then (-1936469414 : Int) else default) else (if code < 13 then (if code == 12 then (-1936469414 : Int) else default) else (if code == 13 then (1936469414 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 15 then (if code == 14 then (8113946478 : Int) else default) else (if code == 15 then (-1936469414 : Int) else default)) else (if code < 17 then (if code == 16 then (3504870006 : Int) else default) else (if code < 27 then (if code == 17 then (-1936469414 : Int) else default) else (if code == 27 then (7745877656 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 28 then (-4609076472 : Int) else default) else (if code == 30 then (4609076472 : Int) else default)) else (if code < 32 then (if code == 31 then (-7745877656 : Int) else default) else (if code < 34 then (if code == 32 then (-368068822 : Int) else default) else (if code == 34 then (4241007650 : Int) else default)))))

private def g15_8 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 5 then (if code < 2 then (if code == 0 then (-9599001520 : Int) else default) else (if code == 2 then (1686432764 : Int) else default)) else (if code < 6 then (if code == 5 then (-3872938828 : Int) else default) else (if code < 7 then (if code == 6 then (1686432764 : Int) else default) else (if code == 7 then (-3872938828 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 8 then (15825137512 : Int) else default) else (if code == 10 then (3872938828 : Int) else default)) else (if code < 12 then (if code == 11 then (3872938828 : Int) else default) else (if code < 13 then (if code == 12 then (3872938828 : Int) else default) else (if code == 13 then (-3872938828 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 15 then (if code == 14 then (-13638631448 : Int) else default) else (if code == 15 then (3872938828 : Int) else default)) else (if code < 17 then (if code == 16 then (-13638631448 : Int) else default) else (if code < 27 then (if code == 17 then (3872938828 : Int) else default) else (if code == 27 then (-21551200204 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 28 then (8079259856 : Int) else default) else (if code == 30 then (8079259856 : Int) else default)) else (if code < 32 then (if code == 31 then (9432310420 : Int) else default) else (if code < 34 then (if code == 32 then (-5892753792 : Int) else default) else (if code == 34 then (-5892753792 : Int) else default)))))

private def g15_10 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 5 then (if code < 2 then (if code == 0 then (-5809408242 : Int) else default) else (if code == 2 then (3872938828 : Int) else default)) else (if code < 6 then (if code == 5 then (-1936469414 : Int) else default) else (if code == 6 then (3872938828 : Int) else default))) else (if code < 10 then (if code < 8 then (if code == 7 then (-1936469414 : Int) else default) else (if code == 8 then (3872938828 : Int) else default)) else (if code < 11 then (if code == 10 then (1936469414 : Int) else default) else (if code < 12 then (if code == 11 then (1936469414 : Int) else default) else (if code == 12 then (1936469414 : Int) else default))))) else (if code < 17 then (if code < 15 then (if code < 14 then (if code == 13 then (-1936469414 : Int) else default) else (if code == 14 then (-5809408242 : Int) else default)) else (if code < 16 then (if code == 15 then (1936469414 : Int) else default) else (if code == 16 then (-5809408242 : Int) else default))) else (if code < 31 then (if code < 27 then (if code == 17 then (1936469414 : Int) else default) else (if code == 27 then (-7745877656 : Int) else default)) else (if code < 32 then (if code == 31 then (7745877656 : Int) else default) else (if code < 34 then (if code == 32 then (-1936469414 : Int) else default) else (if code == 34 then (-1936469414 : Int) else default)))))

private def g15_11 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 5 then (if code < 2 then (if code == 0 then (-5809408242 : Int) else default) else (if code == 2 then (3872938828 : Int) else default)) else (if code < 6 then (if code == 5 then (-1936469414 : Int) else default) else (if code == 6 then (3872938828 : Int) else default))) else (if code < 10 then (if code < 8 then (if code == 7 then (-1936469414 : Int) else default) else (if code == 8 then (3872938828 : Int) else default)) else (if code < 11 then (if code == 10 then (1936469414 : Int) else default) else (if code < 12 then (if code == 11 then (1936469414 : Int) else default) else (if code == 12 then (1936469414 : Int) else default))))) else (if code < 17 then (if code < 15 then (if code < 14 then (if code == 13 then (-1936469414 : Int) else default) else (if code == 14 then (-5809408242 : Int) else default)) else (if code < 16 then (if code == 15 then (1936469414 : Int) else default) else (if code == 16 then (-5809408242 : Int) else default))) else (if code < 31 then (if code < 27 then (if code == 17 then (1936469414 : Int) else default) else (if code == 27 then (-7745877656 : Int) else default)) else (if code < 32 then (if code == 31 then (7745877656 : Int) else default) else (if code < 34 then (if code == 32 then (-1936469414 : Int) else default) else (if code == 34 then (-1936469414 : Int) else default)))))

private def g15_12 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 5 then (if code < 2 then (if code == 0 then (-5809408242 : Int) else default) else (if code == 2 then (3872938828 : Int) else default)) else (if code < 6 then (if code == 5 then (-1936469414 : Int) else default) else (if code == 6 then (3872938828 : Int) else default))) else (if code < 10 then (if code < 8 then (if code == 7 then (-1936469414 : Int) else default) else (if code == 8 then (3872938828 : Int) else default)) else (if code < 11 then (if code == 10 then (1936469414 : Int) else default) else (if code < 12 then (if code == 11 then (1936469414 : Int) else default) else (if code == 12 then (1936469414 : Int) else default))))) else (if code < 17 then (if code < 15 then (if code < 14 then (if code == 13 then (-1936469414 : Int) else default) else (if code == 14 then (-5809408242 : Int) else default)) else (if code < 16 then (if code == 15 then (1936469414 : Int) else default) else (if code == 16 then (-5809408242 : Int) else default))) else (if code < 31 then (if code < 27 then (if code == 17 then (1936469414 : Int) else default) else (if code == 27 then (-7745877656 : Int) else default)) else (if code < 32 then (if code == 31 then (7745877656 : Int) else default) else (if code < 34 then (if code == 32 then (-1936469414 : Int) else default) else (if code == 34 then (-1936469414 : Int) else default)))))

private def g15_13 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 5 then (if code < 2 then (if code == 0 then (5809408242 : Int) else default) else (if code == 2 then (-3872938828 : Int) else default)) else (if code < 6 then (if code == 5 then (1936469414 : Int) else default) else (if code == 6 then (-3872938828 : Int) else default))) else (if code < 10 then (if code < 8 then (if code == 7 then (1936469414 : Int) else default) else (if code == 8 then (-3872938828 : Int) else default)) else (if code < 11 then (if code == 10 then (-1936469414 : Int) else default) else (if code < 12 then (if code == 11 then (-1936469414 : Int) else default) else (if code == 12 then (-1936469414 : Int) else default))))) else (if code < 17 then (if code < 15 then (if code < 14 then (if code == 13 then (1936469414 : Int) else default) else (if code == 14 then (5809408242 : Int) else default)) else (if code < 16 then (if code == 15 then (-1936469414 : Int) else default) else (if code == 16 then (5809408242 : Int) else default))) else (if code < 31 then (if code < 27 then (if code == 17 then (-1936469414 : Int) else default) else (if code == 27 then (7745877656 : Int) else default)) else (if code < 32 then (if code == 31 then (-7745877656 : Int) else default) else (if code < 34 then (if code == 32 then (1936469414 : Int) else default) else (if code == 34 then (1936469414 : Int) else default)))))

private def g15_14 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 5 then (if code < 2 then (if code == 0 then (16923270985 : Int) else default) else (if code == 2 then (-7031237613 : Int) else default)) else (if code < 6 then (if code == 5 then (3504870006 : Int) else default) else (if code < 7 then (if code == 6 then (-13176672909 : Int) else default) else (if code == 7 then (8113946478 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 8 then (-13638631448 : Int) else default) else (if code == 10 then (-5809408242 : Int) else default)) else (if code < 12 then (if code == 11 then (-5809408242 : Int) else default) else (if code < 13 then (if code == 12 then (-5809408242 : Int) else default) else (if code == 13 then (5809408242 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 15 then (if code == 14 then (19469537291 : Int) else default) else (if code == 15 then (-5809408242 : Int) else default)) else (if code < 17 then (if code == 16 then (16396819643 : Int) else default) else (if code < 27 then (if code == 17 then (-5809408242 : Int) else default) else (if code == 27 then (24752494191 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 28 then (-5092532612 : Int) else default) else (if code == 30 then (1052902684 : Int) else default)) else (if code < 32 then (if code == 31 then (-21722771745 : Int) else default) else (if code < 34 then (if code == 32 then (4778003159 : Int) else default) else (if code == 34 then (7850720807 : Int) else default)))))

private def g15_15 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 5 then (if code < 2 then (if code == 0 then (-5809408242 : Int) else default) else (if code == 2 then (3872938828 : Int) else default)) else (if code < 6 then (if code == 5 then (-1936469414 : Int) else default) else (if code == 6 then (3872938828 : Int) else default))) else (if code < 10 then (if code < 8 then (if code == 7 then (-1936469414 : Int) else default) else (if code == 8 then (3872938828 : Int) else default)) else (if code < 11 then (if code == 10 then (1936469414 : Int) else default) else (if code < 12 then (if code == 11 then (1936469414 : Int) else default) else (if code == 12 then (1936469414 : Int) else default))))) else (if code < 17 then (if code < 15 then (if code < 14 then (if code == 13 then (-1936469414 : Int) else default) else (if code == 14 then (-5809408242 : Int) else default)) else (if code < 16 then (if code == 15 then (1936469414 : Int) else default) else (if code == 16 then (-5809408242 : Int) else default))) else (if code < 31 then (if code < 27 then (if code == 17 then (1936469414 : Int) else default) else (if code == 27 then (-7745877656 : Int) else default)) else (if code < 32 then (if code == 31 then (7745877656 : Int) else default) else (if code < 34 then (if code == 32 then (-1936469414 : Int) else default) else (if code == 34 then (-1936469414 : Int) else default)))))

private def g15_16 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 5 then (if code < 2 then (if code == 0 then (16923270985 : Int) else default) else (if code == 2 then (-13176672909 : Int) else default)) else (if code < 6 then (if code == 5 then (8113946478 : Int) else default) else (if code < 7 then (if code == 6 then (-7031237613 : Int) else default) else (if code == 7 then (3504870006 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 8 then (-13638631448 : Int) else default) else (if code == 10 then (-5809408242 : Int) else default)) else (if code < 12 then (if code == 11 then (-5809408242 : Int) else default) else (if code < 13 then (if code == 12 then (-5809408242 : Int) else default) else (if code == 13 then (5809408242 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 15 then (if code == 14 then (16396819643 : Int) else default) else (if code == 15 then (-5809408242 : Int) else default)) else (if code < 17 then (if code == 16 then (19469537291 : Int) else default) else (if code < 27 then (if code == 17 then (-5809408242 : Int) else default) else (if code == 27 then (24752494191 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 28 then (1052902684 : Int) else default) else (if code == 30 then (-5092532612 : Int) else default)) else (if code < 32 then (if code == 31 then (-21722771745 : Int) else default) else (if code < 34 then (if code == 32 then (7850720807 : Int) else default) else (if code == 34 then (4778003159 : Int) else default)))))

private def g15_17 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 5 then (if code < 2 then (if code == 0 then (-5809408242 : Int) else default) else (if code == 2 then (3872938828 : Int) else default)) else (if code < 6 then (if code == 5 then (-1936469414 : Int) else default) else (if code == 6 then (3872938828 : Int) else default))) else (if code < 10 then (if code < 8 then (if code == 7 then (-1936469414 : Int) else default) else (if code == 8 then (3872938828 : Int) else default)) else (if code < 11 then (if code == 10 then (1936469414 : Int) else default) else (if code < 12 then (if code == 11 then (1936469414 : Int) else default) else (if code == 12 then (1936469414 : Int) else default))))) else (if code < 17 then (if code < 15 then (if code < 14 then (if code == 13 then (-1936469414 : Int) else default) else (if code == 14 then (-5809408242 : Int) else default)) else (if code < 16 then (if code == 15 then (1936469414 : Int) else default) else (if code == 16 then (-5809408242 : Int) else default))) else (if code < 31 then (if code < 27 then (if code == 17 then (1936469414 : Int) else default) else (if code == 27 then (-7745877656 : Int) else default)) else (if code < 32 then (if code == 31 then (7745877656 : Int) else default) else (if code < 34 then (if code == 32 then (-1936469414 : Int) else default) else (if code == 34 then (-1936469414 : Int) else default)))))

private def g15_27 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 5 then (if code < 2 then (if code == 0 then (21722771745 : Int) else default) else (if code == 2 then (-10947171643 : Int) else default)) else (if code < 6 then (if code == 5 then (7745877656 : Int) else default) else (if code < 7 then (if code == 6 then (-10947171643 : Int) else default) else (if code == 7 then (7745877656 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 8 then (-21551200204 : Int) else default) else (if code == 10 then (-7745877656 : Int) else default)) else (if code < 12 then (if code == 11 then (-7745877656 : Int) else default) else (if code < 13 then (if code == 12 then (-7745877656 : Int) else default) else (if code == 13 then (7745877656 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 15 then (if code == 14 then (24752494191 : Int) else default) else (if code == 15 then (-7745877656 : Int) else default)) else (if code < 17 then (if code == 16 then (24752494191 : Int) else default) else (if code < 27 then (if code == 17 then (-7745877656 : Int) else default) else (if code == 27 then (35528094293 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 28 then (-6059444892 : Int) else default) else (if code == 30 then (-6059444892 : Int) else default)) else (if code < 32 then (if code == 31 then (-26438926955 : Int) else default) else (if code < 34 then (if code == 32 then (9260738879 : Int) else default) else (if code == 34 then (9260738879 : Int) else default)))))

private def g15_28 (code : Nat) : Int :=
  if code < 16 then (if code < 6 then (if code < 2 then (if code == 0 then (2019814964 : Int) else default) else (if code < 5 then (if code == 2 then (-12204880188 : Int) else default) else (if code == 5 then (4609076472 : Int) else default))) else (if code < 8 then (if code < 7 then (if code == 6 then (85990404 : Int) else default) else (if code == 7 then (-4609076472 : Int) else default)) else (if code < 14 then (if code == 8 then (8079259856 : Int) else default) else (if code == 14 then (-5092532612 : Int) else default)))) else (if code < 30 then (if code < 27 then (if code == 16 then (1052902684 : Int) else default) else (if code < 28 then (if code == 27 then (-6059444892 : Int) else default) else (if code == 28 then (14224695152 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (1933824560 : Int) else default) else (if code == 31 then (-6059444892 : Int) else default)) else (if code < 34 then (if code == 32 then (1052902684 : Int) else default) else (if code == 34 then (-5092532612 : Int) else default))))

private def g15_30 (code : Nat) : Int :=
  if code < 16 then (if code < 6 then (if code < 2 then (if code == 0 then (2019814964 : Int) else default) else (if code < 5 then (if code == 2 then (85990404 : Int) else default) else (if code == 5 then (-4609076472 : Int) else default))) else (if code < 8 then (if code < 7 then (if code == 6 then (-12204880188 : Int) else default) else (if code == 7 then (4609076472 : Int) else default)) else (if code < 14 then (if code == 8 then (8079259856 : Int) else default) else (if code == 14 then (1052902684 : Int) else default)))) else (if code < 30 then (if code < 27 then (if code == 16 then (-5092532612 : Int) else default) else (if code < 28 then (if code == 27 then (-6059444892 : Int) else default) else (if code == 28 then (1933824560 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (14224695152 : Int) else default) else (if code == 31 then (-6059444892 : Int) else default)) else (if code < 34 then (if code == 32 then (-5092532612 : Int) else default) else (if code == 34 then (1052902684 : Int) else default))))

private def g15_31 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 5 then (if code < 2 then (if code == 0 then (-24752494191 : Int) else default) else (if code == 2 then (20036338981 : Int) else default)) else (if code < 6 then (if code == 5 then (-7745877656 : Int) else default) else (if code < 7 then (if code == 6 then (20036338981 : Int) else default) else (if code == 7 then (-7745877656 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 8 then (9432310420 : Int) else default) else (if code == 10 then (7745877656 : Int) else default)) else (if code < 12 then (if code == 11 then (7745877656 : Int) else default) else (if code < 13 then (if code == 12 then (7745877656 : Int) else default) else (if code == 13 then (-7745877656 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 15 then (if code == 14 then (-21722771745 : Int) else default) else (if code == 15 then (7745877656 : Int) else default)) else (if code < 17 then (if code == 16 then (-21722771745 : Int) else default) else (if code < 27 then (if code == 17 then (7745877656 : Int) else default) else (if code == 27 then (-26438926955 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 28 then (-6059444892 : Int) else default) else (if code == 30 then (-6059444892 : Int) else default)) else (if code < 32 then (if code == 31 then (35528094293 : Int) else default) else (if code < 34 then (if code == 32 then (-6231016433 : Int) else default) else (if code == 34 then (-6231016433 : Int) else default)))))

private def g15_32 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 5 then (if code < 2 then (if code == 0 then (5304454501 : Int) else default) else (if code == 2 then (-5430795253 : Int) else default)) else (if code < 6 then (if code == 5 then (4241007650 : Int) else default) else (if code < 7 then (if code == 6 then (714640043 : Int) else default) else (if code == 7 then (-368068822 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 8 then (-5892753792 : Int) else default) else (if code == 10 then (-1936469414 : Int) else default)) else (if code < 12 then (if code == 11 then (-1936469414 : Int) else default) else (if code < 13 then (if code == 12 then (-1936469414 : Int) else default) else (if code == 13 then (1936469414 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 15 then (if code == 14 then (4778003159 : Int) else default) else (if code == 15 then (-1936469414 : Int) else default)) else (if code < 17 then (if code == 16 then (7850720807 : Int) else default) else (if code < 27 then (if code == 17 then (-1936469414 : Int) else default) else (if code == 27 then (9260738879 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 28 then (1052902684 : Int) else default) else (if code == 30 then (-5092532612 : Int) else default)) else (if code < 32 then (if code == 31 then (-6231016433 : Int) else default) else (if code < 34 then (if code == 32 then (3977781979 : Int) else default) else (if code == 34 then (905064331 : Int) else default)))))

private def g15_34 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 5 then (if code < 2 then (if code == 0 then (5304454501 : Int) else default) else (if code == 2 then (714640043 : Int) else default)) else (if code < 6 then (if code == 5 then (-368068822 : Int) else default) else (if code < 7 then (if code == 6 then (-5430795253 : Int) else default) else (if code == 7 then (4241007650 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 8 then (-5892753792 : Int) else default) else (if code == 10 then (-1936469414 : Int) else default)) else (if code < 12 then (if code == 11 then (-1936469414 : Int) else default) else (if code < 13 then (if code == 12 then (-1936469414 : Int) else default) else (if code == 13 then (1936469414 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 15 then (if code == 14 then (7850720807 : Int) else default) else (if code == 15 then (-1936469414 : Int) else default)) else (if code < 17 then (if code == 16 then (4778003159 : Int) else default) else (if code < 27 then (if code == 17 then (-1936469414 : Int) else default) else (if code == 27 then (9260738879 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 28 then (-5092532612 : Int) else default) else (if code == 30 then (1052902684 : Int) else default)) else (if code < 32 then (if code == 31 then (-6231016433 : Int) else default) else (if code < 34 then (if code == 32 then (905064331 : Int) else default) else (if code == 34 then (3977781979 : Int) else default)))))

private def pair15 (x y : Nat) : Int := match x with
  | 0 => g15_0 y
  | 2 => g15_2 y
  | 5 => g15_5 y
  | 6 => g15_6 y
  | 7 => g15_7 y
  | 8 => g15_8 y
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
  | 31 => g15_31 y
  | 32 => g15_32 y
  | 34 => g15_34 y
  | _ => 0

private def g16_0 (code : Nat) : Int :=
  if code < 13 then (if code < 8 then (if code < 2 then (if code == 0 then (3502718858 : Int) else default) else (if code < 6 then (if code == 2 then (3427276256 : Int) else default) else (if code == 6 then (-7156322920 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 8 then (1939965934 : Int) else default) else (if code == 10 then (-8719075844 : Int) else default)) else (if code < 12 then (if code == 11 then (1713638128 : Int) else default) else (if code == 12 then (-3427276256 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 13 then (6929995114 : Int) else default) else (if code == 15 then (8643633242 : Int) else default)) else (if code < 27 then (if code == 17 then (-6929995114 : Int) else default) else (if code == 27 then (-3653604062 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (7156322920 : Int) else default) else (if code == 30 then (-1638195526 : Int) else default)) else (if code < 33 then (if code == 31 then (-1864523332 : Int) else default) else (if code == 33 then (1713638128 : Int) else default))))

private def g16_2 (code : Nat) : Int :=
  if code < 13 then (if code < 10 then (if code < 2 then (if code == 0 then (3427276256 : Int) else default) else (if code < 8 then (if code == 2 then (6854552512 : Int) else default) else (if code == 8 then (-6854552512 : Int) else default))) else (if code < 11 then (if code == 10 then (-10281828768 : Int) else default) else (if code < 12 then (if code == 11 then (3427276256 : Int) else default) else (if code == 12 then (-6854552512 : Int) else default)))) else (if code < 27 then (if code < 15 then (if code == 13 then (10281828768 : Int) else default) else (if code < 17 then (if code == 15 then (13709105024 : Int) else default) else (if code == 17 then (-10281828768 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 27 then (3427276256 : Int) else default) else (if code == 30 then (-6854552512 : Int) else default)) else (if code < 33 then (if code == 31 then (3427276256 : Int) else default) else (if code == 33 then (3427276256 : Int) else default))))

private def g16_6 (code : Nat) : Int :=
  if code < 15 then (if code < 8 then (if code < 6 then (if code == 0 then (-7156322920 : Int) else default) else (if code == 6 then (28625291680 : Int) else default)) else (if code < 10 then (if code == 8 then (-21468968760 : Int) else default) else (if code < 13 then (if code == 10 then (14312645840 : Int) else default) else (if code == 13 then (-7156322920 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code == 15 then (-7156322920 : Int) else default) else (if code < 27 then (if code == 17 then (7156322920 : Int) else default) else (if code == 27 then (21468968760 : Int) else default))) else (if code < 30 then (if code == 28 then (-28625291680 : Int) else default) else (if code < 31 then (if code == 30 then (-7156322920 : Int) else default) else (if code == 31 then (14312645840 : Int) else default))))

private def g16_8 (code : Nat) : Int :=
  if code < 13 then (if code < 8 then (if code < 2 then (if code == 0 then (1939965934 : Int) else default) else (if code < 6 then (if code == 2 then (-6854552512 : Int) else default) else (if code == 6 then (-21468968760 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 8 then (22956279082 : Int) else default) else (if code == 10 then (-452655612 : Int) else default)) else (if code < 12 then (if code == 11 then (-3427276256 : Int) else default) else (if code == 12 then (6854552512 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 13 then (-4914586578 : Int) else default) else (if code == 15 then (-8341862834 : Int) else default)) else (if code < 27 then (if code == 17 then (4914586578 : Int) else default) else (if code == 27 then (-19529002826 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (21468968760 : Int) else default) else (if code == 30 then (12221794702 : Int) else default)) else (if code < 33 then (if code == 31 then (-14161760636 : Int) else default) else (if code == 33 then (-3427276256 : Int) else default))))

private def g16_10 (code : Nat) : Int :=
  if code < 13 then (if code < 8 then (if code < 2 then (if code == 0 then (-8719075844 : Int) else default) else (if code < 6 then (if code == 2 then (-10281828768 : Int) else default) else (if code == 6 then (14312645840 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 8 then (-452655612 : Int) else default) else (if code == 10 then (22579066072 : Int) else default)) else (if code < 12 then (if code == 11 then (-5140914384 : Int) else default) else (if code == 12 then (10281828768 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 13 then (-19000904612 : Int) else default) else (if code == 15 then (-24141818996 : Int) else default)) else (if code < 27 then (if code == 17 then (19000904612 : Int) else default) else (if code == 27 then (5593569996 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (-14312645840 : Int) else default) else (if code == 30 then (6703667308 : Int) else default)) else (if code < 33 then (if code == 31 then (2015408536 : Int) else default) else (if code == 33 then (-5140914384 : Int) else default))))

private def g16_11 (code : Nat) : Int :=
  if code < 13 then (if code < 10 then (if code < 2 then (if code == 0 then (1713638128 : Int) else default) else (if code < 8 then (if code == 2 then (3427276256 : Int) else default) else (if code == 8 then (-3427276256 : Int) else default))) else (if code < 11 then (if code == 10 then (-5140914384 : Int) else default) else (if code < 12 then (if code == 11 then (1713638128 : Int) else default) else (if code == 12 then (-3427276256 : Int) else default)))) else (if code < 27 then (if code < 15 then (if code == 13 then (5140914384 : Int) else default) else (if code < 17 then (if code == 15 then (6854552512 : Int) else default) else (if code == 17 then (-5140914384 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 27 then (1713638128 : Int) else default) else (if code == 30 then (-3427276256 : Int) else default)) else (if code < 33 then (if code == 31 then (1713638128 : Int) else default) else (if code == 33 then (1713638128 : Int) else default))))

private def g16_12 (code : Nat) : Int :=
  if code < 13 then (if code < 10 then (if code < 2 then (if code == 0 then (-3427276256 : Int) else default) else (if code < 8 then (if code == 2 then (-6854552512 : Int) else default) else (if code == 8 then (6854552512 : Int) else default))) else (if code < 11 then (if code == 10 then (10281828768 : Int) else default) else (if code < 12 then (if code == 11 then (-3427276256 : Int) else default) else (if code == 12 then (6854552512 : Int) else default)))) else (if code < 27 then (if code < 15 then (if code == 13 then (-10281828768 : Int) else default) else (if code < 17 then (if code == 15 then (-13709105024 : Int) else default) else (if code == 17 then (10281828768 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 27 then (-3427276256 : Int) else default) else (if code == 30 then (6854552512 : Int) else default)) else (if code < 33 then (if code == 31 then (-3427276256 : Int) else default) else (if code == 33 then (-3427276256 : Int) else default))))

private def g16_13 (code : Nat) : Int :=
  if code < 13 then (if code < 8 then (if code < 2 then (if code == 0 then (6929995114 : Int) else default) else (if code < 6 then (if code == 2 then (10281828768 : Int) else default) else (if code == 6 then (-7156322920 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 8 then (-4914586578 : Int) else default) else (if code == 10 then (-19000904612 : Int) else default)) else (if code < 12 then (if code == 11 then (5140914384 : Int) else default) else (if code == 12 then (-10281828768 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 13 then (17211823882 : Int) else default) else (if code == 15 then (22352738266 : Int) else default)) else (if code < 27 then (if code == 17 then (-17211823882 : Int) else default) else (if code == 27 then (-226327806 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (7156322920 : Int) else default) else (if code == 30 then (-8492748038 : Int) else default)) else (if code < 33 then (if code == 31 then (1562752924 : Int) else default) else (if code == 33 then (5140914384 : Int) else default))))

private def g16_15 (code : Nat) : Int :=
  if code < 13 then (if code < 8 then (if code < 2 then (if code == 0 then (8643633242 : Int) else default) else (if code < 6 then (if code == 2 then (13709105024 : Int) else default) else (if code == 6 then (-7156322920 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 8 then (-8341862834 : Int) else default) else (if code == 10 then (-24141818996 : Int) else default)) else (if code < 12 then (if code == 11 then (6854552512 : Int) else default) else (if code == 12 then (-13709105024 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 13 then (22352738266 : Int) else default) else (if code == 15 then (29207290778 : Int) else default)) else (if code < 27 then (if code == 17 then (-22352738266 : Int) else default) else (if code == 27 then (1487310322 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (7156322920 : Int) else default) else (if code == 30 then (-11920024294 : Int) else default)) else (if code < 33 then (if code == 31 then (3276391052 : Int) else default) else (if code == 33 then (6854552512 : Int) else default))))

private def g16_17 (code : Nat) : Int :=
  if code < 13 then (if code < 8 then (if code < 2 then (if code == 0 then (-6929995114 : Int) else default) else (if code < 6 then (if code == 2 then (-10281828768 : Int) else default) else (if code == 6 then (7156322920 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 8 then (4914586578 : Int) else default) else (if code == 10 then (19000904612 : Int) else default)) else (if code < 12 then (if code == 11 then (-5140914384 : Int) else default) else (if code == 12 then (10281828768 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 13 then (-17211823882 : Int) else default) else (if code == 15 then (-22352738266 : Int) else default)) else (if code < 27 then (if code == 17 then (17211823882 : Int) else default) else (if code == 27 then (226327806 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (-7156322920 : Int) else default) else (if code == 30 then (8492748038 : Int) else default)) else (if code < 33 then (if code == 31 then (-1562752924 : Int) else default) else (if code == 33 then (-5140914384 : Int) else default))))

private def g16_27 (code : Nat) : Int :=
  if code < 13 then (if code < 8 then (if code < 2 then (if code == 0 then (-3653604062 : Int) else default) else (if code < 6 then (if code == 2 then (3427276256 : Int) else default) else (if code == 6 then (21468968760 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 8 then (-19529002826 : Int) else default) else (if code == 10 then (5593569996 : Int) else default)) else (if code < 12 then (if code == 11 then (1713638128 : Int) else default) else (if code == 12 then (-3427276256 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 13 then (-226327806 : Int) else default) else (if code == 15 then (1487310322 : Int) else default)) else (if code < 27 then (if code == 17 then (226327806 : Int) else default) else (if code == 27 then (17815364698 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (-21468968760 : Int) else default) else (if code == 30 then (-8794518446 : Int) else default)) else (if code < 33 then (if code == 31 then (12448122508 : Int) else default) else (if code == 33 then (1713638128 : Int) else default))))

private def g16_28 (code : Nat) : Int :=
  if code < 15 then (if code < 8 then (if code < 6 then (if code == 0 then (7156322920 : Int) else default) else (if code == 6 then (-28625291680 : Int) else default)) else (if code < 10 then (if code == 8 then (21468968760 : Int) else default) else (if code < 13 then (if code == 10 then (-14312645840 : Int) else default) else (if code == 13 then (7156322920 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code == 15 then (7156322920 : Int) else default) else (if code < 27 then (if code == 17 then (-7156322920 : Int) else default) else (if code == 27 then (-21468968760 : Int) else default))) else (if code < 30 then (if code == 28 then (28625291680 : Int) else default) else (if code < 31 then (if code == 30 then (7156322920 : Int) else default) else (if code == 31 then (-14312645840 : Int) else default))))

private def g16_30 (code : Nat) : Int :=
  if code < 13 then (if code < 8 then (if code < 2 then (if code == 0 then (-1638195526 : Int) else default) else (if code < 6 then (if code == 2 then (-6854552512 : Int) else default) else (if code == 6 then (-7156322920 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 8 then (12221794702 : Int) else default) else (if code == 10 then (6703667308 : Int) else default)) else (if code < 12 then (if code == 11 then (-3427276256 : Int) else default) else (if code == 12 then (6854552512 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 13 then (-8492748038 : Int) else default) else (if code == 15 then (-11920024294 : Int) else default)) else (if code < 27 then (if code == 17 then (8492748038 : Int) else default) else (if code == 27 then (-8794518446 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (7156322920 : Int) else default) else (if code == 30 then (8643633242 : Int) else default)) else (if code < 33 then (if code == 31 then (-7005437716 : Int) else default) else (if code == 33 then (-3427276256 : Int) else default))))

private def g16_31 (code : Nat) : Int :=
  if code < 13 then (if code < 8 then (if code < 2 then (if code == 0 then (-1864523332 : Int) else default) else (if code < 6 then (if code == 2 then (3427276256 : Int) else default) else (if code == 6 then (14312645840 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 8 then (-14161760636 : Int) else default) else (if code == 10 then (2015408536 : Int) else default)) else (if code < 12 then (if code == 11 then (1713638128 : Int) else default) else (if code == 12 then (-3427276256 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 13 then (1562752924 : Int) else default) else (if code == 15 then (3276391052 : Int) else default)) else (if code < 27 then (if code == 17 then (-1562752924 : Int) else default) else (if code == 27 then (12448122508 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (-14312645840 : Int) else default) else (if code == 30 then (-7005437716 : Int) else default)) else (if code < 33 then (if code == 31 then (8869961048 : Int) else default) else (if code == 33 then (1713638128 : Int) else default))))

private def g16_33 (code : Nat) : Int :=
  if code < 13 then (if code < 10 then (if code < 2 then (if code == 0 then (1713638128 : Int) else default) else (if code < 8 then (if code == 2 then (3427276256 : Int) else default) else (if code == 8 then (-3427276256 : Int) else default))) else (if code < 11 then (if code == 10 then (-5140914384 : Int) else default) else (if code < 12 then (if code == 11 then (1713638128 : Int) else default) else (if code == 12 then (-3427276256 : Int) else default)))) else (if code < 27 then (if code < 15 then (if code == 13 then (5140914384 : Int) else default) else (if code < 17 then (if code == 15 then (6854552512 : Int) else default) else (if code == 17 then (-5140914384 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 27 then (1713638128 : Int) else default) else (if code == 30 then (-3427276256 : Int) else default)) else (if code < 33 then (if code == 31 then (1713638128 : Int) else default) else (if code == 33 then (1713638128 : Int) else default))))

private def pair16 (x y : Nat) : Int := match x with
  | 0 => g16_0 y
  | 2 => g16_2 y
  | 6 => g16_6 y
  | 8 => g16_8 y
  | 10 => g16_10 y
  | 11 => g16_11 y
  | 12 => g16_12 y
  | 13 => g16_13 y
  | 15 => g16_15 y
  | 17 => g16_17 y
  | 27 => g16_27 y
  | 28 => g16_28 y
  | 30 => g16_30 y
  | 31 => g16_31 y
  | 33 => g16_33 y
  | _ => 0

private def g21_0 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 1 then (if code == 0 then (72447215 : Int) else default) else (if code == 1 then (72447215 : Int) else default)) else (if code < 7 then (if code == 6 then (217341645 : Int) else default) else (if code < 9 then (if code == 7 then (-217341645 : Int) else default) else (if code == 9 then (-144894430 : Int) else default)))) else (if code < 27 then (if code < 12 then (if code == 11 then (-72447215 : Int) else default) else (if code < 15 then (if code == 12 then (144894430 : Int) else default) else (if code == 15 then (144894430 : Int) else default))) else (if code < 28 then (if code == 27 then (-217341645 : Int) else default) else (if code < 29 then (if code == 28 then (289788860 : Int) else default) else (if code == 29 then (72447215 : Int) else default))))

private def g21_1 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 1 then (if code == 0 then (72447215 : Int) else default) else (if code == 1 then (72447215 : Int) else default)) else (if code < 7 then (if code == 6 then (217341645 : Int) else default) else (if code < 9 then (if code == 7 then (-217341645 : Int) else default) else (if code == 9 then (-144894430 : Int) else default)))) else (if code < 27 then (if code < 12 then (if code == 11 then (-72447215 : Int) else default) else (if code < 15 then (if code == 12 then (144894430 : Int) else default) else (if code == 15 then (144894430 : Int) else default))) else (if code < 28 then (if code == 27 then (-217341645 : Int) else default) else (if code < 29 then (if code == 28 then (289788860 : Int) else default) else (if code == 29 then (72447215 : Int) else default))))

private def g21_6 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 1 then (if code == 0 then (217341645 : Int) else default) else (if code == 1 then (217341645 : Int) else default)) else (if code < 7 then (if code == 6 then (652024935 : Int) else default) else (if code < 9 then (if code == 7 then (-652024935 : Int) else default) else (if code == 9 then (-434683290 : Int) else default)))) else (if code < 27 then (if code < 12 then (if code == 11 then (-217341645 : Int) else default) else (if code < 15 then (if code == 12 then (434683290 : Int) else default) else (if code == 15 then (434683290 : Int) else default))) else (if code < 28 then (if code == 27 then (-652024935 : Int) else default) else (if code < 29 then (if code == 28 then (869366580 : Int) else default) else (if code == 29 then (217341645 : Int) else default))))

private def g21_7 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 1 then (if code == 0 then (-217341645 : Int) else default) else (if code == 1 then (-217341645 : Int) else default)) else (if code < 7 then (if code == 6 then (-652024935 : Int) else default) else (if code < 9 then (if code == 7 then (652024935 : Int) else default) else (if code == 9 then (434683290 : Int) else default)))) else (if code < 27 then (if code < 12 then (if code == 11 then (217341645 : Int) else default) else (if code < 15 then (if code == 12 then (-434683290 : Int) else default) else (if code == 15 then (-434683290 : Int) else default))) else (if code < 28 then (if code == 27 then (652024935 : Int) else default) else (if code < 29 then (if code == 28 then (-869366580 : Int) else default) else (if code == 29 then (-217341645 : Int) else default))))

private def g21_9 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 1 then (if code == 0 then (-144894430 : Int) else default) else (if code == 1 then (-144894430 : Int) else default)) else (if code < 7 then (if code == 6 then (-434683290 : Int) else default) else (if code < 9 then (if code == 7 then (434683290 : Int) else default) else (if code == 9 then (289788860 : Int) else default)))) else (if code < 27 then (if code < 12 then (if code == 11 then (144894430 : Int) else default) else (if code < 15 then (if code == 12 then (-289788860 : Int) else default) else (if code == 15 then (-289788860 : Int) else default))) else (if code < 28 then (if code == 27 then (434683290 : Int) else default) else (if code < 29 then (if code == 28 then (-579577720 : Int) else default) else (if code == 29 then (-144894430 : Int) else default))))

private def g21_11 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 1 then (if code == 0 then (-72447215 : Int) else default) else (if code == 1 then (-72447215 : Int) else default)) else (if code < 7 then (if code == 6 then (-217341645 : Int) else default) else (if code < 9 then (if code == 7 then (217341645 : Int) else default) else (if code == 9 then (144894430 : Int) else default)))) else (if code < 27 then (if code < 12 then (if code == 11 then (72447215 : Int) else default) else (if code < 15 then (if code == 12 then (-144894430 : Int) else default) else (if code == 15 then (-144894430 : Int) else default))) else (if code < 28 then (if code == 27 then (217341645 : Int) else default) else (if code < 29 then (if code == 28 then (-289788860 : Int) else default) else (if code == 29 then (-72447215 : Int) else default))))

private def g21_12 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 1 then (if code == 0 then (144894430 : Int) else default) else (if code == 1 then (144894430 : Int) else default)) else (if code < 7 then (if code == 6 then (434683290 : Int) else default) else (if code < 9 then (if code == 7 then (-434683290 : Int) else default) else (if code == 9 then (-289788860 : Int) else default)))) else (if code < 27 then (if code < 12 then (if code == 11 then (-144894430 : Int) else default) else (if code < 15 then (if code == 12 then (289788860 : Int) else default) else (if code == 15 then (289788860 : Int) else default))) else (if code < 28 then (if code == 27 then (-434683290 : Int) else default) else (if code < 29 then (if code == 28 then (579577720 : Int) else default) else (if code == 29 then (144894430 : Int) else default))))

private def g21_15 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 1 then (if code == 0 then (144894430 : Int) else default) else (if code == 1 then (144894430 : Int) else default)) else (if code < 7 then (if code == 6 then (434683290 : Int) else default) else (if code < 9 then (if code == 7 then (-434683290 : Int) else default) else (if code == 9 then (-289788860 : Int) else default)))) else (if code < 27 then (if code < 12 then (if code == 11 then (-144894430 : Int) else default) else (if code < 15 then (if code == 12 then (289788860 : Int) else default) else (if code == 15 then (289788860 : Int) else default))) else (if code < 28 then (if code == 27 then (-434683290 : Int) else default) else (if code < 29 then (if code == 28 then (579577720 : Int) else default) else (if code == 29 then (144894430 : Int) else default))))

private def g21_27 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 1 then (if code == 0 then (-217341645 : Int) else default) else (if code == 1 then (-217341645 : Int) else default)) else (if code < 7 then (if code == 6 then (-652024935 : Int) else default) else (if code < 9 then (if code == 7 then (652024935 : Int) else default) else (if code == 9 then (434683290 : Int) else default)))) else (if code < 27 then (if code < 12 then (if code == 11 then (217341645 : Int) else default) else (if code < 15 then (if code == 12 then (-434683290 : Int) else default) else (if code == 15 then (-434683290 : Int) else default))) else (if code < 28 then (if code == 27 then (652024935 : Int) else default) else (if code < 29 then (if code == 28 then (-869366580 : Int) else default) else (if code == 29 then (-217341645 : Int) else default))))

private def g21_28 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 1 then (if code == 0 then (289788860 : Int) else default) else (if code == 1 then (289788860 : Int) else default)) else (if code < 7 then (if code == 6 then (869366580 : Int) else default) else (if code < 9 then (if code == 7 then (-869366580 : Int) else default) else (if code == 9 then (-579577720 : Int) else default)))) else (if code < 27 then (if code < 12 then (if code == 11 then (-289788860 : Int) else default) else (if code < 15 then (if code == 12 then (579577720 : Int) else default) else (if code == 15 then (579577720 : Int) else default))) else (if code < 28 then (if code == 27 then (-869366580 : Int) else default) else (if code < 29 then (if code == 28 then (1159155440 : Int) else default) else (if code == 29 then (289788860 : Int) else default))))

private def g21_29 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 1 then (if code == 0 then (72447215 : Int) else default) else (if code == 1 then (72447215 : Int) else default)) else (if code < 7 then (if code == 6 then (217341645 : Int) else default) else (if code < 9 then (if code == 7 then (-217341645 : Int) else default) else (if code == 9 then (-144894430 : Int) else default)))) else (if code < 27 then (if code < 12 then (if code == 11 then (-72447215 : Int) else default) else (if code < 15 then (if code == 12 then (144894430 : Int) else default) else (if code == 15 then (144894430 : Int) else default))) else (if code < 28 then (if code == 27 then (-217341645 : Int) else default) else (if code < 29 then (if code == 28 then (289788860 : Int) else default) else (if code == 29 then (72447215 : Int) else default))))

private def pair21 (x y : Nat) : Int := match x with
  | 0 => g21_0 y
  | 1 => g21_1 y
  | 6 => g21_6 y
  | 7 => g21_7 y
  | 9 => g21_9 y
  | 11 => g21_11 y
  | 12 => g21_12 y
  | 15 => g21_15 y
  | 27 => g21_27 y
  | 28 => g21_28 y
  | 29 => g21_29 y
  | _ => 0

private def g22_1 (code : Nat) : Int :=
  if code < 15 then (if code < 11 then (if code < 4 then (if code == 1 then (8326367108 : Int) else default) else (if code < 6 then (if code == 4 then (-4559188512 : Int) else default) else (if code == 6 then (-3023386426 : Int) else default))) else (if code < 13 then (if code < 12 then (if code == 11 then (1584019832 : Int) else default) else (if code == 12 then (-2279594256 : Int) else default)) else (if code < 14 then (if code == 13 then (2279594256 : Int) else default) else (if code == 14 then (6790565022 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code < 17 then (if code == 15 then (-9862169194 : Int) else default) else (if code == 17 then (2231376510 : Int) else default)) else (if code < 29 then (if code == 28 then (-2327812002 : Int) else default) else (if code == 29 then (2279594256 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (695574424 : Int) else default) else (if code == 31 then (-4510970766 : Int) else default)) else (if code < 33 then (if code == 32 then (2327812002 : Int) else default) else (if code == 33 then (2279594256 : Int) else default))))

private def g22_4 (code : Nat) : Int :=
  if code < 15 then (if code < 11 then (if code < 4 then (if code == 1 then (-4559188512 : Int) else default) else (if code < 6 then (if code == 4 then (3039459008 : Int) else default) else (if code == 6 then (1519729504 : Int) else default))) else (if code < 13 then (if code < 12 then (if code == 11 then (-3039459008 : Int) else default) else (if code == 12 then (1519729504 : Int) else default)) else (if code < 14 then (if code == 13 then (-1519729504 : Int) else default) else (if code == 14 then (-3039459008 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code == 15 then (6078918016 : Int) else default) else (if code < 29 then (if code == 28 then (3039459008 : Int) else default) else (if code == 29 then (-1519729504 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (1519729504 : Int) else default) else (if code == 31 then (1519729504 : Int) else default)) else (if code < 33 then (if code == 32 then (-3039459008 : Int) else default) else (if code == 33 then (-1519729504 : Int) else default))))

private def g22_6 (code : Nat) : Int :=
  if code < 15 then (if code < 11 then (if code < 4 then (if code == 1 then (-3023386426 : Int) else default) else (if code < 6 then (if code == 4 then (1519729504 : Int) else default) else (if code == 6 then (1131760837 : Int) else default))) else (if code < 13 then (if code < 12 then (if code == 11 then (-32145164 : Int) else default) else (if code == 12 then (759864752 : Int) else default)) else (if code < 14 then (if code == 13 then (-759864752 : Int) else default) else (if code == 14 then (-2635417759 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code < 17 then (if code == 15 then (3411355093 : Int) else default) else (if code == 17 then (-1115688255 : Int) else default)) else (if code < 29 then (if code == 28 then (404041249 : Int) else default) else (if code == 29 then (-759864752 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (-727719588 : Int) else default) else (if code == 31 then (1875553007 : Int) else default)) else (if code < 33 then (if code == 32 then (-404041249 : Int) else default) else (if code == 33 then (-759864752 : Int) else default))))

private def g22_11 (code : Nat) : Int :=
  if code < 15 then (if code < 11 then (if code < 4 then (if code == 1 then (1584019832 : Int) else default) else (if code < 6 then (if code == 4 then (-3039459008 : Int) else default) else (if code == 6 then (-32145164 : Int) else default))) else (if code < 13 then (if code < 12 then (if code == 11 then (8989796368 : Int) else default) else (if code == 12 then (-1519729504 : Int) else default)) else (if code < 14 then (if code == 13 then (1519729504 : Int) else default) else (if code == 14 then (-1423294012 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code < 17 then (if code == 15 then (-4591333676 : Int) else default) else (if code == 17 then (-4462753020 : Int) else default)) else (if code < 29 then (if code == 28 then (-7502212028 : Int) else default) else (if code == 29 then (1519729504 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (-7470066864 : Int) else default) else (if code == 31 then (2943023516 : Int) else default)) else (if code < 33 then (if code == 32 then (7502212028 : Int) else default) else (if code == 33 then (1519729504 : Int) else default))))

private def g22_12 (code : Nat) : Int :=
  if code < 15 then (if code < 11 then (if code < 4 then (if code == 1 then (-2279594256 : Int) else default) else (if code < 6 then (if code == 4 then (1519729504 : Int) else default) else (if code == 6 then (759864752 : Int) else default))) else (if code < 13 then (if code < 12 then (if code == 11 then (-1519729504 : Int) else default) else (if code == 12 then (759864752 : Int) else default)) else (if code < 14 then (if code == 13 then (-759864752 : Int) else default) else (if code == 14 then (-1519729504 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code == 15 then (3039459008 : Int) else default) else (if code < 29 then (if code == 28 then (1519729504 : Int) else default) else (if code == 29 then (-759864752 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (759864752 : Int) else default) else (if code == 31 then (759864752 : Int) else default)) else (if code < 33 then (if code == 32 then (-1519729504 : Int) else default) else (if code == 33 then (-759864752 : Int) else default))))

private def g22_13 (code : Nat) : Int :=
  if code < 15 then (if code < 11 then (if code < 4 then (if code == 1 then (2279594256 : Int) else default) else (if code < 6 then (if code == 4 then (-1519729504 : Int) else default) else (if code == 6 then (-759864752 : Int) else default))) else (if code < 13 then (if code < 12 then (if code == 11 then (1519729504 : Int) else default) else (if code == 12 then (-759864752 : Int) else default)) else (if code < 14 then (if code == 13 then (759864752 : Int) else default) else (if code == 14 then (1519729504 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code == 15 then (-3039459008 : Int) else default) else (if code < 29 then (if code == 28 then (-1519729504 : Int) else default) else (if code == 29 then (759864752 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (-759864752 : Int) else default) else (if code == 31 then (-759864752 : Int) else default)) else (if code < 33 then (if code == 32 then (1519729504 : Int) else default) else (if code == 33 then (759864752 : Int) else default))))

private def g22_14 (code : Nat) : Int :=
  if code < 15 then (if code < 11 then (if code < 4 then (if code == 1 then (6790565022 : Int) else default) else (if code < 6 then (if code == 4 then (-3039459008 : Int) else default) else (if code == 6 then (-2635417759 : Int) else default))) else (if code < 13 then (if code < 12 then (if code == 11 then (-1423294012 : Int) else default) else (if code == 12 then (-1519729504 : Int) else default)) else (if code < 14 then (if code == 13 then (1519729504 : Int) else default) else (if code == 14 then (6386523773 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code < 17 then (if code == 15 then (-7194606271 : Int) else default) else (if code == 17 then (3347064765 : Int) else default)) else (if code < 29 then (if code == 28 then (307605757 : Int) else default) else (if code == 29 then (1519729504 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (2943023516 : Int) else default) else (if code == 31 then (-4866794269 : Int) else default)) else (if code < 33 then (if code == 32 then (-307605757 : Int) else default) else (if code == 33 then (1519729504 : Int) else default))))

private def g22_15 (code : Nat) : Int :=
  if code < 15 then (if code < 11 then (if code < 4 then (if code == 1 then (-9862169194 : Int) else default) else (if code < 6 then (if code == 4 then (6078918016 : Int) else default) else (if code == 6 then (3411355093 : Int) else default))) else (if code < 13 then (if code < 12 then (if code == 11 then (-4591333676 : Int) else default) else (if code == 12 then (3039459008 : Int) else default)) else (if code < 14 then (if code == 13 then (-3039459008 : Int) else default) else (if code == 14 then (-7194606271 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code < 17 then (if code == 15 then (12529732117 : Int) else default) else (if code == 17 then (-1115688255 : Int) else default)) else (if code < 29 then (if code == 28 then (4963229761 : Int) else default) else (if code == 29 then (-3039459008 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (1551874668 : Int) else default) else (if code == 31 then (4155147263 : Int) else default)) else (if code < 33 then (if code == 32 then (-4963229761 : Int) else default) else (if code == 33 then (-3039459008 : Int) else default))))

private def g22_17 (code : Nat) : Int :=
  if code < 17 then (if code < 11 then (if code < 6 then (if code == 1 then (2231376510 : Int) else default) else (if code == 6 then (-1115688255 : Int) else default)) else (if code < 14 then (if code == 11 then (-4462753020 : Int) else default) else (if code < 15 then (if code == 14 then (3347064765 : Int) else default) else (if code == 15 then (-1115688255 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code == 17 then (3347064765 : Int) else default) else (if code == 28 then (3347064765 : Int) else default)) else (if code < 31 then (if code == 30 then (4462753020 : Int) else default) else (if code < 32 then (if code == 31 then (-3347064765 : Int) else default) else (if code == 32 then (-3347064765 : Int) else default))))

private def g22_28 (code : Nat) : Int :=
  if code < 15 then (if code < 11 then (if code < 4 then (if code == 1 then (-2327812002 : Int) else default) else (if code < 6 then (if code == 4 then (3039459008 : Int) else default) else (if code == 6 then (404041249 : Int) else default))) else (if code < 13 then (if code < 12 then (if code == 11 then (-7502212028 : Int) else default) else (if code == 12 then (1519729504 : Int) else default)) else (if code < 14 then (if code == 13 then (-1519729504 : Int) else default) else (if code == 14 then (307605757 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code < 17 then (if code == 15 then (4963229761 : Int) else default) else (if code == 17 then (3347064765 : Int) else default)) else (if code < 29 then (if code == 28 then (6386523773 : Int) else default) else (if code == 29 then (-1519729504 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (5982482524 : Int) else default) else (if code == 31 then (-1827335261 : Int) else default)) else (if code < 33 then (if code == 32 then (-6386523773 : Int) else default) else (if code == 33 then (-1519729504 : Int) else default))))

private def g22_29 (code : Nat) : Int :=
  if code < 15 then (if code < 11 then (if code < 4 then (if code == 1 then (2279594256 : Int) else default) else (if code < 6 then (if code == 4 then (-1519729504 : Int) else default) else (if code == 6 then (-759864752 : Int) else default))) else (if code < 13 then (if code < 12 then (if code == 11 then (1519729504 : Int) else default) else (if code == 12 then (-759864752 : Int) else default)) else (if code < 14 then (if code == 13 then (759864752 : Int) else default) else (if code == 14 then (1519729504 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code == 15 then (-3039459008 : Int) else default) else (if code < 29 then (if code == 28 then (-1519729504 : Int) else default) else (if code == 29 then (759864752 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (-759864752 : Int) else default) else (if code == 31 then (-759864752 : Int) else default)) else (if code < 33 then (if code == 32 then (1519729504 : Int) else default) else (if code == 33 then (759864752 : Int) else default))))

private def g22_30 (code : Nat) : Int :=
  if code < 15 then (if code < 11 then (if code < 4 then (if code == 1 then (695574424 : Int) else default) else (if code < 6 then (if code == 4 then (1519729504 : Int) else default) else (if code == 6 then (-727719588 : Int) else default))) else (if code < 13 then (if code < 12 then (if code == 11 then (-7470066864 : Int) else default) else (if code == 12 then (759864752 : Int) else default)) else (if code < 14 then (if code == 13 then (-759864752 : Int) else default) else (if code == 14 then (2943023516 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code < 17 then (if code == 15 then (1551874668 : Int) else default) else (if code == 17 then (4462753020 : Int) else default)) else (if code < 29 then (if code == 28 then (5982482524 : Int) else default) else (if code == 29 then (-759864752 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (6710202112 : Int) else default) else (if code == 31 then (-3702888268 : Int) else default)) else (if code < 33 then (if code == 32 then (-5982482524 : Int) else default) else (if code == 33 then (-759864752 : Int) else default))))

private def g22_31 (code : Nat) : Int :=
  if code < 15 then (if code < 11 then (if code < 4 then (if code == 1 then (-4510970766 : Int) else default) else (if code < 6 then (if code == 4 then (1519729504 : Int) else default) else (if code == 6 then (1875553007 : Int) else default))) else (if code < 13 then (if code < 12 then (if code == 11 then (2943023516 : Int) else default) else (if code == 12 then (759864752 : Int) else default)) else (if code < 14 then (if code == 13 then (-759864752 : Int) else default) else (if code == 14 then (-4866794269 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code < 17 then (if code == 15 then (4155147263 : Int) else default) else (if code == 17 then (-3347064765 : Int) else default)) else (if code < 29 then (if code == 28 then (-1827335261 : Int) else default) else (if code == 29 then (-759864752 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (-3702888268 : Int) else default) else (if code == 31 then (4106929517 : Int) else default)) else (if code < 33 then (if code == 32 then (1827335261 : Int) else default) else (if code == 33 then (-759864752 : Int) else default))))

private def g22_32 (code : Nat) : Int :=
  if code < 15 then (if code < 11 then (if code < 4 then (if code == 1 then (2327812002 : Int) else default) else (if code < 6 then (if code == 4 then (-3039459008 : Int) else default) else (if code == 6 then (-404041249 : Int) else default))) else (if code < 13 then (if code < 12 then (if code == 11 then (7502212028 : Int) else default) else (if code == 12 then (-1519729504 : Int) else default)) else (if code < 14 then (if code == 13 then (1519729504 : Int) else default) else (if code == 14 then (-307605757 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code < 17 then (if code == 15 then (-4963229761 : Int) else default) else (if code == 17 then (-3347064765 : Int) else default)) else (if code < 29 then (if code == 28 then (-6386523773 : Int) else default) else (if code == 29 then (1519729504 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (-5982482524 : Int) else default) else (if code == 31 then (1827335261 : Int) else default)) else (if code < 33 then (if code == 32 then (6386523773 : Int) else default) else (if code == 33 then (1519729504 : Int) else default))))

private def g22_33 (code : Nat) : Int :=
  if code < 15 then (if code < 11 then (if code < 4 then (if code == 1 then (2279594256 : Int) else default) else (if code < 6 then (if code == 4 then (-1519729504 : Int) else default) else (if code == 6 then (-759864752 : Int) else default))) else (if code < 13 then (if code < 12 then (if code == 11 then (1519729504 : Int) else default) else (if code == 12 then (-759864752 : Int) else default)) else (if code < 14 then (if code == 13 then (759864752 : Int) else default) else (if code == 14 then (1519729504 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code == 15 then (-3039459008 : Int) else default) else (if code < 29 then (if code == 28 then (-1519729504 : Int) else default) else (if code == 29 then (759864752 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (-759864752 : Int) else default) else (if code == 31 then (-759864752 : Int) else default)) else (if code < 33 then (if code == 32 then (1519729504 : Int) else default) else (if code == 33 then (759864752 : Int) else default))))

private def pair22 (x y : Nat) : Int := match x with
  | 1 => g22_1 y
  | 4 => g22_4 y
  | 6 => g22_6 y
  | 11 => g22_11 y
  | 12 => g22_12 y
  | 13 => g22_13 y
  | 14 => g22_14 y
  | 15 => g22_15 y
  | 17 => g22_17 y
  | 28 => g22_28 y
  | 29 => g22_29 y
  | 30 => g22_30 y
  | 31 => g22_31 y
  | 32 => g22_32 y
  | 33 => g22_33 y
  | _ => 0

private def g23_0 (code : Nat) : Int :=
  if code < 16 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (3121014337 : Int) else default) else (if code == 1 then (-56449742 : Int) else default)) else (if code < 4 then (if code == 3 then (687286548 : Int) else default) else (if code == 4 then (-1374573096 : Int) else default))) else (if code < 11 then (if code < 7 then (if code == 6 then (428317887 : Int) else default) else (if code == 7 then (-1746441241 : Int) else default)) else (if code < 12 then (if code == 11 then (-1059154693 : Int) else default) else (if code < 13 then (if code == 12 then (3121014337 : Int) else default) else (if code == 13 then (1431022838 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (1431022838 : Int) else default) else (if code == 17 then (-3177464079 : Int) else default)) else (if code < 28 then (if code == 27 then (-1002704951 : Int) else default) else (if code < 29 then (if code == 28 then (2061859644 : Int) else default) else (if code == 29 then (112899484 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (-1487472580 : Int) else default) else (if code == 31 then (-1318123354 : Int) else default)) else (if code < 34 then (if code == 33 then (1746441241 : Int) else default) else (if code < 35 then (if code == 34 then (-56449742 : Int) else default) else (if code == 35 then (630836806 : Int) else default)))))

private def g23_1 (code : Nat) : Int :=
  if code < 16 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-56449742 : Int) else default) else (if code == 1 then (1659294217 : Int) else default)) else (if code < 4 then (if code == 3 then (171821637 : Int) else default) else (if code == 4 then (-343643274 : Int) else default))) else (if code < 11 then (if code < 7 then (if code == 6 then (-2403030507 : Int) else default) else (if code == 7 then (400093016 : Int) else default)) else (if code < 12 then (if code == 11 then (571914653 : Int) else default) else (if code < 13 then (if code == 12 then (-56449742 : Int) else default) else (if code == 13 then (-1315650943 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (-1315650943 : Int) else default) else (if code == 17 then (1715743959 : Int) else default)) else (if code < 28 then (if code == 27 then (-1087379564 : Int) else default) else (if code < 29 then (if code == 28 then (515464911 : Int) else default) else (if code == 29 then (-3318588434 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (2974945160 : Int) else default) else (if code == 31 then (-2002937491 : Int) else default)) else (if code < 34 then (if code == 33 then (-400093016 : Int) else default) else (if code < 35 then (if code == 34 then (1659294217 : Int) else default) else (if code == 35 then (1831115854 : Int) else default)))))

private def g23_3 (code : Nat) : Int :=
  if code < 16 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (687286548 : Int) else default) else (if code == 1 then (171821637 : Int) else default)) else (if code < 4 then (if code == 3 then (171821637 : Int) else default) else (if code == 4 then (-343643274 : Int) else default))) else (if code < 11 then (if code < 7 then (if code == 6 then (-171821637 : Int) else default) else (if code == 7 then (-343643274 : Int) else default)) else (if code < 12 then (if code == 11 then (-171821637 : Int) else default) else (if code < 13 then (if code == 12 then (687286548 : Int) else default) else (if code == 13 then (171821637 : Int) else default))))) else (if code < 29 then (if code < 27 then (if code < 17 then (if code == 16 then (171821637 : Int) else default) else (if code == 17 then (-515464911 : Int) else default)) else (if code < 28 then (if code == 27 then (-343643274 : Int) else default) else (if code == 28 then (515464911 : Int) else default))) else (if code < 33 then (if code < 31 then (if code == 29 then (-343643274 : Int) else default) else (if code == 31 then (-515464911 : Int) else default)) else (if code < 34 then (if code == 33 then (343643274 : Int) else default) else (if code < 35 then (if code == 34 then (171821637 : Int) else default) else (if code == 35 then (343643274 : Int) else default)))))

private def g23_4 (code : Nat) : Int :=
  if code < 16 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-1374573096 : Int) else default) else (if code == 1 then (-343643274 : Int) else default)) else (if code < 4 then (if code == 3 then (-343643274 : Int) else default) else (if code == 4 then (687286548 : Int) else default))) else (if code < 11 then (if code < 7 then (if code == 6 then (343643274 : Int) else default) else (if code == 7 then (687286548 : Int) else default)) else (if code < 12 then (if code == 11 then (343643274 : Int) else default) else (if code < 13 then (if code == 12 then (-1374573096 : Int) else default) else (if code == 13 then (-343643274 : Int) else default))))) else (if code < 29 then (if code < 27 then (if code < 17 then (if code == 16 then (-343643274 : Int) else default) else (if code == 17 then (1030929822 : Int) else default)) else (if code < 28 then (if code == 27 then (687286548 : Int) else default) else (if code == 28 then (-1030929822 : Int) else default))) else (if code < 33 then (if code < 31 then (if code == 29 then (687286548 : Int) else default) else (if code == 31 then (1030929822 : Int) else default)) else (if code < 34 then (if code == 33 then (-687286548 : Int) else default) else (if code < 35 then (if code == 34 then (-343643274 : Int) else default) else (if code == 35 then (-687286548 : Int) else default)))))

private def g23_6 (code : Nat) : Int :=
  if code < 16 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (428317887 : Int) else default) else (if code == 1 then (-2403030507 : Int) else default)) else (if code < 4 then (if code == 3 then (-171821637 : Int) else default) else (if code == 4 then (343643274 : Int) else default))) else (if code < 11 then (if code < 7 then (if code == 6 then (3518634942 : Int) else default) else (if code == 7 then (-771961161 : Int) else default)) else (if code < 12 then (if code == 11 then (-943782798 : Int) else default) else (if code < 13 then (if code == 12 then (428317887 : Int) else default) else (if code == 13 then (2059387233 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (2059387233 : Int) else default) else (if code == 17 then (-2831348394 : Int) else default)) else (if code < 28 then (if code == 27 then (1459247709 : Int) else default) else (if code < 29 then (if code == 28 then (-515464911 : Int) else default) else (if code == 29 then (4806061014 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (-4462417740 : Int) else default) else (if code == 31 then (2746673781 : Int) else default)) else (if code < 34 then (if code == 33 then (771961161 : Int) else default) else (if code < 35 then (if code == 34 then (-2403030507 : Int) else default) else (if code == 35 then (-2574852144 : Int) else default)))))

private def g23_7 (code : Nat) : Int :=
  if code < 16 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-1746441241 : Int) else default) else (if code == 1 then (400093016 : Int) else default)) else (if code < 4 then (if code == 3 then (-343643274 : Int) else default) else (if code == 4 then (687286548 : Int) else default))) else (if code < 11 then (if code < 7 then (if code == 6 then (-771961161 : Int) else default) else (if code == 7 then (1059154693 : Int) else default)) else (if code < 12 then (if code == 11 then (715511419 : Int) else default) else (if code < 13 then (if code == 12 then (-1746441241 : Int) else default) else (if code == 13 then (-1087379564 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (-1087379564 : Int) else default) else (if code == 17 then (2146534257 : Int) else default)) else (if code < 28 then (if code == 27 then (315418403 : Int) else default) else (if code < 29 then (if code == 28 then (-1030929822 : Int) else default) else (if code == 29 then (-800186032 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (1487472580 : Int) else default) else (if code == 31 then (287193532 : Int) else default)) else (if code < 34 then (if code == 33 then (-1059154693 : Int) else default) else (if code < 35 then (if code == 34 then (400093016 : Int) else default) else (if code == 35 then (56449742 : Int) else default)))))

private def g23_11 (code : Nat) : Int :=
  if code < 16 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-1059154693 : Int) else default) else (if code == 1 then (571914653 : Int) else default)) else (if code < 4 then (if code == 3 then (-171821637 : Int) else default) else (if code == 4 then (343643274 : Int) else default))) else (if code < 11 then (if code < 7 then (if code == 6 then (-943782798 : Int) else default) else (if code == 7 then (715511419 : Int) else default)) else (if code < 12 then (if code == 11 then (543689782 : Int) else default) else (if code < 13 then (if code == 12 then (-1059154693 : Int) else default) else (if code == 13 then (-915557927 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (-915557927 : Int) else default) else (if code == 17 then (1631069346 : Int) else default)) else (if code < 28 then (if code == 27 then (-28224871 : Int) else default) else (if code < 29 then (if code == 28 then (-515464911 : Int) else default) else (if code == 29 then (-1143829306 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (1487472580 : Int) else default) else (if code == 31 then (-228271379 : Int) else default)) else (if code < 34 then (if code == 33 then (-715511419 : Int) else default) else (if code < 35 then (if code == 34 then (571914653 : Int) else default) else (if code == 35 then (400093016 : Int) else default)))))

private def g23_12 (code : Nat) : Int :=
  if code < 16 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (3121014337 : Int) else default) else (if code == 1 then (-56449742 : Int) else default)) else (if code < 4 then (if code == 3 then (687286548 : Int) else default) else (if code == 4 then (-1374573096 : Int) else default))) else (if code < 11 then (if code < 7 then (if code == 6 then (428317887 : Int) else default) else (if code == 7 then (-1746441241 : Int) else default)) else (if code < 12 then (if code == 11 then (-1059154693 : Int) else default) else (if code < 13 then (if code == 12 then (3121014337 : Int) else default) else (if code == 13 then (1431022838 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (1431022838 : Int) else default) else (if code == 17 then (-3177464079 : Int) else default)) else (if code < 28 then (if code == 27 then (-1002704951 : Int) else default) else (if code < 29 then (if code == 28 then (2061859644 : Int) else default) else (if code == 29 then (112899484 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (-1487472580 : Int) else default) else (if code == 31 then (-1318123354 : Int) else default)) else (if code < 34 then (if code == 33 then (1746441241 : Int) else default) else (if code < 35 then (if code == 34 then (-56449742 : Int) else default) else (if code == 35 then (630836806 : Int) else default)))))

private def g23_13 (code : Nat) : Int :=
  if code < 16 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (1431022838 : Int) else default) else (if code == 1 then (-1315650943 : Int) else default)) else (if code < 4 then (if code == 3 then (171821637 : Int) else default) else (if code == 4 then (-343643274 : Int) else default))) else (if code < 11 then (if code < 7 then (if code == 6 then (2059387233 : Int) else default) else (if code == 7 then (-1087379564 : Int) else default)) else (if code < 12 then (if code == 11 then (-915557927 : Int) else default) else (if code < 13 then (if code == 12 then (1431022838 : Int) else default) else (if code == 13 then (1659294217 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (1659294217 : Int) else default) else (if code == 17 then (-2746673781 : Int) else default)) else (if code < 28 then (if code == 27 then (400093016 : Int) else default) else (if code < 29 then (if code == 28 then (515464911 : Int) else default) else (if code == 29 then (2631301886 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (-2974945160 : Int) else default) else (if code == 31 then (972007669 : Int) else default)) else (if code < 34 then (if code == 33 then (1087379564 : Int) else default) else (if code < 35 then (if code == 34 then (-1315650943 : Int) else default) else (if code == 35 then (-1143829306 : Int) else default)))))

private def g23_16 (code : Nat) : Int :=
  if code < 16 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (1431022838 : Int) else default) else (if code == 1 then (-1315650943 : Int) else default)) else (if code < 4 then (if code == 3 then (171821637 : Int) else default) else (if code == 4 then (-343643274 : Int) else default))) else (if code < 11 then (if code < 7 then (if code == 6 then (2059387233 : Int) else default) else (if code == 7 then (-1087379564 : Int) else default)) else (if code < 12 then (if code == 11 then (-915557927 : Int) else default) else (if code < 13 then (if code == 12 then (1431022838 : Int) else default) else (if code == 13 then (1659294217 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (1659294217 : Int) else default) else (if code == 17 then (-2746673781 : Int) else default)) else (if code < 28 then (if code == 27 then (400093016 : Int) else default) else (if code < 29 then (if code == 28 then (515464911 : Int) else default) else (if code == 29 then (2631301886 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (-2974945160 : Int) else default) else (if code == 31 then (972007669 : Int) else default)) else (if code < 34 then (if code == 33 then (1087379564 : Int) else default) else (if code < 35 then (if code == 34 then (-1315650943 : Int) else default) else (if code == 35 then (-1143829306 : Int) else default)))))

private def g23_17 (code : Nat) : Int :=
  if code < 16 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-3177464079 : Int) else default) else (if code == 1 then (1715743959 : Int) else default)) else (if code < 4 then (if code == 3 then (-515464911 : Int) else default) else (if code == 4 then (1030929822 : Int) else default))) else (if code < 11 then (if code < 7 then (if code == 6 then (-2831348394 : Int) else default) else (if code == 7 then (2146534257 : Int) else default)) else (if code < 12 then (if code == 11 then (1631069346 : Int) else default) else (if code < 13 then (if code == 12 then (-3177464079 : Int) else default) else (if code == 13 then (-2746673781 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (-2746673781 : Int) else default) else (if code == 17 then (4893208038 : Int) else default)) else (if code < 28 then (if code == 27 then (-84674613 : Int) else default) else (if code < 29 then (if code == 28 then (-1546394733 : Int) else default) else (if code == 29 then (-3431487918 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (4462417740 : Int) else default) else (if code == 31 then (-684814137 : Int) else default)) else (if code < 34 then (if code == 33 then (-2146534257 : Int) else default) else (if code < 35 then (if code == 34 then (1715743959 : Int) else default) else (if code == 35 then (1200279048 : Int) else default)))))

private def g23_27 (code : Nat) : Int :=
  if code < 16 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-1002704951 : Int) else default) else (if code == 1 then (-1087379564 : Int) else default)) else (if code < 4 then (if code == 3 then (-343643274 : Int) else default) else (if code == 4 then (687286548 : Int) else default))) else (if code < 11 then (if code < 7 then (if code == 6 then (1459247709 : Int) else default) else (if code == 7 then (315418403 : Int) else default)) else (if code < 12 then (if code == 11 then (-28224871 : Int) else default) else (if code < 13 then (if code == 12 then (-1002704951 : Int) else default) else (if code == 13 then (400093016 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (400093016 : Int) else default) else (if code == 17 then (-84674613 : Int) else default)) else (if code < 28 then (if code == 27 then (1059154693 : Int) else default) else (if code < 29 then (if code == 28 then (-1030929822 : Int) else default) else (if code == 29 then (2174759128 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (-1487472580 : Int) else default) else (if code == 31 then (1774666112 : Int) else default)) else (if code < 34 then (if code == 33 then (-315418403 : Int) else default) else (if code < 35 then (if code == 34 then (-1087379564 : Int) else default) else (if code == 35 then (-1431022838 : Int) else default)))))

private def g23_28 (code : Nat) : Int :=
  if code < 16 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (2061859644 : Int) else default) else (if code == 1 then (515464911 : Int) else default)) else (if code < 4 then (if code == 3 then (515464911 : Int) else default) else (if code == 4 then (-1030929822 : Int) else default))) else (if code < 11 then (if code < 7 then (if code == 6 then (-515464911 : Int) else default) else (if code == 7 then (-1030929822 : Int) else default)) else (if code < 12 then (if code == 11 then (-515464911 : Int) else default) else (if code < 13 then (if code == 12 then (2061859644 : Int) else default) else (if code == 13 then (515464911 : Int) else default))))) else (if code < 29 then (if code < 27 then (if code < 17 then (if code == 16 then (515464911 : Int) else default) else (if code == 17 then (-1546394733 : Int) else default)) else (if code < 28 then (if code == 27 then (-1030929822 : Int) else default) else (if code == 28 then (1546394733 : Int) else default))) else (if code < 33 then (if code < 31 then (if code == 29 then (-1030929822 : Int) else default) else (if code == 31 then (-1546394733 : Int) else default)) else (if code < 34 then (if code == 33 then (1030929822 : Int) else default) else (if code < 35 then (if code == 34 then (515464911 : Int) else default) else (if code == 35 then (1030929822 : Int) else default)))))

private def g23_29 (code : Nat) : Int :=
  if code < 16 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (112899484 : Int) else default) else (if code == 1 then (-3318588434 : Int) else default)) else (if code < 4 then (if code == 3 then (-343643274 : Int) else default) else (if code == 4 then (687286548 : Int) else default))) else (if code < 11 then (if code < 7 then (if code == 6 then (4806061014 : Int) else default) else (if code == 7 then (-800186032 : Int) else default)) else (if code < 12 then (if code == 11 then (-1143829306 : Int) else default) else (if code < 13 then (if code == 12 then (112899484 : Int) else default) else (if code == 13 then (2631301886 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (2631301886 : Int) else default) else (if code == 17 then (-3431487918 : Int) else default)) else (if code < 28 then (if code == 27 then (2174759128 : Int) else default) else (if code < 29 then (if code == 28 then (-1030929822 : Int) else default) else (if code == 29 then (6637176868 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (-5949890320 : Int) else default) else (if code == 31 then (4005874982 : Int) else default)) else (if code < 34 then (if code == 33 then (800186032 : Int) else default) else (if code < 35 then (if code == 34 then (-3318588434 : Int) else default) else (if code == 35 then (-3662231708 : Int) else default)))))

private def g23_30 (code : Nat) : Int :=
  if code < 17 then (if code < 11 then (if code < 6 then (if code < 1 then (if code == 0 then (-1487472580 : Int) else default) else (if code == 1 then (2974945160 : Int) else default)) else (if code < 7 then (if code == 6 then (-4462417740 : Int) else default) else (if code == 7 then (1487472580 : Int) else default))) else (if code < 13 then (if code < 12 then (if code == 11 then (1487472580 : Int) else default) else (if code == 12 then (-1487472580 : Int) else default)) else (if code < 16 then (if code == 13 then (-2974945160 : Int) else default) else (if code == 16 then (-2974945160 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code < 27 then (if code == 17 then (4462417740 : Int) else default) else (if code == 27 then (-1487472580 : Int) else default)) else (if code < 30 then (if code == 29 then (-5949890320 : Int) else default) else (if code == 30 then (5949890320 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 31 then (-2974945160 : Int) else default) else (if code == 33 then (-1487472580 : Int) else default)) else (if code < 35 then (if code == 34 then (2974945160 : Int) else default) else (if code == 35 then (2974945160 : Int) else default))))

private def g23_31 (code : Nat) : Int :=
  if code < 16 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-1318123354 : Int) else default) else (if code == 1 then (-2002937491 : Int) else default)) else (if code < 4 then (if code == 3 then (-515464911 : Int) else default) else (if code == 4 then (1030929822 : Int) else default))) else (if code < 11 then (if code < 7 then (if code == 6 then (2746673781 : Int) else default) else (if code == 7 then (287193532 : Int) else default)) else (if code < 12 then (if code == 11 then (-228271379 : Int) else default) else (if code < 13 then (if code == 12 then (-1318123354 : Int) else default) else (if code == 13 then (972007669 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (972007669 : Int) else default) else (if code == 17 then (-684814137 : Int) else default)) else (if code < 28 then (if code == 27 then (1774666112 : Int) else default) else (if code < 29 then (if code == 28 then (-1546394733 : Int) else default) else (if code == 29 then (4005874982 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (-2974945160 : Int) else default) else (if code == 31 then (3033867313 : Int) else default)) else (if code < 34 then (if code == 33 then (-287193532 : Int) else default) else (if code < 35 then (if code == 34 then (-2002937491 : Int) else default) else (if code == 35 then (-2518402402 : Int) else default)))))

private def g23_33 (code : Nat) : Int :=
  if code < 16 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (1746441241 : Int) else default) else (if code == 1 then (-400093016 : Int) else default)) else (if code < 4 then (if code == 3 then (343643274 : Int) else default) else (if code == 4 then (-687286548 : Int) else default))) else (if code < 11 then (if code < 7 then (if code == 6 then (771961161 : Int) else default) else (if code == 7 then (-1059154693 : Int) else default)) else (if code < 12 then (if code == 11 then (-715511419 : Int) else default) else (if code < 13 then (if code == 12 then (1746441241 : Int) else default) else (if code == 13 then (1087379564 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (1087379564 : Int) else default) else (if code == 17 then (-2146534257 : Int) else default)) else (if code < 28 then (if code == 27 then (-315418403 : Int) else default) else (if code < 29 then (if code == 28 then (1030929822 : Int) else default) else (if code == 29 then (800186032 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (-1487472580 : Int) else default) else (if code == 31 then (-287193532 : Int) else default)) else (if code < 34 then (if code == 33 then (1059154693 : Int) else default) else (if code < 35 then (if code == 34 then (-400093016 : Int) else default) else (if code == 35 then (-56449742 : Int) else default)))))

private def g23_34 (code : Nat) : Int :=
  if code < 16 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-56449742 : Int) else default) else (if code == 1 then (1659294217 : Int) else default)) else (if code < 4 then (if code == 3 then (171821637 : Int) else default) else (if code == 4 then (-343643274 : Int) else default))) else (if code < 11 then (if code < 7 then (if code == 6 then (-2403030507 : Int) else default) else (if code == 7 then (400093016 : Int) else default)) else (if code < 12 then (if code == 11 then (571914653 : Int) else default) else (if code < 13 then (if code == 12 then (-56449742 : Int) else default) else (if code == 13 then (-1315650943 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (-1315650943 : Int) else default) else (if code == 17 then (1715743959 : Int) else default)) else (if code < 28 then (if code == 27 then (-1087379564 : Int) else default) else (if code < 29 then (if code == 28 then (515464911 : Int) else default) else (if code == 29 then (-3318588434 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (2974945160 : Int) else default) else (if code == 31 then (-2002937491 : Int) else default)) else (if code < 34 then (if code == 33 then (-400093016 : Int) else default) else (if code < 35 then (if code == 34 then (1659294217 : Int) else default) else (if code == 35 then (1831115854 : Int) else default)))))

private def g23_35 (code : Nat) : Int :=
  if code < 16 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (630836806 : Int) else default) else (if code == 1 then (1831115854 : Int) else default)) else (if code < 4 then (if code == 3 then (343643274 : Int) else default) else (if code == 4 then (-687286548 : Int) else default))) else (if code < 11 then (if code < 7 then (if code == 6 then (-2574852144 : Int) else default) else (if code == 7 then (56449742 : Int) else default)) else (if code < 12 then (if code == 11 then (400093016 : Int) else default) else (if code < 13 then (if code == 12 then (630836806 : Int) else default) else (if code == 13 then (-1143829306 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (-1143829306 : Int) else default) else (if code == 17 then (1200279048 : Int) else default)) else (if code < 28 then (if code == 27 then (-1431022838 : Int) else default) else (if code < 29 then (if code == 28 then (1030929822 : Int) else default) else (if code == 29 then (-3662231708 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (2974945160 : Int) else default) else (if code == 31 then (-2518402402 : Int) else default)) else (if code < 34 then (if code == 33 then (-56449742 : Int) else default) else (if code < 35 then (if code == 34 then (1831115854 : Int) else default) else (if code == 35 then (2174759128 : Int) else default)))))

private def pair23 (x y : Nat) : Int := match x with
  | 0 => g23_0 y
  | 1 => g23_1 y
  | 3 => g23_3 y
  | 4 => g23_4 y
  | 6 => g23_6 y
  | 7 => g23_7 y
  | 11 => g23_11 y
  | 12 => g23_12 y
  | 13 => g23_13 y
  | 16 => g23_16 y
  | 17 => g23_17 y
  | 27 => g23_27 y
  | 28 => g23_28 y
  | 29 => g23_29 y
  | 30 => g23_30 y
  | 31 => g23_31 y
  | 33 => g23_33 y
  | 34 => g23_34 y
  | 35 => g23_35 y
  | _ => 0

private def g46_0 (code : Nat) : Int :=
  if code < 17 then (if code < 4 then (if code < 1 then (if code == 0 then (111003100 : Int) else default) else (if code < 3 then (if code == 1 then (-222006200 : Int) else default) else (if code == 3 then (-55501550 : Int) else default))) else (if code < 9 then (if code == 4 then (111003100 : Int) else default) else (if code < 15 then (if code == 9 then (-55501550 : Int) else default) else (if code == 15 then (222006200 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code == 17 then (-166504650 : Int) else default) else (if code < 30 then (if code == 29 then (111003100 : Int) else default) else (if code == 30 then (-55501550 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (55501550 : Int) else default) else (if code == 32 then (-55501550 : Int) else default)) else (if code < 35 then (if code == 33 then (55501550 : Int) else default) else (if code == 35 then (-111003100 : Int) else default))))

private def g46_1 (code : Nat) : Int :=
  if code < 17 then (if code < 4 then (if code < 1 then (if code == 0 then (-222006200 : Int) else default) else (if code < 3 then (if code == 1 then (444012400 : Int) else default) else (if code == 3 then (111003100 : Int) else default))) else (if code < 9 then (if code == 4 then (-222006200 : Int) else default) else (if code < 15 then (if code == 9 then (111003100 : Int) else default) else (if code == 15 then (-444012400 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code == 17 then (333009300 : Int) else default) else (if code < 30 then (if code == 29 then (-222006200 : Int) else default) else (if code == 30 then (111003100 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (-111003100 : Int) else default) else (if code == 32 then (111003100 : Int) else default)) else (if code < 35 then (if code == 33 then (-111003100 : Int) else default) else (if code == 35 then (222006200 : Int) else default))))

private def g46_3 (code : Nat) : Int :=
  if code < 17 then (if code < 4 then (if code < 1 then (if code == 0 then (-55501550 : Int) else default) else (if code < 3 then (if code == 1 then (111003100 : Int) else default) else (if code == 3 then (27750775 : Int) else default))) else (if code < 9 then (if code == 4 then (-55501550 : Int) else default) else (if code < 15 then (if code == 9 then (27750775 : Int) else default) else (if code == 15 then (-111003100 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code == 17 then (83252325 : Int) else default) else (if code < 30 then (if code == 29 then (-55501550 : Int) else default) else (if code == 30 then (27750775 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (-27750775 : Int) else default) else (if code == 32 then (27750775 : Int) else default)) else (if code < 35 then (if code == 33 then (-27750775 : Int) else default) else (if code == 35 then (55501550 : Int) else default))))

private def g46_4 (code : Nat) : Int :=
  if code < 17 then (if code < 4 then (if code < 1 then (if code == 0 then (111003100 : Int) else default) else (if code < 3 then (if code == 1 then (-222006200 : Int) else default) else (if code == 3 then (-55501550 : Int) else default))) else (if code < 9 then (if code == 4 then (111003100 : Int) else default) else (if code < 15 then (if code == 9 then (-55501550 : Int) else default) else (if code == 15 then (222006200 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code == 17 then (-166504650 : Int) else default) else (if code < 30 then (if code == 29 then (111003100 : Int) else default) else (if code == 30 then (-55501550 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (55501550 : Int) else default) else (if code == 32 then (-55501550 : Int) else default)) else (if code < 35 then (if code == 33 then (55501550 : Int) else default) else (if code == 35 then (-111003100 : Int) else default))))

private def g46_9 (code : Nat) : Int :=
  if code < 17 then (if code < 4 then (if code < 1 then (if code == 0 then (-55501550 : Int) else default) else (if code < 3 then (if code == 1 then (111003100 : Int) else default) else (if code == 3 then (27750775 : Int) else default))) else (if code < 9 then (if code == 4 then (-55501550 : Int) else default) else (if code < 15 then (if code == 9 then (27750775 : Int) else default) else (if code == 15 then (-111003100 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code == 17 then (83252325 : Int) else default) else (if code < 30 then (if code == 29 then (-55501550 : Int) else default) else (if code == 30 then (27750775 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (-27750775 : Int) else default) else (if code == 32 then (27750775 : Int) else default)) else (if code < 35 then (if code == 33 then (-27750775 : Int) else default) else (if code == 35 then (55501550 : Int) else default))))

private def g46_15 (code : Nat) : Int :=
  if code < 17 then (if code < 4 then (if code < 1 then (if code == 0 then (222006200 : Int) else default) else (if code < 3 then (if code == 1 then (-444012400 : Int) else default) else (if code == 3 then (-111003100 : Int) else default))) else (if code < 9 then (if code == 4 then (222006200 : Int) else default) else (if code < 15 then (if code == 9 then (-111003100 : Int) else default) else (if code == 15 then (444012400 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code == 17 then (-333009300 : Int) else default) else (if code < 30 then (if code == 29 then (222006200 : Int) else default) else (if code == 30 then (-111003100 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (111003100 : Int) else default) else (if code == 32 then (-111003100 : Int) else default)) else (if code < 35 then (if code == 33 then (111003100 : Int) else default) else (if code == 35 then (-222006200 : Int) else default))))

private def g46_17 (code : Nat) : Int :=
  if code < 17 then (if code < 4 then (if code < 1 then (if code == 0 then (-166504650 : Int) else default) else (if code < 3 then (if code == 1 then (333009300 : Int) else default) else (if code == 3 then (83252325 : Int) else default))) else (if code < 9 then (if code == 4 then (-166504650 : Int) else default) else (if code < 15 then (if code == 9 then (83252325 : Int) else default) else (if code == 15 then (-333009300 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code == 17 then (249756975 : Int) else default) else (if code < 30 then (if code == 29 then (-166504650 : Int) else default) else (if code == 30 then (83252325 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (-83252325 : Int) else default) else (if code == 32 then (83252325 : Int) else default)) else (if code < 35 then (if code == 33 then (-83252325 : Int) else default) else (if code == 35 then (166504650 : Int) else default))))

private def g46_29 (code : Nat) : Int :=
  if code < 17 then (if code < 4 then (if code < 1 then (if code == 0 then (111003100 : Int) else default) else (if code < 3 then (if code == 1 then (-222006200 : Int) else default) else (if code == 3 then (-55501550 : Int) else default))) else (if code < 9 then (if code == 4 then (111003100 : Int) else default) else (if code < 15 then (if code == 9 then (-55501550 : Int) else default) else (if code == 15 then (222006200 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code == 17 then (-166504650 : Int) else default) else (if code < 30 then (if code == 29 then (111003100 : Int) else default) else (if code == 30 then (-55501550 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (55501550 : Int) else default) else (if code == 32 then (-55501550 : Int) else default)) else (if code < 35 then (if code == 33 then (55501550 : Int) else default) else (if code == 35 then (-111003100 : Int) else default))))

private def g46_30 (code : Nat) : Int :=
  if code < 17 then (if code < 4 then (if code < 1 then (if code == 0 then (-55501550 : Int) else default) else (if code < 3 then (if code == 1 then (111003100 : Int) else default) else (if code == 3 then (27750775 : Int) else default))) else (if code < 9 then (if code == 4 then (-55501550 : Int) else default) else (if code < 15 then (if code == 9 then (27750775 : Int) else default) else (if code == 15 then (-111003100 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code == 17 then (83252325 : Int) else default) else (if code < 30 then (if code == 29 then (-55501550 : Int) else default) else (if code == 30 then (27750775 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (-27750775 : Int) else default) else (if code == 32 then (27750775 : Int) else default)) else (if code < 35 then (if code == 33 then (-27750775 : Int) else default) else (if code == 35 then (55501550 : Int) else default))))

private def g46_31 (code : Nat) : Int :=
  if code < 17 then (if code < 4 then (if code < 1 then (if code == 0 then (55501550 : Int) else default) else (if code < 3 then (if code == 1 then (-111003100 : Int) else default) else (if code == 3 then (-27750775 : Int) else default))) else (if code < 9 then (if code == 4 then (55501550 : Int) else default) else (if code < 15 then (if code == 9 then (-27750775 : Int) else default) else (if code == 15 then (111003100 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code == 17 then (-83252325 : Int) else default) else (if code < 30 then (if code == 29 then (55501550 : Int) else default) else (if code == 30 then (-27750775 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (27750775 : Int) else default) else (if code == 32 then (-27750775 : Int) else default)) else (if code < 35 then (if code == 33 then (27750775 : Int) else default) else (if code == 35 then (-55501550 : Int) else default))))

private def g46_32 (code : Nat) : Int :=
  if code < 17 then (if code < 4 then (if code < 1 then (if code == 0 then (-55501550 : Int) else default) else (if code < 3 then (if code == 1 then (111003100 : Int) else default) else (if code == 3 then (27750775 : Int) else default))) else (if code < 9 then (if code == 4 then (-55501550 : Int) else default) else (if code < 15 then (if code == 9 then (27750775 : Int) else default) else (if code == 15 then (-111003100 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code == 17 then (83252325 : Int) else default) else (if code < 30 then (if code == 29 then (-55501550 : Int) else default) else (if code == 30 then (27750775 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (-27750775 : Int) else default) else (if code == 32 then (27750775 : Int) else default)) else (if code < 35 then (if code == 33 then (-27750775 : Int) else default) else (if code == 35 then (55501550 : Int) else default))))

private def g46_33 (code : Nat) : Int :=
  if code < 17 then (if code < 4 then (if code < 1 then (if code == 0 then (55501550 : Int) else default) else (if code < 3 then (if code == 1 then (-111003100 : Int) else default) else (if code == 3 then (-27750775 : Int) else default))) else (if code < 9 then (if code == 4 then (55501550 : Int) else default) else (if code < 15 then (if code == 9 then (-27750775 : Int) else default) else (if code == 15 then (111003100 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code == 17 then (-83252325 : Int) else default) else (if code < 30 then (if code == 29 then (55501550 : Int) else default) else (if code == 30 then (-27750775 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (27750775 : Int) else default) else (if code == 32 then (-27750775 : Int) else default)) else (if code < 35 then (if code == 33 then (27750775 : Int) else default) else (if code == 35 then (-55501550 : Int) else default))))

private def g46_35 (code : Nat) : Int :=
  if code < 17 then (if code < 4 then (if code < 1 then (if code == 0 then (-111003100 : Int) else default) else (if code < 3 then (if code == 1 then (222006200 : Int) else default) else (if code == 3 then (55501550 : Int) else default))) else (if code < 9 then (if code == 4 then (-111003100 : Int) else default) else (if code < 15 then (if code == 9 then (55501550 : Int) else default) else (if code == 15 then (-222006200 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code == 17 then (166504650 : Int) else default) else (if code < 30 then (if code == 29 then (-111003100 : Int) else default) else (if code == 30 then (55501550 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (-55501550 : Int) else default) else (if code == 32 then (55501550 : Int) else default)) else (if code < 35 then (if code == 33 then (-55501550 : Int) else default) else (if code == 35 then (111003100 : Int) else default))))

private def pair46 (x y : Nat) : Int := match x with
  | 0 => g46_0 y
  | 1 => g46_1 y
  | 3 => g46_3 y
  | 4 => g46_4 y
  | 9 => g46_9 y
  | 15 => g46_15 y
  | 17 => g46_17 y
  | 29 => g46_29 y
  | 30 => g46_30 y
  | 31 => g46_31 y
  | 32 => g46_32 y
  | 33 => g46_33 y
  | 35 => g46_35 y
  | _ => 0

private def entry (p x y : Nat) : Int := match p with
  | 0 => pair0 x y
  | 1 => pair1 x y
  | 3 => pair3 x y
  | 4 => pair4 x y
  | 9 => pair9 x y
  | 15 => pair15 x y
  | 16 => pair16 x y
  | 21 => pair21 x y
  | 22 => pair22 x y
  | 23 => pair23 x y
  | 46 => pair46 x y
  | _ => 0

private theorem ok0_0 : ∀ y : Fin 36, entry 0 0 y.val = gram 0 0 y.val := by decide +kernel
private theorem ok0_1 : ∀ y : Fin 36, entry 0 1 y.val = gram 0 1 y.val := by decide +kernel
private theorem ok0_2 : ∀ y : Fin 36, entry 0 2 y.val = gram 0 2 y.val := by decide +kernel
private theorem ok0_3 : ∀ y : Fin 36, entry 0 3 y.val = gram 0 3 y.val := by decide +kernel
private theorem ok0_4 : ∀ y : Fin 36, entry 0 4 y.val = gram 0 4 y.val := by decide +kernel
private theorem ok0_5 : ∀ y : Fin 36, entry 0 5 y.val = gram 0 5 y.val := by decide +kernel
private theorem ok0_6 : ∀ y : Fin 36, entry 0 6 y.val = gram 0 6 y.val := by decide +kernel
private theorem ok0_7 : ∀ y : Fin 36, entry 0 7 y.val = gram 0 7 y.val := by decide +kernel
private theorem ok0_8 : ∀ y : Fin 36, entry 0 8 y.val = gram 0 8 y.val := by decide +kernel
private theorem ok0_9 : ∀ y : Fin 36, entry 0 9 y.val = gram 0 9 y.val := by decide +kernel
private theorem ok0_10 : ∀ y : Fin 36, entry 0 10 y.val = gram 0 10 y.val := by decide +kernel
private theorem ok0_11 : ∀ y : Fin 36, entry 0 11 y.val = gram 0 11 y.val := by decide +kernel
private theorem ok0_12 : ∀ y : Fin 36, entry 0 12 y.val = gram 0 12 y.val := by decide +kernel
private theorem ok0_13 : ∀ y : Fin 36, entry 0 13 y.val = gram 0 13 y.val := by decide +kernel
private theorem ok0_14 : ∀ y : Fin 36, entry 0 14 y.val = gram 0 14 y.val := by decide +kernel
private theorem ok0_15 : ∀ y : Fin 36, entry 0 15 y.val = gram 0 15 y.val := by decide +kernel
private theorem ok0_16 : ∀ y : Fin 36, entry 0 16 y.val = gram 0 16 y.val := by decide +kernel
private theorem ok0_17 : ∀ y : Fin 36, entry 0 17 y.val = gram 0 17 y.val := by decide +kernel
private theorem ok0_18 : ∀ y : Fin 36, entry 0 18 y.val = gram 0 18 y.val := by decide +kernel
private theorem ok0_19 : ∀ y : Fin 36, entry 0 19 y.val = gram 0 19 y.val := by decide +kernel
private theorem ok0_20 : ∀ y : Fin 36, entry 0 20 y.val = gram 0 20 y.val := by decide +kernel
private theorem ok0_21 : ∀ y : Fin 36, entry 0 21 y.val = gram 0 21 y.val := by decide +kernel
private theorem ok0_22 : ∀ y : Fin 36, entry 0 22 y.val = gram 0 22 y.val := by decide +kernel
private theorem ok0_23 : ∀ y : Fin 36, entry 0 23 y.val = gram 0 23 y.val := by decide +kernel
private theorem ok0_24 : ∀ y : Fin 36, entry 0 24 y.val = gram 0 24 y.val := by decide +kernel
private theorem ok0_25 : ∀ y : Fin 36, entry 0 25 y.val = gram 0 25 y.val := by decide +kernel
private theorem ok0_26 : ∀ y : Fin 36, entry 0 26 y.val = gram 0 26 y.val := by decide +kernel
private theorem ok0_27 : ∀ y : Fin 36, entry 0 27 y.val = gram 0 27 y.val := by decide +kernel
private theorem ok0_28 : ∀ y : Fin 36, entry 0 28 y.val = gram 0 28 y.val := by decide +kernel
private theorem ok0_29 : ∀ y : Fin 36, entry 0 29 y.val = gram 0 29 y.val := by decide +kernel
private theorem ok0_30 : ∀ y : Fin 36, entry 0 30 y.val = gram 0 30 y.val := by decide +kernel
private theorem ok0_31 : ∀ y : Fin 36, entry 0 31 y.val = gram 0 31 y.val := by decide +kernel
private theorem ok0_32 : ∀ y : Fin 36, entry 0 32 y.val = gram 0 32 y.val := by decide +kernel
private theorem ok0_33 : ∀ y : Fin 36, entry 0 33 y.val = gram 0 33 y.val := by decide +kernel
private theorem ok0_34 : ∀ y : Fin 36, entry 0 34 y.val = gram 0 34 y.val := by decide +kernel
private theorem ok0_35 : ∀ y : Fin 36, entry 0 35 y.val = gram 0 35 y.val := by decide +kernel
private theorem ok0 : ∀ x y : Fin 36, entry 0 x.val y.val = gram 0 x.val y.val
  | ⟨0,_⟩ => ok0_0
  | ⟨1,_⟩ => ok0_1
  | ⟨2,_⟩ => ok0_2
  | ⟨3,_⟩ => ok0_3
  | ⟨4,_⟩ => ok0_4
  | ⟨5,_⟩ => ok0_5
  | ⟨6,_⟩ => ok0_6
  | ⟨7,_⟩ => ok0_7
  | ⟨8,_⟩ => ok0_8
  | ⟨9,_⟩ => ok0_9
  | ⟨10,_⟩ => ok0_10
  | ⟨11,_⟩ => ok0_11
  | ⟨12,_⟩ => ok0_12
  | ⟨13,_⟩ => ok0_13
  | ⟨14,_⟩ => ok0_14
  | ⟨15,_⟩ => ok0_15
  | ⟨16,_⟩ => ok0_16
  | ⟨17,_⟩ => ok0_17
  | ⟨18,_⟩ => ok0_18
  | ⟨19,_⟩ => ok0_19
  | ⟨20,_⟩ => ok0_20
  | ⟨21,_⟩ => ok0_21
  | ⟨22,_⟩ => ok0_22
  | ⟨23,_⟩ => ok0_23
  | ⟨24,_⟩ => ok0_24
  | ⟨25,_⟩ => ok0_25
  | ⟨26,_⟩ => ok0_26
  | ⟨27,_⟩ => ok0_27
  | ⟨28,_⟩ => ok0_28
  | ⟨29,_⟩ => ok0_29
  | ⟨30,_⟩ => ok0_30
  | ⟨31,_⟩ => ok0_31
  | ⟨32,_⟩ => ok0_32
  | ⟨33,_⟩ => ok0_33
  | ⟨34,_⟩ => ok0_34
  | ⟨35,_⟩ => ok0_35
  | ⟨n+36,h⟩ => by omega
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
private theorem ok23_0 : ∀ y : Fin 36, entry 23 0 y.val = gram 23 0 y.val := by decide +kernel
private theorem ok23_1 : ∀ y : Fin 36, entry 23 1 y.val = gram 23 1 y.val := by decide +kernel
private theorem ok23_2 : ∀ y : Fin 36, entry 23 2 y.val = gram 23 2 y.val := by decide +kernel
private theorem ok23_3 : ∀ y : Fin 36, entry 23 3 y.val = gram 23 3 y.val := by decide +kernel
private theorem ok23_4 : ∀ y : Fin 36, entry 23 4 y.val = gram 23 4 y.val := by decide +kernel
private theorem ok23_5 : ∀ y : Fin 36, entry 23 5 y.val = gram 23 5 y.val := by decide +kernel
private theorem ok23_6 : ∀ y : Fin 36, entry 23 6 y.val = gram 23 6 y.val := by decide +kernel
private theorem ok23_7 : ∀ y : Fin 36, entry 23 7 y.val = gram 23 7 y.val := by decide +kernel
private theorem ok23_8 : ∀ y : Fin 36, entry 23 8 y.val = gram 23 8 y.val := by decide +kernel
private theorem ok23_9 : ∀ y : Fin 36, entry 23 9 y.val = gram 23 9 y.val := by decide +kernel
private theorem ok23_10 : ∀ y : Fin 36, entry 23 10 y.val = gram 23 10 y.val := by decide +kernel
private theorem ok23_11 : ∀ y : Fin 36, entry 23 11 y.val = gram 23 11 y.val := by decide +kernel
private theorem ok23_12 : ∀ y : Fin 36, entry 23 12 y.val = gram 23 12 y.val := by decide +kernel
private theorem ok23_13 : ∀ y : Fin 36, entry 23 13 y.val = gram 23 13 y.val := by decide +kernel
private theorem ok23_14 : ∀ y : Fin 36, entry 23 14 y.val = gram 23 14 y.val := by decide +kernel
private theorem ok23_15 : ∀ y : Fin 36, entry 23 15 y.val = gram 23 15 y.val := by decide +kernel
private theorem ok23_16 : ∀ y : Fin 36, entry 23 16 y.val = gram 23 16 y.val := by decide +kernel
private theorem ok23_17 : ∀ y : Fin 36, entry 23 17 y.val = gram 23 17 y.val := by decide +kernel
private theorem ok23_18 : ∀ y : Fin 36, entry 23 18 y.val = gram 23 18 y.val := by decide +kernel
private theorem ok23_19 : ∀ y : Fin 36, entry 23 19 y.val = gram 23 19 y.val := by decide +kernel
private theorem ok23_20 : ∀ y : Fin 36, entry 23 20 y.val = gram 23 20 y.val := by decide +kernel
private theorem ok23_21 : ∀ y : Fin 36, entry 23 21 y.val = gram 23 21 y.val := by decide +kernel
private theorem ok23_22 : ∀ y : Fin 36, entry 23 22 y.val = gram 23 22 y.val := by decide +kernel
private theorem ok23_23 : ∀ y : Fin 36, entry 23 23 y.val = gram 23 23 y.val := by decide +kernel
private theorem ok23_24 : ∀ y : Fin 36, entry 23 24 y.val = gram 23 24 y.val := by decide +kernel
private theorem ok23_25 : ∀ y : Fin 36, entry 23 25 y.val = gram 23 25 y.val := by decide +kernel
private theorem ok23_26 : ∀ y : Fin 36, entry 23 26 y.val = gram 23 26 y.val := by decide +kernel
private theorem ok23_27 : ∀ y : Fin 36, entry 23 27 y.val = gram 23 27 y.val := by decide +kernel
private theorem ok23_28 : ∀ y : Fin 36, entry 23 28 y.val = gram 23 28 y.val := by decide +kernel
private theorem ok23_29 : ∀ y : Fin 36, entry 23 29 y.val = gram 23 29 y.val := by decide +kernel
private theorem ok23_30 : ∀ y : Fin 36, entry 23 30 y.val = gram 23 30 y.val := by decide +kernel
private theorem ok23_31 : ∀ y : Fin 36, entry 23 31 y.val = gram 23 31 y.val := by decide +kernel
private theorem ok23_32 : ∀ y : Fin 36, entry 23 32 y.val = gram 23 32 y.val := by decide +kernel
private theorem ok23_33 : ∀ y : Fin 36, entry 23 33 y.val = gram 23 33 y.val := by decide +kernel
private theorem ok23_34 : ∀ y : Fin 36, entry 23 34 y.val = gram 23 34 y.val := by decide +kernel
private theorem ok23_35 : ∀ y : Fin 36, entry 23 35 y.val = gram 23 35 y.val := by decide +kernel
private theorem ok23 : ∀ x y : Fin 36, entry 23 x.val y.val = gram 23 x.val y.val
  | ⟨0,_⟩ => ok23_0
  | ⟨1,_⟩ => ok23_1
  | ⟨2,_⟩ => ok23_2
  | ⟨3,_⟩ => ok23_3
  | ⟨4,_⟩ => ok23_4
  | ⟨5,_⟩ => ok23_5
  | ⟨6,_⟩ => ok23_6
  | ⟨7,_⟩ => ok23_7
  | ⟨8,_⟩ => ok23_8
  | ⟨9,_⟩ => ok23_9
  | ⟨10,_⟩ => ok23_10
  | ⟨11,_⟩ => ok23_11
  | ⟨12,_⟩ => ok23_12
  | ⟨13,_⟩ => ok23_13
  | ⟨14,_⟩ => ok23_14
  | ⟨15,_⟩ => ok23_15
  | ⟨16,_⟩ => ok23_16
  | ⟨17,_⟩ => ok23_17
  | ⟨18,_⟩ => ok23_18
  | ⟨19,_⟩ => ok23_19
  | ⟨20,_⟩ => ok23_20
  | ⟨21,_⟩ => ok23_21
  | ⟨22,_⟩ => ok23_22
  | ⟨23,_⟩ => ok23_23
  | ⟨24,_⟩ => ok23_24
  | ⟨25,_⟩ => ok23_25
  | ⟨26,_⟩ => ok23_26
  | ⟨27,_⟩ => ok23_27
  | ⟨28,_⟩ => ok23_28
  | ⟨29,_⟩ => ok23_29
  | ⟨30,_⟩ => ok23_30
  | ⟨31,_⟩ => ok23_31
  | ⟨32,_⟩ => ok23_32
  | ⟨33,_⟩ => ok23_33
  | ⟨34,_⟩ => ok23_34
  | ⟨35,_⟩ => ok23_35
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
private theorem ok2 (x y : Fin 36) : entry 2 x.val y.val = gram 2 x.val y.val := rfl
private theorem ok5 (x y : Fin 36) : entry 5 x.val y.val = gram 5 x.val y.val := rfl
private theorem ok6 (x y : Fin 36) : entry 6 x.val y.val = gram 6 x.val y.val := rfl
private theorem ok7 (x y : Fin 36) : entry 7 x.val y.val = gram 7 x.val y.val := rfl
private theorem ok8 (x y : Fin 36) : entry 8 x.val y.val = gram 8 x.val y.val := rfl
private theorem ok10 (x y : Fin 36) : entry 10 x.val y.val = gram 10 x.val y.val := rfl
private theorem ok11 (x y : Fin 36) : entry 11 x.val y.val = gram 11 x.val y.val := rfl
private theorem ok12 (x y : Fin 36) : entry 12 x.val y.val = gram 12 x.val y.val := rfl
private theorem ok13 (x y : Fin 36) : entry 13 x.val y.val = gram 13 x.val y.val := rfl
private theorem ok14 (x y : Fin 36) : entry 14 x.val y.val = gram 14 x.val y.val := rfl
private theorem ok17 (x y : Fin 36) : entry 17 x.val y.val = gram 17 x.val y.val := rfl
private theorem ok18 (x y : Fin 36) : entry 18 x.val y.val = gram 18 x.val y.val := rfl
private theorem ok19 (x y : Fin 36) : entry 19 x.val y.val = gram 19 x.val y.val := rfl
private theorem ok20 (x y : Fin 36) : entry 20 x.val y.val = gram 20 x.val y.val := rfl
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

end CH.CompromiseGeneric.Cases.n42_d14_h16_rpooled
