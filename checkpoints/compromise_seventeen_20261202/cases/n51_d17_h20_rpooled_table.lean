import checkpoints.compromise_generic_20261201.cg_MomentScore

namespace CH.CompromiseGeneric.Cases.n51_d17_h20_rpooled
open BudgetTable Four

def shape : Shape := ⟨17,20,13,13,false⟩

private def w0 : Row := ⟨6205219997,215330839630,0,-305756492814,0,56409644841,0⟩
private def w1 : Row := ⟨0,0,0,-154400937519,0,0,0⟩
private def w2 : Row := ⟨0,0,0,-68376670167,1479491410,95839680400,0⟩
private def w4 : Row := ⟨0,0,0,-222536757235,1803078081,0,0⟩
private def w5 : Row := ⟨0,0,0,-153426167294,0,0,0⟩
private def w8 : Row := ⟨0,0,0,-44648757751,4164396399,83308274440,0⟩
private def w9 : Row := ⟨-34413681508,8914712065,0,24293203323,0,7627437545,0⟩
private def w10 : Row := ⟨0,0,0,65950384946,0,0,0⟩
private def w11 : Row := ⟨22932949289,-18766485621,0,83331712049,0,11030277531,0⟩
private def w12 : Row := ⟨-5801009424,7217710462,0,-35860485147,0,0,0⟩
private def w13 : Row := ⟨-100462581941,-23170584981,0,52303767201,0,0,0⟩
private def w14 : Row := ⟨0,0,0,0,0,19785078769,0⟩
private def w15 : Row := ⟨0,0,0,-51746404657,0,8638824424,0⟩
private def w17 : Row := ⟨0,0,0,-44998354495,0,52019062,0⟩
private def w27 : Row := ⟨5521897083,23323741444,0,-16081930919,26298909510,0,0⟩
private def w28 : Row := ⟨-1859644601,0,0,4445764338,0,0,0⟩
private def w29 : Row := ⟨0,0,0,-32825331326,0,9668214064,0⟩
private def w30 : Row := ⟨0,0,0,-90270399543,0,34214257556,0⟩
private def w31 : Row := ⟨114440409402,192027571577,0,-2252341971,0,0,0⟩
private def w32 : Row := ⟨0,0,0,6357098831,0,39670480554,0⟩
private def w33 : Row := ⟨0,0,0,-39978479910,0,21692451309,0⟩
private def w34 : Row := ⟨0,0,0,-43186505920,0,0,0⟩
private def w35 : Row := ⟨0,0,0,-44126044120,0,8840943964,0⟩
private def w36 : Row := ⟨83152454879,125303913562,0,-45677684021,0,0,0⟩
private def w37 : Row := ⟨-70859447244,-23921036054,0,-28756662786,0,0,0⟩
private def w38 : Row := ⟨0,0,0,-202438950896,0,0,0⟩
private def w39 : Row := ⟨68813365860,19406649988,0,5434234828,0,0,0⟩
private def w40 : Row := ⟨0,8222207814,0,-5374940328,0,0,0⟩
private def w41 : Row := ⟨0,0,0,-29622331250,0,0,0⟩
private def w42 : Row := ⟨0,0,0,-45824600250,0,0,0⟩
private def w44 : Row := ⟨0,0,0,-67798046952,0,0,0⟩
private def w45 : Row := ⟨0,8831659188,0,0,0,31657256896,0⟩
private def w46 : Row := ⟨0,0,0,0,0,14477222264,0⟩
private def w47 : Row := ⟨0,0,0,-48876335791,0,0,0⟩
private def w48 : Row := ⟨-42516931453,38592639481,0,0,0,66076704149,0⟩
private def w49 : Row := ⟨0,47815731212,0,0,4820593492,3459363956,0⟩
private def w51 : Row := ⟨-131098601584,0,0,0,0,88048177815,0⟩
private def w52 : Row := ⟨-179046726597,-44704802568,0,31567305711,0,10661641186,0⟩
private def w53 : Row := ⟨0,0,0,-23611469679,0,30083688428,0⟩
private def w81 : Row := ⟨0,18494413280,0,-5728701789,0,0,0⟩
private def w82 : Row := ⟨0,40576068924,0,0,0,0,0⟩
private def w83 : Row := ⟨0,0,0,-58093211225,0,932717300,0⟩
private def w87 : Row := ⟨0,0,0,-31456612153,0,26923463,0⟩
private def w88 : Row := ⟨14040941822,23508133517,0,-33229569126,0,0,0⟩
private def w89 : Row := ⟨0,0,0,-80534736432,0,0,0⟩
private def w99 : Row := ⟨-4355888922,47528851081,0,0,0,0,0⟩
private def w100 : Row := ⟨435642258,57799345217,0,0,0,0,0⟩
private def w101 : Row := ⟨0,0,0,-50112284545,0,175558252,0⟩
private def w105 : Row := ⟨-4297189792,12533125986,0,-649922920,0,0,0⟩
private def w106 : Row := ⟨9628689908,0,0,-2455868382,0,0,0⟩
private def w107 : Row := ⟨0,0,0,-52850863603,0,793913883,0⟩
private def w135 : Row := ⟨0,0,0,-72807344636,20525097226,0,0⟩
private def w136 : Row := ⟨0,27260768292,0,-63367525094,1796243409,9632716223,0⟩
private def w137 : Row := ⟨0,20234031779,0,-74712859871,0,4707057601,0⟩
private def w139 : Row := ⟨0,0,0,-2859327101,0,7452023177,0⟩
private def w140 : Row := ⟨-25187600295,0,0,-79270640371,0,0,0⟩
private def w143 : Row := ⟨0,0,0,-23881089829,16263857531,11390209029,0⟩
private def w144 : Row := ⟨-11743270587,1924881313,0,40063591907,0,0,0⟩
private def w145 : Row := ⟨5560369400,44232127748,0,-10827308358,0,0,0⟩
private def w146 : Row := ⟨0,0,0,-31401953193,13915896959,0,0⟩
private def w147 : Row := ⟨32481841793,48846446656,0,-32074112891,0,6720624096,0⟩
private def w148 : Row := ⟨5390364766,-4350409816,0,0,0,0,0⟩
private def w149 : Row := ⟨0,34219060200,0,-40242792129,0,0,0⟩
private def w150 : Row := ⟨-18204173281,0,0,-64466364073,5831193118,16437399753,0⟩
private def w152 : Row := ⟨0,33597490968,0,0,15282186392,0,0⟩
private def w189 : Row := ⟨0,25213927069,0,-26444461279,0,0,0⟩
private def w190 : Row := ⟨12941040148,62049523066,0,-51786204563,0,0,0⟩
private def w191 : Row := ⟨0,67740959482,0,-80809665169,0,0,0⟩
private def w195 : Row := ⟨-20093781461,0,0,-1443163908,1576816159,0,0⟩
private def w196 : Row := ⟨4508898612,0,0,-26197989986,0,0,0⟩
private def w197 : Row := ⟨-20898740604,53284183492,0,-136980584948,0,16212774320,0⟩
private def w198 : Row := ⟨-17610916263,25697332392,0,8310239566,0,0,0⟩
private def w199 : Row := ⟨-19180070691,2499569701,0,-33994979061,0,0,0⟩
private def w200 : Row := ⟨0,0,0,-76503064467,0,0,0⟩
private def w204 : Row := ⟨1611879352,-6559446857,0,-57414106172,0,0,0⟩
private def w206 : Row := ⟨5465317911,0,0,-87423640259,0,0,0⟩
private def w207 : Row := ⟨-14030009355,73805274299,0,-52758217041,2636558343,3001153942,0⟩
private def w208 : Row := ⟨-3494562920,94342303280,0,-114256041904,0,15000882356,0⟩
private def w209 : Row := ⟨1935539817,61660034286,0,-95790157466,0,0,0⟩
private def w213 : Row := ⟨6651393386,31495384403,0,-41775555490,3242183686,2691019306,0⟩
private def w214 : Row := ⟨0,5647136616,0,-68438995277,0,15707022097,0⟩
private def w215 : Row := ⟨0,10156061291,0,-94798279743,2432990344,12046399754,0⟩
private def w405 : Row := ⟨0,0,0,-36766704265,0,0,0⟩
private def w407 : Row := ⟨0,42525331453,0,-52168005728,0,1716075596,0⟩
private def w413 : Row := ⟨0,0,0,-63357261458,0,0,0⟩
private def w414 : Row := ⟨-7055186084,12944206592,0,-26707402405,0,0,0⟩
private def w416 : Row := ⟨0,0,0,-19368276156,0,0,0⟩
private def w420 : Row := ⟨-4577963147,20899226455,0,-41140602651,0,26670584,0⟩
private def w422 : Row := ⟨4513677363,4328222996,0,-31307524299,0,0,0⟩
private def w433 : Row := ⟨0,0,0,0,1298259662,0,0⟩
private def w434 : Row := ⟨0,0,0,0,19226383819,0,0⟩
private def w436 : Row := ⟨0,0,0,-4184301199,0,0,0⟩
private def w440 : Row := ⟨0,0,0,-7734398285,0,0,0⟩
private def w441 : Row := ⟨0,0,0,34059698891,0,0,0⟩
private def w442 : Row := ⟨0,0,0,-24050986890,0,0,0⟩
private def w443 : Row := ⟨0,0,0,-31236361476,0,0,0⟩
private def w446 : Row := ⟨0,0,0,-33801541318,16285201477,0,0⟩
private def w449 : Row := ⟨0,0,0,-16652733496,0,0,0⟩
private def w459 : Row := ⟨12445881615,10001189333,0,-25428829729,0,0,0⟩
private def w460 : Row := ⟨0,0,0,0,8727510156,0,0⟩
private def w461 : Row := ⟨0,0,0,-92790042629,0,0,0⟩
private def w462 : Row := ⟨0,0,0,26520948393,0,0,0⟩
private def w464 : Row := ⟨0,0,0,-83988457601,0,0,0⟩
private def w465 : Row := ⟨0,0,0,-36697730924,0,0,0⟩
private def w466 : Row := ⟨0,0,0,-7095444592,0,0,0⟩
private def w467 : Row := ⟨0,0,0,-82754416710,0,0,0⟩
private def w468 : Row := ⟨0,0,0,910378282,0,0,0⟩
private def w470 : Row := ⟨0,-20817597378,0,-16424471212,0,0,0⟩
private def w473 : Row := ⟨0,0,0,351449635,0,0,0⟩
private def w474 : Row := ⟨0,0,0,-4188493437,0,0,0⟩
private def w476 : Row := ⟨0,0,0,-42452272899,0,0,0⟩
private def w477 : Row := ⟨0,0,0,-4976154598,0,0,0⟩
private def w479 : Row := ⟨0,0,0,-61162796299,0,0,0⟩
private def w480 : Row := ⟨0,0,0,-71414635177,0,0,0⟩
private def w483 : Row := ⟨0,0,0,-40209546545,0,0,0⟩
private def w484 : Row := ⟨0,0,0,-49137227017,0,0,0⟩
private def w485 : Row := ⟨0,0,0,-61185233827,0,0,0⟩
private def w513 : Row := ⟨0,0,0,1952387563,0,0,0⟩
private def w514 : Row := ⟨0,0,0,28871926259,26325758277,0,0⟩
private def w515 : Row := ⟨0,0,0,-31909010834,0,0,0⟩
private def w516 : Row := ⟨0,0,0,0,3746598113,0,0⟩
private def w517 : Row := ⟨0,0,0,2724086998,0,0,0⟩
private def w518 : Row := ⟨0,0,0,-56544148927,0,0,0⟩
private def w519 : Row := ⟨0,0,0,-32333333652,0,0,0⟩
private def w520 : Row := ⟨0,0,0,-28646452172,0,0,0⟩
private def w521 : Row := ⟨0,0,0,-55001054081,0,0,0⟩
private def w531 : Row := ⟨0,0,0,18848625654,4568034976,0,0⟩
private def w532 : Row := ⟨0,0,0,-14818208997,0,0,0⟩
private def w533 : Row := ⟨0,0,0,-26025434183,0,0,0⟩
private def w534 : Row := ⟨0,0,0,40139115046,0,0,0⟩
private def w535 : Row := ⟨0,0,0,23357913953,0,0,0⟩
private def w537 : Row := ⟨0,0,0,-4047827775,0,0,0⟩
private def w538 : Row := ⟨0,0,0,-17481529973,3030718359,0,0⟩
private def w539 : Row := ⟨0,0,0,-47100865789,0,0,0⟩
private def w567 : Row := ⟨12572826924,12120503049,0,-31359399239,34905931642,0,0⟩
private def w568 : Row := ⟨0,0,0,-15630754501,53435171591,0,0⟩
private def w569 : Row := ⟨0,0,0,-68222635212,95536598423,0,0⟩
private def w571 : Row := ⟨0,0,0,-5388562484,87562351572,0,0⟩
private def w572 : Row := ⟨0,0,0,-94019349577,0,0,0⟩
private def w575 : Row := ⟨0,0,0,-73199770145,19467366026,0,0⟩
private def w576 : Row := ⟨-40127710809,27933142991,0,6870311464,0,0,0⟩
private def w577 : Row := ⟨-4293665981,0,0,7664978674,0,0,0⟩
private def w578 : Row := ⟨0,1809836510,0,-9423930834,0,0,0⟩
private def w579 : Row := ⟨21276640796,41722018020,0,0,0,0,0⟩
private def w580 : Row := ⟨13694171633,0,0,0,0,0,0⟩
private def w582 : Row := ⟨0,0,0,-64918328372,0,0,0⟩
private def w584 : Row := ⟨0,0,0,-2941984727,18659487245,0,0⟩
private def w621 : Row := ⟨-28186950925,19489356494,0,29768119965,0,0,0⟩
private def w622 : Row := ⟨0,7920177289,0,69962417438,0,0,0⟩
private def w623 : Row := ⟨0,0,0,-16249042892,0,0,0⟩
private def w624 : Row := ⟨0,0,0,-14968284321,6971576932,0,0⟩
private def w625 : Row := ⟨-24947897618,-20505237971,0,9948360067,0,0,0⟩
private def w626 : Row := ⟨0,0,0,-69379611051,0,0,0⟩
private def w627 : Row := ⟨0,0,0,-17717596359,18137064309,0,0⟩
private def w628 : Row := ⟨-22597672782,48447586228,0,-36958505888,3545610552,0,0⟩
private def w629 : Row := ⟨0,0,0,-75781779037,56866757482,0,0⟩
private def w630 : Row := ⟨-8530639220,33790134485,0,-12228940337,0,0,0⟩
private def w631 : Row := ⟨-12466994103,-11863583780,0,-53933634549,0,0,0⟩
private def w632 : Row := ⟨0,0,0,-98190367450,0,0,0⟩
private def w633 : Row := ⟨1221810607,31688170066,0,0,0,0,0⟩
private def w634 : Row := ⟨8898493699,28218369245,0,-7619071147,0,0,0⟩
private def w635 : Row := ⟨0,0,0,-37608301116,0,0,0⟩
private def w636 : Row := ⟨0,0,0,-27859972762,1657565660,0,0⟩
private def w638 : Row := ⟨0,0,0,-82091900047,0,0,0⟩
private def w639 : Row := ⟨0,58792801404,0,0,0,0,0⟩
private def w640 : Row := ⟨0,47974815408,0,0,5555820301,0,0⟩
private def w641 : Row := ⟨0,0,0,6567927919,106431868802,0,0⟩
private def w642 : Row := ⟨-24408652940,16887449235,0,-17910397495,0,0,0⟩
private def w643 : Row := ⟨0,-21673918244,0,-54359569923,0,0,0⟩
private def w645 : Row := ⟨0,23407675472,0,0,74242399675,0,0⟩
private def w646 : Row := ⟨-28663856523,63553487966,0,0,75946604346,0,0⟩
private def w647 : Row := ⟨0,0,0,0,121406488222,0,0⟩
private def w837 : Row := ⟨0,0,0,3288618427,2023241663,0,0⟩
private def w838 : Row := ⟨-26161102495,36488911724,0,64732493357,0,0,0⟩
private def w839 : Row := ⟨-26650672586,68308228362,0,0,0,0,0⟩
private def w841 : Row := ⟨0,0,0,64469853116,0,0,0⟩
private def w842 : Row := ⟨-37106888837,49597422637,0,-26030867421,0,0,0⟩
private def w845 : Row := ⟨0,0,0,-59315893431,0,0,0⟩
private def w846 : Row := ⟨-17104793857,27130959991,0,13688967228,0,0,0⟩
private def w847 : Row := ⟨-19321696827,-34477302352,0,17902509687,0,0,0⟩
private def w848 : Row := ⟨-8269610319,66639159841,0,-21693090510,6044602419,0,0⟩
private def w849 : Row := ⟨-18918499192,96962417832,0,0,0,0,0⟩
private def w850 : Row := ⟨0,0,0,-14017185157,0,0,0⟩
private def w851 : Row := ⟨-27207896654,21298972350,0,-49189656356,0,0,0⟩
private def w852 : Row := ⟨-27654511701,92377073257,0,-38782194859,0,0,0⟩
private def w854 : Row := ⟨-3030617258,111270338681,0,-51252053204,616171655,0,0⟩
private def w1296 : Row := ⟨0,0,0,-2622484597,0,0,0⟩
private def w1297 : Row := ⟨0,0,0,2649828759,0,0,0⟩
private def w1300 : Row := ⟨0,0,0,7379958260,0,0,0⟩
private def w1305 : Row := ⟨0,0,0,-4319999874,0,0,0⟩
private def w1306 : Row := ⟨0,0,0,-25746631318,0,0,0⟩
private def w1308 : Row := ⟨0,0,0,-3820533552,0,0,0⟩
private def w1309 : Row := ⟨0,0,0,-23540480342,0,0,0⟩
private def w1323 : Row := ⟨0,0,0,3039640342,0,0,0⟩
private def w1324 : Row := ⟨0,0,0,29759278152,0,0,0⟩
private def w1326 : Row := ⟨0,0,0,3674640525,0,0,0⟩
private def w1327 : Row := ⟨0,0,0,10207893300,0,0,0⟩
private def w1330 : Row := ⟨0,0,0,-5219015271,0,0,0⟩
private def w1335 : Row := ⟨0,0,0,-21577244216,0,0,0⟩
private def w1336 : Row := ⟨0,0,0,-16172345053,0,0,0⟩
private def w1338 : Row := ⟨0,0,0,-25500947431,0,0,0⟩
private def w1341 : Row := ⟨0,0,0,4577201705,0,0,0⟩
private def w1342 : Row := ⟨0,0,0,15679139219,8793420974,0,0⟩
private def w1344 : Row := ⟨0,0,0,-6259808425,0,0,0⟩
private def w1345 : Row := ⟨0,0,0,5988610787,0,0,0⟩
private def w1347 : Row := ⟨0,0,0,-21615681407,0,0,0⟩
private def w1348 : Row := ⟨0,0,0,-56146180096,0,0,0⟩
private def w1377 : Row := ⟨0,20452094978,0,-10857008882,0,0,0⟩
private def w1378 : Row := ⟨0,0,0,-6385091280,0,0,0⟩
private def w1380 : Row := ⟨0,0,0,-6583712772,0,0,0⟩
private def w1381 : Row := ⟨0,0,0,-7075487050,0,0,0⟩
private def w1383 : Row := ⟨0,0,0,-13515427580,0,0,0⟩
private def w1384 : Row := ⟨0,0,0,-6051902781,0,0,0⟩
private def w1395 : Row := ⟨0,0,0,-8777845819,0,0,0⟩
private def w1396 : Row := ⟨6031057791,20078063415,0,-8277656884,0,0,0⟩
private def w1398 : Row := ⟨0,0,0,-11234801880,0,0,0⟩
private def w1399 : Row := ⟨0,0,0,-8502494268,0,0,0⟩
private def w1401 : Row := ⟨0,0,0,-7022497719,0,0,0⟩
private def w1402 : Row := ⟨0,0,0,-3945270856,0,0,0⟩
private def w1431 : Row := ⟨0,0,0,59599196359,0,0,0⟩
private def w1432 : Row := ⟨0,0,0,27295966239,0,0,0⟩
private def w1433 : Row := ⟨0,0,0,-7875623481,0,0,0⟩
private def w1436 : Row := ⟨0,0,0,-32865861730,0,0,0⟩
private def w1439 : Row := ⟨0,0,0,-7968647326,0,0,0⟩
private def w1440 : Row := ⟨0,0,0,52415817132,0,0,0⟩
private def w1441 : Row := ⟨0,0,0,30931002978,0,0,0⟩
private def w1442 : Row := ⟨0,0,0,-60552651451,0,0,0⟩
private def w1444 : Row := ⟨0,0,0,54939222873,0,0,0⟩
private def w1445 : Row := ⟨0,0,0,-29804033988,0,0,0⟩
private def w1446 : Row := ⟨0,0,0,-49490204587,0,0,0⟩
private def w1448 : Row := ⟨0,0,0,-21228106371,0,0,0⟩
private def w1485 : Row := ⟨-10960557450,29431237310,0,3157619113,0,0,0⟩
private def w1486 : Row := ⟨0,0,0,10649966732,0,0,0⟩
private def w1487 : Row := ⟨0,0,0,-20586984567,0,0,0⟩
private def w1488 : Row := ⟨0,0,0,1787280428,0,0,0⟩
private def w1489 : Row := ⟨0,0,0,2055785341,0,0,0⟩
private def w1490 : Row := ⟨0,0,0,-32741793627,0,0,0⟩
private def w1491 : Row := ⟨0,0,0,1131211621,0,0,0⟩
private def w1492 : Row := ⟨0,0,0,2353966602,0,0,0⟩
private def w1493 : Row := ⟨0,0,0,-45548447490,0,0,0⟩
private def w1496 : Row := ⟨-16142305620,-19184959937,0,-67572905733,0,0,0⟩
private def w1497 : Row := ⟨0,0,0,-8411962414,0,0,0⟩
private def w1498 : Row := ⟨0,0,0,-3528938586,0,0,0⟩
private def w1499 : Row := ⟨0,0,0,34055104365,0,0,0⟩
private def w1500 : Row := ⟨0,0,0,-10953486901,0,0,0⟩
private def w1502 : Row := ⟨0,0,0,-158183149257,0,0,0⟩
private def w1504 : Row := ⟨-13023603467,49806494560,0,-3960964149,12952403490,0,0⟩
private def w1505 : Row := ⟨0,0,0,-27215626903,0,0,0⟩
private def w1506 : Row := ⟨0,0,0,-12350692614,0,0,0⟩
private def w1510 : Row := ⟨0,0,0,-10297626955,4370397761,0,0⟩
private def w1511 : Row := ⟨0,0,0,-15607447166,0,0,0⟩
private def w1701 : Row := ⟨-10346130151,12265113931,0,-4397063667,0,0,0⟩
private def w1702 : Row := ⟨0,0,0,-2561717713,0,0,0⟩
private def w1703 : Row := ⟨0,0,0,-2559952144,0,0,0⟩
private def w1706 : Row := ⟨0,0,0,-4076489910,0,0,0⟩
private def w1709 : Row := ⟨0,0,0,-1561041429,0,0,0⟩
private def w1710 : Row := ⟨-27014715208,24568296954,0,0,0,0,0⟩
private def w1711 : Row := ⟨-20214348073,23188656649,0,-1165252103,0,0,0⟩
private def w1712 : Row := ⟨-8735283525,14750903452,0,-1204107645,0,0,0⟩
private def w1713 : Row := ⟨-10662356613,7723230872,0,-1200958043,0,0,0⟩
private def w1714 : Row := ⟨-16317696232,21741621073,0,0,0,0,0⟩
private def w1715 : Row := ⟨0,0,0,1311969490,0,0,0⟩
private def w1716 : Row := ⟨0,0,0,-3297627609,0,0,0⟩

private def part0 (code : Nat) : Row :=
  if code < 15 then (if code < 9 then (if code < 4 then (if code < 1 then (if code == 0 then w0 else default) else (if code < 2 then (if code == 1 then w1 else default) else (if code == 2 then w2 else default))) else (if code < 5 then (if code == 4 then w4 else default) else (if code < 8 then (if code == 5 then w5 else default) else (if code == 8 then w8 else default)))) else (if code < 12 then (if code < 10 then (if code == 9 then w9 else default) else (if code < 11 then (if code == 10 then w10 else default) else (if code == 11 then w11 else default))) else (if code < 13 then (if code == 12 then w12 else default) else (if code < 14 then (if code == 13 then w13 else default) else (if code == 14 then w14 else default))))) else (if code < 31 then (if code < 28 then (if code < 17 then (if code == 15 then w15 else default) else (if code < 27 then (if code == 17 then w17 else default) else (if code == 27 then w27 else default))) else (if code < 29 then (if code == 28 then w28 else default) else (if code < 30 then (if code == 29 then w29 else default) else (if code == 30 then w30 else default)))) else (if code < 34 then (if code < 32 then (if code == 31 then w31 else default) else (if code < 33 then (if code == 32 then w32 else default) else (if code == 33 then w33 else default))) else (if code < 35 then (if code == 34 then w34 else default) else (if code < 36 then (if code == 35 then w35 else default) else (if code == 36 then w36 else default)))))

private def part37 (code : Nat) : Row :=
  if code < 51 then (if code < 44 then (if code < 40 then (if code < 38 then (if code == 37 then w37 else default) else (if code < 39 then (if code == 38 then w38 else default) else (if code == 39 then w39 else default))) else (if code < 41 then (if code == 40 then w40 else default) else (if code < 42 then (if code == 41 then w41 else default) else (if code == 42 then w42 else default)))) else (if code < 47 then (if code < 45 then (if code == 44 then w44 else default) else (if code < 46 then (if code == 45 then w45 else default) else (if code == 46 then w46 else default))) else (if code < 48 then (if code == 47 then w47 else default) else (if code < 49 then (if code == 48 then w48 else default) else (if code == 49 then w49 else default))))) else (if code < 87 then (if code < 81 then (if code < 52 then (if code == 51 then w51 else default) else (if code < 53 then (if code == 52 then w52 else default) else (if code == 53 then w53 else default))) else (if code < 82 then (if code == 81 then w81 else default) else (if code < 83 then (if code == 82 then w82 else default) else (if code == 83 then w83 else default)))) else (if code < 99 then (if code < 88 then (if code == 87 then w87 else default) else (if code < 89 then (if code == 88 then w88 else default) else (if code == 89 then w89 else default))) else (if code < 100 then (if code == 99 then w99 else default) else (if code < 101 then (if code == 100 then w100 else default) else (if code == 101 then w101 else default)))))

private def part105 (code : Nat) : Row :=
  if code < 147 then (if code < 139 then (if code < 135 then (if code < 106 then (if code == 105 then w105 else default) else (if code < 107 then (if code == 106 then w106 else default) else (if code == 107 then w107 else default))) else (if code < 136 then (if code == 135 then w135 else default) else (if code < 137 then (if code == 136 then w136 else default) else (if code == 137 then w137 else default)))) else (if code < 144 then (if code < 140 then (if code == 139 then w139 else default) else (if code < 143 then (if code == 140 then w140 else default) else (if code == 143 then w143 else default))) else (if code < 145 then (if code == 144 then w144 else default) else (if code < 146 then (if code == 145 then w145 else default) else (if code == 146 then w146 else default))))) else (if code < 190 then (if code < 150 then (if code < 148 then (if code == 147 then w147 else default) else (if code < 149 then (if code == 148 then w148 else default) else (if code == 149 then w149 else default))) else (if code < 152 then (if code == 150 then w150 else default) else (if code < 189 then (if code == 152 then w152 else default) else (if code == 189 then w189 else default)))) else (if code < 196 then (if code < 191 then (if code == 190 then w190 else default) else (if code < 195 then (if code == 191 then w191 else default) else (if code == 195 then w195 else default))) else (if code < 197 then (if code == 196 then w196 else default) else (if code < 198 then (if code == 197 then w197 else default) else (if code == 198 then w198 else default)))))

private def part199 (code : Nat) : Row :=
  if code < 413 then (if code < 209 then (if code < 206 then (if code < 200 then (if code == 199 then w199 else default) else (if code < 204 then (if code == 200 then w200 else default) else (if code == 204 then w204 else default))) else (if code < 207 then (if code == 206 then w206 else default) else (if code < 208 then (if code == 207 then w207 else default) else (if code == 208 then w208 else default)))) else (if code < 215 then (if code < 213 then (if code == 209 then w209 else default) else (if code < 214 then (if code == 213 then w213 else default) else (if code == 214 then w214 else default))) else (if code < 405 then (if code == 215 then w215 else default) else (if code < 407 then (if code == 405 then w405 else default) else (if code == 407 then w407 else default))))) else (if code < 434 then (if code < 420 then (if code < 414 then (if code == 413 then w413 else default) else (if code < 416 then (if code == 414 then w414 else default) else (if code == 416 then w416 else default))) else (if code < 422 then (if code == 420 then w420 else default) else (if code < 433 then (if code == 422 then w422 else default) else (if code == 433 then w433 else default)))) else (if code < 441 then (if code < 436 then (if code == 434 then w434 else default) else (if code < 440 then (if code == 436 then w436 else default) else (if code == 440 then w440 else default))) else (if code < 442 then (if code == 441 then w441 else default) else (if code < 443 then (if code == 442 then w442 else default) else (if code == 443 then w443 else default)))))

private def part446 (code : Nat) : Row :=
  if code < 473 then (if code < 464 then (if code < 460 then (if code < 449 then (if code == 446 then w446 else default) else (if code < 459 then (if code == 449 then w449 else default) else (if code == 459 then w459 else default))) else (if code < 461 then (if code == 460 then w460 else default) else (if code < 462 then (if code == 461 then w461 else default) else (if code == 462 then w462 else default)))) else (if code < 467 then (if code < 465 then (if code == 464 then w464 else default) else (if code < 466 then (if code == 465 then w465 else default) else (if code == 466 then w466 else default))) else (if code < 468 then (if code == 467 then w467 else default) else (if code < 470 then (if code == 468 then w468 else default) else (if code == 470 then w470 else default))))) else (if code < 483 then (if code < 477 then (if code < 474 then (if code == 473 then w473 else default) else (if code < 476 then (if code == 474 then w474 else default) else (if code == 476 then w476 else default))) else (if code < 479 then (if code == 477 then w477 else default) else (if code < 480 then (if code == 479 then w479 else default) else (if code == 480 then w480 else default)))) else (if code < 513 then (if code < 484 then (if code == 483 then w483 else default) else (if code < 485 then (if code == 484 then w484 else default) else (if code == 485 then w485 else default))) else (if code < 514 then (if code == 513 then w513 else default) else (if code < 515 then (if code == 514 then w514 else default) else (if code == 515 then w515 else default)))))

private def part516 (code : Nat) : Row :=
  if code < 538 then (if code < 531 then (if code < 519 then (if code < 517 then (if code == 516 then w516 else default) else (if code < 518 then (if code == 517 then w517 else default) else (if code == 518 then w518 else default))) else (if code < 520 then (if code == 519 then w519 else default) else (if code < 521 then (if code == 520 then w520 else default) else (if code == 521 then w521 else default)))) else (if code < 534 then (if code < 532 then (if code == 531 then w531 else default) else (if code < 533 then (if code == 532 then w532 else default) else (if code == 533 then w533 else default))) else (if code < 535 then (if code == 534 then w534 else default) else (if code < 537 then (if code == 535 then w535 else default) else (if code == 537 then w537 else default))))) else (if code < 572 then (if code < 568 then (if code < 539 then (if code == 538 then w538 else default) else (if code < 567 then (if code == 539 then w539 else default) else (if code == 567 then w567 else default))) else (if code < 569 then (if code == 568 then w568 else default) else (if code < 571 then (if code == 569 then w569 else default) else (if code == 571 then w571 else default)))) else (if code < 577 then (if code < 575 then (if code == 572 then w572 else default) else (if code < 576 then (if code == 575 then w575 else default) else (if code == 576 then w576 else default))) else (if code < 578 then (if code == 577 then w577 else default) else (if code < 579 then (if code == 578 then w578 else default) else (if code == 579 then w579 else default)))))

private def part580 (code : Nat) : Row :=
  if code < 630 then (if code < 624 then (if code < 621 then (if code < 582 then (if code == 580 then w580 else default) else (if code < 584 then (if code == 582 then w582 else default) else (if code == 584 then w584 else default))) else (if code < 622 then (if code == 621 then w621 else default) else (if code < 623 then (if code == 622 then w622 else default) else (if code == 623 then w623 else default)))) else (if code < 627 then (if code < 625 then (if code == 624 then w624 else default) else (if code < 626 then (if code == 625 then w625 else default) else (if code == 626 then w626 else default))) else (if code < 628 then (if code == 627 then w627 else default) else (if code < 629 then (if code == 628 then w628 else default) else (if code == 629 then w629 else default))))) else (if code < 636 then (if code < 633 then (if code < 631 then (if code == 630 then w630 else default) else (if code < 632 then (if code == 631 then w631 else default) else (if code == 632 then w632 else default))) else (if code < 634 then (if code == 633 then w633 else default) else (if code < 635 then (if code == 634 then w634 else default) else (if code == 635 then w635 else default)))) else (if code < 640 then (if code < 638 then (if code == 636 then w636 else default) else (if code < 639 then (if code == 638 then w638 else default) else (if code == 639 then w639 else default))) else (if code < 641 then (if code == 640 then w640 else default) else (if code < 642 then (if code == 641 then w641 else default) else (if code == 642 then w642 else default)))))

private def part643 (code : Nat) : Row :=
  if code < 848 then (if code < 839 then (if code < 647 then (if code < 645 then (if code == 643 then w643 else default) else (if code < 646 then (if code == 645 then w645 else default) else (if code == 646 then w646 else default))) else (if code < 837 then (if code == 647 then w647 else default) else (if code < 838 then (if code == 837 then w837 else default) else (if code == 838 then w838 else default)))) else (if code < 845 then (if code < 841 then (if code == 839 then w839 else default) else (if code < 842 then (if code == 841 then w841 else default) else (if code == 842 then w842 else default))) else (if code < 846 then (if code == 845 then w845 else default) else (if code < 847 then (if code == 846 then w846 else default) else (if code == 847 then w847 else default))))) else (if code < 1296 then (if code < 851 then (if code < 849 then (if code == 848 then w848 else default) else (if code < 850 then (if code == 849 then w849 else default) else (if code == 850 then w850 else default))) else (if code < 852 then (if code == 851 then w851 else default) else (if code < 854 then (if code == 852 then w852 else default) else (if code == 854 then w854 else default)))) else (if code < 1305 then (if code < 1297 then (if code == 1296 then w1296 else default) else (if code < 1300 then (if code == 1297 then w1297 else default) else (if code == 1300 then w1300 else default))) else (if code < 1306 then (if code == 1305 then w1305 else default) else (if code < 1308 then (if code == 1306 then w1306 else default) else (if code == 1308 then w1308 else default)))))

private def part1309 (code : Nat) : Row :=
  if code < 1345 then (if code < 1335 then (if code < 1326 then (if code < 1323 then (if code == 1309 then w1309 else default) else (if code < 1324 then (if code == 1323 then w1323 else default) else (if code == 1324 then w1324 else default))) else (if code < 1327 then (if code == 1326 then w1326 else default) else (if code < 1330 then (if code == 1327 then w1327 else default) else (if code == 1330 then w1330 else default)))) else (if code < 1341 then (if code < 1336 then (if code == 1335 then w1335 else default) else (if code < 1338 then (if code == 1336 then w1336 else default) else (if code == 1338 then w1338 else default))) else (if code < 1342 then (if code == 1341 then w1341 else default) else (if code < 1344 then (if code == 1342 then w1342 else default) else (if code == 1344 then w1344 else default))))) else (if code < 1381 then (if code < 1377 then (if code < 1347 then (if code == 1345 then w1345 else default) else (if code < 1348 then (if code == 1347 then w1347 else default) else (if code == 1348 then w1348 else default))) else (if code < 1378 then (if code == 1377 then w1377 else default) else (if code < 1380 then (if code == 1378 then w1378 else default) else (if code == 1380 then w1380 else default)))) else (if code < 1395 then (if code < 1383 then (if code == 1381 then w1381 else default) else (if code < 1384 then (if code == 1383 then w1383 else default) else (if code == 1384 then w1384 else default))) else (if code < 1396 then (if code == 1395 then w1395 else default) else (if code < 1398 then (if code == 1396 then w1396 else default) else (if code == 1398 then w1398 else default)))))

private def part1399 (code : Nat) : Row :=
  if code < 1445 then (if code < 1436 then (if code < 1431 then (if code < 1401 then (if code == 1399 then w1399 else default) else (if code < 1402 then (if code == 1401 then w1401 else default) else (if code == 1402 then w1402 else default))) else (if code < 1432 then (if code == 1431 then w1431 else default) else (if code < 1433 then (if code == 1432 then w1432 else default) else (if code == 1433 then w1433 else default)))) else (if code < 1441 then (if code < 1439 then (if code == 1436 then w1436 else default) else (if code < 1440 then (if code == 1439 then w1439 else default) else (if code == 1440 then w1440 else default))) else (if code < 1442 then (if code == 1441 then w1441 else default) else (if code < 1444 then (if code == 1442 then w1442 else default) else (if code == 1444 then w1444 else default))))) else (if code < 1488 then (if code < 1485 then (if code < 1446 then (if code == 1445 then w1445 else default) else (if code < 1448 then (if code == 1446 then w1446 else default) else (if code == 1448 then w1448 else default))) else (if code < 1486 then (if code == 1485 then w1485 else default) else (if code < 1487 then (if code == 1486 then w1486 else default) else (if code == 1487 then w1487 else default)))) else (if code < 1491 then (if code < 1489 then (if code == 1488 then w1488 else default) else (if code < 1490 then (if code == 1489 then w1489 else default) else (if code == 1490 then w1490 else default))) else (if code < 1492 then (if code == 1491 then w1491 else default) else (if code < 1493 then (if code == 1492 then w1492 else default) else (if code == 1493 then w1493 else default)))))

private def part1496 (code : Nat) : Row :=
  if code < 1701 then (if code < 1502 then (if code < 1498 then (if code < 1497 then (if code == 1496 then w1496 else default) else (if code == 1497 then w1497 else default)) else (if code < 1499 then (if code == 1498 then w1498 else default) else (if code < 1500 then (if code == 1499 then w1499 else default) else (if code == 1500 then w1500 else default)))) else (if code < 1506 then (if code < 1504 then (if code == 1502 then w1502 else default) else (if code < 1505 then (if code == 1504 then w1504 else default) else (if code == 1505 then w1505 else default))) else (if code < 1510 then (if code == 1506 then w1506 else default) else (if code < 1511 then (if code == 1510 then w1510 else default) else (if code == 1511 then w1511 else default))))) else (if code < 1711 then (if code < 1706 then (if code < 1702 then (if code == 1701 then w1701 else default) else (if code < 1703 then (if code == 1702 then w1702 else default) else (if code == 1703 then w1703 else default))) else (if code < 1709 then (if code == 1706 then w1706 else default) else (if code < 1710 then (if code == 1709 then w1709 else default) else (if code == 1710 then w1710 else default)))) else (if code < 1714 then (if code < 1712 then (if code == 1711 then w1711 else default) else (if code < 1713 then (if code == 1712 then w1712 else default) else (if code == 1713 then w1713 else default))) else (if code < 1715 then (if code == 1714 then w1714 else default) else (if code < 1716 then (if code == 1715 then w1715 else default) else (if code == 1716 then w1716 else default)))))

def weights (code : Nat) : Row :=
  if code < 516 then (if code < 105 then (if code < 37 then (part0 code) else (part37 code)) else (if code < 199 then (part105 code) else (if code < 446 then (part199 code) else (part446 code)))) else (if code < 1309 then (if code < 580 then (part516 code) else (if code < 643 then (part580 code) else (part643 code))) else (if code < 1399 then (part1309 code) else (if code < 1496 then (part1399 code) else (part1496 code))))

open PairMoment

private def v0 : Array Int := #[-2,4,2,4,-1,-6,2,-6,8,-5,2,-1,2,5,0,-1,0,1,0,0,0,0,0,0,0,0,0,-7,0,3,0,0,0,3,0,6]
private def v1 : Array Int := #[0,-2,-1,1,3,3,0,0,-3,0,5,0,1,-7,0,-1,0,0,0,0,0,0,0,0,0,0,0,8,0,-3,0,0,0,-5,0,-1]
private def v2 : Array Int := #[1,0,-3,-2,0,6,-2,2,0,2,2,0,3,-1,-4,0,0,0,0,0,0,0,0,0,0,0,0,-1,8,2,0,0,0,2,-7,0]
private def v3 : Array Int := #[1,1,0,-6,1,0,-6,8,0,-4,-1,0,-3,-1,8,0,-1,0,0,0,0,0,0,0,0,0,0,6,-7,-3,0,0,0,4,-2,2]
private def v4 : Array Int := #[1,2,0,-1,-3,0,4,-1,0,-1,1,-3,8,-1,-1,0,-1,0,0,0,0,0,0,0,0,0,0,6,-3,-8,0,0,0,-6,7,4]
private def v5 : Array Int := #[2,0,0,0,0,3,0,3,-6,-1,-2,-2,-2,0,6,-2,6,-2,0,0,0,0,0,0,0,0,0,8,-4,0,-4,-4,2,0,2,0]
private def v6 : Array Int := #[8,0,-8,0,0,3,-8,3,2,-1,0,-1,0,-2,2,-1,2,-1,0,0,0,0,0,0,0,0,0,-1,7,0,7,-8,-4,0,-4,0]
private def v7 : Array Int := #[0,0,-5,0,0,8,5,-8,0,0,-4,-2,4,0,-5,2,5,0,0,0,0,0,0,0,0,0,0,0,8,-2,-8,0,1,2,-1,0]
private def v8 : Array Int := #[0,1,-2,0,0,0,-7,0,7,0,-4,0,1,1,-1,4,0,-1,0,0,0,0,0,0,0,0,0,-6,8,0,4,-6,1,-1,0,0]
private def v9 : Array Int := #[-7,-7,0,2,1,0,1,5,0,8,0,5,-5,0,-5,-5,-6,4,0,0,0,0,0,0,0,0,0,-7,2,-3,4,-1,0,1,1,-1]
private def v10 : Array Int := #[-6,5,0,0,1,0,6,-5,0,-2,0,8,4,0,-7,-3,2,-1,0,0,0,0,0,0,0,0,0,1,-3,-1,-2,0,5,0,2,0]
private def v11 : Array Int := #[-1,7,0,-1,1,0,0,1,0,0,0,2,3,0,1,4,-5,0,0,0,0,0,0,0,0,0,0,0,2,-1,8,0,-4,-1,1,2]
private def v12 : Array Int := #[0,-3,0,-1,0,0,3,0,0,0,1,8,0,0,-5,1,0,-6,0,0,0,0,0,0,0,0,0,0,-6,0,-8,7,6,0,0,0]
private def v13 : Array Int := #[-1,-6,0,0,3,0,4,0,0,1,0,-3,3,-1,-5,8,0,-3,0,0,0,0,0,0,0,0,0,-1,1,0,3,3,-6,2,0,-2]
private def v14 : Array Int := #[1,-5,0,1,4,0,0,0,0,-4,-1,0,0,0,-1,8,0,-2,0,0,0,0,0,0,0,0,0,0,2,3,0,0,-4,0,0,-2]
private def v15 : Array Int := #[1,-2,-2,-2,0,8,-2,8,-7,6,0,0,0,-3,0,0,0,0,0,0,0,0,0,0,0,0,0,-3,0,2,0,0,0,2,0,3]
private def v16 : Array Int := #[0,-3,-6,2,3,4,-1,0,2,2,6,0,-2,-6,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,3,0,0,0,-7,0,-5]
private def v17 : Array Int := #[-3,0,-1,3,0,2,3,0,-1,1,1,2,0,0,-2,0,0,0,0,0,0,0,0,0,0,0,0,1,8,0,0,0,0,1,-6,0]
private def v18 : Array Int := #[0,0,2,0,0,-2,8,0,-7,0,-2,0,-4,5,2,0,0,0,0,0,0,0,0,0,0,0,0,2,-2,0,0,0,0,2,0,0]
private def v19 : Array Int := #[-7,-1,0,7,1,0,2,1,0,-1,0,8,-1,0,-4,0,0,0,0,0,0,0,0,0,0,0,0,-2,4,3,0,0,0,0,-3,1]
private def v20 : Array Int := #[3,-2,0,1,-3,0,2,0,0,-2,1,-1,8,0,-4,0,0,0,0,0,0,0,0,0,0,0,0,-7,3,-4,0,0,0,2,3,4]
private def v21 : Array Int := #[-1,4,0,8,-5,0,-7,3,0,8,0,-7,-1,0,0,0,0,2,0,0,0,0,0,0,0,0,0,2,2,2,0,0,0,1,-3,-3]
private def v22 : Array Int := #[0,1,1,1,0,0,1,0,-1,3,-4,-4,-4,1,8,-4,8,-1,0,0,0,0,0,0,0,0,0,1,8,0,8,-7,-4,0,-4,0]
private def v23 : Array Int := #[5,0,-3,0,-1,-3,-3,-3,5,2,-3,-3,-3,3,3,-3,3,0,0,0,0,0,0,0,0,0,0,-6,-5,0,-5,-5,8,0,8,0]
private def v24 : Array Int := #[-4,-1,1,0,0,0,8,0,-6,0,-2,0,0,5,-2,2,0,-4,0,0,0,0,0,0,0,0,0,8,-6,0,-8,3,1,0,0,0]
private def v25 : Array Int := #[3,1,1,0,0,0,-2,0,0,0,-6,1,0,2,-1,8,0,-3,0,0,0,0,0,0,0,0,0,-3,3,0,0,1,0,1,0,0]
private def v26 : Array Int := #[0,5,0,0,0,0,8,-8,0,-4,0,-1,7,0,-5,5,0,0,0,0,0,0,0,0,0,0,0,-3,6,-1,1,0,1,0,1,0]
private def v27 : Array Int := #[-4,-2,0,1,0,0,3,1,0,1,0,-1,-2,0,-4,-3,0,8,0,0,0,0,0,0,0,0,0,0,-1,-2,-1,3,2,0,-2,0]
private def v28 : Array Int := #[-2,8,0,-1,-2,0,-2,1,0,4,0,-8,1,0,3,2,-5,6,0,0,0,0,0,0,0,0,0,0,0,0,7,-2,-3,0,3,0]
private def v29 : Array Int := #[1,-7,0,0,1,0,3,0,0,2,0,1,0,0,-4,8,0,-8,0,0,0,0,0,0,0,0,0,-3,-1,0,-4,5,1,0,0,-1]
private def v30 : Array Int := #[2,1,0,3,0,0,-2,-3,0,0,0,-3,2,2,0,0,2,-3,0,0,0,0,0,0,0,0,0,0,0,8,-6,-1,0,0,-1,0]
private def v31 : Array Int := #[5,-1,0,-1,0,0,0,0,0,1,0,2,0,0,0,2,0,-4,0,0,0,0,0,0,0,0,0,2,1,1,1,8,-6,1,-6,-1]
private def v32 : Array Int := #[1,6,0,-3,-3,0,0,0,0,6,0,0,0,0,0,-6,0,1,0,0,0,0,0,0,0,0,0,0,-2,1,8,0,-1,-1,0,-3]
private def v33 : Array Int := #[-3,2,0,-1,1,0,0,0,0,-1,-1,1,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,-3,-4,-1,1,-1,8,0,0]

def factors : Nat → Factors
  | 0 => [(19226559, fun x => v0[x]?.getD 0),(50968811, fun x => v15[x]?.getD 0)]
  | 1 => [(27689630, fun x => v1[x]?.getD 0),(2114277, fun x => v16[x]?.getD 0)]
  | 3 => [(53877199, fun x => v2[x]?.getD 0),(406978612, fun x => v17[x]?.getD 0)]
  | 4 => [(111074677, fun x => v18[x]?.getD 0)]
  | 9 => [(2635932, fun x => v3[x]?.getD 0),(2031573, fun x => v4[x]?.getD 0),(13600357, fun x => v19[x]?.getD 0),(644563, fun x => v20[x]?.getD 0)]
  | 11 => [(7058116, fun x => v21[x]?.getD 0)]
  | 15 => [(125381657, fun x => v5[x]?.getD 0),(37814704, fun x => v6[x]?.getD 0),(18388531, fun x => v7[x]?.getD 0),(28661244, fun x => v22[x]?.getD 0),(74083881, fun x => v23[x]?.getD 0)]
  | 16 => [(54761013, fun x => v8[x]?.getD 0),(79555567, fun x => v24[x]?.getD 0),(233715395, fun x => v25[x]?.getD 0)]
  | 21 => [(25172639, fun x => v9[x]?.getD 0),(1694821, fun x => v10[x]?.getD 0),(17890190, fun x => v11[x]?.getD 0),(8734606, fun x => v26[x]?.getD 0),(338534092, fun x => v27[x]?.getD 0),(557752, fun x => v28[x]?.getD 0)]
  | 22 => [(39550344, fun x => v12[x]?.getD 0),(257215212, fun x => v13[x]?.getD 0),(99669403, fun x => v29[x]?.getD 0)]
  | 23 => [(60713872, fun x => v30[x]?.getD 0)]
  | 45 => [(6969881, fun x => v31[x]?.getD 0)]
  | 46 => [(2024754, fun x => v14[x]?.getD 0),(6121745, fun x => v32[x]?.getD 0),(4208177, fun x => v33[x]?.getD 0)]
  | _ => []

def gram : Gram := fun p => dot (factors p)

def score := netScore shape weights gram

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def g0_0 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (127875047 : Int) else default) else (if code == 1 then (-255750094 : Int) else default)) else (if code < 3 then (if code == 2 then (-178843858 : Int) else default) else (if code < 4 then (if code == 3 then (-255750094 : Int) else default) else (if code == 4 then (38453118 : Int) else default)))) else (if code < 7 then (if code < 6 then (if code == 5 then (638469196 : Int) else default) else (if code == 6 then (-178843858 : Int) else default)) else (if code < 8 then (if code == 7 then (638469196 : Int) else default) else (if code < 9 then (if code == 8 then (-664406621 : Int) else default) else (if code == 9 then (498078456 : Int) else default))))) else (if code < 17 then (if code < 12 then (if code < 11 then (if code == 10 then (-76906236 : Int) else default) else (if code == 11 then (38453118 : Int) else default)) else (if code < 13 then (if code == 12 then (-76906236 : Int) else default) else (if code < 15 then (if code == 13 then (-345172023 : Int) else default) else (if code == 15 then (38453118 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 17 then (-38453118 : Int) else default) else (if code == 27 then (116265393 : Int) else default)) else (if code < 33 then (if code == 29 then (-13421732 : Int) else default) else (if code < 35 then (if code == 33 then (-13421732 : Int) else default) else (if code == 35 then (-77812275 : Int) else default)))))

private def g0_1 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (-255750094 : Int) else default) else (if code == 1 then (511500188 : Int) else default)) else (if code < 3 then (if code == 2 then (357687716 : Int) else default) else (if code < 4 then (if code == 3 then (511500188 : Int) else default) else (if code == 4 then (-76906236 : Int) else default)))) else (if code < 7 then (if code < 6 then (if code == 5 then (-1276938392 : Int) else default) else (if code == 6 then (357687716 : Int) else default)) else (if code < 8 then (if code == 7 then (-1276938392 : Int) else default) else (if code < 9 then (if code == 8 then (1328813242 : Int) else default) else (if code == 9 then (-996156912 : Int) else default))))) else (if code < 17 then (if code < 12 then (if code < 11 then (if code == 10 then (153812472 : Int) else default) else (if code == 11 then (-76906236 : Int) else default)) else (if code < 13 then (if code == 12 then (153812472 : Int) else default) else (if code < 15 then (if code == 13 then (690344046 : Int) else default) else (if code == 15 then (-76906236 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 17 then (76906236 : Int) else default) else (if code == 27 then (-232530786 : Int) else default)) else (if code < 33 then (if code == 29 then (26843464 : Int) else default) else (if code < 35 then (if code == 33 then (26843464 : Int) else default) else (if code == 35 then (155624550 : Int) else default)))))

private def g0_2 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (-178843858 : Int) else default) else (if code == 1 then (357687716 : Int) else default)) else (if code < 3 then (if code == 2 then (280781480 : Int) else default) else (if code < 4 then (if code == 3 then (357687716 : Int) else default) else (if code == 4 then (-38453118 : Int) else default)))) else (if code < 7 then (if code < 6 then (if code == 5 then (-1046219684 : Int) else default) else (if code == 6 then (280781480 : Int) else default)) else (if code < 8 then (if code == 7 then (-1046219684 : Int) else default) else (if code < 9 then (if code == 8 then (1021188298 : Int) else default) else (if code == 9 then (-803891322 : Int) else default))))) else (if code < 17 then (if code < 12 then (if code < 11 then (if code == 10 then (76906236 : Int) else default) else (if code == 11 then (-38453118 : Int) else default)) else (if code < 13 then (if code == 12 then (76906236 : Int) else default) else (if code < 15 then (if code == 13 then (498078456 : Int) else default) else (if code == 15 then (-38453118 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 17 then (38453118 : Int) else default) else (if code == 27 then (36641040 : Int) else default)) else (if code < 33 then (if code == 29 then (-88515890 : Int) else default) else (if code < 35 then (if code == 33 then (-88515890 : Int) else default) else (if code == 35 then (-75094158 : Int) else default)))))

private def g0_3 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (-255750094 : Int) else default) else (if code == 1 then (511500188 : Int) else default)) else (if code < 3 then (if code == 2 then (357687716 : Int) else default) else (if code < 4 then (if code == 3 then (511500188 : Int) else default) else (if code == 4 then (-76906236 : Int) else default)))) else (if code < 7 then (if code < 6 then (if code == 5 then (-1276938392 : Int) else default) else (if code == 6 then (357687716 : Int) else default)) else (if code < 8 then (if code == 7 then (-1276938392 : Int) else default) else (if code < 9 then (if code == 8 then (1328813242 : Int) else default) else (if code == 9 then (-996156912 : Int) else default))))) else (if code < 17 then (if code < 12 then (if code < 11 then (if code == 10 then (153812472 : Int) else default) else (if code == 11 then (-76906236 : Int) else default)) else (if code < 13 then (if code == 12 then (153812472 : Int) else default) else (if code < 15 then (if code == 13 then (690344046 : Int) else default) else (if code == 15 then (-76906236 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 17 then (76906236 : Int) else default) else (if code == 27 then (-232530786 : Int) else default)) else (if code < 33 then (if code == 29 then (26843464 : Int) else default) else (if code < 35 then (if code == 33 then (26843464 : Int) else default) else (if code == 35 then (155624550 : Int) else default)))))

private def g0_4 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (38453118 : Int) else default) else (if code == 1 then (-76906236 : Int) else default)) else (if code < 3 then (if code == 2 then (-38453118 : Int) else default) else (if code < 4 then (if code == 3 then (-76906236 : Int) else default) else (if code == 4 then (19226559 : Int) else default)))) else (if code < 7 then (if code < 6 then (if code == 5 then (115359354 : Int) else default) else (if code == 6 then (-38453118 : Int) else default)) else (if code < 8 then (if code == 7 then (115359354 : Int) else default) else (if code < 9 then (if code == 8 then (-153812472 : Int) else default) else (if code == 9 then (96132795 : Int) else default))))) else (if code < 17 then (if code < 12 then (if code < 11 then (if code == 10 then (-38453118 : Int) else default) else (if code == 11 then (19226559 : Int) else default)) else (if code < 13 then (if code == 12 then (-38453118 : Int) else default) else (if code < 15 then (if code == 13 then (-96132795 : Int) else default) else (if code == 15 then (19226559 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 17 then (-19226559 : Int) else default) else (if code == 27 then (134585913 : Int) else default)) else (if code < 33 then (if code == 29 then (-57679677 : Int) else default) else (if code < 35 then (if code == 33 then (-57679677 : Int) else default) else (if code == 35 then (-115359354 : Int) else default)))))

private def g0_5 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (638469196 : Int) else default) else (if code == 1 then (-1276938392 : Int) else default)) else (if code < 3 then (if code == 2 then (-1046219684 : Int) else default) else (if code < 4 then (if code == 3 then (-1276938392 : Int) else default) else (if code == 4 then (115359354 : Int) else default)))) else (if code < 7 then (if code < 6 then (if code == 5 then (3954160028 : Int) else default) else (if code == 6 then (-1046219684 : Int) else default)) else (if code < 8 then (if code == 7 then (3954160028 : Int) else default) else (if code < 9 then (if code == 8 then (-3777128248 : Int) else default) else (if code == 9 then (3023299698 : Int) else default))))) else (if code < 17 then (if code < 12 then (if code < 11 then (if code == 10 then (-230718708 : Int) else default) else (if code == 11 then (115359354 : Int) else default)) else (if code < 13 then (if code == 12 then (-230718708 : Int) else default) else (if code < 15 then (if code == 13 then (-1800048234 : Int) else default) else (if code == 15 then (115359354 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 17 then (-115359354 : Int) else default) else (if code == 27 then (-415735986 : Int) else default)) else (if code < 33 then (if code == 29 then (469422914 : Int) else default) else (if code < 35 then (if code == 33 then (469422914 : Int) else default) else (if code == 35 then (531095340 : Int) else default)))))

private def g0_6 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (-178843858 : Int) else default) else (if code == 1 then (357687716 : Int) else default)) else (if code < 3 then (if code == 2 then (280781480 : Int) else default) else (if code < 4 then (if code == 3 then (357687716 : Int) else default) else (if code == 4 then (-38453118 : Int) else default)))) else (if code < 7 then (if code < 6 then (if code == 5 then (-1046219684 : Int) else default) else (if code == 6 then (280781480 : Int) else default)) else (if code < 8 then (if code == 7 then (-1046219684 : Int) else default) else (if code < 9 then (if code == 8 then (1021188298 : Int) else default) else (if code == 9 then (-803891322 : Int) else default))))) else (if code < 17 then (if code < 12 then (if code < 11 then (if code == 10 then (76906236 : Int) else default) else (if code == 11 then (-38453118 : Int) else default)) else (if code < 13 then (if code == 12 then (76906236 : Int) else default) else (if code < 15 then (if code == 13 then (498078456 : Int) else default) else (if code == 15 then (-38453118 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 17 then (38453118 : Int) else default) else (if code == 27 then (36641040 : Int) else default)) else (if code < 33 then (if code == 29 then (-88515890 : Int) else default) else (if code < 35 then (if code == 33 then (-88515890 : Int) else default) else (if code == 35 then (-75094158 : Int) else default)))))

private def g0_7 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (638469196 : Int) else default) else (if code == 1 then (-1276938392 : Int) else default)) else (if code < 3 then (if code == 2 then (-1046219684 : Int) else default) else (if code < 4 then (if code == 3 then (-1276938392 : Int) else default) else (if code == 4 then (115359354 : Int) else default)))) else (if code < 7 then (if code < 6 then (if code == 5 then (3954160028 : Int) else default) else (if code == 6 then (-1046219684 : Int) else default)) else (if code < 8 then (if code == 7 then (3954160028 : Int) else default) else (if code < 9 then (if code == 8 then (-3777128248 : Int) else default) else (if code == 9 then (3023299698 : Int) else default))))) else (if code < 17 then (if code < 12 then (if code < 11 then (if code == 10 then (-230718708 : Int) else default) else (if code == 11 then (115359354 : Int) else default)) else (if code < 13 then (if code == 12 then (-230718708 : Int) else default) else (if code < 15 then (if code == 13 then (-1800048234 : Int) else default) else (if code == 15 then (115359354 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 17 then (-115359354 : Int) else default) else (if code == 27 then (-415735986 : Int) else default)) else (if code < 33 then (if code == 29 then (469422914 : Int) else default) else (if code < 35 then (if code == 33 then (469422914 : Int) else default) else (if code == 35 then (531095340 : Int) else default)))))

private def g0_8 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (-664406621 : Int) else default) else (if code == 1 then (1328813242 : Int) else default)) else (if code < 3 then (if code == 2 then (1021188298 : Int) else default) else (if code < 4 then (if code == 3 then (1328813242 : Int) else default) else (if code == 4 then (-153812472 : Int) else default)))) else (if code < 7 then (if code < 6 then (if code == 5 then (-3777128248 : Int) else default) else (if code == 6 then (1021188298 : Int) else default)) else (if code < 8 then (if code == 7 then (-3777128248 : Int) else default) else (if code < 9 then (if code == 8 then (3727971515 : Int) else default) else (if code == 9 then (-2909752422 : Int) else default))))) else (if code < 17 then (if code < 12 then (if code < 11 then (if code == 10 then (307624944 : Int) else default) else (if code == 11 then (-153812472 : Int) else default)) else (if code < 13 then (if code == 12 then (307624944 : Int) else default) else (if code < 15 then (if code == 13 then (1839407391 : Int) else default) else (if code == 15 then (-153812472 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 17 then (153812472 : Int) else default) else (if code == 27 then (-6342273 : Int) else default)) else (if code < 33 then (if code == 29 then (-252125938 : Int) else default) else (if code < 35 then (if code == 33 then (-252125938 : Int) else default) else (if code == 35 then (-147470199 : Int) else default)))))

private def g0_9 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (498078456 : Int) else default) else (if code == 1 then (-996156912 : Int) else default)) else (if code < 3 then (if code == 2 then (-803891322 : Int) else default) else (if code < 4 then (if code == 3 then (-996156912 : Int) else default) else (if code == 4 then (96132795 : Int) else default)))) else (if code < 7 then (if code < 6 then (if code == 5 then (3023299698 : Int) else default) else (if code == 6 then (-803891322 : Int) else default)) else (if code < 8 then (if code == 7 then (3023299698 : Int) else default) else (if code < 9 then (if code == 8 then (-2909752422 : Int) else default) else (if code == 9 then (2315541171 : Int) else default))))) else (if code < 17 then (if code < 12 then (if code < 11 then (if code == 10 then (-192265590 : Int) else default) else (if code == 11 then (96132795 : Int) else default)) else (if code < 13 then (if code == 12 then (-192265590 : Int) else default) else (if code < 15 then (if code == 13 then (-1398102573 : Int) else default) else (if code == 15 then (96132795 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 17 then (-96132795 : Int) else default) else (if code == 27 then (-244509033 : Int) else default)) else (if code < 33 then (if code == 29 then (323227347 : Int) else default) else (if code < 35 then (if code == 33 then (323227347 : Int) else default) else (if code == 35 then (340641828 : Int) else default)))))

private def g0_10 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (-76906236 : Int) else default) else (if code == 1 then (153812472 : Int) else default)) else (if code < 3 then (if code == 2 then (76906236 : Int) else default) else (if code < 4 then (if code == 3 then (153812472 : Int) else default) else (if code == 4 then (-38453118 : Int) else default)))) else (if code < 7 then (if code < 6 then (if code == 5 then (-230718708 : Int) else default) else (if code == 6 then (76906236 : Int) else default)) else (if code < 8 then (if code == 7 then (-230718708 : Int) else default) else (if code < 9 then (if code == 8 then (307624944 : Int) else default) else (if code == 9 then (-192265590 : Int) else default))))) else (if code < 17 then (if code < 12 then (if code < 11 then (if code == 10 then (76906236 : Int) else default) else (if code == 11 then (-38453118 : Int) else default)) else (if code < 13 then (if code == 12 then (76906236 : Int) else default) else (if code < 15 then (if code == 13 then (192265590 : Int) else default) else (if code == 15 then (-38453118 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 17 then (38453118 : Int) else default) else (if code == 27 then (-269171826 : Int) else default)) else (if code < 33 then (if code == 29 then (115359354 : Int) else default) else (if code < 35 then (if code == 33 then (115359354 : Int) else default) else (if code == 35 then (230718708 : Int) else default)))))

private def g0_11 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (38453118 : Int) else default) else (if code == 1 then (-76906236 : Int) else default)) else (if code < 3 then (if code == 2 then (-38453118 : Int) else default) else (if code < 4 then (if code == 3 then (-76906236 : Int) else default) else (if code == 4 then (19226559 : Int) else default)))) else (if code < 7 then (if code < 6 then (if code == 5 then (115359354 : Int) else default) else (if code == 6 then (-38453118 : Int) else default)) else (if code < 8 then (if code == 7 then (115359354 : Int) else default) else (if code < 9 then (if code == 8 then (-153812472 : Int) else default) else (if code == 9 then (96132795 : Int) else default))))) else (if code < 17 then (if code < 12 then (if code < 11 then (if code == 10 then (-38453118 : Int) else default) else (if code == 11 then (19226559 : Int) else default)) else (if code < 13 then (if code == 12 then (-38453118 : Int) else default) else (if code < 15 then (if code == 13 then (-96132795 : Int) else default) else (if code == 15 then (19226559 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 17 then (-19226559 : Int) else default) else (if code == 27 then (134585913 : Int) else default)) else (if code < 33 then (if code == 29 then (-57679677 : Int) else default) else (if code < 35 then (if code == 33 then (-57679677 : Int) else default) else (if code == 35 then (-115359354 : Int) else default)))))

private def g0_12 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (-76906236 : Int) else default) else (if code == 1 then (153812472 : Int) else default)) else (if code < 3 then (if code == 2 then (76906236 : Int) else default) else (if code < 4 then (if code == 3 then (153812472 : Int) else default) else (if code == 4 then (-38453118 : Int) else default)))) else (if code < 7 then (if code < 6 then (if code == 5 then (-230718708 : Int) else default) else (if code == 6 then (76906236 : Int) else default)) else (if code < 8 then (if code == 7 then (-230718708 : Int) else default) else (if code < 9 then (if code == 8 then (307624944 : Int) else default) else (if code == 9 then (-192265590 : Int) else default))))) else (if code < 17 then (if code < 12 then (if code < 11 then (if code == 10 then (76906236 : Int) else default) else (if code == 11 then (-38453118 : Int) else default)) else (if code < 13 then (if code == 12 then (76906236 : Int) else default) else (if code < 15 then (if code == 13 then (192265590 : Int) else default) else (if code == 15 then (-38453118 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 17 then (38453118 : Int) else default) else (if code == 27 then (-269171826 : Int) else default)) else (if code < 33 then (if code == 29 then (115359354 : Int) else default) else (if code < 35 then (if code == 33 then (115359354 : Int) else default) else (if code == 35 then (230718708 : Int) else default)))))

private def g0_13 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (-345172023 : Int) else default) else (if code == 1 then (690344046 : Int) else default)) else (if code < 3 then (if code == 2 then (498078456 : Int) else default) else (if code < 4 then (if code == 3 then (690344046 : Int) else default) else (if code == 4 then (-96132795 : Int) else default)))) else (if code < 7 then (if code < 6 then (if code == 5 then (-1800048234 : Int) else default) else (if code == 6 then (498078456 : Int) else default)) else (if code < 8 then (if code == 7 then (-1800048234 : Int) else default) else (if code < 9 then (if code == 8 then (1839407391 : Int) else default) else (if code == 9 then (-1398102573 : Int) else default))))) else (if code < 17 then (if code < 12 then (if code < 11 then (if code == 10 then (192265590 : Int) else default) else (if code == 11 then (-96132795 : Int) else default)) else (if code < 13 then (if code == 12 then (192265590 : Int) else default) else (if code < 15 then (if code == 13 then (939383274 : Int) else default) else (if code == 15 then (-96132795 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 17 then (96132795 : Int) else default) else (if code == 27 then (-214210266 : Int) else default)) else (if code < 33 then (if code == 29 then (-17414481 : Int) else default) else (if code < 35 then (if code == 33 then (-17414481 : Int) else default) else (if code == 35 then (118077471 : Int) else default)))))

private def g0_15 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (38453118 : Int) else default) else (if code == 1 then (-76906236 : Int) else default)) else (if code < 3 then (if code == 2 then (-38453118 : Int) else default) else (if code < 4 then (if code == 3 then (-76906236 : Int) else default) else (if code == 4 then (19226559 : Int) else default)))) else (if code < 7 then (if code < 6 then (if code == 5 then (115359354 : Int) else default) else (if code == 6 then (-38453118 : Int) else default)) else (if code < 8 then (if code == 7 then (115359354 : Int) else default) else (if code < 9 then (if code == 8 then (-153812472 : Int) else default) else (if code == 9 then (96132795 : Int) else default))))) else (if code < 17 then (if code < 12 then (if code < 11 then (if code == 10 then (-38453118 : Int) else default) else (if code == 11 then (19226559 : Int) else default)) else (if code < 13 then (if code == 12 then (-38453118 : Int) else default) else (if code < 15 then (if code == 13 then (-96132795 : Int) else default) else (if code == 15 then (19226559 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 17 then (-19226559 : Int) else default) else (if code == 27 then (134585913 : Int) else default)) else (if code < 33 then (if code == 29 then (-57679677 : Int) else default) else (if code < 35 then (if code == 33 then (-57679677 : Int) else default) else (if code == 35 then (-115359354 : Int) else default)))))

private def g0_17 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (-38453118 : Int) else default) else (if code == 1 then (76906236 : Int) else default)) else (if code < 3 then (if code == 2 then (38453118 : Int) else default) else (if code < 4 then (if code == 3 then (76906236 : Int) else default) else (if code == 4 then (-19226559 : Int) else default)))) else (if code < 7 then (if code < 6 then (if code == 5 then (-115359354 : Int) else default) else (if code == 6 then (38453118 : Int) else default)) else (if code < 8 then (if code == 7 then (-115359354 : Int) else default) else (if code < 9 then (if code == 8 then (153812472 : Int) else default) else (if code == 9 then (-96132795 : Int) else default))))) else (if code < 17 then (if code < 12 then (if code < 11 then (if code == 10 then (38453118 : Int) else default) else (if code == 11 then (-19226559 : Int) else default)) else (if code < 13 then (if code == 12 then (38453118 : Int) else default) else (if code < 15 then (if code == 13 then (96132795 : Int) else default) else (if code == 15 then (-19226559 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 17 then (19226559 : Int) else default) else (if code == 27 then (-134585913 : Int) else default)) else (if code < 33 then (if code == 29 then (57679677 : Int) else default) else (if code < 35 then (if code == 33 then (57679677 : Int) else default) else (if code == 35 then (115359354 : Int) else default)))))

private def g0_27 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (116265393 : Int) else default) else (if code == 1 then (-232530786 : Int) else default)) else (if code < 3 then (if code == 2 then (36641040 : Int) else default) else (if code < 4 then (if code == 3 then (-232530786 : Int) else default) else (if code == 4 then (134585913 : Int) else default)))) else (if code < 7 then (if code < 6 then (if code == 5 then (-415735986 : Int) else default) else (if code == 6 then (36641040 : Int) else default)) else (if code < 8 then (if code == 7 then (-415735986 : Int) else default) else (if code < 9 then (if code == 8 then (-6342273 : Int) else default) else (if code == 9 then (-244509033 : Int) else default))))) else (if code < 17 then (if code < 12 then (if code < 11 then (if code == 10 then (-269171826 : Int) else default) else (if code == 11 then (134585913 : Int) else default)) else (if code < 13 then (if code == 12 then (-269171826 : Int) else default) else (if code < 15 then (if code == 13 then (-214210266 : Int) else default) else (if code == 15 then (134585913 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 17 then (-134585913 : Int) else default) else (if code == 27 then (1400820690 : Int) else default)) else (if code < 33 then (if code == 29 then (-709570605 : Int) else default) else (if code < 35 then (if code == 33 then (-709570605 : Int) else default) else (if code == 35 then (-1266234777 : Int) else default)))))

private def g0_29 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (-13421732 : Int) else default) else (if code == 1 then (26843464 : Int) else default)) else (if code < 3 then (if code == 2 then (-88515890 : Int) else default) else (if code < 4 then (if code == 3 then (26843464 : Int) else default) else (if code == 4 then (-57679677 : Int) else default)))) else (if code < 7 then (if code < 6 then (if code == 5 then (469422914 : Int) else default) else (if code == 6 then (-88515890 : Int) else default)) else (if code < 8 then (if code == 7 then (469422914 : Int) else default) else (if code < 9 then (if code == 8 then (-252125938 : Int) else default) else (if code == 9 then (323227347 : Int) else default))))) else (if code < 17 then (if code < 12 then (if code < 11 then (if code == 10 then (115359354 : Int) else default) else (if code == 11 then (-57679677 : Int) else default)) else (if code < 13 then (if code == 12 then (115359354 : Int) else default) else (if code < 15 then (if code == 13 then (-17414481 : Int) else default) else (if code == 15 then (-57679677 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 17 then (57679677 : Int) else default) else (if code == 27 then (-709570605 : Int) else default)) else (if code < 33 then (if code == 29 then (376914275 : Int) else default) else (if code < 35 then (if code == 33 then (376914275 : Int) else default) else (if code == 35 then (651890928 : Int) else default)))))

private def g0_33 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (-13421732 : Int) else default) else (if code == 1 then (26843464 : Int) else default)) else (if code < 3 then (if code == 2 then (-88515890 : Int) else default) else (if code < 4 then (if code == 3 then (26843464 : Int) else default) else (if code == 4 then (-57679677 : Int) else default)))) else (if code < 7 then (if code < 6 then (if code == 5 then (469422914 : Int) else default) else (if code == 6 then (-88515890 : Int) else default)) else (if code < 8 then (if code == 7 then (469422914 : Int) else default) else (if code < 9 then (if code == 8 then (-252125938 : Int) else default) else (if code == 9 then (323227347 : Int) else default))))) else (if code < 17 then (if code < 12 then (if code < 11 then (if code == 10 then (115359354 : Int) else default) else (if code == 11 then (-57679677 : Int) else default)) else (if code < 13 then (if code == 12 then (115359354 : Int) else default) else (if code < 15 then (if code == 13 then (-17414481 : Int) else default) else (if code == 15 then (-57679677 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 17 then (57679677 : Int) else default) else (if code == 27 then (-709570605 : Int) else default)) else (if code < 33 then (if code == 29 then (376914275 : Int) else default) else (if code < 35 then (if code == 33 then (376914275 : Int) else default) else (if code == 35 then (651890928 : Int) else default)))))

private def g0_35 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 2 then (if code < 1 then (if code == 0 then (-77812275 : Int) else default) else (if code == 1 then (155624550 : Int) else default)) else (if code < 3 then (if code == 2 then (-75094158 : Int) else default) else (if code < 4 then (if code == 3 then (155624550 : Int) else default) else (if code == 4 then (-115359354 : Int) else default)))) else (if code < 7 then (if code < 6 then (if code == 5 then (531095340 : Int) else default) else (if code == 6 then (-75094158 : Int) else default)) else (if code < 8 then (if code == 7 then (531095340 : Int) else default) else (if code < 9 then (if code == 8 then (-147470199 : Int) else default) else (if code == 9 then (340641828 : Int) else default))))) else (if code < 17 then (if code < 12 then (if code < 11 then (if code == 10 then (230718708 : Int) else default) else (if code == 11 then (-115359354 : Int) else default)) else (if code < 13 then (if code == 12 then (230718708 : Int) else default) else (if code < 15 then (if code == 13 then (118077471 : Int) else default) else (if code == 15 then (-115359354 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code == 17 then (115359354 : Int) else default) else (if code == 27 then (-1266234777 : Int) else default)) else (if code < 33 then (if code == 29 then (651890928 : Int) else default) else (if code < 35 then (if code == 33 then (651890928 : Int) else default) else (if code == 35 then (1150875423 : Int) else default)))))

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
  | 11 => g0_11 y
  | 12 => g0_12 y
  | 13 => g0_13 y
  | 15 => g0_15 y
  | 17 => g0_17 y
  | 27 => g0_27 y
  | 29 => g0_29 y
  | 33 => g0_33 y
  | 35 => g0_35 y
  | _ => 0

private def g1_1 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 3 then (if code < 2 then (if code == 1 then (129787013 : Int) else default) else (if code == 2 then (93436246 : Int) else default)) else (if code < 4 then (if code == 3 then (-68064922 : Int) else default) else (if code == 4 then (-185166273 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (-191509104 : Int) else default) else (if code == 6 then (6342831 : Int) else default)) else (if code < 9 then (if code == 8 then (153452118 : Int) else default) else (if code == 9 then (-12685662 : Int) else default)))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 10 then (-314953286 : Int) else default) else (if code == 12 then (-42693598 : Int) else default)) else (if code < 15 then (if code == 13 then (425711806 : Int) else default) else (if code == 15 then (55379260 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 27 then (-493776728 : Int) else default) else (if code == 29 then (147109287 : Int) else default)) else (if code < 35 then (if code == 33 then (321296117 : Int) else default) else (if code == 35 then (87093415 : Int) else default))))

private def g1_2 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 3 then (if code < 2 then (if code == 1 then (93436246 : Int) else default) else (if code == 2 then (103803602 : Int) else default)) else (if code < 4 then (if code == 3 then (-53060954 : Int) else default) else (if code == 4 then (-121125876 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (-133811538 : Int) else default) else (if code == 6 then (12685662 : Int) else default)) else (if code < 9 then (if code == 8 then (57697566 : Int) else default) else (if code == 9 then (-25371324 : Int) else default)))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 10 then (-214562122 : Int) else default) else (if code == 12 then (-2318306 : Int) else default)) else (if code < 15 then (if code == 13 then (269941382 : Int) else default) else (if code == 15 then (27689630 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 27 then (-323002336 : Int) else default) else (if code == 29 then (45011904 : Int) else default)) else (if code < 35 then (if code == 33 then (227247784 : Int) else default) else (if code == 35 then (91117940 : Int) else default))))

private def g1_3 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 3 then (if code < 2 then (if code == 1 then (-68064922 : Int) else default) else (if code == 2 then (-53060954 : Int) else default)) else (if code < 4 then (if code == 3 then (36146738 : Int) else default) else (if code == 4 then (95754552 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (99983106 : Int) else default) else (if code == 6 then (-4228554 : Int) else default)) else (if code < 9 then (if code == 8 then (-74611782 : Int) else default) else (if code == 9 then (8457108 : Int) else default)))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 10 then (163819474 : Int) else default) else (if code == 12 then (19232522 : Int) else default)) else (if code < 15 then (if code == 13 then (-219198734 : Int) else default) else (if code == 15 then (-27689630 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 27 then (255345472 : Int) else default) else (if code == 29 then (-70383228 : Int) else default)) else (if code < 35 then (if code == 33 then (-168048028 : Int) else default) else (if code == 35 then (-48832400 : Int) else default))))

private def g1_4 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 3 then (if code < 2 then (if code == 1 then (-185166273 : Int) else default) else (if code == 2 then (-121125876 : Int) else default)) else (if code < 4 then (if code == 3 then (95754552 : Int) else default) else (if code == 4 then (268235163 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (274577994 : Int) else default) else (if code == 6 then (-6342831 : Int) else default)) else (if code < 9 then (if code == 8 then (-236521008 : Int) else default) else (if code == 9 then (12685662 : Int) else default)))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 10 then (453401436 : Int) else default) else (if code == 12 then (70383228 : Int) else default)) else (if code < 15 then (if code == 13 then (-619539216 : Int) else default) else (if code == 15 then (-83068890 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 27 then (715293768 : Int) else default) else (if code == 29 then (-230178177 : Int) else default)) else (if code < 35 then (if code == 33 then (-459744267 : Int) else default) else (if code == 35 then (-114783045 : Int) else default))))

private def g1_5 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 3 then (if code < 2 then (if code == 1 then (-191509104 : Int) else default) else (if code == 2 then (-133811538 : Int) else default)) else (if code < 4 then (if code == 3 then (99983106 : Int) else default) else (if code == 4 then (274577994 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (283035102 : Int) else default) else (if code == 6 then (-8457108 : Int) else default)) else (if code < 9 then (if code == 8 then (-232292454 : Int) else default) else (if code == 9 then (16914216 : Int) else default)))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 10 then (466087098 : Int) else default) else (if code == 12 then (66154674 : Int) else default)) else (if code < 15 then (if code == 13 then (-632224878 : Int) else default) else (if code == 15 then (-83068890 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 27 then (732207984 : Int) else default) else (if code == 29 then (-223835346 : Int) else default)) else (if code < 35 then (if code == 33 then (-474544206 : Int) else default) else (if code == 35 then (-125354430 : Int) else default))))

private def g1_6 (code : Nat) : Int :=
  if code < 9 then (if code < 4 then (if code < 2 then (if code == 1 then (6342831 : Int) else default) else (if code < 3 then (if code == 2 then (12685662 : Int) else default) else (if code == 3 then (-4228554 : Int) else default))) else (if code < 6 then (if code < 5 then (if code == 4 then (-6342831 : Int) else default) else (if code == 5 then (-8457108 : Int) else default)) else (if code < 8 then (if code == 6 then (2114277 : Int) else default) else (if code == 8 then (-4228554 : Int) else default)))) else (if code < 27 then (if code < 12 then (if code < 10 then (if code == 9 then (-4228554 : Int) else default) else (if code == 10 then (-12685662 : Int) else default)) else (if code < 13 then (if code == 12 then (4228554 : Int) else default) else (if code == 13 then (12685662 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 27 then (-16914216 : Int) else default) else (if code == 29 then (-6342831 : Int) else default)) else (if code < 35 then (if code == 33 then (14799939 : Int) else default) else (if code == 35 then (10571385 : Int) else default))))

private def g1_8 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 3 then (if code < 2 then (if code == 1 then (153452118 : Int) else default) else (if code == 2 then (57697566 : Int) else default)) else (if code < 4 then (if code == 3 then (-74611782 : Int) else default) else (if code == 4 then (-236521008 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (-232292454 : Int) else default) else (if code == 6 then (-4228554 : Int) else default)) else (if code < 9 then (if code == 8 then (257663778 : Int) else default) else (if code == 9 then (8457108 : Int) else default)))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 10 then (-389973126 : Int) else default) else (if code == 12 then (-91525998 : Int) else default)) else (if code < 15 then (if code == 13 then (556110906 : Int) else default) else (if code == 15 then (83068890 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 27 then (-630722688 : Int) else default) else (if code == 29 then (261892332 : Int) else default)) else (if code < 35 then (if code == 33 then (385744572 : Int) else default) else (if code == 35 then (61926120 : Int) else default))))

private def g1_9 (code : Nat) : Int :=
  if code < 9 then (if code < 4 then (if code < 2 then (if code == 1 then (-12685662 : Int) else default) else (if code < 3 then (if code == 2 then (-25371324 : Int) else default) else (if code == 3 then (8457108 : Int) else default))) else (if code < 6 then (if code < 5 then (if code == 4 then (12685662 : Int) else default) else (if code == 5 then (16914216 : Int) else default)) else (if code < 8 then (if code == 6 then (-4228554 : Int) else default) else (if code == 8 then (8457108 : Int) else default)))) else (if code < 27 then (if code < 12 then (if code < 10 then (if code == 9 then (8457108 : Int) else default) else (if code == 10 then (25371324 : Int) else default)) else (if code < 13 then (if code == 12 then (-8457108 : Int) else default) else (if code == 13 then (-25371324 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 27 then (33828432 : Int) else default) else (if code == 29 then (12685662 : Int) else default)) else (if code < 35 then (if code == 33 then (-29599878 : Int) else default) else (if code == 35 then (-21142770 : Int) else default))))

private def g1_10 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 3 then (if code < 2 then (if code == 1 then (-314953286 : Int) else default) else (if code == 2 then (-214562122 : Int) else default)) else (if code < 4 then (if code == 3 then (163819474 : Int) else default) else (if code == 4 then (453401436 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (466087098 : Int) else default) else (if code == 6 then (-12685662 : Int) else default)) else (if code < 9 then (if code == 8 then (-389973126 : Int) else default) else (if code == 9 then (25371324 : Int) else default)))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 10 then (768354722 : Int) else default) else (if code == 12 then (113076826 : Int) else default)) else (if code < 15 then (if code == 13 then (-1045251022 : Int) else default) else (if code == 15 then (-138448150 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 27 then (1209070496 : Int) else default) else (if code == 29 then (-377287464 : Int) else default)) else (if code < 35 then (if code == 33 then (-781040384 : Int) else default) else (if code == 35 then (-201876460 : Int) else default))))

private def g1_12 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 3 then (if code < 2 then (if code == 1 then (-42693598 : Int) else default) else (if code == 2 then (-2318306 : Int) else default)) else (if code < 4 then (if code == 3 then (19232522 : Int) else default) else (if code == 4 then (70383228 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (66154674 : Int) else default) else (if code == 6 then (4228554 : Int) else default)) else (if code < 9 then (if code == 8 then (-91525998 : Int) else default) else (if code == 9 then (-8457108 : Int) else default)))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 10 then (113076826 : Int) else default) else (if code == 12 then (36146738 : Int) else default)) else (if code < 15 then (if code == 13 then (-168456086 : Int) else default) else (if code == 15 then (-27689630 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 27 then (187688608 : Int) else default) else (if code == 29 then (-95754552 : Int) else default)) else (if code < 35 then (if code == 33 then (-108848272 : Int) else default) else (if code == 35 then (-6546860 : Int) else default))))

private def g1_13 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 3 then (if code < 2 then (if code == 1 then (425711806 : Int) else default) else (if code == 2 then (269941382 : Int) else default)) else (if code < 4 then (if code == 3 then (-219198734 : Int) else default) else (if code == 4 then (-619539216 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (-632224878 : Int) else default) else (if code == 6 then (12685662 : Int) else default)) else (if code < 9 then (if code == 8 then (556110906 : Int) else default) else (if code == 9 then (-25371324 : Int) else default)))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 10 then (-1045251022 : Int) else default) else (if code == 12 then (-168456086 : Int) else default)) else (if code < 15 then (if code == 13 then (1432905842 : Int) else default) else (if code == 15 then (193827410 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 27 then (-1652104576 : Int) else default) else (if code == 29 then (543425244 : Int) else default)) else (if code < 35 then (if code == 33 then (1057936684 : Int) else default) else (if code == 35 then (257255720 : Int) else default))))

private def g1_15 (code : Nat) : Int :=
  if code < 12 then (if code < 4 then (if code < 2 then (if code == 1 then (55379260 : Int) else default) else (if code < 3 then (if code == 2 then (27689630 : Int) else default) else (if code == 3 then (-27689630 : Int) else default))) else (if code < 8 then (if code < 5 then (if code == 4 then (-83068890 : Int) else default) else (if code == 5 then (-83068890 : Int) else default)) else (if code < 10 then (if code == 8 then (83068890 : Int) else default) else (if code == 10 then (-138448150 : Int) else default)))) else (if code < 27 then (if code < 13 then (if code == 12 then (-27689630 : Int) else default) else (if code < 15 then (if code == 13 then (193827410 : Int) else default) else (if code == 15 then (27689630 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 27 then (-221517040 : Int) else default) else (if code == 29 then (83068890 : Int) else default)) else (if code < 35 then (if code == 33 then (138448150 : Int) else default) else (if code == 35 then (27689630 : Int) else default))))

private def g1_27 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 3 then (if code < 2 then (if code == 1 then (-493776728 : Int) else default) else (if code == 2 then (-323002336 : Int) else default)) else (if code < 4 then (if code == 3 then (255345472 : Int) else default) else (if code == 4 then (715293768 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (732207984 : Int) else default) else (if code == 6 then (-16914216 : Int) else default)) else (if code < 9 then (if code == 8 then (-630722688 : Int) else default) else (if code == 9 then (33828432 : Int) else default)))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 10 then (1209070496 : Int) else default) else (if code == 12 then (187688608 : Int) else default)) else (if code < 15 then (if code == 13 then (-1652104576 : Int) else default) else (if code == 15 then (-221517040 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 27 then (1907450048 : Int) else default) else (if code == 29 then (-613808472 : Int) else default)) else (if code < 35 then (if code == 33 then (-1225984712 : Int) else default) else (if code == 35 then (-306088120 : Int) else default))))

private def g1_29 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 3 then (if code < 2 then (if code == 1 then (147109287 : Int) else default) else (if code == 2 then (45011904 : Int) else default)) else (if code < 4 then (if code == 3 then (-70383228 : Int) else default) else (if code == 4 then (-230178177 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (-223835346 : Int) else default) else (if code == 6 then (-6342831 : Int) else default)) else (if code < 9 then (if code == 8 then (261892332 : Int) else default) else (if code == 9 then (12685662 : Int) else default)))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 10 then (-377287464 : Int) else default) else (if code == 12 then (-95754552 : Int) else default)) else (if code < 15 then (if code == 13 then (543425244 : Int) else default) else (if code == 15 then (83068890 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 27 then (-613808472 : Int) else default) else (if code == 29 then (268235163 : Int) else default)) else (if code < 35 then (if code == 33 then (370944633 : Int) else default) else (if code == 35 then (51354735 : Int) else default))))

private def g1_33 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 3 then (if code < 2 then (if code == 1 then (321296117 : Int) else default) else (if code == 2 then (227247784 : Int) else default)) else (if code < 4 then (if code == 3 then (-168048028 : Int) else default) else (if code == 4 then (-459744267 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (-474544206 : Int) else default) else (if code == 6 then (14799939 : Int) else default)) else (if code < 9 then (if code == 8 then (385744572 : Int) else default) else (if code == 9 then (-29599878 : Int) else default)))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 10 then (-781040384 : Int) else default) else (if code == 12 then (-108848272 : Int) else default)) else (if code < 15 then (if code == 13 then (1057936684 : Int) else default) else (if code == 15 then (138448150 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 27 then (-1225984712 : Int) else default) else (if code == 29 then (370944633 : Int) else default)) else (if code < 35 then (if code == 33 then (795840323 : Int) else default) else (if code == 35 then (212447845 : Int) else default))))

private def g1_35 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 3 then (if code < 2 then (if code == 1 then (87093415 : Int) else default) else (if code == 2 then (91117940 : Int) else default)) else (if code < 4 then (if code == 3 then (-48832400 : Int) else default) else (if code == 4 then (-114783045 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (-125354430 : Int) else default) else (if code == 6 then (10571385 : Int) else default)) else (if code < 9 then (if code == 8 then (61926120 : Int) else default) else (if code == 9 then (-21142770 : Int) else default)))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 10 then (-201876460 : Int) else default) else (if code == 12 then (-6546860 : Int) else default)) else (if code < 15 then (if code == 13 then (257255720 : Int) else default) else (if code == 15 then (27689630 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 27 then (-306088120 : Int) else default) else (if code == 29 then (51354735 : Int) else default)) else (if code < 35 then (if code == 33 then (212447845 : Int) else default) else (if code == 35 then (80546555 : Int) else default))))

private def pair1 (x y : Nat) : Int := match x with
  | 1 => g1_1 y
  | 2 => g1_2 y
  | 3 => g1_3 y
  | 4 => g1_4 y
  | 5 => g1_5 y
  | 6 => g1_6 y
  | 8 => g1_8 y
  | 9 => g1_9 y
  | 10 => g1_10 y
  | 12 => g1_12 y
  | 13 => g1_13 y
  | 15 => g1_15 y
  | 27 => g1_27 y
  | 29 => g1_29 y
  | 33 => g1_33 y
  | 35 => g1_35 y
  | _ => 0

private def g3_0 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (3716684707 : Int) else default) else (if code == 2 then (1059304239 : Int) else default)) else (if code < 5 then (if code == 3 then (-3770561906 : Int) else default) else (if code == 5 then (-2118608478 : Int) else default))) else (if code < 8 then (if code < 7 then (if code == 6 then (-3770561906 : Int) else default) else (if code == 7 then (107754398 : Int) else default)) else (if code < 9 then (if code == 8 then (1220935836 : Int) else default) else (if code < 10 then (if code == 9 then (-1113181438 : Int) else default) else (if code == 10 then (-1113181438 : Int) else default))))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 11 then (-2441871672 : Int) else default) else (if code == 12 then (161631597 : Int) else default)) else (if code < 14 then (if code == 13 then (-53877199 : Int) else default) else (if code == 14 then (2226362876 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (-1274813035 : Int) else default) else (if code == 28 then (-9336469096 : Int) else default)) else (if code < 33 then (if code == 29 then (107754398 : Int) else default) else (if code < 34 then (if code == 33 then (-1113181438 : Int) else default) else (if code == 34 then (6948474623 : Int) else default)))))

private def g3_2 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (1059304239 : Int) else default) else (if code == 2 then (891873403 : Int) else default)) else (if code < 5 then (if code == 3 then (-897672642 : Int) else default) else (if code == 5 then (-1783746806 : Int) else default))) else (if code < 8 then (if code < 7 then (if code == 6 then (-897672642 : Int) else default) else (if code == 7 then (-323263194 : Int) else default)) else (if code < 9 then (if code == 8 then (406978612 : Int) else default) else (if code < 10 then (if code == 9 then (-730241806 : Int) else default) else (if code == 10 then (-730241806 : Int) else default))))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 11 then (-813957224 : Int) else default) else (if code == 12 then (-484894791 : Int) else default)) else (if code < 14 then (if code == 13 then (161631597 : Int) else default) else (if code == 14 then (1460483612 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (-245347015 : Int) else default) else (if code == 28 then (-4548881672 : Int) else default)) else (if code < 33 then (if code == 29 then (-323263194 : Int) else default) else (if code < 34 then (if code == 33 then (-730241806 : Int) else default) else (if code == 34 then (3573292851 : Int) else default)))))

private def g3_3 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-3770561906 : Int) else default) else (if code == 2 then (-897672642 : Int) else default)) else (if code < 5 then (if code == 3 then (3878316304 : Int) else default) else (if code == 5 then (1795345284 : Int) else default))) else (if code < 8 then (if code < 7 then (if code == 6 then (3878316304 : Int) else default) else (if code == 7 then (-215508796 : Int) else default)) else (if code < 9 then (if code == 8 then (-1220935836 : Int) else default) else (if code < 10 then (if code == 9 then (1005427040 : Int) else default) else (if code == 10 then (1005427040 : Int) else default))))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 11 then (2441871672 : Int) else default) else (if code == 12 then (-323263194 : Int) else default)) else (if code < 14 then (if code == 13 then (107754398 : Int) else default) else (if code == 14 then (-2010854080 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (1328690234 : Int) else default) else (if code == 28 then (8905451504 : Int) else default)) else (if code < 33 then (if code == 29 then (-215508796 : Int) else default) else (if code < 34 then (if code == 33 then (1005427040 : Int) else default) else (if code == 34 then (-6571334230 : Int) else default)))))

private def g3_5 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-2118608478 : Int) else default) else (if code == 2 then (-1783746806 : Int) else default)) else (if code < 5 then (if code == 3 then (1795345284 : Int) else default) else (if code == 5 then (3567493612 : Int) else default))) else (if code < 8 then (if code < 7 then (if code == 6 then (1795345284 : Int) else default) else (if code == 7 then (646526388 : Int) else default)) else (if code < 9 then (if code == 8 then (-813957224 : Int) else default) else (if code < 10 then (if code == 9 then (1460483612 : Int) else default) else (if code == 10 then (1460483612 : Int) else default))))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 11 then (1627914448 : Int) else default) else (if code == 12 then (969789582 : Int) else default)) else (if code < 14 then (if code == 13 then (-323263194 : Int) else default) else (if code == 14 then (-2920967224 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (490694030 : Int) else default) else (if code == 28 then (9097763344 : Int) else default)) else (if code < 33 then (if code == 29 then (646526388 : Int) else default) else (if code < 34 then (if code == 33 then (1460483612 : Int) else default) else (if code == 34 then (-7146585702 : Int) else default)))))

private def g3_6 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-3770561906 : Int) else default) else (if code == 2 then (-897672642 : Int) else default)) else (if code < 5 then (if code == 3 then (3878316304 : Int) else default) else (if code == 5 then (1795345284 : Int) else default))) else (if code < 8 then (if code < 7 then (if code == 6 then (3878316304 : Int) else default) else (if code == 7 then (-215508796 : Int) else default)) else (if code < 9 then (if code == 8 then (-1220935836 : Int) else default) else (if code < 10 then (if code == 9 then (1005427040 : Int) else default) else (if code == 10 then (1005427040 : Int) else default))))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 11 then (2441871672 : Int) else default) else (if code == 12 then (-323263194 : Int) else default)) else (if code < 14 then (if code == 13 then (107754398 : Int) else default) else (if code == 14 then (-2010854080 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (1328690234 : Int) else default) else (if code == 28 then (8905451504 : Int) else default)) else (if code < 33 then (if code == 29 then (-215508796 : Int) else default) else (if code < 34 then (if code == 33 then (1005427040 : Int) else default) else (if code == 34 then (-6571334230 : Int) else default)))))

private def g3_7 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (107754398 : Int) else default) else (if code == 2 then (-323263194 : Int) else default)) else (if code < 5 then (if code == 3 then (-215508796 : Int) else default) else (if code == 5 then (646526388 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-215508796 : Int) else default) else (if code == 7 then (215508796 : Int) else default)) else (if code < 10 then (if code == 9 then (215508796 : Int) else default) else (if code == 10 then (215508796 : Int) else default)))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (323263194 : Int) else default) else (if code == 13 then (-107754398 : Int) else default)) else (if code < 27 then (if code == 14 then (-431017592 : Int) else default) else (if code == 27 then (-107754398 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (862035184 : Int) else default) else (if code == 29 then (215508796 : Int) else default)) else (if code < 34 then (if code == 33 then (215508796 : Int) else default) else (if code == 34 then (-754280786 : Int) else default))))

private def g3_8 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 2 then (if code == 0 then (1220935836 : Int) else default) else (if code < 3 then (if code == 2 then (406978612 : Int) else default) else (if code == 3 then (-1220935836 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (-813957224 : Int) else default) else (if code == 6 then (-1220935836 : Int) else default)) else (if code < 9 then (if code == 8 then (406978612 : Int) else default) else (if code == 9 then (-406978612 : Int) else default)))) else (if code < 27 then (if code < 11 then (if code == 10 then (-406978612 : Int) else default) else (if code < 14 then (if code == 11 then (-813957224 : Int) else default) else (if code == 14 then (813957224 : Int) else default))) else (if code < 33 then (if code < 28 then (if code == 27 then (-406978612 : Int) else default) else (if code == 28 then (-3255828896 : Int) else default)) else (if code < 34 then (if code == 33 then (-406978612 : Int) else default) else (if code == 34 then (2441871672 : Int) else default))))

private def g3_9 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-1113181438 : Int) else default) else (if code == 2 then (-730241806 : Int) else default)) else (if code < 5 then (if code == 3 then (1005427040 : Int) else default) else (if code == 5 then (1460483612 : Int) else default))) else (if code < 8 then (if code < 7 then (if code == 6 then (1005427040 : Int) else default) else (if code == 7 then (215508796 : Int) else default)) else (if code < 9 then (if code == 8 then (-406978612 : Int) else default) else (if code < 10 then (if code == 9 then (622487408 : Int) else default) else (if code == 10 then (622487408 : Int) else default))))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 11 then (813957224 : Int) else default) else (if code == 12 then (323263194 : Int) else default)) else (if code < 14 then (if code == 13 then (-107754398 : Int) else default) else (if code == 14 then (-1244974816 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (299224214 : Int) else default) else (if code == 28 then (4117864080 : Int) else default)) else (if code < 33 then (if code == 29 then (215508796 : Int) else default) else (if code < 34 then (if code == 33 then (622487408 : Int) else default) else (if code == 34 then (-3196152458 : Int) else default)))))

private def g3_10 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-1113181438 : Int) else default) else (if code == 2 then (-730241806 : Int) else default)) else (if code < 5 then (if code == 3 then (1005427040 : Int) else default) else (if code == 5 then (1460483612 : Int) else default))) else (if code < 8 then (if code < 7 then (if code == 6 then (1005427040 : Int) else default) else (if code == 7 then (215508796 : Int) else default)) else (if code < 9 then (if code == 8 then (-406978612 : Int) else default) else (if code < 10 then (if code == 9 then (622487408 : Int) else default) else (if code == 10 then (622487408 : Int) else default))))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 11 then (813957224 : Int) else default) else (if code == 12 then (323263194 : Int) else default)) else (if code < 14 then (if code == 13 then (-107754398 : Int) else default) else (if code == 14 then (-1244974816 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (299224214 : Int) else default) else (if code == 28 then (4117864080 : Int) else default)) else (if code < 33 then (if code == 29 then (215508796 : Int) else default) else (if code < 34 then (if code == 33 then (622487408 : Int) else default) else (if code == 34 then (-3196152458 : Int) else default)))))

private def g3_11 (code : Nat) : Int :=
  if code < 10 then (if code < 5 then (if code < 2 then (if code == 0 then (-2441871672 : Int) else default) else (if code < 3 then (if code == 2 then (-813957224 : Int) else default) else (if code == 3 then (2441871672 : Int) else default))) else (if code < 8 then (if code < 6 then (if code == 5 then (1627914448 : Int) else default) else (if code == 6 then (2441871672 : Int) else default)) else (if code < 9 then (if code == 8 then (-813957224 : Int) else default) else (if code == 9 then (813957224 : Int) else default)))) else (if code < 27 then (if code < 11 then (if code == 10 then (813957224 : Int) else default) else (if code < 14 then (if code == 11 then (1627914448 : Int) else default) else (if code == 14 then (-1627914448 : Int) else default))) else (if code < 33 then (if code < 28 then (if code == 27 then (813957224 : Int) else default) else (if code == 28 then (6511657792 : Int) else default)) else (if code < 34 then (if code == 33 then (813957224 : Int) else default) else (if code == 34 then (-4883743344 : Int) else default))))

private def g3_12 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (161631597 : Int) else default) else (if code == 2 then (-484894791 : Int) else default)) else (if code < 5 then (if code == 3 then (-323263194 : Int) else default) else (if code == 5 then (969789582 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-323263194 : Int) else default) else (if code == 7 then (323263194 : Int) else default)) else (if code < 10 then (if code == 9 then (323263194 : Int) else default) else (if code == 10 then (323263194 : Int) else default)))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (484894791 : Int) else default) else (if code == 13 then (-161631597 : Int) else default)) else (if code < 27 then (if code == 14 then (-646526388 : Int) else default) else (if code == 27 then (-161631597 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (1293052776 : Int) else default) else (if code == 29 then (323263194 : Int) else default)) else (if code < 34 then (if code == 33 then (323263194 : Int) else default) else (if code == 34 then (-1131421179 : Int) else default))))

private def g3_13 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-53877199 : Int) else default) else (if code == 2 then (161631597 : Int) else default)) else (if code < 5 then (if code == 3 then (107754398 : Int) else default) else (if code == 5 then (-323263194 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (107754398 : Int) else default) else (if code == 7 then (-107754398 : Int) else default)) else (if code < 10 then (if code == 9 then (-107754398 : Int) else default) else (if code == 10 then (-107754398 : Int) else default)))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (-161631597 : Int) else default) else (if code == 13 then (53877199 : Int) else default)) else (if code < 27 then (if code == 14 then (215508796 : Int) else default) else (if code == 27 then (53877199 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (-431017592 : Int) else default) else (if code == 29 then (-107754398 : Int) else default)) else (if code < 34 then (if code == 33 then (-107754398 : Int) else default) else (if code == 34 then (377140393 : Int) else default))))

private def g3_14 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (2226362876 : Int) else default) else (if code == 2 then (1460483612 : Int) else default)) else (if code < 5 then (if code == 3 then (-2010854080 : Int) else default) else (if code == 5 then (-2920967224 : Int) else default))) else (if code < 8 then (if code < 7 then (if code == 6 then (-2010854080 : Int) else default) else (if code == 7 then (-431017592 : Int) else default)) else (if code < 9 then (if code == 8 then (813957224 : Int) else default) else (if code < 10 then (if code == 9 then (-1244974816 : Int) else default) else (if code == 10 then (-1244974816 : Int) else default))))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 11 then (-1627914448 : Int) else default) else (if code == 12 then (-646526388 : Int) else default)) else (if code < 14 then (if code == 13 then (215508796 : Int) else default) else (if code == 14 then (2489949632 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (-598448428 : Int) else default) else (if code == 28 then (-8235728160 : Int) else default)) else (if code < 33 then (if code == 29 then (-431017592 : Int) else default) else (if code < 34 then (if code == 33 then (-1244974816 : Int) else default) else (if code == 34 then (6392304916 : Int) else default)))))

private def g3_27 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-1274813035 : Int) else default) else (if code == 2 then (-245347015 : Int) else default)) else (if code < 5 then (if code == 3 then (1328690234 : Int) else default) else (if code == 5 then (490694030 : Int) else default))) else (if code < 8 then (if code < 7 then (if code == 6 then (1328690234 : Int) else default) else (if code == 7 then (-107754398 : Int) else default)) else (if code < 9 then (if code == 8 then (-406978612 : Int) else default) else (if code < 10 then (if code == 9 then (299224214 : Int) else default) else (if code == 10 then (299224214 : Int) else default))))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 11 then (813957224 : Int) else default) else (if code == 12 then (-161631597 : Int) else default)) else (if code < 14 then (if code == 13 then (53877199 : Int) else default) else (if code == 14 then (-598448428 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (460855811 : Int) else default) else (if code == 28 then (2824811304 : Int) else default)) else (if code < 33 then (if code == 29 then (-107754398 : Int) else default) else (if code < 34 then (if code == 33 then (299224214 : Int) else default) else (if code == 34 then (-2064731279 : Int) else default)))))

private def g3_28 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-9336469096 : Int) else default) else (if code == 2 then (-4548881672 : Int) else default)) else (if code < 5 then (if code == 3 then (8905451504 : Int) else default) else (if code == 5 then (9097763344 : Int) else default))) else (if code < 8 then (if code < 7 then (if code == 6 then (8905451504 : Int) else default) else (if code == 7 then (862035184 : Int) else default)) else (if code < 9 then (if code == 8 then (-3255828896 : Int) else default) else (if code < 10 then (if code == 9 then (4117864080 : Int) else default) else (if code == 10 then (4117864080 : Int) else default))))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 11 then (6511657792 : Int) else default) else (if code == 12 then (1293052776 : Int) else default)) else (if code < 14 then (if code == 13 then (-431017592 : Int) else default) else (if code == 14 then (-8235728160 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (2824811304 : Int) else default) else (if code == 28 then (29494771904 : Int) else default)) else (if code < 33 then (if code == 29 then (862035184 : Int) else default) else (if code < 34 then (if code == 33 then (4117864080 : Int) else default) else (if code == 34 then (-22552096520 : Int) else default)))))

private def g3_29 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (107754398 : Int) else default) else (if code == 2 then (-323263194 : Int) else default)) else (if code < 5 then (if code == 3 then (-215508796 : Int) else default) else (if code == 5 then (646526388 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-215508796 : Int) else default) else (if code == 7 then (215508796 : Int) else default)) else (if code < 10 then (if code == 9 then (215508796 : Int) else default) else (if code == 10 then (215508796 : Int) else default)))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (323263194 : Int) else default) else (if code == 13 then (-107754398 : Int) else default)) else (if code < 27 then (if code == 14 then (-431017592 : Int) else default) else (if code == 27 then (-107754398 : Int) else default))) else (if code < 33 then (if code < 29 then (if code == 28 then (862035184 : Int) else default) else (if code == 29 then (215508796 : Int) else default)) else (if code < 34 then (if code == 33 then (215508796 : Int) else default) else (if code == 34 then (-754280786 : Int) else default))))

private def g3_33 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (-1113181438 : Int) else default) else (if code == 2 then (-730241806 : Int) else default)) else (if code < 5 then (if code == 3 then (1005427040 : Int) else default) else (if code == 5 then (1460483612 : Int) else default))) else (if code < 8 then (if code < 7 then (if code == 6 then (1005427040 : Int) else default) else (if code == 7 then (215508796 : Int) else default)) else (if code < 9 then (if code == 8 then (-406978612 : Int) else default) else (if code < 10 then (if code == 9 then (622487408 : Int) else default) else (if code == 10 then (622487408 : Int) else default))))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 11 then (813957224 : Int) else default) else (if code == 12 then (323263194 : Int) else default)) else (if code < 14 then (if code == 13 then (-107754398 : Int) else default) else (if code == 14 then (-1244974816 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (299224214 : Int) else default) else (if code == 28 then (4117864080 : Int) else default)) else (if code < 33 then (if code == 29 then (215508796 : Int) else default) else (if code < 34 then (if code == 33 then (622487408 : Int) else default) else (if code == 34 then (-3196152458 : Int) else default)))))

private def g3_34 (code : Nat) : Int :=
  if code < 11 then (if code < 6 then (if code < 3 then (if code < 2 then (if code == 0 then (6948474623 : Int) else default) else (if code == 2 then (3573292851 : Int) else default)) else (if code < 5 then (if code == 3 then (-6571334230 : Int) else default) else (if code == 5 then (-7146585702 : Int) else default))) else (if code < 8 then (if code < 7 then (if code == 6 then (-6571334230 : Int) else default) else (if code == 7 then (-754280786 : Int) else default)) else (if code < 9 then (if code == 8 then (2441871672 : Int) else default) else (if code < 10 then (if code == 9 then (-3196152458 : Int) else default) else (if code == 10 then (-3196152458 : Int) else default))))) else (if code < 27 then (if code < 13 then (if code < 12 then (if code == 11 then (-4883743344 : Int) else default) else (if code == 12 then (-1131421179 : Int) else default)) else (if code < 14 then (if code == 13 then (377140393 : Int) else default) else (if code == 14 then (6392304916 : Int) else default))) else (if code < 29 then (if code < 28 then (if code == 27 then (-2064731279 : Int) else default) else (if code == 28 then (-22552096520 : Int) else default)) else (if code < 33 then (if code == 29 then (-754280786 : Int) else default) else (if code < 34 then (if code == 33 then (-3196152458 : Int) else default) else (if code == 34 then (17291212783 : Int) else default)))))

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
  | 27 => g3_27 y
  | 28 => g3_28 y
  | 29 => g3_29 y
  | 33 => g3_33 y
  | 34 => g3_34 y
  | _ => 0

private def g4_2 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 5 then (if code == 2 then (444298708 : Int) else default) else (if code == 5 then (-444298708 : Int) else default)) else (if code < 8 then (if code == 6 then (1777194832 : Int) else default) else (if code < 10 then (if code == 8 then (-1555045478 : Int) else default) else (if code == 10 then (-444298708 : Int) else default)))) else (if code < 27 then (if code < 13 then (if code == 12 then (-888597416 : Int) else default) else (if code < 14 then (if code == 13 then (1110746770 : Int) else default) else (if code == 14 then (444298708 : Int) else default))) else (if code < 28 then (if code == 27 then (444298708 : Int) else default) else (if code < 33 then (if code == 28 then (-444298708 : Int) else default) else (if code == 33 then (444298708 : Int) else default))))

private def g4_5 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 5 then (if code == 2 then (-444298708 : Int) else default) else (if code == 5 then (444298708 : Int) else default)) else (if code < 8 then (if code == 6 then (-1777194832 : Int) else default) else (if code < 10 then (if code == 8 then (1555045478 : Int) else default) else (if code == 10 then (444298708 : Int) else default)))) else (if code < 27 then (if code < 13 then (if code == 12 then (888597416 : Int) else default) else (if code < 14 then (if code == 13 then (-1110746770 : Int) else default) else (if code == 14 then (-444298708 : Int) else default))) else (if code < 28 then (if code == 27 then (-444298708 : Int) else default) else (if code < 33 then (if code == 28 then (444298708 : Int) else default) else (if code == 33 then (-444298708 : Int) else default))))

private def g4_6 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 5 then (if code == 2 then (1777194832 : Int) else default) else (if code == 5 then (-1777194832 : Int) else default)) else (if code < 8 then (if code == 6 then (7108779328 : Int) else default) else (if code < 10 then (if code == 8 then (-6220181912 : Int) else default) else (if code == 10 then (-1777194832 : Int) else default)))) else (if code < 27 then (if code < 13 then (if code == 12 then (-3554389664 : Int) else default) else (if code < 14 then (if code == 13 then (4442987080 : Int) else default) else (if code == 14 then (1777194832 : Int) else default))) else (if code < 28 then (if code == 27 then (1777194832 : Int) else default) else (if code < 33 then (if code == 28 then (-1777194832 : Int) else default) else (if code == 33 then (1777194832 : Int) else default))))

private def g4_8 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 5 then (if code == 2 then (-1555045478 : Int) else default) else (if code == 5 then (1555045478 : Int) else default)) else (if code < 8 then (if code == 6 then (-6220181912 : Int) else default) else (if code < 10 then (if code == 8 then (5442659173 : Int) else default) else (if code == 10 then (1555045478 : Int) else default)))) else (if code < 27 then (if code < 13 then (if code == 12 then (3110090956 : Int) else default) else (if code < 14 then (if code == 13 then (-3887613695 : Int) else default) else (if code == 14 then (-1555045478 : Int) else default))) else (if code < 28 then (if code == 27 then (-1555045478 : Int) else default) else (if code < 33 then (if code == 28 then (1555045478 : Int) else default) else (if code == 33 then (-1555045478 : Int) else default))))

private def g4_10 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 5 then (if code == 2 then (-444298708 : Int) else default) else (if code == 5 then (444298708 : Int) else default)) else (if code < 8 then (if code == 6 then (-1777194832 : Int) else default) else (if code < 10 then (if code == 8 then (1555045478 : Int) else default) else (if code == 10 then (444298708 : Int) else default)))) else (if code < 27 then (if code < 13 then (if code == 12 then (888597416 : Int) else default) else (if code < 14 then (if code == 13 then (-1110746770 : Int) else default) else (if code == 14 then (-444298708 : Int) else default))) else (if code < 28 then (if code == 27 then (-444298708 : Int) else default) else (if code < 33 then (if code == 28 then (444298708 : Int) else default) else (if code == 33 then (-444298708 : Int) else default))))

private def g4_12 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 5 then (if code == 2 then (-888597416 : Int) else default) else (if code == 5 then (888597416 : Int) else default)) else (if code < 8 then (if code == 6 then (-3554389664 : Int) else default) else (if code < 10 then (if code == 8 then (3110090956 : Int) else default) else (if code == 10 then (888597416 : Int) else default)))) else (if code < 27 then (if code < 13 then (if code == 12 then (1777194832 : Int) else default) else (if code < 14 then (if code == 13 then (-2221493540 : Int) else default) else (if code == 14 then (-888597416 : Int) else default))) else (if code < 28 then (if code == 27 then (-888597416 : Int) else default) else (if code < 33 then (if code == 28 then (888597416 : Int) else default) else (if code == 33 then (-888597416 : Int) else default))))

private def g4_13 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 5 then (if code == 2 then (1110746770 : Int) else default) else (if code == 5 then (-1110746770 : Int) else default)) else (if code < 8 then (if code == 6 then (4442987080 : Int) else default) else (if code < 10 then (if code == 8 then (-3887613695 : Int) else default) else (if code == 10 then (-1110746770 : Int) else default)))) else (if code < 27 then (if code < 13 then (if code == 12 then (-2221493540 : Int) else default) else (if code < 14 then (if code == 13 then (2776866925 : Int) else default) else (if code == 14 then (1110746770 : Int) else default))) else (if code < 28 then (if code == 27 then (1110746770 : Int) else default) else (if code < 33 then (if code == 28 then (-1110746770 : Int) else default) else (if code == 33 then (1110746770 : Int) else default))))

private def g4_14 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 5 then (if code == 2 then (444298708 : Int) else default) else (if code == 5 then (-444298708 : Int) else default)) else (if code < 8 then (if code == 6 then (1777194832 : Int) else default) else (if code < 10 then (if code == 8 then (-1555045478 : Int) else default) else (if code == 10 then (-444298708 : Int) else default)))) else (if code < 27 then (if code < 13 then (if code == 12 then (-888597416 : Int) else default) else (if code < 14 then (if code == 13 then (1110746770 : Int) else default) else (if code == 14 then (444298708 : Int) else default))) else (if code < 28 then (if code == 27 then (444298708 : Int) else default) else (if code < 33 then (if code == 28 then (-444298708 : Int) else default) else (if code == 33 then (444298708 : Int) else default))))

private def g4_27 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 5 then (if code == 2 then (444298708 : Int) else default) else (if code == 5 then (-444298708 : Int) else default)) else (if code < 8 then (if code == 6 then (1777194832 : Int) else default) else (if code < 10 then (if code == 8 then (-1555045478 : Int) else default) else (if code == 10 then (-444298708 : Int) else default)))) else (if code < 27 then (if code < 13 then (if code == 12 then (-888597416 : Int) else default) else (if code < 14 then (if code == 13 then (1110746770 : Int) else default) else (if code == 14 then (444298708 : Int) else default))) else (if code < 28 then (if code == 27 then (444298708 : Int) else default) else (if code < 33 then (if code == 28 then (-444298708 : Int) else default) else (if code == 33 then (444298708 : Int) else default))))

private def g4_28 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 5 then (if code == 2 then (-444298708 : Int) else default) else (if code == 5 then (444298708 : Int) else default)) else (if code < 8 then (if code == 6 then (-1777194832 : Int) else default) else (if code < 10 then (if code == 8 then (1555045478 : Int) else default) else (if code == 10 then (444298708 : Int) else default)))) else (if code < 27 then (if code < 13 then (if code == 12 then (888597416 : Int) else default) else (if code < 14 then (if code == 13 then (-1110746770 : Int) else default) else (if code == 14 then (-444298708 : Int) else default))) else (if code < 28 then (if code == 27 then (-444298708 : Int) else default) else (if code < 33 then (if code == 28 then (444298708 : Int) else default) else (if code == 33 then (-444298708 : Int) else default))))

private def g4_33 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 5 then (if code == 2 then (444298708 : Int) else default) else (if code == 5 then (-444298708 : Int) else default)) else (if code < 8 then (if code == 6 then (1777194832 : Int) else default) else (if code < 10 then (if code == 8 then (-1555045478 : Int) else default) else (if code == 10 then (-444298708 : Int) else default)))) else (if code < 27 then (if code < 13 then (if code == 12 then (-888597416 : Int) else default) else (if code < 14 then (if code == 13 then (1110746770 : Int) else default) else (if code == 14 then (444298708 : Int) else default))) else (if code < 28 then (if code == 27 then (444298708 : Int) else default) else (if code < 33 then (if code == 28 then (-444298708 : Int) else default) else (if code == 33 then (444298708 : Int) else default))))

private def pair4 (x y : Nat) : Int := match x with
  | 2 => g4_2 y
  | 5 => g4_5 y
  | 6 => g4_6 y
  | 8 => g4_8 y
  | 10 => g4_10 y
  | 12 => g4_12 y
  | 13 => g4_13 y
  | 14 => g4_14 y
  | 27 => g4_27 y
  | 28 => g4_28 y
  | 33 => g4_33 y
  | _ => 0

private def g9_0 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (676886065 : Int) else default) else (if code == 1 then (98034199 : Int) else default)) else (if code < 4 then (if code == 3 then (-682330969 : Int) else default) else (if code == 4 then (-104462353 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-194226920 : Int) else default) else (if code == 7 then (-76146616 : Int) else default)) else (if code < 10 then (if code == 9 then (78759820 : Int) else default) else (if code < 11 then (if code == 10 then (1329330 : Int) else default) else (if code == 11 then (-769648400 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (119016799 : Int) else default) else (if code == 13 then (-4667505 : Int) else default)) else (if code < 16 then (if code == 14 then (392131123 : Int) else default) else (if code < 27 then (if code == 16 then (-4667505 : Int) else default) else (if code == 27 then (204874205 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (-399555172 : Int) else default) else (if code == 29 then (-317502633 : Int) else default)) else (if code < 34 then (if code == 33 then (2221668 : Int) else default) else (if code < 35 then (if code == 34 then (300357711 : Int) else default) else (if code == 35 then (-74069587 : Int) else default)))))

private def g9_1 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (98034199 : Int) else default) else (if code == 1 then (26940833 : Int) else default)) else (if code < 4 then (if code == 3 then (-116370363 : Int) else default) else (if code == 4 then (-19286485 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-29341974 : Int) else default) else (if code == 7 then (3423953 : Int) else default)) else (if code < 10 then (if code == 9 then (1571735 : Int) else default) else (if code < 11 then (if code == 10 then (138088 : Int) else default) else (if code == 11 then (-119703168 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (27884721 : Int) else default) else (if code == 13 then (-6699078 : Int) else default)) else (if code < 16 then (if code == 14 then (76582242 : Int) else default) else (if code < 27 then (if code == 16 then (-6699078 : Int) else default) else (if code == 27 then (76419064 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (-88909768 : Int) else default) else (if code == 29 then (-76057531 : Int) else default)) else (if code < 34 then (if code == 33 then (-16413400 : Int) else default) else (if code < 35 then (if code == 34 then (60103851 : Int) else default) else (if code == 35 then (2767587 : Int) else default)))))

private def g9_3 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-682330969 : Int) else default) else (if code == 1 then (-116370363 : Int) else default)) else (if code < 4 then (if code == 3 then (763987181 : Int) else default) else (if code == 4 then (83547937 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (278461384 : Int) else default) else (if code == 7 then (-29290664 : Int) else default)) else (if code < 10 then (if code == 9 then (-31197684 : Int) else default) else (if code < 11 then (if code == 10 then (14428582 : Int) else default) else (if code == 11 then (767070148 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (-58851803 : Int) else default) else (if code == 13 then (17847165 : Int) else default)) else (if code < 16 then (if code == 14 then (-507881411 : Int) else default) else (if code < 27 then (if code == 16 then (17847165 : Int) else default) else (if code == 27 then (-301999929 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (499547548 : Int) else default) else (if code == 29 then (346728605 : Int) else default)) else (if code < 34 then (if code == 33 then (-49783804 : Int) else default) else (if code < 35 then (if code == 34 then (-266263635 : Int) else default) else (if code == 35 then (58023275 : Int) else default)))))

private def g9_4 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-104462353 : Int) else default) else (if code == 1 then (-19286485 : Int) else default)) else (if code < 4 then (if code == 3 then (83547937 : Int) else default) else (if code == 4 then (40321513 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-16861132 : Int) else default) else (if code == 7 then (40782532 : Int) else default)) else (if code < 10 then (if code == 9 then (-14181988 : Int) else default) else (if code < 11 then (if code == 10 then (-10664340 : Int) else default) else (if code == 11 then (129020702 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (-85735417 : Int) else default) else (if code == 13 then (3458787 : Int) else default)) else (if code < 16 then (if code == 14 then (-19484497 : Int) else default) else (if code < 27 then (if code == 16 then (3458787 : Int) else default) else (if code == 27 then (-34417613 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (48432994 : Int) else default) else (if code == 29 then (89385783 : Int) else default)) else (if code < 34 then (if code == 33 then (43244664 : Int) else default) else (if code < 35 then (if code == 34 then (-94537035 : Int) else default) else (if code == 35 then (-13241411 : Int) else default)))))

private def g9_6 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-194226920 : Int) else default) else (if code == 1 then (-29341974 : Int) else default)) else (if code < 4 then (if code == 3 then (278461384 : Int) else default) else (if code == 4 then (-16861132 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (184378400 : Int) else default) else (if code == 7 then (-107450314 : Int) else default)) else (if code < 10 then (if code == 9 then (25357110 : Int) else default) else (if code < 11 then (if code == 10 then (25231010 : Int) else default) else (if code == 11 then (191937710 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (95569406 : Int) else default) else (if code == 13 then (7689300 : Int) else default)) else (if code < 16 then (if code == 14 then (-248610388 : Int) else default) else (if code < 27 then (if code == 16 then (7689300 : Int) else default) else (if code == 27 then (-109561110 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (199000502 : Int) else default) else (if code == 29 then (58882078 : Int) else default)) else (if code < 34 then (if code == 33 then (-109441868 : Int) else default) else (if code < 35 then (if code == 34 then (10780464 : Int) else default) else (if code == 35 then (33231202 : Int) else default)))))

private def g9_7 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-76146616 : Int) else default) else (if code == 1 then (3423953 : Int) else default)) else (if code < 4 then (if code == 3 then (-29290664 : Int) else default) else (if code == 4 then (40782532 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-107450314 : Int) else default) else (if code == 7 then (184331578 : Int) else default)) else (if code < 10 then (if code == 9 then (-95918608 : Int) else default) else (if code < 11 then (if code == 10 then (-23119029 : Int) else default) else (if code == 11 then (114897575 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (-93115309 : Int) else default) else (if code == 13 then (-19055883 : Int) else default)) else (if code < 16 then (if code == 14 then (116329793 : Int) else default) else (if code < 27 then (if code == 16 then (-19055883 : Int) else default) else (if code == 27 then (87134584 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (-87116045 : Int) else default) else (if code == 29 then (-6208713 : Int) else default)) else (if code < 34 then (if code == 33 then (96539262 : Int) else default) else (if code < 35 then (if code == 34 then (-97196994 : Int) else default) else (if code == 35 then (47648977 : Int) else default)))))

private def g9_9 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (78759820 : Int) else default) else (if code == 1 then (1571735 : Int) else default)) else (if code < 4 then (if code == 3 then (-31197684 : Int) else default) else (if code == 4 then (-14181988 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (25357110 : Int) else default) else (if code == 7 then (-95918608 : Int) else default)) else (if code < 10 then (if code == 9 then (60385094 : Int) else default) else (if code < 11 then (if code == 10 then (7223029 : Int) else default) else (if code == 11 then (-101419011 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (18665949 : Int) else default) else (if code == 13 then (12575301 : Int) else default)) else (if code < 16 then (if code == 14 then (-22760319 : Int) else default) else (if code < 27 then (if code == 16 then (12575301 : Int) else default) else (if code == 27 then (-39227210 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (21632009 : Int) else default) else (if code == 29 then (12239201 : Int) else default)) else (if code < 34 then (if code == 33 then (-32563726 : Int) else default) else (if code < 35 then (if code == 34 then (43800138 : Int) else default) else (if code == 35 then (-47970609 : Int) else default)))))

private def g9_10 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (1329330 : Int) else default) else (if code == 1 then (138088 : Int) else default)) else (if code < 4 then (if code == 3 then (14428582 : Int) else default) else (if code == 4 then (-10664340 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (25231010 : Int) else default) else (if code == 7 then (-23119029 : Int) else default)) else (if code < 10 then (if code == 9 then (7223029 : Int) else default) else (if code < 11 then (if code == 10 then (5312068 : Int) else default) else (if code == 11 then (-6739282 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (29316884 : Int) else default) else (if code == 13 then (604359 : Int) else default)) else (if code < 16 then (if code == 14 then (-25697281 : Int) else default) else (if code < 27 then (if code == 16 then (604359 : Int) else default) else (if code == 27 then (-8138095 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (14290494 : Int) else default) else (if code == 29 then (-10923040 : Int) else default)) else (if code < 34 then (if code == 33 then (-21444040 : Int) else default) else (if code < 35 then (if code == 34 then (21426564 : Int) else default) else (if code == 35 then (5432680 : Int) else default)))))

private def g9_11 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-769648400 : Int) else default) else (if code == 1 then (-119703168 : Int) else default)) else (if code < 4 then (if code == 3 then (767070148 : Int) else default) else (if code == 4 then (129020702 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (191937710 : Int) else default) else (if code == 7 then (114897575 : Int) else default)) else (if code < 10 then (if code == 9 then (-101419011 : Int) else default) else (if code < 11 then (if code == 10 then (-6739282 : Int) else default) else (if code == 11 then (889351568 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (-162717112 : Int) else default) else (if code == 13 then (6094719 : Int) else default)) else (if code < 16 then (if code == 14 then (-426538453 : Int) else default) else (if code < 27 then (if code == 16 then (6094719 : Int) else default) else (if code == 27 then (-249662085 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (451561892 : Int) else default) else (if code == 29 then (377744572 : Int) else default)) else (if code < 34 then (if code == 33 then (35279188 : Int) else default) else (if code < 35 then (if code == 34 then (-371005290 : Int) else default) else (if code == 35 then (81845728 : Int) else default)))))

private def g9_12 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (119016799 : Int) else default) else (if code == 1 then (27884721 : Int) else default)) else (if code < 4 then (if code == 3 then (-58851803 : Int) else default) else (if code == 4 then (-85735417 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (95569406 : Int) else default) else (if code == 7 then (-93115309 : Int) else default)) else (if code < 10 then (if code == 9 then (18665949 : Int) else default) else (if code < 11 then (if code == 10 then (29316884 : Int) else default) else (if code == 11 then (-162717112 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (208596449 : Int) else default) else (if code == 13 then (-8344788 : Int) else default)) else (if code < 16 then (if code == 14 then (-45739540 : Int) else default) else (if code < 27 then (if code == 16 then (-8344788 : Int) else default) else (if code == 27 then (41173914 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (-32335096 : Int) else default) else (if code == 29 then (-167724371 : Int) else default)) else (if code < 34 then (if code == 33 then (-118833680 : Int) else default) else (if code < 35 then (if code == 34 then (185854263 : Int) else default) else (if code == 35 then (56220403 : Int) else default)))))

private def g9_13 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-4667505 : Int) else default) else (if code == 1 then (-6699078 : Int) else default)) else (if code < 4 then (if code == 3 then (17847165 : Int) else default) else (if code == 4 then (3458787 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (7689300 : Int) else default) else (if code == 7 then (-19055883 : Int) else default)) else (if code < 10 then (if code == 9 then (12575301 : Int) else default) else (if code < 11 then (if code == 10 then (604359 : Int) else default) else (if code == 11 then (6094719 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (-8344788 : Int) else default) else (if code == 13 then (4667505 : Int) else default)) else (if code < 16 then (if code == 14 then (-19055883 : Int) else default) else (if code < 27 then (if code == 16 then (4667505 : Int) else default) else (if code == 27 then (-28005030 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (24546243 : Int) else default) else (if code == 29 then (24160380 : Int) else default)) else (if code < 34 then (if code == 33 then (1645710 : Int) else default) else (if code < 35 then (if code == 34 then (-8949147 : Int) else default) else (if code == 35 then (-13398156 : Int) else default)))))

private def g9_14 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (392131123 : Int) else default) else (if code == 1 then (76582242 : Int) else default)) else (if code < 4 then (if code == 3 then (-507881411 : Int) else default) else (if code == 4 then (-19484497 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-248610388 : Int) else default) else (if code == 7 then (116329793 : Int) else default)) else (if code < 10 then (if code == 9 then (-22760319 : Int) else default) else (if code < 11 then (if code == 10 then (-25697281 : Int) else default) else (if code == 11 then (-426538453 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (-45739540 : Int) else default) else (if code == 13 then (-19055883 : Int) else default)) else (if code < 16 then (if code == 14 then (398649941 : Int) else default) else (if code < 27 then (if code == 16 then (-19055883 : Int) else default) else (if code == 27 then (241185918 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (-366857941 : Int) else default) else (if code == 29 then (-199901060 : Int) else default)) else (if code < 34 then (if code == 33 then (91382758 : Int) else default) else (if code < 35 then (if code == 34 then (99073605 : Int) else default) else (if code == 35 then (-30665816 : Int) else default)))))

private def g9_16 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-4667505 : Int) else default) else (if code == 1 then (-6699078 : Int) else default)) else (if code < 4 then (if code == 3 then (17847165 : Int) else default) else (if code == 4 then (3458787 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (7689300 : Int) else default) else (if code == 7 then (-19055883 : Int) else default)) else (if code < 10 then (if code == 9 then (12575301 : Int) else default) else (if code < 11 then (if code == 10 then (604359 : Int) else default) else (if code == 11 then (6094719 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (-8344788 : Int) else default) else (if code == 13 then (4667505 : Int) else default)) else (if code < 16 then (if code == 14 then (-19055883 : Int) else default) else (if code < 27 then (if code == 16 then (4667505 : Int) else default) else (if code == 27 then (-28005030 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (24546243 : Int) else default) else (if code == 29 then (24160380 : Int) else default)) else (if code < 34 then (if code == 33 then (1645710 : Int) else default) else (if code < 35 then (if code == 34 then (-8949147 : Int) else default) else (if code == 35 then (-13398156 : Int) else default)))))

private def g9_27 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (204874205 : Int) else default) else (if code == 1 then (76419064 : Int) else default)) else (if code < 4 then (if code == 3 then (-301999929 : Int) else default) else (if code == 4 then (-34417613 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-109561110 : Int) else default) else (if code == 7 then (87134584 : Int) else default)) else (if code < 10 then (if code == 9 then (-39227210 : Int) else default) else (if code < 11 then (if code == 10 then (-8138095 : Int) else default) else (if code == 11 then (-249662085 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (41173914 : Int) else default) else (if code == 13 then (-28005030 : Int) else default)) else (if code < 16 then (if code == 14 then (241185918 : Int) else default) else (if code < 27 then (if code == 16 then (-28005030 : Int) else default) else (if code == 27 then (254015195 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (-269616137 : Int) else default) else (if code == 29 then (-208516658 : Int) else default)) else (if code < 34 then (if code == 33 then (-18898142 : Int) else default) else (if code < 35 then (if code == 34 then (121761201 : Int) else default) else (if code == 35 then (35140458 : Int) else default)))))

private def g9_28 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-399555172 : Int) else default) else (if code == 1 then (-88909768 : Int) else default)) else (if code < 4 then (if code == 3 then (499547548 : Int) else default) else (if code == 4 then (48432994 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (199000502 : Int) else default) else (if code == 7 then (-87116045 : Int) else default)) else (if code < 10 then (if code == 9 then (21632009 : Int) else default) else (if code < 11 then (if code == 10 then (14290494 : Int) else default) else (if code == 11 then (451561892 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (-32335096 : Int) else default) else (if code == 13 then (24546243 : Int) else default)) else (if code < 16 then (if code == 14 then (-366857941 : Int) else default) else (if code < 27 then (if code == 16 then (24546243 : Int) else default) else (if code == 27 then (-269616137 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (370851604 : Int) else default) else (if code == 29 then (259581852 : Int) else default)) else (if code < 34 then (if code == 33 then (-33370404 : Int) else default) else (if code < 35 then (if code == 34 then (-163163202 : Int) else default) else (if code == 35 then (854260 : Int) else default)))))

private def g9_29 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-317502633 : Int) else default) else (if code == 1 then (-76057531 : Int) else default)) else (if code < 4 then (if code == 3 then (346728605 : Int) else default) else (if code == 4 then (89385783 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (58882078 : Int) else default) else (if code == 7 then (-6208713 : Int) else default)) else (if code < 10 then (if code == 9 then (12239201 : Int) else default) else (if code < 11 then (if code == 10 then (-10923040 : Int) else default) else (if code == 11 then (377744572 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (-167724371 : Int) else default) else (if code == 13 then (24160380 : Int) else default)) else (if code < 16 then (if code == 14 then (-199901060 : Int) else default) else (if code < 27 then (if code == 16 then (24160380 : Int) else default) else (if code == 27 then (-208516658 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (259581852 : Int) else default) else (if code == 29 then (286460281 : Int) else default)) else (if code < 34 then (if code == 33 then (60727816 : Int) else default) else (if code < 35 then (if code == 34 then (-228090465 : Int) else default) else (if code == 35 then (-50337865 : Int) else default)))))

private def g9_33 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (2221668 : Int) else default) else (if code == 1 then (-16413400 : Int) else default)) else (if code < 4 then (if code == 3 then (-49783804 : Int) else default) else (if code == 4 then (43244664 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-109441868 : Int) else default) else (if code == 7 then (96539262 : Int) else default)) else (if code < 10 then (if code == 9 then (-32563726 : Int) else default) else (if code < 11 then (if code == 10 then (-21444040 : Int) else default) else (if code == 11 then (35279188 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (-118833680 : Int) else default) else (if code == 13 then (1645710 : Int) else default)) else (if code < 16 then (if code == 14 then (91382758 : Int) else default) else (if code < 27 then (if code == 16 then (1645710 : Int) else default) else (if code == 27 then (-18898142 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (-33370404 : Int) else default) else (if code == 29 then (60727816 : Int) else default)) else (if code < 34 then (if code == 33 then (117889792 : Int) else default) else (if code < 35 then (if code == 34 then (-102546144 : Int) else default) else (if code == 35 then (-22513792 : Int) else default)))))

private def g9_34 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (300357711 : Int) else default) else (if code == 1 then (60103851 : Int) else default)) else (if code < 4 then (if code == 3 then (-266263635 : Int) else default) else (if code == 4 then (-94537035 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (10780464 : Int) else default) else (if code == 7 then (-97196994 : Int) else default)) else (if code < 10 then (if code == 9 then (43800138 : Int) else default) else (if code < 11 then (if code == 10 then (21426564 : Int) else default) else (if code == 11 then (-371005290 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (185854263 : Int) else default) else (if code == 13 then (-8949147 : Int) else default)) else (if code < 16 then (if code == 14 then (99073605 : Int) else default) else (if code < 27 then (if code == 16 then (-8949147 : Int) else default) else (if code == 27 then (121761201 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (-163163202 : Int) else default) else (if code == 29 then (-228090465 : Int) else default)) else (if code < 34 then (if code == 33 then (-102546144 : Int) else default) else (if code < 35 then (if code == 34 then (238295085 : Int) else default) else (if code == 35 then (13274001 : Int) else default)))))

private def g9_35 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-74069587 : Int) else default) else (if code == 1 then (2767587 : Int) else default)) else (if code < 4 then (if code == 3 then (58023275 : Int) else default) else (if code == 4 then (-13241411 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (33231202 : Int) else default) else (if code == 7 then (47648977 : Int) else default)) else (if code < 10 then (if code == 9 then (-47970609 : Int) else default) else (if code < 11 then (if code == 10 then (5432680 : Int) else default) else (if code == 11 then (81845728 : Int) else default))))) else (if code < 28 then (if code < 14 then (if code < 13 then (if code == 12 then (56220403 : Int) else default) else (if code == 13 then (-13398156 : Int) else default)) else (if code < 16 then (if code == 14 then (-30665816 : Int) else default) else (if code < 27 then (if code == 16 then (-13398156 : Int) else default) else (if code == 27 then (35140458 : Int) else default)))) else (if code < 33 then (if code < 29 then (if code == 28 then (854260 : Int) else default) else (if code == 29 then (-50337865 : Int) else default)) else (if code < 34 then (if code == 33 then (-22513792 : Int) else default) else (if code < 35 then (if code == 34 then (13274001 : Int) else default) else (if code == 35 then (66962261 : Int) else default)))))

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
  | 16 => g9_16 y
  | 27 => g9_27 y
  | 28 => g9_28 y
  | 29 => g9_29 y
  | 33 => g9_33 y
  | 34 => g9_34 y
  | 35 => g9_35 y
  | _ => 0

private def g11_0 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (7058116 : Int) else default) else (if code == 1 then (-28232464 : Int) else default)) else (if code < 4 then (if code == 3 then (-56464928 : Int) else default) else (if code == 4 then (35290580 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (49406812 : Int) else default) else (if code == 7 then (-21174348 : Int) else default)) else (if code < 11 then (if code == 9 then (-56464928 : Int) else default) else (if code == 11 then (49406812 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code < 17 then (if code == 12 then (7058116 : Int) else default) else (if code == 17 then (-14116232 : Int) else default)) else (if code < 28 then (if code == 27 then (-14116232 : Int) else default) else (if code == 28 then (-14116232 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 29 then (-14116232 : Int) else default) else (if code == 33 then (-7058116 : Int) else default)) else (if code < 35 then (if code == 34 then (21174348 : Int) else default) else (if code == 35 then (21174348 : Int) else default))))

private def g11_1 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-28232464 : Int) else default) else (if code == 1 then (112929856 : Int) else default)) else (if code < 4 then (if code == 3 then (225859712 : Int) else default) else (if code == 4 then (-141162320 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-197627248 : Int) else default) else (if code == 7 then (84697392 : Int) else default)) else (if code < 11 then (if code == 9 then (225859712 : Int) else default) else (if code == 11 then (-197627248 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code < 17 then (if code == 12 then (-28232464 : Int) else default) else (if code == 17 then (56464928 : Int) else default)) else (if code < 28 then (if code == 27 then (56464928 : Int) else default) else (if code == 28 then (56464928 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 29 then (56464928 : Int) else default) else (if code == 33 then (28232464 : Int) else default)) else (if code < 35 then (if code == 34 then (-84697392 : Int) else default) else (if code == 35 then (-84697392 : Int) else default))))

private def g11_3 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-56464928 : Int) else default) else (if code == 1 then (225859712 : Int) else default)) else (if code < 4 then (if code == 3 then (451719424 : Int) else default) else (if code == 4 then (-282324640 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-395254496 : Int) else default) else (if code == 7 then (169394784 : Int) else default)) else (if code < 11 then (if code == 9 then (451719424 : Int) else default) else (if code == 11 then (-395254496 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code < 17 then (if code == 12 then (-56464928 : Int) else default) else (if code == 17 then (112929856 : Int) else default)) else (if code < 28 then (if code == 27 then (112929856 : Int) else default) else (if code == 28 then (112929856 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 29 then (112929856 : Int) else default) else (if code == 33 then (56464928 : Int) else default)) else (if code < 35 then (if code == 34 then (-169394784 : Int) else default) else (if code == 35 then (-169394784 : Int) else default))))

private def g11_4 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (35290580 : Int) else default) else (if code == 1 then (-141162320 : Int) else default)) else (if code < 4 then (if code == 3 then (-282324640 : Int) else default) else (if code == 4 then (176452900 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (247034060 : Int) else default) else (if code == 7 then (-105871740 : Int) else default)) else (if code < 11 then (if code == 9 then (-282324640 : Int) else default) else (if code == 11 then (247034060 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code < 17 then (if code == 12 then (35290580 : Int) else default) else (if code == 17 then (-70581160 : Int) else default)) else (if code < 28 then (if code == 27 then (-70581160 : Int) else default) else (if code == 28 then (-70581160 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 29 then (-70581160 : Int) else default) else (if code == 33 then (-35290580 : Int) else default)) else (if code < 35 then (if code == 34 then (105871740 : Int) else default) else (if code == 35 then (105871740 : Int) else default))))

private def g11_6 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (49406812 : Int) else default) else (if code == 1 then (-197627248 : Int) else default)) else (if code < 4 then (if code == 3 then (-395254496 : Int) else default) else (if code == 4 then (247034060 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (345847684 : Int) else default) else (if code == 7 then (-148220436 : Int) else default)) else (if code < 11 then (if code == 9 then (-395254496 : Int) else default) else (if code == 11 then (345847684 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code < 17 then (if code == 12 then (49406812 : Int) else default) else (if code == 17 then (-98813624 : Int) else default)) else (if code < 28 then (if code == 27 then (-98813624 : Int) else default) else (if code == 28 then (-98813624 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 29 then (-98813624 : Int) else default) else (if code == 33 then (-49406812 : Int) else default)) else (if code < 35 then (if code == 34 then (148220436 : Int) else default) else (if code == 35 then (148220436 : Int) else default))))

private def g11_7 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-21174348 : Int) else default) else (if code == 1 then (84697392 : Int) else default)) else (if code < 4 then (if code == 3 then (169394784 : Int) else default) else (if code == 4 then (-105871740 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-148220436 : Int) else default) else (if code == 7 then (63523044 : Int) else default)) else (if code < 11 then (if code == 9 then (169394784 : Int) else default) else (if code == 11 then (-148220436 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code < 17 then (if code == 12 then (-21174348 : Int) else default) else (if code == 17 then (42348696 : Int) else default)) else (if code < 28 then (if code == 27 then (42348696 : Int) else default) else (if code == 28 then (42348696 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 29 then (42348696 : Int) else default) else (if code == 33 then (21174348 : Int) else default)) else (if code < 35 then (if code == 34 then (-63523044 : Int) else default) else (if code == 35 then (-63523044 : Int) else default))))

private def g11_9 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-56464928 : Int) else default) else (if code == 1 then (225859712 : Int) else default)) else (if code < 4 then (if code == 3 then (451719424 : Int) else default) else (if code == 4 then (-282324640 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-395254496 : Int) else default) else (if code == 7 then (169394784 : Int) else default)) else (if code < 11 then (if code == 9 then (451719424 : Int) else default) else (if code == 11 then (-395254496 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code < 17 then (if code == 12 then (-56464928 : Int) else default) else (if code == 17 then (112929856 : Int) else default)) else (if code < 28 then (if code == 27 then (112929856 : Int) else default) else (if code == 28 then (112929856 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 29 then (112929856 : Int) else default) else (if code == 33 then (56464928 : Int) else default)) else (if code < 35 then (if code == 34 then (-169394784 : Int) else default) else (if code == 35 then (-169394784 : Int) else default))))

private def g11_11 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (49406812 : Int) else default) else (if code == 1 then (-197627248 : Int) else default)) else (if code < 4 then (if code == 3 then (-395254496 : Int) else default) else (if code == 4 then (247034060 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (345847684 : Int) else default) else (if code == 7 then (-148220436 : Int) else default)) else (if code < 11 then (if code == 9 then (-395254496 : Int) else default) else (if code == 11 then (345847684 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code < 17 then (if code == 12 then (49406812 : Int) else default) else (if code == 17 then (-98813624 : Int) else default)) else (if code < 28 then (if code == 27 then (-98813624 : Int) else default) else (if code == 28 then (-98813624 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 29 then (-98813624 : Int) else default) else (if code == 33 then (-49406812 : Int) else default)) else (if code < 35 then (if code == 34 then (148220436 : Int) else default) else (if code == 35 then (148220436 : Int) else default))))

private def g11_12 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (7058116 : Int) else default) else (if code == 1 then (-28232464 : Int) else default)) else (if code < 4 then (if code == 3 then (-56464928 : Int) else default) else (if code == 4 then (35290580 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (49406812 : Int) else default) else (if code == 7 then (-21174348 : Int) else default)) else (if code < 11 then (if code == 9 then (-56464928 : Int) else default) else (if code == 11 then (49406812 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code < 17 then (if code == 12 then (7058116 : Int) else default) else (if code == 17 then (-14116232 : Int) else default)) else (if code < 28 then (if code == 27 then (-14116232 : Int) else default) else (if code == 28 then (-14116232 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 29 then (-14116232 : Int) else default) else (if code == 33 then (-7058116 : Int) else default)) else (if code < 35 then (if code == 34 then (21174348 : Int) else default) else (if code == 35 then (21174348 : Int) else default))))

private def g11_17 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-14116232 : Int) else default) else (if code == 1 then (56464928 : Int) else default)) else (if code < 4 then (if code == 3 then (112929856 : Int) else default) else (if code == 4 then (-70581160 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-98813624 : Int) else default) else (if code == 7 then (42348696 : Int) else default)) else (if code < 11 then (if code == 9 then (112929856 : Int) else default) else (if code == 11 then (-98813624 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code < 17 then (if code == 12 then (-14116232 : Int) else default) else (if code == 17 then (28232464 : Int) else default)) else (if code < 28 then (if code == 27 then (28232464 : Int) else default) else (if code == 28 then (28232464 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 29 then (28232464 : Int) else default) else (if code == 33 then (14116232 : Int) else default)) else (if code < 35 then (if code == 34 then (-42348696 : Int) else default) else (if code == 35 then (-42348696 : Int) else default))))

private def g11_27 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-14116232 : Int) else default) else (if code == 1 then (56464928 : Int) else default)) else (if code < 4 then (if code == 3 then (112929856 : Int) else default) else (if code == 4 then (-70581160 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-98813624 : Int) else default) else (if code == 7 then (42348696 : Int) else default)) else (if code < 11 then (if code == 9 then (112929856 : Int) else default) else (if code == 11 then (-98813624 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code < 17 then (if code == 12 then (-14116232 : Int) else default) else (if code == 17 then (28232464 : Int) else default)) else (if code < 28 then (if code == 27 then (28232464 : Int) else default) else (if code == 28 then (28232464 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 29 then (28232464 : Int) else default) else (if code == 33 then (14116232 : Int) else default)) else (if code < 35 then (if code == 34 then (-42348696 : Int) else default) else (if code == 35 then (-42348696 : Int) else default))))

private def g11_28 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-14116232 : Int) else default) else (if code == 1 then (56464928 : Int) else default)) else (if code < 4 then (if code == 3 then (112929856 : Int) else default) else (if code == 4 then (-70581160 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-98813624 : Int) else default) else (if code == 7 then (42348696 : Int) else default)) else (if code < 11 then (if code == 9 then (112929856 : Int) else default) else (if code == 11 then (-98813624 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code < 17 then (if code == 12 then (-14116232 : Int) else default) else (if code == 17 then (28232464 : Int) else default)) else (if code < 28 then (if code == 27 then (28232464 : Int) else default) else (if code == 28 then (28232464 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 29 then (28232464 : Int) else default) else (if code == 33 then (14116232 : Int) else default)) else (if code < 35 then (if code == 34 then (-42348696 : Int) else default) else (if code == 35 then (-42348696 : Int) else default))))

private def g11_29 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-14116232 : Int) else default) else (if code == 1 then (56464928 : Int) else default)) else (if code < 4 then (if code == 3 then (112929856 : Int) else default) else (if code == 4 then (-70581160 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-98813624 : Int) else default) else (if code == 7 then (42348696 : Int) else default)) else (if code < 11 then (if code == 9 then (112929856 : Int) else default) else (if code == 11 then (-98813624 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code < 17 then (if code == 12 then (-14116232 : Int) else default) else (if code == 17 then (28232464 : Int) else default)) else (if code < 28 then (if code == 27 then (28232464 : Int) else default) else (if code == 28 then (28232464 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 29 then (28232464 : Int) else default) else (if code == 33 then (14116232 : Int) else default)) else (if code < 35 then (if code == 34 then (-42348696 : Int) else default) else (if code == 35 then (-42348696 : Int) else default))))

private def g11_33 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-7058116 : Int) else default) else (if code == 1 then (28232464 : Int) else default)) else (if code < 4 then (if code == 3 then (56464928 : Int) else default) else (if code == 4 then (-35290580 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (-49406812 : Int) else default) else (if code == 7 then (21174348 : Int) else default)) else (if code < 11 then (if code == 9 then (56464928 : Int) else default) else (if code == 11 then (-49406812 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code < 17 then (if code == 12 then (-7058116 : Int) else default) else (if code == 17 then (14116232 : Int) else default)) else (if code < 28 then (if code == 27 then (14116232 : Int) else default) else (if code == 28 then (14116232 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 29 then (14116232 : Int) else default) else (if code == 33 then (7058116 : Int) else default)) else (if code < 35 then (if code == 34 then (-21174348 : Int) else default) else (if code == 35 then (-21174348 : Int) else default))))

private def g11_34 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (21174348 : Int) else default) else (if code == 1 then (-84697392 : Int) else default)) else (if code < 4 then (if code == 3 then (-169394784 : Int) else default) else (if code == 4 then (105871740 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (148220436 : Int) else default) else (if code == 7 then (-63523044 : Int) else default)) else (if code < 11 then (if code == 9 then (-169394784 : Int) else default) else (if code == 11 then (148220436 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code < 17 then (if code == 12 then (21174348 : Int) else default) else (if code == 17 then (-42348696 : Int) else default)) else (if code < 28 then (if code == 27 then (-42348696 : Int) else default) else (if code == 28 then (-42348696 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 29 then (-42348696 : Int) else default) else (if code == 33 then (-21174348 : Int) else default)) else (if code < 35 then (if code == 34 then (63523044 : Int) else default) else (if code == 35 then (63523044 : Int) else default))))

private def g11_35 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (21174348 : Int) else default) else (if code == 1 then (-84697392 : Int) else default)) else (if code < 4 then (if code == 3 then (-169394784 : Int) else default) else (if code == 4 then (105871740 : Int) else default))) else (if code < 9 then (if code < 7 then (if code == 6 then (148220436 : Int) else default) else (if code == 7 then (-63523044 : Int) else default)) else (if code < 11 then (if code == 9 then (-169394784 : Int) else default) else (if code == 11 then (148220436 : Int) else default)))) else (if code < 29 then (if code < 27 then (if code < 17 then (if code == 12 then (21174348 : Int) else default) else (if code == 17 then (-42348696 : Int) else default)) else (if code < 28 then (if code == 27 then (-42348696 : Int) else default) else (if code == 28 then (-42348696 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 29 then (-42348696 : Int) else default) else (if code == 33 then (-21174348 : Int) else default)) else (if code < 35 then (if code == 34 then (63523044 : Int) else default) else (if code == 35 then (63523044 : Int) else default))))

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
  | 17 => g11_17 y
  | 27 => g11_27 y
  | 28 => g11_28 y
  | 29 => g11_29 y
  | 33 => g11_33 y
  | 34 => g11_34 y
  | 35 => g11_35 y
  | _ => 0

private def g15_0 (code : Nat) : Int :=
  if code < 13 then (if code < 7 then (if code < 4 then (if code < 2 then (if code == 0 then (4773764709 : Int) else default) else (if code == 2 then (-3531399271 : Int) else default)) else (if code < 5 then (if code == 4 then (-370419405 : Int) else default) else (if code < 6 then (if code == 5 then (548584623 : Int) else default) else (if code == 6 then (-3531399271 : Int) else default)))) else (if code < 10 then (if code < 8 then (if code == 7 then (548584623 : Int) else default) else (if code < 9 then (if code == 8 then (952552405 : Int) else default) else (if code == 9 then (187557864 : Int) else default))) else (if code < 11 then (if code == 10 then (-1612784843 : Int) else default) else (if code < 12 then (if code == 11 then (-1915302475 : Int) else default) else (if code == 12 then (-1612784843 : Int) else default))))) else (if code < 27 then (if code < 15 then (if code < 14 then (if code == 13 then (506222951 : Int) else default) else (if code == 14 then (3220873363 : Int) else default)) else (if code < 16 then (if code == 15 then (-1915302475 : Int) else default) else (if code < 17 then (if code == 16 then (3220873363 : Int) else default) else (if code == 17 then (-804044260 : Int) else default)))) else (if code < 31 then (if code < 28 then (if code == 27 then (-518927550 : Int) else default) else (if code < 30 then (if code == 28 then (-737526857 : Int) else default) else (if code == 30 then (-737526857 : Int) else default))) else (if code < 32 then (if code == 31 then (-5275291337 : Int) else default) else (if code < 34 then (if code == 32 then (2254811340 : Int) else default) else (if code == 34 then (2254811340 : Int) else default)))))

private def g15_1 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 2 then (if code == 1 then (28661244 : Int) else default) else (if code == 2 then (28661244 : Int) else default)) else (if code < 6 then (if code == 3 then (28661244 : Int) else default) else (if code < 8 then (if code == 6 then (28661244 : Int) else default) else (if code == 8 then (-28661244 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (85983732 : Int) else default) else (if code == 10 then (-114644976 : Int) else default)) else (if code < 12 then (if code == 11 then (-114644976 : Int) else default) else (if code < 13 then (if code == 12 then (-114644976 : Int) else default) else (if code == 13 then (28661244 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 15 then (if code == 14 then (229289952 : Int) else default) else (if code == 15 then (-114644976 : Int) else default)) else (if code < 17 then (if code == 16 then (229289952 : Int) else default) else (if code < 27 then (if code == 17 then (-28661244 : Int) else default) else (if code == 27 then (28661244 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 28 then (229289952 : Int) else default) else (if code == 30 then (229289952 : Int) else default)) else (if code < 32 then (if code == 31 then (-200628708 : Int) else default) else (if code < 34 then (if code == 32 then (-114644976 : Int) else default) else (if code == 34 then (-114644976 : Int) else default)))))

private def g15_2 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-3531399271 : Int) else default) else (if code < 2 then (if code == 1 then (28661244 : Int) else default) else (if code == 2 then (3575270504 : Int) else default))) else (if code < 4 then (if code == 3 then (28661244 : Int) else default) else (if code < 5 then (if code == 4 then (222251643 : Int) else default) else (if code == 5 then (-976339207 : Int) else default)))) else (if code < 9 then (if code < 7 then (if code == 6 then (2655843954 : Int) else default) else (if code < 8 then (if code == 7 then (494743273 : Int) else default) else (if code == 8 then (-1744954723 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-56001922 : Int) else default) else (if code == 10 then (919880573 : Int) else default)) else (if code < 12 then (if code == 11 then (1038512895 : Int) else default) else (if code == 12 then (184339333 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (-33058421 : Int) else default) else (if code < 15 then (if code == 14 then (-582786966 : Int) else default) else (if code == 15 then (670742275 : Int) else default))) else (if code < 17 then (if code == 16 then (-1502213516 : Int) else default) else (if code < 27 then (if code == 17 then (273856388 : Int) else default) else (if code == 27 then (1664688734 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code == 28 then (-1512616497 : Int) else default) else (if code < 30 then (if code == 29 then (183885310 : Int) else default) else (if code == 30 then (-41534017 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (3330770563 : Int) else default) else (if code == 32 then (-774530247 : Int) else default)) else (if code < 34 then (if code == 33 then (-183885310 : Int) else default) else (if code == 34 then (-590644937 : Int) else default)))))

private def g15_3 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 2 then (if code == 1 then (28661244 : Int) else default) else (if code == 2 then (28661244 : Int) else default)) else (if code < 6 then (if code == 3 then (28661244 : Int) else default) else (if code < 8 then (if code == 6 then (28661244 : Int) else default) else (if code == 8 then (-28661244 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (85983732 : Int) else default) else (if code == 10 then (-114644976 : Int) else default)) else (if code < 12 then (if code == 11 then (-114644976 : Int) else default) else (if code < 13 then (if code == 12 then (-114644976 : Int) else default) else (if code == 13 then (28661244 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 15 then (if code == 14 then (229289952 : Int) else default) else (if code == 15 then (-114644976 : Int) else default)) else (if code < 17 then (if code == 16 then (229289952 : Int) else default) else (if code < 27 then (if code == 17 then (-28661244 : Int) else default) else (if code == 27 then (28661244 : Int) else default)))) else (if code < 31 then (if code < 30 then (if code == 28 then (229289952 : Int) else default) else (if code == 30 then (229289952 : Int) else default)) else (if code < 32 then (if code == 31 then (-200628708 : Int) else default) else (if code < 34 then (if code == 32 then (-114644976 : Int) else default) else (if code == 34 then (-114644976 : Int) else default)))))

private def g15_4 (code : Nat) : Int :=
  if code < 12 then (if code < 7 then (if code < 4 then (if code < 2 then (if code == 0 then (-370419405 : Int) else default) else (if code == 2 then (222251643 : Int) else default)) else (if code < 5 then (if code == 4 then (74083881 : Int) else default) else (if code < 6 then (if code == 5 then (222251643 : Int) else default) else (if code == 6 then (222251643 : Int) else default)))) else (if code < 9 then (if code < 8 then (if code == 7 then (222251643 : Int) else default) else (if code == 8 then (-370419405 : Int) else default)) else (if code < 10 then (if code == 9 then (-148167762 : Int) else default) else (if code < 11 then (if code == 10 then (222251643 : Int) else default) else (if code == 11 then (222251643 : Int) else default))))) else (if code < 27 then (if code < 14 then (if code < 13 then (if code == 12 then (222251643 : Int) else default) else (if code == 13 then (-222251643 : Int) else default)) else (if code < 15 then (if code == 14 then (-222251643 : Int) else default) else (if code < 16 then (if code == 15 then (222251643 : Int) else default) else (if code == 16 then (-222251643 : Int) else default)))) else (if code < 31 then (if code < 28 then (if code == 27 then (444503286 : Int) else default) else (if code < 30 then (if code == 28 then (370419405 : Int) else default) else (if code == 30 then (370419405 : Int) else default))) else (if code < 32 then (if code == 31 then (370419405 : Int) else default) else (if code < 34 then (if code == 32 then (-592671048 : Int) else default) else (if code == 34 then (-592671048 : Int) else default)))))

private def g15_5 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 5 then (if code < 2 then (if code == 0 then (548584623 : Int) else default) else (if code < 4 then (if code == 2 then (-976339207 : Int) else default) else (if code == 4 then (222251643 : Int) else default))) else (if code < 6 then (if code == 5 then (3312388162 : Int) else default) else (if code < 7 then (if code == 6 then (494743273 : Int) else default) else (if code == 7 then (958656194 : Int) else default)))) else (if code < 11 then (if code < 9 then (if code == 8 then (-3141239817 : Int) else default) else (if code < 10 then (if code == 9 then (-934092369 : Int) else default) else (if code == 10 then (-673968005 : Int) else default))) else (if code < 12 then (if code == 11 then (-493195621 : Int) else default) else (if code < 13 then (if code == 12 then (502897979 : Int) else default) else (if code == 13 then (-893643153 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (1081461881 : Int) else default) else (if code < 16 then (if code == 15 then (95237371 : Int) else default) else (if code == 16 then (2552544361 : Int) else default))) else (if code < 27 then (if code == 17 then (-865734054 : Int) else default) else (if code < 28 then (if code == 27 then (4229225514 : Int) else default) else (if code == 28 then (1577653099 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (-294216496 : Int) else default) else (if code < 31 then (if code == 30 then (-776078869 : Int) else default) else (if code == 31 then (-1300874565 : Int) else default))) else (if code < 33 then (if code == 32 then (-1332391402 : Int) else default) else (if code < 34 then (if code == 33 then (294216496 : Int) else default) else (if code == 34 then (-1626607898 : Int) else default)))))

private def g15_6 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-3531399271 : Int) else default) else (if code < 2 then (if code == 1 then (28661244 : Int) else default) else (if code == 2 then (2655843954 : Int) else default))) else (if code < 4 then (if code == 3 then (28661244 : Int) else default) else (if code < 5 then (if code == 4 then (222251643 : Int) else default) else (if code == 5 then (494743273 : Int) else default)))) else (if code < 9 then (if code < 7 then (if code == 6 then (3575270504 : Int) else default) else (if code < 8 then (if code == 7 then (-976339207 : Int) else default) else (if code == 8 then (-1744954723 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-56001922 : Int) else default) else (if code == 10 then (184339333 : Int) else default)) else (if code < 12 then (if code == 11 then (670742275 : Int) else default) else (if code == 12 then (919880573 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (-33058421 : Int) else default) else (if code < 15 then (if code == 14 then (-1502213516 : Int) else default) else (if code == 15 then (1038512895 : Int) else default))) else (if code < 17 then (if code == 16 then (-582786966 : Int) else default) else (if code < 27 then (if code == 17 then (273856388 : Int) else default) else (if code == 27 then (1664688734 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code == 28 then (-41534017 : Int) else default) else (if code < 30 then (if code == 29 then (-183885310 : Int) else default) else (if code == 30 then (-1512616497 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (3330770563 : Int) else default) else (if code == 32 then (-590644937 : Int) else default)) else (if code < 34 then (if code == 33 then (183885310 : Int) else default) else (if code == 34 then (-774530247 : Int) else default)))))

private def g15_7 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 5 then (if code < 2 then (if code == 0 then (548584623 : Int) else default) else (if code < 4 then (if code == 2 then (494743273 : Int) else default) else (if code == 4 then (222251643 : Int) else default))) else (if code < 6 then (if code == 5 then (958656194 : Int) else default) else (if code < 7 then (if code == 6 then (-976339207 : Int) else default) else (if code == 7 then (3312388162 : Int) else default)))) else (if code < 11 then (if code < 9 then (if code == 8 then (-3141239817 : Int) else default) else (if code < 10 then (if code == 9 then (-934092369 : Int) else default) else (if code == 10 then (502897979 : Int) else default))) else (if code < 12 then (if code == 11 then (95237371 : Int) else default) else (if code < 13 then (if code == 12 then (-673968005 : Int) else default) else (if code == 13 then (-893643153 : Int) else default))))) else (if code < 29 then (if code < 17 then (if code < 15 then (if code == 14 then (2552544361 : Int) else default) else (if code < 16 then (if code == 15 then (-493195621 : Int) else default) else (if code == 16 then (1081461881 : Int) else default))) else (if code < 27 then (if code == 17 then (-865734054 : Int) else default) else (if code < 28 then (if code == 27 then (4229225514 : Int) else default) else (if code == 28 then (-776078869 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code == 29 then (294216496 : Int) else default) else (if code < 31 then (if code == 30 then (1577653099 : Int) else default) else (if code == 31 then (-1300874565 : Int) else default))) else (if code < 33 then (if code == 32 then (-1626607898 : Int) else default) else (if code < 34 then (if code == 33 then (-294216496 : Int) else default) else (if code == 34 then (-1332391402 : Int) else default)))))

private def g15_8 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (952552405 : Int) else default) else (if code < 2 then (if code == 1 then (-28661244 : Int) else default) else (if code == 2 then (-1744954723 : Int) else default))) else (if code < 4 then (if code == 3 then (-28661244 : Int) else default) else (if code < 5 then (if code == 4 then (-370419405 : Int) else default) else (if code == 5 then (-3141239817 : Int) else default)))) else (if code < 9 then (if code < 7 then (if code == 6 then (-1744954723 : Int) else default) else (if code < 8 then (if code == 7 then (-3141239817 : Int) else default) else (if code == 8 then (6545756737 : Int) else default))) else (if code < 10 then (if code == 9 then (1331515612 : Int) else default) else (if code < 11 then (if code == 10 then (507966645 : Int) else default) else (if code == 11 then (432337237 : Int) else default))))) else (if code < 27 then (if code < 15 then (if code < 13 then (if code == 12 then (507966645 : Int) else default) else (if code < 14 then (if code == 13 then (931338155 : Int) else default) else (if code == 14 then (-3480512573 : Int) else default))) else (if code < 16 then (if code == 15 then (432337237 : Int) else default) else (if code < 17 then (if code == 16 then (-3480512573 : Int) else default) else (if code == 17 then (1457611720 : Int) else default)))) else (if code < 31 then (if code < 28 then (if code == 27 then (-8345126618 : Int) else default) else (if code < 30 then (if code == 28 then (1457178647 : Int) else default) else (if code == 30 then (1457178647 : Int) else default))) else (if code < 32 then (if code == 31 then (752656187 : Int) else default) else (if code < 34 then (if code == 32 then (1270902700 : Int) else default) else (if code == 34 then (1270902700 : Int) else default)))))

private def g15_9 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (187557864 : Int) else default) else (if code < 2 then (if code == 1 then (85983732 : Int) else default) else (if code == 2 then (-56001922 : Int) else default))) else (if code < 4 then (if code == 3 then (85983732 : Int) else default) else (if code < 5 then (if code == 4 then (-148167762 : Int) else default) else (if code == 5 then (-934092369 : Int) else default)))) else (if code < 9 then (if code < 7 then (if code == 6 then (-56001922 : Int) else default) else (if code < 8 then (if code == 7 then (-934092369 : Int) else default) else (if code == 8 then (1331515612 : Int) else default))) else (if code < 10 then (if code == 9 then (717483081 : Int) else default) else (if code < 11 then (if code == 10 then (-537674900 : Int) else default) else (if code == 11 then (-499860196 : Int) else default))))) else (if code < 27 then (if code < 15 then (if code < 13 then (if code == 12 then (-537674900 : Int) else default) else (if code < 14 then (if code == 13 then (606116426 : Int) else default) else (if code == 14 then (304453792 : Int) else default))) else (if code < 16 then (if code == 15 then (-499860196 : Int) else default) else (if code < 17 then (if code == 16 then (304453792 : Int) else default) else (if code == 17 then (202594286 : Int) else default)))) else (if code < 31 then (if code < 28 then (if code == 27 then (-1768261392 : Int) else default) else (if code < 30 then (if code == 28 then (183854746 : Int) else default) else (if code == 30 then (183854746 : Int) else default))) else (if code < 32 then (if code == 31 then (-538680674 : Int) else default) else (if code < 34 then (if code == 32 then (741902670 : Int) else default) else (if code == 34 then (741902670 : Int) else default)))))

private def g15_10 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-1612784843 : Int) else default) else (if code < 2 then (if code == 1 then (-114644976 : Int) else default) else (if code == 2 then (919880573 : Int) else default))) else (if code < 4 then (if code == 3 then (-114644976 : Int) else default) else (if code < 5 then (if code == 4 then (222251643 : Int) else default) else (if code == 5 then (-673968005 : Int) else default)))) else (if code < 9 then (if code < 7 then (if code == 6 then (184339333 : Int) else default) else (if code < 8 then (if code == 7 then (502897979 : Int) else default) else (if code == 8 then (507966645 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-537674900 : Int) else default) else (if code == 10 then (1921077957 : Int) else default)) else (if code < 12 then (if code == 11 then (1773969709 : Int) else default) else (if code == 12 then (1332644965 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (-781399905 : Int) else default) else (if code < 15 then (if code == 14 then (-2720724001 : Int) else default) else (if code == 15 then (1479753213 : Int) else default))) else (if code < 17 then (if code == 16 then (-3456265241 : Int) else default) else (if code < 27 then (if code == 17 then (616171604 : Int) else default) else (if code == 27 then (-787241630 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code == 28 then (608718671 : Int) else default) else (if code < 30 then (if code == 29 then (147108248 : Int) else default) else (if code == 30 then (1785584655 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (2916826303 : Int) else default) else (if code == 32 then (-1894513992 : Int) else default)) else (if code < 34 then (if code == 33 then (-147108248 : Int) else default) else (if code == 34 then (-1747405744 : Int) else default)))))

private def g15_11 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-1915302475 : Int) else default) else (if code < 2 then (if code == 1 then (-114644976 : Int) else default) else (if code == 2 then (1038512895 : Int) else default))) else (if code < 4 then (if code == 3 then (-114644976 : Int) else default) else (if code < 5 then (if code == 4 then (222251643 : Int) else default) else (if code == 5 then (-493195621 : Int) else default)))) else (if code < 9 then (if code < 7 then (if code == 6 then (670742275 : Int) else default) else (if code < 8 then (if code == 7 then (95237371 : Int) else default) else (if code == 8 then (432337237 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-499860196 : Int) else default) else (if code == 10 then (1773969709 : Int) else default)) else (if code < 12 then (if code == 11 then (1738230289 : Int) else default) else (if code == 12 then (1479753213 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (-705770497 : Int) else default) else (if code < 15 then (if code == 14 then (-2980238719 : Int) else default) else (if code == 15 then (1591122041 : Int) else default))) else (if code < 17 then (if code == 16 then (-3348009339 : Int) else default) else (if code < 27 then (if code == 17 then (653986308 : Int) else default) else (if code == 27 then (-749426926 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code == 28 then (638232239 : Int) else default) else (if code < 30 then (if code == 29 then (73554124 : Int) else default) else (if code == 30 then (1226665231 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (3219343935 : Int) else default) else (if code == 32 then (-1706478114 : Int) else default)) else (if code < 34 then (if code == 33 then (-73554124 : Int) else default) else (if code == 34 then (-1632923990 : Int) else default)))))

private def g15_12 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-1612784843 : Int) else default) else (if code < 2 then (if code == 1 then (-114644976 : Int) else default) else (if code == 2 then (184339333 : Int) else default))) else (if code < 4 then (if code == 3 then (-114644976 : Int) else default) else (if code < 5 then (if code == 4 then (222251643 : Int) else default) else (if code == 5 then (502897979 : Int) else default)))) else (if code < 9 then (if code < 7 then (if code == 6 then (919880573 : Int) else default) else (if code < 8 then (if code == 7 then (-673968005 : Int) else default) else (if code == 8 then (507966645 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-537674900 : Int) else default) else (if code == 10 then (1332644965 : Int) else default)) else (if code < 12 then (if code == 11 then (1479753213 : Int) else default) else (if code == 12 then (1921077957 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (-781399905 : Int) else default) else (if code < 15 then (if code == 14 then (-3456265241 : Int) else default) else (if code == 15 then (1773969709 : Int) else default))) else (if code < 17 then (if code == 16 then (-2720724001 : Int) else default) else (if code < 27 then (if code == 17 then (616171604 : Int) else default) else (if code == 27 then (-787241630 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code == 28 then (1785584655 : Int) else default) else (if code < 30 then (if code == 29 then (-147108248 : Int) else default) else (if code == 30 then (608718671 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (2916826303 : Int) else default) else (if code == 32 then (-1747405744 : Int) else default)) else (if code < 34 then (if code == 33 then (147108248 : Int) else default) else (if code == 34 then (-1894513992 : Int) else default)))))

private def g15_13 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (506222951 : Int) else default) else (if code < 2 then (if code == 1 then (28661244 : Int) else default) else (if code == 2 then (-33058421 : Int) else default))) else (if code < 4 then (if code == 3 then (28661244 : Int) else default) else (if code < 5 then (if code == 4 then (-222251643 : Int) else default) else (if code == 5 then (-893643153 : Int) else default)))) else (if code < 9 then (if code < 7 then (if code == 6 then (-33058421 : Int) else default) else (if code < 8 then (if code == 7 then (-893643153 : Int) else default) else (if code == 8 then (931338155 : Int) else default))) else (if code < 10 then (if code == 9 then (606116426 : Int) else default) else (if code < 11 then (if code == 10 then (-781399905 : Int) else default) else (if code == 11 then (-705770497 : Int) else default))))) else (if code < 27 then (if code < 15 then (if code < 13 then (if code == 12 then (-781399905 : Int) else default) else (if code < 14 then (if code == 13 then (846674989 : Int) else default) else (if code == 14 then (744786065 : Int) else default))) else (if code < 16 then (if code == 15 then (-705770497 : Int) else default) else (if code < 17 then (if code == 16 then (744786065 : Int) else default) else (if code == 17 then (46968164 : Int) else default)))) else (if code < 31 then (if code < 28 then (if code == 27 then (-1229219206 : Int) else default) else (if code < 30 then (if code == 28 then (-1411374119 : Int) else default) else (if code == 30 then (-1411374119 : Int) else default))) else (if code < 32 then (if code == 31 then (-706851659 : Int) else default) else (if code < 34 then (if code == 32 then (1965885800 : Int) else default) else (if code == 34 then (1965885800 : Int) else default)))))

private def g15_14 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (3220873363 : Int) else default) else (if code < 2 then (if code == 1 then (229289952 : Int) else default) else (if code == 2 then (-582786966 : Int) else default))) else (if code < 4 then (if code == 3 then (229289952 : Int) else default) else (if code < 5 then (if code == 4 then (-222251643 : Int) else default) else (if code == 5 then (1081461881 : Int) else default)))) else (if code < 9 then (if code < 7 then (if code == 6 then (-1502213516 : Int) else default) else (if code < 8 then (if code == 7 then (2552544361 : Int) else default) else (if code == 8 then (-3480512573 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (304453792 : Int) else default) else (if code == 10 then (-2720724001 : Int) else default)) else (if code < 12 then (if code == 11 then (-2980238719 : Int) else default) else (if code == 12 then (-3456265241 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (744786065 : Int) else default) else (if code < 15 then (if code == 14 then (7625786288 : Int) else default) else (if code == 15 then (-3348009339 : Int) else default))) else (if code < 17 then (if code == 16 then (6706359738 : Int) else default) else (if code < 27 then (if code == 17 then (-1809499244 : Int) else default) else (if code == 27 then (4838470222 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code == 28 then (-2492233751 : Int) else default) else (if code < 30 then (if code == 29 then (183885310 : Int) else default) else (if code == 30 then (-1021151271 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (-6330482911 : Int) else default) else (if code == 32 then (1970972933 : Int) else default)) else (if code < 34 then (if code == 33 then (-183885310 : Int) else default) else (if code == 34 then (2154858243 : Int) else default)))))

private def g15_15 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-1915302475 : Int) else default) else (if code < 2 then (if code == 1 then (-114644976 : Int) else default) else (if code == 2 then (670742275 : Int) else default))) else (if code < 4 then (if code == 3 then (-114644976 : Int) else default) else (if code < 5 then (if code == 4 then (222251643 : Int) else default) else (if code == 5 then (95237371 : Int) else default)))) else (if code < 9 then (if code < 7 then (if code == 6 then (1038512895 : Int) else default) else (if code < 8 then (if code == 7 then (-493195621 : Int) else default) else (if code == 8 then (432337237 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-499860196 : Int) else default) else (if code == 10 then (1479753213 : Int) else default)) else (if code < 12 then (if code == 11 then (1591122041 : Int) else default) else (if code == 12 then (1773969709 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (-705770497 : Int) else default) else (if code < 15 then (if code == 14 then (-3348009339 : Int) else default) else (if code == 15 then (1738230289 : Int) else default))) else (if code < 17 then (if code == 16 then (-2980238719 : Int) else default) else (if code < 27 then (if code == 17 then (653986308 : Int) else default) else (if code == 27 then (-749426926 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code == 28 then (1226665231 : Int) else default) else (if code < 30 then (if code == 29 then (-73554124 : Int) else default) else (if code == 30 then (638232239 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (3219343935 : Int) else default) else (if code == 32 then (-1632923990 : Int) else default)) else (if code < 34 then (if code == 33 then (73554124 : Int) else default) else (if code == 34 then (-1706478114 : Int) else default)))))

private def g15_16 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (3220873363 : Int) else default) else (if code < 2 then (if code == 1 then (229289952 : Int) else default) else (if code == 2 then (-1502213516 : Int) else default))) else (if code < 4 then (if code == 3 then (229289952 : Int) else default) else (if code < 5 then (if code == 4 then (-222251643 : Int) else default) else (if code == 5 then (2552544361 : Int) else default)))) else (if code < 9 then (if code < 7 then (if code == 6 then (-582786966 : Int) else default) else (if code < 8 then (if code == 7 then (1081461881 : Int) else default) else (if code == 8 then (-3480512573 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (304453792 : Int) else default) else (if code == 10 then (-3456265241 : Int) else default)) else (if code < 12 then (if code == 11 then (-3348009339 : Int) else default) else (if code == 12 then (-2720724001 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (744786065 : Int) else default) else (if code < 15 then (if code == 14 then (6706359738 : Int) else default) else (if code == 15 then (-2980238719 : Int) else default))) else (if code < 17 then (if code == 16 then (7625786288 : Int) else default) else (if code < 27 then (if code == 17 then (-1809499244 : Int) else default) else (if code == 27 then (4838470222 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code == 28 then (-1021151271 : Int) else default) else (if code < 30 then (if code == 29 then (-183885310 : Int) else default) else (if code == 30 then (-2492233751 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (-6330482911 : Int) else default) else (if code == 32 then (2154858243 : Int) else default)) else (if code < 34 then (if code == 33 then (183885310 : Int) else default) else (if code == 34 then (1970972933 : Int) else default)))))

private def g15_17 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 2 then (if code < 1 then (if code == 0 then (-804044260 : Int) else default) else (if code == 1 then (-28661244 : Int) else default)) else (if code < 3 then (if code == 2 then (273856388 : Int) else default) else (if code < 5 then (if code == 3 then (-28661244 : Int) else default) else (if code == 5 then (-865734054 : Int) else default)))) else (if code < 9 then (if code < 7 then (if code == 6 then (273856388 : Int) else default) else (if code < 8 then (if code == 7 then (-865734054 : Int) else default) else (if code == 8 then (1457611720 : Int) else default))) else (if code < 10 then (if code == 9 then (202594286 : Int) else default) else (if code < 11 then (if code == 10 then (616171604 : Int) else default) else (if code == 11 then (653986308 : Int) else default))))) else (if code < 27 then (if code < 15 then (if code < 13 then (if code == 12 then (616171604 : Int) else default) else (if code < 14 then (if code == 13 then (46968164 : Int) else default) else (if code == 14 then (-1809499244 : Int) else default))) else (if code < 16 then (if code == 15 then (653986308 : Int) else default) else (if code < 17 then (if code == 16 then (-1809499244 : Int) else default) else (if code == 17 then (568002576 : Int) else default)))) else (if code < 31 then (if code < 28 then (if code == 27 then (-1996953052 : Int) else default) else (if code < 30 then (if code == 28 then (509060376 : Int) else default) else (if code == 30 then (509060376 : Int) else default))) else (if code < 32 then (if code == 31 then (1506199596 : Int) else default) else (if code < 34 then (if code == 32 then (-235622836 : Int) else default) else (if code == 34 then (-235622836 : Int) else default)))))

private def g15_27 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-518927550 : Int) else default) else (if code < 2 then (if code == 1 then (28661244 : Int) else default) else (if code == 2 then (1664688734 : Int) else default))) else (if code < 4 then (if code == 3 then (28661244 : Int) else default) else (if code < 5 then (if code == 4 then (444503286 : Int) else default) else (if code == 5 then (4229225514 : Int) else default)))) else (if code < 9 then (if code < 7 then (if code == 6 then (1664688734 : Int) else default) else (if code < 8 then (if code == 7 then (4229225514 : Int) else default) else (if code == 8 then (-8345126618 : Int) else default))) else (if code < 10 then (if code == 9 then (-1768261392 : Int) else default) else (if code < 11 then (if code == 10 then (-787241630 : Int) else default) else (if code == 11 then (-749426926 : Int) else default))))) else (if code < 27 then (if code < 15 then (if code < 13 then (if code == 12 then (-787241630 : Int) else default) else (if code < 14 then (if code == 13 then (-1229219206 : Int) else default) else (if code == 14 then (4838470222 : Int) else default))) else (if code < 16 then (if code == 15 then (-749426926 : Int) else default) else (if code < 17 then (if code == 16 then (4838470222 : Int) else default) else (if code == 17 then (-1996953052 : Int) else default)))) else (if code < 31 then (if code < 28 then (if code == 27 then (10757921712 : Int) else default) else (if code < 30 then (if code == 28 then (-1825109570 : Int) else default) else (if code == 30 then (-1825109570 : Int) else default))) else (if code < 32 then (if code == 31 then (-1687807670 : Int) else default) else (if code < 34 then (if code == 32 then (-1513305936 : Int) else default) else (if code == 34 then (-1513305936 : Int) else default)))))

private def g15_28 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-737526857 : Int) else default) else (if code < 2 then (if code == 1 then (229289952 : Int) else default) else (if code == 2 then (-1512616497 : Int) else default))) else (if code < 4 then (if code == 3 then (229289952 : Int) else default) else (if code < 5 then (if code == 4 then (370419405 : Int) else default) else (if code == 5 then (1577653099 : Int) else default)))) else (if code < 9 then (if code < 7 then (if code == 6 then (-41534017 : Int) else default) else (if code < 8 then (if code == 7 then (-776078869 : Int) else default) else (if code == 8 then (1457178647 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (183854746 : Int) else default) else (if code == 10 then (608718671 : Int) else default)) else (if code < 12 then (if code == 11 then (638232239 : Int) else default) else (if code == 12 then (1785584655 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (-1411374119 : Int) else default) else (if code < 15 then (if code == 14 then (-2492233751 : Int) else default) else (if code == 15 then (1226665231 : Int) else default))) else (if code < 17 then (if code == 16 then (-1021151271 : Int) else default) else (if code < 27 then (if code == 17 then (509060376 : Int) else default) else (if code == 27 then (-1825109570 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code == 28 then (8722309633 : Int) else default) else (if code < 30 then (if code == 29 then (-294216496 : Int) else default) else (if code == 30 then (6368577665 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (135550449 : Int) else default) else (if code == 32 then (-5795271768 : Int) else default)) else (if code < 34 then (if code == 33 then (294216496 : Int) else default) else (if code == 34 then (-6089488264 : Int) else default)))))

private def g15_29 (code : Nat) : Int :=
  if code < 15 then (if code < 10 then (if code < 6 then (if code < 5 then (if code == 2 then (183885310 : Int) else default) else (if code == 5 then (-294216496 : Int) else default)) else (if code < 7 then (if code == 6 then (-183885310 : Int) else default) else (if code == 7 then (294216496 : Int) else default))) else (if code < 12 then (if code < 11 then (if code == 10 then (147108248 : Int) else default) else (if code == 11 then (73554124 : Int) else default)) else (if code < 14 then (if code == 12 then (-147108248 : Int) else default) else (if code == 14 then (183885310 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code < 16 then (if code == 15 then (-73554124 : Int) else default) else (if code == 16 then (-183885310 : Int) else default)) else (if code < 29 then (if code == 28 then (-294216496 : Int) else default) else (if code == 29 then (73554124 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 30 then (294216496 : Int) else default) else (if code == 32 then (-36777062 : Int) else default)) else (if code < 34 then (if code == 33 then (-73554124 : Int) else default) else (if code == 34 then (36777062 : Int) else default))))

private def g15_30 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-737526857 : Int) else default) else (if code < 2 then (if code == 1 then (229289952 : Int) else default) else (if code == 2 then (-41534017 : Int) else default))) else (if code < 4 then (if code == 3 then (229289952 : Int) else default) else (if code < 5 then (if code == 4 then (370419405 : Int) else default) else (if code == 5 then (-776078869 : Int) else default)))) else (if code < 9 then (if code < 7 then (if code == 6 then (-1512616497 : Int) else default) else (if code < 8 then (if code == 7 then (1577653099 : Int) else default) else (if code == 8 then (1457178647 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (183854746 : Int) else default) else (if code == 10 then (1785584655 : Int) else default)) else (if code < 12 then (if code == 11 then (1226665231 : Int) else default) else (if code == 12 then (608718671 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (-1411374119 : Int) else default) else (if code < 15 then (if code == 14 then (-1021151271 : Int) else default) else (if code == 15 then (638232239 : Int) else default))) else (if code < 17 then (if code == 16 then (-2492233751 : Int) else default) else (if code < 27 then (if code == 17 then (509060376 : Int) else default) else (if code == 27 then (-1825109570 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code == 28 then (6368577665 : Int) else default) else (if code < 30 then (if code == 29 then (294216496 : Int) else default) else (if code == 30 then (8722309633 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (135550449 : Int) else default) else (if code == 32 then (-6089488264 : Int) else default)) else (if code < 34 then (if code == 33 then (-294216496 : Int) else default) else (if code == 34 then (-5795271768 : Int) else default)))))

private def g15_31 (code : Nat) : Int :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (-5275291337 : Int) else default) else (if code < 2 then (if code == 1 then (-200628708 : Int) else default) else (if code == 2 then (3330770563 : Int) else default))) else (if code < 4 then (if code == 3 then (-200628708 : Int) else default) else (if code < 5 then (if code == 4 then (370419405 : Int) else default) else (if code == 5 then (-1300874565 : Int) else default)))) else (if code < 9 then (if code < 7 then (if code == 6 then (3330770563 : Int) else default) else (if code < 8 then (if code == 7 then (-1300874565 : Int) else default) else (if code == 8 then (752656187 : Int) else default))) else (if code < 10 then (if code == 9 then (-538680674 : Int) else default) else (if code < 11 then (if code == 10 then (2916826303 : Int) else default) else (if code == 11 then (3219343935 : Int) else default))))) else (if code < 27 then (if code < 15 then (if code < 13 then (if code == 12 then (2916826303 : Int) else default) else (if code < 14 then (if code == 13 then (-706851659 : Int) else default) else (if code == 14 then (-6330482911 : Int) else default))) else (if code < 16 then (if code == 15 then (3219343935 : Int) else default) else (if code < 17 then (if code == 16 then (-6330482911 : Int) else default) else (if code == 17 then (1506199596 : Int) else default)))) else (if code < 31 then (if code < 28 then (if code == 27 then (-1687807670 : Int) else default) else (if code < 30 then (if code == 28 then (135550449 : Int) else default) else (if code == 30 then (135550449 : Int) else default))) else (if code < 32 then (if code == 31 then (7682745549 : Int) else default) else (if code < 34 then (if code == 32 then (-1953823136 : Int) else default) else (if code == 34 then (-1953823136 : Int) else default)))))

private def g15_32 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (2254811340 : Int) else default) else (if code < 2 then (if code == 1 then (-114644976 : Int) else default) else (if code == 2 then (-774530247 : Int) else default))) else (if code < 4 then (if code == 3 then (-114644976 : Int) else default) else (if code < 5 then (if code == 4 then (-592671048 : Int) else default) else (if code == 5 then (-1332391402 : Int) else default)))) else (if code < 9 then (if code < 7 then (if code == 6 then (-590644937 : Int) else default) else (if code < 8 then (if code == 7 then (-1626607898 : Int) else default) else (if code == 8 then (1270902700 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (741902670 : Int) else default) else (if code == 10 then (-1894513992 : Int) else default)) else (if code < 12 then (if code == 11 then (-1706478114 : Int) else default) else (if code == 12 then (-1747405744 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (1965885800 : Int) else default) else (if code < 15 then (if code == 14 then (1970972933 : Int) else default) else (if code == 15 then (-1632923990 : Int) else default))) else (if code < 17 then (if code == 16 then (2154858243 : Int) else default) else (if code < 27 then (if code == 17 then (-235622836 : Int) else default) else (if code == 27 then (-1513305936 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code == 28 then (-5795271768 : Int) else default) else (if code < 30 then (if code == 29 then (-36777062 : Int) else default) else (if code == 30 then (-6089488264 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (-1953823136 : Int) else default) else (if code == 32 then (6324898711 : Int) else default)) else (if code < 34 then (if code == 33 then (36777062 : Int) else default) else (if code == 34 then (6288121649 : Int) else default)))))

private def g15_33 (code : Nat) : Int :=
  if code < 15 then (if code < 10 then (if code < 6 then (if code < 5 then (if code == 2 then (-183885310 : Int) else default) else (if code == 5 then (294216496 : Int) else default)) else (if code < 7 then (if code == 6 then (183885310 : Int) else default) else (if code == 7 then (-294216496 : Int) else default))) else (if code < 12 then (if code < 11 then (if code == 10 then (-147108248 : Int) else default) else (if code == 11 then (-73554124 : Int) else default)) else (if code < 14 then (if code == 12 then (147108248 : Int) else default) else (if code == 14 then (-183885310 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code < 16 then (if code == 15 then (73554124 : Int) else default) else (if code == 16 then (183885310 : Int) else default)) else (if code < 29 then (if code == 28 then (294216496 : Int) else default) else (if code == 29 then (-73554124 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 30 then (-294216496 : Int) else default) else (if code == 32 then (36777062 : Int) else default)) else (if code < 34 then (if code == 33 then (73554124 : Int) else default) else (if code == 34 then (-36777062 : Int) else default))))

private def g15_34 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then (2254811340 : Int) else default) else (if code < 2 then (if code == 1 then (-114644976 : Int) else default) else (if code == 2 then (-590644937 : Int) else default))) else (if code < 4 then (if code == 3 then (-114644976 : Int) else default) else (if code < 5 then (if code == 4 then (-592671048 : Int) else default) else (if code == 5 then (-1626607898 : Int) else default)))) else (if code < 9 then (if code < 7 then (if code == 6 then (-774530247 : Int) else default) else (if code < 8 then (if code == 7 then (-1332391402 : Int) else default) else (if code == 8 then (1270902700 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (741902670 : Int) else default) else (if code == 10 then (-1747405744 : Int) else default)) else (if code < 12 then (if code == 11 then (-1632923990 : Int) else default) else (if code == 12 then (-1894513992 : Int) else default))))) else (if code < 28 then (if code < 16 then (if code < 14 then (if code == 13 then (1965885800 : Int) else default) else (if code < 15 then (if code == 14 then (2154858243 : Int) else default) else (if code == 15 then (-1706478114 : Int) else default))) else (if code < 17 then (if code == 16 then (1970972933 : Int) else default) else (if code < 27 then (if code == 17 then (-235622836 : Int) else default) else (if code == 27 then (-1513305936 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code == 28 then (-6089488264 : Int) else default) else (if code < 30 then (if code == 29 then (36777062 : Int) else default) else (if code == 30 then (-5795271768 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (-1953823136 : Int) else default) else (if code == 32 then (6288121649 : Int) else default)) else (if code < 34 then (if code == 33 then (-36777062 : Int) else default) else (if code == 34 then (6324898711 : Int) else default)))))

private def pair15 (x y : Nat) : Int := match x with
  | 0 => g15_0 y
  | 1 => g15_1 y
  | 2 => g15_2 y
  | 3 => g15_3 y
  | 4 => g15_4 y
  | 5 => g15_5 y
  | 6 => g15_6 y
  | 7 => g15_7 y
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
  | 29 => g15_29 y
  | 30 => g15_30 y
  | 31 => g15_31 y
  | 32 => g15_32 y
  | 33 => g15_33 y
  | 34 => g15_34 y
  | _ => 0

private def g16_0 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 2 then (if code < 1 then (if code == 0 then (3376327627 : Int) else default) else (if code == 1 then (1019368453 : Int) else default)) else (if code < 6 then (if code == 2 then (382923917 : Int) else default) else (if code == 6 then (-3948070514 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 8 then (1909333608 : Int) else default) else (if code == 10 then (-3570432574 : Int) else default)) else (if code < 13 then (if code == 11 then (701146185 : Int) else default) else (if code == 13 then (-188818970 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (-64701649 : Int) else default) else (if code == 15 then (4972724944 : Int) else default)) else (if code < 27 then (if code == 17 then (-830549483 : Int) else default) else (if code == 27 then (-4649216699 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (4012772163 : Int) else default) else (if code == 30 then (2545778144 : Int) else default)) else (if code < 32 then (if code == 31 then (-253520619 : Int) else default) else (if code < 33 then (if code == 32 then (-318222268 : Int) else default) else (if code == 33 then (701146185 : Int) else default)))))

private def g16_1 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 2 then (if code < 1 then (if code == 0 then (1019368453 : Int) else default) else (if code == 1 then (368031975 : Int) else default)) else (if code < 6 then (if code == 2 then (44637802 : Int) else default) else (if code == 6 then (-1487202417 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 8 then (860660493 : Int) else default) else (if code == 10 then (-1462225288 : Int) else default)) else (if code < 12 then (if code == 11 then (233715395 : Int) else default) else (if code < 13 then (if code == 12 then (54761013 : Int) else default) else (if code == 13 then (124413968 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (-129365274 : Int) else default) else (if code == 15 then (1929656078 : Int) else default)) else (if code < 27 then (if code == 17 then (-437684930 : Int) else default) else (if code == 27 then (-1666156799 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (1616567691 : Int) else default) else (if code == 30 then (855488588 : Int) else default)) else (if code < 32 then (if code == 31 then (-333517384 : Int) else default) else (if code < 33 then (if code == 32 then (-24794554 : Int) else default) else (if code == 33 then (178954382 : Int) else default)))))

private def g16_2 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 2 then (if code < 1 then (if code == 0 then (382923917 : Int) else default) else (if code == 1 then (44637802 : Int) else default)) else (if code < 6 then (if code == 2 then (532315014 : Int) else default) else (if code == 6 then (935667928 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 8 then (-1243987584 : Int) else default) else (if code == 10 then (-1123315400 : Int) else default)) else (if code < 12 then (if code == 11 then (233715395 : Int) else default) else (if code < 13 then (if code == 12 then (-109522026 : Int) else default) else (if code == 13 then (755686599 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (-283304503 : Int) else default) else (if code == 15 then (1590746190 : Int) else default)) else (if code < 27 then (if code == 17 then (-909846427 : Int) else default) else (if code == 27 then (592430507 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (-652363425 : Int) else default) else (if code == 30 then (-1074532640 : Int) else default)) else (if code < 32 then (if code == 31 then (1129514252 : Int) else default) else (if code < 33 then (if code == 32 then (-29966459 : Int) else default) else (if code == 33 then (343237421 : Int) else default)))))

private def g16_6 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 2 then (if code < 1 then (if code == 0 then (-3948070514 : Int) else default) else (if code == 1 then (-1487202417 : Int) else default)) else (if code < 6 then (if code == 2 then (935667928 : Int) else default) else (if code == 6 then (8709707505 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 8 then (-6501956853 : Int) else default) else (if code == 10 then (3065004032 : Int) else default)) else (if code < 12 then (if code == 11 then (-467430790 : Int) else default) else (if code < 13 then (if code == 12 then (-383327091 : Int) else default) else (if code == 13 then (1864034009 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (-422131191 : Int) else default) else (if code == 15 then (-3999865612 : Int) else default)) else (if code < 27 then (if code == 17 then (-760158683 : Int) else default) else (if code == 27 then (8793811204 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (-8287576314 : Int) else default) else (if code == 30 then (-6624864652 : Int) else default)) else (if code < 32 then (if code == 31 then (3741865364 : Int) else default) else (if code < 33 then (if code == 32 then (253117445 : Int) else default) else (if code == 33 then (-84103699 : Int) else default)))))

private def g16_8 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 2 then (if code < 1 then (if code == 0 then (1909333608 : Int) else default) else (if code == 1 then (860660493 : Int) else default)) else (if code < 6 then (if code == 2 then (-1243987584 : Int) else default) else (if code == 6 then (-6501956853 : Int) else default))) else (if code < 12 then (if code < 10 then (if code == 8 then (5547290049 : Int) else default) else (if code == 10 then (-578641560 : Int) else default)) else (if code < 13 then (if code == 12 then (383327091 : Int) else default) else (if code == 13 then (-2003339919 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (571339713 : Int) else default) else (if code == 15 then (578641560 : Int) else default)) else (if code < 27 then (if code == 17 then (1526006517 : Int) else default) else (if code == 27 then (-6118629762 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (5930617140 : Int) else default) else (if code == 30 then (5351975580 : Int) else default)) else (if code < 32 then (if code == 31 then (-3731962752 : Int) else default) else (if code < 33 then (if code == 32 then (-94006311 : Int) else default) else (if code == 33 then (-383327091 : Int) else default)))))

private def g16_10 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 2 then (if code < 1 then (if code == 0 then (-3570432574 : Int) else default) else (if code == 1 then (-1462225288 : Int) else default)) else (if code < 6 then (if code == 2 then (-1123315400 : Int) else default) else (if code == 6 then (3065004032 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 8 then (-578641560 : Int) else default) else (if code == 10 then (9608152696 : Int) else default)) else (if code < 12 then (if code == 11 then (-1402292370 : Int) else default) else (if code < 13 then (if code == 12 then (-219044052 : Int) else default) else (if code == 13 then (-3819184462 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (1939558690 : Int) else default) else (if code == 15 then (-12412737436 : Int) else default)) else (if code < 27 then (if code == 17 then (5062365698 : Int) else default) else (if code == 27 then (4248252350 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (-5004562722 : Int) else default) else (if code == 30 then (396712864 : Int) else default)) else (if code < 32 then (if code == 31 then (-565361460 : Int) else default) else (if code < 33 then (if code == 32 then (-378155186 : Int) else default) else (if code == 33 then (-1183248318 : Int) else default)))))

private def g16_11 (code : Nat) : Int :=
  if code < 14 then (if code < 6 then (if code < 1 then (if code == 0 then (701146185 : Int) else default) else (if code < 2 then (if code == 1 then (233715395 : Int) else default) else (if code == 2 then (233715395 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 6 then (-467430790 : Int) else default) else (if code == 10 then (-1402292370 : Int) else default)) else (if code < 13 then (if code == 11 then (233715395 : Int) else default) else (if code == 13 then (467430790 : Int) else default)))) else (if code < 27 then (if code < 15 then (if code == 14 then (-233715395 : Int) else default) else (if code < 17 then (if code == 15 then (1869723160 : Int) else default) else (if code == 17 then (-701146185 : Int) else default))) else (if code < 31 then (if code < 28 then (if code == 27 then (-701146185 : Int) else default) else (if code == 28 then (701146185 : Int) else default)) else (if code < 33 then (if code == 31 then (233715395 : Int) else default) else (if code == 33 then (233715395 : Int) else default))))

private def g16_12 (code : Nat) : Int :=
  if code < 15 then (if code < 10 then (if code < 6 then (if code < 2 then (if code == 1 then (54761013 : Int) else default) else (if code == 2 then (-109522026 : Int) else default)) else (if code < 8 then (if code == 6 then (-383327091 : Int) else default) else (if code == 8 then (383327091 : Int) else default))) else (if code < 13 then (if code < 12 then (if code == 10 then (-219044052 : Int) else default) else (if code == 12 then (54761013 : Int) else default)) else (if code < 14 then (if code == 13 then (54761013 : Int) else default) else (if code == 14 then (-54761013 : Int) else default)))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (219044052 : Int) else default) else (if code == 17 then (-54761013 : Int) else default)) else (if code < 28 then (if code == 27 then (-328566078 : Int) else default) else (if code == 28 then (438088104 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (219044052 : Int) else default) else (if code == 31 then (-328566078 : Int) else default)) else (if code < 33 then (if code == 32 then (54761013 : Int) else default) else (if code == 33 then (-54761013 : Int) else default))))

private def g16_13 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 2 then (if code < 1 then (if code == 0 then (-188818970 : Int) else default) else (if code == 1 then (124413968 : Int) else default)) else (if code < 6 then (if code == 2 then (755686599 : Int) else default) else (if code == 6 then (1864034009 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 8 then (-2003339919 : Int) else default) else (if code == 10 then (-3819184462 : Int) else default)) else (if code < 12 then (if code == 11 then (467430790 : Int) else default) else (if code < 13 then (if code == 12 then (54761013 : Int) else default) else (if code == 13 then (2978511768 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (-1317747473 : Int) else default) else (if code == 15 then (4754046042 : Int) else default)) else (if code < 27 then (if code == 17 then (-3048164723 : Int) else default) else (if code == 27 then (1451364232 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (-546286536 : Int) else default) else (if code == 30 then (-2963178628 : Int) else default)) else (if code < 32 then (if code == 31 then (1332198217 : Int) else default) else (if code < 33 then (if code == 32 then (452538848 : Int) else default) else (if code == 33 then (412669777 : Int) else default)))))

private def g16_14 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 2 then (if code < 1 then (if code == 0 then (-64701649 : Int) else default) else (if code == 1 then (-129365274 : Int) else default)) else (if code < 6 then (if code == 2 then (-283304503 : Int) else default) else (if code == 6 then (-422131191 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 8 then (571339713 : Int) else default) else (if code == 10 then (1939558690 : Int) else default)) else (if code < 12 then (if code == 11 then (-233715395 : Int) else default) else (if code < 13 then (if code == 12 then (-54761013 : Int) else default) else (if code == 13 then (-1317747473 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (606698676 : Int) else default) else (if code == 15 then (-2406989480 : Int) else default)) else (if code < 27 then (if code == 17 then (1392351734 : Int) else default) else (if code == 27 then (-243176809 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (-184567485 : Int) else default) else (if code == 30 then (1053845020 : Int) else default)) else (if code < 32 then (if code == 31 then (-382482719 : Int) else default) else (if code < 33 then (if code == 32 then (-213872147 : Int) else default) else (if code == 33 then (-178954382 : Int) else default)))))

private def g16_15 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 2 then (if code < 1 then (if code == 0 then (4972724944 : Int) else default) else (if code == 1 then (1929656078 : Int) else default)) else (if code < 6 then (if code == 2 then (1590746190 : Int) else default) else (if code == 6 then (-3999865612 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 8 then (578641560 : Int) else default) else (if code == 10 then (-12412737436 : Int) else default)) else (if code < 12 then (if code == 11 then (1869723160 : Int) else default) else (if code < 13 then (if code == 12 then (219044052 : Int) else default) else (if code == 13 then (4754046042 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (-2406989480 : Int) else default) else (if code == 15 then (16152183756 : Int) else default)) else (if code < 27 then (if code == 17 then (-6464658068 : Int) else default) else (if code == 27 then (-5650544720 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (6406855092 : Int) else default) else (if code == 30 then (-396712864 : Int) else default)) else (if code < 32 then (if code == 31 then (1032792250 : Int) else default) else (if code < 33 then (if code == 32 then (378155186 : Int) else default) else (if code == 33 then (1650679108 : Int) else default)))))

private def g16_17 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 2 then (if code < 1 then (if code == 0 then (-830549483 : Int) else default) else (if code == 1 then (-437684930 : Int) else default)) else (if code < 6 then (if code == 2 then (-909846427 : Int) else default) else (if code == 6 then (-760158683 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 8 then (1526006517 : Int) else default) else (if code == 10 then (5062365698 : Int) else default)) else (if code < 12 then (if code == 11 then (-701146185 : Int) else default) else (if code < 13 then (if code == 12 then (-54761013 : Int) else default) else (if code == 13 then (-3048164723 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (1392351734 : Int) else default) else (if code == 15 then (-6464658068 : Int) else default)) else (if code < 27 then (if code == 17 then (3431088640 : Int) else default) else (if code == 27 then (-113773511 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (-632193051 : Int) else default) else (if code == 30 then (2326734092 : Int) else default)) else (if code < 32 then (if code == 31 then (-1327246911 : Int) else default) else (if code < 33 then (if code == 32 then (-372983281 : Int) else default) else (if code == 33 then (-646385172 : Int) else default)))))

private def g16_27 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 2 then (if code < 1 then (if code == 0 then (-4649216699 : Int) else default) else (if code == 1 then (-1666156799 : Int) else default)) else (if code < 6 then (if code == 2 then (592430507 : Int) else default) else (if code == 6 then (8793811204 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 8 then (-6118629762 : Int) else default) else (if code == 10 then (4248252350 : Int) else default)) else (if code < 12 then (if code == 11 then (-701146185 : Int) else default) else (if code < 13 then (if code == 12 then (-328566078 : Int) else default) else (if code == 13 then (1451364232 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (-243176809 : Int) else default) else (if code == 15 then (-5650544720 : Int) else default)) else (if code < 27 then (if code == 17 then (-113773511 : Int) else default) else (if code == 27 then (9166391311 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (-8550634395 : Int) else default) else (if code == 30 then (-6405820600 : Int) else default)) else (if code < 32 then (if code == 31 then (3179583891 : Int) else default) else (if code < 33 then (if code == 32 then (307878458 : Int) else default) else (if code == 33 then (-372580107 : Int) else default)))))

private def g16_28 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 2 then (if code < 1 then (if code == 0 then (4012772163 : Int) else default) else (if code == 1 then (1616567691 : Int) else default)) else (if code < 6 then (if code == 2 then (-652363425 : Int) else default) else (if code == 6 then (-8287576314 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 8 then (5930617140 : Int) else default) else (if code == 10 then (-5004562722 : Int) else default)) else (if code < 12 then (if code == 11 then (701146185 : Int) else default) else (if code < 13 then (if code == 12 then (438088104 : Int) else default) else (if code == 13 then (-546286536 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (-184567485 : Int) else default) else (if code == 15 then (6406855092 : Int) else default)) else (if code < 27 then (if code == 17 then (-632193051 : Int) else default) else (if code == 27 then (-8550634395 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (8472143799 : Int) else default) else (if code == 30 then (5571019632 : Int) else default)) else (if code < 32 then (if code == 31 then (-3359382645 : Int) else default) else (if code < 33 then (if code == 32 then (-39245298 : Int) else default) else (if code == 33 then (263058081 : Int) else default)))))

private def g16_30 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 2 then (if code < 1 then (if code == 0 then (2545778144 : Int) else default) else (if code == 1 then (855488588 : Int) else default)) else (if code < 6 then (if code == 2 then (-1074532640 : Int) else default) else (if code == 6 then (-6624864652 : Int) else default))) else (if code < 12 then (if code < 10 then (if code == 8 then (5351975580 : Int) else default) else (if code == 10 then (396712864 : Int) else default)) else (if code < 13 then (if code == 12 then (219044052 : Int) else default) else (if code == 13 then (-2963178628 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (1053845020 : Int) else default) else (if code == 15 then (-396712864 : Int) else default)) else (if code < 27 then (if code == 17 then (2326734092 : Int) else default) else (if code == 27 then (-6405820600 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (5571019632 : Int) else default) else (if code == 30 then (5967732496 : Int) else default)) else (if code < 32 then (if code == 31 then (-3223597920 : Int) else default) else (if code < 33 then (if code == 32 then (-417400484 : Int) else default) else (if code == 33 then (-219044052 : Int) else default)))))

private def g16_31 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 2 then (if code < 1 then (if code == 0 then (-253520619 : Int) else default) else (if code == 1 then (-333517384 : Int) else default)) else (if code < 6 then (if code == 2 then (1129514252 : Int) else default) else (if code == 6 then (3741865364 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 8 then (-3731962752 : Int) else default) else (if code == 10 then (-565361460 : Int) else default)) else (if code < 12 then (if code == 11 then (233715395 : Int) else default) else (if code < 13 then (if code == 12 then (-328566078 : Int) else default) else (if code == 13 then (1332198217 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (-382482719 : Int) else default) else (if code == 15 then (1032792250 : Int) else default)) else (if code < 27 then (if code == 17 then (-1327246911 : Int) else default) else (if code == 27 then (3179583891 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (-3359382645 : Int) else default) else (if code == 30 then (-3223597920 : Int) else default)) else (if code < 32 then (if code == 31 then (2921111966 : Int) else default) else (if code < 33 then (if code == 32 then (-89899377 : Int) else default) else (if code == 33 then (562281473 : Int) else default)))))

private def g16_32 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 2 then (if code < 1 then (if code == 0 then (-318222268 : Int) else default) else (if code == 1 then (-24794554 : Int) else default)) else (if code < 6 then (if code == 2 then (-29966459 : Int) else default) else (if code == 6 then (253117445 : Int) else default))) else (if code < 12 then (if code < 10 then (if code == 8 then (-94006311 : Int) else default) else (if code == 10 then (-378155186 : Int) else default)) else (if code < 13 then (if code == 12 then (54761013 : Int) else default) else (if code == 13 then (452538848 : Int) else default)))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (-213872147 : Int) else default) else (if code == 15 then (378155186 : Int) else default)) else (if code < 27 then (if code == 17 then (-372983281 : Int) else default) else (if code == 27 then (307878458 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (-39245298 : Int) else default) else (if code == 30 then (-417400484 : Int) else default)) else (if code < 32 then (if code == 31 then (-89899377 : Int) else default) else (if code < 33 then (if code == 32 then (134316580 : Int) else default) else (if code == 33 then (-54761013 : Int) else default)))))

private def g16_33 (code : Nat) : Int :=
  if code < 14 then (if code < 8 then (if code < 2 then (if code < 1 then (if code == 0 then (701146185 : Int) else default) else (if code == 1 then (178954382 : Int) else default)) else (if code < 6 then (if code == 2 then (343237421 : Int) else default) else (if code == 6 then (-84103699 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 8 then (-383327091 : Int) else default) else (if code == 10 then (-1183248318 : Int) else default)) else (if code < 12 then (if code == 11 then (233715395 : Int) else default) else (if code < 13 then (if code == 12 then (-54761013 : Int) else default) else (if code == 13 then (412669777 : Int) else default))))) else (if code < 28 then (if code < 17 then (if code < 15 then (if code == 14 then (-178954382 : Int) else default) else (if code == 15 then (1650679108 : Int) else default)) else (if code < 27 then (if code == 17 then (-646385172 : Int) else default) else (if code == 27 then (-372580107 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 28 then (263058081 : Int) else default) else (if code == 30 then (-219044052 : Int) else default)) else (if code < 32 then (if code == 31 then (562281473 : Int) else default) else (if code < 33 then (if code == 32 then (-54761013 : Int) else default) else (if code == 33 then (288476408 : Int) else default)))))

private def pair16 (x y : Nat) : Int := match x with
  | 0 => g16_0 y
  | 1 => g16_1 y
  | 2 => g16_2 y
  | 6 => g16_6 y
  | 8 => g16_8 y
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
  if code < 16 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (6731139537 : Int) else default) else (if code == 1 then (3756732055 : Int) else default)) else (if code < 4 then (if code == 3 then (-1687547620 : Int) else default) else (if code < 6 then (if code == 4 then (-202036581 : Int) else default) else (if code == 6 then (-4297400125 : Int) else default)))) else (if code < 12 then (if code < 9 then (if code == 7 then (-2203339797 : Int) else default) else (if code < 11 then (if code == 9 then (-2747928316 : Int) else default) else (if code == 11 then (364886247 : Int) else default))) else (if code < 14 then (if code == 12 then (3493853323 : Int) else default) else (if code < 15 then (if code == 14 then (6347533617 : Int) else default) else (if code == 15 then (4900166479 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (1131941456 : Int) else default) else (if code == 17 then (-11534448934 : Int) else default)) else (if code < 28 then (if code == 27 then (1223290385 : Int) else default) else (if code < 29 then (if code == 28 then (996445820 : Int) else default) else (if code == 29 then (3264957271 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (518710280 : Int) else default) else (if code < 32 then (if code == 31 then (-3883969623 : Int) else default) else (if code == 32 then (-2684210094 : Int) else default))) else (if code < 34 then (if code == 33 then (-158318283 : Int) else default) else (if code < 35 then (if code == 34 then (2490489709 : Int) else default) else (if code == 35 then (140428093 : Int) else default)))))

private def g21_1 (code : Nat) : Int :=
  if code < 16 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (3756732055 : Int) else default) else (if code == 1 then (3760646792 : Int) else default)) else (if code < 4 then (if code == 3 then (-1159178476 : Int) else default) else (if code < 6 then (if code == 4 then (-51427070 : Int) else default) else (if code == 6 then (-1816108187 : Int) else default)))) else (if code < 12 then (if code < 9 then (if code == 7 then (-1820171968 : Int) else default) else (if code < 11 then (if code == 9 then (-2260528234 : Int) else default) else (if code == 11 then (34912161 : Int) else default))) else (if code < 14 then (if code == 12 then (2954942369 : Int) else default) else (if code < 15 then (if code == 14 then (3450248594 : Int) else default) else (if code == 15 then (3615039104 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (425732318 : Int) else default) else (if code == 17 then (-6103081373 : Int) else default)) else (if code < 28 then (if code == 27 then (1110914326 : Int) else default) else (if code < 29 then (if code == 28 then (811729763 : Int) else default) else (if code == 29 then (1705383322 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (1032043864 : Int) else default) else (if code < 32 then (if code == 31 then (-1863920111 : Int) else default) else (if code == 32 then (-1782404181 : Int) else default))) else (if code < 34 then (if code == 33 then (-301439803 : Int) else default) else (if code < 35 then (if code == 34 then (1377166513 : Int) else default) else (if code == 35 then (426671133 : Int) else default)))))

private def g21_3 (code : Nat) : Int :=
  if code < 16 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-1687547620 : Int) else default) else (if code == 1 then (-1159178476 : Int) else default)) else (if code < 4 then (if code == 3 then (457672590 : Int) else default) else (if code < 6 then (if code == 4 then (33570592 : Int) else default) else (if code == 6 then (1067063058 : Int) else default)))) else (if code < 12 then (if code < 9 then (if code == 7 then (571812540 : Int) else default) else (if code < 11 then (if code == 9 then (739065308 : Int) else default) else (if code == 11 then (-118126066 : Int) else default))) else (if code < 14 then (if code == 12 then (-983022896 : Int) else default) else (if code < 15 then (if code == 14 then (-1625426204 : Int) else default) else (if code == 15 then (-1340004930 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (-209831958 : Int) else default) else (if code == 17 then (2906307336 : Int) else default)) else (if code < 28 then (if code == 27 then (-352416946 : Int) else default) else (if code < 29 then (if code == 28 then (-273623916 : Int) else default) else (if code == 29 then (-810213828 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (-284178764 : Int) else default) else (if code < 32 then (if code == 31 then (966372502 : Int) else default) else (if code == 32 then (750302200 : Int) else default))) else (if code < 34 then (if code == 33 then (68235468 : Int) else default) else (if code < 35 then (if code == 34 then (-646286352 : Int) else default) else (if code == 35 then (-86125658 : Int) else default)))))

private def g21_4 (code : Nat) : Int :=
  if code < 16 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-202036581 : Int) else default) else (if code == 1 then (-51427070 : Int) else default)) else (if code < 4 then (if code == 3 then (33570592 : Int) else default) else (if code < 6 then (if code == 4 then (46988658 : Int) else default) else (if code == 6 then (37572573 : Int) else default)))) else (if code < 12 then (if code < 9 then (if code == 7 then (134163776 : Int) else default) else (if code < 11 then (if code == 9 then (193529454 : Int) else default) else (if code == 11 then (184126175 : Int) else default))) else (if code < 14 then (if code == 12 then (-66528845 : Int) else default) else (if code < 15 then (if code == 14 then (-123183264 : Int) else default) else (if code == 15 then (-61617906 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (-231519622 : Int) else default) else (if code == 17 then (92302711 : Int) else default)) else (if code < 28 then (if code == 27 then (-174513652 : Int) else default) else (if code < 29 then (if code == 28 then (81041195 : Int) else default) else (if code == 29 then (-95102928 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (232613906 : Int) else default) else (if code < 32 then (if code == 31 then (-22941631 : Int) else default) else (if code == 32 then (-59740143 : Int) else default))) else (if code < 34 then (if code == 33 then (7282449 : Int) else default) else (if code < 35 then (if code == 34 then (43105959 : Int) else default) else (if code == 35 then (10607741 : Int) else default)))))

private def g21_6 (code : Nat) : Int :=
  if code < 16 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-4297400125 : Int) else default) else (if code == 1 then (-1816108187 : Int) else default)) else (if code < 4 then (if code == 3 then (1067063058 : Int) else default) else (if code < 6 then (if code == 4 then (37572573 : Int) else default) else (if code == 6 then (3694238815 : Int) else default)))) else (if code < 12 then (if code < 9 then (if code == 7 then (530490553 : Int) else default) else (if code < 11 then (if code == 9 then (912676128 : Int) else default) else (if code == 11 then (-869340489 : Int) else default))) else (if code < 14 then (if code == 12 then (-1628369611 : Int) else default) else (if code < 15 then (if code == 14 then (-4612185533 : Int) else default) else (if code == 15 then (-2856023569 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (-125120462 : Int) else default) else (if code == 17 then (8208646814 : Int) else default)) else (if code < 28 then (if code == 27 then (-375670091 : Int) else default) else (if code < 29 then (if code == 28 then (-576502688 : Int) else default) else (if code == 29 then (-2186768243 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (-873181252 : Int) else default) else (if code < 32 then (if code == 31 then (3023865197 : Int) else default) else (if code == 32 then (2155272542 : Int) else default))) else (if code < 34 then (if code == 33 then (25172639 : Int) else default) else (if code < 35 then (if code == 34 then (-1919163725 : Int) else default) else (if code == 35 then (-25172639 : Int) else default)))))

private def g21_7 (code : Nat) : Int :=
  if code < 16 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-2203339797 : Int) else default) else (if code == 1 then (-1820171968 : Int) else default)) else (if code < 4 then (if code == 3 then (571812540 : Int) else default) else (if code < 6 then (if code == 4 then (134163776 : Int) else default) else (if code == 6 then (530490553 : Int) else default)))) else (if code < 12 then (if code < 9 then (if code == 7 then (1587683318 : Int) else default) else (if code < 11 then (if code == 9 then (1644126262 : Int) else default) else (if code == 11 then (324184255 : Int) else default))) else (if code < 14 then (if code == 12 then (-1775190193 : Int) else default) else (if code < 15 then (if code == 14 then (-1555185922 : Int) else default) else (if code == 15 then (-1896203912 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (-864367090 : Int) else default) else (if code == 17 then (3223546133 : Int) else default)) else (if code < 28 then (if code == 27 then (-679885926 : Int) else default) else (if code < 29 then (if code == 28 then (-444866095 : Int) else default) else (if code == 29 then (-994197006 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (259015834 : Int) else default) else (if code < 32 then (if code == 31 then (888623577 : Int) else default) else (if code == 32 then (491586795 : Int) else default))) else (if code < 34 then (if code == 33 then (107973005 : Int) else default) else (if code < 35 then (if code == 34 then (-618466601 : Int) else default) else (if code == 35 then (-90082815 : Int) else default)))))

private def g21_9 (code : Nat) : Int :=
  if code < 16 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-2747928316 : Int) else default) else (if code == 1 then (-2260528234 : Int) else default)) else (if code < 4 then (if code == 3 then (739065308 : Int) else default) else (if code < 6 then (if code == 4 then (193529454 : Int) else default) else (if code == 6 then (912676128 : Int) else default)))) else (if code < 12 then (if code < 9 then (if code == 7 then (1644126262 : Int) else default) else (if code < 11 then (if code == 9 then (2105040000 : Int) else default) else (if code == 11 then (658344692 : Int) else default))) else (if code < 14 then (if code == 12 then (-1939870272 : Int) else default) else (if code < 15 then (if code == 14 then (-2155929290 : Int) else default) else (if code == 15 then (-2182569014 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (-1226220996 : Int) else default) else (if code == 17 then (3530572874 : Int) else default)) else (if code < 28 then (if code == 27 then (-1308242154 : Int) else default) else (if code < 29 then (if code == 28 then (-135233486 : Int) else default) else (if code == 29 then (-1242883454 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (454448272 : Int) else default) else (if code < 32 then (if code == 31 then (809759148 : Int) else default) else (if code == 32 then (618488526 : Int) else default))) else (if code < 34 then (if code == 33 then (201381112 : Int) else default) else (if code < 35 then (if code == 34 then (-510711756 : Int) else default) else (if code == 35 then (-201381112 : Int) else default)))))

private def g21_11 (code : Nat) : Int :=
  if code < 16 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (364886247 : Int) else default) else (if code == 1 then (34912161 : Int) else default)) else (if code < 4 then (if code == 3 then (-118126066 : Int) else default) else (if code < 6 then (if code == 4 then (184126175 : Int) else default) else (if code == 6 then (-869340489 : Int) else default)))) else (if code < 12 then (if code < 9 then (if code == 7 then (324184255 : Int) else default) else (if code < 11 then (if code == 9 then (658344692 : Int) else default) else (if code == 11 then (1192310105 : Int) else default))) else (if code < 14 then (if code == 12 then (143723363 : Int) else default) else (if code < 15 then (if code == 14 then (695977779 : Int) else default) else (if code == 15 then (436135055 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (-884653854 : Int) else default) else (if code == 17 then (-2245150620 : Int) else default)) else (if code < 28 then (if code == 27 then (-841279979 : Int) else default) else (if code < 29 then (if code == 28 then (568737902 : Int) else default) else (if code == 29 then (258874257 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (1061144058 : Int) else default) else (if code < 32 then (if code == 31 then (-1132541439 : Int) else default) else (if code == 32 then (-747745422 : Int) else default))) else (if code < 34 then (if code == 33 then (90082815 : Int) else default) else (if code < 35 then (if code == 34 then (843708241 : Int) else default) else (if code == 35 then (-54302435 : Int) else default)))))

private def g21_12 (code : Nat) : Int :=
  if code < 16 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (3493853323 : Int) else default) else (if code == 1 then (2954942369 : Int) else default)) else (if code < 4 then (if code == 3 then (-983022896 : Int) else default) else (if code < 6 then (if code == 4 then (-66528845 : Int) else default) else (if code == 6 then (-1628369611 : Int) else default)))) else (if code < 12 then (if code < 9 then (if code == 7 then (-1775190193 : Int) else default) else (if code < 11 then (if code == 9 then (-1939870272 : Int) else default) else (if code == 11 then (143723363 : Int) else default))) else (if code < 14 then (if code == 12 then (2600134635 : Int) else default) else (if code < 15 then (if code == 14 then (3039766339 : Int) else default) else (if code == 15 then (3161691669 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (497596128 : Int) else default) else (if code == 17 then (-5923431024 : Int) else default)) else (if code < 28 then (if code == 27 then (704394923 : Int) else default) else (if code < 29 then (if code == 28 then (879198534 : Int) else default) else (if code == 29 then (1610133857 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (654467902 : Int) else default) else (if code < 32 then (if code == 31 then (-1906456861 : Int) else default) else (if code == 32 then (-1475453242 : Int) else default))) else (if code < 34 then (if code == 33 then (-179533765 : Int) else default) else (if code < 35 then (if code == 34 then (1358317809 : Int) else default) else (if code == 35 then (233204335 : Int) else default)))))

private def g21_14 (code : Nat) : Int :=
  if code < 16 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (6347533617 : Int) else default) else (if code == 1 then (3450248594 : Int) else default)) else (if code < 4 then (if code == 3 then (-1625426204 : Int) else default) else (if code < 6 then (if code == 4 then (-123183264 : Int) else default) else (if code == 6 then (-4612185533 : Int) else default)))) else (if code < 12 then (if code < 9 then (if code == 7 then (-1555185922 : Int) else default) else (if code < 11 then (if code == 9 then (-2155929290 : Int) else default) else (if code == 11 then (695977779 : Int) else default))) else (if code < 14 then (if code == 12 then (3039766339 : Int) else default) else (if code < 15 then (if code == 14 then (6370182784 : Int) else default) else (if code == 15 then (4583858442 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (633634446 : Int) else default) else (if code == 17 then (-11314640441 : Int) else default)) else (if code < 28 then (if code == 27 then (1000197708 : Int) else default) else (if code < 29 then (if code == 28 then (911743419 : Int) else default) else (if code == 29 then (3123508908 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (985572364 : Int) else default) else (if code < 32 then (if code == 31 then (-3939892421 : Int) else default) else (if code == 32 then (-2887845029 : Int) else default))) else (if code < 34 then (if code == 33 then (-143753385 : Int) else default) else (if code < 35 then (if code == 34 then (2537918975 : Int) else default) else (if code == 35 then (161643575 : Int) else default)))))

private def g21_15 (code : Nat) : Int :=
  if code < 16 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (4900166479 : Int) else default) else (if code == 1 then (3615039104 : Int) else default)) else (if code < 4 then (if code == 3 then (-1340004930 : Int) else default) else (if code < 6 then (if code == 4 then (-61617906 : Int) else default) else (if code == 6 then (-2856023569 : Int) else default)))) else (if code < 12 then (if code < 9 then (if code == 7 then (-1896203912 : Int) else default) else (if code < 11 then (if code == 9 then (-2182569014 : Int) else default) else (if code == 11 then (436135055 : Int) else default))) else (if code < 14 then (if code == 12 then (3161691669 : Int) else default) else (if code < 15 then (if code == 14 then (4583858442 : Int) else default) else (if code == 15 then (4198215390 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (381628924 : Int) else default) else (if code == 17 then (-8616493501 : Int) else default)) else (if code < 28 then (if code == 27 then (744938812 : Int) else default) else (if code < 29 then (if code == 28 then (1184288975 : Int) else default) else (if code == 29 then (2298644810 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (1146286060 : Int) else default) else (if code < 32 then (if code == 31 then (-2923174641 : Int) else default) else (if code == 32 then (-2302543389 : Int) else default))) else (if code < 34 then (if code == 33 then (-197423955 : Int) else default) else (if code < 35 then (if code == 34 then (2013752733 : Int) else default) else (if code == 35 then (268984715 : Int) else default)))))

private def g21_16 (code : Nat) : Int :=
  if code < 16 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (1131941456 : Int) else default) else (if code == 1 then (425732318 : Int) else default)) else (if code < 4 then (if code == 3 then (-209831958 : Int) else default) else (if code < 6 then (if code == 4 then (-231519622 : Int) else default) else (if code == 6 then (-125120462 : Int) else default)))) else (if code < 12 then (if code < 9 then (if code == 7 then (-864367090 : Int) else default) else (if code < 11 then (if code == 9 then (-1226220996 : Int) else default) else (if code == 11 then (-884653854 : Int) else default))) else (if code < 14 then (if code == 12 then (497596128 : Int) else default) else (if code < 15 then (if code == 14 then (633634446 : Int) else default) else (if code == 15 then (381628924 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (1374192838 : Int) else default) else (if code == 17 then (-624265538 : Int) else default)) else (if code < 28 then (if code == 27 then (1060640480 : Int) else default) else (if code < 29 then (if code == 28 then (-491142494 : Int) else default) else (if code == 29 then (539168810 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (-1346051540 : Int) else default) else (if code < 32 then (if code == 31 then (156613354 : Int) else default) else (if code == 32 then (383118290 : Int) else default))) else (if code < 34 then (if code == 33 then (-61584884 : Int) else default) else (if code < 35 then (if code == 34 then (-242073780 : Int) else default) else (if code == 35 then (-27866066 : Int) else default)))))

private def g21_17 (code : Nat) : Int :=
  if code < 16 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-11534448934 : Int) else default) else (if code == 1 then (-6103081373 : Int) else default)) else (if code < 4 then (if code == 3 then (2906307336 : Int) else default) else (if code < 6 then (if code == 4 then (92302711 : Int) else default) else (if code == 6 then (8208646814 : Int) else default)))) else (if code < 12 then (if code < 9 then (if code == 7 then (3223546133 : Int) else default) else (if code < 11 then (if code == 9 then (3530572874 : Int) else default) else (if code == 11 then (-2245150620 : Int) else default))) else (if code < 14 then (if code == 12 then (-5923431024 : Int) else default) else (if code < 15 then (if code == 14 then (-11314640441 : Int) else default) else (if code == 15 then (-8616493501 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (-624265538 : Int) else default) else (if code == 17 then (22090718005 : Int) else default)) else (if code < 28 then (if code == 27 then (-706528713 : Int) else default) else (if code < 29 then (if code == 28 then (-2501807161 : Int) else default) else (if code == 29 then (-5716922319 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (-2278695286 : Int) else default) else (if code < 32 then (if code == 31 then (8017434628 : Int) else default) else (if code == 32 then (5398031831 : Int) else default))) else (if code < 34 then (if code == 33 then (100690556 : Int) else default) else (if code < 35 then (if code == 34 then (-5309205022 : Int) else default) else (if code == 35 then (-100690556 : Int) else default)))))

private def g21_27 (code : Nat) : Int :=
  if code < 16 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (1223290385 : Int) else default) else (if code == 1 then (1110914326 : Int) else default)) else (if code < 4 then (if code == 3 then (-352416946 : Int) else default) else (if code < 6 then (if code == 4 then (-174513652 : Int) else default) else (if code == 6 then (-375670091 : Int) else default)))) else (if code < 12 then (if code < 9 then (if code == 7 then (-679885926 : Int) else default) else (if code < 11 then (if code == 9 then (-1308242154 : Int) else default) else (if code == 11 then (-841279979 : Int) else default))) else (if code < 14 then (if code == 12 then (704394923 : Int) else default) else (if code < 15 then (if code == 14 then (1000197708 : Int) else default) else (if code == 15 then (744938812 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (1060640480 : Int) else default) else (if code == 17 then (-706528713 : Int) else default)) else (if code < 28 then (if code == 27 then (1313765586 : Int) else default) else (if code < 29 then (if code == 28 then (-514724317 : Int) else default) else (if code == 29 then (553134416 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (-734427352 : Int) else default) else (if code < 32 then (if code == 31 then (176208473 : Int) else default) else (if code == 32 then (-17729713 : Int) else default))) else (if code < 34 then (if code == 33 then (-176208473 : Int) else default) else (if code < 35 then (if code == 34 then (-199022649 : Int) else default) else (if code == 35 then (176208473 : Int) else default)))))

private def g21_28 (code : Nat) : Int :=
  if code < 16 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (996445820 : Int) else default) else (if code == 1 then (811729763 : Int) else default)) else (if code < 4 then (if code == 3 then (-273623916 : Int) else default) else (if code < 6 then (if code == 4 then (81041195 : Int) else default) else (if code == 6 then (-576502688 : Int) else default)))) else (if code < 12 then (if code < 9 then (if code == 7 then (-444866095 : Int) else default) else (if code < 11 then (if code == 9 then (-135233486 : Int) else default) else (if code == 11 then (568737902 : Int) else default))) else (if code < 14 then (if code == 12 then (879198534 : Int) else default) else (if code < 15 then (if code == 14 then (911743419 : Int) else default) else (if code == 15 then (1184288975 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (-491142494 : Int) else default) else (if code == 17 then (-2501807161 : Int) else default)) else (if code < 28 then (if code == 27 then (-514724317 : Int) else default) else (if code < 29 then (if code == 28 then (840484613 : Int) else default) else (if code == 29 then (442928797 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (888734806 : Int) else default) else (if code < 32 then (if code == 31 then (-1065947554 : Int) else default) else (if code == 32 then (-793204383 : Int) else default))) else (if code < 34 then (if code == 33 then (14564898 : Int) else default) else (if code < 35 then (if code == 34 then (805432552 : Int) else default) else (if code == 35 then (21215482 : Int) else default)))))

private def g21_29 (code : Nat) : Int :=
  if code < 16 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (3264957271 : Int) else default) else (if code == 1 then (1705383322 : Int) else default)) else (if code < 4 then (if code == 3 then (-810213828 : Int) else default) else (if code < 6 then (if code == 4 then (-95102928 : Int) else default) else (if code == 6 then (-2186768243 : Int) else default)))) else (if code < 12 then (if code < 9 then (if code == 7 then (-994197006 : Int) else default) else (if code < 11 then (if code == 9 then (-1242883454 : Int) else default) else (if code == 11 then (258874257 : Int) else default))) else (if code < 14 then (if code == 12 then (1610133857 : Int) else default) else (if code < 15 then (if code == 14 then (3123508908 : Int) else default) else (if code == 15 then (2298644810 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (539168810 : Int) else default) else (if code == 17 then (-5716922319 : Int) else default)) else (if code < 28 then (if code == 27 then (553134416 : Int) else default) else (if code < 29 then (if code == 28 then (442928797 : Int) else default) else (if code == 29 then (1609009736 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (226530032 : Int) else default) else (if code < 32 then (if code == 31 then (-1955686635 : Int) else default) else (if code == 32 then (-1299784319 : Int) else default))) else (if code < 34 then (if code == 33 then (-57627727 : Int) else default) else (if code < 35 then (if code == 34 then (1248604013 : Int) else default) else (if code == 35 then (39737537 : Int) else default)))))

private def g21_30 (code : Nat) : Int :=
  if code < 16 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (518710280 : Int) else default) else (if code == 1 then (1032043864 : Int) else default)) else (if code < 4 then (if code == 3 then (-284178764 : Int) else default) else (if code < 6 then (if code == 4 then (232613906 : Int) else default) else (if code == 6 then (-873181252 : Int) else default)))) else (if code < 12 then (if code < 9 then (if code == 7 then (259015834 : Int) else default) else (if code < 11 then (if code == 9 then (454448272 : Int) else default) else (if code == 11 then (1061144058 : Int) else default))) else (if code < 14 then (if code == 12 then (654467902 : Int) else default) else (if code < 15 then (if code == 14 then (985572364 : Int) else default) else (if code == 15 then (1146286060 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (-1346051540 : Int) else default) else (if code == 17 then (-2278695286 : Int) else default)) else (if code < 28 then (if code == 27 then (-734427352 : Int) else default) else (if code < 29 then (if code == 28 then (888734806 : Int) else default) else (if code == 29 then (226530032 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (1929112214 : Int) else default) else (if code < 32 then (if code == 31 then (-1124101360 : Int) else default) else (if code == 32 then (-1269480660 : Int) else default))) else (if code < 34 then (if code == 33 then (-42430964 : Int) else default) else (if code < 35 then (if code == 34 then (934548374 : Int) else default) else (if code == 35 then (185552484 : Int) else default)))))

private def g21_31 (code : Nat) : Int :=
  if code < 16 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-3883969623 : Int) else default) else (if code == 1 then (-1863920111 : Int) else default)) else (if code < 4 then (if code == 3 then (966372502 : Int) else default) else (if code < 6 then (if code == 4 then (-22941631 : Int) else default) else (if code == 6 then (3023865197 : Int) else default)))) else (if code < 12 then (if code < 9 then (if code == 7 then (888623577 : Int) else default) else (if code < 11 then (if code == 9 then (809759148 : Int) else default) else (if code == 11 then (-1132541439 : Int) else default))) else (if code < 14 then (if code == 12 then (-1906456861 : Int) else default) else (if code < 15 then (if code == 14 then (-3939892421 : Int) else default) else (if code == 15 then (-2923174641 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (156613354 : Int) else default) else (if code == 17 then (8017434628 : Int) else default)) else (if code < 28 then (if code == 27 then (176208473 : Int) else default) else (if code < 29 then (if code == 28 then (-1065947554 : Int) else default) else (if code == 29 then (-1955686635 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (-1124101360 : Int) else default) else (if code < 32 then (if code == 31 then (3074210475 : Int) else default) else (if code == 32 then (2034551064 : Int) else default))) else (if code < 34 then (if code == 33 then (-25172639 : Int) else default) else (if code < 35 then (if code == 34 then (-2059723703 : Int) else default) else (if code == 35 then (25172639 : Int) else default)))))

private def g21_32 (code : Nat) : Int :=
  if code < 16 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-2684210094 : Int) else default) else (if code == 1 then (-1782404181 : Int) else default)) else (if code < 4 then (if code == 3 then (750302200 : Int) else default) else (if code < 6 then (if code == 4 then (-59740143 : Int) else default) else (if code == 6 then (2155272542 : Int) else default)))) else (if code < 12 then (if code < 9 then (if code == 7 then (491586795 : Int) else default) else (if code < 11 then (if code == 9 then (618488526 : Int) else default) else (if code == 11 then (-747745422 : Int) else default))) else (if code < 14 then (if code == 12 then (-1475453242 : Int) else default) else (if code < 15 then (if code == 14 then (-2887845029 : Int) else default) else (if code == 15 then (-2302543389 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (383118290 : Int) else default) else (if code == 17 then (5398031831 : Int) else default)) else (if code < 28 then (if code == 27 then (-17729713 : Int) else default) else (if code < 29 then (if code == 28 then (-793204383 : Int) else default) else (if code == 29 then (-1299784319 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (-1269480660 : Int) else default) else (if code < 32 then (if code == 31 then (2034551064 : Int) else default) else (if code == 32 then (1696504307 : Int) else default))) else (if code < 34 then (if code == 33 then (71560760 : Int) else default) else (if code < 35 then (if code == 34 then (-1405034080 : Int) else default) else (if code == 35 then (-143121520 : Int) else default)))))

private def g21_33 (code : Nat) : Int :=
  if code < 16 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (-158318283 : Int) else default) else (if code == 1 then (-301439803 : Int) else default)) else (if code < 4 then (if code == 3 then (68235468 : Int) else default) else (if code < 6 then (if code == 4 then (7282449 : Int) else default) else (if code == 6 then (25172639 : Int) else default)))) else (if code < 12 then (if code < 9 then (if code == 7 then (107973005 : Int) else default) else (if code < 11 then (if code == 9 then (201381112 : Int) else default) else (if code == 11 then (90082815 : Int) else default))) else (if code < 14 then (if code == 12 then (-179533765 : Int) else default) else (if code < 15 then (if code == 14 then (-143753385 : Int) else default) else (if code == 15 then (-197423955 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (-61584884 : Int) else default) else (if code == 17 then (100690556 : Int) else default)) else (if code < 28 then (if code == 27 then (-176208473 : Int) else default) else (if code < 29 then (if code == 28 then (14564898 : Int) else default) else (if code == 29 then (-57627727 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (-42430964 : Int) else default) else (if code < 32 then (if code == 31 then (-25172639 : Int) else default) else (if code == 32 then (71560760 : Int) else default))) else (if code < 34 then (if code == 33 then (43062829 : Int) else default) else (if code < 35 then (if code == 34 then (7282449 : Int) else default) else (if code == 35 then (-60953019 : Int) else default)))))

private def g21_34 (code : Nat) : Int :=
  if code < 16 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (2490489709 : Int) else default) else (if code == 1 then (1377166513 : Int) else default)) else (if code < 4 then (if code == 3 then (-646286352 : Int) else default) else (if code < 6 then (if code == 4 then (43105959 : Int) else default) else (if code == 6 then (-1919163725 : Int) else default)))) else (if code < 12 then (if code < 9 then (if code == 7 then (-618466601 : Int) else default) else (if code < 11 then (if code == 9 then (-510711756 : Int) else default) else (if code == 11 then (843708241 : Int) else default))) else (if code < 14 then (if code == 12 then (1358317809 : Int) else default) else (if code < 15 then (if code == 14 then (2537918975 : Int) else default) else (if code == 15 then (2013752733 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (-242073780 : Int) else default) else (if code == 17 then (-5309205022 : Int) else default)) else (if code < 28 then (if code == 27 then (-199022649 : Int) else default) else (if code < 29 then (if code == 28 then (805432552 : Int) else default) else (if code == 29 then (1248604013 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (934548374 : Int) else default) else (if code < 32 then (if code == 31 then (-2059723703 : Int) else default) else (if code == 32 then (-1405034080 : Int) else default))) else (if code < 34 then (if code == 33 then (7282449 : Int) else default) else (if code < 35 then (if code == 34 then (1417732855 : Int) else default) else (if code == 35 then (10607741 : Int) else default)))))

private def g21_35 (code : Nat) : Int :=
  if code < 16 then (if code < 7 then (if code < 3 then (if code < 1 then (if code == 0 then (140428093 : Int) else default) else (if code == 1 then (426671133 : Int) else default)) else (if code < 4 then (if code == 3 then (-86125658 : Int) else default) else (if code < 6 then (if code == 4 then (10607741 : Int) else default) else (if code == 6 then (-25172639 : Int) else default)))) else (if code < 12 then (if code < 9 then (if code == 7 then (-90082815 : Int) else default) else (if code < 11 then (if code == 9 then (-201381112 : Int) else default) else (if code == 11 then (-54302435 : Int) else default))) else (if code < 14 then (if code == 12 then (233204335 : Int) else default) else (if code < 15 then (if code == 14 then (161643575 : Int) else default) else (if code == 15 then (268984715 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 16 then (-27866066 : Int) else default) else (if code == 17 then (-100690556 : Int) else default)) else (if code < 28 then (if code == 27 then (176208473 : Int) else default) else (if code < 29 then (if code == 28 then (21215482 : Int) else default) else (if code == 29 then (39737537 : Int) else default)))) else (if code < 33 then (if code < 31 then (if code == 30 then (185552484 : Int) else default) else (if code < 32 then (if code == 31 then (25172639 : Int) else default) else (if code == 32 then (-143121520 : Int) else default))) else (if code < 34 then (if code == 33 then (-60953019 : Int) else default) else (if code < 35 then (if code == 34 then (10607741 : Int) else default) else (if code == 35 then (96733399 : Int) else default)))))

private def pair21 (x y : Nat) : Int := match x with
  | 0 => g21_0 y
  | 1 => g21_1 y
  | 3 => g21_3 y
  | 4 => g21_4 y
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
  | 33 => g21_33 y
  | 34 => g21_34 y
  | 35 => g21_35 y
  | _ => 0

private def g22_0 (code : Nat) : Int :=
  if code < 15 then (if code < 9 then (if code < 4 then (if code < 1 then (if code == 0 then (356884615 : Int) else default) else (if code == 1 then (845605451 : Int) else default)) else (if code < 6 then (if code == 4 then (-671976233 : Int) else default) else (if code == 6 then (-729852639 : Int) else default))) else (if code < 12 then (if code < 11 then (if code == 9 then (-57876406 : Int) else default) else (if code == 11 then (871315039 : Int) else default)) else (if code < 13 then (if code == 12 then (-771645636 : Int) else default) else (if code < 14 then (if code == 13 then (257215212 : Int) else default) else (if code == 14 then (887398448 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (-1260366472 : Int) else default) else (if code == 17 then (-25709588 : Int) else default)) else (if code < 28 then (if code == 27 then (-41792997 : Int) else default) else (if code == 28 then (-356884615 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (-1170323248 : Int) else default) else (if code == 31 then (-273298621 : Int) else default)) else (if code < 33 then (if code == 32 then (1642960675 : Int) else default) else (if code < 35 then (if code == 33 then (-514430424 : Int) else default) else (if code == 35 then (414761021 : Int) else default)))))

private def g22_1 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (845605451 : Int) else default) else (if code == 1 then (14499501475 : Int) else default)) else (if code < 4 then (if code == 3 then (118651032 : Int) else default) else (if code < 6 then (if code == 4 then (-5327559637 : Int) else default) else (if code == 6 then (-8622175647 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-2938662914 : Int) else default) else (if code == 10 then (-118651032 : Int) else default)) else (if code < 12 then (if code == 11 then (2982979739 : Int) else default) else (if code < 13 then (if code == 12 then (-4629873816 : Int) else default) else (if code == 13 then (1543291272 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (11100454804 : Int) else default) else (if code == 15 then (-18046467776 : Int) else default)) else (if code < 27 then (if code == 17 then (10923266576 : Int) else default) else (if code < 28 then (if code == 27 then (3636348735 : Int) else default) else (if code == 28 then (-133699259 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (-889922276 : Int) else default) else (if code == 31 then (-8948860145 : Int) else default)) else (if code < 33 then (if code == 32 then (7850155619 : Int) else default) else (if code < 35 then (if code == 33 then (-3086582544 : Int) else default) else (if code == 35 then (3784268365 : Int) else default)))))

private def g22_3 (code : Nat) : Int :=
  if code < 15 then (if code < 10 then (if code < 3 then (if code == 1 then (118651032 : Int) else default) else (if code < 6 then (if code == 3 then (39550344 : Int) else default) else (if code == 6 then (-118651032 : Int) else default))) else (if code < 11 then (if code == 10 then (-39550344 : Int) else default) else (if code < 14 then (if code == 11 then (-316402752 : Int) else default) else (if code == 14 then (197751720 : Int) else default)))) else (if code < 30 then (if code < 17 then (if code == 15 then (-39550344 : Int) else default) else (if code < 28 then (if code == 17 then (237302064 : Int) else default) else (if code == 28 then (237302064 : Int) else default))) else (if code < 31 then (if code == 30 then (316402752 : Int) else default) else (if code < 32 then (if code == 31 then (-276852408 : Int) else default) else (if code == 32 then (-237302064 : Int) else default))))

private def g22_4 (code : Nat) : Int :=
  if code < 15 then (if code < 9 then (if code < 4 then (if code < 1 then (if code == 0 then (-671976233 : Int) else default) else (if code == 1 then (-5327559637 : Int) else default)) else (if code < 6 then (if code == 4 then (2414606311 : Int) else default) else (if code == 6 then (3385590753 : Int) else default))) else (if code < 12 then (if code < 11 then (if code == 9 then (970984442 : Int) else default) else (if code == 11 then (-2215267505 : Int) else default)) else (if code < 13 then (if code == 12 then (2314936908 : Int) else default) else (if code < 14 then (if code == 13 then (-771645636 : Int) else default) else (if code == 14 then (-4256905792 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (6970520312 : Int) else default) else (if code == 17 then (-3112292132 : Int) else default)) else (if code < 28 then (if code == 27 then (-1070653845 : Int) else default) else (if code == 28 then (671976233 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (1916259296 : Int) else default) else (if code == 31 then (2813283923 : Int) else default)) else (if code < 33 then (if code == 32 then (-4530204413 : Int) else default) else (if code < 35 then (if code == 33 then (1543291272 : Int) else default) else (if code == 35 then (-1642960675 : Int) else default)))))

private def g22_6 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-729852639 : Int) else default) else (if code == 1 then (-8622175647 : Int) else default)) else (if code < 4 then (if code == 3 then (-118651032 : Int) else default) else (if code < 6 then (if code == 4 then (3385590753 : Int) else default) else (if code == 6 then (5368421115 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (1626877266 : Int) else default) else (if code == 10 then (118651032 : Int) else default)) else (if code < 12 then (if code == 11 then (-1838366079 : Int) else default) else (if code < 13 then (if code == 12 then (3086582544 : Int) else default) else (if code == 13 then (-1028860848 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (-6933592236 : Int) else default) else (if code == 15 then (10741603488 : Int) else default)) else (if code < 27 then (if code == 17 then (-6190554408 : Int) else default) else (if code < 28 then (if code == 27 then (-1925885475 : Int) else default) else (if code == 28 then (17946447 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (941341452 : Int) else default) else (if code == 31 then (5412180813 : Int) else default)) else (if code < 33 then (if code == 32 then (-5162250687 : Int) else default) else (if code < 35 then (if code == 33 then (2057721696 : Int) else default) else (if code == 35 then (-2356729905 : Int) else default)))))

private def g22_9 (code : Nat) : Int :=
  if code < 15 then (if code < 9 then (if code < 4 then (if code < 1 then (if code == 0 then (-57876406 : Int) else default) else (if code == 1 then (-2938662914 : Int) else default)) else (if code < 6 then (if code == 4 then (970984442 : Int) else default) else (if code == 6 then (1626877266 : Int) else default))) else (if code < 12 then (if code < 11 then (if code == 9 then (655892824 : Int) else default) else (if code == 11 then (-572306830 : Int) else default)) else (if code < 13 then (if code == 12 then (771645636 : Int) else default) else (if code < 14 then (if code == 13 then (-257215212 : Int) else default) else (if code == 14 then (-2083431284 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (3652432144 : Int) else default) else (if code == 17 then (-2366356084 : Int) else default)) else (if code < 28 then (if code == 27 then (-855231630 : Int) else default) else (if code == 28 then (57876406 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (-25709588 : Int) else default) else (if code == 31 then (1768339666 : Int) else default)) else (if code < 33 then (if code == 32 then (-1343952466 : Int) else default) else (if code < 35 then (if code == 33 then (514430424 : Int) else default) else (if code == 35 then (-713769230 : Int) else default)))))

private def g22_10 (code : Nat) : Int :=
  if code < 15 then (if code < 10 then (if code < 3 then (if code == 1 then (-118651032 : Int) else default) else (if code < 6 then (if code == 3 then (-39550344 : Int) else default) else (if code == 6 then (118651032 : Int) else default))) else (if code < 11 then (if code == 10 then (39550344 : Int) else default) else (if code < 14 then (if code == 11 then (316402752 : Int) else default) else (if code == 14 then (-197751720 : Int) else default)))) else (if code < 30 then (if code < 17 then (if code == 15 then (39550344 : Int) else default) else (if code < 28 then (if code == 17 then (-237302064 : Int) else default) else (if code == 28 then (-237302064 : Int) else default))) else (if code < 31 then (if code == 30 then (-316402752 : Int) else default) else (if code < 32 then (if code == 31 then (276852408 : Int) else default) else (if code == 32 then (237302064 : Int) else default))))

private def g22_11 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (871315039 : Int) else default) else (if code == 1 then (2982979739 : Int) else default)) else (if code < 4 then (if code == 3 then (-316402752 : Int) else default) else (if code < 6 then (if code == 4 then (-2215267505 : Int) else default) else (if code == 6 then (-1838366079 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-572306830 : Int) else default) else (if code == 10 then (316402752 : Int) else default)) else (if code < 12 then (if code == 11 then (4945828327 : Int) else default) else (if code < 13 then (if code == 12 then (-2314936908 : Int) else default) else (if code == 13 then (771645636 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (1877536808 : Int) else default) else (if code == 15 then (-5059407112 : Int) else default)) else (if code < 27 then (if code == 17 then (-380834828 : Int) else default) else (if code < 28 then (if code == 27 then (472637427 : Int) else default) else (if code == 28 then (-2769731551 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (-5244836536 : Int) else default) else (if code == 31 then (398229371 : Int) else default)) else (if code < 33 then (if code == 32 then (6627959731 : Int) else default) else (if code < 35 then (if code == 33 then (-1543291272 : Int) else default) else (if code == 35 then (1443621869 : Int) else default)))))

private def g22_12 (code : Nat) : Int :=
  if code < 15 then (if code < 9 then (if code < 4 then (if code < 1 then (if code == 0 then (-771645636 : Int) else default) else (if code == 1 then (-4629873816 : Int) else default)) else (if code < 6 then (if code == 4 then (2314936908 : Int) else default) else (if code == 6 then (3086582544 : Int) else default))) else (if code < 12 then (if code < 11 then (if code == 9 then (771645636 : Int) else default) else (if code == 11 then (-2314936908 : Int) else default)) else (if code < 13 then (if code == 12 then (2314936908 : Int) else default) else (if code < 14 then (if code == 13 then (-771645636 : Int) else default) else (if code == 14 then (-3858228180 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (6173165088 : Int) else default) else (if code == 17 then (-2314936908 : Int) else default)) else (if code < 28 then (if code == 27 then (-771645636 : Int) else default) else (if code == 28 then (771645636 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (2314936908 : Int) else default) else (if code == 31 then (2314936908 : Int) else default)) else (if code < 33 then (if code == 32 then (-4629873816 : Int) else default) else (if code < 35 then (if code == 33 then (1543291272 : Int) else default) else (if code == 35 then (-1543291272 : Int) else default)))))

private def g22_13 (code : Nat) : Int :=
  if code < 15 then (if code < 9 then (if code < 4 then (if code < 1 then (if code == 0 then (257215212 : Int) else default) else (if code == 1 then (1543291272 : Int) else default)) else (if code < 6 then (if code == 4 then (-771645636 : Int) else default) else (if code == 6 then (-1028860848 : Int) else default))) else (if code < 12 then (if code < 11 then (if code == 9 then (-257215212 : Int) else default) else (if code == 11 then (771645636 : Int) else default)) else (if code < 13 then (if code == 12 then (-771645636 : Int) else default) else (if code < 14 then (if code == 13 then (257215212 : Int) else default) else (if code == 14 then (1286076060 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (-2057721696 : Int) else default) else (if code == 17 then (771645636 : Int) else default)) else (if code < 28 then (if code == 27 then (257215212 : Int) else default) else (if code == 28 then (-257215212 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (-771645636 : Int) else default) else (if code == 31 then (-771645636 : Int) else default)) else (if code < 33 then (if code == 32 then (1543291272 : Int) else default) else (if code < 35 then (if code == 33 then (-514430424 : Int) else default) else (if code == 35 then (514430424 : Int) else default)))))

private def g22_14 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (887398448 : Int) else default) else (if code == 1 then (11100454804 : Int) else default)) else (if code < 4 then (if code == 3 then (197751720 : Int) else default) else (if code < 6 then (if code == 4 then (-4256905792 : Int) else default) else (if code == 6 then (-6933592236 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-2083431284 : Int) else default) else (if code == 10 then (-197751720 : Int) else default)) else (if code < 12 then (if code == 11 then (1877536808 : Int) else default) else (if code < 13 then (if code == 12 then (-3858228180 : Int) else default) else (if code == 13 then (1286076060 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (9013849348 : Int) else default) else (if code == 15 then (-13675781096 : Int) else default)) else (if code < 27 then (if code == 17 then (8234159396 : Int) else default) else (if code < 28 then (if code == 27 then (2482108896 : Int) else default) else (if code == 28 then (299111872 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (-681503972 : Int) else default) else (if code == 31 then (-7235878280 : Int) else default)) else (if code < 33 then (if code == 32 then (6131268428 : Int) else default) else (if code < 35 then (if code == 33 then (-2572152120 : Int) else default) else (if code == 35 then (2970829732 : Int) else default)))))

private def g22_15 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-1260366472 : Int) else default) else (if code == 1 then (-18046467776 : Int) else default)) else (if code < 4 then (if code == 3 then (-39550344 : Int) else default) else (if code < 6 then (if code == 4 then (6970520312 : Int) else default) else (if code == 6 then (10741603488 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (3652432144 : Int) else default) else (if code == 10 then (39550344 : Int) else default)) else (if code < 12 then (if code == 11 then (-5059407112 : Int) else default) else (if code < 13 then (if code == 12 then (6173165088 : Int) else default) else (if code == 13 then (-2057721696 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (-13675781096 : Int) else default) else (if code == 15 then (22880165704 : Int) else default)) else (if code < 27 then (if code == 17 then (-12789308944 : Int) else default) else (if code < 28 then (if code == 27 then (-4449787368 : Int) else default) else (if code == 28 then (1023064408 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (2667341440 : Int) else default) else (if code == 31 then (10436793616 : Int) else default)) else (if code < 33 then (if code == 32 then (-11311672888 : Int) else default) else (if code < 35 then (if code == 33 then (4115443392 : Int) else default) else (if code == 35 then (-4912798616 : Int) else default)))))

private def g22_17 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-25709588 : Int) else default) else (if code == 1 then (10923266576 : Int) else default)) else (if code < 4 then (if code == 3 then (237302064 : Int) else default) else (if code < 6 then (if code == 4 then (-3112292132 : Int) else default) else (if code == 6 then (-6190554408 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-2366356084 : Int) else default) else (if code == 10 then (-237302064 : Int) else default)) else (if code < 12 then (if code == 11 then (-380834828 : Int) else default) else (if code < 13 then (if code == 12 then (-2314936908 : Int) else default) else (if code == 13 then (771645636 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (8234159396 : Int) else default) else (if code == 15 then (-12789308944 : Int) else default)) else (if code < 27 then (if code == 17 then (10117591084 : Int) else default) else (if code < 28 then (if code == 27 then (3163711308 : Int) else default) else (if code == 28 then (1449521972 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (2772900500 : Int) else default) else (if code == 31 then (-7962827476 : Int) else default)) else (if code < 33 then (if code == 32 then (2408706208 : Int) else default) else (if code < 35 then (if code == 33 then (-1543291272 : Int) else default) else (if code == 35 then (2340646496 : Int) else default)))))

private def g22_27 (code : Nat) : Int :=
  if code < 15 then (if code < 9 then (if code < 4 then (if code < 1 then (if code == 0 then (-41792997 : Int) else default) else (if code == 1 then (3636348735 : Int) else default)) else (if code < 6 then (if code == 4 then (-1070653845 : Int) else default) else (if code == 6 then (-1925885475 : Int) else default))) else (if code < 12 then (if code < 11 then (if code == 9 then (-855231630 : Int) else default) else (if code == 11 then (472637427 : Int) else default)) else (if code < 13 then (if code == 12 then (-771645636 : Int) else default) else (if code < 14 then (if code == 13 then (257215212 : Int) else default) else (if code == 14 then (2482108896 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (-4449787368 : Int) else default) else (if code == 17 then (3163711308 : Int) else default)) else (if code < 28 then (if code == 27 then (1154239839 : Int) else default) else (if code == 28 then (41792997 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (424387200 : Int) else default) else (if code == 31 then (-2266686681 : Int) else default)) else (if code < 33 then (if code == 32 then (1244283063 : Int) else default) else (if code < 35 then (if code == 33 then (-514430424 : Int) else default) else (if code == 35 then (813438633 : Int) else default)))))

private def g22_28 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-356884615 : Int) else default) else (if code == 1 then (-133699259 : Int) else default)) else (if code < 4 then (if code == 3 then (237302064 : Int) else default) else (if code < 6 then (if code == 4 then (671976233 : Int) else default) else (if code == 6 then (17946447 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (57876406 : Int) else default) else (if code == 10 then (-237302064 : Int) else default)) else (if code < 12 then (if code == 11 then (-2769731551 : Int) else default) else (if code < 13 then (if code == 12 then (771645636 : Int) else default) else (if code == 13 then (-257215212 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (299111872 : Int) else default) else (if code == 15 then (1023064408 : Int) else default)) else (if code < 27 then (if code == 17 then (1449521972 : Int) else default) else (if code < 28 then (if code == 27 then (41792997 : Int) else default) else (if code == 28 then (1780696999 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (3068739760 : Int) else default) else (if code == 31 then (-1387815827 : Int) else default)) else (if code < 33 then (if code == 32 then (-3066773059 : Int) else default) else (if code < 35 then (if code == 33 then (514430424 : Int) else default) else (if code == 35 then (-414761021 : Int) else default)))))

private def g22_30 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-1170323248 : Int) else default) else (if code == 1 then (-889922276 : Int) else default)) else (if code < 4 then (if code == 3 then (316402752 : Int) else default) else (if code < 6 then (if code == 4 then (1916259296 : Int) else default) else (if code == 6 then (941341452 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-25709588 : Int) else default) else (if code == 10 then (-316402752 : Int) else default)) else (if code < 12 then (if code == 11 then (-5244836536 : Int) else default) else (if code < 13 then (if code == 12 then (2314936908 : Int) else default) else (if code == 13 then (-771645636 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (-681503972 : Int) else default) else (if code == 15 then (2667341440 : Int) else default)) else (if code < 27 then (if code == 17 then (2772900500 : Int) else default) else (if code < 28 then (if code == 27 then (424387200 : Int) else default) else (if code == 28 then (3068739760 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (6440869372 : Int) else default) else (if code == 31 then (-1893270416 : Int) else default)) else (if code < 33 then (if code == 32 then (-6926967940 : Int) else default) else (if code < 35 then (if code == 33 then (1543291272 : Int) else default) else (if code == 35 then (-1144613660 : Int) else default)))))

private def g22_31 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-273298621 : Int) else default) else (if code == 1 then (-8948860145 : Int) else default)) else (if code < 4 then (if code == 3 then (-276852408 : Int) else default) else (if code < 6 then (if code == 4 then (2813283923 : Int) else default) else (if code == 6 then (5412180813 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (1768339666 : Int) else default) else (if code == 10 then (276852408 : Int) else default)) else (if code < 12 then (if code == 11 then (398229371 : Int) else default) else (if code < 13 then (if code == 12 then (2314936908 : Int) else default) else (if code == 13 then (-771645636 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (-7235878280 : Int) else default) else (if code == 15 then (10436793616 : Int) else default)) else (if code < 27 then (if code == 17 then (-7962827476 : Int) else default) else (if code < 28 then (if code == 27 then (-2266686681 : Int) else default) else (if code == 28 then (-1387815827 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (-1893270416 : Int) else default) else (if code == 31 then (6744638839 : Int) else default)) else (if code < 33 then (if code == 32 then (-2470412353 : Int) else default) else (if code < 35 then (if code == 33 then (1543291272 : Int) else default) else (if code == 35 then (-2041638287 : Int) else default)))))

private def g22_32 (code : Nat) : Int :=
  if code < 14 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (1642960675 : Int) else default) else (if code == 1 then (7850155619 : Int) else default)) else (if code < 4 then (if code == 3 then (-237302064 : Int) else default) else (if code < 6 then (if code == 4 then (-4530204413 : Int) else default) else (if code == 6 then (-5162250687 : Int) else default)))) else (if code < 11 then (if code < 10 then (if code == 9 then (-1343952466 : Int) else default) else (if code == 10 then (237302064 : Int) else default)) else (if code < 12 then (if code == 11 then (6627959731 : Int) else default) else (if code < 13 then (if code == 12 then (-4629873816 : Int) else default) else (if code == 13 then (1543291272 : Int) else default))))) else (if code < 30 then (if code < 17 then (if code < 15 then (if code == 14 then (6131268428 : Int) else default) else (if code == 15 then (-11311672888 : Int) else default)) else (if code < 27 then (if code == 17 then (2408706208 : Int) else default) else (if code < 28 then (if code == 27 then (1244283063 : Int) else default) else (if code == 28 then (-3066773059 : Int) else default)))) else (if code < 32 then (if code < 31 then (if code == 30 then (-6926967940 : Int) else default) else (if code == 31 then (-2470412353 : Int) else default)) else (if code < 33 then (if code == 32 then (10783229419 : Int) else default) else (if code < 35 then (if code == 33 then (-3086582544 : Int) else default) else (if code == 35 then (2986913141 : Int) else default)))))

private def g22_33 (code : Nat) : Int :=
  if code < 15 then (if code < 9 then (if code < 4 then (if code < 1 then (if code == 0 then (-514430424 : Int) else default) else (if code == 1 then (-3086582544 : Int) else default)) else (if code < 6 then (if code == 4 then (1543291272 : Int) else default) else (if code == 6 then (2057721696 : Int) else default))) else (if code < 12 then (if code < 11 then (if code == 9 then (514430424 : Int) else default) else (if code == 11 then (-1543291272 : Int) else default)) else (if code < 13 then (if code == 12 then (1543291272 : Int) else default) else (if code < 14 then (if code == 13 then (-514430424 : Int) else default) else (if code == 14 then (-2572152120 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (4115443392 : Int) else default) else (if code == 17 then (-1543291272 : Int) else default)) else (if code < 28 then (if code == 27 then (-514430424 : Int) else default) else (if code == 28 then (514430424 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (1543291272 : Int) else default) else (if code == 31 then (1543291272 : Int) else default)) else (if code < 33 then (if code == 32 then (-3086582544 : Int) else default) else (if code < 35 then (if code == 33 then (1028860848 : Int) else default) else (if code == 35 then (-1028860848 : Int) else default)))))

private def g22_35 (code : Nat) : Int :=
  if code < 15 then (if code < 9 then (if code < 4 then (if code < 1 then (if code == 0 then (414761021 : Int) else default) else (if code == 1 then (3784268365 : Int) else default)) else (if code < 6 then (if code == 4 then (-1642960675 : Int) else default) else (if code == 6 then (-2356729905 : Int) else default))) else (if code < 12 then (if code < 11 then (if code == 9 then (-713769230 : Int) else default) else (if code == 11 then (1443621869 : Int) else default)) else (if code < 13 then (if code == 12 then (-1543291272 : Int) else default) else (if code < 14 then (if code == 13 then (514430424 : Int) else default) else (if code == 14 then (2970829732 : Int) else default))))) else (if code < 30 then (if code < 27 then (if code < 17 then (if code == 15 then (-4912798616 : Int) else default) else (if code == 17 then (2340646496 : Int) else default)) else (if code < 28 then (if code == 27 then (813438633 : Int) else default) else (if code == 28 then (-414761021 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (-1144613660 : Int) else default) else (if code == 31 then (-2041638287 : Int) else default)) else (if code < 33 then (if code == 32 then (2986913141 : Int) else default) else (if code < 35 then (if code == 33 then (-1028860848 : Int) else default) else (if code == 35 then (1128530251 : Int) else default)))))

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
  | 30 => g22_30 y
  | 31 => g22_31 y
  | 32 => g22_32 y
  | 33 => g22_33 y
  | 35 => g22_35 y
  | _ => 0

private def g23_0 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 1 then (if code == 0 then (242855488 : Int) else default) else (if code < 3 then (if code == 1 then (121427744 : Int) else default) else (if code == 3 then (364283232 : Int) else default))) else (if code < 11 then (if code < 7 then (if code == 6 then (-242855488 : Int) else default) else (if code == 7 then (-364283232 : Int) else default)) else (if code < 12 then (if code == 11 then (-364283232 : Int) else default) else (if code == 12 then (242855488 : Int) else default)))) else (if code < 29 then (if code < 16 then (if code == 13 then (242855488 : Int) else default) else (if code < 17 then (if code == 16 then (242855488 : Int) else default) else (if code == 17 then (-364283232 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 29 then (971421952 : Int) else default) else (if code == 30 then (-728566464 : Int) else default)) else (if code < 34 then (if code == 31 then (-121427744 : Int) else default) else (if code == 34 then (-121427744 : Int) else default))))

private def g23_1 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 1 then (if code == 0 then (121427744 : Int) else default) else (if code < 3 then (if code == 1 then (60713872 : Int) else default) else (if code == 3 then (182141616 : Int) else default))) else (if code < 11 then (if code < 7 then (if code == 6 then (-121427744 : Int) else default) else (if code == 7 then (-182141616 : Int) else default)) else (if code < 12 then (if code == 11 then (-182141616 : Int) else default) else (if code == 12 then (121427744 : Int) else default)))) else (if code < 29 then (if code < 16 then (if code == 13 then (121427744 : Int) else default) else (if code < 17 then (if code == 16 then (121427744 : Int) else default) else (if code == 17 then (-182141616 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 29 then (485710976 : Int) else default) else (if code == 30 then (-364283232 : Int) else default)) else (if code < 34 then (if code == 31 then (-60713872 : Int) else default) else (if code == 34 then (-60713872 : Int) else default))))

private def g23_3 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 1 then (if code == 0 then (364283232 : Int) else default) else (if code < 3 then (if code == 1 then (182141616 : Int) else default) else (if code == 3 then (546424848 : Int) else default))) else (if code < 11 then (if code < 7 then (if code == 6 then (-364283232 : Int) else default) else (if code == 7 then (-546424848 : Int) else default)) else (if code < 12 then (if code == 11 then (-546424848 : Int) else default) else (if code == 12 then (364283232 : Int) else default)))) else (if code < 29 then (if code < 16 then (if code == 13 then (364283232 : Int) else default) else (if code < 17 then (if code == 16 then (364283232 : Int) else default) else (if code == 17 then (-546424848 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 29 then (1457132928 : Int) else default) else (if code == 30 then (-1092849696 : Int) else default)) else (if code < 34 then (if code == 31 then (-182141616 : Int) else default) else (if code == 34 then (-182141616 : Int) else default))))

private def g23_6 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 1 then (if code == 0 then (-242855488 : Int) else default) else (if code < 3 then (if code == 1 then (-121427744 : Int) else default) else (if code == 3 then (-364283232 : Int) else default))) else (if code < 11 then (if code < 7 then (if code == 6 then (242855488 : Int) else default) else (if code == 7 then (364283232 : Int) else default)) else (if code < 12 then (if code == 11 then (364283232 : Int) else default) else (if code == 12 then (-242855488 : Int) else default)))) else (if code < 29 then (if code < 16 then (if code == 13 then (-242855488 : Int) else default) else (if code < 17 then (if code == 16 then (-242855488 : Int) else default) else (if code == 17 then (364283232 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 29 then (-971421952 : Int) else default) else (if code == 30 then (728566464 : Int) else default)) else (if code < 34 then (if code == 31 then (121427744 : Int) else default) else (if code == 34 then (121427744 : Int) else default))))

private def g23_7 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 1 then (if code == 0 then (-364283232 : Int) else default) else (if code < 3 then (if code == 1 then (-182141616 : Int) else default) else (if code == 3 then (-546424848 : Int) else default))) else (if code < 11 then (if code < 7 then (if code == 6 then (364283232 : Int) else default) else (if code == 7 then (546424848 : Int) else default)) else (if code < 12 then (if code == 11 then (546424848 : Int) else default) else (if code == 12 then (-364283232 : Int) else default)))) else (if code < 29 then (if code < 16 then (if code == 13 then (-364283232 : Int) else default) else (if code < 17 then (if code == 16 then (-364283232 : Int) else default) else (if code == 17 then (546424848 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 29 then (-1457132928 : Int) else default) else (if code == 30 then (1092849696 : Int) else default)) else (if code < 34 then (if code == 31 then (182141616 : Int) else default) else (if code == 34 then (182141616 : Int) else default))))

private def g23_11 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 1 then (if code == 0 then (-364283232 : Int) else default) else (if code < 3 then (if code == 1 then (-182141616 : Int) else default) else (if code == 3 then (-546424848 : Int) else default))) else (if code < 11 then (if code < 7 then (if code == 6 then (364283232 : Int) else default) else (if code == 7 then (546424848 : Int) else default)) else (if code < 12 then (if code == 11 then (546424848 : Int) else default) else (if code == 12 then (-364283232 : Int) else default)))) else (if code < 29 then (if code < 16 then (if code == 13 then (-364283232 : Int) else default) else (if code < 17 then (if code == 16 then (-364283232 : Int) else default) else (if code == 17 then (546424848 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 29 then (-1457132928 : Int) else default) else (if code == 30 then (1092849696 : Int) else default)) else (if code < 34 then (if code == 31 then (182141616 : Int) else default) else (if code == 34 then (182141616 : Int) else default))))

private def g23_12 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 1 then (if code == 0 then (242855488 : Int) else default) else (if code < 3 then (if code == 1 then (121427744 : Int) else default) else (if code == 3 then (364283232 : Int) else default))) else (if code < 11 then (if code < 7 then (if code == 6 then (-242855488 : Int) else default) else (if code == 7 then (-364283232 : Int) else default)) else (if code < 12 then (if code == 11 then (-364283232 : Int) else default) else (if code == 12 then (242855488 : Int) else default)))) else (if code < 29 then (if code < 16 then (if code == 13 then (242855488 : Int) else default) else (if code < 17 then (if code == 16 then (242855488 : Int) else default) else (if code == 17 then (-364283232 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 29 then (971421952 : Int) else default) else (if code == 30 then (-728566464 : Int) else default)) else (if code < 34 then (if code == 31 then (-121427744 : Int) else default) else (if code == 34 then (-121427744 : Int) else default))))

private def g23_13 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 1 then (if code == 0 then (242855488 : Int) else default) else (if code < 3 then (if code == 1 then (121427744 : Int) else default) else (if code == 3 then (364283232 : Int) else default))) else (if code < 11 then (if code < 7 then (if code == 6 then (-242855488 : Int) else default) else (if code == 7 then (-364283232 : Int) else default)) else (if code < 12 then (if code == 11 then (-364283232 : Int) else default) else (if code == 12 then (242855488 : Int) else default)))) else (if code < 29 then (if code < 16 then (if code == 13 then (242855488 : Int) else default) else (if code < 17 then (if code == 16 then (242855488 : Int) else default) else (if code == 17 then (-364283232 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 29 then (971421952 : Int) else default) else (if code == 30 then (-728566464 : Int) else default)) else (if code < 34 then (if code == 31 then (-121427744 : Int) else default) else (if code == 34 then (-121427744 : Int) else default))))

private def g23_16 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 1 then (if code == 0 then (242855488 : Int) else default) else (if code < 3 then (if code == 1 then (121427744 : Int) else default) else (if code == 3 then (364283232 : Int) else default))) else (if code < 11 then (if code < 7 then (if code == 6 then (-242855488 : Int) else default) else (if code == 7 then (-364283232 : Int) else default)) else (if code < 12 then (if code == 11 then (-364283232 : Int) else default) else (if code == 12 then (242855488 : Int) else default)))) else (if code < 29 then (if code < 16 then (if code == 13 then (242855488 : Int) else default) else (if code < 17 then (if code == 16 then (242855488 : Int) else default) else (if code == 17 then (-364283232 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 29 then (971421952 : Int) else default) else (if code == 30 then (-728566464 : Int) else default)) else (if code < 34 then (if code == 31 then (-121427744 : Int) else default) else (if code == 34 then (-121427744 : Int) else default))))

private def g23_17 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 1 then (if code == 0 then (-364283232 : Int) else default) else (if code < 3 then (if code == 1 then (-182141616 : Int) else default) else (if code == 3 then (-546424848 : Int) else default))) else (if code < 11 then (if code < 7 then (if code == 6 then (364283232 : Int) else default) else (if code == 7 then (546424848 : Int) else default)) else (if code < 12 then (if code == 11 then (546424848 : Int) else default) else (if code == 12 then (-364283232 : Int) else default)))) else (if code < 29 then (if code < 16 then (if code == 13 then (-364283232 : Int) else default) else (if code < 17 then (if code == 16 then (-364283232 : Int) else default) else (if code == 17 then (546424848 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 29 then (-1457132928 : Int) else default) else (if code == 30 then (1092849696 : Int) else default)) else (if code < 34 then (if code == 31 then (182141616 : Int) else default) else (if code == 34 then (182141616 : Int) else default))))

private def g23_29 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 1 then (if code == 0 then (971421952 : Int) else default) else (if code < 3 then (if code == 1 then (485710976 : Int) else default) else (if code == 3 then (1457132928 : Int) else default))) else (if code < 11 then (if code < 7 then (if code == 6 then (-971421952 : Int) else default) else (if code == 7 then (-1457132928 : Int) else default)) else (if code < 12 then (if code == 11 then (-1457132928 : Int) else default) else (if code == 12 then (971421952 : Int) else default)))) else (if code < 29 then (if code < 16 then (if code == 13 then (971421952 : Int) else default) else (if code < 17 then (if code == 16 then (971421952 : Int) else default) else (if code == 17 then (-1457132928 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 29 then (3885687808 : Int) else default) else (if code == 30 then (-2914265856 : Int) else default)) else (if code < 34 then (if code == 31 then (-485710976 : Int) else default) else (if code == 34 then (-485710976 : Int) else default))))

private def g23_30 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 1 then (if code == 0 then (-728566464 : Int) else default) else (if code < 3 then (if code == 1 then (-364283232 : Int) else default) else (if code == 3 then (-1092849696 : Int) else default))) else (if code < 11 then (if code < 7 then (if code == 6 then (728566464 : Int) else default) else (if code == 7 then (1092849696 : Int) else default)) else (if code < 12 then (if code == 11 then (1092849696 : Int) else default) else (if code == 12 then (-728566464 : Int) else default)))) else (if code < 29 then (if code < 16 then (if code == 13 then (-728566464 : Int) else default) else (if code < 17 then (if code == 16 then (-728566464 : Int) else default) else (if code == 17 then (1092849696 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 29 then (-2914265856 : Int) else default) else (if code == 30 then (2185699392 : Int) else default)) else (if code < 34 then (if code == 31 then (364283232 : Int) else default) else (if code == 34 then (364283232 : Int) else default))))

private def g23_31 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 1 then (if code == 0 then (-121427744 : Int) else default) else (if code < 3 then (if code == 1 then (-60713872 : Int) else default) else (if code == 3 then (-182141616 : Int) else default))) else (if code < 11 then (if code < 7 then (if code == 6 then (121427744 : Int) else default) else (if code == 7 then (182141616 : Int) else default)) else (if code < 12 then (if code == 11 then (182141616 : Int) else default) else (if code == 12 then (-121427744 : Int) else default)))) else (if code < 29 then (if code < 16 then (if code == 13 then (-121427744 : Int) else default) else (if code < 17 then (if code == 16 then (-121427744 : Int) else default) else (if code == 17 then (182141616 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 29 then (-485710976 : Int) else default) else (if code == 30 then (364283232 : Int) else default)) else (if code < 34 then (if code == 31 then (60713872 : Int) else default) else (if code == 34 then (60713872 : Int) else default))))

private def g23_34 (code : Nat) : Int :=
  if code < 13 then (if code < 6 then (if code < 1 then (if code == 0 then (-121427744 : Int) else default) else (if code < 3 then (if code == 1 then (-60713872 : Int) else default) else (if code == 3 then (-182141616 : Int) else default))) else (if code < 11 then (if code < 7 then (if code == 6 then (121427744 : Int) else default) else (if code == 7 then (182141616 : Int) else default)) else (if code < 12 then (if code == 11 then (182141616 : Int) else default) else (if code == 12 then (-121427744 : Int) else default)))) else (if code < 29 then (if code < 16 then (if code == 13 then (-121427744 : Int) else default) else (if code < 17 then (if code == 16 then (-121427744 : Int) else default) else (if code == 17 then (182141616 : Int) else default))) else (if code < 31 then (if code < 30 then (if code == 29 then (-485710976 : Int) else default) else (if code == 30 then (364283232 : Int) else default)) else (if code < 34 then (if code == 31 then (60713872 : Int) else default) else (if code == 34 then (60713872 : Int) else default))))

private def pair23 (x y : Nat) : Int := match x with
  | 0 => g23_0 y
  | 1 => g23_1 y
  | 3 => g23_3 y
  | 6 => g23_6 y
  | 7 => g23_7 y
  | 11 => g23_11 y
  | 12 => g23_12 y
  | 13 => g23_13 y
  | 16 => g23_16 y
  | 17 => g23_17 y
  | 29 => g23_29 y
  | 30 => g23_30 y
  | 31 => g23_31 y
  | 34 => g23_34 y
  | _ => 0

private def g45_0 (code : Nat) : Int :=
  if code < 28 then (if code < 11 then (if code < 3 then (if code < 1 then (if code == 0 then (174247025 : Int) else default) else (if code == 1 then (-34849405 : Int) else default)) else (if code < 9 then (if code == 3 then (-34849405 : Int) else default) else (if code == 9 then (34849405 : Int) else default))) else (if code < 17 then (if code < 15 then (if code == 11 then (69698810 : Int) else default) else (if code == 15 then (69698810 : Int) else default)) else (if code < 27 then (if code == 17 then (-139397620 : Int) else default) else (if code == 27 then (69698810 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code < 29 then (if code == 28 then (34849405 : Int) else default) else (if code == 29 then (34849405 : Int) else default)) else (if code < 31 then (if code == 30 then (34849405 : Int) else default) else (if code == 31 then (278795240 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 32 then (-209096430 : Int) else default) else (if code == 33 then (34849405 : Int) else default)) else (if code < 35 then (if code == 34 then (-209096430 : Int) else default) else (if code == 35 then (-34849405 : Int) else default))))

private def g45_1 (code : Nat) : Int :=
  if code < 28 then (if code < 11 then (if code < 3 then (if code < 1 then (if code == 0 then (-34849405 : Int) else default) else (if code == 1 then (6969881 : Int) else default)) else (if code < 9 then (if code == 3 then (6969881 : Int) else default) else (if code == 9 then (-6969881 : Int) else default))) else (if code < 17 then (if code < 15 then (if code == 11 then (-13939762 : Int) else default) else (if code == 15 then (-13939762 : Int) else default)) else (if code < 27 then (if code == 17 then (27879524 : Int) else default) else (if code == 27 then (-13939762 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code < 29 then (if code == 28 then (-6969881 : Int) else default) else (if code == 29 then (-6969881 : Int) else default)) else (if code < 31 then (if code == 30 then (-6969881 : Int) else default) else (if code == 31 then (-55759048 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 32 then (41819286 : Int) else default) else (if code == 33 then (-6969881 : Int) else default)) else (if code < 35 then (if code == 34 then (41819286 : Int) else default) else (if code == 35 then (6969881 : Int) else default))))

private def g45_3 (code : Nat) : Int :=
  if code < 28 then (if code < 11 then (if code < 3 then (if code < 1 then (if code == 0 then (-34849405 : Int) else default) else (if code == 1 then (6969881 : Int) else default)) else (if code < 9 then (if code == 3 then (6969881 : Int) else default) else (if code == 9 then (-6969881 : Int) else default))) else (if code < 17 then (if code < 15 then (if code == 11 then (-13939762 : Int) else default) else (if code == 15 then (-13939762 : Int) else default)) else (if code < 27 then (if code == 17 then (27879524 : Int) else default) else (if code == 27 then (-13939762 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code < 29 then (if code == 28 then (-6969881 : Int) else default) else (if code == 29 then (-6969881 : Int) else default)) else (if code < 31 then (if code == 30 then (-6969881 : Int) else default) else (if code == 31 then (-55759048 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 32 then (41819286 : Int) else default) else (if code == 33 then (-6969881 : Int) else default)) else (if code < 35 then (if code == 34 then (41819286 : Int) else default) else (if code == 35 then (6969881 : Int) else default))))

private def g45_9 (code : Nat) : Int :=
  if code < 28 then (if code < 11 then (if code < 3 then (if code < 1 then (if code == 0 then (34849405 : Int) else default) else (if code == 1 then (-6969881 : Int) else default)) else (if code < 9 then (if code == 3 then (-6969881 : Int) else default) else (if code == 9 then (6969881 : Int) else default))) else (if code < 17 then (if code < 15 then (if code == 11 then (13939762 : Int) else default) else (if code == 15 then (13939762 : Int) else default)) else (if code < 27 then (if code == 17 then (-27879524 : Int) else default) else (if code == 27 then (13939762 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code < 29 then (if code == 28 then (6969881 : Int) else default) else (if code == 29 then (6969881 : Int) else default)) else (if code < 31 then (if code == 30 then (6969881 : Int) else default) else (if code == 31 then (55759048 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 32 then (-41819286 : Int) else default) else (if code == 33 then (6969881 : Int) else default)) else (if code < 35 then (if code == 34 then (-41819286 : Int) else default) else (if code == 35 then (-6969881 : Int) else default))))

private def g45_11 (code : Nat) : Int :=
  if code < 28 then (if code < 11 then (if code < 3 then (if code < 1 then (if code == 0 then (69698810 : Int) else default) else (if code == 1 then (-13939762 : Int) else default)) else (if code < 9 then (if code == 3 then (-13939762 : Int) else default) else (if code == 9 then (13939762 : Int) else default))) else (if code < 17 then (if code < 15 then (if code == 11 then (27879524 : Int) else default) else (if code == 15 then (27879524 : Int) else default)) else (if code < 27 then (if code == 17 then (-55759048 : Int) else default) else (if code == 27 then (27879524 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code < 29 then (if code == 28 then (13939762 : Int) else default) else (if code == 29 then (13939762 : Int) else default)) else (if code < 31 then (if code == 30 then (13939762 : Int) else default) else (if code == 31 then (111518096 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 32 then (-83638572 : Int) else default) else (if code == 33 then (13939762 : Int) else default)) else (if code < 35 then (if code == 34 then (-83638572 : Int) else default) else (if code == 35 then (-13939762 : Int) else default))))

private def g45_15 (code : Nat) : Int :=
  if code < 28 then (if code < 11 then (if code < 3 then (if code < 1 then (if code == 0 then (69698810 : Int) else default) else (if code == 1 then (-13939762 : Int) else default)) else (if code < 9 then (if code == 3 then (-13939762 : Int) else default) else (if code == 9 then (13939762 : Int) else default))) else (if code < 17 then (if code < 15 then (if code == 11 then (27879524 : Int) else default) else (if code == 15 then (27879524 : Int) else default)) else (if code < 27 then (if code == 17 then (-55759048 : Int) else default) else (if code == 27 then (27879524 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code < 29 then (if code == 28 then (13939762 : Int) else default) else (if code == 29 then (13939762 : Int) else default)) else (if code < 31 then (if code == 30 then (13939762 : Int) else default) else (if code == 31 then (111518096 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 32 then (-83638572 : Int) else default) else (if code == 33 then (13939762 : Int) else default)) else (if code < 35 then (if code == 34 then (-83638572 : Int) else default) else (if code == 35 then (-13939762 : Int) else default))))

private def g45_17 (code : Nat) : Int :=
  if code < 28 then (if code < 11 then (if code < 3 then (if code < 1 then (if code == 0 then (-139397620 : Int) else default) else (if code == 1 then (27879524 : Int) else default)) else (if code < 9 then (if code == 3 then (27879524 : Int) else default) else (if code == 9 then (-27879524 : Int) else default))) else (if code < 17 then (if code < 15 then (if code == 11 then (-55759048 : Int) else default) else (if code == 15 then (-55759048 : Int) else default)) else (if code < 27 then (if code == 17 then (111518096 : Int) else default) else (if code == 27 then (-55759048 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code < 29 then (if code == 28 then (-27879524 : Int) else default) else (if code == 29 then (-27879524 : Int) else default)) else (if code < 31 then (if code == 30 then (-27879524 : Int) else default) else (if code == 31 then (-223036192 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 32 then (167277144 : Int) else default) else (if code == 33 then (-27879524 : Int) else default)) else (if code < 35 then (if code == 34 then (167277144 : Int) else default) else (if code == 35 then (27879524 : Int) else default))))

private def g45_27 (code : Nat) : Int :=
  if code < 28 then (if code < 11 then (if code < 3 then (if code < 1 then (if code == 0 then (69698810 : Int) else default) else (if code == 1 then (-13939762 : Int) else default)) else (if code < 9 then (if code == 3 then (-13939762 : Int) else default) else (if code == 9 then (13939762 : Int) else default))) else (if code < 17 then (if code < 15 then (if code == 11 then (27879524 : Int) else default) else (if code == 15 then (27879524 : Int) else default)) else (if code < 27 then (if code == 17 then (-55759048 : Int) else default) else (if code == 27 then (27879524 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code < 29 then (if code == 28 then (13939762 : Int) else default) else (if code == 29 then (13939762 : Int) else default)) else (if code < 31 then (if code == 30 then (13939762 : Int) else default) else (if code == 31 then (111518096 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 32 then (-83638572 : Int) else default) else (if code == 33 then (13939762 : Int) else default)) else (if code < 35 then (if code == 34 then (-83638572 : Int) else default) else (if code == 35 then (-13939762 : Int) else default))))

private def g45_28 (code : Nat) : Int :=
  if code < 28 then (if code < 11 then (if code < 3 then (if code < 1 then (if code == 0 then (34849405 : Int) else default) else (if code == 1 then (-6969881 : Int) else default)) else (if code < 9 then (if code == 3 then (-6969881 : Int) else default) else (if code == 9 then (6969881 : Int) else default))) else (if code < 17 then (if code < 15 then (if code == 11 then (13939762 : Int) else default) else (if code == 15 then (13939762 : Int) else default)) else (if code < 27 then (if code == 17 then (-27879524 : Int) else default) else (if code == 27 then (13939762 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code < 29 then (if code == 28 then (6969881 : Int) else default) else (if code == 29 then (6969881 : Int) else default)) else (if code < 31 then (if code == 30 then (6969881 : Int) else default) else (if code == 31 then (55759048 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 32 then (-41819286 : Int) else default) else (if code == 33 then (6969881 : Int) else default)) else (if code < 35 then (if code == 34 then (-41819286 : Int) else default) else (if code == 35 then (-6969881 : Int) else default))))

private def g45_29 (code : Nat) : Int :=
  if code < 28 then (if code < 11 then (if code < 3 then (if code < 1 then (if code == 0 then (34849405 : Int) else default) else (if code == 1 then (-6969881 : Int) else default)) else (if code < 9 then (if code == 3 then (-6969881 : Int) else default) else (if code == 9 then (6969881 : Int) else default))) else (if code < 17 then (if code < 15 then (if code == 11 then (13939762 : Int) else default) else (if code == 15 then (13939762 : Int) else default)) else (if code < 27 then (if code == 17 then (-27879524 : Int) else default) else (if code == 27 then (13939762 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code < 29 then (if code == 28 then (6969881 : Int) else default) else (if code == 29 then (6969881 : Int) else default)) else (if code < 31 then (if code == 30 then (6969881 : Int) else default) else (if code == 31 then (55759048 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 32 then (-41819286 : Int) else default) else (if code == 33 then (6969881 : Int) else default)) else (if code < 35 then (if code == 34 then (-41819286 : Int) else default) else (if code == 35 then (-6969881 : Int) else default))))

private def g45_30 (code : Nat) : Int :=
  if code < 28 then (if code < 11 then (if code < 3 then (if code < 1 then (if code == 0 then (34849405 : Int) else default) else (if code == 1 then (-6969881 : Int) else default)) else (if code < 9 then (if code == 3 then (-6969881 : Int) else default) else (if code == 9 then (6969881 : Int) else default))) else (if code < 17 then (if code < 15 then (if code == 11 then (13939762 : Int) else default) else (if code == 15 then (13939762 : Int) else default)) else (if code < 27 then (if code == 17 then (-27879524 : Int) else default) else (if code == 27 then (13939762 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code < 29 then (if code == 28 then (6969881 : Int) else default) else (if code == 29 then (6969881 : Int) else default)) else (if code < 31 then (if code == 30 then (6969881 : Int) else default) else (if code == 31 then (55759048 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 32 then (-41819286 : Int) else default) else (if code == 33 then (6969881 : Int) else default)) else (if code < 35 then (if code == 34 then (-41819286 : Int) else default) else (if code == 35 then (-6969881 : Int) else default))))

private def g45_31 (code : Nat) : Int :=
  if code < 28 then (if code < 11 then (if code < 3 then (if code < 1 then (if code == 0 then (278795240 : Int) else default) else (if code == 1 then (-55759048 : Int) else default)) else (if code < 9 then (if code == 3 then (-55759048 : Int) else default) else (if code == 9 then (55759048 : Int) else default))) else (if code < 17 then (if code < 15 then (if code == 11 then (111518096 : Int) else default) else (if code == 15 then (111518096 : Int) else default)) else (if code < 27 then (if code == 17 then (-223036192 : Int) else default) else (if code == 27 then (111518096 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code < 29 then (if code == 28 then (55759048 : Int) else default) else (if code == 29 then (55759048 : Int) else default)) else (if code < 31 then (if code == 30 then (55759048 : Int) else default) else (if code == 31 then (446072384 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 32 then (-334554288 : Int) else default) else (if code == 33 then (55759048 : Int) else default)) else (if code < 35 then (if code == 34 then (-334554288 : Int) else default) else (if code == 35 then (-55759048 : Int) else default))))

private def g45_32 (code : Nat) : Int :=
  if code < 28 then (if code < 11 then (if code < 3 then (if code < 1 then (if code == 0 then (-209096430 : Int) else default) else (if code == 1 then (41819286 : Int) else default)) else (if code < 9 then (if code == 3 then (41819286 : Int) else default) else (if code == 9 then (-41819286 : Int) else default))) else (if code < 17 then (if code < 15 then (if code == 11 then (-83638572 : Int) else default) else (if code == 15 then (-83638572 : Int) else default)) else (if code < 27 then (if code == 17 then (167277144 : Int) else default) else (if code == 27 then (-83638572 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code < 29 then (if code == 28 then (-41819286 : Int) else default) else (if code == 29 then (-41819286 : Int) else default)) else (if code < 31 then (if code == 30 then (-41819286 : Int) else default) else (if code == 31 then (-334554288 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 32 then (250915716 : Int) else default) else (if code == 33 then (-41819286 : Int) else default)) else (if code < 35 then (if code == 34 then (250915716 : Int) else default) else (if code == 35 then (41819286 : Int) else default))))

private def g45_33 (code : Nat) : Int :=
  if code < 28 then (if code < 11 then (if code < 3 then (if code < 1 then (if code == 0 then (34849405 : Int) else default) else (if code == 1 then (-6969881 : Int) else default)) else (if code < 9 then (if code == 3 then (-6969881 : Int) else default) else (if code == 9 then (6969881 : Int) else default))) else (if code < 17 then (if code < 15 then (if code == 11 then (13939762 : Int) else default) else (if code == 15 then (13939762 : Int) else default)) else (if code < 27 then (if code == 17 then (-27879524 : Int) else default) else (if code == 27 then (13939762 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code < 29 then (if code == 28 then (6969881 : Int) else default) else (if code == 29 then (6969881 : Int) else default)) else (if code < 31 then (if code == 30 then (6969881 : Int) else default) else (if code == 31 then (55759048 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 32 then (-41819286 : Int) else default) else (if code == 33 then (6969881 : Int) else default)) else (if code < 35 then (if code == 34 then (-41819286 : Int) else default) else (if code == 35 then (-6969881 : Int) else default))))

private def g45_34 (code : Nat) : Int :=
  if code < 28 then (if code < 11 then (if code < 3 then (if code < 1 then (if code == 0 then (-209096430 : Int) else default) else (if code == 1 then (41819286 : Int) else default)) else (if code < 9 then (if code == 3 then (41819286 : Int) else default) else (if code == 9 then (-41819286 : Int) else default))) else (if code < 17 then (if code < 15 then (if code == 11 then (-83638572 : Int) else default) else (if code == 15 then (-83638572 : Int) else default)) else (if code < 27 then (if code == 17 then (167277144 : Int) else default) else (if code == 27 then (-83638572 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code < 29 then (if code == 28 then (-41819286 : Int) else default) else (if code == 29 then (-41819286 : Int) else default)) else (if code < 31 then (if code == 30 then (-41819286 : Int) else default) else (if code == 31 then (-334554288 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 32 then (250915716 : Int) else default) else (if code == 33 then (-41819286 : Int) else default)) else (if code < 35 then (if code == 34 then (250915716 : Int) else default) else (if code == 35 then (41819286 : Int) else default))))

private def g45_35 (code : Nat) : Int :=
  if code < 28 then (if code < 11 then (if code < 3 then (if code < 1 then (if code == 0 then (-34849405 : Int) else default) else (if code == 1 then (6969881 : Int) else default)) else (if code < 9 then (if code == 3 then (6969881 : Int) else default) else (if code == 9 then (-6969881 : Int) else default))) else (if code < 17 then (if code < 15 then (if code == 11 then (-13939762 : Int) else default) else (if code == 15 then (-13939762 : Int) else default)) else (if code < 27 then (if code == 17 then (27879524 : Int) else default) else (if code == 27 then (-13939762 : Int) else default)))) else (if code < 32 then (if code < 30 then (if code < 29 then (if code == 28 then (-6969881 : Int) else default) else (if code == 29 then (-6969881 : Int) else default)) else (if code < 31 then (if code == 30 then (-6969881 : Int) else default) else (if code == 31 then (-55759048 : Int) else default))) else (if code < 34 then (if code < 33 then (if code == 32 then (41819286 : Int) else default) else (if code == 33 then (-6969881 : Int) else default)) else (if code < 35 then (if code == 34 then (41819286 : Int) else default) else (if code == 35 then (6969881 : Int) else default))))

private def pair45 (x y : Nat) : Int := match x with
  | 0 => g45_0 y
  | 1 => g45_1 y
  | 3 => g45_3 y
  | 9 => g45_9 y
  | 11 => g45_11 y
  | 15 => g45_15 y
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
  if code < 15 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (46020092 : Int) else default) else (if code == 1 then (1357638 : Int) else default)) else (if code < 4 then (if code == 3 then (-3715950 : Int) else default) else (if code == 4 then (-22890750 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (41255985 : Int) else default) else (if code == 10 then (10599777 : Int) else default)) else (if code < 14 then (if code == 11 then (-12624531 : Int) else default) else (if code == 14 then (-2024754 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code < 17 then (if code == 15 then (-20532438 : Int) else default) else (if code == 17 then (-23176825 : Int) else default)) else (if code < 29 then (if code == 28 then (29679611 : Int) else default) else (if code == 29 then (62694131 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (61598491 : Int) else default) else (if code == 31 then (-12624531 : Int) else default)) else (if code < 33 then (if code == 32 then (-1596230 : Int) else default) else (if code < 35 then (if code == 33 then (-107117993 : Int) else default) else (if code == 35 then (-22414743 : Int) else default)))))

private def g46_1 (code : Nat) : Int :=
  if code < 15 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (1357638 : Int) else default) else (if code == 1 then (287834378 : Int) else default)) else (if code < 4 then (if code == 3 then (-128731534 : Int) else default) else (if code == 4 then (-142270136 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (252461546 : Int) else default) else (if code == 10 then (1707416 : Int) else default)) else (if code < 14 then (if code == 11 then (8416354 : Int) else default) else (if code == 14 then (10123770 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code < 17 then (if code == 15 then (-301372980 : Int) else default) else (if code == 17 then (73810718 : Int) else default)) else (if code < 29 then (if code == 28 then (-118957542 : Int) else default) else (if code == 29 then (-27306256 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (285427406 : Int) else default) else (if code == 31 then (8416354 : Int) else default)) else (if code < 33 then (if code == 32 then (-4651744 : Int) else default) else (if code < 35 then (if code == 33 then (30600362 : Int) else default) else (if code == 35 then (-89943870 : Int) else default)))))

private def g46_3 (code : Nat) : Int :=
  if code < 15 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-3715950 : Int) else default) else (if code == 1 then (-128731534 : Int) else default)) else (if code < 4 then (if code == 3 then (61328636 : Int) else default) else (if code == 4 then (58986544 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-114082249 : Int) else default) else (if code == 10 then (2183423 : Int) else default)) else (if code < 14 then (if code == 11 then (-4208177 : Int) else default) else (if code == 14 then (-2024754 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code < 17 then (if code == 15 then (126389442 : Int) else default) else (if code == 17 then (-30831097 : Int) else default)) else (if code < 29 then (if code == 28 then (53404509 : Int) else default) else (if code == 29 then (4541735 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (-142713703 : Int) else default) else (if code == 31 then (-4208177 : Int) else default)) else (if code < 33 then (if code == 32 then (14474396 : Int) else default) else (if code < 35 then (if code == 33 then (-15300181 : Int) else default) else (if code == 35 then (51046197 : Int) else default)))))

private def g46_4 (code : Nat) : Int :=
  if code < 15 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-22890750 : Int) else default) else (if code == 1 then (-142270136 : Int) else default)) else (if code < 4 then (if code == 3 then (58986544 : Int) else default) else (if code == 4 then (91699946 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-146795651 : Int) else default) else (if code == 10 then (-12307193 : Int) else default)) else (if code < 14 then (if code == 11 then (4208177 : Int) else default) else (if code == 14 then (-8099016 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code < 17 then (if code == 15 then (174983538 : Int) else default) else (if code == 17 then (-26146913 : Int) else default)) else (if code < 29 then (if code == 28 then (40303971 : Int) else default) else (if code == 29 then (-10900895 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (-151130057 : Int) else default) else (if code == 31 then (4208177 : Int) else default)) else (if code < 33 then (if code == 32 then (-18239006 : Int) else default) else (if code < 35 then (if code == 33 then (52030651 : Int) else default) else (if code == 35 then (38897673 : Int) else default)))))

private def g46_9 (code : Nat) : Int :=
  if code < 15 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (41255985 : Int) else default) else (if code == 1 then (252461546 : Int) else default)) else (if code < 4 then (if code == 3 then (-114082249 : Int) else default) else (if code == 4 then (-146795651 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (256987061 : Int) else default) else (if code == 10 then (12307193 : Int) else default)) else (if code < 14 then (if code == 11 then (-4208177 : Int) else default) else (if code == 14 then (8099016 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code < 17 then (if code == 15 then (-285174948 : Int) else default) else (if code == 17 then (44512148 : Int) else default)) else (if code < 29 then (if code == 28 then (-77034441 : Int) else default) else (if code == 29 then (29266130 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (298051937 : Int) else default) else (if code == 31 then (-4208177 : Int) else default)) else (if code < 33 then (if code == 32 then (-126229 : Int) else default) else (if code < 35 then (if code == 33 then (-70395886 : Int) else default) else (if code == 35 then (-93993378 : Int) else default)))))

private def g46_10 (code : Nat) : Int :=
  if code < 15 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (10599777 : Int) else default) else (if code == 1 then (1707416 : Int) else default)) else (if code < 4 then (if code == 3 then (2183423 : Int) else default) else (if code == 4 then (-12307193 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (12307193 : Int) else default) else (if code == 10 then (6232931 : Int) else default)) else (if code < 14 then (if code == 11 then (-4208177 : Int) else default) else (if code == 14 then (2024754 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code < 17 then (if code == 15 then (-16198032 : Int) else default) else (if code == 17 then (-4366846 : Int) else default)) else (if code < 29 then (if code == 28 then (8575023 : Int) else default) else (if code == 29 then (10758446 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (4208177 : Int) else default) else (if code == 31 then (-4208177 : Int) else default)) else (if code < 33 then (if code == 32 then (12307193 : Int) else default) else (if code < 35 then (if code == 33 then (-33665416 : Int) else default) else (if code == 35 then (4049508 : Int) else default)))))

private def g46_11 (code : Nat) : Int :=
  if code < 17 then (if code < 4 then (if code < 1 then (if code == 0 then (-12624531 : Int) else default) else (if code < 3 then (if code == 1 then (8416354 : Int) else default) else (if code == 3 then (-4208177 : Int) else default))) else (if code < 10 then (if code < 9 then (if code == 4 then (4208177 : Int) else default) else (if code == 9 then (-4208177 : Int) else default)) else (if code < 11 then (if code == 10 then (-4208177 : Int) else default) else (if code == 11 then (4208177 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code == 17 then (8416354 : Int) else default) else (if code < 29 then (if code == 28 then (-12624531 : Int) else default) else (if code == 29 then (-16832708 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (-4208177 : Int) else default) else (if code == 31 then (4208177 : Int) else default)) else (if code < 33 then (if code == 32 then (-4208177 : Int) else default) else (if code == 33 then (33665416 : Int) else default))))

private def g46_14 (code : Nat) : Int :=
  if code < 14 then (if code < 4 then (if code < 1 then (if code == 0 then (-2024754 : Int) else default) else (if code < 3 then (if code == 1 then (10123770 : Int) else default) else (if code == 3 then (-2024754 : Int) else default))) else (if code < 9 then (if code == 4 then (-8099016 : Int) else default) else (if code < 10 then (if code == 9 then (8099016 : Int) else default) else (if code == 10 then (2024754 : Int) else default)))) else (if code < 28 then (if code < 15 then (if code == 14 then (2024754 : Int) else default) else (if code < 17 then (if code == 15 then (-16198032 : Int) else default) else (if code == 17 then (4049508 : Int) else default))) else (if code < 32 then (if code < 29 then (if code == 28 then (-4049508 : Int) else default) else (if code == 29 then (-6074262 : Int) else default)) else (if code < 35 then (if code == 32 then (8099016 : Int) else default) else (if code == 35 then (4049508 : Int) else default))))

private def g46_15 (code : Nat) : Int :=
  if code < 15 then (if code < 4 then (if code < 1 then (if code == 0 then (-20532438 : Int) else default) else (if code < 3 then (if code == 1 then (-301372980 : Int) else default) else (if code == 3 then (126389442 : Int) else default))) else (if code < 10 then (if code < 9 then (if code == 4 then (174983538 : Int) else default) else (if code == 9 then (-285174948 : Int) else default)) else (if code < 14 then (if code == 10 then (-16198032 : Int) else default) else (if code == 14 then (-16198032 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code < 17 then (if code == 15 then (349967076 : Int) else default) else (if code == 17 then (-69126534 : Int) else default)) else (if code < 29 then (if code == 28 then (105857004 : Int) else default) else (if code == 29 then (11863626 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 30 then (-293843760 : Int) else default) else (if code == 32 then (-28061658 : Int) else default)) else (if code < 35 then (if code == 33 then (36730470 : Int) else default) else (if code == 35 then (77795346 : Int) else default))))

private def g46_17 (code : Nat) : Int :=
  if code < 15 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-23176825 : Int) else default) else (if code == 1 then (73810718 : Int) else default)) else (if code < 4 then (if code == 3 then (-30831097 : Int) else default) else (if code == 4 then (-26146913 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (44512148 : Int) else default) else (if code == 10 then (-4366846 : Int) else default)) else (if code < 14 then (if code == 11 then (8416354 : Int) else default) else (if code == 14 then (4049508 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code < 17 then (if code == 15 then (-69126534 : Int) else default) else (if code == 17 then (31053469 : Int) else default)) else (if code < 29 then (if code == 28 then (-45591568 : Int) else default) else (if code == 29 then (-39692195 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (40557606 : Int) else default) else (if code == 31 then (8416354 : Int) else default)) else (if code < 33 then (if code == 32 then (1659933 : Int) else default) else (if code < 35 then (if code == 33 then (61209087 : Int) else default) else (if code == 35 then (-10266219 : Int) else default)))))

private def g46_28 (code : Nat) : Int :=
  if code < 15 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (29679611 : Int) else default) else (if code == 1 then (-118957542 : Int) else default)) else (if code < 4 then (if code == 3 then (53404509 : Int) else default) else (if code == 4 then (40303971 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-77034441 : Int) else default) else (if code == 10 then (8575023 : Int) else default)) else (if code < 14 then (if code == 11 then (-12624531 : Int) else default) else (if code == 14 then (-4049508 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code < 17 then (if code == 15 then (105857004 : Int) else default) else (if code == 17 then (-45591568 : Int) else default)) else (if code < 29 then (if code == 28 then (70459589 : Int) else default) else (if code == 29 then (50403158 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (-85323389 : Int) else default) else (if code == 31 then (-12624531 : Int) else default)) else (if code < 33 then (if code == 32 then (8669989 : Int) else default) else (if code < 35 then (if code == 33 then (-88752758 : Int) else default) else (if code == 35 then (28631454 : Int) else default)))))

private def g46_29 (code : Nat) : Int :=
  if code < 15 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (62694131 : Int) else default) else (if code == 1 then (-27306256 : Int) else default)) else (if code < 4 then (if code == 3 then (4541735 : Int) else default) else (if code == 4 then (-10900895 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (29266130 : Int) else default) else (if code == 10 then (10758446 : Int) else default)) else (if code < 14 then (if code == 11 then (-16832708 : Int) else default) else (if code == 14 then (-6074262 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code < 17 then (if code == 15 then (11863626 : Int) else default) else (if code == 17 then (-39692195 : Int) else default)) else (if code < 29 then (if code == 28 then (50403158 : Int) else default) else (if code == 29 then (91675363 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (65806668 : Int) else default) else (if code == 31 then (-16832708 : Int) else default)) else (if code < 33 then (if code == 32 then (-13586085 : Int) else default) else (if code < 35 then (if code == 33 then (-140783409 : Int) else default) else (if code == 35 then (-30513759 : Int) else default)))))

private def g46_30 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (61598491 : Int) else default) else (if code == 1 then (285427406 : Int) else default)) else (if code < 4 then (if code == 3 then (-142713703 : Int) else default) else (if code == 4 then (-151130057 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (298051937 : Int) else default) else (if code == 10 then (4208177 : Int) else default)) else (if code < 15 then (if code == 11 then (-4208177 : Int) else default) else (if code == 15 then (-293843760 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code < 28 then (if code == 17 then (40557606 : Int) else default) else (if code == 28 then (-85323389 : Int) else default)) else (if code < 30 then (if code == 29 then (65806668 : Int) else default) else (if code == 30 then (395999857 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (-4208177 : Int) else default) else (if code == 32 then (-44765783 : Int) else default)) else (if code < 35 then (if code == 33 then (-82639376 : Int) else default) else (if code == 35 then (-146921880 : Int) else default))))

private def g46_31 (code : Nat) : Int :=
  if code < 17 then (if code < 4 then (if code < 1 then (if code == 0 then (-12624531 : Int) else default) else (if code < 3 then (if code == 1 then (8416354 : Int) else default) else (if code == 3 then (-4208177 : Int) else default))) else (if code < 10 then (if code < 9 then (if code == 4 then (4208177 : Int) else default) else (if code == 9 then (-4208177 : Int) else default)) else (if code < 11 then (if code == 10 then (-4208177 : Int) else default) else (if code == 11 then (4208177 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code == 17 then (8416354 : Int) else default) else (if code < 29 then (if code == 28 then (-12624531 : Int) else default) else (if code == 29 then (-16832708 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (-4208177 : Int) else default) else (if code == 31 then (4208177 : Int) else default)) else (if code < 33 then (if code == 32 then (-4208177 : Int) else default) else (if code == 33 then (33665416 : Int) else default))))

private def g46_32 (code : Nat) : Int :=
  if code < 15 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-1596230 : Int) else default) else (if code == 1 then (-4651744 : Int) else default)) else (if code < 4 then (if code == 3 then (14474396 : Int) else default) else (if code == 4 then (-18239006 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-126229 : Int) else default) else (if code == 10 then (12307193 : Int) else default)) else (if code < 14 then (if code == 11 then (-4208177 : Int) else default) else (if code == 14 then (8099016 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code < 17 then (if code == 15 then (-28061658 : Int) else default) else (if code == 17 then (1659933 : Int) else default)) else (if code < 29 then (if code == 28 then (8669989 : Int) else default) else (if code == 29 then (-13586085 : Int) else default))) else (if code < 32 then (if code < 31 then (if code == 30 then (-44765783 : Int) else default) else (if code == 31 then (-4208177 : Int) else default)) else (if code < 33 then (if code == 32 then (42725986 : Int) else default) else (if code < 35 then (if code == 33 then (-27543671 : Int) else default) else (if code == 35 then (34563267 : Int) else default)))))

private def g46_33 (code : Nat) : Int :=
  if code < 17 then (if code < 9 then (if code < 3 then (if code < 1 then (if code == 0 then (-107117993 : Int) else default) else (if code == 1 then (30600362 : Int) else default)) else (if code < 4 then (if code == 3 then (-15300181 : Int) else default) else (if code == 4 then (52030651 : Int) else default))) else (if code < 11 then (if code < 10 then (if code == 9 then (-70395886 : Int) else default) else (if code == 10 then (-33665416 : Int) else default)) else (if code < 15 then (if code == 11 then (33665416 : Int) else default) else (if code == 15 then (36730470 : Int) else default)))) else (if code < 31 then (if code < 29 then (if code < 28 then (if code == 17 then (61209087 : Int) else default) else (if code == 28 then (-88752758 : Int) else default)) else (if code < 30 then (if code == 29 then (-140783409 : Int) else default) else (if code == 30 then (-82639376 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 31 then (33665416 : Int) else default) else (if code == 32 then (-27543671 : Int) else default)) else (if code < 35 then (if code == 33 then (275445073 : Int) else default) else (if code == 35 then (18365235 : Int) else default))))

private def g46_35 (code : Nat) : Int :=
  if code < 15 then (if code < 4 then (if code < 1 then (if code == 0 then (-22414743 : Int) else default) else (if code < 3 then (if code == 1 then (-89943870 : Int) else default) else (if code == 3 then (51046197 : Int) else default))) else (if code < 10 then (if code < 9 then (if code == 4 then (38897673 : Int) else default) else (if code == 9 then (-93993378 : Int) else default)) else (if code < 14 then (if code == 10 then (4049508 : Int) else default) else (if code == 14 then (4049508 : Int) else default)))) else (if code < 30 then (if code < 28 then (if code < 17 then (if code == 15 then (77795346 : Int) else default) else (if code == 17 then (-10266219 : Int) else default)) else (if code < 29 then (if code == 28 then (28631454 : Int) else default) else (if code == 29 then (-30513759 : Int) else default))) else (if code < 33 then (if code < 32 then (if code == 30 then (-146921880 : Int) else default) else (if code == 32 then (34563267 : Int) else default)) else (if code < 35 then (if code == 33 then (18365235 : Int) else default) else (if code == 35 then (63194721 : Int) else default))))

private def pair46 (x y : Nat) : Int := match x with
  | 0 => g46_0 y
  | 1 => g46_1 y
  | 3 => g46_3 y
  | 4 => g46_4 y
  | 9 => g46_9 y
  | 10 => g46_10 y
  | 11 => g46_11 y
  | 14 => g46_14 y
  | 15 => g46_15 y
  | 17 => g46_17 y
  | 28 => g46_28 y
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
  | 11 => pair11 x y
  | 15 => pair15 x y
  | 16 => pair16 x y
  | 21 => pair21 x y
  | 22 => pair22 x y
  | 23 => pair23 x y
  | 45 => pair45 x y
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

end CH.CompromiseGeneric.Cases.n51_d17_h20_rpooled
