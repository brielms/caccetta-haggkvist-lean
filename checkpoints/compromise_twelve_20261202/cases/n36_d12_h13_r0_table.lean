import checkpoints.compromise_generic_20261201.cg_TwoGroupTable

namespace CH.CompromiseGeneric.Cases.n36_d12_h13_r0
open BudgetTable Four

def shape : Shape := ⟨12,13,10,0,true⟩

private def w0 : TwoGroup.Weights := ⟨⟨7532766,0,6962581,-11580577,0,0,0⟩,0,0,0⟩
private def w1 : TwoGroup.Weights := ⟨⟨0,0,0,-7103936,0,0,0⟩,0,0,0⟩
private def w2 : TwoGroup.Weights := ⟨⟨0,0,0,-1065138,0,0,0⟩,245938,0,0⟩
private def w4 : TwoGroup.Weights := ⟨⟨0,0,0,-8391997,0,0,0⟩,0,45767,0⟩
private def w5 : TwoGroup.Weights := ⟨⟨0,0,0,-5126057,0,0,0⟩,0,0,0⟩
private def w8 : TwoGroup.Weights := ⟨⟨0,0,0,-1309470,0,0,0⟩,1741747,0,1486508⟩
private def w9 : TwoGroup.Weights := ⟨⟨8364809,0,0,-2287740,0,0,0⟩,0,0,0⟩
private def w10 : TwoGroup.Weights := ⟨⟨-3103540,0,0,299864,0,0,0⟩,0,0,0⟩
private def w11 : TwoGroup.Weights := ⟨⟨81828,0,-1817748,2953141,0,0,0⟩,559057,0,0⟩
private def w12 : TwoGroup.Weights := ⟨⟨-304738,0,0,-2065560,0,0,0⟩,0,0,0⟩
private def w13 : TwoGroup.Weights := ⟨⟨-300055,0,0,0,0,0,0⟩,0,0,0⟩
private def w14 : TwoGroup.Weights := ⟨⟨0,0,0,228170,0,0,0⟩,0,0,0⟩
private def w15 : TwoGroup.Weights := ⟨⟨0,0,0,-1357013,0,0,0⟩,1108745,0,0⟩
private def w17 : TwoGroup.Weights := ⟨⟨0,0,0,-365189,0,0,0⟩,63598,0,0⟩
private def w54 : TwoGroup.Weights := ⟨⟨1950055,0,1505133,-1663094,0,0,0⟩,0,219852,4325715⟩
private def w55 : TwoGroup.Weights := ⟨⟨171507,0,0,-889785,0,0,0⟩,0,975792,0⟩
private def w56 : TwoGroup.Weights := ⟨⟨0,0,0,-1802034,0,0,0⟩,0,0,2927376⟩
private def w57 : TwoGroup.Weights := ⟨⟨0,0,0,-2526901,0,0,0⟩,988349,0,1755648⟩
private def w58 : TwoGroup.Weights := ⟨⟨-3321652,0,0,-263131,0,0,0⟩,0,0,0⟩
private def w59 : TwoGroup.Weights := ⟨⟨0,0,0,-2245489,0,0,0⟩,1872453,0,0⟩
private def w63 : TwoGroup.Weights := ⟨⟨3723461,0,4423998,-1854808,0,0,0⟩,0,0,0⟩
private def w64 : TwoGroup.Weights := ⟨⟨-4802323,0,0,0,0,0,0⟩,0,0,0⟩
private def w65 : TwoGroup.Weights := ⟨⟨0,0,0,-2451601,0,0,0⟩,0,0,0⟩
private def w66 : TwoGroup.Weights := ⟨⟨3458715,0,1515100,-258328,0,0,0⟩,0,0,0⟩
private def w68 : TwoGroup.Weights := ⟨⟨0,0,0,-1183689,0,0,0⟩,0,0,0⟩
private def w81 : TwoGroup.Weights := ⟨⟨-766499,0,1449337,-2795525,0,0,0⟩,0,0,0⟩
private def w82 : TwoGroup.Weights := ⟨⟨-68321,0,0,-2022216,0,0,0⟩,0,0,0⟩
private def w83 : TwoGroup.Weights := ⟨⟨0,0,0,-3384137,0,0,0⟩,269841,0,0⟩
private def w87 : TwoGroup.Weights := ⟨⟨0,0,0,-3946649,0,0,0⟩,0,0,0⟩
private def w88 : TwoGroup.Weights := ⟨⟨0,0,-3263718,-2914354,0,0,0⟩,0,0,0⟩
private def w89 : TwoGroup.Weights := ⟨⟨0,0,0,-1543001,0,0,0⟩,0,0,0⟩
private def w99 : TwoGroup.Weights := ⟨⟨240689,0,3359735,-1234370,0,0,0⟩,0,0,0⟩
private def w100 : TwoGroup.Weights := ⟨⟨398067,0,0,0,0,0,0⟩,0,0,0⟩
private def w101 : TwoGroup.Weights := ⟨⟨0,0,0,-1361921,0,0,0⟩,0,0,0⟩
private def w105 : TwoGroup.Weights := ⟨⟨0,0,-1070938,723354,0,0,0⟩,107138,0,0⟩
private def w106 : TwoGroup.Weights := ⟨⟨-750917,0,0,0,0,0,0⟩,0,0,0⟩
private def w107 : TwoGroup.Weights := ⟨⟨0,0,0,-3421618,0,0,0⟩,673577,0,0⟩
private def w270 : TwoGroup.Weights := ⟨⟨0,0,0,-4752478,0,0,0⟩,0,2443479,0⟩
private def w271 : TwoGroup.Weights := ⟨⟨-18129,0,-1051857,-1843284,0,0,0⟩,0,1585062,0⟩
private def w274 : TwoGroup.Weights := ⟨⟨0,0,0,0,0,0,0⟩,0,0,1887256⟩
private def w279 : TwoGroup.Weights := ⟨⟨0,0,974570,0,0,0,0⟩,0,1080134,0⟩
private def w280 : TwoGroup.Weights := ⟨⟨-1823387,0,250116,-895242,0,0,0⟩,0,0,0⟩
private def w282 : TwoGroup.Weights := ⟨⟨913837,0,651811,-3226488,0,0,0⟩,0,1610395,0⟩
private def w283 : TwoGroup.Weights := ⟨⟨0,0,1128190,-1546689,0,0,0⟩,425654,0,0⟩
private def w297 : TwoGroup.Weights := ⟨⟨0,0,2172259,-2006448,0,0,0⟩,0,0,0⟩
private def w298 : TwoGroup.Weights := ⟨⟨-484721,0,4266534,-5332596,0,0,0⟩,997420,0,0⟩
private def w303 : TwoGroup.Weights := ⟨⟨0,0,0,101985,0,0,0⟩,0,765035,0⟩
private def w304 : TwoGroup.Weights := ⟨⟨792110,0,-1830091,-1488308,0,0,0⟩,0,0,0⟩
private def w306 : TwoGroup.Weights := ⟨⟨-2219714,0,1449474,-2257844,0,0,0⟩,0,1009364,0⟩
private def w307 : TwoGroup.Weights := ⟨⟨-1719695,0,0,-1651173,0,0,0⟩,0,0,0⟩
private def w312 : TwoGroup.Weights := ⟨⟨-137250,0,-2427850,-4337887,0,0,0⟩,0,0,0⟩
private def w315 : TwoGroup.Weights := ⟨⟨-3758543,0,5272695,-6073825,0,0,0⟩,1136061,0,2352148⟩
private def w316 : TwoGroup.Weights := ⟨⟨-2837184,0,6738778,-10724385,0,0,0⟩,2182919,0,0⟩
private def w321 : TwoGroup.Weights := ⟨⟨5452632,0,1966742,-9569036,0,0,0⟩,0,444633,0⟩
private def w322 : TwoGroup.Weights := ⟨⟨178256,0,1515609,-4627420,0,0,0⟩,467291,0,2154624⟩
private def w405 : TwoGroup.Weights := ⟨⟨0,0,0,-1159600,0,0,0⟩,6909,0,513319⟩
private def w407 : TwoGroup.Weights := ⟨⟨-2296207,0,-327349,-2314884,0,0,0⟩,6909,0,513319⟩
private def w413 : TwoGroup.Weights := ⟨⟨0,0,0,-3477078,0,0,0⟩,0,0,513319⟩
private def w414 : TwoGroup.Weights := ⟨⟨-1963521,0,1768394,-76030,0,0,0⟩,0,0,0⟩
private def w416 : TwoGroup.Weights := ⟨⟨-408122,0,-66299,-415054,0,0,0⟩,0,0,0⟩
private def w420 : TwoGroup.Weights := ⟨⟨-768363,0,1131559,-1231314,0,0,0⟩,0,0,0⟩
private def w422 : TwoGroup.Weights := ⟨⟨787036,0,-703133,-1570338,0,0,0⟩,0,0,0⟩
private def w864 : TwoGroup.Weights := ⟨⟨0,0,0,-393919,3286847,0,0⟩,0,0,0⟩
private def w866 : TwoGroup.Weights := ⟨⟨0,0,0,-3596181,626654,0,0⟩,0,0,0⟩
private def w872 : TwoGroup.Weights := ⟨⟨0,0,0,-1305676,0,0,0⟩,0,0,0⟩
private def w875 : TwoGroup.Weights := ⟨⟨0,0,0,-5282764,0,0,0⟩,0,0,0⟩
private def w879 : TwoGroup.Weights := ⟨⟨0,0,0,-352525,0,0,0⟩,0,0,0⟩
private def w918 : TwoGroup.Weights := ⟨⟨3693078,0,2354593,-1561623,1033129,0,0⟩,0,0,0⟩
private def w920 : TwoGroup.Weights := ⟨⟨0,0,0,-6619857,0,0,0⟩,0,0,0⟩
private def w921 : TwoGroup.Weights := ⟨⟨0,0,0,-60288,0,0,0⟩,0,0,0⟩
private def w923 : TwoGroup.Weights := ⟨⟨0,0,0,-5959346,0,0,0⟩,0,0,0⟩
private def w924 : TwoGroup.Weights := ⟨⟨0,0,0,-6045820,0,0,0⟩,0,0,0⟩
private def w926 : TwoGroup.Weights := ⟨⟨0,0,0,-7667495,1324930,0,0⟩,0,0,0⟩
private def w927 : TwoGroup.Weights := ⟨⟨0,0,0,-550870,0,0,0⟩,0,0,0⟩
private def w929 : TwoGroup.Weights := ⟨⟨-1295590,0,0,-2911916,0,0,0⟩,0,0,0⟩
private def w935 : TwoGroup.Weights := ⟨⟨0,0,0,-1685653,0,0,0⟩,0,0,0⟩
private def w945 : TwoGroup.Weights := ⟨⟨0,0,0,-494238,0,0,0⟩,0,0,0⟩
private def w947 : TwoGroup.Weights := ⟨⟨0,0,0,-1393508,2817645,0,0⟩,0,0,0⟩
private def w948 : TwoGroup.Weights := ⟨⟨0,0,0,-2761276,0,0,0⟩,0,0,0⟩
private def w950 : TwoGroup.Weights := ⟨⟨0,0,0,-4390933,0,0,0⟩,0,0,0⟩
private def w951 : TwoGroup.Weights := ⟨⟨0,0,0,-6897499,0,0,0⟩,0,0,0⟩
private def w953 : TwoGroup.Weights := ⟨⟨0,0,0,-7204674,1729614,0,0⟩,0,0,0⟩
private def w963 : TwoGroup.Weights := ⟨⟨0,0,0,174672,109731,0,0⟩,0,0,0⟩
private def w969 : TwoGroup.Weights := ⟨⟨0,0,0,-3072800,0,0,0⟩,0,0,0⟩
private def w971 : TwoGroup.Weights := ⟨⟨0,0,0,-4204723,0,0,0⟩,0,0,0⟩
private def w1134 : TwoGroup.Weights := ⟨⟨-111526,0,4659548,-1137661,0,0,0⟩,0,0,0⟩
private def w1135 : TwoGroup.Weights := ⟨⟨0,0,0,-2424217,3301215,0,0⟩,0,0,0⟩
private def w1136 : TwoGroup.Weights := ⟨⟨0,0,0,-8839078,252799,0,0⟩,0,0,0⟩
private def w1138 : TwoGroup.Weights := ⟨⟨0,0,0,2395849,4185872,0,0⟩,0,0,0⟩
private def w1139 : TwoGroup.Weights := ⟨⟨0,0,0,-9794553,0,0,0⟩,0,0,0⟩
private def w1142 : TwoGroup.Weights := ⟨⟨0,0,0,-421472,4412658,0,0⟩,0,0,0⟩
private def w1143 : TwoGroup.Weights := ⟨⟨-4558486,0,11871467,0,0,0,0⟩,0,0,0⟩
private def w1144 : TwoGroup.Weights := ⟨⟨-4514292,0,-5141100,470731,0,0,0⟩,0,0,0⟩
private def w1145 : TwoGroup.Weights := ⟨⟨-2150818,0,-716980,-4472779,0,0,0⟩,0,0,0⟩
private def w1146 : TwoGroup.Weights := ⟨⟨1278344,0,4300888,-716735,0,0,0⟩,0,0,0⟩
private def w1147 : TwoGroup.Weights := ⟨⟨5149551,0,4599511,-1880063,1128145,0,0⟩,0,0,0⟩
private def w1149 : TwoGroup.Weights := ⟨⟨0,0,0,-1409052,0,0,0⟩,0,0,0⟩
private def w1151 : TwoGroup.Weights := ⟨⟨0,0,0,5301642,0,0,0⟩,0,0,0⟩
private def w1161 : TwoGroup.Weights := ⟨⟨0,0,1087746,0,1147426,0,0⟩,0,0,0⟩
private def w1162 : TwoGroup.Weights := ⟨⟨-2859982,0,-1235728,1455969,0,0,0⟩,0,0,0⟩
private def w1163 : TwoGroup.Weights := ⟨⟨0,0,0,340592,7324734,0,0⟩,0,0,0⟩
private def w1164 : TwoGroup.Weights := ⟨⟨0,0,0,-3965813,0,0,0⟩,0,0,0⟩
private def w1165 : TwoGroup.Weights := ⟨⟨-1767937,0,-1235728,2337644,0,0,0⟩,0,0,0⟩
private def w1166 : TwoGroup.Weights := ⟨⟨0,0,0,-3024871,0,0,0⟩,0,0,0⟩
private def w1167 : TwoGroup.Weights := ⟨⟨0,0,0,-1354197,0,0,0⟩,0,0,0⟩
private def w1168 : TwoGroup.Weights := ⟨⟨-3468033,0,-1501910,-3272103,0,0,0⟩,0,0,0⟩
private def w1169 : TwoGroup.Weights := ⟨⟨0,0,0,-5037595,0,0,0⟩,0,0,0⟩
private def w1170 : TwoGroup.Weights := ⟨⟨-2074539,0,2917604,-2225669,0,0,0⟩,0,0,0⟩
private def w1171 : TwoGroup.Weights := ⟨⟨0,0,0,-1363069,0,0,0⟩,0,0,0⟩
private def w1172 : TwoGroup.Weights := ⟨⟨0,0,0,-6345774,0,0,0⟩,0,0,0⟩
private def w1173 : TwoGroup.Weights := ⟨⟨-1998661,0,1505899,-1740144,0,0,0⟩,0,0,0⟩
private def w1174 : TwoGroup.Weights := ⟨⟨-1223990,0,0,-1205187,0,0,0⟩,0,0,0⟩
private def w1175 : TwoGroup.Weights := ⟨⟨0,0,0,-205834,1456875,0,0⟩,0,0,0⟩
private def w1176 : TwoGroup.Weights := ⟨⟨0,0,0,-6522424,0,0,0⟩,0,0,0⟩
private def w1178 : TwoGroup.Weights := ⟨⟨0,0,0,-3556339,0,0,0⟩,0,0,0⟩
private def w1179 : TwoGroup.Weights := ⟨⟨0,0,207301,0,265775,0,0⟩,0,0,0⟩
private def w1180 : TwoGroup.Weights := ⟨⟨-3389039,0,0,-1925917,8468680,0,0⟩,0,0,0⟩
private def w1181 : TwoGroup.Weights := ⟨⟨0,0,0,-3148893,10560555,0,0⟩,0,0,0⟩
private def w1182 : TwoGroup.Weights := ⟨⟨-1482421,0,0,-856988,366812,0,0⟩,0,0,0⟩
private def w1183 : TwoGroup.Weights := ⟨⟨0,0,1493916,-109840,5863912,0,0⟩,0,0,0⟩
private def w1185 : TwoGroup.Weights := ⟨⟨0,0,577800,-460769,0,0,0⟩,0,0,0⟩
private def w1186 : TwoGroup.Weights := ⟨⟨0,0,5317349,0,4438876,0,0⟩,0,0,0⟩
private def w1187 : TwoGroup.Weights := ⟨⟨0,0,0,0,7622722,0,0⟩,0,0,0⟩
private def w1269 : TwoGroup.Weights := ⟨⟨0,0,0,-5364226,1803121,0,0⟩,0,0,0⟩
private def w1270 : TwoGroup.Weights := ⟨⟨-6283289,0,1030633,0,1988730,0,0⟩,0,0,0⟩
private def w1271 : TwoGroup.Weights := ⟨⟨-1073833,0,0,0,0,0,0⟩,0,0,0⟩
private def w1273 : TwoGroup.Weights := ⟨⟨0,0,0,1625823,1988730,0,0⟩,0,0,0⟩
private def w1274 : TwoGroup.Weights := ⟨⟨-1194258,0,2989522,-1545049,0,0,0⟩,0,0,0⟩
private def w1278 : TwoGroup.Weights := ⟨⟨0,0,2298094,0,0,0,0⟩,0,0,0⟩
private def w1279 : TwoGroup.Weights := ⟨⟨-163216,0,-168626,569488,0,0,0⟩,0,0,0⟩
private def w1280 : TwoGroup.Weights := ⟨⟨-9211060,0,-1598998,0,0,0,0⟩,0,0,0⟩
private def w1281 : TwoGroup.Weights := ⟨⟨-7394615,0,2532536,-3495521,0,0,0⟩,0,0,0⟩
private def w1282 : TwoGroup.Weights := ⟨⟨0,0,-1145679,-1389069,0,0,0⟩,0,0,0⟩
private def w1283 : TwoGroup.Weights := ⟨⟨-944407,0,1605093,-381754,593625,0,0⟩,0,0,0⟩
private def w1284 : TwoGroup.Weights := ⟨⟨-191757,0,962678,-1404409,0,0,0⟩,0,0,0⟩
private def w1286 : TwoGroup.Weights := ⟨⟨-3826276,0,0,0,1090175,0,0⟩,0,0,0⟩
private def w1296 : TwoGroup.Weights := ⟨⟨0,0,0,535708,0,0,0⟩,0,0,0⟩
private def w1306 : TwoGroup.Weights := ⟨⟨0,0,0,-2958306,0,0,0⟩,1396159,0,0⟩
private def w1308 : TwoGroup.Weights := ⟨⟨0,0,0,-2142045,0,0,0⟩,0,0,0⟩
private def w1309 : TwoGroup.Weights := ⟨⟨0,0,0,-1351969,0,0,0⟩,0,0,0⟩
private def w1350 : TwoGroup.Weights := ⟨⟨0,0,0,-766445,0,0,0⟩,0,0,0⟩
private def w1351 : TwoGroup.Weights := ⟨⟨0,0,0,96710,75878,0,0⟩,0,0,0⟩
private def w1353 : TwoGroup.Weights := ⟨⟨0,0,0,1236511,0,0,0⟩,0,224012,0⟩
private def w1354 : TwoGroup.Weights := ⟨⟨0,0,0,5038188,0,0,0⟩,0,0,0⟩
private def w1356 : TwoGroup.Weights := ⟨⟨0,0,0,-5218354,0,0,0⟩,0,0,0⟩
private def w1357 : TwoGroup.Weights := ⟨⟨0,0,0,-4657446,0,0,0⟩,0,0,0⟩
private def w1359 : TwoGroup.Weights := ⟨⟨0,0,0,28984,0,0,0⟩,0,0,0⟩
private def w1362 : TwoGroup.Weights := ⟨⟨0,0,0,1542790,0,0,0⟩,0,0,0⟩
private def w1363 : TwoGroup.Weights := ⟨⟨0,0,0,-360385,0,0,0⟩,0,0,0⟩
private def w1365 : TwoGroup.Weights := ⟨⟨0,0,0,-4313193,0,0,0⟩,0,0,0⟩
private def w1377 : TwoGroup.Weights := ⟨⟨-1373325,0,127367,-211130,0,0,0⟩,0,0,0⟩
private def w1378 : TwoGroup.Weights := ⟨⟨0,0,0,-112602,0,0,0⟩,0,0,0⟩
private def w1380 : TwoGroup.Weights := ⟨⟨0,0,0,857317,0,0,0⟩,0,0,0⟩
private def w1381 : TwoGroup.Weights := ⟨⟨0,0,0,-918346,0,0,0⟩,0,0,0⟩
private def w1383 : TwoGroup.Weights := ⟨⟨0,0,0,-955845,0,0,0⟩,0,0,0⟩
private def w1384 : TwoGroup.Weights := ⟨⟨0,0,0,-857317,0,0,0⟩,0,0,0⟩
private def w1395 : TwoGroup.Weights := ⟨⟨0,0,0,-181201,0,0,0⟩,0,0,0⟩
private def w1396 : TwoGroup.Weights := ⟨⟨-912519,0,-451262,-201730,0,0,0⟩,44564,0,0⟩
private def w1399 : TwoGroup.Weights := ⟨⟨0,0,0,-1775663,0,0,0⟩,0,0,0⟩
private def w1401 : TwoGroup.Weights := ⟨⟨0,0,0,-98528,0,0,0⟩,0,0,0⟩
private def w1567 : TwoGroup.Weights := ⟨⟨0,0,0,0,0,0,0⟩,0,91482,0⟩
private def w1568 : TwoGroup.Weights := ⟨⟨0,0,0,-1887683,3228035,0,0⟩,0,0,0⟩
private def w1570 : TwoGroup.Weights := ⟨⟨0,0,0,0,0,0,0⟩,0,1124950,0⟩
private def w1571 : TwoGroup.Weights := ⟨⟨0,0,0,-5243461,0,0,0⟩,0,0,0⟩
private def w1574 : TwoGroup.Weights := ⟨⟨0,0,0,-1328759,0,0,0⟩,0,0,0⟩
private def w1575 : TwoGroup.Weights := ⟨⟨0,0,0,3311393,0,0,0⟩,0,0,0⟩
private def w1576 : TwoGroup.Weights := ⟨⟨0,0,0,806202,0,0,0⟩,0,0,0⟩
private def w1577 : TwoGroup.Weights := ⟨⟨0,0,0,-4866590,0,0,0⟩,0,0,0⟩
private def w1578 : TwoGroup.Weights := ⟨⟨0,0,0,0,0,0,0⟩,0,1283359,0⟩
private def w1579 : TwoGroup.Weights := ⟨⟨0,0,0,2567806,0,0,0⟩,0,1388610,0⟩
private def w1580 : TwoGroup.Weights := ⟨⟨0,0,0,-2822195,0,0,0⟩,0,0,0⟩
private def w1581 : TwoGroup.Weights := ⟨⟨0,0,0,-603626,0,0,0⟩,0,0,0⟩
private def w1593 : TwoGroup.Weights := ⟨⟨-946116,0,2035001,0,0,0,0⟩,0,0,0⟩
private def w1594 : TwoGroup.Weights := ⟨⟨0,0,0,1714675,0,0,0⟩,0,476331,0⟩
private def w1596 : TwoGroup.Weights := ⟨⟨0,0,0,496690,0,0,0⟩,0,0,0⟩
private def w1597 : TwoGroup.Weights := ⟨⟨0,0,0,4190321,0,0,0⟩,0,0,0⟩
private def w1599 : TwoGroup.Weights := ⟨⟨0,0,0,54751,0,0,0⟩,0,0,0⟩
private def w1602 : TwoGroup.Weights := ⟨⟨0,0,0,-1393508,0,0,0⟩,0,0,0⟩
private def w1603 : TwoGroup.Weights := ⟨⟨0,0,0,-900078,0,0,0⟩,0,0,0⟩
private def w1604 : TwoGroup.Weights := ⟨⟨-3211995,0,-1739186,-3621481,0,0,0⟩,0,0,0⟩
private def w1606 : TwoGroup.Weights := ⟨⟨0,0,0,-1522053,0,0,0⟩,0,736375,0⟩
private def w1607 : TwoGroup.Weights := ⟨⟨0,0,0,266815,0,0,0⟩,0,0,0⟩
private def w1608 : TwoGroup.Weights := ⟨⟨0,0,0,-1338757,0,0,0⟩,0,0,0⟩
private def w1610 : TwoGroup.Weights := ⟨⟨0,0,0,-6457675,0,0,0⟩,0,0,0⟩
private def w1612 : TwoGroup.Weights := ⟨⟨-1697028,0,1171190,0,0,0,0⟩,0,652175,0⟩
private def w1613 : TwoGroup.Weights := ⟨⟨0,0,0,-3105137,0,0,0⟩,0,0,0⟩
private def w1614 : TwoGroup.Weights := ⟨⟨0,0,0,-2169422,5027376,0,0⟩,0,0,0⟩
private def w1615 : TwoGroup.Weights := ⟨⟨0,0,0,0,0,0,0⟩,0,1079114,0⟩
private def w1617 : TwoGroup.Weights := ⟨⟨0,0,0,1575089,0,0,0⟩,0,0,0⟩
private def w1618 : TwoGroup.Weights := ⟨⟨0,0,0,0,0,0,0⟩,0,2405487,0⟩
private def w1619 : TwoGroup.Weights := ⟨⟨0,0,0,-5046713,0,0,0⟩,0,0,0⟩
private def w1701 : TwoGroup.Weights := ⟨⟨-2018320,0,0,0,0,0,0⟩,0,0,0⟩
private def w1702 : TwoGroup.Weights := ⟨⟨0,0,0,-1437806,20335,0,0⟩,0,0,0⟩
private def w1703 : TwoGroup.Weights := ⟨⟨0,0,0,-1370636,967266,0,0⟩,0,0,0⟩
private def w1705 : TwoGroup.Weights := ⟨⟨0,0,0,2243405,788524,0,0⟩,0,0,0⟩
private def w1706 : TwoGroup.Weights := ⟨⟨0,0,0,-1437806,0,0,0⟩,0,0,0⟩
private def w1709 : TwoGroup.Weights := ⟨⟨0,0,0,-1370636,238114,0,0⟩,0,0,0⟩
private def w1710 : TwoGroup.Weights := ⟨⟨-4914754,0,0,0,0,0,0⟩,0,0,0⟩
private def w1711 : TwoGroup.Weights := ⟨⟨-1403436,0,0,1256213,0,0,0⟩,0,0,0⟩
private def w1712 : TwoGroup.Weights := ⟨⟨-720283,0,2472587,0,0,0,0⟩,0,0,0⟩
private def w1713 : TwoGroup.Weights := ⟨⟨-2444428,0,-1414411,-835359,0,0,0⟩,0,0,0⟩
private def w1714 : TwoGroup.Weights := ⟨⟨0,0,2806309,1899408,0,0,0⟩,0,0,0⟩
private def w1715 : TwoGroup.Weights := ⟨⟨0,0,0,-67171,0,0,0⟩,0,0,0⟩
private def w1716 : TwoGroup.Weights := ⟨⟨0,0,0,-887246,0,0,0⟩,0,0,0⟩

private def part0 (code : Nat) : TwoGroup.Weights :=
  if code < 15 then (if code < 9 then (if code < 4 then (if code < 1 then (if code == 0 then w0 else default) else (if code < 2 then (if code == 1 then w1 else default) else (if code == 2 then w2 else default))) else (if code < 5 then (if code == 4 then w4 else default) else (if code < 8 then (if code == 5 then w5 else default) else (if code == 8 then w8 else default)))) else (if code < 12 then (if code < 10 then (if code == 9 then w9 else default) else (if code < 11 then (if code == 10 then w10 else default) else (if code == 11 then w11 else default))) else (if code < 13 then (if code == 12 then w12 else default) else (if code < 14 then (if code == 13 then w13 else default) else (if code == 14 then w14 else default))))) else (if code < 58 then (if code < 55 then (if code < 17 then (if code == 15 then w15 else default) else (if code < 54 then (if code == 17 then w17 else default) else (if code == 54 then w54 else default))) else (if code < 56 then (if code == 55 then w55 else default) else (if code < 57 then (if code == 56 then w56 else default) else (if code == 57 then w57 else default)))) else (if code < 64 then (if code < 59 then (if code == 58 then w58 else default) else (if code < 63 then (if code == 59 then w59 else default) else (if code == 63 then w63 else default))) else (if code < 65 then (if code == 64 then w64 else default) else (if code < 66 then (if code == 65 then w65 else default) else (if code == 66 then w66 else default)))))

private def part68 (code : Nat) : TwoGroup.Weights :=
  if code < 107 then (if code < 89 then (if code < 83 then (if code < 81 then (if code == 68 then w68 else default) else (if code < 82 then (if code == 81 then w81 else default) else (if code == 82 then w82 else default))) else (if code < 87 then (if code == 83 then w83 else default) else (if code < 88 then (if code == 87 then w87 else default) else (if code == 88 then w88 else default)))) else (if code < 101 then (if code < 99 then (if code == 89 then w89 else default) else (if code < 100 then (if code == 99 then w99 else default) else (if code == 100 then w100 else default))) else (if code < 105 then (if code == 101 then w101 else default) else (if code < 106 then (if code == 105 then w105 else default) else (if code == 106 then w106 else default))))) else (if code < 282 then (if code < 274 then (if code < 270 then (if code == 107 then w107 else default) else (if code < 271 then (if code == 270 then w270 else default) else (if code == 271 then w271 else default))) else (if code < 279 then (if code == 274 then w274 else default) else (if code < 280 then (if code == 279 then w279 else default) else (if code == 280 then w280 else default)))) else (if code < 298 then (if code < 283 then (if code == 282 then w282 else default) else (if code < 297 then (if code == 283 then w283 else default) else (if code == 297 then w297 else default))) else (if code < 303 then (if code == 298 then w298 else default) else (if code < 304 then (if code == 303 then w303 else default) else (if code == 304 then w304 else default)))))

private def part306 (code : Nat) : TwoGroup.Weights :=
  if code < 420 then (if code < 322 then (if code < 315 then (if code < 307 then (if code == 306 then w306 else default) else (if code < 312 then (if code == 307 then w307 else default) else (if code == 312 then w312 else default))) else (if code < 316 then (if code == 315 then w315 else default) else (if code < 321 then (if code == 316 then w316 else default) else (if code == 321 then w321 else default)))) else (if code < 413 then (if code < 405 then (if code == 322 then w322 else default) else (if code < 407 then (if code == 405 then w405 else default) else (if code == 407 then w407 else default))) else (if code < 414 then (if code == 413 then w413 else default) else (if code < 416 then (if code == 414 then w414 else default) else (if code == 416 then w416 else default))))) else (if code < 879 then (if code < 866 then (if code < 422 then (if code == 420 then w420 else default) else (if code < 864 then (if code == 422 then w422 else default) else (if code == 864 then w864 else default))) else (if code < 872 then (if code == 866 then w866 else default) else (if code < 875 then (if code == 872 then w872 else default) else (if code == 875 then w875 else default)))) else (if code < 921 then (if code < 918 then (if code == 879 then w879 else default) else (if code < 920 then (if code == 918 then w918 else default) else (if code == 920 then w920 else default))) else (if code < 923 then (if code == 921 then w921 else default) else (if code < 924 then (if code == 923 then w923 else default) else (if code == 924 then w924 else default)))))

private def part926 (code : Nat) : TwoGroup.Weights :=
  if code < 971 then (if code < 948 then (if code < 935 then (if code < 927 then (if code == 926 then w926 else default) else (if code < 929 then (if code == 927 then w927 else default) else (if code == 929 then w929 else default))) else (if code < 945 then (if code == 935 then w935 else default) else (if code < 947 then (if code == 945 then w945 else default) else (if code == 947 then w947 else default)))) else (if code < 953 then (if code < 950 then (if code == 948 then w948 else default) else (if code < 951 then (if code == 950 then w950 else default) else (if code == 951 then w951 else default))) else (if code < 963 then (if code == 953 then w953 else default) else (if code < 969 then (if code == 963 then w963 else default) else (if code == 969 then w969 else default))))) else (if code < 1142 then (if code < 1136 then (if code < 1134 then (if code == 971 then w971 else default) else (if code < 1135 then (if code == 1134 then w1134 else default) else (if code == 1135 then w1135 else default))) else (if code < 1138 then (if code == 1136 then w1136 else default) else (if code < 1139 then (if code == 1138 then w1138 else default) else (if code == 1139 then w1139 else default)))) else (if code < 1145 then (if code < 1143 then (if code == 1142 then w1142 else default) else (if code < 1144 then (if code == 1143 then w1143 else default) else (if code == 1144 then w1144 else default))) else (if code < 1146 then (if code == 1145 then w1145 else default) else (if code < 1147 then (if code == 1146 then w1146 else default) else (if code == 1147 then w1147 else default)))))

private def part1149 (code : Nat) : TwoGroup.Weights :=
  if code < 1171 then (if code < 1165 then (if code < 1162 then (if code < 1151 then (if code == 1149 then w1149 else default) else (if code < 1161 then (if code == 1151 then w1151 else default) else (if code == 1161 then w1161 else default))) else (if code < 1163 then (if code == 1162 then w1162 else default) else (if code < 1164 then (if code == 1163 then w1163 else default) else (if code == 1164 then w1164 else default)))) else (if code < 1168 then (if code < 1166 then (if code == 1165 then w1165 else default) else (if code < 1167 then (if code == 1166 then w1166 else default) else (if code == 1167 then w1167 else default))) else (if code < 1169 then (if code == 1168 then w1168 else default) else (if code < 1170 then (if code == 1169 then w1169 else default) else (if code == 1170 then w1170 else default))))) else (if code < 1178 then (if code < 1174 then (if code < 1172 then (if code == 1171 then w1171 else default) else (if code < 1173 then (if code == 1172 then w1172 else default) else (if code == 1173 then w1173 else default))) else (if code < 1175 then (if code == 1174 then w1174 else default) else (if code < 1176 then (if code == 1175 then w1175 else default) else (if code == 1176 then w1176 else default)))) else (if code < 1181 then (if code < 1179 then (if code == 1178 then w1178 else default) else (if code < 1180 then (if code == 1179 then w1179 else default) else (if code == 1180 then w1180 else default))) else (if code < 1182 then (if code == 1181 then w1181 else default) else (if code < 1183 then (if code == 1182 then w1182 else default) else (if code == 1183 then w1183 else default)))))

private def part1185 (code : Nat) : TwoGroup.Weights :=
  if code < 1282 then (if code < 1273 then (if code < 1269 then (if code < 1186 then (if code == 1185 then w1185 else default) else (if code < 1187 then (if code == 1186 then w1186 else default) else (if code == 1187 then w1187 else default))) else (if code < 1270 then (if code == 1269 then w1269 else default) else (if code < 1271 then (if code == 1270 then w1270 else default) else (if code == 1271 then w1271 else default)))) else (if code < 1279 then (if code < 1274 then (if code == 1273 then w1273 else default) else (if code < 1278 then (if code == 1274 then w1274 else default) else (if code == 1278 then w1278 else default))) else (if code < 1280 then (if code == 1279 then w1279 else default) else (if code < 1281 then (if code == 1280 then w1280 else default) else (if code == 1281 then w1281 else default))))) else (if code < 1308 then (if code < 1286 then (if code < 1283 then (if code == 1282 then w1282 else default) else (if code < 1284 then (if code == 1283 then w1283 else default) else (if code == 1284 then w1284 else default))) else (if code < 1296 then (if code == 1286 then w1286 else default) else (if code < 1306 then (if code == 1296 then w1296 else default) else (if code == 1306 then w1306 else default)))) else (if code < 1351 then (if code < 1309 then (if code == 1308 then w1308 else default) else (if code < 1350 then (if code == 1309 then w1309 else default) else (if code == 1350 then w1350 else default))) else (if code < 1353 then (if code == 1351 then w1351 else default) else (if code < 1354 then (if code == 1353 then w1353 else default) else (if code == 1354 then w1354 else default)))))

private def part1356 (code : Nat) : TwoGroup.Weights :=
  if code < 1395 then (if code < 1377 then (if code < 1362 then (if code < 1357 then (if code == 1356 then w1356 else default) else (if code < 1359 then (if code == 1357 then w1357 else default) else (if code == 1359 then w1359 else default))) else (if code < 1363 then (if code == 1362 then w1362 else default) else (if code < 1365 then (if code == 1363 then w1363 else default) else (if code == 1365 then w1365 else default)))) else (if code < 1381 then (if code < 1378 then (if code == 1377 then w1377 else default) else (if code < 1380 then (if code == 1378 then w1378 else default) else (if code == 1380 then w1380 else default))) else (if code < 1383 then (if code == 1381 then w1381 else default) else (if code < 1384 then (if code == 1383 then w1383 else default) else (if code == 1384 then w1384 else default))))) else (if code < 1570 then (if code < 1401 then (if code < 1396 then (if code == 1395 then w1395 else default) else (if code < 1399 then (if code == 1396 then w1396 else default) else (if code == 1399 then w1399 else default))) else (if code < 1567 then (if code == 1401 then w1401 else default) else (if code < 1568 then (if code == 1567 then w1567 else default) else (if code == 1568 then w1568 else default)))) else (if code < 1575 then (if code < 1571 then (if code == 1570 then w1570 else default) else (if code < 1574 then (if code == 1571 then w1571 else default) else (if code == 1574 then w1574 else default))) else (if code < 1576 then (if code == 1575 then w1575 else default) else (if code < 1577 then (if code == 1576 then w1576 else default) else (if code == 1577 then w1577 else default)))))

private def part1578 (code : Nat) : TwoGroup.Weights :=
  if code < 1606 then (if code < 1596 then (if code < 1581 then (if code < 1579 then (if code == 1578 then w1578 else default) else (if code < 1580 then (if code == 1579 then w1579 else default) else (if code == 1580 then w1580 else default))) else (if code < 1593 then (if code == 1581 then w1581 else default) else (if code < 1594 then (if code == 1593 then w1593 else default) else (if code == 1594 then w1594 else default)))) else (if code < 1602 then (if code < 1597 then (if code == 1596 then w1596 else default) else (if code < 1599 then (if code == 1597 then w1597 else default) else (if code == 1599 then w1599 else default))) else (if code < 1603 then (if code == 1602 then w1602 else default) else (if code < 1604 then (if code == 1603 then w1603 else default) else (if code == 1604 then w1604 else default))))) else (if code < 1614 then (if code < 1610 then (if code < 1607 then (if code == 1606 then w1606 else default) else (if code < 1608 then (if code == 1607 then w1607 else default) else (if code == 1608 then w1608 else default))) else (if code < 1612 then (if code == 1610 then w1610 else default) else (if code < 1613 then (if code == 1612 then w1612 else default) else (if code == 1613 then w1613 else default)))) else (if code < 1618 then (if code < 1615 then (if code == 1614 then w1614 else default) else (if code < 1617 then (if code == 1615 then w1615 else default) else (if code == 1617 then w1617 else default))) else (if code < 1619 then (if code == 1618 then w1618 else default) else (if code < 1701 then (if code == 1619 then w1619 else default) else (if code == 1701 then w1701 else default)))))

private def part1702 (code : Nat) : TwoGroup.Weights :=
  if code < 1711 then (if code < 1706 then (if code < 1703 then (if code == 1702 then w1702 else default) else (if code < 1705 then (if code == 1703 then w1703 else default) else (if code == 1705 then w1705 else default))) else (if code < 1709 then (if code == 1706 then w1706 else default) else (if code < 1710 then (if code == 1709 then w1709 else default) else (if code == 1710 then w1710 else default)))) else (if code < 1714 then (if code < 1712 then (if code == 1711 then w1711 else default) else (if code < 1713 then (if code == 1712 then w1712 else default) else (if code == 1713 then w1713 else default))) else (if code < 1715 then (if code == 1714 then w1714 else default) else (if code < 1716 then (if code == 1715 then w1715 else default) else (if code == 1716 then w1716 else default))))

def weights (code : Nat) : TwoGroup.Weights :=
  if code < 1149 then (if code < 306 then (if code < 68 then (part0 code) else (part68 code)) else (if code < 926 then (part306 code) else (part926 code))) else (if code < 1356 then (if code < 1185 then (part1149 code) else (part1185 code)) else (if code < 1578 then (part1356 code) else (if code < 1702 then (part1578 code) else (part1702 code))))

end CH.CompromiseGeneric.Cases.n36_d12_h13_r0
