namespace CH.CompromiseEleven.Flags

/-- Signed colour and outdegree equalities, then nonnegative multipliers for
incoming degree, return cost, row growth and a positive return count. -/
structure Weights where
  rowEq : Int
  returnEq : Int
  columnEq : Int
  outEq : Int
  inCap : Nat
  returnCost : Nat
  rowGrowth : Nat
  positiveReturn : Nat
  deriving Inhabited, Repr

private def w1_1 : Weights := ⟨381167958,101551017,146476054,-372972626,62371734,0,0,0⟩
private def w1_2 : Weights := ⟨0,0,0,-385750813,0,0,0,0⟩
private def w1_3 : Weights := ⟨0,0,0,99924243,58722291,0,1548616,0⟩
private def w1_4 : Weights := ⟨0,0,0,-376869383,0,0,0,0⟩
private def w1_5 : Weights := ⟨0,0,0,-458841662,0,0,0,0⟩
private def w1_6 : Weights := ⟨0,0,0,-467813228,0,0,162058389,0⟩
private def w1_7 : Weights := ⟨705842098,319096141,0,-287756060,0,0,0,0⟩
private def w1_8 : Weights := ⟨0,200377258,349585752,16962683,0,0,0,0⟩
private def w1_9 : Weights := ⟨-65214754,0,-106494467,150834402,0,0,0,0⟩
private def w1_10 : Weights := ⟨-66322445,-137954248,289225823,56517119,0,0,0,0⟩
private def w1_11 : Weights := ⟨-198567434,-703094866,183364551,200279018,0,0,0,0⟩
private def w1_12 : Weights := ⟨0,0,0,63829097,0,0,0,0⟩
private def w1_13 : Weights := ⟨0,0,0,-93971564,0,0,136130821,0⟩
private def w1_14 : Weights := ⟨0,0,0,-558786462,0,0,0,0⟩
private def w1_15 : Weights := ⟨50250729,0,-4643836,0,0,0,12883230,0⟩
private def w1_16 : Weights := ⟨-1883490,0,-123877142,-42094465,0,0,0,0⟩
private def w1_17 : Weights := ⟨0,0,0,184103632,0,0,108316476,0⟩
private def w1_18 : Weights := ⟨0,0,0,-37603425,0,0,23324510,0⟩
private def w1_19 : Weights := ⟨80311184,0,0,31296263,0,0,0,0⟩
private def w1_20 : Weights := ⟨0,0,0,239550068,0,0,205329099,0⟩
private def w1_21 : Weights := ⟨0,0,0,-29898046,0,0,0,0⟩
private def w1_22 : Weights := ⟨-144890881,0,0,-47086895,0,0,0,0⟩
private def w1_23 : Weights := ⟨0,0,0,-93444184,0,0,112335495,0⟩
private def w1_24 : Weights := ⟨102231087,0,0,0,0,0,0,0⟩
private def w1_25 : Weights := ⟨-110852498,0,22098925,-80246946,0,0,0,0⟩
private def w1_26 : Weights := ⟨0,0,0,-24083947,0,0,16856530,0⟩
private def w1_27 : Weights := ⟨138469862,0,183408377,-239057319,0,0,0,0⟩
private def w1_28 : Weights := ⟨0,0,0,222316336,0,0,141592946,0⟩
private def w1_29 : Weights := ⟨0,0,0,58111797,0,0,0,0⟩
private def w1_30 : Weights := ⟨0,0,0,-111654980,0,0,0,0⟩
private def w1_31 : Weights := ⟨-241052464,0,0,0,0,0,63569903,0⟩
private def w1_32 : Weights := ⟨0,0,11099078,0,0,0,0,0⟩
private def w1_33 : Weights := ⟨0,0,0,108583436,0,0,169083352,0⟩
private def w1_34 : Weights := ⟨0,0,0,-50394895,0,0,32666699,0⟩
private def w1_35 : Weights := ⟨27518357,0,40501757,55242888,0,0,0,0⟩
private def w1_36 : Weights := ⟨-93767603,0,34810599,-113149735,0,0,0,0⟩
private def w1_37 : Weights := ⟨-143277088,0,0,78526057,0,0,0,0⟩
private def w1_38 : Weights := ⟨0,0,0,-135828334,0,0,115653109,0⟩
private def w1_39 : Weights := ⟨20403167,104132075,149910543,-312104605,0,0,0,0⟩
private def w1_40 : Weights := ⟨-173597924,0,-134063734,0,0,0,0,0⟩
private def w1_41 : Weights := ⟨0,0,0,-235303808,0,0,0,0⟩
private def w1_42 : Weights := ⟨0,0,0,-343590138,0,0,79332427,0⟩
private def w1_43 : Weights := ⟨46171289,223534444,73427902,-4764873,0,0,0,0⟩
private def w1_44 : Weights := ⟨0,0,0,108257957,0,0,137477395,0⟩
private def w1_45 : Weights := ⟨246793460,575251776,551519523,-211458593,0,0,0,0⟩
private def w1_46 : Weights := ⟨-169875312,110137264,95430362,-110238574,0,0,0,0⟩
private def w1_47 : Weights := ⟨0,0,0,-438675097,0,0,0,0⟩
private def w1_48 : Weights := ⟨170159109,69510721,0,0,0,0,0,0⟩
private def w1_49 : Weights := ⟨-65971608,34678094,0,-115003447,0,0,0,0⟩
private def w1_50 : Weights := ⟨0,0,0,-56458258,0,0,0,0⟩
private def w1_51 : Weights := ⟨21015683,16184117,20499064,-22342013,0,0,0,0⟩
private def w1_52 : Weights := ⟨-17139261,18061993,136159087,-15144068,0,0,0,0⟩
private def w1_53 : Weights := ⟨0,0,0,-63456697,0,0,0,0⟩
private def w1_54 : Weights := ⟨0,0,0,-80041378,0,0,0,0⟩
private def w1_55 : Weights := ⟨-16791854,0,0,-127057868,0,0,0,0⟩
private def w1_56 : Weights := ⟨0,0,0,-121156062,0,0,0,0⟩
private def w1_57 : Weights := ⟨0,103643186,16121600,0,0,0,0,0⟩
private def w1_58 : Weights := ⟨-47999621,73526785,130620502,-3367900,0,0,0,0⟩
private def w1_59 : Weights := ⟨0,0,0,-16861165,0,0,4042253,0⟩
private def w1_60 : Weights := ⟨-6824290,23056358,-47031960,53106993,0,0,0,0⟩
private def w1_61 : Weights := ⟨-7742439,0,0,-5009871,0,0,0,0⟩
private def w1_62 : Weights := ⟨0,0,0,-62151727,0,0,0,0⟩
private def w1_63 : Weights := ⟨0,0,36243383,1065080,0,0,0,0⟩
private def w1_64 : Weights := ⟨0,0,-96641880,141881569,0,0,0,0⟩
private def w1_65 : Weights := ⟨64929529,0,0,-86809048,0,0,0,0⟩
private def w1_66 : Weights := ⟨37010309,0,0,25288520,0,0,0,0⟩
private def w1_67 : Weights := ⟨11030100,0,0,-51434993,0,0,0,0⟩
private def w1_68 : Weights := ⟨122611332,0,0,0,0,0,0,0⟩
private def w1_69 : Weights := ⟨-28401589,0,0,-4897850,0,0,0,0⟩
private def w1_70 : Weights := ⟨0,0,0,0,3055565,0,0,0⟩
private def w1_71 : Weights := ⟨0,0,0,-1343388,0,0,0,0⟩
private def w1_72 : Weights := ⟨0,0,-38777918,26212565,0,0,3443488,0⟩
private def w1_73 : Weights := ⟨70386905,0,0,-84432405,0,0,10999137,0⟩
private def w1_74 : Weights := ⟨0,0,17676479,0,0,0,0,0⟩
private def w1_75 : Weights := ⟨-85156606,0,67018879,-105122117,205868125,0,0,0⟩
private def w1_76 : Weights := ⟨0,0,19566409,0,219958089,0,55846925,0⟩
private def w1_77 : Weights := ⟨92535514,0,-152911455,-229290205,170244832,0,0,0⟩
private def w1_78 : Weights := ⟨-68095804,0,233624720,-121358546,0,0,38664010,0⟩
private def w1_79 : Weights := ⟨0,0,267552606,-118707001,0,0,80206661,0⟩
private def w1_80 : Weights := ⟨0,0,-3441759,-1321744,0,0,6953385,0⟩
private def w1_81 : Weights := ⟨117698305,0,156658150,0,0,0,0,0⟩
private def w1_82 : Weights := ⟨0,0,-6834010,-71583459,0,0,0,0⟩
private def w1_83 : Weights := ⟨-39553459,0,-42298839,0,0,0,0,0⟩
private def w1_84 : Weights := ⟨0,0,0,65985466,0,0,15771187,0⟩
private def w1_85 : Weights := ⟨-87174197,0,-6489896,-45732375,0,0,0,0⟩
private def w1_86 : Weights := ⟨-140342,0,0,30792919,0,0,0,0⟩
private def w1_87 : Weights := ⟨0,0,-23793069,-6621407,0,0,0,0⟩
private def w1_88 : Weights := ⟨0,0,118830901,-13241056,0,0,0,0⟩
private def w1_89 : Weights := ⟨6625448,0,-51390843,-5962931,0,0,0,0⟩
private def w1_90 : Weights := ⟨0,0,21832732,8940843,0,0,0,0⟩
private def w1_91 : Weights := ⟨21178549,0,0,7240498,0,0,4099304,0⟩
private def w1_92 : Weights := ⟨0,0,85894461,0,0,0,9587628,0⟩
private def w1_93 : Weights := ⟨-7905172,0,74793751,-20819003,0,0,0,0⟩
private def w1_94 : Weights := ⟨11872413,0,25767091,-116219761,0,0,0,0⟩
private def w1_95 : Weights := ⟨-28508888,0,148327992,-28634334,6765790,0,44443361,0⟩
private def w1_96 : Weights := ⟨0,0,0,-81256577,111311146,0,0,0⟩
private def w1_97 : Weights := ⟨-117544707,96912785,177588567,-225109413,0,0,16258599,0⟩
private def w1_98 : Weights := ⟨0,0,0,-159683206,0,0,16258599,0⟩
private def w1_99 : Weights := ⟨-163150744,60621390,-38377685,84034458,0,0,0,0⟩
private def w1_100 : Weights := ⟨71599344,0,256069185,-65426207,0,0,0,0⟩
private def w1_101 : Weights := ⟨0,131202151,367403487,-282986266,0,0,0,0⟩
private def w1_102 : Weights := ⟨15926256,13796270,-25759993,0,0,0,0,0⟩
private def w1_103 : Weights := ⟨-119996144,169119203,13736441,-103519743,0,0,0,0⟩
private def w1_104 : Weights := ⟨10583232,273518561,245448230,-301879806,0,0,2924032,0⟩
private def w1_105 : Weights := ⟨-87368540,46412343,-71137244,-60285613,0,0,0,0⟩
private def w1_106 : Weights := ⟨0,0,-9646394,-203896711,0,0,0,0⟩
private def w1_107 : Weights := ⟨-514747,276423821,193288198,-190834452,0,0,0,0⟩
private def w1_108 : Weights := ⟨0,0,168730936,-182200301,0,0,0,0⟩
private def w1_109 : Weights := ⟨-489918,3327324,-175110038,-241082300,0,0,0,0⟩
private def w1_110 : Weights := ⟨-202358719,140367344,269714211,-149561403,845724,0,18069673,0⟩
private def w1_111 : Weights := ⟨-96473758,273359235,313715436,-373788228,0,0,40901916,0⟩
private def w1_112 : Weights := ⟨0,85370955,126025992,-189200203,0,0,0,0⟩
private def w1_113 : Weights := ⟨-1509341,63622927,212181156,-243933420,0,0,28096584,0⟩
private def w1_114 : Weights := ⟨0,0,0,-58749355,0,0,16284400,0⟩
private def w1_115 : Weights := ⟨-22719631,131956704,77022284,-110094242,0,0,16284400,0⟩
private def w1_116 : Weights := ⟨0,0,0,-228422463,0,0,0,0⟩
private def w1_117 : Weights := ⟨-33295028,50648951,4936987,-9896156,0,0,0,0⟩
private def w1_118 : Weights := ⟨0,45367868,388034,0,0,0,0,0⟩
private def w1_119 : Weights := ⟨-4509217,12046872,3703230,-61241043,0,0,0,0⟩
private def w1_120 : Weights := ⟨28785812,0,0,-51344887,0,0,0,0⟩
private def w1_121 : Weights := ⟨0,0,0,41674827,0,12792172,0,0⟩
private def w1_122 : Weights := ⟨0,0,0,-33243919,0,60432325,0,0⟩
private def w1_123 : Weights := ⟨0,0,0,-56841186,5821725,83358171,0,0⟩
private def w1_124 : Weights := ⟨0,0,0,19163191,0,86499867,0,0⟩
private def w1_125 : Weights := ⟨0,0,0,-56459964,0,0,0,0⟩
private def w1_126 : Weights := ⟨0,0,0,0,0,177900656,0,0⟩
private def w1_127 : Weights := ⟨0,0,0,30420319,0,59979653,0,189900885⟩
private def w1_128 : Weights := ⟨0,0,0,-49425260,0,0,0,0⟩
private def w1_129 : Weights := ⟨0,0,0,-55580651,95935979,14725392,0,32504449⟩
private def w1_130 : Weights := ⟨0,0,0,-39578900,0,0,0,0⟩
private def w1_131 : Weights := ⟨0,0,0,-9316063,0,12522827,0,0⟩
private def w1_132 : Weights := ⟨0,0,0,-23462552,0,0,0,0⟩
private def w1_133 : Weights := ⟨0,0,0,-57452447,0,49858623,0,0⟩
private def w1_134 : Weights := ⟨0,0,0,-5962931,0,24028698,0,0⟩
private def w1_135 : Weights := ⟨0,0,0,45199576,0,40206688,0,0⟩
private def w1_136 : Weights := ⟨0,0,0,-174964140,0,0,0,0⟩
private def w1_137 : Weights := ⟨0,0,0,17634641,0,40767076,0,2954418⟩
private def w1_138 : Weights := ⟨0,0,0,5794834,0,1333317,0,0⟩
private def w1_139 : Weights := ⟨0,0,0,-171865544,0,28836929,0,0⟩
private def w1_140 : Weights := ⟨0,0,0,0,0,49610114,0,429196254⟩
private def w1_141 : Weights := ⟨0,0,0,-345701601,0,11944115,0,0⟩
private def w1_142 : Weights := ⟨0,0,0,-226075352,0,52992362,0,0⟩
private def w1_143 : Weights := ⟨0,0,0,-119968454,0,0,0,0⟩
private def w1_144 : Weights := ⟨0,0,0,21657010,0,17312293,0,0⟩
private def w1_145 : Weights := ⟨0,0,0,-51357704,0,26182561,0,0⟩
private def w1_146 : Weights := ⟨0,0,0,-27571207,0,2522825,0,115612755⟩
private def w1_147 : Weights := ⟨0,0,0,-74142375,0,0,0,0⟩
private def w1_148 : Weights := ⟨0,0,0,-75446921,0,27410945,0,0⟩
private def w1_149 : Weights := ⟨0,0,0,-38946092,0,0,0,0⟩
private def w1_150 : Weights := ⟨0,0,0,-23291816,0,2702328,0,0⟩
private def w1_151 : Weights := ⟨0,0,0,-105382744,0,0,0,0⟩
private def w1_152 : Weights := ⟨0,0,0,0,0,19157723,0,10609834⟩
private def w1_153 : Weights := ⟨0,0,0,0,0,38684022,0,0⟩
private def w1_154 : Weights := ⟨0,0,0,-119230593,0,3765991,0,0⟩
private def w1_155 : Weights := ⟨0,0,0,-81264727,0,10408582,0,0⟩
private def w1_156 : Weights := ⟨0,0,0,-95368856,0,41604856,0,0⟩
private def w1_157 : Weights := ⟨0,0,0,-157720291,0,22850291,0,0⟩
private def w1_158 : Weights := ⟨0,0,0,43585114,0,6187439,0,135493195⟩
private def w1_159 : Weights := ⟨0,0,0,29382203,0,0,0,0⟩
private def w1_160 : Weights := ⟨0,0,0,-45942935,0,4197332,0,63193264⟩
private def w1_161 : Weights := ⟨0,0,0,593973,0,0,0,0⟩
private def w1_162 : Weights := ⟨0,0,0,-6171816,0,0,0,0⟩
private def w1_163 : Weights := ⟨0,0,0,-125677539,0,7025688,0,0⟩
private def w1_164 : Weights := ⟨0,0,0,-63337746,0,0,0,0⟩
private def w1_165 : Weights := ⟨0,0,0,-131257225,0,37915977,0,0⟩
private def w1_166 : Weights := ⟨0,0,0,0,0,121802023,0,0⟩
private def w1_167 : Weights := ⟨-34688160,0,0,-37119793,0,130929001,0,153640541⟩
private def w1_168 : Weights := ⟨0,0,63557312,-139696796,0,85970781,0,0⟩
private def w1_169 : Weights := ⟨0,0,0,-12969135,0,152428255,0,79617363⟩
private def w1_170 : Weights := ⟨-18219424,0,0,-76383667,0,182005250,0,0⟩
private def w1_171 : Weights := ⟨0,0,0,-83270782,0,159130532,0,116731914⟩
private def w1_172 : Weights := ⟨-130947714,0,-52877878,43988904,0,0,0,0⟩
private def w1_173 : Weights := ⟨-121405151,0,-53404640,-7106562,0,38614712,0,0⟩
private def w1_174 : Weights := ⟨-89489704,0,0,-167115701,0,12719402,0,0⟩
private def w1_175 : Weights := ⟨0,0,48875449,126744314,0,71107155,0,397476099⟩
private def w1_176 : Weights := ⟨0,0,-16593002,65928334,0,60801410,0,149166142⟩
private def w1_177 : Weights := ⟨157178850,0,111875599,-68791408,0,0,0,0⟩
private def w1_178 : Weights := ⟨0,0,0,-23782578,0,52707744,0,0⟩
private def w1_179 : Weights := ⟨199970290,0,108639252,0,0,0,0,0⟩
private def w1_180 : Weights := ⟨-163748382,0,116338927,66818428,0,10844769,0,0⟩
private def w1_181 : Weights := ⟨-150178681,0,0,68477029,0,68386845,0,212628890⟩
private def w1_182 : Weights := ⟨-115966967,0,0,-4572698,0,101196584,0,415516346⟩
private def w1_183 : Weights := ⟨0,0,16073351,19957002,0,0,0,0⟩
private def w1_184 : Weights := ⟨0,0,-47788917,-10351545,0,0,0,0⟩
private def w1_185 : Weights := ⟨6451886,0,-29038917,-66694395,0,0,0,0⟩
private def w1_186 : Weights := ⟨0,0,49446732,-34615549,0,17213253,0,0⟩
private def w1_187 : Weights := ⟨-78547615,0,235240048,-219498000,0,96127048,0,0⟩
private def w1_188 : Weights := ⟨-134204930,0,279376576,-216229658,0,0,0,0⟩
private def w1_189 : Weights := ⟨-90320493,0,0,-38192012,0,0,0,0⟩
private def w1_190 : Weights := ⟨0,0,0,0,0,17352499,0,0⟩
private def w1_191 : Weights := ⟨0,0,0,-91431228,0,0,0,187865741⟩
private def w1_192 : Weights := ⟨-21468992,0,15722821,73764018,0,76468956,0,386263857⟩
private def w1_193 : Weights := ⟨23507992,0,1651846,34125851,0,87839356,0,207800490⟩
private def w1_194 : Weights := ⟨-19568870,0,-110705631,0,0,52306052,0,0⟩
private def w1_195 : Weights := ⟨7640930,0,-48231910,-103439540,0,12441709,0,0⟩
private def w1_196 : Weights := ⟨-114429919,0,-23079696,-692209200,0,0,0,0⟩
private def w1_197 : Weights := ⟨-372006,0,0,-21626034,0,35344060,0,0⟩
private def w1_198 : Weights := ⟨0,0,0,0,0,76451313,0,0⟩
private def w1_199 : Weights := ⟨0,0,0,-26687720,0,76246242,0,0⟩
private def w1_200 : Weights := ⟨-34138401,0,57601386,-33955329,0,54192031,0,0⟩
private def w1_201 : Weights := ⟨0,0,59608416,0,103837586,24654173,0,0⟩
private def w1_202 : Weights := ⟨0,0,0,0,0,67252447,0,0⟩
private def w1_203 : Weights := ⟨-245184671,0,0,0,0,178271023,0,0⟩
private def w1_204 : Weights := ⟨0,0,78359341,-43571633,0,90836758,0,0⟩
private def w1_205 : Weights := ⟨0,0,0,-36403210,0,70902214,0,141259155⟩
private def w1_206 : Weights := ⟨0,0,0,-12822423,0,15147444,0,0⟩
private def w1_207 : Weights := ⟨0,0,42248105,-32031110,0,0,0,0⟩
private def w1_208 : Weights := ⟨0,0,0,-32328259,0,34901966,0,0⟩
private def w1_209 : Weights := ⟨-65996468,0,-12922588,42908154,0,37731906,0,194817014⟩
private def w1_210 : Weights := ⟨0,0,0,6405281,0,16632809,0,0⟩
private def w1_211 : Weights := ⟨0,0,15627345,-48459583,0,0,0,0⟩
private def w1_212 : Weights := ⟨0,0,19656880,-29713840,0,0,0,39651458⟩
private def w1_213 : Weights := ⟨-13644875,0,-37918105,5282345,0,31608519,0,0⟩
private def w1_214 : Weights := ⟨11511229,0,59649485,0,0,0,0,0⟩
private def w1_215 : Weights := ⟨-45359658,0,114026215,-79241806,0,19731782,0,0⟩
private def w1_216 : Weights := ⟨-13334558,0,112932483,-297149,0,62900,0,0⟩
private def w1_217 : Weights := ⟨0,0,0,-187689322,0,0,0,0⟩
private def w1_218 : Weights := ⟨0,0,0,-79350548,0,0,0,0⟩
private def w1_219 : Weights := ⟨0,0,0,96327791,0,0,0,0⟩
private def w1_220 : Weights := ⟨0,0,0,-302525114,0,0,0,0⟩
private def w1_221 : Weights := ⟨0,0,0,-81036671,0,0,0,0⟩
private def w1_222 : Weights := ⟨0,0,0,-190257956,0,0,0,0⟩
private def w1_223 : Weights := ⟨0,0,0,-134127698,0,0,0,0⟩
private def w1_224 : Weights := ⟨0,0,0,-35418395,0,0,0,0⟩
private def w1_225 : Weights := ⟨0,0,0,0,58779702,0,0,0⟩
private def w1_226 : Weights := ⟨0,0,0,-245007025,0,0,0,0⟩
private def w1_227 : Weights := ⟨0,0,0,-178643069,0,0,0,0⟩
private def w1_228 : Weights := ⟨0,0,0,-77399232,0,0,0,0⟩
private def w1_229 : Weights := ⟨0,0,0,65987335,0,0,0,0⟩
private def w1_230 : Weights := ⟨0,0,0,-55496494,0,0,0,0⟩
private def w1_231 : Weights := ⟨0,0,0,132883120,0,0,0,0⟩
private def w1_232 : Weights := ⟨0,0,0,0,76744249,0,0,0⟩
private def w1_233 : Weights := ⟨0,0,0,15663679,84795852,0,0,0⟩
private def w1_234 : Weights := ⟨0,0,0,164196746,0,0,0,0⟩
private def w1_235 : Weights := ⟨0,0,0,-3083512,0,0,0,0⟩
private def w1_236 : Weights := ⟨0,0,0,-290545931,0,0,0,0⟩
private def w1_237 : Weights := ⟨0,0,0,-76424427,0,0,0,0⟩
private def w1_238 : Weights := ⟨0,0,12133129,-681925,0,0,0,0⟩
private def w1_239 : Weights := ⟨0,0,0,-395173171,0,0,0,0⟩
private def w1_240 : Weights := ⟨0,0,0,109801350,0,0,0,0⟩
private def w1_241 : Weights := ⟨0,0,0,-420983685,0,0,0,0⟩
private def w1_242 : Weights := ⟨0,0,0,-200058544,0,0,0,0⟩
private def w1_243 : Weights := ⟨0,0,0,-688663092,0,0,0,0⟩
private def w1_244 : Weights := ⟨0,0,0,-56699691,0,0,0,0⟩
private def w1_245 : Weights := ⟨-68560427,-74742279,78207992,-198749140,0,0,0,0⟩
private def w1_246 : Weights := ⟨0,0,0,-21785254,0,0,0,0⟩
private def w1_247 : Weights := ⟨0,0,0,-276477251,0,0,0,0⟩
private def w1_248 : Weights := ⟨0,0,0,71074909,0,0,0,0⟩
private def w1_249 : Weights := ⟨0,0,0,-845724,0,0,0,0⟩
private def w1_250 : Weights := ⟨0,0,0,110244671,148014048,0,0,0⟩
private def w1_251 : Weights := ⟨0,0,0,-103725410,0,0,0,0⟩
private def w1_252 : Weights := ⟨0,0,0,-221390951,3340082,0,0,0⟩
private def w1_253 : Weights := ⟨0,0,0,-184882546,0,0,0,0⟩
private def w1_254 : Weights := ⟨0,0,0,110659919,0,0,0,0⟩
private def w1_255 : Weights := ⟨0,0,0,-10106070,0,0,0,0⟩
private def w1_256 : Weights := ⟨0,0,0,-110659919,0,0,0,0⟩
private def w1_257 : Weights := ⟨45757651,0,6642262,78707545,0,0,0,0⟩
private def w1_258 : Weights := ⟨0,0,0,0,83722166,0,0,0⟩
private def w1_259 : Weights := ⟨0,0,0,-39950978,0,0,0,0⟩
private def w1_260 : Weights := ⟨0,0,0,86200197,0,0,0,0⟩
private def w1_261 : Weights := ⟨0,0,0,55620127,369345,0,0,0⟩
private def w1_262 : Weights := ⟨0,0,0,-19036265,0,0,0,0⟩
private def w1_263 : Weights := ⟨0,0,0,-57318495,2534535,0,0,0⟩
private def w1_264 : Weights := ⟨0,0,0,-48589191,0,0,0,0⟩
private def w1_265 : Weights := ⟨0,0,0,18435097,117584744,0,0,0⟩
private def w1_266 : Weights := ⟨20691689,0,0,0,0,0,0,0⟩
private def w1_267 : Weights := ⟨0,0,0,43464161,0,0,0,0⟩
private def w1_268 : Weights := ⟨0,0,0,-104710763,0,0,0,0⟩
private def w1_269 : Weights := ⟨0,0,0,4253734,9755997,0,0,0⟩
private def w1_270 : Weights := ⟨0,0,0,-178904641,28504727,0,0,0⟩
private def w1_271 : Weights := ⟨-39030363,0,99353549,-26007599,139613056,0,0,0⟩
private def w1_272 : Weights := ⟨0,0,0,-128222457,26202160,0,0,0⟩
private def w1_273 : Weights := ⟨0,0,0,-150267514,0,0,0,0⟩
private def w1_274 : Weights := ⟨0,0,0,-47141996,0,0,0,0⟩
private def w1_275 : Weights := ⟨0,0,0,-264973902,0,0,0,0⟩
private def w1_276 : Weights := ⟨0,0,0,-89142053,0,0,0,0⟩
private def w1_277 : Weights := ⟨0,0,0,-90553692,0,0,0,0⟩
private def w1_278 : Weights := ⟨0,0,0,-17688899,0,0,0,0⟩
private def w1_279 : Weights := ⟨0,0,0,0,88117681,0,0,0⟩
private def w1_280 : Weights := ⟨0,0,0,-15286725,0,0,0,0⟩
private def w1_281 : Weights := ⟨0,0,0,35186735,51984364,0,0,0⟩
private def w1_282 : Weights := ⟨0,0,0,75781352,0,0,0,0⟩
private def w1_283 : Weights := ⟨0,0,0,-72825457,0,0,0,0⟩
private def w1_284 : Weights := ⟨0,0,0,-119020762,0,0,0,0⟩
private def w1_285 : Weights := ⟨0,0,0,-28082782,0,0,0,0⟩
private def w1_286 : Weights := ⟨0,0,0,20709531,0,0,0,0⟩
private def w1_287 : Weights := ⟨0,0,0,-59764120,0,0,0,0⟩
private def w1_288 : Weights := ⟨0,0,0,-62377807,0,0,0,0⟩
private def w1_289 : Weights := ⟨0,0,0,-13477622,12049089,0,0,0⟩
private def w1_290 : Weights := ⟨0,0,0,15445241,0,0,0,0⟩
private def w1_291 : Weights := ⟨0,0,0,-142518629,0,0,0,0⟩
private def w1_292 : Weights := ⟨0,0,0,-132506774,217489613,0,0,0⟩
private def w1_293 : Weights := ⟨0,0,0,-2876129,0,0,0,0⟩
private def w1_294 : Weights := ⟨0,0,0,-67133967,39348061,0,0,0⟩
private def w1_295 : Weights := ⟨0,0,0,0,58430877,0,0,0⟩
private def w1_296 : Weights := ⟨0,185012126,148809281,-72834273,0,0,0,0⟩
private def w1_297 : Weights := ⟨0,0,0,-9020535,0,0,0,0⟩
private def w1_298 : Weights := ⟨0,0,0,-332774271,19440578,0,0,0⟩
private def w1_299 : Weights := ⟨0,0,0,18131824,0,0,0,0⟩
private def w1_300 : Weights := ⟨0,0,0,-354021267,0,0,0,0⟩
private def w1_301 : Weights := ⟨0,0,0,0,121648509,0,0,0⟩
private def w1_302 : Weights := ⟨-128787293,271501891,405373377,0,0,0,0,0⟩
private def w1_303 : Weights := ⟨-42674249,0,-90800689,23324292,0,0,0,0⟩
private def w1_304 : Weights := ⟨3126055,-14354753,-16672687,-270582847,0,0,0,0⟩
private def w1_305 : Weights := ⟨67426752,149098414,260559740,0,0,0,0,0⟩
private def w1_306 : Weights := ⟨0,52808968,62517395,0,150235854,0,0,0⟩
private def w1_307 : Weights := ⟨0,0,0,-37385180,0,0,0,0⟩
private def w1_308 : Weights := ⟨0,0,0,-88592775,0,0,0,0⟩
private def w1_309 : Weights := ⟨0,0,0,110138410,0,0,0,0⟩
private def w1_310 : Weights := ⟨-25624485,93470740,24051674,0,0,0,0,0⟩
private def w1_311 : Weights := ⟨-145300938,0,0,0,0,0,0,0⟩
private def w1_312 : Weights := ⟨0,0,0,24530653,200717513,0,0,0⟩
private def w1_313 : Weights := ⟨0,0,0,-73427268,0,0,0,0⟩
private def w1_314 : Weights := ⟨-80859638,62278923,-89915068,80599717,0,0,0,0⟩
private def w1_315 : Weights := ⟨0,0,0,-132994239,0,0,0,0⟩
private def w1_316 : Weights := ⟨0,0,0,-118560694,0,0,0,0⟩
private def w1_317 : Weights := ⟨-302533291,0,4569808,-189738133,0,0,0,0⟩
private def w1_318 : Weights := ⟨0,0,0,-26111807,146221197,0,0,0⟩
private def w1_319 : Weights := ⟨-69030490,154350269,167212417,15098465,0,0,0,0⟩
private def w1_320 : Weights := ⟨63348211,0,31240680,-67776103,0,0,0,0⟩
private def w1_321 : Weights := ⟨0,0,0,-400194104,0,0,0,0⟩
private def w1_322 : Weights := ⟨-106039062,0,17884105,-157247790,0,0,0,0⟩
private def w1_323 : Weights := ⟨0,-46993060,-16312081,-96448369,0,0,0,0⟩
private def w1_324 : Weights := ⟨0,0,0,-114862414,0,0,0,0⟩
private def w1_325 : Weights := ⟨0,0,0,-221762645,0,0,0,0⟩
private def w1_326 : Weights := ⟨0,0,0,-255714797,0,0,0,0⟩
private def w1_327 : Weights := ⟨-28905385,157046456,0,0,0,0,0,0⟩
private def w1_328 : Weights := ⟨-123186147,75013138,145657747,0,161996128,0,0,0⟩
private def w1_329 : Weights := ⟨0,0,0,-71664180,404379138,0,0,0⟩
private def w1_330 : Weights := ⟨-170058071,177422144,0,-19166517,0,0,0,0⟩
private def w1_331 : Weights := ⟨0,254635404,173005163,0,0,0,0,0⟩
private def w1_332 : Weights := ⟨-16371903,114483501,0,0,0,0,0,0⟩
private def w1_333 : Weights := ⟨0,144021138,0,0,43138969,0,0,0⟩
private def w1_334 : Weights := ⟨0,0,0,0,94435341,0,0,0⟩
private def w1_335 : Weights := ⟨0,0,0,0,69645829,0,0,0⟩
private def w1_336 : Weights := ⟨-115621514,403829084,0,147766316,0,0,0,0⟩
private def w1_337 : Weights := ⟨-144698512,120735320,10627718,-117012912,0,0,0,0⟩
private def w1_338 : Weights := ⟨0,0,0,177344587,0,0,0,0⟩
private def w1_339 : Weights := ⟨-96381674,121452465,135863541,-63025370,0,0,0,0⟩
private def w1_340 : Weights := ⟨0,0,0,-177389405,0,0,0,0⟩
private def w1_341 : Weights := ⟨-73263514,2598464,0,58313552,0,0,0,0⟩
private def w1_342 : Weights := ⟨-67888035,69308007,0,130253659,0,0,0,0⟩
private def w1_343 : Weights := ⟨-156872255,77191140,-38527627,17968119,0,0,0,0⟩
private def w1_344 : Weights := ⟨-319363262,0,91314610,-148422675,0,0,0,0⟩
private def w1_345 : Weights := ⟨17475436,52486464,99703455,-603221,0,0,0,0⟩
private def w1_346 : Weights := ⟨-168325852,237064916,0,-59597338,0,0,0,0⟩
private def w1_347 : Weights := ⟨-85851418,36497083,0,-28787245,0,0,0,0⟩
private def w1_348 : Weights := ⟨0,159171694,0,-48867019,0,0,0,0⟩
private def w1_349 : Weights := ⟨0,0,0,-4859767,0,0,0,0⟩
private def w1_350 : Weights := ⟨0,0,0,-73896942,0,0,0,0⟩
private def w1_351 : Weights := ⟨0,0,0,-12381330,0,0,0,0⟩
private def w1_352 : Weights := ⟨0,0,0,-66100810,0,0,0,0⟩
private def w1_353 : Weights := ⟨0,0,0,59508766,0,0,0,0⟩
private def w1_354 : Weights := ⟨0,0,0,56626153,0,0,0,0⟩
private def w1_355 : Weights := ⟨0,0,0,97921495,0,0,0,0⟩
private def w1_356 : Weights := ⟨0,0,0,-63064829,0,0,0,0⟩
private def w1_357 : Weights := ⟨0,0,0,-33024937,0,0,0,0⟩
private def w1_358 : Weights := ⟨0,0,0,-18057885,0,0,0,0⟩
private def w1_359 : Weights := ⟨0,0,0,45306819,0,0,0,0⟩
private def w1_360 : Weights := ⟨0,0,0,-52280551,0,0,0,0⟩
private def w1_361 : Weights := ⟨0,0,0,-44102684,0,0,0,0⟩
private def w1_362 : Weights := ⟨0,0,0,70444299,0,0,0,0⟩
private def w1_363 : Weights := ⟨0,0,0,100095878,0,0,0,0⟩
private def w1_364 : Weights := ⟨0,0,0,107804755,0,0,0,0⟩
private def w1_365 : Weights := ⟨0,0,0,65890385,0,0,0,0⟩
private def w1_366 : Weights := ⟨0,0,0,-94890938,0,0,0,0⟩
private def w1_367 : Weights := ⟨0,0,0,-64851046,0,0,0,0⟩
private def w1_368 : Weights := ⟨0,0,0,0,5170474,0,0,0⟩
private def w1_369 : Weights := ⟨0,0,0,59280087,0,0,0,0⟩
private def w1_370 : Weights := ⟨0,0,0,77880841,0,0,0,0⟩
private def w1_371 : Weights := ⟨0,0,0,57315825,0,0,0,0⟩
private def w1_372 : Weights := ⟨0,0,0,-473826,0,0,0,0⟩
private def w1_373 : Weights := ⟨0,0,0,-227153500,0,0,0,0⟩
private def w1_374 : Weights := ⟨0,0,0,-11776168,0,0,0,0⟩
private def w1_375 : Weights := ⟨0,0,0,-48151660,0,0,0,0⟩
private def w1_376 : Weights := ⟨0,0,0,-25451608,0,0,0,0⟩
private def w1_377 : Weights := ⟨0,0,0,-81895824,0,0,0,0⟩
private def w1_378 : Weights := ⟨-416698,97919809,50106281,-31776370,0,0,0,0⟩
private def w1_379 : Weights := ⟨0,0,0,-29949135,0,0,0,0⟩
private def w1_380 : Weights := ⟨0,0,0,-8398780,0,0,0,0⟩
private def w1_381 : Weights := ⟨0,0,0,-59646171,0,0,0,0⟩
private def w1_382 : Weights := ⟨0,0,0,-27869802,0,0,0,0⟩
private def w1_383 : Weights := ⟨0,0,0,-26373126,0,0,0,0⟩
private def w1_384 : Weights := ⟨11188734,32837867,44123270,-4532534,0,0,0,0⟩
private def w1_385 : Weights := ⟨0,0,0,-32196438,0,0,0,0⟩
private def w1_386 : Weights := ⟨0,0,0,-10646083,0,0,0,0⟩
private def w1_387 : Weights := ⟨0,0,0,-57398869,0,0,0,0⟩
private def w1_388 : Weights := ⟨0,0,0,-25622499,0,0,0,0⟩
private def w1_389 : Weights := ⟨0,0,0,198410582,0,0,0,0⟩
private def w1_390 : Weights := ⟨0,0,0,102128092,0,0,0,0⟩
private def w1_391 : Weights := ⟨0,0,0,-53835640,0,0,0,0⟩
private def w1_392 : Weights := ⟨0,0,0,46470064,0,0,0,0⟩
private def w1_393 : Weights := ⟨0,0,0,42289411,0,0,0,0⟩
private def w1_394 : Weights := ⟨0,0,0,138970774,44247898,0,0,0⟩
private def w1_395 : Weights := ⟨0,0,0,185052329,7162393,0,0,0⟩
private def w1_396 : Weights := ⟨0,0,0,-186018144,0,0,0,0⟩
private def w1_397 : Weights := ⟨0,0,0,191966630,0,0,0,0⟩
private def w1_398 : Weights := ⟨0,0,0,-113618412,0,0,0,0⟩
private def w1_399 : Weights := ⟨0,0,0,-40005149,0,0,0,0⟩
private def w1_400 : Weights := ⟨0,0,0,-42513471,147616201,0,0,0⟩
private def w1_401 : Weights := ⟨0,0,0,55666438,0,0,0,0⟩
private def w1_402 : Weights := ⟨0,0,0,-189804605,0,0,0,0⟩
private def w1_403 : Weights := ⟨0,0,0,-378366095,0,0,0,0⟩
private def w1_404 : Weights := ⟨0,0,0,120522193,0,0,0,0⟩
private def w1_405 : Weights := ⟨0,0,0,-425376477,0,0,0,0⟩
private def w1_406 : Weights := ⟨-98398004,0,0,45099837,0,0,0,0⟩
private def w1_407 : Weights := ⟨0,0,0,11044085,0,0,0,0⟩
private def w1_408 : Weights := ⟨0,0,0,0,32204265,0,0,0⟩
private def w1_409 : Weights := ⟨0,0,0,21050852,0,0,0,0⟩
private def w1_410 : Weights := ⟨0,0,0,-32120089,0,0,0,0⟩
private def w1_411 : Weights := ⟨0,0,0,48188009,0,0,0,0⟩
private def w1_412 : Weights := ⟨0,0,0,-3445049,0,0,0,0⟩
private def w1_413 : Weights := ⟨0,0,0,-59170129,50671647,0,0,0⟩
private def w1_414 : Weights := ⟨0,0,0,-27429524,0,0,0,0⟩
private def w1_415 : Weights := ⟨-310304,0,0,0,0,0,0,0⟩
private def w1_416 : Weights := ⟨0,0,0,10086673,0,0,0,0⟩
private def w1_417 : Weights := ⟨0,0,0,4893586,0,0,0,0⟩
private def w1_418 : Weights := ⟨0,0,0,-25948273,0,0,0,0⟩
private def w1_419 : Weights := ⟨0,0,0,-11251799,0,0,0,0⟩
private def w1_420 : Weights := ⟨0,0,0,9096470,0,0,0,0⟩
private def w1_421 : Weights := ⟨0,0,0,2624269,0,0,0,0⟩
private def w1_422 : Weights := ⟨-72047217,0,25253717,-2000686,0,0,0,0⟩
private def w1_423 : Weights := ⟨0,0,0,-2247303,0,0,0,0⟩
private def w1_424 : Weights := ⟨0,0,0,34677393,0,0,0,0⟩
private def w1_425 : Weights := ⟨0,0,0,-7935092,0,0,0,0⟩
private def w1_426 : Weights := ⟨0,0,0,126489227,0,0,0,0⟩
private def w1_427 : Weights := ⟨0,0,0,0,17625629,0,0,0⟩
private def w1_428 : Weights := ⟨0,0,0,4480481,0,0,0,0⟩
private def w1_429 : Weights := ⟨0,0,0,-34362558,0,0,0,0⟩
private def w1_430 : Weights := ⟨0,0,0,-190100124,0,0,0,0⟩
private def w1_431 : Weights := ⟨0,0,0,198215363,0,0,0,0⟩
private def w1_432 : Weights := ⟨0,0,0,73343113,0,0,0,0⟩
private def w1_433 : Weights := ⟨0,0,0,-351587183,0,0,0,0⟩
private def w1_434 : Weights := ⟨0,0,0,-72910849,0,0,0,0⟩
private def w1_435 : Weights := ⟨0,0,0,-163862684,0,0,0,0⟩
private def w1_436 : Weights := ⟨-91408981,47102212,23773380,0,0,0,0,0⟩
private def w1_437 : Weights := ⟨0,0,0,14317497,0,0,0,0⟩
private def w1_438 : Weights := ⟨0,0,0,0,62633057,0,0,0⟩
private def w1_439 : Weights := ⟨0,0,0,-43642446,0,0,0,0⟩
private def w1_440 : Weights := ⟨0,0,0,85547448,0,0,0,0⟩
private def w1_441 : Weights := ⟨0,0,0,-294341947,0,0,0,0⟩
private def w1_442 : Weights := ⟨0,0,0,-5170474,0,0,0,0⟩
private def w1_443 : Weights := ⟨0,0,0,11324820,0,0,0,0⟩
private def w1_444 : Weights := ⟨-136118549,56573114,-110885685,-277738714,0,0,0,0⟩
private def w1_445 : Weights := ⟨0,0,0,14363961,0,0,0,0⟩
private def w1_446 : Weights := ⟨0,0,0,76708295,0,0,0,0⟩
private def w1_447 : Weights := ⟨0,0,0,-345380239,0,0,0,0⟩
private def w1_448 : Weights := ⟨0,0,0,0,72925364,0,0,0⟩
private def w1_449 : Weights := ⟨-80190867,31049058,53383783,0,0,0,0,0⟩
private def w1_450 : Weights := ⟨0,0,0,-139657441,0,0,0,0⟩
private def w1_451 : Weights := ⟨0,0,0,-2247303,164390004,0,0,0⟩
private def w1_452 : Weights := ⟨0,0,0,0,38813875,0,0,0⟩
private def w1_453 : Weights := ⟨0,0,0,-152857839,0,0,0,0⟩
private def w1_454 : Weights := ⟨-14553689,10980024,0,0,0,0,0,0⟩
private def w1_455 : Weights := ⟨0,0,0,-33028260,0,0,0,0⟩
private def w1_456 : Weights := ⟨0,0,0,-22802245,435355,0,0,0⟩
private def w1_457 : Weights := ⟨0,0,0,0,19871556,0,0,0⟩
private def w1_458 : Weights := ⟨0,0,0,-10226015,0,0,0,0⟩
private def w1_459 : Weights := ⟨-56777440,75838526,83956439,-41071956,0,0,0,0⟩
private def w1_460 : Weights := ⟨-30028255,82476712,3690250,-25339785,0,0,0,0⟩
private def w1_461 : Weights := ⟨-14262134,41483756,32558024,-20554942,0,0,0,0⟩
private def w1_462 : Weights := ⟨-45753395,22044414,-19981470,-28495726,0,0,0,0⟩
private def w1_463 : Weights := ⟨-11275506,40567152,0,-2247303,0,0,0,0⟩
private def w1_464 : Weights := ⟨0,0,0,-7978712,0,0,0,0⟩
private def w1_465 : Weights := ⟨0,0,0,-28205489,0,0,0,0⟩
private def w1_466 : Weights := ⟨0,0,0,2247303,0,0,0,0⟩
private def w1b0 (code : Nat) : Weights :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then w1_1 else default) else (if code < 2 then (if code == 1 then w1_2 else default) else (if code == 2 then w1_3 else default))) else (if code < 4 then (if code == 3 then w1_2 else default) else (if code < 5 then (if code == 4 then w1_4 else default) else (if code == 5 then w1_5 else default)))) else (if code < 9 then (if code < 7 then (if code == 6 then w1_3 else default) else (if code < 8 then (if code == 7 then w1_5 else default) else (if code == 8 then w1_6 else default))) else (if code < 10 then (if code == 9 then w1_7 else default) else (if code < 11 then (if code == 10 then w1_8 else default) else (if code == 11 then w1_9 else default))))) else (if code < 19 then (if code < 15 then (if code < 13 then (if code == 12 then w1_10 else default) else (if code < 14 then (if code == 13 then w1_11 else default) else (if code == 14 then w1_12 else default))) else (if code < 17 then (if code == 15 then w1_13 else default) else (if code < 18 then (if code == 17 then w1_14 else default) else (if code == 18 then w1_7 else default)))) else (if code < 22 then (if code < 20 then (if code == 19 then w1_10 else default) else (if code < 21 then (if code == 20 then w1_13 else default) else (if code == 21 then w1_8 else default))) else (if code < 24 then (if code == 22 then w1_11 else default) else (if code < 25 then (if code == 24 then w1_9 else default) else (if code == 25 then w1_12 else default)))))

private def w1b1 (code : Nat) : Weights :=
  if code < 38 then (if code < 32 then (if code < 29 then (if code < 27 then (if code == 26 then w1_14 else default) else (if code < 28 then (if code == 27 then w1_15 else default) else (if code == 28 then w1_16 else default))) else (if code < 30 then (if code == 29 then w1_17 else default) else (if code < 31 then (if code == 30 then w1_18 else default) else (if code == 31 then w1_19 else default)))) else (if code < 35 then (if code < 33 then (if code == 32 then w1_20 else default) else (if code < 34 then (if code == 33 then w1_21 else default) else (if code == 34 then w1_22 else default))) else (if code < 36 then (if code == 35 then w1_23 else default) else (if code < 37 then (if code == 36 then w1_24 else default) else (if code == 37 then w1_25 else default))))) else (if code < 46 then (if code < 42 then (if code < 39 then (if code == 38 then w1_26 else default) else (if code < 41 then (if code == 39 then w1_27 else default) else (if code == 41 then w1_28 else default))) else (if code < 44 then (if code == 42 then w1_29 else default) else (if code < 45 then (if code == 44 then w1_30 else default) else (if code == 45 then w1_31 else default)))) else (if code < 49 then (if code < 47 then (if code == 46 then w1_32 else default) else (if code < 48 then (if code == 47 then w1_33 else default) else (if code == 48 then w1_34 else default))) else (if code < 51 then (if code == 49 then w1_35 else default) else (if code < 52 then (if code == 51 then w1_36 else default) else (if code == 52 then w1_37 else default)))))

private def w1b2 (code : Nat) : Weights :=
  if code < 68 then (if code < 59 then (if code < 56 then (if code < 54 then (if code == 53 then w1_38 else default) else (if code < 55 then (if code == 54 then w1_39 else default) else (if code == 55 then w1_40 else default))) else (if code < 57 then (if code == 56 then w1_41 else default) else (if code < 58 then (if code == 57 then w1_42 else default) else (if code == 58 then w1_43 else default)))) else (if code < 65 then (if code < 63 then (if code == 59 then w1_44 else default) else (if code < 64 then (if code == 63 then w1_45 else default) else (if code == 64 then w1_46 else default))) else (if code < 66 then (if code == 65 then w1_47 else default) else (if code < 67 then (if code == 66 then w1_48 else default) else (if code == 67 then w1_49 else default))))) else (if code < 89 then (if code < 83 then (if code < 81 then (if code == 68 then w1_50 else default) else (if code < 82 then (if code == 81 then w1_51 else default) else (if code == 82 then w1_52 else default))) else (if code < 87 then (if code == 83 then w1_53 else default) else (if code < 88 then (if code == 87 then w1_54 else default) else (if code == 88 then w1_55 else default)))) else (if code < 101 then (if code < 99 then (if code == 89 then w1_56 else default) else (if code < 100 then (if code == 99 then w1_57 else default) else (if code == 100 then w1_58 else default))) else (if code < 105 then (if code == 101 then w1_59 else default) else (if code < 106 then (if code == 105 then w1_60 else default) else (if code == 106 then w1_61 else default)))))

private def w1b3 (code : Nat) : Weights :=
  if code < 119 then (if code < 113 then (if code < 110 then (if code < 108 then (if code == 107 then w1_62 else default) else (if code < 109 then (if code == 108 then w1_15 else default) else (if code == 109 then w1_18 else default))) else (if code < 111 then (if code == 110 then w1_21 else default) else (if code < 112 then (if code == 111 then w1_16 else default) else (if code == 112 then w1_19 else default)))) else (if code < 116 then (if code < 114 then (if code == 113 then w1_22 else default) else (if code < 115 then (if code == 114 then w1_17 else default) else (if code == 115 then w1_20 else default))) else (if code < 117 then (if code == 116 then w1_23 else default) else (if code < 118 then (if code == 117 then w1_31 else default) else (if code == 118 then w1_34 else default))))) else (if code < 126 then (if code < 122 then (if code < 120 then (if code == 119 then w1_36 else default) else (if code < 121 then (if code == 120 then w1_32 else default) else (if code == 121 then w1_35 else default))) else (if code < 123 then (if code == 122 then w1_37 else default) else (if code < 125 then (if code == 123 then w1_33 else default) else (if code == 125 then w1_38 else default)))) else (if code < 129 then (if code < 127 then (if code == 126 then w1_24 else default) else (if code < 128 then (if code == 127 then w1_27 else default) else (if code == 128 then w1_29 else default))) else (if code < 132 then (if code == 129 then w1_25 else default) else (if code < 133 then (if code == 132 then w1_26 else default) else (if code == 133 then w1_28 else default)))))

private def w1b4 (code : Nat) : Weights :=
  if code < 176 then (if code < 167 then (if code < 164 then (if code < 162 then (if code == 134 then w1_30 else default) else (if code < 163 then (if code == 162 then w1_63 else default) else (if code == 163 then w1_64 else default))) else (if code < 165 then (if code == 164 then w1_65 else default) else (if code < 166 then (if code == 165 then w1_66 else default) else (if code == 166 then w1_67 else default)))) else (if code < 173 then (if code < 171 then (if code == 167 then w1_68 else default) else (if code < 172 then (if code == 171 then w1_69 else default) else (if code == 172 then w1_70 else default))) else (if code < 174 then (if code == 173 then w1_71 else default) else (if code < 175 then (if code == 174 then w1_72 else default) else (if code == 175 then w1_73 else default))))) else (if code < 189 then (if code < 182 then (if code < 180 then (if code == 176 then w1_74 else default) else (if code < 181 then (if code == 180 then w1_75 else default) else (if code == 181 then w1_76 else default))) else (if code < 183 then (if code == 182 then w1_77 else default) else (if code < 184 then (if code == 183 then w1_78 else default) else (if code == 184 then w1_79 else default)))) else (if code < 195 then (if code < 190 then (if code == 189 then w1_80 else default) else (if code < 191 then (if code == 190 then w1_81 else default) else (if code == 191 then w1_82 else default))) else (if code < 196 then (if code == 195 then w1_83 else default) else (if code < 197 then (if code == 196 then w1_84 else default) else (if code == 197 then w1_85 else default)))))

private def w1b5 (code : Nat) : Weights :=
  if code < 219 then (if code < 208 then (if code < 204 then (if code < 199 then (if code == 198 then w1_86 else default) else (if code < 200 then (if code == 199 then w1_87 else default) else (if code == 200 then w1_88 else default))) else (if code < 206 then (if code == 204 then w1_89 else default) else (if code < 207 then (if code == 206 then w1_90 else default) else (if code == 207 then w1_91 else default)))) else (if code < 215 then (if code < 213 then (if code == 208 then w1_92 else default) else (if code < 214 then (if code == 213 then w1_93 else default) else (if code == 214 then w1_94 else default))) else (if code < 216 then (if code == 215 then w1_95 else default) else (if code < 217 then (if code == 216 then w1_39 else default) else (if code == 217 then w1_42 else default))))) else (if code < 237 then (if code < 223 then (if code < 220 then (if code == 219 then w1_40 else default) else (if code < 222 then (if code == 220 then w1_43 else default) else (if code == 222 then w1_41 else default))) else (if code < 234 then (if code == 223 then w1_44 else default) else (if code < 235 then (if code == 234 then w1_45 else default) else (if code == 235 then w1_48 else default)))) else (if code < 241 then (if code < 238 then (if code == 237 then w1_46 else default) else (if code < 240 then (if code == 238 then w1_49 else default) else (if code == 240 then w1_47 else default))) else (if code < 243 then (if code == 241 then w1_50 else default) else (if code < 244 then (if code == 243 then w1_63 else default) else (if code == 244 then w1_66 else default)))))

private def w1b6 (code : Nat) : Weights :=
  if code < 265 then (if code < 255 then (if code < 250 then (if code < 247 then (if code == 246 then w1_64 else default) else (if code < 249 then (if code == 247 then w1_67 else default) else (if code == 249 then w1_65 else default))) else (if code < 252 then (if code == 250 then w1_68 else default) else (if code < 253 then (if code == 252 then w1_75 else default) else (if code == 253 then w1_78 else default)))) else (if code < 261 then (if code < 256 then (if code == 255 then w1_76 else default) else (if code < 258 then (if code == 256 then w1_79 else default) else (if code == 258 then w1_77 else default))) else (if code < 262 then (if code == 261 then w1_69 else default) else (if code < 264 then (if code == 262 then w1_72 else default) else (if code == 264 then w1_70 else default))))) else (if code < 274 then (if code < 270 then (if code < 267 then (if code == 265 then w1_73 else default) else (if code < 268 then (if code == 267 then w1_71 else default) else (if code == 268 then w1_74 else default))) else (if code < 271 then (if code == 270 then w1_96 else default) else (if code < 273 then (if code == 271 then w1_97 else default) else (if code == 273 then w1_97 else default)))) else (if code < 282 then (if code < 279 then (if code == 274 then w1_98 else default) else (if code < 280 then (if code == 279 then w1_99 else default) else (if code == 280 then w1_100 else default))) else (if code < 283 then (if code == 282 then w1_101 else default) else (if code < 288 then (if code == 283 then w1_102 else default) else (if code == 288 then w1_99 else default)))))

private def w1b7 (code : Nat) : Weights :=
  if code < 321 then (if code < 304 then (if code < 297 then (if code < 291 then (if code == 289 then w1_101 else default) else (if code < 292 then (if code == 291 then w1_100 else default) else (if code == 292 then w1_102 else default))) else (if code < 298 then (if code == 297 then w1_103 else default) else (if code < 303 then (if code == 298 then w1_104 else default) else (if code == 303 then w1_105 else default)))) else (if code < 312 then (if code < 306 then (if code == 304 then w1_106 else default) else (if code < 307 then (if code == 306 then w1_107 else default) else (if code == 307 then w1_108 else default))) else (if code < 315 then (if code == 312 then w1_109 else default) else (if code < 316 then (if code == 315 then w1_110 else default) else (if code == 316 then w1_111 else default))))) else (if code < 330 then (if code < 326 then (if code < 322 then (if code == 321 then w1_112 else default) else (if code < 324 then (if code == 322 then w1_113 else default) else (if code == 324 then w1_51 else default))) else (if code < 327 then (if code == 326 then w1_54 else default) else (if code < 329 then (if code == 327 then w1_52 else default) else (if code == 329 then w1_55 else default)))) else (if code < 335 then (if code < 332 then (if code == 330 then w1_53 else default) else (if code < 333 then (if code == 332 then w1_56 else default) else (if code == 333 then w1_57 else default))) else (if code < 336 then (if code == 335 then w1_60 else default) else (if code < 338 then (if code == 336 then w1_58 else default) else (if code == 338 then w1_61 else default)))))

private def w1b8 (code : Nat) : Weights :=
  if code < 368 then (if code < 357 then (if code < 353 then (if code < 341 then (if code == 339 then w1_59 else default) else (if code < 351 then (if code == 341 then w1_62 else default) else (if code == 351 then w1_80 else default))) else (if code < 354 then (if code == 353 then w1_83 else default) else (if code < 356 then (if code == 354 then w1_81 else default) else (if code == 356 then w1_84 else default)))) else (if code < 362 then (if code < 359 then (if code == 357 then w1_82 else default) else (if code < 360 then (if code == 359 then w1_85 else default) else (if code == 360 then w1_91 else default))) else (if code < 363 then (if code == 362 then w1_93 else default) else (if code < 365 then (if code == 363 then w1_92 else default) else (if code == 365 then w1_94 else default))))) else (if code < 378 then (if code < 372 then (if code < 369 then (if code == 368 then w1_95 else default) else (if code < 371 then (if code == 369 then w1_86 else default) else (if code == 371 then w1_89 else default))) else (if code < 375 then (if code == 372 then w1_87 else default) else (if code < 377 then (if code == 375 then w1_88 else default) else (if code == 377 then w1_90 else default)))) else (if code < 383 then (if code < 380 then (if code == 378 then w1_103 else default) else (if code < 381 then (if code == 380 then w1_105 else default) else (if code == 381 then w1_104 else default))) else (if code < 387 then (if code == 383 then w1_106 else default) else (if code < 389 then (if code == 387 then w1_110 else default) else (if code == 389 then w1_112 else default)))))

private def w1b9 (code : Nat) : Weights :=
  if code < 422 then (if code < 407 then (if code < 398 then (if code < 392 then (if code == 390 then w1_111 else default) else (if code < 396 then (if code == 392 then w1_113 else default) else (if code == 396 then w1_107 else default))) else (if code < 399 then (if code == 398 then w1_109 else default) else (if code < 405 then (if code == 399 then w1_108 else default) else (if code == 405 then w1_114 else default)))) else (if code < 414 then (if code < 411 then (if code == 407 then w1_115 else default) else (if code < 413 then (if code == 411 then w1_115 else default) else (if code == 413 then w1_116 else default))) else (if code < 416 then (if code == 414 then w1_117 else default) else (if code < 420 then (if code == 416 then w1_118 else default) else (if code == 420 then w1_119 else default))))) else (if code < 433 then (if code < 429 then (if code < 423 then (if code == 422 then w1_120 else default) else (if code < 425 then (if code == 423 then w1_117 else default) else (if code == 425 then w1_119 else default))) else (if code < 431 then (if code == 429 then w1_118 else default) else (if code < 432 then (if code == 431 then w1_120 else default) else (if code == 432 then w1_121 else default)))) else (if code < 436 then (if code < 434 then (if code == 433 then w1_122 else default) else (if code < 435 then (if code == 434 then w1_123 else default) else (if code == 435 then w1_122 else default))) else (if code < 437 then (if code == 436 then w1_124 else default) else (if code < 438 then (if code == 437 then w1_125 else default) else (if code == 438 then w1_123 else default)))))

private def w1b10 (code : Nat) : Weights :=
  if code < 453 then (if code < 445 then (if code < 442 then (if code < 440 then (if code == 439 then w1_125 else default) else (if code < 441 then (if code == 440 then w1_126 else default) else (if code == 441 then w1_127 else default))) else (if code < 443 then (if code == 442 then w1_128 else default) else (if code < 444 then (if code == 443 then w1_129 else default) else (if code == 444 then w1_130 else default)))) else (if code < 450 then (if code < 446 then (if code == 445 then w1_131 else default) else (if code < 447 then (if code == 446 then w1_132 else default) else (if code == 447 then w1_133 else default))) else (if code < 451 then (if code == 450 then w1_127 else default) else (if code < 452 then (if code == 451 then w1_130 else default) else (if code == 452 then w1_133 else default))))) else (if code < 488 then (if code < 457 then (if code < 454 then (if code == 453 then w1_128 else default) else (if code < 456 then (if code == 454 then w1_131 else default) else (if code == 456 then w1_129 else default))) else (if code < 486 then (if code == 457 then w1_132 else default) else (if code < 487 then (if code == 486 then w1_134 else default) else (if code == 487 then w1_135 else default)))) else (if code < 491 then (if code < 489 then (if code == 488 then w1_136 else default) else (if code < 490 then (if code == 489 then w1_137 else default) else (if code == 490 then w1_138 else default))) else (if code < 492 then (if code == 491 then w1_139 else default) else (if code < 493 then (if code == 492 then w1_140 else default) else (if code == 493 then w1_141 else default)))))

private def w1b11 (code : Nat) : Weights :=
  if code < 518 then (if code < 503 then (if code < 499 then (if code < 497 then (if code == 494 then w1_142 else default) else (if code < 498 then (if code == 497 then w1_143 else default) else (if code == 498 then w1_144 else default))) else (if code < 500 then (if code == 499 then w1_145 else default) else (if code < 501 then (if code == 500 then w1_146 else default) else (if code == 501 then w1_147 else default)))) else (if code < 515 then (if code < 513 then (if code == 503 then w1_148 else default) else (if code < 514 then (if code == 513 then w1_149 else default) else (if code == 514 then w1_150 else default))) else (if code < 516 then (if code == 515 then w1_151 else default) else (if code < 517 then (if code == 516 then w1_152 else default) else (if code == 517 then w1_153 else default))))) else (if code < 533 then (if code < 521 then (if code < 519 then (if code == 518 then w1_154 else default) else (if code < 520 then (if code == 519 then w1_155 else default) else (if code == 520 then w1_156 else default))) else (if code < 531 then (if code == 521 then w1_157 else default) else (if code < 532 then (if code == 531 then w1_158 else default) else (if code == 532 then w1_159 else default)))) else (if code < 537 then (if code < 534 then (if code == 533 then w1_160 else default) else (if code < 535 then (if code == 534 then w1_161 else default) else (if code == 535 then w1_162 else default))) else (if code < 538 then (if code == 537 then w1_163 else default) else (if code < 539 then (if code == 538 then w1_164 else default) else (if code == 539 then w1_165 else default)))))

private def w1b12 (code : Nat) : Weights :=
  if code < 672 then (if code < 654 then (if code < 651 then (if code < 649 then (if code == 648 then w1_134 else default) else (if code < 650 then (if code == 649 then w1_137 else default) else (if code == 650 then w1_140 else default))) else (if code < 652 then (if code == 651 then w1_135 else default) else (if code < 653 then (if code == 652 then w1_138 else default) else (if code == 653 then w1_141 else default)))) else (if code < 667 then (if code < 655 then (if code == 654 then w1_136 else default) else (if code < 656 then (if code == 655 then w1_139 else default) else (if code == 656 then w1_142 else default))) else (if code < 668 then (if code == 667 then w1_144 else default) else (if code < 670 then (if code == 668 then w1_147 else default) else (if code == 670 then w1_145 else default))))) else (if code < 705 then (if code < 702 then (if code < 673 then (if code == 672 then w1_143 else default) else (if code < 674 then (if code == 673 then w1_146 else default) else (if code == 674 then w1_148 else default))) else (if code < 703 then (if code == 702 then w1_166 else default) else (if code < 704 then (if code == 703 then w1_167 else default) else (if code == 704 then w1_168 else default)))) else (if code < 708 then (if code < 706 then (if code == 705 then w1_167 else default) else (if code < 707 then (if code == 706 then w1_169 else default) else (if code == 707 then w1_170 else default))) else (if code < 709 then (if code == 708 then w1_168 else default) else (if code < 710 then (if code == 709 then w1_170 else default) else (if code == 710 then w1_171 else default)))))

private def w1b13 (code : Nat) : Weights :=
  if code < 724 then (if code < 717 then (if code < 714 then (if code < 712 then (if code == 711 then w1_172 else default) else (if code < 713 then (if code == 712 then w1_173 else default) else (if code == 713 then w1_174 else default))) else (if code < 715 then (if code == 714 then w1_175 else default) else (if code < 716 then (if code == 715 then w1_176 else default) else (if code == 716 then w1_177 else default)))) else (if code < 721 then (if code < 719 then (if code == 717 then w1_178 else default) else (if code < 720 then (if code == 719 then w1_179 else default) else (if code == 720 then w1_172 else default))) else (if code < 722 then (if code == 721 then w1_175 else default) else (if code < 723 then (if code == 722 then w1_178 else default) else (if code == 723 then w1_173 else default))))) else (if code < 731 then (if code < 728 then (if code < 726 then (if code == 724 then w1_176 else default) else (if code < 727 then (if code == 726 then w1_174 else default) else (if code == 727 then w1_177 else default))) else (if code < 729 then (if code == 728 then w1_179 else default) else (if code < 730 then (if code == 729 then w1_180 else default) else (if code == 730 then w1_181 else default)))) else (if code < 734 then (if code < 732 then (if code == 731 then w1_182 else default) else (if code < 733 then (if code == 732 then w1_183 else default) else (if code == 733 then w1_184 else default))) else (if code < 735 then (if code == 734 then w1_185 else default) else (if code < 736 then (if code == 735 then w1_186 else default) else (if code == 736 then w1_187 else default)))))

private def w1b14 (code : Nat) : Weights :=
  if code < 750 then (if code < 743 then (if code < 740 then (if code < 738 then (if code == 737 then w1_188 else default) else (if code < 739 then (if code == 738 then w1_189 else default) else (if code == 739 then w1_190 else default))) else (if code < 741 then (if code == 740 then w1_191 else default) else (if code < 742 then (if code == 741 then w1_192 else default) else (if code == 742 then w1_193 else default)))) else (if code < 747 then (if code < 744 then (if code == 743 then w1_194 else default) else (if code < 746 then (if code == 744 then w1_195 else default) else (if code == 746 then w1_196 else default))) else (if code < 748 then (if code == 747 then w1_197 else default) else (if code < 749 then (if code == 748 then w1_198 else default) else (if code == 749 then w1_199 else default))))) else (if code < 757 then (if code < 754 then (if code < 751 then (if code == 750 then w1_200 else default) else (if code < 753 then (if code == 751 then w1_201 else default) else (if code == 753 then w1_202 else default))) else (if code < 755 then (if code == 754 then w1_203 else default) else (if code < 756 then (if code == 755 then w1_204 else default) else (if code == 756 then w1_149 else default)))) else (if code < 760 then (if code < 758 then (if code == 757 then w1_152 else default) else (if code < 759 then (if code == 758 then w1_155 else default) else (if code == 759 then w1_150 else default))) else (if code < 761 then (if code == 760 then w1_153 else default) else (if code < 762 then (if code == 761 then w1_156 else default) else (if code == 762 then w1_151 else default)))))

private def w1b15 (code : Nat) : Weights :=
  if code < 812 then (if code < 769 then (if code < 766 then (if code < 764 then (if code == 763 then w1_154 else default) else (if code < 765 then (if code == 764 then w1_157 else default) else (if code == 765 then w1_158 else default))) else (if code < 767 then (if code == 766 then w1_161 else default) else (if code < 768 then (if code == 767 then w1_163 else default) else (if code == 768 then w1_159 else default)))) else (if code < 773 then (if code < 770 then (if code == 769 then w1_162 else default) else (if code < 771 then (if code == 770 then w1_164 else default) else (if code == 771 then w1_160 else default))) else (if code < 810 then (if code == 773 then w1_165 else default) else (if code < 811 then (if code == 810 then w1_180 else default) else (if code == 811 then w1_183 else default))))) else (if code < 818 then (if code < 815 then (if code < 813 then (if code == 812 then w1_186 else default) else (if code < 814 then (if code == 813 then w1_181 else default) else (if code == 814 then w1_184 else default))) else (if code < 816 then (if code == 815 then w1_187 else default) else (if code < 817 then (if code == 816 then w1_182 else default) else (if code == 817 then w1_185 else default)))) else (if code < 821 then (if code < 819 then (if code == 818 then w1_188 else default) else (if code < 820 then (if code == 819 then w1_197 else default) else (if code == 820 then w1_200 else default))) else (if code < 822 then (if code == 821 then w1_202 else default) else (if code < 823 then (if code == 822 then w1_198 else default) else (if code == 823 then w1_201 else default)))))

private def w1b16 (code : Nat) : Weights :=
  if code < 839 then (if code < 831 then (if code < 828 then (if code < 825 then (if code == 824 then w1_203 else default) else (if code < 827 then (if code == 825 then w1_199 else default) else (if code == 827 then w1_204 else default))) else (if code < 829 then (if code == 828 then w1_189 else default) else (if code < 830 then (if code == 829 then w1_192 else default) else (if code == 830 then w1_195 else default)))) else (if code < 835 then (if code < 832 then (if code == 831 then w1_190 else default) else (if code < 834 then (if code == 832 then w1_193 else default) else (if code == 834 then w1_191 else default))) else (if code < 836 then (if code == 835 then w1_194 else default) else (if code < 837 then (if code == 836 then w1_196 else default) else (if code == 837 then w1_205 else default))))) else (if code < 847 then (if code < 844 then (if code < 842 then (if code == 839 then w1_206 else default) else (if code < 843 then (if code == 842 then w1_207 else default) else (if code == 843 then w1_206 else default))) else (if code < 845 then (if code == 844 then w1_207 else default) else (if code < 846 then (if code == 845 then w1_208 else default) else (if code == 846 then w1_209 else default)))) else (if code < 850 then (if code < 848 then (if code == 847 then w1_210 else default) else (if code < 849 then (if code == 848 then w1_211 else default) else (if code == 849 then w1_212 else default))) else (if code < 851 then (if code == 850 then w1_213 else default) else (if code < 852 then (if code == 851 then w1_214 else default) else (if code == 852 then w1_215 else default)))))

private def w1b17 (code : Nat) : Weights :=
  if code < 873 then (if code < 861 then (if code < 857 then (if code < 855 then (if code == 854 then w1_216 else default) else (if code < 856 then (if code == 855 then w1_209 else default) else (if code == 856 then w1_212 else default))) else (if code < 858 then (if code == 857 then w1_215 else default) else (if code < 859 then (if code == 858 then w1_210 else default) else (if code == 859 then w1_213 else default)))) else (if code < 866 then (if code < 862 then (if code == 861 then w1_211 else default) else (if code < 863 then (if code == 862 then w1_214 else default) else (if code == 863 then w1_216 else default))) else (if code < 870 then (if code == 866 then w1_217 else default) else (if code < 872 then (if code == 870 then w1_217 else default) else (if code == 872 then w1_218 else default))))) else (if code < 888 then (if code < 881 then (if code < 875 then (if code == 873 then w1_219 else default) else (if code < 879 then (if code == 875 then w1_220 else default) else (if code == 879 then w1_221 else default))) else (if code < 882 then (if code == 881 then w1_222 else default) else (if code < 884 then (if code == 882 then w1_219 else default) else (if code == 884 then w1_221 else default)))) else (if code < 893 then (if code < 890 then (if code == 888 then w1_220 else default) else (if code < 891 then (if code == 890 then w1_222 else default) else (if code == 891 then w1_223 else default))) else (if code < 894 then (if code == 893 then w1_224 else default) else (if code < 896 then (if code == 894 then w1_225 else default) else (if code == 896 then w1_226 else default)))))

private def w1b18 (code : Nat) : Weights :=
  if code < 920 then (if code < 909 then (if code < 902 then (if code < 899 then (if code == 897 then w1_227 else default) else (if code < 900 then (if code == 899 then w1_228 else default) else (if code == 900 then w1_229 else default))) else (if code < 903 then (if code == 902 then w1_230 else default) else (if code < 905 then (if code == 903 then w1_231 else default) else (if code == 905 then w1_232 else default)))) else (if code < 915 then (if code < 911 then (if code == 909 then w1_233 else default) else (if code < 912 then (if code == 911 then w1_234 else default) else (if code == 912 then w1_235 else default))) else (if code < 917 then (if code == 915 then w1_236 else default) else (if code < 918 then (if code == 917 then w1_237 else default) else (if code == 918 then w1_238 else default))))) else (if code < 929 then (if code < 924 then (if code < 921 then (if code == 920 then w1_239 else default) else (if code < 923 then (if code == 921 then w1_240 else default) else (if code == 923 then w1_241 else default))) else (if code < 926 then (if code == 924 then w1_242 else default) else (if code < 927 then (if code == 926 then w1_243 else default) else (if code == 927 then w1_244 else default)))) else (if code < 945 then (if code < 933 then (if code == 929 then w1_245 else default) else (if code < 935 then (if code == 933 then w1_246 else default) else (if code == 935 then w1_247 else default))) else (if code < 947 then (if code == 945 then w1_248 else default) else (if code < 948 then (if code == 947 then w1_249 else default) else (if code == 948 then w1_250 else default)))))

private def w1b19 (code : Nat) : Weights :=
  if code < 981 then (if code < 972 then (if code < 963 then (if code < 951 then (if code == 950 then w1_251 else default) else (if code < 953 then (if code == 951 then w1_252 else default) else (if code == 953 then w1_253 else default))) else (if code < 966 then (if code == 963 then w1_254 else default) else (if code < 971 then (if code == 966 then w1_255 else default) else (if code == 971 then w1_256 else default)))) else (if code < 978 then (if code < 973 then (if code == 972 then w1_223 else default) else (if code < 974 then (if code == 973 then w1_225 else default) else (if code == 974 then w1_227 else default))) else (if code < 979 then (if code == 978 then w1_224 else default) else (if code < 980 then (if code == 979 then w1_226 else default) else (if code == 980 then w1_228 else default))))) else (if code < 991 then (if code < 987 then (if code < 982 then (if code == 981 then w1_233 else default) else (if code < 983 then (if code == 982 then w1_235 else default) else (if code == 983 then w1_236 else default))) else (if code < 989 then (if code == 987 then w1_234 else default) else (if code < 990 then (if code == 989 then w1_237 else default) else (if code == 990 then w1_229 else default)))) else (if code < 1026 then (if code < 996 then (if code == 991 then w1_231 else default) else (if code < 997 then (if code == 996 then w1_230 else default) else (if code == 997 then w1_232 else default))) else (if code < 1027 then (if code == 1026 then w1_257 else default) else (if code < 1028 then (if code == 1027 then w1_258 else default) else (if code == 1028 then w1_259 else default)))))

private def w1b20 (code : Nat) : Weights :=
  if code < 1046 then (if code < 1037 then (if code < 1034 then (if code < 1030 then (if code == 1029 then w1_260 else default) else (if code < 1031 then (if code == 1030 then w1_261 else default) else (if code == 1031 then w1_262 else default))) else (if code < 1035 then (if code == 1034 then w1_263 else default) else (if code < 1036 then (if code == 1035 then w1_264 else default) else (if code == 1036 then w1_265 else default)))) else (if code < 1043 then (if code < 1038 then (if code == 1037 then w1_266 else default) else (if code < 1041 then (if code == 1038 then w1_267 else default) else (if code == 1041 then w1_268 else default))) else (if code < 1044 then (if code == 1043 then w1_269 else default) else (if code < 1045 then (if code == 1044 then w1_270 else default) else (if code == 1045 then w1_271 else default))))) else (if code < 1053 then (if code < 1050 then (if code < 1047 then (if code == 1046 then w1_272 else default) else (if code < 1048 then (if code == 1047 then w1_273 else default) else (if code == 1048 then w1_274 else default))) else (if code < 1051 then (if code == 1050 then w1_275 else default) else (if code < 1052 then (if code == 1051 then w1_276 else default) else (if code == 1052 then w1_277 else default)))) else (if code < 1056 then (if code < 1054 then (if code == 1053 then w1_278 else default) else (if code < 1055 then (if code == 1054 then w1_279 else default) else (if code == 1055 then w1_280 else default))) else (if code < 1057 then (if code == 1056 then w1_281 else default) else (if code < 1058 then (if code == 1057 then w1_282 else default) else (if code == 1058 then w1_283 else default)))))

private def w1b21 (code : Nat) : Weights :=
  if code < 1080 then (if code < 1067 then (if code < 1064 then (if code < 1061 then (if code == 1060 then w1_284 else default) else (if code < 1063 then (if code == 1061 then w1_285 else default) else (if code == 1063 then w1_286 else default))) else (if code < 1065 then (if code == 1064 then w1_287 else default) else (if code < 1066 then (if code == 1065 then w1_288 else default) else (if code == 1066 then w1_289 else default)))) else (if code < 1073 then (if code < 1070 then (if code == 1067 then w1_290 else default) else (if code < 1072 then (if code == 1070 then w1_291 else default) else (if code == 1072 then w1_292 else default))) else (if code < 1075 then (if code == 1073 then w1_293 else default) else (if code < 1078 then (if code == 1075 then w1_294 else default) else (if code == 1078 then w1_295 else default))))) else (if code < 1098 then (if code < 1086 then (if code < 1081 then (if code == 1080 then w1_238 else default) else (if code < 1082 then (if code == 1081 then w1_240 else default) else (if code == 1082 then w1_242 else default))) else (if code < 1087 then (if code == 1086 then w1_239 else default) else (if code < 1088 then (if code == 1087 then w1_241 else default) else (if code == 1088 then w1_243 else default)))) else (if code < 1106 then (if code < 1100 then (if code == 1098 then w1_244 else default) else (if code < 1104 then (if code == 1100 then w1_246 else default) else (if code == 1104 then w1_245 else default))) else (if code < 1107 then (if code == 1106 then w1_247 else default) else (if code < 1108 then (if code == 1107 then w1_257 else default) else (if code == 1108 then w1_260 else default)))))

private def w1b22 (code : Nat) : Weights :=
  if code < 1124 then (if code < 1117 then (if code < 1114 then (if code < 1111 then (if code == 1110 then w1_258 else default) else (if code < 1113 then (if code == 1111 then w1_261 else default) else (if code == 1113 then w1_259 else default))) else (if code < 1115 then (if code == 1114 then w1_262 else default) else (if code < 1116 then (if code == 1115 then w1_263 else default) else (if code == 1116 then w1_270 else default)))) else (if code < 1120 then (if code < 1118 then (if code == 1117 then w1_273 else default) else (if code < 1119 then (if code == 1118 then w1_275 else default) else (if code == 1119 then w1_271 else default))) else (if code < 1121 then (if code == 1120 then w1_274 else default) else (if code < 1122 then (if code == 1121 then w1_276 else default) else (if code == 1122 then w1_272 else default))))) else (if code < 1133 then (if code < 1127 then (if code < 1125 then (if code == 1124 then w1_277 else default) else (if code < 1126 then (if code == 1125 then w1_264 else default) else (if code == 1126 then w1_267 else default))) else (if code < 1128 then (if code == 1127 then w1_268 else default) else (if code < 1131 then (if code == 1128 then w1_265 else default) else (if code == 1131 then w1_266 else default)))) else (if code < 1136 then (if code < 1134 then (if code == 1133 then w1_269 else default) else (if code < 1135 then (if code == 1134 then w1_296 else default) else (if code == 1135 then w1_297 else default))) else (if code < 1137 then (if code == 1136 then w1_298 else default) else (if code < 1138 then (if code == 1137 then w1_297 else default) else (if code == 1138 then w1_299 else default)))))

private def w1b23 (code : Nat) : Weights :=
  if code < 1152 then (if code < 1145 then (if code < 1142 then (if code < 1140 then (if code == 1139 then w1_300 else default) else (if code < 1141 then (if code == 1140 then w1_298 else default) else (if code == 1141 then w1_300 else default))) else (if code < 1143 then (if code == 1142 then w1_301 else default) else (if code < 1144 then (if code == 1143 then w1_302 else default) else (if code == 1144 then w1_303 else default)))) else (if code < 1148 then (if code < 1146 then (if code == 1145 then w1_304 else default) else (if code < 1147 then (if code == 1146 then w1_305 else default) else (if code == 1147 then w1_306 else default))) else (if code < 1149 then (if code == 1148 then w1_307 else default) else (if code < 1151 then (if code == 1149 then w1_308 else default) else (if code == 1151 then w1_309 else default))))) else (if code < 1159 then (if code < 1155 then (if code < 1153 then (if code == 1152 then w1_302 else default) else (if code < 1154 then (if code == 1153 then w1_305 else default) else (if code == 1154 then w1_308 else default))) else (if code < 1156 then (if code == 1155 then w1_303 else default) else (if code < 1158 then (if code == 1156 then w1_306 else default) else (if code == 1158 then w1_304 else default)))) else (if code < 1162 then (if code < 1160 then (if code == 1159 then w1_307 else default) else (if code < 1161 then (if code == 1160 then w1_309 else default) else (if code == 1161 then w1_310 else default))) else (if code < 1163 then (if code == 1162 then w1_311 else default) else (if code < 1164 then (if code == 1163 then w1_312 else default) else (if code == 1164 then w1_313 else default)))))

private def w1b24 (code : Nat) : Weights :=
  if code < 1178 then (if code < 1171 then (if code < 1168 then (if code < 1166 then (if code == 1165 then w1_314 else default) else (if code < 1167 then (if code == 1166 then w1_315 else default) else (if code == 1167 then w1_316 else default))) else (if code < 1169 then (if code == 1168 then w1_317 else default) else (if code < 1170 then (if code == 1169 then w1_318 else default) else (if code == 1170 then w1_319 else default)))) else (if code < 1174 then (if code < 1172 then (if code == 1171 then w1_320 else default) else (if code < 1173 then (if code == 1172 then w1_321 else default) else (if code == 1173 then w1_322 else default))) else (if code < 1175 then (if code == 1174 then w1_323 else default) else (if code < 1176 then (if code == 1175 then w1_324 else default) else (if code == 1176 then w1_325 else default))))) else (if code < 1185 then (if code < 1181 then (if code < 1179 then (if code == 1178 then w1_326 else default) else (if code < 1180 then (if code == 1179 then w1_327 else default) else (if code == 1180 then w1_328 else default))) else (if code < 1182 then (if code == 1181 then w1_329 else default) else (if code < 1183 then (if code == 1182 then w1_330 else default) else (if code == 1183 then w1_331 else default)))) else (if code < 1188 then (if code < 1186 then (if code == 1185 then w1_332 else default) else (if code < 1187 then (if code == 1186 then w1_333 else default) else (if code == 1187 then w1_334 else default))) else (if code < 1189 then (if code == 1188 then w1_248 else default) else (if code < 1190 then (if code == 1189 then w1_250 else default) else (if code == 1190 then w1_252 else default)))))

private def w1b25 (code : Nat) : Weights :=
  if code < 1222 then (if code < 1215 then (if code < 1197 then (if code < 1195 then (if code == 1194 then w1_249 else default) else (if code < 1196 then (if code == 1195 then w1_251 else default) else (if code == 1196 then w1_253 else default))) else (if code < 1198 then (if code == 1197 then w1_254 else default) else (if code < 1205 then (if code == 1198 then w1_255 else default) else (if code == 1205 then w1_256 else default)))) else (if code < 1219 then (if code < 1216 then (if code == 1215 then w1_278 else default) else (if code < 1218 then (if code == 1216 then w1_281 else default) else (if code == 1218 then w1_279 else default))) else (if code < 1220 then (if code == 1219 then w1_282 else default) else (if code < 1221 then (if code == 1220 then w1_284 else default) else (if code == 1221 then w1_280 else default))))) else (if code < 1234 then (if code < 1228 then (if code < 1223 then (if code == 1222 then w1_283 else default) else (if code < 1227 then (if code == 1223 then w1_285 else default) else (if code == 1227 then w1_292 else default))) else (if code < 1229 then (if code == 1228 then w1_294 else default) else (if code < 1230 then (if code == 1229 then w1_295 else default) else (if code == 1230 then w1_293 else default)))) else (if code < 1239 then (if code < 1236 then (if code == 1234 then w1_288 else default) else (if code < 1237 then (if code == 1236 then w1_286 else default) else (if code == 1237 then w1_289 else default))) else (if code < 1240 then (if code == 1239 then w1_287 else default) else (if code < 1241 then (if code == 1240 then w1_290 else default) else (if code == 1241 then w1_291 else default)))))

private def w1b26 (code : Nat) : Weights :=
  if code < 1254 then (if code < 1248 then (if code < 1245 then (if code < 1243 then (if code == 1242 then w1_310 else default) else (if code < 1244 then (if code == 1243 then w1_313 else default) else (if code == 1244 then w1_316 else default))) else (if code < 1246 then (if code == 1245 then w1_311 else default) else (if code < 1247 then (if code == 1246 then w1_314 else default) else (if code == 1247 then w1_317 else default)))) else (if code < 1251 then (if code < 1249 then (if code == 1248 then w1_312 else default) else (if code < 1250 then (if code == 1249 then w1_315 else default) else (if code == 1250 then w1_318 else default))) else (if code < 1252 then (if code == 1251 then w1_327 else default) else (if code < 1253 then (if code == 1252 then w1_330 else default) else (if code == 1253 then w1_332 else default))))) else (if code < 1261 then (if code < 1257 then (if code < 1255 then (if code == 1254 then w1_328 else default) else (if code < 1256 then (if code == 1255 then w1_331 else default) else (if code == 1256 then w1_333 else default))) else (if code < 1259 then (if code == 1257 then w1_329 else default) else (if code < 1260 then (if code == 1259 then w1_334 else default) else (if code == 1260 then w1_319 else default)))) else (if code < 1264 then (if code < 1262 then (if code == 1261 then w1_322 else default) else (if code < 1263 then (if code == 1262 then w1_325 else default) else (if code == 1263 then w1_320 else default))) else (if code < 1266 then (if code == 1264 then w1_323 else default) else (if code < 1267 then (if code == 1266 then w1_321 else default) else (if code == 1267 then w1_324 else default)))))

private def w1b27 (code : Nat) : Weights :=
  if code < 1280 then (if code < 1274 then (if code < 1271 then (if code < 1269 then (if code == 1268 then w1_326 else default) else (if code < 1270 then (if code == 1269 then w1_335 else default) else (if code == 1270 then w1_336 else default))) else (if code < 1272 then (if code == 1271 then w1_337 else default) else (if code < 1273 then (if code == 1272 then w1_336 else default) else (if code == 1273 then w1_338 else default)))) else (if code < 1277 then (if code < 1275 then (if code == 1274 then w1_339 else default) else (if code < 1276 then (if code == 1275 then w1_337 else default) else (if code == 1276 then w1_339 else default))) else (if code < 1278 then (if code == 1277 then w1_340 else default) else (if code < 1279 then (if code == 1278 then w1_341 else default) else (if code == 1279 then w1_342 else default))))) else (if code < 1287 then (if code < 1283 then (if code < 1281 then (if code == 1280 then w1_343 else default) else (if code < 1282 then (if code == 1281 then w1_344 else default) else (if code == 1282 then w1_345 else default))) else (if code < 1284 then (if code == 1283 then w1_346 else default) else (if code < 1286 then (if code == 1284 then w1_347 else default) else (if code == 1286 then w1_348 else default)))) else (if code < 1290 then (if code < 1288 then (if code == 1287 then w1_341 else default) else (if code < 1289 then (if code == 1288 then w1_344 else default) else (if code == 1289 then w1_347 else default))) else (if code < 1291 then (if code == 1290 then w1_342 else default) else (if code < 1293 then (if code == 1291 then w1_345 else default) else (if code == 1293 then w1_343 else default)))))

private def w1b28 (code : Nat) : Weights :=
  if code < 1329 then (if code < 1315 then (if code < 1306 then (if code < 1295 then (if code == 1294 then w1_346 else default) else (if code < 1300 then (if code == 1295 then w1_348 else default) else (if code == 1300 then w1_349 else default))) else (if code < 1308 then (if code == 1306 then w1_350 else default) else (if code < 1309 then (if code == 1308 then w1_351 else default) else (if code == 1309 then w1_352 else default)))) else (if code < 1324 then (if code < 1317 then (if code == 1315 then w1_351 else default) else (if code < 1318 then (if code == 1317 then w1_350 else default) else (if code == 1318 then w1_352 else default))) else (if code < 1326 then (if code == 1324 then w1_353 else default) else (if code < 1327 then (if code == 1326 then w1_354 else default) else (if code == 1327 then w1_355 else default))))) else (if code < 1341 then (if code < 1335 then (if code < 1330 then (if code == 1329 then w1_356 else default) else (if code < 1333 then (if code == 1330 then w1_357 else default) else (if code == 1333 then w1_358 else default))) else (if code < 1336 then (if code == 1335 then w1_359 else default) else (if code < 1338 then (if code == 1336 then w1_360 else default) else (if code == 1338 then w1_361 else default)))) else (if code < 1345 then (if code < 1342 then (if code == 1341 then w1_362 else default) else (if code < 1344 then (if code == 1342 then w1_363 else default) else (if code == 1344 then w1_364 else default))) else (if code < 1347 then (if code == 1345 then w1_365 else default) else (if code < 1348 then (if code == 1347 then w1_366 else default) else (if code == 1348 then w1_367 else default)))))

private def w1b29 (code : Nat) : Weights :=
  if code < 1381 then (if code < 1359 then (if code < 1354 then (if code < 1351 then (if code == 1350 then w1_368 else default) else (if code < 1353 then (if code == 1351 then w1_369 else default) else (if code == 1353 then w1_370 else default))) else (if code < 1356 then (if code == 1354 then w1_371 else default) else (if code < 1357 then (if code == 1356 then w1_372 else default) else (if code == 1357 then w1_373 else default)))) else (if code < 1365 then (if code < 1360 then (if code == 1359 then w1_374 else default) else (if code < 1363 then (if code == 1360 then w1_375 else default) else (if code == 1363 then w1_376 else default))) else (if code < 1377 then (if code == 1365 then w1_377 else default) else (if code < 1380 then (if code == 1377 then w1_378 else default) else (if code == 1380 then w1_379 else default))))) else (if code < 1399 then (if code < 1395 then (if code < 1383 then (if code == 1381 then w1_380 else default) else (if code < 1384 then (if code == 1383 then w1_381 else default) else (if code == 1384 then w1_382 else default))) else (if code < 1396 then (if code == 1395 then w1_383 else default) else (if code < 1398 then (if code == 1396 then w1_384 else default) else (if code == 1398 then w1_385 else default)))) else (if code < 1405 then (if code < 1401 then (if code == 1399 then w1_386 else default) else (if code < 1402 then (if code == 1401 then w1_387 else default) else (if code == 1402 then w1_388 else default))) else (if code < 1406 then (if code == 1405 then w1_354 else default) else (if code < 1407 then (if code == 1406 then w1_356 else default) else (if code == 1407 then w1_353 else default)))))

private def w1b30 (code : Nat) : Weights :=
  if code < 1458 then (if code < 1417 then (if code < 1414 then (if code < 1409 then (if code == 1408 then w1_355 else default) else (if code < 1413 then (if code == 1409 then w1_357 else default) else (if code == 1413 then w1_362 else default))) else (if code < 1415 then (if code == 1414 then w1_364 else default) else (if code < 1416 then (if code == 1415 then w1_366 else default) else (if code == 1416 then w1_363 else default)))) else (if code < 1424 then (if code < 1418 then (if code == 1417 then w1_365 else default) else (if code < 1423 then (if code == 1418 then w1_367 else default) else (if code == 1423 then w1_359 else default))) else (if code < 1425 then (if code == 1424 then w1_361 else default) else (if code < 1426 then (if code == 1425 then w1_358 else default) else (if code == 1426 then w1_360 else default))))) else (if code < 1468 then (if code < 1462 then (if code < 1459 then (if code == 1458 then w1_389 else default) else (if code < 1460 then (if code == 1459 then w1_390 else default) else (if code == 1460 then w1_391 else default))) else (if code < 1464 then (if code == 1462 then w1_392 else default) else (if code < 1467 then (if code == 1464 then w1_393 else default) else (if code == 1467 then w1_394 else default)))) else (if code < 1472 then (if code < 1469 then (if code == 1468 then w1_395 else default) else (if code < 1471 then (if code == 1469 then w1_396 else default) else (if code == 1471 then w1_397 else default))) else (if code < 1473 then (if code == 1472 then w1_398 else default) else (if code < 1476 then (if code == 1473 then w1_399 else default) else (if code == 1476 then w1_400 else default)))))

private def w1b31 (code : Nat) : Weights :=
  if code < 1493 then (if code < 1486 then (if code < 1483 then (if code < 1478 then (if code == 1477 then w1_401 else default) else (if code < 1482 then (if code == 1478 then w1_402 else default) else (if code == 1482 then w1_403 else default))) else (if code < 1484 then (if code == 1483 then w1_404 else default) else (if code < 1485 then (if code == 1484 then w1_405 else default) else (if code == 1485 then w1_406 else default)))) else (if code < 1490 then (if code < 1488 then (if code == 1486 then w1_407 else default) else (if code < 1489 then (if code == 1488 then w1_408 else default) else (if code == 1489 then w1_409 else default))) else (if code < 1491 then (if code == 1490 then w1_410 else default) else (if code < 1492 then (if code == 1491 then w1_411 else default) else (if code == 1492 then w1_412 else default))))) else (if code < 1500 then (if code < 1497 then (if code < 1495 then (if code == 1493 then w1_413 else default) else (if code < 1496 then (if code == 1495 then w1_414 else default) else (if code == 1496 then w1_415 else default))) else (if code < 1498 then (if code == 1497 then w1_416 else default) else (if code < 1499 then (if code == 1498 then w1_417 else default) else (if code == 1499 then w1_418 else default)))) else (if code < 1504 then (if code < 1502 then (if code == 1500 then w1_419 else default) else (if code < 1503 then (if code == 1502 then w1_420 else default) else (if code == 1503 then w1_421 else default))) else (if code < 1506 then (if code == 1504 then w1_422 else default) else (if code < 1507 then (if code == 1506 then w1_423 else default) else (if code == 1507 then w1_424 else default)))))

private def w1b32 (code : Nat) : Weights :=
  if code < 1541 then (if code < 1517 then (if code < 1514 then (if code < 1512 then (if code == 1511 then w1_425 else default) else (if code < 1513 then (if code == 1512 then w1_368 else default) else (if code == 1513 then w1_370 else default))) else (if code < 1515 then (if code == 1514 then w1_372 else default) else (if code < 1516 then (if code == 1515 then w1_369 else default) else (if code == 1516 then w1_371 else default)))) else (if code < 1533 then (if code < 1530 then (if code == 1517 then w1_373 else default) else (if code < 1532 then (if code == 1530 then w1_374 else default) else (if code == 1532 then w1_377 else default))) else (if code < 1534 then (if code == 1533 then w1_375 else default) else (if code < 1539 then (if code == 1534 then w1_376 else default) else (if code == 1539 then w1_389 else default))))) else (if code < 1551 then (if code < 1545 then (if code < 1542 then (if code == 1541 then w1_393 else default) else (if code < 1543 then (if code == 1542 then w1_390 else default) else (if code == 1543 then w1_392 else default))) else (if code < 1548 then (if code == 1545 then w1_391 else default) else (if code < 1550 then (if code == 1548 then w1_400 else default) else (if code == 1550 then w1_403 else default)))) else (if code < 1556 then (if code < 1553 then (if code == 1551 then w1_401 else default) else (if code < 1554 then (if code == 1553 then w1_404 else default) else (if code == 1554 then w1_402 else default))) else (if code < 1557 then (if code == 1556 then w1_405 else default) else (if code < 1559 then (if code == 1557 then w1_394 else default) else (if code == 1559 then w1_399 else default)))))

private def w1b33 (code : Nat) : Weights :=
  if code < 1575 then (if code < 1568 then (if code < 1564 then (if code < 1561 then (if code == 1560 then w1_395 else default) else (if code < 1563 then (if code == 1561 then w1_397 else default) else (if code == 1563 then w1_396 else default))) else (if code < 1566 then (if code == 1564 then w1_398 else default) else (if code < 1567 then (if code == 1566 then w1_426 else default) else (if code == 1567 then w1_427 else default)))) else (if code < 1572 then (if code < 1569 then (if code == 1568 then w1_428 else default) else (if code < 1571 then (if code == 1569 then w1_427 else default) else (if code == 1571 then w1_429 else default))) else (if code < 1573 then (if code == 1572 then w1_428 else default) else (if code < 1574 then (if code == 1573 then w1_429 else default) else (if code == 1574 then w1_430 else default))))) else (if code < 1586 then (if code < 1581 then (if code < 1576 then (if code == 1575 then w1_431 else default) else (if code < 1577 then (if code == 1576 then w1_432 else default) else (if code == 1577 then w1_433 else default))) else (if code < 1583 then (if code == 1581 then w1_434 else default) else (if code < 1584 then (if code == 1583 then w1_435 else default) else (if code == 1584 then w1_431 else default)))) else (if code < 1592 then (if code < 1587 then (if code == 1586 then w1_434 else default) else (if code < 1590 then (if code == 1587 then w1_432 else default) else (if code == 1590 then w1_433 else default))) else (if code < 1593 then (if code == 1592 then w1_435 else default) else (if code < 1594 then (if code == 1593 then w1_436 else default) else (if code == 1594 then w1_437 else default)))))

private def w1b34 (code : Nat) : Weights :=
  if code < 1613 then (if code < 1604 then (if code < 1601 then (if code < 1598 then (if code == 1596 then w1_438 else default) else (if code < 1600 then (if code == 1598 then w1_439 else default) else (if code == 1600 then w1_440 else default))) else (if code < 1602 then (if code == 1601 then w1_441 else default) else (if code < 1603 then (if code == 1602 then w1_442 else default) else (if code == 1603 then w1_443 else default)))) else (if code < 1610 then (if code < 1605 then (if code == 1604 then w1_444 else default) else (if code < 1607 then (if code == 1605 then w1_445 else default) else (if code == 1607 then w1_446 else default))) else (if code < 1611 then (if code == 1610 then w1_447 else default) else (if code < 1612 then (if code == 1611 then w1_448 else default) else (if code == 1612 then w1_449 else default))))) else (if code < 1622 then (if code < 1619 then (if code < 1614 then (if code == 1613 then w1_450 else default) else (if code < 1615 then (if code == 1614 then w1_451 else default) else (if code == 1615 then w1_452 else default))) else (if code < 1620 then (if code == 1619 then w1_453 else default) else (if code < 1621 then (if code == 1620 then w1_378 else default) else (if code == 1621 then w1_379 else default)))) else (if code < 1629 then (if code < 1624 then (if code == 1622 then w1_381 else default) else (if code < 1625 then (if code == 1624 then w1_380 else default) else (if code == 1625 then w1_382 else default))) else (if code < 1630 then (if code == 1629 then w1_383 else default) else (if code < 1631 then (if code == 1630 then w1_385 else default) else (if code == 1631 then w1_387 else default)))))

private def w1b35 (code : Nat) : Weights :=
  if code < 1657 then (if code < 1650 then (if code < 1647 then (if code < 1633 then (if code == 1632 then w1_384 else default) else (if code < 1634 then (if code == 1633 then w1_386 else default) else (if code == 1634 then w1_388 else default))) else (if code < 1648 then (if code == 1647 then w1_406 else default) else (if code < 1649 then (if code == 1648 then w1_408 else default) else (if code == 1649 then w1_411 else default)))) else (if code < 1654 then (if code < 1651 then (if code == 1650 then w1_407 else default) else (if code < 1652 then (if code == 1651 then w1_409 else default) else (if code == 1652 then w1_412 else default))) else (if code < 1655 then (if code == 1654 then w1_410 else default) else (if code < 1656 then (if code == 1655 then w1_413 else default) else (if code == 1656 then w1_421 else default))))) else (if code < 1668 then (if code < 1664 then (if code < 1659 then (if code == 1657 then w1_423 else default) else (if code < 1660 then (if code == 1659 then w1_422 else default) else (if code == 1660 then w1_424 else default))) else (if code < 1666 then (if code == 1664 then w1_425 else default) else (if code < 1667 then (if code == 1666 then w1_416 else default) else (if code == 1667 then w1_419 else default)))) else (if code < 1672 then (if code < 1669 then (if code == 1668 then w1_414 else default) else (if code < 1671 then (if code == 1669 then w1_417 else default) else (if code == 1671 then w1_415 else default))) else (if code < 1673 then (if code == 1672 then w1_418 else default) else (if code < 1674 then (if code == 1673 then w1_420 else default) else (if code == 1674 then w1_436 else default)))))

private def w1b36 (code : Nat) : Weights :=
  if code < 1693 then (if code < 1684 then (if code < 1681 then (if code < 1677 then (if code == 1675 then w1_438 else default) else (if code < 1679 then (if code == 1677 then w1_437 else default) else (if code == 1679 then w1_440 else default))) else (if code < 1682 then (if code == 1681 then w1_439 else default) else (if code < 1683 then (if code == 1682 then w1_441 else default) else (if code == 1683 then w1_448 else default)))) else (if code < 1689 then (if code < 1686 then (if code == 1684 then w1_451 else default) else (if code < 1687 then (if code == 1686 then w1_449 else default) else (if code == 1687 then w1_452 else default))) else (if code < 1691 then (if code == 1689 then w1_450 else default) else (if code < 1692 then (if code == 1691 then w1_453 else default) else (if code == 1692 then w1_442 else default))))) else (if code < 1702 then (if code < 1699 then (if code < 1695 then (if code == 1693 then w1_445 else default) else (if code < 1698 then (if code == 1695 then w1_443 else default) else (if code == 1698 then w1_444 else default))) else (if code < 1700 then (if code == 1699 then w1_446 else default) else (if code < 1701 then (if code == 1700 then w1_447 else default) else (if code == 1701 then w1_454 else default)))) else (if code < 1705 then (if code < 1703 then (if code == 1702 then w1_455 else default) else (if code < 1704 then (if code == 1703 then w1_456 else default) else (if code == 1704 then w1_455 else default))) else (if code < 1706 then (if code == 1705 then w1_457 else default) else (if code < 1707 then (if code == 1706 then w1_458 else default) else (if code == 1707 then w1_456 else default)))))

private def w1b37 (code : Nat) : Weights :=
  if code < 1718 then (if code < 1713 then (if code < 1711 then (if code < 1710 then (if code == 1708 then w1_458 else default) else (if code == 1710 then w1_459 else default)) else (if code < 1712 then (if code == 1711 then w1_460 else default) else (if code == 1712 then w1_461 else default))) else (if code < 1715 then (if code < 1714 then (if code == 1713 then w1_462 else default) else (if code == 1714 then w1_463 else default)) else (if code < 1716 then (if code == 1715 then w1_464 else default) else (if code == 1716 then w1_465 else default)))) else (if code < 1722 then (if code < 1720 then (if code < 1719 then (if code == 1718 then w1_466 else default) else (if code == 1719 then w1_459 else default)) else (if code < 1721 then (if code == 1720 then w1_462 else default) else (if code == 1721 then w1_465 else default))) else (if code < 1725 then (if code < 1723 then (if code == 1722 then w1_460 else default) else (if code == 1723 then w1_463 else default)) else (if code < 1726 then (if code == 1725 then w1_461 else default) else (if code < 1727 then (if code == 1726 then w1_464 else default) else (if code == 1727 then w1_466 else default)))))

private def lookup1 (code : Nat) : Weights :=
  if code < 950 then (if code < 390 then (if code < 134 then (if code < 53 then (if code < 26 then (w1b0 code) else (w1b1 code)) else (if code < 107 then (w1b2 code) else (w1b3 code))) else (if code < 246 then (if code < 198 then (w1b4 code) else (w1b5 code)) else (if code < 289 then (w1b6 code) else (if code < 339 then (w1b7 code) else (w1b8 code))))) else (if code < 737 then (if code < 494 then (if code < 439 then (w1b9 code) else (w1b10 code)) else (if code < 648 then (w1b11 code) else (if code < 711 then (w1b12 code) else (w1b13 code)))) else (if code < 824 then (if code < 763 then (w1b14 code) else (w1b15 code)) else (if code < 854 then (w1b16 code) else (if code < 897 then (w1b17 code) else (w1b18 code)))))) else (if code < 1294 then (if code < 1139 then (if code < 1060 then (if code < 1029 then (w1b19 code) else (w1b20 code)) else (if code < 1110 then (w1b21 code) else (w1b22 code))) else (if code < 1194 then (if code < 1165 then (w1b23 code) else (w1b24 code)) else (if code < 1242 then (w1b25 code) else (if code < 1268 then (w1b26 code) else (w1b27 code))))) else (if code < 1560 then (if code < 1408 then (if code < 1350 then (w1b28 code) else (w1b29 code)) else (if code < 1477 then (w1b30 code) else (if code < 1511 then (w1b31 code) else (w1b32 code)))) else (if code < 1632 then (if code < 1596 then (w1b33 code) else (w1b34 code)) else (if code < 1675 then (w1b35 code) else (if code < 1708 then (w1b36 code) else (w1b37 code))))))

private def w2_1 : Weights := ⟨253900,5809766,-2297916,0,0,0,8964436,0⟩
private def w2_2 : Weights := ⟨0,0,0,0,0,0,8815072,0⟩
private def w2_3 : Weights := ⟨0,0,0,0,0,0,13009820,0⟩
private def w2_4 : Weights := ⟨0,0,0,-20962847,0,0,0,0⟩
private def w2_5 : Weights := ⟨0,0,0,-48211588,0,0,0,0⟩
private def w2_6 : Weights := ⟨0,0,0,-9990133,956793,0,14835383,0⟩
private def w2_7 : Weights := ⟨0,23947293,0,-2232630,2771955,0,7676051,0⟩
private def w2_8 : Weights := ⟨0,18629567,21886192,313380,0,0,0,0⟩
private def w2_9 : Weights := ⟨0,-2762753,-10020735,5164230,0,0,0,0⟩
private def w2_10 : Weights := ⟨0,0,8763002,-7189797,0,0,0,0⟩
private def w2_11 : Weights := ⟨-45192538,-38399237,0,15985071,0,0,0,0⟩
private def w2_12 : Weights := ⟨0,0,0,11681121,0,0,179258,0⟩
private def w2_13 : Weights := ⟨0,0,0,-17458040,0,0,14112556,0⟩
private def w2_14 : Weights := ⟨0,0,0,-34414991,0,0,6849220,0⟩
private def w2_15 : Weights := ⟨0,400466,3911643,-8023487,429367,0,73146,0⟩
private def w2_16 : Weights := ⟨3506534,0,-3039299,-4728977,0,0,0,0⟩
private def w2_17 : Weights := ⟨0,0,0,0,0,0,2882843,0⟩
private def w2_18 : Weights := ⟨0,0,0,-9609825,0,0,2529331,0⟩
private def w2_19 : Weights := ⟨0,7385380,0,0,0,0,0,0⟩
private def w2_20 : Weights := ⟨0,0,0,4983507,0,0,12670531,0⟩
private def w2_21 : Weights := ⟨0,0,0,0,0,0,2868574,0⟩
private def w2_22 : Weights := ⟨-276490,-1376312,0,-10907335,0,0,0,0⟩
private def w2_23 : Weights := ⟨0,0,0,0,3211304,0,5527061,0⟩
private def w2_24 : Weights := ⟨0,19322806,0,4241056,0,0,0,0⟩
private def w2_25 : Weights := ⟨-7217168,9866486,-5271887,-10721897,0,0,0,0⟩
private def w2_26 : Weights := ⟨0,0,0,-2187171,0,0,0,0⟩
private def w2_27 : Weights := ⟨0,6325752,0,0,0,0,0,0⟩
private def w2_28 : Weights := ⟨0,7553194,0,-1206570,0,0,0,0⟩
private def w2_29 : Weights := ⟨0,0,0,0,0,0,4417679,0⟩
private def w2_30 : Weights := ⟨0,0,0,-8717205,0,0,0,0⟩
private def w2_31 : Weights := ⟨0,0,0,-22399864,0,0,0,0⟩
private def w2_32 : Weights := ⟨0,2289777,0,0,0,0,2380258,0⟩
private def w2_33 : Weights := ⟨-931572,0,12308155,-4767018,0,0,0,0⟩
private def w2_34 : Weights := ⟨0,0,0,6061311,0,0,7347677,0⟩
private def w2_35 : Weights := ⟨6868357,0,0,0,0,0,205345,0⟩
private def w2_36 : Weights := ⟨-6791587,0,17716593,2383579,0,0,0,0⟩
private def w2_37 : Weights := ⟨-3619443,1036892,329298,0,0,0,3579221,0⟩
private def w2_38 : Weights := ⟨-16663992,0,5199858,7130185,0,0,0,0⟩
private def w2_39 : Weights := ⟨0,0,0,-8894602,0,0,10218063,0⟩
private def w2_40 : Weights := ⟨-2904670,4010967,0,-18253056,0,0,0,0⟩
private def w2_41 : Weights := ⟨-3547166,1788686,-4005257,0,0,0,0,0⟩
private def w2_42 : Weights := ⟨0,0,0,-24966889,0,0,0,0⟩
private def w2_43 : Weights := ⟨0,0,0,-44024227,0,0,7155074,0⟩
private def w2_44 : Weights := ⟨3256601,13694210,0,-5208261,0,0,0,0⟩
private def w2_45 : Weights := ⟨0,0,0,0,0,0,11201505,0⟩
private def w2_46 : Weights := ⟨37713132,71612233,63220286,-18541988,0,0,0,0⟩
private def w2_47 : Weights := ⟨-7116986,5016795,12799656,-16242484,0,0,0,0⟩
private def w2_48 : Weights := ⟨0,0,0,-23561707,0,0,0,0⟩
private def w2_49 : Weights := ⟨9908469,4380980,0,0,0,0,2288366,0⟩
private def w2_50 : Weights := ⟨0,0,0,-20745125,0,0,0,0⟩
private def w2_51 : Weights := ⟨0,0,0,-3343402,0,0,0,0⟩
private def w2_52 : Weights := ⟨-103795,4099672,3225347,-2928864,0,0,1171410,0⟩
private def w2_53 : Weights := ⟨0,2397097,28396874,-1303076,0,0,0,0⟩
private def w2_54 : Weights := ⟨0,0,0,-19529637,0,0,0,0⟩
private def w2_55 : Weights := ⟨0,0,0,-16520439,0,0,0,0⟩
private def w2_56 : Weights := ⟨0,0,3483829,-19750661,0,0,0,0⟩
private def w2_57 : Weights := ⟨0,0,0,-22533967,0,0,1276201,0⟩
private def w2_58 : Weights := ⟨2130311,13673001,3244162,-5221340,0,0,0,0⟩
private def w2_59 : Weights := ⟨-9568788,5205968,22104129,0,0,0,0,0⟩
private def w2_60 : Weights := ⟨0,0,0,-10114362,0,0,824851,0⟩
private def w2_61 : Weights := ⟨0,1843493,-3977447,-4144288,0,0,0,0⟩
private def w2_62 : Weights := ⟨0,0,0,-1676143,0,0,0,0⟩
private def w2_63 : Weights := ⟨0,0,0,-20242067,0,0,0,0⟩
private def w2_64 : Weights := ⟨-843340,0,164323,-1621688,0,0,0,0⟩
private def w2_65 : Weights := ⟨0,0,0,-507172,0,0,855005,0⟩
private def w2_66 : Weights := ⟨0,0,0,2366675,0,0,1852555,0⟩
private def w2_67 : Weights := ⟨0,0,3268444,-2127419,0,0,0,0⟩
private def w2_68 : Weights := ⟨0,0,0,0,0,0,957069,0⟩
private def w2_69 : Weights := ⟨-2452941,0,0,-2959277,0,0,0,0⟩
private def w2_70 : Weights := ⟨-1282102,5221119,0,9327769,0,0,0,0⟩
private def w2_71 : Weights := ⟨0,0,-2517310,0,0,0,0,0⟩
private def w2_72 : Weights := ⟨-2339654,0,-598403,-1474899,0,0,0,0⟩
private def w2_73 : Weights := ⟨0,6017845,2598221,0,0,0,2702420,0⟩
private def w2_74 : Weights := ⟨0,0,0,-8354368,0,0,0,0⟩
private def w2_75 : Weights := ⟨0,2459766,223898,-2959277,0,0,0,0⟩
private def w2_76 : Weights := ⟨0,9827195,11913270,0,0,0,0,0⟩
private def w2_77 : Weights := ⟨0,0,-9660264,-1000748,0,0,0,0⟩
private def w2_78 : Weights := ⟨0,1784422,-3211926,1149129,0,0,0,0⟩
private def w2_79 : Weights := ⟨0,8031119,0,0,0,0,3589983,0⟩
private def w2_80 : Weights := ⟨1749309,0,0,-8816953,0,0,0,0⟩
private def w2_81 : Weights := ⟨-7537880,17209709,0,0,0,0,0,0⟩
private def w2_82 : Weights := ⟨0,5642088,0,0,0,0,0,0⟩
private def w2_83 : Weights := ⟨0,2339734,-13160390,-24632996,0,0,0,0⟩
private def w2_84 : Weights := ⟨0,6525084,18055847,0,0,0,2592222,0⟩
private def w2_85 : Weights := ⟨-14368109,11419074,24958511,11844099,0,0,10571673,0⟩
private def w2_86 : Weights := ⟨0,3201550,-2523308,1851557,0,0,0,0⟩
private def w2_87 : Weights := ⟨0,8260074,20318831,0,0,0,1883483,0⟩
private def w2_88 : Weights := ⟨0,0,-5895642,-5970681,0,0,0,0⟩
private def w2_89 : Weights := ⟨-4775716,6318068,-1767096,-348191,0,0,0,0⟩
private def w2_90 : Weights := ⟨-2310678,512954,0,0,0,0,0,0⟩
private def w2_91 : Weights := ⟨-5803397,6920057,0,-7201717,0,0,0,0⟩
private def w2_92 : Weights := ⟨-1756503,7563948,0,4846640,0,0,0,0⟩
private def w2_93 : Weights := ⟨-9158498,0,2419283,-557511,0,0,2659682,0⟩
private def w2_94 : Weights := ⟨0,502286,6791512,-4145677,0,0,0,0⟩
private def w2_95 : Weights := ⟨939371,0,-821005,-2393763,0,0,0,0⟩
private def w2_96 : Weights := ⟨-3333683,0,3889360,-1245137,0,0,0,0⟩
private def w2_97 : Weights := ⟨-3674924,4506738,-337232,3107450,0,0,0,0⟩
private def w2_98 : Weights := ⟨-1955093,8206782,17712599,-3907808,0,0,897443,0⟩
private def w2_99 : Weights := ⟨3607749,4859561,0,-2295777,0,0,66351,0⟩
private def w2_100 : Weights := ⟨-2747470,5446720,10048574,0,0,0,0,0⟩
private def w2_101 : Weights := ⟨0,16721,0,1191567,0,0,0,0⟩
private def w2_102 : Weights := ⟨0,5234782,7788722,-1432786,0,0,0,0⟩
private def w2_103 : Weights := ⟨0,0,0,274258,27543394,0,0,0⟩
private def w2_104 : Weights := ⟨-5788308,6277810,33763795,-20925267,10952751,0,0,0⟩
private def w2_105 : Weights := ⟨0,0,0,-9989871,0,0,3650917,0⟩
private def w2_106 : Weights := ⟨-20618625,6491977,-2985084,0,0,0,0,0⟩
private def w2_107 : Weights := ⟨0,0,33833244,-13046900,0,0,0,0⟩
private def w2_108 : Weights := ⟨0,7372377,1974839,0,0,0,0,0⟩
private def w2_109 : Weights := ⟨8449032,5900205,-3986344,0,0,0,0,0⟩
private def w2_110 : Weights := ⟨-11427130,19091887,5704934,-19035542,0,0,0,0⟩
private def w2_111 : Weights := ⟨1227448,35307397,38308313,-30123674,0,0,1286180,0⟩
private def w2_112 : Weights := ⟨-270058,12069932,-4656092,-9067488,0,0,0,0⟩
private def w2_113 : Weights := ⟨2538738,312450,-1555204,-14917433,0,0,0,0⟩
private def w2_114 : Weights := ⟨-16353688,21747609,13387194,-28234605,0,0,0,0⟩
private def w2_115 : Weights := ⟨-3602842,1610733,25527907,-27228014,0,0,0,0⟩
private def w2_116 : Weights := ⟨0,3229825,-17898981,-20227195,0,0,0,0⟩
private def w2_117 : Weights := ⟨-12992435,14306973,3953739,0,0,0,0,0⟩
private def w2_118 : Weights := ⟨0,10286489,0,0,0,0,0,0⟩
private def w2_119 : Weights := ⟨-147132,8509556,0,0,0,0,0,0⟩
private def w2_120 : Weights := ⟨0,9482534,8242588,-4178657,0,0,0,0⟩
private def w2_121 : Weights := ⟨0,0,0,-1437472,0,0,376040,0⟩
private def w2_122 : Weights := ⟨-5744016,17131251,1985068,-7421347,0,0,376040,0⟩
private def w2_123 : Weights := ⟨0,0,0,-24971496,0,0,0,0⟩
private def w2_124 : Weights := ⟨-6013679,6980176,1844290,-2048541,0,0,0,0⟩
private def w2_125 : Weights := ⟨-1900441,5240809,0,-2577694,0,0,0,0⟩
private def w2_126 : Weights := ⟨-3515569,2304129,1682929,-8032416,0,0,0,0⟩
private def w2_127 : Weights := ⟨597669,0,0,-8561569,0,0,0,0⟩
private def w2_128 : Weights := ⟨0,0,0,0,0,5809307,0,0⟩
private def w2_129 : Weights := ⟨0,0,0,0,0,461476,0,0⟩
private def w2_130 : Weights := ⟨0,0,0,-1391114,0,12847414,0,0⟩
private def w2_131 : Weights := ⟨0,0,0,-2161191,0,0,0,0⟩
private def w2_132 : Weights := ⟨0,0,0,0,0,19566312,0,26216342⟩
private def w2_133 : Weights := ⟨0,0,0,0,0,2404491,0,12646181⟩
private def w2_134 : Weights := ⟨0,0,0,-5956580,0,0,0,0⟩
private def w2_135 : Weights := ⟨0,0,0,-7259139,0,4030190,0,0⟩
private def w2_136 : Weights := ⟨0,0,0,-2416976,0,711879,0,0⟩
private def w2_137 : Weights := ⟨0,0,0,-7211533,0,0,0,0⟩
private def w2_138 : Weights := ⟨0,0,0,-2161191,0,1266062,0,0⟩
private def w2_139 : Weights := ⟨0,0,0,-6677831,0,4165568,0,0⟩
private def w2_140 : Weights := ⟨0,0,0,-2662688,0,1617294,0,0⟩
private def w2_141 : Weights := ⟨544726,0,0,-2142999,0,1368699,0,0⟩
private def w2_142 : Weights := ⟨0,0,0,0,0,2343477,0,0⟩
private def w2_143 : Weights := ⟨0,0,0,-4807451,0,4080230,0,0⟩
private def w2_144 : Weights := ⟨0,0,0,0,908775,173290,0,0⟩
private def w2_145 : Weights := ⟨0,0,0,0,0,1745718,0,0⟩
private def w2_146 : Weights := ⟨0,0,0,0,0,3623142,0,0⟩
private def w2_147 : Weights := ⟨0,0,0,-1001274,0,113148,0,0⟩
private def w2_148 : Weights := ⟨0,0,0,0,0,6793607,0,0⟩
private def w2_149 : Weights := ⟨0,0,0,0,0,2063963,0,0⟩
private def w2_150 : Weights := ⟨0,0,0,0,0,3394062,0,0⟩
private def w2_151 : Weights := ⟨0,0,0,1503289,0,126081,0,1954598⟩
private def w2_152 : Weights := ⟨0,0,0,0,5256626,0,0,0⟩
private def w2_153 : Weights := ⟨0,0,0,-732360,0,1201798,0,0⟩
private def w2_154 : Weights := ⟨0,0,0,-2522154,0,0,0,0⟩
private def w2_155 : Weights := ⟨0,0,0,17510,0,0,0,0⟩
private def w2_156 : Weights := ⟨0,0,0,-816384,0,0,0,0⟩
private def w2_157 : Weights := ⟨0,0,0,0,0,2118883,0,0⟩
private def w2_158 : Weights := ⟨0,0,0,0,0,1422135,0,0⟩
private def w2_159 : Weights := ⟨0,0,0,-4325468,0,9305494,0,23895889⟩
private def w2_160 : Weights := ⟨0,0,0,644893,0,1601855,0,0⟩
private def w2_161 : Weights := ⟨0,0,0,-9727839,6045957,4055513,0,0⟩
private def w2_162 : Weights := ⟨0,0,0,-194281,0,10884054,0,31304850⟩
private def w2_163 : Weights := ⟨0,0,0,1145844,0,0,0,0⟩
private def w2_164 : Weights := ⟨0,0,0,-13622186,0,8532705,0,0⟩
private def w2_165 : Weights := ⟨0,0,0,0,0,8116468,0,9958211⟩
private def w2_166 : Weights := ⟨0,0,0,-7046614,0,4166850,0,0⟩
private def w2_167 : Weights := ⟨0,0,0,-4713143,0,4743444,0,0⟩
private def w2_168 : Weights := ⟨0,0,0,-2166609,0,4949931,0,0⟩
private def w2_169 : Weights := ⟨0,0,0,0,0,143174,0,0⟩
private def w2_170 : Weights := ⟨0,0,0,-2018336,0,2341513,0,0⟩
private def w2_171 : Weights := ⟨0,0,0,307158,0,5653815,0,0⟩
private def w2_172 : Weights := ⟨0,0,0,0,0,792889,0,0⟩
private def w2_173 : Weights := ⟨0,0,0,-915288,0,2581692,0,3188451⟩
private def w2_174 : Weights := ⟨0,0,0,-11261449,0,3152695,0,1237745⟩
private def w2_175 : Weights := ⟨0,0,0,-17454270,0,3609268,0,0⟩
private def w2_176 : Weights := ⟨0,0,0,-1300363,0,3628331,0,8205956⟩
private def w2_177 : Weights := ⟨0,0,0,-2546555,0,1056087,0,0⟩
private def w2_178 : Weights := ⟨0,0,0,-9511310,0,3563206,0,5309633⟩
private def w2_179 : Weights := ⟨0,0,0,0,0,4299383,0,3504311⟩
private def w2_180 : Weights := ⟨0,0,0,-944854,0,689777,0,0⟩
private def w2_181 : Weights := ⟨0,0,0,-10125344,0,3283692,0,0⟩
private def w2_182 : Weights := ⟨0,0,0,-9931151,0,3017625,0,0⟩
private def w2_183 : Weights := ⟨0,0,0,-11496179,0,2533012,0,0⟩
private def w2_184 : Weights := ⟨0,0,0,-19490691,0,3171495,0,0⟩
private def w2_185 : Weights := ⟨0,0,0,7516272,0,4069370,0,19867227⟩
private def w2_186 : Weights := ⟨0,0,0,5646349,0,0,0,0⟩
private def w2_187 : Weights := ⟨0,0,0,-2445981,0,2831646,0,6959628⟩
private def w2_188 : Weights := ⟨0,0,0,-1165826,0,0,0,0⟩
private def w2_189 : Weights := ⟨0,0,0,-2675441,0,0,0,0⟩
private def w2_190 : Weights := ⟨0,0,0,-15308032,0,2261163,0,631663⟩
private def w2_191 : Weights := ⟨0,0,0,-8660130,1814587,0,0,0⟩
private def w2_192 : Weights := ⟨0,0,0,-20565566,0,2076656,0,0⟩
private def w2_193 : Weights := ⟨0,0,224586,-357138,0,1194674,0,0⟩
private def w2_194 : Weights := ⟨0,0,0,0,0,856649,0,0⟩
private def w2_195 : Weights := ⟨0,0,0,0,0,861456,0,0⟩
private def w2_196 : Weights := ⟨0,0,0,0,0,111864,0,0⟩
private def w2_197 : Weights := ⟨0,0,434699,0,0,1007265,0,0⟩
private def w2_198 : Weights := ⟨0,0,0,0,0,312102,0,0⟩
private def w2_199 : Weights := ⟨0,0,0,0,0,1367874,0,0⟩
private def w2_200 : Weights := ⟨0,0,0,-357138,0,93360,0,0⟩
private def w2_201 : Weights := ⟨-1100083,0,0,-4579123,6082066,292463,0,0⟩
private def w2_202 : Weights := ⟨0,0,0,-5752196,0,3224793,0,0⟩
private def w2_203 : Weights := ⟨0,0,0,-552293,0,0,0,0⟩
private def w2_204 : Weights := ⟨0,0,0,0,0,547457,0,0⟩
private def w2_205 : Weights := ⟨0,0,0,0,0,1126737,0,0⟩
private def w2_206 : Weights := ⟨0,0,0,-343709,0,457835,0,0⟩
private def w2_207 : Weights := ⟨0,0,0,-125860,0,392515,0,0⟩
private def w2_208 : Weights := ⟨0,0,0,742212,0,0,0,0⟩
private def w2_209 : Weights := ⟨-2505071,0,3523566,0,0,606532,0,0⟩
private def w2_210 : Weights := ⟨-968744,0,-509453,984487,0,735177,0,955518⟩
private def w2_211 : Weights := ⟨0,0,0,0,2935513,0,0,0⟩
private def w2_212 : Weights := ⟨190535,0,149054,608954,0,0,0,946997⟩
private def w2_213 : Weights := ⟨0,0,0,0,0,1422256,0,0⟩
private def w2_214 : Weights := ⟨0,0,0,0,0,121024,0,0⟩
private def w2_215 : Weights := ⟨0,0,0,0,0,1412982,0,0⟩
private def w2_216 : Weights := ⟨0,0,883573,0,0,0,0,0⟩
private def w2_217 : Weights := ⟨0,0,0,0,0,302626,0,0⟩
private def w2_218 : Weights := ⟨0,0,0,0,0,2228874,0,0⟩
private def w2_219 : Weights := ⟨2312303,0,0,-1254890,0,631657,0,0⟩
private def w2_220 : Weights := ⟨0,0,0,0,0,244314,0,0⟩
private def w2_221 : Weights := ⟨0,0,0,0,0,1773426,0,0⟩
private def w2_222 : Weights := ⟨0,0,0,-8211050,13115586,0,0,0⟩
private def w2_223 : Weights := ⟨0,1553892,0,-2551074,0,1250896,0,0⟩
private def w2_224 : Weights := ⟨-10005517,0,0,-1668636,0,6117610,0,0⟩
private def w2_225 : Weights := ⟨0,0,0,0,0,3455558,0,0⟩
private def w2_226 : Weights := ⟨-12098230,1692495,417889,-6516469,0,14045526,0,7338161⟩
private def w2_227 : Weights := ⟨0,0,0,-11570900,0,6180506,0,0⟩
private def w2_228 : Weights := ⟨-10140865,0,0,0,0,0,0,0⟩
private def w2_229 : Weights := ⟨-10236549,-6613497,-4157346,-1478721,0,73559,0,0⟩
private def w2_230 : Weights := ⟨0,4133428,6559031,0,0,643903,0,0⟩
private def w2_231 : Weights := ⟨0,2122274,1855566,0,0,872154,0,6565802⟩
private def w2_232 : Weights := ⟨0,2819624,0,1518809,0,1859526,0,6443424⟩
private def w2_233 : Weights := ⟨10339672,4059344,8648961,0,0,0,0,0⟩
private def w2_234 : Weights := ⟨-9443082,5188059,-363223,0,0,1106308,0,0⟩
private def w2_235 : Weights := ⟨0,8858093,0,-4486282,0,622753,0,0⟩
private def w2_236 : Weights := ⟨-14554735,7288204,11099730,0,0,3745912,0,7046085⟩
private def w2_237 : Weights := ⟨-16510681,5436510,-1485626,4179030,0,6526957,0,18045259⟩
private def w2_238 : Weights := ⟨-7635178,330237,0,-1405393,0,4121013,0,0⟩
private def w2_239 : Weights := ⟨-7450662,-1919751,0,-4422052,2553218,0,0,0⟩
private def w2_240 : Weights := ⟨0,0,0,-3566645,0,0,0,0⟩
private def w2_241 : Weights := ⟨5024378,0,-1808844,-7394962,0,0,0,21113087⟩
private def w2_242 : Weights := ⟨-1310604,9713404,0,-7234204,0,295415,0,0⟩
private def w2_243 : Weights := ⟨-15827552,11583867,14610425,-19935708,0,8380712,0,0⟩
private def w2_244 : Weights := ⟨-6103667,8092859,18308682,-9486367,0,1669975,0,0⟩
private def w2_245 : Weights := ⟨-8540038,5696914,416308,-12797315,0,2085920,0,0⟩
private def w2_246 : Weights := ⟨-4199211,0,-240382,-7270905,0,3484602,0,6715666⟩
private def w2_247 : Weights := ⟨-2302064,9098720,0,-14153036,3058636,159918,0,973588⟩
private def w2_248 : Weights := ⟨-9918050,0,712960,1961186,0,7349713,0,34472509⟩
private def w2_249 : Weights := ⟨0,8960033,0,3313391,0,9843434,0,37031618⟩
private def w2_250 : Weights := ⟨-9812027,7543714,-19826416,3829357,0,9507520,0,21429056⟩
private def w2_251 : Weights := ⟨0,0,-6442448,-14113352,0,3773720,0,0⟩
private def w2_252 : Weights := ⟨0,2328115,-782312,-43283755,0,2648268,0,0⟩
private def w2_253 : Weights := ⟨0,1802216,0,0,0,0,0,0⟩
private def w2_254 : Weights := ⟨-1884596,0,0,0,0,0,0,0⟩
private def w2_255 : Weights := ⟨0,428125,0,-998835,0,416042,0,0⟩
private def w2_256 : Weights := ⟨-12192930,343041,4174897,-4088820,0,27987,0,0⟩
private def w2_257 : Weights := ⟨-8922934,0,4166345,565882,0,2479038,0,0⟩
private def w2_258 : Weights := ⟨0,912281,0,0,0,0,0,0⟩
private def w2_259 : Weights := ⟨0,510581,0,0,0,1840024,0,0⟩
private def w2_260 : Weights := ⟨0,1124337,0,0,0,0,0,0⟩
private def w2_261 : Weights := ⟨0,0,0,0,0,4652221,0,0⟩
private def w2_262 : Weights := ⟨-433728,1282187,0,0,0,136447,0,0⟩
private def w2_263 : Weights := ⟨-3987514,0,0,-3142101,0,1478408,0,0⟩
private def w2_264 : Weights := ⟨0,0,0,0,0,3210433,0,0⟩
private def w2_265 : Weights := ⟨-5977891,0,2384874,-2811592,0,0,0,0⟩
private def w2_266 : Weights := ⟨0,0,0,-6648812,0,367798,0,0⟩
private def w2_267 : Weights := ⟨-4045125,2133395,-2396508,3152717,0,1445962,0,17919203⟩
private def w2_268 : Weights := ⟨0,1324811,0,0,0,776147,0,11755920⟩
private def w2_269 : Weights := ⟨-536278,1580335,1172889,-3521104,0,1056401,0,0⟩
private def w2_270 : Weights := ⟨-7189633,262427,2957690,-2948892,0,0,0,0⟩
private def w2_271 : Weights := ⟨-458691,0,-1369865,156893,0,1593330,0,4153631⟩
private def w2_272 : Weights := ⟨0,85761,0,-3321706,0,883168,0,0⟩
private def w2_273 : Weights := ⟨-3156932,2948892,6244071,-6745965,0,1210525,0,0⟩
private def w2_274 : Weights := ⟨-2089715,6929133,9591151,-3735205,0,242488,0,0⟩
private def w2_275 : Weights := ⟨0,0,0,-18451447,0,0,0,0⟩
private def w2_276 : Weights := ⟨0,0,0,-21032302,0,0,0,0⟩
private def w2_277 : Weights := ⟨0,0,0,16037319,0,0,0,0⟩
private def w2_278 : Weights := ⟨0,0,0,-15862982,0,0,0,0⟩
private def w2_279 : Weights := ⟨0,0,0,-6646573,0,0,0,0⟩
private def w2_280 : Weights := ⟨0,0,0,-20069421,0,0,0,0⟩
private def w2_281 : Weights := ⟨0,0,0,-13389844,0,0,0,0⟩
private def w2_282 : Weights := ⟨0,0,0,-10749910,0,0,0,0⟩
private def w2_283 : Weights := ⟨0,0,0,7656131,0,0,0,0⟩
private def w2_284 : Weights := ⟨0,0,0,-11495987,0,0,0,0⟩
private def w2_285 : Weights := ⟨0,0,0,-16274620,0,0,0,0⟩
private def w2_286 : Weights := ⟨0,0,0,-11748434,0,0,0,0⟩
private def w2_287 : Weights := ⟨0,0,0,-1397262,0,0,0,0⟩
private def w2_288 : Weights := ⟨0,0,0,1610889,1824631,0,0,0⟩
private def w2_289 : Weights := ⟨0,0,0,-231558,0,0,0,0⟩
private def w2_290 : Weights := ⟨0,0,0,4488415,0,0,0,0⟩
private def w2_291 : Weights := ⟨0,0,0,0,15336887,0,0,0⟩
private def w2_292 : Weights := ⟨0,0,0,-11056384,0,0,0,0⟩
private def w2_293 : Weights := ⟨-7338588,359924,123609,-8285103,0,0,0,0⟩
private def w2_294 : Weights := ⟨0,0,0,-42745657,2817124,0,0,0⟩
private def w2_295 : Weights := ⟨0,0,0,0,1467265,0,0,0⟩
private def w2_296 : Weights := ⟨0,0,0,-61321576,0,0,0,0⟩
private def w2_297 : Weights := ⟨0,0,0,-13354022,0,0,0,0⟩
private def w2_298 : Weights := ⟨0,0,0,-46609005,5148329,0,0,0⟩
private def w2_299 : Weights := ⟨-9465315,0,21285630,-34072080,0,0,0,0⟩
private def w2_300 : Weights := ⟨0,0,0,4606590,0,0,0,0⟩
private def w2_301 : Weights := ⟨0,0,0,-3182761,0,0,0,0⟩
private def w2_302 : Weights := ⟨0,0,0,-35000656,0,0,0,0⟩
private def w2_303 : Weights := ⟨0,0,0,1043532,5754584,0,0,0⟩
private def w2_304 : Weights := ⟨0,0,0,-2299340,0,0,0,0⟩
private def w2_305 : Weights := ⟨0,0,0,0,17109008,0,0,0⟩
private def w2_306 : Weights := ⟨0,0,0,-14589668,0,0,0,0⟩
private def w2_307 : Weights := ⟨0,0,0,-19314779,11828393,0,0,0⟩
private def w2_308 : Weights := ⟨0,0,0,-20757831,0,0,0,0⟩
private def w2_309 : Weights := ⟨0,0,0,13006969,0,0,0,0⟩
private def w2_310 : Weights := ⟨0,0,0,-3322614,0,0,0,0⟩
private def w2_311 : Weights := ⟨0,0,0,-19314779,0,0,0,0⟩
private def w2_312 : Weights := ⟨0,0,0,-20397019,0,0,0,0⟩
private def w2_313 : Weights := ⟨0,0,0,-791385,0,0,0,0⟩
private def w2_314 : Weights := ⟨0,0,0,1174651,0,0,0,0⟩
private def w2_315 : Weights := ⟨0,0,0,-1863373,0,0,0,0⟩
private def w2_316 : Weights := ⟨0,0,0,-5382302,0,0,0,0⟩
private def w2_317 : Weights := ⟨0,0,0,-5227931,562056,0,0,0⟩
private def w2_318 : Weights := ⟨-1224493,1541142,0,0,0,0,0,0⟩
private def w2_319 : Weights := ⟨0,0,0,2639948,0,0,0,0⟩
private def w2_320 : Weights := ⟨0,0,0,-6140861,0,0,0,0⟩
private def w2_321 : Weights := ⟨0,0,0,4338827,0,0,0,0⟩
private def w2_322 : Weights := ⟨0,0,0,-8765025,0,0,0,0⟩
private def w2_323 : Weights := ⟨0,0,0,-555319,2477741,0,0,0⟩
private def w2_324 : Weights := ⟨0,0,0,7814710,7809693,0,0,0⟩
private def w2_325 : Weights := ⟨0,0,0,0,418987,0,0,0⟩
private def w2_326 : Weights := ⟨0,0,0,-3267844,0,0,0,0⟩
private def w2_327 : Weights := ⟨-929850,0,0,-5734551,0,0,0,0⟩
private def w2_328 : Weights := ⟨0,0,0,2996468,0,0,0,0⟩
private def w2_329 : Weights := ⟨0,0,0,0,8306185,0,0,0⟩
private def w2_330 : Weights := ⟨0,0,0,0,1256087,0,0,0⟩
private def w2_331 : Weights := ⟨0,0,0,-3432042,0,0,0,0⟩
private def w2_332 : Weights := ⟨0,0,0,0,2023288,0,0,0⟩
private def w2_333 : Weights := ⟨-9061202,0,12023396,0,6526272,0,0,0⟩
private def w2_334 : Weights := ⟨0,0,0,-452855,3379217,0,0,0⟩
private def w2_335 : Weights := ⟨0,0,0,-1846270,6954033,0,0,0⟩
private def w2_336 : Weights := ⟨0,0,0,-18036938,0,0,0,0⟩
private def w2_337 : Weights := ⟨0,0,0,-18692011,0,0,0,0⟩
private def w2_338 : Weights := ⟨0,0,0,-11889121,0,0,0,0⟩
private def w2_339 : Weights := ⟨0,0,0,-1229653,113288,0,0,0⟩
private def w2_340 : Weights := ⟨0,0,0,2182345,0,0,0,0⟩
private def w2_341 : Weights := ⟨0,0,0,10301386,5153942,0,0,0⟩
private def w2_342 : Weights := ⟨0,0,0,22685308,0,0,0,0⟩
private def w2_343 : Weights := ⟨0,0,0,3318542,0,0,0,0⟩
private def w2_344 : Weights := ⟨0,0,0,-4697692,147074,0,0,0⟩
private def w2_345 : Weights := ⟨0,0,0,-6869015,0,0,0,0⟩
private def w2_346 : Weights := ⟨0,0,0,264810,10353208,0,0,0⟩
private def w2_347 : Weights := ⟨0,0,0,-427082,0,0,0,0⟩
private def w2_348 : Weights := ⟨0,0,0,-2994433,0,0,0,0⟩
private def w2_349 : Weights := ⟨0,0,0,-506426,0,0,0,0⟩
private def w2_350 : Weights := ⟨0,0,0,-12573141,0,0,0,0⟩
private def w2_351 : Weights := ⟨0,0,0,-2040772,0,0,0,0⟩
private def w2_352 : Weights := ⟨0,0,0,-3567874,0,0,0,0⟩
private def w2_353 : Weights := ⟨0,0,0,0,1637656,0,0,0⟩
private def w2_354 : Weights := ⟨0,1942224,0,-656162,0,0,0,0⟩
private def w2_355 : Weights := ⟨0,0,0,-10906540,0,0,0,0⟩
private def w2_356 : Weights := ⟨0,0,0,-6123402,572639,0,0,0⟩
private def w2_357 : Weights := ⟨0,0,0,-14843569,0,0,0,0⟩
private def w2_358 : Weights := ⟨0,0,0,-3041934,2673079,0,0,0⟩
private def w2_359 : Weights := ⟨-4740553,4258379,12018960,2430974,0,0,0,0⟩
private def w2_360 : Weights := ⟨-1928961,0,0,7425959,0,0,0,0⟩
private def w2_361 : Weights := ⟨-2803847,5263534,12322147,-27176446,0,0,0,0⟩
private def w2_362 : Weights := ⟨0,4376797,6042799,-2678398,0,0,0,0⟩
private def w2_363 : Weights := ⟨0,0,-1496204,4568311,19967553,0,0,0⟩
private def w2_364 : Weights := ⟨0,0,0,-5160815,0,0,0,0⟩
private def w2_365 : Weights := ⟨0,0,0,0,8974192,0,0,0⟩
private def w2_366 : Weights := ⟨-9379983,1833492,0,4356946,0,0,0,0⟩
private def w2_367 : Weights := ⟨-26049110,0,2557299,-353525,1150985,0,0,0⟩
private def w2_368 : Weights := ⟨0,0,0,7156451,16330330,0,0,0⟩
private def w2_369 : Weights := ⟨0,0,0,-1252183,0,0,0,0⟩
private def w2_370 : Weights := ⟨-2080857,5002714,-1617637,4220020,0,0,0,0⟩
private def w2_371 : Weights := ⟨0,0,0,-12327288,0,0,0,0⟩
private def w2_372 : Weights := ⟨-5035778,0,9867080,-21854255,0,0,0,0⟩
private def w2_373 : Weights := ⟨0,0,0,0,1191603,0,0,0⟩
private def w2_374 : Weights := ⟨-11111382,14735619,5498329,-2443191,0,0,0,0⟩
private def w2_375 : Weights := ⟨0,1412310,2773136,-2369364,0,0,0,0⟩
private def w2_376 : Weights := ⟨0,0,0,-28318499,0,0,0,0⟩
private def w2_377 : Weights := ⟨-4253139,-932391,-177904,-13659983,0,0,0,0⟩
private def w2_378 : Weights := ⟨0,0,0,-2001682,0,0,0,0⟩
private def w2_379 : Weights := ⟨0,0,0,-18746416,1850818,0,0,0⟩
private def w2_380 : Weights := ⟨0,0,0,-18922480,3227502,0,0,0⟩
private def w2_381 : Weights := ⟨0,0,0,-28267245,0,0,0,0⟩
private def w2_382 : Weights := ⟨-6756712,0,0,0,0,0,0,0⟩
private def w2_383 : Weights := ⟨-12633369,2162278,0,0,5171289,0,0,0⟩
private def w2_384 : Weights := ⟨0,0,0,0,4500077,0,0,0⟩
private def w2_385 : Weights := ⟨-9396877,14382352,-3510388,3992606,0,0,0,0⟩
private def w2_386 : Weights := ⟨0,14344722,8467760,1322200,0,0,0,0⟩
private def w2_387 : Weights := ⟨0,0,0,-13131973,90667,0,0,0⟩
private def w2_388 : Weights := ⟨-20478469,27141030,0,8211292,0,0,0,0⟩
private def w2_389 : Weights := ⟨-5472375,15222130,0,-4000622,0,0,0,0⟩
private def w2_390 : Weights := ⟨0,0,0,17173452,0,0,0,0⟩
private def w2_391 : Weights := ⟨-5272857,3560264,13304136,-10301751,0,0,0,0⟩
private def w2_392 : Weights := ⟨0,0,0,-8301674,0,0,0,0⟩
private def w2_393 : Weights := ⟨-1300492,2325465,0,1346632,0,0,0,0⟩
private def w2_394 : Weights := ⟨-2297699,7216355,-881602,9262234,0,0,0,0⟩
private def w2_395 : Weights := ⟨-5589055,5747690,0,0,0,0,0,0⟩
private def w2_396 : Weights := ⟨-29482969,4708612,0,0,0,0,0,0⟩
private def w2_397 : Weights := ⟨-2903798,0,8825934,-6937280,0,0,0,0⟩
private def w2_398 : Weights := ⟨-8304381,0,7072672,-10689582,0,0,0,0⟩
private def w2_399 : Weights := ⟨-8338772,0,0,-6327686,4534363,0,0,0⟩
private def w2_400 : Weights := ⟨-910434,0,0,0,0,0,0,0⟩
private def w2_401 : Weights := ⟨0,0,0,-1347625,0,0,0,0⟩
private def w2_402 : Weights := ⟨0,0,0,-3257664,0,0,0,0⟩
private def w2_403 : Weights := ⟨0,0,0,391564,0,0,0,0⟩
private def w2_404 : Weights := ⟨0,0,0,-10137899,0,0,0,0⟩
private def w2_405 : Weights := ⟨0,0,0,-3592434,0,0,0,0⟩
private def w2_406 : Weights := ⟨0,0,0,-9759805,0,0,0,0⟩
private def w2_407 : Weights := ⟨0,0,0,5908256,0,0,0,0⟩
private def w2_408 : Weights := ⟨0,0,0,2713445,0,0,0,0⟩
private def w2_409 : Weights := ⟨0,0,0,6295415,0,0,0,0⟩
private def w2_410 : Weights := ⟨0,0,0,-7935614,0,0,0,0⟩
private def w2_411 : Weights := ⟨0,0,0,-9034190,0,0,0,0⟩
private def w2_412 : Weights := ⟨0,0,0,0,149884,0,0,0⟩
private def w2_413 : Weights := ⟨0,0,0,-882894,0,0,0,0⟩
private def w2_414 : Weights := ⟨0,0,0,2489305,0,0,0,0⟩
private def w2_415 : Weights := ⟨0,0,0,-3222542,0,0,0,0⟩
private def w2_416 : Weights := ⟨0,0,0,-6266755,0,0,0,0⟩
private def w2_417 : Weights := ⟨0,0,0,540717,0,0,0,0⟩
private def w2_418 : Weights := ⟨0,0,0,5825242,0,0,0,0⟩
private def w2_419 : Weights := ⟨0,0,0,10234913,0,0,0,0⟩
private def w2_420 : Weights := ⟨0,0,0,6006007,0,0,0,0⟩
private def w2_421 : Weights := ⟨0,0,0,-6351478,0,0,0,0⟩
private def w2_422 : Weights := ⟨0,0,0,-673979,0,0,0,0⟩
private def w2_423 : Weights := ⟨0,0,0,50345,3791993,0,0,0⟩
private def w2_424 : Weights := ⟨0,0,0,10723554,0,0,0,0⟩
private def w2_425 : Weights := ⟨0,0,0,-3099450,0,0,0,0⟩
private def w2_426 : Weights := ⟨0,0,0,-24586672,0,0,0,0⟩
private def w2_427 : Weights := ⟨0,0,0,-4137591,0,0,0,0⟩
private def w2_428 : Weights := ⟨0,0,0,-1800931,0,0,0,0⟩
private def w2_429 : Weights := ⟨0,0,0,-15716226,0,0,0,0⟩
private def w2_430 : Weights := ⟨-1830374,9437572,1985649,-5439212,0,0,0,0⟩
private def w2_431 : Weights := ⟨0,0,0,-1247257,0,0,0,0⟩
private def w2_432 : Weights := ⟨0,0,0,-3895973,0,0,0,0⟩
private def w2_433 : Weights := ⟨0,0,0,-2430435,0,0,0,0⟩
private def w2_434 : Weights := ⟨0,0,0,-9218993,0,0,0,0⟩
private def w2_435 : Weights := ⟨0,0,0,-5027038,0,0,0,0⟩
private def w2_436 : Weights := ⟨0,0,0,-2829673,0,0,0,0⟩
private def w2_437 : Weights := ⟨0,5328066,3537021,-3856795,0,0,0,0⟩
private def w2_438 : Weights := ⟨0,0,0,-4691712,0,0,0,0⟩
private def w2_439 : Weights := ⟨0,0,0,-3226174,0,0,0,0⟩
private def w2_440 : Weights := ⟨0,0,0,-8423254,0,0,0,0⟩
private def w2_441 : Weights := ⟨0,0,0,-4231299,0,0,0,0⟩
private def w2_442 : Weights := ⟨0,0,0,1602250,0,0,0,0⟩
private def w2_443 : Weights := ⟨0,0,0,-1991363,2450024,0,0,0⟩
private def w2_444 : Weights := ⟨0,0,0,-1015119,0,0,0,0⟩
private def w2_445 : Weights := ⟨0,0,0,17769385,0,0,0,0⟩
private def w2_446 : Weights := ⟨0,0,0,4389577,0,0,0,0⟩
private def w2_447 : Weights := ⟨0,0,0,-4064946,0,0,0,0⟩
private def w2_448 : Weights := ⟨0,0,0,1919422,0,0,0,0⟩
private def w2_449 : Weights := ⟨0,0,0,7391181,0,0,0,0⟩
private def w2_450 : Weights := ⟨0,0,0,-286567,0,0,0,0⟩
private def w2_451 : Weights := ⟨0,0,0,14707334,0,0,0,0⟩
private def w2_452 : Weights := ⟨0,0,0,20090447,0,0,0,0⟩
private def w2_453 : Weights := ⟨0,0,0,-15329284,0,0,0,0⟩
private def w2_454 : Weights := ⟨0,0,0,3408685,0,0,0,0⟩
private def w2_455 : Weights := ⟨0,0,0,-4579856,0,0,0,0⟩
private def w2_456 : Weights := ⟨0,0,0,1507946,0,0,0,0⟩
private def w2_457 : Weights := ⟨0,0,0,-2924389,0,0,0,0⟩
private def w2_458 : Weights := ⟨0,0,0,-11902310,0,0,0,0⟩
private def w2_459 : Weights := ⟨0,0,0,16684204,0,0,0,0⟩
private def w2_460 : Weights := ⟨0,0,0,-19068037,0,0,0,0⟩
private def w2_461 : Weights := ⟨-5072388,488578,0,583252,0,0,0,0⟩
private def w2_462 : Weights := ⟨0,0,0,795739,0,0,0,0⟩
private def w2_463 : Weights := ⟨0,0,0,-1730588,0,0,0,0⟩
private def w2_464 : Weights := ⟨0,0,0,4354078,0,0,0,0⟩
private def w2_465 : Weights := ⟨0,0,0,-5903076,2677800,0,0,0⟩
private def w2_466 : Weights := ⟨0,0,0,840127,0,0,0,0⟩
private def w2_467 : Weights := ⟨0,0,0,-923249,0,0,0,0⟩
private def w2_468 : Weights := ⟨-5425636,0,0,0,0,0,0,0⟩
private def w2_469 : Weights := ⟨0,0,0,4012817,0,0,0,0⟩
private def w2_470 : Weights := ⟨0,0,0,-1039367,0,0,0,0⟩
private def w2_471 : Weights := ⟨0,0,0,-590065,0,0,0,0⟩
private def w2_472 : Weights := ⟨-3103540,0,461369,0,0,0,0,0⟩
private def w2_473 : Weights := ⟨0,0,0,-1887868,0,0,0,0⟩
private def w2_474 : Weights := ⟨0,0,0,2706964,0,0,0,0⟩
private def w2_475 : Weights := ⟨0,0,0,853577,0,0,0,0⟩
private def w2_476 : Weights := ⟨0,0,0,-960152,0,0,0,0⟩
private def w2_477 : Weights := ⟨0,0,0,10317284,0,0,0,0⟩
private def w2_478 : Weights := ⟨0,0,0,-4264084,0,0,0,0⟩
private def w2_479 : Weights := ⟨0,0,0,-25154439,0,0,0,0⟩
private def w2_480 : Weights := ⟨0,0,0,31651825,0,0,0,0⟩
private def w2_481 : Weights := ⟨0,0,0,9961125,0,0,0,0⟩
private def w2_482 : Weights := ⟨0,0,0,-16703445,0,0,0,0⟩
private def w2_483 : Weights := ⟨0,0,0,-3175170,0,0,0,0⟩
private def w2_484 : Weights := ⟨0,0,0,-7441211,0,0,0,0⟩
private def w2_485 : Weights := ⟨0,0,0,-9117700,0,0,0,0⟩
private def w2_486 : Weights := ⟨-6370870,2156067,5394957,0,0,0,0,0⟩
private def w2_487 : Weights := ⟨0,0,0,0,1189770,0,0,0⟩
private def w2_488 : Weights := ⟨0,0,0,1044571,10914412,0,0,0⟩
private def w2_489 : Weights := ⟨0,0,0,-3726033,0,0,0,0⟩
private def w2_490 : Weights := ⟨0,0,0,-1184634,0,0,0,0⟩
private def w2_491 : Weights := ⟨0,0,0,-11280476,0,0,0,0⟩
private def w2_492 : Weights := ⟨0,0,0,-26121,0,0,0,0⟩
private def w2_493 : Weights := ⟨0,0,0,2066925,0,0,0,0⟩
private def w2_494 : Weights := ⟨-17714186,2893166,-11263102,-23399081,0,0,0,0⟩
private def w2_495 : Weights := ⟨0,0,0,0,5646724,0,0,0⟩
private def w2_496 : Weights := ⟨0,0,0,11330970,0,0,0,0⟩
private def w2_497 : Weights := ⟨0,0,0,-36965052,0,0,0,0⟩
private def w2_498 : Weights := ⟨0,0,0,2609538,0,0,0,0⟩
private def w2_499 : Weights := ⟨-1304218,0,5332049,1869471,0,0,0,0⟩
private def w2_500 : Weights := ⟨0,0,0,-5746493,0,0,0,0⟩
private def w2_501 : Weights := ⟨0,0,0,248832,5468984,0,0,0⟩
private def w2_502 : Weights := ⟨0,0,0,-7632271,0,0,0,0⟩
private def w2_503 : Weights := ⟨-141906,363818,0,0,0,0,0,0⟩
private def w2_504 : Weights := ⟨0,0,0,-8543,815966,0,0,0⟩
private def w2_505 : Weights := ⟨0,0,0,-3124287,0,0,0,0⟩
private def w2_506 : Weights := ⟨0,0,0,-795739,2570768,0,0,0⟩
private def w2_507 : Weights := ⟨-8528024,321725,6002832,0,0,0,0,0⟩
private def w2_508 : Weights := ⟨-5199931,4506041,3292706,-3241535,0,0,0,0⟩
private def w2_509 : Weights := ⟨-2741767,677490,7599113,-4540586,0,0,0,0⟩
private def w2_510 : Weights := ⟨-5280061,613441,-1399973,-3185840,0,0,0,0⟩
private def w2_511 : Weights := ⟨-3428143,0,1637308,-795739,0,0,0,0⟩
private def w2_512 : Weights := ⟨0,0,0,-2328548,0,0,0,0⟩
private def w2_513 : Weights := ⟨0,0,0,-4206874,0,0,0,0⟩
private def w2b0 (code : Nat) : Weights :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then w2_1 else default) else (if code < 2 then (if code == 1 then w2_2 else default) else (if code == 2 then w2_3 else default))) else (if code < 4 then (if code == 3 then w2_2 else default) else (if code < 5 then (if code == 4 then w2_4 else default) else (if code == 5 then w2_5 else default)))) else (if code < 9 then (if code < 7 then (if code == 6 then w2_3 else default) else (if code < 8 then (if code == 7 then w2_5 else default) else (if code == 8 then w2_6 else default))) else (if code < 10 then (if code == 9 then w2_7 else default) else (if code < 11 then (if code == 10 then w2_8 else default) else (if code == 11 then w2_9 else default))))) else (if code < 19 then (if code < 15 then (if code < 13 then (if code == 12 then w2_10 else default) else (if code < 14 then (if code == 13 then w2_11 else default) else (if code == 14 then w2_12 else default))) else (if code < 17 then (if code == 15 then w2_13 else default) else (if code < 18 then (if code == 17 then w2_14 else default) else (if code == 18 then w2_7 else default)))) else (if code < 22 then (if code < 20 then (if code == 19 then w2_10 else default) else (if code < 21 then (if code == 20 then w2_13 else default) else (if code == 21 then w2_8 else default))) else (if code < 24 then (if code == 22 then w2_11 else default) else (if code < 25 then (if code == 24 then w2_9 else default) else (if code == 25 then w2_12 else default)))))

private def w2b1 (code : Nat) : Weights :=
  if code < 38 then (if code < 32 then (if code < 29 then (if code < 27 then (if code == 26 then w2_14 else default) else (if code < 28 then (if code == 27 then w2_15 else default) else (if code == 28 then w2_16 else default))) else (if code < 30 then (if code == 29 then w2_17 else default) else (if code < 31 then (if code == 30 then w2_18 else default) else (if code == 31 then w2_19 else default)))) else (if code < 35 then (if code < 33 then (if code == 32 then w2_20 else default) else (if code < 34 then (if code == 33 then w2_21 else default) else (if code == 34 then w2_22 else default))) else (if code < 36 then (if code == 35 then w2_23 else default) else (if code < 37 then (if code == 36 then w2_24 else default) else (if code == 37 then w2_25 else default))))) else (if code < 45 then (if code < 41 then (if code < 39 then (if code == 38 then w2_26 else default) else (if code < 40 then (if code == 39 then w2_27 else default) else (if code == 40 then w2_28 else default))) else (if code < 42 then (if code == 41 then w2_29 else default) else (if code < 44 then (if code == 42 then w2_30 else default) else (if code == 44 then w2_31 else default)))) else (if code < 48 then (if code < 46 then (if code == 45 then w2_32 else default) else (if code < 47 then (if code == 46 then w2_33 else default) else (if code == 47 then w2_34 else default))) else (if code < 49 then (if code == 48 then w2_35 else default) else (if code < 51 then (if code == 49 then w2_36 else default) else (if code == 51 then w2_37 else default)))))

private def w2b2 (code : Nat) : Weights :=
  if code < 67 then (if code < 58 then (if code < 55 then (if code < 53 then (if code == 52 then w2_38 else default) else (if code < 54 then (if code == 53 then w2_39 else default) else (if code == 54 then w2_40 else default))) else (if code < 56 then (if code == 55 then w2_41 else default) else (if code < 57 then (if code == 56 then w2_42 else default) else (if code == 57 then w2_43 else default)))) else (if code < 64 then (if code < 59 then (if code == 58 then w2_44 else default) else (if code < 63 then (if code == 59 then w2_45 else default) else (if code == 63 then w2_46 else default))) else (if code < 65 then (if code == 64 then w2_47 else default) else (if code < 66 then (if code == 65 then w2_48 else default) else (if code == 66 then w2_49 else default))))) else (if code < 88 then (if code < 82 then (if code < 68 then (if code == 67 then w2_50 else default) else (if code < 81 then (if code == 68 then w2_51 else default) else (if code == 81 then w2_52 else default))) else (if code < 83 then (if code == 82 then w2_53 else default) else (if code < 87 then (if code == 83 then w2_54 else default) else (if code == 87 then w2_55 else default)))) else (if code < 100 then (if code < 89 then (if code == 88 then w2_56 else default) else (if code < 99 then (if code == 89 then w2_57 else default) else (if code == 99 then w2_58 else default))) else (if code < 101 then (if code == 100 then w2_59 else default) else (if code < 105 then (if code == 101 then w2_60 else default) else (if code == 105 then w2_61 else default)))))

private def w2b3 (code : Nat) : Weights :=
  if code < 118 then (if code < 112 then (if code < 109 then (if code < 107 then (if code == 106 then w2_62 else default) else (if code < 108 then (if code == 107 then w2_63 else default) else (if code == 108 then w2_15 else default))) else (if code < 110 then (if code == 109 then w2_18 else default) else (if code < 111 then (if code == 110 then w2_21 else default) else (if code == 111 then w2_16 else default)))) else (if code < 115 then (if code < 113 then (if code == 112 then w2_19 else default) else (if code < 114 then (if code == 113 then w2_22 else default) else (if code == 114 then w2_17 else default))) else (if code < 116 then (if code == 115 then w2_20 else default) else (if code < 117 then (if code == 116 then w2_23 else default) else (if code == 117 then w2_32 else default))))) else (if code < 125 then (if code < 121 then (if code < 119 then (if code == 118 then w2_35 else default) else (if code < 120 then (if code == 119 then w2_37 else default) else (if code == 120 then w2_33 else default))) else (if code < 122 then (if code == 121 then w2_36 else default) else (if code < 123 then (if code == 122 then w2_38 else default) else (if code == 123 then w2_34 else default)))) else (if code < 128 then (if code < 126 then (if code == 125 then w2_39 else default) else (if code < 127 then (if code == 126 then w2_24 else default) else (if code == 127 then w2_27 else default))) else (if code < 129 then (if code == 128 then w2_30 else default) else (if code < 130 then (if code == 129 then w2_25 else default) else (if code == 130 then w2_28 else default)))))

private def w2b4 (code : Nat) : Weights :=
  if code < 162 then (if code < 139 then (if code < 136 then (if code < 133 then (if code == 132 then w2_26 else default) else (if code < 134 then (if code == 133 then w2_29 else default) else (if code == 134 then w2_31 else default))) else (if code < 137 then (if code == 136 then w2_64 else default) else (if code < 138 then (if code == 137 then w2_65 else default) else (if code == 138 then w2_64 else default)))) else (if code < 142 then (if code < 140 then (if code == 139 then w2_66 else default) else (if code < 141 then (if code == 140 then w2_67 else default) else (if code == 141 then w2_65 else default))) else (if code < 149 then (if code == 142 then w2_67 else default) else (if code < 160 then (if code == 149 then w2_68 else default) else (if code == 160 then w2_68 else default))))) else (if code < 171 then (if code < 165 then (if code < 163 then (if code == 162 then w2_69 else default) else (if code < 164 then (if code == 163 then w2_70 else default) else (if code == 164 then w2_71 else default))) else (if code < 166 then (if code == 165 then w2_72 else default) else (if code < 167 then (if code == 166 then w2_73 else default) else (if code == 167 then w2_74 else default)))) else (if code < 174 then (if code < 172 then (if code == 171 then w2_75 else default) else (if code < 173 then (if code == 172 then w2_76 else default) else (if code == 173 then w2_77 else default))) else (if code < 175 then (if code == 174 then w2_78 else default) else (if code < 176 then (if code == 175 then w2_79 else default) else (if code == 176 then w2_80 else default)))))

private def w2b5 (code : Nat) : Weights :=
  if code < 199 then (if code < 190 then (if code < 183 then (if code < 181 then (if code == 180 then w2_81 else default) else (if code < 182 then (if code == 181 then w2_82 else default) else (if code == 182 then w2_83 else default))) else (if code < 184 then (if code == 183 then w2_84 else default) else (if code < 189 then (if code == 184 then w2_85 else default) else (if code == 189 then w2_86 else default)))) else (if code < 196 then (if code < 191 then (if code == 190 then w2_87 else default) else (if code < 195 then (if code == 191 then w2_88 else default) else (if code == 195 then w2_89 else default))) else (if code < 197 then (if code == 196 then w2_90 else default) else (if code < 198 then (if code == 197 then w2_91 else default) else (if code == 198 then w2_92 else default))))) else (if code < 209 then (if code < 206 then (if code < 200 then (if code == 199 then w2_93 else default) else (if code < 204 then (if code == 200 then w2_94 else default) else (if code == 204 then w2_95 else default))) else (if code < 207 then (if code == 206 then w2_96 else default) else (if code < 208 then (if code == 207 then w2_97 else default) else (if code == 208 then w2_98 else default)))) else (if code < 215 then (if code < 213 then (if code == 209 then w2_99 else default) else (if code < 214 then (if code == 213 then w2_100 else default) else (if code == 214 then w2_101 else default))) else (if code < 216 then (if code == 215 then w2_102 else default) else (if code < 217 then (if code == 216 then w2_40 else default) else (if code == 217 then w2_43 else default)))))

private def w2b6 (code : Nat) : Weights :=
  if code < 246 then (if code < 237 then (if code < 223 then (if code < 220 then (if code == 219 then w2_41 else default) else (if code < 222 then (if code == 220 then w2_44 else default) else (if code == 222 then w2_42 else default))) else (if code < 234 then (if code == 223 then w2_45 else default) else (if code < 235 then (if code == 234 then w2_46 else default) else (if code == 235 then w2_49 else default)))) else (if code < 241 then (if code < 238 then (if code == 237 then w2_47 else default) else (if code < 240 then (if code == 238 then w2_50 else default) else (if code == 240 then w2_48 else default))) else (if code < 243 then (if code == 241 then w2_51 else default) else (if code < 244 then (if code == 243 then w2_69 else default) else (if code == 244 then w2_72 else default))))) else (if code < 255 then (if code < 250 then (if code < 247 then (if code == 246 then w2_70 else default) else (if code < 249 then (if code == 247 then w2_73 else default) else (if code == 249 then w2_71 else default))) else (if code < 252 then (if code == 250 then w2_74 else default) else (if code < 253 then (if code == 252 then w2_81 else default) else (if code == 253 then w2_84 else default)))) else (if code < 261 then (if code < 256 then (if code == 255 then w2_82 else default) else (if code < 258 then (if code == 256 then w2_85 else default) else (if code == 258 then w2_83 else default))) else (if code < 262 then (if code == 261 then w2_75 else default) else (if code < 264 then (if code == 262 then w2_78 else default) else (if code == 264 then w2_76 else default)))))

private def w2b7 (code : Nat) : Weights :=
  if code < 289 then (if code < 274 then (if code < 270 then (if code < 267 then (if code == 265 then w2_79 else default) else (if code < 268 then (if code == 267 then w2_77 else default) else (if code == 268 then w2_80 else default))) else (if code < 271 then (if code == 270 then w2_103 else default) else (if code < 273 then (if code == 271 then w2_104 else default) else (if code == 273 then w2_104 else default)))) else (if code < 282 then (if code < 279 then (if code == 274 then w2_105 else default) else (if code < 280 then (if code == 279 then w2_106 else default) else (if code == 280 then w2_107 else default))) else (if code < 283 then (if code == 282 then w2_108 else default) else (if code < 288 then (if code == 283 then w2_109 else default) else (if code == 288 then w2_106 else default))))) else (if code < 304 then (if code < 297 then (if code < 291 then (if code == 289 then w2_108 else default) else (if code < 292 then (if code == 291 then w2_107 else default) else (if code == 292 then w2_109 else default))) else (if code < 298 then (if code == 297 then w2_110 else default) else (if code < 303 then (if code == 298 then w2_111 else default) else (if code == 303 then w2_112 else default)))) else (if code < 312 then (if code < 306 then (if code == 304 then w2_113 else default) else (if code < 307 then (if code == 306 then w2_114 else default) else (if code == 307 then w2_115 else default))) else (if code < 315 then (if code == 312 then w2_116 else default) else (if code < 316 then (if code == 315 then w2_117 else default) else (if code == 316 then w2_118 else default)))))

private def w2b8 (code : Nat) : Weights :=
  if code < 339 then (if code < 330 then (if code < 326 then (if code < 322 then (if code == 321 then w2_119 else default) else (if code < 324 then (if code == 322 then w2_120 else default) else (if code == 324 then w2_52 else default))) else (if code < 327 then (if code == 326 then w2_55 else default) else (if code < 329 then (if code == 327 then w2_53 else default) else (if code == 329 then w2_56 else default)))) else (if code < 335 then (if code < 332 then (if code == 330 then w2_54 else default) else (if code < 333 then (if code == 332 then w2_57 else default) else (if code == 333 then w2_58 else default))) else (if code < 336 then (if code == 335 then w2_61 else default) else (if code < 338 then (if code == 336 then w2_59 else default) else (if code == 338 then w2_62 else default))))) else (if code < 357 then (if code < 353 then (if code < 341 then (if code == 339 then w2_60 else default) else (if code < 351 then (if code == 341 then w2_63 else default) else (if code == 351 then w2_86 else default))) else (if code < 354 then (if code == 353 then w2_89 else default) else (if code < 356 then (if code == 354 then w2_87 else default) else (if code == 356 then w2_90 else default)))) else (if code < 362 then (if code < 359 then (if code == 357 then w2_88 else default) else (if code < 360 then (if code == 359 then w2_91 else default) else (if code == 360 then w2_97 else default))) else (if code < 363 then (if code == 362 then w2_100 else default) else (if code < 365 then (if code == 363 then w2_98 else default) else (if code == 365 then w2_101 else default)))))

private def w2b9 (code : Nat) : Weights :=
  if code < 389 then (if code < 377 then (if code < 371 then (if code < 368 then (if code == 366 then w2_99 else default) else (if code < 369 then (if code == 368 then w2_102 else default) else (if code == 369 then w2_92 else default))) else (if code < 372 then (if code == 371 then w2_95 else default) else (if code < 375 then (if code == 372 then w2_93 else default) else (if code == 375 then w2_94 else default)))) else (if code < 381 then (if code < 378 then (if code == 377 then w2_96 else default) else (if code < 380 then (if code == 378 then w2_110 else default) else (if code == 380 then w2_112 else default))) else (if code < 383 then (if code == 381 then w2_111 else default) else (if code < 387 then (if code == 383 then w2_113 else default) else (if code == 387 then w2_117 else default))))) else (if code < 405 then (if code < 396 then (if code < 390 then (if code == 389 then w2_119 else default) else (if code < 392 then (if code == 390 then w2_118 else default) else (if code == 392 then w2_120 else default))) else (if code < 398 then (if code == 396 then w2_114 else default) else (if code < 399 then (if code == 398 then w2_116 else default) else (if code == 399 then w2_115 else default)))) else (if code < 413 then (if code < 407 then (if code == 405 then w2_121 else default) else (if code < 411 then (if code == 407 then w2_122 else default) else (if code == 411 then w2_122 else default))) else (if code < 414 then (if code == 413 then w2_123 else default) else (if code < 416 then (if code == 414 then w2_124 else default) else (if code == 416 then w2_125 else default)))))

private def w2b10 (code : Nat) : Weights :=
  if code < 439 then (if code < 432 then (if code < 425 then (if code < 422 then (if code == 420 then w2_126 else default) else (if code < 423 then (if code == 422 then w2_127 else default) else (if code == 423 then w2_124 else default))) else (if code < 429 then (if code == 425 then w2_126 else default) else (if code < 431 then (if code == 429 then w2_125 else default) else (if code == 431 then w2_127 else default)))) else (if code < 435 then (if code < 433 then (if code == 432 then w2_128 else default) else (if code < 434 then (if code == 433 then w2_129 else default) else (if code == 434 then w2_130 else default))) else (if code < 437 then (if code == 435 then w2_129 else default) else (if code < 438 then (if code == 437 then w2_131 else default) else (if code == 438 then w2_130 else default))))) else (if code < 445 then (if code < 442 then (if code < 440 then (if code == 439 then w2_131 else default) else (if code < 441 then (if code == 440 then w2_132 else default) else (if code == 441 then w2_133 else default))) else (if code < 443 then (if code == 442 then w2_134 else default) else (if code < 444 then (if code == 443 then w2_135 else default) else (if code == 444 then w2_136 else default)))) else (if code < 449 then (if code < 446 then (if code == 445 then w2_137 else default) else (if code < 447 then (if code == 446 then w2_138 else default) else (if code == 447 then w2_139 else default))) else (if code < 450 then (if code == 449 then w2_140 else default) else (if code < 451 then (if code == 450 then w2_133 else default) else (if code == 451 then w2_136 else default)))))

private def w2b11 (code : Nat) : Weights :=
  if code < 466 then (if code < 459 then (if code < 456 then (if code < 453 then (if code == 452 then w2_139 else default) else (if code < 454 then (if code == 453 then w2_134 else default) else (if code == 454 then w2_137 else default))) else (if code < 457 then (if code == 456 then w2_135 else default) else (if code < 458 then (if code == 457 then w2_138 else default) else (if code == 458 then w2_140 else default)))) else (if code < 462 then (if code < 460 then (if code == 459 then w2_141 else default) else (if code < 461 then (if code == 460 then w2_142 else default) else (if code == 461 then w2_143 else default))) else (if code < 464 then (if code == 462 then w2_144 else default) else (if code < 465 then (if code == 464 then w2_145 else default) else (if code == 465 then w2_146 else default))))) else (if code < 473 then (if code < 469 then (if code < 467 then (if code == 466 then w2_147 else default) else (if code < 468 then (if code == 467 then w2_148 else default) else (if code == 468 then w2_149 else default))) else (if code < 470 then (if code == 469 then w2_150 else default) else (if code < 471 then (if code == 470 then w2_151 else default) else (if code == 471 then w2_152 else default)))) else (if code < 479 then (if code < 476 then (if code == 473 then w2_153 else default) else (if code < 477 then (if code == 476 then w2_154 else default) else (if code == 477 then w2_155 else default))) else (if code < 480 then (if code == 479 then w2_156 else default) else (if code < 485 then (if code == 480 then w2_157 else default) else (if code == 485 then w2_158 else default)))))

private def w2b12 (code : Nat) : Weights :=
  if code < 498 then (if code < 492 then (if code < 489 then (if code < 487 then (if code == 486 then w2_159 else default) else (if code < 488 then (if code == 487 then w2_160 else default) else (if code == 488 then w2_161 else default))) else (if code < 490 then (if code == 489 then w2_162 else default) else (if code < 491 then (if code == 490 then w2_163 else default) else (if code == 491 then w2_164 else default)))) else (if code < 495 then (if code < 493 then (if code == 492 then w2_165 else default) else (if code < 494 then (if code == 493 then w2_166 else default) else (if code == 494 then w2_167 else default))) else (if code < 496 then (if code == 495 then w2_168 else default) else (if code < 497 then (if code == 496 then w2_169 else default) else (if code == 497 then w2_170 else default))))) else (if code < 514 then (if code < 501 then (if code < 499 then (if code == 498 then w2_171 else default) else (if code < 500 then (if code == 499 then w2_172 else default) else (if code == 500 then w2_173 else default))) else (if code < 503 then (if code == 501 then w2_174 else default) else (if code < 513 then (if code == 503 then w2_175 else default) else (if code == 513 then w2_176 else default)))) else (if code < 517 then (if code < 515 then (if code == 514 then w2_177 else default) else (if code < 516 then (if code == 515 then w2_178 else default) else (if code == 516 then w2_179 else default))) else (if code < 518 then (if code == 517 then w2_180 else default) else (if code < 519 then (if code == 518 then w2_181 else default) else (if code == 519 then w2_182 else default)))))

private def w2b13 (code : Nat) : Weights :=
  if code < 542 then (if code < 535 then (if code < 532 then (if code < 521 then (if code == 520 then w2_183 else default) else (if code < 531 then (if code == 521 then w2_184 else default) else (if code == 531 then w2_185 else default))) else (if code < 533 then (if code == 532 then w2_186 else default) else (if code < 534 then (if code == 533 then w2_187 else default) else (if code == 534 then w2_188 else default)))) else (if code < 539 then (if code < 537 then (if code == 535 then w2_189 else default) else (if code < 538 then (if code == 537 then w2_190 else default) else (if code == 538 then w2_191 else default))) else (if code < 540 then (if code == 539 then w2_192 else default) else (if code < 541 then (if code == 540 then w2_141 else default) else (if code == 541 then w2_144 else default))))) else (if code < 549 then (if code < 546 then (if code < 543 then (if code == 542 then w2_146 else default) else (if code < 545 then (if code == 543 then w2_142 else default) else (if code == 545 then w2_147 else default))) else (if code < 547 then (if code == 546 then w2_143 else default) else (if code < 548 then (if code == 547 then w2_145 else default) else (if code == 548 then w2_148 else default)))) else (if code < 557 then (if code < 550 then (if code == 549 then w2_155 else default) else (if code < 555 then (if code == 550 then w2_157 else default) else (if code == 555 then w2_156 else default))) else (if code < 558 then (if code == 557 then w2_158 else default) else (if code < 559 then (if code == 558 then w2_149 else default) else (if code == 559 then w2_152 else default)))))

private def w2b14 (code : Nat) : Weights :=
  if code < 612 then (if code < 600 then (if code < 566 then (if code < 564 then (if code == 561 then w2_150 else default) else (if code < 565 then (if code == 564 then w2_151 else default) else (if code == 565 then w2_153 else default))) else (if code < 594 then (if code == 566 then w2_154 else default) else (if code < 597 then (if code == 594 then w2_193 else default) else (if code == 597 then w2_194 else default)))) else (if code < 606 then (if code < 601 then (if code == 600 then w2_195 else default) else (if code < 603 then (if code == 601 then w2_196 else default) else (if code == 603 then w2_197 else default))) else (if code < 607 then (if code == 606 then w2_198 else default) else (if code < 609 then (if code == 607 then w2_199 else default) else (if code == 609 then w2_200 else default))))) else (if code < 621 then (if code < 618 then (if code < 614 then (if code == 612 then w2_201 else default) else (if code < 615 then (if code == 614 then w2_202 else default) else (if code == 615 then w2_203 else default))) else (if code < 619 then (if code == 618 then w2_204 else default) else (if code < 620 then (if code == 619 then w2_205 else default) else (if code == 620 then w2_206 else default)))) else (if code < 630 then (if code < 624 then (if code == 621 then w2_207 else default) else (if code < 628 then (if code == 624 then w2_208 else default) else (if code == 628 then w2_209 else default))) else (if code < 631 then (if code == 630 then w2_210 else default) else (if code < 633 then (if code == 631 then w2_211 else default) else (if code == 633 then w2_212 else default)))))

private def w2b15 (code : Nat) : Weights :=
  if code < 651 then (if code < 642 then (if code < 639 then (if code < 636 then (if code == 634 then w2_213 else default) else (if code < 638 then (if code == 636 then w2_214 else default) else (if code == 638 then w2_215 else default))) else (if code < 640 then (if code == 639 then w2_216 else default) else (if code < 641 then (if code == 640 then w2_217 else default) else (if code == 641 then w2_218 else default)))) else (if code < 648 then (if code < 646 then (if code == 642 then w2_219 else default) else (if code < 647 then (if code == 646 then w2_220 else default) else (if code == 647 then w2_221 else default))) else (if code < 649 then (if code == 648 then w2_159 else default) else (if code < 650 then (if code == 649 then w2_162 else default) else (if code == 650 then w2_165 else default))))) else (if code < 666 then (if code < 654 then (if code < 652 then (if code == 651 then w2_160 else default) else (if code < 653 then (if code == 652 then w2_163 else default) else (if code == 653 then w2_166 else default))) else (if code < 655 then (if code == 654 then w2_161 else default) else (if code < 656 then (if code == 655 then w2_164 else default) else (if code == 656 then w2_167 else default)))) else (if code < 669 then (if code < 667 then (if code == 666 then w2_168 else default) else (if code < 668 then (if code == 667 then w2_171 else default) else (if code == 668 then w2_174 else default))) else (if code < 670 then (if code == 669 then w2_169 else default) else (if code < 672 then (if code == 670 then w2_172 else default) else (if code == 672 then w2_170 else default)))))

private def w2b16 (code : Nat) : Weights :=
  if code < 693 then (if code < 684 then (if code < 676 then (if code < 674 then (if code == 673 then w2_173 else default) else (if code < 675 then (if code == 674 then w2_175 else default) else (if code == 675 then w2_193 else default))) else (if code < 677 then (if code == 676 then w2_194 else default) else (if code < 680 then (if code == 677 then w2_195 else default) else (if code == 680 then w2_196 else default)))) else (if code < 689 then (if code < 685 then (if code == 684 then w2_201 else default) else (if code < 686 then (if code == 685 then w2_203 else default) else (if code == 686 then w2_204 else default))) else (if code < 690 then (if code == 689 then w2_205 else default) else (if code < 692 then (if code == 690 then w2_202 else default) else (if code == 692 then w2_206 else default))))) else (if code < 704 then (if code < 697 then (if code < 694 then (if code == 693 then w2_197 else default) else (if code < 695 then (if code == 694 then w2_198 else default) else (if code == 695 then w2_200 else default))) else (if code < 702 then (if code == 697 then w2_199 else default) else (if code < 703 then (if code == 702 then w2_222 else default) else (if code == 703 then w2_223 else default)))) else (if code < 707 then (if code < 705 then (if code == 704 then w2_224 else default) else (if code < 706 then (if code == 705 then w2_223 else default) else (if code == 706 then w2_225 else default))) else (if code < 708 then (if code == 707 then w2_226 else default) else (if code < 709 then (if code == 708 then w2_224 else default) else (if code == 709 then w2_226 else default)))))

private def w2b17 (code : Nat) : Weights :=
  if code < 723 then (if code < 716 then (if code < 713 then (if code < 711 then (if code == 710 then w2_227 else default) else (if code < 712 then (if code == 711 then w2_228 else default) else (if code == 712 then w2_229 else default))) else (if code < 714 then (if code == 713 then w2_230 else default) else (if code < 715 then (if code == 714 then w2_231 else default) else (if code == 715 then w2_232 else default)))) else (if code < 720 then (if code < 717 then (if code == 716 then w2_233 else default) else (if code < 719 then (if code == 717 then w2_234 else default) else (if code == 719 then w2_235 else default))) else (if code < 721 then (if code == 720 then w2_228 else default) else (if code < 722 then (if code == 721 then w2_231 else default) else (if code == 722 then w2_234 else default))))) else (if code < 730 then (if code < 727 then (if code < 724 then (if code == 723 then w2_229 else default) else (if code < 726 then (if code == 724 then w2_232 else default) else (if code == 726 then w2_230 else default))) else (if code < 728 then (if code == 727 then w2_233 else default) else (if code < 729 then (if code == 728 then w2_235 else default) else (if code == 729 then w2_236 else default)))) else (if code < 733 then (if code < 731 then (if code == 730 then w2_237 else default) else (if code < 732 then (if code == 731 then w2_238 else default) else (if code == 732 then w2_239 else default))) else (if code < 734 then (if code == 733 then w2_240 else default) else (if code < 735 then (if code == 734 then w2_241 else default) else (if code == 735 then w2_242 else default)))))

private def w2b18 (code : Nat) : Weights :=
  if code < 749 then (if code < 742 then (if code < 739 then (if code < 737 then (if code == 736 then w2_243 else default) else (if code < 738 then (if code == 737 then w2_244 else default) else (if code == 738 then w2_245 else default))) else (if code < 740 then (if code == 739 then w2_246 else default) else (if code < 741 then (if code == 740 then w2_247 else default) else (if code == 741 then w2_248 else default)))) else (if code < 746 then (if code < 743 then (if code == 742 then w2_249 else default) else (if code < 744 then (if code == 743 then w2_250 else default) else (if code == 744 then w2_251 else default))) else (if code < 747 then (if code == 746 then w2_252 else default) else (if code < 748 then (if code == 747 then w2_253 else default) else (if code == 748 then w2_254 else default))))) else (if code < 756 then (if code < 753 then (if code < 750 then (if code == 749 then w2_255 else default) else (if code < 751 then (if code == 750 then w2_256 else default) else (if code == 751 then w2_257 else default))) else (if code < 754 then (if code == 753 then w2_258 else default) else (if code < 755 then (if code == 754 then w2_259 else default) else (if code == 755 then w2_260 else default)))) else (if code < 759 then (if code < 757 then (if code == 756 then w2_176 else default) else (if code < 758 then (if code == 757 then w2_179 else default) else (if code == 758 then w2_182 else default))) else (if code < 760 then (if code == 759 then w2_177 else default) else (if code < 761 then (if code == 760 then w2_180 else default) else (if code == 761 then w2_183 else default)))))

private def w2b19 (code : Nat) : Weights :=
  if code < 784 then (if code < 768 then (if code < 765 then (if code < 763 then (if code == 762 then w2_178 else default) else (if code < 764 then (if code == 763 then w2_181 else default) else (if code == 764 then w2_184 else default))) else (if code < 766 then (if code == 765 then w2_185 else default) else (if code < 767 then (if code == 766 then w2_188 else default) else (if code == 767 then w2_190 else default)))) else (if code < 771 then (if code < 769 then (if code == 768 then w2_186 else default) else (if code < 770 then (if code == 769 then w2_189 else default) else (if code == 770 then w2_191 else default))) else (if code < 773 then (if code == 771 then w2_187 else default) else (if code < 783 then (if code == 773 then w2_192 else default) else (if code == 783 then w2_207 else default))))) else (if code < 798 then (if code < 793 then (if code < 788 then (if code == 784 then w2_208 else default) else (if code < 792 then (if code == 788 then w2_209 else default) else (if code == 792 then w2_216 else default))) else (if code < 795 then (if code == 793 then w2_219 else default) else (if code < 797 then (if code == 795 then w2_217 else default) else (if code == 797 then w2_220 else default)))) else (if code < 802 then (if code < 800 then (if code == 798 then w2_218 else default) else (if code < 801 then (if code == 800 then w2_221 else default) else (if code == 801 then w2_210 else default))) else (if code < 803 then (if code == 802 then w2_212 else default) else (if code < 804 then (if code == 803 then w2_214 else default) else (if code == 804 then w2_211 else default)))))

private def w2b20 (code : Nat) : Weights :=
  if code < 820 then (if code < 814 then (if code < 811 then (if code < 809 then (if code == 805 then w2_213 else default) else (if code < 810 then (if code == 809 then w2_215 else default) else (if code == 810 then w2_236 else default))) else (if code < 812 then (if code == 811 then w2_239 else default) else (if code < 813 then (if code == 812 then w2_242 else default) else (if code == 813 then w2_237 else default)))) else (if code < 817 then (if code < 815 then (if code == 814 then w2_240 else default) else (if code < 816 then (if code == 815 then w2_243 else default) else (if code == 816 then w2_238 else default))) else (if code < 818 then (if code == 817 then w2_241 else default) else (if code < 819 then (if code == 818 then w2_244 else default) else (if code == 819 then w2_253 else default))))) else (if code < 827 then (if code < 823 then (if code < 821 then (if code == 820 then w2_256 else default) else (if code < 822 then (if code == 821 then w2_258 else default) else (if code == 822 then w2_254 else default))) else (if code < 824 then (if code == 823 then w2_257 else default) else (if code < 825 then (if code == 824 then w2_259 else default) else (if code == 825 then w2_255 else default)))) else (if code < 830 then (if code < 828 then (if code == 827 then w2_260 else default) else (if code < 829 then (if code == 828 then w2_245 else default) else (if code == 829 then w2_248 else default))) else (if code < 831 then (if code == 830 then w2_251 else default) else (if code < 832 then (if code == 831 then w2_246 else default) else (if code == 832 then w2_249 else default)))))

private def w2b21 (code : Nat) : Weights :=
  if code < 846 then (if code < 840 then (if code < 837 then (if code < 835 then (if code == 834 then w2_247 else default) else (if code < 836 then (if code == 835 then w2_250 else default) else (if code == 836 then w2_252 else default))) else (if code < 838 then (if code == 837 then w2_261 else default) else (if code < 839 then (if code == 838 then w2_262 else default) else (if code == 839 then w2_263 else default)))) else (if code < 843 then (if code < 841 then (if code == 840 then w2_262 else default) else (if code < 842 then (if code == 841 then w2_264 else default) else (if code == 842 then w2_265 else default))) else (if code < 844 then (if code == 843 then w2_263 else default) else (if code < 845 then (if code == 844 then w2_265 else default) else (if code == 845 then w2_266 else default))))) else (if code < 852 then (if code < 849 then (if code < 847 then (if code == 846 then w2_267 else default) else (if code < 848 then (if code == 847 then w2_268 else default) else (if code == 848 then w2_269 else default))) else (if code < 850 then (if code == 849 then w2_270 else default) else (if code < 851 then (if code == 850 then w2_271 else default) else (if code == 851 then w2_272 else default)))) else (if code < 856 then (if code < 854 then (if code == 852 then w2_273 else default) else (if code < 855 then (if code == 854 then w2_274 else default) else (if code == 855 then w2_267 else default))) else (if code < 857 then (if code == 856 then w2_270 else default) else (if code < 858 then (if code == 857 then w2_273 else default) else (if code == 858 then w2_268 else default)))))

private def w2b22 (code : Nat) : Weights :=
  if code < 884 then (if code < 872 then (if code < 863 then (if code < 861 then (if code == 859 then w2_271 else default) else (if code < 862 then (if code == 861 then w2_269 else default) else (if code == 862 then w2_272 else default))) else (if code < 866 then (if code == 863 then w2_274 else default) else (if code < 870 then (if code == 866 then w2_275 else default) else (if code == 870 then w2_275 else default)))) else (if code < 879 then (if code < 873 then (if code == 872 then w2_276 else default) else (if code < 875 then (if code == 873 then w2_277 else default) else (if code == 875 then w2_278 else default))) else (if code < 881 then (if code == 879 then w2_279 else default) else (if code < 882 then (if code == 881 then w2_280 else default) else (if code == 882 then w2_277 else default))))) else (if code < 896 then (if code < 891 then (if code < 888 then (if code == 884 then w2_279 else default) else (if code < 890 then (if code == 888 then w2_278 else default) else (if code == 890 then w2_280 else default))) else (if code < 893 then (if code == 891 then w2_281 else default) else (if code < 894 then (if code == 893 then w2_282 else default) else (if code == 894 then w2_283 else default)))) else (if code < 902 then (if code < 897 then (if code == 896 then w2_284 else default) else (if code < 899 then (if code == 897 then w2_285 else default) else (if code == 899 then w2_286 else default))) else (if code < 905 then (if code == 902 then w2_287 else default) else (if code < 906 then (if code == 905 then w2_288 else default) else (if code == 906 then w2_289 else default)))))

private def w2b23 (code : Nat) : Weights :=
  if code < 935 then (if code < 923 then (if code < 918 then (if code < 912 then (if code == 911 then w2_290 else default) else (if code < 915 then (if code == 912 then w2_291 else default) else (if code == 915 then w2_292 else default))) else (if code < 920 then (if code == 918 then w2_293 else default) else (if code < 921 then (if code == 920 then w2_294 else default) else (if code == 921 then w2_295 else default)))) else (if code < 929 then (if code < 924 then (if code == 923 then w2_296 else default) else (if code < 926 then (if code == 924 then w2_297 else default) else (if code == 926 then w2_298 else default))) else (if code < 930 then (if code == 929 then w2_299 else default) else (if code < 933 then (if code == 930 then w2_300 else default) else (if code == 933 then w2_301 else default))))) else (if code < 953 then (if code < 948 then (if code < 945 then (if code == 935 then w2_302 else default) else (if code < 947 then (if code == 945 then w2_303 else default) else (if code == 947 then w2_304 else default))) else (if code < 950 then (if code == 948 then w2_305 else default) else (if code < 951 then (if code == 950 then w2_306 else default) else (if code == 951 then w2_307 else default)))) else (if code < 969 then (if code < 963 then (if code == 953 then w2_308 else default) else (if code < 965 then (if code == 963 then w2_309 else default) else (if code == 965 then w2_310 else default))) else (if code < 971 then (if code == 969 then w2_311 else default) else (if code < 972 then (if code == 971 then w2_312 else default) else (if code == 972 then w2_281 else default)))))

private def w2b24 (code : Nat) : Weights :=
  if code < 1000 then (if code < 983 then (if code < 979 then (if code < 974 then (if code == 973 then w2_283 else default) else (if code < 978 then (if code == 974 then w2_285 else default) else (if code == 978 then w2_282 else default))) else (if code < 980 then (if code == 979 then w2_284 else default) else (if code < 982 then (if code == 980 then w2_286 else default) else (if code == 982 then w2_291 else default)))) else (if code < 996 then (if code < 987 then (if code == 983 then w2_292 else default) else (if code < 992 then (if code == 987 then w2_290 else default) else (if code == 992 then w2_289 else default))) else (if code < 997 then (if code == 996 then w2_287 else default) else (if code < 999 then (if code == 997 then w2_288 else default) else (if code == 999 then w2_313 else default))))) else (if code < 1007 then (if code < 1004 then (if code < 1001 then (if code == 1000 then w2_314 else default) else (if code < 1002 then (if code == 1001 then w2_315 else default) else (if code == 1002 then w2_314 else default))) else (if code < 1005 then (if code == 1004 then w2_316 else default) else (if code < 1006 then (if code == 1005 then w2_315 else default) else (if code == 1006 then w2_316 else default)))) else (if code < 1028 then (if code < 1026 then (if code == 1007 then w2_317 else default) else (if code < 1027 then (if code == 1026 then w2_318 else default) else (if code == 1027 then w2_319 else default))) else (if code < 1029 then (if code == 1028 then w2_320 else default) else (if code < 1031 then (if code == 1029 then w2_321 else default) else (if code == 1031 then w2_322 else default)))))

private def w2b25 (code : Nat) : Weights :=
  if code < 1047 then (if code < 1039 then (if code < 1036 then (if code < 1033 then (if code == 1032 then w2_323 else default) else (if code < 1034 then (if code == 1033 then w2_324 else default) else (if code == 1034 then w2_325 else default))) else (if code < 1037 then (if code == 1036 then w2_326 else default) else (if code < 1038 then (if code == 1037 then w2_327 else default) else (if code == 1038 then w2_328 else default)))) else (if code < 1044 then (if code < 1040 then (if code == 1039 then w2_329 else default) else (if code < 1041 then (if code == 1040 then w2_330 else default) else (if code == 1041 then w2_331 else default))) else (if code < 1045 then (if code == 1044 then w2_332 else default) else (if code < 1046 then (if code == 1045 then w2_333 else default) else (if code == 1046 then w2_334 else default))))) else (if code < 1056 then (if code < 1052 then (if code < 1050 then (if code == 1047 then w2_335 else default) else (if code < 1051 then (if code == 1050 then w2_336 else default) else (if code == 1051 then w2_337 else default))) else (if code < 1053 then (if code == 1052 then w2_338 else default) else (if code < 1055 then (if code == 1053 then w2_339 else default) else (if code == 1055 then w2_340 else default)))) else (if code < 1064 then (if code < 1057 then (if code == 1056 then w2_341 else default) else (if code < 1062 then (if code == 1057 then w2_342 else default) else (if code == 1062 then w2_343 else default))) else (if code < 1065 then (if code == 1064 then w2_344 else default) else (if code < 1066 then (if code == 1065 then w2_345 else default) else (if code == 1066 then w2_346 else default)))))

private def w2b26 (code : Nat) : Weights :=
  if code < 1088 then (if code < 1079 then (if code < 1072 then (if code < 1070 then (if code == 1068 then w2_347 else default) else (if code < 1071 then (if code == 1070 then w2_348 else default) else (if code == 1071 then w2_349 else default))) else (if code < 1073 then (if code == 1072 then w2_350 else default) else (if code < 1075 then (if code == 1073 then w2_351 else default) else (if code == 1075 then w2_352 else default)))) else (if code < 1082 then (if code < 1080 then (if code == 1079 then w2_353 else default) else (if code < 1081 then (if code == 1080 then w2_293 else default) else (if code == 1081 then w2_295 else default))) else (if code < 1086 then (if code == 1082 then w2_297 else default) else (if code < 1087 then (if code == 1086 then w2_294 else default) else (if code == 1087 then w2_296 else default))))) else (if code < 1108 then (if code < 1104 then (if code < 1099 then (if code == 1088 then w2_298 else default) else (if code < 1100 then (if code == 1099 then w2_300 else default) else (if code == 1100 then w2_301 else default))) else (if code < 1106 then (if code == 1104 then w2_299 else default) else (if code < 1107 then (if code == 1106 then w2_302 else default) else (if code == 1107 then w2_318 else default)))) else (if code < 1112 then (if code < 1109 then (if code == 1108 then w2_321 else default) else (if code < 1110 then (if code == 1109 then w2_323 else default) else (if code == 1110 then w2_319 else default))) else (if code < 1113 then (if code == 1112 then w2_324 else default) else (if code < 1114 then (if code == 1113 then w2_320 else default) else (if code == 1114 then w2_322 else default)))))

private def w2b27 (code : Nat) : Weights :=
  if code < 1131 then (if code < 1122 then (if code < 1118 then (if code < 1116 then (if code == 1115 then w2_325 else default) else (if code < 1117 then (if code == 1116 then w2_332 else default) else (if code == 1117 then w2_335 else default))) else (if code < 1119 then (if code == 1118 then w2_336 else default) else (if code < 1121 then (if code == 1119 then w2_333 else default) else (if code == 1121 then w2_337 else default)))) else (if code < 1127 then (if code < 1124 then (if code == 1122 then w2_334 else default) else (if code < 1126 then (if code == 1124 then w2_338 else default) else (if code == 1126 then w2_328 else default))) else (if code < 1128 then (if code == 1127 then w2_331 else default) else (if code < 1129 then (if code == 1128 then w2_326 else default) else (if code == 1129 then w2_329 else default))))) else (if code < 1139 then (if code < 1135 then (if code < 1132 then (if code == 1131 then w2_327 else default) else (if code < 1134 then (if code == 1132 then w2_330 else default) else (if code == 1134 then w2_354 else default))) else (if code < 1136 then (if code == 1135 then w2_355 else default) else (if code < 1137 then (if code == 1136 then w2_356 else default) else (if code == 1137 then w2_355 else default)))) else (if code < 1142 then (if code < 1140 then (if code == 1139 then w2_357 else default) else (if code < 1141 then (if code == 1140 then w2_356 else default) else (if code == 1141 then w2_357 else default))) else (if code < 1143 then (if code == 1142 then w2_358 else default) else (if code < 1144 then (if code == 1143 then w2_359 else default) else (if code == 1144 then w2_360 else default)))))

private def w2b28 (code : Nat) : Weights :=
  if code < 1161 then (if code < 1153 then (if code < 1149 then (if code < 1146 then (if code == 1145 then w2_361 else default) else (if code < 1147 then (if code == 1146 then w2_362 else default) else (if code == 1147 then w2_363 else default))) else (if code < 1151 then (if code == 1149 then w2_364 else default) else (if code < 1152 then (if code == 1151 then w2_365 else default) else (if code == 1152 then w2_359 else default)))) else (if code < 1156 then (if code < 1154 then (if code == 1153 then w2_362 else default) else (if code < 1155 then (if code == 1154 then w2_364 else default) else (if code == 1155 then w2_360 else default))) else (if code < 1158 then (if code == 1156 then w2_363 else default) else (if code < 1160 then (if code == 1158 then w2_361 else default) else (if code == 1160 then w2_365 else default))))) else (if code < 1168 then (if code < 1164 then (if code < 1162 then (if code == 1161 then w2_366 else default) else (if code < 1163 then (if code == 1162 then w2_367 else default) else (if code == 1163 then w2_368 else default))) else (if code < 1165 then (if code == 1164 then w2_369 else default) else (if code < 1166 then (if code == 1165 then w2_370 else default) else (if code == 1166 then w2_371 else default)))) else (if code < 1171 then (if code < 1169 then (if code == 1168 then w2_372 else default) else (if code < 1170 then (if code == 1169 then w2_373 else default) else (if code == 1170 then w2_374 else default))) else (if code < 1172 then (if code == 1171 then w2_375 else default) else (if code < 1173 then (if code == 1172 then w2_376 else default) else (if code == 1173 then w2_377 else default)))))

private def w2b29 (code : Nat) : Weights :=
  if code < 1194 then (if code < 1181 then (if code < 1178 then (if code < 1175 then (if code == 1174 then w2_378 else default) else (if code < 1176 then (if code == 1175 then w2_379 else default) else (if code == 1176 then w2_380 else default))) else (if code < 1179 then (if code == 1178 then w2_381 else default) else (if code < 1180 then (if code == 1179 then w2_382 else default) else (if code == 1180 then w2_383 else default)))) else (if code < 1188 then (if code < 1182 then (if code == 1181 then w2_384 else default) else (if code < 1183 then (if code == 1182 then w2_385 else default) else (if code == 1183 then w2_386 else default))) else (if code < 1189 then (if code == 1188 then w2_303 else default) else (if code < 1190 then (if code == 1189 then w2_305 else default) else (if code == 1190 then w2_307 else default))))) else (if code < 1205 then (if code < 1197 then (if code < 1195 then (if code == 1194 then w2_304 else default) else (if code < 1196 then (if code == 1195 then w2_306 else default) else (if code == 1196 then w2_308 else default))) else (if code < 1199 then (if code == 1197 then w2_309 else default) else (if code < 1203 then (if code == 1199 then w2_311 else default) else (if code == 1203 then w2_310 else default)))) else (if code < 1219 then (if code < 1215 then (if code == 1205 then w2_312 else default) else (if code < 1216 then (if code == 1215 then w2_339 else default) else (if code == 1216 then w2_341 else default))) else (if code < 1221 then (if code == 1219 then w2_342 else default) else (if code < 1224 then (if code == 1221 then w2_340 else default) else (if code == 1224 then w2_349 else default)))))

private def w2b30 (code : Nat) : Weights :=
  if code < 1245 then (if code < 1235 then (if code < 1232 then (if code < 1228 then (if code == 1227 then w2_350 else default) else (if code < 1230 then (if code == 1228 then w2_352 else default) else (if code == 1230 then w2_351 else default))) else (if code < 1233 then (if code == 1232 then w2_353 else default) else (if code < 1234 then (if code == 1233 then w2_343 else default) else (if code == 1234 then w2_345 else default)))) else (if code < 1241 then (if code < 1237 then (if code == 1235 then w2_347 else default) else (if code < 1239 then (if code == 1237 then w2_346 else default) else (if code == 1239 then w2_344 else default))) else (if code < 1242 then (if code == 1241 then w2_348 else default) else (if code < 1243 then (if code == 1242 then w2_366 else default) else (if code == 1243 then w2_369 else default))))) else (if code < 1251 then (if code < 1248 then (if code < 1246 then (if code == 1245 then w2_367 else default) else (if code < 1247 then (if code == 1246 then w2_370 else default) else (if code == 1247 then w2_372 else default))) else (if code < 1249 then (if code == 1248 then w2_368 else default) else (if code < 1250 then (if code == 1249 then w2_371 else default) else (if code == 1250 then w2_373 else default)))) else (if code < 1255 then (if code < 1252 then (if code == 1251 then w2_382 else default) else (if code < 1254 then (if code == 1252 then w2_385 else default) else (if code == 1254 then w2_383 else default))) else (if code < 1257 then (if code == 1255 then w2_386 else default) else (if code < 1260 then (if code == 1257 then w2_384 else default) else (if code == 1260 then w2_374 else default)))))

private def w2b31 (code : Nat) : Weights :=
  if code < 1274 then (if code < 1268 then (if code < 1264 then (if code < 1262 then (if code == 1261 then w2_377 else default) else (if code < 1263 then (if code == 1262 then w2_380 else default) else (if code == 1263 then w2_375 else default))) else (if code < 1266 then (if code == 1264 then w2_378 else default) else (if code < 1267 then (if code == 1266 then w2_376 else default) else (if code == 1267 then w2_379 else default)))) else (if code < 1271 then (if code < 1269 then (if code == 1268 then w2_381 else default) else (if code < 1270 then (if code == 1269 then w2_387 else default) else (if code == 1270 then w2_388 else default))) else (if code < 1272 then (if code == 1271 then w2_389 else default) else (if code < 1273 then (if code == 1272 then w2_388 else default) else (if code == 1273 then w2_390 else default))))) else (if code < 1280 then (if code < 1277 then (if code < 1275 then (if code == 1274 then w2_391 else default) else (if code < 1276 then (if code == 1275 then w2_389 else default) else (if code == 1276 then w2_391 else default))) else (if code < 1278 then (if code == 1277 then w2_392 else default) else (if code < 1279 then (if code == 1278 then w2_393 else default) else (if code == 1279 then w2_394 else default)))) else (if code < 1283 then (if code < 1281 then (if code == 1280 then w2_395 else default) else (if code < 1282 then (if code == 1281 then w2_396 else default) else (if code == 1282 then w2_397 else default))) else (if code < 1284 then (if code == 1283 then w2_398 else default) else (if code < 1286 then (if code == 1284 then w2_399 else default) else (if code == 1286 then w2_400 else default)))))

private def w2b32 (code : Nat) : Weights :=
  if code < 1306 then (if code < 1294 then (if code < 1290 then (if code < 1288 then (if code == 1287 then w2_393 else default) else (if code < 1289 then (if code == 1288 then w2_396 else default) else (if code == 1289 then w2_399 else default))) else (if code < 1291 then (if code == 1290 then w2_394 else default) else (if code < 1293 then (if code == 1291 then w2_397 else default) else (if code == 1293 then w2_395 else default)))) else (if code < 1297 then (if code < 1295 then (if code == 1294 then w2_398 else default) else (if code < 1296 then (if code == 1295 then w2_400 else default) else (if code == 1296 then w2_401 else default))) else (if code < 1299 then (if code == 1297 then w2_402 else default) else (if code < 1305 then (if code == 1299 then w2_402 else default) else (if code == 1305 then w2_403 else default))))) else (if code < 1318 then (if code < 1314 then (if code < 1308 then (if code == 1306 then w2_404 else default) else (if code < 1309 then (if code == 1308 then w2_405 else default) else (if code == 1309 then w2_406 else default))) else (if code < 1315 then (if code == 1314 then w2_403 else default) else (if code < 1317 then (if code == 1315 then w2_405 else default) else (if code == 1317 then w2_404 else default)))) else (if code < 1327 then (if code < 1324 then (if code == 1318 then w2_406 else default) else (if code < 1326 then (if code == 1324 then w2_407 else default) else (if code == 1326 then w2_408 else default))) else (if code < 1329 then (if code == 1327 then w2_409 else default) else (if code < 1330 then (if code == 1329 then w2_410 else default) else (if code == 1330 then w2_411 else default)))))

private def w2b33 (code : Nat) : Weights :=
  if code < 1351 then (if code < 1342 then (if code < 1336 then (if code < 1333 then (if code == 1332 then w2_412 else default) else (if code < 1335 then (if code == 1333 then w2_413 else default) else (if code == 1335 then w2_414 else default))) else (if code < 1338 then (if code == 1336 then w2_415 else default) else (if code < 1341 then (if code == 1338 then w2_416 else default) else (if code == 1341 then w2_417 else default)))) else (if code < 1347 then (if code < 1344 then (if code == 1342 then w2_418 else default) else (if code < 1345 then (if code == 1344 then w2_419 else default) else (if code == 1345 then w2_420 else default))) else (if code < 1348 then (if code == 1347 then w2_421 else default) else (if code < 1350 then (if code == 1348 then w2_422 else default) else (if code == 1350 then w2_423 else default))))) else (if code < 1377 then (if code < 1360 then (if code < 1356 then (if code == 1351 then w2_424 else default) else (if code < 1357 then (if code == 1356 then w2_425 else default) else (if code == 1357 then w2_426 else default))) else (if code < 1363 then (if code == 1360 then w2_427 else default) else (if code < 1365 then (if code == 1363 then w2_428 else default) else (if code == 1365 then w2_429 else default)))) else (if code < 1381 then (if code < 1378 then (if code == 1377 then w2_430 else default) else (if code < 1380 then (if code == 1378 then w2_431 else default) else (if code == 1380 then w2_432 else default))) else (if code < 1383 then (if code == 1381 then w2_433 else default) else (if code < 1384 then (if code == 1383 then w2_434 else default) else (if code == 1384 then w2_435 else default)))))

private def w2b34 (code : Nat) : Weights :=
  if code < 1414 then (if code < 1405 then (if code < 1399 then (if code < 1396 then (if code == 1395 then w2_436 else default) else (if code < 1398 then (if code == 1396 then w2_437 else default) else (if code == 1398 then w2_438 else default))) else (if code < 1401 then (if code == 1399 then w2_439 else default) else (if code < 1402 then (if code == 1401 then w2_440 else default) else (if code == 1402 then w2_441 else default)))) else (if code < 1408 then (if code < 1406 then (if code == 1405 then w2_408 else default) else (if code < 1407 then (if code == 1406 then w2_410 else default) else (if code == 1407 then w2_407 else default))) else (if code < 1409 then (if code == 1408 then w2_409 else default) else (if code < 1413 then (if code == 1409 then w2_411 else default) else (if code == 1413 then w2_417 else default))))) else (if code < 1423 then (if code < 1417 then (if code < 1415 then (if code == 1414 then w2_419 else default) else (if code < 1416 then (if code == 1415 then w2_421 else default) else (if code == 1416 then w2_418 else default))) else (if code < 1418 then (if code == 1417 then w2_420 else default) else (if code < 1422 then (if code == 1418 then w2_422 else default) else (if code == 1422 then w2_412 else default)))) else (if code < 1426 then (if code < 1424 then (if code == 1423 then w2_414 else default) else (if code < 1425 then (if code == 1424 then w2_416 else default) else (if code == 1425 then w2_413 else default))) else (if code < 1436 then (if code == 1426 then w2_415 else default) else (if code < 1438 then (if code == 1436 then w2_442 else default) else (if code == 1438 then w2_442 else default)))))

private def w2b35 (code : Nat) : Weights :=
  if code < 1471 then (if code < 1461 then (if code < 1458 then (if code < 1448 then (if code == 1439 then w2_443 else default) else (if code < 1457 then (if code == 1448 then w2_444 else default) else (if code == 1457 then w2_444 else default))) else (if code < 1459 then (if code == 1458 then w2_445 else default) else (if code < 1460 then (if code == 1459 then w2_446 else default) else (if code == 1460 then w2_447 else default)))) else (if code < 1467 then (if code < 1464 then (if code == 1461 then w2_448 else default) else (if code < 1465 then (if code == 1464 then w2_449 else default) else (if code == 1465 then w2_450 else default))) else (if code < 1468 then (if code == 1467 then w2_451 else default) else (if code < 1469 then (if code == 1468 then w2_452 else default) else (if code == 1469 then w2_453 else default))))) else (if code < 1484 then (if code < 1478 then (if code < 1473 then (if code == 1471 then w2_454 else default) else (if code < 1475 then (if code == 1473 then w2_455 else default) else (if code == 1475 then w2_456 else default))) else (if code < 1482 then (if code == 1478 then w2_457 else default) else (if code < 1483 then (if code == 1482 then w2_458 else default) else (if code == 1483 then w2_459 else default)))) else (if code < 1490 then (if code < 1485 then (if code == 1484 then w2_460 else default) else (if code < 1488 then (if code == 1485 then w2_461 else default) else (if code == 1488 then w2_462 else default))) else (if code < 1491 then (if code == 1490 then w2_463 else default) else (if code < 1493 then (if code == 1491 then w2_464 else default) else (if code == 1493 then w2_465 else default)))))

private def w2b36 (code : Nat) : Weights :=
  if code < 1514 then (if code < 1504 then (if code < 1498 then (if code < 1495 then (if code == 1494 then w2_466 else default) else (if code < 1496 then (if code == 1495 then w2_467 else default) else (if code == 1496 then w2_468 else default))) else (if code < 1500 then (if code == 1498 then w2_469 else default) else (if code < 1502 then (if code == 1500 then w2_470 else default) else (if code == 1502 then w2_471 else default)))) else (if code < 1510 then (if code < 1505 then (if code == 1504 then w2_472 else default) else (if code < 1507 then (if code == 1505 then w2_473 else default) else (if code == 1507 then w2_474 else default))) else (if code < 1511 then (if code == 1510 then w2_475 else default) else (if code < 1512 then (if code == 1511 then w2_476 else default) else (if code == 1512 then w2_423 else default))))) else (if code < 1539 then (if code < 1532 then (if code < 1515 then (if code == 1514 then w2_425 else default) else (if code < 1517 then (if code == 1515 then w2_424 else default) else (if code == 1517 then w2_426 else default))) else (if code < 1533 then (if code == 1532 then w2_429 else default) else (if code < 1534 then (if code == 1533 then w2_427 else default) else (if code == 1534 then w2_428 else default)))) else (if code < 1542 then (if code < 1540 then (if code == 1539 then w2_445 else default) else (if code < 1541 then (if code == 1540 then w2_448 else default) else (if code == 1541 then w2_449 else default))) else (if code < 1544 then (if code == 1542 then w2_446 else default) else (if code < 1545 then (if code == 1544 then w2_450 else default) else (if code == 1545 then w2_447 else default)))))

private def w2b37 (code : Nat) : Weights :=
  if code < 1572 then (if code < 1560 then (if code < 1556 then (if code < 1553 then (if code == 1550 then w2_458 else default) else (if code < 1554 then (if code == 1553 then w2_459 else default) else (if code == 1554 then w2_457 else default))) else (if code < 1557 then (if code == 1556 then w2_460 else default) else (if code < 1559 then (if code == 1557 then w2_451 else default) else (if code == 1559 then w2_455 else default)))) else (if code < 1565 then (if code < 1561 then (if code == 1560 then w2_452 else default) else (if code < 1563 then (if code == 1561 then w2_454 else default) else (if code == 1563 then w2_453 else default))) else (if code < 1566 then (if code == 1565 then w2_456 else default) else (if code < 1568 then (if code == 1566 then w2_477 else default) else (if code == 1568 then w2_478 else default))))) else (if code < 1581 then (if code < 1576 then (if code < 1574 then (if code == 1572 then w2_478 else default) else (if code < 1575 then (if code == 1574 then w2_479 else default) else (if code == 1575 then w2_480 else default))) else (if code < 1577 then (if code == 1576 then w2_481 else default) else (if code < 1580 then (if code == 1577 then w2_482 else default) else (if code == 1580 then w2_483 else default)))) else (if code < 1586 then (if code < 1583 then (if code == 1581 then w2_484 else default) else (if code < 1584 then (if code == 1583 then w2_485 else default) else (if code == 1584 then w2_480 else default))) else (if code < 1587 then (if code == 1586 then w2_484 else default) else (if code < 1590 then (if code == 1587 then w2_481 else default) else (if code == 1590 then w2_482 else default)))))

private def w2b38 (code : Nat) : Weights :=
  if code < 1607 then (if code < 1599 then (if code < 1594 then (if code < 1592 then (if code == 1591 then w2_483 else default) else (if code < 1593 then (if code == 1592 then w2_485 else default) else (if code == 1593 then w2_486 else default))) else (if code < 1596 then (if code == 1594 then w2_487 else default) else (if code < 1598 then (if code == 1596 then w2_488 else default) else (if code == 1598 then w2_489 else default)))) else (if code < 1603 then (if code < 1601 then (if code == 1599 then w2_490 else default) else (if code < 1602 then (if code == 1601 then w2_491 else default) else (if code == 1602 then w2_492 else default))) else (if code < 1604 then (if code == 1603 then w2_493 else default) else (if code < 1605 then (if code == 1604 then w2_494 else default) else (if code == 1605 then w2_495 else default))))) else (if code < 1619 then (if code < 1612 then (if code < 1610 then (if code == 1607 then w2_496 else default) else (if code < 1611 then (if code == 1610 then w2_497 else default) else (if code == 1611 then w2_498 else default))) else (if code < 1613 then (if code == 1612 then w2_499 else default) else (if code < 1614 then (if code == 1613 then w2_500 else default) else (if code == 1614 then w2_501 else default)))) else (if code < 1622 then (if code < 1620 then (if code == 1619 then w2_502 else default) else (if code < 1621 then (if code == 1620 then w2_430 else default) else (if code == 1621 then w2_432 else default))) else (if code < 1623 then (if code == 1622 then w2_434 else default) else (if code < 1624 then (if code == 1623 then w2_431 else default) else (if code == 1624 then w2_433 else default)))))

private def w2b39 (code : Nat) : Weights :=
  if code < 1659 then (if code < 1634 then (if code < 1631 then (if code < 1629 then (if code == 1625 then w2_435 else default) else (if code < 1630 then (if code == 1629 then w2_436 else default) else (if code == 1630 then w2_438 else default))) else (if code < 1632 then (if code == 1631 then w2_440 else default) else (if code < 1633 then (if code == 1632 then w2_437 else default) else (if code == 1633 then w2_439 else default)))) else (if code < 1649 then (if code < 1647 then (if code == 1634 then w2_441 else default) else (if code < 1648 then (if code == 1647 then w2_461 else default) else (if code == 1648 then w2_462 else default))) else (if code < 1654 then (if code == 1649 then w2_464 else default) else (if code < 1655 then (if code == 1654 then w2_463 else default) else (if code == 1655 then w2_465 else default))))) else (if code < 1667 then (if code < 1662 then (if code < 1660 then (if code == 1659 then w2_472 else default) else (if code < 1661 then (if code == 1660 then w2_474 else default) else (if code == 1661 then w2_475 else default))) else (if code < 1664 then (if code == 1662 then w2_473 else default) else (if code < 1665 then (if code == 1664 then w2_476 else default) else (if code == 1665 then w2_466 else default)))) else (if code < 1671 then (if code < 1668 then (if code == 1667 then w2_470 else default) else (if code < 1669 then (if code == 1668 then w2_467 else default) else (if code == 1669 then w2_469 else default))) else (if code < 1673 then (if code == 1671 then w2_468 else default) else (if code < 1674 then (if code == 1673 then w2_471 else default) else (if code == 1674 then w2_486 else default)))))

private def w2b40 (code : Nat) : Weights :=
  if code < 1695 then (if code < 1684 then (if code < 1681 then (if code < 1676 then (if code == 1675 then w2_488 else default) else (if code < 1677 then (if code == 1676 then w2_490 else default) else (if code == 1677 then w2_487 else default))) else (if code < 1682 then (if code == 1681 then w2_489 else default) else (if code < 1683 then (if code == 1682 then w2_491 else default) else (if code == 1683 then w2_498 else default)))) else (if code < 1691 then (if code < 1686 then (if code == 1684 then w2_501 else default) else (if code < 1689 then (if code == 1686 then w2_499 else default) else (if code == 1689 then w2_500 else default))) else (if code < 1692 then (if code == 1691 then w2_502 else default) else (if code < 1693 then (if code == 1692 then w2_492 else default) else (if code == 1693 then w2_495 else default))))) else (if code < 1706 then (if code < 1700 then (if code < 1698 then (if code == 1695 then w2_493 else default) else (if code < 1699 then (if code == 1698 then w2_494 else default) else (if code == 1699 then w2_496 else default))) else (if code < 1701 then (if code == 1700 then w2_497 else default) else (if code < 1703 then (if code == 1701 then w2_503 else default) else (if code == 1703 then w2_504 else default)))) else (if code < 1709 then (if code < 1707 then (if code == 1706 then w2_505 else default) else (if code < 1708 then (if code == 1707 then w2_504 else default) else (if code == 1708 then w2_505 else default))) else (if code < 1710 then (if code == 1709 then w2_506 else default) else (if code < 1711 then (if code == 1710 then w2_507 else default) else (if code == 1711 then w2_508 else default)))))

private def w2b41 (code : Nat) : Weights :=
  if code < 1720 then (if code < 1715 then (if code < 1713 then (if code == 1712 then w2_509 else default) else (if code < 1714 then (if code == 1713 then w2_510 else default) else (if code == 1714 then w2_511 else default))) else (if code < 1716 then (if code == 1715 then w2_512 else default) else (if code < 1719 then (if code == 1716 then w2_513 else default) else (if code == 1719 then w2_507 else default)))) else (if code < 1723 then (if code < 1721 then (if code == 1720 then w2_510 else default) else (if code < 1722 then (if code == 1721 then w2_513 else default) else (if code == 1722 then w2_508 else default))) else (if code < 1725 then (if code == 1723 then w2_511 else default) else (if code < 1726 then (if code == 1725 then w2_509 else default) else (if code == 1726 then w2_512 else default))))

private def lookup2 (code : Nat) : Weights :=
  if code < 834 then (if code < 420 then (if code < 180 then (if code < 52 then (if code < 26 then (w2b0 code) else (w2b1 code)) else (if code < 106 then (w2b2 code) else (if code < 132 then (w2b3 code) else (w2b4 code)))) else (if code < 265 then (if code < 219 then (w2b5 code) else (w2b6 code)) else (if code < 321 then (w2b7 code) else (if code < 366 then (w2b8 code) else (w2b9 code))))) else (if code < 634 then (if code < 486 then (if code < 452 then (w2b10 code) else (w2b11 code)) else (if code < 520 then (w2b12 code) else (if code < 561 then (w2b13 code) else (w2b14 code)))) else (if code < 736 then (if code < 673 then (w2b15 code) else (if code < 710 then (w2b16 code) else (w2b17 code))) else (if code < 762 then (w2b18 code) else (if code < 805 then (w2b19 code) else (w2b20 code)))))) else (if code < 1261 then (if code < 1068 then (if code < 911 then (if code < 859 then (w2b21 code) else (w2b22 code)) else (if code < 973 then (w2b23 code) else (if code < 1032 then (w2b24 code) else (w2b25 code)))) else (if code < 1145 then (if code < 1115 then (w2b26 code) else (w2b27 code)) else (if code < 1174 then (w2b28 code) else (if code < 1227 then (w2b29 code) else (w2b30 code))))) else (if code < 1494 then (if code < 1332 then (if code < 1287 then (w2b31 code) else (w2b32 code)) else (if code < 1395 then (w2b33 code) else (if code < 1439 then (w2b34 code) else (w2b35 code)))) else (if code < 1625 then (if code < 1550 then (w2b36 code) else (if code < 1591 then (w2b37 code) else (w2b38 code))) else (if code < 1675 then (w2b39 code) else (if code < 1712 then (w2b40 code) else (w2b41 code))))))

private def w3_1 : Weights := ⟨311480,1565197,0,0,0,0,1012165,0⟩
private def w3_2 : Weights := ⟨0,0,0,0,0,0,1837829,0⟩
private def w3_3 : Weights := ⟨0,0,0,0,0,0,4089467,0⟩
private def w3_4 : Weights := ⟨0,0,0,-2494107,0,0,0,0⟩
private def w3_5 : Weights := ⟨0,0,0,-15543186,0,0,0,0⟩
private def w3_6 : Weights := ⟨0,0,0,0,0,0,3110098,0⟩
private def w3_7 : Weights := ⟨0,5042101,0,0,0,0,2025296,0⟩
private def w3_8 : Weights := ⟨0,3954351,7473867,-8454520,0,0,0,0⟩
private def w3_9 : Weights := ⟨1423610,883780,-1541680,0,0,0,3242041,0⟩
private def w3_10 : Weights := ⟨0,0,0,-3714433,0,0,0,0⟩
private def w3_11 : Weights := ⟨-28212126,-8207403,0,-7715584,0,0,0,0⟩
private def w3_12 : Weights := ⟨0,0,0,0,0,0,3102570,0⟩
private def w3_13 : Weights := ⟨0,0,0,-10680756,0,0,5741396,0⟩
private def w3_14 : Weights := ⟨0,0,0,-4382418,0,0,7275518,0⟩
private def w3_15 : Weights := ⟨0,748839,1151818,0,298519,0,424724,0⟩
private def w3_16 : Weights := ⟨736166,582926,0,-1352949,0,0,0,0⟩
private def w3_17 : Weights := ⟨0,0,0,-322851,0,0,0,0⟩
private def w3_18 : Weights := ⟨0,0,0,0,0,0,1171242,0⟩
private def w3_19 : Weights := ⟨0,4700182,0,0,0,0,0,0⟩
private def w3_20 : Weights := ⟨0,0,0,0,0,0,1862668,0⟩
private def w3_21 : Weights := ⟨0,0,0,0,0,0,261512,0⟩
private def w3_22 : Weights := ⟨811112,0,-2190833,-5739169,0,0,0,0⟩
private def w3_23 : Weights := ⟨0,0,0,-1427719,0,0,779257,0⟩
private def w3_24 : Weights := ⟨2720652,4169022,0,545978,0,0,0,0⟩
private def w3_25 : Weights := ⟨0,0,-2883800,-3450180,0,0,0,0⟩
private def w3_26 : Weights := ⟨0,0,0,0,0,0,229028,0⟩
private def w3_27 : Weights := ⟨0,1332268,0,0,0,0,656111,0⟩
private def w3_28 : Weights := ⟨0,0,0,-2029695,0,0,0,0⟩
private def w3_29 : Weights := ⟨0,0,0,0,0,0,1416541,0⟩
private def w3_30 : Weights := ⟨0,0,0,-2024606,0,0,0,0⟩
private def w3_31 : Weights := ⟨0,0,0,-1418855,0,0,0,0⟩
private def w3_32 : Weights := ⟨0,405699,0,0,0,0,0,0⟩
private def w3_33 : Weights := ⟨0,0,0,0,0,0,24504,0⟩
private def w3_34 : Weights := ⟨984282,0,0,926926,0,0,0,0⟩
private def w3_35 : Weights := ⟨-4983943,0,1884541,0,0,0,0,0⟩
private def w3_36 : Weights := ⟨0,0,0,-99366,0,0,177402,0⟩
private def w3_37 : Weights := ⟨-4967835,642783,0,3163057,0,0,0,0⟩
private def w3_38 : Weights := ⟨0,0,0,-5032457,2345407,0,510299,0⟩
private def w3_39 : Weights := ⟨-2444209,156572,-1303653,-5734454,0,0,0,0⟩
private def w3_40 : Weights := ⟨892608,0,-2700143,-2894006,0,0,0,0⟩
private def w3_41 : Weights := ⟨0,0,0,-5918582,0,0,0,0⟩
private def w3_42 : Weights := ⟨0,0,0,0,1831376,0,3687241,0⟩
private def w3_43 : Weights := ⟨0,7241567,0,0,874895,0,0,0⟩
private def w3_44 : Weights := ⟨0,0,0,-3197953,0,0,1398062,0⟩
private def w3_45 : Weights := ⟨2021579,5569339,5099964,-5640162,0,0,0,0⟩
private def w3_46 : Weights := ⟨0,763093,0,-5715745,808489,0,0,0⟩
private def w3_47 : Weights := ⟨0,0,0,-2825027,0,0,0,0⟩
private def w3_48 : Weights := ⟨0,660264,1737334,379025,0,0,2953656,0⟩
private def w3_49 : Weights := ⟨0,-1869391,2714652,-9523619,0,0,0,0⟩
private def w3_50 : Weights := ⟨0,0,0,-299643,0,0,2172451,0⟩
private def w3_51 : Weights := ⟨-363510,2750953,3575037,-3492976,0,0,1369775,0⟩
private def w3_52 : Weights := ⟨0,1175039,22376170,-3023271,0,0,0,0⟩
private def w3_53 : Weights := ⟨0,0,0,-16746720,0,0,169235,0⟩
private def w3_54 : Weights := ⟨0,0,0,-12128365,0,0,47748,0⟩
private def w3_55 : Weights := ⟨657282,0,6392504,-12792823,0,0,0,0⟩
private def w3_56 : Weights := ⟨0,0,0,-17131598,0,0,655778,0⟩
private def w3_57 : Weights := ⟨0,7700221,0,-1280941,0,0,0,0⟩
private def w3_58 : Weights := ⟨-5299693,5301668,14153133,0,0,0,0,0⟩
private def w3_59 : Weights := ⟨0,0,0,-8950001,0,0,0,0⟩
private def w3_60 : Weights := ⟨0,432501,-3424061,-1947328,0,0,463074,0⟩
private def w3_61 : Weights := ⟨0,0,1555286,-1277642,0,0,0,0⟩
private def w3_62 : Weights := ⟨0,0,0,-12029798,0,0,280579,0⟩
private def w3_63 : Weights := ⟨-792318,1353072,0,0,0,0,0,0⟩
private def w3_64 : Weights := ⟨0,1320608,-12063,0,0,0,573544,0⟩
private def w3_65 : Weights := ⟨0,0,0,664274,0,0,674875,0⟩
private def w3_66 : Weights := ⟨0,1217830,633353,-1489827,0,0,0,0⟩
private def w3_67 : Weights := ⟨0,126423,0,0,0,0,0,0⟩
private def w3_68 : Weights := ⟨0,155317,0,0,0,0,0,0⟩
private def w3_69 : Weights := ⟨0,767,0,0,0,0,0,0⟩
private def w3_70 : Weights := ⟨0,2454,0,0,0,0,0,0⟩
private def w3_71 : Weights := ⟨0,5675,0,0,0,0,0,0⟩
private def w3_72 : Weights := ⟨-1084530,368121,570801,0,0,0,0,0⟩
private def w3_73 : Weights := ⟨-1556469,286630,-37487,0,0,0,0,0⟩
private def w3_74 : Weights := ⟨0,1187362,0,0,0,0,0,0⟩
private def w3_75 : Weights := ⟨-2976701,0,-36315,0,0,0,0,0⟩
private def w3_76 : Weights := ⟨0,245370,554943,-468017,0,0,0,0⟩
private def w3_77 : Weights := ⟨-1775056,-686869,0,-2935579,0,0,0,0⟩
private def w3_78 : Weights := ⟨1892171,3965302,2954432,-704194,0,0,0,0⟩
private def w3_79 : Weights := ⟨-2070714,1104961,5997123,0,0,0,0,0⟩
private def w3_80 : Weights := ⟨0,0,0,-1206090,0,0,0,0⟩
private def w3_81 : Weights := ⟨0,2688069,0,36593,0,0,0,0⟩
private def w3_82 : Weights := ⟨0,1033724,-2648828,5414,0,0,216517,0⟩
private def w3_83 : Weights := ⟨0,3252110,0,-2645473,0,0,0,0⟩
private def w3_84 : Weights := ⟨-4088188,1866181,0,0,0,0,0,0⟩
private def w3_85 : Weights := ⟨0,1091297,0,0,0,0,0,0⟩
private def w3_86 : Weights := ⟨0,3260702,0,-3429761,0,0,0,0⟩
private def w3_87 : Weights := ⟨5108430,4196032,10681706,-626345,0,0,0,0⟩
private def w3_88 : Weights := ⟨0,7783064,9919000,3431224,0,0,3144911,0⟩
private def w3_89 : Weights := ⟨0,2223063,0,0,0,0,966590,0⟩
private def w3_90 : Weights := ⟨-4828266,6789445,8552416,0,0,0,2823394,0⟩
private def w3_91 : Weights := ⟨0,0,0,-6550917,0,0,0,0⟩
private def w3_92 : Weights := ⟨-2395679,4915363,0,-1448831,0,0,0,0⟩
private def w3_93 : Weights := ⟨-5293722,1734383,0,0,0,0,724415,0⟩
private def w3_94 : Weights := ⟨-2700689,1711727,0,-3909087,0,0,0,0⟩
private def w3_95 : Weights := ⟨-467053,4043876,-1470102,1211290,0,0,0,0⟩
private def w3_96 : Weights := ⟨-7376151,1088619,0,0,0,0,2861420,0⟩
private def w3_97 : Weights := ⟨0,2475988,5619640,-10779989,0,0,0,0⟩
private def w3_98 : Weights := ⟨95529,-791983,-1848429,-3427270,0,0,0,0⟩
private def w3_99 : Weights := ⟨0,0,0,-4537792,0,0,0,0⟩
private def w3_100 : Weights := ⟨-2719306,0,0,710047,0,0,0,0⟩
private def w3_101 : Weights := ⟨-6560217,6059351,6950785,-938082,0,0,2420667,0⟩
private def w3_102 : Weights := ⟨0,1546361,1111499,-1565530,0,0,382246,0⟩
private def w3_103 : Weights := ⟨0,1849021,2314987,-1070960,0,0,0,0⟩
private def w3_104 : Weights := ⟨0,0,0,469364,0,0,0,0⟩
private def w3_105 : Weights := ⟨0,1919926,1623801,-2102687,0,0,292946,0⟩
private def w3_106 : Weights := ⟨0,0,0,0,6498122,0,0,0⟩
private def w3_107 : Weights := ⟨-482444,0,0,0,1808850,0,0,0⟩
private def w3_108 : Weights := ⟨0,0,0,-7667054,0,0,1117138,0⟩
private def w3_109 : Weights := ⟨-2067420,2585204,0,-1176424,0,0,0,0⟩
private def w3_110 : Weights := ⟨0,0,15484634,0,0,0,0,0⟩
private def w3_111 : Weights := ⟨0,968947,0,0,0,0,0,0⟩
private def w3_112 : Weights := ⟨4122735,0,0,0,0,0,0,0⟩
private def w3_113 : Weights := ⟨-5744405,7530538,2415366,-9676881,979116,0,0,0⟩
private def w3_114 : Weights := ⟨4015477,24190094,21545988,-16774772,0,0,709093,0⟩
private def w3_115 : Weights := ⟨0,7855014,0,-8436812,0,0,0,0⟩
private def w3_116 : Weights := ⟨803072,3038612,2582891,-10146154,0,0,0,0⟩
private def w3_117 : Weights := ⟨-8589833,8276992,12642590,-12842953,0,0,0,0⟩
private def w3_118 : Weights := ⟨-6263163,0,6802615,-10827037,0,0,0,0⟩
private def w3_119 : Weights := ⟨0,1433849,-7232932,-10472138,0,0,0,0⟩
private def w3_120 : Weights := ⟨-10221377,2200713,7838183,0,0,0,0,0⟩
private def w3_121 : Weights := ⟨0,6926140,3980770,3016930,0,0,0,0⟩
private def w3_122 : Weights := ⟨0,4327094,3074653,0,0,0,0,0⟩
private def w3_123 : Weights := ⟨-798995,5186089,9053811,-2078831,0,0,0,0⟩
private def w3_124 : Weights := ⟨0,0,0,-3061133,0,0,0,0⟩
private def w3_125 : Weights := ⟨-1594787,12855575,5824646,-5365537,0,0,0,0⟩
private def w3_126 : Weights := ⟨0,0,0,-13856604,0,0,0,0⟩
private def w3_127 : Weights := ⟨-4500740,6174620,5276539,-4198492,0,0,0,0⟩
private def w3_128 : Weights := ⟨0,5832293,891885,-4403343,0,0,0,0⟩
private def w3_129 : Weights := ⟨-2485250,3292977,3144786,-6502896,0,0,0,0⟩
private def w3_130 : Weights := ⟨2015490,1769467,-649276,-6707746,0,0,0,0⟩
private def w3_131 : Weights := ⟨0,0,0,-1613307,0,998009,0,0⟩
private def w3_132 : Weights := ⟨0,0,0,0,0,4319166,0,0⟩
private def w3_133 : Weights := ⟨0,0,0,-842624,0,0,0,0⟩
private def w3_134 : Weights := ⟨0,0,0,0,0,6040872,0,10093874⟩
private def w3_135 : Weights := ⟨0,0,0,0,0,2645337,0,5304327⟩
private def w3_136 : Weights := ⟨0,0,0,-994301,0,0,0,0⟩
private def w3_137 : Weights := ⟨0,0,0,-1403421,0,3893991,0,0⟩
private def w3_138 : Weights := ⟨0,0,0,0,0,241646,0,0⟩
private def w3_139 : Weights := ⟨0,0,0,-4341678,0,1142501,0,0⟩
private def w3_140 : Weights := ⟨0,0,0,-1316055,0,2666291,0,0⟩
private def w3_141 : Weights := ⟨0,0,0,-686144,0,2821583,0,0⟩
private def w3_142 : Weights := ⟨0,0,0,-1122982,0,2712481,0,0⟩
private def w3_143 : Weights := ⟨1015583,521203,0,-1513308,0,832274,0,893080⟩
private def w3_144 : Weights := ⟨0,0,0,0,0,961891,0,0⟩
private def w3_145 : Weights := ⟨0,0,0,-2034029,452239,1486210,0,0⟩
private def w3_146 : Weights := ⟨0,0,0,0,0,62055,0,0⟩
private def w3_147 : Weights := ⟨0,0,0,0,0,757331,0,0⟩
private def w3_148 : Weights := ⟨0,0,0,-585976,0,581485,0,0⟩
private def w3_149 : Weights := ⟨0,0,0,0,0,1149357,0,0⟩
private def w3_150 : Weights := ⟨0,0,0,0,0,1381819,0,0⟩
private def w3_151 : Weights := ⟨0,0,0,0,0,588963,0,0⟩
private def w3_152 : Weights := ⟨582271,1174607,0,0,0,805569,0,2076528⟩
private def w3_153 : Weights := ⟨0,0,0,-1161680,0,639484,0,0⟩
private def w3_154 : Weights := ⟨0,0,0,0,0,609052,0,0⟩
private def w3_155 : Weights := ⟨0,0,0,-356780,0,193247,0,0⟩
private def w3_156 : Weights := ⟨0,0,0,0,0,589234,0,0⟩
private def w3_157 : Weights := ⟨0,212902,0,0,0,54197,0,0⟩
private def w3_158 : Weights := ⟨0,0,0,0,0,62962,0,0⟩
private def w3_159 : Weights := ⟨0,0,0,0,0,84101,0,0⟩
private def w3_160 : Weights := ⟨0,0,0,0,0,79360,0,0⟩
private def w3_161 : Weights := ⟨0,0,0,0,0,80497,0,0⟩
private def w3_162 : Weights := ⟨0,0,0,-2961830,0,2690989,0,4313920⟩
private def w3_163 : Weights := ⟨0,0,0,0,0,507153,0,0⟩
private def w3_164 : Weights := ⟨0,0,0,-2566964,0,1914756,0,0⟩
private def w3_165 : Weights := ⟨0,0,0,-224630,0,3028701,0,4997349⟩
private def w3_166 : Weights := ⟨0,0,0,-953381,0,1032005,0,0⟩
private def w3_167 : Weights := ⟨0,0,0,-6008670,0,2040351,0,0⟩
private def w3_168 : Weights := ⟨0,0,0,0,0,3267945,0,0⟩
private def w3_169 : Weights := ⟨0,0,0,-903019,0,6031982,0,0⟩
private def w3_170 : Weights := ⟨0,0,0,0,0,2110781,0,0⟩
private def w3_171 : Weights := ⟨0,0,0,-3303631,0,2940222,0,0⟩
private def w3_172 : Weights := ⟨0,0,0,-2335004,0,0,0,0⟩
private def w3_173 : Weights := ⟨0,0,0,-3205418,0,1956464,0,0⟩
private def w3_174 : Weights := ⟨0,0,0,-610532,0,2879486,0,296988⟩
private def w3_175 : Weights := ⟨0,0,0,0,0,2770611,0,0⟩
private def w3_176 : Weights := ⟨0,0,0,0,0,2164613,0,8089380⟩
private def w3_177 : Weights := ⟨0,0,0,-1370066,0,1215610,0,74424⟩
private def w3_178 : Weights := ⟨0,0,0,-8324384,0,1192717,0,0⟩
private def w3_179 : Weights := ⟨0,0,0,-4598242,0,3818228,0,6116530⟩
private def w3_180 : Weights := ⟨0,0,0,-4193944,0,2530452,0,0⟩
private def w3_181 : Weights := ⟨0,0,0,-6923244,0,3338001,0,4639413⟩
private def w3_182 : Weights := ⟨0,0,0,-2971330,0,2842819,0,0⟩
private def w3_183 : Weights := ⟨0,0,0,-115000,0,1198710,0,0⟩
private def w3_184 : Weights := ⟨0,0,0,-7210447,0,2478609,0,2995444⟩
private def w3_185 : Weights := ⟨0,0,0,-8603413,0,3168304,0,0⟩
private def w3_186 : Weights := ⟨0,0,0,-10187360,0,4230740,0,0⟩
private def w3_187 : Weights := ⟨0,0,0,-13878191,0,2698075,0,0⟩
private def w3_188 : Weights := ⟨0,0,0,2150629,0,3910389,0,12673087⟩
private def w3_189 : Weights := ⟨0,0,0,394627,0,1223834,0,0⟩
private def w3_190 : Weights := ⟨0,0,0,-1310059,0,2594830,0,4475636⟩
private def w3_191 : Weights := ⟨0,0,0,-2211518,0,115718,0,256947⟩
private def w3_192 : Weights := ⟨0,0,0,-536371,0,0,0,0⟩
private def w3_193 : Weights := ⟨0,0,0,-11352676,0,1352842,0,0⟩
private def w3_194 : Weights := ⟨0,0,0,-7865579,0,1485925,0,0⟩
private def w3_195 : Weights := ⟨0,0,0,-14473688,0,849528,0,0⟩
private def w3_196 : Weights := ⟨0,0,0,0,0,101596,0,0⟩
private def w3_197 : Weights := ⟨0,0,0,-165230,0,60588,0,0⟩
private def w3_198 : Weights := ⟨0,0,0,0,0,339918,0,0⟩
private def w3_199 : Weights := ⟨0,0,0,0,0,48918,0,0⟩
private def w3_200 : Weights := ⟨-422786,117944,0,0,0,346232,0,0⟩
private def w3_201 : Weights := ⟨0,281794,0,0,0,0,0,0⟩
private def w3_202 : Weights := ⟨0,0,0,0,0,134932,0,0⟩
private def w3_203 : Weights := ⟨0,0,0,148732,0,367591,0,0⟩
private def w3_204 : Weights := ⟨0,119048,0,0,0,0,0,0⟩
private def w3_205 : Weights := ⟨0,0,0,-640286,0,218082,0,0⟩
private def w3_206 : Weights := ⟨-386096,0,0,-597966,0,71442,0,0⟩
private def w3_207 : Weights := ⟨0,0,0,0,0,143866,0,0⟩
private def w3_208 : Weights := ⟨-217447,323283,0,-229308,0,76527,0,0⟩
private def w3_209 : Weights := ⟨-140338,63915,0,0,0,0,0,0⟩
private def w3_210 : Weights := ⟨0,0,-260038,0,0,97886,0,80576⟩
private def w3_211 : Weights := ⟨0,0,0,-921642,0,165911,0,0⟩
private def w3_212 : Weights := ⟨0,0,0,-11114,0,231952,0,0⟩
private def w3_213 : Weights := ⟨0,606926,0,-1503178,0,0,0,0⟩
private def w3_214 : Weights := ⟨0,0,0,0,0,17587,0,0⟩
private def w3_215 : Weights := ⟨0,0,0,0,0,595645,0,0⟩
private def w3_216 : Weights := ⟨0,637632,210712,-89080,0,0,0,0⟩
private def w3_217 : Weights := ⟨-396274,0,0,0,0,0,0,0⟩
private def w3_218 : Weights := ⟨0,138423,0,0,0,177140,0,0⟩
private def w3_219 : Weights := ⟨0,0,0,0,0,275141,0,0⟩
private def w3_220 : Weights := ⟨-399612,65533,0,-148732,0,207143,0,0⟩
private def w3_221 : Weights := ⟨0,14531,0,0,0,0,0,0⟩
private def w3_222 : Weights := ⟨0,0,0,0,0,90617,0,0⟩
private def w3_223 : Weights := ⟨0,0,0,0,0,4073,0,0⟩
private def w3_224 : Weights := ⟨-2061082,0,331336,0,0,536290,0,0⟩
private def w3_225 : Weights := ⟨0,0,0,0,0,69190,0,0⟩
private def w3_226 : Weights := ⟨-1517795,12738,0,0,0,362187,0,336824⟩
private def w3_227 : Weights := ⟨0,221618,0,0,0,0,0,0⟩
private def w3_228 : Weights := ⟨0,0,0,0,0,74932,0,0⟩
private def w3_229 : Weights := ⟨0,765028,0,148732,0,562996,0,3094675⟩
private def w3_230 : Weights := ⟨0,0,0,0,0,391699,0,0⟩
private def w3_231 : Weights := ⟨0,0,0,0,0,20771,0,0⟩
private def w3_232 : Weights := ⟨0,0,0,-1156012,0,386491,0,0⟩
private def w3_233 : Weights := ⟨0,0,0,-671669,0,422515,0,0⟩
private def w3_234 : Weights := ⟨0,565569,196630,0,0,0,0,0⟩
private def w3_235 : Weights := ⟨-97001,0,0,0,0,0,0,0⟩
private def w3_236 : Weights := ⟨0,0,0,0,0,531076,0,0⟩
private def w3_237 : Weights := ⟨223798,1087598,-218205,-123907,0,711004,0,0⟩
private def w3_238 : Weights := ⟨0,0,0,0,0,57473,0,0⟩
private def w3_239 : Weights := ⟨0,232176,0,0,0,13795,0,0⟩
private def w3_240 : Weights := ⟨0,43992,0,0,0,388581,0,0⟩
private def w3_241 : Weights := ⟨0,0,0,-984100,0,275167,0,0⟩
private def w3_242 : Weights := ⟨0,0,0,0,0,13488,0,0⟩
private def w3_243 : Weights := ⟨0,746003,524478,0,0,0,0,0⟩
private def w3_244 : Weights := ⟨-698040,0,0,0,0,0,0,0⟩
private def w3_245 : Weights := ⟨-6464684,860841,0,0,0,3737046,0,0⟩
private def w3_246 : Weights := ⟨0,0,0,0,0,558201,0,0⟩
private def w3_247 : Weights := ⟨-3698971,0,0,0,0,0,0,0⟩
private def w3_248 : Weights := ⟨-494875,0,0,-684325,0,580186,0,449591⟩
private def w3_249 : Weights := ⟨0,0,0,-1325045,0,0,0,0⟩
private def w3_250 : Weights := ⟨-701566,0,0,0,0,398140,0,0⟩
private def w3_251 : Weights := ⟨0,1844347,1536585,0,0,769462,0,0⟩
private def w3_252 : Weights := ⟨1039990,0,0,-1623370,0,0,0,0⟩
private def w3_253 : Weights := ⟨-469119,1420174,0,-517615,0,791976,0,0⟩
private def w3_254 : Weights := ⟨0,1171982,0,-1481664,0,230216,0,0⟩
private def w3_255 : Weights := ⟨-4001106,1598376,3975449,96186,0,2046506,0,7286958⟩
private def w3_256 : Weights := ⟨-3237675,3295641,0,1755058,0,2533349,0,6635965⟩
private def w3_257 : Weights := ⟨-2921389,870156,0,0,0,1900242,0,0⟩
private def w3_258 : Weights := ⟨-4331888,-1664779,117802,-2274817,523060,45033,0,0⟩
private def w3_259 : Weights := ⟨0,0,1651028,-518927,0,0,0,1455327⟩
private def w3_260 : Weights := ⟨0,0,0,-3839486,0,0,0,8999062⟩
private def w3_261 : Weights := ⟨-1061431,1940187,0,0,0,433282,0,0⟩
private def w3_262 : Weights := ⟨-3183434,4379158,7070892,-6764533,0,3297382,0,0⟩
private def w3_263 : Weights := ⟨-745451,179733,0,-4565740,0,8661,0,0⟩
private def w3_264 : Weights := ⟨-6948219,0,628801,-3078867,3159319,0,0,0⟩
private def w3_265 : Weights := ⟨-460018,0,0,-2566776,0,1494952,0,2694012⟩
private def w3_266 : Weights := ⟨-4372835,74562,0,-5742057,464006,186176,0,0⟩
private def w3_267 : Weights := ⟨-5259650,0,3406636,0,0,3234754,0,12679016⟩
private def w3_268 : Weights := ⟨617877,3411872,-436043,1813790,0,4143865,0,17596982⟩
private def w3_269 : Weights := ⟨-615969,6229335,-3643825,687698,0,4757319,0,8751005⟩
private def w3_270 : Weights := ⟨-2359451,0,-2277518,-5089804,0,2428550,0,0⟩
private def w3_271 : Weights := ⟨0,257912,0,-13194315,0,1706290,0,0⟩
private def w3_272 : Weights := ⟨-932310,33827,0,0,0,0,0,0⟩
private def w3_273 : Weights := ⟨-297104,0,0,0,0,27696,0,0⟩
private def w3_274 : Weights := ⟨0,521259,0,0,0,434949,0,0⟩
private def w3_275 : Weights := ⟨-3902738,0,0,0,0,0,0,0⟩
private def w3_276 : Weights := ⟨-2247110,0,0,0,0,0,0,0⟩
private def w3_277 : Weights := ⟨0,301090,0,0,0,0,0,0⟩
private def w3_278 : Weights := ⟨-1231989,0,0,0,0,799331,0,0⟩
private def w3_279 : Weights := ⟨-158555,282472,0,0,0,67017,0,0⟩
private def w3_280 : Weights := ⟨0,0,0,0,0,1637906,0,0⟩
private def w3_281 : Weights := ⟨-3283289,0,0,0,0,0,0,0⟩
private def w3_282 : Weights := ⟨-1039553,151464,13609,-114344,0,432843,0,0⟩
private def w3_283 : Weights := ⟨0,0,0,0,0,1604778,0,0⟩
private def w3_284 : Weights := ⟨-2357661,1236829,2473908,-1803514,0,0,0,0⟩
private def w3_285 : Weights := ⟨0,0,0,-2579560,0,0,0,0⟩
private def w3_286 : Weights := ⟨-1972445,985224,0,2161272,0,904116,0,10792009⟩
private def w3_287 : Weights := ⟨-749590,2205948,826821,2115115,0,752055,0,6398286⟩
private def w3_288 : Weights := ⟨-3485919,0,936682,-100583,0,0,0,0⟩
private def w3_289 : Weights := ⟨-3172919,0,0,0,0,0,0,0⟩
private def w3_290 : Weights := ⟨0,-904478,-830571,-349742,0,913206,0,4282228⟩
private def w3_291 : Weights := ⟨881004,0,-139921,-1077948,0,379120,0,0⟩
private def w3_292 : Weights := ⟨-5190733,2606866,4556268,-4335820,0,1523153,0,0⟩
private def w3_293 : Weights := ⟨-4099163,6031426,7858920,-1308858,0,419924,0,0⟩
private def w3_294 : Weights := ⟨0,0,0,-7002575,533547,0,0,0⟩
private def w3_295 : Weights := ⟨0,0,0,-10625079,0,0,0,0⟩
private def w3_296 : Weights := ⟨0,0,0,1751010,0,0,0,0⟩
private def w3_297 : Weights := ⟨0,0,0,-4896421,0,0,0,0⟩
private def w3_298 : Weights := ⟨0,0,0,-1941190,0,0,0,0⟩
private def w3_299 : Weights := ⟨0,0,0,-14940719,0,0,0,0⟩
private def w3_300 : Weights := ⟨0,0,0,-3381289,0,0,0,0⟩
private def w3_301 : Weights := ⟨0,0,0,-4058613,0,0,0,0⟩
private def w3_302 : Weights := ⟨0,0,0,0,438141,0,0,0⟩
private def w3_303 : Weights := ⟨0,0,0,-2677795,500008,0,0,0⟩
private def w3_304 : Weights := ⟨0,0,0,-3602893,0,0,0,0⟩
private def w3_305 : Weights := ⟨0,0,0,-3432972,454556,0,0,0⟩
private def w3_306 : Weights := ⟨0,0,0,-2977435,0,0,0,0⟩
private def w3_307 : Weights := ⟨0,0,0,1600737,3415394,0,0,0⟩
private def w3_308 : Weights := ⟨0,0,0,-1367715,0,0,0,0⟩
private def w3_309 : Weights := ⟨0,0,0,-3352488,0,0,0,0⟩
private def w3_310 : Weights := ⟨0,0,0,-940909,0,0,0,0⟩
private def w3_311 : Weights := ⟨-1251467,652586,379545,-1877994,0,0,0,0⟩
private def w3_312 : Weights := ⟨0,0,0,-13707156,0,0,0,0⟩
private def w3_313 : Weights := ⟨0,0,0,-21470905,0,0,0,0⟩
private def w3_314 : Weights := ⟨0,0,0,-2619817,0,0,0,0⟩
private def w3_315 : Weights := ⟨0,0,0,-12054628,369345,0,0,0⟩
private def w3_316 : Weights := ⟨-1601176,4463729,9656172,-11640702,0,0,0,0⟩
private def w3_317 : Weights := ⟨0,0,0,0,1805279,0,0,0⟩
private def w3_318 : Weights := ⟨0,0,0,-3070077,0,0,0,0⟩
private def w3_319 : Weights := ⟨0,0,0,-18152611,0,0,0,0⟩
private def w3_320 : Weights := ⟨0,0,0,0,8331232,0,0,0⟩
private def w3_321 : Weights := ⟨0,0,0,-1359481,1245427,0,0,0⟩
private def w3_322 : Weights := ⟨0,0,0,0,803144,0,0,0⟩
private def w3_323 : Weights := ⟨0,0,0,-11790848,0,0,0,0⟩
private def w3_324 : Weights := ⟨0,0,0,-15843535,4985221,0,0,0⟩
private def w3_325 : Weights := ⟨0,0,0,-14963525,0,0,0,0⟩
private def w3_326 : Weights := ⟨0,0,0,6410226,0,0,0,0⟩
private def w3_327 : Weights := ⟨0,0,0,-1601387,0,0,0,0⟩
private def w3_328 : Weights := ⟨0,0,0,-10731680,146490,0,0,0⟩
private def w3_329 : Weights := ⟨0,0,0,-15319954,0,0,0,0⟩
private def w3_330 : Weights := ⟨0,0,0,-517320,0,0,0,0⟩
private def w3_331 : Weights := ⟨0,0,0,874032,0,0,0,0⟩
private def w3_332 : Weights := ⟨0,0,0,-309621,0,0,0,0⟩
private def w3_333 : Weights := ⟨0,0,0,-1325138,0,0,0,0⟩
private def w3_334 : Weights := ⟨0,0,0,-673752,0,0,0,0⟩
private def w3_335 : Weights := ⟨-446543,0,265002,0,0,0,0,0⟩
private def w3_336 : Weights := ⟨0,0,0,15016,0,0,0,0⟩
private def w3_337 : Weights := ⟨0,0,0,-1381621,0,0,0,0⟩
private def w3_338 : Weights := ⟨0,0,0,2701682,0,0,0,0⟩
private def w3_339 : Weights := ⟨0,0,0,123949,0,0,0,0⟩
private def w3_340 : Weights := ⟨0,0,0,-1324291,0,0,0,0⟩
private def w3_341 : Weights := ⟨0,0,0,0,472833,0,0,0⟩
private def w3_342 : Weights := ⟨0,0,0,-2762262,2197968,0,0,0⟩
private def w3_343 : Weights := ⟨0,0,0,-200040,309921,0,0,0⟩
private def w3_344 : Weights := ⟨-1732229,-548081,-737438,0,0,0,0,0⟩
private def w3_345 : Weights := ⟨0,0,0,-1486114,0,0,0,0⟩
private def w3_346 : Weights := ⟨0,0,0,-502327,0,0,0,0⟩
private def w3_347 : Weights := ⟨0,0,0,0,718654,0,0,0⟩
private def w3_348 : Weights := ⟨0,0,0,-675069,0,0,0,0⟩
private def w3_349 : Weights := ⟨0,0,0,7425,1196075,0,0,0⟩
private def w3_350 : Weights := ⟨0,0,0,-236066,0,0,0,0⟩
private def w3_351 : Weights := ⟨0,0,0,-1123685,0,0,0,0⟩
private def w3_352 : Weights := ⟨0,0,0,-401823,1097621,0,0,0⟩
private def w3_353 : Weights := ⟨0,0,0,-2312031,0,0,0,0⟩
private def w3_354 : Weights := ⟨0,0,0,-1913354,0,0,0,0⟩
private def w3_355 : Weights := ⟨0,0,0,-3379878,0,0,0,0⟩
private def w3_356 : Weights := ⟨0,0,0,-1654829,0,0,0,0⟩
private def w3_357 : Weights := ⟨0,0,0,1035773,0,0,0,0⟩
private def w3_358 : Weights := ⟨0,0,0,6259274,0,0,0,0⟩
private def w3_359 : Weights := ⟨0,0,0,-83185,0,0,0,0⟩
private def w3_360 : Weights := ⟨0,0,0,-194276,0,0,0,0⟩
private def w3_361 : Weights := ⟨0,0,0,334630,491254,0,0,0⟩
private def w3_362 : Weights := ⟨0,0,0,-2332716,204561,0,0,0⟩
private def w3_363 : Weights := ⟨0,0,0,-2579557,0,0,0,0⟩
private def w3_364 : Weights := ⟨0,0,0,4238819,5041282,0,0,0⟩
private def w3_365 : Weights := ⟨0,0,0,-639810,0,0,0,0⟩
private def w3_366 : Weights := ⟨0,0,0,-1938168,0,0,0,0⟩
private def w3_367 : Weights := ⟨0,0,0,-3527349,0,0,0,0⟩
private def w3_368 : Weights := ⟨0,0,0,-893723,0,0,0,0⟩
private def w3_369 : Weights := ⟨0,0,0,-3610730,95401,0,0,0⟩
private def w3_370 : Weights := ⟨0,0,0,-1492896,2421969,0,0,0⟩
private def w3_371 : Weights := ⟨0,0,0,-312616,0,0,0,0⟩
private def w3_372 : Weights := ⟨0,0,32051,0,0,0,0,0⟩
private def w3_373 : Weights := ⟨0,0,0,-816874,0,0,0,0⟩
private def w3_374 : Weights := ⟨0,0,0,-1317086,0,0,0,0⟩
private def w3_375 : Weights := ⟨0,174120,164478,-358308,0,0,0,0⟩
private def w3_376 : Weights := ⟨0,0,617631,0,0,0,0,0⟩
private def w3_377 : Weights := ⟨-2449830,0,808284,-3017419,0,0,0,0⟩
private def w3_378 : Weights := ⟨0,0,18655,-312579,0,0,0,0⟩
private def w3_379 : Weights := ⟨0,0,-231080,0,1762045,0,0,0⟩
private def w3_380 : Weights := ⟨0,0,0,-1484960,0,0,0,0⟩
private def w3_381 : Weights := ⟨0,0,0,-2883270,728147,0,0,0⟩
private def w3_382 : Weights := ⟨-402965,99988,2824626,-1322896,782024,0,0,0⟩
private def w3_383 : Weights := ⟨-6880200,1139345,-297717,0,3875940,0,0,0⟩
private def w3_384 : Weights := ⟨0,0,0,1509294,5545682,0,0,0⟩
private def w3_385 : Weights := ⟨-518675,713625,0,268205,0,0,0,0⟩
private def w3_386 : Weights := ⟨0,0,0,-4148286,0,0,0,0⟩
private def w3_387 : Weights := ⟨0,0,602904,-3210517,960796,0,0,0⟩
private def w3_388 : Weights := ⟨-4463872,2416981,2375186,-4079877,0,0,0,0⟩
private def w3_389 : Weights := ⟨0,1541356,3654896,-8092656,0,0,0,0⟩
private def w3_390 : Weights := ⟨0,0,0,-8934329,0,0,0,0⟩
private def w3_391 : Weights := ⟨-3458303,-981685,-807904,-2171819,0,0,0,0⟩
private def w3_392 : Weights := ⟨0,-1597851,0,-4943489,0,0,0,0⟩
private def w3_393 : Weights := ⟨0,0,0,-8484512,3519351,0,0,0⟩
private def w3_394 : Weights := ⟨0,0,0,-5886290,222855,0,0,0⟩
private def w3_395 : Weights := ⟨0,0,0,-10384780,0,0,0,0⟩
private def w3_396 : Weights := ⟨-330785,69715,0,0,0,0,0,0⟩
private def w3_397 : Weights := ⟨-1001494,0,0,0,0,0,0,0⟩
private def w3_398 : Weights := ⟨0,0,0,-971315,0,0,0,0⟩
private def w3_399 : Weights := ⟨-4555621,3641243,0,7111649,0,0,0,0⟩
private def w3_400 : Weights := ⟨-5151254,332660,624454,1086660,0,0,0,0⟩
private def w3_401 : Weights := ⟨-155886,0,0,0,0,0,0,0⟩
private def w3_402 : Weights := ⟨0,0,8617,0,0,0,0,0⟩
private def w3_403 : Weights := ⟨0,0,0,-4648016,3743632,0,0,0⟩
private def w3_404 : Weights := ⟨-15674409,13533283,1907300,9157675,0,0,0,0⟩
private def w3_405 : Weights := ⟨-1509205,5157969,0,0,0,0,0,0⟩
private def w3_406 : Weights := ⟨0,0,0,18080878,0,0,0,0⟩
private def w3_407 : Weights := ⟨-5038567,130376,3247604,-4323122,0,0,0,0⟩
private def w3_408 : Weights := ⟨0,0,0,-1058537,0,0,0,0⟩
private def w3_409 : Weights := ⟨-1832128,0,0,1147304,0,0,0,0⟩
private def w3_410 : Weights := ⟨-4331834,3102767,-494201,4709040,0,0,0,0⟩
private def w3_411 : Weights := ⟨-1548812,1606309,0,0,0,0,0,0⟩
private def w3_412 : Weights := ⟨-19805089,1809371,3341445,0,0,0,0,0⟩
private def w3_413 : Weights := ⟨0,0,8206466,-3290326,0,0,0,0⟩
private def w3_414 : Weights := ⟨-2981944,803879,4397073,-5973049,0,0,0,0⟩
private def w3_415 : Weights := ⟨-1164032,992782,2753001,-2918184,807920,0,0,0⟩
private def w3_416 : Weights := ⟨-381667,0,0,-161257,400150,0,0,0⟩
private def w3_417 : Weights := ⟨0,0,0,-1137360,0,0,0,0⟩
private def w3_418 : Weights := ⟨0,0,0,-5940046,0,0,0,0⟩
private def w3_419 : Weights := ⟨0,0,0,-3567535,0,0,0,0⟩
private def w3_420 : Weights := ⟨0,0,0,-6911160,0,0,0,0⟩
private def w3_421 : Weights := ⟨0,0,0,4947486,0,0,0,0⟩
private def w3_422 : Weights := ⟨0,0,0,3280737,0,0,0,0⟩
private def w3_423 : Weights := ⟨0,0,0,-1215808,0,0,0,0⟩
private def w3_424 : Weights := ⟨0,0,0,-4494587,0,0,0,0⟩
private def w3_425 : Weights := ⟨0,0,0,-1802661,1290499,0,0,0⟩
private def w3_426 : Weights := ⟨0,0,0,-5033231,0,0,0,0⟩
private def w3_427 : Weights := ⟨0,0,0,347868,0,0,0,0⟩
private def w3_428 : Weights := ⟨0,0,0,3334785,0,0,0,0⟩
private def w3_429 : Weights := ⟨0,0,0,5062693,0,0,0,0⟩
private def w3_430 : Weights := ⟨0,0,0,2351842,0,0,0,0⟩
private def w3_431 : Weights := ⟨0,0,0,-7763833,0,0,0,0⟩
private def w3_432 : Weights := ⟨0,0,0,-3314930,0,0,0,0⟩
private def w3_433 : Weights := ⟨0,0,0,0,3745224,0,0,0⟩
private def w3_434 : Weights := ⟨0,0,0,7505083,0,0,0,0⟩
private def w3_435 : Weights := ⟨0,0,0,543153,0,0,0,0⟩
private def w3_436 : Weights := ⟨0,0,0,-2704666,0,0,0,0⟩
private def w3_437 : Weights := ⟨0,0,0,-8704434,0,0,0,0⟩
private def w3_438 : Weights := ⟨0,0,0,2210422,3461304,0,0,0⟩
private def w3_439 : Weights := ⟨0,0,0,-11153762,0,0,0,0⟩
private def w3_440 : Weights := ⟨-1315130,5754183,4405488,-3803846,0,0,0,0⟩
private def w3_441 : Weights := ⟨0,0,0,-1464491,0,0,0,0⟩
private def w3_442 : Weights := ⟨0,0,0,-2918941,0,0,0,0⟩
private def w3_443 : Weights := ⟨0,0,0,-2014275,0,0,0,0⟩
private def w3_444 : Weights := ⟨0,0,0,-5211844,0,0,0,0⟩
private def w3_445 : Weights := ⟨0,0,0,-2872490,0,0,0,0⟩
private def w3_446 : Weights := ⟨0,0,0,-2257180,0,0,0,0⟩
private def w3_447 : Weights := ⟨1569693,4130826,4378494,-3011157,0,0,0,0⟩
private def w3_448 : Weights := ⟨0,0,0,-2984932,0,0,0,0⟩
private def w3_449 : Weights := ⟨0,0,0,-2080265,0,0,0,0⟩
private def w3_450 : Weights := ⟨0,0,0,-5145854,0,0,0,0⟩
private def w3_451 : Weights := ⟨0,0,0,-2806499,0,0,0,0⟩
private def w3_452 : Weights := ⟨0,0,0,53481,0,0,0,0⟩
private def w3_453 : Weights := ⟨0,0,0,693995,0,0,0,0⟩
private def w3_454 : Weights := ⟨0,0,0,-186767,2103081,0,0,0⟩
private def w3_455 : Weights := ⟨0,0,0,-1263787,0,0,0,0⟩
private def w3_456 : Weights := ⟨0,0,0,3404782,0,0,0,0⟩
private def w3_457 : Weights := ⟨0,0,0,0,1256880,0,0,0⟩
private def w3_458 : Weights := ⟨0,0,0,148732,0,0,0,0⟩
private def w3_459 : Weights := ⟨0,0,0,9076,0,0,0,0⟩
private def w3_460 : Weights := ⟨0,0,0,4357311,0,0,0,0⟩
private def w3_461 : Weights := ⟨0,0,0,-1191840,0,0,0,0⟩
private def w3_462 : Weights := ⟨0,0,0,-43331,0,0,0,0⟩
private def w3_463 : Weights := ⟨0,0,0,4987143,0,0,0,0⟩
private def w3_464 : Weights := ⟨0,0,0,8268954,0,0,0,0⟩
private def w3_465 : Weights := ⟨0,0,0,-1899184,0,0,0,0⟩
private def w3_466 : Weights := ⟨0,0,0,375146,0,0,0,0⟩
private def w3_467 : Weights := ⟨0,0,0,-1544315,0,0,0,0⟩
private def w3_468 : Weights := ⟨0,0,0,2037883,0,0,0,0⟩
private def w3_469 : Weights := ⟨0,0,0,-4570091,0,0,0,0⟩
private def w3_470 : Weights := ⟨-1708097,13414,-208355,0,0,0,0,0⟩
private def w3_471 : Weights := ⟨0,0,0,0,194701,0,0,0⟩
private def w3_472 : Weights := ⟨0,0,0,436460,0,0,0,0⟩
private def w3_473 : Weights := ⟨0,0,0,-336827,0,0,0,0⟩
private def w3_474 : Weights := ⟨0,0,0,1216588,0,0,0,0⟩
private def w3_475 : Weights := ⟨0,0,0,-3545853,1746829,0,0,0⟩
private def w3_476 : Weights := ⟨0,0,0,830772,0,0,0,0⟩
private def w3_477 : Weights := ⟨0,0,0,-1251336,0,0,0,0⟩
private def w3_478 : Weights := ⟨-3087084,0,0,-542349,0,0,0,0⟩
private def w3_479 : Weights := ⟨0,0,0,205365,0,0,0,0⟩
private def w3_480 : Weights := ⟨0,0,0,283013,0,0,0,0⟩
private def w3_481 : Weights := ⟨0,0,0,84544,0,0,0,0⟩
private def w3_482 : Weights := ⟨0,0,0,-4783858,0,0,0,0⟩
private def w3_483 : Weights := ⟨-942869,305256,1605469,0,0,0,0,0⟩
private def w3_484 : Weights := ⟨0,0,0,-814988,0,0,0,0⟩
private def w3_485 : Weights := ⟨0,0,0,-65991,2246332,0,0,0⟩
private def w3_486 : Weights := ⟨0,0,0,802708,0,0,0,0⟩
private def w3_487 : Weights := ⟨0,0,0,1352786,0,0,0,0⟩
private def w3_488 : Weights := ⟨0,0,0,31361,0,0,0,0⟩
private def w3_489 : Weights := ⟨0,0,0,-1947962,0,0,0,0⟩
private def w3_490 : Weights := ⟨0,0,0,353046,0,0,0,0⟩
private def w3_491 : Weights := ⟨0,0,0,3029911,0,0,0,0⟩
private def w3_492 : Weights := ⟨0,0,0,-711134,0,0,0,0⟩
private def w3_493 : Weights := ⟨0,0,0,8772173,0,0,0,0⟩
private def w3_494 : Weights := ⟨0,0,0,-3994061,0,0,0,0⟩
private def w3_495 : Weights := ⟨0,0,0,343580,0,0,0,0⟩
private def w3_496 : Weights := ⟨0,0,0,-1058095,0,0,0,0⟩
private def w3_497 : Weights := ⟨0,0,0,-4835969,0,0,0,0⟩
private def w3_498 : Weights := ⟨-2347794,434015,1721802,-1588152,0,0,0,0⟩
private def w3_499 : Weights := ⟨0,0,0,-159873,0,0,0,0⟩
private def w3_500 : Weights := ⟨0,0,0,-1962604,0,0,0,0⟩
private def w3_501 : Weights := ⟨0,0,0,0,1916751,0,0,0⟩
private def w3_502 : Weights := ⟨0,0,0,-1346246,0,0,0,0⟩
private def w3_503 : Weights := ⟨0,0,0,375750,0,0,0,0⟩
private def w3_504 : Weights := ⟨-8711838,1365765,-4467199,-9283467,0,0,0,0⟩
private def w3_505 : Weights := ⟨0,0,0,1148921,0,0,0,0⟩
private def w3_506 : Weights := ⟨0,0,0,8296295,0,0,0,0⟩
private def w3_507 : Weights := ⟨0,0,0,832498,0,0,0,0⟩
private def w3_508 : Weights := ⟨0,0,0,-22008429,0,0,0,0⟩
private def w3_509 : Weights := ⟨0,0,0,23325,0,0,0,0⟩
private def w3_510 : Weights := ⟨-836258,0,1984622,0,0,0,0,0⟩
private def w3_511 : Weights := ⟨0,0,0,-1277231,0,0,0,0⟩
private def w3_512 : Weights := ⟨-77141,5073,0,0,0,0,0,0⟩
private def w3_513 : Weights := ⟨0,0,0,-1467684,0,0,0,0⟩
private def w3_514 : Weights := ⟨0,0,0,-65991,572119,0,0,0⟩
private def w3_515 : Weights := ⟨-2864572,0,0,0,0,0,0,0⟩
private def w3_516 : Weights := ⟨-1822580,2317647,966453,-500324,0,0,0,0⟩
private def w3_517 : Weights := ⟨-1022547,1106416,2812849,-2059982,0,0,0,0⟩
private def w3_518 : Weights := ⟨-2039913,0,-747725,-737017,0,0,0,0⟩
private def w3_519 : Weights := ⟨-1793369,1003702,933211,-65991,0,0,0,0⟩
private def w3_520 : Weights := ⟨0,0,0,-1401693,0,0,0,0⟩
private def w3_521 : Weights := ⟨0,0,0,-1184673,0,0,0,0⟩
private def w3b0 (code : Nat) : Weights :=
  if code < 12 then (if code < 6 then (if code < 3 then (if code < 1 then (if code == 0 then w3_1 else default) else (if code < 2 then (if code == 1 then w3_2 else default) else (if code == 2 then w3_3 else default))) else (if code < 4 then (if code == 3 then w3_2 else default) else (if code < 5 then (if code == 4 then w3_4 else default) else (if code == 5 then w3_5 else default)))) else (if code < 9 then (if code < 7 then (if code == 6 then w3_3 else default) else (if code < 8 then (if code == 7 then w3_5 else default) else (if code == 8 then w3_6 else default))) else (if code < 10 then (if code == 9 then w3_7 else default) else (if code < 11 then (if code == 10 then w3_8 else default) else (if code == 11 then w3_9 else default))))) else (if code < 19 then (if code < 15 then (if code < 13 then (if code == 12 then w3_10 else default) else (if code < 14 then (if code == 13 then w3_11 else default) else (if code == 14 then w3_12 else default))) else (if code < 17 then (if code == 15 then w3_13 else default) else (if code < 18 then (if code == 17 then w3_14 else default) else (if code == 18 then w3_7 else default)))) else (if code < 22 then (if code < 20 then (if code == 19 then w3_10 else default) else (if code < 21 then (if code == 20 then w3_13 else default) else (if code == 21 then w3_8 else default))) else (if code < 24 then (if code == 22 then w3_11 else default) else (if code < 25 then (if code == 24 then w3_9 else default) else (if code == 25 then w3_12 else default)))))

private def w3b1 (code : Nat) : Weights :=
  if code < 38 then (if code < 32 then (if code < 29 then (if code < 27 then (if code == 26 then w3_14 else default) else (if code < 28 then (if code == 27 then w3_15 else default) else (if code == 28 then w3_16 else default))) else (if code < 30 then (if code == 29 then w3_17 else default) else (if code < 31 then (if code == 30 then w3_18 else default) else (if code == 31 then w3_19 else default)))) else (if code < 35 then (if code < 33 then (if code == 32 then w3_20 else default) else (if code < 34 then (if code == 33 then w3_21 else default) else (if code == 34 then w3_22 else default))) else (if code < 36 then (if code == 35 then w3_23 else default) else (if code < 37 then (if code == 36 then w3_24 else default) else (if code == 37 then w3_25 else default))))) else (if code < 45 then (if code < 41 then (if code < 39 then (if code == 38 then w3_26 else default) else (if code < 40 then (if code == 39 then w3_27 else default) else (if code == 40 then w3_28 else default))) else (if code < 42 then (if code == 41 then w3_29 else default) else (if code < 44 then (if code == 42 then w3_30 else default) else (if code == 44 then w3_31 else default)))) else (if code < 49 then (if code < 47 then (if code == 45 then w3_32 else default) else (if code < 48 then (if code == 47 then w3_33 else default) else (if code == 48 then w3_34 else default))) else (if code < 51 then (if code == 49 then w3_35 else default) else (if code < 52 then (if code == 51 then w3_36 else default) else (if code == 52 then w3_37 else default)))))

private def w3b2 (code : Nat) : Weights :=
  if code < 68 then (if code < 59 then (if code < 56 then (if code < 54 then (if code == 53 then w3_38 else default) else (if code < 55 then (if code == 54 then w3_39 else default) else (if code == 55 then w3_40 else default))) else (if code < 57 then (if code == 56 then w3_41 else default) else (if code < 58 then (if code == 57 then w3_42 else default) else (if code == 58 then w3_43 else default)))) else (if code < 65 then (if code < 63 then (if code == 59 then w3_44 else default) else (if code < 64 then (if code == 63 then w3_45 else default) else (if code == 64 then w3_46 else default))) else (if code < 66 then (if code == 65 then w3_47 else default) else (if code < 67 then (if code == 66 then w3_48 else default) else (if code == 67 then w3_49 else default))))) else (if code < 89 then (if code < 83 then (if code < 81 then (if code == 68 then w3_50 else default) else (if code < 82 then (if code == 81 then w3_51 else default) else (if code == 82 then w3_52 else default))) else (if code < 87 then (if code == 83 then w3_53 else default) else (if code < 88 then (if code == 87 then w3_54 else default) else (if code == 88 then w3_55 else default)))) else (if code < 101 then (if code < 99 then (if code == 89 then w3_56 else default) else (if code < 100 then (if code == 99 then w3_57 else default) else (if code == 100 then w3_58 else default))) else (if code < 105 then (if code == 101 then w3_59 else default) else (if code < 106 then (if code == 105 then w3_60 else default) else (if code == 106 then w3_61 else default)))))

private def w3b3 (code : Nat) : Weights :=
  if code < 119 then (if code < 113 then (if code < 110 then (if code < 108 then (if code == 107 then w3_62 else default) else (if code < 109 then (if code == 108 then w3_15 else default) else (if code == 109 then w3_18 else default))) else (if code < 111 then (if code == 110 then w3_21 else default) else (if code < 112 then (if code == 111 then w3_16 else default) else (if code == 112 then w3_19 else default)))) else (if code < 116 then (if code < 114 then (if code == 113 then w3_22 else default) else (if code < 115 then (if code == 114 then w3_17 else default) else (if code == 115 then w3_20 else default))) else (if code < 117 then (if code == 116 then w3_23 else default) else (if code < 118 then (if code == 117 then w3_32 else default) else (if code == 118 then w3_34 else default))))) else (if code < 127 then (if code < 123 then (if code < 121 then (if code == 119 then w3_36 else default) else (if code < 122 then (if code == 121 then w3_35 else default) else (if code == 122 then w3_37 else default))) else (if code < 125 then (if code == 123 then w3_33 else default) else (if code < 126 then (if code == 125 then w3_38 else default) else (if code == 126 then w3_24 else default)))) else (if code < 130 then (if code < 128 then (if code == 127 then w3_27 else default) else (if code < 129 then (if code == 128 then w3_30 else default) else (if code == 129 then w3_25 else default))) else (if code < 132 then (if code == 130 then w3_28 else default) else (if code < 133 then (if code == 132 then w3_26 else default) else (if code == 133 then w3_29 else default)))))

private def w3b4 (code : Nat) : Weights :=
  if code < 152 then (if code < 141 then (if code < 138 then (if code < 136 then (if code == 134 then w3_31 else default) else (if code < 137 then (if code == 136 then w3_63 else default) else (if code == 137 then w3_64 else default))) else (if code < 139 then (if code == 138 then w3_63 else default) else (if code < 140 then (if code == 139 then w3_65 else default) else (if code == 140 then w3_66 else default)))) else (if code < 145 then (if code < 142 then (if code == 141 then w3_64 else default) else (if code < 144 then (if code == 142 then w3_66 else default) else (if code == 144 then w3_67 else default))) else (if code < 148 then (if code == 145 then w3_68 else default) else (if code < 150 then (if code == 148 then w3_69 else default) else (if code == 150 then w3_70 else default))))) else (if code < 162 then (if code < 156 then (if code < 153 then (if code == 152 then w3_71 else default) else (if code < 155 then (if code == 153 then w3_67 else default) else (if code == 155 then w3_70 else default))) else (if code < 157 then (if code == 156 then w3_68 else default) else (if code < 161 then (if code == 157 then w3_69 else default) else (if code == 161 then w3_71 else default)))) else (if code < 165 then (if code < 163 then (if code == 162 then w3_72 else default) else (if code < 164 then (if code == 163 then w3_73 else default) else (if code == 164 then w3_74 else default))) else (if code < 166 then (if code == 165 then w3_75 else default) else (if code < 167 then (if code == 166 then w3_76 else default) else (if code == 167 then w3_77 else default)))))

private def w3b5 (code : Nat) : Weights :=
  if code < 190 then (if code < 180 then (if code < 174 then (if code < 172 then (if code == 171 then w3_78 else default) else (if code < 173 then (if code == 172 then w3_79 else default) else (if code == 173 then w3_80 else default))) else (if code < 175 then (if code == 174 then w3_81 else default) else (if code < 176 then (if code == 175 then w3_82 else default) else (if code == 176 then w3_83 else default)))) else (if code < 183 then (if code < 181 then (if code == 180 then w3_84 else default) else (if code < 182 then (if code == 181 then w3_85 else default) else (if code == 182 then w3_86 else default))) else (if code < 184 then (if code == 183 then w3_87 else default) else (if code < 189 then (if code == 184 then w3_88 else default) else (if code == 189 then w3_89 else default))))) else (if code < 199 then (if code < 196 then (if code < 191 then (if code == 190 then w3_90 else default) else (if code < 195 then (if code == 191 then w3_91 else default) else (if code == 195 then w3_92 else default))) else (if code < 197 then (if code == 196 then w3_93 else default) else (if code < 198 then (if code == 197 then w3_94 else default) else (if code == 198 then w3_95 else default)))) else (if code < 206 then (if code < 200 then (if code == 199 then w3_96 else default) else (if code < 204 then (if code == 200 then w3_97 else default) else (if code == 204 then w3_98 else default))) else (if code < 207 then (if code == 206 then w3_99 else default) else (if code < 208 then (if code == 207 then w3_100 else default) else (if code == 208 then w3_101 else default)))))

private def w3b6 (code : Nat) : Weights :=
  if code < 237 then (if code < 219 then (if code < 215 then (if code < 213 then (if code == 209 then w3_102 else default) else (if code < 214 then (if code == 213 then w3_103 else default) else (if code == 214 then w3_104 else default))) else (if code < 216 then (if code == 215 then w3_105 else default) else (if code < 217 then (if code == 216 then w3_39 else default) else (if code == 217 then w3_42 else default)))) else (if code < 223 then (if code < 220 then (if code == 219 then w3_40 else default) else (if code < 222 then (if code == 220 then w3_43 else default) else (if code == 222 then w3_41 else default))) else (if code < 234 then (if code == 223 then w3_44 else default) else (if code < 235 then (if code == 234 then w3_45 else default) else (if code == 235 then w3_48 else default))))) else (if code < 246 then (if code < 241 then (if code < 238 then (if code == 237 then w3_46 else default) else (if code < 240 then (if code == 238 then w3_49 else default) else (if code == 240 then w3_47 else default))) else (if code < 243 then (if code == 241 then w3_50 else default) else (if code < 244 then (if code == 243 then w3_72 else default) else (if code == 244 then w3_75 else default)))) else (if code < 250 then (if code < 247 then (if code == 246 then w3_73 else default) else (if code < 249 then (if code == 247 then w3_76 else default) else (if code == 249 then w3_74 else default))) else (if code < 252 then (if code == 250 then w3_77 else default) else (if code < 253 then (if code == 252 then w3_84 else default) else (if code == 253 then w3_87 else default)))))

private def w3b7 (code : Nat) : Weights :=
  if code < 274 then (if code < 265 then (if code < 261 then (if code < 256 then (if code == 255 then w3_85 else default) else (if code < 258 then (if code == 256 then w3_88 else default) else (if code == 258 then w3_86 else default))) else (if code < 262 then (if code == 261 then w3_78 else default) else (if code < 264 then (if code == 262 then w3_81 else default) else (if code == 264 then w3_79 else default)))) else (if code < 270 then (if code < 267 then (if code == 265 then w3_82 else default) else (if code < 268 then (if code == 267 then w3_80 else default) else (if code == 268 then w3_83 else default))) else (if code < 271 then (if code == 270 then w3_106 else default) else (if code < 273 then (if code == 271 then w3_107 else default) else (if code == 273 then w3_107 else default))))) else (if code < 289 then (if code < 282 then (if code < 279 then (if code == 274 then w3_108 else default) else (if code < 280 then (if code == 279 then w3_109 else default) else (if code == 280 then w3_110 else default))) else (if code < 283 then (if code == 282 then w3_111 else default) else (if code < 288 then (if code == 283 then w3_112 else default) else (if code == 288 then w3_109 else default)))) else (if code < 297 then (if code < 291 then (if code == 289 then w3_111 else default) else (if code < 292 then (if code == 291 then w3_110 else default) else (if code == 292 then w3_112 else default))) else (if code < 298 then (if code == 297 then w3_113 else default) else (if code < 303 then (if code == 298 then w3_114 else default) else (if code == 303 then w3_115 else default)))))

private def w3b8 (code : Nat) : Weights :=
  if code < 330 then (if code < 321 then (if code < 312 then (if code < 306 then (if code == 304 then w3_116 else default) else (if code < 307 then (if code == 306 then w3_117 else default) else (if code == 307 then w3_118 else default))) else (if code < 315 then (if code == 312 then w3_119 else default) else (if code < 316 then (if code == 315 then w3_120 else default) else (if code == 316 then w3_121 else default)))) else (if code < 326 then (if code < 322 then (if code == 321 then w3_122 else default) else (if code < 324 then (if code == 322 then w3_123 else default) else (if code == 324 then w3_51 else default))) else (if code < 327 then (if code == 326 then w3_54 else default) else (if code < 329 then (if code == 327 then w3_52 else default) else (if code == 329 then w3_55 else default))))) else (if code < 339 then (if code < 335 then (if code < 332 then (if code == 330 then w3_53 else default) else (if code < 333 then (if code == 332 then w3_56 else default) else (if code == 333 then w3_57 else default))) else (if code < 336 then (if code == 335 then w3_60 else default) else (if code < 338 then (if code == 336 then w3_58 else default) else (if code == 338 then w3_61 else default)))) else (if code < 353 then (if code < 341 then (if code == 339 then w3_59 else default) else (if code < 351 then (if code == 341 then w3_62 else default) else (if code == 351 then w3_89 else default))) else (if code < 354 then (if code == 353 then w3_92 else default) else (if code < 356 then (if code == 354 then w3_90 else default) else (if code == 356 then w3_93 else default)))))

private def w3b9 (code : Nat) : Weights :=
  if code < 377 then (if code < 366 then (if code < 362 then (if code < 359 then (if code == 357 then w3_91 else default) else (if code < 360 then (if code == 359 then w3_94 else default) else (if code == 360 then w3_100 else default))) else (if code < 363 then (if code == 362 then w3_103 else default) else (if code < 365 then (if code == 363 then w3_101 else default) else (if code == 365 then w3_104 else default)))) else (if code < 371 then (if code < 368 then (if code == 366 then w3_102 else default) else (if code < 369 then (if code == 368 then w3_105 else default) else (if code == 369 then w3_95 else default))) else (if code < 372 then (if code == 371 then w3_98 else default) else (if code < 375 then (if code == 372 then w3_96 else default) else (if code == 375 then w3_97 else default))))) else (if code < 389 then (if code < 381 then (if code < 378 then (if code == 377 then w3_99 else default) else (if code < 380 then (if code == 378 then w3_113 else default) else (if code == 380 then w3_115 else default))) else (if code < 383 then (if code == 381 then w3_114 else default) else (if code < 387 then (if code == 383 then w3_116 else default) else (if code == 387 then w3_120 else default)))) else (if code < 396 then (if code < 390 then (if code == 389 then w3_122 else default) else (if code < 392 then (if code == 390 then w3_121 else default) else (if code == 392 then w3_123 else default))) else (if code < 398 then (if code == 396 then w3_117 else default) else (if code < 399 then (if code == 398 then w3_119 else default) else (if code == 399 then w3_118 else default)))))

private def w3b10 (code : Nat) : Weights :=
  if code < 432 then (if code < 420 then (if code < 413 then (if code < 407 then (if code == 405 then w3_124 else default) else (if code < 411 then (if code == 407 then w3_125 else default) else (if code == 411 then w3_125 else default))) else (if code < 414 then (if code == 413 then w3_126 else default) else (if code < 416 then (if code == 414 then w3_127 else default) else (if code == 416 then w3_128 else default)))) else (if code < 425 then (if code < 422 then (if code == 420 then w3_129 else default) else (if code < 423 then (if code == 422 then w3_130 else default) else (if code == 423 then w3_127 else default))) else (if code < 429 then (if code == 425 then w3_129 else default) else (if code < 431 then (if code == 429 then w3_128 else default) else (if code == 431 then w3_130 else default))))) else (if code < 441 then (if code < 438 then (if code < 434 then (if code == 432 then w3_131 else default) else (if code < 437 then (if code == 434 then w3_132 else default) else (if code == 437 then w3_133 else default))) else (if code < 439 then (if code == 438 then w3_132 else default) else (if code < 440 then (if code == 439 then w3_133 else default) else (if code == 440 then w3_134 else default)))) else (if code < 444 then (if code < 442 then (if code == 441 then w3_135 else default) else (if code < 443 then (if code == 442 then w3_136 else default) else (if code == 443 then w3_137 else default))) else (if code < 445 then (if code == 444 then w3_138 else default) else (if code < 446 then (if code == 445 then w3_139 else default) else (if code == 446 then w3_140 else default)))))

private def w3b11 (code : Nat) : Weights :=
  if code < 461 then (if code < 454 then (if code < 451 then (if code < 449 then (if code == 447 then w3_141 else default) else (if code < 450 then (if code == 449 then w3_142 else default) else (if code == 450 then w3_135 else default))) else (if code < 452 then (if code == 451 then w3_138 else default) else (if code < 453 then (if code == 452 then w3_141 else default) else (if code == 453 then w3_136 else default)))) else (if code < 458 then (if code < 456 then (if code == 454 then w3_139 else default) else (if code < 457 then (if code == 456 then w3_137 else default) else (if code == 457 then w3_140 else default))) else (if code < 459 then (if code == 458 then w3_142 else default) else (if code < 460 then (if code == 459 then w3_143 else default) else (if code == 460 then w3_144 else default))))) else (if code < 469 then (if code < 466 then (if code < 464 then (if code == 461 then w3_145 else default) else (if code < 465 then (if code == 464 then w3_146 else default) else (if code == 465 then w3_147 else default))) else (if code < 467 then (if code == 466 then w3_148 else default) else (if code < 468 then (if code == 467 then w3_149 else default) else (if code == 468 then w3_150 else default)))) else (if code < 474 then (if code < 470 then (if code == 469 then w3_151 else default) else (if code < 473 then (if code == 470 then w3_152 else default) else (if code == 473 then w3_153 else default))) else (if code < 476 then (if code == 474 then w3_154 else default) else (if code < 477 then (if code == 476 then w3_155 else default) else (if code == 477 then w3_156 else default)))))

private def w3b12 (code : Nat) : Weights :=
  if code < 493 then (if code < 487 then (if code < 484 then (if code < 479 then (if code == 478 then w3_157 else default) else (if code < 483 then (if code == 479 then w3_158 else default) else (if code == 483 then w3_159 else default))) else (if code < 485 then (if code == 484 then w3_160 else default) else (if code < 486 then (if code == 485 then w3_161 else default) else (if code == 486 then w3_162 else default)))) else (if code < 490 then (if code < 488 then (if code == 487 then w3_163 else default) else (if code < 489 then (if code == 488 then w3_164 else default) else (if code == 489 then w3_165 else default))) else (if code < 491 then (if code == 490 then w3_166 else default) else (if code < 492 then (if code == 491 then w3_167 else default) else (if code == 492 then w3_168 else default))))) else (if code < 499 then (if code < 496 then (if code < 494 then (if code == 493 then w3_169 else default) else (if code < 495 then (if code == 494 then w3_170 else default) else (if code == 495 then w3_171 else default))) else (if code < 497 then (if code == 496 then w3_172 else default) else (if code < 498 then (if code == 497 then w3_173 else default) else (if code == 498 then w3_174 else default)))) else (if code < 503 then (if code < 500 then (if code == 499 then w3_175 else default) else (if code < 501 then (if code == 500 then w3_176 else default) else (if code == 501 then w3_177 else default))) else (if code < 513 then (if code == 503 then w3_178 else default) else (if code < 514 then (if code == 513 then w3_179 else default) else (if code == 514 then w3_180 else default)))))

private def w3b13 (code : Nat) : Weights :=
  if code < 537 then (if code < 521 then (if code < 518 then (if code < 516 then (if code == 515 then w3_181 else default) else (if code < 517 then (if code == 516 then w3_182 else default) else (if code == 517 then w3_183 else default))) else (if code < 519 then (if code == 518 then w3_184 else default) else (if code < 520 then (if code == 519 then w3_185 else default) else (if code == 520 then w3_186 else default)))) else (if code < 533 then (if code < 531 then (if code == 521 then w3_187 else default) else (if code < 532 then (if code == 531 then w3_188 else default) else (if code == 532 then w3_189 else default))) else (if code < 534 then (if code == 533 then w3_190 else default) else (if code < 535 then (if code == 534 then w3_191 else default) else (if code == 535 then w3_192 else default))))) else (if code < 545 then (if code < 540 then (if code < 538 then (if code == 537 then w3_193 else default) else (if code < 539 then (if code == 538 then w3_194 else default) else (if code == 539 then w3_195 else default))) else (if code < 542 then (if code == 540 then w3_143 else default) else (if code < 543 then (if code == 542 then w3_147 else default) else (if code == 543 then w3_144 else default)))) else (if code < 548 then (if code < 546 then (if code == 545 then w3_148 else default) else (if code < 547 then (if code == 546 then w3_145 else default) else (if code == 547 then w3_146 else default))) else (if code < 549 then (if code == 548 then w3_149 else default) else (if code < 551 then (if code == 549 then w3_156 else default) else (if code == 551 then w3_159 else default)))))

private def w3b14 (code : Nat) : Weights :=
  if code < 569 then (if code < 561 then (if code < 557 then (if code < 554 then (if code == 552 then w3_157 else default) else (if code < 555 then (if code == 554 then w3_160 else default) else (if code == 555 then w3_158 else default))) else (if code < 558 then (if code == 557 then w3_161 else default) else (if code < 560 then (if code == 558 then w3_150 else default) else (if code == 560 then w3_154 else default)))) else (if code < 566 then (if code < 564 then (if code == 561 then w3_151 else default) else (if code < 565 then (if code == 564 then w3_152 else default) else (if code == 565 then w3_153 else default))) else (if code < 567 then (if code == 566 then w3_155 else default) else (if code < 568 then (if code == 567 then w3_196 else default) else (if code == 568 then w3_197 else default))))) else (if code < 595 then (if code < 582 then (if code < 570 then (if code == 569 then w3_198 else default) else (if code < 573 then (if code == 570 then w3_197 else default) else (if code == 573 then w3_198 else default))) else (if code < 587 then (if code == 582 then w3_199 else default) else (if code < 594 then (if code == 587 then w3_199 else default) else (if code == 594 then w3_200 else default)))) else (if code < 598 then (if code < 596 then (if code == 595 then w3_201 else default) else (if code < 597 then (if code == 596 then w3_202 else default) else (if code == 597 then w3_203 else default))) else (if code < 600 then (if code == 598 then w3_204 else default) else (if code < 601 then (if code == 600 then w3_205 else default) else (if code == 601 then w3_206 else default)))))

private def w3b15 (code : Nat) : Weights :=
  if code < 618 then (if code < 611 then (if code < 606 then (if code < 603 then (if code == 602 then w3_207 else default) else (if code < 604 then (if code == 603 then w3_208 else default) else (if code == 604 then w3_209 else default))) else (if code < 607 then (if code == 606 then w3_210 else default) else (if code < 609 then (if code == 607 then w3_204 else default) else (if code == 609 then w3_211 else default)))) else (if code < 614 then (if code < 612 then (if code == 611 then w3_212 else default) else (if code < 613 then (if code == 612 then w3_213 else default) else (if code == 613 then w3_214 else default))) else (if code < 615 then (if code == 614 then w3_215 else default) else (if code < 616 then (if code == 615 then w3_216 else default) else (if code == 616 then w3_217 else default))))) else (if code < 628 then (if code < 622 then (if code < 620 then (if code == 618 then w3_218 else default) else (if code < 621 then (if code == 620 then w3_219 else default) else (if code == 621 then w3_220 else default))) else (if code < 623 then (if code == 622 then w3_221 else default) else (if code < 626 then (if code == 623 then w3_222 else default) else (if code == 626 then w3_223 else default)))) else (if code < 631 then (if code < 629 then (if code == 628 then w3_224 else default) else (if code < 630 then (if code == 629 then w3_225 else default) else (if code == 630 then w3_226 else default))) else (if code < 632 then (if code == 631 then w3_227 else default) else (if code < 633 then (if code == 632 then w3_228 else default) else (if code == 633 then w3_229 else default)))))

private def w3b16 (code : Nat) : Weights :=
  if code < 648 then (if code < 641 then (if code < 638 then (if code < 635 then (if code == 634 then w3_230 else default) else (if code < 636 then (if code == 635 then w3_231 else default) else (if code == 636 then w3_232 else default))) else (if code < 639 then (if code == 638 then w3_233 else default) else (if code < 640 then (if code == 639 then w3_234 else default) else (if code == 640 then w3_235 else default)))) else (if code < 645 then (if code < 642 then (if code == 641 then w3_236 else default) else (if code < 643 then (if code == 642 then w3_237 else default) else (if code == 643 then w3_238 else default))) else (if code < 646 then (if code == 645 then w3_239 else default) else (if code < 647 then (if code == 646 then w3_240 else default) else (if code == 647 then w3_241 else default))))) else (if code < 654 then (if code < 651 then (if code < 649 then (if code == 648 then w3_162 else default) else (if code < 650 then (if code == 649 then w3_165 else default) else (if code == 650 then w3_168 else default))) else (if code < 652 then (if code == 651 then w3_163 else default) else (if code < 653 then (if code == 652 then w3_166 else default) else (if code == 653 then w3_169 else default)))) else (if code < 666 then (if code < 655 then (if code == 654 then w3_164 else default) else (if code < 656 then (if code == 655 then w3_167 else default) else (if code == 656 then w3_170 else default))) else (if code < 667 then (if code == 666 then w3_171 else default) else (if code < 668 then (if code == 667 then w3_174 else default) else (if code == 668 then w3_177 else default)))))

private def w3b17 (code : Nat) : Weights :=
  if code < 683 then (if code < 676 then (if code < 673 then (if code < 670 then (if code == 669 then w3_172 else default) else (if code < 672 then (if code == 670 then w3_175 else default) else (if code == 672 then w3_173 else default))) else (if code < 674 then (if code == 673 then w3_176 else default) else (if code < 675 then (if code == 674 then w3_178 else default) else (if code == 675 then w3_200 else default)))) else (if code < 679 then (if code < 677 then (if code == 676 then w3_203 else default) else (if code < 678 then (if code == 677 then w3_205 else default) else (if code == 678 then w3_201 else default))) else (if code < 680 then (if code == 679 then w3_204 else default) else (if code < 681 then (if code == 680 then w3_206 else default) else (if code == 681 then w3_202 else default))))) else (if code < 690 then (if code < 686 then (if code < 684 then (if code == 683 then w3_207 else default) else (if code < 685 then (if code == 684 then w3_213 else default) else (if code == 685 then w3_216 else default))) else (if code < 687 then (if code == 686 then w3_218 else default) else (if code < 688 then (if code == 687 then w3_214 else default) else (if code == 688 then w3_217 else default)))) else (if code < 694 then (if code < 692 then (if code == 690 then w3_215 else default) else (if code < 693 then (if code == 692 then w3_219 else default) else (if code == 693 then w3_208 else default))) else (if code < 695 then (if code == 694 then w3_210 else default) else (if code < 696 then (if code == 695 then w3_211 else default) else (if code == 696 then w3_209 else default)))))

private def w3b18 (code : Nat) : Weights :=
  if code < 713 then (if code < 707 then (if code < 703 then (if code < 701 then (if code == 697 then w3_204 else default) else (if code < 702 then (if code == 701 then w3_212 else default) else (if code == 702 then w3_242 else default))) else (if code < 704 then (if code == 703 then w3_243 else default) else (if code < 705 then (if code == 704 then w3_244 else default) else (if code == 705 then w3_243 else default)))) else (if code < 710 then (if code < 708 then (if code == 707 then w3_245 else default) else (if code < 709 then (if code == 708 then w3_244 else default) else (if code == 709 then w3_245 else default))) else (if code < 711 then (if code == 710 then w3_246 else default) else (if code < 712 then (if code == 711 then w3_247 else default) else (if code == 712 then w3_248 else default))))) else (if code < 720 then (if code < 716 then (if code < 714 then (if code == 713 then w3_249 else default) else (if code < 715 then (if code == 714 then w3_250 else default) else (if code == 715 then w3_251 else default))) else (if code < 717 then (if code == 716 then w3_252 else default) else (if code < 719 then (if code == 717 then w3_253 else default) else (if code == 719 then w3_254 else default)))) else (if code < 723 then (if code < 721 then (if code == 720 then w3_247 else default) else (if code < 722 then (if code == 721 then w3_250 else default) else (if code == 722 then w3_253 else default))) else (if code < 724 then (if code == 723 then w3_248 else default) else (if code < 726 then (if code == 724 then w3_251 else default) else (if code == 726 then w3_249 else default)))))

private def w3b19 (code : Nat) : Weights :=
  if code < 739 then (if code < 733 then (if code < 730 then (if code < 728 then (if code == 727 then w3_252 else default) else (if code < 729 then (if code == 728 then w3_254 else default) else (if code == 729 then w3_255 else default))) else (if code < 731 then (if code == 730 then w3_256 else default) else (if code < 732 then (if code == 731 then w3_257 else default) else (if code == 732 then w3_258 else default)))) else (if code < 736 then (if code < 734 then (if code == 733 then w3_259 else default) else (if code < 735 then (if code == 734 then w3_260 else default) else (if code == 735 then w3_261 else default))) else (if code < 737 then (if code == 736 then w3_262 else default) else (if code < 738 then (if code == 737 then w3_263 else default) else (if code == 738 then w3_264 else default))))) else (if code < 746 then (if code < 742 then (if code < 740 then (if code == 739 then w3_265 else default) else (if code < 741 then (if code == 740 then w3_266 else default) else (if code == 741 then w3_267 else default))) else (if code < 743 then (if code == 742 then w3_268 else default) else (if code < 744 then (if code == 743 then w3_269 else default) else (if code == 744 then w3_270 else default)))) else (if code < 749 then (if code < 747 then (if code == 746 then w3_271 else default) else (if code < 748 then (if code == 747 then w3_272 else default) else (if code == 748 then w3_273 else default))) else (if code < 750 then (if code == 749 then w3_274 else default) else (if code < 751 then (if code == 750 then w3_275 else default) else (if code == 751 then w3_276 else default)))))

private def w3b20 (code : Nat) : Weights :=
  if code < 765 then (if code < 759 then (if code < 756 then (if code < 754 then (if code == 753 then w3_277 else default) else (if code < 755 then (if code == 754 then w3_278 else default) else (if code == 755 then w3_279 else default))) else (if code < 757 then (if code == 756 then w3_179 else default) else (if code < 758 then (if code == 757 then w3_182 else default) else (if code == 758 then w3_185 else default)))) else (if code < 762 then (if code < 760 then (if code == 759 then w3_180 else default) else (if code < 761 then (if code == 760 then w3_183 else default) else (if code == 761 then w3_186 else default))) else (if code < 763 then (if code == 762 then w3_181 else default) else (if code < 764 then (if code == 763 then w3_184 else default) else (if code == 764 then w3_187 else default))))) else (if code < 771 then (if code < 768 then (if code < 766 then (if code == 765 then w3_188 else default) else (if code < 767 then (if code == 766 then w3_191 else default) else (if code == 767 then w3_193 else default))) else (if code < 769 then (if code == 768 then w3_189 else default) else (if code < 770 then (if code == 769 then w3_192 else default) else (if code == 770 then w3_194 else default)))) else (if code < 786 then (if code < 773 then (if code == 771 then w3_190 else default) else (if code < 783 then (if code == 773 then w3_195 else default) else (if code == 783 then w3_220 else default))) else (if code < 788 then (if code == 786 then w3_221 else default) else (if code < 789 then (if code == 788 then w3_224 else default) else (if code == 789 then w3_222 else default)))))

private def w3b21 (code : Nat) : Weights :=
  if code < 803 then (if code < 796 then (if code < 793 then (if code < 791 then (if code == 790 then w3_223 else default) else (if code < 792 then (if code == 791 then w3_225 else default) else (if code == 792 then w3_234 else default))) else (if code < 794 then (if code == 793 then w3_237 else default) else (if code < 795 then (if code == 794 then w3_239 else default) else (if code == 795 then w3_235 else default)))) else (if code < 800 then (if code < 797 then (if code == 796 then w3_238 else default) else (if code < 798 then (if code == 797 then w3_240 else default) else (if code == 798 then w3_236 else default))) else (if code < 801 then (if code == 800 then w3_241 else default) else (if code < 802 then (if code == 801 then w3_226 else default) else (if code == 802 then w3_229 else default))))) else (if code < 810 then (if code < 807 then (if code < 804 then (if code == 803 then w3_232 else default) else (if code < 805 then (if code == 804 then w3_227 else default) else (if code == 805 then w3_230 else default))) else (if code < 808 then (if code == 807 then w3_228 else default) else (if code < 809 then (if code == 808 then w3_231 else default) else (if code == 809 then w3_233 else default)))) else (if code < 813 then (if code < 811 then (if code == 810 then w3_255 else default) else (if code < 812 then (if code == 811 then w3_258 else default) else (if code == 812 then w3_261 else default))) else (if code < 814 then (if code == 813 then w3_256 else default) else (if code < 815 then (if code == 814 then w3_259 else default) else (if code == 815 then w3_262 else default)))))

private def w3b22 (code : Nat) : Weights :=
  if code < 829 then (if code < 822 then (if code < 819 then (if code < 817 then (if code == 816 then w3_257 else default) else (if code < 818 then (if code == 817 then w3_260 else default) else (if code == 818 then w3_263 else default))) else (if code < 820 then (if code == 819 then w3_272 else default) else (if code < 821 then (if code == 820 then w3_275 else default) else (if code == 821 then w3_277 else default)))) else (if code < 825 then (if code < 823 then (if code == 822 then w3_273 else default) else (if code < 824 then (if code == 823 then w3_276 else default) else (if code == 824 then w3_278 else default))) else (if code < 827 then (if code == 825 then w3_274 else default) else (if code < 828 then (if code == 827 then w3_279 else default) else (if code == 828 then w3_264 else default))))) else (if code < 836 then (if code < 832 then (if code < 830 then (if code == 829 then w3_267 else default) else (if code < 831 then (if code == 830 then w3_270 else default) else (if code == 831 then w3_265 else default))) else (if code < 834 then (if code == 832 then w3_268 else default) else (if code < 835 then (if code == 834 then w3_266 else default) else (if code == 835 then w3_269 else default)))) else (if code < 839 then (if code < 837 then (if code == 836 then w3_271 else default) else (if code < 838 then (if code == 837 then w3_280 else default) else (if code == 838 then w3_281 else default))) else (if code < 840 then (if code == 839 then w3_282 else default) else (if code < 841 then (if code == 840 then w3_281 else default) else (if code == 841 then w3_283 else default)))))

private def w3b23 (code : Nat) : Weights :=
  if code < 855 then (if code < 848 then (if code < 845 then (if code < 843 then (if code == 842 then w3_284 else default) else (if code < 844 then (if code == 843 then w3_282 else default) else (if code == 844 then w3_284 else default))) else (if code < 846 then (if code == 845 then w3_285 else default) else (if code < 847 then (if code == 846 then w3_286 else default) else (if code == 847 then w3_287 else default)))) else (if code < 851 then (if code < 849 then (if code == 848 then w3_288 else default) else (if code < 850 then (if code == 849 then w3_289 else default) else (if code == 850 then w3_290 else default))) else (if code < 852 then (if code == 851 then w3_291 else default) else (if code < 854 then (if code == 852 then w3_292 else default) else (if code == 854 then w3_293 else default))))) else (if code < 862 then (if code < 858 then (if code < 856 then (if code == 855 then w3_286 else default) else (if code < 857 then (if code == 856 then w3_289 else default) else (if code == 857 then w3_292 else default))) else (if code < 859 then (if code == 858 then w3_287 else default) else (if code < 861 then (if code == 859 then w3_290 else default) else (if code == 861 then w3_288 else default)))) else (if code < 870 then (if code < 863 then (if code == 862 then w3_291 else default) else (if code < 866 then (if code == 863 then w3_293 else default) else (if code == 866 then w3_294 else default))) else (if code < 872 then (if code == 870 then w3_294 else default) else (if code < 873 then (if code == 872 then w3_295 else default) else (if code == 873 then w3_296 else default)))))

private def w3b24 (code : Nat) : Weights :=
  if code < 899 then (if code < 890 then (if code < 882 then (if code < 879 then (if code == 875 then w3_297 else default) else (if code < 881 then (if code == 879 then w3_298 else default) else (if code == 881 then w3_299 else default))) else (if code < 884 then (if code == 882 then w3_296 else default) else (if code < 888 then (if code == 884 then w3_298 else default) else (if code == 888 then w3_297 else default)))) else (if code < 894 then (if code < 891 then (if code == 890 then w3_299 else default) else (if code < 893 then (if code == 891 then w3_300 else default) else (if code == 893 then w3_301 else default))) else (if code < 896 then (if code == 894 then w3_302 else default) else (if code < 897 then (if code == 896 then w3_303 else default) else (if code == 897 then w3_304 else default))))) else (if code < 918 then (if code < 906 then (if code < 902 then (if code == 899 then w3_305 else default) else (if code < 905 then (if code == 902 then w3_306 else default) else (if code == 905 then w3_307 else default))) else (if code < 908 then (if code == 906 then w3_308 else default) else (if code < 911 then (if code == 908 then w3_309 else default) else (if code == 911 then w3_310 else default)))) else (if code < 924 then (if code < 920 then (if code == 918 then w3_311 else default) else (if code < 923 then (if code == 920 then w3_312 else default) else (if code == 923 then w3_313 else default))) else (if code < 926 then (if code == 924 then w3_314 else default) else (if code < 929 then (if code == 926 then w3_315 else default) else (if code == 929 then w3_316 else default)))))

private def w3b25 (code : Nat) : Weights :=
  if code < 971 then (if code < 950 then (if code < 945 then (if code < 933 then (if code == 932 then w3_317 else default) else (if code < 935 then (if code == 933 then w3_318 else default) else (if code == 935 then w3_319 else default))) else (if code < 947 then (if code == 945 then w3_320 else default) else (if code < 948 then (if code == 947 then w3_321 else default) else (if code == 948 then w3_322 else default)))) else (if code < 963 then (if code < 951 then (if code == 950 then w3_323 else default) else (if code < 953 then (if code == 951 then w3_324 else default) else (if code == 953 then w3_325 else default))) else (if code < 965 then (if code == 963 then w3_326 else default) else (if code < 969 then (if code == 965 then w3_327 else default) else (if code == 969 then w3_328 else default))))) else (if code < 980 then (if code < 974 then (if code < 972 then (if code == 971 then w3_329 else default) else (if code < 973 then (if code == 972 then w3_300 else default) else (if code == 973 then w3_302 else default))) else (if code < 978 then (if code == 974 then w3_304 else default) else (if code < 979 then (if code == 978 then w3_301 else default) else (if code == 979 then w3_303 else default)))) else (if code < 996 then (if code < 987 then (if code == 980 then w3_305 else default) else (if code < 992 then (if code == 987 then w3_310 else default) else (if code == 992 then w3_308 else default))) else (if code < 997 then (if code == 996 then w3_306 else default) else (if code < 998 then (if code == 997 then w3_307 else default) else (if code == 998 then w3_309 else default)))))

private def w3b26 (code : Nat) : Weights :=
  if code < 1030 then (if code < 1006 then (if code < 1002 then (if code < 1000 then (if code == 999 then w3_330 else default) else (if code < 1001 then (if code == 1000 then w3_331 else default) else (if code == 1001 then w3_332 else default))) else (if code < 1004 then (if code == 1002 then w3_331 else default) else (if code < 1005 then (if code == 1004 then w3_333 else default) else (if code == 1005 then w3_332 else default)))) else (if code < 1027 then (if code < 1007 then (if code == 1006 then w3_333 else default) else (if code < 1026 then (if code == 1007 then w3_334 else default) else (if code == 1026 then w3_335 else default))) else (if code < 1028 then (if code == 1027 then w3_336 else default) else (if code < 1029 then (if code == 1028 then w3_337 else default) else (if code == 1029 then w3_338 else default))))) else (if code < 1038 then (if code < 1034 then (if code < 1031 then (if code == 1030 then w3_339 else default) else (if code < 1033 then (if code == 1031 then w3_340 else default) else (if code == 1033 then w3_341 else default))) else (if code < 1036 then (if code == 1034 then w3_342 else default) else (if code < 1037 then (if code == 1036 then w3_343 else default) else (if code == 1037 then w3_344 else default)))) else (if code < 1041 then (if code < 1039 then (if code == 1038 then w3_345 else default) else (if code < 1040 then (if code == 1039 then w3_346 else default) else (if code == 1040 then w3_347 else default))) else (if code < 1043 then (if code == 1041 then w3_348 else default) else (if code < 1045 then (if code == 1043 then w3_349 else default) else (if code == 1045 then w3_350 else default)))))

private def w3b27 (code : Nat) : Weights :=
  if code < 1065 then (if code < 1056 then (if code < 1051 then (if code < 1047 then (if code == 1046 then w3_351 else default) else (if code < 1050 then (if code == 1047 then w3_352 else default) else (if code == 1050 then w3_353 else default))) else (if code < 1052 then (if code == 1051 then w3_354 else default) else (if code < 1053 then (if code == 1052 then w3_355 else default) else (if code == 1053 then w3_356 else default)))) else (if code < 1061 then (if code < 1057 then (if code == 1056 then w3_357 else default) else (if code < 1058 then (if code == 1057 then w3_358 else default) else (if code == 1058 then w3_359 else default))) else (if code < 1062 then (if code == 1061 then w3_360 else default) else (if code < 1064 then (if code == 1062 then w3_361 else default) else (if code == 1064 then w3_362 else default))))) else (if code < 1073 then (if code < 1068 then (if code < 1066 then (if code == 1065 then w3_363 else default) else (if code < 1067 then (if code == 1066 then w3_364 else default) else (if code == 1067 then w3_365 else default))) else (if code < 1070 then (if code == 1068 then w3_366 else default) else (if code < 1072 then (if code == 1070 then w3_367 else default) else (if code == 1072 then w3_368 else default)))) else (if code < 1080 then (if code < 1075 then (if code == 1073 then w3_369 else default) else (if code < 1079 then (if code == 1075 then w3_370 else default) else (if code == 1079 then w3_371 else default))) else (if code < 1082 then (if code == 1080 then w3_311 else default) else (if code < 1086 then (if code == 1082 then w3_314 else default) else (if code == 1086 then w3_312 else default)))))

private def w3b28 (code : Nat) : Weights :=
  if code < 1114 then (if code < 1107 then (if code < 1104 then (if code < 1088 then (if code == 1087 then w3_313 else default) else (if code < 1100 then (if code == 1088 then w3_315 else default) else (if code == 1100 then w3_318 else default))) else (if code < 1105 then (if code == 1104 then w3_316 else default) else (if code < 1106 then (if code == 1105 then w3_317 else default) else (if code == 1106 then w3_319 else default)))) else (if code < 1111 then (if code < 1108 then (if code == 1107 then w3_335 else default) else (if code < 1110 then (if code == 1108 then w3_338 else default) else (if code == 1110 then w3_336 else default))) else (if code < 1112 then (if code == 1111 then w3_339 else default) else (if code < 1113 then (if code == 1112 then w3_341 else default) else (if code == 1113 then w3_337 else default))))) else (if code < 1122 then (if code < 1118 then (if code < 1115 then (if code == 1114 then w3_340 else default) else (if code < 1117 then (if code == 1115 then w3_342 else default) else (if code == 1117 then w3_352 else default))) else (if code < 1119 then (if code == 1118 then w3_353 else default) else (if code < 1121 then (if code == 1119 then w3_350 else default) else (if code == 1121 then w3_354 else default)))) else (if code < 1127 then (if code < 1124 then (if code == 1122 then w3_351 else default) else (if code < 1126 then (if code == 1124 then w3_355 else default) else (if code == 1126 then w3_345 else default))) else (if code < 1128 then (if code == 1127 then w3_348 else default) else (if code < 1129 then (if code == 1128 then w3_343 else default) else (if code == 1129 then w3_346 else default)))))

private def w3b29 (code : Nat) : Weights :=
  if code < 1149 then (if code < 1141 then (if code < 1134 then (if code < 1132 then (if code == 1131 then w3_344 else default) else (if code < 1133 then (if code == 1132 then w3_347 else default) else (if code == 1133 then w3_349 else default))) else (if code < 1138 then (if code == 1134 then w3_372 else default) else (if code < 1139 then (if code == 1138 then w3_373 else default) else (if code == 1139 then w3_374 else default)))) else (if code < 1145 then (if code < 1143 then (if code == 1141 then w3_374 else default) else (if code < 1144 then (if code == 1143 then w3_375 else default) else (if code == 1144 then w3_376 else default))) else (if code < 1146 then (if code == 1145 then w3_377 else default) else (if code < 1147 then (if code == 1146 then w3_378 else default) else (if code == 1147 then w3_379 else default))))) else (if code < 1156 then (if code < 1153 then (if code < 1151 then (if code == 1149 then w3_380 else default) else (if code < 1152 then (if code == 1151 then w3_381 else default) else (if code == 1152 then w3_375 else default))) else (if code < 1154 then (if code == 1153 then w3_378 else default) else (if code < 1155 then (if code == 1154 then w3_380 else default) else (if code == 1155 then w3_376 else default)))) else (if code < 1161 then (if code < 1158 then (if code == 1156 then w3_379 else default) else (if code < 1160 then (if code == 1158 then w3_377 else default) else (if code == 1160 then w3_381 else default))) else (if code < 1162 then (if code == 1161 then w3_382 else default) else (if code < 1163 then (if code == 1162 then w3_383 else default) else (if code == 1163 then w3_384 else default)))))

private def w3b30 (code : Nat) : Weights :=
  if code < 1180 then (if code < 1173 then (if code < 1170 then (if code < 1166 then (if code == 1165 then w3_385 else default) else (if code < 1168 then (if code == 1166 then w3_386 else default) else (if code == 1168 then w3_387 else default))) else (if code < 1171 then (if code == 1170 then w3_388 else default) else (if code < 1172 then (if code == 1171 then w3_389 else default) else (if code == 1172 then w3_390 else default)))) else (if code < 1176 then (if code < 1174 then (if code == 1173 then w3_391 else default) else (if code < 1175 then (if code == 1174 then w3_392 else default) else (if code == 1175 then w3_393 else default))) else (if code < 1178 then (if code == 1176 then w3_394 else default) else (if code < 1179 then (if code == 1178 then w3_395 else default) else (if code == 1179 then w3_396 else default))))) else (if code < 1188 then (if code < 1183 then (if code < 1181 then (if code == 1180 then w3_397 else default) else (if code < 1182 then (if code == 1181 then w3_398 else default) else (if code == 1182 then w3_399 else default))) else (if code < 1185 then (if code == 1183 then w3_400 else default) else (if code < 1186 then (if code == 1185 then w3_401 else default) else (if code == 1186 then w3_402 else default)))) else (if code < 1194 then (if code < 1189 then (if code == 1188 then w3_320 else default) else (if code < 1190 then (if code == 1189 then w3_322 else default) else (if code == 1190 then w3_324 else default))) else (if code < 1195 then (if code == 1194 then w3_321 else default) else (if code < 1196 then (if code == 1195 then w3_323 else default) else (if code == 1196 then w3_325 else default)))))

private def w3b31 (code : Nat) : Weights :=
  if code < 1232 then (if code < 1219 then (if code < 1205 then (if code < 1199 then (if code == 1197 then w3_326 else default) else (if code < 1203 then (if code == 1199 then w3_328 else default) else (if code == 1203 then w3_327 else default))) else (if code < 1215 then (if code == 1205 then w3_329 else default) else (if code < 1216 then (if code == 1215 then w3_356 else default) else (if code == 1216 then w3_357 else default)))) else (if code < 1227 then (if code < 1222 then (if code == 1219 then w3_358 else default) else (if code < 1223 then (if code == 1222 then w3_359 else default) else (if code == 1223 then w3_360 else default))) else (if code < 1228 then (if code == 1227 then w3_368 else default) else (if code < 1230 then (if code == 1228 then w3_370 else default) else (if code == 1230 then w3_369 else default))))) else (if code < 1240 then (if code < 1235 then (if code < 1233 then (if code == 1232 then w3_371 else default) else (if code < 1234 then (if code == 1233 then w3_361 else default) else (if code == 1234 then w3_363 else default))) else (if code < 1237 then (if code == 1235 then w3_366 else default) else (if code < 1239 then (if code == 1237 then w3_364 else default) else (if code == 1239 then w3_362 else default)))) else (if code < 1245 then (if code < 1241 then (if code == 1240 then w3_365 else default) else (if code < 1242 then (if code == 1241 then w3_367 else default) else (if code == 1242 then w3_382 else default))) else (if code < 1246 then (if code == 1245 then w3_383 else default) else (if code < 1247 then (if code == 1246 then w3_385 else default) else (if code == 1247 then w3_387 else default)))))

private def w3b32 (code : Nat) : Weights :=
  if code < 1263 then (if code < 1255 then (if code < 1252 then (if code < 1249 then (if code == 1248 then w3_384 else default) else (if code < 1251 then (if code == 1249 then w3_386 else default) else (if code == 1251 then w3_396 else default))) else (if code < 1253 then (if code == 1252 then w3_399 else default) else (if code < 1254 then (if code == 1253 then w3_401 else default) else (if code == 1254 then w3_397 else default)))) else (if code < 1260 then (if code < 1256 then (if code == 1255 then w3_400 else default) else (if code < 1257 then (if code == 1256 then w3_402 else default) else (if code == 1257 then w3_398 else default))) else (if code < 1261 then (if code == 1260 then w3_388 else default) else (if code < 1262 then (if code == 1261 then w3_391 else default) else (if code == 1262 then w3_394 else default))))) else (if code < 1270 then (if code < 1267 then (if code < 1264 then (if code == 1263 then w3_389 else default) else (if code < 1266 then (if code == 1264 then w3_392 else default) else (if code == 1266 then w3_390 else default))) else (if code < 1268 then (if code == 1267 then w3_393 else default) else (if code < 1269 then (if code == 1268 then w3_395 else default) else (if code == 1269 then w3_403 else default)))) else (if code < 1273 then (if code < 1271 then (if code == 1270 then w3_404 else default) else (if code < 1272 then (if code == 1271 then w3_405 else default) else (if code == 1272 then w3_404 else default))) else (if code < 1274 then (if code == 1273 then w3_406 else default) else (if code < 1275 then (if code == 1274 then w3_407 else default) else (if code == 1275 then w3_405 else default)))))

private def w3b33 (code : Nat) : Weights :=
  if code < 1289 then (if code < 1282 then (if code < 1279 then (if code < 1277 then (if code == 1276 then w3_407 else default) else (if code < 1278 then (if code == 1277 then w3_408 else default) else (if code == 1278 then w3_409 else default))) else (if code < 1280 then (if code == 1279 then w3_410 else default) else (if code < 1281 then (if code == 1280 then w3_411 else default) else (if code == 1281 then w3_412 else default)))) else (if code < 1286 then (if code < 1283 then (if code == 1282 then w3_413 else default) else (if code < 1284 then (if code == 1283 then w3_414 else default) else (if code == 1284 then w3_415 else default))) else (if code < 1287 then (if code == 1286 then w3_416 else default) else (if code < 1288 then (if code == 1287 then w3_409 else default) else (if code == 1288 then w3_412 else default))))) else (if code < 1296 then (if code < 1293 then (if code < 1290 then (if code == 1289 then w3_415 else default) else (if code < 1291 then (if code == 1290 then w3_410 else default) else (if code == 1291 then w3_413 else default))) else (if code < 1294 then (if code == 1293 then w3_411 else default) else (if code < 1295 then (if code == 1294 then w3_414 else default) else (if code == 1295 then w3_416 else default)))) else (if code < 1309 then (if code < 1306 then (if code == 1296 then w3_417 else default) else (if code < 1308 then (if code == 1306 then w3_418 else default) else (if code == 1308 then w3_419 else default))) else (if code < 1315 then (if code == 1309 then w3_420 else default) else (if code < 1317 then (if code == 1315 then w3_419 else default) else (if code == 1317 then w3_418 else default)))))

private def w3b34 (code : Nat) : Weights :=
  if code < 1348 then (if code < 1338 then (if code < 1329 then (if code < 1324 then (if code == 1318 then w3_420 else default) else (if code < 1327 then (if code == 1324 then w3_421 else default) else (if code == 1327 then w3_422 else default))) else (if code < 1330 then (if code == 1329 then w3_423 else default) else (if code < 1332 then (if code == 1330 then w3_424 else default) else (if code == 1332 then w3_425 else default)))) else (if code < 1344 then (if code < 1341 then (if code == 1338 then w3_426 else default) else (if code < 1342 then (if code == 1341 then w3_427 else default) else (if code == 1342 then w3_428 else default))) else (if code < 1345 then (if code == 1344 then w3_429 else default) else (if code < 1347 then (if code == 1345 then w3_430 else default) else (if code == 1347 then w3_431 else default))))) else (if code < 1359 then (if code < 1354 then (if code < 1350 then (if code == 1348 then w3_432 else default) else (if code < 1351 then (if code == 1350 then w3_433 else default) else (if code == 1351 then w3_434 else default))) else (if code < 1356 then (if code == 1354 then w3_435 else default) else (if code < 1357 then (if code == 1356 then w3_436 else default) else (if code == 1357 then w3_437 else default)))) else (if code < 1378 then (if code < 1365 then (if code == 1359 then w3_438 else default) else (if code < 1377 then (if code == 1365 then w3_439 else default) else (if code == 1377 then w3_440 else default))) else (if code < 1380 then (if code == 1378 then w3_441 else default) else (if code < 1381 then (if code == 1380 then w3_442 else default) else (if code == 1381 then w3_443 else default)))))

private def w3b35 (code : Nat) : Weights :=
  if code < 1413 then (if code < 1401 then (if code < 1396 then (if code < 1384 then (if code == 1383 then w3_444 else default) else (if code < 1395 then (if code == 1384 then w3_445 else default) else (if code == 1395 then w3_446 else default))) else (if code < 1398 then (if code == 1396 then w3_447 else default) else (if code < 1399 then (if code == 1398 then w3_448 else default) else (if code == 1399 then w3_449 else default)))) else (if code < 1407 then (if code < 1402 then (if code == 1401 then w3_450 else default) else (if code < 1406 then (if code == 1402 then w3_451 else default) else (if code == 1406 then w3_423 else default))) else (if code < 1408 then (if code == 1407 then w3_421 else default) else (if code < 1409 then (if code == 1408 then w3_422 else default) else (if code == 1409 then w3_424 else default))))) else (if code < 1422 then (if code < 1416 then (if code < 1414 then (if code == 1413 then w3_427 else default) else (if code < 1415 then (if code == 1414 then w3_429 else default) else (if code == 1415 then w3_431 else default))) else (if code < 1417 then (if code == 1416 then w3_428 else default) else (if code < 1418 then (if code == 1417 then w3_430 else default) else (if code == 1418 then w3_432 else default)))) else (if code < 1436 then (if code < 1424 then (if code == 1422 then w3_425 else default) else (if code < 1431 then (if code == 1424 then w3_426 else default) else (if code == 1431 then w3_452 else default))) else (if code < 1438 then (if code == 1436 then w3_453 else default) else (if code < 1439 then (if code == 1438 then w3_453 else default) else (if code == 1439 then w3_454 else default)))))

private def w3b36 (code : Nat) : Weights :=
  if code < 1471 then (if code < 1464 then (if code < 1460 then (if code < 1457 then (if code == 1448 then w3_455 else default) else (if code < 1458 then (if code == 1457 then w3_455 else default) else (if code == 1458 then w3_456 else default))) else (if code < 1461 then (if code == 1460 then w3_457 else default) else (if code < 1462 then (if code == 1461 then w3_458 else default) else (if code == 1462 then w3_459 else default)))) else (if code < 1467 then (if code < 1465 then (if code == 1464 then w3_460 else default) else (if code < 1466 then (if code == 1465 then w3_461 else default) else (if code == 1466 then w3_462 else default))) else (if code < 1468 then (if code == 1467 then w3_463 else default) else (if code < 1469 then (if code == 1468 then w3_464 else default) else (if code == 1469 then w3_465 else default))))) else (if code < 1489 then (if code < 1484 then (if code < 1473 then (if code == 1471 then w3_466 else default) else (if code < 1483 then (if code == 1473 then w3_467 else default) else (if code == 1483 then w3_468 else default))) else (if code < 1485 then (if code == 1484 then w3_469 else default) else (if code < 1487 then (if code == 1485 then w3_470 else default) else (if code == 1487 then w3_471 else default)))) else (if code < 1493 then (if code < 1490 then (if code == 1489 then w3_472 else default) else (if code < 1491 then (if code == 1490 then w3_473 else default) else (if code == 1491 then w3_474 else default))) else (if code < 1494 then (if code == 1493 then w3_475 else default) else (if code < 1495 then (if code == 1494 then w3_476 else default) else (if code == 1495 then w3_477 else default)))))

private def w3b37 (code : Nat) : Weights :=
  if code < 1512 then (if code < 1505 then (if code < 1499 then (if code < 1497 then (if code == 1496 then w3_478 else default) else (if code < 1498 then (if code == 1497 then w3_479 else default) else (if code == 1498 then w3_480 else default))) else (if code < 1502 then (if code == 1499 then w3_481 else default) else (if code < 1504 then (if code == 1502 then w3_482 else default) else (if code == 1504 then w3_483 else default)))) else (if code < 1509 then (if code < 1506 then (if code == 1505 then w3_484 else default) else (if code < 1507 then (if code == 1506 then w3_485 else default) else (if code == 1507 then w3_486 else default))) else (if code < 1510 then (if code == 1509 then w3_487 else default) else (if code < 1511 then (if code == 1510 then w3_488 else default) else (if code == 1511 then w3_489 else default))))) else (if code < 1532 then (if code < 1516 then (if code < 1514 then (if code == 1512 then w3_433 else default) else (if code < 1515 then (if code == 1514 then w3_436 else default) else (if code == 1515 then w3_434 else default))) else (if code < 1517 then (if code == 1516 then w3_435 else default) else (if code < 1530 then (if code == 1517 then w3_437 else default) else (if code == 1530 then w3_438 else default)))) else (if code < 1541 then (if code < 1539 then (if code == 1532 then w3_439 else default) else (if code < 1540 then (if code == 1539 then w3_456 else default) else (if code == 1540 then w3_458 else default))) else (if code < 1543 then (if code == 1541 then w3_460 else default) else (if code < 1544 then (if code == 1543 then w3_459 else default) else (if code == 1544 then w3_461 else default)))))

private def w3b38 (code : Nat) : Weights :=
  if code < 1574 then (if code < 1560 then (if code < 1556 then (if code < 1547 then (if code == 1545 then w3_457 else default) else (if code < 1553 then (if code == 1547 then w3_462 else default) else (if code == 1553 then w3_468 else default))) else (if code < 1557 then (if code == 1556 then w3_469 else default) else (if code < 1559 then (if code == 1557 then w3_463 else default) else (if code == 1559 then w3_467 else default)))) else (if code < 1566 then (if code < 1561 then (if code == 1560 then w3_464 else default) else (if code < 1563 then (if code == 1561 then w3_466 else default) else (if code == 1563 then w3_465 else default))) else (if code < 1571 then (if code == 1566 then w3_490 else default) else (if code < 1573 then (if code == 1571 then w3_491 else default) else (if code == 1573 then w3_491 else default))))) else (if code < 1584 then (if code < 1580 then (if code < 1575 then (if code == 1574 then w3_492 else default) else (if code < 1577 then (if code == 1575 then w3_493 else default) else (if code == 1577 then w3_494 else default))) else (if code < 1581 then (if code == 1580 then w3_495 else default) else (if code < 1583 then (if code == 1581 then w3_496 else default) else (if code == 1583 then w3_497 else default)))) else (if code < 1591 then (if code < 1586 then (if code == 1584 then w3_493 else default) else (if code < 1590 then (if code == 1586 then w3_496 else default) else (if code == 1590 then w3_494 else default))) else (if code < 1592 then (if code == 1591 then w3_495 else default) else (if code < 1593 then (if code == 1592 then w3_497 else default) else (if code == 1593 then w3_498 else default)))))

private def w3b39 (code : Nat) : Weights :=
  if code < 1619 then (if code < 1606 then (if code < 1602 then (if code < 1598 then (if code == 1596 then w3_499 else default) else (if code < 1600 then (if code == 1598 then w3_500 else default) else (if code == 1600 then w3_501 else default))) else (if code < 1603 then (if code == 1602 then w3_502 else default) else (if code < 1604 then (if code == 1603 then w3_503 else default) else (if code == 1604 then w3_504 else default)))) else (if code < 1610 then (if code < 1607 then (if code == 1606 then w3_505 else default) else (if code < 1608 then (if code == 1607 then w3_506 else default) else (if code == 1608 then w3_507 else default))) else (if code < 1611 then (if code == 1610 then w3_508 else default) else (if code < 1612 then (if code == 1611 then w3_509 else default) else (if code == 1612 then w3_510 else default))))) else (if code < 1625 then (if code < 1622 then (if code < 1620 then (if code == 1619 then w3_511 else default) else (if code < 1621 then (if code == 1620 then w3_440 else default) else (if code == 1621 then w3_442 else default))) else (if code < 1623 then (if code == 1622 then w3_444 else default) else (if code < 1624 then (if code == 1623 then w3_441 else default) else (if code == 1624 then w3_443 else default)))) else (if code < 1631 then (if code < 1629 then (if code == 1625 then w3_445 else default) else (if code < 1630 then (if code == 1629 then w3_446 else default) else (if code == 1630 then w3_448 else default))) else (if code < 1632 then (if code == 1631 then w3_450 else default) else (if code < 1633 then (if code == 1632 then w3_447 else default) else (if code == 1633 then w3_449 else default)))))

private def w3b40 (code : Nat) : Weights :=
  if code < 1662 then (if code < 1655 then (if code < 1651 then (if code < 1647 then (if code == 1634 then w3_451 else default) else (if code < 1649 then (if code == 1647 then w3_470 else default) else (if code == 1649 then w3_474 else default))) else (if code < 1653 then (if code == 1651 then w3_472 else default) else (if code < 1654 then (if code == 1653 then w3_471 else default) else (if code == 1654 then w3_473 else default)))) else (if code < 1659 then (if code < 1657 then (if code == 1655 then w3_475 else default) else (if code < 1658 then (if code == 1657 then w3_485 else default) else (if code == 1658 then w3_487 else default))) else (if code < 1660 then (if code == 1659 then w3_483 else default) else (if code < 1661 then (if code == 1660 then w3_486 else default) else (if code == 1661 then w3_488 else default))))) else (if code < 1671 then (if code < 1666 then (if code < 1664 then (if code == 1662 then w3_484 else default) else (if code < 1665 then (if code == 1664 then w3_489 else default) else (if code == 1665 then w3_476 else default))) else (if code < 1668 then (if code == 1666 then w3_479 else default) else (if code < 1669 then (if code == 1668 then w3_477 else default) else (if code == 1669 then w3_480 else default)))) else (if code < 1674 then (if code < 1672 then (if code == 1671 then w3_478 else default) else (if code < 1673 then (if code == 1672 then w3_481 else default) else (if code == 1673 then w3_482 else default))) else (if code < 1675 then (if code == 1674 then w3_498 else default) else (if code < 1679 then (if code == 1675 then w3_499 else default) else (if code == 1679 then w3_501 else default)))))

private def w3b41 (code : Nat) : Weights :=
  if code < 1706 then (if code < 1695 then (if code < 1691 then (if code < 1683 then (if code == 1681 then w3_500 else default) else (if code < 1686 then (if code == 1683 then w3_509 else default) else (if code == 1686 then w3_510 else default))) else (if code < 1692 then (if code == 1691 then w3_511 else default) else (if code < 1694 then (if code == 1692 then w3_502 else default) else (if code == 1694 then w3_507 else default)))) else (if code < 1699 then (if code < 1696 then (if code == 1695 then w3_503 else default) else (if code < 1698 then (if code == 1696 then w3_505 else default) else (if code == 1698 then w3_504 else default))) else (if code < 1700 then (if code == 1699 then w3_506 else default) else (if code < 1701 then (if code == 1700 then w3_508 else default) else (if code == 1701 then w3_512 else default))))) else (if code < 1713 then (if code < 1710 then (if code < 1708 then (if code == 1706 then w3_513 else default) else (if code < 1709 then (if code == 1708 then w3_513 else default) else (if code == 1709 then w3_514 else default))) else (if code < 1711 then (if code == 1710 then w3_515 else default) else (if code < 1712 then (if code == 1711 then w3_516 else default) else (if code == 1712 then w3_517 else default)))) else (if code < 1716 then (if code < 1714 then (if code == 1713 then w3_518 else default) else (if code < 1715 then (if code == 1714 then w3_519 else default) else (if code == 1715 then w3_520 else default))) else (if code < 1719 then (if code == 1716 then w3_521 else default) else (if code < 1720 then (if code == 1719 then w3_515 else default) else (if code == 1720 then w3_518 else default)))))

private def w3b42 (code : Nat) : Weights :=
  if code < 1723 then (if code < 1722 then (if code == 1721 then w3_521 else default) else (if code == 1722 then w3_516 else default)) else (if code < 1725 then (if code == 1723 then w3_519 else default) else (if code < 1726 then (if code == 1725 then w3_517 else default) else (if code == 1726 then w3_520 else default)))

private def lookup3 (code : Nat) : Weights :=
  if code < 790 then (if code < 405 then (if code < 171 then (if code < 53 then (if code < 26 then (w3b0 code) else (w3b1 code)) else (if code < 107 then (w3b2 code) else (if code < 134 then (w3b3 code) else (w3b4 code)))) else (if code < 255 then (if code < 209 then (w3b5 code) else (w3b6 code)) else (if code < 304 then (w3b7 code) else (if code < 357 then (w3b8 code) else (w3b9 code))))) else (if code < 602 then (if code < 478 then (if code < 447 then (w3b10 code) else (w3b11 code)) else (if code < 515 then (w3b12 code) else (if code < 552 then (w3b13 code) else (w3b14 code)))) else (if code < 697 then (if code < 634 then (w3b15 code) else (if code < 669 then (w3b16 code) else (w3b17 code))) else (if code < 727 then (w3b18 code) else (if code < 753 then (w3b19 code) else (w3b20 code)))))) else (if code < 1248 then (if code < 999 then (if code < 842 then (if code < 816 then (w3b21 code) else (w3b22 code)) else (if code < 875 then (w3b23 code) else (if code < 932 then (w3b24 code) else (w3b25 code)))) else (if code < 1131 then (if code < 1046 then (w3b26 code) else (if code < 1087 then (w3b27 code) else (w3b28 code))) else (if code < 1165 then (w3b29 code) else (if code < 1197 then (w3b30 code) else (w3b31 code))))) else (if code < 1496 then (if code < 1318 then (if code < 1276 then (w3b32 code) else (w3b33 code)) else (if code < 1383 then (w3b34 code) else (if code < 1448 then (w3b35 code) else (w3b36 code)))) else (if code < 1634 then (if code < 1545 then (w3b37 code) else (if code < 1596 then (w3b38 code) else (w3b39 code))) else (if code < 1681 then (w3b40 code) else (if code < 1721 then (w3b41 code) else (w3b42 code))))))

/-- Index a rooted triple by its three colours and three oriented pair states. -/
def weights (rho code : Nat) : Weights :=
  match rho with
  | 1 => lookup1 code
  | 2 => lookup2 code
  | 3 => lookup3 code
  | _ => default

end CH.CompromiseEleven.Flags
