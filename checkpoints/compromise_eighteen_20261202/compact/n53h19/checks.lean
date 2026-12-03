import checkpoints.compromise_eighteen_20261202.compact.n53h19.factors
import checkpoints.compromise_eighteen_20261202.compact.n53h19.p0
import checkpoints.compromise_eighteen_20261202.compact.n53h19.p1
import checkpoints.compromise_eighteen_20261202.compact.n53h19.p3
import checkpoints.compromise_eighteen_20261202.compact.n53h19.p5
import checkpoints.compromise_eighteen_20261202.compact.n53h19.p7
import checkpoints.compromise_eighteen_20261202.compact.n53h19.p15
import checkpoints.compromise_eighteen_20261202.compact.n53h19.p21
import checkpoints.compromise_eighteen_20261202.compact.n53h19.p23
import checkpoints.compromise_eighteen_20261202.compact.n53h19.p31
import checkpoints.compromise_eighteen_20261202.compact.n53h19.p63
import checkpoints.compromise_eighteen_20261202.compact.n53h19.p85
import checkpoints.compromise_eighteen_20261202.compact.n53h19.p87
import checkpoints.compromise_eighteen_20261202.compact.n53h19.p95
import checkpoints.compromise_eighteen_20261202.compact.n53h19.p127
import checkpoints.compromise_eighteen_20261202.compact.n53h19.p255

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace CH.CompromiseGeneric.Compact.n53_d18_h19_rpooled
open CH.CompromiseGeneric CH.CompromiseGeneric.PairMoment CH.CompromiseGeneric.BudgetTable

private theorem skip2 : FullFour.checkPalette value (admit shape) 2=true := by decide +kernel
private theorem skip4 : FullFour.checkPalette value (admit shape) 4=true := by decide +kernel
private theorem skip6 : FullFour.checkPalette value (admit shape) 6=true := by decide +kernel
private theorem skip8 : FullFour.checkPalette value (admit shape) 8=true := by decide +kernel
private theorem skip9 : FullFour.checkPalette value (admit shape) 9=true := by decide +kernel
private theorem skip10 : FullFour.checkPalette value (admit shape) 10=true := by decide +kernel
private theorem skip11 : FullFour.checkPalette value (admit shape) 11=true := by decide +kernel
private theorem skip12 : FullFour.checkPalette value (admit shape) 12=true := by decide +kernel
private theorem skip13 : FullFour.checkPalette value (admit shape) 13=true := by decide +kernel
private theorem skip14 : FullFour.checkPalette value (admit shape) 14=true := by decide +kernel
private theorem skip16 : FullFour.checkPalette value (admit shape) 16=true := by decide +kernel
private theorem skip17 : FullFour.checkPalette value (admit shape) 17=true := by decide +kernel
private theorem skip18 : FullFour.checkPalette value (admit shape) 18=true := by decide +kernel
private theorem skip19 : FullFour.checkPalette value (admit shape) 19=true := by decide +kernel
private theorem skip20 : FullFour.checkPalette value (admit shape) 20=true := by decide +kernel
private theorem skip22 : FullFour.checkPalette value (admit shape) 22=true := by decide +kernel
private theorem skip24 : FullFour.checkPalette value (admit shape) 24=true := by decide +kernel
private theorem skip25 : FullFour.checkPalette value (admit shape) 25=true := by decide +kernel
private theorem skip26 : FullFour.checkPalette value (admit shape) 26=true := by decide +kernel
private theorem skip27 : FullFour.checkPalette value (admit shape) 27=true := by decide +kernel
private theorem skip28 : FullFour.checkPalette value (admit shape) 28=true := by decide +kernel
private theorem skip29 : FullFour.checkPalette value (admit shape) 29=true := by decide +kernel
private theorem skip30 : FullFour.checkPalette value (admit shape) 30=true := by decide +kernel
private theorem skip32 : FullFour.checkPalette value (admit shape) 32=true := by decide +kernel
private theorem skip33 : FullFour.checkPalette value (admit shape) 33=true := by decide +kernel
private theorem skip34 : FullFour.checkPalette value (admit shape) 34=true := by decide +kernel
private theorem skip35 : FullFour.checkPalette value (admit shape) 35=true := by decide +kernel
private theorem skip36 : FullFour.checkPalette value (admit shape) 36=true := by decide +kernel
private theorem skip37 : FullFour.checkPalette value (admit shape) 37=true := by decide +kernel
private theorem skip38 : FullFour.checkPalette value (admit shape) 38=true := by decide +kernel
private theorem skip39 : FullFour.checkPalette value (admit shape) 39=true := by decide +kernel
private theorem skip40 : FullFour.checkPalette value (admit shape) 40=true := by decide +kernel
private theorem skip41 : FullFour.checkPalette value (admit shape) 41=true := by decide +kernel
private theorem skip42 : FullFour.checkPalette value (admit shape) 42=true := by decide +kernel
private theorem skip43 : FullFour.checkPalette value (admit shape) 43=true := by decide +kernel
private theorem skip44 : FullFour.checkPalette value (admit shape) 44=true := by decide +kernel
private theorem skip45 : FullFour.checkPalette value (admit shape) 45=true := by decide +kernel
private theorem skip46 : FullFour.checkPalette value (admit shape) 46=true := by decide +kernel
private theorem skip47 : FullFour.checkPalette value (admit shape) 47=true := by decide +kernel
private theorem skip48 : FullFour.checkPalette value (admit shape) 48=true := by decide +kernel
private theorem skip49 : FullFour.checkPalette value (admit shape) 49=true := by decide +kernel
private theorem skip50 : FullFour.checkPalette value (admit shape) 50=true := by decide +kernel
private theorem skip51 : FullFour.checkPalette value (admit shape) 51=true := by decide +kernel
private theorem skip52 : FullFour.checkPalette value (admit shape) 52=true := by decide +kernel
private theorem skip53 : FullFour.checkPalette value (admit shape) 53=true := by decide +kernel
private theorem skip54 : FullFour.checkPalette value (admit shape) 54=true := by decide +kernel
private theorem skip55 : FullFour.checkPalette value (admit shape) 55=true := by decide +kernel
private theorem skip56 : FullFour.checkPalette value (admit shape) 56=true := by decide +kernel
private theorem skip57 : FullFour.checkPalette value (admit shape) 57=true := by decide +kernel
private theorem skip58 : FullFour.checkPalette value (admit shape) 58=true := by decide +kernel
private theorem skip59 : FullFour.checkPalette value (admit shape) 59=true := by decide +kernel
private theorem skip60 : FullFour.checkPalette value (admit shape) 60=true := by decide +kernel
private theorem skip61 : FullFour.checkPalette value (admit shape) 61=true := by decide +kernel
private theorem skip62 : FullFour.checkPalette value (admit shape) 62=true := by decide +kernel
private theorem skip64 : FullFour.checkPalette value (admit shape) 64=true := by decide +kernel
private theorem skip65 : FullFour.checkPalette value (admit shape) 65=true := by decide +kernel
private theorem skip66 : FullFour.checkPalette value (admit shape) 66=true := by decide +kernel
private theorem skip67 : FullFour.checkPalette value (admit shape) 67=true := by decide +kernel
private theorem skip68 : FullFour.checkPalette value (admit shape) 68=true := by decide +kernel
private theorem skip69 : FullFour.checkPalette value (admit shape) 69=true := by decide +kernel
private theorem skip70 : FullFour.checkPalette value (admit shape) 70=true := by decide +kernel
private theorem skip71 : FullFour.checkPalette value (admit shape) 71=true := by decide +kernel
private theorem skip72 : FullFour.checkPalette value (admit shape) 72=true := by decide +kernel
private theorem skip73 : FullFour.checkPalette value (admit shape) 73=true := by decide +kernel
private theorem skip74 : FullFour.checkPalette value (admit shape) 74=true := by decide +kernel
private theorem skip75 : FullFour.checkPalette value (admit shape) 75=true := by decide +kernel
private theorem skip76 : FullFour.checkPalette value (admit shape) 76=true := by decide +kernel
private theorem skip77 : FullFour.checkPalette value (admit shape) 77=true := by decide +kernel
private theorem skip78 : FullFour.checkPalette value (admit shape) 78=true := by decide +kernel
private theorem skip79 : FullFour.checkPalette value (admit shape) 79=true := by decide +kernel
private theorem skip80 : FullFour.checkPalette value (admit shape) 80=true := by decide +kernel
private theorem skip81 : FullFour.checkPalette value (admit shape) 81=true := by decide +kernel
private theorem skip82 : FullFour.checkPalette value (admit shape) 82=true := by decide +kernel
private theorem skip83 : FullFour.checkPalette value (admit shape) 83=true := by decide +kernel
private theorem skip84 : FullFour.checkPalette value (admit shape) 84=true := by decide +kernel
private theorem skip86 : FullFour.checkPalette value (admit shape) 86=true := by decide +kernel
private theorem skip88 : FullFour.checkPalette value (admit shape) 88=true := by decide +kernel
private theorem skip89 : FullFour.checkPalette value (admit shape) 89=true := by decide +kernel
private theorem skip90 : FullFour.checkPalette value (admit shape) 90=true := by decide +kernel
private theorem skip91 : FullFour.checkPalette value (admit shape) 91=true := by decide +kernel
private theorem skip92 : FullFour.checkPalette value (admit shape) 92=true := by decide +kernel
private theorem skip93 : FullFour.checkPalette value (admit shape) 93=true := by decide +kernel
private theorem skip94 : FullFour.checkPalette value (admit shape) 94=true := by decide +kernel
private theorem skip96 : FullFour.checkPalette value (admit shape) 96=true := by decide +kernel
private theorem skip97 : FullFour.checkPalette value (admit shape) 97=true := by decide +kernel
private theorem skip98 : FullFour.checkPalette value (admit shape) 98=true := by decide +kernel
private theorem skip99 : FullFour.checkPalette value (admit shape) 99=true := by decide +kernel
private theorem skip100 : FullFour.checkPalette value (admit shape) 100=true := by decide +kernel
private theorem skip101 : FullFour.checkPalette value (admit shape) 101=true := by decide +kernel
private theorem skip102 : FullFour.checkPalette value (admit shape) 102=true := by decide +kernel
private theorem skip103 : FullFour.checkPalette value (admit shape) 103=true := by decide +kernel
private theorem skip104 : FullFour.checkPalette value (admit shape) 104=true := by decide +kernel
private theorem skip105 : FullFour.checkPalette value (admit shape) 105=true := by decide +kernel
private theorem skip106 : FullFour.checkPalette value (admit shape) 106=true := by decide +kernel
private theorem skip107 : FullFour.checkPalette value (admit shape) 107=true := by decide +kernel
private theorem skip108 : FullFour.checkPalette value (admit shape) 108=true := by decide +kernel
private theorem skip109 : FullFour.checkPalette value (admit shape) 109=true := by decide +kernel
private theorem skip110 : FullFour.checkPalette value (admit shape) 110=true := by decide +kernel
private theorem skip111 : FullFour.checkPalette value (admit shape) 111=true := by decide +kernel
private theorem skip112 : FullFour.checkPalette value (admit shape) 112=true := by decide +kernel
private theorem skip113 : FullFour.checkPalette value (admit shape) 113=true := by decide +kernel
private theorem skip114 : FullFour.checkPalette value (admit shape) 114=true := by decide +kernel
private theorem skip115 : FullFour.checkPalette value (admit shape) 115=true := by decide +kernel
private theorem skip116 : FullFour.checkPalette value (admit shape) 116=true := by decide +kernel
private theorem skip117 : FullFour.checkPalette value (admit shape) 117=true := by decide +kernel
private theorem skip118 : FullFour.checkPalette value (admit shape) 118=true := by decide +kernel
private theorem skip119 : FullFour.checkPalette value (admit shape) 119=true := by decide +kernel
private theorem skip120 : FullFour.checkPalette value (admit shape) 120=true := by decide +kernel
private theorem skip121 : FullFour.checkPalette value (admit shape) 121=true := by decide +kernel
private theorem skip122 : FullFour.checkPalette value (admit shape) 122=true := by decide +kernel
private theorem skip123 : FullFour.checkPalette value (admit shape) 123=true := by decide +kernel
private theorem skip124 : FullFour.checkPalette value (admit shape) 124=true := by decide +kernel
private theorem skip125 : FullFour.checkPalette value (admit shape) 125=true := by decide +kernel
private theorem skip126 : FullFour.checkPalette value (admit shape) 126=true := by decide +kernel
private theorem skip128 : FullFour.checkPalette value (admit shape) 128=true := by decide +kernel
private theorem skip129 : FullFour.checkPalette value (admit shape) 129=true := by decide +kernel
private theorem skip130 : FullFour.checkPalette value (admit shape) 130=true := by decide +kernel
private theorem skip131 : FullFour.checkPalette value (admit shape) 131=true := by decide +kernel
private theorem skip132 : FullFour.checkPalette value (admit shape) 132=true := by decide +kernel
private theorem skip133 : FullFour.checkPalette value (admit shape) 133=true := by decide +kernel
private theorem skip134 : FullFour.checkPalette value (admit shape) 134=true := by decide +kernel
private theorem skip135 : FullFour.checkPalette value (admit shape) 135=true := by decide +kernel
private theorem skip136 : FullFour.checkPalette value (admit shape) 136=true := by decide +kernel
private theorem skip137 : FullFour.checkPalette value (admit shape) 137=true := by decide +kernel
private theorem skip138 : FullFour.checkPalette value (admit shape) 138=true := by decide +kernel
private theorem skip139 : FullFour.checkPalette value (admit shape) 139=true := by decide +kernel
private theorem skip140 : FullFour.checkPalette value (admit shape) 140=true := by decide +kernel
private theorem skip141 : FullFour.checkPalette value (admit shape) 141=true := by decide +kernel
private theorem skip142 : FullFour.checkPalette value (admit shape) 142=true := by decide +kernel
private theorem skip143 : FullFour.checkPalette value (admit shape) 143=true := by decide +kernel
private theorem skip144 : FullFour.checkPalette value (admit shape) 144=true := by decide +kernel
private theorem skip145 : FullFour.checkPalette value (admit shape) 145=true := by decide +kernel
private theorem skip146 : FullFour.checkPalette value (admit shape) 146=true := by decide +kernel
private theorem skip147 : FullFour.checkPalette value (admit shape) 147=true := by decide +kernel
private theorem skip148 : FullFour.checkPalette value (admit shape) 148=true := by decide +kernel
private theorem skip149 : FullFour.checkPalette value (admit shape) 149=true := by decide +kernel
private theorem skip150 : FullFour.checkPalette value (admit shape) 150=true := by decide +kernel
private theorem skip151 : FullFour.checkPalette value (admit shape) 151=true := by decide +kernel
private theorem skip152 : FullFour.checkPalette value (admit shape) 152=true := by decide +kernel
private theorem skip153 : FullFour.checkPalette value (admit shape) 153=true := by decide +kernel
private theorem skip154 : FullFour.checkPalette value (admit shape) 154=true := by decide +kernel
private theorem skip155 : FullFour.checkPalette value (admit shape) 155=true := by decide +kernel
private theorem skip156 : FullFour.checkPalette value (admit shape) 156=true := by decide +kernel
private theorem skip157 : FullFour.checkPalette value (admit shape) 157=true := by decide +kernel
private theorem skip158 : FullFour.checkPalette value (admit shape) 158=true := by decide +kernel
private theorem skip159 : FullFour.checkPalette value (admit shape) 159=true := by decide +kernel
private theorem skip160 : FullFour.checkPalette value (admit shape) 160=true := by decide +kernel
private theorem skip161 : FullFour.checkPalette value (admit shape) 161=true := by decide +kernel
private theorem skip162 : FullFour.checkPalette value (admit shape) 162=true := by decide +kernel
private theorem skip163 : FullFour.checkPalette value (admit shape) 163=true := by decide +kernel
private theorem skip164 : FullFour.checkPalette value (admit shape) 164=true := by decide +kernel
private theorem skip165 : FullFour.checkPalette value (admit shape) 165=true := by decide +kernel
private theorem skip166 : FullFour.checkPalette value (admit shape) 166=true := by decide +kernel
private theorem skip167 : FullFour.checkPalette value (admit shape) 167=true := by decide +kernel
private theorem skip168 : FullFour.checkPalette value (admit shape) 168=true := by decide +kernel
private theorem skip169 : FullFour.checkPalette value (admit shape) 169=true := by decide +kernel
private theorem skip170 : FullFour.checkPalette value (admit shape) 170=true := by decide +kernel
private theorem skip171 : FullFour.checkPalette value (admit shape) 171=true := by decide +kernel
private theorem skip172 : FullFour.checkPalette value (admit shape) 172=true := by decide +kernel
private theorem skip173 : FullFour.checkPalette value (admit shape) 173=true := by decide +kernel
private theorem skip174 : FullFour.checkPalette value (admit shape) 174=true := by decide +kernel
private theorem skip175 : FullFour.checkPalette value (admit shape) 175=true := by decide +kernel
private theorem skip176 : FullFour.checkPalette value (admit shape) 176=true := by decide +kernel
private theorem skip177 : FullFour.checkPalette value (admit shape) 177=true := by decide +kernel
private theorem skip178 : FullFour.checkPalette value (admit shape) 178=true := by decide +kernel
private theorem skip179 : FullFour.checkPalette value (admit shape) 179=true := by decide +kernel
private theorem skip180 : FullFour.checkPalette value (admit shape) 180=true := by decide +kernel
private theorem skip181 : FullFour.checkPalette value (admit shape) 181=true := by decide +kernel
private theorem skip182 : FullFour.checkPalette value (admit shape) 182=true := by decide +kernel
private theorem skip183 : FullFour.checkPalette value (admit shape) 183=true := by decide +kernel
private theorem skip184 : FullFour.checkPalette value (admit shape) 184=true := by decide +kernel
private theorem skip185 : FullFour.checkPalette value (admit shape) 185=true := by decide +kernel
private theorem skip186 : FullFour.checkPalette value (admit shape) 186=true := by decide +kernel
private theorem skip187 : FullFour.checkPalette value (admit shape) 187=true := by decide +kernel
private theorem skip188 : FullFour.checkPalette value (admit shape) 188=true := by decide +kernel
private theorem skip189 : FullFour.checkPalette value (admit shape) 189=true := by decide +kernel
private theorem skip190 : FullFour.checkPalette value (admit shape) 190=true := by decide +kernel
private theorem skip191 : FullFour.checkPalette value (admit shape) 191=true := by decide +kernel
private theorem skip192 : FullFour.checkPalette value (admit shape) 192=true := by decide +kernel
private theorem skip193 : FullFour.checkPalette value (admit shape) 193=true := by decide +kernel
private theorem skip194 : FullFour.checkPalette value (admit shape) 194=true := by decide +kernel
private theorem skip195 : FullFour.checkPalette value (admit shape) 195=true := by decide +kernel
private theorem skip196 : FullFour.checkPalette value (admit shape) 196=true := by decide +kernel
private theorem skip197 : FullFour.checkPalette value (admit shape) 197=true := by decide +kernel
private theorem skip198 : FullFour.checkPalette value (admit shape) 198=true := by decide +kernel
private theorem skip199 : FullFour.checkPalette value (admit shape) 199=true := by decide +kernel
private theorem skip200 : FullFour.checkPalette value (admit shape) 200=true := by decide +kernel
private theorem skip201 : FullFour.checkPalette value (admit shape) 201=true := by decide +kernel
private theorem skip202 : FullFour.checkPalette value (admit shape) 202=true := by decide +kernel
private theorem skip203 : FullFour.checkPalette value (admit shape) 203=true := by decide +kernel
private theorem skip204 : FullFour.checkPalette value (admit shape) 204=true := by decide +kernel
private theorem skip205 : FullFour.checkPalette value (admit shape) 205=true := by decide +kernel
private theorem skip206 : FullFour.checkPalette value (admit shape) 206=true := by decide +kernel
private theorem skip207 : FullFour.checkPalette value (admit shape) 207=true := by decide +kernel
private theorem skip208 : FullFour.checkPalette value (admit shape) 208=true := by decide +kernel
private theorem skip209 : FullFour.checkPalette value (admit shape) 209=true := by decide +kernel
private theorem skip210 : FullFour.checkPalette value (admit shape) 210=true := by decide +kernel
private theorem skip211 : FullFour.checkPalette value (admit shape) 211=true := by decide +kernel
private theorem skip212 : FullFour.checkPalette value (admit shape) 212=true := by decide +kernel
private theorem skip213 : FullFour.checkPalette value (admit shape) 213=true := by decide +kernel
private theorem skip214 : FullFour.checkPalette value (admit shape) 214=true := by decide +kernel
private theorem skip215 : FullFour.checkPalette value (admit shape) 215=true := by decide +kernel
private theorem skip216 : FullFour.checkPalette value (admit shape) 216=true := by decide +kernel
private theorem skip217 : FullFour.checkPalette value (admit shape) 217=true := by decide +kernel
private theorem skip218 : FullFour.checkPalette value (admit shape) 218=true := by decide +kernel
private theorem skip219 : FullFour.checkPalette value (admit shape) 219=true := by decide +kernel
private theorem skip220 : FullFour.checkPalette value (admit shape) 220=true := by decide +kernel
private theorem skip221 : FullFour.checkPalette value (admit shape) 221=true := by decide +kernel
private theorem skip222 : FullFour.checkPalette value (admit shape) 222=true := by decide +kernel
private theorem skip223 : FullFour.checkPalette value (admit shape) 223=true := by decide +kernel
private theorem skip224 : FullFour.checkPalette value (admit shape) 224=true := by decide +kernel
private theorem skip225 : FullFour.checkPalette value (admit shape) 225=true := by decide +kernel
private theorem skip226 : FullFour.checkPalette value (admit shape) 226=true := by decide +kernel
private theorem skip227 : FullFour.checkPalette value (admit shape) 227=true := by decide +kernel
private theorem skip228 : FullFour.checkPalette value (admit shape) 228=true := by decide +kernel
private theorem skip229 : FullFour.checkPalette value (admit shape) 229=true := by decide +kernel
private theorem skip230 : FullFour.checkPalette value (admit shape) 230=true := by decide +kernel
private theorem skip231 : FullFour.checkPalette value (admit shape) 231=true := by decide +kernel
private theorem skip232 : FullFour.checkPalette value (admit shape) 232=true := by decide +kernel
private theorem skip233 : FullFour.checkPalette value (admit shape) 233=true := by decide +kernel
private theorem skip234 : FullFour.checkPalette value (admit shape) 234=true := by decide +kernel
private theorem skip235 : FullFour.checkPalette value (admit shape) 235=true := by decide +kernel
private theorem skip236 : FullFour.checkPalette value (admit shape) 236=true := by decide +kernel
private theorem skip237 : FullFour.checkPalette value (admit shape) 237=true := by decide +kernel
private theorem skip238 : FullFour.checkPalette value (admit shape) 238=true := by decide +kernel
private theorem skip239 : FullFour.checkPalette value (admit shape) 239=true := by decide +kernel
private theorem skip240 : FullFour.checkPalette value (admit shape) 240=true := by decide +kernel
private theorem skip241 : FullFour.checkPalette value (admit shape) 241=true := by decide +kernel
private theorem skip242 : FullFour.checkPalette value (admit shape) 242=true := by decide +kernel
private theorem skip243 : FullFour.checkPalette value (admit shape) 243=true := by decide +kernel
private theorem skip244 : FullFour.checkPalette value (admit shape) 244=true := by decide +kernel
private theorem skip245 : FullFour.checkPalette value (admit shape) 245=true := by decide +kernel
private theorem skip246 : FullFour.checkPalette value (admit shape) 246=true := by decide +kernel
private theorem skip247 : FullFour.checkPalette value (admit shape) 247=true := by decide +kernel
private theorem skip248 : FullFour.checkPalette value (admit shape) 248=true := by decide +kernel
private theorem skip249 : FullFour.checkPalette value (admit shape) 249=true := by decide +kernel
private theorem skip250 : FullFour.checkPalette value (admit shape) 250=true := by decide +kernel
private theorem skip251 : FullFour.checkPalette value (admit shape) 251=true := by decide +kernel
private theorem skip252 : FullFour.checkPalette value (admit shape) 252=true := by decide +kernel
private theorem skip253 : FullFour.checkPalette value (admit shape) 253=true := by decide +kernel
private theorem skip254 : FullFour.checkPalette value (admit shape) 254=true := by decide +kernel
private theorem cached : ∀ p : Fin 256, FullFour.checkPalette value (admit shape) p.val=true
  | ⟨0,_⟩ => checked0
  | ⟨1,_⟩ => checked1
  | ⟨2,_⟩ => skip2
  | ⟨3,_⟩ => checked3
  | ⟨4,_⟩ => skip4
  | ⟨5,_⟩ => checked5
  | ⟨6,_⟩ => skip6
  | ⟨7,_⟩ => checked7
  | ⟨8,_⟩ => skip8
  | ⟨9,_⟩ => skip9
  | ⟨10,_⟩ => skip10
  | ⟨11,_⟩ => skip11
  | ⟨12,_⟩ => skip12
  | ⟨13,_⟩ => skip13
  | ⟨14,_⟩ => skip14
  | ⟨15,_⟩ => checked15
  | ⟨16,_⟩ => skip16
  | ⟨17,_⟩ => skip17
  | ⟨18,_⟩ => skip18
  | ⟨19,_⟩ => skip19
  | ⟨20,_⟩ => skip20
  | ⟨21,_⟩ => checked21
  | ⟨22,_⟩ => skip22
  | ⟨23,_⟩ => checked23
  | ⟨24,_⟩ => skip24
  | ⟨25,_⟩ => skip25
  | ⟨26,_⟩ => skip26
  | ⟨27,_⟩ => skip27
  | ⟨28,_⟩ => skip28
  | ⟨29,_⟩ => skip29
  | ⟨30,_⟩ => skip30
  | ⟨31,_⟩ => checked31
  | ⟨32,_⟩ => skip32
  | ⟨33,_⟩ => skip33
  | ⟨34,_⟩ => skip34
  | ⟨35,_⟩ => skip35
  | ⟨36,_⟩ => skip36
  | ⟨37,_⟩ => skip37
  | ⟨38,_⟩ => skip38
  | ⟨39,_⟩ => skip39
  | ⟨40,_⟩ => skip40
  | ⟨41,_⟩ => skip41
  | ⟨42,_⟩ => skip42
  | ⟨43,_⟩ => skip43
  | ⟨44,_⟩ => skip44
  | ⟨45,_⟩ => skip45
  | ⟨46,_⟩ => skip46
  | ⟨47,_⟩ => skip47
  | ⟨48,_⟩ => skip48
  | ⟨49,_⟩ => skip49
  | ⟨50,_⟩ => skip50
  | ⟨51,_⟩ => skip51
  | ⟨52,_⟩ => skip52
  | ⟨53,_⟩ => skip53
  | ⟨54,_⟩ => skip54
  | ⟨55,_⟩ => skip55
  | ⟨56,_⟩ => skip56
  | ⟨57,_⟩ => skip57
  | ⟨58,_⟩ => skip58
  | ⟨59,_⟩ => skip59
  | ⟨60,_⟩ => skip60
  | ⟨61,_⟩ => skip61
  | ⟨62,_⟩ => skip62
  | ⟨63,_⟩ => checked63
  | ⟨64,_⟩ => skip64
  | ⟨65,_⟩ => skip65
  | ⟨66,_⟩ => skip66
  | ⟨67,_⟩ => skip67
  | ⟨68,_⟩ => skip68
  | ⟨69,_⟩ => skip69
  | ⟨70,_⟩ => skip70
  | ⟨71,_⟩ => skip71
  | ⟨72,_⟩ => skip72
  | ⟨73,_⟩ => skip73
  | ⟨74,_⟩ => skip74
  | ⟨75,_⟩ => skip75
  | ⟨76,_⟩ => skip76
  | ⟨77,_⟩ => skip77
  | ⟨78,_⟩ => skip78
  | ⟨79,_⟩ => skip79
  | ⟨80,_⟩ => skip80
  | ⟨81,_⟩ => skip81
  | ⟨82,_⟩ => skip82
  | ⟨83,_⟩ => skip83
  | ⟨84,_⟩ => skip84
  | ⟨85,_⟩ => checked85
  | ⟨86,_⟩ => skip86
  | ⟨87,_⟩ => checked87
  | ⟨88,_⟩ => skip88
  | ⟨89,_⟩ => skip89
  | ⟨90,_⟩ => skip90
  | ⟨91,_⟩ => skip91
  | ⟨92,_⟩ => skip92
  | ⟨93,_⟩ => skip93
  | ⟨94,_⟩ => skip94
  | ⟨95,_⟩ => checked95
  | ⟨96,_⟩ => skip96
  | ⟨97,_⟩ => skip97
  | ⟨98,_⟩ => skip98
  | ⟨99,_⟩ => skip99
  | ⟨100,_⟩ => skip100
  | ⟨101,_⟩ => skip101
  | ⟨102,_⟩ => skip102
  | ⟨103,_⟩ => skip103
  | ⟨104,_⟩ => skip104
  | ⟨105,_⟩ => skip105
  | ⟨106,_⟩ => skip106
  | ⟨107,_⟩ => skip107
  | ⟨108,_⟩ => skip108
  | ⟨109,_⟩ => skip109
  | ⟨110,_⟩ => skip110
  | ⟨111,_⟩ => skip111
  | ⟨112,_⟩ => skip112
  | ⟨113,_⟩ => skip113
  | ⟨114,_⟩ => skip114
  | ⟨115,_⟩ => skip115
  | ⟨116,_⟩ => skip116
  | ⟨117,_⟩ => skip117
  | ⟨118,_⟩ => skip118
  | ⟨119,_⟩ => skip119
  | ⟨120,_⟩ => skip120
  | ⟨121,_⟩ => skip121
  | ⟨122,_⟩ => skip122
  | ⟨123,_⟩ => skip123
  | ⟨124,_⟩ => skip124
  | ⟨125,_⟩ => skip125
  | ⟨126,_⟩ => skip126
  | ⟨127,_⟩ => checked127
  | ⟨128,_⟩ => skip128
  | ⟨129,_⟩ => skip129
  | ⟨130,_⟩ => skip130
  | ⟨131,_⟩ => skip131
  | ⟨132,_⟩ => skip132
  | ⟨133,_⟩ => skip133
  | ⟨134,_⟩ => skip134
  | ⟨135,_⟩ => skip135
  | ⟨136,_⟩ => skip136
  | ⟨137,_⟩ => skip137
  | ⟨138,_⟩ => skip138
  | ⟨139,_⟩ => skip139
  | ⟨140,_⟩ => skip140
  | ⟨141,_⟩ => skip141
  | ⟨142,_⟩ => skip142
  | ⟨143,_⟩ => skip143
  | ⟨144,_⟩ => skip144
  | ⟨145,_⟩ => skip145
  | ⟨146,_⟩ => skip146
  | ⟨147,_⟩ => skip147
  | ⟨148,_⟩ => skip148
  | ⟨149,_⟩ => skip149
  | ⟨150,_⟩ => skip150
  | ⟨151,_⟩ => skip151
  | ⟨152,_⟩ => skip152
  | ⟨153,_⟩ => skip153
  | ⟨154,_⟩ => skip154
  | ⟨155,_⟩ => skip155
  | ⟨156,_⟩ => skip156
  | ⟨157,_⟩ => skip157
  | ⟨158,_⟩ => skip158
  | ⟨159,_⟩ => skip159
  | ⟨160,_⟩ => skip160
  | ⟨161,_⟩ => skip161
  | ⟨162,_⟩ => skip162
  | ⟨163,_⟩ => skip163
  | ⟨164,_⟩ => skip164
  | ⟨165,_⟩ => skip165
  | ⟨166,_⟩ => skip166
  | ⟨167,_⟩ => skip167
  | ⟨168,_⟩ => skip168
  | ⟨169,_⟩ => skip169
  | ⟨170,_⟩ => skip170
  | ⟨171,_⟩ => skip171
  | ⟨172,_⟩ => skip172
  | ⟨173,_⟩ => skip173
  | ⟨174,_⟩ => skip174
  | ⟨175,_⟩ => skip175
  | ⟨176,_⟩ => skip176
  | ⟨177,_⟩ => skip177
  | ⟨178,_⟩ => skip178
  | ⟨179,_⟩ => skip179
  | ⟨180,_⟩ => skip180
  | ⟨181,_⟩ => skip181
  | ⟨182,_⟩ => skip182
  | ⟨183,_⟩ => skip183
  | ⟨184,_⟩ => skip184
  | ⟨185,_⟩ => skip185
  | ⟨186,_⟩ => skip186
  | ⟨187,_⟩ => skip187
  | ⟨188,_⟩ => skip188
  | ⟨189,_⟩ => skip189
  | ⟨190,_⟩ => skip190
  | ⟨191,_⟩ => skip191
  | ⟨192,_⟩ => skip192
  | ⟨193,_⟩ => skip193
  | ⟨194,_⟩ => skip194
  | ⟨195,_⟩ => skip195
  | ⟨196,_⟩ => skip196
  | ⟨197,_⟩ => skip197
  | ⟨198,_⟩ => skip198
  | ⟨199,_⟩ => skip199
  | ⟨200,_⟩ => skip200
  | ⟨201,_⟩ => skip201
  | ⟨202,_⟩ => skip202
  | ⟨203,_⟩ => skip203
  | ⟨204,_⟩ => skip204
  | ⟨205,_⟩ => skip205
  | ⟨206,_⟩ => skip206
  | ⟨207,_⟩ => skip207
  | ⟨208,_⟩ => skip208
  | ⟨209,_⟩ => skip209
  | ⟨210,_⟩ => skip210
  | ⟨211,_⟩ => skip211
  | ⟨212,_⟩ => skip212
  | ⟨213,_⟩ => skip213
  | ⟨214,_⟩ => skip214
  | ⟨215,_⟩ => skip215
  | ⟨216,_⟩ => skip216
  | ⟨217,_⟩ => skip217
  | ⟨218,_⟩ => skip218
  | ⟨219,_⟩ => skip219
  | ⟨220,_⟩ => skip220
  | ⟨221,_⟩ => skip221
  | ⟨222,_⟩ => skip222
  | ⟨223,_⟩ => skip223
  | ⟨224,_⟩ => skip224
  | ⟨225,_⟩ => skip225
  | ⟨226,_⟩ => skip226
  | ⟨227,_⟩ => skip227
  | ⟨228,_⟩ => skip228
  | ⟨229,_⟩ => skip229
  | ⟨230,_⟩ => skip230
  | ⟨231,_⟩ => skip231
  | ⟨232,_⟩ => skip232
  | ⟨233,_⟩ => skip233
  | ⟨234,_⟩ => skip234
  | ⟨235,_⟩ => skip235
  | ⟨236,_⟩ => skip236
  | ⟨237,_⟩ => skip237
  | ⟨238,_⟩ => skip238
  | ⟨239,_⟩ => skip239
  | ⟨240,_⟩ => skip240
  | ⟨241,_⟩ => skip241
  | ⟨242,_⟩ => skip242
  | ⟨243,_⟩ => skip243
  | ⟨244,_⟩ => skip244
  | ⟨245,_⟩ => skip245
  | ⟨246,_⟩ => skip246
  | ⟨247,_⟩ => skip247
  | ⟨248,_⟩ => skip248
  | ⟨249,_⟩ => skip249
  | ⟨250,_⟩ => skip250
  | ⟨251,_⟩ => skip251
  | ⟨252,_⟩ => skip252
  | ⟨253,_⟩ => skip253
  | ⟨254,_⟩ => skip254
  | ⟨255,_⟩ => checked255
  | ⟨n+256,h⟩ => by omega
theorem checked : ∀ p : Fin 256, FullFour.checkPalette (PairMoment.netScore shape weights (fun i => dot (factors i))) (admit shape) p.val=true := by
  have exactGram : gram=(fun i => dot (factors i)) := funext (fun p => funext (fun x => funext (gram_correct p x)))
  simpa only [value,exactGram] using cached

end CH.CompromiseGeneric.Compact.n53_d18_h19_rpooled
