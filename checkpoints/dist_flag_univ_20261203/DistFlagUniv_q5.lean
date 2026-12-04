import checkpoints.dist_flag_univ_20261203.DistFlagUnivBase

/-!
# Exact Finite-`n` Zero-Blowup Universal Distance-Flag Bound for `q = 5` (`α = 43/200 = 0.21500`)

Pure-kernel `N = 3` zero-blowup certificate verified over all `532` canonical `q = 5`
distance triples (`t = 1` PSD rank `5`, `48` universal 2-root subset cuts,
worst triple = `-6234 < 0`).
-/

namespace LeanCH.DistFlagUniv

open LeanCH.DistFlagN4

private def zeroRow : BinTree ℤ := .leaf 0

private def psdL1_q5_r0 : BinTree ℤ := (.node (.node (.node (.node (.node (.leaf (-187)) (.leaf 0)) (.node (.leaf (-424)) (.leaf 0))) (.node (.node (.leaf (-1410)) (.leaf 0)) (.node (.leaf (-106)) (.leaf 0)))) (.node (.node (.node (.leaf 1412) (.leaf 0)) (.node (.leaf (-2)) (.leaf 0))) (.node (.node (.leaf (-917)) (.leaf 0)) (.node (.leaf (-2)) (.leaf 0))))) (.node (.node (.node (.node (.leaf (-1030)) (.leaf 0)) (.node (.leaf (-142)) (.leaf 0))) (.node (.node (.leaf (-1048)) (.leaf 0)) (.node (.leaf (-287)) (.leaf 0)))) (.node (.node (.node (.leaf 1234) (.leaf 0)) (.node (.leaf 731) (.leaf 0))) (.node (.node (.leaf 288) (.leaf 0)) (.node (.leaf (-2)) (.leaf 0))))))
private def psdL1_q5_r1 : BinTree ℤ := (.node (.node (.node (.node (.node (.leaf (-137)) (.leaf 0)) (.node (.leaf (-387)) (.leaf 0))) (.node (.node (.leaf 778) (.leaf 0)) (.node (.leaf (-260)) (.leaf 0)))) (.node (.node (.node (.leaf (-139)) (.leaf 0)) (.node (.leaf (-2)) (.leaf 0))) (.node (.node (.leaf (-47)) (.leaf 0)) (.node (.leaf (-2)) (.leaf 0))))) (.node (.node (.node (.node (.leaf (-837)) (.leaf 0)) (.node (.leaf 19) (.leaf 0))) (.node (.node (.leaf 79) (.leaf 0)) (.node (.leaf (-424)) (.leaf 0)))) (.node (.node (.node (.leaf (-253)) (.leaf 0)) (.node (.leaf 866) (.leaf 0))) (.node (.node (.leaf (-645)) (.leaf 0)) (.node (.leaf (-2)) (.leaf 0))))))
private def psdL1_q5_r2 : BinTree ℤ := (.node (.node (.node (.node (.node (.leaf 200) (.leaf 0)) (.node (.leaf 199) (.leaf 0))) (.node (.node (.leaf 171) (.leaf 0)) (.node (.leaf (-368)) (.leaf 0)))) (.node (.node (.node (.leaf (-170)) (.leaf 0)) (.leaf 0)) (.node (.node (.leaf (-110)) (.leaf 0)) (.leaf 0)))) (.node (.node (.node (.node (.leaf 122) (.leaf 0)) (.node (.leaf (-8)) (.leaf 0))) (.node (.node (.leaf (-159)) (.leaf 0)) (.node (.leaf 51) (.leaf 0)))) (.node (.node (.node (.leaf 384) (.leaf 0)) (.node (.leaf (-4)) (.leaf 0))) (.node (.node (.leaf (-129)) (.leaf 0)) (.leaf 0)))))
private def psdL1_q5_r3 : BinTree ℤ := (.node (.node (.node (.node (.node (.leaf 53) (.leaf 0)) (.node (.leaf 62) (.leaf 0))) (.node (.node (.leaf (-130)) (.leaf 0)) (.node (.leaf (-140)) (.leaf 0)))) (.node (.node (.node (.leaf 70) (.leaf 0)) (.leaf 0)) (.node (.node (.leaf 16) (.leaf 0)) (.leaf 0)))) (.node (.node (.node (.node (.leaf 36) (.leaf 0)) (.node (.leaf 31) (.leaf 0))) (.node (.node (.leaf 163) (.leaf 0)) (.node (.leaf (-28)) (.leaf 0)))) (.node (.node (.node (.leaf (-59)) (.leaf 0)) (.node (.leaf 67) (.leaf 0))) (.node (.node (.leaf (-59)) (.leaf 0)) (.leaf 0)))))
private def psdL1_q5_r4 : BinTree ℤ := (.node (.node (.node (.node (.node (.leaf 1) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))
private def psdL1_q5 : BinTree (BinTree ℤ) := (.node (.node (.node (.leaf psdL1_q5_r0) (.leaf psdL1_q5_r4)) (.node (.leaf psdL1_q5_r2) (.leaf zeroRow))) (.node (.node (.leaf psdL1_q5_r1) (.leaf zeroRow)) (.node (.leaf psdL1_q5_r3) (.leaf zeroRow))))

private def psdQ1_q5_r0 : BinTree ℤ := (.node (.node (.node (.node (.node (.leaf 96548) (.leaf 0)) (.node (.leaf 175393) (.leaf 0))) (.node (.node (.leaf 184394) (.leaf 0)) (.node (.leaf (-25578)) (.leaf 0)))) (.node (.node (.node (.leaf (-275291)) (.leaf 0)) (.node (.leaf 648) (.leaf 0))) (.node (.node (.leaf 156766) (.leaf 0)) (.node (.leaf 648) (.leaf 0))))) (.node (.node (.node (.node (.leaf 333587) (.leaf 0)) (.node (.leaf 23994) (.leaf 0))) (.node (.node (.leaf 161992) (.leaf 0)) (.node (.leaf 120473) (.leaf 0)))) (.node (.node (.node (.leaf (-122424)) (.leaf 0)) (.node (.leaf (-252588)) (.leaf 0))) (.node (.node (.leaf 5582) (.leaf 0)) (.node (.leaf 648) (.leaf 0))))))
private def psdQ1_q5_r1 : BinTree ℤ := (.node (.node (.node (.node (.node (.leaf 333587) (.leaf 0)) (.node (.leaf 787149) (.leaf 0))) (.node (.node (.leaf 817296) (.leaf 0)) (.node (.leaf 276864) (.leaf 0)))) (.node (.node (.node (.leaf (-1356237)) (.leaf 0)) (.node (.leaf 3734) (.leaf 0))) (.node (.node (.leaf 971005) (.leaf 0)) (.node (.leaf 3734) (.leaf 0))))) (.node (.node (.node (.node (.leaf 1777649) (.leaf 0)) (.node (.leaf 130497) (.leaf 0))) (.node (.node (.leaf 999787) (.leaf 0)) (.node (.leaf 655712) (.leaf 0)))) (.node (.node (.node (.leaf (-1014535)) (.leaf 0)) (.node (.leaf (-1475848)) (.leaf 0))) (.node (.node (.leaf 225363) (.leaf 0)) (.node (.leaf 3734) (.leaf 0))))))
private def psdQ1_q5_r2 : BinTree ℤ := (.node (.node (.node (.node (.node (.leaf (-275291)) (.leaf 0)) (.node (.leaf (-574385)) (.leaf 0))) (.node (.node (.leaf (-2137232)) (.leaf 0)) (.node (.leaf (-60772)) (.leaf 0)))) (.node (.node (.node (.leaf 2046865) (.leaf 0)) (.node (.leaf (-2546)) (.leaf 0))) (.node (.node (.leaf (-1268451)) (.leaf 0)) (.node (.leaf (-2546)) (.leaf 0))))) (.node (.node (.node (.node (.leaf (-1356237)) (.leaf 0)) (.node (.leaf (-199615)) (.leaf 0))) (.node (.node (.leaf (-1452317)) (.leaf 0)) (.node (.leaf (-356938)) (.leaf 0)))) (.node (.node (.node (.leaf 1708165) (.leaf 0)) (.node (.leaf 917168) (.leaf 0))) (.node (.node (.leaf 514111) (.leaf 0)) (.node (.leaf (-2546)) (.leaf 0))))))
private def psdQ1_q5_r3 : BinTree ℤ := (.node (.node (.node (.node (.node (.leaf (-122424)) (.leaf 0)) (.node (.leaf (-352547)) (.leaf 0))) (.node (.node (.leaf (-1863440)) (.leaf 0)) (.node (.leaf (-198076)) (.leaf 0)))) (.node (.node (.node (.leaf 1708165) (.leaf 0)) (.node (.leaf (-1962)) (.leaf 0))) (.node (.node (.leaf (-1162871)) (.leaf 0)) (.node (.leaf (-1962)) (.leaf 0))))) (.node (.node (.node (.node (.leaf (-1014535)) (.leaf 0)) (.node (.leaf (-184936)) (.leaf 0))) (.node (.node (.leaf (-1383892)) (.leaf 0)) (.node (.leaf (-225650)) (.leaf 0)))) (.node (.node (.node (.leaf 1737702) (.leaf 0)) (.node (.leaf 677467) (.leaf 0))) (.node (.node (.leaf 472522) (.leaf 0)) (.node (.leaf (-1962)) (.leaf 0))))))
private def psdQ1_q5_r4 : BinTree ℤ := (.node (.node (.node (.node (.node (.leaf 184394) (.leaf 0)) (.node (.leaf 322723) (.leaf 0))) (.node (.node (.leaf 2639525) (.leaf 0)) (.node (.leaf (-97548)) (.leaf 0)))) (.node (.node (.node (.leaf (-2137232)) (.leaf 0)) (.node (.leaf 1264) (.leaf 0))) (.node (.node (.leaf 1235514) (.leaf 0)) (.node (.leaf 1264) (.leaf 0))))) (.node (.node (.node (.node (.leaf 817296) (.leaf 0)) (.node (.leaf 209604) (.leaf 0))) (.node (.node (.leaf 1490763) (.leaf 0)) (.node (.leaf 87159) (.leaf 0)))) (.node (.node (.node (.leaf (-1863440)) (.leaf 0)) (.node (.leaf (-366356)) (.leaf 0))) (.node (.node (.leaf (-922279)) (.leaf 0)) (.node (.leaf 1264) (.leaf 0))))))
private def psdQ1_q5_r5 : BinTree ℤ := (.node (.node (.node (.node (.node (.leaf 161992) (.leaf 0)) (.node (.leaf 392244) (.leaf 0))) (.node (.node (.leaf 1490763) (.leaf 0)) (.node (.leaf 126240) (.leaf 0)))) (.node (.node (.node (.leaf (-1452317)) (.leaf 0)) (.node (.leaf 1938) (.leaf 0))) (.node (.node (.leaf 977401) (.leaf 0)) (.node (.leaf 1938) (.leaf 0))))) (.node (.node (.node (.node (.leaf 999787) (.leaf 0)) (.node (.leaf 156642) (.leaf 0))) (.node (.node (.leaf 1156395) (.leaf 0)) (.node (.leaf 254607) (.leaf 0)))) (.node (.node (.node (.leaf (-1383892)) (.leaf 0)) (.node (.leaf (-686117)) (.leaf 0))) (.node (.node (.leaf (-341885)) (.leaf 0)) (.node (.leaf 1938) (.leaf 0))))))
private def psdQ1_q5_r6 : BinTree ℤ := (.node (.node (.node (.node (.node (.leaf 156766) (.leaf 0)) (.node (.leaf 386099) (.leaf 0))) (.node (.node (.leaf 1235514) (.leaf 0)) (.node (.leaf 147662) (.leaf 0)))) (.node (.node (.node (.leaf (-1268451)) (.leaf 0)) (.node (.leaf 1928) (.leaf 0))) (.node (.node (.leaf 855454) (.leaf 0)) (.node (.leaf 1928) (.leaf 0))))) (.node (.node (.node (.node (.leaf 971005) (.leaf 0)) (.node (.leaf 130697) (.leaf 0))) (.node (.node (.leaf 977401) (.leaf 0)) (.node (.leaf 277049) (.leaf 0)))) (.node (.node (.node (.leaf (-1162871)) (.leaf 0)) (.node (.leaf (-709517)) (.leaf 0))) (.node (.node (.leaf (-220535)) (.leaf 0)) (.node (.leaf 1928) (.leaf 0))))))
private def psdQ1_q5_r7 : BinTree ℤ := (.node (.node (.node (.node (.node (.leaf 5582) (.leaf 0)) (.node (.leaf 98174) (.leaf 0))) (.node (.node (.leaf (-922279)) (.leaf 0)) (.node (.leaf 192904) (.leaf 0)))) (.node (.node (.node (.leaf 514111) (.leaf 0)) (.node (.leaf 714) (.leaf 0))) (.node (.node (.leaf (-220535)) (.leaf 0)) (.node (.leaf 714) (.leaf 0))))) (.node (.node (.node (.node (.leaf 225363) (.leaf 0)) (.node (.leaf (-53948)) (.leaf 0))) (.node (.node (.leaf (-341885)) (.leaf 0)) (.node (.leaf 185897) (.leaf 0)))) (.node (.node (.node (.leaf 472522) (.leaf 0)) (.node (.leaf (-351479)) (.leaf 0))) (.node (.node (.leaf 519091) (.leaf 0)) (.node (.leaf 714) (.leaf 0))))))
private def psdQ1_q5_r8 : BinTree ℤ := (.node (.node (.node (.node (.node (.leaf 175393) (.leaf 0)) (.node (.leaf 372990) (.leaf 0))) (.node (.node (.leaf 322723) (.leaf 0)) (.node (.leaf 63652) (.leaf 0)))) (.node (.node (.node (.leaf (-574385)) (.leaf 0)) (.node (.leaf 1622) (.leaf 0))) (.node (.node (.leaf 386099) (.leaf 0)) (.node (.leaf 1622) (.leaf 0))))) (.node (.node (.node (.node (.leaf 787149) (.leaf 0)) (.node (.leaf 53185) (.leaf 0))) (.node (.node (.leaf 392244) (.leaf 0)) (.node (.leaf 294189) (.leaf 0)))) (.node (.node (.node (.leaf (-352547)) (.leaf 0)) (.node (.leaf (-641728)) (.leaf 0))) (.node (.node (.leaf 98174) (.leaf 0)) (.node (.leaf 1622) (.leaf 0))))))
private def psdQ1_q5_r9 : BinTree ℤ := (.node (.node (.node (.node (.node (.leaf 23994) (.leaf 0)) (.node (.leaf 53185) (.leaf 0))) (.node (.node (.leaf 209604) (.leaf 0)) (.node (.leaf 8716) (.leaf 0)))) (.node (.node (.node (.leaf (-199615)) (.leaf 0)) (.node (.leaf 246) (.leaf 0))) (.node (.node (.leaf 130697) (.leaf 0)) (.node (.leaf 246) (.leaf 0))))) (.node (.node (.node (.node (.leaf 130497) (.leaf 0)) (.node (.leaf 21550) (.leaf 0))) (.node (.node (.leaf 156642) (.leaf 0)) (.node (.leaf 31422) (.leaf 0)))) (.node (.node (.node (.leaf (-184936)) (.leaf 0)) (.node (.leaf (-85239)) (.leaf 0))) (.node (.node (.leaf (-53948)) (.leaf 0)) (.node (.leaf 246) (.leaf 0))))))
private def psdQ1_q5_r10 : BinTree ℤ := (.node (.node (.node (.node (.node (.leaf 648) (.leaf 0)) (.node (.leaf 1622) (.leaf 0))) (.node (.node (.leaf 1264) (.leaf 0)) (.node (.leaf 732) (.leaf 0)))) (.node (.node (.node (.leaf (-2546)) (.leaf 0)) (.node (.leaf 8) (.leaf 0))) (.node (.node (.leaf 1928) (.leaf 0)) (.node (.leaf 8) (.leaf 0))))) (.node (.node (.node (.node (.leaf 3734) (.leaf 0)) (.node (.leaf 246) (.leaf 0))) (.node (.node (.leaf 1938) (.leaf 0)) (.node (.leaf 1422) (.leaf 0)))) (.node (.node (.node (.leaf (-1962)) (.leaf 0)) (.node (.leaf (-3194)) (.leaf 0))) (.node (.node (.leaf 714) (.leaf 0)) (.node (.leaf 8) (.leaf 0))))))
private def psdQ1_q5_r11 : BinTree ℤ := (.node (.node (.node (.node (.node (.leaf (-252588)) (.leaf 0)) (.node (.leaf (-641728)) (.leaf 0))) (.node (.node (.leaf (-366356)) (.leaf 0)) (.node (.leaf (-310554)) (.leaf 0)))) (.node (.node (.node (.leaf 917168) (.leaf 0)) (.node (.leaf (-3194)) (.leaf 0))) (.node (.node (.leaf (-709517)) (.leaf 0)) (.node (.leaf (-3194)) (.leaf 0))))) (.node (.node (.node (.node (.leaf (-1475848)) (.leaf 0)) (.node (.leaf (-85239)) (.leaf 0))) (.node (.node (.leaf (-686117)) (.leaf 0)) (.node (.leaf (-579061)) (.leaf 0)))) (.node (.node (.node (.leaf 677467) (.leaf 0)) (.node (.leaf 1288822) (.leaf 0))) (.node (.node (.leaf (-351479)) (.leaf 0)) (.node (.leaf (-3194)) (.leaf 0))))))
private def psdQ1_q5_r12 : BinTree ℤ := (.node (.node (.node (.node (.node (.leaf (-25578)) (.leaf 0)) (.node (.leaf 63652) (.leaf 0))) (.node (.node (.leaf (-97548)) (.leaf 0)) (.node (.leaf 233860) (.leaf 0)))) (.node (.node (.node (.leaf (-60772)) (.leaf 0)) (.node (.leaf 732) (.leaf 0))) (.node (.node (.leaf 147662) (.leaf 0)) (.node (.leaf 732) (.leaf 0))))) (.node (.node (.node (.node (.leaf 276864) (.leaf 0)) (.node (.leaf 8716) (.leaf 0))) (.node (.node (.leaf 126240) (.leaf 0)) (.node (.leaf 125814) (.leaf 0)))) (.node (.node (.node (.leaf (-198076)) (.leaf 0)) (.node (.leaf (-310554)) (.leaf 0))) (.node (.node (.leaf 192904) (.leaf 0)) (.node (.leaf 732) (.leaf 0))))))
private def psdQ1_q5_r13 : BinTree ℤ := (.node (.node (.node (.node (.node (.leaf 120473) (.leaf 0)) (.node (.leaf 294189) (.leaf 0))) (.node (.node (.leaf 87159) (.leaf 0)) (.node (.leaf 125814) (.leaf 0)))) (.node (.node (.node (.leaf (-356938)) (.leaf 0)) (.node (.leaf 1422) (.leaf 0))) (.node (.node (.leaf 277049) (.leaf 0)) (.node (.leaf 1422) (.leaf 0))))) (.node (.node (.node (.node (.leaf 655712) (.leaf 0)) (.node (.leaf 31422) (.leaf 0))) (.node (.node (.leaf 254607) (.leaf 0)) (.node (.leaf 265530) (.leaf 0)))) (.node (.node (.node (.leaf (-225650)) (.leaf 0)) (.node (.leaf (-579061)) (.leaf 0))) (.node (.node (.leaf 185897) (.leaf 0)) (.node (.leaf 1422) (.leaf 0))))))
private def psdQ1_q5_r14 : BinTree ℤ := (.node (.node (.node (.node (.node (.leaf 648) (.leaf 0)) (.node (.leaf 1622) (.leaf 0))) (.node (.node (.leaf 1264) (.leaf 0)) (.node (.leaf 732) (.leaf 0)))) (.node (.node (.node (.leaf (-2546)) (.leaf 0)) (.node (.leaf 8) (.leaf 0))) (.node (.node (.leaf 1928) (.leaf 0)) (.node (.leaf 8) (.leaf 0))))) (.node (.node (.node (.node (.leaf 3734) (.leaf 0)) (.node (.leaf 246) (.leaf 0))) (.node (.node (.leaf 1938) (.leaf 0)) (.node (.leaf 1422) (.leaf 0)))) (.node (.node (.node (.leaf (-1962)) (.leaf 0)) (.node (.leaf (-3194)) (.leaf 0))) (.node (.node (.leaf 714) (.leaf 0)) (.node (.leaf 8) (.leaf 0))))))
private def psdQ1_q5_r15 : BinTree ℤ := (.node (.node (.node (.node (.node (.leaf 648) (.leaf 0)) (.node (.leaf 1622) (.leaf 0))) (.node (.node (.leaf 1264) (.leaf 0)) (.node (.leaf 732) (.leaf 0)))) (.node (.node (.node (.leaf (-2546)) (.leaf 0)) (.node (.leaf 8) (.leaf 0))) (.node (.node (.leaf 1928) (.leaf 0)) (.node (.leaf 8) (.leaf 0))))) (.node (.node (.node (.node (.leaf 3734) (.leaf 0)) (.node (.leaf 246) (.leaf 0))) (.node (.node (.leaf 1938) (.leaf 0)) (.node (.leaf 1422) (.leaf 0)))) (.node (.node (.node (.leaf (-1962)) (.leaf 0)) (.node (.leaf (-3194)) (.leaf 0))) (.node (.node (.leaf 714) (.leaf 0)) (.node (.leaf 8) (.leaf 0))))))
private def psdQ1_q5 : BinTree (BinTree ℤ) := (.node (.node (.node (.node (.node (.leaf psdQ1_q5_r0) (.leaf zeroRow)) (.node (.leaf psdQ1_q5_r8) (.leaf zeroRow))) (.node (.node (.leaf psdQ1_q5_r4) (.leaf zeroRow)) (.node (.leaf psdQ1_q5_r12) (.leaf zeroRow)))) (.node (.node (.node (.leaf psdQ1_q5_r2) (.leaf zeroRow)) (.node (.leaf psdQ1_q5_r10) (.leaf zeroRow))) (.node (.node (.leaf psdQ1_q5_r6) (.leaf zeroRow)) (.node (.leaf psdQ1_q5_r14) (.leaf zeroRow))))) (.node (.node (.node (.node (.leaf psdQ1_q5_r1) (.leaf zeroRow)) (.node (.leaf psdQ1_q5_r9) (.leaf zeroRow))) (.node (.node (.leaf psdQ1_q5_r5) (.leaf zeroRow)) (.node (.leaf psdQ1_q5_r13) (.leaf zeroRow)))) (.node (.node (.node (.leaf psdQ1_q5_r3) (.leaf zeroRow)) (.node (.leaf psdQ1_q5_r11) (.leaf zeroRow))) (.node (.node (.leaf psdQ1_q5_r7) (.leaf zeroRow)) (.node (.leaf psdQ1_q5_r15) (.leaf zeroRow))))))

private def outY0_q5 : BinTree ℕ := (.node (.node (.node (.node (.leaf 1838) (.leaf 0)) (.node (.leaf 2030) (.leaf 0))) (.node (.node (.leaf 10001) (.leaf 12)) (.leaf 0))) (.node (.node (.node (.leaf 0) (.leaf 101)) (.leaf 0)) (.node (.node (.leaf 7673) (.leaf 0)) (.node (.leaf 0) (.leaf 8)))))
private def outY1_q5 : BinTree ℕ := (.node (.node (.node (.node (.leaf 1838) (.leaf 0)) (.node (.leaf 2030) (.leaf 0))) (.node (.node (.leaf 33320) (.leaf 12)) (.node (.leaf 8214) (.leaf 0)))) (.node (.node (.node (.leaf 25077) (.leaf 101)) (.node (.leaf 6176) (.leaf 0))) (.node (.node (.leaf 30662) (.leaf 0)) (.node (.leaf 0) (.leaf 8)))))

private def subCuts_q5_p0 : List SubCut := [⟨967, 131073, 2251816993685504⟩]
private def subCuts_q5_p1 : List SubCut := [⟨69, 562958543552512, 950752457354798343677266493440⟩, ⟨31975, 196608, 3940709804408832⟩, ⟨5358, 562949954404352, 950752457281042893060863557632⟩, ⟨20427, 983040, 35466388239679488⟩]
private def subCuts_q5_p2 : List SubCut := [⟨13166, 158458742917061955555694870528, 17538287260996626559269823322505111116235597021184⟩, ⟨15092, 158458742880168467408275767296, 17538287260996605790082389183194596994250280140800⟩, ⟨9541, 3940714099376128, 9982900803774903199738193903616⟩, ⟨7111, 1109196693088255399102874779648, 181228968325519988958444380750834397308542231904256⟩, ⟨9119, 562962838454272, 1109211200419433688859799322624⟩, ⟨20971, 17538287256913217387031127621375847288041422848000, 197889890815279893389980273198204120714512620655501211209735369762711404544⟩]
private def subCuts_q5_p3 : List SubCut := [⟨983, 4294840320, 18446744069414453248⟩, ⟨32316, 158458742880168748878957510656, 17538287260996605790082389183157703506102861037568⟩, ⟨922, 844433520984064, 1109211200382571726390815490048⟩, ⟨10994, 158458742880172126630218432512, 17538287260996605798956078786513173016981255618560⟩, ⟨1889, 3096224744472576, 8715230858409265707218944000000⟩, ⟨6196, 22236858172702720, 131679215364041591575065900482560⟩, ⟨7532, 17538019647970835019553412267795101184365586939904, 197889890769205765784986504017864941407893308319615137476650323902273028096⟩, ⟨9955, 844433520197632, 1109211200382540200712380219392⟩]
private def subCuts_q5_p4 : List SubCut := [⟨9818, 8257552, 575906589987176448⟩, ⟨1558, 2814749839065104, 8715230858423533328541882908672⟩, ⟨15804, 107872272, 16681024598312878080⟩, ⟨12333, 131088, 3940709937577984⟩, ⟨2615, 35465847191240720, 162103293966429636240724251770880⟩, ⟨15259, 125698064, 17869993041880547328⟩]
private def subCuts_q5_p5 : List SubCut := [⟨154, 134282425879103912496955118748475590630732987257872074413541645371755593728, 2933010881726469848458635935025387047660280006540901507130027565188586012672⟩, ⟨13274, 3329097984, 16681024602339409920⟩, ⟨274, 158459951805991459784416428032, 20461335137829373430451608450345927056027088191488⟩, ⟨5103, 1208925819614629174837248, 2923047876832767631653988406712925884201074294784⟩, ⟨11086, 917760, 35466392392040448⟩]
private def subCuts_q5_p6 : List SubCut := [⟨413, 2923047876152202897891339642263544141032401797120, 21202488301637131434640744600896111121978629659230625608044629386618339328⟩, ⟨351, 79228162514264900552088223744, 2923047876152202898762863937251683062425692536832⟩, ⟨12774, 139264, 3940713964109824⟩]
private def subCuts_q5_p9 : List SubCut := [⟨90, 3940709804409344, 9982900803774903199742069440512⟩, ⟨100, 131584, 3940713687285760⟩, ⟨68, 1109211200175473915164086895104, 184152016240464365479509380194602019650130581258240⟩, ⟨88, 3940713132589568, 9982900803791548757952016809984⟩]
private def subCuts_q5_p10 : List SubCut := [⟨10, 3883810816, 17869993045630255104⟩, ⟨9, 17869993045630271488, 5192217629163331627595024402612224⟩, ⟨11, 3533748049450102960446188720065524554022131083836395462950997704596127744, 24736236351087234395086928936412122192894944727270708605432803996424077312⟩, ⟨10, 24736236351087234395086930397913759523797862930955541321715823652356620288, 222626127166367830820461547904574531519798711807177240778776375069593436160⟩, ⟨10, 3940713687302144, 9982900803755844238248165376000⟩, ⟨10, 14298365930406559744, 4695291010284559253912495069200384⟩, ⟨11, 147456, 3940713687285760⟩]
private def subCuts_q5_p15 : List SubCut := [⟨8, 3329130496, 16681024601507889152⟩, ⟨7, 16681024601507921920, 5029955876416259572611495310000128⟩, ⟨8, 5300595114228487290029484759306805738946696777027181704789584249956204544, 24736236351087234395086928936412122192894944727270708605432803996424077312⟩, ⟨7, 26503083415865618724670226437155040708722428624146327563554410197716697088, 222626127166367830820461547904574531519798711807177240778776375069592387584⟩]
private def emptySub : List SubCut := []
private def subCuts_q5 : BinTree (List SubCut) := (.node (.node (.node (.node (.leaf subCuts_q5_p0) (.leaf emptySub)) (.node (.leaf subCuts_q5_p4) (.leaf emptySub))) (.node (.node (.leaf subCuts_q5_p2) (.leaf subCuts_q5_p10)) (.node (.leaf subCuts_q5_p6) (.leaf emptySub)))) (.node (.node (.node (.leaf subCuts_q5_p1) (.leaf subCuts_q5_p9)) (.node (.leaf subCuts_q5_p5) (.leaf emptySub))) (.node (.node (.leaf subCuts_q5_p3) (.leaf emptySub)) (.node (.leaf emptySub) (.leaf subCuts_q5_p15)))))

def cert_q5_43_200 : DistCert3 43 200 where
  rk1 := 5
  psdL1 := psdL1_q5
  psdQ1 := psdQ1_q5
  outY0 := outY0_q5
  outY1 := outY1_q5
  subCuts := subCuts_q5

private theorem checkPsd_q5 : checkPsdBlock spec5.np cert_q5_43_200.rk1 cert_q5_43_200.psdL1 cert_q5_43_200.psdQ1 = true := by
  decide +kernel

private theorem checkCut_q5_p0 : checkSubCutsAt2 spec5 cert_q5_43_200.subCuts (0, 0) = true := by
  decide +kernel

private theorem checkCut_q5_p1 : checkSubCutsAt2 spec5 cert_q5_43_200.subCuts (1, 5) = true := by
  decide +kernel

private theorem checkCut_q5_p2 : checkSubCutsAt2 spec5 cert_q5_43_200.subCuts (2, 4) = true := by
  decide +kernel

private theorem checkCut_q5_p3 : checkSubCutsAt2 spec5 cert_q5_43_200.subCuts (2, 5) = true := by
  decide +kernel

private theorem checkCut_q5_p4 : checkSubCutsAt2 spec5 cert_q5_43_200.subCuts (3, 3) = true := by
  decide +kernel

private theorem checkCut_q5_p5 : checkSubCutsAt2 spec5 cert_q5_43_200.subCuts (3, 4) = true := by
  decide +kernel

private theorem checkCut_q5_p6 : checkSubCutsAt2 spec5 cert_q5_43_200.subCuts (3, 5) = true := by
  decide +kernel

private theorem checkCut_q5_p9 : checkSubCutsAt2 spec5 cert_q5_43_200.subCuts (4, 4) = true := by
  decide +kernel

private theorem checkCut_q5_p10 : checkSubCutsAt2 spec5 cert_q5_43_200.subCuts (4, 5) = true := by
  decide +kernel

private theorem checkCut_q5_p15 : checkSubCutsAt2 spec5 cert_q5_43_200.subCuts (5, 5) = true := by
  decide +kernel

private theorem checkAllCuts_q5 : checkAllCuts3 spec5 cert_q5_43_200 = true := by
  change validPairs5.all (checkSubCutsAt2 spec5 cert_q5_43_200.subCuts) = true
  unfold validPairs5
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  refine ⟨checkCut_q5_p0, checkCut_q5_p1, checkCut_q5_p2, checkCut_q5_p3, checkCut_q5_p4, checkCut_q5_p5, checkCut_q5_p6, by decide +kernel, by decide +kernel, checkCut_q5_p9, checkCut_q5_p10, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, checkCut_q5_p15⟩

private theorem checkTri_q5_h0 : checkTripleSlice3 spec5 cert_q5_43_200 (0, 0) = true := by
  decide +kernel

private theorem checkTri_q5_h1 : checkTripleSlice3 spec5 cert_q5_43_200 (1, 5) = true := by
  decide +kernel

private theorem checkTri_q5_h2 : checkTripleSlice3 spec5 cert_q5_43_200 (2, 4) = true := by
  decide +kernel

private theorem checkTri_q5_h3 : checkTripleSlice3 spec5 cert_q5_43_200 (2, 5) = true := by
  decide +kernel

private theorem checkTri_q5_h4 : checkTripleSlice3 spec5 cert_q5_43_200 (3, 3) = true := by
  decide +kernel

private theorem checkTri_q5_h5 : checkTripleSlice3 spec5 cert_q5_43_200 (3, 4) = true := by
  decide +kernel

private theorem checkTri_q5_h6 : checkTripleSlice3 spec5 cert_q5_43_200 (3, 5) = true := by
  decide +kernel

private theorem checkTri_q5_h7 : checkTripleSlice3 spec5 cert_q5_43_200 (4, 4) = true := by
  decide +kernel

private theorem checkTri_q5_h8 : checkTripleSlice3 spec5 cert_q5_43_200 (4, 5) = true := by
  decide +kernel

private theorem checkTri_q5_h9 : checkTripleSlice3 spec5 cert_q5_43_200 (5, 5) = true := by
  decide +kernel

private theorem checkAllTriples_q5 : checkAllTriples3 spec5 cert_q5_43_200 = true := by
  change halfValidPairs5.all (checkTripleSlice3 spec5 cert_q5_43_200) = true
  unfold halfValidPairs5
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨checkTri_q5_h0, checkTri_q5_h1, checkTri_q5_h2, checkTri_q5_h3, checkTri_q5_h4, checkTri_q5_h5, checkTri_q5_h6, checkTri_q5_h7, checkTri_q5_h8, checkTri_q5_h9⟩

/-- **Exact finite-`n` zero-blowup `q = 5` theorem (`α = 43/200 = 0.21500`, `n / r ≥ 4.6512`).** -/
theorem dist_flag_q5_43_200 {n r : ℕ} (G : CH.Digraph)
    (hn : 0 < n) (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r)
    (hbound : 43 * n ≤ 200 * r) :
    CH.HasDirectedCycleAtMost G n 5 :=
  dist_flag_univ_n3 spec5 cert_q5_43_200 (by decide) checkPsd_q5 checkAllCuts_q5 checkAllTriples_q5 n r G hn hloop hdeg hbound

/-- info: 'LeanCH.DistFlagUniv.dist_flag_q5_43_200' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dist_flag_q5_43_200

end LeanCH.DistFlagUniv
