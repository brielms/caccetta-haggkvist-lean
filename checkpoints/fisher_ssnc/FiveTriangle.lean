import checkpoints.fisher_ssnc.FiveGram
import checkpoints.fisher_ssnc.FiveEval0
import checkpoints.fisher_ssnc.FiveEval1
import checkpoints.fisher_ssnc.FiveEval2
import checkpoints.fisher_ssnc.FiveEval3
import checkpoints.fisher_ssnc.FiveEval4
import checkpoints.fisher_ssnc.FiveEval5
import checkpoints.fisher_ssnc.FiveEval6
import checkpoints.fisher_ssnc.FiveEval7

namespace LeanCH.Fisher.Five
open Data OrbitData Checked LeanCH.DistFlagN4
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem reps0Ok : reps0.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps0, List.all_cons, List.all_nil, neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7, neg8, neg9, neg10, neg11, neg12, neg13, neg14, Bool.and_self]
private theorem reps80Ok : reps80.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps80, List.all_cons, List.all_nil, neg15, neg16, neg17, neg18, neg19, neg20, Bool.and_self]
private theorem reps112Ok : reps112.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps112, List.all_cons, List.all_nil, neg21, neg22, neg23, Bool.and_self]
private theorem reps84Ok : reps84.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps84, List.all_cons, List.all_nil, neg24, neg25, neg26, neg27, neg28, neg29, neg30, neg31, neg32, neg33, neg34, neg35, neg36, neg37, neg38, Bool.and_self]
private theorem reps340Ok : reps340.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps340, List.all_cons, List.all_nil, neg39, neg40, neg41, neg42, neg43, Bool.and_self]
private theorem reps148Ok : reps148.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps148, List.all_cons, List.all_nil, neg44, neg45, neg46, Bool.and_self]
private theorem reps420Ok : reps420.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps420, List.all_cons, List.all_nil, neg47, Bool.and_self]
private theorem reps88Ok : reps88.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps88, List.all_cons, List.all_nil, neg48, neg49, neg50, neg51, neg52, neg53, Bool.and_self]
private theorem reps344Ok : reps344.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps344, List.all_cons, List.all_nil, neg54, neg55, neg56, Bool.and_self]
private theorem reps360Ok : reps360.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps360, List.all_cons, List.all_nil, neg57, neg58, Bool.and_self]
private theorem reps1Ok : reps1.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps1, List.all_cons, List.all_nil, neg59, neg60, neg61, neg62, neg63, neg64, neg65, neg66, neg67, neg68, neg69, neg70, neg71, neg72, neg73, neg74, neg75, neg76, neg77, neg78, neg79, neg80, neg81, neg82, neg83, neg84, neg85, neg86, neg87, neg88, neg89, neg90, neg91, neg92, neg93, neg94, neg95, neg96, neg97, Bool.and_self]
private theorem reps81Ok : reps81.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps81, List.all_cons, List.all_nil, neg98, neg99, neg100, neg101, neg102, neg103, neg104, neg105, neg106, neg107, neg108, neg109, neg110, neg111, neg112, neg113, neg114, neg115, neg116, neg117, neg118, neg119, Bool.and_self]
private theorem reps5Ok : reps5.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps5, List.all_cons, List.all_nil, neg120, neg121, neg122, neg123, neg124, neg125, neg126, neg127, neg128, neg129, neg130, neg131, neg132, neg133, neg134, neg135, neg136, neg137, neg138, neg139, neg140, neg141, neg142, neg143, neg144, neg145, neg146, neg147, neg148, neg149, Bool.and_self]
private theorem reps21Ok : reps21.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps21, List.all_cons, List.all_nil, neg150, neg151, neg152, neg153, neg154, neg155, neg156, neg157, neg158, neg159, neg160, neg161, neg162, neg163, neg164, neg165, neg166, neg167, neg168, neg169, neg170, neg171, neg172, neg173, neg174, neg175, neg176, neg177, neg178, neg179, neg180, neg181, neg182, neg183, neg184, neg185, neg186, neg187, neg188, neg189, neg190, neg191, neg192, neg193, Bool.and_self]
private theorem reps69Ok : reps69.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps69, List.all_cons, List.all_nil, neg194, neg195, neg196, neg197, neg198, neg199, neg200, neg201, neg202, Bool.and_self]
private theorem reps85Ok : reps85.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps85, List.all_cons, List.all_nil, neg203, neg204, neg205, neg206, neg207, neg208, neg209, neg210, neg211, neg212, neg213, neg214, neg215, neg216, neg217, neg218, Bool.and_self]
private theorem reps341Ok : reps341.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps341, List.all_cons, List.all_nil, neg219, neg220, neg221, neg222, neg223, neg224, neg225, neg226, neg227, Bool.and_self]
private theorem reps1365Ok : reps1365.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps1365, List.all_cons, List.all_nil, neg228, neg229, neg230, neg231, neg232, Bool.and_self]
private theorem reps117Ok : reps117.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps117, List.all_cons, List.all_nil, neg233, neg234, neg235, neg236, neg237, neg238, neg239, neg240, neg241, neg242, Bool.and_self]
private theorem reps149Ok : reps149.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps149, List.all_cons, List.all_nil, neg243, neg244, neg245, neg246, neg247, neg248, neg249, Bool.and_self]
private theorem reps181Ok : reps181.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps181, List.all_cons, List.all_nil, neg250, neg251, neg252, neg253, neg254, Bool.and_self]
private theorem reps361Ok : reps361.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps361, List.all_cons, List.all_nil, neg255, neg256, neg257, neg258, Bool.and_self]
private theorem reps681Ok : reps681.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps681, List.all_cons, List.all_nil, neg259, neg260, neg261, Bool.and_self]
private theorem reps6Ok : reps6.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps6, List.all_cons, List.all_nil, neg262, neg263, neg264, neg265, neg266, neg267, neg268, neg269, neg270, neg271, neg272, neg273, neg274, neg275, neg276, neg277, neg278, neg279, neg280, neg281, neg282, neg283, neg284, neg285, neg286, neg287, neg288, neg289, neg290, neg291, neg292, Bool.and_self]
private theorem reps70Ok : reps70.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps70, List.all_cons, List.all_nil, neg293, neg294, neg295, neg296, neg297, neg298, neg299, neg300, neg301, Bool.and_self]
private theorem reps86Ok : reps86.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps86, List.all_cons, List.all_nil, neg302, neg303, neg304, neg305, neg306, neg307, neg308, neg309, neg310, neg311, neg312, neg313, neg314, neg315, neg316, neg317, neg318, Bool.and_self]
private theorem reps150Ok : reps150.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps150, List.all_cons, List.all_nil, neg319, neg320, neg321, neg322, neg323, Bool.and_self]
private theorem reps10Ok : reps10.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps10, List.all_cons, List.all_nil, neg324, neg325, neg326, neg327, neg328, neg329, neg330, neg331, neg332, neg333, neg334, neg335, neg336, neg337, neg338, neg339, neg340, neg341, Bool.and_self]
private theorem reps74Ok : reps74.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps74, List.all_cons, List.all_nil, neg342, neg343, neg344, neg345, neg346, neg347, Bool.and_self]
private theorem reps90Ok : reps90.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps90, List.all_cons, List.all_nil, neg348, neg349, neg350, neg351, neg352, neg353, neg354, neg355, neg356, Bool.and_self]
private theorem reps346Ok : reps346.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps346, List.all_cons, List.all_nil, neg357, neg358, neg359, neg360, neg361, Bool.and_self]
private theorem reps122Ok : reps122.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps122, List.all_cons, List.all_nil, neg362, neg363, neg364, neg365, neg366, neg367, neg368, Bool.and_self]
private theorem reps138Ok : reps138.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps138, List.all_cons, List.all_nil, neg369, neg370, neg371, Bool.and_self]
private theorem reps154Ok : reps154.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps154, List.all_cons, List.all_nil, neg372, neg373, neg374, Bool.and_self]
private theorem reps410Ok : reps410.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps410, List.all_cons, List.all_nil, neg375, neg376, Bool.and_self]
private theorem reps426Ok : reps426.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps426, List.all_cons, List.all_nil, neg377, neg378, Bool.and_self]
private theorem reps186Ok : reps186.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps186, List.all_cons, List.all_nil, neg379, neg380, neg381, neg382, Bool.and_self]
private theorem reps1498Ok : reps1498.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps1498, List.all_cons, List.all_nil, neg383, Bool.and_self]
private theorem reps1530Ok : reps1530.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps1530, List.all_cons, List.all_nil, neg384, Bool.and_self]
private theorem reps30Ok : reps30.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps30, List.all_cons, List.all_nil, neg385, neg386, neg387, neg388, neg389, neg390, neg391, neg392, neg393, neg394, neg395, neg396, neg397, neg398, neg399, neg400, neg401, Bool.and_self]
private theorem reps1374Ok : reps1374.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps1374, List.all_cons, List.all_nil, neg402, neg403, Bool.and_self]
private theorem reps3Ok : reps3.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps3, List.all_cons, List.all_nil, neg404, neg405, neg406, neg407, neg408, neg409, neg410, neg411, neg412, neg413, neg414, neg415, neg416, neg417, neg418, Bool.and_self]
private theorem reps23Ok : reps23.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps23, List.all_cons, List.all_nil, neg419, neg420, neg421, neg422, neg423, neg424, neg425, neg426, neg427, neg428, neg429, neg430, neg431, neg432, neg433, neg434, neg435, neg436, Bool.and_self]
private theorem reps343Ok : reps343.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps343, List.all_cons, List.all_nil, neg437, neg438, neg439, Bool.and_self]
private theorem reps1367Ok : reps1367.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps1367, List.all_cons, List.all_nil, neg440, neg441, neg442, Bool.and_self]
private theorem reps363Ok : reps363.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps363, List.all_cons, List.all_nil, neg443, neg444, Bool.and_self]
private theorem reps683Ok : reps683.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps683, List.all_cons, List.all_nil, neg445, Bool.and_self]
private theorem reps2027Ok : reps2027.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps2027, List.all_cons, List.all_nil, neg446, Bool.and_self]
private theorem reps63Ok : reps63.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps63, List.all_cons, List.all_nil, neg447, neg448, neg449, neg450, neg451, neg452, neg453, Bool.and_self]
private theorem reps1407Ok : reps1407.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps1407, List.all_cons, List.all_nil, neg454, neg455, Bool.and_self]
private theorem reps4095Ok : reps4095.all (symNeg (cert.raw 171 500)) = true := by
  simp only [reps4095, List.all_cons, List.all_nil, neg456, Bool.and_self]
private theorem rep_ok : catalog.reps.all (fun l => l.all (symNeg (cert.raw 171 500))) = true := by
  simp only [catalog,repTable,BinTree.all,List.all_nil,reps0Ok, reps80Ok, reps112Ok, reps84Ok, reps340Ok, reps148Ok, reps420Ok, reps88Ok, reps344Ok, reps360Ok, reps1Ok, reps81Ok, reps5Ok, reps21Ok, reps69Ok, reps85Ok, reps341Ok, reps1365Ok, reps117Ok, reps149Ok, reps181Ok, reps361Ok, reps681Ok, reps6Ok, reps70Ok, reps86Ok, reps150Ok, reps10Ok, reps74Ok, reps90Ok, reps346Ok, reps122Ok, reps138Ok, reps154Ok, reps410Ok, reps426Ok, reps186Ok, reps1498Ok, reps1530Ok, reps30Ok, reps1374Ok, reps3Ok, reps23Ok, reps343Ok, reps1367Ok, reps363Ok, reps683Ok, reps2027Ok, reps63Ok, reps1407Ok, reps4095Ok,Bool.and_self]

/-- Exact finite triangle bound from five-vertex flags, including repeated vertices. -/
theorem ch_q3_171_500 {n r : ℕ} (G : CH.Digraph) (hn : 0 < n) (hl : CH.Loopless G n)
    (hd : CH.MinOutdegreeAtLeast G n r) (hr : 171 * n ≤ 500 * r) : CH.HasDirectedCycleAtMost G n 3 := by
  apply triangle_of_catalog cert catalog tripleGram singleGram rep_ok _ n r G hn hl hd hr
  intro a b c
  cases a <;> cases b <;> cases c
  · exact scan000
  · exact scan001
  · exact scan002
  · exact scan003
  · exact scan010
  · exact scan011
  · exact scan012
  · exact scan013
  · exact scan020
  · exact scan021
  · exact scan022
  · exact scan023
  · exact scan030
  · exact scan031
  · exact scan032
  · exact scan033
  · exact scan100
  · exact scan101
  · exact scan102
  · exact scan103
  · exact scan110
  · exact scan111
  · exact scan112
  · exact scan113
  · exact scan120
  · exact scan121
  · exact scan122
  · exact scan123
  · exact scan130
  · exact scan131
  · exact scan132
  · exact scan133
  · exact scan200
  · exact scan201
  · exact scan202
  · exact scan203
  · exact scan210
  · exact scan211
  · exact scan212
  · exact scan213
  · exact scan220
  · exact scan221
  · exact scan222
  · exact scan223
  · exact scan230
  · exact scan231
  · exact scan232
  · exact scan233
  · exact scan300
  · exact scan301
  · exact scan302
  · exact scan303
  · exact scan310
  · exact scan311
  · exact scan312
  · exact scan313
  · exact scan320
  · exact scan321
  · exact scan322
  · exact scan323
  · exact scan330
  · exact scan331
  · exact scan332
  · exact scan333

/-- info: 'LeanCH.Fisher.Five.ch_q3_171_500' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ch_q3_171_500

end LeanCH.Fisher.Five
