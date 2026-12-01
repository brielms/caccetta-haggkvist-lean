import checkpoints.laws_external_20261130.results.ext_registered_terminal
open LeanCH.BR
private def rows : List (List ℕ × ℕ) := [
  ([14, 15, 15, 13, 15, 12],13),
  ([14, 16, 13, 14, 15, 12],13),
  ([14, 15, 15, 15, 14, 12],12),
  ([14, 15, 16, 14, 14, 12],12),
  ([14, 15, 17, 13, 14, 12],12),
  ([14, 16, 14, 15, 14, 12],12),
  ([14, 15, 15, 13, 15, 13],12),
  ([14, 15, 15, 14, 14, 13],12),
  ([14, 15, 15, 15, 13, 13],12),
  ([14, 15, 16, 13, 14, 13],12),
  ([14, 16, 13, 14, 15, 13],12),
  ([14, 16, 13, 15, 14, 13],12),
  ([14, 16, 14, 14, 14, 13],12),
  ([14, 16, 14, 15, 13, 13],12),
  ([14, 16, 15, 13, 14, 13],12),
  ([14, 17, 13, 14, 14, 13],12),
  ([14, 14, 14, 14, 15, 14],12),
  ([14, 14, 14, 15, 14, 14],12),
  ([14, 14, 14, 16, 13, 14],12),
  ([14, 14, 15, 14, 14, 14],12),
  ([14, 14, 15, 15, 13, 14],12),
  ([14, 15, 14, 14, 14, 14],12),
  ([14, 15, 14, 15, 13, 14],12),
  ([14, 15, 14, 16, 12, 14],12),
  ([14, 16, 13, 15, 13, 14],12),
  ([14, 16, 13, 16, 12, 14],12),
  ([14, 14, 14, 14, 14, 16],11)]
#eval do
  for (ws,last) in rows do
    let packed := ExtShellPackingPattern.packingPat 14 14 ws last
    let first := ExtFirstTwoPattern.firstTwoPat 14 14 ws last
    let donor := ExtShiftedDonorPattern.donorPat 14 14 ws last
    let tri := ExtTriangularPattern.triPat 14 14 ws last
    let high := ExtFlatWideBankPattern.highBankPat 14 14 ws last
    let shield := ExtFlatWideBankPattern.shieldDonorPat 14 14 ws last
    let reverse := ExtReverseDonorPattern.reversePat 14 14 ws last
    let two := ExtTwoSpeedPattern.twoSpeedPat 14 14 ws last
    let terminal := ExtTerminalDonorPattern.terminalPat 14 14 ws last
    IO.println s!"{ws}|{last}|{packed}|{first}|{donor}|{tri}|{high}|{shield}|{reverse}|{two}|{terminal}"
#print axioms ExtRegisteredTerminal.bound_sound
