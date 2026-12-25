import Lean

namespace StrictLearnedRanker

private def weights : Array (Array Int) := #[#[5794, 2223, 6616, 77231, 18477, 39110, -24644, -58134, 428245, 17196, 44349, 28157, -4510, -78899], #[7094, -5218, -3071, -52685, 63892, -74497, -49003, 50001, 150354, 15310, -110252, -48232, 20939, -47024], #[11447, -11560, -13093, -151034, 77666, -97140, -120562, -94092, 704856, -186586, -221810, -320449, -127020, 29661], #[6644, -5936, -3578, -113497, 75692, -105920, -15652, 43756, 624735, -138984, 3809, -160825, -84668, 12764], #[-4584, -5890, -7548, 34633, -27993, 34812, -84705, -28361, -842669, 3336, 51009, 491747, -142129, -18122], #[718, -1748, 542, 22798, -13086, -6175, 743, 32357, -299112, -67794, -38162, 139103, -68724, -69551], #[29474, -10281, 25118, 259781, 109963, 197608, 14947, -141437, 611659, 189285, 179812, 1008591, -153551, -311601], #[2350, 1112, -4493, -19724, -23707, 21864, -32131, -46622, -295601, 49231, -32920, 158551, -62055, -54469]]
private def biases : Array Int := #[-1137789, -65891, 1586201, 67866, 1608903, 560665, -3953671, 665214]
private def outputWeights : Array Int := #[192181, -314468, -1049234, -545476, 557175, 138865, 1350500, 154537]
private def outputBias : Int := -1711039653697

def score (features : Array Nat) : Int := Id.run do
  if features.size != 14 then return 0
  let mut result := outputBias
  for j in [:8] do
    let row := weights[j]!
    let mut hidden := biases[j]!
    for i in [:14] do
      hidden := hidden + row[i]! * Int.ofNat (features[i]!)
    result := result + outputWeights[j]! * max 0 hidden
  return result

end StrictLearnedRanker

run_cmd do
  if StrictLearnedRanker.score #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] != (-2335257497779 : Int) then throwError "frozen score parity failed 0"
  if StrictLearnedRanker.score #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] != (-2273334377708 : Int) then throwError "frozen score parity failed 1"
  if StrictLearnedRanker.score #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] != (13056956452636 : Int) then throwError "frozen score parity failed 2"
  if StrictLearnedRanker.score #[37, 43, 37, 2, 8, 8, 8, 5, 1, 8, 8, 2, 6, 0] != (4700193661168 : Int) then throwError "frozen score parity failed 3"

