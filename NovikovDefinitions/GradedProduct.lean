module

public import NovikovDefinitions.ProjectionWeightedProduct

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

def sideLetterSign (s : Side) (a : OperatorLetter) : ℤ :=
  if a.side = s ∧ (a.kind = .H ∨ a.kind = .L ∨ a.kind = .D) then -1 else 1

def sideWordSign (s : Side) (w : OperatorWord) : ℤ := (w.map (sideLetterSign s)).prod

end Novikov.PathCalculus

namespace Novikov.IntegratedWords

open Novikov.PathCalculus

def sideParityRaw (s : Side) (a : RawSeries) : RawSeries := fun m =>
  (a m).map fun q => {q with multiplier := fun u => (sideWordSign s q.word : ℝ) * q.multiplier u}

end Novikov.IntegratedWords
