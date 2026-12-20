module

public import NovikovDefinitions.DefectWords

@[expose] public section

noncomputable section

namespace Novikov.IntegratedWords

open Novikov.PathCalculus Novikov.Formal

def smulRaw (r : ℝ) (a : RawSeries) : RawSeries := fun m =>
  (a m).map fun q => {q with multiplier := fun u => r * q.multiplier u}

def intervalCutoffRaw (k : OperatorKind) (hk : k.intervalCount = 1)
    (s : Side) (a : ℝ) (j : ℕ) : RawSeries := fun m =>
  if hm : m = 1 then
    [⟨[⟨k,s⟩],by simpa [wordIntervals,hk] using hm.symm,
      fun u => a * iteratedDeriv j cutoff (totalTime u)⟩]
  else []

def homotopySideRaw (s : Side) : RawSeries := intervalCutoffRaw .H rfl s (-1) 0

def remainderSideRaw (s : Side) : RawSeries := intervalCutoffRaw .K rfl s (-1) 1

def remainderRaw : RawSeries := mulRaw (remainderSideRaw .y) (remainderSideRaw .x)

end Novikov.IntegratedWords
