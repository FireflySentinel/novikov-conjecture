module

public import NovikovDefinitions.Substitution
public import NovikovDefinitions.WordEvaluation

@[expose] public section

noncomputable section

namespace Novikov.IntegratedWords

open Novikov.PathCalculus Novikov.Formal.Ser

def zeroTimeRaw (l : List {w : OperatorWord // wordIntervals w=0}) : RawSeries :=
  fun m=>if h : m=0 then l.map fun w=>⟨w.1,w.2.trans h.symm,fun _=>1⟩ else []

def differentialLetters (s : Side) : {w : OperatorWord // wordIntervals w=0} := ⟨[⟨.D,s⟩],rfl⟩

def differentialRaw : RawSeries := zeroTimeRaw [differentialLetters .x,differentialLetters .y]

end Novikov.IntegratedWords
