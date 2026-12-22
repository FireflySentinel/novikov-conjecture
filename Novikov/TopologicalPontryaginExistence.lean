module

public import Novikov.PontryaginTangentComparison
public import Novikov.StableSmoothing.Pontryagin

@[expose] public section

noncomputable section

namespace Novikov.PontryaginDef

theorem exists_normalizedPontryagin (i : ℕ) :
    ∃ c : StableCochain (4*(i+1)), IsStableCocycle c ∧ NormalizedPontryagin i c :=
  StableSmoothing.exists_normalizedGermPontryagin i

theorem stableCochain_classes_eq (i : ℕ) {c c' : StableCochain (4*(i+1))}
    (hc : IsStableCocycle c) (hn : NormalizedPontryagin i c)
    (hc' : IsStableCocycle c') (hn' : NormalizedPontryagin i c') :
    simplicialFreeCohomologyClass (stableCochainDesc c' hc') =
      simplicialFreeCohomologyClass (stableCochainDesc c hc) :=
  StableSmoothing.germPontryagin_classes_eq i hc hn hc' hn'

end Novikov.PontryaginDef
