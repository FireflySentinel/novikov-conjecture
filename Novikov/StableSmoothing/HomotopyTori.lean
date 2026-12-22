module

public import Novikov.WallSurgery.Tori.Basic
import Novikov.WallSurgery.Tori.Assembly

@[expose] public section

noncomputable section

namespace Novikov.StableSmoothing

theorem relTorusEquivalent_standard_of_coveringInvariant_zero (σ : TorusCoverStructure 0 6)
    (hσ : IsRelTorusStructure σ) (hi : IsCoveringInvariant σ) :
    RelTorusEquivalent σ (standardTorusStructure 0 6) :=
  WallSurgery.Tori.relTorusEquivalent_standard_of_coveringInvariant_zero_of_surgery σ hσ hi

theorem finite_coveringInvariant_relTorusStructures {k n : ℕ} (h : k + n = 6) (hk : 1 ≤ k)
    (hk' : k ≤ 4) :
    ∃ S : Finset (TorusCoverStructure k n), ∀ σ : TorusCoverStructure k n, IsRelTorusStructure σ →
      IsCoveringInvariant σ → ∃ τ ∈ S, RelTorusEquivalent σ τ :=
  WallSurgery.Tori.finite_coveringInvariant_relTorusStructures_of_surgery h hk hk'

end Novikov.StableSmoothing
