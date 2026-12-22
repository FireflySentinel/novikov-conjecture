module

public import Novikov.WallSurgery.Tori.Final

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open StableSmoothing (TorusCoverStructure standardTorusStructure latticeScaling IsRelTorusStructure
  RelTorusEquivalent)

theorem relTorusEquivalent_standard_of_coveringInvariant_zero_of_surgery
    (σ : TorusCoverStructure 0 6) (hσ : IsRelTorusStructure σ)
    (hi : StableSmoothing.IsCoveringInvariant σ) :
    RelTorusEquivalent σ (standardTorusStructure 0 6) := by
  have gσ := isGoodStructure_of_rel hσ
  have gs := isGoodStructure_of_rel (isStandard_rel (k := 0) (n := 6))
  obtain ⟨y, hy⟩ := exists_isModelOf σ gσ (by norm_num)
  have hyi : IsCoveringInvariant y := fun l hl => by
    have gl := isGoodStructure_scaling gσ l hl
    obtain ⟨y', hy'⟩ := exists_isModelOf _ gl (by norm_num : 0 < 0 + 6)
    exact ⟨y', isStructureCover_of_isModelOf l hl hy hy',
      sEquiv_of_relTorusEquivalent hy' hy (hi l hl)⟩
  obtain ⟨y₀, hstd, hmod⟩ := exists_isStandard 0 6 (by norm_num)
  have e : SEquiv y y₀ := sEquiv_standard_of_coveringInvariant le_rfl (by decide) y y₀ hyi hstd
    hmod
  exact relTorusEquivalent_of_sEquiv gσ gs hy hmod e

theorem finite_coveringInvariant_relTorusStructures_of_surgery {k n : ℕ} (h : k + n = 6)
    (hk : 1 ≤ k) (hk' : k ≤ 4) :
    ∃ S : Finset (TorusCoverStructure k n), ∀ σ : TorusCoverStructure k n, IsRelTorusStructure σ →
      StableSmoothing.IsCoveringInvariant σ → ∃ τ ∈ S, RelTorusEquivalent σ τ := by
  classical
  obtain ⟨ι, fin, s, hs⟩ := exists_finite_sEquiv_representatives h hk hk'
  have := Fintype.ofFinite ι
  let Good (i : ι) (τ : TorusCoverStructure k n) : Prop :=
    IsRelTorusStructure τ ∧ ∃ y : StructureRep k n, IsModelOf τ y ∧ SEquiv (s i) y
  let rep (i : ι) : TorusCoverStructure k n :=
    if hc : ∃ τ, Good i τ then hc.choose else standardTorusStructure k n
  refine ⟨Finset.univ.image rep, fun σ hσ hi => ?_⟩
  have gσ := isGoodStructure_of_rel hσ
  obtain ⟨y, hy⟩ := exists_isModelOf σ gσ (by omega)
  have hyi : IsCoveringInvariant y := fun l hl => by
    have gl := isGoodStructure_scaling gσ l hl
    obtain ⟨y', hy'⟩ := exists_isModelOf _ gl (by omega : 0 < k + n)
    exact ⟨y', isStructureCover_of_isModelOf l hl hy hy',
      sEquiv_of_relTorusEquivalent hy' hy (hi l hl)⟩
  obtain ⟨i, e⟩ := hs y hyi
  have ex : ∃ τ, Good i τ := ⟨σ, hσ, y, hy, e⟩
  refine ⟨rep i, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
  have er : rep i = ex.choose := dite_eq_left ex
  obtain ⟨hτ, y', hy', e'⟩ := ex.choose_spec
  rw [er]
  exact relTorusEquivalent_of_sEquiv gσ (isGoodStructure_of_rel hτ) hy hy'
    (sEquiv_trans (sEquiv_symm e) e')

end Novikov.WallSurgery.Tori
