module

public import Novikov.WallSurgery.Tori.Tools
public import Novikov.WallSurgery.Tori.Cover

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

theorem exists_isStructureCover_general {k n : ℕ} (y : StructureRep k n) (l : Fin n → ℕ)
    (hl : ∀ i, l i ≠ 0) : ∃ y' : StructureRep k n, IsStructureCover l y' y := by
  obtain ⟨N', pr, f', hp⟩ := exists_pullbackCover (m := k + n) l hl y.manifold y.map
  obtain ⟨g, hg⟩ := y.isHomotopyEquiv
  obtain ⟨h, hh⟩ := exists_homotopyEquiv_pullback g (coverMap l) (isCoveringMap_coverMap l hl)
  obtain ⟨C', -⟩ := exists_coverCollar hl pr f' y.map hp y.collar
  have hgy : ∀ a, g.toFun a = y.map a := fun a => by rw [hg]
  let e : N' → {q : y.manifold × Target k n // g.toFun q.1 = coverMap l q.2} := fun q =>
    ⟨(pr q, f' q), (hgy _).trans (hp.2.1 q)⟩
  have hec : Continuous e := Continuous.subtype_mk (pr.continuous.prodMk f'.continuous) _
  have heb : Bijective e := by
    constructor
    · intro q q' hqq
      have h₁ : pr q = pr q' := congrArg (fun w => w.1.1) hqq
      have h₂ : f' q = f' q' := congrArg (fun w => w.1.2) hqq
      exact (hp.2.2 (pr q) (f' q) (hp.2.1 q)).unique ⟨rfl, rfl⟩ ⟨h₁.symm, h₂.symm⟩
    · rintro ⟨⟨a, z⟩, haz⟩
      obtain ⟨q, hq₁, hq₂⟩ := (hp.2.2 a z ((hgy a).symm.trans haz)).exists
      exact ⟨q, Subtype.ext (Prod.ext hq₁ hq₂)⟩
  have : CompactSpace {q : y.manifold × Target k n // g.toFun q.1 = coverMap l q.2} :=
    isCompact_iff_compactSpace.1 ((isClosed_eq (g.toFun.continuous.comp continuous_fst)
      ((coverMap l).continuous.comp continuous_snd)).isCompact)
  let E := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e heb) hec
  have bd : ∀ q ∈ (manifoldModel (k + n)).boundary N',
      ‖((f' q).1 : EuclideanSpace ℝ (Fin k))‖ = 1 := by
    intro q hq
    have h₁ : pr q ∈ (manifoldModel (k + n)).boundary y.manifold := by
      rw [← hp.1.preimage_boundary (by simp)] at hq
      exact hq
    have h₂ := y.norm_map _ h₁
    rw [hp.2.1] at h₂
    exact h₂
  refine ⟨⟨N', f', bd, C', E.toHomotopyEquiv.trans h, ?_⟩, pr, hp⟩
  exact ContinuousMap.ext fun q => hh (E q)

end Novikov.WallSurgery.Tori
