module

public import Novikov.WallSurgery.Odd.LevelPush
public import Novikov.WallSurgery.Odd.LevelDescending
public import Novikov.SmoothCobordism.Slide.Elimination
public import Novikov.WallSurgery.Normal.Basic

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.WallSurgery.Normal
open Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel RelativeCobordism
  HandleSphere)
open Novikov.SmoothCobordism.RelativeCobordism
  Novikov.SmoothCobordism.RelativeCobordism.MorseFunction
  Novikov.SmoothCobordism.RelativeCobordism.MorseFunction.GradientLikeField
  Novikov.SmoothCobordism.Rearrange Novikov.SmoothCobordism.Slide
  Novikov.SmoothCobordism.LevelGroup

universe u

section Level

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (2 * k + 1))}
  {B : CompactManifold.{u} (closedModel (2 * k))} {c : RelativeCobordism V V' B}
  {g : c.MorseFunction} (η : g.GradientLikeField) {q : ℕ}
  {S : Set (closedBall (0 : EuclideanSpace ℝ (Fin q)) 1)}

include η in
theorem exists_homotopicRel_noncritical (hq : q < 2 * k + 2)
    (d : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, c.total))
    (hd : ∀ x, g (d x) ∈ Ioo (0 : ℝ) 1) (hS : IsClosed S) (hdS : ∀ x ∈ S, d x ∉ g.criticalPoints) :
    ∃ d' : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, c.total), d.HomotopicRel d' S ∧
      ∀ x, d' x ∈ g ⁻¹' Ioo (0 : ℝ) 1 \ g.criticalPoints := by
  have N₀o : IsOpen (g ⁻¹' Ioo (0 : ℝ) 1) := isOpen_Ioo.preimage g.contMDiff.continuous
  have Cf : g.criticalPoints.Finite := η.finite_criticalPoints
  have charts : ∀ x ∈ g ⁻¹' Ioo (0 : ℝ) 1 ∩ g.criticalPoints,
      ∃ φ : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin (2 * k + 2)) → c.total,
        IsOpenEmbedding φ ∧ φ 0 = x ∧
          ∀ z, φ z ∈ g ⁻¹' Ioo (0 : ℝ) 1 → (φ z ∈ g.criticalPoints ↔ z.2 = 0) := by
    rintro p ⟨-, hp⟩
    have hU : (g.criticalPoints \ {p})ᶜ ∈ 𝓝 p :=
      (Cf.sdiff.isClosed.isOpen_compl).mem_nhds fun h => h.2 rfl
    have dim : finrank ℝ ((Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) = 2 * k + 2 := by
      rw [finrank_prod, finrank_fin_fun, finrank_euclideanSpace_fin]
    obtain ⟨ψ, ψo, ψ0, ψU⟩ := exists_interior_chart (J := cobordismModel (2 * k + 1)) dim
      (g.isInteriorPoint_of_isCriticalPoint p hp) hU
    refine ⟨fun z => ψ z.2, ψo.comp (Homeomorph.uniqueProd _ _).isOpenEmbedding, ψ0,
      fun z _ => ⟨fun h => ?_, fun h => ?_⟩⟩
    · have e : ψ z.2 = p := by_contra fun hne => ψU z.2 ⟨h, hne⟩
      exact ψo.injective (e.trans ψ0.symm)
    · change ψ z.2 ∈ g.criticalPoints
      rw [h, ψ0]
      exact hp
  exact exists_homotopicRel_compl N₀o (N₀o.sdiff Cf.isClosed) hq charts d hd hS hdS

theorem exists_homotopicRel_levelDomain
    (hidx : ∀ p ∈ g.criticalPoints, p ∈ η.criticalOfIndex (k + 1)) {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hreg : ∀ p ∈ g.criticalPoints, g p ≠ a) (hq : q ≤ k)
    (d : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, c.total))
    (hd : ∀ x, d x ∈ g ⁻¹' Ioo (0 : ℝ) 1 \ g.criticalPoints) (hS : IsClosed S)
    (hdS : ∀ x ∈ S, g (d x) = a) :
    ∃ d' : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, c.total), d.HomotopicRel d' S ∧
      ∀ x, d' x ∈ levelDomain η a := by
  have No : IsOpen (g ⁻¹' Ioo (0 : ℝ) 1 \ g.criticalPoints) :=
    (isOpen_Ioo.preimage g.contMDiff.continuous).sdiff η.finite_criticalPoints.isClosed
  obtain ⟨Lo, d₁, h₁, d₁N⟩ := exists_avoid_leftHandSet (c := c) (f := g) η hidx ha No
    (fun x hx => hx) hq d hd hS hdS
  have d₁S (x) (hx : x ∈ S) : g (d₁ x) = a := by
    obtain ⟨H⟩ := h₁
    rw [← H.fst_eq_snd hx]
    exact hdS x hx
  have hidx' : ∀ p ∈ g.reverse.criticalPoints, p ∈ η.reverse.criticalOfIndex (k + 1) := by
    intro p hp
    rw [criticalPoints_reverse] at hp
    rw [criticalOfIndex_reverse η (by omega), show 2 * k + 2 - (k + 1) = k + 1 by omega]
    exact hidx p hp
  obtain ⟨-, d₂, h₂, d₂N⟩ := exists_avoid_leftHandSet (c := c.reverse) (f := g.reverse) η.reverse
    hidx' (a := 1 - a) ⟨by linarith [ha.2], by linarith [ha.1]⟩ Lo (fun x hx => by
      have m : g x ∈ Ioo (0 : ℝ) 1 := hx.1.1
      refine ⟨⟨show 0 < 1 - g x by linarith [m.2], show 1 - g x < 1 by linarith [m.1]⟩, ?_⟩
      rw [criticalPoints_reverse]
      exact hx.1.2) hq d₁ d₁N hS (fun x hx => show 1 - g (d₁ x) = 1 - a by rw [d₁S x hx])
  refine ⟨d₂, h₁.trans h₂, fun x => ?_⟩
  obtain ⟨⟨⟨m, -⟩, hleft⟩, hright⟩ := d₂N x
  rcases mem_levelDomain_or (ξ := η) hreg ha m with h | ⟨p, hp, hpa, hxp⟩ | ⟨p, hp, hpa, hxp⟩
  · exact h
  · exact (hleft ⟨p, hp, hpa, hxp⟩).elim
  · refine (hright ⟨p, by rwa [criticalPoints_reverse], show 1 - g p < 1 - a by linarith, ?_⟩).elim
    rw [leftHandSet_reverse]
    exact hxp

theorem exists_homotopicRel_level {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hreg : ∀ p ∈ g.criticalPoints, g p ≠ a)
    (d : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, c.total))
    (hd : ∀ x, d x ∈ levelDomain η a) (hdS : ∀ x ∈ S, g (d x) = a) :
    ∃ d' : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, c.total), d.HomotopicRel d' S ∧
      ∀ x, g (d' x) = a := by
  have timec : Continuous fun x => levelTime η a (d x) :=
    (continuousOn_levelTime hreg).comp_continuous d.continuous hd
  let e : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, c.total) :=
    ⟨fun x => levelPush η a (d x), (continuousOn_levelPush hreg).comp_continuous d.continuous hd⟩
  refine ⟨e, ⟨{ toFun := fun w => flow η ((w.1 : ℝ) * levelTime η a (d w.2)) (d w.2)
                continuous_toFun := (continuous_flow η).comp
                  (((continuous_subtype_val.comp continuous_fst).mul
                    (timec.comp continuous_snd)).prodMk (d.continuous.comp continuous_snd))
                map_zero_left := fun x => ?_
                map_one_left := fun x => ?_
                prop' := fun t x hx => ?_ }⟩, fun x => apply_levelPush (hd x)⟩
  · change flow η (0 * levelTime η a (d x)) (d x) = d x
    rw [zero_mul, flow_zero]
  · change flow η (1 * levelTime η a (d x)) (d x) = levelPush η a (d x)
    rw [one_mul]
    rfl
  · have e₀ : levelTime η a (d x) = 0 :=
      levelTime_eq hreg (show g (d x) ∈ Ioo (0 : ℝ) 1 by rw [hdS x hx]; exact ha)
        (by rw [flow_zero]; exact hdS x hx)
    change flow η ((t : ℝ) * levelTime η a (d x)) (d x) = d x
    rw [e₀, mul_zero, flow_zero]

theorem isConnectedMap_of_level (hind : ∀ l, l ≠ k + 1 → η.criticalOfIndex l = ∅) {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hreg : ∀ p ∈ g.criticalPoints, g p ≠ a) {M : Type u}
    [TopologicalSpace M] (j : C(M, c.total)) (hj : IsEmbedding j) (hr : range j = g ⁻¹' {a}) :
    IsConnectedMap k j := by
  intro q hq α
  have hidx : ∀ p ∈ g.criticalPoints, p ∈ η.criticalOfIndex (k + 1) := fun p hp => by
    by_cases h : η.index p hp = k + 1
    · exact ⟨hp, h⟩
    · have : p ∈ η.criticalOfIndex (η.index p hp) := ⟨hp, rfl⟩
      rw [hind _ h] at this
      exact this.elim
  have hS : IsClosed (range (sphereToBall (q := q))) :=
    (isCompact_range (continuous_subtype_val.subtype_mk _)).isClosed
  have hαS : ∀ x ∈ range (sphereToBall (q := q)), g (α.disc x) = a := by
    rintro _ ⟨z, rfl⟩
    rw [α.disc_sphere]
    have : j (α.sphere z) ∈ g ⁻¹' {a} := hr ▸ mem_range_self _
    exact this
  have keep (d d' : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, c.total))
      (h : d.HomotopicRel d' (range sphereToBall)) (hd : ∀ x ∈ range sphereToBall, g (d x) = a) :
      ∀ x ∈ range (sphereToBall (q := q)), g (d' x) = a := fun x hx => by
    obtain ⟨H⟩ := h
    rw [← H.fst_eq_snd hx]
    exact hd x hx
  obtain ⟨d₁, h₁, d₁I⟩ := exists_homotopicRel_interior c g ha α.disc hαS
  have d₁S := keep _ _ h₁ hαS
  obtain ⟨d₂, h₂, d₂N⟩ := exists_homotopicRel_noncritical η (show q < 2 * k + 2 by omega) d₁ d₁I
    hS fun x hx h => hreg _ h (d₁S x hx)
  have d₂S := keep _ _ h₂ d₁S
  obtain ⟨d₃, h₃, d₃D⟩ := exists_homotopicRel_levelDomain η hidx ha hreg hq d₂ d₂N hS d₂S
  obtain ⟨d₄, h₄, d₄L⟩ := exists_homotopicRel_level η ha hreg d₃ d₃D (keep _ _ h₃ d₂S)
  have total : α.disc.HomotopicRel d₄ (range sphereToBall) := ((h₁.trans h₂).trans h₃).trans h₄
  have mem (x) : d₄ x ∈ range j := by
    rw [hr]
    exact d₄L x
  let l : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, M) :=
    ⟨fun x => hj.toHomeomorph.symm ⟨d₄ x, mem x⟩,
      hj.toHomeomorph.symm.continuous.comp (d₄.continuous.subtype_mk _)⟩
  have jl (x) : j (l x) = d₄ x :=
    congrArg Subtype.val (hj.toHomeomorph.apply_symm_apply ⟨d₄ x, mem x⟩)
  refine ⟨l, fun z => hj.injective ?_, ?_⟩
  · obtain ⟨H⟩ := total
    rw [jl, show d₄ (sphereToBall z) = α.disc (sphereToBall z) from
      (H.fst_eq_snd ⟨z, rfl⟩).symm, α.disc_sphere]
  · have e : j.comp l = d₄ := ContinuousMap.ext jl
    rw [e]
    exact total.symm

end Level

end Novikov.WallSurgery.Odd
