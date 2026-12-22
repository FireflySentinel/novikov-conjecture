module

public import Novikov.WallSurgery.Odd.HandleSurgeryData
public import Novikov.SmoothCobordism.Gluing

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel RelativeCobordism
  HandleSphere SurgeryTube Surgery openUnitBall handleCollar rimPoint)
open Novikov.WallSurgery.Normal

universe u

variable {k : ℕ} {V₀ V₁ : CompactManifold.{u} (manifoldModel (2 * k + 1))}
  {B₀ : CompactManifold.{u} (closedModel (2 * k))} {c : RelativeCobordism V₀ V₁ B₀}
  {V W : CompactManifold.{u} (manifoldModel (2 * k + 1))}

def IsSlabMap (g : c.MorseFunction) (a b : ℝ) (j : V → c.total) (j' : W → c.total)
    {B' : CompactManifold.{u} (closedModel (2 * k))} (c' : RelativeCobordism V W B')
    (κ : c'.total → c.total) : Prop :=
  ContMDiff (cobordismModel (2 * k + 1)) (cobordismModel (2 * k + 1)) ∞ κ ∧
    (∀ x, Injective (mfderiv (cobordismModel (2 * k + 1)) (cobordismModel (2 * k + 1)) κ x)) ∧
    (∀ x, g (κ x) ∈ Icc a b) ∧ (∀ x, κ (c'.lower x) = j x) ∧ (∀ y, κ (c'.upper y) = j' y) ∧
    ∀ β t, ∃ γ s s', κ (c'.side (β, t)) = c.side (γ, s) ∧ κ (c'.side (β, 0)) = c.side (γ, s')

def levelStretch (c₀ d a b l : ℝ) : ℝ :=
  c₀ + d * l + Real.smoothTransition (2 * l - 1) * (b - c₀ - d) +
    Real.smoothTransition (-2 * l - 1) * (a - c₀ + d)

theorem contDiff_levelStretch (c₀ d a b : ℝ) : ContDiff ℝ ∞ (levelStretch c₀ d a b) := by
  have h₁ : ContDiff ℝ ∞ fun l : ℝ => Real.smoothTransition (2 * l - 1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have h₂ : ContDiff ℝ ∞ fun l : ℝ => Real.smoothTransition (-2 * l - 1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact ((contDiff_const.add (contDiff_const.mul contDiff_id)).add (h₁.mul contDiff_const)).add
    (h₂.mul contDiff_const)

theorem levelStretch_of_abs_le {c₀ d a b l : ℝ} (h : |l| ≤ 1 / 2) :
    levelStretch c₀ d a b l = c₀ + d * l := by
  have h' := abs_le.1 h
  unfold levelStretch
  rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2 * l - 1 ≤ 0),
    Real.smoothTransition.zero_of_nonpos (by linarith : -2 * l - 1 ≤ 0)]
  ring

theorem levelStretch_one (c₀ d a b : ℝ) : levelStretch c₀ d a b 1 = b := by
  unfold levelStretch
  rw [Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2 * 1 - 1),
    Real.smoothTransition.zero_of_nonpos (by norm_num : (-2 : ℝ) * 1 - 1 ≤ 0)]
  ring

theorem levelStretch_neg_one (c₀ d a b : ℝ) : levelStretch c₀ d a b (-1) = a := by
  unfold levelStretch
  rw [Real.smoothTransition.zero_of_nonpos (by norm_num : (2 : ℝ) * -1 - 1 ≤ 0),
    Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ -2 * -1 - 1)]
  ring

theorem monotone_smoothTransition : Monotone Real.smoothTransition :=
  Real.smoothTransition.monotone

theorem exists_hasDerivAt_levelStretch {c₀ d a b : ℝ} (hd : 0 < d) (ha : a ≤ c₀ - d)
    (hb : c₀ + d ≤ b) (l : ℝ) : ∃ m, 0 < m ∧ HasDerivAt (levelStretch c₀ d a b) m l := by
  have hdiff : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
  have hpos : ∀ x, 0 ≤ deriv Real.smoothTransition x := fun x =>
    monotone_smoothTransition.deriv_nonneg
  have h₁ : HasDerivAt (fun l : ℝ => Real.smoothTransition (2 * l - 1))
      (deriv Real.smoothTransition (2 * l - 1) * (2 * 1)) l :=
    HasDerivAt.comp (h := fun x : ℝ => 2 * x - 1) (h₂ := Real.smoothTransition) l
      (hdiff (2 * l - 1)).hasDerivAt (((hasDerivAt_id' l).const_mul 2).sub_const 1)
  have h₂ : HasDerivAt (fun l : ℝ => Real.smoothTransition (-2 * l - 1))
      (deriv Real.smoothTransition (-2 * l - 1) * (-2 * 1)) l :=
    HasDerivAt.comp (h := fun x : ℝ => -2 * x - 1) (h₂ := Real.smoothTransition) l
      (hdiff (-2 * l - 1)).hasDerivAt (((hasDerivAt_id' l).const_mul (-2)).sub_const 1)
  refine ⟨_, ?_, ((((hasDerivAt_id l).const_mul d).const_add c₀).add
    (h₁.mul_const (b - c₀ - d))).add (h₂.mul_const (a - c₀ + d))⟩
  have h₃ := mul_nonneg (mul_nonneg (hpos (2 * l - 1)) (by norm_num : (0 : ℝ) ≤ 2 * 1))
    (show 0 ≤ b - c₀ - d by linarith)
  have h₄ := mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
    (hpos (-2 * l - 1)) (by norm_num : (-2 : ℝ) * 1 ≤ 0)) (show a - c₀ + d ≤ 0 by linarith)
  linarith

theorem exists_side_of_boundary {g : c.MorseFunction} {η : g.GradientLikeField} {a b : ℝ}
    (D : SlabData g η a b) (j : V → c.total)
    (hj : Manifold.IsSmoothEmbedding (manifoldModel (2 * k + 1)) (cobordismModel (2 * k + 1)) ∞ j)
    (hr : range j = g ⁻¹' {a}) {v : V} (hv : (manifoldModel (2 * k + 1)).IsBoundaryPoint v) :
    ∃ γ s, j v = c.side (γ, s) := by
  classical
  have hdp := D.d_pos
  have hgap := gap D
  have haI := (low_mem_Icc D).1
  have hlI := (low_mem_Icc D).2
  have hlt : g D.p - D.d < g D.p := by linarith
  have hap : a < g D.p := by linarith
  have hlev : ∀ v, g (j v) = a := fun v => by
    have h : j v ∈ g ⁻¹' {a} := hr ▸ mem_range_self v
    exact h
  have hD₁ := mem_level_low D (hlev v) hlI hlt
  have hD₂ := mem_level_low D (hlev v) haI hap
  set y := D.Ψ (j v, g D.p - D.d) with hy
  have hgy : g y = g D.p - D.d := D.value_Ψ _ hD₁
  have hback : D.Ψ (y, a) = j v := by
    rw [hy, D.Ψ_Ψ _ hD₁ _ hD₂]
    exact (congrArg (fun t => D.Ψ (j v, t)) (hlev v).symm).trans (D.Ψ_self _ hD₂)
  have hyD : (y, a) ∈ levelFlowDomain g η a b D.p := (D.mem_Ψ _ hD₁ a).2 hD₂
  by_cases hside : y ∈ range c.side
  · obtain ⟨⟨γ, s⟩, hs⟩ := hside
    obtain ⟨s', hs'⟩ := D.Ψ_side γ s a (hs.symm ▸ hyD)
    exact ⟨γ, s', by rw [← hback, ← hs, hs']⟩
  exfalso
  set I := cobordismModel (2 * k + 1) with hI
  have hg0 : 0 ≤ a := D.nonneg
  have hg1 : b ≤ 1 := D.le_one
  have hyI : I.IsInteriorPoint y := by
    refine (I.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h => ?_
    have h' : y ∈ I.boundary c.total := h
    rw [c.boundary_total] at h'
    rcases h' with (h' | h') | h'
    · have := (g.eq_zero_iff y).2 h'
      rw [hgy] at this
      linarith
    · exact hside h'
    · have := (g.eq_one_iff y).2 h'
      rw [hgy] at this
      linarith
  set U : Set c.total := g ⁻¹' Ioo a (g D.p) with hU
  have hUo : IsOpen U := isOpen_Ioo.preimage g.contMDiff.continuous
  have hyU : y ∈ U := by
    change g y ∈ Ioo a (g D.p)
    rw [hgy]
    exact ⟨by linarith [D.low], hlt⟩
  have hUD : ∀ z ∈ U, (z, a) ∈ levelFlowDomain g η a b D.p := by
    intro z hz
    have hz1 : a < g z := hz.1
    have hz2 : g z < g D.p := hz.2
    refine mem_low D ⟨hz1.le, by linarith [D.high, D.d_pos]⟩ (fun e => ?_) (fun h => ?_) haI hap
    · rw [e] at hz2
      exact lt_irrefl _ hz2
    · exact hz2.not_ge (Novikov.SmoothCobordism.Slide.le_apply_of_mem_rightHandSet' η h)
  have hrj : ∀ z ∈ U, D.Ψ (z, a) ∈ range j := fun z hz => by
    rw [hr]
    exact D.value_Ψ _ (hUD z hz)
  set m : c.total → V := fun z => if h : D.Ψ (z, a) ∈ range j then h.choose else v with hm
  have hjm : ∀ z ∈ U, j (m z) = D.Ψ (z, a) := fun z hz => by
    have e : m z = (hrj z hz).choose := dite_eq_left (hrj z hz)
    rw [e]
    exact (hrj z hz).choose_spec
  have hms : ContMDiffAt I (manifoldModel (2 * k + 1)) ∞ m y := by
    set U' : TopologicalSpace.Opens c.total := ⟨U, hUo⟩ with hU'
    have h : ContMDiff I I ∞ (j ∘ fun z : U' => m z.1) := by
      have e : (j ∘ fun z : U' => m z.1) = fun z : U' => D.Ψ (z.1, a) :=
        funext fun z => hjm z.1 z.2
      rw [e]
      exact contMDiffOn_univ.1 (contMDiff_flow_level D contMDiff_subtype_val.contMDiffOn
        contMDiffOn_const fun z _ => hUD z.1 z.2)
    have h' := Novikov.SmoothCobordism.UnitField.contMDiff_of_comp_isSmoothEmbedding hj h
    exact (contMDiffAt_subtype_iff (U := U') (x := ⟨y, hyU⟩)).1 h'.contMDiffAt
  have hmy : m y = v := hj.isEmbedding.injective ((hjm y hyU).trans hback)
  set ρ : V → c.total := fun w => D.Ψ (j w, g D.p - D.d) with hρ
  have hρs : ContMDiff (manifoldModel (2 * k + 1)) I ∞ ρ :=
    contMDiffOn_univ.1 (contMDiff_flow_level D hj.contMDiff.contMDiffOn contMDiffOn_const
      fun w _ => mem_level_low D (hlev w) hlI hlt)
  have hmρ : m ∘ ρ = id := by
    funext w
    have h₁ := mem_level_low D (hlev w) hlI hlt
    have h₂ := mem_level_low D (hlev w) haI hap
    have hρU : ρ w ∈ U := by
      have hgw : g (ρ w) = g D.p - D.d := D.value_Ψ _ h₁
      change g (ρ w) ∈ Ioo a (g D.p)
      rw [hgw]
      exact ⟨by linarith [D.low], hlt⟩
    refine hj.isEmbedding.injective ?_
    change j (m (ρ w)) = j w
    rw [hjm _ hρU, show ρ w = D.Ψ (j w, g D.p - D.d) from rfl, D.Ψ_Ψ _ h₁ _ h₂]
    exact (congrArg (fun t => D.Ψ (j w, t)) (hlev w).symm).trans (D.Ψ_self _ h₂)
  have hsurj : Surjective (mfderiv I (manifoldModel (2 * k + 1)) m y) := by
    have hρy : ρ v = y := rfl
    have hmd : MDifferentiableAt I (manifoldModel (2 * k + 1)) m (ρ v) :=
      hρy.symm ▸ hms.mdifferentiableAt (by simp)
    have h := mfderiv_comp (I' := I) v hmd (hρs.mdifferentiableAt (by simp))
    rw [hmρ, mfderiv_id] at h
    intro u
    exact ⟨mfderiv (manifoldModel (2 * k + 1)) I ρ v u, (DFunLike.congr_fun h u).symm⟩
  have hint := isInteriorPoint_of_surjective hyI (hms.mdifferentiableAt (by simp)) hsurj
  rw [hmy] at hint
  exact ((manifoldModel (2 * k + 1)).isBoundaryPoint_iff_not_isInteriorPoint _).1 hv hint

end Novikov.WallSurgery.Odd
