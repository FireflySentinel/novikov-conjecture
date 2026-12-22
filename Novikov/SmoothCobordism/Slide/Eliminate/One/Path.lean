module

public import Novikov.SmoothCobordism.Slide.Eliminate.One.Level
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology TopologicalSpace Module Real
open scoped Manifold ContDiff unitInterval

namespace Novikov.SmoothCobordism.Slide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level LevelGroup Whitney

universe u

def circleLoop (t : ℝ) : HandleSphere 2 :=
  ⟨Complex.orthonormalBasisOneI.repr (Circle.exp (2 * π * t)), by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, Circle.norm_coe]⟩

theorem continuous_circleLoop : Continuous circleLoop :=
  (Complex.orthonormalBasisOneI.repr.continuous.comp (continuous_subtype_val.comp
    (Circle.exp.continuous.comp (continuous_const.mul continuous_id)))).subtype_mk _

theorem circleLoop_eq_iff {s t : ℝ} : circleLoop s = circleLoop t ↔ ∃ m : ℤ, s = t + m := by
  have h : circleLoop s = circleLoop t ↔ Circle.exp (2 * π * s) = Circle.exp (2 * π * t) := by
    rw [circleLoop, circleLoop, Subtype.mk.injEq]
    exact Complex.orthonormalBasisOneI.repr.injective.eq_iff.trans Subtype.coe_injective.eq_iff
  rw [h, Circle.exp_eq_exp]
  refine exists_congr fun m => ⟨fun e => ?_, fun e => ?_⟩
  · exact mul_left_cancel₀ two_pi_pos.ne' (by rw [e]; ring)
  · rw [e]
    ring

theorem exists_circleLoop_eq (θ : HandleSphere 2) : ∃ t ∈ Icc (0 : ℝ) 1, circleLoop t = θ := by
  set z := Complex.orthonormalBasisOneI.repr.symm θ.1 with hz
  have hn : ‖z‖ = 1 := by rw [hz, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]
  obtain ⟨a, ha⟩ := Circle.exp_surjective ⟨z, mem_sphere_zero_iff_norm.2 hn⟩
  refine ⟨Int.fract (a / (2 * π)), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
  have h : circleLoop (Int.fract (a / (2 * π))) = circleLoop (a / (2 * π)) := by
    refine circleLoop_eq_iff.2 ⟨-⌊a / (2 * π)⌋, ?_⟩
    rw [Int.fract, Int.cast_neg, sub_eq_add_neg]
  rw [h]
  refine Subtype.ext ?_
  change Complex.orthonormalBasisOneI.repr (Circle.exp (2 * π * (a / (2 * π)))) = θ.1
  rw [mul_div_cancel₀ _ two_pi_pos.ne', ha]
  exact Complex.orthonormalBasisOneI.repr.apply_symm_apply θ.1

theorem circleLoop_zero_one : circleLoop 1 = circleLoop 0 :=
  circleLoop_eq_iff.2 ⟨1, by simp⟩

def pathOfCircle {X : Type*} [TopologicalSpace X] {γ : HandleSphere 2 → X} (hγ : Continuous γ) :
    Path (γ (circleLoop 0)) (γ (circleLoop 0)) where
  toFun t := γ (circleLoop t)
  continuous_toFun := hγ.comp (continuous_circleLoop.comp continuous_subtype_val)
  source' := rfl
  target' := congrArg γ circleLoop_zero_one

theorem exists_cone {X : Type*} [TopologicalSpace X] {γ : HandleSphere 2 → X} (hγ : Continuous γ)
    (h : (pathOfCircle hγ).Homotopic (Path.refl _)) :
    ∃ α : EuclideanSpace ℝ (Fin 2) → X, ContinuousOn α (closedBall 0 1) ∧
      ∀ x, 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 → α x = γ (circleProj x) := by
  obtain ⟨F⟩ := h
  set Φ : I × I → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun z =>
    ⟨(z.1 : ℝ) • (circleLoop z.2 : EuclideanSpace ℝ (Fin 2)), by
      rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_of_nonneg z.1.2.1]
      exact z.1.2.2⟩ with hΦ
  have hnorm : ∀ z : I × I, ‖(Φ z).1‖ = z.1 := fun z => by
    change ‖(z.1 : ℝ) • (circleLoop z.2 : EuclideanSpace ℝ (Fin 2))‖ = z.1
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg z.1.2.1]
  have hΦc : Continuous Φ := by
    refine Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp (continuous_circleLoop.comp
        (continuous_subtype_val.comp continuous_snd)))) _
  have hΦs : Surjective Φ := by
    rintro ⟨x, hx⟩
    have hx1 := mem_closedBall_zero_iff.1 hx
    obtain ⟨t, ht, e⟩ := exists_circleLoop_eq (circleProj x)
    refine ⟨(⟨‖x‖, norm_nonneg _, hx1⟩, ⟨t, ht⟩), Subtype.ext ?_⟩
    change ‖x‖ • (circleLoop t : EuclideanSpace ℝ (Fin 2)) = x
    rw [e]
    by_cases h0 : x = 0
    · rw [h0, norm_zero, zero_smul]
    · rw [coe_circleProj h0, smul_inv_smul₀ (norm_ne_zero_iff.2 h0)]
  have hq : IsQuotientMap Φ := (hΦc.isClosedMap).isQuotientMap hΦc hΦs
  set sg : I → I := fun s => projIcc 0 1 zero_le_one (2 - 4 * (s : ℝ)) with hsg
  set G : C(I × I, X) := ⟨fun z => F (sg z.1, z.2), F.continuous.comp
    (((continuous_projIcc.comp (continuous_const.sub (continuous_const.mul
      (continuous_subtype_val.comp continuous_fst))))).prodMk continuous_snd)⟩ with hG
  have hfac : FactorsThrough G Φ := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ e
    have hs : s = s' := by
      refine Subtype.ext ?_
      rw [← hnorm (s, t), ← hnorm (s', t'), e]
    subst hs
    change F (sg s, t) = F (sg s, t')
    have e' : (s : ℝ) • (circleLoop t : EuclideanSpace ℝ (Fin 2)) =
        (s : ℝ) • (circleLoop t' : EuclideanSpace ℝ (Fin 2)) := congrArg Subtype.val e
    by_cases hs0 : (s : ℝ) = 0
    · have h1 : sg s = 1 := projIcc_of_right_le _ (by rw [hs0]; norm_num)
      rw [h1, F.apply_one, F.apply_one]
      rfl
    have hc : circleLoop t = circleLoop t' :=
      Subtype.ext (smul_right_injective (EuclideanSpace ℝ (Fin 2)) hs0 e')
    obtain ⟨m, hm⟩ := circleLoop_eq_iff.1 hc
    have h1 : (m : ℝ) ≤ 1 := by linarith [t.2.2, t'.2.1]
    have h2 : -1 ≤ (m : ℝ) := by linarith [t.2.1, t'.2.2]
    have h3 : m ≤ 1 := by exact_mod_cast h1
    have h4 : -1 ≤ m := by exact_mod_cast h2
    have hends : ∀ u v : I, (u : ℝ) = 0 → (v : ℝ) = 1 → F (sg s, u) = F (sg s, v) := by
      intro u v hu hv
      have hu' : u = 0 := Subtype.ext hu
      have hv' : v = 1 := Subtype.ext hv
      rw [hu', hv', F.source, F.target]
    obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    · push_cast at hm
      have h5 : (t : ℝ) = 0 := by linarith [t.2.1, t'.2.2]
      have h6 : (t' : ℝ) = 1 := by linarith [t.2.1, t'.2.2]
      exact hends t t' h5 h6
    · have h5 : t = t' := Subtype.ext (by simpa using hm)
      rw [h5]
    · push_cast at hm
      have h5 : (t' : ℝ) = 0 := by linarith [t.2.2, t'.2.1]
      have h6 : (t : ℝ) = 1 := by linarith [t.2.2, t'.2.1]
      exact (hends t' t h5 h6).symm
  set Φc : C(I × I, closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := ⟨Φ, hΦc⟩ with hΦcd
  have hqc : IsQuotientMap Φc := hq
  set β : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, X) := hqc.lift G hfac with hβ
  have hβΦ : ∀ z, β (Φ z) = G z := fun z => DFunLike.congr_fun (hqc.lift_comp G hfac) z
  classical
  refine ⟨fun x => if hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 then β ⟨x, hx⟩
    else γ circlePoint, ?_, fun x h1 h2 => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine β.continuous.congr fun x => ?_
    change β x = dite _ _ _
    rw [dite_eq_left x.2]
  · have hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := mem_closedBall_zero_iff.2 h2
    change dite _ _ _ = _
    rw [dite_eq_left hx]
    obtain ⟨z, hz⟩ := hΦs ⟨x, hx⟩
    rw [← hz, hβΦ]
    have hzn : (z.1 : ℝ) = ‖x‖ := by rw [← hnorm z, hz]
    have h0 : sg z.1 = 0 := projIcc_of_le_left _ (by rw [hzn]; linarith)
    change F (sg z.1, z.2) = γ (circleProj x)
    have hp : circleProj x = circleLoop z.2 := by
      have e : (z.1 : ℝ) • (circleLoop z.2 : EuclideanSpace ℝ (Fin 2)) = x :=
        congrArg Subtype.val hz
      rw [← e]
      exact circleProj_smul _ (by rw [hzn]; linarith) _
    rw [h0, F.apply_zero, hp]
    rfl

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

theorem exists_level_disc_of_path [ConnectedSpace c.total] (ξ : f.GradientLikeField) {b : ℝ}
    (hb : b ∈ Ioo (0 : ℝ) 1) (hreg : ∀ r ∈ f.criticalPoints, f r ≠ b) (hk : 1 ≤ k)
    (hlow : ∀ r (hr : r ∈ f.criticalPoints), f r < b → 2 + ξ.index r hr < k + 2)
    (hhigh : ∀ r (hr : r ∈ f.criticalPoints), b < f r → 2 + (k + 2 - ξ.index r hr) < k + 2)
    {γ : HandleSphere 2 → c.total} (hγ : ContMDiff (𝓡 1) (cobordismModel (k + 1)) ∞ γ)
    (hγl : ∀ θ, γ θ ∈ levelSet f b) (hnull : (pathOfCircle hγ.continuous).Homotopic (Path.refl _)) :
    ∃ h : EuclideanSpace ℝ (Fin 2) → c.total,
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ᶠ z in 𝓝 x,
        ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (cobordismModel (k + 1)) ∞ h z) ∧
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        h x ∈ (cobordismModel (k + 1)).interior c.total ∧ h x ∈ hitSet ξ b) ∧
      ∀ θ : HandleSphere 2, h (θ : EuclideanSpace ℝ (Fin 2)) = γ θ := by
  have hγi : ∀ θ, γ θ ∈ (cobordismModel (k + 1)).interior c.total := fun θ =>
    mem_interior_of_mem_levelSet f hb (hγl θ)
  set γ' : HandleSphere 2 → (cobordismModel (k + 1)).interior c.total := fun θ => ⟨γ θ, hγi θ⟩
    with hγ'
  have hγ'c : Continuous γ' := hγ.continuous.subtype_mk _
  have hnull' : (pathOfCircle hγ'c).Homotopic (Path.refl _) :=
    (interior_reflects c).2 _ _ hnull
  obtain ⟨α, hαc, hαγ⟩ := exists_cone hγ'c hnull'
  set g : EuclideanSpace ℝ (Fin 2) → c.total := fun x => γ (circleProj x) with hg
  set L : Set (EuclideanSpace ℝ (Fin 2)) := {x | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1} with hL
  set U : Set (EuclideanSpace ℝ (Fin 2)) := {x | 1 / 4 < ‖x‖} with hU
  have h2 : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hLc : IsCompact L := by
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun x hx => ?_
    exact mem_closedBall_zero_iff.2 hx.2
  have hgs : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (cobordismModel (k + 1)) ∞ g U := by
    intro x hx
    have h0 : x ≠ 0 := norm_pos_iff.1 (lt_trans (by norm_num : (0 : ℝ) < 1 / 4) hx)
    exact (hγ.contMDiffAt.comp x (contMDiffAt_circleProj h0)).contMDiffWithinAt
  obtain ⟨h, hsm, hmem, heq⟩ := exists_level_family ξ hb hreg (E := EuclideanSpace ℝ (Fin 2))
    (by omega) (by rw [h2]; exact hlow) (by rw [h2]; exact hhigh)
    (K := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (L := L) (isCompact_closedBall _ _) hLc
    (α := fun x => (α x).1) (g := g) (continuous_subtype_val.comp_continuousOn hαc)
    (fun x => (α x).2) (isOpen_lt continuous_const continuous_norm)
    (fun x hx => show 1 / 4 < ‖x‖ from lt_of_lt_of_le (by norm_num) hx.1) hgs
    (fun x => hγi _) (fun x _ => hγl _) fun x hx => by
      change γ (circleProj x) = (α x).1
      rw [hαγ x hx.1.1 hx.1.2]
  refine ⟨h, hsm, hmem, fun θ => ?_⟩
  have hn : ‖(θ : EuclideanSpace ℝ (Fin 2))‖ = 1 := norm_eq_of_mem_sphere θ
  have hθL : (θ : EuclideanSpace ℝ (Fin 2)) ∈ L := by
    change 1 / 2 ≤ ‖(θ : EuclideanSpace ℝ (Fin 2))‖ ∧ ‖(θ : EuclideanSpace ℝ (Fin 2))‖ ≤ 1
    rw [hn]
    norm_num
  rw [heq hθL]
  have e := circleProj_smul 1 one_pos θ
  rw [one_smul] at e
  exact congrArg γ e

theorem joinedIn_levelSet [ConnectedSpace c.total] (ξ : f.GradientLikeField) {b : ℝ}
    (hb : b ∈ Ioo (0 : ℝ) 1) (hreg : ∀ r ∈ f.criticalPoints, f r ≠ b) (hk : 1 ≤ k)
    (hlow : ∀ r (hr : r ∈ f.criticalPoints), f r < b → 1 + ξ.index r hr < k + 2)
    (hhigh : ∀ r (hr : r ∈ f.criticalPoints), b < f r → 1 + (k + 2 - ξ.index r hr) < k + 2)
    {x y : c.total} (hx : x ∈ levelSet f b) (hy : y ∈ levelSet f b) :
    JoinedIn (levelSet f b) x y := by
  have hxi := mem_interior_of_mem_levelSet f hb hx
  have hyi := mem_interior_of_mem_levelSet f hb hy
  have := (interior_reflects c).1
  set γ := PathConnectedSpace.somePath
    (⟨x, hxi⟩ : (cobordismModel (k + 1)).interior c.total) ⟨y, hyi⟩ with hγ
  set α : ℝ → c.total := fun s => (γ.extend (2 * s - 1 / 2)).1 with hα
  set g : ℝ → c.total := fun s => if s < 1 / 2 then x else y with hg
  set L : Set ℝ := Icc 0 (1 / 4) ∪ Icc (3 / 4) 1 with hL
  set U : Set ℝ := Iio (3 / 8) ∪ Ioi (5 / 8) with hU
  have hfr : finrank ℝ ℝ = 1 := finrank_self ℝ
  have hLU : L ⊆ U := by
    rintro s (h | h)
    · exact Or.inl (lt_of_le_of_lt h.2 (by norm_num))
    · exact Or.inr (lt_of_lt_of_le (by norm_num) h.1)
  have hgs : ContMDiffOn 𝓘(ℝ, ℝ) (cobordismModel (k + 1)) ∞ g U := by
    rintro s (h | h)
    · refine ((contMDiffAt_const (c := x)).congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [Iio_mem_nhds h] with u hu
      exact ite_eq_left (lt_trans (show u < 3 / 8 from hu) (by norm_num))
    · refine ((contMDiffAt_const (c := y)).congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [Ioi_mem_nhds h] with u hu
      exact ite_eq_right (not_lt.2 (lt_trans (by norm_num) (show 5 / 8 < u from hu)).le)
  have h0 : ∀ s ≤ 1 / 4, α s = x := fun s hs => by
    simp only [hα, γ.extend_of_le_zero (show 2 * s - 1 / 2 ≤ 0 by linarith)]
  have h1 : ∀ s, 3 / 4 ≤ s → α s = y := fun s hs => by
    simp only [hα, γ.extend_of_one_le (show 1 ≤ 2 * s - 1 / 2 by linarith)]
  have hgl : ∀ s ∈ L, g s ∈ levelSet f b := fun s _ => by
    simp only [hg]
    split_ifs
    exacts [hx, hy]
  have hgα : EqOn g α (L ∩ Icc 0 1) := by
    rintro s ⟨h | h, -⟩
    · rw [h0 s h.2]
      exact ite_eq_left (lt_of_le_of_lt h.2 (by norm_num))
    · rw [h1 s h.1]
      exact ite_eq_right (not_lt.2 (le_trans (by norm_num) h.1))
  obtain ⟨h, hsm, hmem, heq⟩ := exists_level_family ξ hb hreg (E := ℝ) (by omega)
    (by rw [hfr]; exact hlow) (by rw [hfr]; exact hhigh) (K := Icc 0 1) (L := L) isCompact_Icc
    (isCompact_Icc.union isCompact_Icc) (α := α) (g := g)
    (continuous_subtype_val.comp (γ.continuous_extend.comp
      ((continuous_const.mul continuous_id).sub continuous_const))).continuousOn
    (fun s => (γ.extend _).2) (isOpen_Iio.union isOpen_Ioi) hLU hgs
    (fun s => by
      simp only [hg]
      split_ifs
      exacts [hxi, hyi]) hgl hgα
  have h00 : h 0 = x := by
    rw [heq (Or.inl ⟨le_rfl, by norm_num⟩)]
    exact ite_eq_left (by norm_num)
  have h11 : h 1 = y := by
    rw [heq (Or.inr ⟨by norm_num, le_rfl⟩)]
    exact ite_eq_right (by norm_num)
  have hc : ContinuousOn (fun s => hitPoint ξ b (h s)) (Icc 0 1) := by
    refine (contMDiffOn_hitPoint ξ b).continuousOn.comp
      (continuousOn_of_forall_continuousAt fun s hs => (hsm s hs).self_of_nhds.continuousAt)
      fun s hs => (hmem s hs).2
  refine JoinedIn.ofLine (f := fun s => hitPoint ξ b (h s)) hc ?_ ?_ ?_
  · rw [h00]
    exact (hitPoint_eq_self ξ hb hreg hx.1).2
  · rw [h11]
    exact (hitPoint_eq_self ξ hb hreg hy.1).2
  · rintro _ ⟨s, hs, rfl⟩
    exact levelPush_mem_levelSet ξ (hmem s hs).1 (hmem s hs).2

end Novikov.SmoothCobordism.Slide
