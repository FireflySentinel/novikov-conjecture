module

public import Novikov.WallSurgery.Tori.CornerCoords
public import Novikov.WallSurgery.Tori.Signature.Marking
public import Novikov.WallSurgery.Tori.CobordismGlueTop
public import Novikov.WallSurgery.Tori.CobordismGlueSmooth

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.SmoothCobordism (closedModel CompactManifold BoundaryParametrization
  HandleSphere)
open _root_.Novikov.WallSurgery.Normal (exists_boundaryManifold)

variable {k n p : ℕ}

variable {y y' : StructureRep k n}

theorem hemisphere_smul_eq_faceSphere (u : HandleSphere k) {s : ℝ} (hs : s ≤ 1) :
    hemisphere ((1 - s / 2) • (u : EuclideanSpace ℝ (Fin k))) =
      (faceSphere u s : EuclideanSpace ℝ (Fin (k + 1))) := by
  have hr : (0 : ℝ) < 1 - s / 2 := by linarith
  have hn : ‖(1 - s / 2) • (u : EuclideanSpace ℝ (Fin k))‖ = 1 - s / 2 := by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one, Real.norm_of_nonneg hr.le]
  have hang : Real.pi / 2 * (1 - s / 2) = Real.pi / 2 - Real.pi * s / 4 := by ring
  refine congrArg (WithLp.toLp 2) (funext fun i => ?_)
  induction i using Fin.lastCases with
  | last => rw [Fin.snoc_last, Fin.snoc_last, hn, hang, Real.cos_pi_div_two_sub]
  | cast i =>
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc, hn, hang, Real.sin_pi_div_two_sub,
      PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_left_comm,
      mul_div_cancel_left₀ _ hr.ne']

theorem reflectedHemisphere_smul_eq_faceSphere (u : HandleSphere k) {s : ℝ} (hs : s ≤ 1) :
    reflectedHemisphere ((1 - s / 2) • (u : EuclideanSpace ℝ (Fin k))) =
      (faceSphere u (-s) : EuclideanSpace ℝ (Fin (k + 1))) := by
  have hr : (0 : ℝ) < 1 - s / 2 := by linarith
  have hn : ‖(1 - s / 2) • (u : EuclideanSpace ℝ (Fin k))‖ = 1 - s / 2 := by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one, Real.norm_of_nonneg hr.le]
  have hang : Real.pi / 2 * (1 - s / 2) = Real.pi / 2 - Real.pi * s / 4 := by ring
  have hneg : Real.pi * -s / 4 = -(Real.pi * s / 4) := by ring
  refine congrArg (WithLp.toLp 2) (funext fun i => ?_)
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last, Fin.snoc_last, hn, hang, hneg, Real.cos_pi_div_two_sub, Real.sin_neg]
  | cast i =>
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc, hn, hang, hneg, Real.sin_pi_div_two_sub,
      Real.cos_neg, PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_left_comm,
      mul_div_cancel_left₀ _ hr.ne']

theorem collar_bandPoint_of_map (c : Cobordism y y') (x : c.data.2.manifold)
    (u : HandleSphere k) (t : Fin n → ℝ) {σ : ℝ} (hσ : |σ| < 1 / 2)
    (h₁ : ((c.data.2.map x).1 : EuclideanSpace ℝ (Fin (k + 1))) =
      (faceSphere u σ : EuclideanSpace ℝ (Fin (k + 1))))
    (h₂ : (c.data.2.map x).2 = torusMk t) :
    x = c.data.2.collar.toFun (bandPoint u t σ 0 hσ le_rfl zero_lt_one) := by
  have hrange : x ∈ range c.data.2.collar.toFun := by
    rw [c.data.2.collar.range_toFun]
    exact ⟨_, faceSphere_mem_band u hσ, 1, ⟨by norm_num, le_rfl⟩,
      h₁.trans (one_smul _ _).symm⟩
  obtain ⟨a, ha⟩ := hrange
  have hm := c.data.2.collar.map_toFun a
  rw [ha] at hm
  have h : (collarPoint a.1 : Target (k + 1) n) =
      collarPoint (bandPoint u t σ 0 hσ le_rfl zero_lt_one).1 := by
    rw [← hm]
    refine Prod.ext (Subtype.ext (h₁.trans ?_)) h₂
    change (faceSphere u σ : EuclideanSpace ℝ (Fin (k + 1))) =
      (1 - (0 : ℝ) / 2) • (faceSphere u σ : EuclideanSpace ℝ (Fin (k + 1)))
    rw [zero_div, sub_zero, one_smul]
  rw [← ha]
  exact (c.data.2.collar.eq_iff _ _).2 ((collarPoint_eq_iff (n := n) _ _).1 h)

theorem Cobordism.Marking.upper_collar {c : Cobordism y y'} (m : c.Marking)
    (a : collarDomain k n ⊤) {σ : ℝ} (hs : (a.1.2.2 : ℝ) = σ) (hσ : |σ| < 1 / 2) :
    m.upper (y'.collar.toFun a) =
      c.data.2.collar.toFun (bandPoint a.1.1 a.1.2.1 σ 0 hσ le_rfl zero_lt_one) := by
  have h := m.map_upper (y'.collar.toFun a)
  rw [y'.collar.map_toFun] at h
  refine collar_bandPoint_of_map c _ _ _ hσ (h.1.trans ?_) h.2
  change hemisphere ((1 - (a.1.2.2 : ℝ) / 2) • (a.1.1 : EuclideanSpace ℝ (Fin k))) = _
  rw [hs]
  exact hemisphere_smul_eq_faceSphere _ (by linarith [le_abs_self σ])

theorem Cobordism.Marking.lower_collar {c : Cobordism y y'} (m : c.Marking)
    (a : collarDomain k n ⊤) {s : ℝ} (hs : (a.1.2.2 : ℝ) = s) (hσ : |-s| < 1 / 2) :
    m.lower (y.collar.toFun a) =
      c.data.2.collar.toFun (bandPoint a.1.1 a.1.2.1 (-s) 0 hσ le_rfl zero_lt_one) := by
  have h := m.map_lower (y.collar.toFun a)
  rw [y.collar.map_toFun] at h
  refine collar_bandPoint_of_map c _ _ _ hσ (h.1.trans ?_) h.2
  change reflectedHemisphere ((1 - (a.1.2.2 : ℝ) / 2) • (a.1.1 : EuclideanSpace ℝ (Fin k))) = _
  rw [hs]
  have h₀ : 0 ≤ s := hs ▸ a.1.2.2.2.1
  rw [abs_neg, abs_of_nonneg h₀] at hσ
  exact reflectedHemisphere_smul_eq_faceSphere _ (by linarith)

theorem collar_bandPoint_congr (c : Cobordism y y') {u u' : HandleSphere k} {t t' : Fin n → ℝ}
    {σ σ' : ℝ} (hu : u = u') (ht : torusMk t = torusMk t') (hs : σ = σ') (hσ : |σ| < 1 / 2)
    (hσ' : |σ'| < 1 / 2) :
    c.data.2.collar.toFun (bandPoint u t σ 0 hσ le_rfl zero_lt_one) =
      c.data.2.collar.toFun (bandPoint u' t' σ' 0 hσ' le_rfl zero_lt_one) := by
  subst hu hs
  exact (c.data.2.collar.eq_iff _ _).2 ⟨rfl, ht, rfl⟩

theorem bandPoint_injective_of_collar (c : Cobordism y y') {u u' : HandleSphere k}
    {t t' : Fin n → ℝ} {σ σ' : ℝ} (hσ : |σ| < 1 / 2) (hσ' : |σ'| < 1 / 2)
    (h : c.data.2.collar.toFun (bandPoint u t σ 0 hσ le_rfl zero_lt_one) =
      c.data.2.collar.toFun (bandPoint u' t' σ' 0 hσ' le_rfl zero_lt_one)) :
    u = u' ∧ torusMk t = torusMk t' ∧ σ = σ' := by
  obtain ⟨h₁, h₂, -⟩ := (c.data.2.collar.eq_iff _ _).1 h
  change faceSphere u σ = faceSphere u' σ' at h₁
  have h2 : (|σ| : ℝ) < 2 := hσ.trans (by norm_num)
  have h2' : (|σ'| : ℝ) < 2 := hσ'.trans (by norm_num)
  refine ⟨Subtype.ext ?_, h₂, ?_⟩
  · have e := congrArg (fun w : HandleSphere (k + 1) =>
      merDir (w : EuclideanSpace ℝ (Fin (k + 1)))) h₁
    simpa only [merDir_faceSphere u h2, merDir_faceSphere u' h2'] using e
  · have e := congrArg (fun w : HandleSphere (k + 1) =>
      merSig (w : EuclideanSpace ℝ (Fin (k + 1)))) h₁
    simpa only [merSig_faceSphere u h2, merSig_faceSphere u' h2'] using e

def bandFoot (b : BandDomain k n) : collarDomain k n ⊤ :=
  ⟨(dirn b, b.1.2.1, 0), trivial, zero_lt_one⟩

theorem contMDiffAt_bandFoot (b₀ : BandDomain k n) :
    ContMDiffAt (collarModel (k + 1) n) (collarModel k n) ∞ (bandFoot (k := k) (n := n)) b₀ := by
  have hd : ContMDiffAt (collarModel (k + 1) n) (𝓡 (k - 1)) ∞
      (fun b : BandDomain k n => dirn b) b₀ := by
    set u₀ := dirn b₀ with hu₀
    have h₁ := contMDiffAt_dirn b₀
    have hne : (dirn b₀ : EuclideanSpace ℝ (Fin k)) ≠ 0 := by
      intro h
      have h' := mem_sphere_zero_iff_norm.1 (dirn b₀).2
      rw [h, norm_zero] at h'
      exact zero_ne_one h'
    have h₂ := (contMDiffAt_sphereOf u₀ hne).comp b₀ h₁
    refine h₂.congr_of_eventuallyEq (Eventually.of_forall fun b => ?_)
    refine Subtype.ext ?_
    have hn : (dirn b : EuclideanSpace ℝ (Fin k)) ≠ 0 := by
      intro h
      have h' := mem_sphere_zero_iff_norm.1 (dirn b).2
      rw [h, norm_zero] at h'
      exact zero_ne_one h'
    change (dirn b : EuclideanSpace ℝ (Fin k)) =
      (sphereOf u₀ (dirn b : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k))
    rw [coe_sphereOf u₀ hn, mem_sphere_zero_iff_norm.1 (dirn b).2, inv_one, one_smul]
  refine (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 ?_
  exact hd.prodMk ((contMDiff_bandT.contMDiffAt).prodMk contMDiffAt_const)

section Data

variable (c : Cobordism y y') (m : c.Marking) {B : CompactManifold.{0} (closedModel p)}
  (C : CornerCoords k n B) (B₁ : CompactManifold.{0} (closedModel (p + 1)))
  (P : CompactManifold.{0} (manifoldModel (p + 2)))
  (φ : c.data.2.manifold ≃ₘ⟮manifoldModel (k + 1 + n), manifoldModel (p + 2)⟯ P)
  (β₀ : BoundaryParametrization B₁ P)

def cornerCollarPoint (b : B) (σ : ℝ) (hσ : |σ| < 1 / 2) : c.data.2.manifold :=
  c.data.2.collar.toFun (bandPoint (C.pt b).1.1 (C.pt b).1.2.1 σ 0 hσ le_rfl zero_lt_one)

theorem cornerPoint_boundary (b : B) (σ : ℝ) (hσ : |σ| < 1 / 2) :
    cornerCollarPoint c C b σ hσ ∈ (manifoldModel (k + 1 + n)).boundary c.data.2.manifold :=
  collar_boundary_of_eq_zero c.data.2.collar _ rfl

theorem contMDiffAt_cornerPoint {x₀ : B × ℝ} (hx : |x₀.2| < 1 / 2)
    (g : B × ℝ → c.data.2.manifold)
    (hg : ∀ᶠ x in 𝓝 x₀, ∃ h : |x.2| < 1 / 2, g x = cornerCollarPoint c C x.1 x.2 h) :
    ContMDiffAt ((closedModel p).prod 𝓘(ℝ, ℝ)) (manifoldModel (k + 1 + n)) ∞ g x₀ := by
  obtain ⟨Q, hQ, hQe⟩ := C.smooth_pt x₀.1
  set τ : ℝ → ℝ := fun σ => if |σ| < 1 / 2 then σ else 0 with hτ
  have hτb : ∀ σ, |τ σ| < 1 / 2 := fun σ => by
    rw [hτ]
    dsimp only
    split_ifs with h
    · exact h
    · norm_num
  have hτe : ∀ᶠ x : B × ℝ in 𝓝 x₀, τ x.2 = x.2 := by
    have h : ∀ᶠ x : B × ℝ in 𝓝 x₀, |x.2| < 1 / 2 :=
      continuous_snd.abs.continuousAt.eventually_lt_const hx
    exact h.mono fun x hx => ite_eq_left hx
  set F : B × ℝ → BandDomain k n := fun x =>
    bandPoint (Q x.1).1.1 (Q x.1).1.2.1 (τ x.2) 0 (hτb _) le_rfl zero_lt_one with hF
  have hFs : ContMDiffAt ((closedModel p).prod 𝓘(ℝ, ℝ)) (collarModel (k + 1) n) ∞ F x₀ := by
    have hQv : ContMDiffAt ((closedModel p).prod 𝓘(ℝ, ℝ)) (collarModel k n) ∞
        (fun x : B × ℝ => (Q x.1).1) x₀ :=
      (contMDiff_subtype_val.contMDiffAt.comp _ hQ).comp x₀ contMDiffAt_fst
    have hv : ContMDiffAt ((closedModel p).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞
        (fun x : B × ℝ => ((Q x.1).1.1 : EuclideanSpace ℝ (Fin k))) x₀ :=
      (contMDiff_coe_handleSphere k).contMDiffAt.comp x₀ (contMDiff_fst.contMDiffAt.comp x₀ hQv)
    have ht : ContMDiffAt ((closedModel p).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Fin n → ℝ) ∞
        (fun x : B × ℝ => (Q x.1).1.2.1) x₀ :=
      contMDiff_fst.contMDiffAt.comp x₀ (contMDiff_snd.contMDiffAt.comp x₀ hQv)
    have hσ : ContMDiffAt ((closedModel p).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun x : B × ℝ => x.2) x₀ := contMDiffAt_snd
    refine contMDiffAt_bandCoord hv ht hσ (contMDiffAt_const (c := (0 : ℝ))) ?_
    filter_upwards [hτe] with x hx'
    refine ⟨?_, rfl⟩
    change (1 - (0 : ℝ) / 2) • (faceSphere (Q x.1).1.1 (τ x.2) : EuclideanSpace ℝ (Fin (k + 1))) =
      merPt ((Q x.1).1.1 : EuclideanSpace ℝ (Fin k)) x.2 0
    rw [zero_div, sub_zero, one_smul, hx', coe_faceSphere]
  have h := c.data.2.collar.isLocalDiffeomorph.contMDiff.contMDiffAt.comp x₀ hFs
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hg, hτe, continuous_fst.continuousAt.eventually hQe] with x hx₁ hx₂ hx₃
  obtain ⟨hx₄, e⟩ := hx₁
  rw [e]
  exact collar_bandPoint_congr c hx₃.1.symm hx₃.2.1.symm hx₂.symm _ _

end Data

end Novikov.WallSurgery.Tori
