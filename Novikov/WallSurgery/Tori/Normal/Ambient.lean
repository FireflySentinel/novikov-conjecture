module

public import Novikov.WallSurgery.Tori.Normal.Embedding
public import Novikov.WallSurgery.Tori.Normal.Hemisphere
public import Novikov.WallSurgery.Tori.Tools
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Real
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

variable {K k n : ℕ}

abbrev LevelAmbient (K k n : ℕ) := (Fin n → ℂ) × EuclideanSpace ℝ (Fin (k + 1)) × Fibre K

def circleOf (t : AddCircle (1 : ℝ)) : ℂ := (AddCircle.toCircle t : ℂ)

def torusOf (z : ℂ) : AddCircle (1 : ℝ) :=
  (AddCircle.homeomorphCircle one_ne_zero).symm (Circle.exp (Complex.arg z))

theorem norm_circleOf (t : AddCircle (1 : ℝ)) : ‖circleOf t‖ = 1 := Circle.norm_coe _

theorem circleOf_ne_zero (t : AddCircle (1 : ℝ)) : circleOf t ≠ 0 := Circle.coe_ne_zero _

theorem circleOf_coe (t : ℝ) : circleOf (t : AddCircle (1 : ℝ)) =
    Complex.exp ((2 * π * t : ℝ) * Complex.I) := by
  rw [circleOf, AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one]

theorem contDiff_circleOf : ContDiff ℝ ∞ fun t : ℝ => circleOf (t : AddCircle (1 : ℝ)) := by
  simp only [circleOf_coe]
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
    contDiff_const).cexp

theorem circleOf_torusOf (z : ℂ) : circleOf (torusOf z) = Circle.exp (Complex.arg z) := by
  have h := (AddCircle.homeomorphCircle (T := 1) one_ne_zero).apply_symm_apply
    (Circle.exp (Complex.arg z))
  rw [AddCircle.homeomorphCircle_apply] at h
  exact congrArg _ h

theorem norm_mul_circleOf_torusOf (z : ℂ) : (‖z‖ : ℂ) * circleOf (torusOf z) = z := by
  rw [circleOf_torusOf, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

theorem torusOf_circleOf (t : AddCircle (1 : ℝ)) : torusOf (circleOf t) = t := by
  rw [torusOf, circleOf, Circle.exp_arg, Homeomorph.symm_apply_eq,
    AddCircle.homeomorphCircle_apply]

theorem torusOf_real_mul {r : ℝ} (hr : 0 < r) (z : ℂ) : torusOf (r * z) = torusOf z := by
  rw [torusOf, torusOf, Complex.arg_real_mul z hr]

theorem continuousOn_torusOf : ContinuousOn torusOf {z | z ≠ 0} := by
  have h : ContinuousOn (fun z : ℂ => (‖z‖⁻¹ : ℂ) * z) {z | z ≠ 0} :=
    ((Complex.continuous_ofReal.comp continuous_norm).continuousOn.inv₀ fun z hz =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)).mul continuousOn_id
  have e : ∀ z : ℂ, z ≠ 0 → (Circle.exp (Complex.arg z) : ℂ) = (‖z‖⁻¹ : ℂ) * z := by
    intro z hz
    rw [Circle.coe_exp, eq_inv_mul_iff_mul_eq₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)),
      Complex.norm_mul_exp_arg_mul_I]
  have h' : ContinuousOn (fun z : ℂ => Circle.exp (Complex.arg z)) {z | z ≠ 0} :=
    IsInducing.subtypeVal.continuousOn_iff.2 (h.congr fun z hz => e z hz)
  exact (AddCircle.homeomorphCircle one_ne_zero).symm.continuous.comp_continuousOn h'

theorem exists_torus_lift {z₀ : ℂ} (hz : z₀ ≠ 0) {t₀ : ℝ} (ht : (t₀ : AddCircle (1 : ℝ)) = torusOf z₀) :
    ∃ θ : ℂ → ℝ, ContDiffAt ℝ ∞ θ z₀ ∧ θ z₀ = t₀ ∧
      ∀ᶠ z in 𝓝 z₀, (θ z : AddCircle (1 : ℝ)) = torusOf z := by
  refine ⟨fun z => t₀ + (Complex.log (z / z₀)).im / (2 * π), ?_, ?_, ?_⟩
  · have h₁ : ContDiffAt ℝ ∞ Complex.log ((fun z : ℂ => z / z₀) z₀) := by
      change ContDiffAt ℝ ∞ Complex.log (z₀ / z₀)
      rw [div_self hz]
      exact (Complex.contDiffAt_log Complex.one_mem_slitPlane).restrict_scalars ℝ
    have h₂ : ContDiffAt ℝ ∞ (fun z : ℂ => z / z₀) z₀ := contDiffAt_id.div_const z₀
    exact contDiffAt_const.add
      ((Complex.imCLM.contDiff.contDiffAt.comp z₀
        (ContDiffAt.comp (f := fun z : ℂ => z / z₀) z₀ h₁ h₂)).div_const _)
  · simp [div_self hz]
  · filter_upwards [isOpen_ne.mem_nhds hz] with z h
    refine (AddCircle.homeomorphCircle one_ne_zero).injective (Subtype.ext ?_)
    rw [AddCircle.homeomorphCircle_apply, AddCircle.homeomorphCircle_apply]
    change circleOf _ = circleOf _
    have hw : z / z₀ ≠ 0 := div_ne_zero h hz
    have e₀ : circleOf (t₀ : AddCircle (1 : ℝ)) = circleOf (torusOf z₀) := by rw [ht]
    have e₁ : circleOf ((t₀ + (Complex.log (z / z₀)).im / (2 * π) : ℝ) : AddCircle (1 : ℝ)) =
        circleOf (t₀ : AddCircle (1 : ℝ)) * Complex.exp (Complex.arg (z / z₀) * Complex.I) := by
      rw [circleOf_coe, circleOf_coe, ← Complex.exp_add, Complex.log_im]
      congr 1
      have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi_ne_zero
      push_cast
      field_simp
    rw [e₁, e₀]
    have a₀ := norm_mul_circleOf_torusOf z₀
    have a₁ := norm_mul_circleOf_torusOf z
    have a₂ := Complex.norm_mul_exp_arg_mul_I (z / z₀)
    have n₀ : (‖z₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
    have nz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)
    refine mul_left_cancel₀ nz ?_
    rw [a₁]
    have e₂ : (‖z‖ : ℂ) = (‖z₀‖ : ℂ) * (‖z / z₀‖ : ℂ) := by
      rw [norm_div]
      push_cast
      field_simp
    calc (‖z‖ : ℂ) * (circleOf (torusOf z₀) * Complex.exp (Complex.arg (z / z₀) * Complex.I))
        = ((‖z₀‖ : ℂ) * circleOf (torusOf z₀)) *
            ((‖z / z₀‖ : ℂ) * Complex.exp (Complex.arg (z / z₀) * Complex.I)) := by
          rw [e₂]
          ring
      _ = z := by rw [a₀, a₂, mul_div_cancel₀ z hz]

def spherePoint (x : EuclideanSpace ℝ (Fin k)) (hx : x ≠ 0) : HandleSphere k :=
  ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hx)⟩

open Classical in
def twistOp (γ : Twist k K) (x : EuclideanSpace ℝ (Fin k)) : Fibre K →L[ℝ] Fibre K :=
  if hx : x = 0 then 1 else (γ (spherePoint x hx) : Fibre K →L[ℝ] Fibre K)

theorem twistOp_of_ne (γ : Twist k K) {x : EuclideanSpace ℝ (Fin k)} (hx : x ≠ 0) :
    twistOp γ x = (γ (spherePoint x hx) : Fibre K →L[ℝ] Fibre K) := dite_eq_right hx

theorem isUnit_twistOp (γ : Twist k K) (x : EuclideanSpace ℝ (Fin k)) : IsUnit (twistOp γ x) := by
  unfold twistOp
  split_ifs
  exacts [isUnit_one, Units.isUnit _]

theorem inverse_twistOp_of_ne (γ : Twist k K) {x : EuclideanSpace ℝ (Fin k)} (hx : x ≠ 0) :
    Ring.inverse (twistOp γ x) =
      (((γ (spherePoint x hx))⁻¹ : (Fibre K →L[ℝ] Fibre K)ˣ) : Fibre K →L[ℝ] Fibre K) := by
  rw [twistOp_of_ne γ hx, Ring.inverse_unit]

variable {γ : Twist k K} {y : StructureRep k n}

theorem exists_collar_of_mem_boundary (y : StructureRep k n) (q : y.manifold)
    (hq : q ∈ (manifoldModel (k + n)).boundary y.manifold) :
    ∃ a : collarDomain k n ⊤, (a.1.2.2 : ℝ) = 0 ∧ y.collar.toFun a = q := by
  have h₁ := y.norm_map q hq
  have h₂ : y.map q ∈ collarImage k n ⊤ :=
    ⟨⟨(y.map q).1.1, mem_sphere_zero_iff_norm.2 h₁⟩, trivial, 1, by norm_num, (one_smul ℝ _).symm⟩
  obtain ⟨a, ha⟩ : q ∈ range y.collar.toFun := by
    rw [y.collar.range_toFun]
    exact h₂
  refine ⟨a, ?_, ha⟩
  have h₃ : ‖((collarPoint a.1 : Target k n).1 : EuclideanSpace ℝ (Fin k))‖ = 1 := by
    rw [← y.collar.map_toFun, ha]
    exact h₁
  have h₄ : (a.1.2.2 : ℝ) ≤ 1 := a.1.2.2.2.2
  change ‖(1 - (a.1.2.2 : ℝ) / 2) • (a.1.1 : EuclideanSpace ℝ (Fin k))‖ = 1 at h₃
  rw [norm_smul, mem_sphere_zero_iff_norm.1 a.1.1.2, mul_one,
    Real.norm_of_nonneg (by linarith)] at h₃
  linarith

namespace TwistedEmbedding

variable (e : TwistedEmbedding K γ y)

theorem collapseFun_collar (a : collarDomain k n ⊤) (ha : (a.1.2.2 : ℝ) ≤ 1 / 2) (w : Fibre K) :
    e.collapseFun (collarPoint a.1, (w : FibreSphere K)) =
      ((((γ a.1.1)⁻¹ : (Fibre K →L[ℝ] Fibre K)ˣ) : Fibre K →L[ℝ] Fibre K) w : FibreSphere K) := by
  refine (e.collapseFun_eq_coe_iff _ _ _).2 ⟨(y.collar.toFun a, _), rfl, ?_⟩
  rw [e.collar a ha]
  refine ⟨rfl, congrArg _ ?_⟩
  change ((γ a.1.1 : (Fibre K →L[ℝ] Fibre K)) * (((γ a.1.1)⁻¹ : (Fibre K →L[ℝ] Fibre K)ˣ) :
    Fibre K →L[ℝ] Fibre K)) w = w
  rw [Units.mul_inv]
  rfl

theorem contMDiff_twist (e : TwistedEmbedding K γ y) (v : Fibre K) :
    ContMDiff (𝓡 (k - 1)) 𝓘(ℝ, Fibre K) ∞
      fun u : HandleSphere k => (γ u : Fibre K →L[ℝ] Fibre K) v := by
  intro u₀
  have h4 : ((⟨1 / 4, by norm_num⟩ : unitInterval) : ℝ) < 1 := by norm_num
  let b : HandleSphere k → HandleSphere k × (Fin n → ℝ) × unitInterval :=
    fun u => (u, 0, ⟨1 / 4, by norm_num⟩)
  have hb : ContMDiff (𝓡 (k - 1)) (collarModel k n) ∞ b :=
    contMDiff_id.prodMk (contMDiff_const.prodMk contMDiff_const)
  let a₀ : collarDomain k n ⊤ := ⟨b u₀, trivial, h4⟩
  have hv := isLocalDiffeomorphAt_opensVal (I := collarModel k n) (collarDomain k n ⊤) a₀
  let a : HandleSphere k → collarDomain k n ⊤ := fun u => hv.localInverse (b u)
  have ha : ContMDiffAt (𝓡 (k - 1)) (collarModel k n) ∞ a u₀ :=
    (show ContMDiffAt (collarModel k n) (collarModel k n) ∞ hv.localInverse (b u₀) from
      hv.contMDiffAt_localInverse).comp u₀ hb.contMDiffAt
  have hab : ∀ᶠ u in 𝓝 u₀, (a u).1 = b u :=
    hb.continuous.continuousAt.eventually hv.localInverse_eventuallyEq_right
  have hca : ContMDiffAt (𝓡 (k - 1)) (manifoldModel (k + n)) ∞
      (fun u => y.collar.toFun (a u)) u₀ :=
    y.collar.isLocalDiffeomorph.contMDiff.contMDiffAt.comp u₀ ha
  set p : y.manifold × Fibre K := (y.collar.toFun (a u₀), v) with hp
  obtain ⟨U, hU, L, hL, heq, -⟩ := e.smooth p
  obtain ⟨V, hVU, hVo, hpV⟩ := mem_nhds_iff.1 hU
  have hj : ContMDiffAt (𝓡 (k - 1)) ((manifoldModel (k + n)).prod 𝓘(ℝ, Fibre K)) ∞
      (fun u => (y.collar.toFun (a u), v)) u₀ := hca.prodMk contMDiffAt_const
  have hev : ∀ᶠ u in 𝓝 u₀, (y.collar.toFun (a u), v) ∈ V :=
    hj.continuousAt.preimage_mem_nhds (hVo.mem_nhds hpV)
  have hLj : ContMDiffAt (𝓡 (k - 1))
      𝓘(ℝ, (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K) ∞
      (fun u => L (y.collar.toFun (a u), v)) u₀ :=
    (hL.contMDiffAt hU).comp u₀ hj
  have hs : ContMDiffAt (𝓡 (k - 1)) 𝓘(ℝ, Fibre K) ∞
      (fun u => (L (y.collar.toFun (a u), v)).2) u₀ :=
    (contMDiffAt_iff_contDiffAt.2 (contDiffAt_snd
      (p := L (y.collar.toFun (a u₀), v)))).comp u₀ hLj
  refine hs.congr_of_eventuallyEq ?_
  filter_upwards [hev, hab] with u hu hu'
  have hs : ((a u).1.2.2 : ℝ) ≤ 1 / 2 := by
    rw [hu']
    change (1 / 4 : ℝ) ≤ 1 / 2
    norm_num
  rw [← (heq _ (hVU hu)).2.2, e.collar (a u) hs, hu']

theorem contDiffOn_twistOp (e : TwistedEmbedding K γ y) :
    ContDiffOn ℝ ∞ (twistOp γ) {x | x ≠ 0} := by
  refine contDiffOn_clm_apply.2 fun v => ?_
  cases k with
  | zero => exact fun x hx => absurd (Subsingleton.elim x 0) hx
  | succ d =>
    intro x hx
    refine ContDiffAt.contDiffWithinAt ?_
    let U : Opens (EuclideanSpace ℝ (Fin (d + 1))) := ⟨{x | x ≠ 0}, isOpen_ne⟩
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) ∞
        fun z : U => ‖(z : EuclideanSpace ℝ (Fin (d + 1)))‖⁻¹ • (z : EuclideanSpace ℝ (Fin (d + 1))) := by
      intro z
      have h : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin (d + 1)) => ‖w‖⁻¹ • w) z.1 :=
        ((contDiffAt_norm ℝ z.2).inv (norm_ne_zero_iff.2 z.2)).smul contDiffAt_id
      exact (contMDiffAt_iff_contDiffAt.2 h).comp z (contMDiff_subtype_val z)
    have hs := hf.codRestrict_sphere (n := d) fun z =>
      mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) z.2)
    have hc := (e.contMDiff_twist v).comp hs
    have h := (contMDiffAt_subtype_iff (U := U) (x := ⟨x, hx⟩)
      (f := fun w => twistOp γ w v)).1 ((hc ⟨x, hx⟩).congr_of_eventuallyEq
        (Eventually.of_forall fun z => by
          change twistOp γ z.1 v = (γ (spherePoint z.1 z.2) : Fibre K →L[ℝ] Fibre K) v
          rw [twistOp_of_ne γ z.2]))
    exact contMDiffAt_iff_contDiffAt.1 h

theorem isInteriorPoint_of_norm_lt (q : y.manifold) (x : Fibre K)
    (h : ‖((e.toFun (q, x)).1.1 : EuclideanSpace ℝ (Fin k))‖ < 1) :
    (manifoldModel (k + n)).IsInteriorPoint q := by
  refine ((manifoldModel (k + n)).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_
  obtain ⟨a, ha, rfl⟩ := exists_collar_of_mem_boundary y q hb
  rw [e.collar a (by rw [ha]; norm_num)] at h
  change ‖(1 - (a.1.2.2 : ℝ) / 2) • (a.1.1 : EuclideanSpace ℝ (Fin k))‖ < 1 at h
  rw [ha, zero_div, sub_zero, one_smul, mem_sphere_zero_iff_norm.1 a.1.1.2] at h
  exact lt_irrefl _ h

theorem exists_smooth_collapse (q : y.manifold) (x : Fibre K)
    (z₀ : (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K)
    (h₁ : ((e.toFun (q, x)).1.1 : EuclideanSpace ℝ (Fin k)) = z₀.1.1)
    (h₂ : (e.toFun (q, x)).1.2 = torusMk z₀.1.2) (h₃ : (e.toFun (q, x)).2 = z₀.2)
    (hlt : ‖z₀.1.1‖ < 1) :
    ∃ g : (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K → Fibre K,
      ContDiffAt ℝ ∞ g z₀ ∧ Surjective (fderiv ℝ g z₀) ∧
        ∀ᶠ z in 𝓝 z₀, ∀ h : ‖z.1.1‖ ≤ 1,
          e.collapseFun ((⟨z.1.1, mem_closedBall_zero_iff.2 h⟩, torusMk z.1.2),
            (z.2 : FibreSphere K)) = (g z : FibreSphere K) := by
  set J := (manifoldModel (k + n)).prod 𝓘(ℝ, Fibre K) with hJ
  set p : y.manifold × Fibre K := (q, x) with hp
  obtain ⟨U, hU, L, hL, heq, hinv⟩ := e.smooth p
  obtain ⟨V, hVU, hVo, hpV⟩ := mem_nhds_iff.1 hU
  have hpint : J.IsInteriorPoint p := by
    have hq := e.isInteriorPoint_of_norm_lt q x (h₁.symm ▸ hlt)
    have hx : (𝓘(ℝ, Fibre K)).IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
    have : p ∈ J.interior (y.manifold × Fibre K) := by
      rw [hJ, ModelWithCorners.interior_prod]
      exact ⟨hq, hx⟩
    exact this
  set χ := extChartAt J p with hχ
  set w₀ := χ p with hw₀
  have hχt : χ.target ∈ 𝓝 w₀ := by
    have h : χ.target =ᶠ[𝓝 w₀] range J := extChartAt_target_eventuallyEqSet
    have hr : range J ∈ 𝓝 w₀ := mem_interior_iff_mem_nhds.1 hpint
    filter_upwards [h.mem_iff, hr] with w hw hr using hw.2 hr
  have hχs : χ.symm w₀ = p := χ.left_inv (mem_extChartAt_source p)
  have hsymm : ContinuousAt χ.symm w₀ := by
    exact continuousAt_extChartAt_symm' (mem_extChartAt_source p)
  set φ := L ∘ χ.symm with hφ
  have hφs : ContDiffAt ℝ ∞ φ w₀ := by
    have a : ContMDiffAt 𝓘(ℝ, (Fin (k + n) → ℝ) × Fibre K) J ∞ χ.symm w₀ :=
      (contMDiffOn_extChartAt_symm p).contMDiffAt hχt
    have b : ContMDiffAt J 𝓘(ℝ, (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K) ∞ L
        (χ.symm w₀) := by
      rw [hχs]
      exact hL.contMDiffAt hU
    exact contMDiffAt_iff_contDiffAt.1 (b.comp w₀ a)
  have hχd : MDifferentiableAt J 𝓘(ℝ, (Fin (k + n) → ℝ) × Fibre K) χ p :=
    mdifferentiableAt_extChartAt (mem_chart_source _ p)
  have hLφ : L =ᶠ[𝓝 p] φ ∘ χ := by
    filter_upwards [extChartAt_source_mem_nhds (I := J) p] with z hz
    change L z = L (χ.symm (χ z))
    rw [χ.left_inv hz]
  have hφd : DifferentiableAt ℝ φ w₀ := hφs.differentiableAt (by simp)
  have hcomp := mfderiv_comp (I' := 𝓘(ℝ, (Fin (k + n) → ℝ) × Fibre K)) p
    hφd.mdifferentiableAt hχd
  have hsurj : Surjective (fderiv ℝ φ w₀) := by
    intro c
    obtain ⟨v, hv⟩ := hinv.surjective c
    rw [hLφ.mfderiv_eq] at hv
    refine ⟨mfderiv J 𝓘(ℝ, (Fin (k + n) → ℝ) × Fibre K) χ p v, ?_⟩
    have := DFunLike.congr_fun hcomp v
    rw [mfderiv_eq_fderiv] at this
    exact this.symm.trans hv
  have hbij : Bijective (fderiv ℝ φ w₀) := by
    refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_
      (f := (fderiv ℝ φ w₀).toLinearMap)).2 hsurj, hsurj⟩
    simp only [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_fin_fun]
  set d := (LinearEquiv.ofBijective (fderiv ℝ φ w₀).toLinearMap hbij).toContinuousLinearEquiv
    with hd
  have hd' : HasFDerivAt φ (d : (Fin (k + n) → ℝ) × Fibre K →L[ℝ]
      (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K) w₀ := hφd.hasFDerivAt
  have hstrict := hφs.hasStrictFDerivAt' hd' (by simp)
  set ψ := hφs.localInverse hd' (by simp) with hψ
  have hψs : ContDiffAt ℝ ∞ ψ (φ w₀) := hφs.to_localInverse hd' (by simp)
  have hψ₀ : ψ (φ w₀) = w₀ := hφs.localInverse_apply_image hd' (by simp)
  have hψr : ∀ᶠ z in 𝓝 (φ w₀), φ (ψ z) = z := hstrict.eventually_right_inverse
  have hψd : HasFDerivAt ψ (d.symm : (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K →L[ℝ]
      (Fin (k + n) → ℝ) × Fibre K) (φ w₀) := hstrict.to_localInverse.hasFDerivAt
  have hφ₀ : φ w₀ = L p := by rw [hφ, comp_apply, hχs]
  have hLp := heq p (mem_of_mem_nhds hU)
  set c : Fin n → ℝ := (L p).1.2 - z₀.1.2 with hc
  have hcz : ∀ t : Fin n → ℝ, torusMk (t + c) = torusMk t := by
    intro t
    have h : torusMk (L p).1.2 = torusMk z₀.1.2 := hLp.2.1.symm.trans h₂
    funext i
    have hi : (((L p).1.2 i : ℝ) : AddCircle (1 : ℝ)) = (z₀.1.2 i : AddCircle (1 : ℝ)) :=
      congrFun h i
    change ((t i + ((L p).1.2 i - z₀.1.2 i) : ℝ) : AddCircle (1 : ℝ)) = (t i : AddCircle (1 : ℝ))
    rw [AddCircle.coe_add, AddCircle.coe_sub, hi, sub_self, add_zero]
  let τ : (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K →
      (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K := fun z => ((z.1.1, z.1.2 + c), z.2)
  have hτ₀ : τ z₀ = φ w₀ := by
    rw [hφ₀]
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · exact h₁.symm.trans hLp.1
    · exact add_sub_cancel _ _
    · exact h₃.symm.trans hLp.2.2
  have hτs : ContDiff ℝ ∞ τ :=
    ((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).add contDiff_const)).prodMk contDiff_snd
  have hτd : HasFDerivAt τ (ContinuousLinearMap.id ℝ _) z₀ := by
    have e₁ : τ = fun z => z + ((0, c), 0) := funext fun z =>
      Prod.ext (Prod.ext (add_zero _).symm rfl) (add_zero _).symm
    rw [e₁]
    exact (hasFDerivAt_id z₀).add_const _
  refine ⟨fun z => (ψ (τ z)).2, ?_, ?_, ?_⟩
  · exact contDiffAt_snd.comp z₀ ((hτ₀ ▸ hψs).comp z₀ hτs.contDiffAt)
  · have h : HasFDerivAt (fun z => (ψ (τ z)).2)
        ((ContinuousLinearMap.snd ℝ (Fin (k + n) → ℝ) (Fibre K)).comp
          (d.symm : (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K →L[ℝ]
            (Fin (k + n) → ℝ) × Fibre K)) z₀ := by
      have h₄ := (hτ₀.symm ▸ hψd : HasFDerivAt ψ _ (τ z₀)).comp z₀ hτd
      rw [ContinuousLinearMap.comp_id] at h₄
      exact (ContinuousLinearMap.snd ℝ (Fin (k + n) → ℝ) (Fibre K)).hasFDerivAt.comp z₀ h₄
    rw [h.fderiv]
    intro v
    exact ⟨d (0, v), by simp⟩
  · have hτc : Tendsto τ (𝓝 z₀) (𝓝 (φ w₀)) := hτ₀ ▸ hτs.continuous.tendsto z₀
    have hψc : Tendsto ψ (𝓝 (φ w₀)) (𝓝 w₀) := by
      have h := hψs.continuousAt.tendsto
      rwa [hψ₀] at h
    have hmem : ∀ᶠ w in 𝓝 w₀, χ.symm w ∈ V :=
      hsymm.preimage_mem_nhds (hVo.mem_nhds (hχs.symm ▸ hpV))
    filter_upwards [hτc.eventually hψr, (hψc.comp hτc).eventually hmem] with z hz hzV h
    have hL' := heq (χ.symm (ψ (τ z))) (hVU hzV)
    have hLz : L (χ.symm (ψ (τ z))) = τ z := hz
    rw [hLz] at hL'
    have e₂ : (χ.symm (ψ (τ z))).2 = (ψ (τ z)).2 := rfl
    have e₃ : (e.toFun (χ.symm (ψ (τ z)))).1 =
        (⟨z.1.1, mem_closedBall_zero_iff.2 h⟩, torusMk z.1.2) :=
      Prod.ext (Subtype.ext hL'.1) (hL'.2.1.trans (hcz _))
    have e₄ := e.collapseFun_apply (χ.symm (ψ (τ z)))
    rw [e₃, hL'.2.2, e₂] at e₄
    exact e₄

end TwistedEmbedding

end Novikov.WallSurgery.Tori
