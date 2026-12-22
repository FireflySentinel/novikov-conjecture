module

public import Novikov.WallSurgery.Tori.Normal.TubeData
public import Novikov.WallSurgery.Tori.Cover
public import Novikov.HomotopySphere.Framed.Cobordant.Embedding
public import Novikov.HomotopySphere.Framed.Cobordant.GeneralPosition
public import Novikov.WallSurgery.Tori.CobordismNormal
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff Real ComplexConjugate

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)
open _root_.Novikov.WallSurgery.Normal (exists_partialDiffeomorph)

def collarAmb (k n : ℕ) (p : (Fin k → ℝ) × (Fin n → ℝ)) :
    EuclideanSpace ℝ (Fin k) × (Fin n → ℂ) :=
  (WithLp.toLp 2 p.1, fun i => Complex.exp ((2 * π * p.2 i : ℝ) * Complex.I))

theorem contDiff_collarAmb (k n : ℕ) : ContDiff ℝ ∞ (collarAmb k n) := by
  refine ContDiff.prodMk ?_ (contDiff_pi.2 fun i => ?_)
  · exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin k => ℝ).symm.contDiff.comp contDiff_fst
  · exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (contDiff_pi.1 contDiff_snd i))).mul contDiff_const)

theorem injective_angle_fderiv_collarAmb {k n : ℕ} (p q : (Fin k → ℝ) × (Fin n → ℝ))
    (h₁ : (fderiv ℝ (collarAmb k n) p q).1 = 0)
    (h₂ : angleCLM (collarAmb k n p).2 (fderiv ℝ (collarAmb k n) p q).2 = 0) : q = 0 := by
  set e : (Fin k → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin k => ℝ).symm.toContinuousLinearMap with he
  set g : Fin n → (Fin k → ℝ) × (Fin n → ℝ) →L[ℝ] ℂ := fun i =>
    Complex.exp ((2 * π * p.2 i : ℝ) * Complex.I) •
      ((Complex.I * (2 * π : ℝ)) • Complex.ofRealCLM.comp
        ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _))) with hg
  have hc : ∀ i, HasFDerivAt
      (fun p : (Fin k → ℝ) × (Fin n → ℝ) => Complex.exp ((2 * π * p.2 i : ℝ) * Complex.I))
      (g i) p := by
    intro i
    have hL : HasFDerivAt (fun p : (Fin k → ℝ) × (Fin n → ℝ) => ((2 * π * p.2 i : ℝ) : ℂ) *
        Complex.I) ((Complex.I * (2 * π : ℝ)) • Complex.ofRealCLM.comp
          ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _))) p := by
      have h := ((Complex.I * (2 * π : ℝ)) • Complex.ofRealCLM.comp
        ((ContinuousLinearMap.proj (R := ℝ) i).comp
          (ContinuousLinearMap.snd ℝ (Fin k → ℝ) (Fin n → ℝ)))).hasFDerivAt (x := p)
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      change ((2 * π * x.2 i : ℝ) : ℂ) * Complex.I = Complex.I * (2 * π : ℝ) * (x.2 i : ℂ)
      push_cast
      ring
    exact hL.cexp
  have h : HasFDerivAt (collarAmb k n)
      ((e.comp (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.pi g)) p :=
    (e.hasFDerivAt.comp p hasFDerivAt_fst).prodMk (hasFDerivAt_pi.2 hc)
  rw [h.fderiv] at h₁ h₂
  have e₁ : q.1 = 0 := by
    have h₃ : e q.1 = 0 := h₁
    exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin k => ℝ).symm.injective
      (h₃.trans (map_zero _).symm)
  have e₂ : q.2 = 0 := by
    funext i
    have h₃ := congrFun h₂ i
    rw [angleCLM_apply] at h₃
    set z := Complex.exp ((2 * π * p.2 i : ℝ) * Complex.I) with hz
    have h₄ : conj z * z = 1 := by
      rw [Complex.conj_mul', hz, Complex.norm_exp_ofReal_mul_I]
      norm_num
    change (2 * π)⁻¹ * (conj z * (z * (Complex.I * (2 * π : ℝ) * (q.2 i : ℂ)))).im = 0 at h₃
    rw [← mul_assoc (conj z), h₄, one_mul] at h₃
    have h₅ : (Complex.I * (2 * π : ℝ) * (q.2 i : ℂ)).im = 2 * π * q.2 i := by
      rw [mul_assoc, Complex.I_mul_im, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [h₅, ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul] at h₃
    exact h₃
  exact Prod.ext e₁ e₂

theorem norm_toCircle (t : AddCircle (1 : ℝ)) : ‖(AddCircle.toCircle t : ℂ)‖ = 1 :=
  Circle.norm_coe _

theorem toCircle_coe_eq_exp (t : ℝ) :
    (AddCircle.toCircle (t : AddCircle (1 : ℝ)) : ℂ) = Complex.exp ((2 * π * t : ℝ) * Complex.I) := by
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one]

def targetAmb (k n : ℕ) (z : Target k n) : EuclideanSpace ℝ (Fin k) × (Fin n → ℂ) :=
  ((z.1 : EuclideanSpace ℝ (Fin k)), fun i => (AddCircle.toCircle (z.2 i) : ℂ))

theorem continuous_targetAmb (k n : ℕ) : Continuous (targetAmb k n) :=
  (continuous_subtype_val.comp continuous_fst).prodMk (continuous_pi fun i =>
    continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp
      ((continuous_apply i).comp continuous_snd)))

theorem targetAmb_collarPoint {k n : ℕ} {O : Opens (HandleSphere k)} (a : collarDomain k n O) :
    targetAmb k n (collarPoint a.1) = collarAmb k n (collarCoord a) := by
  refine Prod.ext rfl (funext fun i => ?_)
  exact toCircle_coe_eq_exp _

theorem exists_smooth_target {k n : ℕ} (y : StructureRep k n) :
    ∃ G : y.manifold → EuclideanSpace ℝ (Fin k) × (Fin n → ℂ),
      ContMDiff (manifoldModel (k + n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × (Fin n → ℂ)) ∞ G ∧
        (∀ x, 9 / 16 ≤ ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖ →
          G x = targetAmb k n (y.map x)) ∧
        ∀ x, dist (G x) (targetAmb k n (y.map x)) < 1 / 64 := by
  set J := manifoldModel (k + n) with hJ
  set F₀ : y.manifold → EuclideanSpace ℝ (Fin k) × (Fin n → ℂ) := fun x => targetAmb k n (y.map x)
    with hF₀
  have hF₀c : Continuous F₀ := (continuous_targetAmb k n).comp y.map.continuous
  have hrc : Continuous fun x => ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖ :=
    continuous_norm.comp (continuous_subtype_val.comp (continuous_fst.comp y.map.continuous))
  classical
  set t : y.manifold → Set (EuclideanSpace ℝ (Fin k) × (Fin n → ℂ)) := fun x =>
    if 9 / 16 ≤ ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖ then {F₀ x}
    else ball (F₀ x) (1 / 64) with ht
  have htc : ∀ x, Convex ℝ (t x) := fun x => by
    rw [ht]
    dsimp only
    split_ifs
    · exact convex_singleton _
    · exact convex_ball _ _
  have hmem : ∀ x, F₀ x ∈ t x := fun x => by
    rw [ht]
    dsimp only
    split_ifs
    · rfl
    · exact mem_ball_self (by norm_num)
  have hloc : ∀ x, ∃ U ∈ 𝓝 x, ∃ g : y.manifold → EuclideanSpace ℝ (Fin k) × (Fin n → ℂ),
      ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × (Fin n → ℂ)) ∞ g U ∧ ∀ z ∈ U, g z ∈ t z := by
    intro x
    by_cases hx : 17 / 32 < ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖
    · obtain ⟨a, ha⟩ := exists_collar_eq y (lt_trans (by norm_num) hx)
      obtain ⟨Φ, haΦ, he⟩ := exists_partialDiffeomorph (y.collar.isLocalDiffeomorph a)
      have hxΦ : x ∈ Φ.target := by
        rw [← ha, he haΦ]
        exact Φ.map_source' haΦ
      refine ⟨Φ.target, Φ.open_target.mem_nhds hxΦ, F₀, ?_, fun z _ => hmem z⟩
      have h₁ : ContMDiff (collarModel k n) 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × (Fin n → ℂ)) ∞
          (fun b : collarDomain k n ⊤ => collarAmb k n (collarCoord b)) :=
        (contDiff_collarAmb k n).contMDiff.comp mdifferentiable_collarCoord
      refine (h₁.comp_contMDiffOn Φ.contMDiffOn_invFun).congr fun z hz => ?_
      have h₂ : y.collar.toFun (Φ.invFun z) = z :=
        (he (Φ.map_target' hz)).trans (Φ.right_inv' hz)
      change targetAmb k n (y.map z) = collarAmb k n (collarCoord (Φ.invFun z))
      rw [← targetAmb_collarPoint, ← y.collar.map_toFun, h₂]
    · set U := {z | ‖((y.map z).1 : EuclideanSpace ℝ (Fin k))‖ < 9 / 16 ∧
        dist (F₀ x) (F₀ z) < 1 / 64} with hU
      have hUo : IsOpen U := (isOpen_lt hrc continuous_const).inter
        (isOpen_lt (continuous_const.dist hF₀c) continuous_const)
      have hxU : x ∈ U := ⟨lt_of_le_of_lt (not_lt.1 hx) (by norm_num), by
        rw [dist_self]
        norm_num⟩
      refine ⟨U, hUo.mem_nhds hxU, fun _ => F₀ x, contMDiffOn_const, fun z hz => ?_⟩
      rw [ht]
      dsimp only
      rw [ite_eq_right (not_le.2 hz.1)]
      exact hz.2
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local J htc hloc
  refine ⟨g, g.contMDiff, fun x hx => ?_, fun x => ?_⟩
  · have h := hg x
    rw [ht] at h
    dsimp only at h
    rw [ite_eq_left hx] at h
    exact h
  · have h := hg x
    rw [ht] at h
    dsimp only at h
    split_ifs at h
    · rw [show g x = F₀ x from h, dist_self]
      norm_num
    · exact h

def unitize (z : ℂ) : ℂ := (‖z‖⁻¹ : ℝ) • z

theorem norm_unitize {z : ℂ} (hz : z ≠ 0) : ‖unitize z‖ = 1 := by
  rw [unitize, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]

theorem unitize_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : unitize z = z := by
  rw [unitize, hz, inv_one, one_smul]

theorem contDiffAt_unitize {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ unitize z :=
  ((contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.2 hz)).smul contDiffAt_id

theorem ne_zero_of_norm_sub_lt {z e : ℂ} (he : ‖e‖ = 1) (h : ‖z - e‖ < 1) : z ≠ 0 := by
  rintro rfl
  rw [zero_sub, norm_neg, he] at h
  exact lt_irrefl _ h

theorem norm_unitize_sub_le {z e : ℂ} (he : ‖e‖ = 1) (h : ‖z - e‖ < 1) :
    ‖unitize z - e‖ ≤ 2 * ‖z - e‖ := by
  have hz := ne_zero_of_norm_sub_lt he h
  have h₁ : ‖unitize z - z‖ = |1 - ‖z‖| := by
    have e₁ : unitize z - z = ((‖z‖⁻¹ - 1 : ℝ)) • z := by
      rw [unitize, sub_smul, one_smul]
    rw [e₁, norm_smul, Real.norm_eq_abs]
    conv_lhs => enter [2]; rw [← abs_norm]
    rw [← abs_mul, sub_mul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz), one_mul]
  have h₂ : |1 - ‖z‖| ≤ ‖z - e‖ := by
    rw [abs_sub_comm, ← he]
    exact abs_norm_sub_norm_le z e
  calc ‖unitize z - e‖ ≤ ‖unitize z - z‖ + ‖z - e‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * ‖z - e‖ := by rw [h₁]; linarith

theorem mfderiv_clm_apply_comp {E H M E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → E'} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, E') f x) (φ : E' →L[ℝ] F)
    (v : TangentSpace I x) :
    mfderiv I 𝓘(ℝ, F) (fun z => φ (f z)) x v = φ (mfderiv I 𝓘(ℝ, E') f x v) :=
  DFunLike.congr_fun (φ.hasFDerivAt.hasMFDerivAt.comp x hf.hasMFDerivAt).mfderiv v

theorem exists_tubeData {k n : ℕ} (y : StructureRep k n) :
    Nonempty (TubeData y (2 * (k + n) + 2)) := by
  set J := manifoldModel (k + n) with hJ
  obtain ⟨G, hG, hGeq, hGd⟩ := exists_smooth_target y
  obtain ⟨L, h, hh, hhi, hhd⟩ := HomotopySphere.Framed.exists_whitney J y.manifold
  obtain ⟨A, -, hAi, hAd⟩ := HomotopySphere.Framed.exists_perturbation (I := J) (W := y.manifold)
    (F := Fin (2 * (k + n) + 1) → ℝ) (f := fun _ => 0) (g := h) contMDiff_const hh
    (fun x x' hx _ => hhi hx) (fun x v _ hv => hhd x v hv)
    (by rw [finrank_fin_fun, finrank_fin_fun]) one_pos
  set ι : y.manifold → Fin (2 * (k + n) + 1) → ℝ := fun x => A (h x) with hι
  have hιs : ContMDiff J 𝓘(ℝ, Fin (2 * (k + n) + 1) → ℝ) ∞ ι := A.contDiff.contMDiff.comp hh
  have hιi : Injective ι := fun x x' e => hAi (by simpa [hι] using e)
  have hιd : ∀ x (v : TangentSpace J x), mfderiv J 𝓘(ℝ, Fin (2 * (k + n) + 1) → ℝ) ι x v = 0 →
      v = 0 := by
    intro x v hv
    refine hAd x v ?_
    have e : (fun y => (0 : Fin (2 * (k + n) + 1) → ℝ) + A (h y)) = ι :=
      funext fun _ => zero_add _
    rw [e]
    exact hv
  set r : y.manifold → ℝ := fun x => ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖ with hr
  have hrc : Continuous r :=
    continuous_norm.comp (continuous_subtype_val.comp (continuous_fst.comp y.map.continuous))
  set e : y.manifold → Fin n → ℂ := fun x => (targetAmb k n (y.map x)).2 with he
  have hen : ∀ x i, ‖e x i‖ = 1 := fun x i => norm_toCircle _
  have hGc : ∀ x i, ‖(G x).2 i - e x i‖ < 1 / 64 := by
    intro x i
    have h₁ := hGd x
    rw [Prod.dist_eq, max_lt_iff] at h₁
    have h₂ := lt_of_le_of_lt (dist_le_pi_dist (G x).2 (targetAmb k n (y.map x)).2 i) h₁.2
    rwa [dist_eq_norm] at h₂
  have hG0 : ∀ x i, (G x).2 i ≠ 0 := fun x i =>
    ne_zero_of_norm_sub_lt (hen x i) (lt_trans (hGc x i) (by norm_num))
  set disc : y.manifold → EuclideanSpace ℝ (Fin k) := fun x => (G x).1 with hdisc
  set circ : y.manifold → Fin n → ℂ := fun x i => unitize ((G x).2 i) with hcirc
  have hcn : ∀ x i, ‖circ x i‖ = 1 := fun x i => norm_unitize (hG0 x i)
  have hce : ∀ x i, ‖circ x i - e x i‖ < 1 / 32 := by
    intro x i
    have h₁ := norm_unitize_sub_le (hen x i) (lt_trans (hGc x i) (by norm_num))
    refine lt_of_le_of_lt h₁ ?_
    have := hGc x i
    linarith
  have hnear : ∀ x, 9 / 16 ≤ r x → disc x = (y.map x).1 ∧ circ x = e x := by
    intro x hx
    have h₁ := hGeq x hx
    refine ⟨congrArg Prod.fst h₁, funext fun i => ?_⟩
    change unitize ((G x).2 i) = e x i
    rw [show (G x).2 = e x from congrArg Prod.snd h₁]
    exact unitize_of_norm_eq_one (hen x i)
  have hfar : ∀ x, r x < 5 / 8 → ‖disc x‖ < 5 / 8 := by
    intro x hx
    by_cases h9 : 9 / 16 ≤ r x
    · rw [(hnear x h9).1]
      exact hx
    · have h₁ := hGd x
      rw [Prod.dist_eq, max_lt_iff] at h₁
      have h₂ := norm_le_norm_add_norm_sub' (disc x) ((y.map x).1 : EuclideanSpace ℝ (Fin k))
      rw [← dist_eq_norm] at h₂
      have h₃ : dist (disc x) ((y.map x).1 : EuclideanSpace ℝ (Fin k)) < 1 / 64 := h₁.1
      have h₄ : r x < 9 / 16 := not_le.1 h9
      change r x < _ at hx
      have h₅ : ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖ = r x := rfl
      linarith
  set β : EuclideanSpace ℝ (Fin k) → ℝ := fun v => expNegInvGlue (25 / 64 - ‖v‖ ^ 2) with hβ
  have hβs : ContDiff ℝ ∞ β :=
    expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hβ0 : ∀ v, β v = 0 ↔ 5 / 8 ≤ ‖v‖ := by
    intro v
    rw [hβ]
    dsimp only
    rw [expNegInvGlue.zero_iff_nonpos, sub_nonpos,
      show (25 / 64 : ℝ) = (5 / 8) ^ 2 by norm_num,
      pow_le_pow_iff_left₀ (by norm_num) (norm_nonneg _) two_ne_zero]
  have hβd : ∀ x, β (disc x) = 0 ↔ 5 / 8 ≤ r x := by
    intro x
    rw [hβ0]
    constructor
    · intro h₁
      exact le_of_not_gt fun h₂ => (hfar x h₂).not_ge h₁
    · intro h₁
      rw [(hnear x (le_trans (by norm_num) h₁)).1]
      exact h₁
  set Tf : ((Fin (2 * (k + n) + 1) → ℝ) × ℝ) ≃L[ℝ] Fibre (2 * (k + n) + 2) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [finrank_prod, finrank_fin_fun, finrank_self, finrank_euclideanSpace_fin]) with hTf
  set Q : EuclideanSpace ℝ (Fin k) × (Fin (2 * (k + n) + 1) → ℝ) →
      (Fin (2 * (k + n) + 1) → ℝ) × ℝ := fun p => (β p.1 • p.2, β p.1) with hQ
  have hQs : ContDiff ℝ ∞ Q :=
    ((hβs.comp contDiff_fst).smul contDiff_snd).prodMk (hβs.comp contDiff_fst)
  set fib : y.manifold → Fibre (2 * (k + n) + 2) := fun x => Tf (Q (disc x, ι x)) with hfib
  have hdiscs : ContMDiff J 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ disc :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin k)) (Fin n → ℂ)).contDiff.contMDiff.comp hG
  have hG2 : ContMDiff J 𝓘(ℝ, Fin n → ℂ) ∞ fun x => (G x).2 :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin k)) (Fin n → ℂ)).contDiff.contMDiff.comp hG
  have hcircs : ContMDiff J 𝓘(ℝ, Fin n → ℂ) ∞ circ := by
    refine contMDiff_pi_module_iff.2 fun i x => ?_
    exact (contDiffAt_unitize (hG0 x i)).contMDiffAt.comp x (contMDiff_pi_module_iff.1 hG2 i x)
  have hpair : ContMDiff J 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × (Fin (2 * (k + n) + 1) → ℝ)) ∞
      fun x => (disc x, ι x) := hdiscs.prodMk_space hιs
  have hfibs : ContMDiff J 𝓘(ℝ, Fibre (2 * (k + n) + 2)) ∞ fib :=
    Tf.contDiff.contMDiff.comp (hQs.contMDiff.comp hpair)
  have hamb : ContMDiff J 𝓘(ℝ, TubeAmb k n (2 * (k + n) + 2)) ∞
      fun x => ((disc x, circ x), fib x) := (hdiscs.prodMk_space hcircs).prodMk_space hfibs
  have hfib0 : ∀ x, 5 / 8 ≤ r x → fib x = 0 := by
    intro x hx
    have h₁ := (hβd x).2 hx
    change Tf (β (disc x) • ι x, β (disc x)) = 0
    rw [h₁, zero_smul, Prod.mk_zero_zero, map_zero]
  have hcircle : ∀ x i, 5 / 8 ≤ r x → circ x i = AddCircle.toCircle ((y.map x).2 i) := by
    intro x i hx
    rw [(hnear x (le_trans (by norm_num) hx)).2]
    rfl
  have hinj : Injective fun x => ((disc x, circ x), fib x) := by
    intro x x' hxx
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hxx
    obtain ⟨h₁, h₃⟩ := Prod.ext_iff.1 h₁
    change fib x = fib x' at h₂
    change disc x = disc x' at h₁
    change circ x = circ x' at h₃
    have h₄ := Tf.injective h₂
    obtain ⟨h₅, h₆⟩ := Prod.ext_iff.1 h₄
    change β (disc x) • ι x = β (disc x') • ι x' at h₅
    change β (disc x) = β (disc x') at h₆
    by_cases h0 : β (disc x) = 0
    · have hx := (hβd x).1 h0
      have hx' := (hβd x').1 (h₆ ▸ h0)
      have hf : y.map x = y.map x' := by
        refine Prod.ext (Subtype.ext ?_) (funext fun i => ?_)
        · rw [← (hnear x (le_trans (by norm_num) hx)).1,
            ← (hnear x' (le_trans (by norm_num) hx')).1, h₁]
        · refine AddCircle.injective_toCircle one_ne_zero (Subtype.ext ?_)
          rw [← hcircle x i hx, ← hcircle x' i hx', h₃]
      obtain ⟨a, ha⟩ := exists_collar_eq y (lt_of_lt_of_le (by norm_num) hx)
      obtain ⟨b, hb⟩ := exists_collar_eq y (lt_of_lt_of_le (by norm_num) hx')
      rw [← ha, ← hb]
      refine collar_eq_of_collarPoint_eq y ?_
      rw [← y.collar.map_toFun, ← y.collar.map_toFun, ha, hb, hf]
    · rw [← h₆] at h₅
      exact hιi (smul_right_injective _ h0 h₅)
  have himm : ∀ x, Injective ((angleD k (2 * (k + n) + 2) (circ x)).comp
      (mfderiv J 𝓘(ℝ, TubeAmb k n (2 * (k + n) + 2))
        (fun x => ((disc x, circ x), fib x)) x)) := by
    intro x
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hd : MDifferentiableAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) disc x :=
      (hdiscs x).mdifferentiableAt (by simp)
    have hcd : MDifferentiableAt J 𝓘(ℝ, Fin n → ℂ) circ x := (hcircs x).mdifferentiableAt (by simp)
    have hfd : MDifferentiableAt J 𝓘(ℝ, Fibre (2 * (k + n) + 2)) fib x :=
      (hfibs x).mdifferentiableAt (by simp)
    have hambd : MDifferentiableAt J 𝓘(ℝ, TubeAmb k n (2 * (k + n) + 2))
        (fun x => ((disc x, circ x), fib x)) x := (hamb x).mdifferentiableAt (by simp)
    change angleD k (2 * (k + n) + 2) (circ x) (mfderiv J
      𝓘(ℝ, TubeAmb k n (2 * (k + n) + 2)) (fun x => ((disc x, circ x), fib x)) x v) = 0 at hv
    set D := mfderiv J 𝓘(ℝ, TubeAmb k n (2 * (k + n) + 2)) (fun x => ((disc x, circ x), fib x)) x v
      with hD
    have h₁ : mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) disc x v = 0 :=
      (mfderiv_clm_apply_comp hambd ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin k))
        (Fin n → ℂ)).comp (ContinuousLinearMap.fst ℝ _ _)) v).trans
          (congrArg (fun w : TubeLift k n (2 * (k + n) + 2) => w.1.1) hv)
    have h₂ : mfderiv J 𝓘(ℝ, Fibre (2 * (k + n) + 2)) fib x v = 0 :=
      (mfderiv_clm_apply_comp hambd (ContinuousLinearMap.snd ℝ _ _) v).trans
        (congrArg (fun w : TubeLift k n (2 * (k + n) + 2) => w.2) hv)
    have h₃ : angleCLM (circ x) (mfderiv J 𝓘(ℝ, Fin n → ℂ) circ x v) = 0 :=
      (congrArg (angleCLM (circ x)) (mfderiv_clm_apply_comp hambd ((ContinuousLinearMap.snd ℝ
        (EuclideanSpace ℝ (Fin k)) (Fin n → ℂ)).comp (ContinuousLinearMap.fst ℝ _ _)) v)).trans
          (congrArg (fun w : TubeLift k n (2 * (k + n) + 2) => w.1.2) hv)
    have hpairq : ContMDiff J 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × (Fin n → ℂ)) ∞
        fun x => (disc x, circ x) := hdiscs.prodMk_space hcircs
    have hpd : ∀ z (u : TangentSpace J z),
        mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × (Fin n → ℂ)) (fun x => (disc x, circ x)) z u =
          (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) disc z u,
            mfderiv J 𝓘(ℝ, Fin n → ℂ) circ z u) := by
      intro z u
      have h := (hpairq z).mdifferentiableAt (by simp)
      exact Prod.ext (mfderiv_clm_apply_comp h (ContinuousLinearMap.fst ℝ _ _) u).symm
        (mfderiv_clm_apply_comp h (ContinuousLinearMap.snd ℝ _ _) u).symm
    by_cases hx : r x < 5 / 8
    · have h0 : β (disc x) ≠ 0 := fun h => (hx.trans_le ((hβd x).1 h)).false
      have hp : MDifferentiableAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × (Fin (2 * (k + n) + 1) → ℝ))
          (fun x => (disc x, ι x)) x := (hpair x).mdifferentiableAt (by simp)
      have hid : MDifferentiableAt J 𝓘(ℝ, Fin (2 * (k + n) + 1) → ℝ) ι x :=
        (hιs x).mdifferentiableAt (by simp)
      have hps : mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × (Fin (2 * (k + n) + 1) → ℝ))
          (fun x => (disc x, ι x)) x v =
          (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) disc x v,
            mfderiv J 𝓘(ℝ, Fin (2 * (k + n) + 1) → ℝ) ι x v) :=
        Prod.ext (mfderiv_clm_apply_comp hp (ContinuousLinearMap.fst ℝ _ _) v).symm
          (mfderiv_clm_apply_comp hp (ContinuousLinearMap.snd ℝ _ _) v).symm
      have hQd : DifferentiableAt ℝ Q (disc x, ι x) := (hQs.differentiable (by simp)) _
      have hcomp := (Tf.toContinuousLinearMap.hasFDerivAt.comp (disc x, ι x)
        hQd.hasFDerivAt).hasMFDerivAt.comp x hp.hasMFDerivAt
      have h₄ := DFunLike.congr_fun (hcomp.mfderiv) v
      change mfderiv J 𝓘(ℝ, Fibre (2 * (k + n) + 2)) fib x v = _ at h₄
      replace h₄ := h₂.symm.trans (h₄.trans (congrArg (fun z =>
        Tf (fderiv ℝ Q (disc x, ι x) z)) hps))
      rw [h₁] at h₄
      set w : Fin (2 * (k + n) + 1) → ℝ := mfderiv J 𝓘(ℝ, Fin (2 * (k + n) + 1) → ℝ) ι x v with hw
      have hin : HasFDerivAt (fun w : Fin (2 * (k + n) + 1) → ℝ => (β (disc x) • w, β (disc x)))
          (((β (disc x)) • ContinuousLinearMap.id ℝ (Fin (2 * (k + n) + 1) → ℝ)).prod 0) (ι x) :=
        ((β (disc x)) • ContinuousLinearMap.id ℝ (Fin (2 * (k + n) + 1) → ℝ)).hasFDerivAt.prodMk
          (hasFDerivAt_const (β (disc x)) (ι x))
      have hin' := hQd.hasFDerivAt.comp (ι x) (hasFDerivAt_prodMk_right (disc x) (ι x))
      have h₅ := DFunLike.congr_fun (hin'.unique hin) w
      change fderiv ℝ Q (disc x, ι x) (0, w) = (β (disc x) • w, 0) at h₅
      have h₆ := Tf.injective ((h₄.trans (congrArg Tf h₅)).symm.trans (map_zero Tf).symm)
      have h₇ : β (disc x) • w = 0 := congrArg Prod.fst h₆
      exact hιd x v ((smul_eq_zero.1 h₇).resolve_left h0)
    · have hx' : 5 / 8 ≤ r x := not_lt.1 hx
      obtain ⟨a, ha⟩ := exists_collar_eq y (lt_of_lt_of_le (by norm_num) hx')
      have hld := y.collar.isLocalDiffeomorph a
      have hcm : MDifferentiableAt (collarModel k n) J y.collar.toFun a :=
        hld.mdifferentiableAt (by simp)
      have hbij : Surjective (mfderiv (collarModel k n) J y.collar.toFun a) := by
        have h := (hld.mfderivToContinuousLinearEquiv (by simp)).surjective
        rw [← hld.mfderivToContinuousLinearEquiv_coe (by simp)]
        exact h
      subst ha
      obtain ⟨w, rfl⟩ := hbij v
      have hev : ∀ᶠ b in 𝓝 a, (disc (y.collar.toFun b), circ (y.collar.toFun b)) =
          collarAmb k n (collarCoord b) := by
        have h9 : ∀ᶠ b in 𝓝 a, 9 / 16 < r (y.collar.toFun b) :=
          (hrc.comp y.collar.isLocalDiffeomorph.contMDiff.continuous).continuousAt.eventually_const_lt
            (lt_of_lt_of_le (by norm_num) hx')
        filter_upwards [h9] with b hb
        obtain ⟨h₄, h₅⟩ := hnear _ hb.le
        rw [h₄, h₅, ← targetAmb_collarPoint, ← y.collar.map_toFun]
        rfl
      have hcc : MDifferentiableAt (collarModel k n) 𝓘(ℝ, (Fin k → ℝ) × (Fin n → ℝ))
          (collarCoord (j := k) (n := n) (O := ⊤)) a :=
        (mdifferentiable_collarCoord a).mdifferentiableAt (by simp)
      have hR := ((contDiff_collarAmb k n).differentiable (by simp)
        (collarCoord a)).hasFDerivAt.hasMFDerivAt.comp a hcc.hasMFDerivAt
      have hL := ((hpairq (y.collar.toFun a)).mdifferentiableAt (by simp)).hasMFDerivAt.comp a
        hcm.hasMFDerivAt
      have key := hasMFDerivAt_unique (hL.congr_of_eventuallyEq (hev.mono fun b hb => hb.symm)) hR
      have h₄ := DFunLike.congr_fun key w
      set q : (Fin k → ℝ) × (Fin n → ℝ) := mfderiv (collarModel k n)
        𝓘(ℝ, (Fin k → ℝ) × (Fin n → ℝ)) collarCoord a w with hq
      replace h₄ := (hpd _ (mfderiv (collarModel k n) J y.collar.toFun a w)).symm.trans
        (show _ = fderiv ℝ (collarAmb k n) (collarCoord a) q from h₄)
      have hz : circ (y.collar.toFun a) = (collarAmb k n (collarCoord a)).2 :=
        congrArg Prod.snd hev.self_of_nhds
      have hq0 : q = 0 := by
        refine injective_angle_fderiv_collarAmb (collarCoord a) q ?_ ?_
        · rw [← h₄]
          exact h₁
        · rw [← h₄, ← hz]
          exact h₃
      have hw : w = 0 := injective_mfderiv_collarCoord a (hq0.trans (map_zero (mfderiv
        (collarModel k n) 𝓘(ℝ, (Fin k → ℝ) × (Fin n → ℝ)) collarCoord a)).symm)
      rw [hw]
      exact map_zero _
  have hball : ∀ x, ‖disc x‖ ≤ 1 := by
    intro x
    by_cases hx : r x < 5 / 8
    · exact (hfar x hx).le.trans (by norm_num)
    · rw [(hnear x (le_trans (by norm_num) (not_lt.1 hx))).1]
      exact norm_coe_disc_le _
  have hmapc : Continuous fun x => ((discPoint (disc x), fun i => circleAngle (circ x i)
      (hcn x i)) : Target k n) := by
    refine (continuous_discPoint.comp hdiscs.continuous).prodMk (continuous_pi fun i => ?_)
    exact (AddCircle.homeomorphCircle one_ne_zero).symm.continuous.comp
      (Continuous.subtype_mk ((continuous_apply i).comp hcircs.continuous) _)
  set map : C(y.manifold, Target k n) := ⟨_, hmapc⟩ with hmap
  have hseg : ∀ (τ : unitInterval) x i,
      ‖((1 - (τ : ℝ)) • circ x i + (τ : ℝ) • e x i) - e x i‖ < 1 := by
    intro τ x i
    have h₁ : ((1 - (τ : ℝ)) • circ x i + (τ : ℝ) • e x i) - e x i =
        (1 - (τ : ℝ)) • (circ x i - e x i) := by
      rw [smul_sub, sub_smul, one_smul, sub_smul, one_smul]
      abel
    have h₂ : (0 : ℝ) ≤ 1 - τ := sub_nonneg.2 τ.2.2
    rw [h₁, norm_smul, Real.norm_of_nonneg h₂]
    have h₃ := hce x i
    have h₄ := τ.2.1
    have h₅ := norm_nonneg (circ x i - e x i)
    nlinarith
  have hsn : ∀ (τ : unitInterval) x i,
      ‖unitize ((1 - (τ : ℝ)) • circ x i + (τ : ℝ) • e x i)‖ = 1 := fun τ x i =>
    norm_unitize (ne_zero_of_norm_sub_lt (hen x i) (hseg τ x i))
  have hhom : map.HomotopicRel y.map {x | 5 / 8 ≤ r x} := by
    have hHc : Continuous fun z : unitInterval × y.manifold =>
        ((discPoint ((1 - (z.1 : ℝ)) • disc z.2 + (z.1 : ℝ) •
            ((y.map z.2).1 : EuclideanSpace ℝ (Fin k))),
          fun i => circleAngle (unitize ((1 - (z.1 : ℝ)) • circ z.2 i + (z.1 : ℝ) • e z.2 i))
            (hsn z.1 z.2 i)) : Target k n) := by
      have h₁ : Continuous fun z : unitInterval × y.manifold => (z.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      have h₂ : Continuous fun z : unitInterval × y.manifold => 1 - (z.1 : ℝ) :=
        continuous_const.sub h₁
      refine (continuous_discPoint.comp ((h₂.smul (hdiscs.continuous.comp continuous_snd)).add
        (h₁.smul (continuous_subtype_val.comp (continuous_fst.comp
          (y.map.continuous.comp continuous_snd)))))).prodMk (continuous_pi fun i => ?_)
      refine (AddCircle.homeomorphCircle one_ne_zero).symm.continuous.comp
        (Continuous.subtype_mk ?_ _)
      have h₃ : Continuous fun z : unitInterval × y.manifold =>
          (1 - (z.1 : ℝ)) • circ z.2 i + (z.1 : ℝ) • e z.2 i :=
        (h₂.smul (((continuous_apply i).comp hcircs.continuous).comp continuous_snd)).add
          (h₁.smul (((continuous_apply i).comp (continuous_snd.comp ((continuous_targetAmb k n).comp
            y.map.continuous))).comp continuous_snd))
      refine continuous_iff_continuousAt.2 fun z => ?_
      exact (contDiffAt_unitize (ne_zero_of_norm_sub_lt (hen z.2 i)
        (hseg z.1 z.2 i))).continuousAt.comp (f := fun z : unitInterval × y.manifold =>
          (1 - (z.1 : ℝ)) • circ z.2 i + (z.1 : ℝ) • e z.2 i) h₃.continuousAt
    refine ⟨{ toFun := _, continuous_toFun := hHc, map_zero_left := fun x => ?_,
              map_one_left := fun x => ?_, prop' := fun τ x hx => ?_ }⟩
    · refine Prod.ext ?_ (funext fun i => ?_)
      · change discPoint _ = discPoint (disc x)
        rw [Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      · change circleAngle (unitize ((1 - ((0 : unitInterval) : ℝ)) • circ x i +
            ((0 : unitInterval) : ℝ) • e x i)) (hsn 0 x i) = circleAngle (circ x i) (hcn x i)
        refine circleAngle_eq_iff.2 ?_
        rw [toCircle_circleAngle]
        rw [Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero,
          unitize_of_norm_eq_one (hcn x i)]
    · refine Prod.ext (Subtype.ext ?_) (funext fun i => ?_)
      · change ((discPoint _ : Disc k) : EuclideanSpace ℝ (Fin k)) = (y.map x).1
        rw [Icc.coe_one, sub_self, zero_smul, one_smul, zero_add,
          discPoint_of_le (norm_coe_disc_le _)]
      · change circleAngle (unitize ((1 - ((1 : unitInterval) : ℝ)) • circ x i +
            ((1 : unitInterval) : ℝ) • e x i)) (hsn 1 x i) = (y.map x).2 i
        refine circleAngle_eq_iff.2 ?_
        rw [Icc.coe_one, sub_self, zero_smul, one_smul, zero_add,
          unitize_of_norm_eq_one (hen x i)]
        rfl
    · have hx9 : 9 / 16 ≤ r x := le_trans (by norm_num) (show 5 / 8 ≤ r x from hx)
      obtain ⟨h₄, h₅⟩ := hnear x hx9
      refine Prod.ext ?_ (funext fun i => ?_)
      · change discPoint _ = discPoint (disc x)
        rw [← h₄, ← add_smul, sub_add_cancel, one_smul]
      · change circleAngle (unitize ((1 - (τ : ℝ)) • circ x i + (τ : ℝ) • e x i)) (hsn τ x i) =
          circleAngle (circ x i) (hcn x i)
        refine circleAngle_eq_iff.2 ?_
        rw [toCircle_circleAngle, ← congrFun h₅ i, ← add_smul, sub_add_cancel, one_smul,
          unitize_of_norm_eq_one (hcn x i)]
  exact ⟨{ disc := disc
           circ := circ
           fib := fib
           smooth := hamb
           norm_circ := hcn
           near := fun x hx => ⟨(hnear x (le_trans (by norm_num) hx)).1,
             fun i => hcircle x i hx, hfib0 x hx⟩
           far := hfar
           inj := hinj
           imm := himm
           map := map
           map_eq := fun _ => rfl
           homotopic := hhom }⟩

theorem hasFDerivAt_pow_real (l : ℕ) (z : ℂ) : HasFDerivAt (fun w : ℂ => w ^ l)
    (((l : ℂ) * z ^ (l - 1)) • ContinuousLinearMap.id ℝ ℂ) z := by
  have h := (hasDerivAt_pow l z).hasFDerivAt.restrictScalars ℝ
  have e : (ContinuousLinearMap.toSpanSingleton ℂ ((l : ℂ) * z ^ (l - 1))).restrictScalars ℝ =
      ((l : ℂ) * z ^ (l - 1)) • ContinuousLinearMap.id ℝ ℂ :=
    ContinuousLinearMap.ext fun w => by
      change w • ((l : ℂ) * z ^ (l - 1)) = ((l : ℂ) * z ^ (l - 1)) • w
      rw [smul_eq_mul, smul_eq_mul, mul_comm]
  rwa [e] at h

theorem exists_tubeData_cover {k n K : ℕ} {y y' : StructureRep k n} (d : TubeData y K) {l : ℕ}
    (hl : l ≠ 0) (p : y'.manifold → y.manifold)
    (hp : IsCoverSquare (k + n) (fun _ => l) p y'.map y.map) :
    ∃ d' : TubeData y' K, ∀ q, d'.disc q = d.disc (p q) ∧ d'.fib q = d.fib (p q) ∧
      ∀ v, d'.deriv q v =
        (((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))).prodMap
          ((l : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℝ))).prodMap
            (ContinuousLinearMap.id ℝ (Fibre K)))
          (d.deriv (p q) (mfderiv (manifoldModel (k + n)) (manifoldModel (k + n)) p q v)) := by
  set J := manifoldModel (k + n) with hJ
  set φ : C(Target k n, Target k n) := coverMap (fun _ => l) with hφdef
  have hφ : IsCoveringMap φ := isCoveringMap_coverMap _ fun _ => hl
  obtain ⟨H⟩ := d.homotopic
  have hpc : Continuous p := hp.1.contMDiff.continuous
  set B : C(unitInterval × y'.manifold, Target k n) :=
    ⟨fun z => H (unitInterval.symm z.1, p z.2), H.continuous.comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk (hpc.comp continuous_snd))⟩ with hB
  have H0 : ∀ q, B (0, q) = φ (y'.map q) := fun q => by
    change H (unitInterval.symm 0, p q) = φ (y'.map q)
    rw [unitInterval.symm_zero, H.apply_one]
    exact hp.2.1 q
  set G := hφ.liftHomotopy B y'.map H0 with hG
  have hGπ : ∀ t q, φ (G (t, q)) = H (unitInterval.symm t, p q) := fun t q =>
    congrFun (hφ.liftHomotopy_lifts B y'.map H0) (t, q)
  have hG0 : ∀ q, G (0, q) = y'.map q := fun q => hφ.liftHomotopy_zero B y'.map H0 q
  have hGc : ∀ q, Continuous fun t : unitInterval => G (t, q) := fun q =>
    G.continuous.comp (continuous_id.prodMk continuous_const)
  set m : C(y'.manifold, Target k n) := ⟨fun q => G (1, q),
    G.continuous.comp (continuous_const.prodMk continuous_id)⟩ with hm
  have hmπ : ∀ q, φ (m q) = d.map (p q) := fun q => by
    refine (hGπ 1 q).trans ?_
    rw [unitInterval.symm_one, H.apply_zero]
  have hdisc : ∀ q, ‖((y'.map q).1 : EuclideanSpace ℝ (Fin k))‖ =
      ‖((y.map (p q)).1 : EuclideanSpace ℝ (Fin k))‖ := fun q => by
    rw [hp.2.1]
    rfl
  have hconst : ∀ q, 5 / 8 ≤ ‖((y'.map q).1 : EuclideanSpace ℝ (Fin k))‖ → ∀ t,
      G (t, q) = y'.map q := by
    intro q hq t
    have hpS : p q ∈ {x | 5 / 8 ≤ ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖} := by
      change 5 / 8 ≤ _
      rw [← hdisc]
      exact hq
    have heq : (fun t => G (t, q)) = fun _ => y'.map q := by
      refine hφ.eq_of_comp_eq (hGc _) continuous_const (funext fun t => ?_) 0 (hG0 q)
      change φ (G (t, q)) = φ (y'.map q)
      rw [hGπ, H.eq_snd _ hpS]
      exact hp.2.1 q
    exact congrFun heq t
  set circ : y'.manifold → Fin n → ℂ := fun q i => (AddCircle.toCircle ((m q).2 i) : ℂ)
    with hcirc
  have hcn : ∀ q i, ‖circ q i‖ = 1 := fun q i => norm_toCircle _
  have hpow : ∀ q i, circ q i ^ l = d.circ (p q) i := by
    intro q i
    have h₁ : l • (m q).2 i = circleAngle (d.circ (p q) i) (d.norm_circ (p q) i) := by
      have h₂ := hmπ q
      rw [d.map_eq (p q)] at h₂
      exact congrFun (congrArg Prod.snd h₂) i
    rw [hcirc]
    dsimp only
    rw [← Circle.coe_pow, ← AddCircle.toCircle_nsmul, h₁, toCircle_circleAngle]
  have hcircc : ∀ i, Continuous fun q => circ q i := fun i =>
    continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp
      ((continuous_apply i).comp (continuous_snd.comp m.continuous)))
  have hdd : ContMDiff J 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ d.disc :=
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin k)) (Fin n → ℂ)).comp
      (ContinuousLinearMap.fst ℝ _ (Fibre K))).contDiff.contMDiff.comp d.smooth
  have hdc : ContMDiff J 𝓘(ℝ, Fin n → ℂ) ∞ d.circ :=
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin k)) (Fin n → ℂ)).comp
      (ContinuousLinearMap.fst ℝ _ (Fibre K))).contDiff.contMDiff.comp d.smooth
  have hdf : ContMDiff J 𝓘(ℝ, Fibre K) ∞ d.fib :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin k) × (Fin n → ℂ))
      (Fibre K)).contDiff.contMDiff.comp d.smooth
  have hcircs : ContMDiff J 𝓘(ℝ, Fin n → ℂ) ∞ circ := by
    refine contMDiff_pi_module_iff.2 fun i q₀ => ?_
    set r := circ q₀ i with hr
    have hr1 : ‖r‖ = 1 := hcn q₀ i
    have hrr : conj r * r = 1 := by
      rw [Complex.conj_mul', hr1]
      norm_num
    set F : y'.manifold → ℂ := fun q =>
      r * Complex.exp (Complex.I * (Complex.arg (d.circ (p q) i * conj (r ^ l)) / l : ℝ)) with hF
    have hbase : d.circ (p q₀) i * conj (r ^ l) = 1 := by
      rw [← hpow, ← hr, map_pow, ← mul_pow, mul_comm, hrr, one_pow]
    have hFs : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ F q₀ := by
      have h₁ : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ (fun q => d.circ (p q) i * conj (r ^ l)) q₀ := by
        have h := (contMDiff_pi_module_iff.1 hdc i).comp hp.1.contMDiff
        have h' : ContDiff ℝ ∞ fun z : ℂ => z * conj (r ^ l) := contDiff_id.mul contDiff_const
        exact (h'.contMDiff.comp h) q₀
      have h₂ : ContDiffAt ℝ ∞ (fun z : ℂ => r * Complex.exp (Complex.I *
          (Complex.arg z / l : ℝ))) (d.circ (p q₀) i * conj (r ^ l)) := by
        have h₃ := contDiffAt_arg (z := d.circ (p q₀) i * conj (r ^ l))
          (by rw [hbase]; exact Complex.one_mem_slitPlane)
        exact contDiffAt_const.mul (Complex.contDiff_exp.contDiffAt.comp _
          (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _
            (h₃.div_const _))))
      exact ContMDiffAt.comp (g := fun z : ℂ => r * Complex.exp (Complex.I *
        (Complex.arg z / l : ℝ))) q₀ h₂.contMDiffAt h₁
    refine hFs.congr_of_eventuallyEq ?_
    have hw : ContinuousAt (fun q => circ q i * conj r) q₀ :=
      ((hcircc i).mul continuous_const).continuousAt
    have h1 : circ q₀ i * conj r = 1 := by rw [← hr, mul_comm, hrr]
    have hlpos : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero hl)
    have hev : ∀ᶠ q in 𝓝 q₀, |Complex.arg (circ q i * conj r)| < π / l := by
      have hc : ContinuousAt (fun q => Complex.arg (circ q i * conj r)) q₀ :=
        (Complex.continuousAt_arg (by rw [h1]; exact Complex.one_mem_slitPlane)).comp
          (f := fun q => circ q i * conj r) hw
      refine hc.abs.eventually_lt_const ?_
      change |Complex.arg (circ q₀ i * conj r)| < π / l
      rw [h1, Complex.arg_one, abs_zero]
      exact div_pos Real.pi_pos hlpos
    filter_upwards [hev] with q hq
    set w := circ q i * conj r with hwdef
    have hwn : ‖w‖ = 1 := by rw [hwdef, norm_mul, RCLike.norm_conj, hcn, hr1, one_mul]
    have hwe : w = Complex.exp (Complex.arg w * Complex.I) := by
      have h := Complex.norm_mul_exp_arg_mul_I w
      rw [hwn, Complex.ofReal_one, one_mul] at h
      exact h.symm
    have hwl : d.circ (p q) i * conj (r ^ l) = Complex.exp ((l * Complex.arg w : ℝ) *
        Complex.I) := by
      rw [← hpow, map_pow, ← mul_pow, ← hwdef]
      conv_lhs => rw [hwe]
      rw [← Complex.exp_nat_mul]
      push_cast
      rw [mul_assoc]
    have harg : Complex.arg (d.circ (p q) i * conj (r ^ l)) = l * Complex.arg w := by
      rw [abs_lt] at hq
      have h₁ : -π < l * Complex.arg w := by
        have h := mul_lt_mul_of_pos_left hq.1 hlpos
        rwa [mul_neg, mul_div_cancel₀ _ hlpos.ne'] at h
      have h₂ : l * Complex.arg w ≤ π := by
        have h := mul_lt_mul_of_pos_left hq.2 hlpos
        rw [mul_div_cancel₀ _ hlpos.ne'] at h
        exact h.le
      rw [hwl, Complex.arg_exp_mul_I, toIocMod_eq_self Real.two_pi_pos]
      exact ⟨h₁, by linarith⟩
    change circ q i = r * Complex.exp (Complex.I *
      (Complex.arg (d.circ (p q) i * conj (r ^ l)) / l : ℝ))
    rw [harg, mul_div_cancel_left₀ _ hlpos.ne', mul_comm Complex.I, ← hwe, hwdef,
      mul_left_comm, mul_comm r, hrr, mul_one]
  set disc : y'.manifold → EuclideanSpace ℝ (Fin k) := fun q => d.disc (p q) with hdisc'
  set fib : y'.manifold → Fibre K := fun q => d.fib (p q) with hfib
  have hdiscs : ContMDiff J 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ disc := hdd.comp hp.1.contMDiff
  have hfibs : ContMDiff J 𝓘(ℝ, Fibre K) ∞ fib := hdf.comp hp.1.contMDiff
  have hamb : ContMDiff J 𝓘(ℝ, TubeAmb k n K) ∞ fun q => ((disc q, circ q), fib q) :=
    (hdiscs.prodMk_space hcircs).prodMk_space hfibs
  have hderiv : ∀ q (v : TangentSpace J q),
      angleD k K (circ q) (mfderiv J 𝓘(ℝ, TubeAmb k n K) (fun q => ((disc q, circ q), fib q)) q v) =
        (((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))).prodMap
          ((l : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℝ))).prodMap
            (ContinuousLinearMap.id ℝ (Fibre K)))
          (d.deriv (p q) (mfderiv J J p q v)) := by
    intro q v
    set u := mfderiv J J p q v with hu
    have hpd : MDifferentiableAt J J p q := (hp.1 q).mdifferentiableAt (by simp)
    have hA : MDifferentiableAt J 𝓘(ℝ, TubeAmb k n K) (fun q => ((disc q, circ q), fib q)) q :=
      (hamb q).mdifferentiableAt (by simp)
    have hB' : MDifferentiableAt J 𝓘(ℝ, TubeAmb k n K) d.amb (p q) :=
      (d.smooth (p q)).mdifferentiableAt (by simp)
    set L₁ : TubeAmb k n K →L[ℝ] EuclideanSpace ℝ (Fin k) :=
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin k)) (Fin n → ℂ)).comp
        (ContinuousLinearMap.fst ℝ _ (Fibre K)) with hL₁
    set L₂ : TubeAmb k n K →L[ℝ] (Fin n → ℂ) :=
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin k)) (Fin n → ℂ)).comp
        (ContinuousLinearMap.fst ℝ _ (Fibre K)) with hL₂
    set L₃ : TubeAmb k n K →L[ℝ] Fibre K :=
      ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin k) × (Fin n → ℂ)) (Fibre K) with hL₃
    have e₁ : mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) disc q v =
        mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) d.disc (p q) u :=
      mfderiv_comp_apply q ((hdd (p q)).mdifferentiableAt (by simp)) hpd v
    have e₃ : mfderiv J 𝓘(ℝ, Fibre K) fib q v = mfderiv J 𝓘(ℝ, Fibre K) d.fib (p q) u :=
      mfderiv_comp_apply q ((hdf (p q)).mdifferentiableAt (by simp)) hpd v
    have e₂ : ∀ i, angleCLM (circ q) (mfderiv J 𝓘(ℝ, Fin n → ℂ) circ q v) i =
        (l : ℝ)⁻¹ * angleCLM (d.circ (p q)) (mfderiv J 𝓘(ℝ, Fin n → ℂ) d.circ (p q) u) i := by
      intro i
      set w : ℂ := (show Fin n → ℂ from mfderiv J 𝓘(ℝ, Fin n → ℂ) circ q v) i with hw
      set w' : ℂ := (show Fin n → ℂ from mfderiv J 𝓘(ℝ, Fin n → ℂ) d.circ (p q) u) i with hw'
      have hci : MDifferentiableAt J 𝓘(ℝ, ℂ) (fun q => circ q i) q :=
        (contMDiff_pi_module_iff.1 hcircs i q).mdifferentiableAt (by simp)
      have c₁ : mfderiv J 𝓘(ℝ, ℂ) (fun q => circ q i) q v = w :=
        mfderiv_clm_apply_comp ((hcircs q).mdifferentiableAt (by simp))
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) i) v
      have c₂ : mfderiv J 𝓘(ℝ, ℂ) (fun x => d.circ x i) (p q) u = w' :=
        mfderiv_clm_apply_comp ((hdc (p q)).mdifferentiableAt (by simp))
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) i) u
      have c₃ : mfderiv J 𝓘(ℝ, ℂ) (fun q => d.circ (p q) i) q v = w' :=
        (mfderiv_comp_apply q ((contMDiff_pi_module_iff.1 hdc i (p q)).mdifferentiableAt
          (by simp)) hpd v).trans c₂
      have c₄ : mfderiv J 𝓘(ℝ, ℂ) (fun q => circ q i ^ l) q v =
          ((l : ℂ) * circ q i ^ (l - 1)) * w := by
        have h := (hasFDerivAt_pow_real l (circ q i)).hasMFDerivAt.comp q hci.hasMFDerivAt
        refine (DFunLike.congr_fun h.mfderiv v).trans ?_
        exact congrArg (((l : ℂ) * circ q i ^ (l - 1)) * ·) c₁
      have key : ((l : ℂ) * circ q i ^ (l - 1)) * w = w' := by
        have e : (fun q => circ q i ^ l) = fun q => d.circ (p q) i := funext fun q => hpow q i
        rw [← c₄, ← c₃, e]
        rfl
      have hz : conj (circ q i) * circ q i = 1 := by
        rw [Complex.conj_mul', hcn]
        norm_num
      have hz' : conj (d.circ (p q) i) * w' = (l : ℂ) * (conj (circ q i) * w) := by
        rw [← key, ← hpow q i]
        obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, (Nat.succ_pred_eq_of_ne_zero hl).symm⟩
        rw [Nat.add_sub_cancel, map_pow, pow_succ]
        have h : conj (circ q i) ^ j * circ q i ^ j = 1 := by rw [← mul_pow, hz, one_pow]
        linear_combination (((j + 1 : ℕ) : ℂ) * conj (circ q i) * w) * h
      change (2 * π)⁻¹ * (conj (circ q i) * w).im =
        (l : ℝ)⁻¹ * ((2 * π)⁻¹ * (conj (d.circ (p q) i) * w').im)
      rw [hz', ← Complex.ofReal_natCast, Complex.im_ofReal_mul]
      have hlne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hl
      field_simp
    have a₁ := mfderiv_clm_apply_comp hA L₁ v
    have a₂ := mfderiv_clm_apply_comp hA L₂ v
    have a₃ := mfderiv_clm_apply_comp hA L₃ v
    have b₁ := mfderiv_clm_apply_comp hB' L₁ u
    have b₂ := mfderiv_clm_apply_comp hB' L₂ u
    have b₃ := mfderiv_clm_apply_comp hB' L₃ u
    set D := mfderiv J 𝓘(ℝ, TubeAmb k n K) (fun q => ((disc q, circ q), fib q)) q v with hD
    set D' := mfderiv J 𝓘(ℝ, TubeAmb k n K) d.amb (p q) u with hD'
    have f₁ : D.1.1 = D'.1.1 := a₁.symm.trans (e₁.trans b₁)
    have f₂ : ∀ i, angleCLM (circ q) D.1.2 i = (l : ℝ)⁻¹ * angleCLM (d.circ (p q)) D'.1.2 i := by
      intro i
      have h₁ : D.1.2 = mfderiv J 𝓘(ℝ, Fin n → ℂ) circ q v := a₂.symm
      have h₂ : D'.1.2 = mfderiv J 𝓘(ℝ, Fin n → ℂ) d.circ (p q) u := b₂.symm
      rw [h₁, h₂]
      exact e₂ i
    have f₃ : D.2 = D'.2 := a₃.symm.trans (e₃.trans b₃)
    change ((D.1.1, angleCLM (circ q) D.1.2), D.2) =
      ((D'.1.1, (l : ℝ)⁻¹ • angleCLM (d.circ (p q)) D'.1.2), D'.2)
    exact Prod.ext (Prod.ext f₁ (funext f₂)) f₃
  have himm : ∀ q, Injective ((angleD k K (circ q)).comp
      (mfderiv J 𝓘(ℝ, TubeAmb k n K) (fun q => ((disc q, circ q), fib q)) q)) := by
    intro q
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h₁ := (hderiv q v).symm.trans hv
    have hlne : (l : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 hl)
    have h₂ : d.deriv (p q) (mfderiv J J p q v) = 0 := by
      set w := d.deriv (p q) (mfderiv J J p q v) with hw
      obtain ⟨h₃, h₄⟩ := Prod.ext_iff.1 h₁
      obtain ⟨h₃, h₅⟩ := Prod.ext_iff.1 h₃
      exact Prod.ext (Prod.ext h₃ ((smul_eq_zero.1 h₅).resolve_left hlne)) h₄
    have h₃ : mfderiv J J p q v = 0 := d.imm (p q) (h₂.trans (map_zero _).symm)
    have hb : Injective (mfderiv J J p q) := by
      have h := ((hp.1 q).mfderivToContinuousLinearEquiv (by simp)).injective
      rw [← (hp.1 q).mfderivToContinuousLinearEquiv_coe (by simp)]
      exact h
    exact hb (h₃.trans (map_zero _).symm)
  have hmap : ∀ q, m q = (discPoint (disc q), fun i => circleAngle (circ q i) (hcn q i)) := by
    intro q
    refine Prod.ext ?_ (funext fun i => ?_)
    · have h := congrArg Prod.fst (hmπ q)
      rw [d.map_eq (p q)] at h
      exact h
    · exact (circleAngle_eq_iff (h := hcn q i).2 rfl).symm
  have hinj : Injective fun q => ((disc q, circ q), fib q) := by
    intro q q' hqq
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hqq
    obtain ⟨h₁, h₃⟩ := Prod.ext_iff.1 h₁
    change disc q = disc q' at h₁
    change circ q = circ q' at h₃
    change fib q = fib q' at h₂
    have h₄ : d.circ (p q) = d.circ (p q') := funext fun i => by
      rw [← hpow, ← hpow, h₃]
    have hpq : p q = p q' := d.inj (show ((d.disc (p q), d.circ (p q)), d.fib (p q)) =
      ((d.disc (p q'), d.circ (p q')), d.fib (p q')) from Prod.ext (Prod.ext h₁ h₄) h₂)
    have hmq : m q = m q' := by
      rw [hmap q, hmap q', h₁]
      exact Prod.ext rfl (funext fun i => by simp only [h₃])
    have heq : (fun t => G (t, q)) = fun t => G (t, q') := by
      refine hφ.eq_of_comp_eq (hGc _) (hGc _) (funext fun t => ?_) 1 hmq
      change φ (G (t, q)) = φ (G (t, q'))
      rw [hGπ, hGπ, hpq]
    have h0 : y'.map q = y'.map q' := by
      rw [← hG0 q, ← hG0 q']
      exact congrFun heq 0
    exact (hp.2.2 (p q) (y'.map q) (hp.2.1 q)).unique ⟨rfl, rfl⟩ ⟨hpq.symm, h0.symm⟩
  have hhom : m.HomotopicRel y'.map {q | 5 / 8 ≤ ‖((y'.map q).1 : EuclideanSpace ℝ (Fin k))‖} := by
    refine ContinuousMap.HomotopicRel.symm ⟨?_⟩
    exact
      { toFun := fun z => G z
        continuous_toFun := G.continuous
        map_zero_left := hG0
        map_one_left := fun _ => rfl
        prop' := fun t q hq => hconst q hq t }
  refine ⟨{ disc := disc
            circ := circ
            fib := fib
            smooth := hamb
            norm_circ := hcn
            near := fun q hq => ?_
            far := fun q hq => ?_
            inj := hinj
            imm := himm
            map := m
            map_eq := hmap
            homotopic := hhom }, fun q => ⟨rfl, rfl, hderiv q⟩⟩
  · have hq' : 5 / 8 ≤ ‖((y.map (p q)).1 : EuclideanSpace ℝ (Fin k))‖ := by
      rw [← hdisc]
      exact hq
    obtain ⟨h₁, -, h₃⟩ := d.near (p q) hq'
    refine ⟨?_, fun i => ?_, h₃⟩
    · change d.disc (p q) = (y'.map q).1
      rw [h₁, hp.2.1]
      rfl
    · change (AddCircle.toCircle ((G (1, q)).2 i) : ℂ) = _
      rw [hconst q hq 1]
  · refine d.far (p q) ?_
    rw [← hdisc]
    exact hq

end Novikov.WallSurgery.Tori
