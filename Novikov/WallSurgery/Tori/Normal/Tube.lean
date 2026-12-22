module

public import Novikov.WallSurgery.Tori.Normal.TubeRadius

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff Real ComplexConjugate

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

theorem isOpenMap_shrinkRad {K : ℕ} {c : ℝ} (hc : 0 ≤ c) : IsOpenMap (shrinkRad (K := K) c) := by
  intro U hU
  have e : shrinkRad c '' U = {w | c * ‖w‖ ^ 2 < 1} ∩ growRad c ⁻¹' U := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨mul_norm_shrinkRad_lt hc v, by rwa [mem_preimage, growRad_shrinkRad hc]⟩
    · rintro ⟨hw, hU⟩
      exact ⟨growRad c w, hU, shrinkRad_growRad hw⟩
  rw [e]
  refine ContinuousOn.isOpen_inter_preimage (fun w hw => ?_)
    (isOpen_lt (continuous_const.mul (continuous_norm.pow 2)) continuous_const) hU
  exact (contDiffAt_growRad hw).continuousAt.continuousWithinAt

theorem isOpenMap_fibrewise {Z : Type*} [TopologicalSpace Z] {K : ℕ} (c : Z → ℝ)
    (hc : Continuous c) (h0 : ∀ z, 0 ≤ c z) (g : Z → (Fibre K →L[ℝ] Fibre K)ˣ)
    (hg : Continuous g) : IsOpenMap fun p : Z × Fibre K =>
      (p.1, (g p.1 : Fibre K →L[ℝ] Fibre K) (shrinkRad (c p.1) p.2)) := by
  intro U hU
  set H : Z × Fibre K → Z × Fibre K := fun p =>
    (p.1, (g p.1 : Fibre K →L[ℝ] Fibre K) (shrinkRad (c p.1) p.2)) with hH
  set f : Z × Fibre K → Fibre K := fun q =>
    (((g q.1)⁻¹ : (Fibre K →L[ℝ] Fibre K)ˣ) : Fibre K →L[ℝ] Fibre K) q.2 with hf
  have hfc : Continuous f := ((Units.continuous_coe_inv.comp hg).comp continuous_fst).clm_apply
    continuous_snd
  have hgf : ∀ z w, (g z : Fibre K →L[ℝ] Fibre K) (f (z, w)) = w := fun z w => by
    change ((g z : Fibre K →L[ℝ] Fibre K) *
      (((g z)⁻¹ : (Fibre K →L[ℝ] Fibre K)ˣ) : Fibre K →L[ℝ] Fibre K)) w = w
    rw [Units.mul_inv]
    rfl
  have hfg : ∀ z v, f (z, (g z : Fibre K →L[ℝ] Fibre K) v) = v := fun z v => by
    change ((((g z)⁻¹ : (Fibre K →L[ℝ] Fibre K)ˣ) : Fibre K →L[ℝ] Fibre K) *
      (g z : Fibre K →L[ℝ] Fibre K)) v = v
    rw [Units.inv_mul]
    rfl
  set R : Set (Z × Fibre K) := {q | c q.1 * ‖f q‖ ^ 2 < 1} with hR
  have hRo : IsOpen R := isOpen_lt ((hc.comp continuous_fst).mul (hfc.norm.pow 2)) continuous_const
  set G : Z × Fibre K → Z × Fibre K := fun q => (q.1, growRad (c q.1) (f q)) with hG
  have hGc : ContinuousOn G R := by
    refine fun q hq => (continuous_fst.continuousAt.prodMk ?_).continuousWithinAt
    have h₁ : ContinuousAt (fun q : Z × Fibre K => (√(1 - c q.1 * ‖f q‖ ^ 2))⁻¹) q := by
      refine ContinuousAt.inv₀ ?_ (Real.sqrt_pos.2 (sub_pos.2 hq)).ne'
      exact (continuous_const.sub ((hc.comp continuous_fst).mul (hfc.norm.pow 2))).sqrt.continuousAt
    exact h₁.smul hfc.continuousAt
  have e : H '' U = R ∩ G ⁻¹' U := by
    ext q
    constructor
    · rintro ⟨⟨z, v⟩, hv, rfl⟩
      have h₁ : f (H (z, v)) = shrinkRad (c z) v := hfg z _
      refine ⟨?_, ?_⟩
      · change c z * ‖f (H (z, v))‖ ^ 2 < 1
        rw [h₁]
        exact mul_norm_shrinkRad_lt (h0 z) v
      · change (z, growRad (c z) (f (H (z, v)))) ∈ U
        rwa [h₁, growRad_shrinkRad (h0 z)]
    · rintro ⟨hq, hU⟩
      refine ⟨G q, hU, Prod.ext rfl ?_⟩
      change (g q.1 : Fibre K →L[ℝ] Fibre K) (shrinkRad (c q.1) (growRad (c q.1) (f q))) = q.2
      rw [shrinkRad_growRad hq, hgf]
  rw [e]
  exact hGc.isOpen_inter_preimage hRo hU

theorem isInvertible_of_injective_of_finrank {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ W] (L : V →L[ℝ] W) (hL : Injective L)
    (h : Module.finrank ℝ V = Module.finrank ℝ W) : L.IsInvertible :=
  ⟨(LinearEquiv.ofInjectiveOfFinrankEq (L : V →ₗ[ℝ] W) hL h).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ => rfl⟩

namespace TubeData

variable {k n K : ℕ} {y : StructureRep k n} (d : TubeData y K)
  {τ : y.manifold → Fibre K →L[ℝ] TubeLift k n K} {γ : Twist k K}

theorem injective_of_nrm {a b : y.manifold} (ha : 1 / 2 < nrm a) (hb : 1 / 2 < nrm b)
    (h : y.map a = y.map b) : a = b := by
  obtain ⟨u, hu⟩ := exists_collar_eq y ha
  obtain ⟨v, hv⟩ := exists_collar_eq y hb
  rw [← hu, ← hv]
  refine collar_eq_of_collarPoint_eq y ?_
  rw [← y.collar.map_toFun, ← y.collar.map_toFun, hu, hv, h]

theorem exists_direction {x : y.manifold} (hx : 0 < nrm x) :
    ∃ u : HandleSphere k, ((y.map x).1 : EuclideanSpace ℝ (Fin k)) = nrm x • (u : EuclideanSpace ℝ
      (Fin k)) := by
  refine ⟨⟨(nrm x)⁻¹ • ((y.map x).1 : EuclideanSpace ℝ (Fin k)), ?_⟩, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hx.le]
    exact inv_mul_cancel₀ hx.ne'
  · exact (smul_inv_smul₀ hx.ne' _).symm

theorem push_of_nrm (hγ : ∀ x (u : HandleSphere k), 5 / 8 ≤ nrm x →
      ((y.map x).1 : EuclideanSpace ℝ (Fin k)) = nrm x • (u : EuclideanSpace ℝ (Fin k)) →
      τ x = (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) (Fibre K)).comp
        (γ u : Fibre K →L[ℝ] Fibre K))
    {x : y.manifold} (hx : 5 / 8 ≤ nrm x) {u : HandleSphere k}
    (hu : ((y.map x).1 : EuclideanSpace ℝ (Fin k)) = nrm x • (u : EuclideanSpace ℝ (Fin k)))
    (w : Fibre K) : d.push τ (x, w) =
      ((((y.map x).1 : EuclideanSpace ℝ (Fin k)), (y.map x).2),
        (γ u : Fibre K →L[ℝ] Fibre K) w) := by
  have h : torusMk (0 : Fin n → ℝ) = 0 := funext fun _ => AddCircle.coe_zero 1
  have ht : (fun i => circleAngle (d.circ x i) (d.norm_circ x i)) = (y.map x).2 :=
    funext fun i => circleAngle_eq_iff.2 ((d.near x hx).2.1 i)
  change ((d.disc x + (τ x w).1.1, _ + torusMk (τ x w).1.2), d.fib x + (τ x w).2) = _
  rw [hγ x u hx hu, ht, (d.near x hx).1, (d.near x hx).2.2]
  change ((_ + (0 : EuclideanSpace ℝ (Fin k)), _ + torusMk (0 : Fin n → ℝ)), 0 + _) = _
  rw [add_zero, h, add_zero, zero_add]
  rfl

theorem mfderiv_localLift (hτ : ContMDiff (manifoldModel (k + n))
      𝓘(ℝ, Fibre K →L[ℝ] TubeLift k n K) ∞ τ) (x₀ : y.manifold) (θ₀ : Fin n → ℝ)
    {p : y.manifold × Fibre K} (hp : p.1 ∈ d.localDomain x₀) :
    mfderiv ((manifoldModel (k + n)).prod 𝓘(ℝ, Fibre K)) 𝓘(ℝ, TubeLift k n K)
        (d.localLift τ x₀ θ₀) p =
      (show (Fin (k + n) → ℝ) × Fibre K →L[ℝ] TubeLift k n K from
        (d.deriv p.1).comp (ContinuousLinearMap.fst ℝ _ _)) +
      (show (Fin (k + n) → ℝ) × Fibre K →L[ℝ] TubeLift k n K from
        mfderiv ((manifoldModel (k + n)).prod 𝓘(ℝ, Fibre K)) 𝓘(ℝ, TubeLift k n K)
          (fun q : y.manifold × Fibre K => τ q.1 q.2) p) := by
  have h₁ : MDifferentiableAt ((manifoldModel (k + n)).prod 𝓘(ℝ, Fibre K))
      𝓘(ℝ, TubeLift k n K) (fun q : y.manifold × Fibre K => d.liftAmb x₀ θ₀ q.1) p :=
    ((d.contMDiffAt_liftAmb x₀ θ₀ hp).comp p contMDiffAt_fst).mdifferentiableAt (by simp)
  have h₂ : MDifferentiableAt ((manifoldModel (k + n)).prod 𝓘(ℝ, Fibre K))
      𝓘(ℝ, TubeLift k n K) (fun q : y.manifold × Fibre K => τ q.1 q.2) p :=
    (((hτ _).comp p contMDiffAt_fst).clm_apply contMDiffAt_snd).mdifferentiableAt (by simp)
  refine (mfderiv_add h₁ h₂).trans ?_
  congr 1
  have h₃ := mfderiv_comp (I' := manifoldModel (k + n)) p
    ((d.contMDiffAt_liftAmb x₀ θ₀ hp).mdifferentiableAt (by simp))
    (mdifferentiableAt_fst (I := manifoldModel (k + n)) (I' := 𝓘(ℝ, Fibre K)))
  refine h₃.trans ?_
  rw [mfderiv_fst]
  exact congrArg (fun L : (Fin (k + n) → ℝ) →L[ℝ] TubeLift k n K =>
    L.comp (ContinuousLinearMap.fst ℝ (Fin (k + n) → ℝ) (Fibre K)))
    (d.mfderiv_liftFn_amb x₀ θ₀ hp)

theorem injective_mfderiv_std (hτ : ContMDiff (manifoldModel (k + n))
      𝓘(ℝ, Fibre K →L[ℝ] TubeLift k n K) ∞ τ)
    (hγ : ∀ x (u : HandleSphere k), 5 / 8 ≤ nrm x →
      ((y.map x).1 : EuclideanSpace ℝ (Fin k)) = nrm x • (u : EuclideanSpace ℝ (Fin k)) →
      τ x = (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) (Fibre K)).comp
        (γ u : Fibre K →L[ℝ] Fibre K))
    {ε : ℝ} (x₀ : y.manifold) (θ₀ : Fin n → ℝ) {p : y.manifold × Fibre K}
    (hp : p.1 ∈ d.localDomain x₀) (hn : 5 / 8 < nrm p.1) :
    Injective (mfderiv ((manifoldModel (k + n)).prod 𝓘(ℝ, Fibre K)) 𝓘(ℝ, TubeLift k n K)
      (fun q => d.localLift τ x₀ θ₀ (q.1, d.radius ε q)) p) := by
  set I := (manifoldModel (k + n)).prod 𝓘(ℝ, Fibre K) with hI
  set L : y.manifold × Fibre K → TubeLift k n K :=
    fun q => d.localLift τ x₀ θ₀ (q.1, d.radius ε q) with hL
  have hρs : ContMDiffAt I I ∞ (fun q => (q.1, d.radius ε q)) p :=
    contMDiffAt_fst.prodMk (d.contMDiff_radius ε p)
  have hLs : MDifferentiableAt I 𝓘(ℝ, TubeLift k n K) L p :=
    ((d.contMDiffAt_localLift hτ x₀ θ₀ (p := (p.1, d.radius ε p)) hp).comp p hρs).mdifferentiableAt
      (by simp)
  obtain ⟨u, hu⟩ := exists_direction (y := y) (x := p.1) (lt_trans (by norm_num) hn)
  have hnear : ∀ᶠ x in 𝓝 p.1, 5 / 8 < nrm x ∧ x ∈ d.localDomain x₀ :=
    (continuous_nrm.continuousAt.eventually_const_lt hn).and
      ((d.isOpen_localDomain x₀).mem_nhds hp)
  have htau : ∀ x, 5 / 8 < nrm x → ∀ w, ∃ z : Fibre K, τ x w = (0, z) := by
    intro x hx w
    obtain ⟨u', hu'⟩ := exists_direction (y := y) (x := x) (lt_trans (by norm_num) hx)
    rw [hγ x u' hx.le hu']
    exact ⟨_, rfl⟩
  have hfst : (fun q => (L q).1) =ᶠ[𝓝 p] fun q => (d.liftAmb x₀ θ₀ q.1).1 := by
    filter_upwards [continuous_fst.continuousAt.eventually hnear] with q hq
    obtain ⟨z, hz⟩ := htau q.1 hq.1 (d.radius ε q)
    change (d.liftAmb x₀ θ₀ q.1 + τ q.1 (d.radius ε q)).1 = _
    rw [hz, Prod.fst_add, add_zero]
  have hfib : (fun x => (d.liftAmb x₀ θ₀ x).2) =ᶠ[𝓝 p.1] fun _ => 0 := by
    filter_upwards [hnear] with x hx
    exact (d.near x hx.1.le).2.2
  have hA : MDifferentiableAt (manifoldModel (k + n)) 𝓘(ℝ, TubeLift k n K)
      (d.liftAmb x₀ θ₀) p.1 :=
    (d.contMDiffAt_liftAmb x₀ θ₀ hp).mdifferentiableAt (by simp)
  set F := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) (Fibre K) with hF
  set S := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) (Fibre K) with hS
  have key : ∀ v : (Fin (k + n) → ℝ) × Fibre K,
      (show (Fin (k + n) → ℝ) × Fibre K →L[ℝ] TubeLift k n K from
        mfderiv I 𝓘(ℝ, TubeLift k n K) L p) v = 0 → v.1 = 0 := by
    intro v hv
    have h₁ : (d.deriv p.1 v.1).1 = 0 := by
      have e₁ := mfderiv_comp (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × (Fin n → ℝ))) p
        F.differentiableAt.mdifferentiableAt hLs
      have e₂ := mfderiv_comp (I' := manifoldModel (k + n)) p
        (F.differentiableAt.mdifferentiableAt.comp p.1 hA)
        (mdifferentiableAt_fst (I := manifoldModel (k + n)) (I' := 𝓘(ℝ, Fibre K)) (x := p))
      have e₃ := mfderiv_comp (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × (Fin n → ℝ))) p.1
        F.differentiableAt.mdifferentiableAt hA
      have e := hfst.mfderiv_eq (I := I) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)))
      have a := DFunLike.congr_fun e₁ v
      have b := DFunLike.congr_fun e₂ v
      have c := DFunLike.congr_fun e v
      have g := DFunLike.congr_fun e₃ v.1
      rw [ContinuousLinearMap.mfderiv_eq] at a g
      rw [mfderiv_fst] at b
      have hd := DFunLike.congr_fun (d.mfderiv_liftFn_amb x₀ θ₀ hp) v.1
      have z := a.symm.trans (c.trans (b.trans g))
      exact ((congrArg F hv).symm.trans z |>.trans (congrArg F hd)).symm.trans (map_zero F)
    have h₂ : (d.deriv p.1 v.1).2 = 0 := by
      have e₃ := mfderiv_comp (I'' := 𝓘(ℝ, Fibre K)) p.1 S.differentiableAt.mdifferentiableAt hA
      have e := hfib.mfderiv_eq (I := manifoldModel (k + n)) (I' := 𝓘(ℝ, Fibre K))
      rw [mfderiv_const] at e
      have g := DFunLike.congr_fun e₃ v.1
      have c := DFunLike.congr_fun e v.1
      rw [ContinuousLinearMap.mfderiv_eq] at g
      have hd := DFunLike.congr_fun (d.mfderiv_liftFn_amb x₀ θ₀ hp) v.1
      exact ((congrArg S hd).symm.trans (g.symm.trans c))
    exact d.imm p.1 ((Prod.ext h₁ h₂ : d.deriv p.1 v.1 = 0).trans (map_zero (d.deriv p.1)).symm)
  have hv₂ : ∀ w : Fibre K, (show (Fin (k + n) → ℝ) × Fibre K →L[ℝ] TubeLift k n K from
      mfderiv I 𝓘(ℝ, TubeLift k n K) L p) (0, w) = 0 → w = 0 := by
    intro w hw
    have hι := mfderiv_prod_right (I := manifoldModel (k + n)) (I' := 𝓘(ℝ, Fibre K))
      (x₀ := p.1) (y₀ := p.2)
    have h₁ := mfderiv_comp p.2 (I' := I) (f := fun v : Fibre K => (p.1, v)) hLs
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    rw [hι, mfderiv_eq_fderiv] at h₁
    set c := d.lam p.1 / ε ^ 2 with hc
    set M := τ p.1 with hM
    have h₂ : (L ∘ fun v : Fibre K => (p.1, v)) =
        fun v => d.liftAmb x₀ θ₀ p.1 + M (shrinkRad c v) := rfl
    have hs : DifferentiableAt ℝ (shrinkRad (K := K) c) p.2 :=
      (((contDiffAt_shrinkRad (p := (c, p.2)) (d.lam_div_nonneg ε p.1)).comp p.2
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp) :)
    have h₃ : HasFDerivAt (fun v => d.liftAmb x₀ θ₀ p.1 + M (shrinkRad c v))
        (M.comp (fderiv ℝ (shrinkRad c) p.2)) p.2 :=
      (M.hasFDerivAt.comp p.2 hs.hasFDerivAt).const_add _
    rw [h₂, h₃.fderiv] at h₁
    have h₄ : M (fderiv ℝ (shrinkRad c) p.2 w) = 0 := (DFunLike.congr_fun h₁ w).trans hw
    rw [hM, hγ p.1 u hn.le hu] at h₄
    have h₅ : (γ u : Fibre K →L[ℝ] Fibre K) (fderiv ℝ (shrinkRad c) p.2 w) = 0 :=
      (Prod.ext_iff.1 h₄).2
    have h₆ : fderiv ℝ (shrinkRad c) p.2 w = 0 := by
      have h := congrArg (((γ u)⁻¹ : (Fibre K →L[ℝ] Fibre K)ˣ) : Fibre K →L[ℝ] Fibre K) h₅
      rw [map_zero] at h
      change (((((γ u)⁻¹ : (Fibre K →L[ℝ] Fibre K)ˣ) : Fibre K →L[ℝ] Fibre K) *
        (γ u : Fibre K →L[ℝ] Fibre K)) (fderiv ℝ (shrinkRad c) p.2 w)) = 0 at h
      rwa [Units.inv_mul] at h
    exact injective_fderiv_shrinkRad (d.lam_div_nonneg ε p.1) p.2
      (h₆.trans (map_zero _).symm)
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h₁ : v.1 = 0 := key v hv
  obtain ⟨a, w⟩ := v
  change a = 0 at h₁
  subst h₁
  rw [hv₂ w hv]
  rfl

end TubeData

end Novikov.WallSurgery.Tori
