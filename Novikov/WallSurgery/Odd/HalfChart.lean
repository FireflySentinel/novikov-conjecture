module

public import Novikov.WallSurgery.Odd.Germ
public import Novikov.HomotopySphere.EvenSurgery.Closing.Collar

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology Module
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open SmoothCobordism (cobordismModel)

universe u

theorem contDiff_squash : ContDiff ℝ ∞ squash := by
  have h : ContDiff ℝ ∞ fun t : ℝ => 1 + t ^ 2 := contDiff_const.add (contDiff_id.pow 2)
  exact contDiff_id.div (h.sqrt fun t => (one_add_sq_pos t).ne') fun t =>
    (Real.sqrt_pos.2 (one_add_sq_pos t)).ne'

theorem contDiff_squashChart (N : ℕ) : ContDiff ℝ ∞ (squashChart N) :=
  contDiff_pi.2 fun i => contDiff_squash.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).contDiff

theorem norm_squashChart_lt (N : ℕ) (u : Fin N → ℝ) : ‖squashChart N u‖ < 1 :=
  (pi_norm_lt_iff zero_lt_one).2 fun i => abs_squash_lt_one (u i)

theorem squash_eq_mul (t : ℝ) : squash t = (Real.sqrt (1 + t ^ 2))⁻¹ * t := by
  rw [squash, div_eq_inv_mul]

theorem squash_nonneg_iff (t : ℝ) : 0 ≤ squash t ↔ 0 ≤ t := by
  rw [squash_eq_mul]
  exact mul_nonneg_iff_of_pos_left (inv_pos.2 (Real.sqrt_pos.2 (one_add_sq_pos t)))

theorem squash_eq_zero_iff (t : ℝ) : squash t = 0 ↔ t = 0 := by
  rw [squash_eq_mul, mul_eq_zero, or_iff_right]
  exact inv_ne_zero (Real.sqrt_pos.2 (one_add_sq_pos t)).ne'

theorem squashChart_cons {N : ℕ} (t : ℝ) (u : Fin N → ℝ) :
    squashChart (N + 1) (Fin.cons t u) = Fin.cons (squash t) (squashChart N u) := by
  refine funext fun i => ?_
  induction i using Fin.cases with
  | zero => rw [squashChart_apply, Fin.cons_zero, Fin.cons_zero]
  | succ i => rw [squashChart_apply, Fin.cons_succ, Fin.cons_succ, squashChart_apply]

def boundaryFrame {n : ℕ}
    (D : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1))
    (w : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) :
    (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) →ₗ[ℝ]
      (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
  D.toLinearMap.coprod (-((EuclideanSpace.proj (0 : Fin 1)).toLinearMap.smulRight w))

theorem boundaryFrame_apply {n : ℕ}
    (D : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1))
    (w : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) (a : Fin (n + 1) → ℝ)
    (b : EuclideanSpace ℝ (Fin 1)) : boundaryFrame D w (a, b) = D a - b 0 • w := by
  rw [sub_eq_add_neg]
  rfl

def collarFrame (n : ℕ) :
    (Fin (n + 2) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (Fin.tail v, EuclideanSpace.single 0 (-(v 0)))
      map_add' := fun v v' => by
        refine Prod.ext rfl ?_
        change EuclideanSpace.single 0 (-(v 0 + v' 0)) = _
        rw [neg_add]
        exact PiLp.single_add ..
      map_smul' := fun c v => by
        refine Prod.ext rfl (PiLp.ext fun i => ?_)
        rw [Subsingleton.elim i 0]
        simp
      invFun := fun p => Fin.cons (-(p.2 0)) p.1
      left_inv := fun v => by
        change Fin.cons (-(EuclideanSpace.single (0 : Fin 1) (-(v 0)) 0)) (Fin.tail v) = v
        simp [Fin.cons_self_tail]
      right_inv := fun p => by
        refine Prod.ext (funext fun i => ?_) (PiLp.ext fun i => ?_)
        · simp [Fin.tail]
        · rw [Subsingleton.elim i 0]
          simp }

theorem det_triangular {n : ℕ} {a b : ℝ}
    (C : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] Fin (n + 1) → ℝ) :
    LinearMap.det (LinearMap.prod
      (a • LinearMap.fst ℝ (Fin (n + 1) → ℝ) (EuclideanSpace ℝ (Fin 1)) +
        C ∘ₗ LinearMap.snd ℝ (Fin (n + 1) → ℝ) (EuclideanSpace ℝ (Fin 1)))
      (b • LinearMap.snd ℝ (Fin (n + 1) → ℝ) (EuclideanSpace ℝ (Fin 1)))) =
      a ^ (n + 1) * b := by
  set B₁ := Pi.basisFun ℝ (Fin (n + 1)) with hB₁
  set B₂ := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis with hB₂
  set S := LinearMap.prod
      (a • LinearMap.fst ℝ (Fin (n + 1) → ℝ) (EuclideanSpace ℝ (Fin 1)) +
        C ∘ₗ LinearMap.snd ℝ (Fin (n + 1) → ℝ) (EuclideanSpace ℝ (Fin 1)))
      (b • LinearMap.snd ℝ (Fin (n + 1) → ℝ) (EuclideanSpace ℝ (Fin 1))) with hS
  have h : LinearMap.toMatrix (B₁.prod B₂) (B₁.prod B₂) S =
      Matrix.fromBlocks (a • 1) (LinearMap.toMatrix B₂ B₁ C) 0 (b • 1) := by
    refine Matrix.ext fun i j => ?_
    rw [LinearMap.toMatrix_apply]
    rcases i with i | i <;> rcases j with j | j
    · rw [Basis.prod_repr_inl, Basis.prod_apply]
      change B₁.repr (a • B₁ j + C 0) i = (a • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) i j
      rw [map_zero, add_zero, map_smul, Finsupp.smul_apply, Matrix.smul_apply,
        Module.Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
      simp only [eq_comm]
    · rw [Basis.prod_repr_inl, Basis.prod_apply]
      change B₁.repr (a • (0 : Fin (n + 1) → ℝ) + C (B₂ j)) i = LinearMap.toMatrix B₂ B₁ C i j
      rw [smul_zero, zero_add, LinearMap.toMatrix_apply]
    · rw [Basis.prod_repr_inr, Basis.prod_apply]
      change B₂.repr (b • (0 : EuclideanSpace ℝ (Fin 1))) i = 0
      rw [smul_zero, map_zero, Finsupp.zero_apply]
    · rw [Basis.prod_repr_inr, Basis.prod_apply]
      change B₂.repr (b • B₂ j) i = (b • (1 : Matrix (Fin 1) (Fin 1) ℝ)) i j
      rw [map_smul, Finsupp.smul_apply, Matrix.smul_apply, Module.Basis.repr_self,
        Finsupp.single_apply, Matrix.one_apply]
      simp only [eq_comm]
  rw [← LinearMap.det_toMatrix (B₁.prod B₂), h, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_smul, Matrix.det_smul, Matrix.det_one, Matrix.det_one, mul_one, mul_one,
    Fintype.card_fin, Fintype.card_fin, pow_one]

theorem sign_det_collarFrame_comp {n : ℕ}
    (D : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1))
    (lam : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
    (w ν : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) (hν : lam ν = 1)
    (hD : ∀ a, lam (D a) = 0) (hM : LinearMap.det (boundaryFrame D w) ≠ 0) {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) (L : (Fin (n + 2) → ℝ) →L[ℝ]
      (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1))
    (hL : ∀ v, L v = (a * v 0) • ν + c • D (Fin.tail v)) :
    SignType.sign ((collarFrame n).symm.toContinuousLinearMap.comp L).det =
        SignType.sign (LinearMap.det (boundaryFrame D w)) * SignType.sign (lam w) ∧
      lam w ≠ 0 := by
  have hbij := LinearEquiv.bijective (LinearMap.equivOfDetNeZero (boundaryFrame D w) hM)
  have hDi : Injective D := fun x y h => by
    have e : boundaryFrame D w (x, 0) = boundaryFrame D w (y, 0) := by
      rw [boundaryFrame_apply, boundaryFrame_apply, h]
    exact congrArg Prod.fst (hbij.1 e)
  have hlw : lam w ≠ 0 := by
    intro h0
    obtain ⟨⟨x, y⟩, hxy⟩ := hbij.2 ν
    change boundaryFrame D w (x, y) = ν at hxy
    have e := congrArg lam hxy
    rw [boundaryFrame_apply, map_sub, map_smul, hD, h0, smul_zero, sub_zero, hν] at e
    exact zero_ne_one e
  have hker : LinearMap.range D.toLinearMap = LinearMap.ker lam.toLinearMap := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact hD x
    · have hs : Surjective lam.toLinearMap := fun r => ⟨r • ν, by
        change lam (r • ν) = r
        rw [map_smul, hν, smul_eq_mul, mul_one]⟩
      have h := LinearMap.finrank_range_add_finrank_ker lam.toLinearMap
      rw [LinearMap.range_eq_top.2 hs, finrank_top, Module.finrank_self, finrank_prod,
        finrank_fin_fun, finrank_euclideanSpace_fin] at h
      rw [LinearMap.finrank_range_of_inj (f := D.toLinearMap) hDi, finrank_fin_fun]
      omega
  obtain ⟨z, hz⟩ : w - lam w • ν ∈ LinearMap.range D.toLinearMap := by
    rw [hker]
    change lam (w - lam w • ν) = 0
    rw [map_sub, map_smul, hν, smul_eq_mul, mul_one, sub_self]
  set C : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] Fin (n + 1) → ℝ :=
    (a / lam w) • (EuclideanSpace.proj (0 : Fin 1)).toLinearMap.smulRight z with hC
  set S := LinearMap.prod
      (c • LinearMap.fst ℝ (Fin (n + 1) → ℝ) (EuclideanSpace ℝ (Fin 1)) +
        C ∘ₗ LinearMap.snd ℝ (Fin (n + 1) → ℝ) (EuclideanSpace ℝ (Fin 1)))
      ((a / lam w) • LinearMap.snd ℝ (Fin (n + 1) → ℝ) (EuclideanSpace ℝ (Fin 1))) with hS
  have hcomp : L.toLinearMap ∘ₗ (collarFrame n).symm.toContinuousLinearMap.toLinearMap =
      boundaryFrame D w ∘ₗ S := by
    refine LinearMap.ext fun p => ?_
    obtain ⟨x, y⟩ := p
    have hz' : D z = w - lam w • ν := hz
    have e1 : (collarFrame n).symm (x, y) = Fin.cons (-(y 0)) x := rfl
    have e2 : S (x, y) = (c • x + (a / lam w) • (y 0 • z), (a / lam w) • y) := rfl
    change L ((collarFrame n).symm (x, y)) = boundaryFrame D w (S (x, y))
    rw [e1, e2, boundaryFrame_apply, hL, Fin.cons_zero, Fin.tail_cons, map_add, map_smul,
      map_smul, map_smul, hz',
      show ((a / lam w) • y : EuclideanSpace ℝ (Fin 1)) 0 = a / lam w * y 0 from rfl]
    have h : a / lam w * lam w = a := div_mul_cancel₀ a hlw
    simp only [smul_sub, smul_smul]
    rw [show a / lam w * (y 0 * lam w) = a * y 0 by rw [← mul_assoc, mul_right_comm, h],
      mul_neg, neg_smul]
    abel
  have hdet : ((collarFrame n).symm.toContinuousLinearMap.comp L).det =
      LinearMap.det (boundaryFrame D w) * (c ^ (n + 1) * (a / lam w)) := by
    have h := LinearMap.det_conj ((collarFrame n).symm.toContinuousLinearMap.toLinearMap ∘ₗ
      L.toLinearMap) (collarFrame n).toLinearEquiv
    have e : (collarFrame n).toLinearEquiv.toLinearMap ∘ₗ
        ((collarFrame n).symm.toContinuousLinearMap.toLinearMap ∘ₗ L.toLinearMap) ∘ₗ
          (collarFrame n).toLinearEquiv.symm.toLinearMap =
        boundaryFrame D w ∘ₗ S := by
      rw [← hcomp]
      refine LinearMap.ext fun p => ?_
      change collarFrame n ((collarFrame n).symm (L ((collarFrame n).symm p))) = _
      rw [(collarFrame n).apply_symm_apply]
      rfl
    rw [e, LinearMap.det_comp, hS, det_triangular] at h
    exact h.symm
  refine ⟨?_, hlw⟩
  rw [hdet, sign_mul, sign_mul, sign_pos (pow_pos hc _), one_mul, div_eq_mul_inv, sign_mul,
    sign_pos ha, one_mul]
  refine congrArg _ ?_
  rcases lt_or_gt_of_ne hlw with h | h
  · rw [sign_neg h, sign_neg (inv_lt_zero.2 h)]
  · rw [sign_pos h, sign_pos (inv_pos.2 h)]

theorem exists_isOpenEmbedding_halfMap {X H : Type*} [TopologicalSpace X] [TopologicalSpace H]
    {n : ℕ} (J : ModelWithCorners ℝ ((Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) H)
    (ψ : OpenPartialHomeomorph X H) (Θ : OpenPartialHomeomorph (Fin (n + 2) → ℝ)
      ((Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1))) {r : ℝ} (hr : 0 < r)
    (hsrc : ∀ y ∈ ball (0 : Fin (n + 2) → ℝ) r, y ∈ Θ.source)
    (htg : ∀ y ∈ ball (0 : Fin (n + 2) → ℝ) r, J.symm (Θ y) ∈ ψ.target)
    (hpos : ∀ y ∈ ball (0 : Fin (n + 2) → ℝ) r, 0 ≤ y 0 → Θ y ∈ range J)
    (hneg : ∀ y ∈ ball (0 : Fin (n + 2) → ℝ) r, Θ y ∈ range J → 0 ≤ y 0) :
    ∃ f : C(NNReal × (Fin (n + 1) → ℝ), X), IsOpenEmbedding f ∧
      ∀ p, f p = ψ.symm (J.symm (Θ (r • squashChart (n + 2) (Fin.cons (p.1 : ℝ) p.2)))) := by
  let ρ : (Fin (n + 2) → ℝ) → (Fin (n + 2) → ℝ) := fun y => r • squashChart (n + 2) y
  have hρo : IsOpenEmbedding ρ :=
    (Homeomorph.smulOfNeZero r hr.ne').isOpenEmbedding.comp (isOpenEmbedding_squashChart _)
  have hρB : ∀ y, ρ y ∈ ball (0 : Fin (n + 2) → ℝ) r := by
    intro y
    rw [mem_ball_zero_iff]
    change ‖r • squashChart (n + 2) y‖ < r
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr (norm_squashChart_lt _ y)
  let k : NNReal × (Fin (n + 1) → ℝ) → (Fin (n + 2) → ℝ) := fun p => Fin.cons (p.1 : ℝ) p.2
  have hkc : Continuous k := (NNReal.continuous_coe.comp continuous_fst).finCons continuous_snd
  have h0c : Continuous fun y : Fin (n + 2) → ℝ => Real.toNNReal (y 0) :=
    continuous_real_toNNReal.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => ℝ) 0).continuous
  have htc : Continuous fun y : Fin (n + 2) → ℝ => Fin.tail y :=
    continuous_pi fun i =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => ℝ) i.succ).continuous
  have hk : IsEmbedding k :=
    IsEmbedding.of_leftInverse (f := fun y : Fin (n + 2) → ℝ => (Real.toNNReal (y 0), Fin.tail y))
      (fun p => Prod.ext Real.toNNReal_coe (Fin.tail_cons (α := fun _ => ℝ) (p.1 : ℝ) p.2))
      (h0c.prodMk htc) hkc
  have hρk0 : ∀ p, 0 ≤ ρ (k p) 0 := fun p =>
    mul_nonneg hr.le ((squash_nonneg_iff _).2 p.1.2)
  have hΘc : Continuous fun p => Θ (ρ (k p)) :=
    Θ.continuousOn.comp_continuous (hρo.continuous.comp hkc) fun p => hsrc _ (hρB _)
  let f : C(NNReal × (Fin (n + 1) → ℝ), X) :=
    ⟨fun p => ψ.symm (J.symm (Θ (ρ (k p)))),
      ψ.continuousOn_symm.comp_continuous (J.continuous_symm.comp hΘc) fun p => htg _ (hρB _)⟩
  have hJ : ∀ p, J (J.symm (Θ (ρ (k p)))) = Θ (ρ (k p)) := fun p =>
    J.right_inv (hpos _ (hρB _) (hρk0 p))
  have hfinj : Injective f := by
    intro p q h
    have h' : J.symm (Θ (ρ (k p))) = J.symm (Θ (ρ (k q))) :=
      ψ.symm.injOn (htg _ (hρB _)) (htg _ (hρB _)) h
    have e : Θ (ρ (k p)) = Θ (ρ (k q)) := by
      rw [← hJ p, ← hJ q, h']
    exact hk.injective (hρo.injective (Θ.injOn (hsrc _ (hρB _)) (hsrc _ (hρB _)) e))
  refine ⟨f, .of_continuous_injective_isOpenMap f.continuous hfinj fun U hU => ?_, fun _ => rfl⟩
  obtain ⟨V, hV, hVU⟩ := hk.isInducing.isOpen_iff.1 hU
  have hOB : ∀ y ∈ ρ '' V, y ∈ ball (0 : Fin (n + 2) → ℝ) r := by
    rintro _ ⟨v, -, rfl⟩
    exact hρB v
  have hOo : IsOpen (Θ '' (ρ '' V)) := Θ.isOpen_image_of_subset_source (hρo.isOpenMap V hV)
    fun y hy => hsrc y (hOB y hy)
  have himage : f '' U = ψ.symm '' (J ⁻¹' (Θ '' (ρ '' V)) ∩ ψ.target) := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨J.symm (Θ (ρ (k p))), ⟨?_, htg _ (hρB _)⟩, rfl⟩
      rw [mem_preimage, hJ]
      refine ⟨ρ (k p), ⟨k p, ?_, rfl⟩, rfl⟩
      rw [← hVU] at hp
      exact hp
    · rintro ⟨x, ⟨⟨y, ⟨v, hv, rfl⟩, hy⟩, htgx⟩, rfl⟩
      have hv0 : 0 ≤ v 0 := by
        have h0 := hneg _ (hρB v) (hy ▸ mem_range_self x)
        exact (squash_nonneg_iff _).1 (nonneg_of_mul_nonneg_right h0 hr)
      have e : k (Real.toNNReal (v 0), Fin.tail v) = v := by
        change Fin.cons ((Real.toNNReal (v 0) : NNReal) : ℝ) (Fin.tail v) = v
        rw [Real.coe_toNNReal _ hv0]
        exact Fin.cons_self_tail v
      refine ⟨(Real.toNNReal (v 0), Fin.tail v), ?_, ?_⟩
      · rw [← hVU, mem_preimage, e]
        exact hv
      · change ψ.symm (J.symm (Θ (ρ (k (Real.toNNReal (v 0), Fin.tail v))))) = ψ.symm x
        rw [e, hy, J.left_inv]
  rw [himage]
  refine ψ.symm.isOpen_image_of_subset_source ?_ inter_subset_right
  exact (hOo.preimage J.continuous).inter ψ.open_target

section Chart

variable {n : ℕ} {W : Type u} [TopologicalSpace W]
  [ChartedSpace (ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1)) W]
  [IsManifold (cobordismModel (n + 1)) ∞ W]

theorem range_cobordismModel_eq : range (cobordismModel (n + 1)) =
    {v : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) | 0 ≤ v.1 0 ∧ 0 ≤ v.2 0} := by
  have h : range (cobordismModel (n + 1)) =
      {v : Fin (n + 1) → ℝ | 0 ≤ v 0} ×ˢ {w : EuclideanSpace ℝ (Fin 1) | 0 ≤ w 0} := by
    have a : range (manifoldModel (n + 1)) = {v : Fin (n + 1) → ℝ | 0 ≤ v 0} := by
      ext v
      constructor
      · rintro ⟨x, rfl⟩
        exact x.2 0 rfl
      · intro hv
        refine ⟨⟨v, fun i hi => ?_⟩, rfl⟩
        obtain rfl : i = 0 := Fin.ext hi
        exact hv
    have b : range (𝓡∂ 1) = {w : EuclideanSpace ℝ (Fin 1) | 0 ≤ w 0} :=
      range_modelWithCornersEuclideanHalfSpace 1
    rw [← a, ← b]
    change range (Prod.map (manifoldModel (n + 1)) (𝓡∂ 1)) = _
    exact range_prodMap
  rw [h]
  rfl

theorem mem_boundary_iff_min_extChartAt {a q : W}
    (hq : q ∈ (chartAt (ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1)) a).source) :
    q ∈ (cobordismModel (n + 1)).boundary W ↔
      min ((extChartAt (cobordismModel (n + 1)) a q).1 0)
        ((extChartAt (cobordismModel (n + 1)) a q).2 0) = 0 :=
  Novikov.HomotopySphere.EvenSurgery.Closing.mem_boundary_iff_min (p := a) hq

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace (n + 1)) M]
  [IsManifold (manifoldModel (n + 1)) ∞ M]

theorem exists_halfChart (j : M → W)
    (hjs : ContMDiff (manifoldModel (n + 1)) (cobordismModel (n + 1)) ∞ j)
    (hj : ∀ x, j x ∈ (cobordismModel (n + 1)).boundary W) {m : M}
    (hm : (manifoldModel (n + 1)).IsInteriorPoint m)
    (w : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1))
    (hM : LinearMap.det (boundaryFrame (show (Fin (n + 1) → ℝ) →L[ℝ]
      (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (manifoldModel (n + 1)) (cobordismModel (n + 1)) j m) w) ≠ 0)
    {N : Set W} (hN : N ∈ 𝓝 (j m)) :
    ∃ (lam : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
      (g : C(Fin (n + 1) → ℝ, M)) (c : ℝ) (f : C(NNReal × (Fin (n + 1) → ℝ), W))
      (g' : C(Fin (n + 2) → ℝ, W))
      (L : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1))
      (H : ContinuousMap.Homotopy
        (f.comp (halfCoordinates (ContinuousMap.id (NNReal × (Fin (n + 1) → ℝ))))) g'),
      IsOpenEmbedding f ∧
      (∀ v ∈ posTangentConeAt (range (cobordismModel (n + 1)))
          (extChartAt (cobordismModel (n + 1)) (j m) (j m)), 0 ≤ lam v) ∧
      0 < c ∧ IsOpenEmbedding g ∧ g 0 = m ∧
      HasFDerivAt (fun u => extChartAt (manifoldModel (n + 1)) m (g u))
        (c • ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ)) 0 ∧
      (∀ u, f (0, u) = j (g u)) ∧
      (∀ t u, f (t, u) ∈ (cobordismModel (n + 1)).boundary W → t = 0) ∧
      IsOpenEmbedding g' ∧ g' 0 = f (1 / 4, 0) ∧ g' 0 ∈ N ∧
      g' 0 ∈ (chartAt (ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1)) (j m)).source ∧
      (∀ y, g' y ∉ (cobordismModel (n + 1)).boundary W) ∧
      HasFDerivAt (fun y => extChartAt (cobordismModel (n + 1)) (j m) (g' y)) L 0 ∧
      SignType.sign ((collarFrame n).symm.toContinuousLinearMap.comp L).det =
        SignType.sign (LinearMap.det (boundaryFrame (show (Fin (n + 1) → ℝ) →L[ℝ]
          (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
            mfderiv (manifoldModel (n + 1)) (cobordismModel (n + 1)) j m) w)) *
          SignType.sign (lam w) ∧
      lam w ≠ 0 ∧
      ∀ (τ : unitInterval) (y : Fin (n + 2) → ℝ), y ≠ 0 → H (τ, y) ≠ f (1 / 4, 0) := by
  let D : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
    mfderiv (manifoldModel (n + 1)) (cobordismModel (n + 1)) j m
  let a : W := j m
  let ψ := chartAt (ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1)) a
  let J := cobordismModel (n + 1)
  let χ := extChartAt J a
  obtain ⟨δ, hδ, g₀, hg₀o, hg₀⟩ := exists_germ (manifoldModel (n + 1)) hm
    (ContinuousLinearEquiv.refl ℝ (Fin (n + 1) → ℝ))
  have hg₀0 : g₀ 0 = m := by
    refine (extChartAt (manifoldModel (n + 1)) m).injOn ?_ (mem_extChartAt_source m) ?_
    · rw [extChartAt_source]
      exact (hg₀ 0).1
    · rw [(hg₀ 0).2.2, squashChart_zero, map_zero, smul_zero, add_zero]
  let x₀ := extChartAt (manifoldModel (n + 1)) m m
  obtain ⟨G, hG⟩ : ∃ G : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1),
      ∀ u, G u = χ (j (g₀ u)) := ⟨_, fun _ => rfl⟩
  have hxr : range (manifoldModel (n + 1)) ∈ 𝓝 x₀ := by
    have h := (manifoldModel (n + 1)).isInteriorPoint_iff.1 hm
    exact mem_of_superset (isOpen_interior.mem_nhds h) (interior_subset.trans
      (extChartAt_target_subset_range m))
  have hGs : HasStrictFDerivAt G (δ • D) 0 := by
    set wc := extChartAt J a ∘ j ∘ (extChartAt (manifoldModel (n + 1)) m).symm with hwc
    have hcd : ContDiffAt ℝ ∞ wc x₀ := ((contMDiffAt_iff.1 (hjs m)).2).contDiffAt hxr
    have hfd : HasFDerivAt wc D x₀ :=
      (((hjs m).mdifferentiableAt (by simp)).hasMFDerivAt.2).hasFDerivAt hxr
    have h1 : HasStrictFDerivAt wc D x₀ := hcd.hasStrictFDerivAt' hfd (by simp)
    have h2 : HasStrictFDerivAt (fun u => x₀ + δ • squashChart (n + 1) u)
        (δ • ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ)) 0 := by
      have h : HasStrictFDerivAt (squashChart (n + 1))
          (ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ)) 0 :=
        (contDiff_squashChart (n + 1)).contDiffAt.hasStrictFDerivAt'
          (squashDerivative_zero (n + 1) ▸ hasFDerivAt_squashChart 0) (by simp)
      exact (h.const_smul δ).const_add x₀
    have h3 : HasStrictFDerivAt wc D (x₀ + δ • squashChart (n + 1) 0) := by
      rwa [squashChart_zero, smul_zero, add_zero]
    have h4 := h3.comp (0 : Fin (n + 1) → ℝ) h2
    have e : D.comp (δ • ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ)) = δ • D := by
      rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]
    rw [e] at h4
    refine h4.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
    have h : x₀ + δ • squashChart (n + 1) u = extChartAt (manifoldModel (n + 1)) m (g₀ u) :=
      ((hg₀ u).2.2).symm
    rw [hG]
    change χ (j ((extChartAt (manifoldModel (n + 1)) m).symm
      (x₀ + δ • squashChart (n + 1) u))) = χ (j (g₀ u))
    rw [h, (extChartAt (manifoldModel (n + 1)) m).left_inv
      (by rw [extChartAt_source]; exact (hg₀ u).1)]
  have hjg : ContinuousAt (fun u => j (g₀ u)) 0 :=
    (hjs.continuous.comp g₀.continuous).continuousAt
  have hU0 : ∀ᶠ u in 𝓝 (0 : Fin (n + 1) → ℝ), j (g₀ u) ∈ ψ.source := by
    refine hjg.eventually_mem (ψ.open_source.mem_nhds ?_)
    rw [hg₀0]
    exact mem_chart_source _ a
  have hG0 : G 0 = χ a := by
    rw [hG, hg₀0]
  let lam₁ : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (Fin (n + 1) → ℝ) (EuclideanSpace ℝ (Fin 1)))
  let lam₂ : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1)).comp
      (ContinuousLinearMap.snd ℝ (Fin (n + 1) → ℝ) (EuclideanSpace ℝ (Fin 1)))
  have hrange₀ : ∀ v, v ∈ range J ↔ 0 ≤ lam₁ v ∧ 0 ≤ lam₂ v := by
    intro v
    change v ∈ range (cobordismModel (n + 1)) ↔ _
    rw [range_cobordismModel_eq]
    rfl
  have hbd₀ : ∀ q ∈ ψ.source, (q ∈ J.boundary W ↔ min (lam₁ (χ q)) (lam₂ (χ q)) = 0) :=
    fun q hq => mem_boundary_iff_min_extChartAt hq
  have hmem : ∀ q ∈ ψ.source, χ q ∈ range J := fun q hq =>
    extChartAt_target_subset_range a (χ.map_source (by
      change q ∈ (extChartAt J a).source
      rwa [extChartAt_source]))
  have hderiv : ∀ l : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ,
      HasFDerivAt (fun u => l (G u)) (l.comp (δ • D)) 0 := fun l =>
    l.hasFDerivAt.comp (0 : Fin (n + 1) → ℝ) hGs.hasFDerivAt
  have hbij := LinearEquiv.bijective (LinearMap.equivOfDetNeZero (boundaryFrame D w) hM)
  have hDi : Injective D := fun x y h => by
    have e : boundaryFrame D w (x, 0) = boundaryFrame D w (y, 0) := by
      rw [boundaryFrame_apply, boundaryFrame_apply, h]
    exact congrArg Prod.fst (hbij.1 e)
  have hac : a ∈ ψ.source := mem_chart_source _ a
  have hmin : min (lam₁ (χ a)) (lam₂ (χ a)) = 0 := (hbd₀ a hac).1 (hj m)
  have hnot : ¬(lam₁ (χ a) = 0 ∧ lam₂ (χ a) = 0) := by
    rintro ⟨h1, h2⟩
    have key : ∀ l : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ, l (χ a) = 0 →
        (∀ v ∈ range J, 0 ≤ l v) → ∀ x, l (D x) = 0 := by
      intro l hl hpos x
      have hmin : IsLocalMin (fun u => l (G u)) 0 := by
        filter_upwards [hU0] with u hu
        change l (G 0) ≤ l (G u)
        rw [hG0, hl, hG]
        exact hpos _ (hmem _ hu)
      have h := DFunLike.congr_fun (hmin.hasFDerivAt_eq_zero (hderiv l)) x
      change l (δ • D x) = 0 at h
      rw [map_smul, smul_eq_mul] at h
      exact (mul_eq_zero.1 h).resolve_left hδ.ne'
    have k1 := key lam₁ h1 fun v hv => ((hrange₀ v).1 hv).1
    have k2 := key lam₂ h2 fun v hv => ((hrange₀ v).1 hv).2
    let T : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin n → ℝ :=
      { toFun := fun x => Fin.tail (D x).1
        map_add' := fun x y => by
          rw [map_add]
          rfl
        map_smul' := fun r x => by
          rw [map_smul]
          rfl }
    have hT : Injective T := by
      refine (injective_iff_map_eq_zero T).2 fun x hx => hDi ?_
      rw [map_zero]
      refine Prod.ext (funext fun i => ?_) (PiLp.ext fun i => ?_)
      · induction i using Fin.cases with
        | zero => exact k1 x
        | succ i => exact congrFun hx i
      · rw [Subsingleton.elim i 0]
        exact k2 x
    have h := LinearMap.finrank_le_finrank_of_injective hT
    rw [finrank_fin_fun, finrank_fin_fun] at h
    omega
  obtain ⟨lam, mu, ν, hlν, hrange, hbd, hlam, hmu⟩ :
      ∃ (lam mu : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
        (ν : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)), lam ν = 1 ∧
        (∀ v, v ∈ range J ↔ 0 ≤ lam v ∧ 0 ≤ mu v) ∧
        (∀ q ∈ ψ.source, (q ∈ J.boundary W ↔ min (lam (χ q)) (mu (χ q)) = 0)) ∧
        lam (χ a) = 0 ∧ 0 < mu (χ a) := by
    have h0 := (hrange₀ _).1 (hmem a hac)
    rcases lt_or_eq_of_le h0.1 with h1 | h1
    · have h2 : lam₂ (χ a) = 0 := by
        rcases min_eq_iff.1 hmin with ⟨h, -⟩ | ⟨h, -⟩
        · exact absurd h h1.ne'
        · exact h
      refine ⟨lam₂, lam₁, (0, EuclideanSpace.single 0 1), ?_, fun v => ?_, fun q hq => ?_,
        h2, h1⟩
      · change (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1
        rw [PiLp.single_apply, ite_eq_left rfl]
      · rw [hrange₀, and_comm]
      · rw [hbd₀ q hq, min_comm]
    · refine ⟨lam₁, lam₂, (Pi.single 0 1, 0), ?_, hrange₀, hbd₀, h1.symm, ?_⟩
      · change (Pi.single (0 : Fin (n + 1)) (1 : ℝ) : Fin (n + 1) → ℝ) 0 = 1
        rw [Pi.single_eq_same]
      · exact lt_of_le_of_ne h0.2 fun h => hnot ⟨h1.symm, h.symm⟩
  have hmuG : ∀ᶠ u in 𝓝 (0 : Fin (n + 1) → ℝ), 0 < mu (G u) := by
    refine ((hderiv mu).continuousAt).eventually_const_lt ?_
    change 0 < mu (G 0)
    rw [hG0]
    exact hmu
  have hlamG : ∀ᶠ u in 𝓝 (0 : Fin (n + 1) → ℝ), j (g₀ u) ∈ ψ.source ∧ lam (G u) = 0 := by
    filter_upwards [hU0, hmuG] with u hu hmu'
    refine ⟨hu, ?_⟩
    rw [hG] at hmu' ⊢
    rcases min_eq_iff.1 ((hbd _ hu).1 (hj _)) with ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h hmu'.ne'
  have hlD : ∀ x, lam (D x) = 0 := by
    intro x
    have h0 : HasFDerivAt (fun u => lam (G u))
        (0 : (Fin (n + 1) → ℝ) →L[ℝ] ℝ) 0 :=
      (hasFDerivAt_const (0 : ℝ) (0 : Fin (n + 1) → ℝ)).congr_of_eventuallyEq
        (hlamG.mono fun u hu => hu.2)
    have h := DFunLike.congr_fun ((hderiv lam).unique h0) x
    change lam (δ • D x) = 0 at h
    rw [map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left hδ.ne'
  let tl : (Fin (n + 2) → ℝ) →L[ℝ] Fin (n + 1) → ℝ :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ
  have htl : ∀ y, tl y = Fin.tail y := fun _ => rfl
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Fin (n + 2) → ℝ) → (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1),
      ∀ y, Φ y = G (tl y) + y 0 • ν := ⟨_, fun _ => rfl⟩
  let Φ' : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
    (δ • D).comp tl + (ContinuousLinearMap.proj 0).smulRight ν
  have hsmul : HasStrictFDerivAt (fun y : Fin (n + 2) → ℝ => y 0 • ν)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => ℝ) 0).smulRight ν) 0 :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => ℝ) 0).smulRight
      ν).hasStrictFDerivAt
  have hΦs : HasStrictFDerivAt Φ Φ' 0 := by
    have h : HasStrictFDerivAt G (δ • D) (tl 0) := by rwa [map_zero]
    exact ((h.comp (0 : Fin (n + 2) → ℝ) tl.hasStrictFDerivAt).add hsmul).congr_of_eventuallyEq
      (Eventually.of_forall fun y => (hΦ y).symm)
  have hΦ'i : Injective Φ'.toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    change δ • D (tl v) + v 0 • ν = 0 at hv
    have h0 : v 0 = 0 := by
      have h := congrArg lam hv
      rwa [map_add, map_smul, map_smul, hlD, smul_zero, zero_add, hlν, smul_eq_mul, mul_one,
        map_zero] at h
    rw [h0, zero_smul, add_zero, smul_eq_zero] at hv
    have h1 : tl v = 0 := hDi ((hv.resolve_left hδ.ne').trans (map_zero D).symm)
    refine funext fun i => ?_
    induction i using Fin.cases with
    | zero => exact h0
    | succ i => exact congrFun h1 i
  have hfr : finrank ℝ (Fin (n + 2) → ℝ) =
      finrank ℝ ((Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) := by
    rw [finrank_prod, finrank_fin_fun, finrank_fin_fun, finrank_euclideanSpace_fin]
  let Φe : (Fin (n + 2) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
    (LinearEquiv.ofBijective Φ'.toLinearMap ⟨hΦ'i,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 hΦ'i⟩
      ).toContinuousLinearEquiv
  have hΦe : (Φe : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) =
      Φ' := ContinuousLinearMap.ext fun _ => rfl
  have hΦs' : HasStrictFDerivAt Φ
      (Φe : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) 0 := by
    rwa [hΦe]
  obtain ⟨Θ, hΘc, hΘ0⟩ : ∃ Θ : OpenPartialHomeomorph (Fin (n + 2) → ℝ)
      ((Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)), ⇑Θ = Φ ∧ 0 ∈ Θ.source :=
    ⟨hΦs'.toOpenPartialHomeomorph Φ, hΦs'.toOpenPartialHomeomorph_coe,
      hΦs'.mem_toOpenPartialHomeomorph_source⟩
  let Ω : Set ((Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) :=
    J.symm ⁻¹' (ψ.target ∩ ψ.symm ⁻¹' interior N) ∩ {v | 0 < mu v}
  have hΩo : IsOpen Ω :=
    ((ψ.symm.isOpen_inter_preimage isOpen_interior).preimage J.continuous_symm).inter
      (isOpen_lt continuous_const mu.continuous)
  have hΦ0 : Φ 0 = χ a := by
    rw [hΦ, map_zero, hG0, Pi.zero_apply, zero_smul, add_zero]
  have hcΩ : χ a ∈ Ω := by
    have e : J.symm (χ a) = ψ a := J.left_inv _
    refine ⟨?_, hmu⟩
    change J.symm (χ a) ∈ ψ.target ∩ ψ.symm ⁻¹' interior N
    rw [e]
    refine ⟨ψ.map_source hac, ?_⟩
    change ψ.symm (ψ a) ∈ interior N
    rw [ψ.left_inv hac]
    exact mem_interior_iff_mem_nhds.2 hN
  have htl0 : Tendsto tl (𝓝 (0 : Fin (n + 2) → ℝ)) (𝓝 0) := by
    have h := tl.continuous.tendsto (0 : Fin (n + 2) → ℝ)
    rwa [map_zero] at h
  have hgood : ∀ᶠ y in 𝓝 (0 : Fin (n + 2) → ℝ), y ∈ Θ.source ∧ Φ y ∈ Ω ∧
      j (g₀ (tl y)) ∈ ψ.source ∧ lam (G (tl y)) = 0 := by
    have h1 : ∀ᶠ y in 𝓝 (0 : Fin (n + 2) → ℝ), Φ y ∈ Ω := by
      refine hΦs.hasFDerivAt.continuousAt.eventually_mem (hΩo.mem_nhds ?_)
      rw [hΦ0]
      exact hcΩ
    filter_upwards [Θ.open_source.mem_nhds hΘ0, h1, htl0.eventually hlamG] with y a b c
    exact ⟨a, b, c.1, c.2⟩
  obtain ⟨r, hr, hgood⟩ := Metric.eventually_nhds_iff_ball.1 hgood
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (Fin (n + 2) → ℝ) → (Fin (n + 2) → ℝ),
      ∀ y, ρ y = r • squashChart (n + 2) y := ⟨_, fun _ => rfl⟩
  have hρB : ∀ y, ρ y ∈ ball (0 : Fin (n + 2) → ℝ) r := by
    intro y
    rw [mem_ball_zero_iff, hρ, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr (norm_squashChart_lt _ y)
  have hρ0 : ∀ y, ρ y 0 = r * squash (y 0) := fun y => by
    rw [hρ]
    rfl
  have hlamΦ : ∀ y ∈ ball (0 : Fin (n + 2) → ℝ) r, lam (Φ y) = y 0 := by
    intro y hy
    rw [hΦ, map_add, map_smul, (hgood y hy).2.2.2, zero_add, hlν, smul_eq_mul, mul_one]
  obtain ⟨F, hF⟩ : ∃ F : (Fin (n + 2) → ℝ) → W, ∀ y, F y = ψ.symm (J.symm (Φ y)) :=
    ⟨_, fun _ => rfl⟩
  have hFprop : ∀ y ∈ ball (0 : Fin (n + 2) → ℝ) r, 0 ≤ y 0 →
      F y ∈ ψ.source ∧ χ (F y) = Φ y ∧ F y ∈ N ∧ (F y ∈ J.boundary W ↔ y 0 = 0) := by
    intro y hy hy0
    have hΩy := (hgood y hy).2.1
    have htg : J.symm (Φ y) ∈ ψ.target := hΩy.1.1
    have hmuy : 0 < mu (Φ y) := hΩy.2
    have hr' : Φ y ∈ range J := (hrange _).2 ⟨(hlamΦ y hy).symm ▸ hy0, hmuy.le⟩
    have hs : F y ∈ ψ.source := by
      rw [hF]
      exact ψ.map_target htg
    have hext : χ (F y) = Φ y := by
      rw [hF]
      change J (ψ (ψ.symm (J.symm (Φ y)))) = Φ y
      rw [ψ.right_inv htg, J.right_inv hr']
    refine ⟨hs, hext, ?_, ?_⟩
    · rw [hF]
      exact interior_subset hΩy.1.2
    rw [hbd _ hs, hext, hlamΦ y hy]
    constructor
    · intro h
      rcases min_eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩
      · exact h
      · exact absurd h hmuy.ne'
    · intro h
      rw [h]
      exact min_eq_left hmuy.le
  obtain ⟨f, hfo, hfF⟩ := exists_isOpenEmbedding_halfMap J ψ Θ hr
    (fun y hy => (hgood y hy).1)
    (fun y hy => by
      rw [hΘc]
      exact (hgood y hy).2.1.1.1)
    (fun y hy hy0 => by
      rw [hΘc]
      exact (hrange _).2 ⟨(hlamΦ y hy).symm ▸ hy0, (hgood y hy).2.1.2.le⟩)
    (fun y hy h => by
      rw [hΘc] at h
      exact hlamΦ y hy ▸ ((hrange _).1 h).1)
  let k : NNReal × (Fin (n + 1) → ℝ) → (Fin (n + 2) → ℝ) := fun p => Fin.cons (p.1 : ℝ) p.2
  have hfk : ∀ p, f p = F (ρ (k p)) := by
    intro p
    rw [hfF, hF, hρ, hΘc]
  have hρk0 : ∀ p, 0 ≤ ρ (k p) 0 := fun p => by
    rw [hρ0]
    exact mul_nonneg hr.le ((squash_nonneg_iff _).2 p.1.2)
  have htl : Continuous tl := tl.continuous
  set g : C(Fin (n + 1) → ℝ, M) :=
    ⟨fun u => g₀ (r • squashChart (n + 1) u), g₀.continuous.comp
      ((isOpenEmbedding_squashChart _).continuous.const_smul r)⟩ with hg
  have hgo : IsOpenEmbedding g :=
    hg₀o.comp ((Homeomorph.smulOfNeZero r hr.ne').isOpenEmbedding.comp
      (isOpenEmbedding_squashChart _))
  have hg0 : g 0 = m := by
    change g₀ (r • squashChart (n + 1) 0) = m
    rw [squashChart_zero, smul_zero, hg₀0]
  have hsq : HasFDerivAt (squashChart (n + 1)) (ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ)) 0 :=
    squashDerivative_zero (n + 1) ▸ hasFDerivAt_squashChart 0
  have hgd : HasFDerivAt (fun u => extChartAt (manifoldModel (n + 1)) m (g u))
      ((δ * r) • ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ)) 0 := by
    have h1 : HasFDerivAt (fun u => r • squashChart (n + 1) u)
        (r • ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ)) 0 := hsq.const_smul r
    have h2 : HasFDerivAt (squashChart (n + 1)) (ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ))
        (r • squashChart (n + 1) 0) := by
      rwa [squashChart_zero, smul_zero]
    have h3 := ((h2.comp (0 : Fin (n + 1) → ℝ) h1).const_smul δ).const_add x₀
    rw [ContinuousLinearMap.id_comp, smul_smul] at h3
    exact h3.congr_of_eventuallyEq (Eventually.of_forall fun u => (hg₀ _).2.2)
  have hρk : ∀ (t : NNReal) u, ρ (k (t, u)) =
      Fin.cons (r * squash t) (r • squashChart (n + 1) u) := by
    intro t u
    change ρ (Fin.cons (t : ℝ) u) = _
    rw [hρ, squashChart_cons]
    refine funext fun i => ?_
    induction i using Fin.cases with
    | zero => rfl
    | succ i => rfl
  have hfg : ∀ u, f (0, u) = j (g u) := by
    intro u
    have h := (hgood _ (hρB (k (0, u)))).2.2.1
    have e : ρ (k (0, u)) = Fin.cons 0 (r • squashChart (n + 1) u) := by
      rw [hρk, NNReal.coe_zero, (squash_eq_zero_iff 0).2 rfl, mul_zero]
    have et : tl (ρ (k (0, u))) = r • squashChart (n + 1) u := by
      rw [e]
      rfl
    rw [et] at h
    have eΦ : Φ (ρ (k (0, u))) = χ (j (g u)) := by
      rw [hΦ, et, e, Fin.cons_zero, zero_smul, add_zero, hG]
      rfl
    rw [hfk, hF, eΦ]
    change ψ.symm (J.symm (J (ψ (j (g u))))) = j (g u)
    rw [J.left_inv]
    exact ψ.left_inv h
  have hfA : ∀ t u, f (t, u) ∈ J.boundary W → t = 0 := by
    intro t u h
    rw [hfk] at h
    have h0 := (hFprop _ (hρB (k (t, u))) (hρk0 _)).2.2.2.1 h
    rw [hρk, Fin.cons_zero, mul_eq_zero] at h0
    have h1 := (squash_eq_zero_iff _).1 (h0.resolve_left hr.ne')
    exact_mod_cast h1
  set β : (Fin (n + 2) → ℝ) → (Fin (n + 2) → ℝ) :=
    fun y => (1 / 8 : ℝ) • squashChart (n + 2) y with hβ
  have hβc : Continuous β :=
    (continuous_const_smul (1 / 8 : ℝ)).comp (isOpenEmbedding_squashChart (n + 2)).continuous
  set hc : C(Fin (n + 2) → ℝ, W) :=
    f.comp (halfCoordinates (ContinuousMap.id (NNReal × (Fin (n + 1) → ℝ)))) with hhc
  set g' : C(Fin (n + 2) → ℝ, W) := hc.comp ⟨β, hβc⟩ with hg'
  set wy : (Fin (n + 2) → ℝ) → (Fin (n + 2) → ℝ) :=
    fun y => β y + Pi.single 0 (1 / 4) with hwy
  have hβo : IsOpenEmbedding β :=
    (Homeomorph.smulOfNeZero (1 / 8 : ℝ)
      (by norm_num : (1 / 8 : ℝ) ≠ 0)).isOpenEmbedding.comp (isOpenEmbedding_squashChart (n + 2))
  have hwo : IsOpenEmbedding wy :=
    (Homeomorph.addRight
      (Pi.single (0 : Fin (n + 2)) (1 / 4 : ℝ) : Fin (n + 2) → ℝ)).isOpenEmbedding.comp hβo
  have hw0 : ∀ y, 0 < wy y 0 := by
    intro y
    have h := abs_lt.1 (abs_squash_lt_one (y 0))
    have e : wy y 0 = 1 / 8 * squash (y 0) + 1 / 4 := by
      change 1 / 8 * squash (y 0) + (Pi.single (0 : Fin (n + 2)) (1 / 4 : ℝ) :
        Fin (n + 2) → ℝ) 0 = _
      rw [Pi.single_eq_same]
    rw [e]
    linarith [h.1]
  let q : (Fin (n + 2) → ℝ) → NNReal × (Fin (n + 1) → ℝ) :=
    fun y => (Real.toNNReal (wy y 0), Fin.tail (wy y))
  have hkq : ∀ y, k (q y) = wy y := by
    intro y
    change Fin.cons ((Real.toNNReal (wy y 0) : NNReal) : ℝ) (Fin.tail (wy y)) = wy y
    rw [Real.coe_toNNReal _ (hw0 y).le]
    exact Fin.cons_self_tail _
  have hkc : Continuous k := (NNReal.continuous_coe.comp continuous_fst).finCons continuous_snd
  have hkinj : Injective k := by
    intro p p' e
    refine Prod.ext (NNReal.eq ?_) ?_
    · exact congrFun e 0
    · exact funext fun i => congrFun e i.succ
  have hqc : Continuous q :=
    (continuous_real_toNNReal.comp ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (n + 2) => ℝ) 0).continuous.comp hwo.continuous)).prodMk
        (htl.comp hwo.continuous)
  have hqo : IsOpenEmbedding q := by
    refine .of_continuous_injective_isOpenMap hqc (fun y y' h => hwo.injective ?_) fun U hU => ?_
    · rw [← hkq, ← hkq, h]
    · have e : q '' U = k ⁻¹' (wy '' U) := by
        ext p
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨y, hy, (hkq y).symm⟩
        · rintro ⟨y, hy, h⟩
          exact ⟨y, hy, hkinj ((hkq y).trans h)⟩
      rw [e]
      exact (hwo.isOpenMap U hU).preimage hkc
  have hg'q : ∀ y, g' y = f (q y) := by
    intro y
    have e0 : wy y 0 = β y 0 + 1 / 4 := by
      change β y 0 + (Pi.single (0 : Fin (n + 2)) (1 / 4 : ℝ) : Fin (n + 2) → ℝ) 0 = _
      rw [Pi.single_eq_same]
    have e1 : Fin.tail (wy y) = Fin.tail (β y) := by
      refine funext fun i => ?_
      change β y i.succ + (Pi.single (0 : Fin (n + 2)) (1 / 4 : ℝ) : Fin (n + 2) → ℝ) i.succ =
        β y i.succ
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero i), add_zero]
    change f (Real.toNNReal (β y 0 + 1 / 4), Fin.tail (β y)) =
      f (Real.toNNReal (wy y 0), Fin.tail (wy y))
    rw [e0, e1]
  have hg'o : IsOpenEmbedding g' := by
    rw [show ⇑g' = f ∘ q from funext hg'q]
    exact hfo.comp hqo
  have hg'F : ∀ y, g' y = F (ρ (wy y)) := by
    intro y
    rw [hg'q, hfk, hkq]
  have hρw : ∀ y, 0 < ρ (wy y) 0 := by
    intro y
    rw [hρ0]
    refine mul_pos hr (lt_of_le_of_ne ((squash_nonneg_iff _).2 (hw0 y).le) fun h => ?_)
    exact (hw0 y).ne' ((squash_eq_zero_iff _).1 h.symm)
  have hg'prop : ∀ y, g' y ∈ ψ.source ∧ χ (g' y) = Φ (ρ (wy y)) ∧ g' y ∈ N ∧
      g' y ∉ J.boundary W := by
    intro y
    have h := hFprop _ (hρB (wy y)) (hρw y).le
    rw [hg'F]
    exact ⟨h.1, h.2.1, h.2.2.1, fun hb => (hρw y).ne' (h.2.2.2.1 hb)⟩
  have hquarter : Real.toNNReal (1 / 4) = 1 / 4 := by
    refine NNReal.eq ?_
    rw [Real.coe_toNNReal _ (by norm_num)]
    norm_num
  have hhalf0 : hc 0 = f (1 / 4, 0) := by
    change f (Real.toNNReal (0 + 1 / 4), Fin.tail (0 : Fin (n + 2) → ℝ)) = f (1 / 4, 0)
    rw [zero_add, hquarter]
    rfl
  have hβ0 : β 0 = 0 := by
    change (1 / 8 : ℝ) • squashChart (n + 2) 0 = 0
    rw [squashChart_zero, smul_zero]
  have hg'0 : g' 0 = f (1 / 4, 0) := by
    change hc (β 0) = _
    rw [hβ0, hhalf0]
  have hw00 : wy 0 = Pi.single 0 (1 / 4) := by
    change β 0 + Pi.single 0 (1 / 4) = _
    rw [hβ0, zero_add]
  set w₀ : Fin (n + 2) → ℝ := Pi.single 0 (1 / 4) with hw₀
  have htlρ : tl (ρ w₀) = 0 := by
    refine funext fun i => ?_
    change ρ w₀ i.succ = 0
    rw [hρ]
    change r * squash ((Pi.single (0 : Fin (n + 2)) (1 / 4 : ℝ) : Fin (n + 2) → ℝ) i.succ) = 0
    rw [Pi.single_eq_of_ne (Fin.succ_ne_zero i), (squash_eq_zero_iff 0).2 rfl, mul_zero]
  have hΦd : HasFDerivAt Φ Φ' (ρ w₀) := by
    have h : HasFDerivAt G (δ • D) (tl (ρ w₀)) := by
      rw [htlρ]
      exact hGs.hasFDerivAt
    have h' : HasFDerivAt (fun y : Fin (n + 2) → ℝ => y 0 • ν)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => ℝ) 0).smulRight ν)
        (ρ w₀) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => ℝ) 0).smulRight
        ν).hasFDerivAt
    exact ((h.comp (ρ w₀) tl.hasFDerivAt).add h').congr_of_eventuallyEq
      (Eventually.of_forall hΦ)
  have hwd : HasFDerivAt wy
      ((1 / 8 : ℝ) • ContinuousLinearMap.id ℝ (Fin (n + 2) → ℝ)) 0 := by
    have h : HasFDerivAt (squashChart (n + 2)) (ContinuousLinearMap.id ℝ (Fin (n + 2) → ℝ)) 0 :=
      squashDerivative_zero (n + 2) ▸ hasFDerivAt_squashChart 0
    exact (h.const_smul (1 / 8 : ℝ)).add_const (Pi.single 0 (1 / 4) : Fin (n + 2) → ℝ)
  set L : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
    Φ'.comp ((r • squashDerivative w₀).comp
      ((1 / 8 : ℝ) • ContinuousLinearMap.id ℝ (Fin (n + 2) → ℝ))) with hLdef
  have hLd : HasFDerivAt (fun y => χ (g' y)) L 0 := by
    have h1 : HasFDerivAt ρ (r • squashDerivative w₀) (wy 0) := by
      rw [hw00]
      exact ((hasFDerivAt_squashChart w₀).const_smul r).congr_of_eventuallyEq
        (Eventually.of_forall hρ)
    have h2 : HasFDerivAt Φ Φ' (ρ (wy 0)) := by
      rw [hw00]
      exact hΦd
    have h3 := h2.comp (0 : Fin (n + 2) → ℝ) (h1.comp (0 : Fin (n + 2) → ℝ) hwd)
    exact h3.congr_of_eventuallyEq (Eventually.of_forall fun y => (hg'prop y).2.1)
  set d₀ : ℝ := ((1 + (1 / 4 : ℝ) ^ 2) * Real.sqrt (1 + (1 / 4 : ℝ) ^ 2))⁻¹ with hd₀
  have hd₀pos : 0 < d₀ := inv_pos.2 (mul_pos (one_add_sq_pos _)
    (Real.sqrt_pos.2 (one_add_sq_pos _)))
  have hsqw : ∀ v, squashDerivative w₀ v =
      Fin.cons (d₀ * v 0) (Fin.tail v) := by
    intro v
    refine funext fun i => ?_
    change ((1 + w₀ i ^ 2) * Real.sqrt (1 + w₀ i ^ 2))⁻¹ * v i = _
    induction i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, show w₀ 0 = 1 / 4 from Pi.single_eq_same _ _]
    | succ i =>
      rw [Fin.cons_succ, show w₀ i.succ = 0 from Pi.single_eq_of_ne (Fin.succ_ne_zero i) _,
        zero_pow two_ne_zero, add_zero, Real.sqrt_one, mul_one, inv_one, one_mul]
      rfl
  have hLv : ∀ v, L v = (r / 8 * d₀ * v 0) • ν + (r / 8 * δ) • D (Fin.tail v) := by
    intro v
    set z : Fin (n + 2) → ℝ := r • Fin.cons (d₀ * ((1 / 8 : ℝ) * v 0))
      (Fin.tail ((1 / 8 : ℝ) • v)) with hz
    have e : (r • squashDerivative w₀) ((1 / 8 : ℝ) • v) = z := by
      rw [hz, ← show ((1 / 8 : ℝ) • v) 0 = 1 / 8 * v 0 from rfl, ← hsqw]
      rfl
    change Φ' ((r • squashDerivative w₀) ((1 / 8 : ℝ) • v)) = _
    have e0 : z 0 = r / 8 * d₀ * v 0 := by
      change r * (d₀ * (1 / 8 * v 0)) = _
      ring
    have e1 : tl z = (r / 8) • Fin.tail v := by
      refine funext fun i => ?_
      change r * (1 / 8 * v i.succ) = r / 8 * v i.succ
      ring
    rw [e]
    change δ • D (tl z) + z 0 • ν = _
    have hδr : δ * (r / 8) = r / 8 * δ := mul_comm _ _
    rw [e0, e1, map_smul, smul_smul]
    simp only [hδr]
    exact add_comm _ _
  have hsign := sign_det_collarFrame_comp D lam w ν hlν hlD hM
    (a := r / 8 * d₀) (c := r / 8 * δ) (by positivity) (by positivity) L hLv
  have hstraight : ∀ (τ : unitInterval) (y : Fin (n + 2) → ℝ),
      (1 - (τ : ℝ)) • y + (τ : ℝ) • β y = 0 → y = 0 := by
    intro τ y h
    refine funext fun i => ?_
    have hi : (1 - (τ : ℝ)) * y i + (τ : ℝ) * (1 / 8 * squash (y i)) = 0 := congrFun h i
    rw [squash_eq_mul] at hi
    set p := (Real.sqrt (1 + y i ^ 2))⁻¹ with hp
    have hp0 : 0 < p := inv_pos.2 (Real.sqrt_pos.2 (one_add_sq_pos _))
    have hpos : 0 < (1 - (τ : ℝ)) + (τ : ℝ) * (1 / 8 * p) := by
      have h0 := τ.2.1
      rcases lt_or_eq_of_le τ.2.2 with h | h
      · have := mul_nonneg h0 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) hp0.le)
        linarith
      · rw [h]
        linarith
    have h2 : ((1 - (τ : ℝ)) + (τ : ℝ) * (1 / 8 * p)) * y i = 0 := by
      linear_combination hi
    exact (mul_eq_zero.1 h2).resolve_left hpos.ne'
  have hsc : Continuous fun p : unitInterval × (Fin (n + 2) → ℝ) =>
      (1 - (p.1 : ℝ)) • p.2 + (p.1 : ℝ) • β p.2 :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      continuous_snd).add ((continuous_subtype_val.comp continuous_fst).smul
        (hβc.comp continuous_snd))
  let H : ContinuousMap.Homotopy hc g' :=
    { toFun := fun p => hc ((1 - (p.1 : ℝ)) • p.2 + (p.1 : ℝ) • β p.2)
      continuous_toFun := hc.continuous.comp hsc
      map_zero_left := fun y => by
        change hc ((1 - ((0 : unitInterval) : ℝ)) • y + ((0 : unitInterval) : ℝ) • β y) = hc y
        rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      map_one_left := fun y => by
        change hc ((1 - ((1 : unitInterval) : ℝ)) • y + ((1 : unitInterval) : ℝ) • β y) =
          hc (β y)
        rw [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add] }
  refine ⟨lam, g, δ * r, f, g', L, H, hfo, ?_, mul_pos hδ hr, hgo, hg0, hgd, hfg, hfA, hg'o,
    hg'0, (hg'prop 0).2.2.1, (hg'prop 0).1, fun y => (hg'prop y).2.2.2, hLd, hsign.1, hsign.2,
    fun τ y hy h => hy (hstraight τ y ?_)⟩
  · intro v hv
    have hmin : IsLocalMinOn lam (range J) (χ a) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [hlam]
      exact ((hrange x).1 hx).1
    exact hmin.hasFDerivWithinAt_nonneg lam.hasFDerivAt.hasFDerivWithinAt hv
  · by_contra h0
    exact halfCoordinates_mapsTo (ContinuousMap.id (NNReal × (Fin (n + 1) → ℝ)))
      injective_id h0 (hfo.injective h)

end Chart

end Novikov.WallSurgery.Odd
