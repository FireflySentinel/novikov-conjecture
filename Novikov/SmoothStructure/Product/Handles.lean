module

public import Novikov.SmoothStructure.Product.Kuhn
public import Novikov.SmoothStructure.Product.Windowblind
public import Novikov.SmoothStructure.Handle.Straighten
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff

namespace Novikov

def soft {k : ℕ} (x : Fin k → ℝ) : Fin k → ℝ :=
  fun j => Real.exp (x j) / (1 + ∑ i, Real.exp (x i))

def logit {k : ℕ} (μ : Fin k → ℝ) : Fin k → ℝ :=
  fun j => Real.log (μ j / (1 - ∑ i, μ i))

def openWeights (k : ℕ) : Set (Fin k → ℝ) :=
  {μ | (∀ j, 0 < μ j) ∧ ∑ i, μ i < 1}

theorem isOpen_openWeights (k : ℕ) : IsOpen (openWeights k) := by
  have e : openWeights k = (⋂ j, {μ | 0 < μ j}) ∩ {μ : Fin k → ℝ | ∑ i, μ i < 1} := by
    ext
    simp [openWeights]
  rw [e]
  exact (isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)).inter
    (isOpen_lt (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

theorem soft_den_pos {k : ℕ} (x : Fin k → ℝ) : 0 < 1 + ∑ i, Real.exp (x i) :=
  add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

theorem one_sub_sum_soft {k : ℕ} (x : Fin k → ℝ) :
    1 - ∑ i, soft x i = 1 / (1 + ∑ i, Real.exp (x i)) := by
  have h := (soft_den_pos x).ne'
  simp only [soft, ← Finset.sum_div]
  field_simp
  ring

theorem soft_mem {k : ℕ} (x : Fin k → ℝ) : soft x ∈ openWeights k := by
  refine ⟨fun j => div_pos (Real.exp_pos _) (soft_den_pos x), ?_⟩
  have h := one_sub_sum_soft x
  have : 0 < 1 / (1 + ∑ i, Real.exp (x i)) := div_pos one_pos (soft_den_pos x)
  linarith

theorem logit_soft {k : ℕ} (x : Fin k → ℝ) : logit (soft x) = x := by
  funext j
  have h := (soft_den_pos x).ne'
  have e : soft x j / (1 - ∑ i, soft x i) = Real.exp (x j) := by
    rw [one_sub_sum_soft, soft]
    field_simp
  rw [logit, e, Real.log_exp]

theorem soft_logit {k : ℕ} {μ : Fin k → ℝ} (h : μ ∈ openWeights k) : soft (logit μ) = μ := by
  have r : 0 < 1 - ∑ i, μ i := by linarith [h.2]
  have e : ∀ j, Real.exp (logit μ j) = μ j / (1 - ∑ i, μ i) := fun j =>
    Real.exp_log (div_pos (h.1 j) r)
  have d : 1 + ∑ i, Real.exp (logit μ i) = 1 / (1 - ∑ i, μ i) := by
    rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.sum_div]
    field_simp
    ring
  funext j
  rw [soft, e, d]
  field_simp

theorem contDiff_soft {k : ℕ} : ContDiff ℝ ∞ (soft (k := k)) := by
  refine contDiff_pi.2 fun j => ?_
  have c : ∀ i : Fin k, ContDiff ℝ ∞ fun x : Fin k → ℝ => Real.exp (x i) := fun i =>
    Real.contDiff_exp.comp (contDiff_apply ℝ (fun _ : Fin k => ℝ) i)
  exact (c j).div (contDiff_const.add (ContDiff.sum fun i _ => c i))
    fun x => (soft_den_pos x).ne'

theorem contDiffOn_logit {k : ℕ} : ContDiffOn ℝ ∞ (logit (k := k)) (openWeights k) := by
  refine contDiffOn_pi.2 fun j => ?_
  have c : ∀ i : Fin k, ContDiff ℝ ∞ fun μ : Fin k → ℝ => μ i := fun i =>
    contDiff_apply ℝ (fun _ : Fin k => ℝ) i
  have d : ContDiff ℝ ∞ fun μ : Fin k → ℝ => 1 - ∑ i, μ i :=
    contDiff_const.sub (ContDiff.sum fun i _ => c i)
  have q : ContDiffOn ℝ ∞ (fun μ : Fin k → ℝ => μ j / (1 - ∑ i, μ i)) (openWeights k) :=
    (c j).contDiffOn.div d.contDiffOn fun μ hμ => by
      have := hμ.2
      exact (by linarith : (0 : ℝ) < 1 - ∑ i, μ i).ne'
  refine q.log fun μ hμ => ?_
  have := hμ.2
  exact (div_pos (hμ.1 j) (by linarith)).ne'

section Ball

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def intoBall (y : F) : F :=
  (Real.sqrt (1 + ‖y‖ ^ 2))⁻¹ • y

def outOfBall (z : F) : F :=
  (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ • z

theorem norm_intoBall (y : F) : ‖intoBall y‖ < 1 := by
  have p : (0 : ℝ) < 1 + ‖y‖ ^ 2 := by positivity
  have s0 : 0 < Real.sqrt (1 + ‖y‖ ^ 2) := Real.sqrt_pos.2 p
  rw [intoBall, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos s0, inv_mul_lt_iff₀ s0, mul_one]
  calc ‖y‖ = Real.sqrt (‖y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ < _ := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)

theorem outOfBall_intoBall (y : F) : outOfBall (intoBall y) = y := by
  have p : (0 : ℝ) < 1 + ‖y‖ ^ 2 := by positivity
  have s0 : 0 < Real.sqrt (1 + ‖y‖ ^ 2) := Real.sqrt_pos.2 p
  have sq : Real.sqrt (1 + ‖y‖ ^ 2) ^ 2 = 1 + ‖y‖ ^ 2 := Real.sq_sqrt p.le
  have e : 1 - ‖intoBall y‖ ^ 2 = (Real.sqrt (1 + ‖y‖ ^ 2))⁻¹ ^ 2 := by
    rw [intoBall, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos s0, mul_pow, inv_pow, sq]
    field_simp
    ring
  rw [outOfBall, e, Real.sqrt_sq (inv_nonneg.2 s0.le), inv_inv, intoBall,
    smul_inv_smul₀ s0.ne']

theorem intoBall_outOfBall {z : F} (h : ‖z‖ < 1) : intoBall (outOfBall z) = z := by
  have p : 0 < 1 - ‖z‖ ^ 2 := by
    have := pow_lt_one₀ (norm_nonneg z) h two_ne_zero
    linarith
  have s0 : 0 < Real.sqrt (1 - ‖z‖ ^ 2) := Real.sqrt_pos.2 p
  have sq : Real.sqrt (1 - ‖z‖ ^ 2) ^ 2 = 1 - ‖z‖ ^ 2 := Real.sq_sqrt p.le
  have e : 1 + ‖outOfBall z‖ ^ 2 = (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ ^ 2 := by
    rw [outOfBall, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos s0, mul_pow, inv_pow, sq]
    field_simp
    ring
  rw [intoBall, e, Real.sqrt_sq (inv_nonneg.2 s0.le), inv_inv, outOfBall, smul_inv_smul₀ s0.ne']

theorem contDiff_intoBall : ContDiff ℝ ∞ (intoBall (F := F)) := by
  have h : ContDiff ℝ ∞ fun y : F => Real.sqrt (1 + ‖y‖ ^ 2) :=
    ContDiff.sqrt (contDiff_const.add (contDiff_norm_sq ℝ))
      fun y => (by positivity : (0 : ℝ) < 1 + ‖y‖ ^ 2).ne'
  exact (h.inv fun y => (Real.sqrt_pos.2 (by positivity)).ne').smul contDiff_id

theorem contDiffOn_outOfBall : ContDiffOn ℝ ∞ (outOfBall (F := F)) (ball 0 1) := by
  have p : ∀ z ∈ ball (0 : F) 1, 0 < 1 - ‖z‖ ^ 2 := fun z hz => by
    have := pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.1 hz) two_ne_zero
    linarith
  have h : ContDiffOn ℝ ∞ (fun z : F => Real.sqrt (1 - ‖z‖ ^ 2)) (ball 0 1) :=
    ContDiffOn.sqrt (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn fun z hz => (p z hz).ne'
  exact (h.inv fun z hz => (Real.sqrt_pos.2 (p z hz)).ne').smul contDiffOn_id

end Ball

structure SimplexFrame {m : ℕ} (S : KuhnSimplex m) (n : ℕ) where
  linear : ((Fin S.dim → ℝ) × (Fin n → ℝ)) ≃L[ℝ] (Fin m → ℝ)
  edge : ∀ μ : Fin S.dim → ℝ, linear (μ, 0)
    = fun i => ∑ j, μ j * ((S.vertex j.succ i - S.vertex 0 i : ℤ) : ℝ)

theorem exists_simplexFrame {m : ℕ} (S : KuhnSimplex m) :
    ∃ n, S.dim + n = m ∧ Nonempty (SimplexFrame S n) := by
  set d : Fin S.dim → Fin m → ℝ := fun j i => ((S.vertex j.succ i - S.vertex 0 i : ℤ) : ℝ) with hd
  have li : LinearIndependent ℝ d := S.linearIndependent_edges
  set P := Submodule.span ℝ (range d) with hP
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl P
  have dimP : Module.finrank ℝ P = S.dim := by
    rw [hP, finrank_span_eq_card li, Fintype.card_fin]
  have dimQ : S.dim + Module.finrank ℝ Q = m := by
    have h := Submodule.finrank_add_eq_of_isCompl hQ
    rw [dimP, Module.finrank_fin_fun] at h
    exact h
  refine ⟨_, dimQ, ⟨?_⟩⟩
  let bP : Module.Basis (Fin S.dim) ℝ P := Module.Basis.span li
  let bQ := Module.finBasis ℝ Q
  let L : ((Fin S.dim → ℝ) × (Fin (Module.finrank ℝ Q) → ℝ)) ≃ₗ[ℝ] (Fin m → ℝ) :=
    (LinearEquiv.prodCongr bP.equivFun.symm bQ.equivFun.symm).trans
      (Submodule.prodEquivOfIsCompl P Q hQ)
  refine ⟨L.toContinuousLinearEquiv, fun μ => ?_⟩
  change (Submodule.prodEquivOfIsCompl P Q hQ) (bP.equivFun.symm μ, bQ.equivFun.symm 0) = _
  rw [map_zero, Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, add_zero,
    Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
  funext i
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  have e : (bP j : Fin m → ℝ) = d j := congrArg Subtype.val (Module.Basis.span_apply li j)
  rw [e]

namespace SimplexFrame

variable {m n : ℕ} {S : KuhnSimplex m} (F : SimplexFrame S n) (δ : ℝ)

def affine (q : (Fin S.dim → ℝ) × (Fin n → ℝ)) : Fin m → ℝ :=
  (fun i => δ * (S.vertex 0 i : ℝ)) + δ • F.linear q

def affineInv (z : Fin m → ℝ) : (Fin S.dim → ℝ) × (Fin n → ℝ) :=
  F.linear.symm (δ⁻¹ • (z - fun i => δ * (S.vertex 0 i : ℝ)))

theorem affineInv_affine (hδ : δ ≠ 0) (q : (Fin S.dim → ℝ) × (Fin n → ℝ)) :
    F.affineInv δ (F.affine δ q) = q := by
  rw [affineInv, affine, add_sub_cancel_left, inv_smul_smul₀ hδ, F.linear.symm_apply_apply]

theorem affine_affineInv (hδ : δ ≠ 0) (z : Fin m → ℝ) : F.affine δ (F.affineInv δ z) = z := by
  rw [affine, affineInv, F.linear.apply_symm_apply, smul_inv_smul₀ hδ, add_sub_cancel]

theorem contDiff_affine : ContDiff ℝ ∞ (F.affine δ) :=
  contDiff_const.add (F.linear.contDiff.const_smul δ)

theorem contDiff_affineInv : ContDiff ℝ ∞ (F.affineInv δ) :=
  F.linear.symm.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul δ⁻¹)

theorem affine_weights (μ : Fin S.dim → ℝ) :
    F.affine δ (μ, 0) = S.point δ (Fin.cons (1 - ∑ j, μ j) μ) := by
  funext i
  change δ * (S.vertex 0 i : ℝ) + δ * F.linear (μ, 0) i = δ * ∑ j, _ * (S.vertex j i : ℝ)
  rw [F.edge, Fin.sum_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ]
  have e : ∑ j : Fin S.dim, μ j * ((S.vertex j.succ i - S.vertex 0 i : ℤ) : ℝ)
      = ∑ j : Fin S.dim, μ j * (S.vertex j.succ i : ℝ)
        - (∑ j, μ j) * (S.vertex 0 i : ℝ) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [e]
  ring

theorem exists_dist_affine_le (hδ : 0 ≤ δ) :
    ∃ c > 0, ∀ (μ : Fin S.dim → ℝ) (w : Fin n → ℝ),
      dist (F.affine δ (μ, w)) (F.affine δ (μ, 0)) ≤ c * ‖w‖ := by
  refine ⟨δ * ‖(F.linear : ((Fin S.dim → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin m → ℝ))‖ + 1,
    by positivity, fun μ w => ?_⟩
  have e : F.affine δ (μ, w) - F.affine δ (μ, 0) = δ • F.linear (0, w) := by
    have q : F.linear (μ, w) - F.linear (μ, 0) = F.linear (0, w) := by
      rw [← map_sub]
      congr 1
      exact Prod.ext (sub_self μ) (sub_zero w)
    rw [affine, affine, add_sub_add_left_eq_sub, ← smul_sub, q]
  rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ]
  have h := (F.linear : ((Fin S.dim → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin m → ℝ)).le_opNorm (0, w)
  have n0 : ‖((0 : Fin S.dim → ℝ), w)‖ = ‖w‖ := by
    rw [Prod.norm_def]
    change max ‖(0 : Fin S.dim → ℝ)‖ ‖w‖ = ‖w‖
    rw [norm_zero, max_eq_right (norm_nonneg _)]
  rw [n0] at h
  have h' := mul_le_mul_of_nonneg_left h hδ
  change δ * ‖F.linear (0, w)‖ ≤ _
  refine h'.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

end SimplexFrame

end Novikov
