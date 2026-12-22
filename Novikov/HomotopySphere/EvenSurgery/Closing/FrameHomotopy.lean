module

public import Novikov.HomotopySphere.EvenSurgery.Closing.Surgery
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix Module
open scoped Manifold ContDiff unitInterval RealInnerProductSpace

namespace Novikov.HomotopySphere.EvenSurgery.Closing

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization HandleSphere)
open WallSurgery.Normal (ProjectionBundle StableFraming)

section Matrices

variable {X : Type*} [TopologicalSpace X] {d d' d'' : ℕ}

def MatrixHomotopic (M N : X → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ H : I × X → Matrix (Fin d) (Fin d) ℝ, Continuous H ∧ (∀ x, H (0, x) = M x) ∧
    (∀ x, H (1, x) = N x) ∧ ∀ p, (H p).det ≠ 0

def IsMatrixFamily (M : X → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  Continuous M ∧ ∀ x, (M x).det ≠ 0

theorem MatrixHomotopic.refl {M : X → Matrix (Fin d) (Fin d) ℝ} (h : IsMatrixFamily M) :
    MatrixHomotopic M M :=
  ⟨fun p => M p.2, h.1.comp continuous_snd, fun _ => rfl, fun _ => rfl, fun p => h.2 p.2⟩

theorem MatrixHomotopic.left {M N : X → Matrix (Fin d) (Fin d) ℝ} (h : MatrixHomotopic M N) :
    IsMatrixFamily M := by
  obtain ⟨H, hc, h0, -, hd⟩ := h
  have e : M = fun x => H (0, x) := funext fun x => (h0 x).symm
  refine ⟨e ▸ hc.comp (continuous_const.prodMk continuous_id), fun x => ?_⟩
  rw [e]
  exact hd _

theorem MatrixHomotopic.symm {M N : X → Matrix (Fin d) (Fin d) ℝ} (h : MatrixHomotopic M N) :
    MatrixHomotopic N M := by
  obtain ⟨H, hc, h0, h1, hd⟩ := h
  refine ⟨fun p => H (unitInterval.symm p.1, p.2),
    hc.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd),
    fun x => ?_, fun x => ?_, fun p => hd _⟩
  · change H (unitInterval.symm 0, x) = N x
    rw [unitInterval.symm_zero]
    exact h1 x
  · change H (unitInterval.symm 1, x) = M x
    rw [unitInterval.symm_one]
    exact h0 x

theorem MatrixHomotopic.right {M N : X → Matrix (Fin d) (Fin d) ℝ} (h : MatrixHomotopic M N) :
    IsMatrixFamily N :=
  h.symm.left

theorem MatrixHomotopic.trans {M N P : X → Matrix (Fin d) (Fin d) ℝ} (h : MatrixHomotopic M N)
    (h' : MatrixHomotopic N P) : MatrixHomotopic M P := by
  obtain ⟨H, hc, h0, h1, hd⟩ := h
  obtain ⟨H', hc', h0', h1', hd'⟩ := h'
  let p : X → Path (0 : ℝ) 0 := fun _ => Path.refl 0
  let G : I × X → Matrix (Fin d) (Fin d) ℝ := fun q =>
    if (q.1 : ℝ) ≤ 1 / 2 then H (projIcc 0 1 zero_le_one (2 * q.1), q.2)
    else H' (projIcc 0 1 zero_le_one (2 * q.1 - 1), q.2)
  have time : Continuous fun q : I × X => (q.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  refine ⟨G, ?_, fun x => ?_, fun x => ?_, fun q => ?_⟩
  · refine continuous_if_le time continuous_const
      (hc.comp ((continuous_projIcc.comp (continuous_const.mul time)).prodMk
        continuous_snd)).continuousOn
      (hc'.comp ((continuous_projIcc.comp ((continuous_const.mul time).sub
        continuous_const)).prodMk continuous_snd)).continuousOn fun q hq => ?_
    rw [hq, show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self, projIcc_right, projIcc_left]
    exact (h1 q.2).trans (h0' q.2).symm
  · change (if ((0 : I) : ℝ) ≤ 1 / 2 then _ else _) = M x
    rw [ite_eq_left (by norm_num : ((0 : I) : ℝ) ≤ 1 / 2)]
    change H (projIcc 0 1 zero_le_one (2 * 0), x) = M x
    rw [mul_zero, projIcc_left]
    exact h0 x
  · change (if ((1 : I) : ℝ) ≤ 1 / 2 then _ else _) = P x
    rw [ite_eq_right (by norm_num : ¬((1 : I) : ℝ) ≤ 1 / 2)]
    change H' (projIcc 0 1 zero_le_one (2 * 1 - 1), x) = P x
    rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num, projIcc_right]
    exact h1' x
  · change (ite _ _ _ : Matrix (Fin d) (Fin d) ℝ).det ≠ 0
    split_ifs
    exacts [hd _, hd' _]

theorem MatrixHomotopic.mul {M N M' N' : X → Matrix (Fin d) (Fin d) ℝ} (h : MatrixHomotopic M N)
    (h' : MatrixHomotopic M' N') :
    MatrixHomotopic (fun x => M x * M' x) (fun x => N x * N' x) := by
  obtain ⟨H, hc, h0, h1, hd⟩ := h
  obtain ⟨H', hc', h0', h1', hd'⟩ := h'
  refine ⟨fun p => H p * H' p, hc.matrix_mul hc', fun x => ?_, fun x => ?_, fun p => ?_⟩
  · change H (0, x) * H' (0, x) = _
    rw [h0, h0']
  · change H (1, x) * H' (1, x) = _
    rw [h1, h1']
  · rw [det_mul]
    exact mul_ne_zero (hd p) (hd' p)

theorem isMatrixFamily_const {C : Matrix (Fin d) (Fin d) ℝ} (h : C.det ≠ 0) :
    IsMatrixFamily fun _ : X => C :=
  ⟨continuous_const, fun _ => h⟩

theorem MatrixHomotopic.comp {Y : Type*} [TopologicalSpace Y] {M N : X → Matrix (Fin d) (Fin d) ℝ}
    (h : MatrixHomotopic M N) (f : C(Y, X)) : MatrixHomotopic (fun y => M (f y)) fun y => N (f y) := by
  obtain ⟨H, hc, h0, h1, hd⟩ := h
  exact ⟨fun p => H (p.1, f p.2), hc.comp (continuous_fst.prodMk (f.continuous.comp continuous_snd)),
    fun y => h0 _, fun y => h1 _, fun p => hd _⟩

theorem exists_sign_of_continuous [PreconnectedSpace X] [Nonempty X] {f : X → ℝ} (hf : Continuous f)
    (h : ∀ x, f x ≠ 0) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ x, 0 < ε * f x := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have same (x : X) : 0 < f x₀ * f x := by
    by_contra hx
    have le : f x₀ * f x ≤ 0 := not_lt.mp hx
    obtain ⟨y, hy⟩ : (0 : ℝ) ∈ range f := by
      rcases lt_or_gt_of_ne (h x₀) with a | a
      · have b : 0 ≤ f x := nonneg_of_mul_nonpos_right le a
        exact intermediate_value_univ x₀ x hf ⟨a.le, b⟩
      · have b : f x ≤ 0 := nonpos_of_mul_nonpos_right le a
        exact intermediate_value_univ x x₀ hf ⟨b, a.le⟩
    exact h y hy
  rcases lt_or_gt_of_ne (h x₀) with a | a
  · refine ⟨-1, Or.inr rfl, fun x => ?_⟩
    have := neg_of_mul_pos_right (same x) a.le
    linarith
  · refine ⟨1, Or.inl rfl, fun x => ?_⟩
    rw [one_mul]
    exact pos_of_mul_pos_right (same x) a.le

def householder (v : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ := 1 - (2 : ℝ) • vecMulVec v v

theorem householder_mul_self {v : Fin d → ℝ} (h : v ⬝ᵥ v = 1) :
    householder v * householder v = 1 := by
  have q : vecMulVec v v * vecMulVec v v = vecMulVec v v := by
    rw [vecMulVec_mul_vecMulVec, h, one_smul]
  unfold householder
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, q]
  module

theorem det_householder_ne_zero {v : Fin d → ℝ} (h : v ⬝ᵥ v = 1) : (householder v).det ≠ 0 := by
  intro z
  have := congrArg Matrix.det (householder_mul_self h)
  rw [det_mul, z, zero_mul, det_one] at this
  exact zero_ne_one this

theorem continuous_householder {Y : Type*} [TopologicalSpace Y] {v : Y → Fin d → ℝ}
    (hv : Continuous v) : Continuous fun y => householder (v y) :=
  continuous_const.sub ((hv.matrix_vecMulVec hv).const_smul (2 : ℝ))

theorem matrixHomotopic_householder {v w : X → Fin d → ℝ} (H : I × X → Fin d → ℝ)
    (hc : Continuous H) (h0 : ∀ x, H (0, x) = v x) (h1 : ∀ x, H (1, x) = w x)
    (unit : ∀ p, H p ⬝ᵥ H p = 1) :
    MatrixHomotopic (fun x => householder (v x)) fun x => householder (w x) :=
  ⟨fun p => householder (H p), continuous_householder hc,
    fun x => congrArg householder (h0 x), fun x => congrArg householder (h1 x),
    fun p => det_householder_ne_zero (unit p)⟩

def stabMatrix (M : Matrix (Fin d) (Fin d) ℝ) (j : ℕ) : Matrix (Fin (d + j)) (Fin (d + j)) ℝ :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks M 0 0 1)

theorem stabMatrix_mul (M N : Matrix (Fin d) (Fin d) ℝ) (j : ℕ) :
    stabMatrix (M * N) j = stabMatrix M j * stabMatrix N j := by
  unfold stabMatrix
  rw [reindex_apply, reindex_apply, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
  simp

theorem det_stabMatrix (M : Matrix (Fin d) (Fin d) ℝ) (j : ℕ) : (stabMatrix M j).det = M.det := by
  unfold stabMatrix
  rw [det_reindex_self, det_fromBlocks_zero₂₁, det_one, mul_one]

theorem stabMatrix_mulVec (M : Matrix (Fin d) (Fin d) ℝ) (j : ℕ) (z : Fin (d + j) → ℝ) :
    stabMatrix M j *ᵥ z = Fin.append (M *ᵥ fun a => z (Fin.castAdd j a))
      fun b => z (Fin.natAdd d b) := by
  funext i
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
  have e : stabMatrix M j *ᵥ z = (fromBlocks M 0 0 1 *ᵥ (z ∘ finSumFinEquiv)) ∘
      finSumFinEquiv.symm := by
    unfold stabMatrix
    rw [reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm]
  rw [e, Function.comp_apply, Equiv.symm_apply_apply, fromBlocks_mulVec]
  rcases x with a | b
  · rw [finSumFinEquiv_apply_left, Fin.append_left]
    change (M *ᵥ fun a => z (Fin.castAdd j a)) a + (0 *ᵥ fun b => z (Fin.natAdd d b)) a = _
    rw [zero_mulVec]
    exact add_zero _
  · rw [finSumFinEquiv_apply_right, Fin.append_right]
    change (0 *ᵥ fun a => z (Fin.castAdd j a)) b + (1 *ᵥ fun b => z (Fin.natAdd d b)) b = _
    rw [zero_mulVec, one_mulVec]
    exact zero_add _

theorem continuous_stabMatrix {Y : Type*} [TopologicalSpace Y] {M : Y → Matrix (Fin d) (Fin d) ℝ}
    (h : Continuous M) (j : ℕ) : Continuous fun y => stabMatrix (M y) j :=
  (h.matrix_fromBlocks continuous_const continuous_const continuous_const).matrix_reindex _ _

theorem IsMatrixFamily.stab {M : X → Matrix (Fin d) (Fin d) ℝ} (h : IsMatrixFamily M) (j : ℕ) :
    IsMatrixFamily fun x => stabMatrix (M x) j :=
  ⟨continuous_stabMatrix h.1 j, fun x => by
    rw [det_stabMatrix]
    exact h.2 x⟩

theorem MatrixHomotopic.stab {M N : X → Matrix (Fin d) (Fin d) ℝ} (h : MatrixHomotopic M N)
    (j : ℕ) : MatrixHomotopic (fun x => stabMatrix (M x) j) fun x => stabMatrix (N x) j := by
  obtain ⟨H, hc, h0, h1, hd⟩ := h
  exact ⟨fun p => stabMatrix (H p) j, continuous_stabMatrix hc j,
    fun x => congrArg (stabMatrix · j) (h0 x), fun x => congrArg (stabMatrix · j) (h1 x),
    fun p => by
      rw [det_stabMatrix]
      exact hd p⟩

def castMatrix (h : d' = d) (M : Matrix (Fin d') (Fin d') ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  reindex (finCongr h) (finCongr h) M

theorem MatrixHomotopic.cast {M N : X → Matrix (Fin d') (Fin d') ℝ} (h : MatrixHomotopic M N)
    (e : d' = d) : MatrixHomotopic (fun x => castMatrix e (M x)) fun x => castMatrix e (N x) := by
  subst e
  exact h

def blockDiag (m K : ℕ) (g : Matrix (Fin K) (Fin K) ℝ) : Matrix (Fin (m + K)) (Fin (m + K)) ℝ :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks 1 0 0 g)

theorem blockDiag_mulVec (m K : ℕ) (g : Matrix (Fin K) (Fin K) ℝ) (z : Fin (m + K) → ℝ) :
    blockDiag m K g *ᵥ z = Fin.append (fun a => z (Fin.castAdd K a))
      (g *ᵥ fun b => z (Fin.natAdd m b)) := by
  funext i
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
  have e : blockDiag m K g *ᵥ z = (fromBlocks 1 0 0 g *ᵥ (z ∘ finSumFinEquiv)) ∘
      finSumFinEquiv.symm := by
    unfold blockDiag
    rw [reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm]
  rw [e, Function.comp_apply, Equiv.symm_apply_apply, fromBlocks_mulVec]
  rcases x with a | b
  · rw [finSumFinEquiv_apply_left, Fin.append_left]
    change (1 *ᵥ fun a => z (Fin.castAdd K a)) a + (0 *ᵥ fun b => z (Fin.natAdd m b)) a = _
    rw [zero_mulVec, one_mulVec]
    exact add_zero _
  · rw [finSumFinEquiv_apply_right, Fin.append_right]
    change (0 *ᵥ fun a => z (Fin.castAdd K a)) b + (g *ᵥ fun b => z (Fin.natAdd m b)) b = _
    rw [zero_mulVec]
    exact zero_add _

theorem continuous_blockDiag {Y : Type*} [TopologicalSpace Y] {m K : ℕ}
    {g : Y → Matrix (Fin K) (Fin K) ℝ} (h : Continuous g) :
    Continuous fun y => blockDiag m K (g y) :=
  (continuous_const.matrix_fromBlocks continuous_const continuous_const h).matrix_reindex _ _

theorem det_blockDiag (m K : ℕ) (g : Matrix (Fin K) (Fin K) ℝ) : (blockDiag m K g).det = g.det := by
  unfold blockDiag
  rw [det_reindex_self, det_fromBlocks_zero₂₁, det_one, one_mul]

def MatrixEquivalent (M N : X → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ C₁ C₂ : Matrix (Fin d) (Fin d) ℝ, C₁.det ≠ 0 ∧ C₂.det ≠ 0 ∧
    MatrixHomotopic M fun x => C₁ * N x * C₂

theorem MatrixHomotopic.equivalent {M N : X → Matrix (Fin d) (Fin d) ℝ} (h : MatrixHomotopic M N) :
    MatrixEquivalent M N := by
  refine ⟨1, 1, by simp, by simp, ?_⟩
  simpa using h

theorem MatrixEquivalent.trans {M N P : X → Matrix (Fin d) (Fin d) ℝ} (h : MatrixEquivalent M N)
    (h' : MatrixEquivalent N P) : MatrixEquivalent M P := by
  obtain ⟨C₁, C₂, h1, h2, H⟩ := h
  obtain ⟨E₁, E₂, e1, e2, H'⟩ := h'
  refine ⟨C₁ * E₁, E₂ * C₂, by
    rw [det_mul]
    exact mul_ne_zero h1 e1, by
    rw [det_mul]
    exact mul_ne_zero e2 h2, ?_⟩
  refine H.trans ?_
  have := ((MatrixHomotopic.refl (isMatrixFamily_const (X := X) h1)).mul H').mul
    (MatrixHomotopic.refl (isMatrixFamily_const (X := X) h2))
  simpa only [Matrix.mul_assoc] using this

theorem MatrixEquivalent.stab {M N : X → Matrix (Fin d) (Fin d) ℝ} (h : MatrixEquivalent M N)
    (j : ℕ) : MatrixEquivalent (fun x => stabMatrix (M x) j) fun x => stabMatrix (N x) j := by
  obtain ⟨C₁, C₂, h1, h2, H⟩ := h
  refine ⟨stabMatrix C₁ j, stabMatrix C₂ j, by rwa [det_stabMatrix], by rwa [det_stabMatrix], ?_⟩
  simpa only [stabMatrix_mul] using H.stab j

theorem MatrixEquivalent.cast {M N : X → Matrix (Fin d') (Fin d') ℝ} (h : MatrixEquivalent M N)
    (e : d' = d) : MatrixEquivalent (fun x => castMatrix e (M x)) fun x => castMatrix e (N x) := by
  subst e
  exact h

end Matrices

end Novikov.HomotopySphere.EvenSurgery.Closing
