module

public import Novikov.SerreClass.Sphere.Exact
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

noncomputable section

open Set ContinuousMap Matrix
open scoped Topology Topology.Homotopy unitInterval

namespace Novikov.Serre

abbrev SO (n : ℕ) := Matrix.specialOrthogonalGroup (Fin n) ℝ

abbrev UnitSphere (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

section Reflection

variable {m : Type*} [Fintype m] [DecidableEq m]

def reflectionMatrix (v : m → ℝ) : Matrix m m ℝ := 1 - (2 / (v ⬝ᵥ v)) • vecMulVec v v

theorem reflectionMatrix_mulVec (v w : m → ℝ) :
    reflectionMatrix v *ᵥ w = w - (2 / (v ⬝ᵥ v) * (v ⬝ᵥ w)) • v := by
  rw [reflectionMatrix, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, mul_smul,
    op_smul_eq_smul]

theorem transpose_reflectionMatrix (v : m → ℝ) : (reflectionMatrix v)ᵀ = reflectionMatrix v := by
  rw [reflectionMatrix, transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]

theorem reflectionMatrix_mul_self {v : m → ℝ} (h : v ⬝ᵥ v ≠ 0) :
    reflectionMatrix v * reflectionMatrix v = 1 := by
  have e : vecMulVec v v * vecMulVec v v = (v ⬝ᵥ v) • vecMulVec v v := by
    rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]
  simp only [reflectionMatrix, sub_mul, mul_sub, one_mul, mul_one, smul_mul_smul_comm, e,
    smul_smul]
  have c : 2 / (v ⬝ᵥ v) * (2 / (v ⬝ᵥ v)) * (v ⬝ᵥ v) = 2 / (v ⬝ᵥ v) + 2 / (v ⬝ᵥ v) := by
    field_simp
    ring
  rw [c, add_smul]
  abel

theorem det_reflectionMatrix {v : m → ℝ} (h : v ⬝ᵥ v ≠ 0) : (reflectionMatrix v).det = -1 := by
  have e : reflectionMatrix v = 1 + replicateCol Unit (-(2 / (v ⬝ᵥ v)) • v) *
      replicateRow Unit v := by
    rw [reflectionMatrix, ← vecMulVec_eq, smul_vecMulVec, neg_smul, sub_eq_add_neg]
  rw [e, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul, neg_mul,
    div_mul_cancel₀ _ h]
  norm_num

def rotationMatrix (a b : m → ℝ) : Matrix m m ℝ := reflectionMatrix (a + b) * reflectionMatrix a

theorem rotationMatrix_self {a : m → ℝ} (ha : a ⬝ᵥ a = 1) : rotationMatrix a a = 1 := by
  have e : reflectionMatrix (a + a) = reflectionMatrix a := by
    have h4 : (a + a) ⬝ᵥ (a + a) = 4 := by
      rw [add_dotProduct, dotProduct_add, ha]
      norm_num
    have hv : vecMulVec (a + a) (a + a) = (4 : ℝ) • vecMulVec a a := by
      ext i j
      simp [vecMulVec_apply]
      ring
    rw [reflectionMatrix, reflectionMatrix, h4, ha, hv, smul_smul]
    norm_num
  rw [rotationMatrix, e]
  exact reflectionMatrix_mul_self (by rw [ha]; exact one_ne_zero)

variable {a b : m → ℝ}

theorem rotationMatrix_mulVec (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1)
    (h : (a + b) ⬝ᵥ (a + b) ≠ 0) : rotationMatrix a b *ᵥ a = b := by
  have e1 : reflectionMatrix a *ᵥ a = -a := by
    rw [reflectionMatrix_mulVec, ha]
    norm_num
    module
  have e2 : (a + b) ⬝ᵥ (a + b) = 2 * (1 + a ⬝ᵥ b) := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, ha, hb, dotProduct_comm b a]
    ring
  have e3 : (a + b) ⬝ᵥ (-a) = -(1 + a ⬝ᵥ b) := by
    rw [dotProduct_neg, add_dotProduct, ha, dotProduct_comm b a]
  have c : 2 / ((a + b) ⬝ᵥ (a + b)) * ((a + b) ⬝ᵥ (-a)) = -1 := by
    rw [e3, div_mul_eq_mul_div, div_eq_iff h, e2]
    ring
  rw [rotationMatrix, ← mulVec_mulVec, e1, reflectionMatrix_mulVec, c]
  module

theorem rotationMatrix_mul_transpose (ha : a ⬝ᵥ a = 1) (h : (a + b) ⬝ᵥ (a + b) ≠ 0) :
    rotationMatrix a b * (rotationMatrix a b)ᵀ = 1 := by
  have ha' : a ⬝ᵥ a ≠ 0 := by rw [ha]; exact one_ne_zero
  rw [rotationMatrix, transpose_mul, transpose_reflectionMatrix, transpose_reflectionMatrix,
    Matrix.mul_assoc, ← Matrix.mul_assoc (reflectionMatrix a), reflectionMatrix_mul_self ha',
    Matrix.one_mul, reflectionMatrix_mul_self h]

theorem det_rotationMatrix (ha : a ⬝ᵥ a = 1) (h : (a + b) ⬝ᵥ (a + b) ≠ 0) :
    (rotationMatrix a b).det = 1 := by
  have ha' : a ⬝ᵥ a ≠ 0 := by rw [ha]; exact one_ne_zero
  rw [rotationMatrix, det_mul, det_reflectionMatrix h, det_reflectionMatrix ha']
  norm_num

theorem rotationMatrix_mem (ha : a ⬝ᵥ a = 1) (h : (a + b) ⬝ᵥ (a + b) ≠ 0) :
    rotationMatrix a b ∈ specialOrthogonalGroup m ℝ :=
  mem_specialOrthogonalGroup_iff.mpr
    ⟨(mem_orthogonalGroup_iff m ℝ).mpr (rotationMatrix_mul_transpose ha h),
      det_rotationMatrix ha h⟩

theorem continuous_reflectionMatrix {Z : Type*} [TopologicalSpace Z] {v : Z → m → ℝ}
    (hv : Continuous v) (h : ∀ z, v z ⬝ᵥ v z ≠ 0) :
    Continuous fun z => reflectionMatrix (v z) := by
  exact continuous_const.sub
    ((continuous_const.div (hv.dotProduct hv) h).smul (hv.matrix_vecMulVec hv))

end Reflection

section Evaluation

variable {n : ℕ}

def sphereCoord (v : UnitSphere n) : Fin (n + 1) → ℝ := fun i => v.1 i

theorem continuous_sphereCoord : Continuous (sphereCoord (n := n)) :=
  continuous_pi fun i => (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val

theorem sphereCoord_dotProduct (v : UnitSphere n) : sphereCoord v ⬝ᵥ sphereCoord v = 1 := by
  have h : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have h2 := EuclideanSpace.norm_sq_eq v.1
  rw [h, one_pow] at h2
  refine Eq.trans ?_ h2.symm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs, pow_two]
  rfl

theorem sphereCoord_injective : Function.Injective (sphereCoord (n := n)) := fun _ _ h =>
  Subtype.ext (PiLp.ext fun i => congrFun h i)

theorem sphereCoord_add_dotProduct_ne {v w : UnitSphere n} (h : dist v w < 1) :
    (sphereCoord v + sphereCoord w) ⬝ᵥ (sphereCoord v + sphereCoord w) ≠ 0 := by
  intro h0
  have e : sphereCoord v + sphereCoord w = 0 := dotProduct_self_eq_zero.mp h0
  have e' : w.1 = -v.1 := PiLp.ext fun i => by
    have := congrFun e i
    change v.1 i + w.1 i = 0 at this
    change w.1 i = -(v.1 i)
    linarith
  have hv : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  rw [Subtype.dist_eq, e', dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ v.1, norm_smul, hv] at h
  norm_num at h

theorem column_norm (g : SO (n + 1)) :
    ‖WithLp.toLp 2 ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ Pi.single (Fin.last n) 1)‖
      = 1 := by
  have hg : (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)ᵀ * g = 1 :=
    (mem_orthogonalGroup_iff' (Fin (n + 1)) ℝ).mp (mem_specialOrthogonalGroup_iff.mp g.2).1
  have h2 := EuclideanSpace.norm_sq_eq
    (WithLp.toLp 2 ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ Pi.single (Fin.last n) 1))
  have h3 := congrFun₂ hg (Fin.last n) (Fin.last n)
  rw [mul_apply, one_apply_eq] at h3
  have h4 : ‖WithLp.toLp 2
      ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ Pi.single (Fin.last n) 1)‖ ^ 2 = 1 := by
    rw [h2]
    refine Eq.trans ?_ h3
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs, pow_two, mulVec_single_one]
    rfl
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h4

def lastColumn (n : ℕ) : C(SO (n + 1), UnitSphere n) :=
  ⟨fun g => ⟨WithLp.toLp 2 ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ
      Pi.single (Fin.last n) 1), mem_sphere_zero_iff_norm.mpr (column_norm g)⟩,
    ((PiLp.continuous_toLp 2 _).comp
      (continuous_subtype_val.matrix_mulVec continuous_const)).subtype_mk _⟩

theorem sphereCoord_lastColumn (g : SO (n + 1)) :
    sphereCoord (lastColumn n g) =
      (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ Pi.single (Fin.last n) 1 :=
  rfl

theorem exists_rotationLift {m : ℕ} (H : C((Fin m → I) × I, UnitSphere n)) :
    ∃ P : C((Fin m → I) × I, SO (n + 1)), (∀ x, P (x, 0) = 1) ∧
      ∀ z, (P z : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ sphereCoord (H (z.1, 0)) =
        sphereCoord (H z) := by
  obtain ⟨δ, δ0, hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous H.continuous) 1 one_pos
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt δ0
  let τ : ℕ → I := fun k => projIcc 0 1 zero_le_one ((k : ℝ) / (N + 1))
  let c : ℕ → (Fin m → I) × I → (Fin (n + 1) → ℝ) :=
    fun k z => sphereCoord (H (z.1, min z.2 (τ k)))
  have hc : ∀ k, Continuous (c k) := fun k => continuous_sphereCoord.comp
    (H.continuous.comp (continuous_fst.prodMk (continuous_snd.min continuous_const)))
  have unit : ∀ k z, c k z ⬝ᵥ c k z = 1 := fun k z => sphereCoord_dotProduct _
  have near : ∀ k z, (c k z + c (k + 1) z) ⬝ᵥ (c k z + c (k + 1) z) ≠ 0 := by
    intro k z
    refine sphereCoord_add_dotProduct_ne (hδ ?_)
    have step : dist (τ k) (τ (k + 1)) ≤ 1 / (N + 1) := by
      refine (LipschitzWith.projIcc zero_le_one).dist_le_mul _ _ |>.trans ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Nat.cast_add_one, add_div,
        sub_add_cancel_left, abs_neg, abs_of_nonneg (by positivity)]
    have step' : dist (min z.2 (τ k)) (min z.2 (τ (k + 1))) ≤ 1 / (N + 1) := by
      refine le_trans ?_ step
      change |((min z.2 (τ k) : I) : ℝ) - (min z.2 (τ (k + 1)) : I)| ≤ |(τ k : ℝ) - τ (k + 1)|
      have := abs_min_sub_min_le_max (z.2 : ℝ) (τ k : ℝ) z.2 (τ (k + 1) : ℝ)
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at this
      exact this
    refine lt_of_le_of_lt ?_ hN
    rw [Prod.dist_eq, dist_self, max_le_iff]
    exact ⟨by positivity, step'⟩
  let F : ℕ → (Fin m → I) × I → SO (n + 1) := fun k z =>
    ⟨rotationMatrix (c k z) (c (k + 1) z), rotationMatrix_mem (unit k z) (near k z)⟩
  have hF : ∀ k, Continuous (F k) := by
    intro k
    refine Continuous.subtype_mk ?_ _
    have ne : ∀ z, c k z ⬝ᵥ c k z ≠ 0 := fun z => by rw [unit]; exact one_ne_zero
    exact (continuous_reflectionMatrix ((hc k).add (hc (k + 1))) (near k)).matrix_mul
      (continuous_reflectionMatrix (hc k) ne)
  let P : ℕ → (Fin m → I) × I → SO (n + 1) :=
    fun K z => Nat.rec (motive := fun _ => SO (n + 1)) 1 (fun k Q => F k z * Q) K
  have hP : ∀ K, Continuous (P K) := by
    intro K
    induction K with
    | zero => exact continuous_const
    | succ k ih => exact (hF k).mul ih
  have τ0 : τ 0 = 0 := by
    simp [τ, projIcc_left]
  have τN : τ (N + 1) = 1 := by
    have : ((N + 1 : ℕ) : ℝ) / (N + 1) = 1 := by
      rw [Nat.cast_add_one, div_self (by positivity)]
    simp only [τ, this]
    exact projIcc_right _
  have move : ∀ K z, (P K z : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ c 0 z = c K z := by
    intro K z
    induction K with
    | zero => exact one_mulVec _
    | succ k ih =>
      change (rotationMatrix (c k z) (c (k + 1) z) * (P k z : Matrix _ _ ℝ)) *ᵥ c 0 z = _
      rw [← mulVec_mulVec, ih]
      exact rotationMatrix_mulVec (unit k z) (unit (k + 1) z) (near k z)
  have start : ∀ K x, P K (x, 0) = 1 := by
    intro K x
    induction K with
    | zero => rfl
    | succ k ih =>
      change F k (x, 0) * P k (x, 0) = 1
      rw [ih, mul_one]
      refine Subtype.ext ?_
      have e : c (k + 1) (x, 0) = c k (x, 0) := by
        have z : ∀ t : I, min 0 t = 0 := fun t => min_eq_left t.2.1
        simp only [c, z]
      change rotationMatrix (c k (x, 0)) (c (k + 1) (x, 0)) = 1
      rw [e]
      exact rotationMatrix_self (unit _ _)
  refine ⟨⟨P (N + 1), hP (N + 1)⟩, fun x => start (N + 1) x, fun z => ?_⟩
  have e0 : c 0 z = sphereCoord (H (z.1, 0)) := by
    have m0 : min z.2 0 = 0 := min_eq_right z.2.2.1
    simp only [c, τ0, m0]
  have eN : c (N + 1) z = sphereCoord (H z) := by
    have m1 : min z.2 1 = z.2 := min_eq_left z.2.2.2
    simp only [c, τN, m1]
  rw [← e0, ← eN]
  convert move (N + 1) z

theorem isSerreFibration_lastColumn (n : ℕ) : IsSerreFibration (lastColumn n) := by
  intro m g H hH
  obtain ⟨P, P0, hP⟩ := exists_rotationLift H
  refine ⟨⟨fun z => P z * g z.1, P.continuous.mul (g.continuous.comp continuous_fst)⟩,
    fun z => ?_, fun x => ?_⟩
  · refine sphereCoord_injective ?_
    rw [sphereCoord_lastColumn]
    change (((P z : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) *
      (g z.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) *ᵥ Pi.single (Fin.last n) 1 = _
    rw [← mulVec_mulVec, ← sphereCoord_lastColumn, ← hH z.1]
    exact hP z
  · change P (x, 0) * g x = g x
    rw [P0, one_mul]

end Evaluation

section Stabilizer

variable {n : ℕ}

def blockMatrix (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  of fun i j => Fin.lastCases (motive := fun _ => ℝ)
    (Fin.lastCases (motive := fun _ => ℝ) 1 (fun _ => 0) j)
    (fun i' => Fin.lastCases (motive := fun _ => ℝ) 0 (fun j' => A i' j') j) i

@[simp]
theorem blockMatrix_last_last (A : Matrix (Fin n) (Fin n) ℝ) :
    blockMatrix A (Fin.last n) (Fin.last n) = 1 := by
  simp [blockMatrix]

@[simp]
theorem blockMatrix_last_castSucc (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    blockMatrix A (Fin.last n) j.castSucc = 0 := by
  simp [blockMatrix]

@[simp]
theorem blockMatrix_castSucc_last (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    blockMatrix A i.castSucc (Fin.last n) = 0 := by
  simp [blockMatrix]

@[simp]
theorem blockMatrix_castSucc_castSucc (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    blockMatrix A i.castSucc j.castSucc = A i j := by
  simp [blockMatrix]

theorem det_of_last_row (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (h0 : ∀ j : Fin n, M (Fin.last n) j.castSucc = 0) (h1 : M (Fin.last n) (Fin.last n) = 1) :
    M.det = (M.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [det_succ_row M (Fin.last n), Fin.sum_univ_castSucc]
  simp only [h0, h1, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, mul_one,
    Fin.succAbove_last, Fin.val_last]
  rw [Even.neg_one_pow ⟨n, rfl⟩, one_mul]

theorem blockMatrix_mem {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ specialOrthogonalGroup (Fin n) ℝ) :
    blockMatrix A ∈ specialOrthogonalGroup (Fin (n + 1)) ℝ := by
  obtain ⟨ho, hd⟩ := mem_specialOrthogonalGroup_iff.mp hA
  have ho' := (mem_orthogonalGroup_iff (Fin n) ℝ).mp ho
  refine mem_specialOrthogonalGroup_iff.mpr ⟨(mem_orthogonalGroup_iff _ ℝ).mpr ?_, ?_⟩
  · ext i j
    rw [mul_apply, Fin.sum_univ_castSucc]
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp [transpose_apply, one_apply]
      | cast j => simp [transpose_apply, one_apply, (Fin.castSucc_lt_last j).ne']
    | cast i =>
      induction j using Fin.lastCases with
      | last => simp [transpose_apply, one_apply, (Fin.castSucc_lt_last i).ne]
      | cast j =>
        have h := congrFun₂ ho' i j
        rw [mul_apply] at h
        simp only [transpose_apply] at h
        simp [transpose_apply, h, one_apply, Fin.castSucc_inj]
  · rw [det_of_last_row _ (blockMatrix_last_castSucc A) (blockMatrix_last_last A)]
    have e : (blockMatrix A).submatrix Fin.castSucc Fin.castSucc = A := by
      ext i j
      simp
    rw [e, hd]

def blockInclusion (n : ℕ) : C(SO n, SO (n + 1)) :=
  ⟨fun A => ⟨blockMatrix A.1, blockMatrix_mem A.2⟩, by
    refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simpa using continuous_const
      | cast j => simpa using continuous_const
    | cast i =>
      induction j using Fin.lastCases with
      | last => simpa using continuous_const
      | cast j => simpa using continuous_subtype_val.matrix_elem i j⟩

theorem blockInclusion_one : blockInclusion n 1 = 1 := by
  refine Subtype.ext ?_
  change blockMatrix (1 : Matrix (Fin n) (Fin n) ℝ) = 1
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simp [one_apply, (Fin.castSucc_lt_last j).ne']
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp [one_apply, (Fin.castSucc_lt_last i).ne]
    | cast j => simp [one_apply, Fin.castSucc_inj]

theorem stabilizer_entries {g : SO (n + 1)} (h : lastColumn n g = lastColumn n 1) :
    (∀ i, (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i (Fin.last n) =
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i (Fin.last n)) ∧
    ∀ j, (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (Fin.last n) j =
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (Fin.last n) j := by
  have h' := congrArg sphereCoord h
  rw [sphereCoord_lastColumn, sphereCoord_lastColumn] at h'
  change _ = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ _ at h'
  have hg : (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)ᵀ * g = 1 :=
    (mem_orthogonalGroup_iff' (Fin (n + 1)) ℝ).mp (mem_specialOrthogonalGroup_iff.mp g.2).1
  have ht : (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)ᵀ *ᵥ Pi.single (Fin.last n) 1 =
      Pi.single (Fin.last n) 1 := by
    rw [one_mulVec] at h'
    conv_lhs => rw [← h']
    rw [mulVec_mulVec, hg, one_mulVec]
  rw [one_mulVec] at h'
  constructor
  · intro i
    have := congrFun h' i
    rw [mulVec_single_one] at this
    rw [one_apply]
    rwa [Pi.single_apply] at this
  · intro j
    have := congrFun ht j
    rw [mulVec_single_one] at this
    rw [one_apply]
    rw [Pi.single_apply] at this
    simpa only [col_apply, transpose_apply, eq_comm] using this

theorem blockMatrix_submatrix {g : SO (n + 1)} (h : lastColumn n g = lastColumn n 1) :
    blockMatrix ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).submatrix Fin.castSucc Fin.castSucc)
      = g := by
  obtain ⟨hc, hr⟩ := stabilizer_entries h
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp [hr]
    | cast j => simp [hr, one_apply, (Fin.castSucc_lt_last j).ne']
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp [hc, one_apply, (Fin.castSucc_lt_last i).ne]
    | cast j => simp

theorem submatrix_mem {g : SO (n + 1)} (h : lastColumn n g = lastColumn n 1) :
    (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).submatrix Fin.castSucc Fin.castSucc ∈
      specialOrthogonalGroup (Fin n) ℝ := by
  obtain ⟨hc, hr⟩ := stabilizer_entries h
  obtain ⟨ho, hd⟩ := mem_specialOrthogonalGroup_iff.mp g.2
  have ho' := (mem_orthogonalGroup_iff (Fin (n + 1)) ℝ).mp ho
  refine mem_specialOrthogonalGroup_iff.mpr ⟨(mem_orthogonalGroup_iff _ ℝ).mpr ?_, ?_⟩
  · ext i j
    have h2 := congrFun₂ ho' i.castSucc j.castSucc
    rw [mul_apply, Fin.sum_univ_castSucc] at h2
    simp only [transpose_apply, hc, one_apply, (Fin.castSucc_lt_last i).ne, ite_false,
      zero_mul, add_zero, Fin.castSucc_inj] at h2
    simpa only [mul_apply, transpose_apply, submatrix_apply, one_apply] using h2
  · rw [← det_of_last_row _ (fun j => by rw [hr, one_apply, ite_eq_right]
                                         exact (Fin.castSucc_lt_last j).ne')
      (by rw [hr, one_apply_eq]), hd]

def stabilizerRetraction (n : ℕ) : C(Fibre (lastColumn n) 1, SO n) :=
  ⟨fun g => ⟨_, submatrix_mem g.2⟩,
    (continuous_subtype_val.comp continuous_subtype_val).matrix_submatrix _ _ |>.subtype_mk _⟩

end Stabilizer

end Novikov.Serre
