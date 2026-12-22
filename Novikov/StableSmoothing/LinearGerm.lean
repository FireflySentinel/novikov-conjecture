module

public import Novikov.StableSmoothing.GermNormalForm
public import Novikov.StableSmoothing.GermMap

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped Simplicial unitInterval RealInnerProductSpace

namespace Novikov.StableSmoothing

variable {D : ℕ} {B C : Type} [TopologicalSpace B] [TopologicalSpace C]

def IsInvertibleField (A : C(B,SquareMatrix D)) : Prop := ∀ p, (Matrix.of (A p)).det ≠ 0

def mulField (A A' : C(B,SquareMatrix D)) : C(B,SquareMatrix D) :=
  ⟨fun p => Matrix.of.symm (Matrix.of (A p) * Matrix.of (A' p)),
    Continuous.matrix_mul (A := fun p => Matrix.of (A p)) (B := fun p => Matrix.of (A' p))
      A.continuous A'.continuous⟩

theorem IsInvertibleField.mul {A A' : C(B,SquareMatrix D)} (h : IsInvertibleField A)
    (h' : IsInvertibleField A') : IsInvertibleField (mulField A A') := fun p => by
  change (Matrix.of (A p) * Matrix.of (A' p)).det ≠ 0
  rw [det_mul]
  exact mul_ne_zero (h p) (h' p)

theorem IsInvertibleField.comp {A : C(B,SquareMatrix D)} (h : IsInvertibleField A) (f : C(C,B)) :
    IsInvertibleField (A.comp f) := fun p => h (f p)

theorem det_ne_zero_of_mem_orthogonalGroup {M : Matrix (Fin D) (Fin D) ℝ}
    (h : M ∈ Matrix.orthogonalGroup (Fin D) ℝ) : M.det ≠ 0 := fun h0 => by
  have h1 := congrArg det ((Matrix.mem_orthogonalGroup_iff (Fin D) ℝ).mp h)
  rw [det_mul,h0,zero_mul,det_one] at h1
  exact zero_ne_one h1

def linearHomeomorph (A : C(B,SquareMatrix D)) (hA : IsInvertibleField A) :
    (B × (Fin D → ℝ)) ≃ₜ (B × (Fin D → ℝ)) where
  toFun z := (z.1,Matrix.of (A z.1) *ᵥ z.2)
  invFun z := (z.1,(Matrix.of (A z.1))⁻¹ *ᵥ z.2)
  left_inv z := Prod.ext rfl (by
    change (Matrix.of (A z.1))⁻¹ *ᵥ (Matrix.of (A z.1) *ᵥ z.2) = z.2
    rw [mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hA _)),one_mulVec])
  right_inv z := Prod.ext rfl (by
    change Matrix.of (A z.1) *ᵥ ((Matrix.of (A z.1))⁻¹ *ᵥ z.2) = z.2
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hA _)),one_mulVec])
  continuous_toFun := by
    have h : Continuous fun z : B × (Fin D → ℝ) => Matrix.of (A z.1) := A.continuous.comp continuous_fst
    exact continuous_fst.prodMk (h.matrix_mulVec continuous_snd)
  continuous_invFun := by
    have h : Continuous fun p : B => Matrix.of (A p) := A.continuous
    have hi : Continuous fun p : B => (Matrix.of (A p))⁻¹ := by
      have e : (fun p : B => (Matrix.of (A p))⁻¹) =
          fun p => (Matrix.of (A p)).det⁻¹ • (Matrix.of (A p)).adjugate := by
        funext p
        rw [inv_def,Ring.inverse_eq_inv']
      rw [e]
      exact (h.matrix_det.inv₀ hA).smul h.matrix_adjugate
    exact continuous_fst.prodMk ((hi.comp continuous_fst).matrix_mulVec continuous_snd)

def linGerm (A : C(B,SquareMatrix D)) (hA : IsInvertibleField A) : FiberGerm B (Fin D → ℝ) :=
  FiberGerm.mk ⟨(linearHomeomorph A hA).toOpenPartialHomeomorph,fun _ => mem_univ _,
    fun b => Prod.ext rfl (mulVec_zero (Matrix.of (A b))),fun _ _ => rfl⟩

theorem represents_linGerm (A : C(B,SquareMatrix D)) (hA : IsInvertibleField A) :
    Represents (linGerm A hA) fun z => Matrix.of (A z.1) *ᵥ z.2 :=
  ⟨_,rfl,fun _ => Eventually.of_forall fun _ => rfl⟩

theorem linGerm_mul (A A' : C(B,SquareMatrix D)) (hA : IsInvertibleField A)
    (hA' : IsInvertibleField A') :
    linGerm A hA * linGerm A' hA' = linGerm (mulField A A') (hA.mul hA') :=
  ((represents_linGerm A hA).mul (represents_linGerm A' hA')).congr
    (represents_linGerm _ _) fun _ => Eventually.of_forall fun z =>
      mulVec_mulVec z.2 (Matrix.of (A z.1)) (Matrix.of (A' z.1))

theorem changeBase_linGerm (f : C(C,B)) (A : C(B,SquareMatrix D)) (hA : IsInvertibleField A) :
    FiberGerm.changeBase f (linGerm A hA) = linGerm (A.comp f) (hA.comp f) :=
  ((represents_linGerm A hA).changeBase f).congr (represents_linGerm _ _)
    fun _ => Eventually.of_forall fun _ => rfl

theorem linGerm_congr {A A' : C(B,SquareMatrix D)} (hA : IsInvertibleField A)
    (hA' : IsInvertibleField A') (h : ∀ p, A p = A' p) : linGerm A hA = linGerm A' hA' :=
  (represents_linGerm A hA).congr (represents_linGerm A' hA') fun _ =>
    Eventually.of_forall fun z => by rw [h]

theorem eq_of_linGerm_eq {A A' : C(B,SquareMatrix D)} {hA : IsInvertibleField A}
    {hA' : IsInvertibleField A'} (h : linGerm A hA = linGerm A' hA') (p : B) : A p = A' p := by
  have h1 := (represents_linGerm A hA).eventuallyEq (h ▸ represents_linGerm A' hA') p
  have h2 : ∀ᶠ u in 𝓝 (0 : Fin D → ℝ), Matrix.of (A p) *ᵥ u = Matrix.of (A' p) *ᵥ u :=
    ((continuous_const.prodMk continuous_id).tendsto' (0 : Fin D → ℝ) (p,0) rfl).eventually h1
  exact Matrix.of.injective (eq_of_mulVec_eventually h2)

theorem isInvertibleField_of_mem {A : C(B,SquareMatrix D)}
    (hA : ∀ p, Matrix.of (A p) ∈ Matrix.orthogonalGroup (Fin D) ℝ) : IsInvertibleField A :=
  fun p => det_ne_zero_of_mem_orthogonalGroup (hA p)

theorem matrixGerm_eq_linGerm (A : C(B,SquareMatrix D))
    (hA : ∀ p, Matrix.of (A p) ∈ Matrix.orthogonalGroup (Fin D) ℝ) :
    matrixGerm A hA = linGerm A (isInvertibleField_of_mem hA) :=
  Represents.congr (Ψ := fun z => Matrix.of (A z.1) *ᵥ z.2)
    ⟨_,rfl,fun _ => Eventually.of_forall fun _ => rfl⟩ (represents_linGerm _ _)
    fun _ => Eventually.of_forall fun _ => rfl

theorem linGerm_mem_orthGerms (A : C(B,SquareMatrix D)) (hA : IsInvertibleField A)
    (h : ∀ p, Matrix.of (A p) ∈ Matrix.orthogonalGroup (Fin D) ℝ) :
    linGerm A hA ∈ orthGerms B D :=
  (mem_orthGerms_iff_represents _).mpr
    ⟨⟨fun p => Matrix.of (A p),A.continuous⟩,h,represents_linGerm A hA⟩

def triangularPart (M : SquareMatrix D) : Matrix (Fin D) (Fin D) ℝ :=
  (Matrix.of (gramSchmidtMatrix M))ᵀ * Matrix.of M

theorem triangularPart_apply (M : SquareMatrix D) (i j : Fin D) :
    triangularPart M i j = ⟪InnerProductSpace.gramSchmidtNormed ℝ (columns M) i,columns M j⟫ := by
  rw [triangularPart,mul_apply,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [RCLike.inner_apply,conj_trivial,mul_comm]
  rfl

theorem blockTriangular_triangularPart (M : SquareMatrix D) :
    (triangularPart M).BlockTriangular id := fun i j h => by
  rw [triangularPart_apply,InnerProductSpace.gramSchmidtNormed,real_inner_smul_left,
    InnerProductSpace.gramSchmidt_inv_triangular ℝ (columns M) (show j < i from h),mul_zero]

theorem triangularPart_diag_pos {M : SquareMatrix D} (hM : (Matrix.of M).det ≠ 0) (i : Fin D) :
    0 < triangularPart M i i := by
  have h0 := InnerProductSpace.gramSchmidt_ne_zero (𝕜 := ℝ) i (linearIndependent_columns hM)
  have h : ⟪InnerProductSpace.gramSchmidt ℝ (columns M) i,columns M i⟫ =
      ⟪InnerProductSpace.gramSchmidt ℝ (columns M) i,
        InnerProductSpace.gramSchmidt ℝ (columns M) i⟫ := by
    conv_lhs => rw [InnerProductSpace.gramSchmidt_def'' ℝ (columns M) i]
    rw [inner_add_right,inner_sum,add_eq_left]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [real_inner_smul_right,InnerProductSpace.gramSchmidt_orthogonal ℝ (columns M)
      (Finset.mem_Iio.mp hj).ne',mul_zero]
  rw [triangularPart_apply,InnerProductSpace.gramSchmidtNormed,real_inner_smul_left,h]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr h0)) (real_inner_self_pos.mpr h0)

theorem det_triangularPart_ne_zero {M : SquareMatrix D} (hM : (Matrix.of M).det ≠ 0) :
    (triangularPart M).det ≠ 0 := by
  rw [det_of_isUpperTriangular (blockTriangular_triangularPart M)]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => (triangularPart_diag_pos hM i).ne'

def correction (s : ℝ) (M : SquareMatrix D) : SquareMatrix D :=
  Matrix.of.symm (((1-s) • triangularPart M + s • (1 : Matrix (Fin D) (Fin D) ℝ)) *
    (triangularPart M)⁻¹)

theorem det_correction_ne_zero {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) {M : SquareMatrix D}
    (hM : (Matrix.of M).det ≠ 0) : (Matrix.of (correction s M)).det ≠ 0 := by
  have hu : ((1-s) • triangularPart M + s • (1 : Matrix (Fin D) (Fin D) ℝ)).BlockTriangular id :=
    fun i j h => by
      rw [Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,blockTriangular_triangularPart M h,
        one_apply_ne (show j < i from h).ne',smul_zero,smul_zero,add_zero]
  change (_ * (triangularPart M)⁻¹).det ≠ 0
  rw [det_mul,det_of_isUpperTriangular hu,det_nonsing_inv,Ring.inverse_eq_inv']
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
    (inv_ne_zero (det_triangularPart_ne_zero hM))
  rw [Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,one_apply_eq,smul_eq_mul,smul_eq_mul,
    mul_one]
  have hp := triangularPart_diag_pos hM i
  rcases h1.lt_or_eq with h | h
  · exact (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) hp) h0).ne'
  · rw [h,sub_self,zero_mul,zero_add]
    exact one_ne_zero

theorem correction_zero {M : SquareMatrix D} (hM : (Matrix.of M).det ≠ 0) :
    Matrix.of (correction 0 M) = 1 := by
  change ((1-0 : ℝ) • triangularPart M + (0 : ℝ) • (1 : Matrix (Fin D) (Fin D) ℝ)) *
    (triangularPart M)⁻¹ = 1
  rw [sub_zero,one_smul,zero_smul,add_zero,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_triangularPart_ne_zero hM))]

theorem mul_correction_one {M : SquareMatrix D} (hM : (Matrix.of M).det ≠ 0) :
    Matrix.of M * Matrix.of (correction 1 M) = Matrix.of (gramSchmidtMatrix M) := by
  have hQ := (Matrix.mem_orthogonalGroup_iff (Fin D) ℝ).mp (gramSchmidtMatrix_mem hM)
  have h : Matrix.of (gramSchmidtMatrix M) * triangularPart M = Matrix.of M := by
    rw [triangularPart,← Matrix.mul_assoc]
    exact (congrArg (· * Matrix.of M) hQ).trans (Matrix.one_mul _)
  change Matrix.of M * (((1-1 : ℝ) • triangularPart M + (1 : ℝ) • (1 : Matrix (Fin D) (Fin D) ℝ)) *
    (triangularPart M)⁻¹) = _
  rw [sub_self,zero_smul,zero_add,one_smul,Matrix.one_mul]
  conv_lhs => rw [← h]
  rw [Matrix.mul_assoc,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_triangularPart_ne_zero hM)),Matrix.mul_one]

theorem correction_of_mem {s : ℝ} {M : SquareMatrix D}
    (h : Matrix.of M ∈ Matrix.orthogonalGroup (Fin D) ℝ) : Matrix.of (correction s M) = 1 := by
  have hR : triangularPart M = 1 := by
    rw [triangularPart,gramSchmidtMatrix_of_mem h]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin D) ℝ).mp h
  change ((1-s) • triangularPart M + s • (1 : Matrix (Fin D) (Fin D) ℝ)) * (triangularPart M)⁻¹ = 1
  rw [hR,inv_one,Matrix.mul_one,← add_smul,sub_add_cancel,one_smul]

theorem continuous_correction {Z : Type*} [TopologicalSpace Z] {s : Z → ℝ} {M : Z → SquareMatrix D}
    (hs : Continuous s) (hM : Continuous M) (h : ∀ z, (Matrix.of (M z)).det ≠ 0) :
    Continuous fun z => correction (s z) (M z) := by
  have hQ : Continuous fun z => gramSchmidtMatrix (M z) := continuous_iff_continuousAt.mpr fun z =>
    ContinuousAt.comp (g := gramSchmidtMatrix) (f := M)
      (contDiffAt_gramSchmidtMatrix (h z)).continuousAt hM.continuousAt
  have hR : Continuous fun z => triangularPart (M z) :=
    Continuous.matrix_mul (A := fun z => (Matrix.of (gramSchmidtMatrix (M z)))ᵀ)
      (B := fun z => Matrix.of (M z)) (Continuous.matrix_transpose hQ) hM
  have hRi : Continuous fun z => (triangularPart (M z))⁻¹ := by
    have e : (fun z => (triangularPart (M z))⁻¹) =
        fun z => (triangularPart (M z)).det⁻¹ • (triangularPart (M z)).adjugate := by
      funext z
      rw [inv_def,Ring.inverse_eq_inv']
    rw [e]
    exact (hR.matrix_det.inv₀ fun z => det_triangularPart_ne_zero (h z)).smul hR.matrix_adjugate
  exact Continuous.matrix_mul (((continuous_const.sub hs).smul hR).add
    (hs.smul continuous_const)) hRi

theorem topModOHomotopic_refl {d k : ℕ} (x : TopModOSphere d k) : TopModOHomotopic x x := by
  refine topModOHomotopic_of_family x x
    (FiberGerm.changeBase (⟨Prod.snd,continuous_snd⟩ : C(I × SimplexWeight ⦋k⦌,SimplexWeight ⦋k⦌))
      x.val) 1 1 (one_mem _) (one_mem _) ?_ ?_ fun i => ?_
  · rw [changeBase_changeBase,mul_one]
    exact DFunLike.congr_fun FiberGerm.changeBase_id x.val
  · rw [changeBase_changeBase,mul_one]
    exact DFunLike.congr_fun FiberGerm.changeBase_id x.val
  · have e : (⟨Prod.snd,continuous_snd⟩ : C(I × SimplexWeight ⦋k⦌,SimplexWeight ⦋k⦌)).comp
          (⟨fun z => (z.1,z.2.1),continuous_fst.prodMk
            (continuous_subtype_val.comp continuous_snd)⟩ :
            C(I × faceSet k i,I × SimplexWeight ⦋k⦌)) =
        (⟨Subtype.val,continuous_subtype_val⟩ : C(faceSet k i,SimplexWeight ⦋k⦌)).comp
          (⟨Prod.snd,continuous_snd⟩ : C(I × faceSet k i,faceSet k i)) := rfl
    rw [changeBase_changeBase,e,← changeBase_changeBase]
    exact changeBase_mem_orthGerms (⟨Prod.snd,continuous_snd⟩ : C(I × faceSet k i,faceSet k i))
      (sphere_face_mem_orthGerms x i)

def scaleDisk (k : ℕ) (r : ℝ) : C(DiskSpace k,DiskSpace k) := ⟨fun p => r • p,continuous_const_smul r⟩

def GermNormalForm.rescale {k : ℕ} (N : GermNormalForm k D) : GermNormalForm k D where
  germ := FiberGerm.changeBase (scaleDisk k 2) N.germ
  matrix p := N.matrix ((2:ℝ) • p)
  orthogonal p hp := N.orthogonal _ (by
    rw [norm_smul,Real.norm_two]
    linarith)
  smooth := N.smooth.comp (contDiff_const_smul (2:ℝ)).contDiffOn fun p (hp : 1/2 < ‖p‖) => by
    change 1/2 < ‖(2:ℝ) • p‖
    rw [norm_smul,Real.norm_two]
    linarith
  germ_eq := by
    have h (p : exteriorDisk k) : 1 ≤ ‖(2:ℝ) • p.1‖ := by
      have hp : 1 ≤ ‖p.1‖ := p.2
      rw [norm_smul,Real.norm_two]
      linarith
    let f : C(exteriorDisk k,exteriorDisk k) := ⟨fun p => ⟨(2:ℝ) • p.1,h p⟩,
      (continuous_subtype_val.const_smul (2:ℝ)).subtype_mk _⟩
    have e : (scaleDisk k 2).comp
        (⟨Subtype.val,continuous_subtype_val⟩ : C(exteriorDisk k,DiskSpace k)) =
        (⟨Subtype.val,continuous_subtype_val⟩ : C(exteriorDisk k,DiskSpace k)).comp f := rfl
    rw [changeBase_changeBase,e,← changeBase_changeBase,N.germ_eq]
    rw [matrixGerm_eq_linGerm,matrixGerm_eq_linGerm]
    exact (changeBase_linGerm f _ _).trans (linGerm_congr _ _ fun _ => rfl)

theorem GermNormalForm.exists_represents_rescale {k : ℕ} (c : C(SimplexWeight ⦋k⦌,DiskSpace k))
    (hc : ∀ p i, p ∈ faceSet k i → ‖c p‖ = 1) (M : GermNormalForm k D) (u : TopModOSphere D k)
    (hu : M.Represents c u) :
    ∃ u' : TopModOSphere D k, M.rescale.Represents c u' ∧
      (Quot.mk (TopModORel k) ⟨D,u⟩ : TopModOHomotopyGroup k) = Quot.mk (TopModORel k) ⟨D,u'⟩ := by
  have hmem : ∀ (m : ℕ) (f : ⦋m⦌ ⟶ ⦋k⦌), m < k →
      germRestrict f (FiberGerm.changeBase c M.rescale.germ) ∈ orthogonalGerms D ⦋m⦌ := by
    intro m f hm
    have hp (t : SimplexWeight ⦋m⦌) : ‖c (simplexWeightsMap f t)‖ = 1 := by
      obtain ⟨i,hi⟩ := mem_iUnion.mp (range_face_subset_boundary f hm t)
      exact hc _ _ hi
    let g : C(SimplexWeight ⦋m⦌,exteriorDisk k) :=
      ⟨fun t => ⟨(2:ℝ) • c (simplexWeightsMap f t),show 1 ≤ ‖(2:ℝ) • c (simplexWeightsMap f t)‖ by
        rw [norm_smul,Real.norm_two,hp]
        norm_num⟩,
        ((c.continuous.comp (simplexWeightsMap f).continuous).const_smul (2:ℝ)).subtype_mk _⟩
    have e : (scaleDisk k 2).comp (c.comp (simplexWeightsMap f)) =
        (⟨Subtype.val,continuous_subtype_val⟩ : C(exteriorDisk k,DiskSpace k)).comp g := rfl
    rw [orthogonalGerms_eq]
    change FiberGerm.changeBase (simplexWeightsMap f)
      (FiberGerm.changeBase c (FiberGerm.changeBase (scaleDisk k 2) M.germ)) ∈ _
    rw [changeBase_changeBase,changeBase_changeBase,e,← changeBase_changeBase,M.germ_eq]
    exact changeBase_mem_orthGerms g (matrixGerm_mem _ _)
  refine ⟨⟨_,hmem⟩,⟨1,_,one_mem _,topModOHomotopic_refl _,(mul_one _).symm⟩,?_⟩
  let H : C(I × DiskSpace k,DiskSpace k) := ⟨fun z => (1 + (z.1:ℝ)) • z.2,
    (continuous_const.add (continuous_subtype_val.comp continuous_fst)).smul continuous_snd⟩
  refine topModOHomotopyGroup_eq_of_normalForm c hc u _ M M.rescale hu
    ⟨1,_,one_mem _,topModOHomotopic_refl _,(mul_one _).symm⟩
    (FiberGerm.changeBase H M.germ) 1 1 (one_mem _) (one_mem _) ?_ ?_ ?_
  · have e : H.comp ⟨fun p => (0,p),continuous_const.prodMk continuous_id⟩ =
        ContinuousMap.id (DiskSpace k) := ContinuousMap.ext fun p => by
      change (1 + ((0:I):ℝ)) • p = p
      rw [Icc.coe_zero,add_zero,one_smul]
    rw [changeBase_changeBase,e,FiberGerm.changeBase_id,mul_one]
    rfl
  · have e : H.comp ⟨fun p => (1,p),continuous_const.prodMk continuous_id⟩ = scaleDisk k 2 :=
      ContinuousMap.ext fun p => by
        change (1 + ((1:I):ℝ)) • p = (2:ℝ) • p
        rw [Icc.coe_one,one_add_one_eq_two]
    rw [changeBase_changeBase,e,mul_one]
    rfl
  · have hp (z : I × exteriorDisk k) : 1 ≤ ‖(1 + (z.1:ℝ)) • z.2.1‖ := by
      have h2 : 1 ≤ ‖z.2.1‖ := z.2.2
      have h3 : (1:ℝ) ≤ 1 + (z.1:ℝ) := le_add_of_nonneg_right z.1.2.1
      rw [norm_smul,Real.norm_of_nonneg (zero_le_one.trans h3)]
      exact one_le_mul_of_one_le_of_one_le h3 h2
    let g : C(I × exteriorDisk k,exteriorDisk k) := ⟨fun z => ⟨(1 + (z.1:ℝ)) • z.2.1,hp z⟩,
      ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
    have e : H.comp ⟨fun z => (z.1,z.2.1),
          continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩ =
        (⟨Subtype.val,continuous_subtype_val⟩ : C(exteriorDisk k,DiskSpace k)).comp g := rfl
    rw [changeBase_changeBase,e,← changeBase_changeBase,M.germ_eq]
    exact changeBase_mem_orthGerms g (matrixGerm_mem _ _)

theorem quot_eq_of_linear_family {k : ℕ} (c : C(SimplexWeight ⦋k⦌,DiskSpace k))
    (hc : ∀ p i, p ∈ faceSet k i → ‖c p‖ = 1) (x y : TopModOSphere D k)
    (N N' : GermNormalForm k D) (hx : N.Represents c x) (hy : N'.Represents c y)
    (G : FiberGerm (I × DiskSpace k) (Fin D → ℝ)) (a0 a1 : C(DiskSpace k,SquareMatrix D))
    (ha0 : IsInvertibleField a0) (ha1 : IsInvertibleField a1)
    (h0 : FiberGerm.changeBase (atTime 0) G = N.germ * linGerm a0 ha0)
    (h1 : FiberGerm.changeBase (atTime 1) G = N'.germ * linGerm a1 ha1)
    (L : C(I × exteriorDisk k,SquareMatrix D)) (hL : IsInvertibleField L)
    (hrel : FiberGerm.changeBase (sideMap (exteriorDisk k)) G = linGerm L hL) :
    (Quot.mk (TopModORel k) ⟨D,x⟩ : TopModOHomotopyGroup k) = Quot.mk (TopModORel k) ⟨D,y⟩ := by
  let lam (p : DiskSpace k) : ℝ := max 0 (min 1 (‖p‖ - 1))
  have hlam : Continuous lam :=
    continuous_const.max (continuous_const.min (continuous_norm.sub continuous_const))
  have hlam0 (p) : 0 ≤ lam p := le_max_left _ _
  have hlam1 (p) : lam p ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hlamz (p : DiskSpace k) (hp : ‖p‖ ≤ 1) : lam p = 0 :=
    max_eq_left ((min_le_right _ _).trans (by linarith))
  have hlamo (p : DiskSpace k) (hp : 2 ≤ ‖p‖) : lam p = 1 := by
    change max 0 (min 1 (‖p‖ - 1)) = 1
    rw [min_eq_left (by linarith),max_eq_right zero_le_one]
  classical
  let Wf (z : I × DiskSpace k) : SquareMatrix D :=
    if h : 1 ≤ ‖z.2‖ then correction (lam z.2) (L (z.1,⟨z.2,h⟩)) else
      Matrix.of.symm (1 : Matrix (Fin D) (Fin D) ℝ)
  have hWe (z : I × DiskSpace k) (h : 1 ≤ ‖z.2‖) :
      Wf z = correction (lam z.2) (L (z.1,⟨z.2,h⟩)) := dite_eq_left h
  have hWi (z : I × DiskSpace k) (h : ‖z.2‖ ≤ 1) : Matrix.of (Wf z) = 1 := by
    by_cases h' : 1 ≤ ‖z.2‖
    · rw [hWe z h',hlamz _ h]
      exact correction_zero (hL _)
    · exact congrArg Matrix.of (dite_eq_right h')
  have hWc : Continuous Wf := by
    let E1 : Set (I × DiskSpace k) := (fun z => ‖z.2‖) ⁻¹' Ici 1
    let E2 : Set (I × DiskSpace k) := (fun z => ‖z.2‖) ⁻¹' Iic 1
    have hu : E1 ∪ E2 = univ := eq_univ_of_forall fun z => le_total 1 ‖z.2‖
    rw [← continuousOn_univ,← hu]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_Ici.preimage (continuous_norm.comp continuous_snd))
      (isClosed_Iic.preimage (continuous_norm.comp continuous_snd))
    · rw [continuousOn_iff_continuous_domRestrict]
      have hp : Continuous fun z : E1 =>
          ((z.1.1,⟨z.1.2,z.2⟩) : I × exteriorDisk k) :=
        (continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
      refine (continuous_correction (hlam.comp (continuous_snd.comp continuous_subtype_val))
        (L.continuous.comp hp) fun _ => hL _).congr fun z => (hWe z.1 z.2).symm
    · refine (continuousOn_const (c := Matrix.of.symm (1 : Matrix (Fin D) (Fin D) ℝ))).congr
        fun z hz => ?_
      exact Matrix.of.injective (hWi z hz)
  let W : C(I × DiskSpace k,SquareMatrix D) := ⟨Wf,hWc⟩
  have hW : IsInvertibleField W := fun z => by
    change (Matrix.of (Wf z)).det ≠ 0
    by_cases h : 1 ≤ ‖z.2‖
    · rw [hWe z h]
      exact det_correction_ne_zero (hlam0 _) (hlam1 _) (hL _)
    · rw [hWi z (le_of_lt (not_le.mp h)),det_one]
      exact one_ne_zero
  let K := G * linGerm W hW
  have side (M : GermNormalForm k D) (a : C(DiskSpace k,SquareMatrix D)) (ha : IsInvertibleField a)
      (t : I) (hM : FiberGerm.changeBase (atTime t) G = M.germ * linGerm a ha) :
      ∃ (b : C(DiskSpace k,SquareMatrix D)) (hb : IsInvertibleField b),
        FiberGerm.changeBase (atTime t) K = M.germ * linGerm b hb ∧
        ∀ p, 2 ≤ ‖p‖ → Matrix.of (b p) ∈ Matrix.orthogonalGroup (Fin D) ℝ := by
    refine ⟨mulField a (W.comp (atTime t)),ha.mul (hW.comp _),?_,fun p hp => ?_⟩
    · rw [show K = G * linGerm W hW from rfl,map_mul,hM,changeBase_linGerm,mul_assoc,linGerm_mul]
    have hp1 : 1 ≤ ‖p‖ := le_trans one_le_two hp
    let q : exteriorDisk k := ⟨p,hp1⟩
    have hMm : Matrix.of (M.matrix p) ∈ Matrix.orthogonalGroup (Fin D) ℝ := M.orthogonal p hp1
    have hLp : Matrix.of (L (t,q)) = Matrix.of (M.matrix p) * Matrix.of (a p) := by
      have h := congrArg (FiberGerm.changeBase
        (⟨fun q => (t,q),continuous_const.prodMk continuous_id⟩ :
          C(exteriorDisk k,I × exteriorDisk k))) hrel
      have e : (sideMap (exteriorDisk k)).comp
          (⟨fun q => (t,q),continuous_const.prodMk continuous_id⟩ :
            C(exteriorDisk k,I × exteriorDisk k)) =
          (atTime t).comp
            (⟨Subtype.val,continuous_subtype_val⟩ : C(exteriorDisk k,DiskSpace k)) := rfl
      rw [changeBase_changeBase,e,← changeBase_changeBase,hM,map_mul,M.germ_eq,
        matrixGerm_eq_linGerm,changeBase_linGerm,changeBase_linGerm] at h
      exact (congrArg Matrix.of (eq_of_linGerm_eq ((linGerm_mul _ _ _ _).symm.trans h) q)).symm
    have hprod : Matrix.of (M.matrix p) * (Matrix.of (a p) * Matrix.of (Wf (t,p))) =
        Matrix.of (gramSchmidtMatrix (L (t,q))) := by
      rw [← Matrix.mul_assoc,← hLp,hWe (t,p) hp1,hlamo p hp]
      exact mul_correction_one (hL _)
    have h : Matrix.of (a p) * Matrix.of (Wf (t,p)) =
        star (Matrix.of (M.matrix p)) * Matrix.of (gramSchmidtMatrix (L (t,q))) := by
      rw [← hprod,← Matrix.mul_assoc (star _),Unitary.star_mul_self_of_mem hMm,Matrix.one_mul]
    change Matrix.of (a p) * Matrix.of (Wf (t,p)) ∈ Matrix.orthogonalGroup (Fin D) ℝ
    rw [h]
    exact mul_mem (Unitary.star_mem hMm) (gramSchmidtMatrix_mem (hL _))
  obtain ⟨b0,hb0,K0,o0⟩ := side N a0 ha0 0 h0
  obtain ⟨b1,hb1,K1,o1⟩ := side N' a1 ha1 1 h1
  obtain ⟨x2,hx2,ex⟩ := N.exists_represents_rescale c hc x hx
  obtain ⟨y2,hy2,ey⟩ := N'.exists_represents_rescale c hc y hy
  let e0 := b0.comp (scaleDisk k 2)
  let e1 := b1.comp (scaleDisk k 2)
  have he0 : IsInvertibleField e0 := hb0.comp _
  have he1 : IsInvertibleField e1 := hb1.comp _
  have h2 (p : DiskSpace k) (hp : 1 ≤ ‖p‖) : 2 ≤ ‖(2:ℝ) • p‖ := by
    rw [norm_smul,Real.norm_two]
    linarith
  have o0' (p : DiskSpace k) (hp : 1 ≤ ‖p‖) :
      Matrix.of (e0 p) ∈ Matrix.orthogonalGroup (Fin D) ℝ := o0 _ (h2 p hp)
  have o1' (p : DiskSpace k) (hp : 1 ≤ ‖p‖) :
      Matrix.of (e1 p) ∈ Matrix.orthogonalGroup (Fin D) ℝ := o1 _ (h2 p hp)
  let s0 (z : I × DiskSpace k) : ℝ := max 0 (1 - 2 * (z.1:ℝ))
  let s1 (z : I × DiskSpace k) : ℝ := max 0 (2 * (z.1:ℝ) - 1)
  have hs0 : Continuous s0 := continuous_const.max (continuous_const.sub
    (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))
  have hs1 : Continuous s1 := continuous_const.max ((continuous_const.mul
    (continuous_subtype_val.comp continuous_fst)).sub continuous_const)
  let c0 : C(I × DiskSpace k,SquareMatrix D) := ⟨fun z => correction (s0 z) (e0 z.2),
    continuous_correction hs0 (e0.continuous.comp continuous_snd) fun z => he0 _⟩
  let c1 : C(I × DiskSpace k,SquareMatrix D) := ⟨fun z => correction (s1 z) (e1 z.2),
    continuous_correction hs1 (e1.continuous.comp continuous_snd) fun z => he1 _⟩
  have hc0 : IsInvertibleField c0 := fun z => det_correction_ne_zero (le_max_left _ _)
    (max_le zero_le_one (by linarith [z.1.2.1])) (he0 _)
  have hc1 : IsInvertibleField c1 := fun z => det_correction_ne_zero (le_max_left _ _)
    (max_le zero_le_one (by linarith [z.1.2.2])) (he1 _)
  let T : C(I × DiskSpace k,I × DiskSpace k) := ⟨fun z => (z.1,(2:ℝ) • z.2),
    continuous_fst.prodMk (continuous_snd.const_smul (2:ℝ))⟩
  let H := FiberGerm.changeBase T K * linGerm (mulField c0 c1) (hc0.mul hc1)
  have ends (M : GermNormalForm k D) (b : C(DiskSpace k,SquareMatrix D)) (hb : IsInvertibleField b)
      (t : I) (hK : FiberGerm.changeBase (atTime t) K = M.germ * linGerm b hb)
      (e : C(DiskSpace k,SquareMatrix D)) (he : e = b.comp (scaleDisk k 2))
      (hei : IsInvertibleField e)
      (hmat : ∀ p, Matrix.of (e p) * (Matrix.of (c0 (t,p)) * Matrix.of (c1 (t,p))) =
        Matrix.of (gramSchmidtMatrix (e p))) :
      ∃ a ∈ orthGerms (DiskSpace k) D,
        FiberGerm.changeBase (atTime t) H = M.rescale.germ * a := by
    have hg : Continuous fun p => gramSchmidtMatrix (e p) := continuous_iff_continuousAt.mpr
      fun p => ContinuousAt.comp (g := gramSchmidtMatrix) (f := e)
        (contDiffAt_gramSchmidtMatrix (hei p)).continuousAt e.continuous.continuousAt
    let q : C(DiskSpace k,SquareMatrix D) := ⟨fun p => gramSchmidtMatrix (e p),hg⟩
    have hq (p) : Matrix.of (q p) ∈ Matrix.orthogonalGroup (Fin D) ℝ := gramSchmidtMatrix_mem (hei p)
    have hqi : IsInvertibleField q := fun p => det_ne_zero_of_mem_orthogonalGroup (hq p)
    refine ⟨linGerm q hqi,linGerm_mem_orthGerms q hqi hq,?_⟩
    have eT : T.comp (atTime t) = (atTime t).comp (scaleDisk k 2) := rfl
    have hKT : FiberGerm.changeBase (atTime t) (FiberGerm.changeBase T K) =
        M.rescale.germ * linGerm e hei := by
      rw [changeBase_changeBase,eT,← changeBase_changeBase,hK,map_mul,changeBase_linGerm]
      exact congrArg _ (linGerm_congr _ _ fun p => by rw [he])
    rw [show H = FiberGerm.changeBase T K * linGerm (mulField c0 c1) (hc0.mul hc1) from rfl,
      map_mul,hKT,changeBase_linGerm,mul_assoc,linGerm_mul]
    exact congrArg _ (linGerm_congr _ _ fun p => Matrix.of.injective (hmat p))
  obtain ⟨u0,hu0,E0⟩ := ends N b0 hb0 0 K0 e0 rfl he0 fun p => by
    have z0 : s0 (0,p) = 1 := by
      change max 0 (1 - 2 * ((0:I):ℝ)) = 1
      rw [Icc.coe_zero,mul_zero,sub_zero,max_eq_right zero_le_one]
    have z1 : s1 (0,p) = 0 := by
      change max 0 (2 * ((0:I):ℝ) - 1) = 0
      rw [Icc.coe_zero,mul_zero,max_eq_left (by norm_num)]
    change Matrix.of (e0 p) * (Matrix.of (correction (s0 (0,p)) (e0 p)) *
      Matrix.of (correction (s1 (0,p)) (e1 p))) = _
    rw [z0,z1,correction_zero (he1 _),Matrix.mul_one,mul_correction_one (he0 _)]
  obtain ⟨u1,hu1,E1⟩ := ends N' b1 hb1 1 K1 e1 rfl he1 fun p => by
    have z0 : s0 (1,p) = 0 := by
      change max 0 (1 - 2 * ((1:I):ℝ)) = 0
      rw [Icc.coe_one,max_eq_left (by norm_num)]
    have z1 : s1 (1,p) = 1 := by
      change max 0 (2 * ((1:I):ℝ) - 1) = 1
      rw [Icc.coe_one,mul_one,show (2:ℝ) - 1 = 1 by norm_num,max_eq_right zero_le_one]
    change Matrix.of (e1 p) * (Matrix.of (correction (s0 (1,p)) (e0 p)) *
      Matrix.of (correction (s1 (1,p)) (e1 p))) = _
    rw [z0,z1,correction_zero (he0 _),Matrix.one_mul,mul_correction_one (he1 _)]
  refine ex.trans (Eq.trans ?_ ey.symm)
  refine topModOHomotopyGroup_eq_of_normalForm c hc x2 y2 N.rescale N'.rescale hx2 hy2 H u0 u1
    hu0 hu1 E0 E1 ?_
  change FiberGerm.changeBase (sideMap (exteriorDisk k)) H ∈ orthGerms (I × exteriorDisk k) D
  let T' : C(I × exteriorDisk k,I × exteriorDisk k) :=
    ⟨fun z => (z.1,⟨(2:ℝ) • z.2.1,le_trans one_le_two (h2 _ z.2.2)⟩),
      continuous_fst.prodMk
        (((continuous_subtype_val.comp continuous_snd).const_smul (2:ℝ)).subtype_mk _)⟩
  have eT : T.comp (sideMap (exteriorDisk k)) = (sideMap (exteriorDisk k)).comp T' := rfl
  have eK : FiberGerm.changeBase (sideMap (exteriorDisk k)) K =
      linGerm (mulField L (W.comp (sideMap (exteriorDisk k)))) (hL.mul (hW.comp _)) := by
    rw [show K = G * linGerm W hW from rfl,map_mul,hrel,changeBase_linGerm,linGerm_mul]
  rw [show H = FiberGerm.changeBase T K * linGerm (mulField c0 c1) (hc0.mul hc1) from rfl,
    map_mul,changeBase_changeBase,eT,← changeBase_changeBase,eK,changeBase_linGerm,
    changeBase_linGerm,linGerm_mul]
  refine linGerm_mem_orthGerms _ _ fun z => ?_
  have hz : 2 ≤ ‖(2:ℝ) • z.2.1‖ := h2 _ z.2.2
  have hz1 : 1 ≤ ‖(2:ℝ) • z.2.1‖ := le_trans one_le_two hz
  have r0 : Matrix.of (c0 (z.1,z.2.1)) = 1 := correction_of_mem (o0' _ z.2.2)
  have r1 : Matrix.of (c1 (z.1,z.2.1)) = 1 := correction_of_mem (o1' _ z.2.2)
  change (Matrix.of (L (z.1,⟨(2:ℝ) • z.2.1,hz1⟩)) * Matrix.of (Wf (z.1,(2:ℝ) • z.2.1))) *
    (Matrix.of (c0 (z.1,z.2.1)) * Matrix.of (c1 (z.1,z.2.1))) ∈ Matrix.orthogonalGroup (Fin D) ℝ
  rw [r0,r1,Matrix.mul_one,Matrix.mul_one,hWe (z.1,(2:ℝ) • z.2.1) hz1,hlamo _ hz,
    mul_correction_one (hL _)]
  exact gramSchmidtMatrix_mem (hL _)

end Novikov.StableSmoothing
