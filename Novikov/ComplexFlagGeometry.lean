module

public import Novikov.ComplexProjectiveLine
public import Novikov.TorusUnitaryDiagonal

@[expose] public section

noncomputable section

namespace Novikov

open Set
open scoped Matrix ComplexConjugate

def unitComplexVectorInner {n : ℕ} (v w : UnitComplexVector n) : ℂ :=
  ∑ i,conj (v.val i)*w.val i

theorem unitComplexVectorInner_self {n : ℕ} (v : UnitComplexVector n) : unitComplexVectorInner v v=1 := by
  unfold unitComplexVectorInner
  simp_rw [←Complex.normSq_eq_conj_mul_self,←Complex.ofReal_sum,v.property,Complex.ofReal_one]

theorem complexLineProjectionMatrix_mul_apply {n : ℕ} (v w : UnitComplexVector n) (i j : Fin n) :
    (complexLineProjectionMatrix v*complexLineProjectionMatrix w) i j=
      v.val i*unitComplexVectorInner v w*conj (w.val j) := by
  change (∑ k,(v.val i*conj (v.val k))*(w.val k*conj (w.val j)))=_
  unfold unitComplexVectorInner
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem complexLineProjectionMatrix_orthogonal_iff {n : ℕ} (v w : UnitComplexVector n) :
    complexLineProjectionMatrix v*complexLineProjectionMatrix w=0 ↔ unitComplexVectorInner v w=0 := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := unitComplexVector_nonzero v
    obtain ⟨j,hj⟩ := unitComplexVector_nonzero w
    have he := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A i j) h
    rw [complexLineProjectionMatrix_mul_apply] at he
    change v.val i*unitComplexVectorInner v w*conj (w.val j)=0 at he
    have hc : conj (w.val j)≠0 := (map_ne_zero (starRingEnd ℂ)).mpr hj
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hc)).resolve_left hi
  · intro h
    ext i j
    rw [complexLineProjectionMatrix_mul_apply,h,mul_zero,zero_mul]
    rfl

def complexFlagOrthogonal (n : ℕ) (p : Fin n→ComplexProjectiveSpace n) : Prop :=
  ∀ i j, i≠j → (p i).val*(p j).val=0

abbrev ComplexFlagSpace (n : ℕ) := {p : Fin n→ComplexProjectiveSpace n // complexFlagOrthogonal n p}

theorem complexFlagOrthogonal_closed (n : ℕ) : IsClosed {p : Fin n→ComplexProjectiveSpace n | complexFlagOrthogonal n p} := by
  have he : {p : Fin n→ComplexProjectiveSpace n | complexFlagOrthogonal n p}=
      ⋂ i : Fin n,⋂ j : Fin n,⋂ (_ : i≠j),{p | (p i).val*(p j).val=0} := by
    ext p
    simp [complexFlagOrthogonal]
  rw [he]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro j
  apply isClosed_iInter
  intro _
  exact isClosed_eq ((continuous_subtype_val.comp (continuous_apply i)).mul
    (continuous_subtype_val.comp (continuous_apply j))) continuous_const

instance (n : ℕ) : CompactSpace (ComplexFlagSpace n) :=
  isCompact_iff_compactSpace.mp (isCompact_univ.of_isClosed_subset (complexFlagOrthogonal_closed n) (subset_univ _))

def unitaryColumn (n : ℕ) (A : Matrix.unitaryGroup (Fin n) ℂ) (j : Fin n) : UnitComplexVector n :=
  ⟨fun i => A.val i j,by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M j j) (Matrix.mem_unitaryGroup_iff'.mp A.property)
    change (∑ i,conj (A.val i j)*A.val i j)=(1:Matrix (Fin n) (Fin n) ℂ) j j at h
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    simp_rw [Complex.normSq_eq_conj_mul_self]
    simpa using h⟩

theorem unitaryColumn_inner (n : ℕ) (A : Matrix.unitaryGroup (Fin n) ℂ) (i j : Fin n) (hij : i≠j) :
    unitComplexVectorInner (unitaryColumn n A i) (unitaryColumn n A j)=0 := by
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) (Matrix.mem_unitaryGroup_iff'.mp A.property)
  change (∑ k,conj (A.val k i)*A.val k j)=(1:Matrix (Fin n) (Fin n) ℂ) i j at h
  simpa [unitComplexVectorInner,unitaryColumn,Matrix.one_apply_ne hij] using h

theorem unitaryColumn_continuous (n : ℕ) (j : Fin n) : Continuous (fun A => unitaryColumn n A j) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

def unitaryFlagProjection (n : ℕ) (A : Matrix.unitaryGroup (Fin n) ℂ) : ComplexFlagSpace n :=
  ⟨fun j => complexProjectiveProjection n (unitaryColumn n A j),by
    intro i j hij
    exact (complexLineProjectionMatrix_orthogonal_iff _ _).mpr (unitaryColumn_inner n A i j hij)⟩

theorem unitaryFlagProjection_continuous (n : ℕ) : Continuous (unitaryFlagProjection n) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  exact (complexProjectiveProjection_continuous n).comp (unitaryColumn_continuous n j)

def unitComplexColumnMatrix (n : ℕ) (v : Fin n→UnitComplexVector n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of (fun i j => (v j).val i)

theorem unitComplexColumnMatrix_mem (n : ℕ) (v : Fin n→UnitComplexVector n)
    (h : ∀ i j,i≠j→unitComplexVectorInner (v i) (v j)=0) :
    unitComplexColumnMatrix n v∈Matrix.unitaryGroup (Fin n) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  ext i j
  change unitComplexVectorInner (v i) (v j)=(1:Matrix (Fin n) (Fin n) ℂ) i j
  by_cases hij : i=j
  · subst j
    rw [unitComplexVectorInner_self,Matrix.one_apply_eq]
  · rw [h i j hij,Matrix.one_apply_ne hij]

def unitComplexColumnsUnitary (n : ℕ) (v : Fin n→UnitComplexVector n)
    (h : ∀ i j,i≠j→unitComplexVectorInner (v i) (v j)=0) : Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨unitComplexColumnMatrix n v,unitComplexColumnMatrix_mem n v h⟩

theorem unitaryColumn_columns (n : ℕ) (v : Fin n→UnitComplexVector n) (h) (j : Fin n) :
    unitaryColumn n (unitComplexColumnsUnitary n v h) j=v j := Subtype.ext rfl

theorem unitaryFlagProjection_surjective (n : ℕ) : Function.Surjective (unitaryFlagProjection n) := by
  intro p
  choose v hv using fun i => complexProjectiveProjection_surjective n (p.val i)
  have ho (i j : Fin n) (hij : i≠j) : unitComplexVectorInner (v i) (v j)=0 := by
    apply (complexLineProjectionMatrix_orthogonal_iff _ _).mp
    have hi := congrArg Subtype.val (hv i)
    have hj := congrArg Subtype.val (hv j)
    change complexLineProjectionMatrix (v i)=(p.val i).val at hi
    change complexLineProjectionMatrix (v j)=(p.val j).val at hj
    rw [hi,hj]
    exact p.property i j hij
  refine ⟨unitComplexColumnsUnitary n v ho,?_⟩
  apply Subtype.ext
  funext i
  change complexProjectiveProjection n (unitaryColumn n (unitComplexColumnsUnitary n v ho) i)=p.val i
  rw [unitaryColumn_columns,hv]

theorem torusUnitaryDiagonal_injective (n : ℕ) : Function.Injective (torusUnitaryDiagonal n) := by
  intro z w h
  funext i
  have he := congrArg (fun A : Matrix.unitaryGroup (Fin n) ℂ => A.val i i) h
  change torusUnitaryDiagonalMatrix n z i i=torusUnitaryDiagonalMatrix n w i i at he
  rw [torusUnitaryDiagonalMatrix,torusUnitaryDiagonalMatrix,Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq] at he
  exact realCircleHomeomorph.injective (Circle.ext he)

theorem unitaryColumn_torus (n : ℕ) (A : Matrix.unitaryGroup (Fin n) ℂ) (z : Fin n→RealCircle) (j : Fin n) :
    unitaryColumn n (A*torusUnitaryDiagonal n z) j=unitComplexVectorPhase (realCircleHomeomorph (z j)) (unitaryColumn n A j) := by
  apply Subtype.ext
  funext i
  change (A.val*torusUnitaryDiagonalMatrix n z) i j=(realCircleHomeomorph (z j):ℂ)*A.val i j
  rw [torusUnitaryDiagonalMatrix,Matrix.mul_diagonal]
  exact mul_comm _ _

theorem unitaryFlagProjection_torus (n : ℕ) (A : Matrix.unitaryGroup (Fin n) ℂ) (z : Fin n→RealCircle) :
    unitaryFlagProjection n (A*torusUnitaryDiagonal n z)=unitaryFlagProjection n A := by
  apply Subtype.ext
  funext j
  change complexProjectiveProjection n (unitaryColumn n (A*torusUnitaryDiagonal n z) j)=
    complexProjectiveProjection n (unitaryColumn n A j)
  rw [unitaryColumn_torus,complexProjectiveProjection_phase]

theorem unitaryFlagProjection_fibers (n : ℕ) (A B : Matrix.unitaryGroup (Fin n) ℂ) :
    unitaryFlagProjection n A=unitaryFlagProjection n B ↔ ∃! z : Fin n→RealCircle,A*torusUnitaryDiagonal n z=B := by
  constructor
  · intro h
    have hj (j : Fin n) := congrFun (congrArg Subtype.val h) j
    have he (j : Fin n) : ∃ c : Circle,unitComplexVectorPhase c (unitaryColumn n A j)=unitaryColumn n B j :=
      ExistsUnique.exists ((complexProjectiveProjection_fibers _ _).mp (hj j))
    choose c hc using he
    let z : Fin n→RealCircle := fun j => realCircleHomeomorph.symm (c j)
    have hz : A*torusUnitaryDiagonal n z=B := by
      apply Subtype.ext
      ext i j
      have hh : unitaryColumn n (A*torusUnitaryDiagonal n z) j=unitaryColumn n B j :=
        (unitaryColumn_torus n A z j).trans
          ((congrArg (fun d => unitComplexVectorPhase d (unitaryColumn n A j))
            (realCircleHomeomorph.apply_symm_apply (c j))).trans (hc j))
      exact congrFun (congrArg Subtype.val hh) i
    refine ⟨z,hz,?_⟩
    intro w hw
    apply torusUnitaryDiagonal_injective n
    exact mul_left_cancel (hw.trans hz.symm)
  · rintro ⟨z,hz,_⟩
    rw [←hz,unitaryFlagProjection_torus]

end Novikov
