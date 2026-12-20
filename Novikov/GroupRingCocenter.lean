module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Group.ConjFinite
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.StdBasis

@[expose] public section

noncomputable section

open scoped Classical BigOperators

namespace Novikov

section CommutatorSpace

variable (A : Type*) [Ring A] [Algebra ℂ A]

def algebraCommutatorSpace : Submodule ℂ A :=
  Submodule.span ℂ {x | ∃ a b : A, x = a*b-b*a}

theorem commutator_mem (a b : A) : a*b-b*a ∈ algebraCommutatorSpace A :=
  Submodule.subset_span ⟨a,b,rfl⟩

variable {A} {B : Type*} [Ring B] [Algebra ℂ B]

theorem algebraCommutatorSpace_map (f : A →ₐ[ℂ] B) (a : A)
    (ha : a ∈ algebraCommutatorSpace A) : f a ∈ algebraCommutatorSpace B := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x,y,rfl⟩ := hx
    rw [map_sub,map_mul,map_mul]
    exact commutator_mem B _ _
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (algebraCommutatorSpace B).add_mem hx hy
  | smul c x _ hx =>
    rw [map_smul]
    exact (algebraCommutatorSpace B).smul_mem c hx

theorem algebraCommutatorSpace_equiv_iff (f : A ≃ₐ[ℂ] B) (a : A) :
    f a ∈ algebraCommutatorSpace B ↔ a ∈ algebraCommutatorSpace A := by
  constructor
  · intro h
    simpa using algebraCommutatorSpace_map f.symm.toAlgHom (f a) h
  · exact algebraCommutatorSpace_map f.toAlgHom a

end CommutatorSpace

section GroupRing

variable (G : Type*) [Group G]

def groupRingClassTrace : MonoidAlgebra ℂ G →ₗ[ℂ] (ConjClasses G →₀ ℂ) :=
  (Finsupp.lmapDomain ℂ ℂ ConjClasses.mk).comp (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

@[simp] theorem groupRingClassTrace_single (g : G) (a : ℂ) :
    groupRingClassTrace G (MonoidAlgebra.single g a) = Finsupp.single (ConjClasses.mk g) a := by
  simp [groupRingClassTrace]

theorem groupRingClassTrace_mul_comm (a b : MonoidAlgebra ℂ G) :
    groupRingClassTrace G (a*b) = groupRingClassTrace G (b*a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a a' ha ha' => simp only [add_mul,mul_add,map_add,ha,ha']
  | single g r =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [mul_add,add_mul,map_add,ha,hb]
    | single h s =>
      rw [MonoidAlgebra.single_mul_single,MonoidAlgebra.single_mul_single,
        groupRingClassTrace_single,groupRingClassTrace_single,mul_comm r s]
      congr 1
      exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g⁻¹,by rw [inv_inv,inv_mul_cancel_left]⟩)

def groupRingClassRep (c : ConjClasses G) : G := Classical.choose (ConjClasses.exists_rep c)

theorem groupRingClassRep_spec (c : ConjClasses G) :
    ConjClasses.mk (groupRingClassRep G c) = c :=
  Classical.choose_spec (ConjClasses.exists_rep c)

def groupRingClassSection : (ConjClasses G →₀ ℂ) →ₗ[ℂ] MonoidAlgebra ℂ G :=
  (MonoidAlgebra.coeffLinearEquiv ℂ).symm.toLinearMap.comp
    (Finsupp.lmapDomain ℂ ℂ (groupRingClassRep G))

@[simp] theorem groupRingClassSection_single (c : ConjClasses G) (a : ℂ) :
    groupRingClassSection G (Finsupp.single c a) =
      MonoidAlgebra.single (groupRingClassRep G c) a := by
  simp [groupRingClassSection]

theorem groupRingClassTrace_section (c : ConjClasses G →₀ ℂ) :
    groupRingClassTrace G (groupRingClassSection G c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single c a => simp [groupRingClassRep_spec]

theorem groupRingClassTrace_surjective : Function.Surjective (groupRingClassTrace G) :=
  fun c => ⟨groupRingClassSection G c,groupRingClassTrace_section G c⟩

theorem groupRingClassTrace_sub_section_mem (a : MonoidAlgebra ℂ G) :
    a-groupRingClassSection G (groupRingClassTrace G a) ∈ algebraCommutatorSpace (MonoidAlgebra ℂ G) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add]
    rw [add_sub_add_comm]
    exact (algebraCommutatorSpace _).add_mem ha hb
  | single g r =>
    rw [groupRingClassTrace_single,groupRingClassSection_single]
    let h := groupRingClassRep G (ConjClasses.mk g)
    have he : ConjClasses.mk h = ConjClasses.mk g := groupRingClassRep_spec G _
    obtain ⟨k,hk⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp he)
    have hconj : k*h*k⁻¹=g := by simpa using hk
    have hab : MonoidAlgebra.single k r * MonoidAlgebra.single (h*k⁻¹) 1 -
        MonoidAlgebra.single (h*k⁻¹) 1 * MonoidAlgebra.single k r =
        MonoidAlgebra.single g r-MonoidAlgebra.single h r := by
      rw [MonoidAlgebra.single_mul_single,MonoidAlgebra.single_mul_single,mul_one,one_mul,
        ← mul_assoc,hconj,inv_mul_cancel_right]
    rw [← hab]
    exact commutator_mem _ _ _

theorem groupRingClassTrace_ker :
    (groupRingClassTrace G).ker = algebraCommutatorSpace (MonoidAlgebra ℂ G) := by
  apply le_antisymm
  · intro a ha
    have h := groupRingClassTrace_sub_section_mem G a
    rw [LinearMap.mem_ker.mp ha,map_zero,sub_zero] at h
    exact h
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,b,rfl⟩
    exact LinearMap.mem_ker.mpr (by rw [map_sub,groupRingClassTrace_mul_comm,sub_self])

end GroupRing

section MatrixProduct

open Matrix

variable {I : Type*} [Fintype I] (d : I → Type*) [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [∀ i, Nonempty (d i)]

abbrev MatrixProduct := ∀ i, Matrix (d i) (d i) ℂ

def matrixProductTrace : MatrixProduct d →ₗ[ℂ] (I → ℂ) where
  toFun a i := Matrix.trace (a i)
  map_add' a b := funext fun _ => Matrix.trace_add _ _
  map_smul' r a := funext fun i => by
    change Matrix.trace (r • a i) = r • Matrix.trace (a i)
    exact Matrix.trace_smul _ _

def matrixProductTraceSection : (I → ℂ) →ₗ[ℂ] MatrixProduct d where
  toFun f i := Matrix.single (Classical.choice (inferInstance : Nonempty (d i)))
    (Classical.choice (inferInstance : Nonempty (d i))) (f i)
  map_add' f g := funext fun i => Matrix.single_add _ _ (f i) (g i)
  map_smul' r f := funext fun i => by
    change Matrix.single _ _ (r • f i) = r • Matrix.single _ _ (f i)
    exact (Matrix.smul_single _ _ _ _).symm

omit [Fintype I] in
theorem matrixProductTrace_section (f : I → ℂ) :
    matrixProductTrace d (matrixProductTraceSection d f) = f := by
  funext i
  change Matrix.trace (Matrix.single (Classical.choice (inferInstance : Nonempty (d i)))
    (Classical.choice (inferInstance : Nonempty (d i))) (f i)) = f i
  exact Matrix.trace_single_eq_same _ _

omit [Fintype I] in
theorem matrixProductTrace_surjective : Function.Surjective (matrixProductTrace d) :=
  fun f => ⟨matrixProductTraceSection d f,matrixProductTrace_section d f⟩

omit [Fintype I] [∀ i, Nonempty (d i)] in
theorem matrixProduct_single_offdiag_mem (i : I) (p q : d i) (hpq : p ≠ q) (r : ℂ) :
    Pi.single i (Matrix.single p q r) ∈ algebraCommutatorSpace (MatrixProduct d) := by
  let a : MatrixProduct d := Pi.single i (Matrix.single p p r)
  let b : MatrixProduct d := Pi.single i (Matrix.single p q 1)
  have h : a*b-b*a = Pi.single i (Matrix.single p q r) := by
    funext j
    by_cases hj : j=i
    · subst j
      simp [a,b,hpq.symm]
    · simp [a,b,Pi.single_eq_of_ne hj]
  rw [← h]
  exact commutator_mem _ _ _

omit [Fintype I] [∀ i, Nonempty (d i)] in
theorem matrixProduct_single_diag_sub_mem (i : I) (p q : d i) (r : ℂ) :
    Pi.single i (Matrix.single p p r-Matrix.single q q r) ∈
      algebraCommutatorSpace (MatrixProduct d) := by
  let a : MatrixProduct d := Pi.single i (Matrix.single p q r)
  let b : MatrixProduct d := Pi.single i (Matrix.single q p 1)
  have h : a*b-b*a = Pi.single i (Matrix.single p p r-Matrix.single q q r) := by
    funext j
    by_cases hj : j=i
    · subst j
      simp [a,b,Matrix.single_mul_single_same]
    · simp [a,b,Pi.single_eq_of_ne hj]
  rw [← h]
  exact commutator_mem _ _ _

theorem matrixProductTrace_sub_section_mem (a : MatrixProduct d) :
    a-matrixProductTraceSection d (matrixProductTrace d a) ∈ algebraCommutatorSpace (MatrixProduct d) := by
  let k (i : I) : d i := Classical.choice (inferInstance : Nonempty (d i))
  let term (i : I) (p q : d i) : MatrixProduct d :=
    Pi.single i (Matrix.single p q (a i p q) -
      if p=q then Matrix.single (k i) (k i) (a i p p) else 0)
  have hterm (i : I) (p q : d i) : term i p q ∈ algebraCommutatorSpace (MatrixProduct d) := by
    by_cases h : p=q
    · subst q
      simpa [term] using matrixProduct_single_diag_sub_mem d i p (k i) (a i p p)
    · simpa [term,h] using matrixProduct_single_offdiag_mem d i p q h (a i p q)
  have hsum : a-matrixProductTraceSection d (matrixProductTrace d a) =
      ∑ i, ∑ p : d i, ∑ q : d i, term i p q := by
    funext i
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · simp only [term,Pi.single_eq_same]
      change a i-Matrix.single (k i) (k i) (Matrix.trace (a i)) =
        ∑ p : d i, ∑ q : d i, (Matrix.single p q (a i p q) -
          if p=q then Matrix.single (k i) (k i) (a i p p) else 0)
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_eq_left True.intro]
      rw [← Matrix.matrix_eq_sum_single]
      congr 1
      change (Matrix.singleAddMonoidHom (k i) (k i)) (∑ p, a i p p) =
        ∑ p, (Matrix.singleAddMonoidHom (k i) (k i)) (a i p p)
      exact map_sum _ _ _
    · intro j _ hji
      simp [term,Pi.single_eq_of_ne (Ne.symm hji)]
    · simp
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun p _ =>
    Submodule.sum_mem _ fun q _ => hterm i p q

theorem matrixProductTrace_ker :
    (matrixProductTrace d).ker = algebraCommutatorSpace (MatrixProduct d) := by
  apply le_antisymm
  · intro a ha
    have he := LinearMap.mem_ker.mp ha
    have hz : matrixProductTraceSection d (matrixProductTrace d a)=0 := by
      rw [he]
      funext i
      simp [matrixProductTraceSection]
    simpa only [hz,sub_zero] using matrixProductTrace_sub_section_mem d a
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,b,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [map_sub]
    apply sub_eq_zero.mpr
    funext i
    change Matrix.trace (a i*b i)=Matrix.trace (b i*a i)
    exact Matrix.trace_mul_comm (a i) (b i)

end MatrixProduct

section ClassMatrixEquiv

variable {G : Type*} [Group G]
  {I : Type*} [Fintype I] {d : I → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [∀ i, Nonempty (d i)]
  (e : MonoidAlgebra ℂ G ≃ₐ[ℂ] MatrixProduct d)

def matrixTraceToGroupClass : (I → ℂ) →ₗ[ℂ] (ConjClasses G →₀ ℂ) :=
  (groupRingClassTrace G).comp (e.symm.toLinearEquiv.toLinearMap.comp (matrixProductTraceSection d))

theorem matrixTraceToGroupClass_apply (a : MonoidAlgebra ℂ G) :
    matrixTraceToGroupClass e (matrixProductTrace d (e a)) = groupRingClassTrace G a := by
  have h := matrixProductTrace_sub_section_mem d (e a)
  have h' := algebraCommutatorSpace_map e.symm.toAlgHom _ h
  have h'' : a-e.symm (matrixProductTraceSection d (matrixProductTrace d (e a))) ∈
      algebraCommutatorSpace (MonoidAlgebra ℂ G) := by
    simpa only [map_sub,AlgEquiv.coe_toAlgHom,AlgEquiv.symm_apply_apply] using h'
  rw [← groupRingClassTrace_ker] at h''
  have he := LinearMap.mem_ker.mp h''
  rw [map_sub,sub_eq_zero] at he
  exact he.symm

def groupClassToMatrixTrace : (ConjClasses G →₀ ℂ) →ₗ[ℂ] (I → ℂ) :=
  (matrixProductTrace d).comp (e.toLinearEquiv.toLinearMap.comp (groupRingClassSection G))

theorem groupClassToMatrixTrace_apply (a : MonoidAlgebra ℂ G) :
    groupClassToMatrixTrace e (groupRingClassTrace G a) = matrixProductTrace d (e a) := by
  have h := groupRingClassTrace_sub_section_mem G a
  have h' := algebraCommutatorSpace_map e.toAlgHom _ h
  have h'' : e a-e (groupRingClassSection G (groupRingClassTrace G a)) ∈
      algebraCommutatorSpace (MatrixProduct d) := by
    simpa only [map_sub,AlgEquiv.coe_toAlgHom] using h'
  rw [← matrixProductTrace_ker] at h''
  have he := LinearMap.mem_ker.mp h''
  rw [map_sub,sub_eq_zero] at he
  exact he.symm

def matrixTraceGroupClassEquiv : (I → ℂ) ≃ₗ[ℂ] (ConjClasses G →₀ ℂ) where
  __ := matrixTraceToGroupClass e
  invFun := groupClassToMatrixTrace e
  left_inv f := by
    change groupClassToMatrixTrace e (matrixTraceToGroupClass e f) = f
    obtain ⟨a,ha⟩ := matrixProductTrace_surjective d f
    rw [← ha,← e.apply_symm_apply a,matrixTraceToGroupClass_apply,groupClassToMatrixTrace_apply]
  right_inv c := by
    change matrixTraceToGroupClass e (groupClassToMatrixTrace e c) = c
    obtain ⟨a,rfl⟩ := groupRingClassTrace_surjective G c
    rw [groupClassToMatrixTrace_apply,matrixTraceToGroupClass_apply]

end ClassMatrixEquiv

end Novikov
