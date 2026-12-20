module

public import Novikov.VanishingCutMembership
public import Novikov.WittMorita

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix

namespace Novikov.Cut

def singletonProjectionForm {R : Type*} [Ring R] [StarRing R] (p J : R)
    (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1) (hpJ : star p*J=J*p) :
    HermitianFormData R Unit := by
  let P : Matrix Unit Unit R := Matrix.of (fun _ _ => p)
  let L : Matrix Unit Unit R := Matrix.of (fun _ _ => J)
  refine HermitianFormData.projectionForm P L ?_ ?_ ?_ ?_
  · apply Matrix.ext
    intro i j
    change (∑ k : Unit, p*p)=p
    simp [hp]
  · apply Matrix.ext
    intro i j
    exact hJ
  · apply Matrix.ext
    intro i j
    change (∑ k : Unit, J*J)=(1 : Matrix Unit Unit R) i j
    simp [hJJ]
  · apply Matrix.ext
    intro i j
    change (∑ k : Unit, star p*J)=∑ k : Unit, J*p
    simp [hpJ]


section

variable {Y R d : Type*} [TopologicalSpace Y] [Ring R] [TopologicalSpace R]
  [IsTopologicalRing R] [StarRing R] [ContinuousStar R] [Fintype d] [DecidableEq d]
  [Algebra ℂ R] [StarModule ℂ R] [ContinuousSMul ℂ R]

variable (S : StarSubalgebra ℂ C(Y, Matrix d d R)) (p J : Matrix d d C(Y,R))
  (hpS : sectionMatrix p ∈ S) (hJS : sectionMatrix J ∈ S)
  (hp : p*p=p) (hJ : Jᴴ=J) (hJJ : J*J=1) (hpJ : pᴴ*J=J*p)

def sectionProjectionForm : HermitianFormData S Unit := by
  refine singletonProjectionForm ⟨sectionMatrix p,hpS⟩ ⟨sectionMatrix J,hJS⟩ ?_ ?_ ?_ ?_
  · apply Subtype.ext
    change sectionMatrixEquiv p * sectionMatrixEquiv p = sectionMatrixEquiv p
    rw [← map_mul,hp]
  · apply Subtype.ext
    change star (sectionMatrixEquiv J) = sectionMatrixEquiv J
    rw [← map_star,Matrix.star_eq_conjTranspose,hJ]
  · apply Subtype.ext
    change sectionMatrixEquiv J * sectionMatrixEquiv J=1
    rw [← map_mul,hJJ,map_one]
  · apply Subtype.ext
    change star (sectionMatrixEquiv p) * sectionMatrixEquiv J =
      sectionMatrixEquiv J * sectionMatrixEquiv p
    rw [← map_star,← map_mul,← map_mul,Matrix.star_eq_conjTranspose,hpJ]

def sectionMatrixMap : S →⋆ₙ+* Matrix d d C(Y,R) :=
  sectionMatrixEquiv.symm.toNonUnitalStarRingHom.comp (NonUnitalStarRingHom.ofClass S.subtype)

omit [ContinuousSMul ℂ R] in
theorem sectionProjectionForm_flatten :
    (((sectionProjectionForm S p J hpS hJS hp hJ hJJ hpJ).map (sectionMatrixMap S)).flatten).reindex
      (Equiv.uniqueProd d Unit)=HermitianFormData.projectionForm p J hp hJ hJJ hpJ := by
  apply HermitianFormData.ext'
  · rfl
  · apply Matrix.ext
    intro i j
    change sectionMatrixMap S ((sectionProjectionForm S p J hpS hJS hp hJ hJJ hpJ).gram default default) i j=(J*p) i j
    have hh : (sectionProjectionForm S p J hpS hJS hp hJ hJJ hpJ).gram default default =
        (⟨sectionMatrix J,hJS⟩ : S)*⟨sectionMatrix p,hpS⟩ := by
      simp [sectionProjectionForm,singletonProjectionForm,HermitianFormData.projectionForm,Matrix.mul_apply]
    rw [hh,map_mul]
    rfl
  · apply Matrix.ext
    intro i j
    change sectionMatrixMap S ((sectionProjectionForm S p J hpS hJS hp hJ hJJ hpJ).inverse default default) i j=(p*J) i j
    have hh : (sectionProjectionForm S p J hpS hJS hp hJ hJJ hpJ).inverse default default =
        (⟨sectionMatrix p,hpS⟩ : S)*⟨sectionMatrix J,hJS⟩ := by
      simp [sectionProjectionForm,singletonProjectionForm,HermitianFormData.projectionForm,Matrix.mul_apply]
    rw [hh,map_mul]
    rfl

end

end Novikov.Cut
