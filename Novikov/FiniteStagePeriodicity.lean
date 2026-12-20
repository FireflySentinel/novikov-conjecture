module

public import Novikov.FiniteStageZero
public import Novikov.ComplexCategoryPeriodicity
public import Mathlib.Algebra.Colimit.Module

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open Novikov.AdditiveAdjoint
open scoped Classical

namespace Novikov

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [CategoryTheory.Linear ℂ C] (d : AdditiveAdjoint C)
  (hd : ∀ (P Q : C) (f : P ⟶ Q), d.adj P Q (Complex.I • f)=-(Complex.I • d.adj P Q f))

instance finiteStageInclusion_linear (s : Finset C) : (finiteStageInclusion s).Linear ℂ where
  map_smul := by intros; rfl

instance finiteStageTransition_linear {s t : Finset C} (h : s ⊆ t) : (finiteStageTransition h).Linear ℂ where
  map_smul := by intros; rfl

include hd in
theorem finiteStageAdjointI (s : Finset C) (P Q : finiteFullSubcategory s) (f : P ⟶ Q) :
    (finiteFullAdjoint d s).adj P Q (Complex.I • f)=-(Complex.I • (finiteFullAdjoint d s).adj P Q f) :=
  ObjectProperty.hom_ext _ (hd _ _ f.hom)

def ambientLPeriodicity (n : ℤ) :
    d.matrixAdjointData.ProjectiveSymmetricL n ≃+ d.matrixAdjointData.ProjectiveSymmetricL (n+2) :=
  d.matrixAdjointData.projectiveLPeriodicityTwo (complexCategoryImaginary d hd) n

def finiteStageLPeriodicity (s : Finset C) (n : ℤ) :
    (finiteFullAdjoint d s).matrixAdjointData.ProjectiveSymmetricL n ≃+
    (finiteFullAdjoint d s).matrixAdjointData.ProjectiveSymmetricL (n+2) :=
  (finiteFullAdjoint d s).matrixAdjointData.projectiveLPeriodicityTwo
    (complexCategoryImaginary (finiteFullAdjoint d s) (finiteStageAdjointI d hd s)) n

theorem finiteStageLPeriodicity_natural {s t : Finset C} (h : s ⊆ t) (n : ℤ)
    (x : (finiteFullAdjoint d s).matrixAdjointData.ProjectiveSymmetricL n) :
    finiteStageLMap d h (n+2) (finiteStageLPeriodicity d hd s n x)=
      finiteStageLPeriodicity d hd t n (finiteStageLMap d h n x) :=
  DFunLike.congr_fun (complexCategoryPeriodicity_natural (finiteFullAdjoint d s) (finiteFullAdjoint d t)
    (finiteStageTransition h) (finiteStageAdjointI d hd s) (finiteStageAdjointI d hd t) (fun _ => rfl) n) x

theorem ambientLPeriodicity_natural (s : Finset C) (n : ℤ)
    (x : (finiteFullAdjoint d s).matrixAdjointData.ProjectiveSymmetricL n) :
    finiteStageAmbientLMap d s (n+2) (finiteStageLPeriodicity d hd s n x)=
      ambientLPeriodicity d hd n (finiteStageAmbientLMap d s n x) :=
  DFunLike.congr_fun (complexCategoryPeriodicity_natural (finiteFullAdjoint d s) d (finiteStageInclusion s)
    (finiteStageAdjointI d hd s) hd (fun _ => rfl) n) x

def FiniteStageZeroProperty (n : ℤ) : Prop :=
  ∀ (s : Finset C) (x : (finiteFullAdjoint d s).matrixAdjointData.ProjectiveSymmetricL n),
    finiteStageAmbientLMap d s n x=0 →
    ∃ (t : Finset C) (h : s ⊆ t), finiteStageLMap d h n x=0

include hd in
theorem finiteStageZeroProperty_two (n : ℤ) :
    FiniteStageZeroProperty d n ↔ FiniteStageZeroProperty d (n+2) := by
  constructor
  · intro h s x hx
    let y := (finiteStageLPeriodicity d hd s n).symm x
    have hy : finiteStageLPeriodicity d hd s n y=x := AddEquiv.apply_symm_apply _ _
    have hz : finiteStageAmbientLMap d s n y=0 := by
      apply (ambientLPeriodicity d hd n).injective
      rw [← ambientLPeriodicity_natural,hy,hx,map_zero]
    obtain ⟨t,ht,hy'⟩ := h s y hz
    refine ⟨t,ht,?_⟩
    rw [← hy,finiteStageLPeriodicity_natural,hy',map_zero]
  · intro h s x hx
    have hy : finiteStageAmbientLMap d s (n+2) (finiteStageLPeriodicity d hd s n x)=0 := by
      rw [ambientLPeriodicity_natural,hx,map_zero]
    obtain ⟨t,ht,hz⟩ := h s (finiteStageLPeriodicity d hd s n x) hy
    refine ⟨t,ht,?_⟩
    apply (finiteStageLPeriodicity d hd t n).injective
    rw [← finiteStageLPeriodicity_natural,hz,map_zero]

include hd in
theorem finiteStageZeroProperty_iterate (n k : ℤ) :
    FiniteStageZeroProperty d n ↔ FiniteStageZeroProperty d (n+2*k) := by
  induction k using Int.induction_on with
  | zero => rw [mul_zero,add_zero]
  | succ k ih =>
    have he : n+2*((k:ℤ)+1)=n+2*k+2 := by ring
    rw [he]
    exact ih.trans (finiteStageZeroProperty_two d hd _)
  | pred k ih =>
    have he : n+2*(-(k:ℤ)-1)+2=n+2*(-(k:ℤ)) := by ring
    have h := (finiteStageZeroProperty_two d hd (n+2*(-(k:ℤ)-1))).symm
    rw [he] at h
    exact ih.trans h

include hd in
theorem finiteStageZeroProperty_all (n : ℤ) : FiniteStageZeroProperty d n := by
  by_cases h : Even n
  · obtain ⟨k,hk⟩ := h
    have he : n=0+2*k := by omega
    rw [he]
    exact (finiteStageZeroProperty_iterate d hd 0 k).mp (fun s => finiteStageZero_zero d (s:=s))
  · obtain ⟨k,hk⟩ := Int.not_even_iff_odd.mp h
    have he : n=1+2*k := by omega
    rw [he]
    exact (finiteStageZeroProperty_iterate d hd 1 k).mp (fun s => finiteStageZero_one d (s:=s))

end Novikov
