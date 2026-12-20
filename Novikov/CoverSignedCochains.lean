module

public import Novikov.CoverCompactDualAction

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Representation
open scoped Classical Simplicial

namespace Novikov

universe u

def capCochainSign (q : ℕ) : ℚ := Nat.rec 1 (fun i s=>s*(-1)^(i+1)) q

@[simp] theorem capCochainSign_succ (q : ℕ) : capCochainSign (q+1)=capCochainSign q*(-1)^(q+1) := rfl

@[simp] theorem capCochainSign_mul_self (q : ℕ) : capCochainSign q * capCochainSign q=1 := by
  induction q with
  | zero => norm_num [capCochainSign]
  | succ q ih =>
    simp only [capCochainSign_succ]
    rw [mul_mul_mul_comm,ih,←mul_pow]
    norm_num

variable {G : Type u} [Group G] {X : TopCat.{u}} (f : X ⟶ classifyingSpace G)

abbrev forgetCoverRep := forget₂ (Rep.{u} ℚ G) (ModuleCat.{u} ℚ)

def capSignComponent (q : ℕ) :
    ModuleCat.of ℚ (coverCompactCochain f q) ≅ ModuleCat.of ℚ (coverCompactCochain f q) where
  hom := capCochainSign q • 𝟙 _
  inv := capCochainSign q • 𝟙 _
  hom_inv_id := by rw [CategoryTheory.Linear.smul_comp,CategoryTheory.Linear.comp_smul,smul_smul,
    capCochainSign_mul_self,one_smul,Category.id_comp]
  inv_hom_id := by rw [CategoryTheory.Linear.smul_comp,CategoryTheory.Linear.comp_smul,smul_smul,
    capCochainSign_mul_self,one_smul,Category.id_comp]

def coverCompactSignedIso :
    ((forgetCoverRep (G:=G)).mapHomologicalComplex (.up ℕ)).obj (coverCompactSignedComplex f) ≅
      compactlySupportedCochainComplex (classifyingCoverTop f) :=
  HomologicalComplex.Hom.isoOfComponents (capSignComponent f) (by
    intro i j hij
    have hj : j=i+1 := hij.symm
    subst j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    change coverCompactCochain f i at φ
    change (compactlySupportedCochainComplex (classifyingCoverTop f)).d i (i+1)
      (capCochainSign i • φ) =
        capCochainSign (i+1) • (((forgetCoverRep (G:=G)).mapHomologicalComplex (.up ℕ)).obj
          (coverCompactSignedComplex f)).d i (i+1) φ
    rw [compactlySupportedCochainComplex_d]
    have hd : (((forgetCoverRep (G:=G)).mapHomologicalComplex (.up ℕ)).obj
        (coverCompactSignedComplex f)).d i (i+1) φ =
        (-1:ℚ)^(i+1) • compactlySupportedCochainDifferential (classifyingCoverTop f) i φ := by
      simp only [coverCompactSignedComplex,CochainComplex.of_d,Functor.mapHomologicalComplex_obj_d,Functor.map_smul]
      rfl
    rw [hd]
    change compactlySupportedCochainDifferential (classifyingCoverTop f) i (capCochainSign i • φ) =
      capCochainSign (i+1) • ((-1:ℚ)^(i+1) •
        (compactlySupportedCochainDifferential (classifyingCoverTop f) i φ : coverCompactCochain f (i+1)))
    rw [map_smul,smul_smul,capCochainSign_succ,mul_assoc,←mul_pow]
    norm_num)

theorem coverCompactSignedIso_hom_apply (q : ℕ) (φ : coverCompactCochain f q) :
    (coverCompactSignedIso f).hom.f q φ=capCochainSign q • φ := rfl

theorem coverCompactSignedIso_inv_apply (q : ℕ) (φ : coverCompactCochain f q) :
    (coverCompactSignedIso f).inv.f q φ=capCochainSign q • φ := rfl

end Novikov
