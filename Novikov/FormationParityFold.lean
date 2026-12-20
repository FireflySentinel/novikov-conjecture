module

public import Novikov.SurgeryCone
public import Mathlib.CategoryTheory.Preadditive.Biproducts

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive CategoryTheory.Idempotents
open HomologicalComplex
open scoped Classical

namespace Novikov.AdditiveAdjoint

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

variable {ι κ : Type} [Fintype ι] [Fintype κ]
  (X : ProjectiveChain (C:=C)) (e : ι ↪ ℤ) (o : κ ↪ ℤ)

abbrev foldedObject {α : Type} [Finite α] (r : α → ℤ) := ⨁ fun i => X.X (r i)

def foldedDifferential : foldedObject X e ⟶ foldedObject X o :=
  biproduct.matrix fun i j => X.d (e i) (o j)

def foldedHomotopy (H : Homotopy (𝟙 X) 0) : foldedObject X o ⟶ foldedObject X e :=
  biproduct.matrix fun j i => H.hom (o j) (e i)

omit [HasFiniteBiproducts C] in
theorem differential_homotopy_differential (H : Homotopy (𝟙 X) 0) (i j : ℤ) :
    X.d i j≫H.hom j i≫X.d i j=X.d i j := by
  by_cases hij : (ComplexShape.down ℤ).Rel i j
  · have h := H.comm i
    rw [dNext_eq _ hij,prevD_eq _ (show (ComplexShape.down ℤ).Rel (i+1) i by change i+1=i+1; rfl)] at h
    change 𝟙 (X.X i)=X.d i j≫H.hom j i+H.hom i (i+1)≫X.d (i+1) i+0 at h
    have hh := congrArg (fun t => t≫X.d i j) h
    rw [Category.id_comp,add_comp,add_comp,zero_comp,add_zero,Category.assoc (H.hom i (i+1)),X.d_comp_d,comp_zero,add_zero,Category.assoc] at hh
    exact hh.symm
  · rw [X.shape _ _ hij,zero_comp]

set_option backward.isDefEq.respectTransparency false in
theorem folded_triple_components (H : Homotopy (𝟙 X) 0) (i : ι) (k : κ) :
    biproduct.ι (fun j => X.X (e j)) i≫foldedDifferential X e o≫foldedHomotopy X e o H≫
      foldedDifferential X e o≫biproduct.π (fun j => X.X (o j)) k =
      ∑ j : κ, ∑ l : ι, X.d (e i) (o j)≫H.hom (o j) (e l)≫X.d (e l) (o k) := by
  rw [foldedDifferential,foldedHomotopy,biproduct.ι_matrix_assoc,biproduct.lift_eq]
  simp only [sum_comp,Category.assoc,biproduct.ι_matrix_assoc,biproduct.matrix_π,biproduct.lift_desc,comp_sum]

set_option backward.isDefEq.respectTransparency false in
theorem foldedDifferential_split (H : Homotopy (𝟙 X) 0) :
    foldedDifferential X e o≫foldedHomotopy X e o H≫foldedDifferential X e o=foldedDifferential X e o := by
  apply biproduct.hom_ext'
  intro i
  apply biproduct.hom_ext
  intro k
  simp only [Category.assoc]
  rw [folded_triple_components]
  change _ = biproduct.ι _ i≫biproduct.matrix (fun (j : ι) (l : κ) => X.d (e j) (o l))≫biproduct.π _ k
  rw [biproduct.ι_matrix_assoc,biproduct.lift_π]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single i]
    · exact differential_homotopy_differential X H (e i) (o k)
    · intro l _ hli
      by_cases h : (ComplexShape.down ℤ).Rel (e i) (o k)
      · have hz : ¬ (ComplexShape.down ℤ).Rel (e l) (o k) := by
          intro h'
          exact hli (e.injective (show e l=e i from h'.symm.trans h))
        rw [H.zero _ _ hz,zero_comp,comp_zero]
      · rw [X.shape _ _ h,zero_comp]
    · simp
  · intro j _ hjk
    apply Finset.sum_eq_zero
    intro l _
    by_cases h : (ComplexShape.down ℤ).Rel (e l) (o j)
    · have hz : ¬ (ComplexShape.down ℤ).Rel (e l) (o k) := by
        intro h'
        have h₁ : o j+1=e l := h
        have h₂ : o k+1=e l := h'
        exact hjk (o.injective (by omega))
      rw [X.shape _ _ hz,comp_zero,comp_zero]
    · rw [H.zero _ _ h,zero_comp,comp_zero]
  · simp

end Novikov.AdditiveAdjoint
