module

public import Novikov.Vanishing
public import Mathlib.Data.Matrix.Block

@[expose] public section

noncomputable section

open scoped Classical
open Matrix

namespace Bost.CrossedProduct

variable {G A X ι : Type*} [Group G] [MulAction G X] [Fintype ι]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [CompleteSpace A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] [CStarRing A]
  (α : IsometricAction ℂ G A) [α.PreservesStar]

def rowOrbit (x : ι → X) (i : ι) : MulAction.orbitRel.Quotient G X :=
  Quotient.mk (MulAction.orbitRel G X) (x i)

abbrev RowOrbits (x : ι → X) := Set.range (rowOrbit (G := G) x)

instance (x : ι → X) : Fintype (RowOrbits (G := G) x) := Fintype.ofFinite _

def rowComponent (x : ι → X) (i : ι) : RowOrbits (G := G) x := ⟨rowOrbit (G := G) x i, ⟨i,rfl⟩⟩

abbrev ComponentRows (x : ι → X) (c : RowOrbits (G := G) x) := {i : ι // rowComponent (G := G) x i=c}

instance (x : ι → X) (c : RowOrbits (G := G) x) : Fintype (ComponentRows (G := G) x c) := Fintype.ofFinite _

omit [Fintype ι] in
theorem same_component_iff (x : ι → X) (i j : ι) :
    rowComponent (G := G) x i = rowComponent (G := G) x j ↔ ∃ g : G, g • x j=x i := by
  rw [Subtype.ext_iff]
  exact Quotient.eq

theorem matching_cross_component_zero (x : ι → X) (M : matchingAlgebra α x) {i j : ι}
    (h : rowComponent (G := G) x i ≠ rowComponent (G := G) x j) : M.val i j=0 := by
  ext g
  exact M.property i j g (fun hg => h ((same_component_iff x i j).mpr ⟨g,hg⟩))

def componentLabels (x : ι → X) (c : RowOrbits (G := G) x) : ComponentRows (G := G) x c → X :=
  x ∘ Subtype.val

def orbitRestriction (x : ι → X) (M : matchingAlgebra α x) (c : RowOrbits (G := G) x) :
    matchingAlgebra α (componentLabels (G := G) x c) :=
  ⟨M.val.submatrix Subtype.val Subtype.val, fun i j => M.property i.val j.val⟩

def orbitAssembleMatrix (x : ι → X) (P : ∀ c : RowOrbits (G := G) x,
    matchingAlgebra α (componentLabels (G := G) x c)) : Matrix ι ι (CrossedProduct α) :=
  (blockDiagonal' (fun c => (P c).val)).submatrix
    (Equiv.sigmaFiberEquiv (rowComponent (G := G) x)).symm (Equiv.sigmaFiberEquiv (rowComponent (G := G) x)).symm

theorem orbitAssembleMatrix_apply (x : ι → X) (P : ∀ c : RowOrbits (G := G) x,
    matchingAlgebra α (componentLabels (G := G) x c)) (i j : ι) :
    orbitAssembleMatrix α x P i j =
    if h : rowComponent (G := G) x i = rowComponent (G := G) x j then (P (rowComponent (G := G) x i)).val ⟨i,rfl⟩ ⟨j,h.symm⟩ else 0 := by
  simp [orbitAssembleMatrix,Equiv.sigmaFiberEquiv,Matrix.blockDiagonal'_apply]
  have aux {a b : RowOrbits (G := G) x} (h : a=b) (j : ι)
      (hj : rowComponent (G := G) x j=b) :
      cast (congrArg (ComponentRows (G := G) x) h.symm) (⟨j,hj⟩ : ComponentRows (G := G) x b) =
        ⟨j,hj.trans h.symm⟩ := by
    subst b
    rfl
  split_ifs with h
  · rw [aux h j rfl]
  · rfl

def orbitAssemble (x : ι → X) (P : ∀ c : RowOrbits (G := G) x,
    matchingAlgebra α (componentLabels (G := G) x c)) : matchingAlgebra α x :=
  ⟨orbitAssembleMatrix α x P, by
    intro i j g hg
    rw [orbitAssembleMatrix_apply]
    split_ifs with h
    · exact (P (rowComponent (G := G) x i)).property ⟨i,rfl⟩ ⟨j,h.symm⟩ g hg
    · rfl⟩

theorem orbitAssembleMatrix_restrict (x : ι → X) (M : matchingAlgebra α x) :
    orbitAssemble α x (orbitRestriction α x M)=M := by
  apply Subtype.ext
  ext i j : 1
  change orbitAssembleMatrix α x (orbitRestriction α x M) i j=M.val i j
  rw [orbitAssembleMatrix_apply]
  split_ifs with h
  · rfl
  · exact (matching_cross_component_zero α x M h).symm

theorem orbitRestriction_assemble (x : ι → X) (P : ∀ c : RowOrbits (G := G) x,
    matchingAlgebra α (componentLabels (G := G) x c)) :
    orbitRestriction α x (orbitAssemble α x P)=P := by
  funext c
  apply Subtype.ext
  ext i j : 1
  change orbitAssembleMatrix α x P i.val j.val=(P c).val i j
  rw [orbitAssembleMatrix_apply]
  have h : rowComponent (G := G) x i.val=rowComponent (G := G) x j.val := i.property.trans j.property.symm
  rw [dite_eq_left h]
  obtain ⟨i,hi⟩ := i
  obtain ⟨j,hj⟩ := j
  dsimp at hi hj ⊢
  subst c
  rfl

def orbitBlockEquiv (x : ι → X) :
    (∀ c : RowOrbits (G := G) x, matchingAlgebra α (componentLabels (G := G) x c)) ≃⋆ₐ[ℂ] matchingAlgebra α x where
  toFun := orbitAssemble α x
  invFun := orbitRestriction α x
  left_inv := orbitRestriction_assemble α x
  right_inv := orbitAssembleMatrix_restrict α x
  map_add' P Q := by
    apply Subtype.ext
    change orbitAssembleMatrix α x (P+Q)=orbitAssembleMatrix α x P+orbitAssembleMatrix α x Q
    ext i j : 1
    simp [orbitAssembleMatrix_apply]
    split_ifs <;> simp
  map_mul' P Q := by
    apply Subtype.ext
    change orbitAssembleMatrix α x (P*Q)=orbitAssembleMatrix α x P*orbitAssembleMatrix α x Q
    simp only [orbitAssembleMatrix,submatrix_mul_equiv,← blockDiagonal'_mul]
    rfl
  map_star' P := by
    apply Subtype.ext
    change orbitAssembleMatrix α x (star P)=(orbitAssembleMatrix α x P)ᴴ
    simp only [orbitAssembleMatrix,conjTranspose_submatrix,blockDiagonal'_conjTranspose]
    rfl
  map_smul' a P := by
    apply Subtype.ext
    change orbitAssembleMatrix α x (a • P)=a • orbitAssembleMatrix α x P
    ext i j : 1
    simp [orbitAssembleMatrix_apply]

def componentRepresentative (x : ι → X) (c : RowOrbits (G := G) x) : ι :=
  Classical.choose c.property

omit [Fintype ι] in
theorem componentRepresentative_mem (x : ι → X) (c : RowOrbits (G := G) x) :
    rowComponent (G := G) x (componentRepresentative (G := G) x c) = c :=
  Subtype.ext (Classical.choose_spec c.property)

def componentTranslation (x : ι → X) (c : RowOrbits (G := G) x) (i : ComponentRows (G := G) x c) : G :=
  Classical.choose ((same_component_iff x i.val (componentRepresentative (G := G) x c)).mp
    (i.property.trans (componentRepresentative_mem (G := G) x c).symm))

omit [Fintype ι] in
theorem componentTranslation_smul (x : ι → X) (c : RowOrbits (G := G) x) (i : ComponentRows (G := G) x c) :
    componentTranslation (G := G) x c i • x (componentRepresentative (G := G) x c) = componentLabels (G := G) x c i :=
  Classical.choose_spec ((same_component_iff x i.val (componentRepresentative (G := G) x c)).mp
    (i.property.trans (componentRepresentative_mem (G := G) x c).symm))

set_option backward.isDefEq.respectTransparency false in
def stabilizerMatrixAlgEquiv (x : X) (s : ι → G) :
    matchingAlgebra α (fun i => s i • x) ≃⋆ₐ[ℂ]
      Matrix ι ι (CrossedProduct (α.restrict (MulAction.stabilizer G x).subtype)) :=
  ({ (stabilizerMatrixEquiv α x s).symm with
    map_smul' := by
      intro c M
      apply Subtype.ext
      ext i j : 1
      apply Bost.CrossedProduct.ext
      intro g
      change translate α (s i)⁻¹ (s j)⁻¹
        (extend (MulAction.stabilizer G x).subtype Subtype.val_injective (c • M i j)) g =
        c • translate α (s i)⁻¹ (s j)⁻¹
          (extend (MulAction.stabilizer G x).subtype Subtype.val_injective (M i j)) g
      rw [extend_smul]
      simp [translate_apply] } : _ ≃⋆ₐ[ℂ] _).symm

def componentStabilizerEquiv (x : ι → X) (c : RowOrbits (G := G) x) :
    matchingAlgebra α (componentLabels (G := G) x c) ≃⋆ₐ[ℂ]
      Matrix (ComponentRows (G := G) x c) (ComponentRows (G := G) x c)
        (CrossedProduct (α.restrict (MulAction.stabilizer G (x (componentRepresentative (G := G) x c))).subtype)) := by
  have h : (fun i => componentTranslation (G := G) x c i • x (componentRepresentative (G := G) x c)) =
    componentLabels (G := G) x c := funext (componentTranslation_smul x c)
  rw [← h]
  exact stabilizerMatrixAlgEquiv α _ _

end Bost.CrossedProduct
