module

public import Novikov.VanishingSuspension

@[expose] public section

noncomputable section

open Set Filter Topology Matrix
open scoped Matrix Classical

namespace Novikov.Cut

section Maps

variable {Y E D : Type*} [TopologicalSpace Y]
  [TopologicalSpace E] [NonUnitalRing E] [IsTopologicalRing E] [StarRing E] [ContinuousStar E]
  [Module ℂ E] [ContinuousSMul ℂ E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] [StarModule ℂ E]
  [TopologicalSpace D] [NonUnitalRing D] [IsTopologicalRing D] [StarRing D] [ContinuousStar D]
  [Module ℂ D] [ContinuousSMul ℂ D] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [StarModule ℂ D]

def suspensionMapEquiv (e : E ≃⋆ₐ[ℂ] D) (he : Continuous e) (he' : Continuous e.symm) :
    onePointVanishing Y E ≃⋆ₐ[ℂ] onePointVanishing Y D where
  toFun a := ⟨⟨fun y=>e (a.val y),he.comp a.val.continuous⟩,fun x hx=>by
    change e (a.val x)=0
    rw [a.property x hx,map_zero]⟩
  invFun a := ⟨⟨fun y=>e.symm (a.val y),he'.comp a.val.continuous⟩,fun x hx=>by
    change e.symm (a.val x)=0
    rw [a.property x hx,map_zero]⟩
  left_inv a := by apply Subtype.ext; apply ContinuousMap.ext; intro x; exact e.symm_apply_apply _
  right_inv a := by apply Subtype.ext; apply ContinuousMap.ext; intro x; exact e.apply_symm_apply _
  map_add' a b := by apply Subtype.ext; apply ContinuousMap.ext; intro x; exact map_add e _ _
  map_mul' a b := by apply Subtype.ext; apply ContinuousMap.ext; intro x; exact map_mul e _ _
  map_smul' c a := by apply Subtype.ext; apply ContinuousMap.ext; intro x; exact map_smul e _ _
  map_star' a := by apply Subtype.ext; apply ContinuousMap.ext; intro x; exact map_star e _

end Maps

section Pi

variable {Y I : Type*} [TopologicalSpace Y] {F : I→Type*}
  [∀ i, TopologicalSpace (F i)] [∀ i, NonUnitalRing (F i)] [∀ i, IsTopologicalRing (F i)]
  [∀ i, StarRing (F i)] [∀ i, ContinuousStar (F i)] [∀ i, Module ℂ (F i)]
  [∀ i, ContinuousSMul ℂ (F i)] [∀ i, IsScalarTower ℂ (F i) (F i)]
  [∀ i, SMulCommClass ℂ (F i) (F i)] [∀ i, StarModule ℂ (F i)]

def suspensionPiEquiv : onePointVanishing Y (∀ i, F i) ≃⋆ₐ[ℂ] (∀ i, onePointVanishing Y (F i)) where
  toFun a i := ⟨⟨fun y=>a.val y i,(continuous_apply i).comp a.val.continuous⟩,fun y hy=>
    congrArg (fun f : ∀ i, F i=>f i) (a.property y hy)⟩
  invFun a := ⟨⟨fun y i=>(a i).val y,continuous_pi fun i=>(a i).val.continuous⟩,fun y hy=>
    funext fun i=>(a i).property y hy⟩
  left_inv _ := by apply Subtype.ext; apply ContinuousMap.ext; intro y; rfl
  right_inv _ := by funext i; apply Subtype.ext; apply ContinuousMap.ext; intro y; rfl
  map_add' _ _ := by funext i; apply Subtype.ext; apply ContinuousMap.ext; intro y; rfl
  map_mul' _ _ := by funext i; apply Subtype.ext; apply ContinuousMap.ext; intro y; rfl
  map_smul' _ _ := by funext i; apply Subtype.ext; apply ContinuousMap.ext; intro y; rfl
  map_star' _ := by funext i; apply Subtype.ext; apply ContinuousMap.ext; intro y; rfl

end Pi

section Matrix

variable {Y d E : Type*} [TopologicalSpace Y] [Fintype d]
  [TopologicalSpace E] [NonUnitalRing E] [IsTopologicalRing E] [StarRing E] [ContinuousStar E]
  [Module ℂ E] [ContinuousSMul ℂ E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] [StarModule ℂ E]

def matrixSuspensionEntries (a : onePointVanishing Y (Matrix d d E)) : Matrix d d (onePointVanishing Y E) :=
  fun i j=>⟨⟨fun y=>a.val y i j,a.val.continuous.matrix_elem i j⟩,
    fun y hy=>congrArg (fun M : Matrix d d E=>M i j) (a.property y hy)⟩

def matrixSuspensionEquiv : onePointVanishing Y (Matrix d d E) ≃⋆ₐ[ℂ]
    Matrix d d (onePointVanishing Y E) where
  toFun := matrixSuspensionEntries
  invFun a := ⟨⟨fun y i j=>(a i j).val y,continuous_matrix fun i j=>(a i j).val.continuous⟩,
    fun y hy=>Matrix.ext fun i j=>(a i j).property y hy⟩
  left_inv _ := by apply Subtype.ext; apply ContinuousMap.ext; intro y; rfl
  right_inv _ := by ext i j : 1; apply Subtype.ext; apply ContinuousMap.ext; intro y; rfl
  map_add' _ _ := by ext i j : 1; apply Subtype.ext; apply ContinuousMap.ext; intro y; rfl
  map_mul' a b := by
    ext i j : 1
    apply Subtype.ext
    apply ContinuousMap.ext
    intro y
    let g : onePointVanishing Y E →+ E :=
      {toFun := fun f=>f.val y,map_zero' := rfl,map_add' := fun _ _=>rfl}
    change (a.val y*b.val y) i j=g ((matrixSuspensionEntries a*matrixSuspensionEntries b) i j)
    rw [Matrix.mul_apply,Matrix.mul_apply,map_sum]
    rfl
  map_smul' _ _ := by ext i j : 1; apply Subtype.ext; apply ContinuousMap.ext; intro y; rfl
  map_star' _ := by ext i j : 1; apply Subtype.ext; apply ContinuousMap.ext; intro y; rfl

end Matrix

end Novikov.Cut
