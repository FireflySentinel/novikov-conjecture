module

public import Novikov.ReducedOrbitLDiagram

@[expose] public section

noncomputable section

open CategoryTheory Bost Bost.CrossedProduct
open scoped Classical TensorProduct

namespace Novikov

variable {G S A : Type} [Group G] [MulAction G S] [NonUnitalCStarAlgebra A]
    (α : IsometricAction ℂ G A) [α.PreservesStar]

theorem transportAugmentationLMap_split (n : ℤ) :
    (transportAugmentationLMap (S:=S) α n).comp (transportAugmentationSectionLMap (S:=S) α n)=LinearMap.id := by
  apply TensorProduct.ext'
  intro q x
  let a := AlgebraicTransport.trivialAction (G:=G)
  let b := cstarUnitizationAction α
  let f := transportUnitizationScalar (A:=A)
  let g := transportUnitizationAugmentation (A:=A)
  let hf := transportUnitizationScalar_equivariant α
  let hg := transportUnitizationAugmentation_equivariant α
  change q ⊗ₜ[ℤ] transportCoefficientLMap (S:=S) b a g hg n (transportCoefficientLMap (S:=S) a b f hf n x)=q ⊗ₜ[ℤ] x
  apply congrArg (q ⊗ₜ[ℤ] ·)
  rw [← AddMonoidHom.comp_apply,transportCoefficientLMap_comp]
  have he : g.comp f=StarAlgHom.id ℂ ℂ := by
    ext z
    rfl
  have hcongr (F₁ F₂ : ℂ →⋆ₐ[ℂ] ℂ) (h₁ : ∀ g z, F₁ (a g z)=a g (F₁ z))
      (h₂ : ∀ g z, F₂ (a g z)=a g (F₂ z)) (e : F₁=F₂) :
      transportCoefficientLMap (S:=S) a a F₁ h₁ n=transportCoefficientLMap (S:=S) a a F₂ h₂ n := by
    subst F₂
    rfl
  have hmap := hcongr (g.comp f) (StarAlgHom.id ℂ ℂ) (coefficientCompositeEquivariant a b a f hf g hg) (fun _ _ => rfl) he
  rw [hmap,transportCoefficientLMap_id]
  rfl

theorem transportAugmentationLMap_surjective (n : ℤ) :
    Function.Surjective (transportAugmentationLMap (S:=S) α n) := by
  intro x
  exact ⟨transportAugmentationSectionLMap (S:=S) α n x,DFunLike.congr_fun (transportAugmentationLMap_split α n) x⟩

def transportUnitizationSplitLEquiv (n : ℤ) :
    (ℚ ⊗[ℤ] TransportProjectiveL (S:=S) (cstarUnitizationAction α) n) ≃ₗ[ℤ]
      ReducedTransportRationalL (S:=S) α n ×
        (ℚ ⊗[ℤ] TransportProjectiveL (S:=S) (AlgebraicTransport.trivialAction (G:=G)) n) := by
  let f := transportAugmentationLMap (S:=S) α n
  let s := transportAugmentationSectionLMap (S:=S) α n
  have hs (x) : f (s x)=x := DFunLike.congr_fun (transportAugmentationLMap_split α n) x
  exact {
    toFun x := (⟨x-s (f x),by change f (x-s (f x))=0; rw [map_sub,hs,sub_self]⟩,f x)
    invFun y := y.1.val+s y.2
    map_add' x y := by
      apply Prod.ext
      · apply Subtype.ext
        change x+y-s (f (x+y))=(x-s (f x))+(y-s (f y))
        rw [map_add,map_add]
        abel
      · exact map_add f x y
    map_smul' r x := by
      apply Prod.ext
      · apply Subtype.ext
        change r • x-s (f (r • x))=r • (x-s (f x))
        rw [map_smul,map_smul,smul_sub]
      · exact map_smul f r x
    left_inv x := sub_add_cancel x (s (f x))
    right_inv y := by
      have hz : f y.1.val=0 := y.1.property
      apply Prod.ext
      · apply Subtype.ext
        change y.1.val+s y.2-s (f (y.1.val+s y.2))=y.1.val
        rw [map_add,hz,zero_add,hs,add_sub_cancel_right]
      · change f (y.1.val+s y.2)=y.2
        rw [map_add,hz,zero_add,hs] }

end Novikov
