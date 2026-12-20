module

public import Novikov.CrossedProduct.CoefficientMap
public import Novikov.NonUnitalPullback
public import Mathlib.Analysis.CStarAlgebra.Spectrum

@[expose] public section

noncomputable section

open Bost Set Topology
open scoped CStarAlgebra

namespace Novikov.KK

section Norm

variable {G A B D : Type*} [Group G]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra D]
  (α : IsometricAction ℂ G A) (β : IsometricAction ℂ G B) (γ : IsometricAction ℂ G D)
  [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar]
  (f : A →⋆ₙₐ[ℂ] D) (g : B →⋆ₙₐ[ℂ] D)

theorem pullbackFst_norm_le (a : pullbackAlgebra f g) : ‖pullbackFst f g a‖ ≤ ‖a‖ :=
  le_max_left _ _

theorem pullbackSnd_norm_le (a : pullbackAlgebra f g) : ‖pullbackSnd f g a‖ ≤ ‖a‖ :=
  le_max_right _ _

theorem isClosed_pullbackAlgebra : IsClosed (pullbackAlgebra f g : Set (A×B)) :=
  isClosed_eq ((map_continuous f).comp continuous_fst) ((map_continuous g).comp continuous_snd)

instance pullbackCStarRing : CStarRing (pullbackAlgebra f g) where
  norm_mul_self_le a := CStarRing.norm_mul_self_le (x:=a.val)

instance pullbackComplete : CompleteSpace (pullbackAlgebra f g) :=
  (isClosed_pullbackAlgebra f g).completeSpace_coe

variable (hf : ∀ k a, f (α k a) = γ k (f a))
  (hg : ∀ k b, g (β k b) = γ k (g b))

def pullbackTranslate (k : G) (a : pullbackAlgebra f g) : pullbackAlgebra f g :=
  ⟨(α k a.val.1, β k a.val.2), by
    change f (α k a.val.1)=g (β k a.val.2)
    rw [hf,hg,a.property]⟩

omit [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] in
theorem pullbackTranslate_one (a : pullbackAlgebra f g) :
    pullbackTranslate α β γ f g hf hg 1 a = a := by
  apply Subtype.ext
  exact Prod.ext (α.one_apply _) (β.one_apply _)

omit [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] in
theorem pullbackTranslate_mul (k l : G) (a : pullbackAlgebra f g) :
    pullbackTranslate α β γ f g hf hg (k*l) a =
      pullbackTranslate α β γ f g hf hg k (pullbackTranslate α β γ f g hf hg l a) := by
  apply Subtype.ext
  exact Prod.ext (α.mul_apply _ _ _) (β.mul_apply _ _ _)

def pullbackTranslateEquiv (k : G) : pullbackAlgebra f g ≃+* pullbackAlgebra f g where
  toFun := pullbackTranslate α β γ f g hf hg k
  invFun := pullbackTranslate α β γ f g hf hg k⁻¹
  left_inv a := by rw [← pullbackTranslate_mul,inv_mul_cancel,pullbackTranslate_one]
  right_inv a := by rw [← pullbackTranslate_mul,mul_inv_cancel,pullbackTranslate_one]
  map_add' a b := Subtype.ext (Prod.ext (map_add (α k) _ _) (map_add (β k) _ _))
  map_mul' a b := Subtype.ext (Prod.ext (map_mul (α k) _ _) (map_mul (β k) _ _))

def pullbackAction : IsometricAction ℂ G (pullbackAlgebra f g) where
  toMonoidHom :=
    { toFun := pullbackTranslateEquiv α β γ f g hf hg
      map_one' := by ext a : 1; exact pullbackTranslate_one α β γ f g hf hg a
      map_mul' k l := by ext a : 1; exact pullbackTranslate_mul α β γ f g hf hg k l a }
  norm_toMonoidHom k a := by
    change max ‖α k a.val.1‖ ‖β k a.val.2‖=max ‖a.val.1‖ ‖a.val.2‖
    rw [α.norm_apply,β.norm_apply]
  smul_toMonoidHom k c a := Subtype.ext (Prod.ext (α.map_smul _ _ _) (β.map_smul _ _ _))

instance pullbackPreservesStar : (pullbackAction α β γ f g hf hg).PreservesStar where
  map_star k a := Subtype.ext (Prod.ext
    (IsometricAction.PreservesStar.map_star (α:=α) k a.val.1)
    (IsometricAction.PreservesStar.map_star (α:=β) k a.val.2))

def crossedF : CrossedProduct α →⋆ₙₐ[ℂ] CrossedProduct γ :=
  CrossedProduct.mapStarCoefficients f (NonUnitalStarAlgHom.norm_apply_le f) hf

def crossedG : CrossedProduct β →⋆ₙₐ[ℂ] CrossedProduct γ :=
  CrossedProduct.mapStarCoefficients g (NonUnitalStarAlgHom.norm_apply_le g) hg

def crossedPullbackFst : CrossedProduct (pullbackAction α β γ f g hf hg) →⋆ₙₐ[ℂ] CrossedProduct α :=
  CrossedProduct.mapStarCoefficients (pullbackFst f g) (pullbackFst_norm_le f g) (fun _ _=>rfl)

def crossedPullbackSnd : CrossedProduct (pullbackAction α β γ f g hf hg) →⋆ₙₐ[ℂ] CrossedProduct β :=
  CrossedProduct.mapStarCoefficients (pullbackSnd f g) (pullbackSnd_norm_le f g) (fun _ _=>rfl)

def crossedPullbackTo (a : CrossedProduct (pullbackAction α β γ f g hf hg)) :
    pullbackAlgebra (crossedF α γ f hf) (crossedG β γ g hg) :=
  ⟨(crossedPullbackFst α β γ f g hf hg a,crossedPullbackSnd α β γ f g hf hg a), by
    apply CrossedProduct.ext
    intro k
    exact (a k).property⟩

def crossedPullbackFrom (b : pullbackAlgebra (crossedF α γ f hf) (crossedG β γ g hg)) :
    CrossedProduct (pullbackAction α β γ f g hf hg) :=
  CrossedProduct.mk (fun k=>⟨(b.val.1 k,b.val.2 k), congrArg (fun a : CrossedProduct γ=>a k) b.property⟩)
    ((b.val.1.summable_norm.add b.val.2.summable_norm).of_nonneg_of_le
      (fun _=>norm_nonneg _) (fun k=>by
        change max ‖b.val.1 k‖ ‖b.val.2 k‖ ≤ ‖b.val.1 k‖+‖b.val.2 k‖
        exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))))

def crossedPullbackEquiv :
    CrossedProduct (pullbackAction α β γ f g hf hg) ≃⋆ₐ[ℂ]
      pullbackAlgebra (crossedF α γ f hf) (crossedG β γ g hg) where
  toFun := crossedPullbackTo α β γ f g hf hg
  invFun := crossedPullbackFrom α β γ f g hf hg
  left_inv a := by ext k : 1; exact Subtype.ext (Prod.ext rfl rfl)
  right_inv b := by apply Subtype.ext; apply Prod.ext <;> apply CrossedProduct.ext <;> intro k <;> rfl
  map_add' a b := Subtype.ext (Prod.ext (map_add (crossedPullbackFst α β γ f g hf hg) _ _)
    (map_add (crossedPullbackSnd α β γ f g hf hg) _ _))
  map_mul' a b := Subtype.ext (Prod.ext (map_mul (crossedPullbackFst α β γ f g hf hg) _ _)
    (map_mul (crossedPullbackSnd α β γ f g hf hg) _ _))
  map_smul' c a := Subtype.ext (Prod.ext (map_smul (crossedPullbackFst α β γ f g hf hg) _ _)
    (map_smul (crossedPullbackSnd α β γ f g hf hg) _ _))
  map_star' a := Subtype.ext (Prod.ext (map_star (crossedPullbackFst α β γ f g hf hg) _)
    (map_star (crossedPullbackSnd α β γ f g hf hg) _))

end Norm

end Novikov.KK
