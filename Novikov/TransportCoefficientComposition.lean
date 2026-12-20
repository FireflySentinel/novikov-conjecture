module

public import Novikov.TransportCoefficientFunctor

@[expose] public section

noncomputable section

open CategoryTheory Bost Bost.CrossedProduct
open scoped Classical TensorProduct

namespace Novikov

variable {G S A B C : Type} [Group G] [MulAction G S]
    [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C]
    (α : IsometricAction ℂ G A) (β : IsometricAction ℂ G B) (γ : IsometricAction ℂ G C)
    [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar]
    (f : A →⋆ₐ[ℂ] B) (hf : ∀ g a, f (α g a)=β g (f a))
    (g : B →⋆ₐ[ℂ] C) (hg : ∀ h b, g (β h b)=γ h (g b))

include hf hg in
omit [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] in
theorem coefficientCompositeEquivariant (h : G) (a : A) : (g.comp f) (α h a)=γ h ((g.comp f) a) := by
  change g (f (α h a))=γ h (g (f a))
  rw [hf,hg]

theorem transportCoefficientFunctor_comp :
    transportCoefficientFunctor (S:=S) α β f hf ⋙ transportCoefficientFunctor (S:=S) β γ g hg =
    transportCoefficientFunctor (S:=S) α γ (g.comp f) (coefficientCompositeEquivariant α β γ f hf g hg) := by
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem transportCoefficientLMap_comp (n : ℤ) :
    (transportCoefficientLMap (S:=S) β γ g hg n).comp (transportCoefficientLMap (S:=S) α β f hf n) =
    transportCoefficientLMap (S:=S) α γ (g.comp f) (coefficientCompositeEquivariant α β γ f hf g hg) n := by
  let F := transportCoefficientFunctor (S:=S) α β f hf
  let K := transportCoefficientFunctor (S:=S) β γ g hg
  have hF {X Y : TransportCategory.Obj α S} (a : X ⟶ Y) :
      F.map ((transportAdjointData α).adj X Y a)=(transportAdjointData β).adj (F.obj X) (F.obj Y) (F.map a) :=
    transportCoefficientFunctor_adjoint α β f hf a
  have hK {X Y : TransportCategory.Obj β S} (a : X ⟶ Y) :
      K.map ((transportAdjointData β).adj X Y a)=(transportAdjointData γ).adj (K.obj X) (K.obj Y) (K.map a) :=
    transportCoefficientFunctor_adjoint β γ g hg a
  exact (projectiveSymmetricLMap_comp (transportAdjointData α) F K (transportAdjointData β) (transportAdjointData γ) hF hK n).symm

set_option backward.isDefEq.respectTransparency false in
theorem transportCoefficientLMap_id (n : ℤ) :
    transportCoefficientLMap (S:=S) α α (StarAlgHom.id ℂ A) (fun _ _ => rfl) n =
      AddMonoidHom.id (TransportProjectiveL (S:=S) α n) := by
  let F := transportCoefficientFunctor (S:=S) α α (StarAlgHom.id ℂ A) (fun _ _ => rfl)
  have hF : F=𝟭 _ := by
    fapply CategoryTheory.Functor.ext
    · rintro ⟨s⟩
      rfl
    · rintro ⟨x⟩ ⟨y⟩ a
      simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
      apply Subtype.ext
      ext h
      rfl
  unfold transportCoefficientLMap
  exact (projectiveSymmetricLMap_congr (transportAdjointData α) hF (transportAdjointData α)
    (fun a => transportCoefficientFunctor_adjoint α α (StarAlgHom.id ℂ A) (fun _ _ => rfl) a)
    (idAdjointCompatible (transportAdjointData α)) n).trans (projectiveSymmetricLMap_id (transportAdjointData α) n)

end Novikov
