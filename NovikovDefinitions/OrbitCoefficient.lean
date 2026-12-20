module

public import NovikovDefinitions.OrbitTransport
public import NovikovDefinitions.CoefficientLift

@[expose] public section

noncomputable section

open CategoryTheory Bost Bost.CrossedProduct

namespace Novikov

variable {G A : Type*} [Group G] [NonUnitalCStarAlgebra A]
  (α : IsometricAction ℂ G A) [α.PreservesStar]

def actionStarHom (g : G) : A →⋆ₙₐ[ℂ] A where
  toFun := α g
  map_zero' := map_zero _
  map_add' := map_add _
  map_mul' := map_mul _
  map_smul' := α.smul_toMonoidHom g
  map_star' := IsometricAction.PreservesStar.map_star g

def cstarUnitizationActionHom (g : G) : Unitization ℂ A →⋆ₐ[ℂ] Unitization ℂ A :=
  Unitization.starMap (actionStarHom α g)

def cstarUnitizationActionEquiv (g : G) : Unitization ℂ A ≃+* Unitization ℂ A := by
  have hfst (g : G) (a : Unitization ℂ A) : (cstarUnitizationActionHom α g a).fst = a.fst := by
    induction a using Unitization.ind with
    | inl_add_inr r a => simp [cstarUnitizationActionHom,Unitization.algebraMap_eq_inl]
  have hsnd (g : G) (a : Unitization ℂ A) : (cstarUnitizationActionHom α g a).snd = α g a.snd := by
    induction a using Unitization.ind with
    | inl_add_inr r a => simp [cstarUnitizationActionHom,actionStarHom,Unitization.algebraMap_eq_inl]
  have hmul (g h : G) (a : A) : α (g*h) a = α g (α h a) := by
    change α.toMonoidHom (g*h) a = _
    rw [map_mul]
    rfl
  have hone (a : A) : α 1 a = a := by
    change α.toMonoidHom 1 a = a
    rw [map_one]
    rfl
  exact {
  __ := (cstarUnitizationActionHom α g).toRingHom
  invFun := cstarUnitizationActionHom α g⁻¹
  left_inv a := by
    change cstarUnitizationActionHom α g⁻¹ (cstarUnitizationActionHom α g a)=a
    apply Unitization.ext
    · rw [hfst,hfst]
    · rw [hsnd,hsnd,← hmul,inv_mul_cancel,hone]
  right_inv a := by
    change cstarUnitizationActionHom α g (cstarUnitizationActionHom α g⁻¹ a)=a
    apply Unitization.ext
    · rw [hfst,hfst]
    · rw [hsnd,hsnd,← hmul,mul_inv_cancel,hone] }

def cstarUnitizationAction : IsometricAction ℂ G (Unitization ℂ A) := by
  have hfst (g : G) (a : Unitization ℂ A) : (cstarUnitizationActionHom α g a).fst = a.fst := by
    induction a using Unitization.ind with
    | inl_add_inr r a => simp [cstarUnitizationActionHom,Unitization.algebraMap_eq_inl]
  have hsnd (g : G) (a : Unitization ℂ A) : (cstarUnitizationActionHom α g a).snd = α g a.snd := by
    induction a using Unitization.ind with
    | inl_add_inr r a => simp [cstarUnitizationActionHom,actionStarHom,Unitization.algebraMap_eq_inl]
  have hmul (g h : G) (a : A) : α (g*h) a = α g (α h a) := by
    change α.toMonoidHom (g*h) a = _
    rw [map_mul]
    rfl
  have hone (a : A) : α 1 a = a := by
    change α.toMonoidHom 1 a = a
    rw [map_one]
    rfl
  exact {
  toMonoidHom := {
    toFun := cstarUnitizationActionEquiv α
    map_one' := by
      ext a
      · exact hfst 1 a
      · exact (hsnd 1 a).trans (hone a.snd)
    map_mul' g h := by
      ext a
      · change (cstarUnitizationActionHom α (g*h) a).fst=(cstarUnitizationActionHom α g (cstarUnitizationActionHom α h a)).fst
        rw [hfst,hfst,hfst]
      · change (cstarUnitizationActionHom α (g*h) a).snd=(cstarUnitizationActionHom α g (cstarUnitizationActionHom α h a)).snd
        rw [hsnd,hsnd,hsnd,hmul] }
  norm_toMonoidHom g a := NonUnitalStarAlgHom.norm_map (cstarUnitizationActionHom α g)
    (cstarUnitizationActionEquiv α g).injective a
  smul_toMonoidHom g c a := map_smul (cstarUnitizationActionHom α g) c a }

instance cstarUnitizationAction_preservesStar : (cstarUnitizationAction α).PreservesStar where
  map_star g a := map_star (cstarUnitizationActionHom α g) a

def transportUnitizationAugmentation : Unitization ℂ A →⋆ₐ[ℂ] ℂ :=
  { Unitization.fstHom ℂ A with map_star' := Unitization.fst_star }

def transportUnitizationScalar : ℂ →⋆ₐ[ℂ] Unitization ℂ A where
  __ := Algebra.ofId ℂ (Unitization ℂ A)
  map_star' r := by
    change (Unitization.inl (star r) : Unitization ℂ A)=star (Unitization.inl r : Unitization ℂ A)
    exact Unitization.inl_star r

end Novikov

namespace Bost.CrossedProduct

section StarMap

variable {𝕜 G A B : Type*} [RCLike 𝕜] [Group G]
    [NonUnitalNormedRing A] [NonUnitalNormedRing B] [NormedSpace 𝕜 A] [NormedSpace 𝕜 B]
    [CompleteSpace A] [CompleteSpace B] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    [StarRing A] [StarRing B] [CStarRing A] [CStarRing B]
    {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} [α.PreservesStar] [β.PreservesStar]
    (f : A →⋆ₙₐ[𝕜] B) (hf : ∀ a, ‖f a‖ ≤ ‖a‖) (he : ∀ g a, f (α g a) = β g (f a))

def mapStarCoefficients : CrossedProduct α →⋆ₙₐ[𝕜] CrossedProduct β :=
  { mapCoefficients f.toNonUnitalAlgHom hf he with
    map_star' := fun a => by
      apply lp.ext
      funext g
      change f (α g (star (a g⁻¹))) = β g (star (f (a g⁻¹)))
      rw [he, map_star] }

end StarMap

end Bost.CrossedProduct

namespace Novikov

variable {G S A B : Type} [Group G] [MulAction G S]
    [CStarAlgebra A] [CStarAlgebra B]
    (α : IsometricAction ℂ G A) (β : IsometricAction ℂ G B) [α.PreservesStar] [β.PreservesStar]
    (f : A →⋆ₐ[ℂ] B) (hf : ∀ g a, f (α g a)=β g (f a))

def unitalCrossedCoefficientMap : CrossedProduct α →⋆ₙₐ[ℂ] CrossedProduct β :=
  mapStarCoefficients f.toNonUnitalStarAlgHom (NonUnitalStarAlgHom.norm_apply_le f) hf

def transportCoefficientFunctor : TransportCategory.Obj α S ⥤ TransportCategory.Obj β S where
  obj s := ⟨s.point⟩
  map {s t} a := ⟨unitalCrossedCoefficientMap α β f hf a.val,fun g hg => by
    change f (a.val g)=0
    rw [a.property g hg,map_zero]⟩
  map_id _ := Subtype.ext (by
    apply lp.ext
    funext g
    classical
    change f (lp.single (E:=fun _ : G => A) 1 (1 : G) (1 : A) g) = lp.single (E:=fun _ : G => B) 1 (1 : G) (1 : B) g
    by_cases h : g=1
    · subst g
      rw [lp.single_apply_self,lp.single_apply_self,map_one]
    · rw [lp.single_apply_ne (E:=fun _ : G => A) _ _ _ h,lp.single_apply_ne (E:=fun _ : G => B) _ _ _ h,map_zero])
  map_comp a b := Subtype.ext (map_mul _ b.val a.val)

instance transportCoefficientFunctor_additive : (transportCoefficientFunctor (S:=S) α β f hf).Additive where
  map_add := by intros; exact Subtype.ext (map_add _ _ _)

instance transportCoefficientFunctor_linear : (transportCoefficientFunctor (S:=S) α β f hf).Linear ℂ where
  map_smul := by intros; exact Subtype.ext (map_smul _ _ _)

end Novikov
