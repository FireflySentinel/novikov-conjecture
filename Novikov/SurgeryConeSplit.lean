module

public import Novikov.SurgerySplit
public import Novikov.SurgeryConeQuotient

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex.homotopyCofiber

namespace Novikov

universe u v

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

set_option backward.isDefEq.respectTransparency false in
def coneDiagonalComponent {X Y X' Y' : ChainComplex V ℤ} (f : X ⟶ Y) (f' : X' ⟶ Y')
    (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel i j) (a : X.X j ⟶ X'.X j) (b : Y.X i ⟶ Y'.X i) :
    (HomologicalComplex.homotopyCofiber f).X i ⟶ (HomologicalComplex.homotopyCofiber f').X i :=
  fstX f i j hij ≫ a ≫ inlX f' j i hij + sndX f i ≫ b ≫ inrX f' i

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem coneDiagonalComponent_inl {X Y X' Y' : ChainComplex V ℤ} (f : X ⟶ Y) (f' : X' ⟶ Y')
    (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel i j) (a : X.X j ⟶ X'.X j) (b : Y.X i ⟶ Y'.X i) :
    inlX f j i hij ≫ coneDiagonalComponent f f' i j hij a b = a ≫ inlX f' j i hij := by
  simp only [coneDiagonalComponent,comp_add,inlX_fstX_assoc,inlX_sndX_assoc,zero_comp,add_zero]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem coneDiagonalComponent_inr {X Y X' Y' : ChainComplex V ℤ} (f : X ⟶ Y) (f' : X' ⟶ Y')
    (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel i j) (a : X.X j ⟶ X'.X j) (b : Y.X i ⟶ Y'.X i) :
    inrX f i ≫ coneDiagonalComponent f f' i j hij a b = b ≫ inrX f' i := by
  simp only [coneDiagonalComponent,comp_add,inrX_fstX_assoc,inrX_sndX_assoc,zero_comp,zero_add]

set_option backward.isDefEq.respectTransparency false in
theorem chainConeMap_diagonal {X Y X' Y' : ChainComplex V ℤ}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} (a : X ⟶ X') (b : Y ⟶ Y') (h : f ≫ b = a ≫ f')
    (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel i j) :
    (chainConeMap a b h).f i = coneDiagonalComponent f f' i j hij (a.f j) (b.f i) := by
  apply ext_from_X f j i hij
  · rw [chainConeMap_inl,coneDiagonalComponent_inl]
  · rw [chainConeMap_inr,coneDiagonalComponent_inr]

set_option backward.isDefEq.respectTransparency false in
theorem coneDiagonalComponent_comp {X Y X' Y' X'' Y'' : ChainComplex V ℤ}
    (f : X ⟶ Y) (f' : X' ⟶ Y') (f'' : X'' ⟶ Y'') (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel i j)
    (a : X.X j ⟶ X'.X j) (b : Y.X i ⟶ Y'.X i) (a' : X'.X j ⟶ X''.X j) (b' : Y'.X i ⟶ Y''.X i) :
    coneDiagonalComponent f f' i j hij a b ≫ coneDiagonalComponent f' f'' i j hij a' b' =
      coneDiagonalComponent f f'' i j hij (a≫a') (b≫b') := by
  apply ext_from_X f j i hij
  · simp only [coneDiagonalComponent_inl_assoc,coneDiagonalComponent_inl,Category.assoc]
  · simp only [coneDiagonalComponent_inr_assoc,coneDiagonalComponent_inr,Category.assoc]

set_option backward.isDefEq.respectTransparency false in
theorem coneDiagonalComponent_identity {X Y : ChainComplex V ℤ} (f : X ⟶ Y) (i j : ℤ)
    (hij : (ComplexShape.down ℤ).Rel i j) :
    coneDiagonalComponent f f i j hij (𝟙 _) (𝟙 _) = 𝟙 _ := by
  apply ext_from_X f j i hij
  · rw [coneDiagonalComponent_inl,Category.id_comp]
    exact (Category.comp_id _).symm
  · rw [coneDiagonalComponent_inr,Category.id_comp]
    exact (Category.comp_id _).symm

set_option backward.isDefEq.respectTransparency false in
theorem coneDiagonalComponent_zero {X Y X' Y' : ChainComplex V ℤ} (f : X ⟶ Y) (f' : X' ⟶ Y')
    (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel i j) :
    coneDiagonalComponent f f' i j hij 0 0 = 0 := by
  unfold coneDiagonalComponent
  simp only [zero_comp,comp_zero,add_zero]

set_option backward.isDefEq.respectTransparency false in
theorem coneDiagonalComponent_add {X Y X' Y' : ChainComplex V ℤ} (f : X ⟶ Y) (f' : X' ⟶ Y')
    (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel i j)
    (a a' : X.X j ⟶ X'.X j) (b b' : Y.X i ⟶ Y'.X i) :
    coneDiagonalComponent f f' i j hij (a+a') (b+b') =
      coneDiagonalComponent f f' i j hij a b + coneDiagonalComponent f f' i j hij a' b' := by
  unfold coneDiagonalComponent
  simp only [add_comp,comp_add]
  abel

set_option backward.isDefEq.respectTransparency false in
def coneDegreewiseSplit {X₁ X₂ X₃ Y₁ Y₂ Y₃ : ChainComplex V ℤ}
    {s₁ : X₁ ⟶ X₂} {s₂ : X₂ ⟶ X₃} {t₁ : Y₁ ⟶ Y₂} {t₂ : Y₂ ⟶ Y₃}
    (s : DegreewiseSplit s₁ s₂) (t : DegreewiseSplit t₁ t₂)
    {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} {f₃ : X₃ ⟶ Y₃}
    (h₁ : f₁ ≫ t₁ = s₁ ≫ f₂) (h₂ : f₂ ≫ t₂ = s₂ ≫ f₃) :
    DegreewiseSplit (chainConeMap s₁ t₁ h₁) (chainConeMap s₂ t₂ h₂) where
  retract i := coneDiagonalComponent f₂ f₁ i (i-1) (by change i-1+1=i; omega) (s.retract (i-1)) (t.retract i)
  sectionHom i := coneDiagonalComponent f₃ f₂ i (i-1) (by change i-1+1=i; omega) (s.sectionHom (i-1)) (t.sectionHom i)
  inclusion_retract i := by
    rw [chainConeMap_diagonal s₁ t₁ h₁ i (i-1) (by change i-1+1=i; omega),coneDiagonalComponent_comp,
      s.inclusion_retract,t.inclusion_retract]
    exact coneDiagonalComponent_identity f₁ i (i-1) _
  section_projection i := by
    rw [chainConeMap_diagonal s₂ t₂ h₂ i (i-1) (by change i-1+1=i; omega),coneDiagonalComponent_comp,
      s.section_projection,t.section_projection]
    exact coneDiagonalComponent_identity f₃ i (i-1) _
  inclusion_projection i := by
    rw [chainConeMap_diagonal s₁ t₁ h₁ i (i-1) (by change i-1+1=i; omega),
      chainConeMap_diagonal s₂ t₂ h₂ i (i-1) (by change i-1+1=i; omega),
      coneDiagonalComponent_comp,s.inclusion_projection,t.inclusion_projection]
    exact coneDiagonalComponent_zero f₁ f₃ i (i-1) _
  section_retract i := by
    rw [coneDiagonalComponent_comp,s.section_retract,t.section_retract]
    exact coneDiagonalComponent_zero f₃ f₁ i (i-1) _
  split_identity i := by
    rw [chainConeMap_diagonal s₁ t₁ h₁ i (i-1) (by change i-1+1=i; omega),
      chainConeMap_diagonal s₂ t₂ h₂ i (i-1) (by change i-1+1=i; omega),
      coneDiagonalComponent_comp,coneDiagonalComponent_comp,← coneDiagonalComponent_add,
      s.split_identity,t.split_identity]
    exact coneDiagonalComponent_identity f₂ i (i-1) _

section SplitFiveLemma

variable [HasZeroObject V]

set_option backward.isDefEq.respectTransparency false in
def splitMiddleHomotopyEquiv {X E Y X' E' Y' : ChainComplex V ℤ}
    {f : X ⟶ E} {g : E ⟶ Y} {f' : X' ⟶ E'} {g' : E' ⟶ Y'}
    (s : DegreewiseSplit f g) (s' : DegreewiseSplit f' g')
    (a : HomotopyEquiv X X') (b : E ⟶ E') (c : HomotopyEquiv Y Y')
    (ha : a.hom ≫ f'=f≫b) (hc : b≫g'=g≫c.hom) :
    HomotopyEquiv E E' := by
  let r := coneDegreewiseSplit s s' ha hc
  have h₁ := (chainCone_contractible_iff a.hom).mpr ⟨a,rfl⟩
  have h₂ := (chainCone_contractible_iff c.hom).mpr ⟨c,rfl⟩
  have hm := homotopyContractibleOfEquiv (r.projectionHomotopyEquiv (Classical.choice h₁))
    (Classical.choice h₂)
  let ex := (chainCone_contractible_iff b).mp ⟨hm⟩
  let e := Classical.choose ex
  have he : e.hom=b := Classical.choose_spec ex
  exact {
    hom := b
    inv := e.inv
    homotopyHomInvId := by rw [← he]; exact e.homotopyHomInvId
    homotopyInvHomId := by rw [← he]; exact e.homotopyInvHomId }

end SplitFiveLemma

end Novikov
