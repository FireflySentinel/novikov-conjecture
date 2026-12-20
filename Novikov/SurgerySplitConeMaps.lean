module

public import Novikov.SurgeryConeSplit
public import Novikov.SurgeryConeQuotient
public import Novikov.SurgeryDualSplit

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex.homotopyCofiber
open scoped ZeroObject

namespace Novikov

universe u v

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasZeroObject V] [HasFiniteBiproducts V]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

set_option backward.isDefEq.respectTransparency false in
def trivialHeadSplitting (Y : ChainComplex V ℤ) :
    DegreewiseSplit (0 : 0 ⟶ Y) (𝟙 Y) where
  retract _ := 0
  sectionHom _ := 𝟙 _
  inclusion_retract i := ((HomologicalComplex.eval V (ComplexShape.down ℤ) i).map_isZero
    (isZero_zero (ChainComplex V ℤ))).eq_of_src _ _
  section_projection _ := Category.id_comp _
  inclusion_projection _ := zero_comp
  section_retract _ := comp_zero
  split_identity _ := by rw [zero_comp,zero_add,HomologicalComplex.id_f,Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
def trivialTailSplitting (X : ChainComplex V ℤ) :
    DegreewiseSplit (𝟙 X) (0 : X ⟶ 0) where
  retract _ := 𝟙 _
  sectionHom _ := 0
  inclusion_retract _ := Category.id_comp _
  section_projection i := ((HomologicalComplex.eval V (ComplexShape.down ℤ) i).map_isZero
    (isZero_zero (ChainComplex V ℤ))).eq_of_src _ _
  inclusion_projection _ := comp_zero
  section_retract _ := zero_comp
  split_identity _ := by rw [comp_zero,add_zero,HomologicalComplex.id_f,Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
def coneZeroTailIso (X : ChainComplex V ℤ) :
    HomologicalComplex.homotopyCofiber (0 : X ⟶ 0) ≅ degreeShiftUp X where
  hom := coneShiftProjection (0 : X ⟶ 0)
  inv := {
    f i := inlX (0 : X ⟶ (0 : ChainComplex V ℤ)) (i-1) i (by change i-1+1=i; omega)
    comm' i j hij := by
      have hh : j=i-1 := by have h₀ : j+1=i := hij; omega
      obtain rfl := hh
      let k := i-1-1
      have hjk : (ComplexShape.down ℤ).Rel (i-1) k := by change i-1-1+1=i-1; omega
      change inlX (0 : X ⟶ (0 : ChainComplex V ℤ)) (i-1) i hij ≫
        HomologicalComplex.homotopyCofiber.d (0 : X ⟶ 0) i (i-1) =
          (-X.d (i-1) k) ≫ inlX (0 : X ⟶ 0) k (i-1) hjk
      rw [inlX_d _ i (i-1) k hij hjk,HomologicalComplex.zero_f,zero_comp,add_zero,neg_comp] }
  hom_inv_id := by
    apply HomologicalComplex.Hom.ext
    funext i
    let j := i-1
    have h : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
    change fstX (0 : X ⟶ 0) i j h ≫ inlX (0 : X ⟶ 0) j i h = 𝟙 _
    apply ext_from_X (0 : X ⟶ 0) j i h
    · rw [inlX_fstX_assoc]
      exact (Category.comp_id _).symm
    · exact ((HomologicalComplex.eval V (ComplexShape.down ℤ) i).map_isZero
        (isZero_zero (ChainComplex V ℤ))).eq_of_src _ _
  inv_hom_id := by
    apply HomologicalComplex.Hom.ext
    funext i
    exact inlX_fstX (0 : X ⟶ 0) (i-1) i _

set_option backward.isDefEq.respectTransparency false in
def coneSplitEpiKernelEquiv {X E Y : ChainComplex V ℤ} {f : X ⟶ E} {g : E ⟶ Y}
    (s : DegreewiseSplit f g) : HomotopyEquiv (degreeShiftUp X) (HomologicalComplex.homotopyCofiber g) := by
  have h₁ : (0 : X ⟶ (0 : ChainComplex V ℤ)) ≫ (0 : 0 ⟶ Y) = f ≫ g := by
    apply HomologicalComplex.Hom.ext
    funext i
    change (0 : X.X i ⟶ _) ≫ (0 : _ ⟶ Y.X i) = f.f i ≫ g.f i
    rw [zero_comp,s.inclusion_projection]
  have h₂ : g ≫ 𝟙 Y = g ≫ 𝟙 Y := rfl
  let δ := coneDegreewiseSplit s (trivialHeadSplitting Y) h₁ h₂
  have hc := (chainCone_contractible_iff (𝟙 Y)).mpr ⟨HomotopyEquiv.refl Y,rfl⟩
  exact (HomotopyEquiv.ofIso (coneZeroTailIso X).symm).trans
    (δ.inclusionHomotopyEquiv (Classical.choice hc))

set_option backward.isDefEq.respectTransparency false in
theorem coneSplitEpiKernelEquiv_component {X E Y : ChainComplex V ℤ} {f : X ⟶ E} {g : E ⟶ Y}
    (s : DegreewiseSplit f g) (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel i j) :
    (coneSplitEpiKernelEquiv s).hom.f i =
      eqToHom (congrArg X.X (show i-1=j by have h : j+1=i := hij; omega)) ≫
        f.f j ≫ inlX g j i hij := by
  have hh : j=i-1 := by have h : j+1=i := hij; omega
  cases hh
  change inlX (0 : X ⟶ 0) (i-1) i hij ≫ (chainConeMap f (0 : 0 ⟶ Y) _).f i =
    eqToHom (rfl : X.X (i-1)=X.X (i-1)) ≫ f.f (i-1) ≫ inlX g (i-1) i hij
  rw [chainConeMap_inl,eqToHom_refl,Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
def coneSplitMonoQuotientMap {X E Y : ChainComplex V ℤ} {f : X ⟶ E} {g : E ⟶ Y}
    (s : DegreewiseSplit f g) : HomologicalComplex.homotopyCofiber f ⟶ Y :=
  desc f g (Homotopy.ofEq (by
    apply HomologicalComplex.Hom.ext
    funext i
    exact s.inclusion_projection i))

omit [HasZeroObject V] in
@[reassoc]
theorem coneSplitMonoQuotientMap_inl {X E Y : ChainComplex V ℤ} {f : X ⟶ E} {g : E ⟶ Y}
    (s : DegreewiseSplit f g) {i j : ℤ} (hij : (ComplexShape.down ℤ).Rel i j) :
    inlX f j i hij ≫ (coneSplitMonoQuotientMap s).f i = 0 :=
  inlX_desc_f _ _ _ _ _ hij

omit [HasZeroObject V] in
@[reassoc]
theorem coneSplitMonoQuotientMap_inr {X E Y : ChainComplex V ℤ} {f : X ⟶ E} {g : E ⟶ Y}
    (s : DegreewiseSplit f g) (i : ℤ) :
    inrX f i ≫ (coneSplitMonoQuotientMap s).f i = g.f i :=
  inrX_desc_f _ _ _ _

set_option backward.isDefEq.respectTransparency false in
omit [HasZeroObject V] in
theorem coneSplitMonoQuotientMap_equiv {X E Y : ChainComplex V ℤ} {f : X ⟶ E} {g : E ⟶ Y}
    (s : DegreewiseSplit f g) : HomologicalComplex.homotopyEquivalences _ _ (coneSplitMonoQuotientMap s) := by
  have h := s.chainIso_inclusion.trans (Category.id_comp f).symm
  let e := chainConeMapHomotopyEquiv (HomotopyEquiv.refl X) (HomotopyEquiv.ofIso s.chainIso) h
  let e' := extensionConeQuotientHomotopyEquiv s.datum
  have he : e.hom ≫ coneSplitMonoQuotientMap s = e'.hom := by
    apply HomologicalComplex.Hom.ext
    funext i
    let j := i-1
    have hij : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
    change (chainConeMap (𝟙 X) s.chainIso.hom h).f i ≫ (coneSplitMonoQuotientMap s).f i =
      (extensionConeQuotient s.datum).f i
    apply ext_from_X (extensionInclusion s.datum) j i hij
    · rw [chainConeMap_inl_assoc,coneSplitMonoQuotientMap_inl,comp_zero,extensionConeQuotient_inl]
    · rw [chainConeMap_inr_assoc,coneSplitMonoQuotientMap_inr,extensionConeQuotient_inr]
      exact congrArg (fun k : extensionChain s.datum ⟶ Y => k.f i) s.chainIso_projection
  let q := e.symm.trans e'
  have hh : Homotopy q.hom (coneSplitMonoQuotientMap s) := by
    change Homotopy (e.inv ≫ e'.hom) (coneSplitMonoQuotientMap s)
    rw [← he,← Category.assoc]
    exact (e.homotopyInvHomId.compRight (coneSplitMonoQuotientMap s)).trans (Homotopy.ofEq (Category.id_comp _))
  exact ⟨q.copy hh,rfl⟩

end Novikov
