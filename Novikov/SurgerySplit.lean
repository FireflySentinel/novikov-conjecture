module

public import Novikov.SurgeryExtension

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov

universe u v

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

structure DegreewiseSplit {X E Y : ChainComplex V ℤ} (f : X ⟶ E) (g : E ⟶ Y) where
  retract : ∀ i, E.X i ⟶ X.X i
  sectionHom : ∀ i, Y.X i ⟶ E.X i
  inclusion_retract : ∀ i, f.f i ≫ retract i = 𝟙 _
  section_projection : ∀ i, sectionHom i ≫ g.f i = 𝟙 _
  inclusion_projection : ∀ i, f.f i ≫ g.f i = 0
  section_retract : ∀ i, sectionHom i ≫ retract i = 0
  split_identity : ∀ i, retract i ≫ f.f i + g.f i ≫ sectionHom i = 𝟙 _

namespace DegreewiseSplit

variable {X E Y : ChainComplex V ℤ} {f : X ⟶ E} {g : E ⟶ Y} (s : DegreewiseSplit f g)

def off (i j : ℤ) : Y.X i ⟶ X.X j :=
  s.sectionHom i ≫ E.d i j ≫ s.retract j

omit [HasFiniteBiproducts V] in
theorem section_d (i j : ℤ) :
    s.sectionHom i ≫ E.d i j = s.off i j ≫ f.f j + Y.d i j ≫ s.sectionHom j := by
  have hh := congrArg (fun u : E.X j ⟶ E.X j => (s.sectionHom i ≫ E.d i j) ≫ u)
    (s.split_identity j)
  simp only [comp_add,Category.comp_id] at hh
  calc
    _ = (s.sectionHom i ≫ E.d i j) ≫ (s.retract j ≫ f.f j) +
        (s.sectionHom i ≫ E.d i j) ≫ (g.f j ≫ s.sectionHom j) := hh.symm
    _ = _ := by
      unfold off
      simp only [Category.assoc]
      rw [← g.comm_assoc,← Category.assoc (s.sectionHom i) (g.f i),s.section_projection,Category.id_comp]

omit [HasFiniteBiproducts V] in
theorem d_retract (i j : ℤ) :
    E.d i j ≫ s.retract j = s.retract i ≫ X.d i j + g.f i ≫ s.off i j := by
  have hh := congrArg (fun u : E.X i ⟶ E.X i => u ≫ E.d i j ≫ s.retract j)
    (s.split_identity i)
  simp only [add_comp,Category.id_comp] at hh
  calc
    _ = (s.retract i ≫ f.f i) ≫ E.d i j ≫ s.retract j +
        (g.f i ≫ s.sectionHom i) ≫ E.d i j ≫ s.retract j := hh.symm
    _ = _ := by
      unfold off
      simp only [Category.assoc,f.comm_assoc,s.inclusion_retract,Category.comp_id]

abbrev datum : ExtensionDatum X Y where
  off := s.off
  shape i j hi := by rw [off,E.shape _ _ hi,zero_comp,comp_zero]
  cycle i j k := by
    have ha := congrArg (fun h : Y.X i ⟶ E.X j => h ≫ E.d j k ≫ s.retract k) (s.section_d i j)
    simp only [add_comp,Category.assoc,HomologicalComplex.d_comp_d_assoc,zero_comp,
      f.comm_assoc,s.inclusion_retract,Category.comp_id,off] at ha
    simpa only [Category.assoc,off,comp_zero] using ha.symm

set_option backward.isDefEq.respectTransparency false in
def componentIso (i : ℤ) : (extensionChain s.datum).X i ≅ E.X i where
  hom := biprod.desc (f.f i) (s.sectionHom i)
  inv := biprod.lift (s.retract i) (g.f i)
  hom_inv_id := by
    apply biprod.hom_ext
    · simp only [Category.assoc,biprod.lift_fst,Category.id_comp]
      apply biprod.hom_ext'
      · simp only [biprod.inl_desc_assoc,s.inclusion_retract,biprod.inl_fst]
      · simp only [biprod.inr_desc_assoc,s.section_retract,biprod.inr_fst]
    · simp only [Category.assoc,biprod.lift_snd,Category.id_comp]
      apply biprod.hom_ext'
      · simp only [biprod.inl_desc_assoc,s.inclusion_projection,biprod.inl_snd]
      · simp only [biprod.inr_desc_assoc,s.section_projection,biprod.inr_snd]
  inv_hom_id := by
    calc
      _ = s.retract i ≫ f.f i + g.f i ≫ s.sectionHom i := by simp [biprod.lift_desc]
      _ = _ := s.split_identity i

set_option backward.isDefEq.respectTransparency false in
def chainIso : extensionChain s.datum ≅ E :=
  HomologicalComplex.Hom.isoOfComponents s.componentIso (by
    intro i j _
    change biprod.desc (f.f i) (s.sectionHom i) ≫ E.d i j =
      extensionDifferential s.datum i j ≫ biprod.desc (f.f j) (s.sectionHom j)
    apply biprod.hom_ext'
    · simp only [biprod.inl_desc_assoc,extensionInl_d_assoc,f.comm,biprod.inl_desc]
    · simp only [Category.assoc,biprod.inr_desc_assoc,extensionInr_d_assoc,add_comp,
        biprod.inl_desc,biprod.inr_desc]
      exact s.section_d i j)

set_option backward.isDefEq.respectTransparency false in
theorem chainIso_inclusion : extensionInclusion s.datum ≫ s.chainIso.hom = f := by
  apply HomologicalComplex.Hom.ext
  funext i
  change biprod.inl ≫ biprod.desc (f.f i) (s.sectionHom i) = _
  exact biprod.inl_desc _ _

set_option backward.isDefEq.respectTransparency false in
theorem chainIso_projection : s.chainIso.hom ≫ g = extensionProjection s.datum := by
  apply HomologicalComplex.Hom.ext
  funext i
  change biprod.desc (f.f i) (s.sectionHom i) ≫ g.f i = biprod.snd
  apply biprod.hom_ext'
  · rw [biprod.inl_desc_assoc,s.inclusion_projection,biprod.inl_snd]
  · rw [biprod.inr_desc_assoc,s.section_projection,biprod.inr_snd]

section Contractible

open scoped ZeroObject

variable [HasZeroObject V]

def zeroExtensionDatum (Y : ChainComplex V ℤ) : ExtensionDatum (0 : ChainComplex V ℤ) Y where
  off _ _ := 0
  shape _ _ _ := rfl
  cycle _ _ _ := by simp

set_option backward.isDefEq.respectTransparency false in
def zeroExtensionIso (Y : ChainComplex V ℤ) : extensionChain (zeroExtensionDatum Y) ≅ Y where
  hom := extensionProjection _
  inv := {
    f _ := biprod.inr
    comm' i j _ := by
      change biprod.inr ≫ extensionDifferential (zeroExtensionDatum Y) i j = Y.d i j ≫ biprod.inr
      simp only [extensionInr_d,zeroExtensionDatum,zero_comp,zero_add] }
  hom_inv_id := by
    apply HomologicalComplex.Hom.ext
    funext i
    change biprod.snd ≫ biprod.inr = 𝟙 (((0 : ChainComplex V ℤ).X i) ⊞ Y.X i)
    apply biprod.hom_ext'
    · exact ((HomologicalComplex.eval V (ComplexShape.down ℤ) i).map_isZero
        (isZero_zero (ChainComplex V ℤ))).eq_of_src _ _
    · simp
  inv_hom_id := by
    apply HomologicalComplex.Hom.ext
    funext i
    exact biprod.inr_snd

def homotopyEquivZeroOfContractible {X : ChainComplex V ℤ} (h : Homotopy (𝟙 X) 0) :
    HomotopyEquiv X (0 : ChainComplex V ℤ) where
  hom := 0
  inv := 0
  homotopyHomInvId := (Homotopy.ofEq (by rw [zero_comp])).trans h.symm
  homotopyInvHomId := Homotopy.ofEq ((isZero_zero (ChainComplex V ℤ)).eq_of_src _ _)

set_option backward.isDefEq.respectTransparency false in
def projectionHomotopyEquiv (h : Homotopy (𝟙 X) 0) : HomotopyEquiv E Y := by
  let a := homotopyEquivZeroOfContractible h
  let b := HomotopyEquiv.refl Y
  have hh : ∀ i j, s.datum.off i j ≫ a.hom.f j = b.hom.f i ≫ (zeroExtensionDatum Y).off i j := by
    intro i j
    change s.datum.off i j ≫ 0 = b.hom.f i ≫ 0
    rw [comp_zero,comp_zero]
  let e := (HomotopyEquiv.ofIso s.chainIso.symm).trans
    ((extensionMapHomotopyEquiv s.datum (zeroExtensionDatum Y) a b hh).trans
      (HomotopyEquiv.ofIso (zeroExtensionIso Y)))
  have hu : extensionMap s.datum (zeroExtensionDatum Y) a.hom b.hom hh ≫
      extensionProjection (zeroExtensionDatum Y) = extensionProjection s.datum := by
    apply HomologicalComplex.Hom.ext
    funext i
    change biprod.map (a.hom.f i) (𝟙 _) ≫ biprod.snd = biprod.snd
    rw [biprod.map_snd,Category.comp_id]
  have he : e.hom = g := by
    change s.chainIso.inv ≫ extensionMap s.datum (zeroExtensionDatum Y) a.hom b.hom hh ≫
      extensionProjection (zeroExtensionDatum Y) = g
    rw [hu,← s.chainIso_projection,Iso.inv_hom_id_assoc]
  exact {
    hom := g
    inv := e.inv
    homotopyHomInvId := by rw [← he]; exact e.homotopyHomInvId
    homotopyInvHomId := by rw [← he]; exact e.homotopyInvHomId }

def zeroTailExtensionDatum (X : ChainComplex V ℤ) : ExtensionDatum X (0 : ChainComplex V ℤ) where
  off _ _ := 0
  shape _ _ _ := rfl
  cycle _ _ _ := by simp

set_option backward.isDefEq.respectTransparency false in
def zeroTailExtensionIso (X : ChainComplex V ℤ) : X ≅ extensionChain (zeroTailExtensionDatum X) where
  hom := extensionInclusion _
  inv := {
    f _ := biprod.fst
    comm' i j _ := by
      change biprod.fst ≫ X.d i j = extensionDifferential (zeroTailExtensionDatum X) i j ≫ biprod.fst
      simp only [extensionDifferential_fst,zeroTailExtensionDatum,comp_zero,add_zero] }
  hom_inv_id := by
    apply HomologicalComplex.Hom.ext
    funext i
    exact biprod.inl_fst
  inv_hom_id := by
    apply HomologicalComplex.Hom.ext
    funext i
    change biprod.fst ≫ biprod.inl = 𝟙 (X.X i ⊞ (0 : ChainComplex V ℤ).X i)
    apply biprod.hom_ext'
    · simp
    · exact ((HomologicalComplex.eval V (ComplexShape.down ℤ) i).map_isZero
        (isZero_zero (ChainComplex V ℤ))).eq_of_src _ _

set_option backward.isDefEq.respectTransparency false in
def inclusionHomotopyEquiv (h : Homotopy (𝟙 Y) 0) : HomotopyEquiv X E := by
  let a := HomotopyEquiv.refl X
  let b := (homotopyEquivZeroOfContractible h).symm
  have hh : ∀ i j, (zeroTailExtensionDatum X).off i j ≫ a.hom.f j = b.hom.f i ≫ s.datum.off i j := by
    intro i j
    change (0 : _ ⟶ _) ≫ _ = (0 : _ ⟶ _) ≫ _
    rw [zero_comp,zero_comp]
  let e := (HomotopyEquiv.ofIso (zeroTailExtensionIso X)).trans
    ((extensionMapHomotopyEquiv (zeroTailExtensionDatum X) s.datum a b hh).trans
      (HomotopyEquiv.ofIso s.chainIso))
  have hu : extensionInclusion (zeroTailExtensionDatum X) ≫
      extensionMap (zeroTailExtensionDatum X) s.datum a.hom b.hom hh = extensionInclusion s.datum := by
    apply HomologicalComplex.Hom.ext
    funext i
    change biprod.inl ≫ biprod.map (𝟙 _) (b.hom.f i) = biprod.inl
    rw [biprod.inl_map,Category.id_comp]
  have he : e.hom = f := by
    change extensionInclusion (zeroTailExtensionDatum X) ≫
      extensionMap (zeroTailExtensionDatum X) s.datum a.hom b.hom hh ≫ s.chainIso.hom = f
    rw [← Category.assoc,hu,s.chainIso_inclusion]
  exact {
    hom := f
    inv := e.inv
    homotopyHomInvId := by rw [← he]; exact e.homotopyHomInvId
    homotopyInvHomId := by rw [← he]; exact e.homotopyInvHomId }

end Contractible

end DegreewiseSplit

end Novikov
