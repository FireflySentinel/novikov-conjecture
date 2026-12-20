module

public import Novikov.ClassifyingPullback

@[expose] public section

noncomputable section

open CategoryTheory Opposite Topology
open scoped Simplicial unitInterval

namespace Novikov

universe u

variable {G : Type u} [Group G] {X : TopCat.{u}} {f g : X ⟶ classifyingSpace G}

def classifyingHomotopyBase (H : ContinuousMap.Homotopy f.hom g.hom) :
    C(unitInterval × ClassifyingCover f,RealizationModel (groupNerve G)) :=
  (realizationToModel (groupNerve G)).hom.comp (H.toContinuousMap.comp
    (ContinuousMap.fst.prodMk ((classifyingCoverFirst f).hom.comp ContinuousMap.snd)))

theorem classifyingHomotopyBase_zero (H : ContinuousMap.Homotopy f.hom g.hom) (z : ClassifyingCover f) :
    classifyingHomotopyBase H (0,z) = universalGroupProjection G z.val.2 := by
  change realizationToModel (groupNerve G) (H (0,z.val.1)) = _
  rw [H.apply_zero]
  exact z.property

def classifyingHomotopyLift (H : ContinuousMap.Homotopy f.hom g.hom) :
    C(unitInterval × ClassifyingCover f,UniversalGroupSpace G) :=
  (universalGroupProjection_isCoveringMap G).liftHomotopy
    (classifyingHomotopyBase H) (classifyingCoverSecond f).hom (classifyingHomotopyBase_zero H)

theorem classifyingHomotopyLift_projects (H : ContinuousMap.Homotopy f.hom g.hom)
    (p : unitInterval × ClassifyingCover f) :
    universalGroupProjection G (classifyingHomotopyLift H p) = classifyingHomotopyBase H p :=
  congrFun ((universalGroupProjection_isCoveringMap G).liftHomotopy_lifts _ _ _) p

theorem classifyingHomotopyLift_zero (H : ContinuousMap.Homotopy f.hom g.hom) (z : ClassifyingCover f) :
    classifyingHomotopyLift H (0,z) = z.val.2 :=
  (universalGroupProjection_isCoveringMap G).liftHomotopy_zero _ _ _ z

def classifyingCoverTransport (H : ContinuousMap.Homotopy f.hom g.hom) : C(ClassifyingCover f,ClassifyingCover g) := by
  let F (z : ClassifyingCover f) := (z.val.1,classifyingHomotopyLift H (1,z))
  have hF (z : ClassifyingCover f) : classifyingModelMap g (F z).1 = universalGroupProjection G (F z).2 := by
    rw [classifyingHomotopyLift_projects]
    change classifyingModelMap g z.val.1 = realizationToModel (groupNerve G) (H (1,z.val.1))
    rw [H.apply_one]
    rfl
  have hc : Continuous F := (continuous_fst.comp continuous_subtype_val).prodMk
    ((classifyingHomotopyLift H).continuous.comp (continuous_const.prodMk continuous_id))
  exact ⟨fun z => ⟨F z,hF z⟩,hc.subtype_mk _⟩

theorem classifyingCoverTransport_first (H : ContinuousMap.Homotopy f.hom g.hom) (z : ClassifyingCover f) :
    (classifyingCoverTransport H z).val.1 = z.val.1 := rfl

theorem classifyingCoverTransport_equivariant (H : ContinuousMap.Homotopy f.hom g.hom)
    (k : G) (z : ClassifyingCover f) :
    classifyingCoverTransport H (classifyingCoverTranslate f k z) =
      classifyingCoverTranslate g k (classifyingCoverTransport H z) := by
  let a (t : unitInterval) := classifyingHomotopyLift H (t,classifyingCoverTranslate f k z)
  let b (t : unitInterval) := k • classifyingHomotopyLift H (t,z)
  have ha : Continuous a := (classifyingHomotopyLift H).continuous.comp (continuous_id.prodMk continuous_const)
  have hb : Continuous b := (continuous_const_smul k).comp
    ((classifyingHomotopyLift H).continuous.comp (continuous_id.prodMk continuous_const))
  have hproj : universalGroupProjection G ∘ a = universalGroupProjection G ∘ b := by
    funext t
    change universalGroupProjection G (classifyingHomotopyLift H (t,classifyingCoverTranslate f k z)) =
      universalGroupProjection G (k • classifyingHomotopyLift H (t,z))
    rw [universalGroupProjection_smul,classifyingHomotopyLift_projects,classifyingHomotopyLift_projects]
    rfl
  have h0 : a 0 = b 0 := by
    change classifyingHomotopyLift H (0,classifyingCoverTranslate f k z) = k • classifyingHomotopyLift H (0,z)
    rw [classifyingHomotopyLift_zero,classifyingHomotopyLift_zero]
    rfl
  have h := (universalGroupProjection_isCoveringMap G).eq_of_comp_eq ha hb hproj 0 h0
  exact Subtype.ext (Prod.ext rfl (congrFun h 1))

theorem classifyingCoverTransport_symm_apply (H : ContinuousMap.Homotopy f.hom g.hom) (z : ClassifyingCover f) :
    classifyingCoverTransport H.symm (classifyingCoverTransport H z) = z := by
  let a (t : unitInterval) := classifyingHomotopyLift H.symm (t,classifyingCoverTransport H z)
  let b (t : unitInterval) := classifyingHomotopyLift H (unitInterval.symm t,z)
  have ha : Continuous a := (classifyingHomotopyLift H.symm).continuous.comp (continuous_id.prodMk continuous_const)
  have hb : Continuous b := (classifyingHomotopyLift H).continuous.comp
    (unitInterval.symmHomeomorph.continuous.prodMk continuous_const)
  have hproj : universalGroupProjection G ∘ a = universalGroupProjection G ∘ b := by
    funext t
    change universalGroupProjection G (classifyingHomotopyLift H.symm (t,classifyingCoverTransport H z)) =
      universalGroupProjection G (classifyingHomotopyLift H (unitInterval.symm t,z))
    rw [classifyingHomotopyLift_projects,classifyingHomotopyLift_projects]
    rfl
  have h0 : a 0 = b 0 := by
    change classifyingHomotopyLift H.symm (0,classifyingCoverTransport H z) = classifyingHomotopyLift H (unitInterval.symm 0,z)
    rw [classifyingHomotopyLift_zero,unitInterval.symm_zero]
    rfl
  have h := (universalGroupProjection_isCoveringMap G).eq_of_comp_eq ha hb hproj 0 h0
  apply Subtype.ext
  refine Prod.ext rfl ?_
  exact (congrFun h 1).trans (by simp [b,classifyingHomotopyLift_zero])

def classifyingCoverHomotopyHomeomorph (H : ContinuousMap.Homotopy f.hom g.hom) :
    ClassifyingCover f ≃ₜ ClassifyingCover g where
  toFun := classifyingCoverTransport H
  invFun := classifyingCoverTransport H.symm
  left_inv := classifyingCoverTransport_symm_apply H
  right_inv z := by simpa only [ContinuousMap.Homotopy.symm_symm] using classifyingCoverTransport_symm_apply H.symm z
  continuous_toFun := (classifyingCoverTransport H).continuous
  continuous_invFun := (classifyingCoverTransport H.symm).continuous

def classifyingCoverTransportIso (H : ContinuousMap.Homotopy f.hom g.hom) :
    classifyingCoverTop f ≅ classifyingCoverTop g where
  hom := TopCat.ofHom (classifyingCoverTransport H)
  inv := TopCat.ofHom (classifyingCoverTransport H.symm)
  hom_inv_id := TopCat.ext (classifyingCoverHomotopyHomeomorph H).left_inv
  inv_hom_id := TopCat.ext (classifyingCoverHomotopyHomeomorph H).right_inv

theorem classifyingCoverTransport_simplicialEquivariant (H : ContinuousMap.Homotopy f.hom g.hom)
    (p : ℕ) (k : G) (x : classifyingCoverSingular f _⦋p⦌) :
    (TopCat.toSSet.map (classifyingCoverTransportIso H).hom).app _
        (@SMul.smul G _ ((classifyingCoverSingularAction f).action p).toSMul k x) =
      @SMul.smul G _ ((classifyingCoverSingularAction g).action p).toSMul k
        ((TopCat.toSSet.map (classifyingCoverTransportIso H).hom).app _ x) := by
  have hl : TopCat.ofHom (classifyingCoverTranslate f k) ≫ (classifyingCoverTransportIso H).hom =
      (classifyingCoverTransportIso H).hom ≫ TopCat.ofHom (classifyingCoverTranslate g k) :=
    TopCat.ext (classifyingCoverTransport_equivariant H k)
  have hm := congrArg TopCat.toSSet.map hl
  simp only [Functor.map_comp] at hm
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hm (op ⦋p⦌)) x

theorem classifyingCoverTransport_simplicialSquare (H : ContinuousMap.Homotopy f.hom g.hom) :
    TopCat.toSSet.map (classifyingCoverTransportIso H).hom ≫ classifyingCoverSingularProjection g =
      classifyingCoverSingularProjection f := by
  rw [← Functor.map_comp]
  exact congrArg TopCat.toSSet.map (TopCat.ext (classifyingCoverTransport_first H))

end Novikov
