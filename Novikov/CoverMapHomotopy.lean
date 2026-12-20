module

public import Novikov.SymmetricSignature
public import Novikov.SingularHomotopy
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Representation HomologicalComplex Opposite
open scoped Classical Simplicial
open unitInterval

namespace Novikov

universe u

variable {G : Type u} [Group G] {X Y : TopCat.{u}}
    (f : X ⟶ classifyingSpace G) (ψ : ContinuousMap.HomotopyEquiv Y X)

abbrev coverBaseTo := TopCat.ofHom ψ.toFun
abbrev coverBaseFrom := TopCat.ofHom ψ.invFun

def coverRightHomotopy : ContinuousMap.Homotopy
    (ContinuousMap.id X) (ψ.toFun.comp ψ.invFun) := ψ.right_inv.some.symm

def coverRightBase : C(I × ClassifyingCover f,X) :=
  (coverRightHomotopy ψ).toContinuousMap.comp
    ((ContinuousMap.fst).prodMk ((classifyingCoverFirst f).hom.comp ContinuousMap.snd))

def coverRightBaseLift : C(I × ClassifyingCover f,UniversalGroupSpace G) :=
  (universalGroupProjection_isCoveringMap G).liftHomotopy
    ((classifyingModelMap f).comp (coverRightBase f ψ)) (classifyingCoverSecond f).hom (by
      intro z
      change classifyingModelMap f (coverRightHomotopy ψ (0,z.val.1))=universalProjectionMap G z.val.2
      rw [(coverRightHomotopy ψ).apply_zero]
      exact z.property)

theorem coverRightBaseLift_lifts (w : I × ClassifyingCover f) :
    universalProjectionMap G (coverRightBaseLift f ψ w)=classifyingModelMap f (coverRightBase f ψ w) := by
  exact congrFun ((universalGroupProjection_isCoveringMap G).liftHomotopy_lifts _ _ _) w

theorem coverRightBaseLift_zero (z : ClassifyingCover f) : coverRightBaseLift f ψ (0,z)=z.val.2 :=
  (universalGroupProjection_isCoveringMap G).liftHomotopy_zero _ _ _ z

theorem coverRightBaseLift_equivariant (g : G) (z : ClassifyingCover f) (t : I) :
    coverRightBaseLift f ψ (t,classifyingCoverTranslate f g z)=g • coverRightBaseLift f ψ (t,z) := by
  let a : C(I,UniversalGroupSpace G) :=
    (coverRightBaseLift f ψ).comp ((ContinuousMap.id I).prodMk (ContinuousMap.const I (classifyingCoverTranslate f g z)))
  let b : C(I,UniversalGroupSpace G) :=
    { toFun := fun t=>g • coverRightBaseLift f ψ (t,z)
      continuous_toFun := (continuous_const_smul g).comp ((coverRightBaseLift f ψ).continuous.comp
        (continuous_id.prodMk continuous_const)) }
  have he : universalGroupProjection G ∘ a=universalGroupProjection G ∘ b := by
    funext t
    change universalProjectionMap G (coverRightBaseLift f ψ (t,classifyingCoverTranslate f g z)) =
      universalProjectionMap G (g • coverRightBaseLift f ψ (t,z))
    change universalGroupProjection G (coverRightBaseLift f ψ (t,classifyingCoverTranslate f g z)) =
      universalGroupProjection G (g • coverRightBaseLift f ψ (t,z))
    rw [universalGroupProjection_smul]
    change universalProjectionMap G (coverRightBaseLift f ψ (t,classifyingCoverTranslate f g z)) =
      universalProjectionMap G (coverRightBaseLift f ψ (t,z))
    rw [coverRightBaseLift_lifts,coverRightBaseLift_lifts]
    rfl
  have h0 : a 0=b 0 := by
    change coverRightBaseLift f ψ (0,classifyingCoverTranslate f g z)=g • coverRightBaseLift f ψ (0,z)
    rw [coverRightBaseLift_zero,coverRightBaseLift_zero]
    rfl
  exact congrFun ((universalGroupProjection_isCoveringMap G).eq_of_comp_eq a.continuous b.continuous he 0 h0) t

def classifyingCoverInverseMap : classifyingCoverTop f ⟶ classifyingCoverTop (coverBaseTo ψ ≫ f) := by
  let F : ClassifyingCover f → Y × UniversalGroupSpace G :=
    fun z => (ψ.invFun z.val.1,coverRightBaseLift f ψ (1,z))
  have hf (z : ClassifyingCover f) : classifyingModelMap (coverBaseTo ψ ≫ f) (F z).1=universalProjectionMap G (F z).2 := by
    change classifyingModelMap f (ψ.toFun (ψ.invFun z.val.1))=universalProjectionMap G (coverRightBaseLift f ψ (1,z))
    rw [coverRightBaseLift_lifts]
    change _ = classifyingModelMap f (coverRightHomotopy ψ (1,z.val.1))
    rw [(coverRightHomotopy ψ).apply_one]
    rfl
  have hc : Continuous F :=
    ((ψ.invFun.continuous.comp continuous_fst).comp continuous_subtype_val).prodMk
      ((coverRightBaseLift f ψ).continuous.comp (continuous_const.prodMk continuous_id))
  exact TopCat.ofHom ⟨fun z=>⟨F z,hf z⟩,hc.subtype_mk _⟩

theorem classifyingCoverInverseMap_equivariant (g : G) (z : ClassifyingCover f) :
    classifyingCoverInverseMap f ψ (classifyingCoverTranslate f g z) =
      classifyingCoverTranslate (coverBaseTo ψ ≫ f) g (classifyingCoverInverseMap f ψ z) := by
  apply Subtype.ext
  exact Prod.ext rfl (coverRightBaseLift_equivariant f ψ g z 1)

def classifyingCoverMap_rightHomotopy :
    ContinuousMap.Homotopy (ContinuousMap.id (ClassifyingCover f))
      ((classifyingCoverInverseMap f ψ ≫ classifyingCoverMap f (coverBaseTo ψ)).hom) where
  toFun w := ⟨(coverRightBase f ψ w,coverRightBaseLift f ψ w),(coverRightBaseLift_lifts f ψ w).symm⟩
  continuous_toFun := ((coverRightBase f ψ).continuous.prodMk (coverRightBaseLift f ψ).continuous).subtype_mk _
  map_zero_left z := by
    apply Subtype.ext
    apply Prod.ext
    · exact (coverRightHomotopy ψ).apply_zero z.val.1
    · exact coverRightBaseLift_zero f ψ z
  map_one_left z := by
    apply Subtype.ext
    apply Prod.ext
    · exact (coverRightHomotopy ψ).apply_one z.val.1
    · rfl

abbrev coverLeftGroupMap := coverBaseTo ψ ≫ f

def coverLeftBase : C(I × ClassifyingCover (coverLeftGroupMap f ψ),Y) :=
  ψ.left_inv.some.toContinuousMap.comp
    ((ContinuousMap.fst).prodMk ((classifyingCoverFirst (coverLeftGroupMap f ψ)).hom.comp ContinuousMap.snd))

abbrev coverLeftStart :=
  classifyingCoverMap f (coverBaseTo ψ) ≫ classifyingCoverInverseMap f ψ

def coverLeftBaseLift : C(I × ClassifyingCover (coverLeftGroupMap f ψ),ClassifyingCover (coverLeftGroupMap f ψ)) :=
  (classifyingCover_isCoveringMap (coverLeftGroupMap f ψ)).liftHomotopy
    (coverLeftBase f ψ) (coverLeftStart f ψ).hom (by
      intro z
      change ψ.left_inv.some (0,z.val.1)=ψ.invFun (ψ.toFun z.val.1)
      exact ψ.left_inv.some.apply_zero z.val.1)

theorem coverLeftBaseLift_lifts (w : I × ClassifyingCover (coverLeftGroupMap f ψ)) :
    (classifyingCoverFirst (coverLeftGroupMap f ψ)) (coverLeftBaseLift f ψ w)=coverLeftBase f ψ w :=
  congrFun ((classifyingCover_isCoveringMap (coverLeftGroupMap f ψ)).liftHomotopy_lifts _ _ _) w

theorem coverLeftBaseLift_zero (z : ClassifyingCover (coverLeftGroupMap f ψ)) :
    coverLeftBaseLift f ψ (0,z)=coverLeftStart f ψ z :=
  (classifyingCover_isCoveringMap (coverLeftGroupMap f ψ)).liftHomotopy_zero _ _ _ z

theorem coverLeftBaseLift_equivariant (g : G) (z : ClassifyingCover (coverLeftGroupMap f ψ)) (t : I) :
    coverLeftBaseLift f ψ (t,classifyingCoverTranslate (coverLeftGroupMap f ψ) g z)=
      classifyingCoverTranslate (coverLeftGroupMap f ψ) g (coverLeftBaseLift f ψ (t,z)) := by
  let Z := coverLeftGroupMap f ψ
  let a : C(I,ClassifyingCover Z) :=
    (coverLeftBaseLift f ψ).comp ((ContinuousMap.id I).prodMk (ContinuousMap.const I (classifyingCoverTranslate Z g z)))
  let b : C(I,ClassifyingCover Z) :=
    (classifyingCoverTranslate Z g).comp ((coverLeftBaseLift f ψ).comp ((ContinuousMap.id I).prodMk (ContinuousMap.const I z)))
  have he : classifyingCoverFirst Z ∘ a=classifyingCoverFirst Z ∘ b := by
    funext t
    change (classifyingCoverFirst Z) (coverLeftBaseLift f ψ (t,classifyingCoverTranslate Z g z)) =
      (classifyingCoverFirst Z) (coverLeftBaseLift f ψ (t,z))
    rw [coverLeftBaseLift_lifts,coverLeftBaseLift_lifts]
    rfl
  have h0 : a 0=b 0 := by
    change coverLeftBaseLift f ψ (0,classifyingCoverTranslate Z g z)=
      classifyingCoverTranslate Z g (coverLeftBaseLift f ψ (0,z))
    rw [coverLeftBaseLift_zero,coverLeftBaseLift_zero]
    change classifyingCoverInverseMap f ψ
       (classifyingCoverTranslate f g (classifyingCoverMap f (coverBaseTo ψ) z)) = _
    exact classifyingCoverInverseMap_equivariant f ψ g _
  exact congrFun ((classifyingCover_isCoveringMap Z).eq_of_comp_eq a.continuous b.continuous he 0 h0) t

def coverLeftEnd : classifyingCoverTop (coverLeftGroupMap f ψ) ⟶ classifyingCoverTop (coverLeftGroupMap f ψ) :=
  TopCat.ofHom ((coverLeftBaseLift f ψ).comp ((ContinuousMap.const _ (1:I)).prodMk (ContinuousMap.id _)))

theorem coverLeftEnd_first : coverLeftEnd f ψ ≫ classifyingCoverFirst (coverLeftGroupMap f ψ)=
    classifyingCoverFirst (coverLeftGroupMap f ψ) := by
  ext z
  exact (coverLeftBaseLift_lifts f ψ (1,z)).trans (ψ.left_inv.some.apply_one z.val.1)

theorem coverLeftEnd_equivariant (g : G) (z : ClassifyingCover (coverLeftGroupMap f ψ)) :
    coverLeftEnd f ψ (classifyingCoverTranslate (coverLeftGroupMap f ψ) g z)=
      classifyingCoverTranslate (coverLeftGroupMap f ψ) g (coverLeftEnd f ψ z) :=
  coverLeftBaseLift_equivariant f ψ g z 1

def classifyingCoverMap_leftHomotopy :
    ContinuousMap.Homotopy (coverLeftStart f ψ).hom (coverLeftEnd f ψ).hom where
  toFun := coverLeftBaseLift f ψ
  continuous_toFun := (coverLeftBaseLift f ψ).continuous
  map_zero_left := coverLeftBaseLift_zero f ψ
  map_one_left _ := rfl

theorem singularMap_comp_eq {U V W : TopCat.{u}} (a : U ⟶ V) (b : V ⟶ W) (c : U ⟶ W)
    (h : a≫b=c) (k : ℕ) (x : (TopCat.toSSet.obj U) _⦋k⦌) :
    (TopCat.toSSet.map b).app _ ((TopCat.toSSet.map a).app _ x)=(TopCat.toSSet.map c).app _ x := by
  have hh := congrArg (TopCat.toSSet.map) h
  rw [TopCat.toSSet.map_comp] at hh
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hh (op ⦋k⦌)) x

theorem coverLeftEnd_simplex_first (k : ℕ) (x : classifyingCoverSingular (coverLeftGroupMap f ψ) _⦋k⦌) :
    (classifyingCoverSingularProjection (coverLeftGroupMap f ψ)).app _
      ((TopCat.toSSet.map (coverLeftEnd f ψ)).app _ x)=
      (classifyingCoverSingularProjection (coverLeftGroupMap f ψ)).app _ x :=
  singularMap_comp_eq _ _ _ (coverLeftEnd_first f ψ) k x

theorem coverLeftEnd_translate_comm (g : G) :
    TopCat.ofHom (classifyingCoverTranslate (coverLeftGroupMap f ψ) g) ≫ coverLeftEnd f ψ =
      coverLeftEnd f ψ ≫ TopCat.ofHom (classifyingCoverTranslate (coverLeftGroupMap f ψ) g) := by
  apply ConcreteCategory.hom_ext
  intro z
  exact coverLeftEnd_equivariant f ψ g z

theorem coverLeftEnd_simplex_equivariant (k : ℕ) (g : G)
    (x : classifyingCoverSingular (coverLeftGroupMap f ψ) _⦋k⦌) :
    (TopCat.toSSet.map (coverLeftEnd f ψ)).app _
      (@SMul.smul G _ ((classifyingCoverSingularAction (coverLeftGroupMap f ψ)).action k).toSMul g x)=
      @SMul.smul G _ ((classifyingCoverSingularAction (coverLeftGroupMap f ψ)).action k).toSMul g
        ((TopCat.toSSet.map (coverLeftEnd f ψ)).app _ x) := by
  let a := TopCat.ofHom (classifyingCoverTranslate (coverLeftGroupMap f ψ) g)
  let b := coverLeftEnd f ψ
  change (TopCat.toSSet.map b).app _ ((TopCat.toSSet.map a).app _ x)=
    (TopCat.toSSet.map a).app _ ((TopCat.toSSet.map b).app _ x)
  exact (singularMap_comp_eq a b (b≫a) (coverLeftEnd_translate_comm f ψ g) k x).trans
    (singularMap_comp_eq b a (b≫a) rfl k x).symm

theorem coverLeftEnd_simplex_bijective (k : ℕ) :
    Function.Bijective ((TopCat.toSSet.map (coverLeftEnd f ψ)).app (op ⦋k⦌)) := by
  let Z := coverLeftGroupMap f ψ
  let T := classifyingCoverSingularFreeOrbit Z
  let A := classifyingCoverSingularAction Z
  let u := TopCat.toSSet.map (coverLeftEnd f ψ)
  have hfirst := coverLeftEnd_simplex_first f ψ k
  have heq := coverLeftEnd_simplex_equivariant f ψ k
  constructor
  · intro x y hxy
    obtain ⟨g,hg⟩ := T.orbit k x y (by rw [←hfirst x,←hfirst y,hxy])
    have hh : @SMul.smul G _ (A.action k).toSMul g (u.app _ y)=u.app _ y := by rw [←heq, hg,hxy]
    have hg1 : g=1 := T.free k (u.app _ y) g 1 (hh.trans ((A.action k).one_smul _).symm)
    rw [hg1] at hg
    exact hg.symm.trans ((A.action k).one_smul _)
  · intro x
    obtain ⟨g,hg⟩ := T.orbit k x (u.app _ x) (hfirst x).symm
    refine ⟨@SMul.smul G _ (A.action k).toSMul g x,?_⟩
    rw [heq,hg]

theorem coverLeftEnd_sSet_isIso : IsIso (TopCat.toSSet.map (coverLeftEnd f ψ)) := by
  let (i : SimplexCategoryᵒᵖ) : IsIso ((TopCat.toSSet.map (coverLeftEnd f ψ)).app i) := by
    let k := i.unop.len
    have hk : i=op ⦋k⦌ := by dsimp [k]
    rw [hk]
    exact (CategoryTheory.isIso_iff_bijective _).mpr (coverLeftEnd_simplex_bijective f ψ k)
  exact NatIso.isIso_of_isIso_app _

theorem coverMap_singular_quasiIso :
    QuasiIso (SSet.chainComplexMap (TopCat.toSSet.map (classifyingCoverMap f (coverBaseTo ψ))) rationalCoefficient.{u}) := by
  let F := TopCat.toSSet.map (classifyingCoverMap f (coverBaseTo ψ))
  let E := TopCat.toSSet.map (classifyingCoverInverseMap f ψ)
  let T := TopCat.toSSet.map (coverLeftEnd f ψ)
  have : IsIso T := coverLeftEnd_sSet_isIso f ψ
  rw [quasiIso_iff]
  intro k
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let a := SSet.homologyMap F rationalCoefficient.{u} k
  let b := SSet.homologyMap E rationalCoefficient.{u} k
  let t := SSet.homologyMap T rationalCoefficient.{u} k
  have : IsIso t := inferInstance
  have h₁ := (singularTopologicalHomotopy (classifyingCoverMap_rightHomotopy f ψ)).congr_homologyMap rationalCoefficient.{u} k
  have h₂ := (singularTopologicalHomotopy (classifyingCoverMap_leftHomotopy f ψ)).congr_homologyMap rationalCoefficient.{u} k
  change SSet.homologyMap (TopCat.toSSet.map (𝟙 (classifyingCoverTop f))) rationalCoefficient.{u} k =
    SSet.homologyMap (TopCat.toSSet.map (classifyingCoverInverseMap f ψ ≫ classifyingCoverMap f (coverBaseTo ψ)))
      rationalCoefficient.{u} k at h₁
  change SSet.homologyMap (TopCat.toSSet.map (classifyingCoverMap f (coverBaseTo ψ) ≫ classifyingCoverInverseMap f ψ))
    rationalCoefficient.{u} k = t at h₂
  rw [TopCat.toSSet.map_id,SSet.homologyMap_id,TopCat.toSSet.map_comp,SSet.homologyMap_comp] at h₁
  rw [TopCat.toSSet.map_comp,SSet.homologyMap_comp] at h₂
  change 𝟙 _=b≫a at h₁
  change a≫b=t at h₂
  let c := b ≫ inv t
  have hc : a≫c=𝟙 _ := by rw [←Category.assoc,h₂,IsIso.hom_inv_id]
  have hcb : c=b := by
    calc
      c = (b≫a)≫c := by rw [←h₁,Category.id_comp]
      _ = b := by rw [Category.assoc,hc,Category.comp_id]
  change IsIso a
  exact ⟨⟨b,by rw [←hcb,hc],h₁.symm⟩⟩

abbrev coverMapChain :=
  equivariantSimplicialMap (classifyingCoverSingularAction (coverBaseTo ψ ≫ f))
    (classifyingCoverSingularAction f) (TopCat.toSSet.map (classifyingCoverMap f (coverBaseTo ψ)))
    (classifyingCoverMap_simplicialEquivariant f (coverBaseTo ψ))

theorem coverMapChain_quasiIso : QuasiIso (coverMapChain f ψ) :=
  equivariantSimplicialMap_quasiIso _ _ _ _ (coverMap_singular_quasiIso f ψ)

theorem coverMapChain_homotopyEquivalences :
    homotopyEquivalences (Rep.{u} ℚ G) (.down ℕ) (coverMapChain f ψ) := by
  let (k : ℕ) : Projective ((equivariantSimplicialComplex
      (classifyingCoverSingularAction (coverBaseTo ψ ≫ f))).X k) :=
    orbitChain_projective (classifyingCoverSingularFreeOrbit (coverBaseTo ψ ≫ f)) k
  let (k : ℕ) : Projective ((equivariantSimplicialComplex (classifyingCoverSingularAction f)).X k) :=
    orbitChain_projective (classifyingCoverSingularFreeOrbit f) k
  exact (ChainComplex.quasiIso_iff_of_projective (coverMapChain f ψ)).mp (coverMapChain_quasiIso f ψ)

def coverMapChainEquiv : HomotopyEquiv
    (equivariantSimplicialComplex (classifyingCoverSingularAction (coverBaseTo ψ ≫ f)))
    (equivariantSimplicialComplex (classifyingCoverSingularAction f)) :=
  Classical.choose (coverMapChain_homotopyEquivalences f ψ)

theorem coverMapChainEquiv_hom : (coverMapChainEquiv f ψ).hom=coverMapChain f ψ :=
  Classical.choose_spec (coverMapChain_homotopyEquivalences f ψ)

end Novikov
