module

public import Novikov.UniversalSimplicialAction

@[expose] public section

noncomputable section

open CategoryTheory Opposite Convexity
open scoped Classical Simplicial

namespace Novikov

universe u

variable {G : Type u} [Group G] {X Y : TopCat.{u}}

def classifyingModelMap (f : X ⟶ classifyingSpace G) : C(X, RealizationModel (groupNerve G)) :=
  (f ≫ realizationToModel (groupNerve G)).hom

def ClassifyingCover (f : X ⟶ classifyingSpace G) :=
  {z : X × UniversalGroupSpace G // classifyingModelMap f z.1 = universalProjectionMap G z.2}

instance (f : X ⟶ classifyingSpace G) : TopologicalSpace (ClassifyingCover f) :=
  inferInstanceAs (TopologicalSpace {z : X × UniversalGroupSpace G //
    classifyingModelMap f z.1 = universalProjectionMap G z.2})

variable (f : X ⟶ classifyingSpace G)

abbrev classifyingCoverTop : TopCat.{u} := TopCat.of (ClassifyingCover f)

def classifyingCoverFirst : classifyingCoverTop f ⟶ X :=
  TopCat.ofHom ⟨fun z => z.val.1,continuous_fst.comp continuous_subtype_val⟩

def classifyingCoverSecond : classifyingCoverTop f ⟶ TopCat.of (UniversalGroupSpace G) :=
  TopCat.ofHom ⟨fun z => z.val.2,continuous_snd.comp continuous_subtype_val⟩

@[simp] theorem classifyingCover_square :
    classifyingCoverSecond f ≫ TopCat.ofHom (universalProjectionMap G) =
      classifyingCoverFirst f ≫ f ≫ realizationToModel (groupNerve G) := by
  ext z
  exact z.property.symm

def classifyingCoverTranslate (g : G) : C(ClassifyingCover f,ClassifyingCover f) where
  toFun z := ⟨(z.val.1,g • z.val.2),z.property.trans (universalGroupProjection_smul g z.val.2).symm⟩
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_const_smul g).comp (continuous_snd.comp continuous_subtype_val)) |>.subtype_mk _

@[simp] theorem classifyingCoverTranslate_one :
    classifyingCoverTranslate f (1:G) = ContinuousMap.id _ := by
  ext z
  exact Subtype.ext (Prod.ext rfl (one_smul G _))

@[simp] theorem classifyingCoverTranslate_mul (g h : G) :
    classifyingCoverTranslate f (g*h) = (classifyingCoverTranslate f g).comp (classifyingCoverTranslate f h) := by
  ext z
  exact Subtype.ext (Prod.ext rfl (mul_smul g h _))

abbrev classifyingCoverSingular := TopCat.toSSet.obj (classifyingCoverTop f)

abbrev classifyingCoverSingularProjection : classifyingCoverSingular f ⟶ TopCat.toSSet.obj X :=
  TopCat.toSSet.map (classifyingCoverFirst f)

def classifyingCoverSingularAction : SimplicialGroupAction G (classifyingCoverSingular f) where
  action n := {
    smul := fun g s => (TopCat.toSSet.map (TopCat.ofHom (classifyingCoverTranslate f g))).app _ s
    one_smul s := by
      change (TopCat.toSSet.map (TopCat.ofHom (classifyingCoverTranslate f (1:G)))).app _ s=s
      apply ((classifyingCoverTop f).toSSetObjEquiv (op ⦋n⦌)).injective
      let a := (classifyingCoverTop f).toSSetObjEquiv (op ⦋n⦌) s
      change (classifyingCoverTranslate f (1:G)).comp a=a
      rw [classifyingCoverTranslate_one,ContinuousMap.id_comp]
    mul_smul g h s := by
      change (TopCat.toSSet.map (TopCat.ofHom (classifyingCoverTranslate f (g*h)))).app _ s =
        (TopCat.toSSet.map (TopCat.ofHom (classifyingCoverTranslate f g))).app _
          ((TopCat.toSSet.map (TopCat.ofHom (classifyingCoverTranslate f h))).app _ s)
      apply ((classifyingCoverTop f).toSSetObjEquiv (op ⦋n⦌)).injective
      let a := (classifyingCoverTop f).toSSetObjEquiv (op ⦋n⦌) s
      change (classifyingCoverTranslate f (g*h)).comp a =
        (classifyingCoverTranslate f g).comp ((classifyingCoverTranslate f h).comp a)
      rw [classifyingCoverTranslate_mul]
      exact ContinuousMap.comp_assoc .. }
  faceEquivariant n g i s := SSet.δ_naturality_apply (TopCat.toSSet.map
    (TopCat.ofHom (classifyingCoverTranslate f g))) i s

def classifyingCoverLift {n : ℕ} (s : simplexContinuous X n) (t : simplexContinuous (UniversalGroupSpace G) n)
    (h : (universalProjectionMap G).comp t=(classifyingModelMap f).comp s) :
    simplexContinuous (ClassifyingCover f) n where
  toFun z := ⟨(s z,t z),(ContinuousMap.congr_fun h z).symm⟩
  continuous_toFun := (s.continuous.prodMk t.continuous).subtype_mk _

private theorem classifyingCoverSimplex_ext {n : ℕ} {s t : simplexContinuous (ClassifyingCover f) n}
    (h₁ : (classifyingCoverFirst f).hom.comp s=(classifyingCoverFirst f).hom.comp t)
    (h₂ : (classifyingCoverSecond f).hom.comp s=(classifyingCoverSecond f).hom.comp t) : s=t := by
  ext z
  exact Subtype.ext (Prod.ext (ContinuousMap.congr_fun h₁ z) (ContinuousMap.congr_fun h₂ z))

theorem classifyingCoverSingularFreeOrbit :
    FreeSimplicialOrbit (classifyingCoverSingularAction f) (classifyingCoverSingularProjection f) where
  surjective n s := by
    let a := X.toSSetObjEquiv (op ⦋n⦌) s
    obtain ⟨t,ht⟩ := universalSingularSimplex_exists_lift n ((classifyingModelMap f).comp a)
    let b := classifyingCoverLift f a t ht
    refine ⟨((classifyingCoverTop f).toSSetObjEquiv _).symm b,?_⟩
    apply (X.toSSetObjEquiv _).injective
    change (classifyingCoverFirst f).hom.comp ((classifyingCoverTop f).toSSetObjEquiv _
      (((classifyingCoverTop f).toSSetObjEquiv _).symm b))=a
    rw [Equiv.apply_symm_apply]
    rfl
  equivariant n g s := by
    apply (X.toSSetObjEquiv _).injective
    rfl
  orbit n s t h := by
    let a := (classifyingCoverTop f).toSSetObjEquiv (op ⦋n⦌) s
    let b := (classifyingCoverTop f).toSSetObjEquiv (op ⦋n⦌) t
    have h₁ : (classifyingCoverFirst f).hom.comp a=(classifyingCoverFirst f).hom.comp b :=
      congrArg (X.toSSetObjEquiv _) h
    have hs (c : simplexContinuous (ClassifyingCover f) n) :
        (universalProjectionMap G).comp ((classifyingCoverSecond f).hom.comp c) =
          (classifyingModelMap f).comp ((classifyingCoverFirst f).hom.comp c) := by
      ext z
      exact (c z).property.symm
    obtain ⟨g,hg⟩ := universalSingularSimplex_lift_unique_translate n
      ((classifyingCoverSecond f).hom.comp a) ((classifyingCoverSecond f).hom.comp b) (by rw [hs,hs,h₁])
    refine ⟨g,((classifyingCoverTop f).toSSetObjEquiv _).injective ?_⟩
    change (classifyingCoverTranslate f g).comp b=a
    apply classifyingCoverSimplex_ext f
    · exact h₁.symm
    · exact hg.symm
  free n s g h he := by
    let a := (classifyingCoverTop f).toSSetObjEquiv (op ⦋n⦌) s
    have e : (classifyingCoverTranslate f g).comp a=(classifyingCoverTranslate f h).comp a :=
      congrArg ((classifyingCoverTop f).toSSetObjEquiv _) he
    have H := congrArg (fun z : ClassifyingCover f=>z.val.2) (ContinuousMap.congr_fun e (StdSimplex.single 0))
    let : IsCancelSMul G (UniversalGroupSpace G) := (universalGroupProjection_isQuotientCoveringMap G).isCancelSMul
    exact IsCancelSMul.right_cancel' g h _ H

def classifyingCoverMap (h : Y ⟶ X) : classifyingCoverTop (h ≫ f) ⟶ classifyingCoverTop f :=
  TopCat.ofHom ⟨fun z => ⟨(h z.val.1,z.val.2),z.property⟩,
    ((h.hom.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩

@[simp] theorem classifyingCoverMap_first (h : Y ⟶ X) :
    classifyingCoverMap f h ≫ classifyingCoverFirst f=classifyingCoverFirst (h ≫ f) ≫ h := rfl

@[simp] theorem classifyingCoverMap_second (h : Y ⟶ X) :
    classifyingCoverMap f h ≫ classifyingCoverSecond f=classifyingCoverSecond (h ≫ f) := rfl

theorem classifyingCoverMap_translate (h : Y ⟶ X) (g : G) :
    TopCat.ofHom (classifyingCoverTranslate (h ≫ f) g) ≫ classifyingCoverMap f h =
      classifyingCoverMap f h ≫ TopCat.ofHom (classifyingCoverTranslate f g) := rfl

abbrev classifyingCoverFst (z : ClassifyingCover f) : X := z.val.1

def classifyingCoverSecondOn {U : Set (RealizationModel (groupNerve G))}
    (z : {z : ClassifyingCover f // classifyingCoverFst f z ∈ classifyingModelMap f ⁻¹' U}) :
    (universalProjectionMap G) ⁻¹' U :=
  ⟨z.val.val.2,by simpa only [Set.mem_preimage,← z.val.property] using z.property⟩

def classifyingCoverProduct {U : Set (RealizationModel (groupNerve G))}
    {I : Type u} [TopologicalSpace I]
    (H : (universalProjectionMap G ⁻¹' U) ≃ₜ U × I)
    (hH : ∀ z, (H z).1.val=universalProjectionMap G z.val) :
    (classifyingCoverFst f ⁻¹' (classifyingModelMap f ⁻¹' U)) ≃ₜ
      (classifyingModelMap f ⁻¹' U) × I := by
  let h₁ : (classifyingCoverFst f ⁻¹' (classifyingModelMap f ⁻¹' U)) →
      (classifyingModelMap f ⁻¹' U) := fun z=>⟨z.val.val.1,z.property⟩
  let h₂ : (classifyingCoverFst f ⁻¹' (classifyingModelMap f ⁻¹' U)) →
      (universalProjectionMap G ⁻¹' U) := classifyingCoverSecondOn f
  let m : ((classifyingModelMap f ⁻¹' U) × I) → U × I :=
    fun z=> (⟨classifyingModelMap f z.1.val,z.1.property⟩,z.2)
  let k : ((classifyingModelMap f ⁻¹' U) × I) → (universalProjectionMap G ⁻¹' U) := H.symm ∘ m
  have hk (z : (classifyingModelMap f ⁻¹' U) × I) :
      classifyingModelMap f z.1.val = universalProjectionMap G (k z).val := by
    rw [← hH,show H (k z)=m z by simp [k]]
  refine {
    toFun := fun z=>(h₁ z,(H (h₂ z)).2)
    invFun := fun z=>⟨⟨(z.1.val,(k z).val),hk z⟩,z.1.property⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · intro z
    have hp := hH (h₂ z)
    change (H (h₂ z)).1.val=universalProjectionMap G z.val.val.2 at hp
    have hme : m (h₁ z,(H (h₂ z)).2)=H (h₂ z) :=
      Prod.ext (Subtype.ext (z.val.property.trans hp.symm)) rfl
    have he : k (h₁ z,(H (h₂ z)).2)=h₂ z := H.injective ((H.apply_symm_apply _).trans hme)
    exact Subtype.ext (Subtype.ext (Prod.ext rfl (congrArg Subtype.val he)))
  · intro z
    refine Prod.ext ?_ ?_
    · rfl
    · change (H (H.symm (m z))).2=z.2
      exact congrArg Prod.snd (H.apply_symm_apply (m z))
  · have hsub : Continuous (Subtype.val : (classifyingCoverFst f ⁻¹' (classifyingModelMap f ⁻¹' U)) →
        ClassifyingCover f) := continuous_subtype_val
    have hsub' : Continuous (Subtype.val : ClassifyingCover f → X × UniversalGroupSpace G) := continuous_subtype_val
    have h₁' : Continuous h₁ := (continuous_fst.comp (hsub'.comp hsub)).subtype_mk _
    have h₂' : Continuous h₂ := (continuous_snd.comp (hsub'.comp hsub)).subtype_mk _
    exact h₁'.prodMk (continuous_snd.comp (H.continuous.comp h₂'))
  · have hm : Continuous m := ((classifyingModelMap f).continuous.comp
        (continuous_subtype_val.comp continuous_fst)).subtype_mk _ |>.prodMk continuous_snd
    have hc : Continuous fun z => (z.1.val,(k z).val) :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp (H.symm.continuous.comp hm))
    exact (hc.subtype_mk hk).subtype_mk _

theorem classifyingCover_isCoveringMap : IsCoveringMap (classifyingCoverFirst f) := by
  change IsCoveringMap (classifyingCoverFst f)
  intro x
  obtain ⟨hd,U,hx,hU,_,H,hH⟩ := universalGroupProjection_isCoveringMap G (classifyingModelMap f x)
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage ⟨hd, classifyingModelMap f ⁻¹' U,hx,
    hU.preimage (classifyingModelMap f).continuous, ?_,classifyingCoverProduct f H hH,fun _=>rfl⟩
  exact (hU.preimage (classifyingModelMap f).continuous).preimage (continuous_fst.comp continuous_subtype_val)

end Novikov
