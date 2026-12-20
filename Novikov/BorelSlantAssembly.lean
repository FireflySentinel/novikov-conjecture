module

public import Novikov.BorelSlantAugmentation

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open scoped Simplicial Classical

namespace Novikov

open RationalStableSemiSimplicialData

def homologyModel (K : ChainComplex (ModuleCat.{1} ℚ) ℤ) : ChainComplex (ModuleCat.{1} ℚ) ℤ where
  X j := K.homology j
  d _ _ := 0

theorem exists_homologyModel_map (K : ChainComplex (ModuleCat.{1} ℚ) ℤ) :
    ∃ (i : homologyModel K ⟶ K) (s : ∀ j, K.homology j ⟶ K.cycles j),
      (∀ j, s j ≫ K.homologyπ j = 𝟙 _) ∧ (∀ j, i.f j = s j ≫ K.iCycles j) ∧ QuasiIso i := by
  have hs (j : ℤ) : ∃ s : K.homology j ⟶ K.cycles j, s ≫ K.homologyπ j = 𝟙 _ := by
    have hsurj : Function.Surjective (K.homologyπ j).hom :=
      (ModuleCat.epi_iff_surjective (K.homologyπ j)).mp inferInstance
    have : Module.Free ℚ (K.homology j) :=
      Module.Free.of_basis (Module.Basis.ofVectorSpace ℚ (K.homology j))
    have : Module.Projective ℚ (K.homology j) := Module.Projective.of_free
    obtain ⟨h, hh⟩ := (K.homologyπ j).hom.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr hsurj)
    exact ⟨ModuleCat.ofHom h, ModuleCat.hom_ext hh⟩
  choose s hs using hs
  let i : homologyModel K ⟶ K :=
    { f := fun j => s j ≫ K.iCycles j
      comm' := fun a b _ => by
        change (s a ≫ K.iCycles a) ≫ K.d a b = 0 ≫ (s b ≫ K.iCycles b)
        rw [Category.assoc, K.iCycles_d, comp_zero, zero_comp] }
  refine ⟨i, s, hs, fun j => rfl, ⟨fun j => (quasiIsoAt_iff_isIso_homologyMap _ _).mpr ?_⟩⟩
  have hd (a b : ℤ) : (homologyModel K).d a b = 0 := rfl
  have hI : IsIso ((homologyModel K).iCycles j) :=
    (homologyModel K).isIso_iCycles j _ rfl (hd _ _)
  have hP : IsIso ((homologyModel K).homologyπ j) :=
    (homologyModel K).isIso_homologyπ _ j rfl (hd _ _)
  have hc : cyclesMap i j = (homologyModel K).iCycles j ≫ s j := by
    refine (cancel_mono (K.iCycles j)).1 ?_
    rw [cyclesMap_i]
    exact (Category.assoc _ _ _).symm
  have h : (homologyModel K).homologyπ j ≫ homologyMap i j = (homologyModel K).iCycles j := by
    rw [homologyπ_naturality, hc]
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun t => (homologyModel K).iCycles j ≫ t) (hs j)).trans (Category.comp_id _))
  have h2 : IsIso ((homologyModel K).homologyπ j ≫ homologyMap i j) := h.symm ▸ hI
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ ((homologyModel K).homologyπ j) (homologyMap i j) hP h2

theorem rationalSpectrumBar_const_eq_of_single {C : Type} [Category.{0} C]
    {K : ChainComplex (ModuleCat.{1} ℚ) ℤ} {j₀ : ℤ} {A : ModuleCat.{1} ℚ}
    (f g : K ⟶ (HomologicalComplex.single (ModuleCat.{1} ℚ) (ComplexShape.down ℤ) j₀).obj A)
    (h : homologyMap f j₀ = homologyMap g j₀) (d : ℤ) :
    homologyMap (rationalSpectrumBarNatMap.{0, 1} ((Functor.const C).map f)) d =
      homologyMap (rationalSpectrumBarNatMap.{0, 1} ((Functor.const C).map g)) d := by
  obtain ⟨i, s, hs, hi, hq⟩ := exists_homologyModel_map K
  let S := (HomologicalComplex.single (ModuleCat.{1} ℚ) (ComplexShape.down ℤ) j₀).obj A
  have hfg : i ≫ f = i ≫ g := by
    refine to_single_hom_ext ?_
    have hd (a b : ℤ) : S.d a b = 0 := single_obj_d _ _ _ _ _
    have : IsIso (S.homologyπ j₀) := S.isIso_homologyπ _ j₀ rfl (hd _ _)
    have key (φ : K ⟶ S) : (s j₀ ≫ cyclesMap φ j₀) ≫ S.homologyπ j₀ = homologyMap φ j₀ := by
      rw [Category.assoc, ← homologyπ_naturality, ← Category.assoc, hs, Category.id_comp]
    have he : s j₀ ≫ cyclesMap f j₀ = s j₀ ≫ cyclesMap g j₀ :=
      (cancel_mono (S.homologyπ j₀)).1 (by rw [key, key, h])
    have hk : (s j₀ ≫ K.iCycles j₀) ≫ f.f j₀ = (s j₀ ≫ K.iCycles j₀) ≫ g.f j₀ := by
      rw [Category.assoc, Category.assoc, ← cyclesMap_i, ← cyclesMap_i, ← Category.assoc,
        ← Category.assoc, he]
    rw [comp_f, comp_f, hi]
    exact hk
  have : QuasiIso (rationalSpectrumBarNatMap.{0, 1} ((Functor.const C).map i)) :=
    rationalSpectrumBarNatMap_quasiIso.{0, 1} _ (fun _ => hq)
  have : IsIso (homologyMap (rationalSpectrumBarNatMap.{0, 1} ((Functor.const C).map i)) d) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp (this.quasiIsoAt d)
  refine (cancel_epi (homologyMap
    (rationalSpectrumBarNatMap.{0, 1} ((Functor.const C).map i)) d)).1 ?_
  rw [← homologyMap_comp, ← homologyMap_comp, rationalSpectrumBarNatMap_comp,
    rationalSpectrumBarNatMap_comp, ← Functor.map_comp, ← Functor.map_comp, hfg]

variable (G : Type) [Group G] (k : ℤ) {Z : Type} [TopologicalSpace Z] (m : ℕ)
  (l : C(OAI.Topology.SingularHomology.Simplex m, Z) → ℚ)
  (hl : ∀ s : C(OAI.Topology.SingularHomology.Simplex (m+1), Z),
    ∑ i ∈ Finset.range (m+2), (-1:ℚ)^i * l (singularAct (skipFace m i) s) = 0)

variable (Z) in
def borelSliceFamily :
    (Orbit.TrivialOrbits G).FullSubcategory ⥤ ChainComplex (ModuleCat.{1} ℚ) ℤ :=
  shiftedSetFamily (borelDeltaFamily G Z) k

variable (Z) in
def borelSliceCocone :
    borelSliceFamily G k Z ⟶
      (Functor.const _).obj (shiftedSingular k (Z × classifyingSpace G)) :=
  shiftedSetCocone (borelDeltaFamily G Z) k (borelDeltaCocone G Z)

variable (Z) in
def borelSliceProjection :
    borelSliceFamily G k Z ⟶ (Functor.const _).obj (shiftedSingular k (Z × PUnit)) where
  app x := shiftedSetChainMap (singularDeltaMap ((ContinuousMap.id Z).prodMap
    (ContinuousMap.const (borelOrbitSpace G (G ⧸ x.obj.subgroup)) PUnit.unit))) k
  naturality x y f := by
    change shiftedSetChainMap (singularDeltaMap ((ContinuousMap.id Z).prodMap
        (borelOrbitMap G _ f.hom))) k ≫
      shiftedSetChainMap (singularDeltaMap ((ContinuousMap.id Z).prodMap
        (ContinuousMap.const _ PUnit.unit))) k = _ ≫ 𝟙 _
    rw [← shiftedSetChainMap_comp, Category.comp_id, ← singularDeltaMap_comp]
    rfl

def borelSlicePoint : shiftedSingular k (Z × PUnit) ⟶ slantTarget m k :=
  slant m l k hl PUnit ≫ slantAugmentation m k PUnit

def borelOrbitShiftedFamily :
    (Orbit.TrivialOrbits G).FullSubcategory ⥤ ChainComplex (ModuleCat.{1} ℚ) ℤ where
  obj x := shiftDown m (shiftedSingular k (borelOrbitSpace G (G ⧸ x.obj.subgroup)))
  map f := shiftDownMap m (shiftedSetChainMap (singularDeltaMap (borelOrbitMap G _ f.hom)) k)
  map_id x := by
    have h : borelOrbitMap G (G ⧸ x.obj.subgroup) (𝟙 x : x ⟶ x).hom = ContinuousMap.id _ :=
      borelOrbitMap_id G _
    rw [h, singularDeltaMap_id, shiftedSetChainMap_id, shiftDownMap_id]
  map_comp {x y z} f f' := by
    have h : borelOrbitMap G (G ⧸ x.obj.subgroup) (f ≫ f').hom =
        (borelOrbitMap G _ f'.hom).comp (borelOrbitMap G _ f.hom) :=
      borelOrbitMap_comp G f.hom f'.hom
    rw [h, singularDeltaMap_comp, shiftedSetChainMap_comp, shiftDownMap_comp]

def borelOrbitShiftedCocone :
    borelOrbitShiftedFamily G k m ⟶
      (Functor.const _).obj (shiftDown m (shiftedSingular k (classifyingSpace G))) where
  app x := shiftDownMap m
    (shiftedSetChainMap (singularDeltaMap (borelOrbitToClassifying G _)) k)
  naturality x y f := by
    change shiftDownMap m (shiftedSetChainMap (singularDeltaMap (borelOrbitMap G _ f.hom)) k) ≫
      shiftDownMap m (shiftedSetChainMap (singularDeltaMap (borelOrbitToClassifying G _)) k) =
        _ ≫ 𝟙 _
    rw [← shiftDownMap_comp, ← shiftedSetChainMap_comp, ← singularDeltaMap_comp,
      borelOrbitToClassifying_map, Category.comp_id]

theorem borelSlant_augmentation_eq (d : ℤ)
    (w w' : (rationalSpectrumBarTotal (borelSliceFamily G k Z)).homology d)
    (h : homologyMap (rationalSpectrumBarNatMap
          ((Functor.const (Orbit.TrivialOrbits G).FullSubcategory).map
            (borelSlicePoint k m l hl))) d
          (homologyMap (rationalSpectrumBarNatMap (borelSliceProjection G k Z)) d w) =
        homologyMap (rationalSpectrumBarNatMap
          ((Functor.const (Orbit.TrivialOrbits G).FullSubcategory).map
            (borelSlicePoint k m l hl))) d
          (homologyMap (rationalSpectrumBarNatMap (borelSliceProjection G k Z)) d w')) :
    homologyMap (slant m l k hl (classifyingSpace G)) d
        (homologyMap (rationalSpectrumBarAugmentation (borelSliceFamily G k Z)
          (borelSliceCocone G k Z)) d w) =
      homologyMap (slant m l k hl (classifyingSpace G)) d
        (homologyMap (rationalSpectrumBarAugmentation (borelSliceFamily G k Z)
          (borelSliceCocone G k Z)) d w') := by
  let S : borelSliceFamily G k Z ⟶ borelOrbitShiftedFamily G k m :=
    { app := fun x => slant m l k hl (borelOrbitSpace G (G ⧸ x.obj.subgroup))
      naturality := fun x y f => slant_natural m l k hl (borelOrbitMap G _ f.hom) }
  let ε : borelOrbitShiftedFamily G k m ⟶ (Functor.const _).obj (slantTarget m k) :=
    { app := fun x => slantAugmentation m k (borelOrbitSpace G (G ⧸ x.obj.subgroup))
      naturality := fun x y f =>
        (slantAugmentation_natural m k _ (borelOrbitMap G _ f.hom)).trans
          (Category.comp_id _).symm }
  have hSε : S ≫ ε = borelSliceProjection G k Z ≫
      (Functor.const (Orbit.TrivialOrbits G).FullSubcategory).map
        (borelSlicePoint k m l hl) := by
    refine NatTrans.ext (funext fun x => ?_)
    let c : C(borelOrbitSpace G (G ⧸ x.obj.subgroup), PUnit) :=
      ContinuousMap.const _ PUnit.unit
    change slant m l k hl (borelOrbitSpace G (G ⧸ x.obj.subgroup)) ≫
        slantAugmentation m k (borelOrbitSpace G (G ⧸ x.obj.subgroup)) =
      shiftedSetChainMap (singularDeltaMap ((ContinuousMap.id Z).prodMap c)) k ≫
        slant m l k hl PUnit ≫ slantAugmentation m k PUnit
    rw [← slantAugmentation_natural m k _ c, ← Category.assoc, ← slant_natural, Category.assoc]
  have hε : QuasiIso (rationalSpectrumBarNatMap ε) := by
    refine rationalSpectrumBarNatMap_quasiIso ε fun x => ?_
    have := borelOrbitSpace_contractible G x
    obtain ⟨v, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic
      (borelOrbitSpace G (G ⧸ x.obj.subgroup))).mp this
    exact slantAugmentation_quasiIso m k _ v H
  have : IsIso (homologyMap (rationalSpectrumBarNatMap ε) d) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp (hε.quasiIsoAt d)
  have hbar : rationalSpectrumBarNatMap S ≫ rationalSpectrumBarNatMap ε =
      rationalSpectrumBarNatMap (borelSliceProjection G k Z) ≫
        rationalSpectrumBarNatMap ((Functor.const (Orbit.TrivialOrbits G).FullSubcategory).map
          (borelSlicePoint k m l hl)) := by
    rw [rationalSpectrumBarNatMap_comp, rationalSpectrumBarNatMap_comp, hSε]
  have hS : homologyMap (rationalSpectrumBarNatMap S) d w =
      homologyMap (rationalSpectrumBarNatMap S) d w' := by
    refine (ConcreteCategory.bijective_of_isIso
      (homologyMap (rationalSpectrumBarNatMap ε) d)).1 ?_
    have e := congrArg (fun t => homologyMap t d) hbar
    rw [homologyMap_comp, homologyMap_comp] at e
    exact (ConcreteCategory.congr_hom e w).trans (h.trans (ConcreteCategory.congr_hom e w').symm)
  have haug : rationalSpectrumBarAugmentation (borelSliceFamily G k Z) (borelSliceCocone G k Z) ≫
        slant m l k hl (classifyingSpace G) =
      rationalSpectrumBarNatMap S ≫ rationalSpectrumBarAugmentation
        (borelOrbitShiftedFamily G k m) (borelOrbitShiftedCocone G k m) := by
    rw [rationalSpectrumBarAugmentation_postcomp, rationalSpectrumBarAugmentation_natural]
    refine congrArg (rationalSpectrumBarAugmentation (borelSliceFamily G k Z))
      (NatTrans.ext (funext fun x => ?_))
    exact slant_natural m l k hl (borelOrbitToClassifying G (G ⧸ x.obj.subgroup))
  have e := congrArg (fun t => homologyMap t d) haug
  rw [homologyMap_comp, homologyMap_comp] at e
  refine (ConcreteCategory.congr_hom e w).trans
    (Eq.trans ?_ (ConcreteCategory.congr_hom e w').symm)
  exact congrArg (homologyMap (rationalSpectrumBarAugmentation
    (borelOrbitShiftedFamily G k m) (borelOrbitShiftedCocone G k m)) d) hS

end Novikov
