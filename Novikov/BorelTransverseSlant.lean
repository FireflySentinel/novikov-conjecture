module

public import Novikov.BorelSlantAssembly
public import Novikov.ThomChainModel

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open scoped Simplicial Classical

namespace Novikov

open RationalStableSemiSimplicialData

theorem transverseAdSimplexMap_natural (q k : ℕ) {Y Y' : Type} [TopologicalSpace Y]
    [TopologicalSpace Y'] (g : C(Y, Y')) :
    TransverseAdSimplex.levelMap q k g ≫ transverseAdSimplexMap q k Y' =
      transverseAdSimplexMap q k Y ≫ singularDeltaMap (ThomSpace.map g) := rfl

theorem shiftedTransverseAdSimplexMap_natural (q k : ℕ) {Y Y' : Type} [TopologicalSpace Y]
    [TopologicalSpace Y'] (g : C(Y, Y')) :
    shiftedSetChainMap (TransverseAdSimplex.levelMap q k g) (k:ℤ) ≫
        shiftedSetChainMap (transverseAdSimplexMap q k Y') (k:ℤ) =
      shiftedSetChainMap (transverseAdSimplexMap q k Y) (k:ℤ) ≫
        shiftedSetChainMap (singularDeltaMap (ThomSpace.map g)) (k:ℤ) := by
  rw [← shiftedSetChainMap_comp, ← shiftedSetChainMap_comp, transverseAdSimplexMap_natural]

variable (G : Type) [Group G] (q k : ℕ)

def borelThomFamily :
    (Orbit.TrivialOrbits G).FullSubcategory ⥤ ChainComplex (ModuleCat.{1} ℚ) ℤ where
  obj x := shiftedSingular (k:ℤ) (ThomSpace q k (borelOrbitSpace G (G ⧸ x.obj.subgroup)))
  map f := shiftedSetChainMap (singularDeltaMap (ThomSpace.map (borelOrbitMap G _ f.hom))) (k:ℤ)
  map_id x := by
    have h : borelOrbitMap G (G ⧸ x.obj.subgroup) (𝟙 x : x ⟶ x).hom = ContinuousMap.id _ :=
      borelOrbitMap_id G _
    have h' : ThomSpace.map (q:=q) (k:=k)
        (ContinuousMap.id (borelOrbitSpace G (G ⧸ x.obj.subgroup))) = ContinuousMap.id _ :=
      ContinuousMap.ext fun z => ThomSpace.map_continuousMap_id z
    rw [h, h', singularDeltaMap_id, shiftedSetChainMap_id]
  map_comp {x y z} f f' := by
    have h : borelOrbitMap G (G ⧸ x.obj.subgroup) (f ≫ f').hom =
        (borelOrbitMap G _ f'.hom).comp (borelOrbitMap G _ f.hom) :=
      borelOrbitMap_comp G f.hom f'.hom
    have h' : ThomSpace.map (q:=q) (k:=k)
          ((borelOrbitMap G _ f'.hom).comp (borelOrbitMap G _ f.hom)) =
        (ThomSpace.map (borelOrbitMap G _ f'.hom)).comp
          (ThomSpace.map (borelOrbitMap G _ f.hom)) :=
      ContinuousMap.ext fun z => ThomSpace.map_continuousMap_comp _ _ z
    rw [h, h', singularDeltaMap_comp, shiftedSetChainMap_comp]

def borelTransverseThom : borelTransverseFamily G q k ⟶ borelThomFamily G q k where
  app x := shiftedSetChainMap
    (transverseAdSimplexMap q k (borelOrbitSpace G (G ⧸ x.obj.subgroup))) (k:ℤ)
  naturality _ _ f :=
    shiftedTransverseAdSimplexMap_natural q k (borelOrbitMap G _ f.hom)

def borelThomTarget :
    borelThomFamily G q k ⟶
      (Functor.const _).obj (shiftedSingular (k:ℤ) (ThomSpace q k (classifyingSpace G))) where
  app x := shiftedSetChainMap (singularDeltaMap (ThomSpace.map
    (borelOrbitToClassifying G (G ⧸ x.obj.subgroup)))) (k:ℤ)
  naturality x y f := by
    change shiftedSetChainMap (singularDeltaMap
          (ThomSpace.map (borelOrbitMap G _ f.hom))) (k:ℤ) ≫
        shiftedSetChainMap (singularDeltaMap
          (ThomSpace.map (borelOrbitToClassifying G _))) (k:ℤ) = _ ≫ 𝟙 _
    have h : (ThomSpace.map (q:=q) (k:=k)
          (borelOrbitToClassifying G (G ⧸ y.obj.subgroup))).comp
          (ThomSpace.map (borelOrbitMap G _ f.hom)) =
        ThomSpace.map (borelOrbitToClassifying G (G ⧸ x.obj.subgroup)) :=
      ContinuousMap.ext fun z => (ThomSpace.map_continuousMap_comp _ _ z).symm.trans
        (by rw [borelOrbitToClassifying_map])
    rw [Category.comp_id, ← shiftedSetChainMap_comp, ← singularDeltaMap_comp, h]

variable (r : ℕ)

def borelRelativeFamily :
    (Orbit.TrivialOrbits G).FullSubcategory ⥤ ChainComplex (ModuleCat.{1} ℚ) ℤ where
  obj x := oaiShifted ((r+2 : ℕ):ℤ)
    (ThomSpace.relativeComplex q r (borelOrbitSpace G (G ⧸ x.obj.subgroup)))
  map f := oaiShiftedMap ((r+2 : ℕ):ℤ) (ThomSpace.relativeMap (borelOrbitMap G _ f.hom))
  map_id x := by
    have h : borelOrbitMap G (G ⧸ x.obj.subgroup) (𝟙 x : x ⟶ x).hom = ContinuousMap.id _ :=
      borelOrbitMap_id G _
    rw [h, ThomSpace.relativeMap_id, oaiShiftedMap_id]
  map_comp {x y z} f f' := by
    have h : borelOrbitMap G (G ⧸ x.obj.subgroup) (f ≫ f').hom =
        (borelOrbitMap G _ f'.hom).comp (borelOrbitMap G _ f.hom) :=
      borelOrbitMap_comp G f.hom f'.hom
    rw [h, ThomSpace.relativeMap_comp, oaiShiftedMap_comp]

def borelRelativeProjection : borelThomFamily G q (r+2) ⟶ borelRelativeFamily G q r where
  app _ := ThomSpace.thomProjection
  naturality _ _ f := ThomSpace.thomProjection_natural (borelOrbitMap G _ f.hom)

variable {r} in
def borelRelativeThom (F : FiberClass r) :
    borelSliceFamily G 0 (OrientedPlane q (r+2)) ⟶ borelRelativeFamily G q r where
  app _ := ThomSpace.thomChain F
  naturality _ _ f := ThomSpace.thomChain_natural F (borelOrbitMap G _ f.hom)

def borelRelativePoint : borelRelativeFamily G q r ⟶
    (Functor.const _).obj (oaiShifted ((r+2 : ℕ):ℤ) (ThomSpace.relativeComplex q r PUnit)) where
  app x := oaiShiftedMap ((r+2 : ℕ):ℤ) (ThomSpace.relativeMap
    (ContinuousMap.const (borelOrbitSpace G (G ⧸ x.obj.subgroup)) PUnit.unit))
  naturality x y f := by
    change oaiShiftedMap ((r+2 : ℕ):ℤ) (ThomSpace.relativeMap (borelOrbitMap G _ f.hom)) ≫
      oaiShiftedMap ((r+2 : ℕ):ℤ) (ThomSpace.relativeMap
        (ContinuousMap.const _ PUnit.unit)) = _ ≫ 𝟙 _
    rw [Category.comp_id, ← oaiShiftedMap_comp, ← ThomSpace.relativeMap_comp]
    rfl

def borelRelativeSum :
    (Orbit.TrivialOrbits G).FullSubcategory ⥤ ChainComplex (ModuleCat.{1} ℚ) ℤ where
  obj x := (borelRelativeFamily G q r).obj x ⊞ shiftedSingular ((r+2 : ℕ):ℤ) PUnit
  map f := biprod.map ((borelRelativeFamily G q r).map f) (𝟙 _)
  map_id x := by
    refine biprod.hom_ext _ _ ?_ ?_ <;> simp
  map_comp f f' := by
    refine biprod.hom_ext _ _ ?_ ?_ <;> simp

def borelCollapse : borelThomFamily G q (r+2) ⟶
    (Functor.const _).obj (shiftedSingular ((r+2 : ℕ):ℤ) PUnit) where
  app x := ThomSpace.thomCollapse q r (borelOrbitSpace G (G ⧸ x.obj.subgroup))
  naturality x y f := by
    change shiftedSetChainMap (singularDeltaMap (ThomSpace.map (borelOrbitMap G _ f.hom)))
          ((r+2 : ℕ):ℤ) ≫
        shiftedSetChainMap (singularDeltaMap (ContinuousMap.const _ PUnit.unit)) ((r+2 : ℕ):ℤ) =
      shiftedSetChainMap (singularDeltaMap (ContinuousMap.const _ PUnit.unit)) ((r+2 : ℕ):ℤ) ≫ 𝟙 _
    rw [← shiftedSetChainMap_comp, ← singularDeltaMap_comp, Category.comp_id]
    rfl

def borelRelativeSplit : borelThomFamily G q (r+2) ⟶ borelRelativeSum G q r where
  app x := biprod.lift ((borelRelativeProjection G q r).app x) ((borelCollapse G q r).app x)
  naturality x y f := by
    refine biprod.hom_ext _ _ ?_ ?_
    · have h := (borelRelativeProjection G q r).naturality f
      simp only [borelRelativeSum, Category.assoc, biprod.lift_fst, biprod.map_fst,
        biprod.lift_fst_assoc]
      exact h
    · have h := (borelCollapse G q r).naturality f
      simp only [borelRelativeSum, Category.assoc, biprod.lift_snd, biprod.map_snd,
        Category.comp_id]
      exact h.trans (Category.comp_id _)

def borelRelativeFirst : borelRelativeSum G q r ⟶ borelRelativeFamily G q r where
  app _ := biprod.fst
  naturality _ _ _ := biprod.map_fst _ _

def borelRelativeInclusion : borelRelativeFamily G q r ⟶ borelRelativeSum G q r where
  app _ := biprod.inl
  naturality _ _ f := (biprod.inl_map ((borelRelativeFamily G q r).map f)
    (𝟙 (shiftedSingular ((r+2 : ℕ):ℤ) PUnit))).symm

theorem borelTransverseSlant_eq (F : FiberClass r) (m : ℕ)
    (l : C(OAI.Topology.SingularHomology.Simplex m, OrientedPlane q (r+2)) → ℚ)
    (hl : ∀ s : C(OAI.Topology.SingularHomology.Simplex (m+1), OrientedPlane q (r+2)),
      ∑ i ∈ Finset.range (m+2), (-1:ℚ)^i * l (singularAct (skipFace m i) s) = 0)
    (h : ∀ K : (Orbit.TrivialOrbits G).FullSubcategory,
      QuasiIso (algebraicTransportRegularAugmentation (G:=G) (S:=G ⧸ K.obj.subgroup)
        strictProjectiveAdTransport))
    (d : ℤ) (hd : 0 ≤ d)
    (hcomplete : Function.Injective
      ((actualAssemblySpectrumData strictProjectiveAdTransport G).assemblyMap d))
    (hE : ∀ x : (Orbit.TrivialOrbits G).FullSubcategory, QuasiIso (shiftedSetChainMap
      (transverseAdSimplexMap q (r+2) (borelOrbitSpace G (G ⧸ x.obj.subgroup)))
        ((r+2 : ℕ):ℤ)))
    (hBG : QuasiIso (shiftedSetChainMap
      (transverseAdSimplexMap q (r+2) (classifyingSpace G)) ((r+2 : ℕ):ℤ)))
    (μ : algebraicTransportProjectiveChains G G ⟶ slantTarget m 0)
    (hμ : ∀ (z : (transverseAdChains q (r+2) PUnit).homology ((m:ℤ) - 0))
      (w : (shiftedSingular 0 (OrientedPlane q (r+2) × PUnit)).homology ((m:ℤ) - 0)),
      homologyMap (ThomSpace.thomChain F) ((m:ℤ) - 0) w =
        homologyMap (shiftedSetChainMap (transverseAdSimplexMap q (r+2) PUnit)
          ((r+2 : ℕ):ℤ) ≫ ThomSpace.thomProjection) ((m:ℤ) - 0) z →
      homologyMap (transverseAdPointComparison G q (r+2) ≫ μ) ((m:ℤ) - 0) z =
        homologyMap (borelSlicePoint 0 m l hl) ((m:ℤ) - 0) w)
    (x x' : (transverseAdChains q (r+2) (classifyingSpace G)).homology d)
    (hx : homologyMap (transverseAdTotalComparison G q (r+2) ≫
          (terminalAlgebraicTransportSpectrumIso strictProjectiveAdTransport G).hom) d x =
        homologyMap (transverseAdTotalComparison G q (r+2) ≫
          (terminalAlgebraicTransportSpectrumIso strictProjectiveAdTransport G).hom) d x')
    (w w' : (shiftedSingular 0 (OrientedPlane q (r+2) × classifyingSpace G)).homology d)
    (hw : homologyMap (ThomSpace.thomChain F) d w =
      homologyMap (shiftedSetChainMap (transverseAdSimplexMap q (r+2) (classifyingSpace G))
        ((r+2 : ℕ):ℤ) ≫ ThomSpace.thomProjection) d x)
    (hw' : homologyMap (ThomSpace.thomChain F) d w' =
      homologyMap (shiftedSetChainMap (transverseAdSimplexMap q (r+2) (classifyingSpace G))
        ((r+2 : ℕ):ℤ) ≫ ThomSpace.thomProjection) d x') :
    homologyMap (slant m l 0 hl (classifyingSpace G)) d w =
      homologyMap (slant m l 0 hl (classifyingSpace G)) d w' := by
  let k : ℤ := ((r+2 : ℕ):ℤ)
  let B := OrientedPlane q (r+2)
  let P := borelSliceFamily G 0 B
  let α := borelSliceCocone G 0 B
  let Tr := borelTransverseThom G q (r+2)
  let Pr := borelRelativeProjection G q r
  let Th := borelRelativeThom G q F
  have hα : QuasiIso (rationalSpectrumBarAugmentation P α) :=
    borelBarAugmentation_quasiIso G B 0
  have : IsIso (homologyMap (rationalSpectrumBarAugmentation P α) d) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp (hα.quasiIsoAt d)
  have hTr : QuasiIso (rationalSpectrumBarNatMap Tr) :=
    rationalSpectrumBarNatMap_quasiIso _ hE
  have : IsIso (homologyMap (rationalSpectrumBarNatMap Tr) d) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp (hTr.quasiIsoAt d)
  have hsp : QuasiIso (rationalSpectrumBarNatMap (borelRelativeSplit G q r)) :=
    rationalSpectrumBarNatMap_quasiIso _ fun _ => ThomSpace.thomSplit_quasiIso
  have : IsIso (homologyMap (rationalSpectrumBarNatMap (borelRelativeSplit G q r)) d) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp (hsp.quasiIsoAt d)
  have : IsIso (homologyMap (shiftedSetChainMap
      (transverseAdSimplexMap q (r+2) (classifyingSpace G)) k) d) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp (hBG.quasiIsoAt d)
  have hThBG : QuasiIso (ThomSpace.thomChain (q:=q) (Y:=classifyingSpace G) F) :=
    ThomSpace.thomChain_quasiIso F
  have hinj : Function.Injective (homologyMap
      (ThomSpace.thomProjection (q:=q) (r:=r) (Y:=classifyingSpace G)) d) := by
    have sp := (quasiIsoAt_iff_isIso_homologyMap _ _).mp
      ((ThomSpace.thomSplit_quasiIso (q:=q) (r:=r) (Y:=classifyingSpace G)).quasiIsoAt d)
    refine (injective_iff_map_eq_zero (homologyMap
      (ThomSpace.thomProjection (q:=q) (r:=r) (Y:=classifyingSpace G)) d).hom).mpr fun a ha => ?_
    change homologyMap (ThomSpace.thomProjection (q:=q) (r:=r)) d a = 0 at ha
    have hc : Subsingleton ((shiftedSingular k PUnit).homology d) :=
      shiftedSingular_homology_subsingleton k PUnit d (by simp only [k]; omega)
    have hc0 : homologyMap (ThomSpace.thomCollapse q r (classifyingSpace G)) d = 0 :=
      ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim (α :=
        (shiftedSingular k PUnit).homology d) _ _)
    have h0 : homologyMap (biprod.lift
        (ThomSpace.thomProjection (q:=q) (r:=r) (Y:=classifyingSpace G))
        (ThomSpace.thomCollapse q r (classifyingSpace G))) d a = 0 := by
      have e₁ : homologyMap (biprod.lift
            (ThomSpace.thomProjection (q:=q) (r:=r) (Y:=classifyingSpace G))
            (ThomSpace.thomCollapse q r (classifyingSpace G))) d =
          homologyMap (ThomSpace.thomProjection (q:=q) (r:=r)) d ≫
              homologyMap (biprod.inl : _ ⟶ oaiShifted k
                (ThomSpace.relativeComplex q r (classifyingSpace G)) ⊞ shiftedSingular k PUnit) d +
            homologyMap (ThomSpace.thomCollapse q r (classifyingSpace G)) d ≫
              homologyMap (biprod.inr : _ ⟶ oaiShifted k
                (ThomSpace.relativeComplex q r (classifyingSpace G)) ⊞
                  shiftedSingular k PUnit) d := by
        rw [← homologyMap_comp, ← homologyMap_comp, ← homologyMap_add]
        exact congrArg (fun t => homologyMap t d) biprod.lift_eq
      rw [e₁, hc0, zero_comp, add_zero, ConcreteCategory.comp_apply, ha, map_zero]
    exact (ConcreteCategory.bijective_of_isIso (homologyMap (biprod.lift
      (ThomSpace.thomProjection (q:=q) (r:=r) (Y:=classifyingSpace G))
      (ThomSpace.thomCollapse q r (classifyingSpace G))) d)).1 (h0.trans (map_zero _).symm)
  have lift (x : (transverseAdChains q (r+2) (classifyingSpace G)).homology d)
      (w : (shiftedSingular 0 (B × classifyingSpace G)).homology d)
      (hw : homologyMap (ThomSpace.thomChain F) d w =
        homologyMap (shiftedSetChainMap (transverseAdSimplexMap q (r+2) (classifyingSpace G)) k ≫
          ThomSpace.thomProjection) d x) :
      ∃ v u, homologyMap (rationalSpectrumBarAugmentation P α) d v = w ∧
        homologyMap (rationalSpectrumBarNatMap Th) d v =
          homologyMap (rationalSpectrumBarNatMap Pr) d
            (homologyMap (rationalSpectrumBarNatMap Tr) d u) ∧
        homologyMap (rationalSpectrumBarAugmentation (borelTransverseFamily G q (r+2))
          (borelTransverseToTotal G q (r+2))) d u = x := by
    obtain ⟨v, hv⟩ := (ConcreteCategory.bijective_of_isIso
      (homologyMap (rationalSpectrumBarAugmentation P α) d)).2 w
    let u' := homologyMap (rationalSpectrumBarNatMap Th) d v
    obtain ⟨t, ht⟩ := (ConcreteCategory.bijective_of_isIso
      (homologyMap (rationalSpectrumBarNatMap (borelRelativeSplit G q r)) d)).2
        (homologyMap (rationalSpectrumBarNatMap (borelRelativeInclusion G q r)) d u')
    obtain ⟨u, hu⟩ := (ConcreteCategory.bijective_of_isIso
      (homologyMap (rationalSpectrumBarNatMap Tr) d)).2 t
    have hPr : homologyMap (rationalSpectrumBarNatMap Pr) d t = u' := by
      have e₁ : rationalSpectrumBarNatMap (borelRelativeSplit G q r) ≫
          rationalSpectrumBarNatMap (borelRelativeFirst G q r) = rationalSpectrumBarNatMap Pr := by
        rw [rationalSpectrumBarNatMap_comp]
        exact congrArg rationalSpectrumBarNatMap
          (NatTrans.ext (funext fun _ => biprod.lift_fst _ _))
      have e₂ : rationalSpectrumBarNatMap (borelRelativeInclusion G q r) ≫
          rationalSpectrumBarNatMap (borelRelativeFirst G q r) = 𝟙 _ := by
        rw [rationalSpectrumBarNatMap_comp, ← rationalSpectrumBarNatMap_id]
        exact congrArg rationalSpectrumBarNatMap
          (NatTrans.ext (funext fun _ => biprod.inl_fst))
      have f₁ := congrArg (fun t => homologyMap t d) e₁
      have f₂ := congrArg (fun t => homologyMap t d) e₂
      rw [homologyMap_comp] at f₁ f₂
      rw [homologyMap_id] at f₂
      refine (ConcreteCategory.congr_hom f₁ t).symm.trans ?_
      refine (congrArg (homologyMap (rationalSpectrumBarNatMap (borelRelativeFirst G q r)) d)
        ht).trans ?_
      exact ConcreteCategory.congr_hom f₂ u'
    refine ⟨v, u, hv, ?_, ?_⟩
    · change u' = _
      rw [hu, hPr]
    refine (ConcreteCategory.bijective_of_isIso (homologyMap (shiftedSetChainMap
      (transverseAdSimplexMap q (r+2) (classifyingSpace G)) k) d)).1 (hinj ?_)
    have target (K : (Orbit.TrivialOrbits G).FullSubcategory) :=
      borelOrbitToClassifying G (G ⧸ K.obj.subgroup)
    let relTarget : borelRelativeFamily G q r ⟶
        (Functor.const _).obj (oaiShifted k
          (ThomSpace.relativeComplex q r (classifyingSpace G))) :=
      { app := fun K => oaiShiftedMap k (ThomSpace.relativeMap
          (borelOrbitToClassifying G (G ⧸ K.obj.subgroup)))
        naturality := fun K L f => by
          change oaiShiftedMap k (ThomSpace.relativeMap (borelOrbitMap G _ f.hom)) ≫
            oaiShiftedMap k (ThomSpace.relativeMap (borelOrbitToClassifying G _)) = _ ≫ 𝟙 _
          rw [Category.comp_id, ← oaiShiftedMap_comp, ← ThomSpace.relativeMap_comp,
            borelOrbitToClassifying_map] }
    have hcocone : borelTransverseToTotal G q (r+2) ≫
          (Functor.const (Orbit.TrivialOrbits G).FullSubcategory).map
            (shiftedSetChainMap (transverseAdSimplexMap q (r+2) (classifyingSpace G)) k) =
        Tr ≫ borelThomTarget G q (r+2) := by
      refine NatTrans.ext (funext fun K => ?_)
      exact shiftedTransverseAdSimplexMap_natural q (r+2)
        (borelOrbitToClassifying G (G ⧸ K.obj.subgroup))
    have hproj : borelThomTarget G q (r+2) ≫
          (Functor.const (Orbit.TrivialOrbits G).FullSubcategory).map ThomSpace.thomProjection =
        Pr ≫ relTarget := by
      refine NatTrans.ext (funext fun K => ?_)
      exact ThomSpace.thomProjection_natural
        (borelOrbitToClassifying G (G ⧸ K.obj.subgroup))
    have hthom : α ≫ (Functor.const (Orbit.TrivialOrbits G).FullSubcategory).map
          (ThomSpace.thomChain F) = Th ≫ relTarget := by
      refine NatTrans.ext (funext fun K => ?_)
      exact ThomSpace.thomChain_natural F (borelOrbitToClassifying G (G ⧸ K.obj.subgroup))
    have e₁ : rationalSpectrumBarAugmentation (borelTransverseFamily G q (r+2))
          (borelTransverseToTotal G q (r+2)) ≫
          (shiftedSetChainMap (transverseAdSimplexMap q (r+2) (classifyingSpace G)) k ≫
            ThomSpace.thomProjection) =
        (rationalSpectrumBarNatMap Tr ≫ rationalSpectrumBarNatMap Pr) ≫
          rationalSpectrumBarAugmentation (borelRelativeFamily G q r) relTarget := by
      rw [← Category.assoc, rationalSpectrumBarAugmentation_postcomp, hcocone,
        ← rationalSpectrumBarAugmentation_natural, Category.assoc,
        rationalSpectrumBarAugmentation_postcomp, hproj,
        ← rationalSpectrumBarAugmentation_natural, Category.assoc]
    have e₂ : rationalSpectrumBarAugmentation P α ≫ ThomSpace.thomChain F =
        rationalSpectrumBarNatMap Th ≫
          rationalSpectrumBarAugmentation (borelRelativeFamily G q r) relTarget := by
      rw [rationalSpectrumBarAugmentation_postcomp, rationalSpectrumBarAugmentation_natural,
        hthom]
    have f₁ := congrArg (fun t => homologyMap t d) e₁
    have f₂ := congrArg (fun t => homologyMap t d) e₂
    rw [homologyMap_comp, homologyMap_comp (rationalSpectrumBarNatMap Tr ≫ _),
      homologyMap_comp (rationalSpectrumBarNatMap Tr)] at f₁
    rw [homologyMap_comp, homologyMap_comp] at f₂
    have g₁ := ConcreteCategory.congr_hom f₁ u
    have g₂ := ConcreteCategory.congr_hom f₂ v
    have g₃ := hw
    rw [homologyMap_comp] at g₁ g₃
    refine g₁.trans (Eq.trans ?_ g₃)
    refine (congrArg (homologyMap (rationalSpectrumBarAugmentation
      (borelRelativeFamily G q r) relTarget) d)
        ((congrArg (homologyMap (rationalSpectrumBarNatMap Pr) d) hu).trans hPr)).trans ?_
    exact g₂.symm.trans (congrArg (homologyMap (ThomSpace.thomChain F) d) hv)
  obtain ⟨v, u, hv, hu, haug⟩ := lift x w hw
  obtain ⟨v', u', hv', hu', haug'⟩ := lift x' w' hw'
  have htotal : rationalSpectrumBarAugmentation (borelTransverseFamily G q (r+2))
        (borelTransverseToTotal G q (r+2)) ≫
        (transverseAdTotalComparison G q (r+2) ≫
          (terminalAlgebraicTransportSpectrumIso strictProjectiveAdTransport G).hom) =
      rationalSpectrumBarNatMap (borelTransverseComparison G q (r+2)) ≫
        trivialOrbitGroupRingAssembly strictProjectiveAdTransport G := by
    have h₀ : rationalSpectrumBarAugmentation (borelTransverseFamily G q (r+2))
          (borelTransverseToTotal G q (r+2)) ≫ transverseAdTotalComparison G q (r+2) =
        rationalSpectrumBarNatMap (borelTransverseComparison G q (r+2)) ≫
          trivialOrbitAlgebraicAssembly strictProjectiveAdTransport G := by
      unfold trivialOrbitAlgebraicAssembly
      rw [rationalSpectrumBarAugmentation_postcomp]
      refine Eq.trans ?_ (rationalSpectrumBarAugmentation_natural
        (borelTransverseComparison G q (r+2)) _).symm
      exact congrArg (rationalSpectrumBarAugmentation (borelTransverseFamily G q (r+2)))
        (NatTrans.ext (funext fun K => borelTransverseComparison_total G q (r+2) K))
    unfold trivialOrbitGroupRingAssembly
    rw [← Category.assoc, h₀, Category.assoc]
  have hΦ : homologyMap (rationalSpectrumBarNatMap (borelTransverseComparison G q (r+2))) d u =
      homologyMap (rationalSpectrumBarNatMap (borelTransverseComparison G q (r+2))) d u' := by
    refine trivialOrbitAlgebraicAssembly_completed_injective strictProjectiveAdTransport G h d
      hcomplete ?_
    have f : homologyMap (rationalSpectrumBarAugmentation (borelTransverseFamily G q (r+2))
          (borelTransverseToTotal G q (r+2))) d ≫
          homologyMap (transverseAdTotalComparison G q (r+2) ≫
            (terminalAlgebraicTransportSpectrumIso strictProjectiveAdTransport G).hom) d =
        homologyMap (rationalSpectrumBarNatMap (borelTransverseComparison G q (r+2))) d ≫
          homologyMap (trivialOrbitGroupRingAssembly strictProjectiveAdTransport G) d := by
      rw [← homologyMap_comp, ← homologyMap_comp, htotal]
    have g (u : (rationalSpectrumBarTotal (borelTransverseFamily G q (r+2))).homology d) :
        homologyMap (trivialOrbitGroupRingAssembly strictProjectiveAdTransport G ≫
            groupRingCompletionStableChainMap strictProjectiveAdTransport G) d
          (homologyMap (rationalSpectrumBarNatMap (borelTransverseComparison G q (r+2))) d u) =
        homologyMap (groupRingCompletionStableChainMap strictProjectiveAdTransport G) d
          (homologyMap (transverseAdTotalComparison G q (r+2) ≫
              (terminalAlgebraicTransportSpectrumIso strictProjectiveAdTransport G).hom) d
            (homologyMap (rationalSpectrumBarAugmentation (borelTransverseFamily G q (r+2))
              (borelTransverseToTotal G q (r+2))) d u)) := by
      rw [homologyMap_comp]
      exact congrArg (homologyMap
        (groupRingCompletionStableChainMap strictProjectiveAdTransport G) d)
          (ConcreteCategory.congr_hom f u).symm
    refine (g u).trans (Eq.trans ?_ (g u').symm)
    rw [haug, haug', hx]
  have hpt : homologyMap (rationalSpectrumBarNatMap
          ((Functor.const (Orbit.TrivialOrbits G).FullSubcategory).map
            (transverseAdPointComparison G q (r+2)))) d
        (homologyMap (rationalSpectrumBarNatMap (borelTransverseToPoint G q (r+2))) d u) =
      homologyMap (rationalSpectrumBarNatMap
          ((Functor.const (Orbit.TrivialOrbits G).FullSubcategory).map
            (transverseAdPointComparison G q (r+2)))) d
        (homologyMap (rationalSpectrumBarNatMap (borelTransverseToPoint G q (r+2))) d u') := by
    have hsq : rationalSpectrumBarNatMap (borelTransverseComparison G q (r+2)) ≫
          spectrumFamilyAugmentation (algebraicOrbitProjectiveSpectrum strictProjectiveAdTransport G)
            (algebraicOrbitRegularAugmentation strictProjectiveAdTransport G)
            (Orbit.TrivialOrbits G) =
        rationalSpectrumBarNatMap (borelTransverseToPoint G q (r+2)) ≫ rationalSpectrumBarNatMap
          ((Functor.const (Orbit.TrivialOrbits G).FullSubcategory).map
            (transverseAdPointComparison G q (r+2))) := by
      change rationalSpectrumBarNatMap (borelTransverseComparison G q (r+2)) ≫
        rationalSpectrumBarNatMap (Functor.whiskerLeft (Orbit.TrivialOrbits G).ι
          (algebraicOrbitRegularAugmentation strictProjectiveAdTransport G)) = _
      rw [rationalSpectrumBarNatMap_comp, rationalSpectrumBarNatMap_comp]
      exact congrArg rationalSpectrumBarNatMap
        (NatTrans.ext (funext fun K => borelTransverseComparison_point G q (r+2) K))
    have f := congrArg (fun t => homologyMap t d) hsq
    rw [homologyMap_comp, homologyMap_comp] at f
    refine (ConcreteCategory.congr_hom f u).symm.trans
      (Eq.trans ?_ (ConcreteCategory.congr_hom f u'))
    exact congrArg (homologyMap (spectrumFamilyAugmentation
      (algebraicOrbitProjectiveSpectrum strictProjectiveAdTransport G)
      (algebraicOrbitRegularAugmentation strictProjectiveAdTransport G)
      (Orbit.TrivialOrbits G)) d) hΦ
  have hThpt : QuasiIso (ThomSpace.thomChain (q:=q) (Y:=PUnit) F) :=
    ThomSpace.thomChain_quasiIso F
  have : IsIso (homologyMap (ThomSpace.thomChain (q:=q) (Y:=PUnit) F) ((m:ℤ) - 0)) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp (hThpt.quasiIsoAt _)
  obtain ⟨κ, hκ⟩ := exists_single_map (oaiShifted k (ThomSpace.relativeComplex q r PUnit))
    ((m:ℤ) - 0) (ModuleCat.of ℚ (ULift.{1} ℚ))
    (inv (homologyMap (ThomSpace.thomChain (q:=q) (Y:=PUnit) F) ((m:ℤ) - 0)) ≫
      homologyMap (borelSlicePoint 0 m l hl) ((m:ℤ) - 0))
  let tPt := shiftedSetChainMap (transverseAdSimplexMap q (r+2) PUnit) k ≫
    ThomSpace.thomProjection (q:=q) (r:=r) (Y:=PUnit)
  have h₁ : homologyMap (ThomSpace.thomChain (q:=q) (Y:=PUnit) F ≫ κ) ((m:ℤ) - 0) =
      homologyMap (borelSlicePoint 0 m l hl) ((m:ℤ) - 0) := by
    rw [homologyMap_comp, hκ, IsIso.hom_inv_id_assoc]
  have h₂ : homologyMap (tPt ≫ κ) ((m:ℤ) - 0) =
      homologyMap (transverseAdPointComparison G q (r+2) ≫ μ) ((m:ℤ) - 0) := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    let y := inv (homologyMap (ThomSpace.thomChain (q:=q) (Y:=PUnit) F) ((m:ℤ) - 0))
      (homologyMap tPt ((m:ℤ) - 0) z)
    have hy : homologyMap (ThomSpace.thomChain (q:=q) (Y:=PUnit) F) ((m:ℤ) - 0) y =
        homologyMap tPt ((m:ℤ) - 0) z :=
      ConcreteCategory.congr_hom (IsIso.inv_hom_id (homologyMap
        (ThomSpace.thomChain (q:=q) (Y:=PUnit) F) ((m:ℤ) - 0))) _
    have a₁ : homologyMap (tPt ≫ κ) ((m:ℤ) - 0) z =
        homologyMap κ ((m:ℤ) - 0) (homologyMap tPt ((m:ℤ) - 0) z) := by
      rw [homologyMap_comp]
      rfl
    have a₂ : homologyMap (ThomSpace.thomChain (q:=q) (Y:=PUnit) F ≫ κ) ((m:ℤ) - 0) y =
        homologyMap κ ((m:ℤ) - 0)
          (homologyMap (ThomSpace.thomChain (q:=q) (Y:=PUnit) F) ((m:ℤ) - 0) y) := by
      rw [homologyMap_comp]
      rfl
    refine a₁.trans ?_
    rw [hμ z y hy, ← h₁]
    exact (congrArg (homologyMap κ ((m:ℤ) - 0)) hy.symm).trans a₂.symm
  have c₁ := rationalSpectrumBar_const_eq_of_single
    (C := (Orbit.TrivialOrbits G).FullSubcategory) _ _ h₁ d
  have c₂ := rationalSpectrumBar_const_eq_of_single
    (C := (Orbit.TrivialOrbits G).FullSubcategory) _ _ h₂ d
  have key (v : (rationalSpectrumBarTotal P).homology d)
      (u : (rationalSpectrumBarTotal (borelTransverseFamily G q (r+2))).homology d)
      (hu : homologyMap (rationalSpectrumBarNatMap Th) d v =
        homologyMap (rationalSpectrumBarNatMap Pr) d
          (homologyMap (rationalSpectrumBarNatMap Tr) d u)) :
      homologyMap (rationalSpectrumBarNatMap
            ((Functor.const (Orbit.TrivialOrbits G).FullSubcategory).map
              (borelSlicePoint 0 m l hl))) d
          (homologyMap (rationalSpectrumBarNatMap (borelSliceProjection G 0 B)) d v) =
        homologyMap (rationalSpectrumBarNatMap
            ((Functor.const (Orbit.TrivialOrbits G).FullSubcategory).map μ)) d
          (homologyMap (rationalSpectrumBarNatMap
              ((Functor.const (Orbit.TrivialOrbits G).FullSubcategory).map
                (transverseAdPointComparison G q (r+2)))) d
            (homologyMap (rationalSpectrumBarNatMap
              (borelTransverseToPoint G q (r+2))) d u)) := by
    have n₁ : borelSliceProjection G 0 B ≫
          (Functor.const (Orbit.TrivialOrbits G).FullSubcategory).map (ThomSpace.thomChain F) =
        Th ≫ borelRelativePoint G q r := by
      refine NatTrans.ext (funext fun K => ?_)
      exact ThomSpace.thomChain_natural F
        (ContinuousMap.const (borelOrbitSpace G (G ⧸ K.obj.subgroup)) PUnit.unit)
    have n₂ : borelTransverseToPoint G q (r+2) ≫
          (Functor.const (Orbit.TrivialOrbits G).FullSubcategory).map tPt =
        (Tr ≫ Pr) ≫ borelRelativePoint G q r := by
      refine NatTrans.ext (funext fun K => ?_)
      let c : C(borelOrbitSpace G (G ⧸ K.obj.subgroup), PUnit) :=
        ContinuousMap.const _ PUnit.unit
      change shiftedSetChainMap (TransverseAdSimplex.levelMap q (r+2) c) k ≫
          shiftedSetChainMap (transverseAdSimplexMap q (r+2) PUnit) k ≫
            ThomSpace.thomProjection =
        (shiftedSetChainMap (transverseAdSimplexMap q (r+2) _) k ≫
          ThomSpace.thomProjection) ≫ oaiShiftedMap k (ThomSpace.relativeMap c)
      rw [← Category.assoc, shiftedTransverseAdSimplexMap_natural, Category.assoc,
        ThomSpace.thomProjection_natural, Category.assoc]
    have step : homologyMap (rationalSpectrumBarNatMap
            ((Functor.const (Orbit.TrivialOrbits G).FullSubcategory).map
              (ThomSpace.thomChain F))) d
          (homologyMap (rationalSpectrumBarNatMap (borelSliceProjection G 0 B)) d v) =
        homologyMap (rationalSpectrumBarNatMap
            ((Functor.const (Orbit.TrivialOrbits G).FullSubcategory).map tPt)) d
          (homologyMap (rationalSpectrumBarNatMap
            (borelTransverseToPoint G q (r+2))) d u) := by
      have a₁ : rationalSpectrumBarNatMap (borelSliceProjection G 0 B) ≫
            rationalSpectrumBarNatMap ((Functor.const (Orbit.TrivialOrbits G).FullSubcategory).map
              (ThomSpace.thomChain F)) =
          rationalSpectrumBarNatMap Th ≫
            rationalSpectrumBarNatMap (borelRelativePoint G q r) := by
        rw [rationalSpectrumBarNatMap_comp, rationalSpectrumBarNatMap_comp, n₁]
      have a₂ : rationalSpectrumBarNatMap (borelTransverseToPoint G q (r+2)) ≫
            rationalSpectrumBarNatMap
              ((Functor.const (Orbit.TrivialOrbits G).FullSubcategory).map tPt) =
          (rationalSpectrumBarNatMap Tr ≫ rationalSpectrumBarNatMap Pr) ≫
            rationalSpectrumBarNatMap (borelRelativePoint G q r) := by
        rw [rationalSpectrumBarNatMap_comp, rationalSpectrumBarNatMap_comp,
          rationalSpectrumBarNatMap_comp, n₂]
      have b₁ := congrArg (fun t => homologyMap t d) a₁
      have b₂ := congrArg (fun t => homologyMap t d) a₂
      rw [homologyMap_comp, homologyMap_comp] at b₁
      rw [homologyMap_comp, homologyMap_comp (rationalSpectrumBarNatMap Tr ≫ _),
        homologyMap_comp (rationalSpectrumBarNatMap Tr)] at b₂
      refine (ConcreteCategory.congr_hom b₁ v).trans
        (Eq.trans ?_ (ConcreteCategory.congr_hom b₂ u).symm)
      exact congrArg (homologyMap (rationalSpectrumBarNatMap (borelRelativePoint G q r)) d) hu
    have split {X Y Z : ChainComplex (ModuleCat.{1} ℚ) ℤ} (f : X ⟶ Y) (g : Y ⟶ Z)
        (t : (rationalSpectrumBarTotal
          ((Functor.const (Orbit.TrivialOrbits G).FullSubcategory).obj X)).homology d) :
        homologyMap (rationalSpectrumBarNatMap.{0, 1}
            ((Functor.const (Orbit.TrivialOrbits G).FullSubcategory).map (f ≫ g))) d t =
          homologyMap (rationalSpectrumBarNatMap.{0, 1}
              ((Functor.const (Orbit.TrivialOrbits G).FullSubcategory).map g)) d
            (homologyMap (rationalSpectrumBarNatMap.{0, 1}
              ((Functor.const (Orbit.TrivialOrbits G).FullSubcategory).map f)) d t) := by
      rw [Functor.map_comp, ← rationalSpectrumBarNatMap_comp, homologyMap_comp]
      rfl
    refine (ConcreteCategory.congr_hom c₁ _).symm.trans ?_
    refine (split _ _ _).trans ?_
    refine (congrArg _ step).trans ?_
    refine (split _ _ _).symm.trans ?_
    refine (ConcreteCategory.congr_hom c₂ _).trans ?_
    exact split _ _ _
  have final := borelSlant_augmentation_eq G (0:ℤ) m l hl d v v'
    ((key v u hu).trans (Eq.trans (congrArg (homologyMap (rationalSpectrumBarNatMap
      ((Functor.const (Orbit.TrivialOrbits G).FullSubcategory).map μ)) d) hpt)
        (key v' u' hu').symm))
  rw [← hv, ← hv']
  exact final

end Novikov
