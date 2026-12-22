module

public import Novikov.TopologicalBordism.UniversalBundle
public import Novikov.RelativePairMap
public import Novikov.RelativeCapHomologyClass
public import Novikov.TopologicalBordism.Thom.Bundle
public import Novikov.UniversalChern
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

@[expose] public section

noncomputable section

open CategoryTheory Opposite Set Topology Convexity

namespace Novikov

variable {k : ℕ}

theorem mapsTo_compl_zero (h : RealFiber k ≃ₜ RealFiber k) (h0 : h 0 = 0) :
    MapsTo h ({0}ᶜ : Set (RealFiber k)) {0}ᶜ := fun _ hv e =>
  hv (h.injective (e.trans h0.symm))

def fiberRelativeMap (h : RealFiber k ≃ₜ RealFiber k) (h0 : h 0 = 0) :
    relativeSingularComplex (X := TopCat.of (RealFiber k)) ({0}ᶜ : Set (RealFiber k)) ⟶
      relativeSingularComplex (X := TopCat.of (RealFiber k)) ({0}ᶜ : Set (RealFiber k)) :=
  relativePairComplexMap (X := TopCat.of (RealFiber k)) (Y := TopCat.of (RealFiber k))
    (TopCat.ofHom ⟨h, h.continuous⟩) _ _ (mapsTo_compl_zero h h0)

def PreservesLocalOrientation (h : RealFiber k ≃ₜ RealFiber k) (h0 : h 0 = 0) : Prop :=
  HomologicalComplex.homologyMap (fiberRelativeMap h h0) k = 𝟙 _

theorem fiberRelativeMap_comp (g h : RealFiber k ≃ₜ RealFiber k) (g0 : g 0 = 0) (h0 : h 0 = 0)
    (e : RealFiber k ≃ₜ RealFiber k) (e0 : e 0 = 0) (he : ∀ v, e v = h (g v)) :
    fiberRelativeMap e e0 = fiberRelativeMap g g0 ≫ fiberRelativeMap h h0 := by
  have hf : (TopCat.ofHom ⟨e, e.continuous⟩ : TopCat.of (RealFiber k) ⟶ TopCat.of (RealFiber k)) =
      TopCat.ofHom ⟨g, g.continuous⟩ ≫ TopCat.ofHom ⟨h, h.continuous⟩ := by
    ext v : 2
    exact congrFun (he v) _
  unfold fiberRelativeMap
  rw [← relativePairComplexMap_comp]
  congr 1

theorem fiberRelativeMap_id (e : RealFiber k ≃ₜ RealFiber k) (e0 : e 0 = 0) (he : ∀ v, e v = v) :
    fiberRelativeMap e e0 = 𝟙 _ := by
  have hf : (TopCat.ofHom ⟨e, e.continuous⟩ : TopCat.of (RealFiber k) ⟶ TopCat.of (RealFiber k)) =
      𝟙 _ := by
    ext v : 2
    exact congrFun (he v) _
  unfold fiberRelativeMap
  rw [← relativePairComplexMap_id]
  congr 1

def orientationPreservingGroup (X : Type) [TopologicalSpace X] (k : ℕ) :
    Subgroup (FiberHomeomorphism X (RealFiber k)) where
  carrier := {f | ∀ x, PreservesLocalOrientation (fiberAt f x) (fiberAt_zero f x)}
  one_mem' x := by
    unfold PreservesLocalOrientation
    rw [fiberRelativeMap_id (fiberAt 1 x) (fiberAt_zero 1 x) fun _ => rfl,
      HomologicalComplex.homologyMap_id]
  mul_mem' {f g} hf hg x := by
    unfold PreservesLocalOrientation
    rw [fiberRelativeMap_comp (fiberAt g x) (fiberAt f x) (fiberAt_zero g x) (fiberAt_zero f x)
      (fiberAt (f * g) x) (fiberAt_zero (f * g) x) (fun v => fiberAt_mul f g x v),
      HomologicalComplex.homologyMap_comp, hg x, hf x, Category.comp_id]
  inv_mem' {f} hf x := by
    have h := fiberRelativeMap_comp (fiberAt f x) (fiberAt f⁻¹ x) (fiberAt_zero f x)
      (fiberAt_zero f⁻¹ x) (Homeomorph.refl _) rfl (fun v => by
        rw [← fiberAt_mul, inv_mul_cancel]
        rfl)
    rw [fiberRelativeMap_id (Homeomorph.refl (RealFiber k)) rfl fun _ => rfl] at h
    have h' := congrArg (fun φ => HomologicalComplex.homologyMap φ k) h
    simp only [HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_comp] at h'
    unfold PreservesLocalOrientation
    rw [hf x, Category.id_comp] at h'
    exact h'.symm

def singularOrientedFiberHomeomorphisms (k : ℕ) : SimplexCategoryᵒᵖ ⥤ MonCat.{0} where
  obj n := MonCat.of (orientationPreservingGroup (SimplexWeight n.unop) k)
  map {a b} f := MonCat.ofHom
    { toFun := fun e => ⟨FiberHomeomorphism.changeBase (simplexWeightsMap f.unop) e.val,
        fun x => e.property (simplexWeightsMap f.unop x)⟩
      map_one' := Subtype.ext (map_one (FiberHomeomorphism.changeBase (simplexWeightsMap f.unop)))
      map_mul' := fun e e' => Subtype.ext
        (map_mul (FiberHomeomorphism.changeBase (simplexWeightsMap f.unop)) e.val e'.val) }
  map_id n := by
    refine MonCat.hom_ext (MonoidHom.ext fun e => Subtype.ext ?_)
    change FiberHomeomorphism.changeBase (simplexWeightsMap (𝟙 n.unop)) e.val = e.val
    rw [simplexWeightsMap_id, FiberHomeomorphism.changeBase_id]
    rfl
  map_comp f g := by
    refine MonCat.hom_ext (MonoidHom.ext fun e => Subtype.ext ?_)
    change FiberHomeomorphism.changeBase (simplexWeightsMap (g.unop ≫ f.unop)) e.val =
      FiberHomeomorphism.changeBase (simplexWeightsMap g.unop)
        (FiberHomeomorphism.changeBase (simplexWeightsMap f.unop) e.val)
    rw [simplexWeightsMap_comp, FiberHomeomorphism.changeBase_comp]
    rfl

def orientedBundleClassifyingSimplicialSet (k : ℕ) : SSet.{0} :=
  simplicialMonoidClassifyingSpace (singularOrientedFiberHomeomorphisms k)

def orientedToTopologicalBundleClassifying (k : ℕ) :
    orientedBundleClassifyingSimplicialSet k ⟶ topologicalBundleClassifyingSimplicialSet k :=
  simplicialMonoidClassifyingSpace_map
    { app := fun n => MonCat.ofHom (orientationPreservingGroup (SimplexWeight n.unop) k).subtype
      naturality := fun _ _ _ => rfl }

def SimplicialTwist.pullback {S S' : SSet.{0}} (τ : SimplicialTwist S k) (φ : S' ⟶ S) :
    SimplicialTwist S' k where
  map {m n} α x := τ.map α (φ.app (op n) x)
  cocycle {l m n} β α x t v := by
    have h : φ.app (op m) (S'.map α.op x) = S.map α.op (φ.app (op n) x) :=
      NatTrans.naturality_apply φ α.op x
    rw [h]
    exact τ.cocycle β α (φ.app (op n) x) t v

def orientedUniversalTwist (k : ℕ) :
    SimplicialTwist (orientedBundleClassifyingSimplicialSet k) k :=
  (universalTwist k).pullback (orientedToTopologicalBundleClassifying k)

abbrev OrientedBase (k : ℕ) := RealizationModel (orientedBundleClassifyingSimplicialSet k)

abbrev orientedTotal (k : ℕ) : TopCat.{0} := TopCat.of (orientedUniversalTwist k).Total

def orientedOffZero (k : ℕ) : Set (orientedTotal k) :=
  (range (orientedUniversalTwist k).zeroSection)ᶜ

def orientedProjection (k : ℕ) : orientedTotal k ⟶ TopCat.of (OrientedBase k) :=
  TopCat.ofHom (orientedUniversalTwist k).projection

def orientedFiberInclusion (k : ℕ) (n : SimplexCategory)
    (x : (orientedBundleClassifyingSimplicialSet k).obj (op n)) (t : Delta n) :
    TopCat.of (RealFiber k) ⟶ orientedTotal k :=
  TopCat.ofHom ⟨fun v => (orientedUniversalTwist k).point n x t v,
    ((orientedUniversalTwist k).continuous_point n x).comp (continuous_const.prodMk continuous_id)⟩

theorem mapsTo_orientedFiberInclusion (k : ℕ) (n : SimplexCategory)
    (x : (orientedBundleClassifyingSimplicialSet k).obj (op n)) (t : Delta n) :
    MapsTo (orientedFiberInclusion k n x t) ({0}ᶜ : Set (RealFiber k)) (orientedOffZero k) := by
  rintro v hv ⟨y, hy⟩
  apply hv
  have hy' : y = realizationModelMk (orientedBundleClassifyingSimplicialSet k) n x t := by
    have h := congrArg (orientedUniversalTwist k).projection hy
    rwa [(orientedUniversalTwist k).projection_zeroSection] at h
  have h₀ : (orientedUniversalTwist k).point n x t 0 = (orientedUniversalTwist k).point n x t v := by
    rw [hy'] at hy
    exact hy
  obtain ⟨c, hc⟩ := (orientedUniversalTwist k).exists_chart
    (realizationModelMk (orientedBundleClassifyingSimplicialSet k) n x t)
  have h := congrArg c.coord h₀
  rw [c.coord_point n x t 0 hc, c.coord_point n x t v hc] at h
  exact ((c.F n x t).injective (congrArg Prod.snd h)).symm

theorem homologyMap_eq_of_punctured_homotopy (F G : euclideanSpace k ⟶ euclideanSpace k)
    (hF : MapsTo F (euclideanPuncture k) (euclideanPuncture k))
    (hG : MapsTo G (euclideanPuncture k) (euclideanPuncture k))
    (H : ContinuousMap.Homotopy
      (⟨fun v => ⟨F v.1, hF v.2⟩, (F.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩ :
        C(euclideanPuncture k, euclideanPuncture k))
      ⟨fun v => ⟨G v.1, hG v.2⟩, (G.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩) :
    HomologicalComplex.homologyMap (relativePairComplexMap F _ _ hF) k =
      HomologicalComplex.homologyMap (relativePairComplexMap G _ _ hG) k := by
  cases k with
  | zero =>
    have e : F = G := by
      ext v : 1
      exact Subsingleton.elim (α := Fin 0 → ℝ) _ _
    subst e
    rfl
  | succ j =>
    let A := euclideanPuncture (j + 1)
    let res (F : euclideanSpace (j + 1) ⟶ euclideanSpace (j + 1)) (hF : MapsTo F A A) :
        TopCat.of A ⟶ TopCat.of A :=
      TopCat.ofHom ⟨fun v => ⟨F v.1, hF v.2⟩,
        (F.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
    let square (F : euclideanSpace (j + 1) ⟶ euclideanSpace (j + 1)) (hF : MapsTo F A A) :
        relativeSingularShortComplex A ⟶ relativeSingularShortComplex A :=
      { τ₁ := freeSimplicialComplexMap (TopCat.toSSet.map (res F hF))
        τ₂ := freeSimplicialComplexMap (TopCat.toSSet.map F)
        τ₃ := relativePairComplexMap F A A hF
        comm₁₂ := by
          ext n : 1
          apply ModuleCat.hom_ext
          refine Finsupp.lhom_ext fun s a => ?_
          change freeSimplicialMap (singularSubspaceMap A) n
              (freeSimplicialMap (TopCat.toSSet.map (res F hF)) n (Finsupp.single s a)) =
            freeSimplicialMap (TopCat.toSSet.map F) n
              (freeSimplicialMap (singularSubspaceMap A) n (Finsupp.single s a))
          rw [freeSimplicialMap_single, freeSimplicialMap_single, freeSimplicialMap_single,
            freeSimplicialMap_single]
          rfl
        comm₂₃ := (relativePairComplexMap_projection F A A hF).symm }
    have hmono : Mono (relativeHomologyConnecting A j) :=
      (relativeSingularShortExact A).mono_δ (j + 1) j (by simp)
        (contractibleFreeSingularHomologyIsZero (euclideanSpace (j + 1)) j)
    have habs : HomologicalComplex.homologyMap
          (freeSimplicialComplexMap (TopCat.toSSet.map (res F hF))) j =
        HomologicalComplex.homologyMap
          (freeSimplicialComplexMap (TopCat.toSSet.map (res G hG))) j := by
      have h : rationalHomologyMap (res F hF) j = rationalHomologyMap (res G hG) j :=
        rationalHomologyMap_homotopy H j
      rw [← cancel_mono (freeSingularHomologyIso (TopCat.of A) j).hom,
        freeSingularHomologyIso_natural, freeSingularHomologyIso_natural, h]
    have nat (F : euclideanSpace (j + 1) ⟶ euclideanSpace (j + 1)) (hF : MapsTo F A A) :=
      HomologicalComplex.HomologySequence.δ_naturality (square F hF) (relativeSingularShortExact A)
        (relativeSingularShortExact A) (j + 1) j (by simp)
    rw [← cancel_mono (relativeHomologyConnecting A j)]
    exact (nat F hF).symm.trans ((congrArg (relativeHomologyConnecting A j ≫ ·) habs).trans (nat G hG))

def fiberTopMap (h : RealFiber k ≃ₜ RealFiber k) : euclideanSpace k ⟶ euclideanSpace k :=
  TopCat.ofHom ⟨h, h.continuous⟩

theorem mapsTo_fiberTopMap (h : RealFiber k ≃ₜ RealFiber k) (h0 : h 0 = 0) :
    MapsTo (fiberTopMap h) (euclideanPuncture k) (euclideanPuncture k) :=
  mapsTo_compl_zero h h0

def fiberClassOf (h : RealFiber k ≃ₜ RealFiber k) (h0 : h 0 = 0) :
    (thomFiberPairComplex k).homology k :=
  HomologicalComplex.homologyMap (relativePairComplexMap (fiberTopMap h) _ _
    (mapsTo_fiberTopMap h h0)) k (thomBaseClass k)

theorem fiberClassOf_ne_zero (h : RealFiber k ≃ₜ RealFiber k) (h0 : h 0 = 0) :
    fiberClassOf h h0 ≠ 0 := by
  have h0' : h.symm 0 = 0 := h.symm_apply_eq.mpr h0.symm
  let e := relativePairHomeomorphIso (X := euclideanSpace k) (Y := euclideanSpace k) h
    (euclideanPuncture k) (euclideanPuncture k) (mapsTo_fiberTopMap h h0)
    (mapsTo_fiberTopMap h.symm h0')
  have hi : Function.Injective (HomologicalComplex.homologyMap e.hom k) :=
    (ConcreteCategory.bijective_of_isIso ((HomologicalComplex.homologyMapIso e k).hom)).injective
  intro hz
  have hb : thomBaseClass k = 0 := hi (hz.trans (map_zero (HomologicalComplex.homologyMap e.hom k).hom).symm)
  have h1 : (1 : ℚ) = 0 := by
    have := congrArg (euclideanLocalHomologyTopEquiv k) hb
    rwa [thomBaseClass, LinearEquiv.apply_symm_apply, map_zero] at this
  exact one_ne_zero h1

theorem fiberClassOf_comp (g h e : RealFiber k ≃ₜ RealFiber k) (g0 : g 0 = 0) (h0 : h 0 = 0)
    (e0 : e 0 = 0) (he : ∀ v, e v = h (g v)) (hg : PreservesLocalOrientation g g0) :
    fiberClassOf e e0 = fiberClassOf h h0 := by
  have hc : relativePairComplexMap (fiberTopMap e) _ _ (mapsTo_fiberTopMap e e0) =
      relativePairComplexMap (fiberTopMap g) _ _ (mapsTo_fiberTopMap g g0) ≫
        relativePairComplexMap (fiberTopMap h) _ _ (mapsTo_fiberTopMap h h0) :=
    fiberRelativeMap_comp g h g0 h0 e e0 he
  have hg' : HomologicalComplex.homologyMap
      (relativePairComplexMap (fiberTopMap g) _ _ (mapsTo_fiberTopMap g g0)) k = 𝟙 _ := hg
  unfold fiberClassOf
  rw [hc, HomologicalComplex.homologyMap_comp, hg', Category.id_comp]

theorem preservesLocalOrientation_transition {m n : SimplexCategory} (α : m ⟶ n)
    (x : (orientedBundleClassifyingSimplicialSet k).obj (op n)) (t : Delta m)
    (h0 : (orientedUniversalTwist k).transition α x t 0 = 0) :
    PreservesLocalOrientation ((orientedUniversalTwist k).transition α x t) h0 :=
  (barArrow (G := orientationPreservingGroup (SimplexWeight n) k) (N := n.len) x 0 (α 0)
    (Fin.zero_le _)).property (simplexWeightsMap α t)

variable {S : SSet.{0}} (τ : SimplicialTwist S k)

open Classical in
def chartRawClass (c : τ.Chart) (r : RealizationRaw S) : (thomFiberPairComplex k).homology k :=
  if c.W r.1 r.2.1 r.2.2 then fiberClassOf (c.F r.1 r.2.1 r.2.2) (c.F_zero _ _ _) else 0

def chartClass (c : τ.Chart)
    (hτ : ∀ {m n : SimplexCategory} (α : m ⟶ n) (x : S.obj (op n)) (t : Delta m),
      PreservesLocalOrientation (τ.transition α x t) (τ.transition_zero α x t)) :
    RealizationModel S → (thomFiberPairComplex k).homology k :=
  Quot.lift (chartRawClass τ c) fun a b h => by
    cases h with
    | step α x t =>
      change chartRawClass τ c (realizationRawMk S _ (S.map α.op x) t) =
        chartRawClass τ c (realizationRawMk S _ x (deltaMap α t))
      classical
      change (if c.W _ (S.map α.op x) t then
          fiberClassOf (c.F _ (S.map α.op x) t) (c.F_zero _ _ _) else 0) =
        if c.W _ x (deltaMap α t) then
          fiberClassOf (c.F _ x (deltaMap α t)) (c.F_zero _ _ _) else 0
      by_cases hw : c.W _ x (deltaMap α t)
      · rw [ite_eq_left ((c.W_step α x t).mpr hw), ite_eq_left hw]
        exact (fiberClassOf_comp (τ.transition α x t) (c.F _ (S.map α.op x) t)
          (c.F _ x (deltaMap α t)) (τ.transition_zero α x t) (c.F_zero _ _ _) (c.F_zero _ _ _)
          (fun v => (c.F_step α x t v hw).symm) (hτ α x t)).symm
      · rw [ite_eq_right fun h => hw ((c.W_step α x t).mp h), ite_eq_right hw]

theorem isOpen_chartClass_fiber (c : τ.Chart)
    (hτ : ∀ {m n : SimplexCategory} (α : m ⟶ n) (x : S.obj (op n)) (t : Delta m),
      PreservesLocalOrientation (τ.transition α x t) (τ.transition_zero α x t))
    (a : (thomFiberPairComplex k).homology k) :
    IsOpen (c.baseSet ∩ chartClass τ c hτ ⁻¹' {a}) := by
  refine isQuotientMap_quot_mk.isOpen_preimage.mp ?_
  change IsOpen (Set.ofPred fun r : (Σ n : SimplexCategory, Σ _ : S.obj (op n), Delta n) =>
    c.W r.1 r.2.1 r.2.2 ∧ chartRawClass τ c ⟨r.1, r.2.1, r.2.2⟩ = a)
  refine isOpen_sigma_iff.mpr fun n => isOpen_sigma_iff.mpr fun x => ?_
  refine isOpen_iff_mem_nhds.mpr fun t ht => ?_
  change c.W n x t ∧ chartRawClass τ c ⟨n, x, t⟩ = a at ht
  have := simplexWeight_locallyPathConnected n
  let U : Set (Delta n) := {s | c.W n x s}
  let V := pathComponentIn U t
  have hVo : IsOpen V := (c.isOpen_W n x).pathComponentIn t
  refine Filter.mem_of_superset (hVo.mem_nhds (mem_pathComponentIn_self ht.1)) fun s hs => ?_
  have hsW : c.W n x s := pathComponentIn_subset (F := U) hs
  refine ⟨hsW, ?_⟩
  obtain ⟨γ, hγ⟩ := (hs : JoinedIn U t s)
  have hcls (u : Delta n) (hu : c.W n x u) :
      chartRawClass τ c ⟨n, x, u⟩ = fiberClassOf (c.F n x u) (c.F_zero _ _ _) := ite_eq_left hu
  rw [hcls s hsW]
  refine Eq.trans ?_ ((hcls t ht.1).symm.trans ht.2)
  refine (congrArg (fun f => f (thomBaseClass k)) (homologyMap_eq_of_punctured_homotopy
    (fiberTopMap (c.F n x t)) (fiberTopMap (c.F n x s))
    (mapsTo_fiberTopMap _ (c.F_zero _ _ _)) (mapsTo_fiberTopMap _ (c.F_zero _ _ _))
    { toFun := fun p => ⟨c.F n x (γ p.1) p.2.1,
        mapsTo_fiberTopMap _ (c.F_zero _ _ _) p.2.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact (c.continuousOn_F n x).comp_continuous
          (f := fun p : unitInterval × euclideanPuncture k => (γ p.1, p.2.1))
          ((γ.continuous.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
          fun p => hγ p.1
      map_zero_left := fun v => by
        refine Subtype.ext ?_
        change c.F n x (γ 0) v.1 = c.F n x t v.1
        rw [γ.source]
      map_one_left := fun v => by
        refine Subtype.ext ?_
        change c.F n x (γ 1) v.1 = c.F n x s v.1
        rw [γ.target] })).symm

theorem chartClass_eq_of_mem_pathComponentIn (c : τ.Chart)
    (hτ : ∀ {m n : SimplexCategory} (α : m ⟶ n) (x : S.obj (op n)) (t : Delta m),
      PreservesLocalOrientation (τ.transition α x t) (τ.transition_zero α x t))
    (b b' : RealizationModel S) (hb : b ∈ c.baseSet) (hb' : b' ∈ pathComponentIn c.baseSet b) :
    chartClass τ c hτ b' = chartClass τ c hτ b := by
  let W := pathComponentIn c.baseSet b
  let a := chartClass τ c hτ b
  have hW : IsPreconnected W := (isPathConnected_pathComponentIn hb).isConnected.isPreconnected
  let u := c.baseSet ∩ chartClass τ c hτ ⁻¹' {a}
  let v := ⋃ a' ∈ ({a}ᶜ : Set _), c.baseSet ∩ chartClass τ c hτ ⁻¹' {a'}
  have hsub : W ⊆ u := by
    refine hW.subset_left_of_subset_union (v := v) (isOpen_chartClass_fiber τ c hτ a)
      (isOpen_biUnion fun a' _ => isOpen_chartClass_fiber τ c hτ a') ?_ ?_
      ⟨b, mem_pathComponentIn_self hb, hb, rfl⟩
    · refine disjoint_left.mpr fun y hy hy' => ?_
      obtain ⟨a', ha', h⟩ := mem_iUnion₂.mp hy'
      exact ha' (h.2.symm.trans hy.2)
    · intro y hy
      have hy' := pathComponentIn_subset hy
      by_cases h : chartClass τ c hτ y = a
      · exact Or.inl ⟨hy', h⟩
      · exact Or.inr (mem_iUnion₂.mpr ⟨_, h, hy', rfl⟩)
  exact (hsub hb').2

theorem SimplicialTwist.Chart.coord_zeroSection {τ : SimplicialTwist S k} (c : τ.Chart)
    (b : RealizationModel S) (hb : b ∈ c.baseSet) : c.coord (τ.zeroSection b) = (b, 0) := by
  obtain ⟨⟨n, x, t⟩, rfl⟩ := Quot.mk_surjective b
  have h : c.W n x t := hb
  change c.coord (τ.point n x t 0) = (realizationModelMk S n x t, 0)
  rw [c.coord_point n x t 0 h, c.F_zero]

theorem locallyPathConnected_realizationModel (S : SSet.{0}) :
    LocallyPathConnectedSpace (RealizationModel S) := by
  have := simplexWeight_locallyPathConnected
  have : LocallyPathConnectedSpace (RealizationRaw S) := inferInstanceAs
    (LocallyPathConnectedSpace (Σ n : SimplexCategory, Σ _ : S.obj (op n), SimplexWeight n))
  exact inferInstanceAs (LocallyPathConnectedSpace (Quot (RealizationRelation S)))

theorem exists_orientedThomChart (b : OrientedBase k)
    (ι : OrientedBase k → (euclideanSpace k ⟶ orientedTotal k))
    (rep : OrientedBase k → RealizationRaw (orientedBundleClassifyingSimplicialSet k))
    (hrep : ∀ b, Quot.mk _ (rep b) = b)
    (hι : ∀ b, ι b = orientedFiberInclusion k (rep b).1 (rep b).2.1 (rep b).2.2) :
    ∃ W : Set (OrientedBase k), IsOpen W ∧ b ∈ W ∧ Nonempty (ThomChart
      (orientedProjection k) (orientedOffZero k) k ι (B := TopCat.of (OrientedBase k)) W) := by
  let τ := orientedUniversalTwist k
  have := locallyPathConnected_realizationModel (orientedBundleClassifyingSimplicialSet k)
  obtain ⟨c, hb⟩ := τ.exists_chart b
  let W := pathComponentIn c.baseSet b
  have hWo : IsOpen W := c.isOpen_baseSet.pathComponentIn b
  have hW : W ⊆ c.baseSet := pathComponentIn_subset
  have hbW : b ∈ W := mem_pathComponentIn_self hb
  have hτ : ∀ {m n : SimplexCategory} (α : m ⟶ n)
      (x : (orientedBundleClassifyingSimplicialSet k).obj (op n)) (t : Delta m),
      PreservesLocalOrientation (τ.transition α x t) (τ.transition_zero α x t) :=
    fun α x t => preservesLocalOrientation_transition α x t _
  let j : W × RealFiber k → c.baseSet × RealFiber k := Prod.map (inclusion hW) id
  have hj : IsEmbedding j := (IsEmbedding.inclusion hW).prodMap IsEmbedding.id
  let g : W × RealFiber k → τ.Total := fun p => (c.homeomorph.symm (j p)).1
  have hg : IsEmbedding g :=
    IsEmbedding.subtypeVal.comp (c.homeomorph.symm.isEmbedding.comp hj)
  have hgv (w : W) (v : RealFiber k) : g (w, v) = c.inverse w.1 v := rfl
  have hproj (w : W) (v : RealFiber k) : τ.projection (g (w, v)) = w.1 :=
    c.projection_inverse w.1 v
  have hzero (w : W) : c.inverse w.1 0 = τ.zeroSection w.1 := by
    have hz : τ.zeroSection w.1 ∈ c.totalSet := by
      change τ.projection (τ.zeroSection w.1) ∈ c.baseSet
      rw [τ.projection_zeroSection]
      exact hW w.2
    have h := c.inverse_coord _ hz
    rwa [c.coord_zeroSection w.1 (hW w.2)] at h
  refine ⟨W, hWo, hbW, ⟨{
    map := TopCat.ofHom ⟨g, hg.continuous⟩
    isEmbedding := hg
    range_map := ?_
    projection := hproj
    mem_iff := ?_
    fiberClass := chartClass τ c hτ b
    fiberClass_ne := ?_
    fiber := ?_ }⟩⟩
  · ext z
    constructor
    · rintro ⟨⟨w, v⟩, rfl⟩
      change τ.projection (g (w, v)) ∈ W
      rw [hproj]
      exact w.2
    · intro hz
      have hz' : z ∈ c.totalSet := hW hz
      refine ⟨(⟨τ.projection z, hz⟩, (c.coord z).2), ?_⟩
      change c.inverse (τ.projection z) (c.coord z).2 = z
      rw [← c.coord_fst z]
      exact c.inverse_coord z hz'
  · intro w v
    change g (w, v) ∈ (range τ.zeroSection)ᶜ ↔ v ≠ 0
    refine not_congr ⟨fun ⟨y, hy⟩ => ?_, fun hv => ⟨w.1, ?_⟩⟩
    · have hy' : y = w.1 := by
        have h := congrArg τ.projection hy
        rwa [τ.projection_zeroSection, hproj] at h
      have h := congrArg c.coord hy
      rw [hy', c.coord_zeroSection w.1 (hW w.2), hgv, c.coord_inverse w.1 (hW w.2)] at h
      exact (congrArg Prod.snd h).symm
    · rw [hv, hgv, hzero]
  · obtain ⟨⟨n, x, t⟩, hr⟩ := Quot.mk_surjective b
    have hw : c.W n x t := by
      have h : realizationModelMk _ n x t = b := hr
      exact (h.symm ▸ hb : realizationModelMk (orientedBundleClassifyingSimplicialSet k) n x t ∈ c.baseSet)
    have e : chartClass τ c hτ b = fiberClassOf (c.F n x t) (c.F_zero _ _ _) := by
      rw [← hr]
      exact ite_eq_left hw
    rw [e]
    exact fiberClassOf_ne_zero _ _
  · intro w
    let r := rep w.1
    have hr : realizationModelMk _ r.1 r.2.1 r.2.2 = w.1 := hrep w.1
    have hw : c.W r.1 r.2.1 r.2.2 :=
      (hr.symm ▸ hW w.2 : realizationModelMk (orientedBundleClassifyingSimplicialSet k)
        r.1 r.2.1 r.2.2 ∈ c.baseSet)
    refine ⟨fiberTopMap (c.F r.1 r.2.1 r.2.2), fun v => ?_,
      mapsTo_fiberTopMap _ (c.F_zero _ _ _), ?_⟩
    · change c.inverse w.1 (c.F r.1 r.2.1 r.2.2 v) = ι w.1 v
      rw [← hr, c.inverse_mk _ _ _ _ hw, Homeomorph.symm_apply_apply, hr, hι]
      rfl
    · change fiberClassOf (c.F r.1 r.2.1 r.2.2) (c.F_zero _ _ _) = _
      rw [← chartClass_eq_of_mem_pathComponentIn τ c hτ b w.1 hb w.2, ← hr]
      exact (ite_eq_left hw).symm

end Novikov
