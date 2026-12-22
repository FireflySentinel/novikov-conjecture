module

public import Novikov.HomotopySphere.PontryaginThom
public import Novikov.OrientationSign

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Function Set Topology TopologicalSpace
open OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere

universe u v

open SmoothCobordism (closedModel)

section Transfer

theorem localHomologyCongr_injective {X X' : TopCat.{u}} {Y Y' : TopCat.{v}} (e : X ≃ₜ Y)
    (e' : X' ≃ₜ Y') (f : X ⟶ X') (g : Y ⟶ Y') (hf : Injective f) (hg : Injective g)
    (h : ∀ x, e' (f x) = g (e x)) (x : X) (y : Y) (hxy : e x = y) (x' : X') (y' : Y')
    (hfx : f x = x') (hgy : g y = y') (hxy' : e' x' = y') (n : ℕ)
    (a : localIntegralHomology X x n) (b : localIntegralHomology X' x' n)
    (b' : localIntegralHomology Y' y' n)
    (hb : HEq (injectiveLocalHomologyMap f hf x n a) b)
    (hb' : HEq (injectiveLocalHomologyMap g hg y n (localHomologyCongr e x y hxy n a)) b') :
    localHomologyCongr e' x' y' hxy' n b = b' := by
  subst hfx hgy
  obtain rfl := eq_of_heq hb
  obtain rfl := eq_of_heq hb'
  refine (localTransfer e x y hxy).homology_natural (localTransfer e' (f x) (g y) hxy') _ _
    (fun i c => ?_) n a
  obtain ⟨d, rfl⟩ := cokernel_f_surjective
    (integralSingularChainFunctor.map (puncturedSpaceInclusion X x)) i c
  have h1 := (exists_localTransfer e x y hxy).choose_spec i d
  have h2 := (exists_localTransfer e' (f x) (g y) hxy').choose_spec i
    ((integralSingularChainFunctor.map f).f i d)
  have hc1 : cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion X x)) ≫
      cokernel.map (integralSingularChainFunctor.map (puncturedSpaceInclusion X x))
        (integralSingularChainFunctor.map (puncturedSpaceInclusion X' (f x)))
        (integralSingularChainFunctor.map (puncturedMap f hf x))
        (integralSingularChainFunctor.map f)
        (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl) =
      integralSingularChainFunctor.map f ≫
        cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion X' (f x))) :=
    cokernel.π_desc _ _ _
  have hc2 : cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion Y y)) ≫
      cokernel.map (integralSingularChainFunctor.map (puncturedSpaceInclusion Y y))
        (integralSingularChainFunctor.map (puncturedSpaceInclusion Y' (g y)))
        (integralSingularChainFunctor.map (puncturedMap g hg y))
        (integralSingularChainFunctor.map g)
        (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl) =
      integralSingularChainFunctor.map g ≫
        cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion Y' (g y))) :=
    cokernel.π_desc _ _ _
  have e1 := ConcreteCategory.congr_hom (congrArg (fun q => q.f i) hc1) d
  have e2 := ConcreteCategory.congr_hom (congrArg (fun q => q.f i) hc2)
    ((singularTransfer e).equiv i d)
  refine (congrArg _ e1).trans (h2.trans ?_)
  refine Eq.trans ?_ ((congrArg _ h1).trans e2).symm
  exact congrArg _ (singularTransfer_natural e e' f g h i d)

end Transfer

section Real

def realLocalEquiv (Y : TopCat.{0}) (y : Y) (n : ℕ) :
    LocalHomology.Cycles.localSingularHomology Y y n ≃ₗ[ℤ] localIntegralHomology Y y n :=
  ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n).mapIso
    (RealLocalHomology.Cycles.localChainsIso Y y)).toLinearEquiv

theorem realLocalEquiv_symm_injective {Y Y' : TopCat.{0}} (f : Y ⟶ Y') (hf : Injective f)
    (y : Y) (y' : Y') (h : f y = y') (n : ℕ) (a : localIntegralHomology Y y n)
    (b : localIntegralHomology Y' y' n) (hb : HEq (injectiveLocalHomologyMap f hf y n a) b) :
    (realLocalEquiv Y' y' n).symm b =
      LocalChartMaps.Cycles.injectiveLocalHomologyMapTo f hf y y' h n
        ((realLocalEquiv Y y n).symm a) := by
  subst h
  obtain rfl := eq_of_heq hb
  obtain ⟨c, rfl⟩ := (realLocalEquiv Y y n).surjective a
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_eq]
  have hm : Set.MapsTo f ({y}ᶜ : Set Y) ({f y}ᶜ : Set Y') := fun z hz h => hz (hf h)
  have hpair : cokernel.map (integralSingularChainFunctor.map (puncturedSpaceInclusion Y y))
        (integralSingularChainFunctor.map (puncturedSpaceInclusion Y' (f y)))
        (integralSingularChainFunctor.map (puncturedMap f hf y))
        (integralSingularChainFunctor.map f)
        (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl) =
      localIntegralPairChainMap f hm := by
    refine (cancel_epi (cokernel.π _)).mp ?_
    exact (cokernel.π_desc _ _ _).trans (localIntegralPairChainMap_projection f hm).symm
  have hnat := localChainsIso_natural f hm
  have h1 := congrArg (fun q => HomologicalComplex.homologyMap q n) hnat
  simp only [HomologicalComplex.homologyMap_comp] at h1
  have h2 := ConcreteCategory.congr_hom h1 c
  change HomologicalComplex.homologyMap (cokernel.map
    (integralSingularChainFunctor.map (puncturedSpaceInclusion Y y))
    (integralSingularChainFunctor.map (puncturedSpaceInclusion Y' (f y)))
    (integralSingularChainFunctor.map (puncturedMap f hf y))
    (integralSingularChainFunctor.map f)
    (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl)) n (realLocalEquiv Y y n c) = _
  rw [hpair]
  exact h2.symm

end Real

variable {n : ℕ}

instance (M : OrientedHomotopySphere.{u} n) : Small.{0} M.space := by
  obtain ⟨B, hBc, -, hB⟩ := TopologicalSpace.exists_countable_basis M.space
  have := hBc.to_subtype
  refine small_of_injective (β := Set B) (f := fun x => {b : B | x ∈ (b : Set M.space)})
    fun x y h => ?_
  by_contra hxy
  obtain ⟨U, hU, hxU, hyU⟩ := hB.exists_subset_of_mem_open
    (show x ∈ ({y}ᶜ : Set M.space) from hxy) isOpen_compl_singleton
  have h' := Set.ext_iff.mp h ⟨U, hU⟩
  exact hyU (h'.mp hxU) rfl

abbrev Model (M : OrientedHomotopySphere.{u} n) : Type := Shrink.{0} M.space

instance (M : OrientedHomotopySphere.{u} n) : TopologicalSpace (Model M) :=
  TopologicalSpace.induced (equivShrink M.space).symm M.toClosedOrientedManifold.space.str

def modelHomeomorph (M : OrientedHomotopySphere.{u} n) : M.space ≃ₜ Model M :=
  (Equiv.toHomeomorphOfIsInducing (equivShrink M.space).symm ⟨rfl⟩).symm

abbrev modelTop (M : OrientedHomotopySphere.{u} n) : TopCat.{0} := TopCat.of (Model M)

instance (M : OrientedHomotopySphere.{u} n) : T2Space (Model M) :=
  (modelHomeomorph M).t2Space

instance (M : OrientedHomotopySphere.{u} n) : CompactSpace (Model M) :=
  (modelHomeomorph M).compactSpace

def modelClass (M : OrientedHomotopySphere.{u} n) : integralHomology (modelTop M) n :=
  integralHomologyCongr (X := M.space) (Y := modelTop M) (modelHomeomorph M) n M.fundamentalClass

def modelChart (M : OrientedHomotopySphere.{u} n)
    (φ : OpenPartialHomeomorph M.space (Fin n → ℝ)) :
    OpenPartialHomeomorph (Model M) (Fin n → ℝ) :=
  (modelHomeomorph M).symm.toOpenPartialHomeomorph.trans φ

theorem modelChart_apply (M : OrientedHomotopySphere.{u} n)
    (φ : OpenPartialHomeomorph M.space (Fin n → ℝ)) (x : M.space) :
    modelChart M φ (modelHomeomorph M x) = φ x :=
  congrArg φ ((modelHomeomorph M).symm_apply_apply x)

theorem mem_modelChart_source {M : OrientedHomotopySphere.{u} n}
    {φ : OpenPartialHomeomorph M.space (Fin n → ℝ)} {y : Model M} :
    y ∈ (modelChart M φ).source ↔ (modelHomeomorph M).symm y ∈ φ.source := by
  simp [modelChart]

theorem mem_modelChart {M : OrientedHomotopySphere.{u} n}
    {φ : OpenPartialHomeomorph M.space (Fin n → ℝ)} {x : M.space} (hx : x ∈ φ.source) :
    modelHomeomorph M x ∈ (modelChart M φ).source := by
  rw [mem_modelChart_source, (modelHomeomorph M).symm_apply_apply]
  exact hx

def modelLocalClass (M : OrientedHomotopySphere.{u} n) (y : Model M) :
    LocalHomology.Cycles.localSingularHomology (modelTop M) y n :=
  (realLocalEquiv (modelTop M) y n).symm
    (localIntegralHomologyMap (modelTop M) y n (modelClass M))

def chartSign (M : OrientedHomotopySphere.{u} n)
    (φ : OpenPartialHomeomorph M.space (Fin n → ℝ)) (x : M.space) (hx : x ∈ φ.source) : ℤ :=
  (RealLocalHomology.Cycles.topIso n).hom
    ((chartIso n (modelChart M φ) (modelHomeomorph M x) (mem_modelChart hx) n).hom
      (modelLocalClass M (modelHomeomorph M x)))

def generatorSign (n : ℕ) : ℤ :=
  euclideanLocalEquiv n (uliftLocalCongr.{u} n (localGenerator.{u} n))

theorem isUnit_of_addEquiv (f : ℤ ≃+ ℤ) : IsUnit (f 1) := by
  obtain ⟨m, hm⟩ := f.surjective 1
  have h : m * f 1 = 1 := by
    rw [← smul_eq_mul, ← map_zsmul, smul_eq_mul, mul_one, hm]
  exact IsUnit.of_mul_eq_one m (by rw [mul_comm]; exact h)

theorem isUnit_generatorSign (n : ℕ) : IsUnit (generatorSign.{u} n) := by
  obtain ⟨e, he⟩ := (exists_localGenerator.{u} n).choose_spec
  let f : ℤ ≃+ ℤ := e.toAddEquiv.symm.trans
    ((uliftLocalCongr.{u} n).trans (euclideanLocalEquiv n).toAddEquiv)
  have h : f 1 = generatorSign.{u} n := by
    have e1 : e.toAddEquiv.symm 1 = localGenerator.{u} n := by
      rw [AddEquiv.symm_apply_eq]
      exact he.symm
    change euclideanLocalEquiv n (uliftLocalCongr n (e.toAddEquiv.symm 1)) = _
    rw [e1]
    rfl
  exact h ▸ isUnit_of_addEquiv f

theorem isUnit_chartSign (M : OrientedHomotopySphere.{u} n)
    (φ : OpenPartialHomeomorph M.space (Fin n → ℝ)) (x : M.space) (hx : x ∈ φ.source) :
    IsUnit (chartSign M φ x hx) := by
  obtain ⟨e, he⟩ := M.localOrientation x
  set y := modelHomeomorph M x with hy
  let t := localHomologyCongr (X := M.space) (Y := modelTop M) (modelHomeomorph M) x y rfl n
  let c := chartIso n (modelChart M φ) y (mem_modelChart hx) n
  let f : ℤ ≃+ ℤ := e.toAddEquiv.symm.trans (t.trans ((realLocalEquiv (modelTop M) y
    n).symm.toAddEquiv.trans (c.toLinearEquiv.toAddEquiv.trans
      (RealLocalHomology.Cycles.topIso n).toLinearEquiv.toAddEquiv)))
  have h : f 1 = chartSign M φ x hx := by
    have e1 : e.toAddEquiv.symm 1 = localIntegralHomologyMap M.space x n M.fundamentalClass := by
      rw [AddEquiv.symm_apply_eq]
      exact he.symm
    have e2 : t (localIntegralHomologyMap M.space x n M.fundamentalClass) =
        localIntegralHomologyMap (modelTop M) y n (modelClass M) :=
      localHomologyCongr_toLocal (X := M.space) (Y := modelTop M) (modelHomeomorph M) x y rfl n _
    change (RealLocalHomology.Cycles.topIso n).hom (c.hom
      ((realLocalEquiv (modelTop M) y n).symm (t (e.toAddEquiv.symm 1)))) = _
    rw [e1, e2]
    rfl
  exact h ▸ isUnit_of_addEquiv f

def modelSource (M : OrientedHomotopySphere.{u} n)
    (φ : OpenPartialHomeomorph M.space (Fin n → ℝ)) : Opens (Model M) :=
  ⟨(modelChart M φ).source, (modelChart M φ).open_source⟩

def sourceHomeomorph (M : OrientedHomotopySphere.{u} n)
    (φ : OpenPartialHomeomorph M.space (Fin n → ℝ)) :
    TopCat.of (⟨φ.source, φ.open_source⟩ : Opens M.space) ≃ₜ TopCat.of (modelSource M φ) :=
  (modelHomeomorph M).subtype fun z => by
    change z ∈ φ.source ↔ modelHomeomorph M z ∈ (modelChart M φ).source
    rw [mem_modelChart_source, (modelHomeomorph M).symm_apply_apply]

theorem isPositiveChart_iff (M : OrientedHomotopySphere.{u} n)
    (φ : OpenPartialHomeomorph M.space (Fin n → ℝ)) :
    IsPositiveChart M φ ↔
      ∀ (x : M.space) (hx : x ∈ φ.source), chartSign M φ x hx = generatorSign.{u} n := by
  have main : ∀ (x : M.space) (hx : x ∈ φ.source),
      (∃ c : localIntegralHomology (TopCat.of (⟨φ.source, φ.open_source⟩ : Opens M.space))
          ⟨x, hx⟩ n,
        injectiveLocalHomologyMap (Y := M.space)
            (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) Subtype.val_injective
            ⟨x, hx⟩ n c = localIntegralHomologyMap M.space x n M.fundamentalClass ∧
          HEq (injectiveLocalHomologyMap
            (X := TopCat.of (⟨φ.source, φ.open_source⟩ : Opens M.space))
            (Y := TopCat.of (ULift.{u} (Fin n → ℝ)))
            (TopCat.ofHom ⟨fun v => ULift.up (φ v.1 - φ x),
              continuous_uliftUp.comp
                ((φ.continuousOn.comp_continuous continuous_subtype_val fun v => v.2).sub
                  continuous_const)⟩)
            (fun a b h => Subtype.ext (φ.injOn a.2 b.2
              (sub_left_injective (congrArg ULift.down h)))) ⟨x, hx⟩ n c)
            (localGenerator.{u} n)) ↔ chartSign M φ x hx = generatorSign.{u} n := by
    intro x hx
    set y := modelHomeomorph M x with hy
    have hys : y ∈ (modelChart M φ).source := mem_modelChart hx
    set j0 : TopCat.of (modelSource M φ) ⟶ modelTop M :=
      TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ with hj0
    set h0 : TopCat.of (modelSource M φ) ⟶ TopCat.of (Fin n → ℝ) :=
      LocalChartMaps.Cycles.openPartialSourceMap (X := modelTop M)
        (Y := TopCat.of (Fin n → ℝ)) (centeredChart n (modelChart M φ) y) with hh0
    have hj0i : Injective j0 := Subtype.val_injective
    have hh0i : Injective h0 := LocalChartMaps.Cycles.openPartialSourceMap_injective
      (X := modelTop M) (Y := TopCat.of (Fin n → ℝ)) (centeredChart n (modelChart M φ) y)
    have hh0v : h0 ⟨y, hys⟩ = (0 : Fin n → ℝ) := centeredChart_at_point n (modelChart M φ) y
    have hh0f : ∀ v : modelSource M φ, h0 v = modelChart M φ v.1 - modelChart M φ y :=
      fun v => centeredChart_apply n (modelChart M φ) y v.1
    have key : ∀ c0 : localIntegralHomology (TopCat.of (modelSource M φ)) ⟨y, hys⟩ n,
        ∀ b : localIntegralHomology (modelTop M) y n,
        HEq (injectiveLocalHomologyMap j0 hj0i ⟨y, hys⟩ n c0) b →
        ∀ d : localIntegralHomology (TopCat.of (Fin n → ℝ)) 0 n,
        HEq (injectiveLocalHomologyMap h0 hh0i ⟨y, hys⟩ n c0) d →
        (chartIso n (modelChart M φ) y hys n).hom ((realLocalEquiv (modelTop M) y n).symm b) =
          (realLocalEquiv (TopCat.of (Fin n → ℝ)) 0 n).symm d := by
      intro c0 b hb d hd
      rw [realLocalEquiv_symm_injective j0 hj0i ⟨y, hys⟩ y rfl n c0 b hb,
        realLocalEquiv_symm_injective h0 hh0i ⟨y, hys⟩ (0 : Fin n → ℝ) hh0v n c0 d hd]
      exact ConcreteCategory.congr_hom
        (LocalChartMaps.Cycles.openPartialLocalHomologyIsoTo_source (X := modelTop M)
          (Y := TopCat.of (Fin n → ℝ)) (centeredChart n (modelChart M φ) y) y 0 hys
          (centeredChart_at_point n (modelChart M φ) y) n)
          ((realLocalEquiv (TopCat.of (modelSource M φ)) ⟨y, hys⟩ n).symm c0)
    have transferJ : ∀ (c : localIntegralHomology
          (TopCat.of (⟨φ.source, φ.open_source⟩ : Opens M.space)) ⟨x, hx⟩ n),
        localHomologyCongr (X := M.space) (Y := modelTop M) (modelHomeomorph M) x y rfl n
            (injectiveLocalHomologyMap (Y := M.space)
              (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) Subtype.val_injective
              ⟨x, hx⟩ n c) =
          injectiveLocalHomologyMap j0 hj0i ⟨y, hys⟩ n
            (localHomologyCongr (sourceHomeomorph M φ) ⟨x, hx⟩ ⟨y, hys⟩ rfl n c) := by
      intro c
      exact localHomologyCongr_injective (X' := M.space) (Y' := modelTop M)
        (sourceHomeomorph M φ) (modelHomeomorph M)
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) j0 Subtype.val_injective hj0i
        (fun _ => rfl) ⟨x, hx⟩ ⟨y, hys⟩ rfl x y rfl rfl rfl n c _ _ HEq.rfl HEq.rfl
    set t := localHomologyCongr (X := M.space) (Y := modelTop M) (modelHomeomorph M) x y rfl n
      with ht
    have tμ : t (localIntegralHomologyMap M.space x n M.fundamentalClass) =
        localIntegralHomologyMap (modelTop M) y n (modelClass M) :=
      localHomologyCongr_toLocal (X := M.space) (Y := modelTop M) (modelHomeomorph M) x y rfl n _
    set g0 := uliftLocalCongr.{u} n (localGenerator.{u} n) with hg0
    have transferH : ∀ (c : localIntegralHomology
          (TopCat.of (⟨φ.source, φ.open_source⟩ : Opens M.space)) ⟨x, hx⟩ n),
        HEq (injectiveLocalHomologyMap
            (X := TopCat.of (⟨φ.source, φ.open_source⟩ : Opens M.space))
            (Y := TopCat.of (ULift.{u} (Fin n → ℝ)))
            (TopCat.ofHom ⟨fun v => ULift.up (φ v.1 - φ x),
              continuous_uliftUp.comp
                ((φ.continuousOn.comp_continuous continuous_subtype_val fun v => v.2).sub
                  continuous_const)⟩)
            (fun a b h => Subtype.ext (φ.injOn a.2 b.2
              (sub_left_injective (congrArg ULift.down h)))) ⟨x, hx⟩ n c)
            (localGenerator.{u} n) ↔
          ∀ d : localIntegralHomology (TopCat.of (Fin n → ℝ)) 0 n,
            HEq (injectiveLocalHomologyMap h0 hh0i ⟨y, hys⟩ n
              (localHomologyCongr (sourceHomeomorph M φ) ⟨x, hx⟩ ⟨y, hys⟩ rfl n c)) d →
            d = g0 := by
      intro c
      set h1 : TopCat.of (⟨φ.source, φ.open_source⟩ : Opens M.space) ⟶
          TopCat.of (ULift.{u} (Fin n → ℝ)) :=
        TopCat.ofHom ⟨fun v => ULift.up (φ v.1 - φ x),
          continuous_uliftUp.comp
            ((φ.continuousOn.comp_continuous continuous_subtype_val fun v => v.2).sub
              continuous_const)⟩ with hh1
      have hh1i : Injective h1 := fun a b h => Subtype.ext (φ.injOn a.2 b.2
        (sub_left_injective (congrArg ULift.down h)))
      have hsq : ∀ v, (Homeomorph.ulift : ULift.{u} (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) (h1 v) =
          h0 (sourceHomeomorph M φ v) := by
        intro v
        rw [hh0f]
        change φ v.1 - φ x = modelChart M φ (modelHomeomorph M v.1) -
          modelChart M φ (modelHomeomorph M x)
        rw [modelChart_apply, modelChart_apply]
      have hz : h1 ⟨x, hx⟩ = ULift.up 0 := congrArg ULift.up (sub_self (φ x))
      have hz' : (Homeomorph.ulift : ULift.{u} (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) (h1 ⟨x, hx⟩) = 0 :=
        sub_self (φ x)
      have trans : ∀ d : localIntegralHomology (TopCat.of (Fin n → ℝ)) 0 n,
          HEq (injectiveLocalHomologyMap h0 hh0i ⟨y, hys⟩ n
            (localHomologyCongr (sourceHomeomorph M φ) ⟨x, hx⟩ ⟨y, hys⟩ rfl n c)) d →
          localHomologyCongr (X := TopCat.of (ULift.{u} (Fin n → ℝ)))
            (Y := TopCat.of (Fin n → ℝ)) Homeomorph.ulift (h1 ⟨x, hx⟩) (0 : Fin n → ℝ) hz' n
            (injectiveLocalHomologyMap h1 hh1i ⟨x, hx⟩ n c) = d := fun d hd =>
        localHomologyCongr_injective (X' := TopCat.of (ULift.{u} (Fin n → ℝ)))
          (Y' := TopCat.of (Fin n → ℝ)) (sourceHomeomorph M φ) Homeomorph.ulift h1 h0 hh1i hh0i
          hsq ⟨x, hx⟩ ⟨y, hys⟩ rfl (h1 ⟨x, hx⟩) (0 : Fin n → ℝ) rfl hh0v hz' n c _ d HEq.rfl hd
      have gen : ∀ (z : ULift.{u} (Fin n → ℝ)) (hz : z = ULift.up 0)
          (hz' : (Homeomorph.ulift : ULift.{u} (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) z = 0)
          (a : localIntegralHomology (TopCat.of (ULift.{u} (Fin n → ℝ))) z n),
          HEq a (localGenerator.{u} n) ↔
            localHomologyCongr (X := TopCat.of (ULift.{u} (Fin n → ℝ)))
              (Y := TopCat.of (Fin n → ℝ)) Homeomorph.ulift z (0 : Fin n → ℝ) hz' n a = g0 := by
        rintro z rfl hz' a
        rw [heq_iff_eq]
        exact ⟨fun h => h ▸ rfl, fun h => (localHomologyCongr
          (X := TopCat.of (ULift.{u} (Fin n → ℝ))) (Y := TopCat.of (Fin n → ℝ)) Homeomorph.ulift
          (ULift.up 0) (0 : Fin n → ℝ) hz' n).injective h⟩
      refine (gen _ hz hz' _).trans ⟨fun h d hd => (trans d hd).symm.trans h, fun h => ?_⟩
      have hpt : h0 ⟨y, hys⟩ = (0 : Fin n → ℝ) := hh0v
      have hex : ∀ (z : Fin n → ℝ) (hz : h0 ⟨y, hys⟩ = z)
          (a : localIntegralHomology (TopCat.of (modelSource M φ)) ⟨y, hys⟩ n),
          ∃ d : localIntegralHomology (TopCat.of (Fin n → ℝ)) z n,
            HEq (injectiveLocalHomologyMap h0 hh0i ⟨y, hys⟩ n a) d := by
        rintro z rfl a
        exact ⟨_, HEq.rfl⟩
      obtain ⟨d, hd⟩ := hex 0 hpt
        (localHomologyCongr (sourceHomeomorph M φ) ⟨x, hx⟩ ⟨y, hys⟩ rfl n c)
      exact (trans d hd).trans (h d hd)
    have hsurj : ∃ c0 : localIntegralHomology (TopCat.of (modelSource M φ)) ⟨y, hys⟩ n,
        HEq (injectiveLocalHomologyMap j0 hj0i ⟨y, hys⟩ n c0)
          (localIntegralHomologyMap (modelTop M) y n (modelClass M)) := by
      let i := LocalExcision.Cycles.localExcisionHomologyIso (modelTop M)
        (modelChart M φ).source y hys (modelChart M φ).open_source n
      set r := i.inv (modelLocalClass M y) with hr
      refine ⟨realLocalEquiv (TopCat.of (modelSource M φ)) ⟨y, hys⟩ n r, heq_of_eq ?_⟩
      apply (realLocalEquiv (modelTop M) y n).symm.injective
      rw [realLocalEquiv_symm_injective j0 hj0i ⟨y, hys⟩ y rfl n _ _ HEq.rfl]
      refine (congrArg _ ((realLocalEquiv (TopCat.of (modelSource M φ)) ⟨y, hys⟩ n).symm_apply_apply
        r)).trans ?_
      exact ConcreteCategory.congr_hom i.inv_hom_id (modelLocalClass M y)
    have hsign : ∀ c0 : localIntegralHomology (TopCat.of (modelSource M φ)) ⟨y, hys⟩ n,
        HEq (injectiveLocalHomologyMap j0 hj0i ⟨y, hys⟩ n c0)
          (localIntegralHomologyMap (modelTop M) y n (modelClass M)) →
        ∀ d : localIntegralHomology (TopCat.of (Fin n → ℝ)) 0 n,
        HEq (injectiveLocalHomologyMap h0 hh0i ⟨y, hys⟩ n c0) d →
        chartSign M φ x hx = euclideanLocalEquiv n d := by
      intro c0 hc0 d hd
      refine congrArg (RealLocalHomology.Cycles.topIso n).hom ((key c0 _ hc0 d hd).trans ?_)
      change (realLocalEquiv (TopCat.of (Fin n → ℝ)) 0 n).symm d =
        (realLocalEquiv (TopCat.of (Fin n → ℝ)) 0 n).symm
          ((integralLocalHomologyEquiv (TopCat.of (Fin n → ℝ)) 0 n).symm
            (integralLocalHomologyEquiv (TopCat.of (Fin n → ℝ)) 0 n d))
      rw [LinearEquiv.symm_apply_apply]
    constructor
    · rintro ⟨c, hcj, hch⟩
      set c0 := localHomologyCongr (sourceHomeomorph M φ) ⟨x, hx⟩ ⟨y, hys⟩ rfl n c with hc0
      have hj : HEq (injectiveLocalHomologyMap j0 hj0i ⟨y, hys⟩ n c0)
          (localIntegralHomologyMap (modelTop M) y n (modelClass M)) := by
        refine heq_of_eq ((transferJ c).symm.trans ?_)
        exact (congrArg t hcj).trans tμ
      have hex : ∀ (z : Fin n → ℝ) (hz : h0 ⟨y, hys⟩ = z),
          ∃ d : localIntegralHomology (TopCat.of (Fin n → ℝ)) z n,
            HEq (injectiveLocalHomologyMap h0 hh0i ⟨y, hys⟩ n c0) d := by
        rintro z rfl
        exact ⟨_, HEq.rfl⟩
      obtain ⟨d, hd⟩ := hex 0 hh0v
      rw [hsign c0 hj d hd, (transferH c).mp hch d hd]
      rfl
    · intro hs
      obtain ⟨c0, hc0⟩ := hsurj
      set c := (localHomologyCongr (sourceHomeomorph M φ) ⟨x, hx⟩ ⟨y, hys⟩ rfl n).symm c0 with hc
      have hcc : localHomologyCongr (sourceHomeomorph M φ) ⟨x, hx⟩ ⟨y, hys⟩ rfl n c = c0 :=
        AddEquiv.apply_symm_apply _ _
      refine ⟨c, t.injective ?_, (transferH c).mpr fun d hd => ?_⟩
      · rw [ht, transferJ c, hcc]
        exact (eq_of_heq hc0).trans tμ.symm
      · rw [hcc] at hd
        have h1 := hsign c0 hc0 d hd
        exact (euclideanLocalEquiv n).injective (h1.symm.trans hs)
  constructor
  · intro h x hx
    exact (main x hx).mp (h ⟨x, hx⟩)
  · intro h x
    exact (main x.1 x.2).mpr (h x.1 x.2)

theorem chartSign_eq_mul_sign (M : OrientedHomotopySphere.{u} n)
    (φ ψ : OpenPartialHomeomorph M.space (Fin n → ℝ)) (x : M.space) (hx : x ∈ φ.source)
    (hx' : x ∈ ψ.source) (hdet : (fderiv ℝ (φ.symm.trans ψ) (φ x)).det ≠ 0) :
    chartSign M ψ x hx' =
      (SignType.sign (fderiv ℝ (φ.symm.trans ψ) (φ x)).det : ℤ) * chartSign M φ x hx := by
  have e1 : ((modelChart M φ).symm.trans (modelChart M ψ) : (Fin n → ℝ) → (Fin n → ℝ)) =
      φ.symm.trans ψ :=
    funext fun z => congrArg ψ ((modelHomeomorph M).symm_apply_apply (φ.symm z))
  have e2 : fderiv ℝ ((modelChart M φ).symm.trans (modelChart M ψ))
        (modelChart M φ (modelHomeomorph M x)) = fderiv ℝ (φ.symm.trans ψ) (φ x) := by
    rw [e1, modelChart_apply]
  have h := chartIso_transition n (modelChart M φ) (modelChart M ψ) (modelHomeomorph M x)
    (mem_modelChart hx) (mem_modelChart hx') (e2 ▸ hdet)
    (modelLocalClass M (modelHomeomorph M x))
  rw [e2] at h
  unfold chartSign
  rw [h, map_zsmul, smul_eq_mul]

def modelGlobalClass (M : OrientedHomotopySphere.{u} n) :
    HomologyWithSupports.Cycles.singularHomologyWithSupport (modelTop M) Set.univ n :=
  HomologicalComplex.homologyMap
    (LocalHomology.Cycles.relativeChainProjection (modelTop M) (Set.univ : Set (modelTop M))ᶜ) n
    (HomologicalComplex.homologyMap
      (RealLocalHomology.Cycles.coefficientIso.inv.app (modelTop M)) n (modelClass M))

theorem localHomologyToPoint_modelGlobalClass (M : OrientedHomotopySphere.{u} n) (y : Model M) :
    LocalHomologyPresheaf.Cycles.localHomologyToPoint (modelTop M) Set.univ y (Set.mem_univ y) n
      (modelGlobalClass M) = modelLocalClass M y := by
  apply (realLocalEquiv (modelTop M) y n).injective
  unfold modelLocalClass
  rw [LinearEquiv.apply_symm_apply]
  have hchain : RealLocalHomology.Cycles.coefficientIso.hom.app (modelTop M) ≫
      cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion (modelTop M) y)) =
      (LocalHomology.Cycles.relativeChainProjection (modelTop M) (Set.univ : Set (modelTop M))ᶜ ≫
        LocalHomologyPresheaf.Cycles.relativeComplementChainToPoint (modelTop M) Set.univ y
          (Set.mem_univ y)) ≫
          (RealLocalHomology.Cycles.localChainsIso (modelTop M) y).hom := by
    rw [LocalHomologyPresheaf.Cycles.relativeComplementChainToPoint_projection]
    exact (cokernel.π_desc _ _ _).symm
  set b := HomologicalComplex.homologyMap
    (RealLocalHomology.Cycles.coefficientIso.inv.app (modelTop M)) n (modelClass M) with hb
  have hμ : HomologicalComplex.homologyMap
      (RealLocalHomology.Cycles.coefficientIso.hom.app (modelTop M)) n b = modelClass M := by
    have h := congrArg (fun q => HomologicalComplex.homologyMap (q.app (modelTop M)) n)
      RealLocalHomology.Cycles.coefficientIso.inv_hom_id
    simp only [NatTrans.comp_app, HomologicalComplex.homologyMap_comp, NatTrans.id_app,
      HomologicalComplex.homologyMap_id] at h
    exact ConcreteCategory.congr_hom h (modelClass M)
  have h := congrArg (fun f => HomologicalComplex.homologyMap f n) hchain
  simp only [HomologicalComplex.homologyMap_comp] at h
  have h' := ConcreteCategory.congr_hom h b
  change _ = (HomologicalComplex.homologyMap (cokernel.π (integralSingularChainFunctor.map
    (puncturedSpaceInclusion (modelTop M) y))) n).hom (modelClass M)
  rw [← hμ]
  have c1 := ConcreteCategory.congr_hom (HomologicalComplex.homologyMap_comp
    (LocalHomology.Cycles.relativeChainProjection (modelTop M) (Set.univ : Set (modelTop M))ᶜ ≫
      LocalHomologyPresheaf.Cycles.relativeComplementChainToPoint (modelTop M) Set.univ y
        (Set.mem_univ y)) (RealLocalHomology.Cycles.localChainsIso (modelTop M) y).hom n) b
  have c2 := ConcreteCategory.congr_hom (HomologicalComplex.homologyMap_comp
    (LocalHomology.Cycles.relativeChainProjection (modelTop M) (Set.univ : Set (modelTop M))ᶜ)
    (LocalHomologyPresheaf.Cycles.relativeComplementChainToPoint (modelTop M) Set.univ y
      (Set.mem_univ y)) n) b
  exact (c1.trans (congrArg (HomologicalComplex.homologyMap
    (RealLocalHomology.Cycles.localChainsIso (modelTop M) y).hom n) c2)).symm.trans h'.symm

theorem eventually_chartSign_eq (M : OrientedHomotopySphere.{u} n)
    (φ : OpenPartialHomeomorph M.space (Fin n → ℝ)) (x : M.space) (hx : x ∈ φ.source) :
    ∀ᶠ z in 𝓝 x, ∀ hz : z ∈ φ.source, chartSign M φ z hz = chartSign M φ x hx := by
  set ψ := modelChart M φ with hψ
  set m := chartSign M φ x hx with hm
  have key : ∀ (z : M.space) (hz : z ∈ φ.source) (s : ℤ), chartSign M φ z hz = s ↔
      modelLocalClass M (modelHomeomorph M z) =
        s • chartLocalClass n ψ (modelHomeomorph M z) (mem_modelChart hz) := by
    intro z hz s
    let c := chartIso n ψ (modelHomeomorph M z) (mem_modelChart hz) n ≪≫
      RealLocalHomology.Cycles.topIso n
    have h1 : c.hom (chartLocalClass n ψ (modelHomeomorph M z) (mem_modelChart hz)) = (1 : ℤ) := by
      unfold chartLocalClass
      change (RealLocalHomology.Cycles.topIso n).hom ((chartIso n ψ _ _ n).hom
        ((chartIso n ψ _ _ n).inv ((RealLocalHomology.Cycles.topIso n).inv (1 : ℤ)))) = 1
      have a1 := ConcreteCategory.congr_hom
        (chartIso n ψ (modelHomeomorph M z) (mem_modelChart hz) n).inv_hom_id
        ((RealLocalHomology.Cycles.topIso n).inv (1 : ℤ))
      have a2 := ConcreteCategory.congr_hom (RealLocalHomology.Cycles.topIso n).inv_hom_id (1 : ℤ)
      exact (congrArg (RealLocalHomology.Cycles.topIso n).hom a1).trans a2
    have h2 : c.hom (modelLocalClass M (modelHomeomorph M z)) = chartSign M φ z hz := rfl
    have hinj : Injective c.hom := c.toLinearEquiv.injective
    constructor
    · intro h
      refine hinj ?_
      rw [h2, h, map_zsmul, h1]
      exact (mul_one s).symm
    · intro h
      rw [← h2, h, map_zsmul, h1]
      exact mul_one s
  have hglob := chartLocalClass_locallyConstant_multiple n ψ (modelGlobalClass M)
    (modelHomeomorph M x) (mem_modelChart hx) m (by
      rw [localHomologyToPoint_modelGlobalClass]
      exact (key x hx m).mp hm.symm)
  have hev := (modelHomeomorph M).continuous.continuousAt.eventually hglob
  filter_upwards [hev] with z hz hzs
  refine (key z hzs m).mpr ?_
  rw [← localHomologyToPoint_modelGlobalClass]
  exact hz (mem_modelChart hzs)

theorem isPositiveChart_of_isPreconnected (M : OrientedHomotopySphere.{u} n)
    (φ : OpenPartialHomeomorph M.space (Fin n → ℝ)) (hφ : IsPreconnected φ.source)
    (x : M.space) (hx : x ∈ φ.source) (h : chartSign M φ x hx = generatorSign.{u} n) :
    IsPositiveChart M φ := by
  classical
  rw [isPositiveChart_iff]
  intro z hz
  have : PreconnectedSpace φ.source := isPreconnected_iff_preconnectedSpace.mp hφ
  have hlc : IsLocallyConstant fun z : φ.source => chartSign M φ z.1 z.2 := by
    refine IsLocallyConstant.iff_eventually_eq _ |>.mpr fun a => ?_
    have := continuous_subtype_val.continuousAt.eventually (eventually_chartSign_eq M φ a.1 a.2)
    filter_upwards [this] with b hb
    exact hb b.2
  rw [← h]
  exact hlc.apply_eq_of_preconnectedSpace ⟨z, hz⟩ ⟨x, hx⟩

theorem det_pos_of_isPositiveChart {M : OrientedHomotopySphere.{u} n}
    {φ ψ : OpenPartialHomeomorph M.space (Fin n → ℝ)} (hφ : IsPositiveChart M φ)
    (hψ : IsPositiveChart M ψ) (x : M.space) (hx : x ∈ φ.source) (hx' : x ∈ ψ.source)
    (hdet : (fderiv ℝ (φ.symm.trans ψ) (φ x)).det ≠ 0) :
    0 < (fderiv ℝ (φ.symm.trans ψ) (φ x)).det := by
  have h := chartSign_eq_mul_sign M φ ψ x hx hx' hdet
  rw [(isPositiveChart_iff M φ).mp hφ x hx, (isPositiveChart_iff M ψ).mp hψ x hx'] at h
  have hu := (isUnit_generatorSign.{u} n).ne_zero
  have h1 : (SignType.sign (fderiv ℝ (φ.symm.trans ψ) (φ x)).det : ℤ) = 1 :=
    mul_right_cancel₀ hu (h.symm.trans (one_mul _).symm)
  refine lt_of_le_of_ne (not_lt.mp fun hneg => ?_) hdet.symm
  rw [sign_neg hneg] at h1
  exact absurd h1 (by decide)

def flipFirst (n : ℕ) [NeZero n] : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearEquiv.piCongrRight fun i =>
    if i = 0 then ContinuousLinearEquiv.neg ℝ else ContinuousLinearEquiv.refl ℝ ℝ

theorem det_flipFirst (n : ℕ) [NeZero n] : (flipFirst n : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).det < 0 := by
  have e : ((flipFirst n : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) =
      Matrix.toLin' (Matrix.diagonal fun i : Fin n => if i = 0 then (-1 : ℝ) else 1) := by
    refine LinearMap.ext fun v => funext fun i => ?_
    rw [Matrix.toLin'_apply, Matrix.mulVec_diagonal]
    change (if i = 0 then ContinuousLinearEquiv.neg ℝ else ContinuousLinearEquiv.refl ℝ ℝ) (v i) = _
    split_ifs
    · exact (neg_one_mul (v i)).symm
    · exact (one_mul (v i)).symm
  change LinearMap.det _ < 0
  rw [e, LinearMap.det_toLin', Matrix.det_diagonal, Finset.prod_ite_eq' Finset.univ (0 : Fin n)]
  simp

theorem exists_isPositiveChart (hn : 1 ≤ n) (M : OrientedHomotopySphere.{u} n) (x : M.space) :
    ∃ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M.space,
      x ∈ φ.source ∧ IsPreconnected φ.source ∧ IsPositiveChart M φ := by
  have : NeZero n := ⟨by omega⟩
  set e := chartAt (Fin n → ℝ) x with he
  have hex : x ∈ e.source := mem_chart_source _ x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hex)
  set f := (e.symm.restrOpen (Metric.ball (e x) r) Metric.isOpen_ball).symm with hf
  have hfmem : f ∈ IsManifold.maximalAtlas (closedModel n) ∞ M.space := by
    have h1 : e ∈ IsManifold.maximalAtlas (closedModel n) ∞ M.space :=
      IsManifold.chart_mem_maximalAtlas x
    have h2 : f = e.restr (e ⁻¹' Metric.ball (e x) r) := by
      refine OpenPartialHomeomorph.ext _ _ (fun _ => rfl) (fun _ => rfl) ?_
      change e.source ∩ e ⁻¹' Metric.ball (e x) r =
        e.source ∩ interior (e ⁻¹' Metric.ball (e x) r)
      have ho : IsOpen (e.source ∩ e ⁻¹' Metric.ball (e x) r) :=
        e.isOpen_inter_preimage Metric.isOpen_ball
      exact Set.Subset.antisymm (fun z hz => ⟨hz.1, interior_maximal
        Set.inter_subset_right ho hz⟩) (Set.inter_subset_inter_right _ interior_subset)
    have h3 : IsOpen (e ⁻¹' Metric.ball (e x) r ∩ e.source) := by
      rw [Set.inter_comm]
      exact e.isOpen_inter_preimage Metric.isOpen_ball
    have h4 : f = e.restr (e ⁻¹' Metric.ball (e x) r ∩ e.source) := by
      rw [h2]
      refine OpenPartialHomeomorph.ext _ _ (fun _ => rfl) (fun _ => rfl) ?_
      change e.source ∩ interior (e ⁻¹' Metric.ball (e x) r) =
        e.source ∩ interior (e ⁻¹' Metric.ball (e x) r ∩ e.source)
      rw [interior_inter, e.open_source.interior_eq]
      ext z
      exact ⟨fun hz => ⟨hz.1, hz.2, hz.1⟩, fun hz => ⟨hz.1, hz.2.1⟩⟩
    rw [h4]
    exact restr_mem_maximalAtlas (contDiffGroupoid ∞ (closedModel n)) h1 h3
  have hfs : f.source = e.symm '' Metric.ball (e x) r := by
    change e.source ∩ e ⁻¹' Metric.ball (e x) r = e.symm '' Metric.ball (e x) r
    ext z
    constructor
    · intro hz
      exact ⟨e z, hz.2, e.left_inv hz.1⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨e.map_target (hball hv), ?_⟩
      rw [Set.mem_preimage, e.right_inv (hball hv)]
      exact hv
  have hxf : x ∈ f.source := ⟨hex, Metric.mem_ball_self hr⟩
  have hfc : IsPreconnected f.source := by
    rw [hfs]
    exact (convex_ball _ _).isPreconnected.image _ (e.continuousOn_symm.mono hball)
  by_cases hs : chartSign M f x hxf = generatorSign.{u} n
  · exact ⟨f, hfmem, hxf, hfc, isPositiveChart_of_isPreconnected M f hfc x hxf hs⟩
  · set g := f.transHomeomorph (flipFirst n).toHomeomorph with hg
    have hgmem : g ∈ IsManifold.maximalAtlas (closedModel n) ∞ M.space := by
      have hR : (flipFirst n).toHomeomorph.toOpenPartialHomeomorph ∈
          contDiffGroupoid ∞ (closedModel n) := by
        refine ⟨?_, ?_⟩
        · exact (show ContDiffOn ℝ ∞ (flipFirst n) _ from
            (flipFirst n).contDiff.contDiffOn)
        · exact (show ContDiffOn ℝ ∞ (flipFirst n).symm _ from
            (flipFirst n).symm.contDiff.contDiffOn)
      have h : g = f.trans (flipFirst n).toHomeomorph.toOpenPartialHomeomorph :=
        OpenPartialHomeomorph.transHomeomorph_eq_trans _ _
      intro c hc
      have h1 := hfmem c hc
      rw [h]
      constructor
      · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc]
        exact (contDiffGroupoid ∞ (closedModel n)).trans
          ((contDiffGroupoid ∞ (closedModel n)).symm hR) h1.1
      · rw [← OpenPartialHomeomorph.trans_assoc]
        exact (contDiffGroupoid ∞ (closedModel n)).trans h1.2 hR
    have hxg : x ∈ g.source := hxf
    have htr : (f.symm.trans g : (Fin n → ℝ) → (Fin n → ℝ)) =ᶠ[𝓝 (f x)] flipFirst n := by
      filter_upwards [f.open_target.mem_nhds (f.map_source hxf)] with v hv
      change flipFirst n (f (f.symm v)) = flipFirst n v
      rw [f.right_inv hv]
    have hder : fderiv ℝ (f.symm.trans g) (f x) =
        (flipFirst n : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) := by
      rw [htr.fderiv_eq]
      exact (flipFirst n).fderiv
    have h := chartSign_eq_mul_sign M f g x hxf hxg
      (by rw [hder]; exact (det_flipFirst n).ne)
    rw [hder, sign_neg (det_flipFirst n), SignType.coe_neg_one, neg_one_mul] at h
    have hsg : chartSign M g x hxg = generatorSign.{u} n := by
      rcases Int.isUnit_iff.mp (isUnit_chartSign M f x hxf) with h1 | h1 <;>
        rcases Int.isUnit_iff.mp (isUnit_generatorSign.{u} n) with h2 | h2 <;>
        rw [h1, h2] at hs <;> rw [h, h1, h2]
      · exact absurd rfl hs
      · rfl
      · exact absurd rfl hs
    exact ⟨g, hgmem, hxg, hfc, isPositiveChart_of_isPreconnected M g hfc x hxg hsg⟩

end Novikov.HomotopySphere
