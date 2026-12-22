module

public import Novikov.HomotopySphere.Disc.Isotopy
public import Novikov.ClosedFundamentalClass

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Function Set Filter Topology TopologicalSpace Metric
  Matrix
open OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel)

variable {n : ℕ}

theorem contDiffOn_transition {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℝ) X]
    [IsManifold (closedModel n) ∞ X] {φ ψ : OpenPartialHomeomorph X (Fin n → ℝ)}
    (hφ : φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ X)
    (hψ : ψ ∈ IsManifold.maximalAtlas (closedModel n) ∞ X) :
    ContDiffOn ℝ ∞ (φ.symm.trans ψ) (φ.symm.trans ψ).source :=
  ((contMDiffOn_of_mem_maximalAtlas hψ).comp
    ((contMDiffOn_symm_of_mem_maximalAtlas hφ).mono fun _ h => h.1) fun _ h => h.2).contDiffOn

theorem det_transition_ne_zero {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℝ) X]
    [IsManifold (closedModel n) ∞ X] {φ ψ : OpenPartialHomeomorph X (Fin n → ℝ)}
    (hφ : φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ X)
    (hψ : ψ ∈ IsManifold.maximalAtlas (closedModel n) ∞ X) {x : X} (hx : x ∈ φ.source)
    (hx' : x ∈ ψ.source) : (fderiv ℝ (φ.symm.trans ψ) (φ x)).det ≠ 0 := by
  refine det_fderiv_ne_zero (φ.symm.trans ψ) (contDiffOn_transition hφ hψ) ?_
    ⟨φ.map_source hx, by
      change φ.symm (φ x) ∈ ψ.source
      rwa [φ.left_inv hx]⟩
  exact (contDiffOn_transition hψ hφ).mono fun _ h => h

theorem chartSign_trans_linear (M : OrientedHomotopySphere.{u} n)
    (φ : OpenPartialHomeomorph M.space (Fin n → ℝ)) (L : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ))
    (x : M.space) (hx : x ∈ φ.source) (hx' : x ∈ (φ.transHomeomorph L.toHomeomorph).source) :
    chartSign M (φ.transHomeomorph L.toHomeomorph) x hx' =
      (SignType.sign (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).det : ℤ) * chartSign M φ x hx := by
  have h : fderiv ℝ (φ.symm.trans (φ.transHomeomorph L.toHomeomorph)) (φ x) =
      (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) := by
    have e : φ.symm.trans (φ.transHomeomorph L.toHomeomorph) =ᶠ[𝓝 (φ x)] L := by
      filter_upwards [φ.open_target.mem_nhds (φ.map_source hx)] with z hz
      change L (φ (φ.symm z)) = L z
      rw [φ.right_inv hz]
    rw [e.fderiv_eq, L.fderiv]
  rw [chartSign_eq_mul_sign M φ (φ.transHomeomorph L.toHomeomorph) x hx hx', h]
  rw [h]
  exact L.toLinearEquiv.isUnit_det'.ne_zero

theorem sign_det_coordinateReflection (m : ℕ) [NeZero m] :
    (SignType.sign (coordinateReflection m : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)).det : ℤ) = -1 := by
  rw [det_coordinateReflection, sign_neg (by norm_num : (-1 : ℝ) < 0)]
  rfl

theorem chartSign_eq_or (M : OrientedHomotopySphere.{u} n)
    (φ : OpenPartialHomeomorph M.space (Fin n → ℝ)) (x : M.space) (hx : x ∈ φ.source) :
    chartSign M φ x hx = generatorSign.{u} n ∨ chartSign M φ x hx = -generatorSign.{u} n := by
  rcases Int.isUnit_iff.1 (isUnit_chartSign M φ x hx) with h | h <;>
    rcases Int.isUnit_iff.1 (isUnit_generatorSign.{u} n) with g | g <;>
      simp [h, g]

theorem isPositiveChart_or_reflect [NeZero n] (M : OrientedHomotopySphere.{u} n)
    (φ : OpenPartialHomeomorph M.space (Fin n → ℝ)) (hφ : IsPreconnected φ.source)
    (x : M.space) (hx : x ∈ φ.source) :
    IsPositiveChart M φ ∨
      IsPositiveChart M (φ.transHomeomorph (coordinateReflection n).toHomeomorph) := by
  rcases chartSign_eq_or M φ x hx with h | h
  · exact Or.inl (isPositiveChart_of_isPreconnected M φ hφ x hx h)
  · refine Or.inr (isPositiveChart_of_isPreconnected M _ hφ x hx ?_)
    refine (chartSign_trans_linear M φ (coordinateReflection n) x hx hx).trans ?_
    rw [sign_det_coordinateReflection, h]
    ring

theorem exists_positiveChart [NeZero n] (M : OrientedHomotopySphere.{u} n) (x : M.space)
    {U : Set M.space} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M.space,
      x ∈ φ.source ∧ φ.source ⊆ U ∧ IsPositiveChart M φ := by
  set c := chartAt (Fin n → ℝ) x with hc
  have hxc : x ∈ c.source := mem_chart_source _ x
  have ho : IsOpen (c.target ∩ c.symm ⁻¹' U) := c.isOpen_inter_preimage_symm hU
  have hm : c x ∈ c.target ∩ c.symm ⁻¹' U :=
    ⟨c.map_source hxc, by
      change c.symm (c x) ∈ U
      rwa [c.left_inv hxc]⟩
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 ho (c x) hm
  set φ := c.trans (OpenPartialHomeomorph.ofSet (ball (c x) r) isOpen_ball) with hφ
  have hs : φ.source = c.symm '' ball (c x) r := by
    rw [c.symm_image_eq_source_inter_preimage (hsub.trans inter_subset_left)]
    rfl
  have hxφ : x ∈ φ.source := ⟨hxc, mem_ball_self hr⟩
  have hsU : φ.source ⊆ U := by
    rw [hs]
    rintro _ ⟨v, hv, rfl⟩
    exact (hsub hv).2
  have hpre : IsPreconnected φ.source := by
    rw [hs]
    exact (convex_ball (c x) r).isPreconnected.image _
      (c.continuousOn_symm.mono (hsub.trans inter_subset_left))
  have hmax : c ∈ IsManifold.maximalAtlas (closedModel n) ∞ M.space :=
    IsManifold.chart_mem_maximalAtlas x
  rcases isPositiveChart_or_reflect M φ hpre x hxφ with h | h
  · refine ⟨φ, ?_, hxφ, hsU, h⟩
    have h' := mem_maximalAtlas_restr_trans M hmax (isOpen_ball (x := c x) (ε := r))
      (ContinuousLinearEquiv.refl ℝ (Fin n → ℝ))
    have e : (ContinuousLinearEquiv.refl ℝ (Fin n → ℝ)).toHomeomorph.toOpenPartialHomeomorph =
        OpenPartialHomeomorph.refl (Fin n → ℝ) := by
      ext <;> rfl
    rwa [e, OpenPartialHomeomorph.trans_refl] at h'
  · refine ⟨φ.transHomeomorph (coordinateReflection n).toHomeomorph, ?_, hxφ, hsU, h⟩
    rw [OpenPartialHomeomorph.transHomeomorph_eq_trans]
    exact mem_maximalAtlas_restr_trans M hmax (isOpen_ball (x := c x) (ε := r))
      (coordinateReflection n)

theorem injectiveLocalHomologyMap_id {X : TopCat.{u}} (x : X) (k : ℕ) (h : Injective (𝟙 X))
    (a : localIntegralHomology X x k) : injectiveLocalHomologyMap (𝟙 X) h x k a = a := by
  have key : cokernel.map (integralSingularChainFunctor.map (puncturedSpaceInclusion X x))
      (integralSingularChainFunctor.map (puncturedSpaceInclusion X x))
      (integralSingularChainFunctor.map (puncturedMap (𝟙 X) h x))
      (integralSingularChainFunctor.map (𝟙 X))
      (by
        have e : puncturedMap (𝟙 X) h x = 𝟙 (TopCat.of ({x}ᶜ : Set X)) := rfl
        simp only [e, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]) = 𝟙 _ := by
    refine (cancel_epi (cokernel.π _)).mp ?_
    refine (cokernel.π_desc _ _ _).trans ?_
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  have e := congrArg (fun q => HomologicalComplex.homologyMap q k) key
  simp only [HomologicalComplex.homologyMap_id] at e
  exact ConcreteCategory.congr_hom e a

theorem injective_localHomologyMap_of_isOpenEmbedding {X Y : TopCat.{u}} [T2Space Y]
    [Small.{0} Y] (f : X ⟶ Y) (hf : IsOpenEmbedding f) (x : X) (k : ℕ) :
    Injective (injectiveLocalHomologyMap f hf.injective x k) := by
  set V : Opens Y := ⟨range f, hf.isOpen_range⟩ with hV
  set h : X ≃ₜ V := hf.isEmbedding.toHomeomorph with hh
  set f₀ : X ⟶ TopCat.of V := TopCat.ofHom ⟨h, h.continuous⟩ with hf₀
  set g : TopCat.of V ⟶ X := TopCat.ofHom ⟨h.symm, h.symm.continuous⟩ with hg
  set j : TopCat.of V ⟶ Y := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ with hj
  have hf₀i : Injective f₀ := h.injective
  have hgi : Injective g := h.symm.injective
  have hji : Injective j := Subtype.val_injective
  have hfg : f₀ ≫ g = 𝟙 X := TopCat.hom_ext (ContinuousMap.ext fun a => h.symm_apply_apply a)
  have h₀ : Injective (injectiveLocalHomologyMap f₀ hf₀i x k) := fun a b hab => by
    have key : ∀ c : localIntegralHomology X x k,
        HEq (injectiveLocalHomologyMap g hgi (f₀ x) k (injectiveLocalHomologyMap f₀ hf₀i x k c))
          c := fun c => by
      have hi : Injective (f₀ ≫ g) := hgi.comp hf₀i
      have hid : Injective (𝟙 X) := injective_id
      rw [injectiveLocalHomologyMap_comp f₀ g hf₀i hgi hi x k c]
      exact (injectiveLocalHomologyMap_heq hfg hi hid x k c).trans
        (heq_of_eq (injectiveLocalHomologyMap_id x k hid c))
    have h₁ := key a
    rw [hab] at h₁
    exact eq_of_heq (h₁.symm.trans (key b))
  intro a b hab
  refine h₀ (injective_localHomologyMap_opens V j (fun _ => rfl) hji (f₀ x) k ?_)
  have hi : Injective (f₀ ≫ j) := hji.comp hf₀i
  have e : f₀ ≫ j = f := rfl
  rw [injectiveLocalHomologyMap_comp f₀ j hf₀i hji hi x k a,
    injectiveLocalHomologyMap_comp f₀ j hf₀i hji hi x k b]
  exact hab

theorem preservesOrientationAt_of_isPositiveChart (M₁ M : OrientedHomotopySphere.{u} n)
    (old : OpenPartialHomeomorph M₁.space M.space) (U : Opens M₁.space)
    (f : U → M.space) (hf : ∀ z, f z = old z.1) (hfe : IsOpenEmbedding f) (x : U)
    (φ : OpenPartialHomeomorph M₁.space (Fin n → ℝ)) (hx : x.1 ∈ φ.source)
    (hφU : φ.source ⊆ U) (hφo : φ.source ⊆ old.source) (hφ : IsPositiveChart M₁ φ)
    (hψ : IsPositiveChart M (old.symm.trans φ)) : PreservesOrientationAt M₁ M U f hfe x := by
  set ψ := old.symm.trans φ with hψd
  have hmem : ∀ v : (⟨φ.source, φ.open_source⟩ : Opens M₁.space), old v.1 ∈ ψ.source := fun v =>
    ⟨old.map_source (hφo v.2), by
      change old.symm (old v.1) ∈ φ.source
      rw [old.left_inv (hφo v.2)]
      exact v.2⟩
  obtain ⟨c, hc1, hc2⟩ := hφ ⟨x.1, hx⟩
  obtain ⟨c', hc1', hc2'⟩ := hψ ⟨old x.1, hmem ⟨x.1, hx⟩⟩
  set S : Opens M₁.space := ⟨φ.source, φ.open_source⟩ with hS
  set S' : Opens M.space := ⟨ψ.source, ψ.open_source⟩ with hS'
  set e : TopCat.of S ⟶ TopCat.of S' := TopCat.ofHom ⟨fun v => ⟨old v.1, hmem v⟩,
    ((old.continuousOn.comp_continuous continuous_subtype_val
      fun v => hφo v.2).subtype_mk _)⟩ with he
  have hei : Injective e := fun a b h =>
    Subtype.ext (old.injOn (hφo a.2) (hφo b.2) (congrArg Subtype.val h))
  set jS : TopCat.of S ⟶ M₁.space := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ with hjS
  have hjSi : Injective jS := Subtype.val_injective
  set jS' : TopCat.of S' ⟶ M.space := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ with hjS'
  have hjS'i : Injective jS' := Subtype.val_injective
  set jU : TopCat.of U ⟶ M₁.space := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ with hjU
  have hjUi : Injective jU := Subtype.val_injective
  set F : TopCat.of U ⟶ M.space := TopCat.ofHom ⟨f, hfe.continuous⟩ with hF
  have hFi : Injective F := hfe.injective
  set ι : TopCat.of S ⟶ TopCat.of U := TopCat.ofHom ⟨fun v => ⟨v.1, hφU v.2⟩,
    continuous_subtype_val.subtype_mk _⟩ with hι
  have hιi : Injective ι := fun a b h => Subtype.ext (congrArg (fun q : U => q.1) h)
  set h' : TopCat.of S' ⟶ TopCat.of (ULift.{u} (Fin n → ℝ)) := TopCat.ofHom
    ⟨fun v => ULift.up (ψ v.1 - ψ (old x.1)), continuous_uliftUp.comp
      ((ψ.continuousOn.comp_continuous continuous_subtype_val fun v => v.2).sub
        continuous_const)⟩ with hh'
  have hh'i : Injective h' := fun a b h => Subtype.ext (ψ.injOn a.2 b.2
    (sub_left_injective (congrArg ULift.down h)))
  set h0 : TopCat.of S ⟶ TopCat.of (ULift.{u} (Fin n → ℝ)) := TopCat.ofHom
    ⟨fun v => ULift.up (φ v.1 - φ x.1), continuous_uliftUp.comp
      ((φ.continuousOn.comp_continuous continuous_subtype_val fun v => v.2).sub
        continuous_const)⟩ with hh0
  have hh0i : Injective h0 := fun a b h => Subtype.ext (φ.injOn a.2 b.2
    (sub_left_injective (congrArg ULift.down h)))
  have hh'o : IsOpenEmbedding h' := by
    have h₁ : IsOpenEmbedding (fun v : S' => ψ v.1) :=
      ψ.isOpenEmbedding_restrict
    exact Homeomorph.ulift.symm.isOpenEmbedding.comp
      ((Homeomorph.subRight (ψ (old x.1))).isOpenEmbedding.comp h₁)
  have b2 : e ≫ h' = h0 := by
    refine TopCat.hom_ext (ContinuousMap.ext fun v => ?_)
    change ULift.up (φ (old.symm (old v.1)) - φ (old.symm (old x.1))) = ULift.up (φ v.1 - φ x.1)
    rw [old.left_inv (hφo v.2), old.left_inv (hφo hx)]
  have hcc : injectiveLocalHomologyMap e hei ⟨x.1, hx⟩ n c = c' := by
    refine injective_localHomologyMap_of_isOpenEmbedding h' hh'o (e ⟨x.1, hx⟩) n ?_
    have b1 := injectiveLocalHomologyMap_comp e h' hei hh'i
      (show Injective (e ≫ h') from hh'i.comp hei) ⟨x.1, hx⟩ n c
    exact eq_of_heq (((heq_of_eq b1).trans (injectiveLocalHomologyMap_heq b2 (hh'i.comp hei) hh0i
      ⟨x.1, hx⟩ n c)).trans (hc2.trans hc2'.symm))
  refine ⟨injectiveLocalHomologyMap ι hιi ⟨x.1, hx⟩ n c, ?_, ?_⟩
  · exact (injectiveLocalHomologyMap_comp ι jU hιi hjUi hjSi ⟨x.1, hx⟩ n c).trans hc1
  · have a3 : ι ≫ F = e ≫ jS' := TopCat.hom_ext (ContinuousMap.ext fun v => hf _)
    have a1 := injectiveLocalHomologyMap_comp e jS' hei hjS'i
      (show Injective (e ≫ jS') from hjS'i.comp hei) ⟨x.1, hx⟩ n c
    have a2 := injectiveLocalHomologyMap_comp ι F hιi hFi
      (show Injective (ι ≫ F) from hFi.comp hιi) ⟨x.1, hx⟩ n c
    have a4 := injectiveLocalHomologyMap_heq a3 (hFi.comp hιi) (hjS'i.comp hei) ⟨x.1, hx⟩ n c
    have a5 : HEq (injectiveLocalHomologyMap jS' hjS'i (e ⟨x.1, hx⟩) n
        (injectiveLocalHomologyMap e hei ⟨x.1, hx⟩ n c))
        (localIntegralHomologyMap M.space (f x) n M.fundamentalClass) := by
      rw [hcc]
      refine (heq_of_eq hc1').trans ?_
      change HEq (localIntegralHomologyMap M.space (old x.1) n M.fundamentalClass) _
      rw [hf]
    exact eq_of_heq ((heq_of_eq a2).trans (a4.trans ((heq_of_eq a1).symm.trans a5)))

theorem localHomologyToPoint_globalClass {X : TopCat.{0}} (w : integralHomology X n) (y : X) :
    LocalHomologyPresheaf.Cycles.localHomologyToPoint X Set.univ y (Set.mem_univ y) n
      (HomologicalComplex.homologyMap
        (LocalHomology.Cycles.relativeChainProjection X (Set.univ : Set X)ᶜ) n
        (HomologicalComplex.homologyMap
          (RealLocalHomology.Cycles.coefficientIso.inv.app X) n w)) =
      (realLocalEquiv X y n).symm (localIntegralHomologyMap X y n w) := by
  apply (realLocalEquiv X y n).injective
  rw [LinearEquiv.apply_symm_apply]
  have hchain : RealLocalHomology.Cycles.coefficientIso.hom.app X ≫
      cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion X y)) =
      (LocalHomology.Cycles.relativeChainProjection X (Set.univ : Set X)ᶜ ≫
        LocalHomologyPresheaf.Cycles.relativeComplementChainToPoint X Set.univ y
          (Set.mem_univ y)) ≫
          (RealLocalHomology.Cycles.localChainsIso X y).hom := by
    rw [LocalHomologyPresheaf.Cycles.relativeComplementChainToPoint_projection]
    exact (cokernel.π_desc _ _ _).symm
  set b := HomologicalComplex.homologyMap
    (RealLocalHomology.Cycles.coefficientIso.inv.app X) n w with hb
  have hμ : HomologicalComplex.homologyMap
      (RealLocalHomology.Cycles.coefficientIso.hom.app X) n b = w := by
    have h := congrArg (fun q => HomologicalComplex.homologyMap (q.app X) n)
      RealLocalHomology.Cycles.coefficientIso.inv_hom_id
    simp only [NatTrans.comp_app, HomologicalComplex.homologyMap_comp, NatTrans.id_app,
      HomologicalComplex.homologyMap_id] at h
    exact ConcreteCategory.congr_hom h w
  have h := congrArg (fun f => HomologicalComplex.homologyMap f n) hchain
  simp only [HomologicalComplex.homologyMap_comp] at h
  have h' := ConcreteCategory.congr_hom h b
  refine Eq.trans (?_ : _ = HomologicalComplex.homologyMap
    ((LocalHomology.Cycles.relativeChainProjection X (Set.univ : Set X)ᶜ ≫
      LocalHomologyPresheaf.Cycles.relativeComplementChainToPoint X Set.univ y (Set.mem_univ y)) ≫
        (RealLocalHomology.Cycles.localChainsIso X y).hom) n b)
    (h'.symm.trans (congrArg (localIntegralHomologyMap X y n) hμ))
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp]
  rfl

theorem injective_globalClass (X : TopCat.{0}) :
    Injective fun w : integralHomology X n =>
      HomologicalComplex.homologyMap
        (LocalHomology.Cycles.relativeChainProjection X (Set.univ : Set X)ᶜ) n
        (HomologicalComplex.homologyMap
          (RealLocalHomology.Cycles.coefficientIso.inv.app X) n w) := by
  have h₁ : Injective fun b : (LocalHomology.Cycles.integralSingularChains X).homology n =>
      HomologicalComplex.homologyMap
        (LocalHomology.Cycles.relativeChainProjection X (Set.univ : Set X)ᶜ) n b := by
    rw [Set.compl_univ]
    exact ((Point.Cycles.relativeEmptyHomologyIso X n).symm.toLinearEquiv.injective)
  have h₂ : Injective fun w : integralHomology X n =>
      HomologicalComplex.homologyMap
        (RealLocalHomology.Cycles.coefficientIso.inv.app X) n w := by
    refine LeftInverse.injective (g := fun b => HomologicalComplex.homologyMap
      (RealLocalHomology.Cycles.coefficientIso.hom.app X) n b) fun w => ?_
    have h := congrArg (fun q => HomologicalComplex.homologyMap (q.app X) n)
      RealLocalHomology.Cycles.coefficientIso.inv_hom_id
    simp only [NatTrans.comp_app, HomologicalComplex.homologyMap_comp, NatTrans.id_app,
      HomologicalComplex.homologyMap_id] at h
    exact ConcreteCategory.congr_hom h w
  exact h₁.comp h₂

theorem eq_fundamentalClass_of_forall_local [NeZero n] (M : OrientedHomotopySphere.{u} n)
    (z : integralHomology M.space n)
    (h : ∀ x, localIntegralHomologyMap M.space x n z =
      localIntegralHomologyMap M.space x n M.fundamentalClass) : z = M.fundamentalClass := by
  set e := modelHomeomorph M with he
  choose c hc hcx hcs hcp using fun x : M.space =>
    exists_positiveChart M x isOpen_univ (mem_univ x)
  let : ChartedSpace (Fin n → ℝ) (modelTop M) :=
    { atlas := {φ | ∃ ψ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M.space,
        IsPositiveChart M ψ ∧ φ = modelChart M ψ}
      chartAt := fun y => modelChart M (c (e.symm y))
      mem_chart_source := fun y => mem_modelChart_source.2 (hcx _)
      chart_mem_atlas := fun y => ⟨_, hc _, hcp _, rfl⟩ }
  have hpos : PositivelyOriented n (Model M) := by
    rintro _ ⟨φ, hφ, hφp, rfl⟩ _ ⟨ψ, hψ, hψp, rfl⟩ w hw
    have e1 : ((modelChart M φ).symm.trans (modelChart M ψ) : (Fin n → ℝ) → (Fin n → ℝ)) =
        φ.symm.trans ψ :=
      funext fun v => congrArg ψ ((modelHomeomorph M).symm_apply_apply (φ.symm v))
    have hwt : w ∈ φ.target := hw.1.1
    have hws : φ.symm w ∈ ψ.source := by
      have h₂ := mem_modelChart_source.1
        (show modelHomeomorph M (φ.symm w) ∈ (modelChart M ψ).source from hw.2)
      rwa [(modelHomeomorph M).symm_apply_apply] at h₂
    have hx : φ.symm w ∈ φ.source := φ.map_target hwt
    rw [e1]
    have hne := det_transition_ne_zero hφ hψ hx hws
    have h₄ := det_pos_of_isPositiveChart hφp hψp (φ.symm w) hx hws hne
    rwa [φ.right_inv hwt] at h₄
  have gsq : generatorSign.{u} n * generatorSign.{u} n = 1 :=
    Int.isUnit_mul_self (isUnit_generatorSign.{u} n)
  have base : ∀ y : Model M,
      (realLocalEquiv (modelTop M) y n).symm
        (localIntegralHomologyMap (modelTop M) y n (modelClass M)) =
      generatorSign.{u} n • orientedLocalClass n (M := Model M) y := by
    intro y
    have hys : e.symm y ∈ (c (e.symm y)).source := hcx _
    have h₁ := (isPositiveChart_iff M (c (e.symm y))).1 (hcp _) (e.symm y) hys
    have hy : modelHomeomorph M (e.symm y) = y := e.apply_symm_apply y
    let i := chartIso n (modelChart M (c (e.symm y))) (modelHomeomorph M (e.symm y))
      (mem_modelChart hys) n ≪≫ RealLocalHomology.Cycles.topIso n
    have h₂ : i.hom (modelLocalClass M (modelHomeomorph M (e.symm y))) =
        generatorSign.{u} n := h₁
    have h₃ : i.hom (chartLocalClass n (modelChart M (c (e.symm y)))
        (modelHomeomorph M (e.symm y)) (mem_modelChart hys)) = (1 : ℤ) := by
      unfold chartLocalClass
      change (RealLocalHomology.Cycles.topIso n).hom ((chartIso n _ _ _ n).hom
        ((chartIso n _ _ _ n).inv ((RealLocalHomology.Cycles.topIso n).inv (1 : ℤ)))) = 1
      have a1 := ConcreteCategory.congr_hom
        (chartIso n (modelChart M (c (e.symm y))) (modelHomeomorph M (e.symm y))
          (mem_modelChart hys) n).inv_hom_id ((RealLocalHomology.Cycles.topIso n).inv (1 : ℤ))
      have a2 := ConcreteCategory.congr_hom (RealLocalHomology.Cycles.topIso n).inv_hom_id (1 : ℤ)
      exact (congrArg (RealLocalHomology.Cycles.topIso n).hom a1).trans a2
    have h₄ : modelLocalClass M (modelHomeomorph M (e.symm y)) =
        generatorSign.{u} n • chartLocalClass n (modelChart M (c (e.symm y)))
          (modelHomeomorph M (e.symm y)) (mem_modelChart hys) := by
      refine i.toLinearEquiv.injective ?_
      change i.hom _ = i.hom _
      rw [h₂, map_zsmul, h₃]
      exact (mul_one _).symm
    have h₅ : ∀ w (hw : w = y), ∀ hs : w ∈ (modelChart M (c (e.symm y))).source,
        modelLocalClass M w = generatorSign.{u} n • chartLocalClass n
          (modelChart M (c (e.symm y))) w hs →
        modelLocalClass M y = generatorSign.{u} n • orientedLocalClass n (M := Model M) y := by
      rintro w rfl hs hh
      exact hh
    exact h₅ _ hy (mem_modelChart hys) h₄
  set t := integralHomologyCongr (X := M.space) (Y := modelTop M) e n with ht
  have hz : ∀ y : Model M, localIntegralHomologyMap (modelTop M) y n (t z) =
      localIntegralHomologyMap (modelTop M) y n (modelClass M) := by
    intro y
    have key : ∀ a : integralHomology M.space n,
        localHomologyCongr (X := M.space) (Y := modelTop M) e (e.symm y) y
          (e.apply_symm_apply y) n (localIntegralHomologyMap M.space (e.symm y) n a) =
        localIntegralHomologyMap (modelTop M) y n (t a) := fun a =>
      localHomologyCongr_toLocal (X := M.space) (Y := modelTop M) e (e.symm y) y
        (e.apply_symm_apply y) n a
    change _ = localIntegralHomologyMap (modelTop M) y n (t M.fundamentalClass)
    rw [← key, ← key, h]
  have uniq := existsUnique_orientedFundamentalClass n (M := Model M) hpos Set.univ isCompact_univ
  have good : ∀ w : integralHomology (modelTop M) n,
      (∀ y : Model M, localIntegralHomologyMap (modelTop M) y n w =
        localIntegralHomologyMap (modelTop M) y n (modelClass M)) →
      ∀ y (hy : y ∈ (Set.univ : Set (Model M))),
        LocalHomologyPresheaf.Cycles.localHomologyToPoint (TopCat.of (Model M)) Set.univ y hy n
          (generatorSign.{u} n • HomologicalComplex.homologyMap
            (LocalHomology.Cycles.relativeChainProjection (modelTop M) (Set.univ : Set (modelTop M))ᶜ)
            n (HomologicalComplex.homologyMap
              (RealLocalHomology.Cycles.coefficientIso.inv.app (modelTop M)) n w)) =
          orientedLocalClass n y := by
    intro w hw y _
    have h₁ := localHomologyToPoint_globalClass (n := n) (X := modelTop M) w y
    refine (map_zsmul _ _ _).trans ?_
    refine (congrArg (generatorSign.{u} n • ·) h₁).trans ?_
    rw [hw y, base y, smul_smul, gsq, one_smul]
  have h₆ := uniq.unique (good (t z) hz) (good (modelClass M) fun _ => rfl)
  have h₇ := congrArg (generatorSign.{u} n • ·) h₆
  simp only [smul_smul, gsq, one_smul] at h₇
  have h₈ : t z = t M.fundamentalClass := injective_globalClass (n := n) (modelTop M) h₇
  exact t.injective h₈

end Novikov.HomotopySphere
