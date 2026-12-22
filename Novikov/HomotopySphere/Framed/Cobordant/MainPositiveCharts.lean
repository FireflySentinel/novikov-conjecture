module

public import Novikov.HomotopySphere.Framed.Cobordant.MainBase

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open scoped Manifold ContDiff RealInnerProductSpace
open CategoryTheory AlgebraicTopology
open OAI.Topology.SingularHomology
open OAI.AlgebraicGeometry.CycleClass.Geometric

namespace Novikov.HomotopySphere

universe u


open SmoothCobordism (closedModel CompactManifold IsSmoothOpenEmbedding)

namespace CobordantStep

set_option maxHeartbeats 40000000

theorem hposchart {n : ℕ} {M₀ M₁ : OrientedHomotopySphere.{u} n} (c : HCobordism M₀ M₁)
    (F : FramedEmbedding M₀ (n + 2)) :
    haveI : NeZero (n + (n + 2)) := ⟨by omega⟩;
    let i₀ : M₀.space → c.total := (⇑c.inl);
    let i₁ : M₁.space → c.total := (⇑c.inr);
    let j₀ : M₀.space → Fin (n + (n + 2)) → ℝ := (fun x => F.cubeTube (x, 0));
    ∀ (hj₀inj : Function.Injective j₀),
    ∀ (E : Framed.CollaredEmbedding n (n + (n + 2)) i₀ i₁ j₀),
    let T : ((Fin (n + (n + 2)) → ℝ) × ℝ) ≃L[ℝ] (AmbientSpace (n + (n + 2))) := (ambientEquiv (n + (n + 2)));
    let f : c.total → (AmbientSpace (n + (n + 2))) := (fun w => T (E.embed w));
    ∀ (hfinj : Function.Injective f),
    ∀ (hfc : Continuous f),
    ∀ (hj₀c : Continuous j₀),
    ∀ (_ : c.total → EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] (AmbientSpace (n + (n + 2)))),
    ∀ (_ : ∀ x : M₁.space, chartAt (Fin n → ℝ) x ∈
      IsManifold.maximalAtlas (closedModel n) ∞ M₁.space),
    let e₀ : M₀.space ≃ₜ range j₀ := ((hj₀c.isClosedEmbedding hj₀inj).isEmbedding.toHomeomorph);
    let e₁ : M₁.space ≃ₜ range E.j₁ := ((E.contMDiff_j₁.continuous.isClosedEmbedding E.injective_j₁).isEmbedding.toHomeomorph);
    haveI : CompactSpace (range j₀) := e₀.compactSpace;
    haveI : CompactSpace (range E.j₁) := e₁.compactSpace;
    let η : c.total ≃ₜ range f := ((hfc.isClosedEmbedding hfinj).isEmbedding.toHomeomorph);
    haveI : CompactSpace (range f) := η.compactSpace;
    let N₁ := (transported M₁ e₁);
    let γu : ℤ := (relativeGeneratorSign.{u} n);
    ∀ (_ : γu * γu = 1),
    let z₁ := (fundamentalCycle M₁ e₁);
    ∀ (Tw : (m : ℕ) → Chains ℤ (range E.j₁) m →ₗ[ℤ] Chains ℤ (range E.j₁) m),
    let tw := (Tw n);
    let z₁' := (tw z₁);
    ∀ (_ : z₁' ∈ (singularComplex ℤ (range E.j₁)).cycles n),
    let collar₀' : range j₀ × EuclideanHalfSpace 1 → range f := (fun p =>
    η (E.collar₀ (e₀.symm p.1, p.2)));
    let collar₁' : range E.j₁ × EuclideanHalfSpace 1 → range f := (fun p =>
    η (E.collar₁ (e₁.symm p.1, p.2)));
    ∀ (_ : IsOpenEmbedding collar₀'),
    ∀ (_ : IsOpenEmbedding collar₁'),
    ∀ x : M₁.space, ∃ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₁.space,
      x ∈ φ.source ∧ ∀ (y : M₁.space) (hy : y ∈ φ.source),
        chartSign N₁ (transportChart M₁ e₁ φ) (e₁ y) (mem_transportChart_source M₁ e₁ hy) =
          γu := by
  have : NeZero (n + (n + 2)) := ⟨by omega⟩
  intro _ _ j₀ _ E _ f _ _ _ _ hmax e₀ e₁ η N₁ γu hγ2 z₁ _ _ _ _ _ _ _ _
  have : CompactSpace (range j₀) := e₀.compactSpace
  have : CompactSpace (range E.j₁) := e₁.compactSpace
  have : CompactSpace (range f) := η.compactSpace
  have hγu : γu = (relativeGeneratorSign.{u} n) := rfl
  set z₀ := fundamentalCycle M₀ e₀
  intro x
  set φ₀ := chartAt (Fin n → ℝ) x with hφ₀
  have hx₀ : x ∈ φ₀.source := mem_chart_source _ x
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have hd₀ : DiscreteTopology M₀.space := by
      subst hn
      exact isDiscrete_of_chartedSpace_zero _
    have hd₁ : DiscreteTopology M₁.space := by
      subst hn
      exact isDiscrete_of_chartedSpace_zero _
    have hdisc : ∀ {X : Type u} [TopologicalSpace X] [DiscreteTopology X]
        {g h : C(X, X)}, g.Homotopic h → ∀ y, g y = h y := by
      intro X _ _ g h ⟨H⟩ y
      have hc : Continuous fun t : unitInterval => H (t, y) :=
        H.continuous.comp (continuous_id.prodMk continuous_const)
      have h1 := PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval) hc
        (x := 0) (y := 1)
      rwa [H.apply_zero, H.apply_one] at h1
    set β := c.inr.trans c.inl.symm with hβ
    have hβl : ∀ y, β.invFun (β.toFun y) = y := fun y => hdisc β.left_inv y
    have hβr : ∀ y, β.toFun (β.invFun y) = y := fun y => hdisc β.right_inv y
    let βh : M₁.space ≃ₜ M₀.space :=
      { toFun := β.toFun
        invFun := β.invFun
        left_inv := hβl
        right_inv := hβr
        continuous_toFun := β.toFun.continuous
        continuous_invFun := β.invFun.continuous }
    have hβfc : integralHomologyMap (TopCat.ofHom β.toFun) n M₁.fundamentalClass =
        M₀.fundamentalClass := by
      have h1 : ∀ a : integralHomology M₀.space n,
          integralHomologyMap (TopCat.ofHom c.inl.invFun) n
            (integralHomologyMap (TopCat.ofHom c.inl.toFun) n a) = a := by
        intro a
        obtain ⟨H⟩ := c.inl.left_inv
        have H' : TopCat.Homotopy
            (TopCat.ofHom c.inl.toFun ≫ TopCat.ofHom c.inl.invFun) (𝟙 _) := H
        have e := H'.congr_homologyMap_singularChainComplexFunctor
          (ModuleCat.of ℤ (ULift.{u} ℤ)) n
        have e1 := congrArg (fun q => q.hom a) e
        simp only [Functor.map_comp, HomologicalComplex.homologyMap_comp,
          CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] at e1
        exact e1
      have h2 : ∀ a : integralHomology M₁.space n,
          integralHomologyMap (TopCat.ofHom β.toFun) n a =
            integralHomologyMap (TopCat.ofHom c.inl.invFun) n
              (integralHomologyMap (TopCat.ofHom c.inr.toFun) n a) := by
        intro a
        have e : TopCat.ofHom β.toFun =
            TopCat.ofHom c.inr.toFun ≫ TopCat.ofHom c.inl.invFun := rfl
        change ((((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom β.toFun)).hom a) = _
        rw [e, Functor.map_comp]
        rfl
      rw [h2]
      have h3 := c.map_fundamentalClass
      rw [← h3]
      exact h1 _
    set β₀ : range E.j₁ ≃ₜ range j₀ := e₁.symm.trans (βh.trans e₀) with hβ₀
    have hβ₀e : ∀ y, β₀ (e₁ y) = e₀ (β.toFun y) := fun y => by
      change e₀ (βh (e₁.symm (e₁ y))) = _
      rw [e₁.symm_apply_apply]
      rfl
    set β₀c : C(range E.j₁, range j₀) := ⟨β₀, β₀.continuous⟩ with hβ₀c
    have hzz : (inducedMap ℤ β₀c).homologyMap n
          ((singularComplex ℤ (range E.j₁)).cycleClass z₁ (fundamentalCycle_mem M₁ e₁)) =
        (singularComplex ℤ (range j₀)).cycleClass z₀ (fundamentalCycle_mem M₀ e₀) := by
      have h := integralHomologyCongr_natural (X := M₁.space) (Y := TopCat.of (range E.j₁))
        (X' := M₀.space) (Y' := TopCat.of (range j₀)) e₁ e₀ (TopCat.ofHom β.toFun)
        (TopCat.ofHom β₀c) (fun y => (hβ₀e y).symm) n M₁.fundamentalClass
      rw [hβfc] at h
      have h' := congrArg (integralAbsoluteHomologyEquiv (TopCat.of (range j₀)) n) h
      rw [integralAbsoluteHomologyEquiv_natural] at h'
      exact (congrArg _ (cycleClass_fundamentalCycle M₁ e₁)).trans
        (h'.symm.trans (cycleClass_fundamentalCycle M₀ e₀).symm)
    set z := e₁ x with hz
    have hzφ : z ∈ (transportChart M₁ e₁ φ₀).source := mem_transportChart_source M₁ e₁ hx₀
    obtain ⟨ρ₁, hρ₁, hbox₁, g₁, hg₁, hg₁0, hgv₁, hgm₁, hcl₁⟩ := exists_box M₁ e₁
      (transportChart M₁ e₁ φ₀) z hzφ univ isOpen_univ (mem_univ _)
    obtain ⟨ψ, hψ, hxψ, hpψ, -⟩ := F.positive (β.toFun x)
    have hwψ : e₀ (β.toFun x) ∈ (transportChart M₀ e₀ ψ).source :=
      mem_transportChart_source M₀ e₀ hxψ
    obtain ⟨ρ₀, hρ₀, hbox₀, g₀, hg₀, hg₀0, hgv₀, hgm₀, hcl₀⟩ := exists_box M₀ e₀
      (transportChart M₀ e₀ ψ) (e₀ (β.toFun x)) hwψ univ isOpen_univ (mem_univ _)
    have hσ₀ : chartSign (transported M₀ e₀) (transportChart M₀ e₀ ψ) (e₀ (β.toFun x)) hwψ = γu :=
      chartSign_of_isPositiveChart M₀ e₀ ψ hpψ hxψ
    replace hcl₀ := hcl₀.trans (congrArg (fun s : ℤ => s •
      (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin n → ℝ)) ({e₀ (β.toFun x)}ᶜ : Set (range j₀)) g₀
        hgm₀).homologyMap n (localStandardClass n)) hσ₀)
    have hgg : β₀c.comp g₁ = g₀ := by
      refine ContinuousMap.ext fun v => ?_
      have hv : v = 0 := by
        subst hn
        exact Subsingleton.elim _ _
      change β₀ (g₁ v) = g₀ v
      rw [hv, hg₁0, hg₀0, hz, hβ₀e]
    have hβm : MapsTo β₀c ({z}ᶜ : Set (range E.j₁)) ({e₀ (β.toFun x)}ᶜ : Set (range j₀)) := by
      intro y hy h
      refine hy (β₀.injective (h.trans ?_))
      rw [hz, hβ₀e]
    have hpush : (Relative.inducedMap ℤ ({z}ᶜ : Set (range E.j₁))
          ({e₀ (β.toFun x)}ᶜ : Set (range j₀)) β₀c hβm).homologyMap n
          (pointClass n z₁ (fundamentalCycle_mem M₁ e₁) z) =
        pointClass n z₀ (fundamentalCycle_mem M₀ e₀) (e₀ (β.toFun x)) := by
      unfold pointClass
      rw [← hzz]
      rfl
    change pointClass n z₁ _ z = _ at hcl₁
    change pointClass n z₀ _ _ = _ at hcl₀
    rw [hcl₁, hcl₀, map_zsmul, relativeInducedMap_comp] at hpush
    set σ₁ := chartSign (transported M₁ e₁) (transportChart M₁ e₁ φ₀) z hzφ with hσ₁
    set std := (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin n → ℝ))
      ({e₀ (β.toFun x)}ᶜ : Set (range j₀)) g₀ hgm₀).homologyMap n (localStandardClass n)
      with hstd
    have hsame : (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin n → ℝ))
          ({e₀ (β.toFun x)}ᶜ : Set (range j₀)) (β₀c.comp g₁) (hβm.comp hgm₁)).homologyMap n
          (localStandardClass n) = std := by
      have key : ∀ (g : C(Fin n → ℝ, range j₀)) (hm : MapsTo g ({0}ᶜ : Set (Fin n → ℝ))
          ({e₀ (β.toFun x)}ᶜ : Set (range j₀))), g = g₀ →
          (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin n → ℝ))
            ({e₀ (β.toFun x)}ᶜ : Set (range j₀)) g hm).homologyMap n
            (localStandardClass n) = std := by
        rintro g hm rfl
        rfl
      exact key _ _ hgg
    rw [hsame] at hpush
    have hfree : ∀ m : ℤ, m • std = 0 → m = 0 := by
      intro m hm
      have hq : (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin n → ℝ))
          ({e₀ (β.toFun x)}ᶜ : Set (range j₀)) g₀ hgm₀).QuasiIso := by
        refine relativeExcision_of_preimage g₀ (Set.ext fun v => ?_) hgm₀
          isOpen_compl_singleton hg₀ (eq_univ_of_forall fun w => ?_)
        · exact ⟨fun hv h => hv (hg₀.injective (h.trans hg₀0.symm)),
            fun hv h => hv (by rw [mem_singleton_iff] at h; rw [h]; exact hg₀0)⟩
        · by_cases hw : w = e₀ (β.toFun x)
          · exact Or.inl ⟨0, hg₀0.trans hw.symm⟩
          · exact Or.inr hw
      rw [hstd, ← map_zsmul] at hm
      have h3 := (hq n).1 (hm.trans (map_zero _).symm)
      have h4 := congrArg (RealLocalHomology.Cycles.topEquiv n) h3
      rwa [map_zsmul, map_zero, localStandardClass, LinearEquiv.apply_symm_apply,
        smul_eq_mul, mul_one] at h4
    have hσγ : σ₁ = γu := by
      have h : (σ₁ - γu) • std = 0 := by
        rw [sub_smul]
        exact sub_eq_zero.2 hpush
      exact sub_eq_zero.1 (hfree _ h)
    refine ⟨φ₀, hmax x, hx₀, fun y hy => ?_⟩
    have hyx : y = x := by
      refine φ₀.injOn hy hx₀ ?_
      subst hn
      exact Subsingleton.elim _ _
    subst hyx
    exact hσγ
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ₀.open_target (φ₀ x) (φ₀.map_source hx₀)
    set U := φ₀.symm '' ball (φ₀ x) r with hU
    have hUo : IsOpen U := φ₀.symm.isOpen_image_of_subset_source isOpen_ball hball
    set φ₁ := φ₀.restr U with hφ₁
    have hφ₁m : φ₁ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₁.space :=
      restr_mem_maximalAtlas (contDiffGroupoid ∞ (closedModel n)) (hmax x) hUo
    have hsrc₁ : φ₁.source = U := by
      rw [hφ₁, φ₀.restr_source' U hUo]
      refine inter_eq_right.2 ?_
      rintro _ ⟨a, ha, rfl⟩
      exact φ₀.map_target (hball ha)
    have hxU : x ∈ U := ⟨φ₀ x, mem_ball_self hr, φ₀.left_inv hx₀⟩
    have hx₁ : x ∈ φ₁.source := hsrc₁ ▸ hxU
    have hUc : IsPreconnected U :=
      (convex_ball (φ₀ x) r).isPreconnected.image _ (φ₀.continuousOn_symm.mono hball)
    set φ' := transportChart M₁ e₁ φ₁ with hφ'
    have hs' : φ'.source = e₁ '' U := by
      ext w
      constructor
      · intro hw
        refine ⟨e₁.symm w, ?_, e₁.apply_symm_apply w⟩
        rw [← hsrc₁]
        exact hw.2
      · rintro ⟨y, hy, rfl⟩
        exact mem_transportChart_source M₁ e₁ (hsrc₁ ▸ hy)
    have hconst : ∀ (y : M₁.space) (hy : y ∈ φ₁.source),
        chartSign N₁ φ' (e₁ y) (mem_transportChart_source M₁ e₁ hy) =
          chartSign N₁ φ' (e₁ x) (mem_transportChart_source M₁ e₁ hx₁) := fun y hy =>
      chartSign_eq_of_isPreconnected N₁ φ' (s := e₁ '' U)
        (hUc.image _ e₁.continuous.continuousOn) hs'.symm.subset
        (mem_image_of_mem e₁ (hsrc₁ ▸ hy)) (mem_image_of_mem e₁ hxU) _ _
    rcases Int.isUnit_iff.1 ((isUnit_chartSign N₁ φ' (e₁ x)
        (mem_transportChart_source M₁ e₁ hx₁)).mul (isUnit_relativeGeneratorSign.{u} n)) with h | h
    · have hxγ : chartSign N₁ φ' (e₁ x) (mem_transportChart_source M₁ e₁ hx₁) = γu := by
        have h' := congrArg (· * γu) h
        simpa only [← hγu, mul_assoc, hγ2, mul_one, one_mul] using h'
      exact ⟨φ₁, hφ₁m, hx₁, fun y hy => (hconst y hy).trans hxγ⟩
    · have hxγ : chartSign N₁ φ' (e₁ x) (mem_transportChart_source M₁ e₁ hx₁) = -γu := by
        have h' := congrArg (· * γu) h
        simpa only [← hγu, mul_assoc, hγ2, mul_one, neg_mul, one_mul] using h'
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      set R := Framed.reflection m with hR
      set φ₂ := φ₁.transHomeomorph R.toHomeomorph with hφ₂
      have hφ₂m : φ₂ ∈ IsManifold.maximalAtlas (closedModel (m + 1)) ∞ M₁.space := by
        have h₁ : ContMDiffOn (closedModel (m + 1)) 𝓘(ℝ, Fin (m + 1) → ℝ) ∞ φ₂ φ₂.source :=
          R.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hφ₁m)
        have h₂ : ContMDiffOn 𝓘(ℝ, Fin (m + 1) → ℝ) (closedModel (m + 1)) ∞ φ₂.symm
            φ₂.target :=
          (contMDiffOn_symm_of_mem_maximalAtlas hφ₁m).comp
            R.symm.contDiff.contMDiff.contMDiffOn fun _ hw => hw
        rw [IsManifold.mem_maximalAtlas_iff]
        intro e' he'
        have he'm : e' ∈ IsManifold.maximalAtlas (closedModel (m + 1)) ∞ M₁.space :=
          IsManifold.subset_maximalAtlas he'
        have key : ∀ (a b : OpenPartialHomeomorph M₁.space (Fin (m + 1) → ℝ)),
            ContMDiffOn (closedModel (m + 1)) 𝓘(ℝ, Fin (m + 1) → ℝ) ∞ b b.source →
            ContMDiffOn 𝓘(ℝ, Fin (m + 1) → ℝ) (closedModel (m + 1)) ∞ a.symm a.target →
            ContDiffOn ℝ ∞ (a.symm.trans b) (a.symm.trans b).source := by
          intro a b hb ha
          refine contMDiffOn_iff_contDiffOn.1 (hb.comp (ha.mono fun w hw => hw.1)
            fun w hw => hw.2)
        have mem : ∀ t : OpenPartialHomeomorph (Fin (m + 1) → ℝ) (Fin (m + 1) → ℝ),
            ContDiffOn ℝ ∞ t t.source → ContDiffOn ℝ ∞ t.symm t.target →
            t ∈ contDiffGroupoid ∞ (closedModel (m + 1)) := by
          intro t h1 h2
          rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
          constructor
          · simpa [contDiffPregroupoid] using h1
          · simpa [contDiffPregroupoid] using h2
        constructor
        · exact mem _ (key _ _ (contMDiffOn_of_mem_maximalAtlas he'm) h₂)
            (key _ _ h₁ (contMDiffOn_symm_of_mem_maximalAtlas he'm))
        · exact mem _ (key _ _ h₁ (contMDiffOn_symm_of_mem_maximalAtlas he'm))
            (key _ _ (contMDiffOn_of_mem_maximalAtlas he'm) h₂)
      refine ⟨φ₂, hφ₂m, hx₁, fun y hy => ?_⟩
      have hy₁ : y ∈ φ₁.source := hy
      have hfun : ((transportChart M₁ e₁ φ₁).symm.trans (transportChart M₁ e₁ φ₂) :
          (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)) =ᶠ[𝓝 (φ₁ y)] R := by
        filter_upwards [φ₁.open_target.mem_nhds (φ₁.map_source hy₁)] with w hw
        change R (φ₁ (e₁.symm (e₁ (φ₁.symm w)))) = R w
        rw [e₁.symm_apply_apply, φ₁.right_inv hw]
      have hpt : transportChart M₁ e₁ φ₁ (e₁ y) = φ₁ y := by
        change φ₁ (e₁.symm (e₁ y)) = φ₁ y
        rw [e₁.symm_apply_apply]
      have hdet : fderiv ℝ ((transportChart M₁ e₁ φ₁).symm.trans (transportChart M₁ e₁ φ₂))
          (transportChart M₁ e₁ φ₁ (e₁ y)) =
          (R : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ)) := by
        rw [hpt, hfun.fderiv_eq]
        exact R.fderiv
      have hRdet : (R : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ)).det = -1 :=
        Framed.det_reflection m
      have hsg := chartSign_of_fderiv_transition N₁ (transportChart M₁ e₁ φ₁)
        (transportChart M₁ e₁ φ₂) (e₁ y) (mem_transportChart_source M₁ e₁ hy₁)
        (mem_transportChart_source M₁ e₁ hy) _ hdet (by rw [hRdet]; norm_num)
      have hy₁γ : chartSign N₁ (transportChart M₁ e₁ φ₁) (e₁ y)
          (mem_transportChart_source M₁ e₁ hy₁) = -γu := (hconst y hy₁).trans hxγ
      rw [hRdet, hy₁γ, sign_neg (by norm_num : (-1 : ℝ) < 0)] at hsg
      rw [hsg]
      change (-1 : ℤ) * -γu = γu
      rw [neg_one_mul, neg_neg]

end CobordantStep

end Novikov.HomotopySphere
