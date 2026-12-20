module

public import Novikov.GaussMapClasses
public import Novikov.CollapseHurewicz
public import Novikov.CollaredBoundaryFundamental
public import Novikov.GaussMapStabilization
public import Novikov.SmoothPontryagin
public import Novikov.ThomStabilization

@[expose] public section

noncomputable section

open CategoryTheory Opposite HomologicalComplex Set Function OAI.Topology.SingularHomology
  OAI.Topology.HomotopyGroup
open scoped Simplicial Manifold ContDiff

namespace Novikov

open PontryaginDef

attribute [local instance] ClosedOrientedManifold.charts

def rationalOAIEquiv (X : TopCat.{0}) (n : ℕ) : rationalHomology X n ≃ₗ[ℚ] Homology ℚ X n :=
  (((homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) n).mapIso
    (simpChainFreeComplexIso (TopCat.toSSet.obj X) ≪≫
      rationalSingularOAI_iso X)).toLinearEquiv).trans
    (oaiIntegralHomologyEquiv (singularComplex ℚ X) n)

theorem rationalSingularOAIEquiv_map {X Y : TopCat.{0}} (g : X ⟶ Y) (n : ℕ)
    (c : freeSimplicialChain (TopCat.toSSet.obj X) n) :
    rationalSingularOAIEquiv Y n (freeSimplicialMap (TopCat.toSSet.map g) n c) =
      Chains.push ℚ g.hom n (rationalSingularOAIEquiv X n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s a =>
    rw [freeSimplicialMap_single]
    simp only [rationalSingularOAIEquiv, Finsupp.domLCongr_single,
      integralSingularSimplexEquiv_natural]
    simp [Chains.push, Chains.linearExtend, Chains.generator]

theorem rationalOAIEquiv_natural {X Y : TopCat.{0}} (g : X ⟶ Y) (n : ℕ)
    (z : rationalHomology X n) :
    rationalOAIEquiv Y n (rationalHomologyMap g n z) =
      Homology.map ℚ g.hom n (rationalOAIEquiv X n z) := by
  have hc : SSet.chainComplexMap (TopCat.toSSet.map g) rationalCoefficient.{0} ≫
      (simpChainFreeComplexIso (TopCat.toSSet.obj Y) ≪≫ rationalSingularOAI_iso Y).hom =
      (simpChainFreeComplexIso (TopCat.toSSet.obj X) ≪≫ rationalSingularOAI_iso X).hom ≫
        oaiIntegralChainMap (inducedMap ℚ g.hom) := by
    have h : freeSimplicialComplexMap (TopCat.toSSet.map g) ≫ (rationalSingularOAI_iso Y).hom =
        (rationalSingularOAI_iso X).hom ≫ oaiIntegralChainMap (inducedMap ℚ g.hom) := by
      apply HomologicalComplex.Hom.ext
      funext k
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      exact rationalSingularOAIEquiv_map g k a
    rw [Iso.trans_hom, Iso.trans_hom, simpChainFreeComplexIso_natural_assoc, h, Category.assoc]
  have he := congrArg (fun a => homologyMap a n) hc
  simp only [homologyMap_comp] at he
  have hz := ConcreteCategory.congr_hom he z
  exact (congrArg (oaiIntegralHomologyEquiv (singularComplex ℚ Y) n) hz).trans
    (oaiIntegralHomologyEquiv_natural (inducedMap ℚ g.hom) n _)

theorem rationalSingularOAIEquiv_integral (X : TopCat.{0}) (n : ℕ) (m : Chains ℤ X n) :
    rationalSingularOAIEquiv X n (oaiIntegralChainToRationalFree X n m) = rationalChains X n m := by
  induction m using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s a =>
    change Finsupp.domLCongr (integralSingularSimplexEquiv X n)
        (Finsupp.mapRange.linearMap ((Int.castAddHom ℚ).toIntLinearMap)
          (Finsupp.domLCongr (integralSingularSimplexEquiv X n).symm (Finsupp.single s a))) =
      Finsupp.mapRange (Algebra.linearMap ℤ ℚ) (map_zero _) (Finsupp.single s a)
    simp

theorem rationalOAIEquiv_fundamentalClass {d : ℕ} (M : ClosedOrientedManifold.{0} d)
    (z : Chains ℤ M.space d) (hz : z ∈ (singularComplex ℤ M.space).cycles d)
    (hfund : integralAbsoluteHomologyEquiv M.space d M.fundamentalClass =
      (singularComplex ℤ M.space).cycleClass z hz) :
    ∃ h : rationalChains M.space d z ∈ (singularComplex ℚ M.space).cycles d,
      rationalOAIEquiv M.space d M.rationalFundamentalClass =
        (singularComplex ℚ M.space).cycleClass (rationalChains M.space d z) h := by
  have hfc : M.fundamentalClass = (integralAbsoluteHomologyEquiv M.space d).symm
      ((singularComplex ℤ M.space).cycleClass z hz) := by
    rw [← hfund, LinearEquiv.symm_apply_apply]
  obtain ⟨w, hw, he⟩ := integralToRationalHomology_oaiCycle M.space d z hz
  rw [← hfc] at he
  let zo := shortComplexCycleMap ((HomologicalComplex.shortComplexFunctor' _ _ (d+1) d (d-1)).map
    (rationalSingularOAI_iso M.space).hom) w
  have hn := chainClass_natural (rationalSingularOAI_iso M.space).hom d w
  have hv : (oaiIntegralCyclesEquiv (singularComplex ℚ M.space) d zo).val =
      rationalChains M.space d z := by
    change rationalSingularOAIEquiv M.space d w.val = _
    rw [hw, rationalSingularOAIEquiv_integral]
  refine ⟨hv ▸ (oaiIntegralCyclesEquiv (singularComplex ℚ M.space) d zo).property, ?_⟩
  have e : homologyMap (simpChainFreeComplexIso (TopCat.toSSet.obj M.space) ≪≫
        rationalSingularOAI_iso M.space).hom d M.rationalFundamentalClass =
      integralChainClass (oaiIntegralChain (singularComplex ℚ M.space)) d zo := by
    rw [Iso.trans_hom, homologyMap_comp]
    exact (congrArg (homologyMap (rationalSingularOAI_iso M.space).hom d) he).trans hn
  refine (congrArg (oaiIntegralHomologyEquiv (singularComplex ℚ M.space) d) e).trans ?_
  rw [oaiIntegralHomologyEquiv_class]
  exact congrArg ((singularComplex ℚ M.space).quotientMap d) (Subtype.ext hv)

theorem rationalCohomologyMap_map {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ)
    (a : rationalCohomology Z n) :
    rationalCohomologyMap f n (rationalCohomologyMap g n a) = rationalCohomologyMap (f ≫ g) n a := by
  apply LinearMap.ext
  intro z
  change a (rationalHomologyMap g n (rationalHomologyMap f n z)) =
    a (rationalHomologyMap (f ≫ g) n z)
  rw [rationalHomologyMap_comp]
  rfl

theorem isSmoothRationalPontryagin_gaussMap {m q k : ℕ} (M : ClosedOrientedManifold.{0} (m+1))
    [IsManifold 𝓘(ℝ, Fin (m+1) → ℝ) ∞ M.space] (T : TubularEmbedding M.space (m+1) q)
    (γ : C(M.space, OrientedPlane q k))
    (hγ : ∀ x, (γ x).projection = T.normalProjection (T.embed x)) (hq : q = k + (m+1)) (j : ℕ)
    {c : LinearStableCochain (4*(j+1))} (hc : IsLinearStableCocycle c)
    (hn : LinearNormalizedPontryagin j c) :
    IsSmoothRationalPontryagin M j
      (rationalCohomologyMap (TopCat.ofHom γ) (4*(j+1)) (planeTangentClass hq c)) :=
  ⟨c, hc, hn, isSmoothTangentPullback_gaussMap M T γ hγ hq (4*j+3) hc⟩

theorem exists_collapse_scalar {r : ℕ} (F : FiberClass r) (m : ℕ) :
    ∃ t : ℚ, t ≠ 0 ∧
      ∀ (M : ClosedOrientedManifold.{0} (m+1))
        [IsManifold 𝓘(ℝ, Fin (m+1) → ℝ) ∞ M.space] [Nonempty M.space]
        (Y : Type) [TopologicalSpace Y]
        (T : TubularEmbedding M.space (m+1) (r+2+m+1)) (_ : r+2+m+1 = (m+1)+(r+2))
        (ε : ℝ) (_ : 0 < ε) (γ : C(M.space, OrientedPlane (r+2+m+1) (r+2)))
        (_ : ∀ y, (γ y).projection = T.normalProjection (T.embed y))
        (cc : M.space → OpenPartialHomeomorph M.space (Fin (m+1) → ℝ)) (s : M.space → ℤ)
        (_ : ∀ y, y ∈ (cc y).source)
        (hatlas : ∀ y, cc y ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin (m+1) → ℝ) ∞ M.space)
        (_ : ∀ y, IsUnit (s y))
        (_ : ∀ y w (hw : w ∈ (cc y).source), chartSign M (cc y) w hw = s y)
        (_ : ∀ y w, w ∈ (cc y).source → ∀ A : Frame (r+2+m+1) (r+2),
          γ w = Quotient.mk (frameSetoid _ _) A →
            0 < (s y : ℝ) * (normalMatrix ‹r+2+m+1 = (m+1)+(r+2)›
              (T.chartDerivative (cc y) w) A.1).det)
        (f : C(M.space, Y))
        (h : C(Simplex (r+2+m+1), ThomSpace (r+2+m+1) (r+2) Y))
        (_ : ∀ u ∈ SimplexBoundary.boundary (r+2+m+1), h u = ThomSpace.base)
        (O : Set (Fin (r+2+m+1) → ℝ)) (_ : IsOpen O)
        (_ : O ⊆ openCoordinates (r+2+m+1) ∩ T.neighbourhood)
        (_ : ∀ y, T.embed y ∈ O)
        (_ : ∀ y ∈ O, T.section' y = 0 → y ∈ range T.embed)
        (_ : ∀ y : closedCoordinates (r+2+m+1), y.1 ∈ O →
          ThomSpace.height (h (coordinatePoint y)) < 1 ∧
          ThomSpace.vector (h (coordinatePoint y)) = ε⁻¹ • T.section' y.1)
        (_ : ∀ y : closedCoordinates (r+2+m+1), y.1 ∈ O → h (coordinatePoint y) =
          ThomSpace.point (γ (T.proj y.1)) (ε⁻¹ • T.section' y.1) (f (T.proj y.1)))
        (_ : ∀ y : closedCoordinates (r+2+m+1), y.1 ∉ O → h (coordinatePoint y) = ThomSpace.base),
        ∃ hu : Chains.generator h - Chains.generator
              (ContinuousMap.const (Simplex (r+2+m+1)) (ThomSpace.base :
                ThomSpace (r+2+m+1) (r+2) Y)) ∈
            (singularComplex ℚ (ThomSpace (r+2+m+1) (r+2) Y)).cycles (r+2+m+1),
          (singularComplex ℚ (ThomSpace (r+2+m+1) (r+2) Y)).cycleClass _ hu =
            t • F.thomEquiv (r+2+m+1) Y (m+1)
              (rationalOAIEquiv (TopCat.of (OrientedPlane (r+2+m+1) (r+2) × Y)) (m+1)
                (rationalHomologyMap (TopCat.ofHom (γ.prodMk f) :
                  M.space ⟶ TopCat.of (OrientedPlane (r+2+m+1) (r+2) × Y)) (m+1)
                  M.rationalFundamentalClass)) := by
  obtain ⟨D⟩ := nonempty_collapseData F m
  have hα : (((D.α*D.degree : ℤ)) : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (mul_ne_zero D.α_ne D.degree_ne)
  have hβ : (D.β : ℚ) ≠ 0 := Int.cast_ne_zero.mpr D.β_ne
  refine ⟨(((D.α*D.degree : ℤ)) : ℚ) / (D.β : ℚ), div_ne_zero hα hβ, ?_⟩
  intro M _ _ Y _ T hN ε hε γ hγ cc s hcc hatlas hs hsign hγc f h hbd O hO hOsub hOembed hOzero
    hOheight hOpoint hout
  have hfundSpec : ∃ (z : Chains ℤ M.space (m+1))
      (hz : z ∈ (singularComplex ℤ M.space).cycles (m+1)),
      integralAbsoluteHomologyEquiv M.space (m+1) M.fundamentalClass =
        (singularComplex ℤ M.space).cycleClass z hz := by
    obtain ⟨z, hz, e⟩ := (singularComplex ℤ M.space).exists_representative (m+1)
      (integralAbsoluteHomologyEquiv M.space (m+1) M.fundamentalClass)
    exact ⟨z, hz, e.symm⟩
  obtain ⟨z, hz, hfund⟩ := hfundSpec
  obtain ⟨hu, hz', e⟩ := D.collapse_class M T hN hε γ hγ cc s hcc hatlas hs hsign hγc f h
    hbd O hO hOsub hOembed hOzero hOheight hOpoint hout z hz hfund
  refine ⟨hu, ?_⟩
  obtain ⟨hzq, hfq⟩ := rationalOAIEquiv_fundamentalClass M z hz hfund
  have hw : (singularComplex ℚ (OrientedPlane (r+2+m+1) (r+2) × Y)).cycleClass _ hz' =
      rationalOAIEquiv (TopCat.of (OrientedPlane (r+2+m+1) (r+2) × Y)) (m+1)
        (rationalHomologyMap (TopCat.ofHom (γ.prodMk f) :
          M.space ⟶ TopCat.of (OrientedPlane (r+2+m+1) (r+2) × Y)) (m+1)
          M.rationalFundamentalClass) := by
    rw [rationalOAIEquiv_natural, hfq]
    exact (ChainMap.homologyMap_cycleClass (inducedMap ℚ (γ.prodMk f)) hzq).symm
  refine Eq.trans ?_ (congrArg (fun v => ((((D.α*D.degree : ℤ)) : ℚ) / (D.β : ℚ)) •
    F.thomEquiv (r+2+m+1) Y (m+1) v) hw)
  have e' := congrArg (fun v => (D.β : ℚ)⁻¹ • v) e
  simp only [smul_smul, inv_mul_cancel₀ hβ, one_smul] at e'
  rw [div_eq_inv_mul]
  exact e'

theorem span_gaussClasses_smooth {q k d : ℕ} (hq : q = k + d) (i : ℕ)
    (c : ∀ j : Fin i, LinearStableCochain (4*(j.val+1)))
    (hgen : ∀ a : rationalCohomology (TopCat.of (OrientedPlane q k)) (4*i),
      ∃ (P : MvPolynomial (Fin i) ℚ) (hP : P.IsWeightedHomogeneous (fun j : Fin i => j.val+1) i),
        a = characteristicClassOfPolynomial (TopCat.of (OrientedPlane q k)) i i P hP
          (fun j => planeTangentClass hq (c j)))
    {ι : Type} (N : ι → ClosedOrientedManifold.{0} (4*i)) (hN : ∀ I, IsSmoothAtlas (N I))
    (γ : ∀ I, (N I).space ⟶ TopCat.of (OrientedPlane q k))
    (hγ : ∀ I (j : Fin i), IsSmoothRationalPontryagin (N I) j.val
      (rationalCohomologyMap (γ I) _ (planeTangentClass hq (c j))))
    (hnum : ∀ (P : MvPolynomial (Fin i) ℚ)
      (hP : P.IsWeightedHomogeneous (fun j : Fin i => j.val+1) i),
      (∀ I, ∀ p : ∀ j : Fin i, rationalCohomology (N I).space (4*(j.val+1)),
        (∀ j : Fin i, IsSmoothRationalPontryagin (N I) j.val (p j)) →
        characteristicClassOfPolynomial (N I).space i i P hP p
          (N I).rationalFundamentalClass = 0) → P = 0) :
    Submodule.span ℚ (range fun I =>
      rationalHomologyMap (γ I) (4*i) (N I).rationalFundamentalClass) = ⊤ := by
  refine span_gaussClasses hq i c hgen N γ fun Q hQ h0 => hnum Q hQ fun I p hp => ?_
  have e : p = fun j => rationalCohomologyMap (γ I) _ (planeTangentClass hq (c j)) :=
    funext fun j => (isSmoothRationalPontryagin_existsUnique (N I) (hN I) j.val).unique
      (hp j) (hγ I j)
  subst e
  exact h0 I

theorem span_thomEquiv {r q : ℕ} (F : FiberClass r) (n : ℕ) {ι : Type}
    (v : ι → rationalHomology (TopCat.of (OrientedPlane q (r+2))) n)
    (hv : Submodule.span ℚ (range v) = ⊤) :
    Submodule.span ℚ (range fun I => F.thomEquiv q PUnit n
      (rationalOAIEquiv (TopCat.of (OrientedPlane q (r+2) × PUnit)) n
        (rationalHomologyMap (TopCat.ofHom
          ((ContinuousMap.id (OrientedPlane q (r+2))).prodMk
            (ContinuousMap.const _ PUnit.unit)) :
          TopCat.of (OrientedPlane q (r+2)) ⟶ TopCat.of (OrientedPlane q (r+2) × PUnit))
          n (v I)))) = ⊤ := by
  let B : TopCat.{0} := TopCat.of (OrientedPlane q (r+2))
  let P : TopCat.{0} := TopCat.of (OrientedPlane q (r+2) × PUnit)
  let inB : B ⟶ P := TopCat.ofHom ((ContinuousMap.id _).prodMk (ContinuousMap.const _ PUnit.unit))
  let prB : P ⟶ B := TopCat.ofHom ContinuousMap.fst
  have h1 : Surjective (rationalHomologyMap inB n) := fun y => by
    refine ⟨rationalHomologyMap prB n y, ?_⟩
    have e : prB ≫ inB = 𝟙 P := rfl
    change ((rationalHomologyMap inB n).comp (rationalHomologyMap prB n)) y = y
    rw [← rationalHomologyMap_comp, e, rationalHomologyMap_id]
    rfl
  refine eq_top_iff.mpr fun y _ => ?_
  obtain ⟨w, rfl⟩ := (F.thomEquiv q PUnit n).surjective y
  obtain ⟨u, rfl⟩ := (rationalOAIEquiv P n).surjective w
  obtain ⟨x, rfl⟩ := h1 u
  have hx : x ∈ Submodule.span ℚ (range v) := hv ▸ Submodule.mem_top
  refine Submodule.span_induction (p := fun x _ => F.thomEquiv q PUnit n
      (rationalOAIEquiv P n (rationalHomologyMap inB n x)) ∈
    Submodule.span ℚ (range fun I => F.thomEquiv q PUnit n
      (rationalOAIEquiv P n (rationalHomologyMap inB n (v I))))) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨I, rfl⟩
    exact Submodule.subset_span (mem_range_self I)
  · rw [map_zero, map_zero, map_zero]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add, map_add, map_add]
    exact add_mem ha hb
  · intro t a _ ha
    rw [map_smul, map_smul, map_smul]
    exact Submodule.smul_mem _ t ha

theorem exists_signatureFunctional {r : ℕ} (F : FiberClass r) (m : ℕ) (G : Type) [Group G]
    (p i : ℕ) (hp : p + 4*i = m+1) (x : rationalCohomology (classifyingSpace G) p) :
    ∃ Φ : Homology ℚ (ThomSpace (r+2+m+2) (r+2) (classifyingSpace G)) (r+2+(m+1)) →ₗ[ℚ] ℚ,
      ∀ (M : ClosedOrientedManifold.{0} (m+1))
        [IsManifold 𝓘(ℝ, Fin (m+1) → ℝ) ∞ M.space] [Nonempty M.space]
        (T : TubularEmbedding M.space (m+1) (r+2+m+1)) (_ : r+2+m+1 = (m+1)+(r+2))
        (ε : ℝ) (_ : 0 < ε) (γ : C(M.space, OrientedPlane (r+2+m+1) (r+2)))
        (_ : ∀ y, (γ y).projection = T.normalProjection (T.embed y))
        (cc : M.space → OpenPartialHomeomorph M.space (Fin (m+1) → ℝ)) (s : M.space → ℤ)
        (_ : ∀ y, y ∈ (cc y).source)
        (hatlas : ∀ y, cc y ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin (m+1) → ℝ) ∞ M.space)
        (_ : ∀ y, IsUnit (s y))
        (_ : ∀ y w (hw : w ∈ (cc y).source), chartSign M (cc y) w hw = s y)
        (_ : ∀ y w, w ∈ (cc y).source → ∀ A : Frame (r+2+m+1) (r+2),
          γ w = Quotient.mk (frameSetoid _ _) A →
            0 < (s y : ℝ) * (normalMatrix ‹r+2+m+1 = (m+1)+(r+2)›
              (T.chartDerivative (cc y) w) A.1).det)
        (f : M.space ⟶ classifyingSpace G)
        (h : C(Simplex (r+2+m+1), ThomSpace (r+2+m+1) (r+2) (classifyingSpace G)))
        (_ : ∀ u ∈ SimplexBoundary.boundary (r+2+m+1), h u = ThomSpace.base)
        (O : Set (Fin (r+2+m+1) → ℝ)) (_ : IsOpen O)
        (_ : O ⊆ openCoordinates (r+2+m+1) ∩ T.neighbourhood)
        (_ : ∀ y, T.embed y ∈ O)
        (_ : ∀ y ∈ O, T.section' y = 0 → y ∈ range T.embed)
        (_ : ∀ y : closedCoordinates (r+2+m+1), y.1 ∈ O →
          ThomSpace.height (h (coordinatePoint y)) < 1 ∧
          ThomSpace.vector (h (coordinatePoint y)) = ε⁻¹ • T.section' y.1)
        (_ : ∀ y : closedCoordinates (r+2+m+1), y.1 ∈ O → h (coordinatePoint y) =
          ThomSpace.point (γ (T.proj y.1)) (ε⁻¹ • T.section' y.1) (f (T.proj y.1)))
        (_ : ∀ y : closedCoordinates (r+2+m+1), y.1 ∉ O → h (coordinatePoint y) = ThomSpace.base),
        ∀ L : rationalCohomology M.space (4*i), IsSmoothHirzebruchLClass M i L →
          ∃ hu : Chains.generator h - Chains.generator
              (ContinuousMap.const (Simplex (r+2+m+1)) (ThomSpace.base :
                ThomSpace (r+2+m+1) (r+2) (classifyingSpace G))) ∈
              (singularComplex ℚ
                (ThomSpace (r+2+m+1) (r+2) (classifyingSpace G))).cycles (r+2+m+1),
            cupCharacteristicNumber M f p (4*i) hp x L =
              Φ (Homology.map ℚ (ThomSpace.stabilize (r+2+m+1) (r+2) (classifyingSpace G))
                (r+2+(m+1)) ((singularComplex ℚ
                  (ThomSpace (r+2+m+1) (r+2) (classifyingSpace G))).cycleClass _ hu)) := by
  obtain ⟨t, ht, hcol⟩ := exists_collapse_scalar F m
  choose c hc hn using fun j : Fin i => exists_linearNormalizedPontryagin j.val
  have hq : r+2+m+1 = (r+2)+(m+1) := by omega
  have hq' : r+2+m+2 = (r+2)+(m+2) := by omega
  let B : TopCat.{0} := TopCat.of (OrientedPlane (r+2+m+1) (r+2))
  let B' : TopCat.{0} := TopCat.of (OrientedPlane (r+2+m+2) (r+2))
  let P : TopCat.{0} := TopCat.of (OrientedPlane (r+2+m+1) (r+2) × classifyingSpace G)
  let P' : TopCat.{0} := TopCat.of (OrientedPlane (r+2+m+2) (r+2) × classifyingSpace G)
  let prB : P' ⟶ B' := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩
  let prY : P' ⟶ classifyingSpace G := TopCat.ofHom ⟨Prod.snd, continuous_snd⟩
  let mP : P ⟶ P' := TopCat.ofHom (planeInclusion.prodMap (ContinuousMap.id (classifyingSpace G)))
  let ιB : B ⟶ B' := TopCat.ofHom planeInclusion
  let Lbar : rationalCohomology B (4*i) :=
    hirzebruchClassFromPontryagin B i i (fun j => planeTangentClass hq (c j))
  let Lbar' : rationalCohomology B' (4*i) :=
    hirzebruchClassFromPontryagin B' i i (fun j => planeTangentClass hq' (c j))
  have hL : rationalCohomologyMap ιB (4*i) Lbar' = Lbar := by
    refine (hirzebruchClassFromPontryagin_pullback ιB i i _).trans ?_
    exact congrArg (hirzebruchClassFromPontryagin B i i)
      (funext fun j => planeTangentClass_inclusion hq (hc j) hq')
  let φ : rationalCohomology P' (m+1) := rationalCupProduct P' p (4*i) (m+1) hp
    (rationalCohomologyMap prY p x) (rationalCohomologyMap prB (4*i) Lbar')
  let Φ : Homology ℚ (ThomSpace (r+2+m+2) (r+2) (classifyingSpace G)) (r+2+(m+1)) →ₗ[ℚ] ℚ :=
    t⁻¹ • (φ.comp ((rationalOAIEquiv P' (m+1)).symm.toLinearMap.comp
      (F.thomEquiv (r+2+m+2) (classifyingSpace G) (m+1)).symm.toLinearMap))
  refine ⟨Φ, ?_⟩
  intro M _ _ T hN ε hε γ hγ cc s hcc hatlas hs hsign hγc f h hbd O hO hOsub hOembed hOzero
    hOheight hOpoint hout L hLM
  let γT : M.space ⟶ B := TopCat.ofHom γ
  have hL' : IsSmoothHirzebruchLClass M i (rationalCohomologyMap γT (4*i) Lbar) :=
    ⟨fun j => rationalCohomologyMap γT _ (planeTangentClass hq (c j)),
      fun j => isSmoothRationalPontryagin_gaussMap M T γ hγ hq j.val (hc j) (hn j),
      hirzebruchClassFromPontryagin_pullback γT i i _⟩
  have hM : IsSmoothAtlas M := by assumption
  obtain rfl := (isSmoothHirzebruchLClass_existsUnique M hM i).unique hLM hL'
  obtain ⟨hu, e⟩ := hcol M (classifyingSpace G) T hN ε hε γ hγ cc s hcc hatlas hs hsign hγc
    f.hom h hbd O hO hOsub hOembed hOzero hOheight hOpoint hout
  refine ⟨hu, ?_⟩
  let g : M.space ⟶ P := TopCat.ofHom (γ.prodMk f.hom)
  have hstab : Homology.map ℚ (ThomSpace.stabilize (r+2+m+1) (r+2) (classifyingSpace G))
        (r+2+(m+1)) ((singularComplex ℚ
          (ThomSpace (r+2+m+1) (r+2) (classifyingSpace G))).cycleClass _ hu) =
      t • F.thomEquiv (r+2+m+2) (classifyingSpace G) (m+1)
        (rationalOAIEquiv P' (m+1)
          (rationalHomologyMap (g ≫ mP) (m+1) M.rationalFundamentalClass)) := by
    refine (congrArg (Homology.map ℚ (ThomSpace.stabilize (r+2+m+1) (r+2) (classifyingSpace G))
      (r+2+(m+1))) e).trans ?_
    refine (map_smul _ t _).trans (congrArg (t • ·) ?_)
    refine (F.thomEquiv_stabilize (classifyingSpace G) (m+1) _).symm.trans
      (congrArg (F.thomEquiv (r+2+m+2) (classifyingSpace G) (m+1)) ?_)
    refine (rationalOAIEquiv_natural mP (m+1) _).symm.trans ?_
    rw [rationalHomologyMap_comp]
    rfl
  have hΦ : Φ (Homology.map ℚ (ThomSpace.stabilize (r+2+m+1) (r+2) (classifyingSpace G))
        (r+2+(m+1)) ((singularComplex ℚ
          (ThomSpace (r+2+m+1) (r+2) (classifyingSpace G))).cycleClass _ hu)) =
      φ (rationalHomologyMap (g ≫ mP) (m+1) M.rationalFundamentalClass) := by
    rw [hstab, map_smul]
    change t * (t⁻¹ * φ ((rationalOAIEquiv P' (m+1)).symm
      ((F.thomEquiv (r+2+m+2) (classifyingSpace G) (m+1)).symm
        (F.thomEquiv (r+2+m+2) (classifyingSpace G) (m+1) _)))) = _
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, ← mul_assoc,
      mul_inv_cancel₀ ht, one_mul]
  rw [hΦ]
  change _ = rationalCohomologyMap (g ≫ mP) (m+1) φ M.rationalFundamentalClass
  have hf : (g ≫ mP) ≫ prY = f := rfl
  have hγ' : (g ≫ mP) ≫ prB = γT ≫ ιB := rfl
  rw [show rationalCohomologyMap (g ≫ mP) (m+1) φ = rationalCupProduct M.space p (4*i) (m+1) hp
      (rationalCohomologyMap (g ≫ mP) p (rationalCohomologyMap prY p x))
      (rationalCohomologyMap (g ≫ mP) (4*i) (rationalCohomologyMap prB (4*i) Lbar')) from
    rationalCupProduct_pullback (g ≫ mP) p (4*i) (m+1) hp _ _, rationalCohomologyMap_map,
    rationalCohomologyMap_map, hf, hγ', ← rationalCohomologyMap_map γT ιB, hL]
  rfl

end Novikov
