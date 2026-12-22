module

public import Novikov.CollaredFundamentalClass
public import Novikov.OrientationSign
public import Novikov.LefschetzDuality.Orientation
public import Novikov.WallSurgery.Even.Fundamental

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Even

open _root_.CategoryTheory _root_.Set Filter Metric Function
open scoped _root_.Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.AlgebraicGeometry.CycleClass.Geometric
open Novikov.LefschetzDuality
open OAI.Topology.SingularHomology.BarycentricSubdivision OAI.Topology.HomotopyGroup

theorem exists_simplex_chartLocalClass {n : ℕ} (hn : 1 ≤ n) :
    ∃ γ : ℤ, γ * γ = 1 ∧ ∀ (X : Type) [TopologicalSpace X] [T2Space X]
      (f : OpenPartialHomeomorph X (Fin (n + 1) → ℝ)) (x : X) (hx : x ∈ f.source) (r : ℝ), 0 < r →
      ∀ τ : C(Simplex (n + 1), X),
        (∀ a, τ a ∈ f.source ∧ f (τ a) = f x + r • simplexCoord (n + 1) a) →
        ∀ hc : (supportedComplex ℤ ({x}ᶜ : Set X)).projection.f (n + 1) (generator τ) ∈
            (Relative.complex ℤ ({x}ᶜ : Set X)).cycles (n + 1),
          relativeEquivChains (TopCat.of X) ({x}ᶜ : Set X) (n + 1)
              (chartLocalClass (n + 1) f x hx) =
            γ • (Relative.complex ℤ ({x}ᶜ : Set X)).cycleClass _ hc := by
  let τ₀ : C(Simplex (n + 1), Fin (n + 1) → ℝ) :=
    ⟨simplexCoord (n + 1), continuous_simplexCoord⟩
  obtain ⟨h0, e0, he0⟩ := isLocalGenerator_simplexCoord hn τ₀ fun _ => rfl
  set c0 := (Relative.complex ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ))).cycleClass _ h0 with hc0
  let Φ := (relativeEquivChains (TopCat.of (Fin (n + 1) → ℝ)) ({0}ᶜ : Set (Fin (n + 1) → ℝ))
    (n + 1)).symm.trans (RealLocalHomology.Cycles.topIso (n + 1)).toLinearEquiv
  set γ : ℤ := Φ c0 with hγ
  have hγ1 : γ * γ = 1 := by
    let ψ : ℤ ≃ₗ[ℤ] ℤ := Φ.symm.trans e0
    have h1 : ψ γ = 1 := by
      change e0 (Φ.symm (Φ c0)) = 1
      rw [Φ.symm_apply_apply]
      exact he0
    have h2 : γ * ψ 1 = 1 := by
      rw [← smul_eq_mul, ← map_zsmul ψ, smul_eq_mul, mul_one]
      exact h1
    exact Int.isUnit_mul_self (IsUnit.of_mul_eq_one _ h2)
  refine ⟨γ, hγ1, fun X _ _ f x hx r hr τ hτ hc => ?_⟩
  set g : OpenPartialHomeomorph X (Fin (n + 1) → ℝ) :=
    (centeredChart (n + 1) f x).transHomeomorph (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))
    with hg
  have hxg : x ∈ g.source := hx
  have hgx : g x = 0 := by
    change r⁻¹ • centeredChart (n + 1) f x x = 0
    rw [centeredChart_at_point, smul_zero]
  have hgτ : ∀ a, g (τ a) = simplexCoord (n + 1) a := by
    intro a
    change r⁻¹ • centeredChart (n + 1) f x (τ a) = _
    rw [centeredChart_apply, (hτ a).2, add_sub_cancel_left, inv_smul_smul₀ hr.ne']
  have hiso : (LocalChartMaps.Cycles.openPartialLocalHomologyIsoTo
      (X := TopCat.of X) (Y := TopCat.of (Fin (n + 1) → ℝ)) g x 0 hxg hgx (n + 1)).hom =
      (chartIso (n + 1) f x hx (n + 1)).hom := by
    let S : OpenPartialHomeomorph (Fin (n + 1) → ℝ) (Fin (n + 1) → ℝ) :=
      (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne')).toOpenPartialHomeomorph
    have hS0 : (0 : Fin (n + 1) → ℝ) ∈ S.source := mem_univ _
    have hSz : S 0 = 0 := smul_zero r⁻¹
    have hS : HasFDerivAt S (r⁻¹ • ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ)) 0 :=
      (hasFDerivAt_id (0 : Fin (n + 1) → ℝ)).const_smul r⁻¹
    have hdet : 0 < (r⁻¹ • ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ)).det := by
      change 0 < LinearMap.det (r⁻¹ • (LinearMap.id : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)))
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
      exact pow_pos (inv_pos.2 hr) _
    have h := LocalChartMaps.Cycles.openPartialLocalHomologyIsoTo_comp
      (X := TopCat.of X) (Y := TopCat.of (Fin (n + 1) → ℝ)) (Z := TopCat.of (Fin (n + 1) → ℝ))
      (centeredChart (n + 1) f x) S x 0 0 hx hS0 (centeredChart_at_point (n + 1) f x) hSz (n + 1)
    rw [localIso_eq_id_of_det_pos (n + 1) S hS0 hSz _ hS hdet (n + 1)] at h
    refine Eq.trans ?_ (h.symm.trans (Category.comp_id _))
    exact congrArg Iso.hom (LocalChartMaps.Cycles.openPartialLocalHomologyIsoTo_congr
      (X := TopCat.of X) (Y := TopCat.of (Fin (n + 1) → ℝ))
      (OpenPartialHomeomorph.transHomeomorph_eq_trans _ _) x 0 _ _ _ _ (n + 1))
  have hτU : ∀ a, τ a ∈ g.source := fun a => (hτ a).1
  let x' : g.source := ⟨x, hxg⟩
  let τ' : C(Simplex (n + 1), g.source) := ⟨fun a => ⟨τ a, hτU a⟩, τ.continuous.subtype_mk _⟩
  let inc : C(g.source, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hinc : MapsTo inc ({x'}ᶜ : Set g.source) ({x}ᶜ : Set X) :=
    fun y hy h => hy (Subtype.ext h)
  have hτ' : inc.comp τ' = τ := rfl
  have hc' : (supportedComplex ℤ ({x'}ᶜ : Set g.source)).projection.f (n + 1) (generator τ') ∈
      (Relative.complex ℤ ({x'}ᶜ : Set g.source)).cycles (n + 1) := by
    refine (Subcomplex.projection_mem_cycles _).2 ?_
    have h1 : boundary ℤ n (generator τ) ∈ supportedIn ℤ ({x}ᶜ : Set X) n :=
      (Subcomplex.projection_mem_cycles _).1 hc
    have h2 : boundary ℤ n (generator τ') ∈ supportedIn ℤ (inc ⁻¹' ({x}ᶜ : Set X)) n := by
      refine supportedIn_preimage ℤ inc _root_.Topology.IsEmbedding.subtypeVal _ ?_
      rw [push_boundary, push_generator, hτ']
      exact h1
    exact supportedComplex_mono (show inc ⁻¹' ({x}ᶜ : Set X) ⊆ ({x'}ᶜ : Set g.source) from
      fun y hy h => hy (congrArg Subtype.val h)) _ h2
  set a := (relativeEquivChains (TopCat.of g.source) ({x'}ᶜ : Set g.source) (n + 1)).symm
    ((Relative.complex ℤ ({x'}ᶜ : Set g.source)).cycleClass _ hc') with ha
  have hexc : HomologicalComplex.homologyMap
        (LocalExcision.Cycles.localExcisionChainMap (TopCat.of X) g.source x hxg) (n + 1) a =
      (relativeEquivChains (TopCat.of X) ({x}ᶜ : Set X) (n + 1)).symm
        ((Relative.complex ℤ ({x}ᶜ : Set X)).cycleClass _ hc) := by
    apply (relativeEquivChains (TopCat.of X) ({x}ᶜ : Set X) (n + 1)).injective
    rw [LinearEquiv.apply_symm_apply]
    refine (relativeEquivChains_natural
      (X := TopCat.of g.source) (Y := TopCat.of X) (U := ({x'}ᶜ : Set g.source))
      (V := ({x}ᶜ : Set X)) (TopCat.ofHom inc) hinc (n + 1) a).trans ?_
    rw [ha, LinearEquiv.apply_symm_apply]
    obtain ⟨hz, h⟩ := relCycle_map (d := (n + 1)) inc hinc (generator τ') hc'
    refine h.symm.trans ?_
    refine congrArg ((Relative.complex ℤ ({x}ᶜ : Set X)).quotientMap (n + 1)) (Subtype.ext ?_)
    change (supportedComplex ℤ ({x}ᶜ : Set X)).projection.f (n + 1) (push ℤ inc (n + 1) (generator τ')) =
      (supportedComplex ℤ ({x}ᶜ : Set X)).projection.f (n + 1) (generator τ)
    rw [push_generator, hτ']
  have h0τ : (relativeEquivChains (TopCat.of (Fin (n + 1) → ℝ)) ({0}ᶜ : Set (Fin (n + 1) → ℝ)) (n + 1))
      ((LocalChartMaps.Cycles.openPartialLocalHomologyIsoTo
        (X := TopCat.of X) (Y := TopCat.of (Fin (n + 1) → ℝ)) g x 0 hxg hgx (n + 1)).hom
        ((relativeEquivChains (TopCat.of X) ({x}ᶜ : Set X) (n + 1)).symm
          ((Relative.complex ℤ ({x}ᶜ : Set X)).cycleClass _ hc))) = c0 := by
    rw [← hexc]
    have h := ConcreteCategory.congr_hom
      (LocalChartMaps.Cycles.openPartialLocalHomologyIsoTo_restriction
        (X := TopCat.of X) (Y := TopCat.of (Fin (n + 1) → ℝ)) g g.source (Subset.refl _) x 0 hxg hgx (n + 1)) a
    rw [ConcreteCategory.comp_apply] at h
    refine (congrArg _ h).trans ?_
    set ρ := LocalChartMaps.Cycles.openPartialRestrictionMap
      (X := TopCat.of X) (Y := TopCat.of (Fin (n + 1) → ℝ)) g g.source (Subset.refl _) with hρ
    have hρm : MapsTo ρ.hom ({x'}ᶜ : Set g.source) ({0}ᶜ : Set (Fin (n + 1) → ℝ)) := by
      intro y hy h
      refine hy (LocalChartMaps.Cycles.openPartialRestrictionMap_injective
        (X := TopCat.of X) (Y := TopCat.of (Fin (n + 1) → ℝ)) g g.source (Subset.refl _) ?_)
      exact h.trans hgx.symm
    refine (relativeEquivChains_natural
      (X := TopCat.of g.source) (Y := TopCat.of (Fin (n + 1) → ℝ)) (U := ({x'}ᶜ : Set g.source))
      (V := ({0}ᶜ : Set (Fin (n + 1) → ℝ))) ρ hρm (n + 1) a).trans ?_
    rw [ha, LinearEquiv.apply_symm_apply]
    obtain ⟨hz, h'⟩ := relCycle_map (d := (n + 1)) ρ.hom hρm (generator τ') hc'
    refine h'.symm.trans ?_
    refine congrArg ((Relative.complex ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ))).quotientMap (n + 1))
      (Subtype.ext ?_)
    change (supportedComplex ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ))).projection.f (n + 1)
        (push ℤ ρ.hom (n + 1) (generator τ')) =
      (supportedComplex ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ))).projection.f (n + 1) (generator τ₀)
    rw [push_generator]
    have e : ρ.hom.comp τ' = τ₀ := ContinuousMap.ext fun b => hgτ b
    rw [e]
  have h1 : (chartIso (n + 1) f x hx (n + 1)).hom
      ((relativeEquivChains (TopCat.of X) ({x}ᶜ : Set X) (n + 1)).symm
        ((Relative.complex ℤ ({x}ᶜ : Set X)).cycleClass _ hc)) =
      γ • (RealLocalHomology.Cycles.topIso (n + 1)).inv (1 : ℤ) := by
    rw [← hiso]
    apply (RealLocalHomology.Cycles.topIso (n + 1)).toLinearEquiv.injective
    rw [map_zsmul]
    have e1 : (RealLocalHomology.Cycles.topIso (n + 1)).toLinearEquiv
        ((RealLocalHomology.Cycles.topIso (n + 1)).inv (1 : ℤ)) = 1 :=
      (RealLocalHomology.Cycles.topIso (n + 1)).toLinearEquiv.apply_symm_apply 1
    rw [e1, smul_eq_mul, mul_one]
    change _ = Φ c0
    rw [← h0τ]
    exact (congrArg (RealLocalHomology.Cycles.topIso (n + 1)).toLinearEquiv
      (LinearEquiv.symm_apply_apply _ _)).symm
  have h2 : (relativeEquivChains (TopCat.of X) ({x}ᶜ : Set X) (n + 1)).symm
      ((Relative.complex ℤ ({x}ᶜ : Set X)).cycleClass _ hc) =
      γ • chartLocalClass (n + 1) f x hx := by
    apply (chartIso (n + 1) f x hx (n + 1)).toLinearEquiv.injective
    rw [map_zsmul]
    have e2 : (chartIso (n + 1) f x hx (n + 1)).toLinearEquiv (chartLocalClass (n + 1) f x hx) =
        (RealLocalHomology.Cycles.topIso (n + 1)).inv (1 : ℤ) :=
      (chartIso (n + 1) f x hx (n + 1)).toLinearEquiv.apply_symm_apply _
    rw [e2]
    exact h1
  have h3 := congrArg (relativeEquivChains (TopCat.of X) ({x}ᶜ : Set X) (n + 1)) h2
  rw [LinearEquiv.apply_symm_apply, map_zsmul] at h3
  rw [h3, smul_smul, hγ1, one_smul]

theorem exists_chain_of_charts {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    {A : Set M} (K : ManifoldCollar (TopCat.of M) A) (hA : IsClosed A) {n : ℕ} (hn : 1 ≤ n)
    [ChartedSpace (Fin (n + 1) → ℝ) (Aᶜ : Set M)]
    (f : (Aᶜ : Set M) → OpenPartialHomeomorph (Aᶜ : Set M) (Fin (n + 1) → ℝ))
    (hf : ∀ x, x ∈ (f x).source) (s : (Aᶜ : Set M) → ℤˣ)
    (hs : ∀ x, ∀ᶠ y in 𝓝 x, (fderiv ℝ ((f y).symm.trans (f x)) (f y y)).det ≠ 0 ∧
      (s y : ℤ) = s x * SignType.sign (fderiv ℝ ((f y).symm.trans (f x)) (f y y)).det) :
    ∃ c : Chains ℤ M (n + 1), IsFundamentalChain A n c ∧
      ∀ (x : (Aᶜ : Set M)) (r : ℝ), 0 < r → ∀ σ : C(Simplex (n + 1), M),
        (∀ a, ∃ h : σ a ∈ Aᶜ, (⟨σ a, h⟩ : (Aᶜ : Set M)) ∈ (f x).source ∧
          f x ⟨σ a, h⟩ = f x x + r • simplexCoord (n + 1) a) →
        c - (s x : ℤ) • generator σ ∈
          LinearMap.range (boundary ℤ (n + 1)) ⊔ supportedIn ℤ ({x.1}ᶜ : Set M) (n + 1) := by
  obtain ⟨γ, hγ, hsimp⟩ := exists_simplex_chartLocalClass hn
  let o : ∀ x : (Aᶜ : Set M), Relative.Homology ℤ ({x}ᶜ : Set (Aᶜ : Set M)) (n + 1) := fun x =>
    (s x : ℤ) • relativeEquivChains (TopCat.of (Aᶜ : Set M)) ({x}ᶜ : Set (Aᶜ : Set M)) (n + 1)
      (chartLocalClass (n + 1) (f x) x (hf x))
  have hss : ∀ x, (s x : ℤ) * (s x : ℤ) = 1 := fun x => by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have ho : CompatibleLocalClasses (n + 1) o := by
    intro x
    refine ⟨(f x).source ∩ {y | (fderiv ℝ ((f y).symm.trans (f x)) (f y y)).det ≠ 0 ∧
      (s y : ℤ) = s x * SignType.sign (fderiv ℝ ((f y).symm.trans (f x)) (f y y)).det},
      inter_mem ((f x).open_source.mem_nhds (hf x)) (hs x), fun C hCV hC => ?_⟩
    have hCs : C ⊆ (f x).source := hCV.trans inter_subset_left
    refine ⟨(s x : ℤ) • relativeEquivChains (TopCat.of (Aᶜ : Set M)) Cᶜ (n + 1)
      (ManifoldCompactSupport.Cycles.realChartCompactSupportClass (n + 1)
        (X := TopCat.of (Aᶜ : Set M)) (f x) C hC hCs), fun y hy => ?_⟩
    rw [map_zsmul, relativeEquivChains_toPoint (n + 1) C y hy,
      ManifoldCompactSupport.Cycles.realChartCompactSupportClass_atPoint,
      ← chartLocalClass_eq_coordinate (n + 1) (f x) y (hCs hy)]
    obtain ⟨hdet, hsy⟩ := (hCV hy).2
    set e : ℤ := ((SignType.sign (fderiv ℝ ((f y).symm.trans (f x)) (f y y)).det : SignType) : ℤ)
      with he
    have hee : e * e = 1 := by
      have h := hss y
      rw [hsy] at h
      linear_combination h - e * e * hss x
    have hcl : chartLocalClass (n + 1) (f y) y (hf y) =
        e • chartLocalClass (n + 1) (f x) y (hCs hy) := by
      apply (chartCoordinate (n + 1) (f x) y (hCs hy)).injective
      rw [map_zsmul, chartCoordinate_class, smul_eq_mul, mul_one,
        chartCoordinate_transition (n + 1) (f y) (f x) y (hf y) (hCs hy) hdet,
        chartCoordinate_class, mul_one]
    have hcoef : (s y : ℤ) * e = s x := by
      rw [hsy, mul_assoc, hee, mul_one]
    change _ = (s y : ℤ) • relativeEquivChains (TopCat.of (Aᶜ : Set M))
      ({y}ᶜ : Set (Aᶜ : Set M)) (n + 1) (chartLocalClass (n + 1) (f y) y (hf y))
    rw [hcl, map_zsmul, smul_smul, hcoef]
  have hgen : ∀ x : (Aᶜ : Set M), ∃ e : Relative.Homology ℤ ({x}ᶜ : Set (Aᶜ : Set M)) (n + 1)
      ≃ₗ[ℤ] ℤ, e (o x) = 1 := by
    intro x
    refine ⟨((relativeEquivChains (TopCat.of (Aᶜ : Set M)) ({x}ᶜ : Set (Aᶜ : Set M))
      (n + 1)).symm.trans (chartCoordinate (n + 1) (f x) x (hf x))).trans
      (LinearEquiv.smulOfUnit (s x)), ?_⟩
    change (s x) • chartCoordinate (n + 1) (f x) x (hf x)
      ((relativeEquivChains (TopCat.of (Aᶜ : Set M)) ({x}ᶜ : Set (Aᶜ : Set M)) (n + 1)).symm
        (o x)) = 1
    rw [map_zsmul, LinearEquiv.symm_apply_apply, map_zsmul, chartCoordinate_class, Units.smul_def,
      smul_eq_mul, smul_eq_mul, mul_one, hss]
  obtain ⟨D, hD⟩ := K.exists_collaredFundamentalCycle_of_compatible hA n o ho hgen
  have hbd : boundary ℤ n D.chain ∈ supportedIn ℤ A n := by
    rw [D.edge_eq]
    exact push_supportedIn ℤ (Chains.inclusion A) (fun a _ => a.2) n (mem_supportedIn_univ _)
  have hfund : IsFundamentalChain A n (γ • (show Chains ℤ M (n + 1) from D.chain)) := by
    refine ⟨?_, fun x hx => ?_⟩
    · rw [map_zsmul]
      exact Submodule.smul_mem _ _ hbd
    · have h : IsLocalGenerator (n + 1) x (show Chains ℤ M (n + 1) from D.chain) := by
        obtain ⟨e, he⟩ := D.localOrientation x hx
        exact ⟨(Subcomplex.projection_mem_cycles _).2
          (ManifoldCollar.integralRelativeChainClass_cycle D.chain D.edge D.edge_eq x hx), e, he⟩
      exact isLocalGenerator_units_smul (Units.mkOfMulEqOne γ γ hγ) h
  refine ⟨γ • (show Chains ℤ M (n + 1) from D.chain), hfund, fun x r hr σ hσ => ?_⟩
  · have hσA : ∀ a, σ a ∈ Aᶜ := fun a => (hσ a).1
    let τ : C(Simplex (n + 1), (Aᶜ : Set M)) :=
      ⟨fun a => ⟨σ a, hσA a⟩, σ.continuous.subtype_mk _⟩
    have hτ : ∀ a, τ a ∈ (f x).source ∧ f x (τ a) = f x x + r • simplexCoord (n + 1) a :=
      fun a => (hσ a).2
    let inc : C((Aᶜ : Set M), M) := ⟨Subtype.val, continuous_subtype_val⟩
    have hinc : MapsTo inc ({x}ᶜ : Set (Aᶜ : Set M)) ({x.1}ᶜ : Set M) :=
      fun y hy h => hy (Subtype.ext h)
    have hface : ∀ (i : Fin (n + 2)) (b : Simplex n), τ (facet i b) ≠ x := by
      intro i b h
      have h' := (hτ (facet i b)).2
      rw [h, left_eq_add, smul_eq_zero] at h'
      exact simplexCoord_ne_zero_of_mem_boundary (SimplexBoundary.facet_mem_boundary i b)
        (h'.resolve_left hr.ne')
    have hτc : (supportedComplex ℤ ({x}ᶜ : Set (Aᶜ : Set M))).projection.f (n + 1)
        (generator τ) ∈ (Relative.complex ℤ ({x}ᶜ : Set (Aᶜ : Set M))).cycles (n + 1) := by
      refine (Subcomplex.projection_mem_cycles _).2 ?_
      change boundary ℤ n (generator τ) ∈ supportedIn ℤ ({x}ᶜ : Set (Aᶜ : Set M)) n
      rw [boundary_generator]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      refine (Finsupp.single_mem_supported ℤ _ ?_)
      intro b
      exact hface i b
    have hclass := hD x.1 x.2
    have ho' : o x = (s x : ℤ) • γ •
        (Relative.complex ℤ ({x}ᶜ : Set (Aᶜ : Set M))).cycleClass _ hτc := by
      change (s x : ℤ) • _ = _
      rw [hsimp _ (f x) x (hf x) r hr τ hτ hτc]
    have hσc : (supportedComplex ℤ ({x.1}ᶜ : Set M)).projection.f (n + 1) (generator σ) ∈
        (Relative.complex ℤ ({x.1}ᶜ : Set M)).cycles (n + 1) := by
      obtain ⟨hz, -⟩ := relCycle_map (d := n + 1) inc hinc (generator τ) hτc
      have e : push ℤ inc (n + 1) (generator τ) = generator σ := push_generator ℤ inc τ
      rwa [e] at hz
    have hpush : ManifoldCollar.pushedClass (W := TopCat.of M) (A := A) n x.1 x.2 (o x) =
        ((s x : ℤ) * γ) • (Relative.complex ℤ ({x.1}ᶜ : Set M)).cycleClass _ hσc := by
      change Novikov.LefschetzDuality.mapClass (d := n + 1) inc hinc (o x) = _
      rw [ho', smul_smul, map_zsmul]
      obtain ⟨hz, h⟩ := relCycle_map (d := n + 1) inc hinc (generator τ) hτc
      refine congrArg _ (h.symm.trans ?_)
      refine congrArg ((Relative.complex ℤ ({x.1}ᶜ : Set M)).quotientMap (n + 1))
        (Subtype.ext ?_)
      change (supportedComplex ℤ ({x.1}ᶜ : Set M)).projection.f (n + 1)
          (push ℤ inc (n + 1) (generator τ)) =
        (supportedComplex ℤ ({x.1}ᶜ : Set M)).projection.f (n + 1) (generator σ)
      rw [push_generator]
      rfl
    rw [hpush] at hclass
    set c : Chains ℤ M (n + 1) := D.chain with hc
    have hcc : (supportedComplex ℤ ({x.1}ᶜ : Set M)).projection.f (n + 1) c ∈
        (Relative.complex ℤ ({x.1}ᶜ : Set M)).cycles (n + 1) :=
      (Subcomplex.projection_mem_cycles _).2
        (supportedComplex_mono (subset_compl_singleton_iff.2 x.2) _ hbd)
    have hL : (supportedComplex ℤ ({x.1}ᶜ : Set M)).projection.f (n + 1)
          (γ • c - (s x : ℤ) • generator σ) =
        γ • (supportedComplex ℤ ({x.1}ᶜ : Set M)).projection.f (n + 1) c -
          (s x : ℤ) • (supportedComplex ℤ ({x.1}ᶜ : Set M)).projection.f (n + 1)
            (generator σ) :=
      (map_sub _ (γ • c) ((s x : ℤ) • generator σ)).trans
        (congrArg₂ (· - ·) (map_zsmul _ γ c) (map_zsmul _ (s x : ℤ) (generator σ)))
    have hmem : (supportedComplex ℤ ({x.1}ᶜ : Set M)).projection.f (n + 1)
          (γ • c - (s x : ℤ) • generator σ) ∈
        (Relative.complex ℤ ({x.1}ᶜ : Set M)).cycles (n + 1) := by
      refine Eq.mpr (congrArg (· ∈ (Relative.complex ℤ ({x.1}ᶜ : Set M)).cycles (n + 1)) hL) ?_
      exact sub_mem (zsmul_mem hcc _) (zsmul_mem hσc _)
    have hzero : (Relative.complex ℤ ({x.1}ᶜ : Set M)).cycleClass _ hmem = 0 := by
      have h1 : (Relative.complex ℤ ({x.1}ᶜ : Set M)).cycleClass _ hcc =
          ((s x : ℤ) * γ) • (Relative.complex ℤ ({x.1}ᶜ : Set M)).cycleClass _ hσc := hclass
      have h2 : (Relative.complex ℤ ({x.1}ᶜ : Set M)).cycleClass _ hmem =
          γ • (Relative.complex ℤ ({x.1}ᶜ : Set M)).cycleClass _ hcc -
            (s x : ℤ) • (Relative.complex ℤ ({x.1}ᶜ : Set M)).cycleClass _ hσc := by
        change (Relative.complex ℤ ({x.1}ᶜ : Set M)).quotientMap (n + 1) ⟨_, hmem⟩ =
          γ • (Relative.complex ℤ ({x.1}ᶜ : Set M)).quotientMap (n + 1) ⟨_, hcc⟩ -
            (s x : ℤ) • (Relative.complex ℤ ({x.1}ᶜ : Set M)).quotientMap (n + 1) ⟨_, hσc⟩
        rw [← map_zsmul, ← map_zsmul, ← map_sub]
        exact congrArg _ (Subtype.ext hL)
      rw [h2, h1, smul_smul, mul_left_comm, hγ, mul_one, sub_self]
    have h3 := (Complex.cycleClass_eq_zero_iff _ _).1 hzero
    obtain ⟨w, hw⟩ := (Subcomplex.projection_mem_boundaries _).1 h3
    refine Submodule.mem_sup.2 ⟨boundary ℤ (n + 1) w, ⟨w, rfl⟩, _, hw, ?_⟩
    exact add_sub_cancel _ _

end Novikov.WallSurgery.Even
