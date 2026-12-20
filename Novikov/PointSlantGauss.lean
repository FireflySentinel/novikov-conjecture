module

public import Novikov.PointSlant
public import Novikov.PointSignatureNonzero
public import Novikov.SignatureSlantAssembly
public import Novikov.TransverseAdSimplexQuasiIso

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite OAI.Topology.SingularHomology
  OAI.Topology.SingularHomology.Chains Set
open scoped Simplicial Classical Manifold ContDiff

namespace Novikov

open RationalStableSemiSimplicialData ThomSpace PontryaginDef

attribute [local instance] ClosedOrientedManifold.charts

theorem singularAct_slantFront_self {X : Type} [TopologicalSpace X] (m : ℕ) (h : m ≤ m)
    (τ : C(OAI.Topology.SingularHomology.Simplex m, X)) : singularAct (slantFront h) τ = τ := by
  have e : slantFront h = 𝟙 ⦋m⦌ₛ := rfl
  rw [e]
  exact ContinuousMap.ext fun x => congrArg τ (simplexFace_id x)

theorem augmentationZero_slantN_point {Z : Type} [TopologicalSpace Z] (m : ℕ)
    (l : C(OAI.Topology.SingularHomology.Simplex m, Z) → ℚ) (h : 0+m = m)
    (z : (singularChains (Z × PUnit)).X m) :
    augmentationZero PUnit (slantN m l PUnit m 0 h z) =
      ULift.up.{1} (Finsupp.linearCombination ℚ l (Chains.push ℚ
        (⟨Prod.fst, continuous_fst⟩ : C(Z × PUnit, Z)) m (singularChainsEquiv (Z × PUnit) m z))) := by
  let R : (singularChains (Z × PUnit)).X m ⟶ ModuleCat.of ℚ (ULift.{1} ℚ) :=
    ModuleCat.ofHom (ULift.moduleEquiv.{0, 0, 1}.symm.toLinearMap.comp
      ((Finsupp.linearCombination ℚ l).comp
        ((Chains.push ℚ (⟨Prod.fst, continuous_fst⟩ : C(Z × PUnit, Z)) m).comp
          (singularChainsEquiv (Z × PUnit) m).toLinearMap)))
  have e : slantN m l PUnit m 0 h ≫ augmentationZero PUnit = R := by
    refine singularChains_hom_ext fun τ => ?_
    change augmentationZero PUnit (slantN m l PUnit m 0 h (singularBasis m τ)) =
      ULift.up.{1} (Finsupp.linearCombination ℚ l (Chains.push ℚ
        (⟨Prod.fst, continuous_fst⟩ : C(Z × PUnit, Z)) m
        (singularChainsEquiv (Z × PUnit) m (singularBasis m τ))))
    rw [slantN_basis, map_smul, augmentationZero_basis, singularChainsEquiv_basis, push_generator,
      singularAct_slantFront_self]
    unfold Chains.generator
    rw [Finsupp.linearCombination_single, one_smul]
    exact congrArg ULift.up.{1} (mul_one _)
  exact ConcreteCategory.congr_hom e z

theorem augmentationZero_slantF_point {Z : Type} [TopologicalSpace Z] (m : ℕ)
    (l : C(OAI.Topology.SingularHomology.Simplex m, Z) → ℚ)
    (y : (shiftedSingular 0 (Z × PUnit)).X ((m:ℤ) - 0)) :
    augmentationZero PUnit ((shiftedIso 0 PUnit 0 (((m:ℤ) - 0) - m) (zero_index m 0)).hom
      (slantF m l 0 PUnit ((m:ℤ) - 0) y)) =
      ULift.up.{1} (Finsupp.linearCombination ℚ l (Chains.push ℚ
        (⟨Prod.fst, continuous_fst⟩ : C(Z × PUnit, Z)) m
        (singularShiftedEquiv 0 (Z × PUnit) m ((m:ℤ) - 0) rfl y))) := by
  have key (n : ℕ) (h : 0+m = n) (hn : (n:ℤ) - 0 = (m:ℤ) - 0) :
      augmentationZero PUnit (slantN m l PUnit n 0 h
          ((shiftedIso 0 (Z × PUnit) n ((m:ℤ) - 0) hn).hom y)) =
        ULift.up.{1} (Finsupp.linearCombination ℚ l (Chains.push ℚ
          (⟨Prod.fst, continuous_fst⟩ : C(Z × PUnit, Z)) m
          (singularShiftedEquiv 0 (Z × PUnit) m ((m:ℤ) - 0) rfl y))) := by
    obtain rfl : m = n := by omega
    exact augmentationZero_slantN_point m l h _
  have hn : (((0+m : ℕ)) : ℤ) - 0 = (m:ℤ) - 0 := by push_cast; ring
  have e : slantF m l 0 PUnit ((m:ℤ) - 0) =
      slantAt m l 0 PUnit ((m:ℤ) - 0) 0 (zero_index m 0) := slantF_eq ..
  rw [e]
  change augmentationZero PUnit
    (((shiftedIso 0 PUnit 0 (((m:ℤ) - 0) - m) (zero_index m 0)).inv ≫
      (shiftedIso 0 PUnit 0 (((m:ℤ) - 0) - m) (zero_index m 0)).hom)
      (slantN m l PUnit (0+m) 0 rfl ((shiftedIso 0 (Z × PUnit) (0+m) ((m:ℤ) - 0) hn).hom y))) = _
  rw [Iso.inv_hom_id]
  exact key (0+m) rfl hn

theorem borelSlicePoint_homologyπ {Z : Type} [TopologicalSpace Z] (m : ℕ)
    (l : C(OAI.Topology.SingularHomology.Simplex m, Z) → ℚ)
    (hl : ∀ s : C(OAI.Topology.SingularHomology.Simplex (m+1), Z),
      ∑ i ∈ Finset.range (m+2), (-1:ℚ)^i * l (singularAct (skipFace m i) s) = 0)
    (w : (shiftedSingular 0 (Z × PUnit)).cycles ((m:ℤ) - 0)) :
    homologyMap (borelSlicePoint 0 m l hl) ((m:ℤ) - 0)
        ((shiftedSingular 0 (Z × PUnit)).homologyπ ((m:ℤ) - 0) w) =
      Finsupp.linearCombination ℚ l (Chains.push ℚ (⟨Prod.fst, continuous_fst⟩ : C(Z × PUnit, Z)) m
          (singularShiftedEquiv 0 (Z × PUnit) m ((m:ℤ) - 0) rfl
            ((shiftedSingular 0 (Z × PUnit)).iCycles ((m:ℤ) - 0) w))) •
        (singleObjHomologySelfIso (ComplexShape.down ℤ) ((m:ℤ) - (0:ℤ))
          (ModuleCat.of ℚ (ULift.{1} ℚ))).inv (ULift.up.{1} (1:ℚ)) := by
  let A : ModuleCat.{1} ℚ := ModuleCat.of ℚ (ULift.{1} ℚ)
  let E := singleObjHomologySelfIso (ComplexShape.down ℤ) ((m:ℤ) - (0:ℤ)) A
  let P := borelSlicePoint 0 m l hl
  apply (ConcreteCategory.bijective_of_isIso E.hom).1
  have hE (a : A) : E.hom (E.inv a) = a := ConcreteCategory.congr_hom E.inv_hom_id a
  refine Eq.trans ?_ ((map_smul E.hom.hom _ _).trans (congrArg _ (hE _))).symm
  have e₁ : homologyMap P ((m:ℤ) - 0)
        ((shiftedSingular 0 (Z × PUnit)).homologyπ ((m:ℤ) - 0) w) =
      (slantTarget m 0).homologyπ ((m:ℤ) - 0) (cyclesMap P ((m:ℤ) - 0) w) :=
    ConcreteCategory.congr_hom (homologyπ_naturality P ((m:ℤ) - 0)) w
  have e₂ : E.hom ((slantTarget m 0).homologyπ ((m:ℤ) - 0) (cyclesMap P ((m:ℤ) - 0) w)) =
      (singleObjXSelf (ComplexShape.down ℤ) ((m:ℤ) - (0:ℤ)) A).hom
        ((slantTarget m 0).iCycles ((m:ℤ) - 0) (cyclesMap P ((m:ℤ) - 0) w)) := by
    have h := homologyπ_singleObjHomologySelfIso_hom (ComplexShape.down ℤ) ((m:ℤ) - (0:ℤ)) A
    rw [singleObjCyclesSelfIso_hom] at h
    exact ConcreteCategory.congr_hom h _
  have e₃ : (slantTarget m 0).iCycles ((m:ℤ) - 0) (cyclesMap P ((m:ℤ) - 0) w) =
      P.f ((m:ℤ) - 0) ((shiftedSingular 0 (Z × PUnit)).iCycles ((m:ℤ) - 0) w) :=
    ConcreteCategory.congr_hom (cyclesMap_i P ((m:ℤ) - 0)) w
  have e₄ (y : (shiftedSingular 0 (Z × PUnit)).X ((m:ℤ) - 0)) :
      (singleObjXSelf (ComplexShape.down ℤ) ((m:ℤ) - (0:ℤ)) A).hom (P.f ((m:ℤ) - 0) y) =
        augmentationZero PUnit ((shiftedIso 0 PUnit 0 (((m:ℤ) - 0) - m) (zero_index m 0)).hom
          (slantF m l 0 PUnit ((m:ℤ) - 0) y)) := by
    have h : (slantAugmentation m 0 PUnit).f ((m:ℤ) - 0) ≫
          (singleObjXSelf (ComplexShape.down ℤ) ((m:ℤ) - (0:ℤ)) A).hom =
        (shiftedIso 0 PUnit 0 (((m:ℤ) - 0) - m) (zero_index m 0)).hom ≫ augmentationZero PUnit := by
      refine (congrArg (· ≫ (singleObjXSelf (ComplexShape.down ℤ) ((m:ℤ) - (0:ℤ)) A).hom)
        (mkHomToSingle_f _ _)).trans ?_
      exact ((Iso.comp_inv_eq _).mp rfl).symm
    exact ConcreteCategory.congr_hom h (slantF m l 0 PUnit ((m:ℤ) - 0) y)
  refine (congrArg E.hom e₁).trans (e₂.trans ((congrArg _ e₃).trans ((e₄ _).trans ?_)))
  refine (augmentationZero_slantF_point m l _).trans ?_
  exact congrArg ULift.up.{1} (mul_one _).symm

theorem singularShiftedEquiv_iCycles_mem (X : Type) [TopologicalSpace X] (n : ℕ) (j : ℤ)
    (h : (n:ℤ) - 0 = j) (w : (shiftedSingular 0 X).cycles j) :
    singularShiftedEquiv 0 X n j h ((shiftedSingular 0 X).iCycles j w) ∈
      (singularComplex ℚ X).cycles n := by
  cases n with
  | zero => exact trivial
  | succ n =>
    refine (OAI.Topology.SingularHomology.Complex.mem_cycles_succ ..).mpr ?_
    have hn : (n:ℤ) - 0 = j - 1 := by push_cast at h; omega
    have c₀ : (shiftedSingular 0 X).d j (j-1) ((shiftedSingular 0 X).iCycles j w) = 0 :=
      ConcreteCategory.congr_hom ((shiftedSingular 0 X).iCycles_d j (j-1)) w
    have e₁ := singularShiftedEquiv_d 0 X n j (j-1) h hn ((shiftedSingular 0 X).iCycles j w)
    exact e₁.symm.trans ((congrArg (singularShiftedEquiv 0 X n _ hn) c₀).trans (map_zero _))

theorem span_shiftedClasses_eq_top {Z : Type} [TopologicalSpace Z] {ι : Type} [Fintype ι]
    (n : ℕ) (d : ℤ) (hd : (n:ℤ) - 0 = d) (hd1 : ((n+1 : ℕ):ℤ) - 0 = d+1)
    (u : ι → rationalHomology (TopCat.of Z) n) (hu : Submodule.span ℚ (range u) = ⊤)
    (w : ι → (shiftedSingular 0 (Z × PUnit)).cycles d) (t : ℚ) (ht : t ≠ 0)
    (c : ι → Chains ℚ (Z × PUnit) n)
    (hc : ∀ I, c I ∈ (singularComplex ℚ (Z × PUnit)).cycles n)
    (hw : ∀ I, singularShiftedEquiv 0 (Z × PUnit) n d hd
      ((shiftedSingular 0 (Z × PUnit)).iCycles d (w I)) = c I)
    (hcl : ∀ I, (singularComplex ℚ (Z × PUnit)).cycleClass (c I) (hc I) =
      t • rationalOAIEquiv (TopCat.of (Z × PUnit)) n (rationalHomologyMap
        (TopCat.ofHom ((ContinuousMap.id Z).prodMk (ContinuousMap.const Z PUnit.unit)) :
          TopCat.of Z ⟶ TopCat.of (Z × PUnit)) n (u I))) :
    Submodule.span ℚ (range fun I =>
      (shiftedSingular 0 (Z × PUnit)).homologyπ d (w I)) = ⊤ := by
  let K := shiftedSingular 0 (Z × PUnit)
  let C := singularComplex ℚ (Z × PUnit)
  let ιZ : TopCat.of Z ⟶ TopCat.of (Z × PUnit) :=
    TopCat.ofHom ((ContinuousMap.id Z).prodMk (ContinuousMap.const Z PUnit.unit))
  let pr : TopCat.of (Z × PUnit) ⟶ TopCat.of Z := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩
  have hsec : pr ≫ ιZ = 𝟙 _ := rfl
  refine eq_top_iff.mpr fun v _ => ?_
  obtain ⟨v, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ d)).mp inferInstance v
  let e := singularShiftedEquiv 0 (Z × PUnit) n d hd (K.iCycles d v)
  have he : e ∈ C.cycles n := singularShiftedEquiv_iCycles_mem _ n d hd v
  let y := (rationalOAIEquiv (TopCat.of (Z × PUnit)) n).symm (C.cycleClass e he)
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp
    (show rationalHomologyMap pr n y ∈ Submodule.span ℚ (range u) from hu ▸ Submodule.mem_top)
  have hy : rationalHomologyMap ιZ n (rationalHomologyMap pr n y) = y := by
    change ((rationalHomologyMap ιZ n).comp (rationalHomologyMap pr n)) y = y
    rw [← rationalHomologyMap_comp, hsec, rationalHomologyMap_id]
    rfl
  have hcls : C.cycleClass e he = ∑ I, (a I * t⁻¹) • C.cycleClass (c I) (hc I) := by
    have h₁ : C.cycleClass e he = rationalOAIEquiv (TopCat.of (Z × PUnit)) n
        (rationalHomologyMap ιZ n (∑ I, a I • u I)) := by
      rw [ha, hy]
      exact (LinearEquiv.apply_symm_apply _ _).symm
    rw [h₁, map_sum, map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [map_smul, map_smul, hcl, smul_smul, mul_assoc, inv_mul_cancel₀ ht, mul_one]
  have hsum : (∑ I, (a I * t⁻¹) • c I) ∈ C.cycles n :=
    Submodule.sum_mem _ fun I _ => Submodule.smul_mem _ _ (hc I)
  have hcl' : C.cycleClass _ hsum = ∑ I, (a I * t⁻¹) • C.cycleClass (c I) (hc I) := by
    have h : (⟨_, hsum⟩ : C.cycles n) = ∑ I, (a I * t⁻¹) • ⟨c I, hc I⟩ := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      rfl
    change C.quotientMap n ⟨_, hsum⟩ = _
    rw [h, map_sum]
    exact Finset.sum_congr rfl fun I _ => map_smul _ _ _
  have hb : e - ∑ I, (a I * t⁻¹) • c I ∈ C.boundaries n := by
    refine (OAI.Topology.SingularHomology.Complex.cycleClass_eq_zero_iff _ (sub_mem he hsum)).mp ?_
    refine (map_sub (C.quotientMap n) ⟨_, he⟩ ⟨_, hsum⟩).trans (sub_eq_zero.mpr ?_)
    exact hcls.trans hcl'.symm
  obtain ⟨b, hb⟩ := hb
  let b' : Chains ℚ (Z × PUnit) (n+1) := b
  have hv : K.homologyπ d v = ∑ I, (a I * t⁻¹) • K.homologyπ d (w I) := by
    refine sub_eq_zero.mp ?_
    have h : K.homologyπ d v - ∑ I, (a I * t⁻¹) • K.homologyπ d (w I) =
        K.homologyπ d (v - ∑ I, (a I * t⁻¹) • w I) := by
      rw [map_sub, map_sum]
      exact congrArg _ (Finset.sum_congr rfl fun I _ => (map_smul _ _ _).symm)
    rw [h]
    refine (homologyClass_eq_zero_iff d _).mpr
      ⟨(singularShiftedEquiv 0 (Z × PUnit) (n+1) (d+1) hd1).symm b', ?_⟩
    apply (singularShiftedEquiv 0 (Z × PUnit) n d hd).injective
    refine (singularShiftedEquiv_d 0 (Z × PUnit) n _ _ hd1 hd _).trans ?_
    refine (congrArg (Chains.boundary ℚ n) (LinearEquiv.apply_symm_apply _ b')).trans ?_
    refine Eq.trans (show Chains.boundary ℚ n b' = e - ∑ I, (a I * t⁻¹) • c I from hb)
      (Eq.symm ?_)
    rw [map_sub, map_sum, map_sub, map_sum]
    refine congrArg (e - ·) (Finset.sum_congr rfl fun I _ => ?_)
    rw [map_smul, map_smul, hw]
  rw [hv]
  exact Submodule.sum_mem _ fun I _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨I, rfl⟩)

theorem exists_pointSlant_of_gaussData (H : Type) [Group H]
    (hreg : ∀ K : (Orbit.TrivialOrbits H).FullSubcategory,
      QuasiIso (algebraicTransportRegularAugmentation (G:=H) (S:=H ⧸ K.obj.subgroup)
        strictProjectiveAdTransport))
    {q r : ℕ} (F : FiberClass r) (i d : ℕ) (hq : q = r+2+d)
    (N : Nat.Partition i → ClosedOrientedManifold.{0} (4*i))
    (hL : ∀ I, ∀ L : rationalCohomology (N I).space (4*i),
      IsSmoothHirzebruchLClass (N I) i L → L (N I).rationalFundamentalClass = 1)
    (γ : ∀ I, C((N I).space, OrientedPlane q (r+2)))
    (hγ : ∀ I, IsSmoothHirzebruchLClass (N I) i (rationalCohomologyMap
      (TopCat.ofHom (γ I) : (N I).space ⟶ TopCat.of (OrientedPlane q (r+2))) (4*i)
      (planeHirzebruchClass hq i)))
    (hspan : Submodule.span ℚ (range fun I => rationalHomologyMap
      (TopCat.ofHom (γ I) : (N I).space ⟶ TopCat.of (OrientedPlane q (r+2))) (4*i)
      (N I).rationalFundamentalClass) = ⊤)
    (x : Nat.Partition i → (transverseAdChains q (r+2) PUnit).homology (((4*i : ℕ):ℤ) - 0))
    (w : Nat.Partition i →
      (shiftedSingular 0 (OrientedPlane q (r+2) × PUnit)).cycles (((4*i : ℕ):ℤ) - 0))
    (t : ℚ) (ht : t ≠ 0)
    (c : Nat.Partition i → Chains ℚ (OrientedPlane q (r+2) × PUnit) (4*i))
    (hc : ∀ I, c I ∈ (singularComplex ℚ (OrientedPlane q (r+2) × PUnit)).cycles (4*i))
    (hw : ∀ I, singularShiftedEquiv 0 (OrientedPlane q (r+2) × PUnit) (4*i) (((4*i : ℕ):ℤ) - 0) rfl
      ((shiftedSingular 0 (OrientedPlane q (r+2) × PUnit)).iCycles (((4*i : ℕ):ℤ) - 0) (w I)) = c I)
    (hcl : ∀ I, (singularComplex ℚ (OrientedPlane q (r+2) × PUnit)).cycleClass (c I) (hc I) =
      t • rationalOAIEquiv (TopCat.of (OrientedPlane q (r+2) × PUnit)) (4*i) (rationalHomologyMap
        (TopCat.ofHom ((γ I).prodMk (ContinuousMap.const (N I).space PUnit.unit)) :
          (N I).space ⟶ TopCat.of (OrientedPlane q (r+2) × PUnit)) (4*i)
        (N I).rationalFundamentalClass))
    (hthom : ∀ I, homologyMap (ThomSpace.thomChain F) (((4*i : ℕ):ℤ) - 0)
        ((shiftedSingular 0 (OrientedPlane q (r+2) × PUnit)).homologyπ (((4*i : ℕ):ℤ) - 0) (w I)) =
      homologyMap (shiftedSetChainMap (transverseAdSimplexMap q (r+2) PUnit)
        ((r+2 : ℕ):ℤ) ≫ ThomSpace.thomProjection) (((4*i : ℕ):ℤ) - 0) (x I))
    (σ : (canonicalProjectiveStableChains (singleObjAdjointData (MonoidAlgebra ℂ H))).homology
      (((4*i : ℕ):ℤ) - 0)) (hσ : σ ≠ 0)
    (hx : ∀ I, homologyMap (shiftedSetChainMap
        (TransverseAdSimplex.levelMap q (r+2) (pointClassifyingPoint H)) ((r+2 : ℕ):ℤ) ≫
      transverseAdTotalComparison H q (r+2) ≫
        (terminalAlgebraicTransportSpectrumIso strictProjectiveAdTransport H).hom)
        (((4*i : ℕ):ℤ) - 0) (x I) = σ) :
    ∃ μ : algebraicTransportProjectiveChains H H ⟶ slantTarget (4*i) 0,
      ∀ (z : (transverseAdChains q (r+2) PUnit).homology (((4*i : ℕ):ℤ) - 0))
        (v : (shiftedSingular 0 (OrientedPlane q (r+2) × PUnit)).homology (((4*i : ℕ):ℤ) - 0)),
        homologyMap (ThomSpace.thomChain F) (((4*i : ℕ):ℤ) - 0) v =
          homologyMap (shiftedSetChainMap (transverseAdSimplexMap q (r+2) PUnit)
            ((r+2 : ℕ):ℤ) ≫ ThomSpace.thomProjection) (((4*i : ℕ):ℤ) - 0) z →
        homologyMap (transverseAdPointComparison H q (r+2) ≫ μ) (((4*i : ℕ):ℤ) - 0) z =
          homologyMap (borelSlicePoint 0 (4*i)
            (slantCochain (OrientedPlane q (r+2)) (4*i) (planeHirzebruchClass hq i))
            (slantCochain_cocycle (OrientedPlane q (r+2)) (4*i) (planeHirzebruchClass hq i)))
            (((4*i : ℕ):ℤ) - 0) v := by
  have : Nonempty (Nat.Partition i) := ⟨Nat.Partition.indiscrete i⟩
  obtain ⟨e, he, hxe⟩ := exists_transversePointClass H q (r+2) hreg _ x σ hσ hx
  refine exists_pointComparisonSlant H F (4*i)
    (slantCochain (OrientedPlane q (r+2)) (4*i) (planeHirzebruchClass hq i))
    (slantCochain_cocycle (OrientedPlane q (r+2)) (4*i) (planeHirzebruchClass hq i))
    (quasiIso_transverseAdSimplexMap_point q (r+2)) x
    (fun I => (shiftedSingular 0 (OrientedPlane q (r+2) × PUnit)).homologyπ
      (((4*i : ℕ):ℤ) - 0) (w I)) hthom ?_ t (t⁻¹ • e)
    (smul_ne_zero (inv_ne_zero ht) he) (fun I => ?_)
    ((singleObjHomologySelfIso (ComplexShape.down ℤ) (((4*i : ℕ):ℤ) - (0:ℤ))
      (ModuleCat.of ℚ (ULift.{1} ℚ))).inv (ULift.up.{1} (1:ℚ))) (fun I => ?_)
  · have hd1 : (((4*i+1 : ℕ)) : ℤ) - 0 = (((4*i : ℕ):ℤ) - 0) + 1 := by push_cast; ring
    refine span_shiftedClasses_eq_top (4*i) _ rfl hd1 _ hspan w t ht c hc hw
      fun I => (hcl I).trans (congrArg (fun y => t • rationalOAIEquiv _ (4*i) y) ?_)
    refine Eq.trans ?_ (LinearMap.comp_apply _ _ _)
    rw [← rationalHomologyMap_comp]
    rfl
  · rw [hxe, one_smul, smul_smul, mul_inv_cancel₀ ht, one_smul]
  · rw [borelSlicePoint_homologyπ]
    refine congrArg (· • _) ?_
    rw [hw]
    let B := OrientedPlane q (r+2)
    let pr : TopCat.of (B × PUnit) ⟶ TopCat.of B := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩
    let g : (N I).space ⟶ TopCat.of (B × PUnit) :=
      TopCat.ofHom ((γ I).prodMk (ContinuousMap.const (N I).space PUnit.unit))
    let L := planeHirzebruchClass hq i
    have hp : Chains.push ℚ (⟨Prod.fst, continuous_fst⟩ : C(B × PUnit, B)) (4*i) (c I) ∈
        (singularComplex ℚ B).cycles (4*i) :=
      (inducedMap ℚ (⟨Prod.fst, continuous_fst⟩ : C(B × PUnit, B))).maps_cycles (hc I)
    have h₁ := rationalCohomologyClass_eval_oai (TopCat.of B) (4*i)
      (rationalCohomologyRepresentative (TopCat.of B) (4*i) L) _ hp
    rw [rationalCohomologyClass_representative] at h₁
    refine h₁.symm.trans ?_
    have h₂ : (singularComplex ℚ B).cycleClass _ hp =
        rationalOAIEquiv (TopCat.of B) (4*i) (rationalHomologyMap pr (4*i)
          (t • rationalHomologyMap g (4*i) (N I).rationalFundamentalClass)) := by
      refine ((inducedMap ℚ (⟨Prod.fst, continuous_fst⟩ :
        C(B × PUnit, B))).homologyMap_cycleClass (hc I)).symm.trans ?_
      rw [map_smul, map_smul, rationalOAIEquiv_natural pr, hcl I, map_smul]
      rfl
    have h₃ : rationalHomologyMap pr (4*i) (rationalHomologyMap g (4*i)
          (N I).rationalFundamentalClass) =
        rationalHomologyMap (TopCat.ofHom (γ I) : (N I).space ⟶ TopCat.of B) (4*i)
          (N I).rationalFundamentalClass := by
      change ((rationalHomologyMap pr (4*i)).comp (rationalHomologyMap g (4*i))) _ = _
      rw [← rationalHomologyMap_comp]
      rfl
    have h₄ : L (rationalHomologyMap (TopCat.ofHom (γ I) : (N I).space ⟶ TopCat.of B) (4*i)
        (N I).rationalFundamentalClass) = 1 := hL I _ (hγ I)
    rw [h₂, LinearEquiv.symm_apply_apply, map_smul, h₃, map_smul, h₄, smul_eq_mul, mul_one]

end Novikov
