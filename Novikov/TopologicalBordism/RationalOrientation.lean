module

public import Novikov.TopologicalBordism.LocalDegree
public import Novikov.TopologicalBordism.ThomIsomorphism
public import Novikov.ComplexProjectiveIntegralChern
public import Novikov.StableSmoothing.RealizationComparison

@[expose] public section

noncomputable section

open CategoryTheory Opposite Set Topology
open OAI.Topology.SingularHomology OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Simplicial
open Novikov.RealizationComparison (homologyπ_eq_zero_iff)

namespace Novikov

def relativeRationalization (X : TopCat.{0}) (U : Set X) (n : ℕ) :
    Chains ℤ X n →ₗ[ℤ] relativeSingularDegree U n :=
  ((relativeSingularProject U n).restrictScalars ℤ).comp
    (oaiIntegralChainToRationalFree X n)

theorem relativeRationalization_boundary (X : TopCat.{0}) (U : Set X) (n : ℕ)
    (c : Chains ℤ X (n + 1)) :
    relativeSingularBoundary U n (relativeRationalization X U (n + 1) c) =
      relativeRationalization X U n (Chains.boundary ℤ n c) := by
  change relativeSingularBoundary U n (relativeSingularProject U (n + 1)
    (oaiIntegralChainToRationalFree X (n + 1) c)) =
    relativeSingularProject U n (oaiIntegralChainToRationalFree X n (Chains.boundary ℤ n c))
  rw [relativeSingularBoundary_project, oaiIntegralChainToRationalFree_boundary]

theorem relativeRationalization_push {X Y : TopCat.{0}} (f : X ⟶ Y) (U : Set X) (V : Set Y)
    (h : MapsTo f U V) (n : ℕ) (c : Chains ℤ X n) :
    relativeRationalization Y V n (Chains.push ℤ f.hom n c) =
      relativePairDegreeMap f U V n (relativeRationalization X U n c) := by
  change relativeSingularProject V n (oaiIntegralChainToRationalFree Y n
    (Chains.push ℤ f.hom n c)) = relativePairDegreeMap f U V n
      (relativeSingularProject U n (oaiIntegralChainToRationalFree X n c))
  rw [relativePairDegreeMap_project f U V h, oaiIntegralChainToRationalFree_map]

theorem mem_singularInside_iff (X : TopCat.{0}) (U : Set X) (n : ℕ)
    (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    s ∈ singularInside U n ↔ ∀ t, integralSingularSimplexEquiv X n s t ∈ U := by
  constructor
  · intro h t
    exact h ⟨(singularFunctionSimplexHomeomorph n).symm t, rfl⟩
  · rintro h _ ⟨v, rfl⟩
    have e := h (singularFunctionSimplexHomeomorph n v)
    change X.toSSetObjEquiv (op ⦋n⦌) s
      ((singularFunctionSimplexHomeomorph n).symm (singularFunctionSimplexHomeomorph n v)) ∈ U at e
    rwa [Homeomorph.symm_apply_apply] at e

theorem relativeRationalization_eq_zero_iff (X : TopCat.{0}) (U : Set X) (n : ℕ)
    (c : Chains ℤ X n) :
    relativeRationalization X U n c = 0 ↔ c ∈ Chains.supportedIn ℤ U n := by
  obtain ⟨d, rfl⟩ := (integerFreeChainToOAI X n).surjective c
  have e : relativeRationalization X U n (integerFreeChainToOAI X n d) =
      relativeSingularProject U n (integerFreeChainToRational n d) := by
    change relativeSingularProject U n (integerFreeChainToRational n
      ((integerFreeChainToOAI X n).symm (integerFreeChainToOAI X n d))) = _
    rw [LinearEquiv.symm_apply_apply]
  have hs : integerFreeChainToOAI X n d ∈ Chains.supportedIn ℤ U n ↔
      ∀ s ∈ d.support, s ∈ singularInside U n := by
    change Finsupp.domLCongr (integralSingularSimplexEquiv X n) d ∈
      Finsupp.supported ℤ ℤ (Chains.simplicesIn U n) ↔ _
    rw [Finsupp.mem_supported]
    constructor
    · intro h s hs
      refine (mem_singularInside_iff X U n s).mpr (h ?_)
      rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.domLCongr_apply,
        Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]
      exact Finsupp.mem_support_iff.mp hs
    · intro h f hf
      rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.domLCongr_apply,
        Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply] at hf
      have h' := (mem_singularInside_iff X U n _).mp (h _ (Finsupp.mem_support_iff.mpr hf))
      rwa [Equiv.apply_symm_apply] at h'
  rw [e, hs]
  constructor
  · intro h s hsd
    by_contra hsU
    have h' := congrArg (fun z : relativeSingularDegree U n => z.val s) h
    classical
    change (integerFreeChainToRational n d).filter (fun x => x ∉ singularInside U n) s = 0 at h'
    rw [Finsupp.filter_apply, ite_eq_left hsU] at h'
    exact Finsupp.mem_support_iff.mp hsd (Int.cast_eq_zero.mp h')
  · intro h
    refine Subtype.ext ?_
    classical
    change (integerFreeChainToRational n d).filter (fun x => x ∉ singularInside U n) = 0
    refine Finsupp.ext fun s => ?_
    rw [Finsupp.filter_apply, Finsupp.zero_apply]
    refine ite_eq_right_iff.mpr fun hsU => ?_
    have hd : d s = 0 := by
      by_contra c
      exact absurd (h s (Finsupp.mem_support_iff.mpr c)) hsU
    change ((d s : ℤ) : ℚ) = 0
    rw [hd, Int.cast_zero]

theorem exists_integerFreeChain_multiple {S : SSet.{0}} (n : ℕ) (x : S _⦋n⦌ →₀ ℚ) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ d : S _⦋n⦌ →₀ ℤ, integerFreeChainToRational n d = (N : ℚ) • x := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨1, one_ne_zero, 0, by rw [map_zero, smul_zero]⟩
  | add x y hx hy =>
    obtain ⟨M, hM, a, ha⟩ := hx
    obtain ⟨N, hN, b, hb⟩ := hy
    refine ⟨M * N, mul_ne_zero hM hN, (N : ℤ) • a + (M : ℤ) • b, ?_⟩
    rw [map_add, map_zsmul, map_zsmul, ha, hb, smul_add, ← Int.cast_smul_eq_zsmul ℚ,
      ← Int.cast_smul_eq_zsmul ℚ, smul_smul, smul_smul]
    congr 2
    · push_cast
      ring
    · push_cast
      ring
  | single s q =>
    refine ⟨q.den, q.den_nz, Finsupp.single s q.num, ?_⟩
    rw [integerFreeChainToRational_single, Finsupp.smul_single, smul_eq_mul, mul_comm,
      Rat.mul_den_eq_num]

theorem localDegree_eq_one_of_preservesLocalOrientation {k : ℕ}
    (h : RealFiber k ≃ₜ RealFiber k) (h0 : h 0 = 0) (hh : PreservesLocalOrientation h h0)
    (f : C(Fin k → ℝ, Fin k → ℝ)) (hf : PunctureMap f) (hfh : ∀ v, f v = h v) :
    localDegree f hf = 1 := by
  let X : TopCat.{0} := TopCat.of (Fin k → ℝ)
  let U : Set X := ({0}ᶜ : Set (Fin k → ℝ))
  let F : X ⟶ X := TopCat.ofHom f
  set δ := localDegree f hf with hδ
  by_contra hne
  let z := modelChain k
  have hz := modelChain_cycle k
  have h₁ : (Relative.complex ℤ ({0}ᶜ : Set (Fin k → ℝ))).cycleClass _
      ((Relative.inducedMap ℤ _ _ f hf).maps_cycles hz) =
      (Relative.complex ℤ ({0}ᶜ : Set (Fin k → ℝ))).cycleClass _
        (modelChain_smul_cycle k δ) := by
    refine Eq.trans (b := δ • localStandardClass k) ?_ ?_
    · rw [← punctureHomologyMap_eq_localDegree_smul f hf, ← modelChain_class k]
      rfl
    · rw [← modelChain_class k]
      change _ = (Relative.complex ℤ _).quotientMap k _
      rw [show δ • (Relative.complex ℤ ({0}ᶜ : Set (Fin k → ℝ))).cycleClass _
        (modelChain_cycle k) = (Relative.complex ℤ _).quotientMap k
          (δ • ⟨_, modelChain_cycle k⟩) from (map_zsmul _ _ _).symm]
      exact congrArg _ (Subtype.ext (map_zsmul _ δ (modelChain k)).symm)
  obtain ⟨β, hβ⟩ := ((Relative.complex ℤ ({0}ᶜ : Set (Fin k → ℝ))).cycleClass_eq_iff _ _).mp h₁
  obtain ⟨b, hb⟩ := (Chains.supportedComplex ℤ
    ({0}ᶜ : Set (Fin k → ℝ))).shortExact.surjective (k + 1) β
  set a := Chains.push ℤ f k z - δ • z - Chains.boundary ℤ k b with ha
  have haS : a ∈ Chains.supportedIn ℤ ({0}ᶜ : Set (Fin k → ℝ)) k := by
    refine (Chains.supportedComplex ℤ ({0}ᶜ : Set (Fin k → ℝ))).projection_eq_zero_iff.mp ?_
    have e : (Chains.supportedComplex ℤ ({0}ᶜ : Set (Fin k → ℝ))).projection.f k
        (Chains.boundary ℤ k b) =
        (Chains.supportedComplex ℤ ({0}ᶜ : Set (Fin k → ℝ))).projection.f k
          (Chains.push ℤ f k z - δ • z) := by
      have h₀ : (Chains.supportedComplex ℤ ({0}ᶜ : Set (Fin k → ℝ))).projection.f k
          (Chains.boundary ℤ k b) = (Relative.complex ℤ ({0}ᶜ : Set (Fin k → ℝ))).d k β := by
        rw [← hb]
        exact (Chains.supportedComplex ℤ ({0}ᶜ : Set (Fin k → ℝ))).projection.comm k b
      exact h₀.trans (hβ.trans
        (map_sub ((Chains.supportedComplex ℤ ({0}ᶜ : Set (Fin k → ℝ))).projection.f k) _ _).symm)
    exact (map_sub ((Chains.supportedComplex ℤ ({0}ᶜ : Set (Fin k → ℝ))).projection.f k)
      _ _).trans (sub_eq_zero.mpr e.symm)
  set w := relativeRationalization X U k z with hw
  have hpush : relativePairDegreeMap F U U k w =
      (δ : ℚ) • w + relativeSingularBoundary U k (relativeRationalization X U (k + 1) b) := by
    have e : Chains.push ℤ f k z = δ • z + Chains.boundary ℤ k b + a := by
      rw [ha]
      abel
    rw [hw, ← relativeRationalization_push F U U hf]
    change relativeRationalization X U k (Chains.push ℤ f k z) = _
    rw [e, map_add, map_add, map_zsmul, (relativeRationalization_eq_zero_iff X U k a).mpr haS,
      add_zero]
    exact congrArg₂ (· + ·) (Int.cast_smul_eq_zsmul ℚ δ (relativeRationalization X U k z)).symm
      (relativeRationalization_boundary X U k b).symm
  have hcyc : (relativeSingularComplex (X := X) U).d k ((ComplexShape.down ℕ).next k) w = 0 := by
    cases k with
    | zero =>
      rw [(relativeSingularComplex (X := X) U).shape 0 _ (by simp)]
      rfl
    | succ j =>
      rw [ChainComplex.next_nat_succ, relativeSingularComplex_d]
      change relativeSingularBoundary U j w = 0
      rw [hw, relativeRationalization_boundary]
      exact (relativeRationalization_eq_zero_iff X U j _).mpr
        ((Chains.supportedComplex ℤ U).projection_mem_cycles.mp hz)
  let C := relativeSingularComplex (X := X) U
  let c : C.cycles k := C.cyclesMk w _ rfl hcyc
  have hc : C.iCycles k c = w := C.i_cyclesMk w _ rfl hcyc
  have hid : HomologicalComplex.homologyMap (fiberRelativeMap h h0) k = 𝟙 _ := hh
  have hmap : fiberRelativeMap h h0 = relativePairComplexMap F U U hf := by
    have e : (TopCat.ofHom ⟨h, h.continuous⟩ : X ⟶ X) = F :=
      TopCat.hom_ext (ContinuousMap.ext fun v => (hfh v).symm)
    unfold fiberRelativeMap
    congr 1
  have hcm : C.iCycles k (HomologicalComplex.cyclesMap (fiberRelativeMap h h0) k c) =
      relativePairDegreeMap F U U k w := by
    have e := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (fiberRelativeMap h h0) k) c
    change C.iCycles k (HomologicalComplex.cyclesMap (fiberRelativeMap h h0) k c) =
      (fiberRelativeMap h h0).f k (C.iCycles k c) at e
    rw [e, hc, hmap]
    rfl
  have hhom : C.homologyπ k (HomologicalComplex.cyclesMap (fiberRelativeMap h h0) k c - c) =
      0 := by
    have e := ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality (fiberRelativeMap h h0) k) c
    change HomologicalComplex.homologyMap (fiberRelativeMap h h0) k (C.homologyπ k c) =
      C.homologyπ k (HomologicalComplex.cyclesMap (fiberRelativeMap h h0) k c) at e
    rw [hid] at e
    rw [map_sub, ← e]
    exact sub_self _
  obtain ⟨y', hy⟩ := (homologyπ_eq_zero_iff C k _).mp hhom
  let y : relativeSingularDegree U (k + 1) := y'
  rw [map_sub, hcm, hc, hpush] at hy
  change (relativeSingularComplex (X := X) U).d (k + 1) k y = _ at hy
  rw [relativeSingularComplex_d] at hy
  change relativeSingularBoundary U k y = _ at hy
  have hδ1 : ((δ : ℚ) - 1) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  let β' : relativeSingularDegree U (k + 1) :=
    ((δ : ℚ) - 1)⁻¹ • (y - relativeRationalization X U (k + 1) b)
  have hβ' : relativeSingularBoundary U k β' = w := by
    change relativeSingularBoundary U k
      (((δ : ℚ) - 1)⁻¹ • (y - relativeRationalization X U (k + 1) b)) = w
    rw [map_smul, map_sub, hy]
    have e : (δ : ℚ) • w + relativeSingularBoundary U k
        (relativeRationalization X U (k + 1) b) - w -
        relativeSingularBoundary U k (relativeRationalization X U (k + 1) b) =
        ((δ : ℚ) - 1) • w := by
      refine Eq.trans ?_ ((sub_smul (δ : ℚ) 1 w).trans
        (congrArg ((δ : ℚ) • w - ·) (one_smul ℚ w))).symm
      abel
    exact (congrArg (((δ : ℚ) - 1)⁻¹ • ·) e).trans (inv_smul_smul₀ hδ1 w)
  obtain ⟨N, hN, d, hd⟩ := exists_integerFreeChain_multiple (S := TopCat.toSSet.obj X) (k + 1)
    β'.val
  set e := integerFreeChainToOAI X (k + 1) d with he
  have hre : relativeRationalization X U (k + 1) e = (N : ℚ) • β' := by
    have h1 : relativeRationalization X U (k + 1) e =
        relativeSingularProject U (k + 1) (integerFreeChainToRational (k + 1) d) := by
      change relativeSingularProject U (k + 1) (integerFreeChainToRational (k + 1)
        ((integerFreeChainToOAI X (k + 1)).symm (integerFreeChainToOAI X (k + 1) d))) = _
      rw [LinearEquiv.symm_apply_apply]
    rw [h1, hd, map_smul, basisProjection_retract]
  have hfinal : (N : ℤ) • z - Chains.boundary ℤ k e ∈ Chains.supportedIn ℤ U k := by
    refine (relativeRationalization_eq_zero_iff X U k _).mp ?_
    rw [map_sub, map_zsmul, ← relativeRationalization_boundary, hre, map_smul, hβ', ← hw,
      ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, sub_self]
  have hzero : (N : ℤ) • localStandardClass k = 0 := by
    rw [← modelChain_class k]
    have hcy : (Chains.supportedComplex ℤ ({0}ᶜ : Set (Fin k → ℝ))).projection.f k
        ((N : ℤ) • z) ∈ (Relative.complex ℤ ({0}ᶜ : Set (Fin k → ℝ))).cycles k :=
      modelChain_smul_cycle k N
    have h0' := relative_cycleClass_eq_zero_of_decomposition ({0}ᶜ : Set (Fin k → ℝ)) k
      ((N : ℤ) • z) hcy e ((N : ℤ) • z - Chains.boundary ℤ k e) hfinal
      (add_sub_cancel _ _).symm
    refine Eq.trans ?_ h0'
    change (N : ℤ) • (Relative.complex ℤ _).quotientMap k ⟨_, modelChain_cycle k⟩ =
      (Relative.complex ℤ _).quotientMap k ⟨_, hcy⟩
    rw [← map_zsmul]
    exact congrArg _ (Subtype.ext (map_zsmul _ (N : ℤ) (modelChain k)).symm)
  have hN0 := congrArg (RealLocalHomology.Cycles.topEquiv k) hzero
  rw [map_zsmul, localStandardClass, LinearEquiv.apply_symm_apply, map_zero, smul_eq_mul,
    mul_one] at hN0
  exact hN (by exact_mod_cast hN0)

end Novikov
