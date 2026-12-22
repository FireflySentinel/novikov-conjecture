module

public import Novikov.StableSmoothing.RealizationComparison
public import Novikov.ComplexProjectiveIntegralChern
public import Novikov.TopologicalBordism.RationalOrientation
public import Novikov.ChainClassNaturality
public import Novikov.OrthogonalUnitaryHomology
public import Novikov.RealizationModel

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex Set Topology Convexity
open Novikov.RealizationComparison
open scoped Simplicial

namespace Novikov

open Novikov.PontryaginDef

def integralChainCast (S : SSet.{0}) (n : ℕ) :
    (chainFunctor.obj S).X n ⟶ ModuleCat.of ℤ (S _⦋n⦌ →₀ ℤ) :=
  Sigma.desc fun s => ModuleCat.ofHom (Finsupp.lsingle (show S _⦋n⦌ from s))

theorem integralChainCast_ι (S : SSet.{0}) (n : ℕ) (s : S _⦋n⦌) (a : ℤ) :
    integralChainCast S n (S.ιChainComplex s (R := ModuleCat.of ℤ ℤ) a) = Finsupp.single s a :=
  ConcreteCategory.congr_hom (Sigma.ι_comp_desc (f := fun _ : S _⦋n⦌ => ModuleCat.of ℤ ℤ)
    (fun s => ModuleCat.ofHom (Finsupp.lsingle (show S _⦋n⦌ from s))) s) a

def integralChainUncast (S : SSet.{0}) (n : ℕ) :
    (S _⦋n⦌ →₀ ℤ) →ₗ[ℤ] (chainFunctor.obj S).X n :=
  Finsupp.linearCombination ℤ fun s =>
    S.ιChainComplex s (R := ModuleCat.of ℤ ℤ) (show ℤ from 1)

theorem integralChain_hom_ext (S : SSet.{0}) (n : ℕ) {M : ModuleCat.{0} ℤ}
    {f g : (chainFunctor.obj S).X n ⟶ M}
    (h : ∀ s : S _⦋n⦌, f (S.ιChainComplex s (R := ModuleCat.of ℤ ℤ) (show ℤ from 1)) =
      g (S.ιChainComplex s (R := ModuleCat.of ℤ ℤ) (show ℤ from 1))) : f = g := by
  refine Sigma.hom_ext (f := fun _ : S _⦋n⦌ => ModuleCat.of ℤ ℤ) f g fun s => ?_
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  exact h s

theorem integralChainUncast_cast (S : SSet.{0}) (n : ℕ) (x : (chainFunctor.obj S).X n) :
    integralChainUncast S n (integralChainCast S n x) = x := by
  have h : integralChainCast S n ≫ ModuleCat.ofHom (integralChainUncast S n) = 𝟙 _ := by
    refine integralChain_hom_ext S n fun s => ?_
    change integralChainUncast S n (integralChainCast S n _) = _
    rw [integralChainCast_ι]
    change Finsupp.linearCombination ℤ _ (Finsupp.single s 1) = _
    rw [Finsupp.linearCombination_single]
    exact ((chainFunctor.obj S).X n).isModule.one_smul _
  exact ConcreteCategory.congr_hom h x

def rationalChainCast (S : SSet.{0}) (n : ℕ) :
    (chainFunctor.obj S).X n →ₗ[ℤ] freeSimplicialChain S n :=
  (integerFreeChainToRational n).comp (integralChainCast S n).hom

theorem rationalChainCast_ι (S : SSet.{0}) (n : ℕ) (s : S _⦋n⦌) (a : ℤ) :
    rationalChainCast S n (S.ιChainComplex s (R := ModuleCat.of ℤ ℤ) a) =
      Finsupp.single s (a : ℚ) := by
  change integerFreeChainToRational n (integralChainCast S n _) = _
  rw [integralChainCast_ι, integerFreeChainToRational_single]

theorem rationalChainCast_injective (S : SSet.{0}) (n : ℕ) :
    Function.Injective (rationalChainCast S n) := by
  intro x y h
  have h' := integerFreeChainToRational_injective n h
  change integralChainCast S n x = integralChainCast S n y at h'
  rw [← integralChainUncast_cast S n x, h', integralChainUncast_cast]

theorem rationalChainCast_surjective (S : SSet.{0}) (n : ℕ) (c : S _⦋n⦌ →₀ ℤ) :
    ∃ x, rationalChainCast S n x = integerFreeChainToRational n c := by
  refine ⟨integralChainUncast S n c, congrArg (integerFreeChainToRational n) ?_⟩
  change integralChainCast S n (integralChainUncast S n c) = c
  have h : (integralChainCast S n).hom.comp (integralChainUncast S n) = LinearMap.id := by
    refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
    change integralChainCast S n (Finsupp.linearCombination ℤ _ (Finsupp.single s 1)) =
      Finsupp.single s 1
    rw [Finsupp.linearCombination_single]
    exact (congrArg (integralChainCast S n) (((chainFunctor.obj S).X n).isModule.one_smul _)).trans
      (integralChainCast_ι S n s 1)
  exact LinearMap.congr_fun h c

theorem rationalChainCast_boundary (S : SSet.{0}) (n : ℕ) (x : (chainFunctor.obj S).X (n + 1)) :
    rationalChainCast S n ((chainFunctor.obj S).d (n + 1) n x) =
      freeSimplicialBoundary S n (rationalChainCast S (n + 1) x) := by
  have h : (chainFunctor.obj S).d (n + 1) n ≫ ModuleCat.ofHom (rationalChainCast S n) =
      ModuleCat.ofHom (rationalChainCast S (n + 1)) ≫
        ModuleCat.ofHom ((freeSimplicialBoundary S n).restrictScalars ℤ) := by
    refine integralChain_hom_ext S (n + 1) fun s => ?_
    change rationalChainCast S n ((chainFunctor.obj S).d (n + 1) n _) =
      freeSimplicialBoundary S n (rationalChainCast S (n + 1) _)
    rw [rationalChainCast_ι, freeSimplicialBoundary_single]
    have h := ConcreteCategory.congr_hom
      (SSet.ιChainComplex_d (R := ModuleCat.of ℤ ℤ) S s) (show ℤ from 1)
    change (chainFunctor.obj S).d (n + 1) n
      (S.ιChainComplex s (R := ModuleCat.of ℤ ℤ) (show ℤ from 1)) = _ at h
    rw [h]
    simp only [ModuleCat.hom_sum, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change rationalChainCast S n ((-1 : ℤ) ^ i.val •
      S.ιChainComplex (S.δ i s) (R := ModuleCat.of ℤ ℤ) (show ℤ from 1)) =
        (-1 : ℚ) ^ i.val • Finsupp.single (S.δ i s) ((1 : ℤ) : ℚ)
    rw [map_zsmul, rationalChainCast_ι, ← Int.cast_smul_eq_zsmul ℚ]
    push_cast
    rfl
  exact ConcreteCategory.congr_hom h x

theorem rationalChainCast_map {S T : SSet.{0}} (f : S ⟶ T) (n : ℕ)
    (x : (chainFunctor.obj S).X n) :
    rationalChainCast T n ((chainFunctor.map f).f n x) =
      freeSimplicialMap f n (rationalChainCast S n x) := by
  have h : (chainFunctor.map f).f n ≫ ModuleCat.ofHom (rationalChainCast T n) =
      ModuleCat.ofHom (rationalChainCast S n) ≫
        ModuleCat.ofHom ((freeSimplicialMap f n).restrictScalars ℤ) := by
    refine integralChain_hom_ext S n fun s => ?_
    change rationalChainCast T n ((chainFunctor.map f).f n _) =
      freeSimplicialMap f n (rationalChainCast S n _)
    rw [rationalChainCast_ι, freeSimplicialMap_single]
    have h := ConcreteCategory.congr_hom
      (SSet.ι_chainComplexMap_f S T f (R := ModuleCat.of ℤ ℤ) s) (show ℤ from 1)
    change (chainFunctor.map f).f n
      (S.ιChainComplex s (R := ModuleCat.of ℤ ℤ) (show ℤ from 1)) = _ at h
    rw [h]
    exact rationalChainCast_ι _ _ _ _
  exact ConcreteCategory.congr_hom h x

theorem surjective_freeHomologyMap_realizationUnit (S : SSet.{0}) (n : ℕ) :
    Function.Surjective (freeHomologyMap (realizationUnit S) n) := by
  intro a
  let T := TopCat.toSSet.obj (SSet.toTop.obj S)
  obtain ⟨z, rfl⟩ := chainClass_surjective (freeSimplicialComplex T) n a
  let z1 : freeSimplicialChain T n := z.1
  obtain ⟨N, hN, c, hc⟩ := exists_integerFreeChain_multiple (S := T) n z1
  obtain ⟨c', hc'⟩ := rationalChainCast_surjective T n c
  have hc1 : rationalChainCast T n c' = (N : ℚ) • z1 := hc'.trans hc
  have hz : (freeSimplicialComplex T).d n (n - 1) z.1 = 0 := z.2
  have hcyc : IsCycle (chainFunctor.obj T) n c' := by
    unfold IsCycle
    cases n with
    | zero =>
      rw [HomologicalComplex.shape _ _ _ (by simp)]
      rfl
    | succ m =>
      rw [ChainComplex.next_nat_succ]
      refine rationalChainCast_injective T m ?_
      rw [rationalChainCast_boundary, hc1, map_smul, map_zero]
      change (freeSimplicialComplex T).d (m + 1) m z1 = 0 at hz
      rw [freeSimplicialComplex_d] at hz
      exact (congrArg (fun y : (freeSimplicialComplex T).X m => (N : ℚ) • y) hz).trans
        (smul_zero _)
  have hq := comparison S
  unfold Comparison at hq
  rw [quasiIso_iff_cycles] at hq
  obtain ⟨w, hw, b, hb⟩ := (hq n).1 c' hcyc
  let u : (freeSimplicialComplex S).X n := rationalChainCast S n w
  have hwc : (freeSimplicialComplex S).d n (n - 1) u = 0 := by
    cases n with
    | zero =>
      rw [HomologicalComplex.shape _ _ _ (by simp)]
      rfl
    | succ m =>
      change (freeSimplicialComplex S).d (m + 1) m u = 0
      rw [freeSimplicialComplex_d]
      unfold IsCycle at hw
      rw [ChainComplex.next_nat_succ] at hw
      change freeSimplicialBoundary S m (rationalChainCast S (m + 1) w) = 0
      rw [← rationalChainCast_boundary, hw, map_zero]
  let w' : simplicialCycles S n := ⟨(N : ℚ)⁻¹ • u, by
    change (freeSimplicialComplex S).d n (n - 1) ((N : ℚ)⁻¹ • u) = 0
    rw [map_smul, hwc, smul_zero]⟩
  refine ⟨chainClass (freeSimplicialComplex S) n w', ?_⟩
  change HomologicalComplex.homologyMap (freeSimplicialComplexMap (realizationUnit S)) n
    (chainClass (freeSimplicialComplex S) n w') = chainClass (freeSimplicialComplex T) n z
  rw [chainClass_natural, eq_comm, ← sub_eq_zero, ← map_sub, chainClass_zero_iff_boundary]
  let v : (freeSimplicialComplex T).X (n + 1) := rationalChainCast T (n + 1) b
  refine ⟨(N : ℚ)⁻¹ • v, ?_⟩
  have h := congrArg (rationalChainCast T n) hb
  rw [rationalChainCast_boundary, map_sub, rationalChainCast_map, hc1] at h
  have hN' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h2 : (freeSimplicialComplex T).d (n + 1) n v =
      (N : ℚ) • (show (freeSimplicialComplex T).X n from z1) -
        (show (freeSimplicialComplex T).X n from freeSimplicialMap (realizationUnit S) n u) := by
    rw [freeSimplicialComplex_d]
    exact h
  rw [map_smul, h2, smul_sub, smul_smul, inv_mul_cancel₀ hN', one_smul]
  refine congrArg (fun y => (show (freeSimplicialComplex T).X n from z1) - y) ?_
  change _ = freeSimplicialMap (realizationUnit S) n ((N : ℚ)⁻¹ • rationalChainCast S n w)
  rw [map_smul]
  rfl

theorem surjective_freeHomologyMap_realizationModelNat (S : SSet.{0}) (n : ℕ) :
    Function.Surjective (freeHomologyMap (realizationModelNat S) n) := by
  have e : realizationModelNat S =
      realizationUnit S ≫ TopCat.toSSet.map (realizationModelIso S).hom := by
    have h := (sSetTopAdj.homEquiv S (TopCat.of (RealizationModel S))).apply_symm_apply
      (realizationModelNat S)
    rw [Adjunction.homEquiv_unit] at h
    exact h.symm
  intro a
  let j := TopCat.toSSet.mapIso (realizationModelIso S)
  obtain ⟨x, hx⟩ := surjective_freeHomologyMap_realizationUnit S n (freeHomologyMap j.inv n a)
  refine ⟨x, ?_⟩
  rw [e, freeHomologyMap_comp_apply, hx, ← freeHomologyMap_comp_apply]
  change freeHomologyMap (j.inv ≫ j.hom) n a = a
  rw [j.inv_hom_id]
  exact freeHomologyMap_id_apply _ _ _

end Novikov
