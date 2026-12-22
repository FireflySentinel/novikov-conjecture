module

public import Novikov.CupNaturality
public import Novikov.ProductCoverDiagonal
public import Novikov.RelativeBoundaryCap
public import Novikov.EuclideanLocalHomology
public import Novikov.HomotopySphere.OddSurgery.Comparison
public import Novikov.LefschetzDuality.Manifold

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace HomologicalComplex Opposite Convexity
open scoped Simplicial

namespace Novikov.HomotopySphere.EvenSurgery.Closing

open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open LefschetzDuality (Cochain coboundary capAt frontFace backFace vertexMap)
open OddSurgery (simplexEquiv simplexEquiv_face)

variable (X : TopCat.{0})

def chainEquiv (n : ℕ) : Chains ℚ X n ≃ₗ[ℚ] freeSimplicialChain (TopCat.toSSet.obj X) n :=
  Finsupp.domLCongr (simplexEquiv X n).symm

theorem chainEquiv_single (n : ℕ) (σ : SingularSimplex X n) (a : ℚ) :
    chainEquiv X n (Finsupp.single σ a) = Finsupp.single ((simplexEquiv X n).symm σ) a :=
  Finsupp.domLCongr_single ..

theorem chainEquiv_boundary (n : ℕ) (c : Chains ℚ X (n + 1)) :
    chainEquiv X n (Chains.boundary ℚ n c) =
      freeSimplicialBoundary (TopCat.toSSet.obj X) n (chainEquiv X (n + 1) c) := by
  have h : (chainEquiv X n).toLinearMap ∘ₗ Chains.boundary ℚ n =
      freeSimplicialBoundary (TopCat.toSSet.obj X) n ∘ₗ (chainEquiv X (n + 1)).toLinearMap := by
    refine Chains.hom_ext fun σ => ?_
    have e : chainEquiv X (n + 1) (generator σ) =
        Finsupp.single ((simplexEquiv X (n + 1)).symm σ) 1 := chainEquiv_single ..
    change chainEquiv X n (Chains.boundary ℚ n (generator σ)) =
      freeSimplicialBoundary _ n (chainEquiv X (n + 1) (generator σ))
    rw [e, freeSimplicialBoundary_single, boundary_generator, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    have face : (TopCat.toSSet.obj X).δ i ((simplexEquiv X (n + 1)).symm σ) =
        (simplexEquiv X n).symm (σ.comp (facet i)) := by
      apply (simplexEquiv X n).injective
      rw [simplexEquiv_face, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have g : chainEquiv X n (generator (σ.comp (facet i))) =
        Finsupp.single ((simplexEquiv X n).symm (σ.comp (facet i))) 1 := chainEquiv_single ..
    rw [g, face]
  exact LinearMap.congr_fun h c

theorem functionSimplex_vertexMap (p r : ℕ) (f : ⦋p⦌ ⟶ ⦋r⦌)
    (t : StdSimplex ℝ (Fin (p + 1))) :
    singularFunctionSimplexHomeomorph r (StdSimplex.map f.toOrderHom t) =
      vertexMap f.toOrderHom (singularFunctionSimplexHomeomorph p t) := by
  apply Subtype.ext
  funext j
  change (StdSimplex.map f.toOrderHom t).weights j =
    FunOnFinite.linearMap ℝ ℝ f.toOrderHom t.weights j
  rw [StdSimplex.weights_map, Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (by simp),
    FunOnFinite.linearMap_apply_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite]
  simp

theorem simplexEquiv_map (p r : ℕ) (f : ⦋p⦌ ⟶ ⦋r⦌) (x : (TopCat.toSSet.obj X) _⦋r⦌) :
    simplexEquiv X p ((TopCat.toSSet.obj X).map f.op x) =
      (simplexEquiv X r x).comp (vertexMap f.toOrderHom) := by
  apply ContinuousMap.ext
  intro t
  obtain ⟨t, rfl⟩ := (singularFunctionSimplexHomeomorph p).surjective t
  change X.toSSetObjEquiv _ ((TopCat.toSSet.obj X).map f.op x)
      ((singularFunctionSimplexHomeomorph p).symm (singularFunctionSimplexHomeomorph p t)) =
    X.toSSetObjEquiv _ x ((singularFunctionSimplexHomeomorph r).symm
      (vertexMap f.toOrderHom (singularFunctionSimplexHomeomorph p t)))
  rw [Homeomorph.symm_apply_apply, TopCat.toSSetObjEquiv_naturality_apply,
    ← functionSimplex_vertexMap, Homeomorph.symm_apply_apply]
  rfl

def homClass (n : ℕ) : LinearMap.ker (Chains.boundary ℚ (X := X) n) →ₗ[ℚ]
    rationalHomology X (n + 1) :=
  (freeSingularHomologyIso X (n + 1)).hom.hom ∘ₗ
    chainClass (freeSimplicialComplex (TopCat.toSSet.obj X)) (n + 1) ∘ₗ
      ((chainEquiv X (n + 1)).toLinearMap ∘ₗ
        (LinearMap.ker (Chains.boundary ℚ (X := X) n)).subtype).codRestrict
        (LinearMap.ker (chainDegreeShortComplex
          (freeSimplicialComplex (TopCat.toSSet.obj X)) (n + 1)).g.hom) fun c => by
          refine LinearMap.mem_ker.2 ?_
          change (freeSimplicialComplex (TopCat.toSSet.obj X)).d (n + 1) n
            (chainEquiv X (n + 1) c.1) = 0
          rw [freeSimplicialComplex_d]
          change freeSimplicialBoundary _ n (chainEquiv X (n + 1) c.1) = 0
          rw [← chainEquiv_boundary, LinearMap.mem_ker.1 c.2, map_zero]

theorem surjective_homClass (n : ℕ) : Function.Surjective (homClass X n) := by
  intro y
  obtain ⟨x, rfl⟩ := (freeSingularHomologyIso X (n + 1)).toLinearEquiv.surjective y
  obtain ⟨z, rfl⟩ := chainClass_surjective (freeSimplicialComplex (TopCat.toSSet.obj X)) (n + 1) x
  have hz : freeSimplicialBoundary (TopCat.toSSet.obj X) n z.1 = 0 := by
    have h : (freeSimplicialComplex (TopCat.toSSet.obj X)).d (n + 1) n z.1 = 0 :=
      LinearMap.mem_ker.1 z.2
    rw [freeSimplicialComplex_d] at h
    exact h
  have hc : (chainEquiv X (n + 1)).symm z.1 ∈ LinearMap.ker (Chains.boundary ℚ (X := X) n) := by
    refine LinearMap.mem_ker.2 ((chainEquiv X n).injective ?_)
    rw [map_zero, chainEquiv_boundary]
    exact (congrArg _ ((chainEquiv X (n + 1)).apply_symm_apply z.1)).trans hz
  refine ⟨⟨_, hc⟩, ?_⟩
  change (freeSingularHomologyIso X (n + 1)).hom
    (chainClass _ (n + 1) _) = (freeSingularHomologyIso X (n + 1)).hom (chainClass _ (n + 1) z)
  refine congrArg _ (congrArg _ (Subtype.ext ?_))
  exact (chainEquiv X (n + 1)).apply_symm_apply z.1

def simplicialOf (n : ℕ) (a : Cochain ℚ X n) :
    Module.Dual ℚ ((rationalSingularChains X).X n) :=
  a ∘ₗ (chainEquiv X n).symm.toLinearMap ∘ₗ (simpChainToFree (TopCat.toSSet.obj X) n).hom

theorem simplicialOf_freeToSimp (n : ℕ) (a : Cochain ℚ X n)
    (c : freeSimplicialChain (TopCat.toSSet.obj X) n) :
    simplicialOf X n a (freeToSimpChain (TopCat.toSSet.obj X) n c) =
      a ((chainEquiv X n).symm c) :=
  congrArg (fun y => a ((chainEquiv X n).symm y))
    (ConcreteCategory.congr_hom (simpChainFreeIso (TopCat.toSSet.obj X) n).inv_hom_id c)

theorem simplicialOf_cocycle (n : ℕ) (a : Cochain ℚ X n) (ha : coboundary ℚ n a = 0) :
    simplicialOf X n a ∈ LinearMap.ker (rationalDegreeShortComplex X n).g.hom := by
  refine LinearMap.mem_ker.mpr ?_
  apply LinearMap.ext
  intro x
  change a ((chainEquiv X n).symm (simpChainToFree (TopCat.toSSet.obj X) n
    ((rationalSingularChains X).d (n + 1) n x))) = 0
  have hx : freeToSimpChain (TopCat.toSSet.obj X) (n + 1)
      (simpChainToFree (TopCat.toSSet.obj X) (n + 1) x) = x :=
    ConcreteCategory.congr_hom (simpChainFreeIso (TopCat.toSSet.obj X) (n + 1)).hom_inv_id x
  have hd : (rationalSingularChains X).d (n + 1) n x =
      freeToSimpChain (TopCat.toSSet.obj X) n (freeSimplicialBoundary (TopCat.toSSet.obj X) n
        (simpChainToFree (TopCat.toSSet.obj X) (n + 1) x)) := by
    have h := (freeToSimpChain_boundary (TopCat.toSSet.obj X) n
      (simpChainToFree (TopCat.toSSet.obj X) (n + 1) x)).symm
    rw [hx] at h
    exact h
  have hb (c : freeSimplicialChain (TopCat.toSSet.obj X) n) :
      simpChainToFree (TopCat.toSSet.obj X) n
        (freeToSimpChain (TopCat.toSSet.obj X) n c) = c :=
    ConcreteCategory.congr_hom (simpChainFreeIso (TopCat.toSSet.obj X) n).inv_hom_id c
  refine (congrArg (fun y => a ((chainEquiv X n).symm
    (simpChainToFree (TopCat.toSSet.obj X) n y))) hd).trans ?_
  refine (congrArg (fun y => a ((chainEquiv X n).symm y)) (hb _)).trans ?_
  have e : (chainEquiv X n).symm (freeSimplicialBoundary (TopCat.toSSet.obj X) n
      (simpChainToFree (TopCat.toSSet.obj X) (n + 1) x)) =
      Chains.boundary ℚ n ((chainEquiv X (n + 1)).symm
        (simpChainToFree (TopCat.toSSet.obj X) (n + 1) x)) := by
    apply (chainEquiv X n).injective
    rw [LinearEquiv.apply_symm_apply, chainEquiv_boundary, LinearEquiv.apply_symm_apply]
  rw [e]
  exact LinearMap.congr_fun ha _

def cochainClass (n : ℕ) (a : Cochain ℚ X n) (ha : coboundary ℚ n a = 0) :
    rationalCohomology X n :=
  rationalCohomologyClass X n ⟨simplicialOf X n a, simplicialOf_cocycle X n a ha⟩

theorem cochainClass_homClass (n : ℕ) (a : Cochain ℚ X (n + 1))
    (ha : coboundary ℚ (n + 1) a = 0) (c : LinearMap.ker (Chains.boundary ℚ (X := X) n)) :
    cochainClass X (n + 1) a ha (homClass X n c) = a c.1 := by
  refine (rationalCohomologyClass_eval_freeClass X (n + 1) _ _).trans ?_
  refine (simplicialOf_freeToSimp X (n + 1) a _).trans ?_
  exact congrArg a ((chainEquiv X (n + 1)).symm_apply_apply c.1)

theorem cupChainEval_chainEquiv (p q r : ℕ) (h : p + q = r) (a : Cochain ℚ X p)
    (b : Cochain ℚ X q) (c : Chains ℚ X r) :
    cupChainEval (TopCat.toSSet.obj X) p q (a ∘ₗ (chainEquiv X p).symm.toLinearMap)
      (b ∘ₗ (chainEquiv X q).symm.toLinearMap) r (chainEquiv X r c) =
      a (capAt ℚ p q r h b c) := by
  have e : cupChainEval (TopCat.toSSet.obj X) p q (a ∘ₗ (chainEquiv X p).symm.toLinearMap)
      (b ∘ₗ (chainEquiv X q).symm.toLinearMap) r ∘ₗ (chainEquiv X r).toLinearMap =
      a ∘ₗ capAt ℚ p q r h b := by
    refine Chains.hom_ext fun σ => ?_
    have g : chainEquiv X r (generator σ) = Finsupp.single ((simplexEquiv X r).symm σ) 1 :=
      chainEquiv_single ..
    have back (m : ℕ) (τ : (TopCat.toSSet.obj X) _⦋m⦌) :
        (chainEquiv X m).symm (Finsupp.single τ 1) = generator (simplexEquiv X m τ) := by
      apply (chainEquiv X m).injective
      rw [LinearEquiv.apply_symm_apply]
      refine Eq.symm ((chainEquiv_single ..).trans ?_)
      rw [Equiv.symm_apply_apply]
    change cupChainEval _ p q _ _ r (chainEquiv X r (generator σ)) =
      a (capAt ℚ p q r h b (generator σ))
    have cap : capAt ℚ p q r h b (generator σ) =
        b (generator (σ.comp (backFace q r (by omega)))) •
          generator (σ.comp (frontFace p r (by omega))) :=
      linearExtend_generator ..
    rw [g, cupChainEval_single _ _ _ _ _ _ h, cap, map_smul, smul_eq_mul, mul_comm]
    change b ((chainEquiv X q).symm (Finsupp.single _ 1)) *
        a ((chainEquiv X p).symm (Finsupp.single _ 1)) = _
    have front : simplexEquiv X p (simplexRestriction (TopCat.toSSet.obj X) 0 p r (by omega)
        ((simplexEquiv X r).symm σ)) = σ.comp (frontFace p r (by omega)) := by
      rw [simplexRestriction, simplexEquiv_map, Equiv.apply_symm_apply]
      refine congrArg σ.comp (congrArg vertexMap (funext fun i => Fin.ext ?_))
      change 0 + i.val = i.val
      omega
    have rear : simplexEquiv X q (simplexRestriction (TopCat.toSSet.obj X) p q r h.le
        ((simplexEquiv X r).symm σ)) = σ.comp (backFace q r (by omega)) := by
      rw [simplexRestriction, simplexEquiv_map, Equiv.apply_symm_apply]
      refine congrArg σ.comp (congrArg vertexMap (funext fun i => Fin.ext ?_))
      change p + i.val = r - q + i.val
      omega
    rw [mul_comm, back, back, front, rear, mul_comm]
  exact LinearMap.congr_fun e c

theorem cup_cochainClass_homClass (p q r : ℕ) (h : p + q = r + 1) (a : Cochain ℚ X p)
    (ha : coboundary ℚ p a = 0) (b : Cochain ℚ X q) (hb : coboundary ℚ q b = 0)
    (c : LinearMap.ker (Chains.boundary ℚ (X := X) r)) :
    rationalCupProduct X p q (r + 1) h (cochainClass X p a ha) (cochainClass X q b hb)
      (homClass X r c) = a (capAt ℚ p q (r + 1) h b c.1) := by
  set A : rationalCocycle X p := ⟨simplicialOf X p a, simplicialOf_cocycle X p a ha⟩ with hA
  set B : rationalCocycle X q := ⟨simplicialOf X q b, simplicialOf_cocycle X q b hb⟩ with hB
  set C := rationalCupCocyclesAt X p q (r + 1) h A B with hC
  have hlin : (show Module.Dual ℚ ((rationalSingularChains X).X (r + 1)) from C.1) ∘ₗ
      (freeToSimpChain (TopCat.toSSet.obj X) (r + 1)).hom =
      cupChainEval (TopCat.toSSet.obj X) p q (a ∘ₗ (chainEquiv X p).symm.toLinearMap)
        (b ∘ₗ (chainEquiv X q).symm.toLinearMap) (r + 1) := by
    apply Finsupp.lhom_ext'
    intro x
    apply LinearMap.ext_ring
    change (show Module.Dual ℚ ((rationalSingularChains X).X (r + 1)) from C.1)
        (freeToSimpChain (TopCat.toSSet.obj X) (r + 1) (Finsupp.single x 1)) =
      cupChainEval (TopCat.toSSet.obj X) p q _ _ (r + 1) (Finsupp.single x 1)
    rw [cupChainEval_single _ _ _ _ _ _ h, freeToSimpChain_single]
    have hv (m : ℕ) (d : Cochain ℚ X m) (y : (TopCat.toSSet.obj X) _⦋m⦌) :
        simplicialCochainValues (TopCat.toSSet.obj X) m (simplicialOf X m d) y =
          (d ∘ₗ (chainEquiv X m).symm.toLinearMap) (Finsupp.single y 1) := by
      have e := simplicialOf_freeToSimp X m d (Finsupp.single y 1)
      rw [freeToSimpChain_single] at e
      exact e
    have hc := congrFun (simplicialCochainValues_ofValues (TopCat.toSSet.obj X) (r + 1) (fun x =>
      simplicialCochainValues (TopCat.toSSet.obj X) p A.1
          (simplexRestriction (TopCat.toSSet.obj X) 0 p (r + 1) (by omega) x) *
        simplicialCochainValues (TopCat.toSSet.obj X) q B.1
          (simplexRestriction (TopCat.toSSet.obj X) p q (r + 1) (by omega) x))) x
    refine hc.trans ?_
    exact congrArg₂ (· * ·) (hv p a _) (hv q b _)
  refine Eq.trans (b := cupChainEval (TopCat.toSSet.obj X) p q
    (a ∘ₗ (chainEquiv X p).symm.toLinearMap) (b ∘ₗ (chainEquiv X q).symm.toLinearMap) (r + 1)
    (chainEquiv X (r + 1) c.1)) ?_ (cupChainEval_chainEquiv X p q (r + 1) h a b c.1)
  rw [← hlin, cochainClass, cochainClass, rationalCupProduct_classes]
  exact rationalCohomologyClass_eval_freeClass X (r + 1) C _

section Integral

open LefschetzDuality (intCast intCast_generator)

variable {Y : Type*} [TopologicalSpace Y]

theorem exists_intCast_eq_smul (n : ℕ) (c : Chains ℚ Y n) :
    ∃ m : ℕ, 0 < m ∧ ∃ c₀ : Chains ℤ Y n, intCast ℚ n c₀ = m • c := by
  induction c using Chains.induction with
  | z => exact ⟨1, one_pos, 0, by rw [map_zero, smul_zero]⟩
  | add x y hx hy =>
    obtain ⟨a, ha, x₀, hx₀⟩ := hx
    obtain ⟨b, hb, y₀, hy₀⟩ := hy
    refine ⟨a * b, Nat.mul_pos ha hb, b • x₀ + a • y₀, ?_⟩
    rw [map_add, map_nsmul, map_nsmul, hx₀, hy₀, smul_add, smul_smul, smul_smul, mul_comm b a]
  | unit σ q =>
    refine ⟨q.den, q.den_pos, q.num • generator σ, ?_⟩
    rw [map_zsmul, intCast_generator, ← Int.cast_smul_eq_zsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ,
      smul_smul, mul_comm, Rat.mul_den_eq_num]

end Integral

end Novikov.HomotopySphere.EvenSurgery.Closing
