module

public import Novikov.CupGradedCommutative
public import Novikov.HomotopySphere.OddSurgery.Comparison
public import Novikov.LefschetzDuality.Basic
public import Novikov.HomotopySphere.EvenSurgery.Kronecker

@[expose] public section

noncomputable section

open CategoryTheory Opposite Convexity OAI.Topology.SingularHomology
open OAI.Topology.SingularHomology.Chains
open OAI.Analysis
open scoped Simplicial

namespace Novikov.HomotopySphere.EvenSurgery

open OddSurgery (simplexEquiv simplexEquiv_face)
open LefschetzDuality (Cochain coboundary capAt frontFace backFace vertexMap)

universe u

variable {X : Type u} [TopologicalSpace X]

theorem singularFunctionSimplexHomeomorph_map {l n : ℕ} (g : Fin (l + 1) → Fin (n + 1))
    (t : StdSimplex ℝ (Fin (l + 1))) :
    singularFunctionSimplexHomeomorph n (StdSimplex.map g t) =
      FunctionSimplex.stdSimplex.map g (singularFunctionSimplexHomeomorph l t) := by
  apply Subtype.ext
  funext j
  change (StdSimplex.map g t).weights j = FunOnFinite.linearMap ℝ ℝ g t.weights j
  rw [StdSimplex.weights_map, Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (by simp),
    FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.single_apply]

theorem simplexEquiv_map {l n : ℕ} (f : ⦋l⦌ ⟶ ⦋n⦌)
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    simplexEquiv (TopCat.of X) l ((TopCat.toSSet.obj (TopCat.of X)).map f.op s) =
      (simplexEquiv (TopCat.of X) n s).comp
        ⟨FunctionSimplex.stdSimplex.map f.toOrderHom,
          FunctionSimplex.stdSimplex.continuous_map _⟩ := by
  apply ContinuousMap.ext
  intro t
  obtain ⟨t, rfl⟩ := (singularFunctionSimplexHomeomorph l).surjective t
  change (TopCat.of X).toSSetObjEquiv _ ((TopCat.toSSet.obj (TopCat.of X)).map f.op s)
      ((singularFunctionSimplexHomeomorph l).symm (singularFunctionSimplexHomeomorph l t)) =
    (TopCat.of X).toSSetObjEquiv _ s ((singularFunctionSimplexHomeomorph n).symm
      (FunctionSimplex.stdSimplex.map f.toOrderHom (singularFunctionSimplexHomeomorph l t)))
  rw [Homeomorph.symm_apply_apply, ← singularFunctionSimplexHomeomorph_map,
    Homeomorph.symm_apply_apply]
  rfl

def rationalChains (X : Type u) [TopologicalSpace X] (n : ℕ) :
    Chains ℤ X n →+ freeSimplicialChain (TopCat.toSSet.obj (TopCat.of X)) n :=
  (Finsupp.mapDomain.addMonoidHom (simplexEquiv (TopCat.of X) n).symm).comp
    (Finsupp.mapRange.addMonoidHom (Int.castAddHom ℚ))

theorem rationalChains_single (n : ℕ) (s : SingularSimplex X n) (a : ℤ) :
    rationalChains X n (Finsupp.single s a) =
      Finsupp.single ((simplexEquiv (TopCat.of X) n).symm s) (a : ℚ) := by
  change Finsupp.mapDomain _ (Finsupp.mapRange _ (map_zero (Int.castAddHom ℚ))
    (Finsupp.single s a)) = _
  rw [Finsupp.mapRange_single, Finsupp.mapDomain_single]
  rfl

theorem simplexEquiv_symm_facet (n : ℕ) (i : Fin (n + 2)) (s : SingularSimplex X (n + 1)) :
    (simplexEquiv (TopCat.of X) n).symm (s.comp (facet i)) =
      (TopCat.toSSet.obj (TopCat.of X)).δ i ((simplexEquiv (TopCat.of X) (n + 1)).symm s) := by
  rw [Equiv.symm_apply_eq, simplexEquiv_face, Equiv.apply_symm_apply]

theorem freeSimplicialBoundary_rationalChains (n : ℕ) (c : Chains ℤ X (n + 1)) :
    freeSimplicialBoundary (TopCat.toSSet.obj (TopCat.of X)) n (rationalChains X (n + 1) c) =
      rationalChains X n (Chains.boundary ℤ n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | single s a =>
    have e : (Finsupp.single s a : Chains ℤ X (n + 1)) = a • generator s := by
      simp [generator]
    rw [rationalChains_single, freeSimplicialBoundary_single, e, map_smul, boundary_generator,
      Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e' : a • (-1 : ℤ) ^ i.val • generator (R := ℤ) (s.comp (facet i)) =
        Finsupp.single (s.comp (facet i)) (a * (-1) ^ i.val) := by
      simp [generator]
    rw [e', rationalChains_single, simplexEquiv_symm_facet, Finsupp.smul_single, smul_eq_mul]
    push_cast
    rw [mul_comm]

def rationalValues {k : ℕ} (φ : Cochain ℤ X k) :
    simplicialCochains (TopCat.toSSet.obj (TopCat.of X)) k :=
  fun x => (φ (generator (simplexEquiv (TopCat.of X) k x)) : ℚ)

theorem simplicialCoboundary_rationalValues {k : ℕ} (φ : Cochain ℤ X k)
    (hφ : coboundary ℤ k φ = 0) : simplicialCoboundary (rationalValues φ) = 0 := by
  funext x
  have h : φ (Chains.boundary ℤ k (generator (simplexEquiv (TopCat.of X) (k + 1) x))) = 0 :=
    LinearMap.congr_fun hφ (generator (simplexEquiv (TopCat.of X) (k + 1) x))
  rw [boundary_generator, map_sum] at h
  have h' := congrArg (Int.cast : ℤ → ℚ) h
  rw [Int.cast_sum, Int.cast_zero] at h'
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h'
  change (-1 : ℚ) ^ i.val * ((φ (generator (simplexEquiv (TopCat.of X) k
    ((TopCat.toSSet.obj (TopCat.of X)).δ i x)))) : ℚ) = _
  rw [map_smul, simplexEquiv_face, smul_eq_mul]
  push_cast
  rfl

theorem simplicialPairEval_alexanderWhitney {p q n : ℕ} (h : p + q = n) (φ : Cochain ℤ X p)
    (ψ : Cochain ℤ X q) (z : Chains ℤ X n) :
    simplicialPairEval (rationalValues φ) (rationalValues ψ)
        (alexanderWhitneyComponent (TopCat.toSSet.obj (TopCat.of X)) p q n h
          (rationalChains X n z)) = (φ (capAt ℤ p q n h ψ z) : ℚ) := by
  subst h
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, Int.cast_add]
  | single s a =>
    have e : (Finsupp.single s a : Chains ℤ X (p + q)) = a • generator s := by
      simp [generator]
    rw [rationalChains_single]
    change simplicialPairEval _ _ (Finsupp.mapDomain _ (Finsupp.single _ (a : ℚ))) =
      (φ (capAt ℤ p q (p + q) rfl ψ (Finsupp.single s a)) : ℚ)
    rw [Finsupp.mapDomain_single, simplicialPairEval_single, e, map_smul, capAt,
      linearExtend_generator, map_smul, map_smul, smul_eq_mul, smul_eq_mul, Int.cast_mul,
      Int.cast_mul]
    have front : simplexEquiv (TopCat.of X) p (simplexRestriction
        (TopCat.toSSet.obj (TopCat.of X)) 0 p (p + q) (by omega)
          ((simplexEquiv (TopCat.of X) (p + q)).symm s)) =
          s.comp (frontFace p (p + q) (by omega)) := by
      refine (simplexEquiv_map _ _).trans ?_
      rw [Equiv.apply_symm_apply]
      change s.comp (vertexMap _) = s.comp (vertexMap _)
      refine congrArg (fun g => s.comp (vertexMap g)) (funext fun i => Fin.ext ?_)
      change 0 + i.val = i.val
      omega
    have back : simplexEquiv (TopCat.of X) q (simplexRestriction
        (TopCat.toSSet.obj (TopCat.of X)) p q (p + q) (by omega)
          ((simplexEquiv (TopCat.of X) (p + q)).symm s)) =
          s.comp (backFace q (p + q) (by omega)) := by
      refine (simplexEquiv_map _ _).trans ?_
      rw [Equiv.apply_symm_apply]
      change s.comp (vertexMap _) = s.comp (vertexMap _)
      refine congrArg (fun g => s.comp (vertexMap g)) (funext fun i => Fin.ext ?_)
      change p + i.val = p + q - q + i.val
      omega
    refine (congrArg₂ (fun u v => (a : ℚ) * (((φ (generator u)) : ℚ) *
      ((ψ (generator v)) : ℚ))) front back).trans ?_
    ring

theorem cochain_cap_comm (A : Set X) {k m : ℕ} (h : k + k = m + 1) (φ ψ : Cochain ℤ X k)
    (hφ : coboundary ℤ k φ = 0) (hψ : coboundary ℤ k ψ = 0)
    (hφA : ∀ c ∈ supportedIn ℤ A k, φ c = 0)
    (z : Chains ℤ X (m + 1)) (hz : Chains.boundary ℤ m z ∈ supportedIn ℤ A m) :
    φ (capAt ℤ k k (m + 1) h ψ z) = (-1) ^ k * ψ (capAt ℤ k k (m + 1) h φ z) := by
  set S := TopCat.toSSet.obj (TopCat.of X) with hS
  set T := TopCat.toSSet.obj (TopCat.of A) with hT
  let i : T ⟶ S := TopCat.toSSet.map
    (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of A ⟶ TopCat.of X)
  obtain ⟨w, hw⟩ : Chains.boundary ℤ m z ∈ LinearMap.range (push ℤ (Chains.inclusion A) m) := by
    rw [range_push_inclusion]
    exact hz
  have hbound : freeSimplicialBoundary S m (rationalChains X (m + 1) z) =
      freeSimplicialMap i m (rationalChains A m w) := by
    rw [freeSimplicialBoundary_rationalChains, ← hw]
    clear hw
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
    | single s a =>
      have e : (Finsupp.single s a : Chains ℤ A m) = a • generator s := by simp [generator]
      have e' : push ℤ (Chains.inclusion A) m (Finsupp.single s a) =
          Finsupp.single ((Chains.inclusion A).comp s) a := by
        rw [e, map_smul, push_generator]
        simp [generator]
      rw [e', rationalChains_single, rationalChains_single, freeSimplicialMap_single]
      congr 1
  have vanish (χ : Cochain ℤ X k) (hχ : ∀ c ∈ supportedIn ℤ A k, χ c = 0) (y : T _⦋k⦌) :
      rationalValues χ (i.app _ y) = 0 := by
    have e : simplexEquiv (TopCat.of X) k (i.app _ y) =
        (Chains.inclusion A).comp (simplexEquiv (TopCat.of A) k y) :=
      ContinuousMap.ext fun t => rfl
    have hmem : generator (R := ℤ) ((Chains.inclusion A).comp (simplexEquiv (TopCat.of A) k y)) ∈
        supportedIn ℤ A k := by
      rw [← push_generator]
      exact push_inclusion_mem ℤ A _
    change ((χ (generator (simplexEquiv (TopCat.of X) k (i.app _ y)))) : ℚ) = 0
    rw [e, hχ _ hmem, Int.cast_zero]
  have hpair : ∀ v : simplicialPairChains T k k,
      simplicialPairEval (rationalValues φ) (rationalValues ψ)
        (simplicialPairMap i k k v) = 0 := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | single y r =>
      change simplicialPairEval _ _ (Finsupp.mapDomain _ (Finsupp.single y r)) = 0
      rw [Finsupp.mapDomain_single, simplicialPairEval_single]
      change r * (rationalValues φ (i.app _ y.1) * rationalValues ψ (i.app _ y.2)) = 0
      rw [vanish φ hφA, zero_mul, mul_zero]
  have he := awExchangeHomotopy_boundary m S (rationalChains X (m + 1) z)
  rw [hbound, ← awExchangeHomotopy_natural] at he
  have hf := congrArg (fun t : pairTotal S (m + 1) =>
    simplicialPairEval (rationalValues φ) (rationalValues ψ) (t k k ⟨h⟩)) he
  change simplicialPairEval (rationalValues φ) (rationalValues ψ)
      (diagonalLeftBoundary S k k
          (awExchangeHomotopy S (m + 1) (rationalChains X (m + 1) z) (k + 1) k ⟨by omega⟩) +
        (-1 : ℚ) ^ k • diagonalRightBoundary S k k
          (awExchangeHomotopy S (m + 1) (rationalChains X (m + 1) z) k (k + 1) ⟨by omega⟩) +
        simplicialPairMap i k k (awExchangeHomotopy T m (rationalChains A m w) k k ⟨h⟩)) =
    simplicialPairEval (rationalValues φ) (rationalValues ψ)
      (alexanderWhitneyComponent S k k (m + 1) h (rationalChains X (m + 1) z) -
        (-1 : ℚ) ^ (k * k) • simplicialPairSwap S k k
          (alexanderWhitneyComponent S k k (m + 1) h (rationalChains X (m + 1) z))) at hf
  rw [map_add, map_add, map_smul, map_sub, map_smul,
    simplicialPairEval_leftBoundary _ _ (simplicialCoboundary_rationalValues φ hφ),
    simplicialPairEval_rightBoundary _ _ (simplicialCoboundary_rationalValues ψ hψ),
    hpair, simplicialPairEval_swap, smul_zero, add_zero, add_zero, smul_eq_mul,
    simplicialPairEval_alexanderWhitney, simplicialPairEval_alexanderWhitney] at hf
  have hsign : (-1 : ℚ) ^ (k * k) = (-1) ^ k := by
    rcases Nat.even_or_odd k with hk | hk
    · rw [(hk.mul_right k).neg_one_pow, hk.neg_one_pow]
    · rw [(hk.mul hk).neg_one_pow, hk.neg_one_pow]
  rw [hsign] at hf
  exact_mod_cast sub_eq_zero.mp hf.symm

theorem exists_boundary_of_relative_cycleClass_eq (A : Set X) (k : ℕ)
    (a b : Chains ℤ X (k + 1))
    (ha : (supportedComplex ℤ A).projection.f (k + 1) a ∈
      (Relative.complex ℤ A).cycles (k + 1))
    (hb : (supportedComplex ℤ A).projection.f (k + 1) b ∈
      (Relative.complex ℤ A).cycles (k + 1))
    (h : (Relative.complex ℤ A).cycleClass _ ha = (Relative.complex ℤ A).cycleClass _ hb) :
    ∃ w, a - b - Chains.boundary ℤ (k + 1) w ∈ supportedIn ℤ A (k + 1) := by
  obtain ⟨q, hq⟩ := ((Relative.complex ℤ A).cycleClass_eq_iff ha hb).1 h
  obtain ⟨w, hw⟩ := (supportedComplex ℤ A).shortExact.surjective (k + 2) q
  refine ⟨w, (supportedComplex ℤ A).projection_eq_zero_iff.1 ?_⟩
  have hc : (Relative.complex ℤ A).d (k + 1) q =
      (supportedComplex ℤ A).projection.f (k + 1) (Chains.boundary ℤ (k + 1) w) := by
    rw [← hw]
    exact ((supportedComplex ℤ A).projection.comm (k + 1) w).symm
  refine (LinearMap.map_sub ((supportedComplex ℤ A).projection.f (k + 1)) _ _).trans
    (sub_eq_zero.2 ?_)
  exact (LinearMap.map_sub _ _ _).trans (hq.symm.trans hc)

theorem coboundary_coboundary (k : ℕ) (ψ : Cochain ℤ X k) :
    coboundary ℤ (k + 1) (coboundary ℤ k ψ) = 0 :=
  LinearMap.ext fun c => (congrArg ψ ((singularComplex ℤ X).d_sq k c)).trans ψ.map_zero

theorem exists_cochain_eq_coboundary_on {R : Type} [CommRing R] (A : Set X) (j : ℕ)
    (h0 : Module.Projective R (Homology R A 0))
    (hA : ∀ i, 0 < i → i < j + 2 → Subsingleton (Homology R A i))
    (φ : Cochain R X (j + 1))
    (hφ : ∀ c ∈ supportedIn R A (j + 2), φ (Chains.boundary R (j + 1) c) = 0) :
    ∃ ψ : Cochain R X j, ∀ c ∈ supportedIn R A (j + 1), φ c = coboundary R j ψ c := by
  classical
  set C := singularComplex R A with hC
  have : ∀ n, Module.Projective R (C.M n) := fun n =>
    inferInstanceAs (Module.Projective R (SingularSimplex A n →₀ R))
  obtain ⟨t, ht⟩ := exists_retraction_boundaries C (j + 2) h0 hA j (by omega)
  have : Module.Projective R (C.boundaries j) :=
    Module.Projective.of_split (C.boundaries j).subtype t (LinearMap.ext ht)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (C.d j).rangeRestrict LinearMap.id
    (C.d j).surjective_rangeRestrict
  have hs' : ∀ y : C.boundaries j, C.d j (s y) = y := fun y =>
    congrArg Subtype.val (LinearMap.congr_fun hs y)
  let ι := Chains.inclusion A
  let φA : C.M (j + 1) →ₗ[R] R := φ.comp (push R ι (j + 1))
  have hcyc : ∀ z ∈ C.cycles (j + 1), φA z = 0 := by
    intro z hz
    have h : C.cycleClass z hz = 0 := (hA (j + 1) j.succ_pos (by omega)).elim _ _
    obtain ⟨c, hc⟩ := (Submodule.Quotient.mk_eq_zero (C.boundariesInCycles (j + 1))).1 h
    change φ (push R ι (j + 1) z) = 0
    refine (congrArg (fun a => φ (push R ι (j + 1) a))
      (show z = Chains.boundary R (j + 1) c from hc.symm)).trans ?_
    exact (congrArg φ (push_boundary R ι (j + 1) c)).trans
      (hφ _ (push_inclusion_mem R A _))
  let ψA : C.M j →ₗ[R] R := (φA.comp s).comp t
  have hψA : ∀ c : C.M (j + 1), ψA (C.d j c) = φA c := by
    intro c
    have e : t (C.d j c) = (C.d j).rangeRestrict c := ht ((C.d j).rangeRestrict c)
    change φA (s (t (C.d j c))) = φA c
    rw [e, ← sub_eq_zero]
    refine (φA.map_sub _ _).symm.trans (hcyc _ ?_)
    exact (C.mem_cycles_succ j _).2 (((C.d j).map_sub _ _).trans (sub_eq_zero.2 (hs' _)))
  let r : Chains R X j →ₗ[R] Chains R A j :=
    linearExtend fun σ =>
      if h : ∀ u, σ u ∈ A then generator ⟨fun u => ⟨σ u, h u⟩, σ.continuous.subtype_mk h⟩
      else 0
  have hr : ∀ a : Chains R A j, r (push R ι j a) = a := by
    intro a
    refine LinearMap.congr_fun (show r.comp (push R ι j) = LinearMap.id from
      Chains.hom_ext fun σ => ?_) a
    have h : ∀ u, (ι.comp σ) u ∈ A := fun u => (σ u).2
    rw [LinearMap.comp_apply, push_generator, linearExtend_generator, dite_eq_left h]
    rfl
  refine ⟨ψA.comp r, fun c hc => ?_⟩
  rw [← range_push_inclusion] at hc
  obtain ⟨a, rfl⟩ := hc
  change φA a = ψA (r (Chains.boundary R j (push R ι (j + 1) a)))
  rw [← push_boundary, hr]
  exact (hψA a).symm

end Novikov.HomotopySphere.EvenSurgery
