module

public import Novikov.LefschetzDuality.Statements
public import Novikov.HomotopySphere.EvenSurgery.Commutativity

@[expose] public section

noncomputable section

open Set Function Topology OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.LefschetzDuality
open scoped Simplicial

namespace Novikov.HomotopySphere.OddSurgery.Parity

open EvenSurgery (rationalChains rationalChains_single simplexEquiv_symm_facet
  freeSimplicialBoundary_rationalChains simplexEquiv_map)

universe u

variable {X : Type u} [TopologicalSpace X]

lemma exists_intCast (n : ℕ) (c : Chains ℚ X n) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ d : Chains ℤ X n, intCast ℚ n d = (N : ℚ) • c := by
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨1, one_ne_zero, 0, by rw [map_zero, smul_zero]⟩
  | add a b ha hb =>
    obtain ⟨N, hN, d, hd⟩ := ha
    obtain ⟨M, hM, e, he⟩ := hb
    refine ⟨N * M, mul_ne_zero hN hM, M • d + N • e, ?_⟩
    rw [map_add, map_nsmul, map_nsmul, hd, he, ← Nat.cast_smul_eq_nsmul ℚ M,
      ← Nat.cast_smul_eq_nsmul ℚ N, smul_smul, smul_smul, smul_add, Nat.cast_mul,
      mul_comm (M : ℚ)]
  | single σ a =>
    refine ⟨a.den, a.den_nz, Finsupp.single σ a.num, ?_⟩
    change Finsupp.mapRange (Int.castAddHom ℚ) (map_zero _) (Finsupp.single σ a.num) = _
    rw [Finsupp.mapRange_single, Finsupp.smul_single, smul_eq_mul]
    exact congrArg _ (Rat.den_mul_eq_num a).symm

lemma injective_intCast (n : ℕ) : Injective (intCast (X := X) ℚ n) := fun a b h => by
  refine Finsupp.ext fun σ => ?_
  have := DFunLike.congr_fun h σ
  exact Int.cast_injective (α := ℚ) this

lemma subsingleton_rational {n : ℕ}
    (h : ∀ a : Homology ℤ X n, ∃ N : ℕ, N ≠ 0 ∧ N • a = 0) : Subsingleton (Homology ℚ X n) := by
  refine ((singularComplex ℚ X).subsingleton_homology_iff n).2 fun z hz => ?_
  obtain ⟨N, hN, d, hd⟩ := exists_intCast n (show Chains ℚ X n from z)
  have hdc : (show (singularComplex ℤ X).M n from d) ∈ (singularComplex ℤ X).cycles n := by
    cases n with
    | zero => exact Complex.mem_cycles_zero _ _
    | succ m =>
      change Chains.boundary ℤ m d = 0
      refine injective_intCast m ((intCast_boundary ℚ d).trans ?_)
      refine (congrArg (Chains.boundary ℚ m) hd).trans ?_
      rw [map_smul, map_zero]
      exact (congrArg ((N : ℚ) • ·) (show Chains.boundary ℚ m z = 0 from hz)).trans
        (smul_zero _)
  obtain ⟨M, hM, h0⟩ := h ((singularComplex ℤ X).cycleClass _ hdc)
  obtain ⟨b, hb⟩ : ∃ b : Chains ℤ X (n + 1), Chains.boundary ℤ n b = (M : ℤ) • d :=
    ((singularComplex ℤ X).cycleClass_eq_zero_iff (Submodule.smul_mem _ (M : ℤ) hdc)).1
      ((Complex.cycleClass_smul _ _ hdc).trans ((natCast_zsmul _ _).trans h0))
  have hMN : ((M : ℚ) * N) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 hM) (Nat.cast_ne_zero.2 hN)
  have e : Chains.boundary ℚ n (intCast ℚ (n + 1) b) =
      ((M : ℚ) * N) • (show Chains ℚ X n from z) := by
    rw [← intCast_boundary, hb, map_zsmul, hd, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast,
      smul_smul]
  refine ⟨((M : ℚ) * N)⁻¹ • intCast ℚ (n + 1) b, ?_⟩
  change Chains.boundary ℚ n (((M : ℚ) * N)⁻¹ • intCast ℚ (n + 1) b) =
    (show Chains ℚ X n from z)
  rw [map_smul, e, inv_smul_smul₀ hMN]

lemma exists_cocycle (r : ℕ) (f : Homology ℚ X r →ₗ[ℚ] ℚ) :
    ∃ φ : Cochain ℚ X r, coboundary ℚ r φ = 0 ∧
      ∀ (c : Chains ℚ X r) (hc : c ∈ (singularComplex ℚ X).cycles r),
        φ c = f ((singularComplex ℚ X).cycleClass c hc) := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (f.comp ((singularComplex ℚ X).quotientMap r))
  have key (c : Chains ℚ X r) (hc : c ∈ (singularComplex ℚ X).cycles r) :
      g c = f ((singularComplex ℚ X).cycleClass c hc) :=
    LinearMap.congr_fun hg ⟨c, hc⟩
  refine ⟨g, LinearMap.ext fun w => ?_, key⟩
  have hc : Chains.boundary ℚ r w ∈ (singularComplex ℚ X).cycles r :=
    (singularComplex ℚ X).d_mem_cycles r w
  change g (Chains.boundary ℚ r w) = 0
  rw [key _ hc, ((singularComplex ℚ X).cycleClass_eq_zero_iff hc).2 ⟨w, rfl⟩, map_zero]

lemma exists_coboundary_eq (A : Set X) (j : ℕ) (φ : Cochain ℚ X (j + 1))
    (h : ∀ c : Chains ℚ X (j + 1), Chains.boundary ℚ j c ∈ supportedIn ℚ A j → φ c = 0) :
    ∃ ψ : Cochain ℚ X j, (∀ c ∈ supportedIn ℚ A j, ψ c = 0) ∧ coboundary ℚ j ψ = φ := by
  let d : Chains ℚ X (j + 1) →ₗ[ℚ] (Chains ℚ X j ⧸ supportedIn ℚ A j) :=
    (supportedIn ℚ A j).mkQ.comp (Chains.boundary ℚ j)
  have hker : LinearMap.ker d ≤ LinearMap.ker φ := fun c hc =>
    h c ((Submodule.Quotient.mk_eq_zero _).1 hc)
  obtain ⟨g, hg⟩ := LinearMap.exists_extend
    (((LinearMap.ker d).liftQ φ hker).comp d.quotKerEquivRange.symm.toLinearMap)
  refine ⟨g.comp (supportedIn ℚ A j).mkQ, fun c hc => ?_, LinearMap.ext fun w => ?_⟩
  · change g ((supportedIn ℚ A j).mkQ c) = 0
    rw [show (supportedIn ℚ A j).mkQ c = 0 from (Submodule.Quotient.mk_eq_zero _).2 hc, map_zero]
  · change g (d w) = φ w
    have e := LinearMap.congr_fun hg ⟨d w, LinearMap.mem_range_self d w⟩
    refine e.trans ?_
    change (LinearMap.ker d).liftQ φ hker (d.quotKerEquivRange.symm ⟨d w, _⟩) = φ w
    rw [show (⟨d w, LinearMap.mem_range_self d w⟩ : LinearMap.range d) =
      d.quotKerEquivRange (Submodule.Quotient.mk w) from Subtype.ext rfl,
      LinearEquiv.symm_apply_apply]
    rfl

lemma subsingleton_relative (A : Set X) (m : ℕ) [Subsingleton (Homology ℚ X (m + 1))]
    [Subsingleton (Homology ℚ A m)] : Subsingleton (Relative.Homology ℚ A (m + 1)) := by
  refine subsingleton_of_forall_eq 0 fun z => ?_
  have : Subsingleton ((supportedComplex ℚ A).complex.Homology m) :=
    (Relative.subspaceEquiv ℚ A m).symm.injective.subsingleton
  obtain ⟨x, rfl⟩ :=
    ((supportedComplex ℚ A).shortExact.exact_right m z).1 (Subsingleton.elim _ _)
  rw [Subsingleton.elim x 0, map_zero]

lemma exists_boundary_of_subsingleton_relative (A : Set X) (j : ℕ)
    [Subsingleton (Relative.Homology ℚ A j)] (c : Chains ℚ X j)
    (hc : (supportedComplex ℚ A).projection.f j c ∈ (Relative.complex ℚ A).cycles j) :
    ∃ w : Chains ℚ X (j + 1), c - Chains.boundary ℚ j w ∈ supportedIn ℚ A j :=
  (supportedComplex ℚ A).projection_mem_boundaries.1
    (((Relative.complex ℚ A).cycleClass_eq_zero_iff hc).1 (Subsingleton.elim _ _))

theorem subsingleton_homology_of_duality [T2Space X] [CompactSpace X] {A : Set X} {n j p : ℕ}
    (hcol : IsCollaredManifold n A) {z : Chains ℤ X (n + 1)} (hz : IsFundamentalChain A n z)
    (h : p + (j + 1) = n + 1) [Subsingleton (Relative.Homology ℚ A (j + 1))] :
    Subsingleton (Homology ℚ X p) := by
  obtain ⟨D, -⟩ := exists_lefschetzDuality_relative ℚ hcol hz p (j + 1) h
  have : Subsingleton (CompactCohomology ℚ A (j + 1)) := by
    refine subsingleton_of_forall_eq 0 fun a => ?_
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    have hφ : coboundary ℚ (j + 1) φ.1 = 0 := LinearMap.mem_ker.1 φ.2.2
    obtain ⟨ψ, hψ, e⟩ := exists_coboundary_eq A j φ.1 fun c hc => by
      obtain ⟨w, hw⟩ := exists_boundary_of_subsingleton_relative A (j + 1) c
        ((supportedComplex ℚ A).projection_mem_cycles.2 hc)
      have h1 : φ.1 (Chains.boundary ℚ (j + 1) w) = 0 := LinearMap.congr_fun hφ w
      have h2 := φ.2.1.1 _ hw
      rwa [map_sub, h1, sub_zero] at h2
    exact (Submodule.Quotient.mk_eq_zero _).2
      ⟨ψ, ⟨hψ, univ, isCompact_univ, vanishes_compl_univ ℚ ψ⟩, e⟩
  exact D.symm.injective.subsingleton

def rationalValues {k : ℕ} (φ : Cochain ℚ X k) :
    simplicialCochains (TopCat.toSSet.obj (TopCat.of X)) k :=
  fun x => φ (generator (simplexEquiv (TopCat.of X) k x))

theorem simplicialCoboundary_rationalValues {k : ℕ} (φ : Cochain ℚ X k)
    (hφ : coboundary ℚ k φ = 0) : simplicialCoboundary (rationalValues φ) = 0 := by
  funext x
  have h : φ (Chains.boundary ℚ k (generator (simplexEquiv (TopCat.of X) (k + 1) x))) = 0 :=
    LinearMap.congr_fun hφ (generator (simplexEquiv (TopCat.of X) (k + 1) x))
  rw [boundary_generator, map_sum] at h
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  change (-1 : ℚ) ^ i.val * φ (generator (simplexEquiv (TopCat.of X) k
    ((TopCat.toSSet.obj (TopCat.of X)).δ i x))) = _
  rw [map_smul, simplexEquiv_face, smul_eq_mul]

theorem simplicialPairEval_alexanderWhitney {p q n : ℕ} (h : p + q = n) (φ : Cochain ℚ X p)
    (ψ : Cochain ℚ X q) (z : Chains ℤ X n) :
    simplicialPairEval (rationalValues φ) (rationalValues ψ)
        (alexanderWhitneyComponent (TopCat.toSSet.obj (TopCat.of X)) p q n h
          (rationalChains X n z)) = φ (capAt ℚ p q n h ψ (intCast ℚ n z)) := by
  subst h
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s a =>
    have e : (Finsupp.single s a : Chains ℤ X (p + q)) = a • generator s := by
      simp [generator]
    rw [rationalChains_single]
    change simplicialPairEval _ _ (Finsupp.mapDomain _ (Finsupp.single _ (a : ℚ))) =
      φ (capAt ℚ p q (p + q) rfl ψ (intCast ℚ (p + q) (Finsupp.single s a)))
    rw [Finsupp.mapDomain_single, simplicialPairEval_single, e, intCast_smul_generator, map_smul,
      capAt, linearExtend_generator, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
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
    refine (congrArg₂ (fun u v => (a : ℚ) * (φ (generator u) * ψ (generator v)))
      front back).trans ?_
    ring

theorem cochain_cap_comm (A : Set X) {k m : ℕ} (h : k + k = m + 1) (φ ψ : Cochain ℚ X k)
    (hφ : coboundary ℚ k φ = 0) (hψ : coboundary ℚ k ψ = 0)
    (hφA : ∀ c ∈ supportedIn ℚ A k, φ c = 0)
    (z : Chains ℤ X (m + 1)) (hz : Chains.boundary ℤ m z ∈ supportedIn ℤ A m) :
    φ (capAt ℚ k k (m + 1) h ψ (intCast ℚ (m + 1) z)) =
      (-1) ^ k * ψ (capAt ℚ k k (m + 1) h φ (intCast ℚ (m + 1) z)) := by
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
  have vanish (χ : Cochain ℚ X k) (hχ : ∀ c ∈ supportedIn ℚ A k, χ c = 0) (y : T _⦋k⦌) :
      rationalValues χ (i.app _ y) = 0 := by
    have e : simplexEquiv (TopCat.of X) k (i.app _ y) =
        (Chains.inclusion A).comp (simplexEquiv (TopCat.of A) k y) :=
      ContinuousMap.ext fun t => rfl
    have hmem : generator (R := ℚ) ((Chains.inclusion A).comp (simplexEquiv (TopCat.of A) k y)) ∈
        supportedIn ℚ A k := by
      rw [← push_generator]
      exact push_inclusion_mem ℚ A _
    change χ (generator (simplexEquiv (TopCat.of X) k (i.app _ y))) = 0
    rw [e, hχ _ hmem]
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
  exact sub_eq_zero.mp hf.symm

theorem false_of_skew_pairing [T2Space X] [CompactSpace X] {A : Set X} {n j : ℕ}
    (hcol : IsCollaredManifold n A) {z : Chains ℤ X (n + 1)} (hz : IsFundamentalChain A n z)
    (h : (j + 1) + (j + 1) = n + 1) (hodd : Odd (j + 1)) (x : Homology ℚ X (j + 1)) (hx0 : x ≠ 0)
    (hspan : ∀ y : Homology ℚ X (j + 1), ∃ a : ℚ, y = a • x)
    (hsurj : Surjective ((supportedComplex ℚ A).projection.homologyMap (j + 1))) : False := by
  obtain ⟨D, hD⟩ := exists_lefschetzDuality_relative ℚ hcol hz (j + 1) (j + 1) h
  obtain ⟨E, hE⟩ := exists_lefschetzDuality_absolute ℚ hcol hz (j + 1) (j + 1) h
  obtain ⟨ψ, hψ⟩ := Submodule.Quotient.mk_surjective _ (D.symm x)
  obtain ⟨hc, hDψ⟩ := hD ψ
  have hx : x = (singularComplex ℚ X).cycleClass _ hc :=
    (D.apply_symm_apply x).symm.trans ((congrArg D hψ.symm).trans hDψ)
  have hcocycle : coboundary ℚ (j + 1) ψ.1 = 0 := LinearMap.mem_ker.1 ψ.2.2
  have h0 : ψ.1 (capAt ℚ (j + 1) (j + 1) (n + 1) h ψ.1 (intCast ℚ (n + 1) z)) = 0 := by
    have e := cochain_cap_comm A h ψ.1 ψ.1 hcocycle hcocycle ψ.2.1.1 z hz.boundary_mem
    rw [hodd.neg_one_pow, neg_one_mul] at e
    linarith
  have hcycles : ∀ c : Chains ℚ X (j + 1),
      Chains.boundary ℚ j c ∈ supportedIn ℚ (∅ : Set X) j → ψ.1 c = 0 := by
    intro c hcb
    rw [EvenSurgery.supportedIn_empty_eq_bot, Submodule.mem_bot] at hcb
    have hcc : (show (singularComplex ℚ X).M (j + 1) from c) ∈
        (singularComplex ℚ X).cycles (j + 1) := hcb
    obtain ⟨a, ha⟩ := hspan ((singularComplex ℚ X).cycleClass c hcc)
    obtain ⟨w, hw⟩ := ((singularComplex ℚ X).cycleClass_eq_iff hcc (Submodule.smul_mem _ a hc)).1
      (ha.trans ((congrArg (a • ·) hx).trans (Complex.cycleClass_smul _ _ hc).symm))
    have h1 : ψ.1 (Chains.boundary ℚ (j + 1) w) = 0 := LinearMap.congr_fun hcocycle w
    have e := congrArg ψ.1 (show Chains.boundary ℚ (j + 1) w = c - a •
      capAt ℚ (j + 1) (j + 1) (n + 1) h ψ.1 (intCast ℚ (n + 1) z) from hw)
    rw [h1, map_sub, map_smul, h0, smul_zero, sub_zero] at e
    exact e.symm
  obtain ⟨χ, -, hχ⟩ := exists_coboundary_eq ∅ j ψ.1 hcycles
  let ψ' : compactCocycles ℚ (∅ : Set X) (j + 1) :=
    ⟨ψ.1, by rw [EvenSurgery.compactCochains_empty]; exact Submodule.mem_top, ψ.2.2⟩
  have hψ' : compactClass ℚ ψ' = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2
      ⟨χ, by rw [EvenSurgery.compactCochains_empty]; exact Submodule.mem_top, hχ⟩
  obtain ⟨hc', hEψ⟩ := hE ψ'
  have hx' : (supportedComplex ℚ A).projection.homologyMap (j + 1) x = 0 := by
    refine (congrArg _ hx).trans ?_
    refine ((supportedComplex ℚ A).projection.homologyMap_cycleClass hc).trans ?_
    exact hEψ.symm.trans ((congrArg E hψ').trans (map_zero E))
  have hzero : Subsingleton (Relative.Homology ℚ A (j + 1)) := by
    refine subsingleton_of_forall_eq 0 fun y => ?_
    obtain ⟨y', rfl⟩ := hsurj y
    obtain ⟨a, rfl⟩ := hspan y'
    rw [map_smul, hx', smul_zero]
  have : Subsingleton (CompactCohomology ℚ (∅ : Set X) (j + 1)) := E.injective.subsingleton
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℚ hx0
  obtain ⟨φ, hφ, hval⟩ := exists_cocycle (j + 1) f
  let φ' : compactCocycles ℚ (∅ : Set X) (j + 1) :=
    ⟨φ, by rw [EvenSurgery.compactCochains_empty]; exact Submodule.mem_top, LinearMap.mem_ker.2 hφ⟩
  have h1 : φ ∈ compactCoboundaries ℚ (∅ : Set X) (j + 1) :=
    (Submodule.Quotient.mk_eq_zero ((compactCoboundaries ℚ (∅ : Set X) (j + 1)).comap
      (compactCocycles ℚ (∅ : Set X) (j + 1)).subtype)).1
      (Subsingleton.elim (compactClass ℚ φ') 0)
  obtain ⟨χ', -, hχ'⟩ := h1
  have h2 := hval _ hc
  rw [← hx] at h2
  refine hf (h2.symm.trans ?_)
  rw [← hχ']
  change χ' (Chains.boundary ℚ j (capAt ℚ (j + 1) (j + 1) (n + 1) h ψ.1
    (intCast ℚ (n + 1) z))) = 0
  rw [show Chains.boundary ℚ j (capAt ℚ (j + 1) (j + 1) (n + 1) h ψ.1
    (intCast ℚ (n + 1) z)) = 0 from hc, map_zero]

end Novikov.HomotopySphere.OddSurgery.Parity
