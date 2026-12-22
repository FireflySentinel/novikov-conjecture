module

public import Novikov.HomotopySphere.EvenSurgery.Commutativity
public import Mathlib.Topology.Instances.AddCircle.Defs

@[expose] public section

noncomputable section

open CategoryTheory Opposite OAI.Topology.SingularHomology
open OAI.Topology.SingularHomology.Chains
open scoped Classical Simplicial

namespace Novikov

universe u

def integralChains (β : Type u) : AddSubgroup (β →₀ ℚ) :=
  (Finsupp.mapRange.addMonoidHom (Int.castAddHom ℚ)).range

lemma lmapDomain_mem_integralChains {β γ : Type u} (f : β → γ) {z : β →₀ ℚ}
    (h : z ∈ integralChains β) : Finsupp.lmapDomain ℚ ℚ f z ∈ integralChains γ := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨Finsupp.mapDomain f w,
    (Finsupp.mapDomain_mapRange f w (Int.castAddHom ℚ) (map_zero _) (map_add _)).symm⟩

lemma single_mem_integralChains {β : Type u} (b : β) (a : ℤ) :
    Finsupp.single b (a : ℚ) ∈ integralChains β :=
  ⟨Finsupp.single b a, Finsupp.mapRange_single (hf := map_zero (Int.castAddHom ℚ))⟩

lemma simplicialPairEval_mem_range {S : SSet.{u}} {p q : ℕ} (φ : simplicialCochains S p)
    (ψ : simplicialCochains S q) (hφ : ∀ x, φ x ∈ (Int.castAddHom ℚ).range)
    (hψ : ∀ x, ψ x ∈ (Int.castAddHom ℚ).range) {w : simplicialPairChains S p q}
    (hw : w ∈ integralChains _) :
    simplicialPairEval φ ψ w ∈ (Int.castAddHom ℚ).range := by
  obtain ⟨v, rfl⟩ := hw
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add]
    exact add_mem ha hb
  | single x a =>
    obtain ⟨m, hm⟩ := hφ x.1
    obtain ⟨n, hn⟩ := hψ x.2
    rw [Finsupp.mapRange.addMonoidHom_apply,
      Finsupp.mapRange_single (hf := map_zero (Int.castAddHom ℚ)), simplicialPairEval_single,
      ← hm, ← hn]
    exact ⟨a * (m * n), by simp⟩

def IsIntegralTotal {S : SSet.{u}} {n : ℕ} (z : pairTotal S n) : Prop :=
  ∀ p q h, z p q h ∈ integralChains _

namespace IsIntegralTotal

variable {S T : SSet.{u}} {n : ℕ}

lemma zero : IsIntegralTotal (0 : pairTotal S n) := fun _ _ _ => zero_mem _

lemma add {z w : pairTotal S n} (hz : IsIntegralTotal z) (hw : IsIntegralTotal w) :
    IsIntegralTotal (z + w) := fun p q h => add_mem (hz p q h) (hw p q h)

lemma sub {z w : pairTotal S n} (hz : IsIntegralTotal z) (hw : IsIntegralTotal w) :
    IsIntegralTotal (z - w) := fun p q h => sub_mem (hz p q h) (hw p q h)

lemma zsmul {z : pairTotal S n} (hz : IsIntegralTotal z) (a : ℤ) :
    IsIntegralTotal ((a : ℚ) • z) := fun p q h => by
  change (a : ℚ) • z p q h ∈ integralChains _
  rw [Int.cast_smul_eq_zsmul]
  exact zsmul_mem (hz p q h) a

lemma map (f : S ⟶ T) {z : pairTotal S n} (hz : IsIntegralTotal z) :
    IsIntegralTotal (pairTotalMap f n z) := fun p q h =>
  lmapDomain_mem_integralChains (Prod.map (f.app _) (f.app _)) (hz p q h)

lemma swap {z : pairTotal S n} (hz : IsIntegralTotal z) :
    IsIntegralTotal (pairTotalSwap S n z) := fun p q h => by
  have h1 := lmapDomain_mem_integralChains Prod.swap
    (hz q p ⟨by have := h.down; omega⟩)
  change (-1 : ℚ) ^ (p * q) • simplicialPairSwap S q p (z q p ⟨by have := h.down; omega⟩) ∈
    integralChains _
  rcases neg_one_pow_eq_or ℚ (p * q) with e | e
  · rw [e, one_smul]
    exact h1
  · rw [e, neg_one_smul]
    exact neg_mem h1

lemma cone {m : ℕ} {z : pairTotal (Δ[m] : SSet.{u}) n} (hz : IsIntegralTotal z) :
    IsIntegralTotal (pairTotalCone m n z) := fun p q h => by
  cases p with
  | zero =>
    cases q with
    | zero => exact absurd h.down (by omega)
    | succ q =>
      rw [pairTotalCone_zero_succ]
      exact lmapDomain_mem_integralChains _ (lmapDomain_mem_integralChains _ (hz 0 q _))
  | succ p =>
    rw [pairTotalCone_succ]
    exact lmapDomain_mem_integralChains _ (hz p q _)

end IsIntegralTotal

lemma awExchangeDifference_isIntegral (S : SSet.{u}) (n : ℕ) {z : freeSimplicialChain S n}
    (hz : z ∈ integralChains _) : IsIntegralTotal (awExchangeDifference S n z) := by
  have h : IsIntegralTotal (alexanderWhitneyTotal S n z) := fun p q h =>
    lmapDomain_mem_integralChains _ hz
  exact h.sub h.swap

lemma freeSimplicialBoundary_mem_integralChains (S : SSet.{u}) (n : ℕ)
    {z : freeSimplicialChain S (n + 1)} (hz : z ∈ integralChains _) :
    freeSimplicialBoundary S n z ∈ integralChains _ := by
  have e : freeSimplicialBoundary S n z =
      ∑ i : Fin (n + 2), (-1 : ℚ) ^ i.val • Finsupp.lmapDomain ℚ ℚ (S.δ i) z := by
    clear hz
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, smul_add, Finset.sum_add_distrib]
    | single x r =>
      rw [freeSimplicialBoundary_single]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [e]
  refine sum_mem fun i _ => ?_
  have h := lmapDomain_mem_integralChains (S.δ i) hz
  rcases neg_one_pow_eq_or ℚ i.val with e' | e'
  · rw [e', one_smul]
    exact h
  · rw [e', neg_one_smul]
    exact neg_mem h

lemma modelPairOperator_isIntegral (S : SSet.{u}) (n k : ℕ)
    {v : pairTotal (Δ[n] : SSet.{u}) k} (hv : IsIntegralTotal v) {z : freeSimplicialChain S n}
    (hz : z ∈ integralChains _) : IsIntegralTotal (modelPairOperator S n k v z) := by
  obtain ⟨w, rfl⟩ := hz
  induction w using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, map_zero]
    exact IsIntegralTotal.zero
  | add a b ha hb =>
    rw [map_add, map_add]
    exact ha.add hb
  | single x a =>
    rw [Finsupp.mapRange.addMonoidHom_apply,
      Finsupp.mapRange_single (hf := map_zero (Int.castAddHom ℚ)), modelPairOperator_single]
    exact (hv.map _).zsmul a

lemma standardTopSimplex_mem_integralChains (n : ℕ) :
    (Finsupp.single (standardTopSimplex.{u} n) 1 : freeSimplicialChain Δ[n] n) ∈
      integralChains _ := by
  have h := single_mem_integralChains (standardTopSimplex.{u} n) 1
  rwa [Int.cast_one] at h

lemma awExchangeModel_isIntegral (n : ℕ) : IsIntegralTotal (awExchangeModel.{u} n) := by
  induction n with
  | zero => exact IsIntegralTotal.zero
  | succ n ih =>
    have h1 := awExchangeDifference_isIntegral Δ[n + 1] (n + 1)
      (standardTopSimplex_mem_integralChains.{u} (n + 1))
    have h2 := modelPairOperator_isIntegral Δ[n + 1] n (n + 1) ih
      (freeSimplicialBoundary_mem_integralChains Δ[n + 1] n
        (standardTopSimplex_mem_integralChains.{u} (n + 1)))
    exact (h1.sub h2).cone

lemma awExchangeHomotopy_isIntegral (S : SSet.{u}) (n : ℕ) {z : freeSimplicialChain S n}
    (hz : z ∈ integralChains _) : IsIntegralTotal (awExchangeHomotopy S n z) :=
  modelPairOperator_isIntegral S n (n + 1) (awExchangeModel_isIntegral n) hz

end Novikov

namespace Novikov.HomotopySphere.OddSurgery

open OddSurgery (simplexEquiv simplexEquiv_face)
open EvenSurgery (rationalChains rationalChains_single rationalValues
  simplicialPairEval_alexanderWhitney freeSimplicialBoundary_rationalChains simplexEquiv_map)
open LefschetzDuality (Cochain coboundary capAt compactCochains compactCocycles CompactCohomology
  compactClass)

universe u

variable {X : Type u} [TopologicalSpace X]

lemma rationalChains_mem_integralChains (n : ℕ) (z : Chains ℤ X n) :
    rationalChains X n z ∈ integralChains _ :=
  lmapDomain_mem_integralChains (simplexEquiv (TopCat.of X) n).symm ⟨z, rfl⟩

lemma rationalValues_mem_range {k : ℕ} (φ : Cochain ℤ X k)
    (x : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌) :
    rationalValues φ x ∈ (Int.castAddHom ℚ).range :=
  ⟨_, rfl⟩

lemma rationalValues_zsmul {k : ℕ} (N : ℤ) (φ : Cochain ℤ X k) :
    rationalValues (N • φ) = (N : ℚ) • rationalValues φ := by
  funext x
  change (((N • φ) (generator (simplexEquiv (TopCat.of X) k x)) : ℤ) : ℚ) =
    (N : ℚ) * (φ (generator (simplexEquiv (TopCat.of X) k x)) : ℚ)
  rw [LinearMap.smul_apply, smul_eq_mul, Int.cast_mul]

lemma simplicialCoboundary_rationalValues_eq {k : ℕ} (φ : Cochain ℤ X k) :
    simplicialCoboundary (rationalValues φ) = rationalValues (coboundary ℤ k φ) := by
  funext x
  change _ = ((φ (Chains.boundary ℤ k (generator (simplexEquiv (TopCat.of X) (k + 1) x))) : ℤ) : ℚ)
  rw [boundary_generator, map_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (-1 : ℚ) ^ i.val * ((φ (generator (simplexEquiv (TopCat.of X) k
    ((TopCat.toSSet.obj (TopCat.of X)).δ i x)))) : ℚ) = _
  rw [map_smul, simplexEquiv_face, smul_eq_mul]
  push_cast
  rfl

lemma simplicialPairEval_diagonalLeftBoundary {S : SSet.{u}} {p q : ℕ}
    (φ : simplicialCochains S p) (ψ : simplicialCochains S q)
    (w : simplicialPairChains S (p + 1) q) :
    simplicialPairEval φ ψ (diagonalLeftBoundary S p q w) =
      simplicialPairEval (simplicialCoboundary φ) ψ w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single z r =>
    simp only [diagonalLeftBoundary, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, diagonalLeftFace,
      simplicialPairEval_single, smul_eq_mul, simplicialCoboundary]
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

lemma simplicialPairEval_diagonalRightBoundary {S : SSet.{u}} {p q : ℕ}
    (φ : simplicialCochains S p) (ψ : simplicialCochains S q)
    (w : simplicialPairChains S p (q + 1)) :
    simplicialPairEval φ ψ (diagonalRightBoundary S p q w) =
      simplicialPairEval φ (simplicialCoboundary ψ) w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single z r =>
    simp only [diagonalRightBoundary, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, diagonalRightFace,
      simplicialPairEval_single, smul_eq_mul, simplicialCoboundary]
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

lemma simplicialPairEval_zsmul_right {S : SSet.{u}} {p q : ℕ} (φ : simplicialCochains S p)
    (ψ : simplicialCochains S q) (a : ℚ) (w : simplicialPairChains S p q) :
    simplicialPairEval φ (a • ψ) w = a * simplicialPairEval φ ψ w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, mul_add]
  | single z r =>
    rw [simplicialPairEval_single, simplicialPairEval_single, Pi.smul_apply, smul_eq_mul]
    ring

lemma simplicialPairEval_zero_left {S : SSet.{u}} {p q : ℕ} (ψ : simplicialCochains S q)
    (w : simplicialPairChains S p q) : simplicialPairEval 0 ψ w = 0 := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, add_zero]
  | single z r => rw [simplicialPairEval_single, Pi.zero_apply, zero_mul, mul_zero]

lemma exists_freeSimplicialBoundary_eq_map (A : Set X) (m : ℕ) (z : Chains ℤ X (m + 1))
    (hz : Chains.boundary ℤ m z ∈ supportedIn ℤ A m) :
    ∃ w : Chains ℤ A m,
      freeSimplicialBoundary (TopCat.toSSet.obj (TopCat.of X)) m (rationalChains X (m + 1) z) =
        freeSimplicialMap (TopCat.toSSet.map
          (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of A ⟶ TopCat.of X)) m
          (rationalChains A m w) := by
  obtain ⟨w, hw⟩ : Chains.boundary ℤ m z ∈ LinearMap.range (push ℤ (Chains.inclusion A) m) := by
    rw [range_push_inclusion]
    exact hz
  refine ⟨w, ?_⟩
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

lemma simplicialPairEval_map_eq_zero (A : Set X) {p q : ℕ} (φ : Cochain ℤ X p)
    (hφ : ∀ c ∈ supportedIn ℤ A p, φ c = 0) (ψ : simplicialCochains _ q)
    (v : simplicialPairChains (TopCat.toSSet.obj (TopCat.of A)) p q) :
    simplicialPairEval (rationalValues φ) ψ
      (simplicialPairMap (TopCat.toSSet.map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of A ⟶ TopCat.of X))
          p q v) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | single y r =>
    change simplicialPairEval _ _ (Finsupp.mapDomain _ (Finsupp.single y r)) = 0
    rw [Finsupp.mapDomain_single, simplicialPairEval_single]
    have e : simplexEquiv (TopCat.of X) p ((TopCat.toSSet.map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
          TopCat.of A ⟶ TopCat.of X)).app _ y.1) =
        (Chains.inclusion A).comp (simplexEquiv (TopCat.of A) p y.1) :=
      ContinuousMap.ext fun t => rfl
    have hmem : generator (R := ℤ)
        ((Chains.inclusion A).comp (simplexEquiv (TopCat.of A) p y.1)) ∈ supportedIn ℤ A p := by
      rw [← push_generator]
      exact push_inclusion_mem ℤ A _
    have h0 : rationalValues φ ((TopCat.toSSet.map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
          TopCat.of A ⟶ TopCat.of X)).app _ y.1) = 0 := by
      change ((φ (generator (simplexEquiv (TopCat.of X) p _)) : ℤ) : ℚ) = 0
      rw [e, hφ _ hmem, Int.cast_zero]
    rw [Prod.map_fst, h0, zero_mul, mul_zero]

lemma capAt_zsmul {p q r : ℕ} (h : p + q = r) (a : ℤ) (φ : Cochain ℤ X q) (c : Chains ℤ X r) :
    capAt ℤ p q r h (a • φ) c = a • capAt ℤ p q r h φ c := by
  have e : capAt ℤ p q r h (a • φ) = a • capAt ℤ p q r h φ :=
    Chains.hom_ext fun σ => by
      rw [LinearMap.smul_apply]
      unfold capAt
      rw [linearExtend_generator, linearExtend_generator, LinearMap.smul_apply, smul_eq_mul,
        mul_smul]
  exact LinearMap.congr_fun e c

theorem cochain_cup_leibniz (A : Set X) {k : ℕ} (ψ₁ ψ₂ : Cochain ℤ X k)
    (hψ : ∀ c ∈ supportedIn ℤ A k, ψ₁ c = 0) (z : Chains ℤ X (k + k + 1))
    (hz : Chains.boundary ℤ (k + k) z ∈ supportedIn ℤ A (k + k)) :
    coboundary ℤ k ψ₁ (capAt ℤ (k + 1) k (k + k + 1) (by omega) ψ₂ z) +
      (-1) ^ k * ψ₁ (capAt ℤ k (k + 1) (k + k + 1) (by omega) (coboundary ℤ k ψ₂) z) = 0 := by
  obtain ⟨w, hw⟩ := exists_freeSimplicialBoundary_eq_map A (k + k) z hz
  set S := TopCat.toSSet.obj (TopCat.of X)
  let i : TopCat.toSSet.obj (TopCat.of A) ⟶ S := TopCat.toSSet.map
    (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of A ⟶ TopCat.of X)
  have h := LinearMap.congr_fun (alexanderWhitney_boundary S k k) (rationalChains X (k + k + 1) z)
  have hnat : alexanderWhitneyComponent S k k (k + k) rfl
      (freeSimplicialMap i (k + k) (rationalChains A (k + k) w)) =
      simplicialPairMap i k k (alexanderWhitneyComponent _ k k (k + k) rfl
        (rationalChains A (k + k) w)) :=
    (congrFun (congrFun (congrFun
      (alexanderWhitneyTotal_natural i (k + k) (rationalChains A (k + k) w)) k) k) ⟨rfl⟩).symm
  rw [LinearMap.comp_apply, hw] at h
  have h' := congrArg (simplicialPairEval (rationalValues ψ₁) (rationalValues ψ₂))
    (hnat.symm.trans h)
  rw [simplicialPairEval_map_eq_zero A ψ₁ hψ, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, map_add, map_smul,
    simplicialPairEval_diagonalLeftBoundary, simplicialPairEval_diagonalRightBoundary,
    simplicialCoboundary_rationalValues_eq, simplicialCoboundary_rationalValues_eq,
    simplicialPairEval_alexanderWhitney, simplicialPairEval_alexanderWhitney,
    smul_eq_mul] at h'
  exact_mod_cast h'.symm

theorem dvd_sub_cochain_cap_comm (A : Set X) {p q m : ℕ} (h : p + q = m + 1) (heven : Even (p * q))
    (φ : Cochain ℤ X p) (ψ : Cochain ℤ X q) (χ : Cochain ℤ X (q + 1)) (N : ℤ)
    (hφ : coboundary ℤ p φ = 0) (hψ : coboundary ℤ q ψ = N • χ)
    (hφA : ∀ c ∈ supportedIn ℤ A p, φ c = 0) (z : Chains ℤ X (m + 1))
    (hz : Chains.boundary ℤ m z ∈ supportedIn ℤ A m) :
    N ∣ φ (capAt ℤ p q (m + 1) h ψ z) - ψ (capAt ℤ q p (m + 1) (by omega) φ z) := by
  obtain ⟨w, hw⟩ := exists_freeSimplicialBoundary_eq_map A m z hz
  set S := TopCat.toSSet.obj (TopCat.of X)
  let i : TopCat.toSSet.obj (TopCat.of A) ⟶ S := TopCat.toSSet.map
    (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of A ⟶ TopCat.of X)
  set c := rationalChains X (m + 1) z
  have he := awExchangeHomotopy_boundary m S c
  rw [hw, ← awExchangeHomotopy_natural] at he
  have hf := congrArg (fun t : pairTotal S (m + 1) =>
    simplicialPairEval (rationalValues φ) (rationalValues ψ) (t p q ⟨h⟩)) he
  change simplicialPairEval (rationalValues φ) (rationalValues ψ)
      (diagonalLeftBoundary S p q (awExchangeHomotopy S (m + 1) c (p + 1) q ⟨by omega⟩) +
        (-1 : ℚ) ^ p • diagonalRightBoundary S p q
          (awExchangeHomotopy S (m + 1) c p (q + 1) ⟨by omega⟩) +
        simplicialPairMap i p q (awExchangeHomotopy _ m (rationalChains A m w) p q ⟨h⟩)) =
    simplicialPairEval (rationalValues φ) (rationalValues ψ)
      (alexanderWhitneyComponent S p q (m + 1) h c -
        (-1 : ℚ) ^ (p * q) • simplicialPairSwap S q p
          (alexanderWhitneyComponent S q p (m + 1) (by omega) c)) at hf
  have hint := awExchangeHomotopy_isIntegral S (m + 1) (rationalChains_mem_integralChains (m + 1) z)
    p (q + 1) ⟨by omega⟩
  obtain ⟨t, ht⟩ := simplicialPairEval_mem_range (rationalValues φ) (rationalValues χ)
    (rationalValues_mem_range φ) (rationalValues_mem_range χ) hint
  change (t : ℚ) = _ at ht
  have hφ0 : rationalValues (0 : Cochain ℤ X (p + 1)) = 0 := by
    funext x
    exact Int.cast_zero
  rw [map_add, map_add, map_smul, map_sub, map_smul, simplicialPairEval_diagonalLeftBoundary,
    simplicialCoboundary_rationalValues_eq, hφ, hφ0, simplicialPairEval_zero_left,
    simplicialPairEval_diagonalRightBoundary, simplicialCoboundary_rationalValues_eq, hψ,
    rationalValues_zsmul, simplicialPairEval_zsmul_right, ← ht,
    simplicialPairEval_map_eq_zero A φ hφA, simplicialPairEval_swap,
    simplicialPairEval_alexanderWhitney, simplicialPairEval_alexanderWhitney,
    heven.neg_one_pow, one_smul, zero_add, add_zero, smul_eq_mul] at hf
  refine ⟨(-1) ^ p * t, ?_⟩
  have e : ((φ (capAt ℤ p q (m + 1) h ψ z) - ψ (capAt ℤ q p (m + 1) (by omega) φ z) : ℤ) : ℚ) =
      ((N * ((-1) ^ p * t) : ℤ) : ℚ) := by
    push_cast
    rw [← hf]
    ring
  exact_mod_cast e

def linkValue {n : ℕ} (N : ℕ) (ψ : Cochain ℤ X n) :
    (singularComplex ℤ X).cycles n →+ AddCircle (1 : ℚ) where
  toFun η := (((ψ η.1 : ℤ) : ℚ) / N : ℚ)
  map_zero' := by
    have h : ψ (0 : Chains ℤ X n) = 0 := map_zero ψ
    refine (congrArg (fun t : ℤ => (((t : ℚ) / N : ℚ) : AddCircle (1 : ℚ))) h).trans ?_
    rw [Int.cast_zero, zero_div]
    rfl
  map_add' a b := by
    have h : ψ ((a.1 : Chains ℤ X n) + b.1) = ψ a.1 + ψ b.1 := map_add ψ _ _
    refine (congrArg (fun t : ℤ => (((t : ℚ) / N : ℚ) : AddCircle (1 : ℚ))) h).trans ?_
    rw [Int.cast_add, add_div]
    rfl

lemma linkValue_eq_zero_iff_dvd {n N : ℕ} (hN : N ≠ 0) (ψ : Cochain ℤ X n)
    (η : (singularComplex ℤ X).cycles n) : linkValue N ψ η = 0 ↔ (N : ℤ) ∣ ψ η.1 := by
  have hN' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hN
  change (((ψ η.1 : ℚ) / N : ℚ) : AddCircle (1 : ℚ)) = 0 ↔ _
  rw [AddCircle.coe_eq_zero_iff]
  refine exists_congr fun c => ?_
  rw [zsmul_one, eq_div_iff hN', mul_comm]
  exact_mod_cast eq_comm

theorem exists_linkingForm_of_duality (A : Set X) (j n : ℕ) (hn : j + 1 + (j + 1) = n)
    (hodd : Odd (j + 1)) [Finite (Homology ℤ X (j + 1))] [PathConnectedSpace X] [CompactSpace X]
    [PathConnectedSpace A]
    (hlow : ∀ i, 0 < i → i < j + 1 → Subsingleton (Homology ℤ X i))
    (hA : ∀ i, 0 < i → i < j + 2 → Subsingleton (Homology ℤ A i))
    (z : Chains ℤ X (n + 1)) (hz : Chains.boundary ℤ n z ∈ supportedIn ℤ A n)
    (D : CompactCohomology ℤ A (j + 2) ≃ₗ[ℤ] Homology ℤ X (j + 1))
    (hD : ∀ φ : compactCocycles ℤ A (j + 2),
      ∃ hc : capAt ℤ (j + 1) (j + 2) (n + 1) (by omega) φ.1 z ∈
          (singularComplex ℤ X).cycles (j + 1),
        D (compactClass ℤ φ) = (singularComplex ℤ X).cycleClass _ hc) :
    ∃ L : Homology ℤ X (j + 1) →+ Homology ℤ X (j + 1) →+ AddCircle (1 : ℚ),
      (∀ x y, L x y = L y x) ∧ (∀ x, (∀ y, L x y = 0) → x = 0) ∧
      ∀ (θ : compactCocycles ℤ A (j + 2)) (m : ℕ) (c : Chains ℤ X (j + 2))
        (η : (singularComplex ℤ X).cycles (j + 1)), m ≠ 0 →
        Chains.boundary ℤ (j + 1) c = m • η.1 →
        L (D (compactClass ℤ θ)) ((singularComplex ℤ X).cycleClass η.1 η.2) =
          (((θ.1 c : ℤ) : ℚ) / m : ℚ) := by
  subst hn
  set C := singularComplex ℤ X with hC
  set N := Nat.card (Homology ℤ X (j + 1)) with hNdef
  have hN : N ≠ 0 := Nat.card_pos.ne'
  have hNZ : (N : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hN
  have hNQ : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have htors (a : Homology ℤ X (j + 1)) : N • a = 0 := card_nsmul_eq_zero'
  have hbound (η : C.cycles (j + 1)) :
      ∃ c, Chains.boundary ℤ (j + 1) c = N • η.1 := by
    have h : C.cycleClass (N • η).1 (N • η).2 = 0 := by
      change C.quotientMap (j + 1) (N • η) = 0
      rw [map_nsmul]
      exact htors _
    obtain ⟨c, hc⟩ := (C.cycleClass_eq_zero_iff _).1 h
    exact ⟨c, hc⟩
  have hcocycle (ρ : Cochain ℤ X (j + 1)) (hρ : coboundary ℤ (j + 1) ρ = 0)
      (η : C.cycles (j + 1)) : ρ η.1 = 0 := by
    obtain ⟨c, hc⟩ := hbound η
    have h0 : ρ (Chains.boundary ℤ (j + 1) c) = 0 := LinearMap.congr_fun hρ c
    rw [hc] at h0
    have h : N • ρ η.1 = 0 := (map_nsmul ρ N η.1).symm.trans h0
    rw [nsmul_eq_mul, mul_eq_zero] at h
    exact h.resolve_left (Int.natCast_ne_zero.2 hN)
  have hψ (θ : compactCocycles ℤ A (j + 2)) : ∃ ψ : Cochain ℤ X (j + 1),
      ψ ∈ compactCochains ℤ A (j + 1) ∧ coboundary ℤ (j + 1) ψ = (N : ℤ) • θ.1 := by
    have h : compactClass ℤ ((N : ℤ) • θ) = 0 := by
      apply D.injective
      rw [map_zsmul (compactClass ℤ), map_zsmul D, map_zero, natCast_zsmul]
      exact htors _
    exact (Submodule.Quotient.mk_eq_zero _).1 h
  have hsurj : Function.Surjective
      (compactClass ℤ : compactCocycles ℤ A (j + 2) →ₗ[ℤ] CompactCohomology ℤ A (j + 2)) :=
    Submodule.mkQ_surjective _
  choose Θ hΘ using fun x => hsurj (D.symm x)
  choose Ψ hΨA hΨ using fun x => hψ (Θ x)
  have key (θ : compactCocycles ℤ A (j + 2)) (ψ : Cochain ℤ X (j + 1))
      (hψA : ψ ∈ compactCochains ℤ A (j + 1))
      (hψ : coboundary ℤ (j + 1) ψ = (N : ℤ) • θ.1) (η : C.cycles (j + 1)) :
      linkValue N ψ η = linkValue N (Ψ (D (compactClass ℤ θ))) η := by
    set x := D (compactClass ℤ θ) with hx
    have h : compactClass ℤ θ = compactClass ℤ (Θ x) := by
      rw [hΘ, hx, D.symm_apply_apply]
    obtain ⟨χ, -, hχ⟩ := (Submodule.Quotient.eq _).1 h
    change coboundary ℤ (j + 1) χ = θ.1 - (Θ x).1 at hχ
    have h0 := hcocycle (ψ - Ψ x - (N : ℤ) • χ) (by
      rw [map_sub, map_sub, map_zsmul, hψ, hΨ, hχ, smul_sub, sub_self]) η
    change ψ η.1 - Ψ x η.1 - (N : ℤ) * χ η.1 = 0 at h0
    rw [sub_eq_zero] at h0
    rw [← sub_eq_zero]
    change (((ψ η.1 : ℚ) / N : ℚ) : AddCircle (1 : ℚ)) - (((Ψ x η.1 : ℚ) / N : ℚ)) = 0
    rw [← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    refine ⟨χ η.1, ?_⟩
    rw [zsmul_one, ← sub_div, ← Int.cast_sub, h0, Int.cast_mul, Int.cast_natCast,
      mul_div_cancel_left₀ _ hNQ]
  let lin (x : Homology ℤ X (j + 1)) : C.cycles (j + 1) →ₗ[ℤ] AddCircle (1 : ℚ) :=
    { toFun := linkValue N (Ψ x)
      map_add' := map_add _
      map_smul' := fun a η =>
        (congrArg (linkValue N (Ψ x)) (int_smul_eq_zsmul _ a η)).trans
          ((map_zsmul (linkValue N (Ψ x)) a η).trans (int_smul_eq_zsmul _ a _).symm) }
  have hlin (x : Homology ℤ X (j + 1)) :
      C.boundariesInCycles (j + 1) ≤ LinearMap.ker (lin x) := by
    intro η hη
    obtain ⟨d, hd⟩ : η.1 ∈ C.boundaries (j + 1) := hη
    change Chains.boundary ℤ (j + 1) d = η.1 at hd
    refine (linkValue_eq_zero_iff_dvd hN (Ψ x) η).2 ⟨(Θ x).1 d, ?_⟩
    rw [← hd]
    exact LinearMap.congr_fun (hΨ x) d
  let L : Homology ℤ X (j + 1) →+ Homology ℤ X (j + 1) →+ AddCircle (1 : ℚ) :=
    AddMonoidHom.mk' (fun x => ((C.boundariesInCycles (j + 1)).liftQ (lin x)
      (hlin x)).toAddMonoidHom) fun x x' => by
      refine AddMonoidHom.ext fun y => ?_
      obtain ⟨η, hη, rfl⟩ := C.exists_representative (j + 1) y
      change linkValue N (Ψ (x + x')) ⟨η, hη⟩ =
        linkValue N (Ψ x) ⟨η, hη⟩ + linkValue N (Ψ x') ⟨η, hη⟩
      have h := key (Θ x + Θ x') (Ψ x + Ψ x') (add_mem (hΨA x) (hΨA x'))
        (by rw [map_add, hΨ, hΨ, Submodule.coe_add, smul_add]) ⟨η, hη⟩
      rw [map_add (compactClass ℤ), map_add D, hΘ, hΘ, D.apply_symm_apply,
        D.apply_symm_apply] at h
      rw [← h]
      change ((((Ψ x η + Ψ x' η : ℤ) : ℚ) / N : ℚ) : AddCircle (1 : ℚ)) = _
      rw [Int.cast_add, add_div]
      rfl
  have hL (x : Homology ℤ X (j + 1)) (η : C.cycles (j + 1)) :
      L x (C.cycleClass η.1 η.2) = linkValue N (Ψ x) η := rfl
  have hcap (x : Homology ℤ X (j + 1)) : ∃ η : C.cycles (j + 1),
      C.cycleClass η.1 η.2 = x ∧
        η.1 = capAt ℤ (j + 1) (j + 2) (j + 1 + (j + 1) + 1) (by omega) (Θ x).1 z := by
    obtain ⟨hc, h⟩ := hD (Θ x)
    refine ⟨⟨_, hc⟩, ?_, rfl⟩
    rw [← h, hΘ, D.apply_symm_apply]
  refine ⟨L, fun x y => ?_, fun x hx => ?_, fun θ m c η hm hc => ?_⟩
  · obtain ⟨ηx, hx, ex⟩ := hcap x
    obtain ⟨ηy, hy, ey⟩ := hcap y
    have h1 : L x y = linkValue N (Ψ x) ηy := by rw [← hL, hy]
    have h2 : L y x = linkValue N (Ψ y) ηx := by rw [← hL, hx]
    have hleib := cochain_cup_leibniz A (Ψ x) (Ψ y) (hΨA x).1 z hz
    rw [hΨ, hΨ, capAt_zsmul, map_zsmul (Ψ x), hodd.neg_one_pow, LinearMap.smul_apply,
      smul_eq_mul, smul_eq_mul, neg_one_mul, ← sub_eq_add_neg, sub_eq_zero] at hleib
    have hcomm := dvd_sub_cochain_cap_comm A (p := j + 2) (q := j + 1)
      (m := j + 1 + (j + 1)) (by omega)
      ((Nat.even_mul_succ_self (j + 1)).imp fun _ h => by rw [mul_comm]; exact h)
      (Θ x).1 (Ψ y) (Θ y).1 N (Θ x).2.2 (hΨ y) (Θ x).2.1.1 z hz
    rw [mul_left_cancel₀ hNZ hleib, ← ex, ← ey] at hcomm
    obtain ⟨t, ht⟩ := hcomm
    rw [h1, h2, ← sub_eq_zero]
    change (((Ψ x ηy.1 : ℚ) / N : ℚ) : AddCircle (1 : ℚ)) - (((Ψ y ηx.1 : ℚ) / N : ℚ)) = 0
    rw [← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    refine ⟨t, ?_⟩
    rw [zsmul_one, ← sub_div, ← Int.cast_sub, ht, Int.cast_mul, Int.cast_natCast,
      mul_div_cancel_left₀ _ hNQ]
  · have hdvd (η : C.cycles (j + 1)) : (N : ℤ) ∣ Ψ x η.1 := by
      refine (linkValue_eq_zero_iff_dvd hN (Ψ x) η).1 ?_
      rw [← hL]
      exact hx _
    have : ∀ i, @Module.Projective ℤ _ (C.M i) _ (C.moduleStructure i) := fun i =>
      inferInstanceAs (Module.Projective ℤ (SingularSimplex X i →₀ ℤ))
    obtain ⟨r, hr⟩ := EvenSurgery.exists_retraction_cycles C j
      EvenSurgery.projective_homology_zero hlow
    let G : Cochain ℤ X (j + 1) :=
      linearExtend fun σ => Ψ x (r (generator σ)).1 / (N : ℤ)
    have hG (c : Chains ℤ X (j + 1)) : (N : ℤ) * G c = Ψ x (r c).1 := by
      have h : (N : ℤ) • G = (Ψ x).comp ((C.cycles (j + 1)).subtype.comp r) :=
        Chains.hom_ext fun σ => by
          rw [LinearMap.smul_apply, linearExtend_generator, smul_eq_mul,
            Int.mul_ediv_cancel' (hdvd _)]
          rfl
      exact LinearMap.congr_fun h c
    have hGθ (c : Chains ℤ X (j + 2)) : G (Chains.boundary ℤ (j + 1) c) = (Θ x).1 c := by
      refine mul_left_cancel₀ hNZ ?_
      have e : r (Chains.boundary ℤ (j + 1) c) =
          ⟨Chains.boundary ℤ (j + 1) c, C.d_mem_cycles (j + 1) c⟩ :=
        hr ⟨_, C.d_mem_cycles (j + 1) c⟩
      rw [hG, e]
      exact LinearMap.congr_fun (hΨ x) c
    obtain ⟨σ, hσ⟩ := EvenSurgery.exists_cochain_eq_coboundary_on A j
      EvenSurgery.projective_homology_zero hA G
      fun c hc => (hGθ c).trans ((Θ x).2.1.1 c hc)
    have hG' : G - coboundary ℤ j σ ∈ compactCochains ℤ A (j + 1) := by
      refine ⟨fun c hc => ?_, Set.univ, isCompact_univ, fun c hc => ?_⟩
      · rw [LinearMap.sub_apply, hσ c hc, sub_self]
      · rw [Set.compl_univ, EvenSurgery.supportedIn_empty_eq_bot, Submodule.mem_bot] at hc
        rw [hc, map_zero]
    have h0 : compactClass ℤ (Θ x) = 0 := by
      refine (Submodule.Quotient.mk_eq_zero _).2 ⟨_, hG', ?_⟩
      change coboundary ℤ (j + 1) (G - coboundary ℤ j σ) = (Θ x).1
      rw [map_sub, EvenSurgery.coboundary_coboundary, sub_zero]
      exact LinearMap.ext hGθ
    rw [hΘ] at h0
    exact D.symm.map_eq_zero_iff.1 h0
  · have hx := key θ
    obtain ⟨ψ, hψA, hψθ⟩ := hψ θ
    rw [hL, ← hx ψ hψA hψθ]
    have h : ψ (Chains.boundary ℤ (j + 1) c) = (N : ℤ) * θ.1 c := LinearMap.congr_fun hψθ c
    rw [hc] at h
    replace h := (map_nsmul ψ m η.1).symm.trans h
    rw [nsmul_eq_mul] at h
    change (((ψ η.1 : ℚ) / N : ℚ) : AddCircle (1 : ℚ)) = _
    congr 1
    rw [div_eq_div_iff hNQ (Nat.cast_ne_zero.2 hm)]
    have h' : (m : ℚ) * (ψ η.1 : ℚ) = (N : ℚ) * (θ.1 c : ℚ) := by exact_mod_cast h
    rw [mul_comm, h', mul_comm]

end Novikov.HomotopySphere.OddSurgery
