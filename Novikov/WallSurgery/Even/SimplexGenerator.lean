module

public import Novikov.WallSurgery.Even.Defs
public import Novikov.HomotopySphere.EvenSurgery.Orthogonality
public import Novikov.SerreClass.Sphere.SphereHomology
public import Novikov.SmoothCobordism.Slide.Sphere
public import Novikov.IntegralMayerVietoris

@[expose] public section

noncomputable section

open Set Function Metric Topology Module
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.Topology.HomotopyGroup
open Novikov.LefschetzDuality
open Novikov.HomotopySphere.EvenSurgery (ballCollapse ballCollapse_of_mem ballCollapse_of_notMem
  continuous_ballCollapse exists_localGenerator_vectorSpace)
open scoped unitInterval

namespace Novikov.WallSurgery.Even

section Prism

def prismChain (n : ℕ) : Chains ℤ (I × Simplex n) (n + 1) :=
  Prism.contractions.homotopyChains (Prism.sliceChains ℤ 0) (Prism.sliceChains ℤ 1) n

def sliceSimplex (s : I) (n : ℕ) : SingularSimplex (I × Simplex n) n :=
  (ContinuousMap.const _ s).prodMk (ContinuousMap.id _)

def cylinderFacet {n : ℕ} (i : Fin (n + 2)) : C(I × Simplex n, I × Simplex (n + 1)) :=
  ContinuousMap.fst.prodMk ((facet i).comp ContinuousMap.snd)

theorem boundary_prismChain_succ (n : ℕ) :
    boundary ℤ (n + 1) (prismChain (n + 1)) =
      generator (sliceSimplex 0 (n + 1)) - generator (sliceSimplex 1 (n + 1)) -
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
          push ℤ (cylinderFacet i) (n + 1) (prismChain n) := by
  have h := Prism.contractions.boundary_homotopyChains_succ (Prism.sliceChains ℤ 0)
    (Prism.sliceChains ℤ 1) (by rw [Prism.augment_slice, Prism.augment_slice]) n
  rw [CosemisimplicialSpace.coboundary_apply] at h
  exact h

theorem sub_mem_of_homotopy {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    (H : C(I × Simplex (n + 1), Y)) {A : Set Y}
    (h : ∀ t, ∀ a ∈ SimplexBoundary.boundary (n + 1), H (t, a) ∈ A) :
    generator (H.comp (sliceSimplex 0 (n + 1))) - generator (H.comp (sliceSimplex 1 (n + 1))) ∈
      LinearMap.range (boundary ℤ (n + 1)) ⊔ supportedIn ℤ A (n + 1) := by
  have hP := congrArg (push ℤ H (n + 1)) (boundary_prismChain_succ n)
  rw [push_boundary, map_sub, map_sub, push_generator, push_generator, map_sum] at hP
  refine Submodule.mem_sup.2 ⟨_, ⟨push ℤ H (n + 2) (prismChain (n + 1)), rfl⟩,
    ∑ i : Fin (n + 2), push ℤ H (n + 1)
      ((-1 : ℤ) ^ i.val • push ℤ (cylinderFacet i) (n + 1) (prismChain n)), ?_,
    by rw [hP]; abel⟩
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul, push_comp]
  refine Submodule.smul_mem _ _ (push_supportedIn ℤ _ (A := univ) (fun q _ => ?_) _
    (mem_supportedIn_univ _))
  exact h q.1 _ (SimplexBoundary.facet_mem_boundary i q.2)

variable {X : Type} [TopologicalSpace X] {x : X} {p : ℕ → Prop} {m : ℕ}

def homotopyPrism (t : Hurewicz.SimplexHomotopies x p m) (n : ℕ) :
    Chains ℤ X n →ₗ[ℤ] Chains ℤ X (n + 1) :=
  linearExtend fun f => push ℤ (t.homotopy n f) (n + 1) (prismChain n)

def endpointChain (t : Hurewicz.SimplexHomotopies x p m) (n : ℕ) :
    Chains ℤ X n →ₗ[ℤ] Chains ℤ X n :=
  linearExtend fun f => generator (t.endpoint f)

theorem boundary_homotopyPrism (t : Hurewicz.SimplexHomotopies x p m) {n : ℕ} (h : n + 1 ≤ m)
    (c : Chains ℤ X (n + 1)) :
    boundary ℤ (n + 1) (homotopyPrism t (n + 1) c) =
      c - endpointChain t (n + 1) c - homotopyPrism t n (boundary ℤ n c) := by
  refine LinearMap.congr_fun (show (boundary ℤ (n + 1)).comp (homotopyPrism t (n + 1)) =
    LinearMap.id - endpointChain t (n + 1) - (homotopyPrism t n).comp (boundary ℤ n) from
      hom_ext fun f => ?_) c
  have hfacet : ∀ i : Fin (n + 2),
      push ℤ (t.homotopy (n + 1) f) (n + 1)
          (push ℤ (cylinderFacet i) (n + 1) (prismChain n)) =
        homotopyPrism t n (generator (f.comp (facet i))) := by
    intro i
    rw [push_comp, homotopyPrism, linearExtend_generator]
    exact congrArg (fun g => push ℤ g (n + 1) (prismChain n))
      (ContinuousMap.ext fun q => t.on_facet n h f q.1 q.2 i)
  have h₀ : (t.homotopy (n + 1) f).comp (sliceSimplex 0 (n + 1)) = f :=
    ContinuousMap.ext fun a => t.at_zero (n + 1) h f a
  have h₁ : (t.homotopy (n + 1) f).comp (sliceSimplex 1 (n + 1)) = t.endpoint f := rfl
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
  rw [homotopyPrism, linearExtend_generator, ← push_boundary, boundary_prismChain_succ, map_sub,
    map_sub, push_generator, push_generator, h₀, h₁, map_sum, endpointChain,
    linearExtend_generator, boundary_generator, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, hfacet]

end Prism

section Coordinates

variable {n : ℕ}

def coordShift (v : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons (-∑ i, v i) v

theorem coordShift_smul (s : ℝ) (v : Fin n → ℝ) (k : Fin (n + 1)) :
    coordShift (s • v) k = s * coordShift v k := by
  refine Fin.cases ?_ (fun i => ?_) k
  · change -∑ i, (s • v) i = s * -∑ i, v i
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_neg]
  · rfl

theorem sum_coordShift (v : Fin n → ℝ) : ∑ k, coordShift v k = 0 := by
  rw [Fin.sum_univ_succ]
  exact neg_add_cancel _

theorem simplex_apply_eq (a : Simplex n) (k : Fin (n + 1)) :
    a.1 k = ((n : ℝ) + 1)⁻¹ + coordShift (simplexCoord n a) k := by
  have hs : a.1 0 + ∑ i : Fin n, a.1 i.succ = 1 := by
    rw [← Fin.sum_univ_succ]
    exact a.2.2
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  refine Fin.cases ?_ (fun i => ?_) k
  · change a.1 0 = ((n : ℝ) + 1)⁻¹ + -∑ i : Fin n, (a.1 i.succ - ((n : ℝ) + 1)⁻¹)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have h : ((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ = 1 := mul_inv_cancel₀ hn
    linear_combination hs - h
  · change a.1 i.succ = ((n : ℝ) + 1)⁻¹ + (a.1 i.succ - ((n : ℝ) + 1)⁻¹)
    ring

theorem simplexCoord_injective : Injective (simplexCoord n) := fun a b h =>
  Subtype.ext (funext fun k => by rw [simplex_apply_eq a, simplex_apply_eq b, h])

theorem continuous_simplexCoord : Continuous (simplexCoord n) :=
  continuous_pi fun i =>
    ((continuous_apply i.succ).comp continuous_subtype_val).sub continuous_const

theorem exists_simplexCoord_eq {v : Fin n → ℝ} (h : ∀ k, 0 ≤ ((n : ℝ) + 1)⁻¹ + coordShift v k) :
    ∃ a : Simplex n, simplexCoord n a = v := by
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  refine ⟨⟨fun k => ((n : ℝ) + 1)⁻¹ + coordShift v k, h, ?_⟩, funext fun i => ?_⟩
  · rw [Finset.sum_add_distrib, sum_coordShift, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_inv_cancel₀ hn]
  · change ((n : ℝ) + 1)⁻¹ + v i - ((n : ℝ) + 1)⁻¹ = v i
    ring

theorem exists_simplexCoord_smul (w : Fin n → ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∃ a : Simplex n, simplexCoord n a = t • w := by
  have hw : (0 : ℝ) < ((n : ℝ) + 1) * ‖w‖ + 1 := by positivity
  set t : ℝ := ((n : ℝ) + 1)⁻¹ / (((n : ℝ) + 1) * ‖w‖ + 1) with ht
  have ht0 : 0 < t := by positivity
  have htw : t * (((n : ℝ) + 1) * ‖w‖) ≤ ((n : ℝ) + 1)⁻¹ := by
    have h : t * (((n : ℝ) + 1) * ‖w‖ + 1) = ((n : ℝ) + 1)⁻¹ := by
      rw [ht, div_mul_cancel₀ _ hw.ne']
    linarith
  refine ⟨t, ht0, exists_simplexCoord_eq fun k => ?_⟩
  have hi : ∀ i : Fin n, |w i| ≤ ‖w‖ := fun i => norm_le_pi_norm w i
  have hb : |coordShift w k| ≤ ((n : ℝ) + 1) * ‖w‖ := by
    refine Fin.cases ?_ (fun i => ?_) k
    · change |-∑ i, w i| ≤ _
      rw [abs_neg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hi i).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    · exact (hi i).trans (le_mul_of_one_le_left (norm_nonneg _) (by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith))
  rw [coordShift_smul]
  have h1 : t * -coordShift w k ≤ t * (((n : ℝ) + 1) * ‖w‖) :=
    mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hb) ht0.le
  linarith

theorem minCoord_eq_of_simplexCoord {a b : Simplex n} {s : ℝ} (hs : 0 ≤ s)
    (h : simplexCoord n b = s • simplexCoord n a) :
    RadialPair.Simplex.minCoord b =
      ((n : ℝ) + 1)⁻¹ + s * (RadialPair.Simplex.minCoord a - ((n : ℝ) + 1)⁻¹) := by
  have e : ∀ k, b.1 k = ((n : ℝ) + 1)⁻¹ + s * (a.1 k - ((n : ℝ) + 1)⁻¹) := fun k => by
    rw [simplex_apply_eq b, h, coordShift_smul, simplex_apply_eq a k]
    ring
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    fun i : Fin (n + 1) => a i
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun k _ => ?_)
  · refine (RadialPair.Simplex.minCoord_le b i).trans_eq ?_
    change b.1 i = _
    rw [e, show RadialPair.Simplex.minCoord a = a.1 i from hi]
  · change _ ≤ b.1 k
    rw [e]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (RadialPair.Simplex.minCoord_le a k) _) hs)

theorem gauge_eq_of_simplexCoord {a b : Simplex n} {s : ℝ} (hs : 0 ≤ s)
    (h : simplexCoord n b = s • simplexCoord n a) :
    RadialPair.Simplex.gauge n b = s * RadialPair.Simplex.gauge n a := by
  have hn : ((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  change 1 - ((n : ℝ) + 1) * RadialPair.Simplex.minCoord b =
    s * (1 - ((n : ℝ) + 1) * RadialPair.Simplex.minCoord a)
  rw [minCoord_eq_of_simplexCoord hs h]
  linear_combination (s - 1) * hn

theorem exists_simplexCoord_eq_smul (a : Simplex n) {s : ℝ} (hs : 0 ≤ s)
    (h : s * RadialPair.Simplex.gauge n a ≤ 1) :
    ∃ b : Simplex n, simplexCoord n b = s • simplexCoord n a := by
  refine exists_simplexCoord_eq fun k => ?_
  have hn : ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1) = 1 := inv_mul_cancel₀ (by positivity)
  have hc : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
  have hm : ((n : ℝ) + 1)⁻¹ * RadialPair.Simplex.gauge n a =
      ((n : ℝ) + 1)⁻¹ - RadialPair.Simplex.minCoord a := by
    change ((n : ℝ) + 1)⁻¹ * (1 - ((n : ℝ) + 1) * RadialPair.Simplex.minCoord a) = _
    linear_combination (-RadialPair.Simplex.minCoord a) * hn
  have hk : RadialPair.Simplex.minCoord a ≤ a.1 k := RadialPair.Simplex.minCoord_le a k
  rw [simplex_apply_eq a k] at hk
  have h1 : s * -coordShift (simplexCoord n a) k ≤
      s * (((n : ℝ) + 1)⁻¹ * RadialPair.Simplex.gauge n a) :=
    mul_le_mul_of_nonneg_left (by rw [hm]; linarith) hs
  have h2 : ((n : ℝ) + 1)⁻¹ * (s * RadialPair.Simplex.gauge n a) ≤ ((n : ℝ) + 1)⁻¹ * 1 :=
    mul_le_mul_of_nonneg_left h hc
  rw [coordShift_smul]
  linarith

theorem simplexCoord_ne_zero_of_mem_boundary {a : Simplex n}
    (h : a ∈ SimplexBoundary.boundary n) : simplexCoord n a ≠ 0 := by
  obtain ⟨k, hk⟩ := h
  intro h0
  have h1 : a.1 k = 0 := hk
  rw [simplex_apply_eq a k, h0] at h1
  have h2 : coordShift (0 : Fin n → ℝ) k = 0 := by
    refine Fin.cases ?_ (fun i => rfl) k
    change -∑ _ : Fin n, (0 : ℝ) = 0
    rw [Finset.sum_const_zero, neg_zero]
  have h3 : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  linarith

theorem gauge_eq_one_iff (a : Simplex n) :
    RadialPair.Simplex.gauge n a = 1 ↔ a ∈ SimplexBoundary.boundary n := by
  rw [RadialPair.Simplex.mem_boundary_iff]
  change 1 - ((n : ℝ) + 1) * RadialPair.Simplex.minCoord a = 1 ↔ _
  rw [sub_eq_self, mul_eq_zero]
  exact or_iff_right (by positivity)

end Coordinates

section Collapse

variable (n : ℕ)

theorem radicand_pos (s : I) (a : Simplex n) :
    0 < ‖simplexCoord n a‖ ^ 2 + (1 - s * RadialPair.Simplex.gauge n a ^ 2) := by
  have h0 := RadialPair.Simplex.gauge_nonneg a
  have h1 := RadialPair.Simplex.gauge_le_one a
  have hs0 := s.2.1
  have hs1 := s.2.2
  have hg : RadialPair.Simplex.gauge n a ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  have hsg : (s : ℝ) * RadialPair.Simplex.gauge n a ^ 2 ≤ RadialPair.Simplex.gauge n a ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) hs1
  by_cases hb : a ∈ SimplexBoundary.boundary n
  · have hv : 0 < ‖simplexCoord n a‖ :=
      norm_pos_iff.2 (simplexCoord_ne_zero_of_mem_boundary hb)
    have : 0 < ‖simplexCoord n a‖ ^ 2 := by positivity
    linarith
  · have hlt : RadialPair.Simplex.gauge n a < 1 :=
      lt_of_le_of_ne h1 fun h => hb ((gauge_eq_one_iff a).1 h)
    have : RadialPair.Simplex.gauge n a ^ 2 < 1 := pow_lt_one₀ h0 hlt two_ne_zero
    have := sq_nonneg ‖simplexCoord n a‖
    linarith

def collapseVector (p : I × Simplex n) : Fin n → ℝ :=
  (Real.sqrt (‖simplexCoord n p.2‖ ^ 2 + (1 - p.1 * RadialPair.Simplex.gauge n p.2 ^ 2)))⁻¹ •
    simplexCoord n p.2

theorem continuous_collapseVector : Continuous (collapseVector n) := by
  have hv : Continuous fun p : I × Simplex n => simplexCoord n p.2 :=
    continuous_simplexCoord.comp continuous_snd
  have hg : Continuous fun p : I × Simplex n => RadialPair.Simplex.gauge n p.2 :=
    (RadialPair.Simplex.gauge n).continuous.comp continuous_snd
  refine Continuous.smul (Continuous.inv₀ (Real.continuous_sqrt.comp
    ((hv.norm.pow 2).add (continuous_const.sub
      ((continuous_subtype_val.comp continuous_fst).mul (hg.pow 2))))) fun p => ?_) hv
  exact (Real.sqrt_pos.2 (radicand_pos n p.1 p.2)).ne'

def collapseHomotopy : C(I × Simplex n, OnePoint (Fin n → ℝ)) :=
  ⟨fun p => ballCollapse _ (collapseVector n p),
    (continuous_ballCollapse _).comp (continuous_collapseVector n)⟩

def collapseSimplex : SingularSimplex (OnePoint (Fin n → ℝ)) n :=
  (collapseHomotopy n).comp (sliceSimplex 1 n)

theorem collapseHomotopy_zero (a : Simplex n) :
    collapseHomotopy n (0, a) = (simplexCoord n a : OnePoint (Fin n → ℝ)) := by
  have e : collapseVector n (0, a) = (Homeomorph.unitBall (simplexCoord n a)).1 := by
    rw [Homeomorph.unitBall_apply_coe, collapseVector]
    refine congrArg (fun r : ℝ => (Real.sqrt r)⁻¹ • simplexCoord n a) ?_
    change ‖simplexCoord n a‖ ^ 2 + (1 - 0 * RadialPair.Simplex.gauge n a ^ 2) =
      1 + ‖simplexCoord n a‖ ^ 2
    ring
  change ballCollapse _ (collapseVector n (0, a)) = _
  rw [e, ballCollapse_of_mem _ _ (Homeomorph.unitBall (simplexCoord n a)).2]
  exact congrArg _ (Homeomorph.unitBall.symm_apply_apply _)

theorem norm_collapseVector_lt_one_iff (s : I) (a : Simplex n) :
    ‖collapseVector n (s, a)‖ < 1 ↔ (s : ℝ) * RadialPair.Simplex.gauge n a ^ 2 < 1 := by
  have h := radicand_pos n s a
  have hr := Real.sqrt_pos.2 h
  change ‖(Real.sqrt _)⁻¹ • simplexCoord n a‖ < 1 ↔ _
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_lt_one₀ hr,
    Real.lt_sqrt (norm_nonneg _)]
  constructor <;> intro <;> linarith

theorem collapseHomotopy_eq_coe {s : I} {a : Simplex n}
    (h : (s : ℝ) * RadialPair.Simplex.gauge n a ^ 2 < 1) :
    collapseHomotopy n (s, a) =
      (((Real.sqrt (1 - s * RadialPair.Simplex.gauge n a ^ 2))⁻¹ • simplexCoord n a :
        Fin n → ℝ) : OnePoint (Fin n → ℝ)) := by
  have hr := radicand_pos n s a
  have hmem : collapseVector n (s, a) ∈ ball (0 : Fin n → ℝ) 1 := by
    rw [mem_ball_zero_iff, norm_collapseVector_lt_one_iff]
    exact h
  have hsymm : (Homeomorph.unitBall.symm ⟨collapseVector n (s, a), hmem⟩ : Fin n → ℝ) =
      (Real.sqrt (1 - ‖collapseVector n (s, a)‖ ^ 2))⁻¹ • collapseVector n (s, a) := rfl
  change ballCollapse _ (collapseVector n (s, a)) = _
  rw [ballCollapse_of_mem _ _ hmem, hsymm]
  refine congrArg _ ?_
  set g := RadialPair.Simplex.gauge n a with hg
  set v := simplexCoord n a with hv
  set r := ‖v‖ ^ 2 + (1 - s * g ^ 2) with hrd
  have hq : 0 < 1 - (s : ℝ) * g ^ 2 := by linarith
  have hsr := Real.sqrt_pos.2 hr
  have hsq := Real.sqrt_pos.2 hq
  have hnorm : 1 - ‖collapseVector n (s, a)‖ ^ 2 = (1 - s * g ^ 2) / r := by
    change 1 - ‖(Real.sqrt r)⁻¹ • v‖ ^ 2 = _
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hsr.le, mul_pow, inv_pow, Real.sq_sqrt hr.le,
      eq_div_iff hr.ne', sub_mul, one_mul, mul_comm r⁻¹, mul_assoc, inv_mul_cancel₀ hr.ne',
      mul_one, hrd]
    ring
  rw [hnorm, Real.sqrt_div hq.le, inv_div]
  change (Real.sqrt r / Real.sqrt (1 - s * g ^ 2)) • ((Real.sqrt r)⁻¹ • v) = _
  rw [smul_smul, div_eq_mul_inv, mul_comm (Real.sqrt r), mul_assoc, mul_inv_cancel₀ hsr.ne',
    mul_one]

theorem collapseHomotopy_eq_infty {s : I} {a : Simplex n}
    (h : ¬(s : ℝ) * RadialPair.Simplex.gauge n a ^ 2 < 1) :
    collapseHomotopy n (s, a) = OnePoint.infty := by
  refine ballCollapse_of_notMem _ _ fun hmem => h ?_
  rwa [mem_ball_zero_iff, norm_collapseVector_lt_one_iff] at hmem

theorem collapseHomotopy_ne_zero {s : I} {a : Simplex n} (h : a ∈ SimplexBoundary.boundary n) :
    collapseHomotopy n (s, a) ≠ ((0 : Fin n → ℝ) : OnePoint (Fin n → ℝ)) := by
  by_cases hs : (s : ℝ) * RadialPair.Simplex.gauge n a ^ 2 < 1
  · rw [collapseHomotopy_eq_coe n hs, Ne, OnePoint.coe_eq_coe, smul_eq_zero, not_or]
    refine ⟨inv_ne_zero (Real.sqrt_pos.2 (by linarith)).ne',
      simplexCoord_ne_zero_of_mem_boundary h⟩
  · rw [collapseHomotopy_eq_infty n hs]
    exact OnePoint.infty_ne_coe _

theorem collapseSimplex_of_mem_boundary {a : Simplex n} (h : a ∈ SimplexBoundary.boundary n) :
    collapseSimplex n a = OnePoint.infty := by
  change collapseHomotopy n (1, a) = _
  refine collapseHomotopy_eq_infty n ?_
  rw [(gauge_eq_one_iff a).2 h]
  simp

theorem gauge_sq_lt_one {a : Simplex n} (h : a ∉ SimplexBoundary.boundary n) :
    ((1 : I) : ℝ) * RadialPair.Simplex.gauge n a ^ 2 < 1 := by
  rw [Set.Icc.coe_one, one_mul]
  exact pow_lt_one₀ (RadialPair.Simplex.gauge_nonneg a)
    (lt_of_le_of_ne (RadialPair.Simplex.gauge_le_one a) fun e => h ((gauge_eq_one_iff a).1 e))
    two_ne_zero

theorem collapseSimplex_eq_iff {a b : Simplex n} (h : collapseSimplex n a = collapseSimplex n b)
    (ha : a ∉ SimplexBoundary.boundary n) : a = b := by
  have h₁ := gauge_sq_lt_one n ha
  have hb : b ∉ SimplexBoundary.boundary n := fun hb => by
    rw [collapseSimplex_of_mem_boundary n hb] at h
    change collapseHomotopy n (1, a) = _ at h
    rw [collapseHomotopy_eq_coe n h₁] at h
    exact OnePoint.coe_ne_infty _ h
  have h₂ := gauge_sq_lt_one n hb
  change collapseHomotopy n (1, a) = collapseHomotopy n (1, b) at h
  rw [collapseHomotopy_eq_coe n h₁, collapseHomotopy_eq_coe n h₂, OnePoint.coe_eq_coe,
    Set.Icc.coe_one, one_mul, one_mul] at h
  rw [Set.Icc.coe_one, one_mul] at h₁ h₂
  set ga := RadialPair.Simplex.gauge n a with hga
  set gb := RadialPair.Simplex.gauge n b with hgb
  have hqa : 0 < Real.sqrt (1 - ga ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hqb : 0 < Real.sqrt (1 - gb ^ 2) := Real.sqrt_pos.2 (by linarith)
  set l := Real.sqrt (1 - gb ^ 2) / Real.sqrt (1 - ga ^ 2) with hl
  have hl0 : 0 < l := div_pos hqb hqa
  have hv : simplexCoord n b = l • simplexCoord n a := by
    have e := congrArg (fun w => Real.sqrt (1 - gb ^ 2) • w) h
    simp only [smul_smul, mul_inv_cancel₀ hqb.ne', one_smul] at e
    rw [← e, hl, div_eq_mul_inv]
  have hg : gb = l * ga := gauge_eq_of_simplexCoord hl0.le hv
  have hl2 : l ^ 2 = 1 := by
    have e : l ^ 2 * (1 - ga ^ 2) = 1 - gb ^ 2 := by
      rw [hl, div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith),
        div_mul_cancel₀ _ (by linarith : (1 : ℝ) - ga ^ 2 ≠ 0)]
    rw [hg] at e
    linear_combination e
  have hl1 : l = 1 := (pow_eq_one_iff_of_nonneg hl0.le two_ne_zero).1 hl2
  rw [hl1, one_smul] at hv
  exact (simplexCoord_injective hv).symm

theorem vertex_zero_mem_boundary (hn : 1 ≤ n) :
    (vertex 0 : Simplex n) ∈ SimplexBoundary.boundary n := by
  refine ⟨⟨1, by omega⟩, ?_⟩
  change (vertex 0 : Simplex n).1 ⟨1, by omega⟩ = 0
  simp

theorem surjective_collapseSimplex (hn : 1 ≤ n) : Surjective (collapseSimplex n) := by
  intro y
  induction y using OnePoint.rec with
  | infty =>
    exact ⟨vertex 0, collapseSimplex_of_mem_boundary n (vertex_zero_mem_boundary n hn)⟩
  | coe w =>
    obtain ⟨t, ht, a, ha⟩ := exists_simplexCoord_smul w
    set g := RadialPair.Simplex.gauge n a with hg
    have hg0 : 0 ≤ g := RadialPair.Simplex.gauge_nonneg a
    have hsum : 0 < t ^ 2 + g ^ 2 := by positivity
    set s := (Real.sqrt (t ^ 2 + g ^ 2))⁻¹ with hs
    have hsq := Real.sqrt_pos.2 hsum
    have hs0 : 0 < s := inv_pos.2 hsq
    have hsg : s * g ≤ 1 := by
      rw [hs, inv_mul_le_one₀ hsq]
      exact Real.le_sqrt_of_sq_le (by nlinarith)
    obtain ⟨b, hb⟩ := exists_simplexCoord_eq_smul a hs0.le hsg
    have hgb : RadialPair.Simplex.gauge n b = s * g := gauge_eq_of_simplexCoord hs0.le hb
    have hs2 : s ^ 2 * (t ^ 2 + g ^ 2) = 1 := by
      rw [hs, inv_pow, Real.sq_sqrt hsum.le, inv_mul_cancel₀ hsum.ne']
    have h1 : 1 - (s * g) ^ 2 = (s * t) ^ 2 := by linear_combination -hs2
    have hst : 0 < s * t := mul_pos hs0 ht
    have hlt : ((1 : I) : ℝ) * RadialPair.Simplex.gauge n b ^ 2 < 1 := by
      rw [Set.Icc.coe_one, one_mul, hgb]
      nlinarith
    refine ⟨b, ?_⟩
    change collapseHomotopy n (1, b) = _
    rw [collapseHomotopy_eq_coe n hlt, Set.Icc.coe_one, one_mul, hgb, h1, Real.sqrt_sq hst.le, hb,
      ha, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hst.ne', one_smul]

end Collapse

section Generator

theorem simplyConnected_onePoint {n : ℕ} (hn : 2 ≤ n) :
    SimplyConnectedSpace (OnePoint (Fin n → ℝ)) := by
  have e : OnePoint (Fin n → ℝ) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    onePointEquivSphereOfFinrankEq (by simp)
  have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
      (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
        exact_mod_cast (by omega : 1 < n + 1)) 0 zero_le_one)
  have := Novikov.SmoothCobordism.Slide.simplyConnectedSpace_sphere
    (E := EuclideanSpace ℝ (Fin (n + 1))) (by rw [finrank_euclideanSpace_fin]; omega)
  exact e.toHomotopyEquiv.simplyConnectedSpace

theorem subsingleton_homology_onePoint {n k : ℕ} (hk : k + 1 < n) :
    Subsingleton (Homology ℤ (OnePoint (Fin n → ℝ)) (k + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : OnePoint (Fin (m + 1) → ℝ) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 :=
    onePointEquivSphereOfFinrankEq (by simp)
  have := Novikov.Serre.subsingleton_homology_sphere ℤ m k (by omega)
  exact (Novikov.oaiHomologyHomotopyEquiv ℤ e.toHomotopyEquiv (k + 1)).injective.subsingleton

theorem contractible_compl_onePoint {n : ℕ} (y : OnePoint (Fin n → ℝ)) :
    ContractibleSpace ({y}ᶜ : Set (OnePoint (Fin n → ℝ))) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have e : OnePoint (Fin n → ℝ) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    onePointEquivSphereOfFinrankEq (by simp)
  set f := stereographic' n (e y) with hf
  have h₁ : ({y}ᶜ : Set (OnePoint (Fin n → ℝ))) ≃ₜ
      ({e y}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :=
    e.subtype fun z => not_congr e.injective.eq_iff.symm
  have h₂ : ({e y}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ≃ₜ
      EuclideanSpace ℝ (Fin n) :=
    ((Homeomorph.setCongr (by rw [show f.source = {e y}ᶜ from stereographic'_source ..])).trans
      f.toHomeomorphSourceTarget).trans
      ((Homeomorph.setCongr (show f.target = univ from stereographic'_target ..)).trans
        (Homeomorph.Set.univ _))
  exact (h₁.trans h₂).contractibleSpace

theorem vanishes_onePoint {n : ℕ} (hn : 2 ≤ n) :
    ∀ i < n, Hurewicz.Vanishes (OnePoint.infty : OnePoint (Fin n → ℝ)) i := by
  have := simplyConnected_onePoint hn
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    match i, ih, hi with
    | 0, _, _ => exact Hurewicz.LowDegree.vanishes_zero
    | 1, _, _ => exact Hurewicz.LowDegree.vanishes_one
    | k + 2, ih, hi =>
      obtain ⟨t⟩ : Nonempty (Hurewicz.SimplexHomotopies
          (OnePoint.infty : OnePoint (Fin n → ℝ)) (fun i => i ≤ k + 1) (k + 3)) :=
        Hurewicz.SimplexHomotopies.exists_of_vanishes
          (fun i _ hik => ih i (by omega) (by omega)) (fun i _ h => by omega)
      exact Hurewicz.SimplexHomotopies.vanishes_of_homology t le_rfl (by omega) le_rfl
        (subsingleton_homology_onePoint (by omega))

variable {X : Type} [TopologicalSpace X] {x : X} {n : ℕ}

def basedCycle (f : BasedSimplex x (n + 1)) : Chains ℤ X (n + 1) :=
  generator f.simplex - generator (ContinuousMap.const (Simplex (n + 1)) x)

theorem boundary_basedCycle (f : BasedSimplex x (n + 1)) : boundary ℤ n (basedCycle f) = 0 := by
  rw [basedCycle, map_sub, boundary_generator, boundary_generator, sub_eq_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show f.simplex.comp (facet i) = (ContinuousMap.const _ x).comp (facet i) from
    ContinuousMap.ext fun a => f.boundary_eq _ (SimplexBoundary.facet_mem_boundary i a)]

def basedClass (f : BasedSimplex x (n + 1)) : Homology ℤ X (n + 1) :=
  (singularComplex ℤ X).cycleClass (basedCycle f) (boundary_basedCycle f)

theorem boundary_generator_const (m : ℕ) :
    boundary ℤ m (generator (ContinuousMap.const (Simplex (m + 1)) x)) =
      (if Even (m + 2) then 0 else 1 : ℤ) •
        generator (ContinuousMap.const (Simplex m) x) := by
  have h : ∀ i : Fin (m + 2), (ContinuousMap.const (Simplex (m + 1)) x).comp (facet i) =
      ContinuousMap.const (Simplex m) x := fun _ => rfl
  simp only [boundary_generator, h]
  rw [← Finset.sum_smul, Fin.sum_neg_one_pow]

theorem mem_span_basedClass (hv : ∀ i < n + 1, Hurewicz.Vanishes x i)
    (u : Homology ℤ X (n + 1)) :
    u ∈ Submodule.span ℤ (range (basedClass (x := x) (n := n))) := by
  obtain ⟨(z : Chains ℤ X (n + 1)), hz, rfl⟩ :=
    (singularComplex ℤ X).exists_representative (n + 1) u
  have hz0 : boundary ℤ n z = 0 := hz
  obtain ⟨t⟩ : Nonempty (Hurewicz.SimplexHomotopies x (fun i => i < n + 1) (n + 1)) :=
    Hurewicz.SimplexHomotopies.exists_of_vanishes (fun i _ hi => hv i hi) (fun i _ h => by omega)
  have hP := boundary_homotopyPrism t le_rfl z
  rw [hz0, map_zero, sub_zero] at hP
  let b : SingularSimplex X (n + 1) → BasedSimplex x (n + 1) :=
    fun f => t.basedEndpoint le_rfl (Nat.lt_succ_self n) f
  set s := ∑ f ∈ z.support, z f • basedCycle (b f) with hs
  set a := ∑ f ∈ z.support, z f with ha
  set κ := generator (R := ℤ) (ContinuousMap.const (Simplex (n + 1)) x) with hκ
  have hE : endpointChain t (n + 1) z = s + a • κ := by
    have h : endpointChain t (n + 1) z = ∑ f ∈ z.support, z f • generator (b f).simplex := by
      rw [endpointChain]
      exact Finsupp.linearCombination_apply ℤ z
    rw [h, hs, ha, Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← smul_add, basedCycle, sub_add_cancel]
  have hsb : boundary ℤ n s = 0 := by
    rw [hs, map_sum]
    exact Finset.sum_eq_zero fun f _ => by rw [map_smul, boundary_basedCycle, smul_zero]
  have hab : boundary ℤ n (a • κ) = 0 := by
    have h : endpointChain t (n + 1) z =
        z - boundary ℤ (n + 1) (homotopyPrism t (n + 1) z) := by
      rw [hP, sub_sub_cancel]
    have h' : boundary ℤ n (endpointChain t (n + 1) z) = 0 := by
      rw [h, map_sub, hz0, zero_sub, neg_eq_zero]
      exact (singularComplex ℤ X).d_sq n _
    rwa [hE, map_add, hsb, zero_add] at h'
  obtain ⟨w, hw⟩ : a • κ ∈ LinearMap.range (boundary ℤ (n + 1)) := by
    rcases Nat.even_or_odd (n + 1) with he | ho
    · have h2 : ¬Even (n + 2) := by
        rw [Nat.even_add_one]
        exact not_not_intro he
      rw [map_smul, hκ, boundary_generator_const, ite_eq_right h2, one_smul] at hab
      have ha0 : a = 0 := by
        have h := DFunLike.congr_fun hab (ContinuousMap.const (Simplex n) x)
        change (a • Finsupp.single (ContinuousMap.const (Simplex n) x) (1 : ℤ)) _ = 0 at h
        rwa [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h
      rw [ha0, zero_smul]
      exact Submodule.zero_mem _
    · have h3 : ¬Even (n + 1 + 2) := by
        rw [Nat.not_even_iff_odd]
        exact ho.add_even even_two
      refine ⟨a • generator (ContinuousMap.const (Simplex (n + 1 + 1)) x), ?_⟩
      rw [map_smul, boundary_generator_const, ite_eq_right h3, one_smul]
  have hsc : s ∈ (singularComplex ℤ X).cycles (n + 1) := hsb
  have hclass : (singularComplex ℤ X).cycleClass z hz =
      (singularComplex ℤ X).cycleClass s hsc := by
    refine ((singularComplex ℤ X).cycleClass_eq_iff hz hsc).2
      ⟨homotopyPrism t (n + 1) z + w, ?_⟩
    change boundary ℤ (n + 1) (homotopyPrism t (n + 1) z + w) = z - s
    rw [map_add, hP, hw, hE]
    abel
  have hsum : (singularComplex ℤ X).cycleClass s hsc =
      ∑ f ∈ z.support, z f • basedClass (b f) := by
    have h : (⟨s, hsc⟩ : (singularComplex ℤ X).cycles (n + 1)) =
        ∑ f ∈ z.support, z f • (⟨basedCycle (b f), boundary_basedCycle (b f)⟩ :
          (singularComplex ℤ X).cycles (n + 1)) := by
      refine Subtype.ext ?_
      rw [AddSubmonoidClass.coe_finsetSum]
      exact hs
    change (singularComplex ℤ X).quotientMap (n + 1) ⟨s, hsc⟩ = _
    rw [h, map_sum]
    exact Finset.sum_congr rfl fun f _ => map_smul _ _ _
  rw [hclass, hsum]
  exact Submodule.sum_mem _ fun f _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b f, rfl⟩)

theorem isLocalGenerator_simplexCoord {n : ℕ} (hn : 1 ≤ n)
    (τ : C(Simplex (n + 1), Fin (n + 1) → ℝ)) (hτ : ∀ a, τ a = simplexCoord (n + 1) a) :
    IsLocalGenerator (n + 1) (0 : Fin (n + 1) → ℝ) (generator τ) := by
  let ι : C(Fin (n + 1) → ℝ, OnePoint (Fin (n + 1) → ℝ)) := ⟨OnePoint.some, OnePoint.continuous_coe⟩
  have hι : IsOpenEmbedding ι := OnePoint.isOpenEmbedding_coe
  have := contractible_compl_onePoint (ι 0)
  have hbij := OAI.Topology.SingularHomology.Relative.bijective_projection ℤ
    ({ι 0}ᶜ : Set (OnePoint (Fin (n + 1) → ℝ))) n
  obtain ⟨d, hd⟩ := exists_localGenerator_vectorSpace (E := Fin (n + 1) → ℝ) (j := n)
    (by rw [finrank_fin_fun])
  obtain ⟨-, e₁, -⟩ := (localGenerator_push hι hd.1).1 hd
  let eX : Homology ℤ (OnePoint (Fin (n + 1) → ℝ)) (n + 1) ≃ₗ[ℤ] ℤ :=
    (LinearEquiv.ofBijective _ hbij).trans e₁
  let c : BasedSimplex (OnePoint.infty : OnePoint (Fin (n + 1) → ℝ)) (n + 1) :=
    ⟨collapseSimplex (n + 1), fun a ha => collapseSimplex_of_mem_boundary _ ha⟩
  have hq : IsQuotientMap (collapseSimplex (n + 1)) :=
    (collapseSimplex (n + 1)).continuous.isClosedMap.isQuotientMap
      (collapseSimplex (n + 1)).continuous (surjective_collapseSimplex _ (by omega))
  have hvert : (vertex 0 : Simplex (n + 1)) ∈ SimplexBoundary.boundary (n + 1) :=
    vertex_zero_mem_boundary _ (by omega)
  have hgen : ∀ u, u ∈ Submodule.span ℤ {basedClass c} := by
    intro u
    refine Submodule.span_le.2 ?_
      (mem_span_basedClass (vanishes_onePoint (n := n + 1) (by omega)) u)
    rintro _ ⟨f, rfl⟩
    have hf : FactorsThrough f.simplex (collapseSimplex (n + 1)) := by
      intro a b hab
      by_cases ha : a ∈ SimplexBoundary.boundary (n + 1)
      · have hb : b ∈ SimplexBoundary.boundary (n + 1) := by
          by_contra hb
          exact hb (collapseSimplex_eq_iff _ hab.symm hb ▸ ha)
        rw [f.boundary_eq a ha, f.boundary_eq b hb]
      · rw [collapseSimplex_eq_iff _ hab ha]
    set g := hq.lift f.simplex hf with hg
    have hgc : g.comp (collapseSimplex (n + 1)) = f.simplex := hq.lift_comp f.simplex hf
    have hg0 : g OnePoint.infty = OnePoint.infty := by
      have h := DFunLike.congr_fun hgc (vertex 0)
      rwa [ContinuousMap.comp_apply, collapseSimplex_of_mem_boundary _ hvert,
        f.boundary_eq _ hvert] at h
    have hcyc : push ℤ g (n + 1) (basedCycle c) = basedCycle f := by
      rw [basedCycle, basedCycle, map_sub, push_generator, push_generator,
        show g.comp c.simplex = f.simplex from hgc,
        show g.comp (ContinuousMap.const (Simplex (n + 1)) OnePoint.infty) =
          ContinuousMap.const _ OnePoint.infty from ContinuousMap.ext fun _ => hg0]
    have hm : (inducedMap ℤ g).homologyMap (n + 1) (basedClass c) = basedClass f :=
      congrArg ((singularComplex ℤ (OnePoint (Fin (n + 1) → ℝ))).quotientMap (n + 1))
        (Subtype.ext hcyc)
    set ψ := (inducedMap ℤ g).homologyMap (n + 1)
    have h1 : basedClass c = eX (basedClass c) • eX.symm 1 := by
      apply eX.injective
      rw [map_zsmul, eX.apply_symm_apply, smul_eq_mul, mul_one]
    have h2 : ψ (basedClass c) = eX (ψ (eX.symm 1)) • basedClass c := by
      apply eX.injective
      conv_lhs => rw [h1]
      rw [map_zsmul, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul, mul_comm]
    rw [← hm, h2]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hunit : eX (basedClass c) = 1 ∨ eX (basedClass c) = -1 := by
    obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.1 (hgen (eX.symm 1))
    have h := congrArg eX hm
    rw [map_zsmul, eX.apply_symm_apply, smul_eq_mul] at h
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' h with ⟨-, h⟩ | ⟨-, h⟩
    exacts [Or.inl h, Or.inr h]
  have key : IsLocalGenerator (n + 1) (ι 0) (basedCycle c) := by
    have hc : (supportedComplex ℤ ({ι 0}ᶜ : Set _)).projection.f (n + 1) (basedCycle c) ∈
        (Relative.complex ℤ ({ι 0}ᶜ : Set _)).cycles (n + 1) :=
      (supportedComplex ℤ ({ι 0}ᶜ : Set _)).projection.maps_cycles (boundary_basedCycle c)
    obtain ⟨s, hs⟩ : ∃ s : ℤ ≃ₗ[ℤ] ℤ, s (eX (basedClass c)) = 1 := by
      rcases hunit with h | h
      · exact ⟨LinearEquiv.refl ℤ ℤ, h⟩
      · exact ⟨LinearEquiv.neg ℤ, by rw [h]; rfl⟩
    exact ⟨hc, e₁.trans s, hs⟩
  have hτι : IsLocalGenerator (n + 1) (ι 0) (push ℤ ι (n + 1) (generator τ)) := by
    refine localGenerator_congr ?_ key
    rw [push_generator]
    have h0 : (collapseHomotopy (n + 1)).comp (sliceSimplex 0 (n + 1)) = ι.comp τ := by
      refine ContinuousMap.ext fun a => ?_
      change collapseHomotopy (n + 1) (0, a) = ((τ a : Fin (n + 1) → ℝ) : OnePoint _)
      rw [collapseHomotopy_zero, hτ]
    have h1 : (collapseHomotopy (n + 1)).comp (sliceSimplex 1 (n + 1)) =
        collapseSimplex (n + 1) := rfl
    have hH := sub_mem_of_homotopy (collapseHomotopy (n + 1)) (A := ({ι 0}ᶜ : Set _))
      fun t a ha => collapseHomotopy_ne_zero _ ha
    rw [h0, h1] at hH
    have hκ : generator (ContinuousMap.const (Simplex (n + 1))
        (OnePoint.infty : OnePoint (Fin (n + 1) → ℝ))) ∈
          supportedIn ℤ ({ι 0}ᶜ : Set _) (n + 1) :=
      generator_mem_supported fun _ => OnePoint.infty_ne_coe _
    have e : generator (ι.comp τ) - basedCycle c =
        generator (ι.comp τ) - generator (collapseSimplex (n + 1)) +
          generator (ContinuousMap.const _ OnePoint.infty) := by
      rw [basedCycle]
      change _ - (generator (collapseSimplex (n + 1)) - generator _) = _
      abel
    rw [e]
    exact add_mem hH (Submodule.mem_sup_right hκ)
  refine (localGenerator_push hι ?_).2 hτι
  refine (Subcomplex.projection_mem_cycles _).2 ?_
  change boundary ℤ n (generator τ) ∈ supportedIn ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ)) n
  rw [boundary_generator]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (generator_mem_supported fun b => ?_)
  change τ (facet i b) ≠ 0
  rw [hτ]
  exact simplexCoord_ne_zero_of_mem_boundary (SimplexBoundary.facet_mem_boundary i b)

end Generator

end Novikov.WallSurgery.Even
