module

public import Novikov.Microbundle.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.Lattice

@[expose] public section

noncomputable section

open Set Function Topology MeasureTheory Convexity Metric

namespace Novikov

section Layers

variable {V : Type*} [Fintype V] [DecidableEq V]

def layerBound (w : V → ℝ) (A : Finset V) : ℝ := Aᶜ.fold max 0 w

def layerWeight (w : V → ℝ) (A : Finset V) : ℝ :=
  if h : A.Nonempty then max 0 (A.inf' h w - layerBound w A) else 0

theorem layerBound_nonneg (w : V → ℝ) (A : Finset V) : 0 ≤ layerBound w A :=
  (Finset.le_fold_max 0).mpr (Or.inl le_rfl)

theorem layerBound_le_iff (w : V → ℝ) (A : Finset V) {t : ℝ} (ht : 0 ≤ t) :
    layerBound w A ≤ t ↔ ∀ u ∉ A, w u ≤ t := by
  rw [layerBound, Finset.fold_max_le]
  simp only [Finset.mem_compl]
  exact ⟨fun h => h.2, fun h => ⟨ht, h⟩⟩

theorem layerWeight_nonneg (w : V → ℝ) (A : Finset V) : 0 ≤ layerWeight w A := by
  unfold layerWeight
  split
  · exact le_max_left _ _
  · exact le_rfl

theorem continuous_layerWeight {Y : Type*} [TopologicalSpace Y] {w : Y → V → ℝ}
    (hw : Continuous w) (A : Finset V) : Continuous fun y => layerWeight (w y) A := by
  have hv (u : V) : Continuous fun y => w y u := (continuous_apply u).comp hw
  have hb : Continuous fun y => layerBound (w y) A := by
    unfold layerBound
    induction Aᶜ using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert u s hu ih =>
      simp only [Finset.fold_insert hu]
      exact (hv u).max ih
  by_cases h : A.Nonempty
  · simp only [layerWeight, dite_eq_left h]
    exact continuous_const.max ((Continuous.finset_inf'_apply h fun u _ => hv u).sub hb)
  · simp only [layerWeight, dite_eq_right h]
    exact continuous_const

theorem lt_iff_of_mem_layer (w : V → ℝ) {A : Finset V} {t : ℝ} (ht : 0 ≤ t) :
    Finset.univ.filter (fun u => t < w u) = A ↔
      (∀ u ∈ A, t < w u) ∧ layerBound w A ≤ t := by
  rw [layerBound_le_iff w A ht]
  constructor
  · rintro rfl
    refine ⟨fun u hu => (Finset.mem_filter.mp hu).2, fun u hu => ?_⟩
    exact not_lt.mp fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  · rintro ⟨h1, h2⟩
    ext u
    rw [Finset.mem_filter]
    refine ⟨fun h => ?_, fun h => ⟨Finset.mem_univ _, h1 u h⟩⟩
    by_contra hn
    exact absurd h.2 (not_lt.mpr (h2 u hn))

theorem sum_layerWeight_mem {w : V → ℝ} (hw : ∀ u, 0 ≤ w u) (v : V) :
    ∑ A with v ∈ A, layerWeight w A = w v := by
  set S : Finset V → Set ℝ := fun A =>
    {t | 0 ≤ t ∧ Finset.univ.filter (fun u => t < w u) = A}
  have hS (A : Finset V) (hA : A.Nonempty) :
      S A = Ico (layerBound w A) (A.inf' hA w) := by
    ext t
    constructor
    · rintro ⟨ht, h⟩
      obtain ⟨h1, h2⟩ := (lt_iff_of_mem_layer w ht).mp h
      exact ⟨h2, (Finset.lt_inf'_iff hA).mpr h1⟩
    · rintro ⟨h1, h2⟩
      have ht : 0 ≤ t := (layerBound_nonneg w A).trans h1
      exact ⟨ht, (lt_iff_of_mem_layer w ht).mpr ⟨(Finset.lt_inf'_iff hA).mp h2, h1⟩⟩
  have hvol (A : Finset V) (hA : v ∈ A) : volume (S A) = ENNReal.ofReal (layerWeight w A) := by
    have h : A.Nonempty := ⟨v, hA⟩
    rw [hS A h, Real.volume_Ico, layerWeight, dite_eq_left h]
    rcases le_total (A.inf' h w - layerBound w A) 0 with h0 | h0
    · rw [max_eq_left h0, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h0]
    · rw [max_eq_right h0]
  have hu : (⋃ A ∈ Finset.univ.filter (fun A => v ∈ A), S A) = Ico 0 (w v) := by
    ext t
    simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop, mem_Ico]
    constructor
    · rintro ⟨A, hv, ht, rfl⟩
      exact ⟨ht, (Finset.mem_filter.mp hv).2⟩
    · rintro ⟨ht, hv⟩
      exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, ht, rfl⟩
  have hd : (↑(Finset.univ.filter (fun A : Finset V => v ∈ A)) : Set (Finset V)).PairwiseDisjoint
      S := by
    intro A _ B _ hAB
    refine disjoint_left.mpr fun t hA hB => hAB ?_
    rw [← hA.2, ← hB.2]
  have hm (A : Finset V) (hA : A ∈ Finset.univ.filter (fun A : Finset V => v ∈ A)) :
      MeasurableSet (S A) := by
    rw [hS A ⟨v, (Finset.mem_filter.mp hA).2⟩]
    exact measurableSet_Ico
  have h := measure_biUnion_finset (μ := volume) hd hm
  rw [hu, Real.volume_Ico, sub_zero,
    Finset.sum_congr rfl fun A hA => hvol A (Finset.mem_filter.mp hA).2,
    ← ENNReal.ofReal_sum_of_nonneg fun A _ => layerWeight_nonneg w A] at h
  exact ((ENNReal.ofReal_eq_ofReal_iff (hw v)
    (Finset.sum_nonneg fun A _ => layerWeight_nonneg w A)).mp h).symm

theorem sum_layerWeight_smul {w : V → ℝ} (hw : ∀ u, 0 ≤ w u) {F : Type*} [AddCommGroup F]
    [Module ℝ F] (c : V → F) :
    ∑ A : Finset V, layerWeight w A • ∑ u ∈ A, c u = ∑ u, w u • c u := by
  have h (A : Finset V) : layerWeight w A • ∑ u ∈ A, c u =
      ∑ u, if u ∈ A then layerWeight w A • c u else 0 := by
    rw [Finset.smul_sum, Finset.sum_ite_mem, Finset.univ_inter]
  rw [Finset.sum_congr rfl fun A _ => h A, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_filter, ← Finset.sum_smul, sum_layerWeight_mem hw]

theorem subset_or_subset_of_layerWeight_pos {w : V → ℝ} {A B : Finset V}
    (hA : 0 < layerWeight w A) (hB : 0 < layerWeight w B) : A ⊆ B ∨ B ⊆ A := by
  have key (C : Finset V) (hC : 0 < layerWeight w C) :
      ∃ t, 0 ≤ t ∧ Finset.univ.filter (fun u => t < w u) = C := by
    have h : C.Nonempty := by
      by_contra h
      rw [layerWeight, dite_eq_right h] at hC
      exact lt_irrefl _ hC
    rw [layerWeight, dite_eq_left h] at hC
    have hlt : layerBound w C < C.inf' h w := by
      by_contra hn
      rw [max_eq_left (sub_nonpos.mpr (not_lt.mp hn))] at hC
      exact lt_irrefl _ hC
    exact ⟨_, layerBound_nonneg w C, (lt_iff_of_mem_layer w (layerBound_nonneg w C)).mpr
      ⟨(Finset.lt_inf'_iff h).mp hlt, le_rfl⟩⟩
  obtain ⟨s, -, rfl⟩ := key A hA
  obtain ⟨t, -, rfl⟩ := key B hB
  rcases le_total s t with h | h
  · refine Or.inr fun u hu => ?_
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨hu.1, h.trans_lt hu.2⟩
  · refine Or.inl fun u hu => ?_
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨hu.1, h.trans_lt hu.2⟩

theorem pos_of_layerWeight_pos {w : V → ℝ} {A : Finset V} (hA : 0 < layerWeight w A) {u : V}
    (hu : u ∈ A) : 0 < w u := by
  have h : A.Nonempty := ⟨u, hu⟩
  rw [layerWeight, dite_eq_left h] at hA
  have hlt : layerBound w A < A.inf' h w := by
    by_contra hn
    rw [max_eq_left (sub_nonpos.mpr (not_lt.mp hn))] at hA
    exact lt_irrefl _ hA
  exact (layerBound_nonneg w A).trans_lt (hlt.trans_le (Finset.inf'_le _ hu))

end Layers

abbrev ChainSpace (P : Type*) [PartialOrder P] :=
  {p : StdSimplex ℝ P // IsChain (· ≤ ·) (p.weights.support : Set P)}

theorem isEuclideanNeighborhoodRetract_chainSpace (P : Type*) [PartialOrder P] [Fintype P] :
    IsEuclideanNeighborhoodRetract (ChainSpace P) := by
  classical
  set N := Fintype.card P
  let σ : Fin N ≃ P := (Fintype.equivFin P).symm
  let pos : (Fin N → ℝ) → P → ℝ := fun y u => max 0 (y (σ.symm u))
  have hpos : Continuous pos := continuous_pi fun u => continuous_const.max (continuous_apply _)
  let good : P → Finset (Finset P) := fun u =>
    Finset.univ.filter fun A => u ∈ A ∧ IsChain (· ≤ ·) (A : Set P)
  let q : (Fin N → ℝ) → P → ℝ := fun y u => ∑ A ∈ good u, layerWeight (pos y) A
  have hq : Continuous q := continuous_pi fun u =>
    continuous_finsetSum _ fun A _ => continuous_layerWeight hpos A
  have hq0 (y u) : 0 ≤ q y u := Finset.sum_nonneg fun A _ => layerWeight_nonneg _ _
  let s : (Fin N → ℝ) → ℝ := fun y => ∑ u, q y u
  have hs : Continuous s := continuous_finsetSum _ fun u _ => (continuous_apply u).comp hq
  set W : Set (Fin N → ℝ) := {y | 0 < s y}
  have hW : IsOpen W := isOpen_lt continuous_const hs
  have hchain (y : Fin N → ℝ) :
      IsChain (· ≤ ·) {u : P | 0 < q y u} := by
    intro a ha b hb hab
    obtain ⟨A, hA, hA0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt (show 0 < q y a from ha))
    obtain ⟨B, hB, hB0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt (show 0 < q y b from hb))
    obtain ⟨-, haA, hAc⟩ := Finset.mem_filter.mp hA
    obtain ⟨-, hbB, hBc⟩ := Finset.mem_filter.mp hB
    rcases subset_or_subset_of_layerWeight_pos
      (lt_of_le_of_ne (layerWeight_nonneg _ _) (Ne.symm hA0))
      (lt_of_le_of_ne (layerWeight_nonneg _ _) (Ne.symm hB0)) with h | h
    · exact hBc (h haA) hbB hab
    · exact hAc haA (h hbB) hab
  let pt (y : W) : StdSimplex ℝ P :=
    ⟨Finsupp.equivFunOnFinite.symm fun u => q y.1 u / s y.1,
      fun u => div_nonneg (hq0 _ _) (le_of_lt y.2), by
      rw [Finsupp.sum_fintype _ _ fun _ => rfl]
      change ∑ u, q y.1 u / s y.1 = 1
      rw [← Finset.sum_div]
      exact div_self (ne_of_gt y.2)⟩
  have hptw (y : W) (u : P) : (pt y).weights u = q y.1 u / s y.1 := rfl
  have hptc (y : W) : IsChain (· ≤ ·) ((pt y).weights.support : Set P) := by
    refine (hchain y.1).mono fun u hu => ?_
    have h : q y.1 u / s y.1 ≠ 0 := Finsupp.mem_support_iff.mp hu
    exact lt_of_le_of_ne (hq0 _ _) fun e => h (by rw [← e, zero_div])
  let r : C(W, ChainSpace P) := ⟨fun y => ⟨pt y, hptc y⟩, by
    refine Continuous.subtype_mk ?_ _
    refine (StdSimplex.isEmbedding_toFun_comp_weights ℝ P).continuous_iff.mpr ?_
    refine continuous_pi fun u => ?_
    exact (((continuous_apply u).comp hq).comp continuous_subtype_val).div
      (hs.comp continuous_subtype_val) fun y => ne_of_gt y.2⟩
  let coords (p : ChainSpace P) : Fin N → ℝ := fun i => p.1.weights (σ i)
  have hcoords : Continuous coords := by
    refine continuous_pi fun i => ?_
    exact (continuous_apply (σ i)).comp
      ((StdSimplex.isEmbedding_toFun_comp_weights ℝ P).continuous.comp continuous_subtype_val)
  have hfix (p : ChainSpace P) (u : P) : q (coords p) u = p.1.weights u := by
    have hposc : pos (coords p) = fun u => p.1.weights u := by
      funext v
      change max 0 (p.1.weights (σ (σ.symm v))) = p.1.weights v
      rw [σ.apply_symm_apply, max_eq_right (show (0 : ℝ) ≤ p.1.weights v from p.1.nonneg v)]
    change ∑ A ∈ good u, layerWeight (pos (coords p)) A = _
    rw [hposc, ← sum_layerWeight_mem (fun v => p.1.nonneg v) u]
    refine Finset.sum_subset_zero_on_sdiff (fun A hA => ?_) (fun A hA => ?_) fun _ _ => rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hA).2.1⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hA
      by_contra h0
      have hp : 0 < layerWeight (fun v => p.1.weights v) A :=
        lt_of_le_of_ne (layerWeight_nonneg _ _) (Ne.symm h0)
      refine h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1).2, ?_⟩)
      refine p.2.mono fun v hv => ?_
      exact Finsupp.mem_support_iff.mpr (ne_of_gt (pos_of_layerWeight_pos hp hv))
  have hsum (p : ChainSpace P) : s (coords p) = 1 := by
    have h := p.1.total
    rw [Finsupp.sum_fintype _ _ fun _ => rfl] at h
    change ∑ u, q (coords p) u = 1
    rw [Finset.sum_congr rfl fun u _ => hfix p u]
    exact h
  have hmem (p : ChainSpace P) : coords p ∈ W := by
    change 0 < s (coords p)
    rw [hsum]
    exact one_pos
  refine ⟨N, W, hW, ⟨fun p => ⟨coords p, hmem p⟩, hcoords.subtype_mk _⟩, r, fun p => ?_⟩
  refine Subtype.ext (StdSimplex.ext (Finsupp.ext fun u => ?_))
  change q (coords p) u / s (coords p) = p.1.weights u
  rw [hfix, hsum, div_one]

theorem exists_chainSpace_dominating_sphere (d : ℕ) :
    ∃ (P : Type) (_ : PartialOrder P) (_ : Finite P)
      (a : C(ChainSpace P, sphere (0 : Fin d → ℝ) 1))
      (b : C(sphere (0 : Fin d → ℝ) 1, ChainSpace P)),
      (a.comp b).Homotopic (ContinuousMap.id _) := by
  classical
  set S := sphere (0 : Fin d → ℝ) 1
  have hcomp : IsCompact (univ : Set S) := isCompact_univ
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover (fun v : S => ball v (1 / 4))
    (fun _ => isOpen_ball) fun x _ => mem_iUnion.mpr ⟨x, mem_ball_self (by norm_num)⟩
  set V := {v : S // v ∈ t}
  have hcover (x : S) : ∃ v : V, dist x v.1 < 1 / 4 := by
    obtain ⟨v, hv, hx⟩ := mem_iUnion₂.mp (ht (mem_univ x))
    exact ⟨⟨v, hv⟩, hx⟩
  let bump : S → V → ℝ := fun x v => max 0 (1 / 4 - dist x v.1)
  have hbump0 (x v) : 0 ≤ bump x v := le_max_left _ _
  have hbc : Continuous bump := continuous_pi fun v =>
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  let tot : S → ℝ := fun x => ∑ v, bump x v
  have htot (x : S) : 0 < tot x := by
    obtain ⟨v, hv⟩ := hcover x
    refine Finset.sum_pos' (fun u _ => hbump0 x u) ⟨v, Finset.mem_univ _, ?_⟩
    exact lt_max_of_lt_right (sub_pos.mpr hv)
  let lam : S → V → ℝ := fun x v => bump x v / tot x
  have hlam0 (x v) : 0 ≤ lam x v := div_nonneg (hbump0 _ _) (htot x).le
  have hlam1 (x : S) : ∑ v, lam x v = 1 := by
    change ∑ v, bump x v / tot x = 1
    rw [← Finset.sum_div]
    exact div_self (htot x).ne'
  have hlamc : Continuous lam := continuous_pi fun v =>
    ((continuous_apply v).comp hbc).div
      (continuous_finsetSum _ fun u _ => (continuous_apply u).comp hbc) fun x => (htot x).ne'
  have hnear (x : S) (v : V) (h : 0 < lam x v) : dist x v.1 < 1 / 4 := by
    by_contra hn
    have : bump x v = 0 := max_eq_left (sub_nonpos.mpr (not_lt.mp hn))
    simp only [lam, this, zero_div, lt_self_iff_false] at h
  let P := {A : Finset V // A.Nonempty ∧ ∃ y : S, ∀ v ∈ A, dist y v.1 < 1 / 4}
  let weight (x : S) (A : P) : ℝ := (A.1.card : ℝ) * layerWeight (lam x) A.1
  have hw0 (x A) : 0 ≤ weight x A := mul_nonneg (Nat.cast_nonneg _) (layerWeight_nonneg _ _)
  have hP (x : S) (A : Finset V) (hA : 0 < layerWeight (lam x) A) :
      A.Nonempty ∧ ∃ y : S, ∀ v ∈ A, dist y v.1 < 1 / 4 := by
    refine ⟨?_, x, fun v hv => hnear x v (pos_of_layerWeight_pos hA hv)⟩
    by_contra h
    rw [layerWeight, dite_eq_right h] at hA
    exact lt_irrefl _ hA
  have hext {F : Type} [AddCommGroup F] [Module ℝ F] (x : S) (f : Finset V → F)
      (hf : ∀ A, layerWeight (lam x) A = 0 → f A = 0) :
      ∑ A : P, f A.1 = ∑ A : Finset V, f A := by
    rw [← Finset.sum_subtype (p := fun A : Finset V => A.Nonempty ∧ ∃ y : S, ∀ v ∈ A,
      dist y v.1 < 1 / 4) (Finset.univ.filter fun A : Finset V => A.Nonempty ∧ ∃ y : S, ∀ v ∈ A,
      dist y v.1 < 1 / 4) (fun A => by simp) f]
    refine Finset.sum_filter_of_ne fun A _ hA => hP x A ?_
    exact lt_of_le_of_ne (layerWeight_nonneg _ _) fun h => hA (hf A h.symm)
  have hwsum (x : S) : ∑ A : P, weight x A = 1 := by
    have h := hext x (F := ℝ) (fun A => (A.card : ℝ) * layerWeight (lam x) A)
      fun A h => by rw [h, mul_zero]
    change ∑ A : P, (A.1.card : ℝ) * layerWeight (lam x) A.1 = 1
    rw [h]
    have h2 := sum_layerWeight_smul (w := lam x) (hlam0 x) (F := ℝ) fun _ => (1 : ℝ)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul] at h2
    rw [Finset.sum_congr rfl fun A _ => mul_comm _ _, h2, hlam1]
  let pt (x : S) : StdSimplex ℝ P :=
    ⟨Finsupp.equivFunOnFinite.symm (weight x), fun A => hw0 x A, by
      rw [Finsupp.sum_fintype _ _ fun _ => rfl]
      exact hwsum x⟩
  have hptc (x : S) : IsChain (· ≤ ·) ((pt x).weights.support : Set P) := by
    intro A hA B hB _
    have hpos (C : P) (hC : C ∈ (pt x).weights.support) : 0 < layerWeight (lam x) C.1 := by
      have h : weight x C ≠ 0 := Finsupp.mem_support_iff.mp hC
      exact lt_of_le_of_ne (layerWeight_nonneg _ _) fun e => h
        (show (C.1.card : ℝ) * _ = 0 by rw [← e, mul_zero])
    exact subset_or_subset_of_layerWeight_pos (hpos A hA) (hpos B hB)
  let b : C(S, ChainSpace P) := ⟨fun x => ⟨pt x, hptc x⟩, by
    refine Continuous.subtype_mk ?_ _
    refine (StdSimplex.isEmbedding_toFun_comp_weights ℝ P).continuous_iff.mpr ?_
    exact continuous_pi fun A => continuous_const.mul (continuous_layerWeight hlamc A.1)⟩
  let center (A : P) : Fin d → ℝ := (A.1.card : ℝ)⁻¹ • ∑ v ∈ A.1, v.1.1
  let avg (p : ChainSpace P) : Fin d → ℝ := ∑ A : P, p.1.weights A • center A
  have havgc : Continuous avg := continuous_finsetSum _ fun A _ =>
    ((continuous_apply A).comp ((StdSimplex.isEmbedding_toFun_comp_weights ℝ P).continuous.comp
      continuous_subtype_val)).smul continuous_const
  have hball (y : Fin d → ℝ) {ι : Type} (s : Finset ι) (w : ι → ℝ) (c : ι → Fin d → ℝ)
      (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
      (hc : ∀ i ∈ s, w i ≠ 0 → c i ∈ closedBall y (1 / 4)) :
      ∑ i ∈ s, w i • c i ∈ closedBall y (1 / 4) := by
    have h := (convex_closedBall y (1 / 4)).sum_mem (t := s.filter fun i => w i ≠ 0) (w := w)
      (z := c) (fun i hi => hw i (Finset.mem_filter.mp hi).1)
      (by rw [Finset.sum_filter_ne_zero]; exact hs)
      fun i hi => hc i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
    have e : ∑ i ∈ s.filter fun i => w i ≠ 0, w i • c i = ∑ i ∈ s, w i • c i :=
      Finset.sum_filter_of_ne fun i _ hi h0 => hi (by rw [h0, zero_smul])
    exact e ▸ h
  have havg (p : ChainSpace P) : ∃ y : S, avg p ∈ closedBall (y : Fin d → ℝ) (1 / 4) := by
    have hne : p.1.weights.support.Nonempty := by
      refine Finsupp.support_nonempty_iff.mpr fun h => ?_
      have ht := p.1.total
      rw [h, Finsupp.sum_zero_index] at ht
      exact zero_ne_one ht
    obtain ⟨M, hM, hmax⟩ := p.1.weights.support.exists_maximal hne
    obtain ⟨y, hy⟩ := M.2.2
    have hsub (A : P) (hA : A ∈ p.1.weights.support) : A.1 ⊆ M.1 := by
      rcases eq_or_ne A M with rfl | h
      · exact Subset.rfl
      · rcases p.2 hA hM h with h' | h'
        · exact h'
        · exact hmax hA h'
    have htot := p.1.total
    rw [Finsupp.sum_fintype _ _ fun _ => rfl] at htot
    refine ⟨y, hball _ _ _ _ (fun A _ => p.1.nonneg A) htot fun A _ hA => ?_⟩
    have hA' := hsub A (Finsupp.mem_support_iff.mpr hA)
    have hcard : (A.1.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Finset.card_ne_zero.mpr A.2.1)
    change (A.1.card : ℝ)⁻¹ • ∑ v ∈ A.1, v.1.1 ∈ closedBall (y : Fin d → ℝ) (1 / 4)
    rw [Finset.smul_sum]
    refine hball _ _ _ _ (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)) ?_ fun v hv _ => ?_
    · rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard]
    · rw [mem_closedBall, dist_comm]
      exact (hy v (hA' hv)).le
  have hfar (z : Fin d → ℝ) (y : S) (h : z ∈ closedBall (y : Fin d → ℝ) (1 / 4)) : z ≠ 0 := by
    rintro rfl
    rw [mem_closedBall, dist_zero_left, mem_sphere_zero_iff_norm.mp y.2] at h
    norm_num at h
  have hnm (z : Fin d → ℝ) (hz : z ≠ 0) : ‖z‖⁻¹ • z ∈ S := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hane (p : ChainSpace P) : avg p ≠ 0 := by
    obtain ⟨y, hy⟩ := havg p
    exact hfar _ y hy
  have hac : Continuous fun p => ‖avg p‖⁻¹ • avg p :=
    (havgc.norm.inv₀ fun p => norm_ne_zero_iff.mpr (hane p)).smul havgc
  let a : C(ChainSpace P, S) := ⟨fun p => ⟨_, hnm _ (hane p)⟩, hac.subtype_mk _⟩
  have hab (x : S) : avg (b x) = ∑ v, lam x v • v.1.1 := by
    have h1 (A : P) : weight x A • center A = layerWeight (lam x) A.1 • ∑ v ∈ A.1, v.1.1 := by
      have hcard : (A.1.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr A.2.1)
      change ((A.1.card : ℝ) * layerWeight (lam x) A.1) • ((A.1.card : ℝ)⁻¹ • _) = _
      rw [smul_smul, mul_right_comm, mul_inv_cancel₀ hcard, one_mul]
    change ∑ A : P, weight x A • center A = _
    rw [Finset.sum_congr rfl fun A _ => h1 A,
      hext x (fun A => layerWeight (lam x) A • ∑ v ∈ A, v.1.1) fun A h => by rw [h, zero_smul],
      sum_layerWeight_smul (hlam0 x)]
  have habm (x : S) : avg (b x) ∈ closedBall (x : Fin d → ℝ) (1 / 4) := by
    rw [hab]
    refine hball _ _ _ _ (fun v _ => hlam0 x v) (hlam1 x) fun v _ hv => ?_
    rw [mem_closedBall, dist_comm]
    exact (hnear x v (lt_of_le_of_ne (hlam0 x v) (Ne.symm hv))).le
  have hpath (s : unitInterval) (x : S) :
      (1 - (s : ℝ)) • avg (b x) + (s : ℝ) • (x : Fin d → ℝ) ≠ 0 := by
    refine hfar _ x ?_
    exact convex_closedBall _ _ (habm x) (mem_closedBall_self (by norm_num))
      (sub_nonneg.mpr s.2.2) s.2.1 (sub_add_cancel _ _)
  have hHc : Continuous fun w : unitInterval × S =>
      (1 - (w.1 : ℝ)) • avg (b w.2) + (w.1 : ℝ) • (w.2 : Fin d → ℝ) := by
    have h1 : Continuous fun w : unitInterval × S => (w.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub h1).smul (havgc.comp (b.continuous.comp continuous_snd))).add
      (h1.smul (continuous_subtype_val.comp continuous_snd))
  refine ⟨P, inferInstance, inferInstance, a, b, ⟨
    { toFun := fun w => ⟨_, hnm _ (hpath w.1 w.2)⟩
      continuous_toFun := Continuous.subtype_mk
        ((hHc.norm.inv₀ fun w => norm_ne_zero_iff.mpr (hpath w.1 w.2)).smul hHc) _
      map_zero_left := fun x => by
        refine Subtype.ext ?_
        change ‖(1 - (0 : ℝ)) • avg (b x) + (0 : ℝ) • (x : Fin d → ℝ)‖⁻¹ •
          ((1 - (0 : ℝ)) • avg (b x) + (0 : ℝ) • (x : Fin d → ℝ)) = ‖avg (b x)‖⁻¹ • avg (b x)
        rw [sub_zero, one_smul, zero_smul, add_zero]
      map_one_left := fun x => by
        refine Subtype.ext ?_
        change ‖(1 - (1 : ℝ)) • avg (b x) + (1 : ℝ) • (x : Fin d → ℝ)‖⁻¹ •
          ((1 - (1 : ℝ)) • avg (b x) + (1 : ℝ) • (x : Fin d → ℝ)) = (x : Fin d → ℝ)
        rw [sub_self, zero_smul, one_smul, zero_add, mem_sphere_zero_iff_norm.mp x.2, inv_one,
          one_smul] }⟩⟩

end Novikov
