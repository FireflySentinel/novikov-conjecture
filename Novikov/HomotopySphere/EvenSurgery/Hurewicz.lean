module

public import OAI.Topology.HomotopyGroup.Hurewicz
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

@[expose] public section

noncomputable section

open Set Function Metric Topology unitInterval
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.Topology.HomotopyGroup OAI.Analysis

namespace Novikov.HomotopySphere.EvenSurgery

universe u

def cornerSet (i : ℕ) : Set (Fin i → ℝ) :=
  {t | (∀ j, 0 ≤ t j) ∧ ∑ j, t j ≤ 1}

theorem isClosed_cornerSet (i : ℕ) : IsClosed (cornerSet i) := by
  refine IsClosed.inter ?_ (isClosed_le (continuous_finsetSum _ fun j _ => continuous_apply j)
    continuous_const)
  change IsClosed {t : Fin i → ℝ | ∀ j, 0 ≤ t j}
  rw [ofPred_forall]
  exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)

theorem convex_cornerSet (i : ℕ) : Convex ℝ (cornerSet i) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun j => add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  calc _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
        (mul_le_mul_of_nonneg_left hy.2 hb)
    _ = 1 := by rw [mul_one, mul_one, hab]

theorem isBounded_cornerSet (i : ℕ) : Bornology.IsBounded (cornerSet i) := by
  refine (isBounded_Icc (0 : Fin i → ℝ) 1).subset fun t ht => ⟨ht.1, fun j => ?_⟩
  exact (Finset.single_le_sum (fun l _ => ht.1 l) (Finset.mem_univ j)).trans ht.2

theorem interior_cornerSet (i : ℕ) :
    interior (cornerSet i) = {t | (∀ j, 0 < t j) ∧ ∑ j, t j < 1} := by
  refine Subset.antisymm (fun t ht => ?_) (interior_maximal
    (fun t ht => ⟨fun j => (ht.1 j).le, ht.2.le⟩) ?_)
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 ht)
    have near (j : Fin i) (s : ℝ) (hs : |s| < ε) : update t j (t j + s) ∈ cornerSet i := by
      refine hball ?_
      rw [mem_ball, dist_pi_lt_iff hε]
      intro l
      rcases eq_or_ne l j with rfl | h
      · rwa [update_self, Real.dist_eq, add_sub_cancel_left]
      · rwa [update_of_ne h, dist_self]
    have half : |ε / 2| < ε := by
      rw [abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    refine ⟨fun j => ?_, ?_⟩
    · have h := (near j (-(ε / 2)) (by rwa [abs_neg])).1 j
      rw [update_self] at h
      linarith
    · cases isEmpty_or_nonempty (Fin i) with
      | inl h => simp
      | inr h =>
        obtain ⟨j⟩ := h
        have h₁ := (near j (ε / 2) half).2
        rw [Finset.sum_update_of_mem (Finset.mem_univ j)] at h₁
        have h₂ := Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ j) t
        linarith
  · refine IsOpen.inter ?_ (isOpen_lt (continuous_finsetSum _ fun j _ => continuous_apply j)
      continuous_const)
    change IsOpen {t : Fin i → ℝ | ∀ j, 0 < t j}
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)

theorem interior_unitCube (i : ℕ) :
    interior (Icc (0 : Fin i → ℝ) 1) = univ.pi fun _ => Ioo (0 : ℝ) 1 := by
  rw [← pi_univ_Icc, interior_pi_set finite_univ]
  simp only [Pi.zero_apply, Pi.one_apply, interior_Icc]

theorem exists_simplex_cube_homeomorph (i : ℕ) :
    ∃ e : Simplex i ≃ₜ (Fin i → I),
      ∀ t, t ∈ SimplexBoundary.boundary i ↔ e t ∈ Cube.boundary (Fin i) := by
  have hne₁ : (interior (cornerSet i)).Nonempty := by
    rw [interior_cornerSet]
    have h : (0 : ℝ) < (i + 1 : ℝ)⁻¹ := by positivity
    refine ⟨fun _ => (i + 1 : ℝ)⁻¹, fun _ => h, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← div_eq_mul_inv,
      div_lt_one (by positivity)]
    linarith
  have hne₂ : (interior (Icc (0 : Fin i → ℝ) 1)).Nonempty := by
    rw [interior_unitCube]
    exact ⟨fun _ => 1 / 2, fun _ _ => ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨h₁, a₁, a₂, a₃⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (convex_cornerSet i) hne₁ (isBounded_cornerSet i)
  obtain ⟨h₂, b₁, b₂, b₃⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (convex_Icc (0 : Fin i → ℝ) 1) hne₂ (isBounded_Icc _ _)
  let h := h₁.trans h₂.symm
  have image {s t : Set (Fin i → ℝ)} {u : Set (Fin i → ℝ)} (hs : h₁ '' s = u)
      (ht : h₂ '' t = u) (x : Fin i → ℝ) : x ∈ s ↔ h x ∈ t := by
    constructor
    · intro hx
      have : h₁ x ∈ h₂ '' t := by
        rw [ht, ← hs]
        exact mem_image_of_mem _ hx
      obtain ⟨y, hy, he⟩ := this
      have : h x = y := by
        change h₂.symm (h₁ x) = y
        rw [← he, h₂.symm_apply_apply]
      rwa [this]
    · intro hx
      have : h₂ (h x) ∈ h₁ '' s := by
        rw [hs, ← ht]
        exact mem_image_of_mem _ hx
      obtain ⟨y, hy, he⟩ := this
      have : y = x := h₁.injective (by
        rw [he]
        exact h₂.apply_symm_apply _)
      rwa [this] at hy
  have hcl : ∀ x, x ∈ cornerSet i ↔ h x ∈ Icc (0 : Fin i → ℝ) 1 := by
    have := image a₂ b₂
    rwa [(isClosed_cornerSet i).closure_eq, isClosed_Icc.closure_eq] at this
  have hfr := image a₃ b₃
  have tail_sum (t : Simplex i) : t.1 0 + ∑ j : Fin i, t.1 j.succ = 1 := by
    rw [← Fin.sum_univ_succ]
    exact t.2.2
  have mem (t : Simplex i) : (fun j : Fin i => t.1 j.succ) ∈ cornerSet i := by
    refine ⟨fun j => t.2.1 _, ?_⟩
    have h₁ := tail_sum t
    have h₂ := t.2.1 0
    linarith
  let c : Simplex i ≃ₜ cornerSet i :=
    { toFun := fun t => ⟨fun j => t.1 j.succ, mem t⟩
      invFun := fun s => ⟨Fin.cons (1 - ∑ j, s.1 j) s.1, fun j => by
          refine Fin.cases ?_ (fun l => ?_) j
          · exact sub_nonneg.2 s.2.2
          · exact s.2.1 l, by
          rw [Fin.sum_cons, sub_add_cancel]⟩
      left_inv := fun t => by
        refine Subtype.ext (funext fun j => ?_)
        refine Fin.cases ?_ (fun l => ?_) j
        · change 1 - ∑ l : Fin i, t.1 l.succ = t.1 0
          have := tail_sum t
          linarith
        · rfl
      right_inv := fun s => Subtype.ext rfl
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
        exact (continuous_apply (Fin.succ j)).comp continuous_subtype_val
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
        refine Fin.cases ?_ (fun l => ?_) j
        · exact continuous_const.sub (continuous_finsetSum _ fun j _ =>
            (continuous_apply j).comp continuous_subtype_val)
        · exact (continuous_apply l).comp continuous_subtype_val }
  let m : cornerSet i ≃ₜ Icc (0 : Fin i → ℝ) 1 := h.subtype hcl
  let q : Icc (0 : Fin i → ℝ) 1 ≃ₜ (Fin i → I) :=
    { toFun := fun s j => ⟨s.1 j, s.2.1 j, s.2.2 j⟩
      invFun := fun y => ⟨fun j => y j, fun j => (y j).2.1, fun j => (y j).2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_pi fun j => Continuous.subtype_mk
        ((continuous_apply j).comp continuous_subtype_val) _
      continuous_invFun := Continuous.subtype_mk (continuous_pi fun j =>
        continuous_subtype_val.comp (continuous_apply j)) _ }
  refine ⟨c.trans (m.trans q), fun t => ?_⟩
  set s : Fin i → ℝ := fun j => t.1 j.succ with hs
  have hmem : s ∈ cornerSet i := mem t
  have left : t ∈ SimplexBoundary.boundary i ↔ s ∈ frontier (cornerSet i) := by
    rw [(isClosed_cornerSet i).frontier_eq, interior_cornerSet]
    have h₀ := tail_sum t
    change (∃ j, t.1 j = 0) ↔ s ∈ cornerSet i ∧ ¬((∀ j, 0 < s j) ∧ ∑ j, s j < 1)
    rw [and_iff_right hmem, not_and_or, not_forall, not_lt]
    constructor
    · rintro ⟨j, hj⟩
      revert hj
      refine Fin.cases (fun hj => Or.inr ?_) (fun l hj => Or.inl ⟨l, ?_⟩) j
      · change 1 ≤ ∑ j : Fin i, t.1 j.succ
        linarith
      · exact not_lt.2 (le_of_eq hj)
    · rintro (⟨l, hl⟩ | hl)
      · exact ⟨l.succ, le_antisymm (not_lt.1 hl) (t.2.1 _)⟩
      · refine ⟨0, le_antisymm ?_ (t.2.1 0)⟩
        change 1 ≤ ∑ j : Fin i, t.1 j.succ at hl
        linarith
  have right : h s ∈ frontier (Icc (0 : Fin i → ℝ) 1) ↔
      (c.trans (m.trans q)) t ∈ Cube.boundary (Fin i) := by
    have hI : h s ∈ Icc (0 : Fin i → ℝ) 1 := (hcl s).1 hmem
    rw [isClosed_Icc.frontier_eq, interior_unitCube]
    change h s ∈ Icc (0 : Fin i → ℝ) 1 ∧ h s ∉ univ.pi (fun _ => Ioo (0 : ℝ) 1) ↔
      ∃ j, (c.trans (m.trans q)) t j = 0 ∨ (c.trans (m.trans q)) t j = 1
    rw [and_iff_right hI, mem_univ_pi, not_forall]
    refine exists_congr fun j => ?_
    have e : (((c.trans (m.trans q)) t j : I) : ℝ) = h s j := rfl
    rw [← Set.Icc.coe_eq_zero, ← Set.Icc.coe_eq_one, e, mem_Ioo, not_and_or, not_lt, not_lt]
    exact or_congr ⟨fun hj => le_antisymm hj (hI.1 j), fun hj => hj.le⟩
      ⟨fun hj => le_antisymm (hI.2 j) hj, fun hj => hj.ge⟩
  exact left.trans ((hfr s).trans right)

def prismCoface (n : ℕ) (i : Fin (n + 2)) : C(I × Simplex n, I × Simplex (n + 1)) :=
  ContinuousMap.prodMk ContinuousMap.fst ((facet i).comp ContinuousMap.snd)

def prismSlice (s : I) (n : ℕ) : C(Simplex n, I × Simplex n) :=
  (ContinuousMap.const _ s).prodMk (ContinuousMap.id _)

def universalPrismChain (n : ℕ) : Chains ℤ (I × Simplex n) (n + 1) :=
  Prism.contractions.homotopyChains (Prism.sliceChains ℤ 0) (Prism.sliceChains ℤ 1) n

theorem boundary_universalPrismChain (n : ℕ) :
    Chains.boundary ℤ (n + 1) (universalPrismChain (n + 1)) =
      generator (prismSlice 0 (n + 1)) - generator (prismSlice 1 (n + 1)) -
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • push ℤ (prismCoface n i) (n + 1)
          (universalPrismChain n) := by
  have h := Prism.contractions.boundary_homotopyChains_succ (Prism.sliceChains ℤ 0)
    (Prism.sliceChains ℤ 1) (by rw [Prism.augment_slice, Prism.augment_slice]) n
  rw [CosemisimplicialSpace.coboundary_apply] at h
  exact h

theorem exists_prism_identity {Y : Type} [TopologicalSpace Y] {y : Y} {p : ℕ → Prop} {n : ℕ}
    (t : Hurewicz.SimplexHomotopies y p (n + 1)) :
    ∃ (P : ∀ m, Chains ℤ Y m →ₗ[ℤ] Chains ℤ Y (m + 1)) (e : ∀ m, Chains ℤ Y m →ₗ[ℤ] Chains ℤ Y m),
      (∀ m (sg : SingularSimplex Y m), e m (generator sg) = generator ((t.homotopy m sg).comp
        ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _)))) ∧
      ∀ c : Chains ℤ Y (n + 1), Chains.boundary ℤ (n + 1) (P (n + 1) c) +
        P n (Chains.boundary ℤ n c) = c - e (n + 1) c := by
  let e (m : ℕ) : Chains ℤ Y m →ₗ[ℤ] Chains ℤ Y m :=
    linearExtend fun sg => generator ((t.homotopy m sg).comp
      ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _)))
  let P (m : ℕ) : Chains ℤ Y m →ₗ[ℤ] Chains ℤ Y (m + 1) :=
    linearExtend fun sg => push ℤ (t.homotopy m sg) (m + 1) (universalPrismChain m)
  have key : ∀ c : Chains ℤ Y (n + 1),
      Chains.boundary ℤ (n + 1) (P (n + 1) c) + P n (Chains.boundary ℤ n c) =
        c - e (n + 1) c := by
    intro c
    refine LinearMap.congr_fun (show (Chains.boundary ℤ (n + 1)).comp (P (n + 1)) +
      (P n).comp (Chains.boundary ℤ n) = LinearMap.id - e (n + 1) from
        Chains.hom_ext fun sg => ?_) c
    rw [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.id_apply]
    simp only [P, e, linearExtend_generator]
    have slice₀ : (t.homotopy (n + 1) sg).comp (prismSlice 0 (n + 1)) = sg :=
      ContinuousMap.ext fun s => t.at_zero (n + 1) le_rfl sg s
    have slice₁ : (t.homotopy (n + 1) sg).comp (prismSlice 1 (n + 1)) =
        (t.homotopy (n + 1) sg).comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _)) := rfl
    have face (i : Fin (n + 2)) : (t.homotopy (n + 1) sg).comp (prismCoface n i) =
        t.homotopy n (sg.comp (facet i)) :=
      ContinuousMap.ext fun w => t.on_facet n le_rfl sg w.1 w.2 i
    rw [← push_boundary, boundary_universalPrismChain, map_sub, map_sub, map_sum,
      push_generator, push_generator, slice₀, slice₁, boundary_generator, map_sum]
    have faces : ∑ i : Fin (n + 2), push ℤ (t.homotopy (n + 1) sg) (n + 1)
        ((-1 : ℤ) ^ i.val • push ℤ (prismCoface n i) (n + 1) (universalPrismChain n)) =
        ∑ i : Fin (n + 2), (linearExtend (R := ℤ) fun τ => push ℤ (t.homotopy n τ) (n + 1)
          (universalPrismChain n)) ((-1 : ℤ) ^ i.val • generator (sg.comp (facet i))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, linearExtend_generator, ← face i]
      refine congrArg _ (LinearMap.congr_fun (show (push ℤ (t.homotopy (n + 1) sg) (n + 1)).comp
        (push ℤ (prismCoface n i) (n + 1)) =
        push ℤ ((t.homotopy (n + 1) sg).comp (prismCoface n i)) (n + 1) from
          Chains.hom_ext fun τ => ?_) _)
      rw [LinearMap.comp_apply, push_generator, push_generator, push_generator]
      rfl
    rw [faces, sub_add_cancel]
  exact ⟨P, e, fun m sg => by simp only [e, linearExtend_generator], key⟩

theorem subsingleton_homology_of_vanishes {Y : Type} [TopologicalSpace Y] (y : Y) (k : ℕ)
    (hv : ∀ i < k, Hurewicz.Vanishes y i) (n : ℕ) (hn : n + 1 < k) :
    Subsingleton (Homology ℤ Y (n + 1)) := by
  obtain ⟨t⟩ := Hurewicz.SimplexHomotopies.exists_of_vanishes (x := y) (p := fun i => i < k)
    (n := n + 1) (fun i _ hi => hv i hi) (fun i _ hi => by omega)
  obtain ⟨P, e, he, key⟩ := exists_prism_identity t
  have constant : ∀ (m : ℕ),
      Chains.boundary ℤ m (generator (ContinuousMap.const (Simplex (m + 1)) y)) =
        (∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val) •
          generator (ContinuousMap.const (Simplex m) y) := by
    intro m
    rw [boundary_generator, Finset.sum_smul]
    rfl
  have total : ∀ c : Chains ℤ Y (n + 1), ∃ a : ℤ,
      e (n + 1) c = a • generator (ContinuousMap.const (Simplex (n + 1)) y) := by
    intro c
    induction c using Chains.induction with
    | z => exact ⟨0, by rw [map_zero, zero_smul]⟩
    | add a b ha hb =>
      obtain ⟨p, hp⟩ := ha
      obtain ⟨q, hq⟩ := hb
      exact ⟨p + q, by rw [map_add, hp, hq, add_smul]⟩
    | unit sg r =>
      refine ⟨r, ?_⟩
      have h : (t.homotopy (n + 1) sg).comp
          ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _)) =
          ContinuousMap.const _ y :=
        ContinuousMap.ext fun s => t.at_one (n + 1) le_rfl hn sg s
      rw [map_smul]
      rw [he, h]
  have alternating : ∀ m : ℕ, ∑ i : Fin m, (-1 : ℤ) ^ i.val = if Even m then 0 else 1 := by
    intro m
    rw [Fin.sum_univ_eq_sum_range (fun i => (-1 : ℤ) ^ i), neg_one_geom_sum]
  refine ((singularComplex ℤ Y).subsingleton_homology_iff (n + 1)).2
    fun (z : Chains ℤ Y (n + 1)) hz => ?_
  have hz' : Chains.boundary ℤ n z = 0 := ((singularComplex ℤ Y).mem_cycles_succ n z).1 hz
  have h := key z
  rw [hz', map_zero, add_zero] at h
  obtain ⟨a, ha⟩ := total z
  rw [ha] at h
  have hcycle : Chains.boundary ℤ n
      (a • generator (ContinuousMap.const (Simplex (n + 1)) y)) = 0 := by
    have h' : a • generator (ContinuousMap.const (Simplex (n + 1)) y) =
        z - Chains.boundary ℤ (n + 1) (P (n + 1) z) := by
      rw [h, sub_sub_cancel]
    have sq : Chains.boundary ℤ n (Chains.boundary ℤ (n + 1) (P (n + 1) z)) = 0 :=
      (singularComplex ℤ Y).d_sq n (P (n + 1) z)
    rw [h', map_sub, hz', sq, sub_zero]
  rcases Nat.even_or_odd n with heven | hodd
  · refine ⟨P (n + 1) z + a • generator (ContinuousMap.const (Simplex (n + 2)) y), ?_⟩
    change Chains.boundary ℤ (n + 1) (P (n + 1) z +
      a • generator (ContinuousMap.const (Simplex (n + 2)) y)) = z
    have h₁ : Chains.boundary ℤ (n + 1) (generator (ContinuousMap.const (Simplex (n + 2)) y)) =
        generator (ContinuousMap.const (Simplex (n + 1)) y) := by
      rw [constant (n + 1), alternating, ite_eq_right, one_smul]
      rw [show n + 1 + 2 = n + 2 + 1 by omega, Nat.even_add_one, not_not]
      exact heven.add even_two
    rw [map_add, map_smul, h₁, h, sub_add_cancel]
  · have h₁ : Chains.boundary ℤ n (generator (ContinuousMap.const (Simplex (n + 1)) y)) =
        generator (ContinuousMap.const (Simplex n) y) := by
      rw [constant n, alternating, ite_eq_right, one_smul]
      rw [show n + 2 = n + 1 + 1 from rfl, Nat.even_add_one, not_not]
      exact hodd.add_one
    have ha0 : a = 0 := by
      rw [map_smul, h₁] at hcycle
      exact (smul_eq_zero.1 hcycle).resolve_right (Finsupp.single_ne_zero.2 one_ne_zero)
    refine ⟨P (n + 1) z, ?_⟩
    change Chains.boundary ℤ (n + 1) (P (n + 1) z) = z
    rw [h, ha0, zero_smul, sub_zero]

theorem vanishes_of_homology_lt {Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y] (y : Y)
    (k : ℕ) (hH : ∀ i, 0 < i → i < k → Subsingleton (Homology ℤ Y i)) :
    ∀ i < k, Hurewicz.Vanishes y i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    match i, ih, hi with
    | 0, _, _ => exact Hurewicz.LowDegree.vanishes_zero
    | 1, _, _ => exact Hurewicz.LowDegree.vanishes_one
    | m + 2, ih, hi =>
      obtain ⟨t⟩ := Hurewicz.SimplexHomotopies.exists_of_vanishes (x := y)
        (p := fun i => i ≤ m + 1) (n := m + 3)
        (fun j _ hj => ih j (by omega) (by omega)) (fun _ _ hj => (Nat.le_succ _).trans hj)
      exact Hurewicz.SimplexHomotopies.vanishes_of_homology t (n := m + 1) le_rfl
        (Nat.succ_pos m) le_rfl (hH (m + 2) (Nat.succ_pos _) hi)

theorem simplyConnectedSpace_of_subsingleton_pi {X : Type*} [TopologicalSpace X]
    [PathConnectedSpace X] (h : ∀ x : X, Subsingleton (HomotopyGroup.Pi 1 X x)) :
    SimplyConnectedSpace X := by
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨inferInstance, fun x γ => ?_⟩
  have := h x
  have : Subsingleton (FundamentalGroup X x) :=
    (HomotopyGroup.pi1EquivFundamentalGroup (X := X) (x := x)).symm.subsingleton
  exact Path.Homotopic.Quotient.eq.1 (congrArg FundamentalGroup.toPath
    (Subsingleton.elim (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl x)))))

theorem small_of_secondCountable (X : Type u) [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [Nonempty X] : Small.{0} X := by
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis X
  have hne : b.Nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    obtain ⟨s, hs, -⟩ := hb.exists_subset_of_mem_open (mem_univ x) isOpen_univ
    exact ⟨s, hs⟩
  obtain ⟨f, hf⟩ := hbc.exists_eq_range hne
  refine small_of_injective (f := fun x : X => {m : ℕ | x ∈ f m}) fun x y hxy => ?_
  refine (hb.eq_iff).2 fun s hs => ?_
  obtain ⟨m, rfl⟩ : s ∈ range f := hf ▸ hs
  exact Set.ext_iff.1 hxy m

theorem injective_homology_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (g : Y ≃ₜ X) (n : ℕ) : Injective (Homology.map ℤ (g.symm : C(X, Y)) n) := by
  refine LeftInverse.injective (g := Homology.map ℤ (g : C(Y, X)) n) fun a => ?_
  have h₁ := LinearMap.congr_fun (Homology.map_comp ℤ (g.symm : C(X, Y)) (g : C(Y, X)) n) a
  rw [show (g : C(Y, X)).comp (g.symm : C(X, Y)) = ContinuousMap.id X from
    ContinuousMap.ext g.apply_symm_apply, Homology.map_id] at h₁
  exact h₁.symm

theorem subsingleton_homology_of_homotopyGroup {X : Type u} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [PathConnectedSpace X] (k : ℕ)
    (h : ∀ i, 0 < i → i < k → ∀ x : X, Subsingleton (HomotopyGroup.Pi i X x)) (n : ℕ)
    (hn : n + 1 < k) : Subsingleton (Homology ℤ X (n + 1)) := by
  have := small_of_secondCountable X
  let Y := Shrink.{0} X
  let : TopologicalSpace Y := TopologicalSpace.induced (equivShrink X).symm inferInstance
  let g : Y ≃ₜ X := (equivShrink X).symm.toHomeomorphOfIsInducing ⟨rfl⟩
  have : PathConnectedSpace Y := g.symm.surjective.pathConnectedSpace g.symm.continuous
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  have hv : ∀ i < k, Hurewicz.Vanishes y i := by
    intro i hi f
    cases i with
    | zero =>
      have : Subsingleton (Simplex 0) :=
        inferInstanceAs (Subsingleton (↥(FunctionSimplex.stdSimplex ℝ (Fin 1))))
      let a : Simplex 0 := vertex 0
      let p : Path (f.simplex a) y := (PathConnectedSpace.joined _ _).somePath
      refine ⟨{ toContinuousMap := p.toContinuousMap.comp .fst
                map_zero_left := fun t => ?_
                map_one_left := fun _ => p.target
                prop' := fun _ s hs => ?_ }⟩
      · rw [Subsingleton.elim t a]
        exact p.source
      · obtain ⟨j, hj⟩ := hs
        have h₁ := s.2.2
        rw [Fin.sum_univ_one] at h₁
        rw [show j = 0 from Fin.ext (by omega)] at hj
        exact absurd (hj.symm.trans h₁) zero_ne_one
    | succ i =>
      obtain ⟨e, he⟩ := exists_simplex_cube_homeomorph (i + 1)
      have := h (i + 1) i.succ_pos hi (g y)
      let l : GenLoop (Fin (i + 1)) X (g y) :=
        ⟨(g : C(Y, X)).comp (f.simplex.comp (e.symm : C(Fin (i + 1) → I, Simplex (i + 1)))),
          fun w hw => congrArg g (f.boundary_eq _ ((he _).2 ((e.apply_symm_apply w).symm ▸ hw)))⟩
      obtain ⟨H⟩ : GenLoop.Homotopic l GenLoop.const :=
        Quotient.exact (Subsingleton.elim (α := HomotopyGroup.Pi (i + 1) X (g y))
          (Quotient.mk _ l) (Quotient.mk _ GenLoop.const))
      refine ⟨{ toContinuousMap := (g.symm : C(X, Y)).comp (H.toContinuousMap.comp
                  ((ContinuousMap.id I).prodMap (e : C(Simplex (i + 1), Fin (i + 1) → I))))
                map_zero_left := fun s => ?_
                map_one_left := fun s => ?_
                prop' := fun u s hs => ?_ }⟩
      · change g.symm (H (0, e s)) = f.simplex s
        rw [H.apply_zero]
        change g.symm (g (f.simplex (e.symm (e s)))) = f.simplex s
        rw [e.symm_apply_apply, g.symm_apply_apply]
      · change g.symm (H (1, e s)) = y
        rw [H.apply_one]
        exact g.symm_apply_apply y
      · change g.symm (H (u, e s)) = f.simplex s
        rw [H.eq_fst u ((he s).1 hs)]
        change g.symm (g (f.simplex (e.symm (e s)))) = f.simplex s
        rw [e.symm_apply_apply, g.symm_apply_apply]
  have := subsingleton_homology_of_vanishes y k hv n hn
  have hinj := injective_homology_of_homeomorph g (n + 1)
  exact ⟨fun a b => hinj (Subsingleton.elim _ _)⟩

theorem subsingleton_homotopyGroup_of_homology {X : Type u} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [SimplyConnectedSpace X] (k : ℕ)
    (h : ∀ i, 0 < i → i < k → Subsingleton (Homology ℤ X i)) (n : ℕ) (hn : n + 1 < k) (x : X) :
    Subsingleton (HomotopyGroup.Pi (n + 1) X x) := by
  have := small_of_secondCountable X
  let Y := Shrink.{0} X
  let : TopologicalSpace Y := TopologicalSpace.induced (equivShrink X).symm inferInstance
  let g : Y ≃ₜ X := (equivShrink X).symm.toHomeomorphOfIsInducing ⟨rfl⟩
  have : SimplyConnectedSpace Y := g.toHomotopyEquiv.simplyConnectedSpace
  have hH : ∀ i, 0 < i → i < k → Subsingleton (Homology ℤ Y i) := fun i h0 hi => by
    have := h i h0 hi
    have hinj : Injective (Homology.map ℤ (g : C(Y, X)) i) :=
      injective_homology_of_homeomorph g.symm i
    exact ⟨fun a b => hinj (Subsingleton.elim _ _)⟩
  have hv : ∀ i < k, Hurewicz.Vanishes (g.symm x) i := vanishes_of_homology_lt (g.symm x) k hH
  have key : ∀ l : GenLoop (Fin (n + 1)) X x, GenLoop.Homotopic l GenLoop.const := by
    intro l
    obtain ⟨e, he⟩ := exists_simplex_cube_homeomorph (n + 1)
    let f : BasedSimplex (g.symm x) (n + 1) :=
      ⟨(g.symm : C(X, Y)).comp (l.1.comp (e : C(Simplex (n + 1), Fin (n + 1) → I))),
        fun s hs => congrArg g.symm (l.2 _ ((he s).1 hs))⟩
    obtain ⟨H⟩ := hv (n + 1) hn f
    refine ⟨{ toContinuousMap := (g : C(Y, X)).comp (H.toContinuousMap.comp
                ((ContinuousMap.id I).prodMap (e.symm : C(Fin (n + 1) → I, Simplex (n + 1)))))
              map_zero_left := fun w => ?_
              map_one_left := fun w => ?_
              prop' := fun u w hw => ?_ }⟩
    · change g (H (0, e.symm w)) = l w
      rw [H.apply_zero]
      change g (g.symm (l (e (e.symm w)))) = l w
      rw [e.apply_symm_apply, g.apply_symm_apply]
    · change g (H (1, e.symm w)) = x
      rw [H.apply_one]
      exact g.apply_symm_apply x
    · change g (H (u, e.symm w)) = l w
      rw [H.eq_fst u ((he _).2 ((e.apply_symm_apply w).symm ▸ hw))]
      change g (g.symm (l (e (e.symm w)))) = l w
      rw [e.apply_symm_apply, g.apply_symm_apply]
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b => exact Quotient.sound ((key a).trans (key b).symm)

end Novikov.HomotopySphere.EvenSurgery
