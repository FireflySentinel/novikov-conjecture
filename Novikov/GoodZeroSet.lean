module

public import Novikov.GoodExistence
public import Novikov.ZeroSetOrientation
public import Novikov.ManifoldCollar
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Lattice

@[expose] public section

noncomputable section

open Set Function Filter Module OAI.Topology.SingularHomology OAI.Topology.HomotopyGroup
open scoped ContDiff Topology unitInterval

namespace Novikov

variable {m n d q k : ℕ} {Y : Type} [TopologicalSpace Y]

def zeroLocus (τ : C(Simplex m, ThomSpace q k Y)) : Set (Simplex m) :=
  {x | ThomSpace.height (τ x) = 0}

theorem isClosed_zeroLocus (τ : C(Simplex m, ThomSpace q k Y)) : IsClosed (zeroLocus τ) :=
  isClosed_eq (ThomSpace.continuous_height.comp τ.continuous) continuous_const

instance (τ : C(Simplex m, ThomSpace q k Y)) : CompactSpace (zeroLocus τ) :=
  isCompact_iff_compactSpace.mp (isClosed_zeroLocus τ).isCompact

def zeroSpace (τ : C(Simplex m, ThomSpace q k Y)) : TopCat.{0} := TopCat.of (zeroLocus τ)

instance (τ : C(Simplex m, ThomSpace q k Y)) : CompactSpace (zeroSpace τ) :=
  inferInstanceAs (CompactSpace (zeroLocus τ))

instance (τ : C(Simplex m, ThomSpace q k Y)) : T2Space (zeroSpace τ) :=
  inferInstanceAs (T2Space (zeroLocus τ))

instance (τ : C(Simplex m, ThomSpace q k Y)) : SecondCountableTopology (zeroSpace τ) :=
  inferInstanceAs (SecondCountableTopology (zeroLocus τ))

def zeroBoundary (τ : C(Simplex m, ThomSpace q k Y)) : Set (zeroSpace τ) :=
  {z | ∃ i, (show zeroLocus τ from z).1.1 i = 0}

theorem isClosed_zeroBoundary (τ : C(Simplex m, ThomSpace q k Y)) : IsClosed (zeroBoundary τ) := by
  change IsClosed {z : zeroLocus τ | ∃ i, z.1.1 i = 0}
  rw [ofPred_exists]
  exact isClosed_iUnion_of_finite fun i => isClosed_eq
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val))
    continuous_const

theorem exists_manifoldCollar (τ : C(Simplex m, ThomSpace q k Y)) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) (hc : IsCollared τ δ) :
    Nonempty (ManifoldCollar (zeroSpace τ) (zeroBoundary τ)) := by
  classical
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  set h := δ / (m + 1) with hh
  have h0 : 0 < h := div_pos hδ hm1
  have hmh : (m + 1) * h = δ := by
    rw [hh]
    field_simp
  have hne : (Finset.univ : Finset (Fin (m + 1))).Nonempty := Finset.univ_nonempty
  let μ : Simplex m → ℝ := fun x => Finset.univ.inf' hne x.1
  have hμle (x : Simplex m) (j) : μ x ≤ x.1 j := Finset.inf'_le _ (Finset.mem_univ j)
  have hμ0 (x : Simplex m) : 0 ≤ μ x := Finset.le_inf' _ _ fun j _ => x.2.1 j
  have hμmin (x : Simplex m) : ∃ j, x.1 j = μ x := by
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' hne x.1
    exact ⟨j, hj.symm⟩
  have happly (i : Fin (m + 1)) : Continuous fun x : Simplex m => x.1 i :=
    (continuous_apply i).comp continuous_subtype_val
  have hμc : Continuous μ := by
    have := Continuous.finset_inf'_apply hne (f := fun i (x : Simplex m) => x.1 i)
      fun i _ => happly i
    exact this
  let φ : ℝ → ℝ → ℝ := fun s t => t + s / 2 * max 0 (h - t)
  have hφge (s t : ℝ) (hs : 0 ≤ s) : t ≤ φ s t :=
    le_add_of_nonneg_right (mul_nonneg (by positivity) (le_max_left _ _))
  let N : Simplex m → ℝ → ℝ := fun a s => ∑ j, φ s (a.1 j)
  have hN1 (a : Simplex m) (s : ℝ) (hs : 0 ≤ s) : 1 ≤ N a s :=
    a.2.2.symm.le.trans (Finset.sum_le_sum fun j _ => hφge s _ hs)
  have hN0 (a : Simplex m) (s : I) : 0 < N a s := lt_of_lt_of_le one_pos (hN1 a s s.2.1)
  let Φ : Simplex m × I → Simplex m := fun p =>
    ⟨fun j => φ p.2 (p.1.1 j) / N p.1 p.2,
      fun j => div_nonneg ((p.1.2.1 j).trans (hφge _ _ p.2.2.1)) (hN0 _ _).le, by
        rw [← Finset.sum_div]
        exact div_self (hN0 _ _).ne'⟩
  have hΦ (a : Simplex m) (s : I) (j) : (Φ (a, s)).1 j = φ s (a.1 j) / N a s := rfl
  have hφc (i : Fin (m + 1)) : Continuous fun p : Simplex m × I => φ p.2 (p.1.1 i) := by
    have h₁ : Continuous fun p : Simplex m × I => p.1.1 i := (happly i).comp continuous_fst
    have h₂ : Continuous fun p : Simplex m × I => (p.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    exact h₁.add ((h₂.div_const 2).mul (continuous_const.max (continuous_const.sub h₁)))
  have hΦc : Continuous Φ := by
    refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    exact (hφc j).div (continuous_finsetSum _ fun i _ => hφc i) fun p => (hN0 _ _).ne'
  have hΦ0 (a : Simplex m) : Φ (a, 0) = a := by
    refine Subtype.ext (funext fun j => ?_)
    have h₁ (t : ℝ) : φ ((0 : I) : ℝ) t = t := by
      change t + (0 : ℝ) / 2 * max 0 (h - t) = t
      rw [zero_div, zero_mul, add_zero]
    have h₂ : N a ((0 : I) : ℝ) = 1 :=
      (Finset.sum_congr rfl fun i _ => h₁ (a.1 i)).trans a.2.2
    rw [hΦ, h₁, h₂, div_one]
  have hτ (a : Simplex m) (s : I) : τ (Φ (a, s)) = τ a := by
    set J := Finset.univ.filter fun j => a.1 j < h with hJdef
    have hJ (j) : j ∈ J ↔ a.1 j < h := by simp [J]
    have hcard (f : Fin (m + 1) → ℝ) (hf : ∀ j ∈ J, f j ≤ h) : ∑ j ∈ J, f j ≤ δ := by
      refine (Finset.sum_le_card_nsmul J f h hf).trans ?_
      rw [nsmul_eq_mul, ← hmh]
      refine mul_le_mul_of_nonneg_right ?_ h0.le
      have h₁ : J.card ≤ m + 1 := by simpa using Finset.card_le_univ J
      exact_mod_cast h₁
    have haJ : ∑ j ∈ J, a.1 j ≤ δ := hcard _ fun j hj => ((hJ j).mp hj).le
    have h1s : 0 < 1 - ∑ j ∈ J, a.1 j := by linarith
    have hcompl : ∑ l ∈ Jᶜ, a.1 l = 1 - ∑ j ∈ J, a.1 j := by
      have h₁ := Finset.sum_add_sum_compl J a.1
      rw [a.2.2] at h₁
      linarith
    let z : Simplex m := ⟨fun l => if l ∈ J then 0 else a.1 l / (1 - ∑ j ∈ J, a.1 j),
      fun l => by
        dsimp only
        split_ifs
        · exact le_rfl
        · exact div_nonneg (a.2.1 l) h1s.le,
      by
        rw [← Finset.sum_add_sum_compl J, Finset.sum_eq_zero fun l hl => ite_eq_left hl,
          zero_add, Finset.sum_congr rfl fun l hl => ite_eq_right (Finset.mem_compl.mp hl),
          ← Finset.sum_div, hcompl, div_self h1s.ne']⟩
    have hz0 (j) (hj : j ∈ J) : z.1 j = 0 := ite_eq_left hj
    have hzl (l) (hl : l ∉ J) : z.1 l = a.1 l / (1 - ∑ j ∈ J, a.1 j) := ite_eq_right hl
    have hfar (l) (hl : l ∉ J) : (Φ (a, s)).1 l = a.1 l / N a s := by
      have h₁ : h ≤ a.1 l := not_lt.mp fun hc => hl ((hJ l).mpr hc)
      rw [hΦ]
      change (a.1 l + (s : ℝ) / 2 * max 0 (h - a.1 l)) / _ = _
      rw [max_eq_left (sub_nonpos.mpr h₁), mul_zero, add_zero]
    have hnear (j) (hj : j ∈ J) : (Φ (a, s)).1 j ≤ h := by
      have h₁ : a.1 j < h := (hJ j).mp hj
      have h₂ : φ s (a.1 j) ≤ h := by
        change a.1 j + (s : ℝ) / 2 * max 0 (h - a.1 j) ≤ h
        rw [max_eq_right (sub_nonneg.mpr h₁.le)]
        have h₃ := mul_le_mul_of_nonneg_right
          (show (s : ℝ) / 2 ≤ 1 by linarith [s.2.2]) (sub_nonneg.mpr h₁.le)
        linarith
      rw [hΦ, div_le_iff₀ (hN0 _ _)]
      exact h₂.trans (le_mul_of_one_le_right h0.le (hN1 _ _ s.2.1))
    have hxJ : ∑ j ∈ J, (Φ (a, s)).1 j ≤ δ := hcard _ hnear
    have hxc : 1 - ∑ j ∈ J, (Φ (a, s)).1 j = (1 - ∑ j ∈ J, a.1 j) / N a s := by
      have h₁ := Finset.sum_add_sum_compl J (Φ (a, s)).1
      rw [(Φ (a, s)).2.2, Finset.sum_congr rfl fun l hl => hfar l (Finset.mem_compl.mp hl),
        ← Finset.sum_div Jᶜ a.1, hcompl] at h₁
      linarith
    refine (hc.eq_of_retract hδ1 J (Φ (a, s)) z hz0 (fun l hl => ?_) hxJ).trans
      (hc.eq_of_retract hδ1 J a z hz0 (fun l hl => ?_) haJ).symm
    · rw [hfar l hl, hzl l hl, hxc]
      field_simp
    · rw [hzl l hl, mul_div_cancel₀ _ h1s.ne']
  let g : Simplex m → ℝ → ℝ := fun x t =>
    ∑ j, min (t * x.1 j) (t * (x.1 j - μ x) / (1 - t * μ x / h))
  have hden (x : Simplex m) {t : ℝ} (ht : t * μ x ≤ h / 2) : 1 / 2 ≤ 1 - t * μ x / h := by
    have h₁ : t * μ x / h ≤ 1 / 2 := by
      rw [div_le_iff₀ h0]
      linarith
    linarith
  have hmono (x : Simplex m) {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) (hu : u * μ x ≤ h / 2)
      (j) : min (t * x.1 j) (t * (x.1 j - μ x) / (1 - t * μ x / h)) ≤
        min (u * x.1 j) (u * (x.1 j - μ x) / (1 - u * μ x / h)) := by
    have h₁ : t * μ x ≤ u * μ x := mul_le_mul_of_nonneg_right htu (hμ0 x)
    have h₂ := hden x hu
    have h₃ : t * μ x / h ≤ u * μ x / h := div_le_div_of_nonneg_right h₁ h0.le
    refine min_le_min (mul_le_mul_of_nonneg_right htu (x.2.1 j)) ?_
    refine div_le_div₀ (mul_nonneg (ht.trans htu) (sub_nonneg.mpr (hμle x j)))
      (mul_le_mul_of_nonneg_right htu (sub_nonneg.mpr (hμle x j))) (by linarith) (by linarith)
  have hstrict (x : Simplex m) {t u : ℝ} (ht : 0 < t) (htu : t < u) (hu : u * μ x ≤ h / 2)
      (hpos : 0 < g x t) : g x t < g x u := by
    obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ))
      (g := fun j => min (t * x.1 j) (t * (x.1 j - μ x) / (1 - t * μ x / h)))
      (by rwa [Finset.sum_const_zero])
    refine Finset.sum_lt_sum (fun i _ => hmono x ht.le htu.le hu i) ⟨j, Finset.mem_univ j, ?_⟩
    have h₁ : t * μ x ≤ u * μ x := mul_le_mul_of_nonneg_right htu.le (hμ0 x)
    have h₂ := hden x hu
    have h₃ : t * μ x / h ≤ u * μ x / h := div_le_div_of_nonneg_right h₁ h0.le
    have h₄ := hden x (h₁.trans hu)
    have hxj : 0 < x.1 j := pos_of_mul_pos_right (lt_of_lt_of_le hj (min_le_left _ _)) ht.le
    have hxμ : 0 < x.1 j - μ x := by
      have h₅ := lt_of_lt_of_le hj (min_le_right _ _)
      rw [div_pos_iff_of_pos_right (by linarith)] at h₅
      exact pos_of_mul_pos_right h₅ ht.le
    refine min_lt_min (mul_lt_mul_of_pos_right htu hxj) ?_
    refine div_lt_div₀ (mul_lt_mul_of_pos_right htu hxμ) (by linarith)
      (mul_nonneg (ht.trans htu).le hxμ.le) (by linarith)
  have hgN (a : Simplex m) (s : I) (ha : ∃ i, a.1 i = 0) :
      N a s * μ (Φ (a, s)) = s * h / 2 ∧ g (Φ (a, s)) (N a s) = 1 := by
    have hN := hN0 a s
    have hmul (j) : N a s * (Φ (a, s)).1 j = φ s (a.1 j) := by
      rw [hΦ, mul_div_cancel₀ _ hN.ne']
    have hφ0 : φ s 0 = s * h / 2 := by
      change 0 + (s : ℝ) / 2 * max 0 (h - 0) = _
      rw [sub_zero, max_eq_right h0.le]
      ring
    have hφmono (t : ℝ) (ht : 0 ≤ t) : φ s 0 ≤ φ s t := by
      rw [hφ0]
      change _ ≤ t + (s : ℝ) / 2 * max 0 (h - t)
      have h₁ := mul_le_mul_of_nonneg_left (le_max_right 0 (h - t))
        (show 0 ≤ (s : ℝ) / 2 by linarith [s.2.1])
      have h₂ := mul_le_mul_of_nonneg_right (show (s : ℝ) / 2 ≤ 1 by linarith [s.2.2]) ht
      linarith
    have hμN : N a s * μ (Φ (a, s)) = s * h / 2 := by
      refine le_antisymm ?_ ?_
      · obtain ⟨i, hi⟩ := ha
        refine (mul_le_mul_of_nonneg_left (hμle _ i) hN.le).trans ?_
        rw [hmul, hi, hφ0]
      · obtain ⟨j, hj⟩ := hμmin (Φ (a, s))
        rw [← hj, hmul, ← hφ0]
        exact hφmono _ (a.2.1 j)
    refine ⟨hμN, (Finset.sum_congr rfl fun j _ => ?_).trans a.2.2⟩
    have hsh : (s : ℝ) * h / 2 ≤ h / 2 := by
      have := mul_le_mul_of_nonneg_right s.2.2 h0.le
      linarith
    have hw : 1 - N a s * μ (Φ (a, s)) / h = 1 - s / 2 := by
      rw [hμN]
      field_simp
    have hs2 : (0 : ℝ) < 1 - s / 2 := by linarith [s.2.2]
    have hxμ : N a s * ((Φ (a, s)).1 j - μ (Φ (a, s))) = φ s (a.1 j) - s * h / 2 := by
      rw [mul_sub, hmul, hμN]
    rw [hmul, hxμ, hw]
    change min (a.1 j + (s : ℝ) / 2 * max 0 (h - a.1 j))
      ((a.1 j + (s : ℝ) / 2 * max 0 (h - a.1 j) - s * h / 2) / (1 - s / 2)) = a.1 j
    have haj := a.2.1 j
    have hs0 := s.2.1
    rcases le_total h (a.1 j) with hcase | hcase
    · rw [max_eq_left (sub_nonpos.mpr hcase), mul_zero, add_zero]
      refine min_eq_left ?_
      rw [le_div_iff₀ hs2]
      have := mul_le_mul_of_nonneg_left hcase (show 0 ≤ (s : ℝ) / 2 by linarith)
      linarith
    · rw [max_eq_right (sub_nonneg.mpr hcase)]
      have h₁ : (a.1 j + (s : ℝ) / 2 * (h - a.1 j) - s * h / 2) / (1 - s / 2) = a.1 j := by
        rw [div_eq_iff hs2.ne']
        ring
      rw [h₁]
      refine min_eq_right ?_
      have := mul_nonneg (show 0 ≤ (s : ℝ) / 2 by linarith) (sub_nonneg.mpr hcase)
      linarith
  have hinj (a b : Simplex m) (s t : I) (ha : ∃ i, a.1 i = 0) (hb : ∃ i, b.1 i = 0)
      (he : Φ (a, s) = Φ (b, t)) : a = b ∧ s = t := by
    obtain ⟨hμa, hga⟩ := hgN a s ha
    obtain ⟨hμb, hgb⟩ := hgN b t hb
    set x := Φ (a, s) with hx
    rw [← he] at hμb hgb
    have hsa (c : I) : (c : ℝ) * h / 2 ≤ h / 2 := by
      have := mul_le_mul_of_nonneg_right c.2.2 h0.le
      linarith
    have key : s = t → a = b := fun hst => by
      subst hst
      have hNN : N a s = N b s := by
        rcases eq_or_lt_of_le (hμ0 x) with h₁ | h₁
        · have h₂ : (s : ℝ) = 0 := by
            rw [← h₁, mul_zero] at hμa
            have h₃ : (s : ℝ) * h = 0 := by linarith
            exact (mul_eq_zero.mp h₃).resolve_right h0.ne'
          have h₄ (c : Simplex m) : N c s = 1 := by
            refine (Finset.sum_congr rfl fun i _ => ?_).trans c.2.2
            change c.1 i + (s : ℝ) / 2 * _ = c.1 i
            rw [h₂, zero_div, zero_mul, add_zero]
          rw [h₄, h₄]
        · exact mul_right_cancel₀ h₁.ne' (hμa.trans hμb.symm)
      refine Subtype.ext (funext fun j => ?_)
      have h₁ := congrArg (fun y : Simplex m => y.1 j) he
      simp only [hx, hΦ, ← hNN] at h₁
      have h₂ : φ s (a.1 j) = φ s (b.1 j) := by
        have h₃ := congrArg (· * N a s) h₁
        simpa only [div_mul_cancel₀ _ (hN0 a s).ne'] using h₃
      have hsm : StrictMono (φ s) := fun u v huv => by
        change u + (s : ℝ) / 2 * max 0 (h - u) < v + (s : ℝ) / 2 * max 0 (h - v)
        have h₃ : max 0 (h - u) - max 0 (h - v) ≤ v - u := by
          have h₆ : max 0 (h - u) ≤ max 0 (h - v) + (v - u) :=
            max_le (add_nonneg (le_max_left _ _) (sub_pos.mpr huv).le)
              (by linarith [le_max_right 0 (h - v)])
          linarith
        have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (s : ℝ) / 2 by linarith [s.2.1])
        have h₅ := mul_le_mul_of_nonneg_right (show (s : ℝ) / 2 ≤ 1 / 2 by linarith [s.2.2])
          (sub_pos.mpr huv).le
        linarith
      exact hsm.injective h₂
    have hst : s = t := by
      rcases eq_or_lt_of_le (hμ0 x) with h₁ | h₁
      · have h₂ (c : I) (M : ℝ) (hc : M * μ x = c * h / 2) : (c : ℝ) = 0 := by
          rw [← h₁, mul_zero] at hc
          have h₃ : (c : ℝ) * h = 0 := by linarith
          exact (mul_eq_zero.mp h₃).resolve_right h0.ne'
        exact Subtype.ext ((h₂ s _ hμa).trans (h₂ t _ hμb).symm)
      · have hNN : N a s = N b t := by
          rcases lt_trichotomy (N a s) (N b t) with hlt | heq | hlt
          · have h₃ := hstrict x (hN0 a s) hlt (hμb.le.trans (hsa t)) (hga.symm ▸ one_pos)
            rw [hga, hgb] at h₃
            exact (lt_irrefl _ h₃).elim
          · exact heq
          · have h₃ := hstrict x (hN0 b t) hlt (hμa.le.trans (hsa s)) (hgb.symm ▸ one_pos)
            rw [hga, hgb] at h₃
            exact (lt_irrefl _ h₃).elim
        rw [hNN, hμb] at hμa
        exact Subtype.ext (mul_right_cancel₀ h0.ne' (by linarith))
    exact ⟨key hst, hst⟩
  let G : Simplex m → ℝ := fun x =>
    (∑ j, min (x.1 j) (2 * (x.1 j - μ x))) - 2 * μ x / h
  have hGc : Continuous G :=
    (continuous_finsetSum _ fun j _ => (happly j).min
      (continuous_const.mul ((happly j).sub hμc))).sub
        ((continuous_const.mul hμc).div_const h)
  have hGzero (x : Simplex m) (hx : μ x = 0) : G x = 1 := by
    change (∑ j, min (x.1 j) (2 * (x.1 j - μ x))) - 2 * μ x / h = 1
    rw [hx, mul_zero, zero_div, sub_zero]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans x.2.2
    rw [sub_zero]
    exact min_eq_left (by linarith [x.2.1 j])
  have hgtop (x : Simplex m) (hx : 0 < μ x) :
      g x (h / (2 * μ x)) = h / (2 * μ x) * ∑ j, min (x.1 j) (2 * (x.1 j - μ x)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h₁ : h / (2 * μ x) * μ x / h = 1 / 2 := by
      field_simp
    rw [h₁, mul_min_of_nonneg _ _ (by positivity)]
    congr 1
    ring
  have hGiff (x : Simplex m) (hx : 0 < μ x) :
      0 < G x ↔ 1 < g x (h / (2 * μ x)) := by
    rw [hgtop x hx]
    change 0 < (∑ j, min (x.1 j) (2 * (x.1 j - μ x))) - 2 * μ x / h ↔ _
    rw [sub_pos, div_mul_eq_mul_div, one_lt_div (by positivity), div_lt_iff₀ h0, mul_comm h]
  have hGpos (a : Simplex m) (s : I) (ha : ∃ i, a.1 i = 0) (hs : (s : ℝ) < 1) :
      0 < G (Φ (a, s)) := by
    obtain ⟨hμa, hga⟩ := hgN a s ha
    set x := Φ (a, s) with hx
    rcases eq_or_lt_of_le (hμ0 x) with h₁ | h₁
    · rw [hGzero x h₁.symm]
      exact one_pos
    refine (hGiff x h₁).mpr ?_
    have h₂ : N a s < h / (2 * μ x) := by
      rw [lt_div_iff₀ (by positivity)]
      have := mul_lt_mul_of_pos_right hs h0
      linarith
    have h₃ := hstrict x (t := N a s) (u := h / (2 * μ x)) (hN0 a s) h₂
      (le_of_eq (by field_simp)) (hga.symm ▸ one_pos)
    rwa [hga] at h₃
  have hGsur (x : Simplex m) (hx : 0 < G x) :
      ∃ (a : Simplex m) (s : I), (∃ i, a.1 i = 0) ∧ (s : ℝ) < 1 ∧ Φ (a, s) = x := by
    rcases eq_or_lt_of_le (hμ0 x) with h₁ | h₁
    · obtain ⟨j, hj⟩ := hμmin x
      exact ⟨x, 0, ⟨j, hj.trans h₁.symm⟩, zero_lt_one, hΦ0 x⟩
    have hsum : ∑ j, min (x.1 j) (2 * (x.1 j - μ x)) ≤ 1 :=
      (Finset.sum_le_sum fun j _ => min_le_left _ _).trans x.2.2.le
    have hμh : 2 * μ x < h := by
      have h₂ : 2 * μ x / h < 1 := lt_of_lt_of_le (sub_pos.mp hx) hsum
      rwa [div_lt_one h0] at h₂
    set T := h / (2 * μ x) with hT
    have hT1 : 1 ≤ T := by
      rw [hT, one_le_div (by positivity)]
      exact hμh.le
    have hTμ : T * μ x = h / 2 := by
      rw [hT]
      field_simp
    have hg1 : g x 1 ≤ 1 :=
      (Finset.sum_le_sum fun j _ => (min_le_left _ _).trans_eq (one_mul _)).trans x.2.2.le
    have hgT : 1 < g x T := (hGiff x h₁).mp hx
    have hgc : ContinuousOn (g x) (Icc 1 T) := by
      refine continuousOn_finsetSum _ fun j _ => continuous_min.comp_continuousOn
        ((continuous_id.mul continuous_const).continuousOn.prodMk (ContinuousOn.div
          (continuous_id.mul continuous_const).continuousOn
          (continuous_const.sub ((continuous_id.mul continuous_const).div_const h)).continuousOn
          fun t ht => ?_))
      have h₂ : t * μ x ≤ h / 2 :=
        hTμ ▸ mul_le_mul_of_nonneg_right ht.2 h₁.le
      exact (lt_of_lt_of_le (by norm_num) (hden x h₂)).ne'
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc hT1 hgc ⟨hg1, hgT.le⟩
    have htT : t < T := lt_of_le_of_ne ht.2 fun hc => by
      rw [hc] at hgt
      exact hgT.ne' hgt
    have ht0 : 0 < t := lt_of_lt_of_le one_pos ht.1
    have htμ : t * μ x < h / 2 := hTμ ▸ mul_lt_mul_of_pos_right htT h₁
    have hd := hden x htμ.le
    have hd0 : 0 < 1 - t * μ x / h := by linarith
    have hxμ (j) : 0 ≤ t * (x.1 j - μ x) := mul_nonneg ht0.le (sub_nonneg.mpr (hμle x j))
    let a : Simplex m := ⟨fun j => min (t * x.1 j) (t * (x.1 j - μ x) / (1 - t * μ x / h)),
      fun j => le_min (mul_nonneg ht0.le (x.2.1 j)) (div_nonneg (hxμ j) hd0.le), hgt⟩
    have hs0 : 0 ≤ 2 * (t * μ x) / h := by
      have := mul_nonneg ht0.le h₁.le
      positivity
    have hs1 : 2 * (t * μ x) / h < 1 := by
      rw [div_lt_one h0]
      linarith
    let s : I := ⟨2 * (t * μ x) / h, hs0, hs1.le⟩
    have hφa (j) : φ s (a.1 j) = t * x.1 j := by
      change a.1 j + 2 * (t * μ x) / h / 2 * max 0 (h - a.1 j) = t * x.1 j
      have haj : a.1 j = min (t * x.1 j) (t * (x.1 j - μ x) / (1 - t * μ x / h)) := rfl
      have hw : 2 * (t * μ x) / h / 2 = t * μ x / h := by ring
      rw [hw]
      have hmin : t * x.1 j ≤ t * (x.1 j - μ x) / (1 - t * μ x / h) ↔ h ≤ t * x.1 j := by
        rw [le_div_iff₀ hd0]
        have h₂ : t * x.1 j * (1 - t * μ x / h) =
            t * (x.1 j - μ x) + t * μ x * (h - t * x.1 j) / h := by
          field_simp
          ring
        rw [h₂, add_le_iff_nonpos_right, div_le_iff₀ h0, zero_mul,
          mul_nonpos_iff_pos_imp_nonpos]
        constructor
        · intro h₃
          exact sub_nonpos.mp (h₃.1 (mul_pos ht0 h₁))
        · intro h₃
          exact ⟨fun _ => sub_nonpos.mpr h₃, fun _ => (mul_pos ht0 h₁).le⟩
      rcases le_or_gt h (t * x.1 j) with hcase | hcase
      · rw [haj, min_eq_left (hmin.mpr hcase), max_eq_left (sub_nonpos.mpr hcase), mul_zero,
          add_zero]
      · have h₂ : t * (x.1 j - μ x) / (1 - t * μ x / h) ≤ t * x.1 j :=
          (le_of_lt (not_le.mp fun hc => (not_le.mpr hcase) (hmin.mp hc)))
        have h₃ : t * (x.1 j - μ x) / (1 - t * μ x / h) ≤ h := h₂.trans hcase.le
        rw [haj, min_eq_right h₂, max_eq_right (sub_nonneg.mpr h₃)]
        have h₄ : t * (x.1 j - μ x) / (1 - t * μ x / h) * (1 - t * μ x / h) =
            t * (x.1 j - μ x) := div_mul_cancel₀ _ hd0.ne'
        have h₅ : t * μ x / h * h = t * μ x := div_mul_cancel₀ _ h0.ne'
        linear_combination h₄ + h₅
    refine ⟨a, s, ?_, hs1, Subtype.ext (funext fun j => ?_)⟩
    · obtain ⟨j, hj⟩ := hμmin x
      refine ⟨j, ?_⟩
      change min (t * x.1 j) (t * (x.1 j - μ x) / (1 - t * μ x / h)) = 0
      rw [hj, sub_self, mul_zero, zero_div]
      exact min_eq_right (mul_nonneg ht0.le h₁.le)
    · have h₂ : N a s = t := by
        refine (Finset.sum_congr rfl fun i _ => hφa i).trans ?_
        rw [← Finset.mul_sum, x.2.2, mul_one]
      rw [hΦ, hφa, h₂, mul_div_cancel_left₀ _ ht0.ne']
  have hzero (a : Simplex m) (s : I) : Φ (a, s) ∈ zeroLocus τ ↔ a ∈ zeroLocus τ := by
    change ThomSpace.height (τ (Φ (a, s))) = 0 ↔ ThomSpace.height (τ a) = 0
    rw [hτ]
  have : CompactSpace (zeroBoundary τ) :=
    isCompact_iff_compactSpace.mp (isClosed_zeroBoundary τ).isCompact
  let F : zeroBoundary τ × I → zeroSpace τ := fun p =>
    (⟨Φ ((show zeroLocus τ from p.1.1).1, p.2),
      (hzero _ _).mpr (show zeroLocus τ from p.1.1).2⟩ : zeroLocus τ)
  have hFc : Continuous F := by
    refine Continuous.subtype_mk (hΦc.comp (Continuous.prodMk ?_ continuous_snd)) _
    have h₁ : Continuous fun z : zeroBoundary τ => (show zeroLocus τ from z.1).1 :=
      (show Continuous fun w : zeroLocus τ => w.1 from continuous_subtype_val).comp
        continuous_subtype_val
    exact h₁.comp continuous_fst
  have hFi : Injective F := by
    rintro ⟨a, s⟩ ⟨b, t⟩ he
    have h₁ : Φ ((show zeroLocus τ from a.1).1, s) = Φ ((show zeroLocus τ from b.1).1, t) :=
      congrArg (fun z : zeroSpace τ => (show zeroLocus τ from z).1) he
    obtain ⟨h₂, h₃⟩ := hinj _ _ _ _ a.2 b.2 h₁
    exact Prod.ext (Subtype.ext (Subtype.ext h₂)) h₃
  have hF := hFc.isClosedEmbedding hFi
  refine ⟨⟨range F, hF.isClosed_range, hF.isEmbedding.toHomeomorph, fun a => ?_, ?_⟩⟩
  · exact Subtype.ext (hΦ0 _)
  · have he : Subtype.val ∘ hF.isEmbedding.toHomeomorph = F := rfl
    have himg : F '' {p | (p.2 : ℝ) < 1} =
        (fun z : zeroSpace τ => G (show zeroLocus τ from z).1) ⁻¹' Ioi 0 := by
      ext z
      constructor
      · rintro ⟨⟨a, s⟩, hs, rfl⟩
        exact hGpos _ _ a.2 hs
      · intro hz
        obtain ⟨a, s, ha, hs, he'⟩ := hGsur (show zeroLocus τ from z).1 hz
        have haz : a ∈ zeroLocus τ := (hzero a s).mp (he' ▸ (show zeroLocus τ from z).2)
        exact ⟨(⟨(⟨a, haz⟩ : zeroLocus τ), ha⟩, s), hs, Subtype.ext he'⟩
    rw [he, himg]
    exact isOpen_Ioi.preimage (hGc.comp
      (show Continuous fun z : zeroLocus τ => z.1 from continuous_subtype_val))

def goodSection (τ : C(Simplex m, ThomSpace q k Y)) (hm : m = d + k) {r : ℝ} (hr : r ≤ 1)
    (ht : IsTransverseOn τ (transverseDomain τ r)) :
    RegularSection (Fin m → ℝ) (EuclideanSpace ℝ (Fin q)) d k where
  domain := transverseDomain τ r
  isOpen_domain := isOpen_transverseDomain τ r
  projection := sectionProjection τ
  vector := sectionVector τ
  contDiffOn_projection := ht.contDiffOn_projection
  contDiffOn_vector := ht.contDiffOn_vector
  projection_idem y hy :=
    (ThomSpace.data_of_height_lt (lt_of_lt_of_le (show _ < r from hy.2) hr)).1
  finrank_range y hy :=
    (ThomSpace.data_of_height_lt (lt_of_lt_of_le (show _ < r from hy.2) hr)).2.2.1
  finrank_domain := by rw [finrank_fin_fun, hm]
  regular := ht.regular

theorem goodSection_value_eq_zero_iff (τ : C(Simplex m, ThomSpace q k Y)) (hm : m = d + k) {r : ℝ}
    (hr : r ≤ 1) (ht : IsTransverseOn τ (transverseDomain τ r)) {y : Fin m → ℝ}
    (hy : y ∈ transverseDomain τ r) :
    (goodSection τ hm hr ht).value y = 0 ↔
      ThomSpace.height (simplexCoordinateMap τ y) = 0 := by
  have h := ThomSpace.data_of_height_lt (lt_of_lt_of_le (show _ < r from hy.2) hr)
  have hv : (goodSection τ hm hr ht).value y =
      ThomSpace.vector (simplexCoordinateMap τ y) := h.2.2.2.1
  rw [hv, ← norm_eq_zero, h.2.2.2.2]

def interiorHomeomorph (τ : C(Simplex m, ThomSpace q k Y)) (hm : m = d + k) {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ 1) (ht : IsTransverseOn τ (transverseDomain τ r)) :
    ((zeroBoundary τ)ᶜ : Set (zeroSpace τ)) ≃ₜ (goodSection τ hm hr ht).ZeroSet where
  toFun z :=
    have hx : (show zeroLocus τ from z.1).1 ∉ SimplexBoundary.boundary m := z.2
    have hy : simplexTail (show zeroLocus τ from z.1).1 ∈ openCoordinates m := by
      by_contra hc
      refine hx ?_
      have h := coordinatePoint_mem_boundary
        (y := ⟨_, simplexTail_mem (show zeroLocus τ from z.1).1⟩) hc
      rwa [coordinatePoint_simplexTail] at h
    have h0 : ThomSpace.height
        (simplexCoordinateMap τ (simplexTail (show zeroLocus τ from z.1).1)) = 0 := by
      rw [simplexCoordinateMap_simplexTail]
      exact (show zeroLocus τ from z.1).2
    have hd : simplexTail (show zeroLocus τ from z.1).1 ∈ transverseDomain τ r :=
      ⟨hy, show ThomSpace.height _ < r from h0.symm ▸ hr0⟩
    ⟨simplexTail (show zeroLocus τ from z.1).1, hd,
      (goodSection_value_eq_zero_iff τ hm hr ht hd).mpr h0⟩
  invFun y :=
    have hc := openCoordinates_subset y.2.1.1
    have h0 := (goodSection_value_eq_zero_iff τ hm hr ht y.2.1).mp y.2.2
    ⟨(⟨coordinatePoint ⟨y.1, hc⟩, by
        change ThomSpace.height (τ (coordinatePoint ⟨y.1, hc⟩)) = 0
        rwa [simplexCoordinateMap_of_mem τ hc] at h0⟩ : zeroLocus τ), by
      rintro ⟨i, hi⟩
      have h := mem_openCoordinates_iff.mp y.2.1.1 i
      rw [← coordinatePoint_apply ⟨y.1, hc⟩] at h
      exact h.ne' hi⟩
  left_inv z := Subtype.ext (Subtype.ext (coordinatePoint_simplexTail _))
  right_inv y := Subtype.ext rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_simplexTail.comp ?_) _
    exact (show Continuous fun z : zeroLocus τ => z.1 from continuous_subtype_val).comp
      continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_coordinatePoint.comp ?_) _) _
    exact continuous_subtype_val.subtype_mk _

@[instance_reducible]
def pulledChartedSpace {H X Z : Type*} [TopologicalSpace H] [TopologicalSpace X]
    [TopologicalSpace Z] [ChartedSpace H Z] (e : X ≃ₜ Z) : ChartedSpace H X where
  atlas := (fun c => e.toOpenPartialHomeomorph.trans c) '' atlas H Z
  chartAt x := e.toOpenPartialHomeomorph.trans (chartAt H (e x))
  mem_chart_source x := ⟨mem_univ x, mem_chart_source H (e x)⟩
  chart_mem_atlas x := ⟨_, chart_mem_atlas H (e x), rfl⟩

theorem exists_interior_chartedSpace {τ : C(Simplex m, ThomSpace q k Y)} (h : IsGoodSimplex τ)
    (hm : m = d + k) :
    ∃ cs : ChartedSpace (Fin d → ℝ) ((zeroBoundary τ)ᶜ : Set (zeroSpace τ)),
      ∀ e ∈ cs.atlas, ∀ e' ∈ cs.atlas, ∀ u ∈ (e.symm.trans e').source,
        0 < (fderiv ℝ (e.symm.trans e') u).det := by
  obtain ⟨-, r, hr0, hr, ht⟩ := h
  set S := goodSection τ hm hr ht with hS
  have hpull (cs : ChartedSpace (Fin d → ℝ) S.ZeroSet)
      (hcs : ∀ e ∈ cs.atlas, ∀ e' ∈ cs.atlas, ∀ u ∈ (e.symm.trans e').source,
        0 < (fderiv ℝ (e.symm.trans e') u).det) :
      ∃ cs' : ChartedSpace (Fin d → ℝ) ((zeroBoundary τ)ᶜ : Set (zeroSpace τ)),
        ∀ e ∈ cs'.atlas, ∀ e' ∈ cs'.atlas, ∀ u ∈ (e.symm.trans e').source,
          0 < (fderiv ℝ (e.symm.trans e') u).det := by
    let φ := interiorHomeomorph τ hm hr0 hr ht
    refine ⟨@pulledChartedSpace _ _ _ _ _ _ cs φ, ?_⟩
    rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ u hu
    have hf : ⇑((φ.toOpenPartialHomeomorph.trans c).symm.trans
        (φ.toOpenPartialHomeomorph.trans c')) = ⇑(c.symm.trans c') := by
      funext v
      change c' (φ (φ.symm (c.symm v))) = c' (c.symm v)
      rw [φ.apply_symm_apply]
    have hu' : u ∈ (c.symm.trans c').source := by
      refine ⟨hu.1.1, ?_⟩
      have h₁ : φ (φ.symm (c.symm u)) ∈ c'.source := hu.2.2
      rwa [φ.apply_symm_apply] at h₁
    rw [hf]
    exact hcs c hc c' hc' u hu'
  rcases Nat.eq_zero_or_pos d with hd | hd
  · refine hpull S.chartedSpace fun e _ e' _ u _ => ?_
    subst hd
    have h₁ : (fderiv ℝ (e.symm.trans e') u).det = 1 :=
      LinearMap.det_eq_one_of_finrank_eq_zero (finrank_fin_fun ℝ) _
    rw [h₁]
    exact one_pos
  · let L : (Fin (d + k) → ℝ) ≃L[ℝ] (Fin m → ℝ) :=
      (LinearEquiv.funCongrLeft ℝ ℝ (finCongr hm)).toContinuousLinearEquiv
    have hsmall (z : S.ZeroSet) :
        ThomSpace.height (simplexCoordinateMap τ z.1) < 1 :=
      lt_of_lt_of_le (show _ < r from z.2.1.2) hr
    let γ : C(S.ZeroSet, OrientedPlane q k) :=
      ⟨fun z => ThomSpace.plane ⟨_, hsmall z⟩, by
        refine ThomSpace.continuous_plane.comp (Continuous.subtype_mk ?_ _)
        exact (continuousOn_simplexCoordinateMap τ).comp_continuous continuous_subtype_val
          fun z => openCoordinates_subset z.2.1.1⟩
    have hγ (z : S.ZeroSet) : ‖S.projection z.1 - (γ z).projection‖ < 1 := by
      have h₁ : (γ z).projection = S.projection z.1 := ThomSpace.projection_plane _
      rw [h₁, sub_self, norm_zero]
      exact one_pos
    obtain ⟨cs, hcs, -⟩ := S.exists_positive_chartedSpace L hd γ hγ 1 one_ne_zero
    exact hpull cs hcs

def faceMap (e : Fin (n + 1) → Fin (m + 1)) : C(Simplex n, Simplex m) :=
  ⟨_, OAI.Analysis.FunctionSimplex.stdSimplex.continuous_map e⟩

theorem faceMap_apply_apply {e : Fin (n + 1) → Fin (m + 1)} (he : Injective e) (w : Simplex n)
    (l : Fin (n + 1)) : (faceMap e w).1 (e l) = w.1 l := by
  change FunOnFinite.linearMap ℝ ℝ e w.1 (e l) = w.1 l
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single l]
  · exact fun l' hl' hne => absurd (he (Finset.mem_filter.mp hl').2) hne
  · exact fun h => (h (Finset.mem_filter.mpr ⟨Finset.mem_univ l, rfl⟩)).elim

theorem faceMap_apply_of_notMem {e : Fin (n + 1) → Fin (m + 1)} (w : Simplex n)
    {i : Fin (m + 1)} (hi : ∀ l, e l ≠ i) : (faceMap e w).1 i = 0 := by
  change FunOnFinite.linearMap ℝ ℝ e w.1 i = 0
  rw [FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_zero fun l hl => absurd (Finset.mem_filter.mp hl).2 (hi l)

theorem IsGoodSimplex.comp_faceMap (j : ℕ) (τ : C(Simplex (n + j), ThomSpace q k Y))
    (h : IsGoodSimplex τ) (e : Fin (n + 1) → Fin (n + j + 1)) (he : StrictMono e) :
    IsGoodSimplex (τ.comp (faceMap e)) := by
  induction j with
  | zero =>
    have hid : e = id := funext fun i => le_antisymm (he.le_id i) (he.id_le i)
    have h₁ : τ.comp (faceMap (m := n + 0) e) = τ := by
      ext1 w
      exact congrArg τ (Subtype.ext (by
        change FunOnFinite.linearMap ℝ ℝ e w.1 = w.1
        rw [hid, FunOnFinite.linearMap_id]
        rfl))
    rw [h₁]
    exact h
  | succ j ih =>
    have hns : ¬Surjective e := fun hs => by
      have h₁ := Fintype.card_le_of_surjective e hs
      simp only [Fintype.card_fin] at h₁
      omega
    obtain ⟨i, hi⟩ := not_forall.mp hns
    have hex (l) : ∃ l', (i : Fin (n + j + 2)).succAbove l' = e l :=
      Fin.exists_succAbove_eq fun hc => hi ⟨l, hc⟩
    choose e' he' using hex
    have hmono : StrictMono e' := fun a b hab =>
      (Fin.strictMono_succAbove (i : Fin (n + j + 2))).lt_iff_lt.mp (by
        rw [he', he']
        exact he hab)
    have hcomp : τ.comp (faceMap (m := n + (j + 1)) e) =
        (τ.comp (facet (n := n + j) i)).comp (faceMap e') := by
      ext1 w
      refine congrArg τ ?_
      change OAI.Analysis.FunctionSimplex.stdSimplex.map e w =
        OAI.Analysis.FunctionSimplex.stdSimplex.map (i : Fin (n + j + 2)).succAbove
          (OAI.Analysis.FunctionSimplex.stdSimplex.map e' w)
      rw [OAI.Analysis.FunctionSimplex.stdSimplex.map_comp_apply]
      exact congrArg (fun f => OAI.Analysis.FunctionSimplex.stdSimplex.map f w)
        (funext fun l => (he' l).symm)
    rw [hcomp]
    exact ih _ (h.comp_facet i) e' hmono

def orthantEquiv (ι : Type*) [Fintype ι] [Nonempty ι] :
    {t : ι → ℝ // (∀ i, 0 ≤ t i) ∧ ∃ i, t i = 0} ≃ₜ
      LinearMap.ker (∑ i : ι, LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i) where
  toFun t := ⟨fun i => t.1 i - (∑ j, t.1 j) / Fintype.card ι, by
    have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [LinearMap.mem_ker, LinearMap.sum_apply]
    simp only [LinearMap.proj_apply]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel₀ _ hc, sub_self]⟩
  invFun v := ⟨fun i => v.1 i - Finset.univ.inf' Finset.univ_nonempty v.1,
    fun i => sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ i)), by
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty v.1
      exact ⟨i, sub_eq_zero.mpr hi.symm⟩⟩
  left_inv t := by
    refine Subtype.ext (funext fun i => ?_)
    have h : Finset.univ.inf' Finset.univ_nonempty
        (fun i => t.1 i - (∑ j, t.1 j) / Fintype.card ι) =
          -((∑ j, t.1 j) / Fintype.card ι) := by
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun j _ => by linarith [t.2.1 j])
      obtain ⟨j, hj⟩ := t.2.2
      refine (Finset.inf'_le _ (Finset.mem_univ j)).trans ?_
      rw [hj, zero_sub]
    change t.1 i - (∑ j, t.1 j) / Fintype.card ι - _ = t.1 i
    rw [h]
    ring
  right_inv v := by
    refine Subtype.ext (funext fun i => ?_)
    have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hv : ∑ j, v.1 j = 0 := by
      have h := LinearMap.mem_ker.mp v.2
      rw [LinearMap.sum_apply] at h
      exact h
    set a := Finset.univ.inf' Finset.univ_nonempty v.1 with ha
    change v.1 i - a - (∑ j, (v.1 j - a)) / Fintype.card ι = v.1 i
    rw [Finset.sum_sub_distrib, hv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, zero_sub,
      neg_div, mul_div_cancel_left₀ _ hc]
    ring
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact ((continuous_apply i).comp continuous_subtype_val).sub
      ((continuous_finsetSum _ fun j _ =>
        (continuous_apply j).comp continuous_subtype_val).div_const _)
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    refine ((continuous_apply i).comp continuous_subtype_val).sub ?_
    exact Continuous.finset_inf'_apply _ fun j _ =>
      (continuous_apply j).comp continuous_subtype_val

theorem exists_boundary_chart {τ : C(Simplex m, ThomSpace q k Y)} (h : IsGoodSimplex τ)
    (hm : m = n + 1 + k) (a : zeroBoundary τ) :
    ∃ c : OpenPartialHomeomorph (zeroBoundary τ) (Fin n → ℝ), a ∈ c.source := by
  classical
  obtain ⟨δ, hδ, hδ1, hc⟩ := h.1
  set x₀ : Simplex m := (show zeroLocus τ from a.1).1 with hx₀
  set J : Finset (Fin (m + 1)) := Finset.univ.filter fun i => x₀.1 i = 0 with hJdef
  have hJ (i) : i ∈ J ↔ x₀.1 i = 0 := by simp [J]
  have : Nonempty J := by
    obtain ⟨i, hi⟩ := a.2
    exact ⟨⟨i, (hJ i).mpr hi⟩⟩
  have hJc : (Jᶜ).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have h₁ : ∀ i, x₀.1 i = 0 := fun i => (hJ i).mp (by
      by_contra hc'
      have := Finset.mem_compl.mpr hc'
      rw [he] at this
      exact Finset.notMem_empty i this)
    have h₂ := x₀.2.2
    rw [Finset.sum_eq_zero fun i _ => h₁ i] at h₂
    exact zero_ne_one h₂
  obtain ⟨p, hp⟩ : ∃ p, (Jᶜ).card = p + 1 := ⟨(Jᶜ).card - 1, by
    have := hJc.card_pos
    omega⟩
  set e : Fin (p + 1) → Fin (m + 1) := ⇑((Jᶜ).orderEmbOfFin hp) with he
  have hemono : StrictMono e := ((Jᶜ).orderEmbOfFin hp).strictMono
  have heJ (l) : e l ∉ J := Finset.mem_compl.mp (Finset.orderEmbOfFin_mem _ hp l)
  have hsplit (f : Fin (m + 1) → ℝ) : ∑ i, f i = (∑ i : J, f i) + ∑ l, f (e l) := by
    rw [Finset.sum_coe_sort J f, ← Finset.sum_add_sum_compl J f]
    congr 1
    conv_lhs => rw [← Finset.image_orderEmbOfFin_univ (Jᶜ) hp]
    exact Finset.sum_image fun _ _ _ _ hxy => hemono.injective hxy
  have hcardJ : Fintype.card J + p = m := by
    have h₁ := Finset.card_compl J
    have h₂ := Finset.card_le_univ J
    rw [hp, Fintype.card_fin] at h₁
    rw [Fintype.card_fin] at h₂
    rw [Fintype.card_coe]
    omega
  have hpm : p ≤ m := by omega
  have hgood : IsGoodSimplex (τ.comp (faceMap e)) := by
    have key (j : ℕ) (hj : m = p + j) : IsGoodSimplex (τ.comp (faceMap e)) := by
      subst hj
      exact IsGoodSimplex.comp_faceMap j τ h e hemono
    exact key (m - p) (by omega)
  set τ' := τ.comp (faceMap e) with hτ'
  obtain ⟨-, r, hr0, hr, ht⟩ := id hgood
  have hinterior (y : Fin p → ℝ) (hy : y ∈ transverseDomain τ' r)
      (h0 : ThomSpace.height (simplexCoordinateMap τ' y) = 0) : k ≤ p := by
    have h₁ := ThomSpace.data_of_height_lt (lt_of_lt_of_le (show _ < r from hy.2) hr)
    have hval : sectionValue τ' y = 0 := by
      have h₂ : sectionValue τ' y = ThomSpace.vector (simplexCoordinateMap τ' y) := h₁.2.2.2.1
      rw [h₂, ← norm_eq_zero, h₁.2.2.2.2]
      exact h0
    have h₂ : LinearMap.range (sectionProjection τ' y).toLinearMap ≤
        LinearMap.range (fderiv ℝ (sectionValue τ') y).toLinearMap := by
      rintro w ⟨v, rfl⟩
      exact ht.regular y hy hval _ (DFunLike.congr_fun h₁.1 v)
    have h₃ := (Submodule.finrank_mono h₂).trans
      (LinearMap.finrank_range_le (fderiv ℝ (sectionValue τ') y).toLinearMap)
    have h₄ : finrank ℝ (LinearMap.range (sectionProjection τ' y).toLinearMap) = k := h₁.2.2.1
    rwa [h₄, finrank_fin_fun] at h₃
  set O : Set (zeroBoundary τ) :=
    {z | (∑ i : J, (show zeroLocus τ from z.1).1.1 i) < δ ∧
      ∀ l, 0 < (show zeroLocus τ from z.1).1.1 (e l)} with hOdef
  have hcoord (i : Fin (m + 1)) :
      Continuous fun z : zeroBoundary τ => (show zeroLocus τ from z.1).1.1 i := by
    have h₁ : Continuous fun z : zeroLocus τ => z.1.1 i :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)
    exact h₁.comp continuous_subtype_val
  have hO : IsOpen O := by
    refine (isOpen_lt (continuous_finsetSum _ fun (i : J) _ => hcoord i.1) continuous_const).inter ?_
    change IsOpen {z : zeroBoundary τ | ∀ l, 0 < (show zeroLocus τ from z.1).1.1 (e l)}
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun l => isOpen_lt continuous_const (hcoord (e l))
  have haO : a ∈ O := by
    refine ⟨?_, fun l => ?_⟩
    · have h₁ : (∑ i : J, x₀.1 i) = 0 := Finset.sum_eq_zero fun i _ => (hJ i).mp i.2
      exact h₁.trans_lt hδ
    · exact lt_of_le_of_ne (x₀.2.1 _) fun hc' => heJ l ((hJ _).mpr hc'.symm)
  set B := {t : J → ℝ // (∀ i, 0 ≤ t i) ∧ ∃ i, t i = 0} with hBdef
  set Z' := ((zeroBoundary τ')ᶜ : Set (zeroSpace τ')) with hZ'
  set P : Set (Z' × B) := {w | ∑ i, w.2.1 i < δ} with hPdef
  have hP : IsOpen P :=
    isOpen_lt (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)) continuous_const
  have hsum1 (z : O) : 0 < 1 - ∑ i : J, (show zeroLocus τ from z.1.1).1.1 i := by
    have := z.2.1
    linarith
  have hrsum (z : O) : ∑ l, (show zeroLocus τ from z.1.1).1.1 (e l) /
      (1 - ∑ i : J, (show zeroLocus τ from z.1.1).1.1 i) = 1 := by
    rw [← Finset.sum_div, div_eq_one_iff_eq (hsum1 z).ne']
    have h₁ := hsplit (show zeroLocus τ from z.1.1).1.1
    rw [(show zeroLocus τ from z.1.1).1.2.2] at h₁
    linarith
  let ret : O → Simplex p := fun z =>
    ⟨fun l => (show zeroLocus τ from z.1.1).1.1 (e l) /
        (1 - ∑ i : J, (show zeroLocus τ from z.1.1).1.1 i),
      fun l => div_nonneg (z.2.2 l).le (hsum1 z).le, hrsum z⟩
  have hretτ (z : O) : τ (show zeroLocus τ from z.1.1).1 = τ' (ret z) := by
    set x := (show zeroLocus τ from z.1.1).1 with hx
    have h₁ : ∑ j ∈ J, x.1 j = ∑ i : J, x.1 i := (Finset.sum_coe_sort J x.1).symm
    refine hc.eq_of_retract hδ1 J x (faceMap e (ret z))
      (fun j hj => faceMap_apply_of_notMem _ fun l hl => heJ l (hl ▸ hj)) (fun i hi => ?_)
      (h₁.trans_le z.2.1.le)
    have h₂ : i ∈ range e := by
      rw [he, Finset.range_orderEmbOfFin]
      exact Finset.mem_compl.mpr hi
    obtain ⟨l, rfl⟩ := h₂
    rw [faceMap_apply_apply hemono.injective, h₁]
    exact (mul_div_cancel₀ _ (hsum1 z).ne').symm
  have hT (t : J → ℝ) (i : J) : (if hi : (i : Fin (m + 1)) ∈ J then t ⟨i, hi⟩ else 0) = t i :=
    dite_eq_left i.2
  have hcomb (w : Z' × B) (hw : w ∈ P) : ∃ x : Simplex m,
      (∀ i, x.1 i = (1 - ∑ j, w.2.1 j) * (faceMap e (show zeroLocus τ' from w.1.1).1).1 i +
        if hi : i ∈ J then w.2.1 ⟨i, hi⟩ else 0) := by
    have h₁ : 0 ≤ 1 - ∑ j, w.2.1 j := by
      have h₂ : ∑ j, w.2.1 j < δ := hw
      linarith
    refine ⟨⟨fun i => (1 - ∑ j, w.2.1 j) *
      (faceMap e (show zeroLocus τ' from w.1.1).1).1 i +
        if hi : i ∈ J then w.2.1 ⟨i, hi⟩ else 0, fun i => ?_, ?_⟩, fun i => rfl⟩
    · refine add_nonneg (mul_nonneg h₁ ((faceMap e _).2.1 i)) ?_
      split_ifs
      · exact w.2.2.1 _
      · exact le_rfl
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, (faceMap e _).2.2, mul_one]
      have h₂ : ∑ i, (if hi : i ∈ J then w.2.1 ⟨i, hi⟩ else 0) = ∑ j, w.2.1 j := by
        rw [hsplit, Finset.sum_eq_zero (s := Finset.univ)
          (f := fun l => if hi : e l ∈ J then w.2.1 ⟨e l, hi⟩ else 0)
          fun l _ => dite_eq_right (heJ l), add_zero]
        exact Finset.sum_congr rfl fun i _ => hT _ i
      rw [h₂, sub_add_cancel]
  choose comb hcombv using hcomb
  have hcombJ (w : Z' × B) (hw : w ∈ P) (i : J) : (comb w hw).1 i = w.2.1 i := by
    rw [hcombv, faceMap_apply_of_notMem _ fun l hl => heJ l (by rw [hl]; exact i.2), mul_zero,
      zero_add]
    exact hT _ i
  have hcombe (w : Z' × B) (hw : w ∈ P) (l : Fin (p + 1)) : (comb w hw).1 (e l) =
      (1 - ∑ j, w.2.1 j) * (show zeroLocus τ' from w.1.1).1.1 l := by
    rw [hcombv, faceMap_apply_apply hemono.injective, dite_eq_right (heJ l), add_zero]
  have hwpos (w : Z' × B) (l : Fin (p + 1)) : 0 < (show zeroLocus τ' from w.1.1).1.1 l :=
    lt_of_le_of_ne ((show zeroLocus τ' from w.1.1).1.2.1 l) fun hc' => w.1.2 ⟨l, hc'.symm⟩
  have hcombs (w : Z' × B) (hw : w ∈ P) : ∑ j : J, (comb w hw).1 j = ∑ j, w.2.1 j :=
    Finset.sum_congr rfl fun j _ => hcombJ w hw j
  have hcombz (w : Z' × B) (hw : w ∈ P) : comb w hw ∈ zeroLocus τ := by
    have h₁ : τ (comb w hw) = τ' (show zeroLocus τ' from w.1.1).1 := by
      have h₂ : ∑ j ∈ J, (comb w hw).1 j = ∑ j, w.2.1 j :=
        (Finset.sum_coe_sort J (comb w hw).1).symm.trans (hcombs w hw)
      refine hc.eq_of_retract hδ1 J _ (faceMap e (show zeroLocus τ' from w.1.1).1)
        (fun j hj => faceMap_apply_of_notMem _ fun l hl => heJ l (hl ▸ hj)) (fun i hi => ?_)
        (h₂.trans_le (le_of_lt hw))
      have h₃ : i ∈ range e := by
        rw [he, Finset.range_orderEmbOfFin]
        exact Finset.mem_compl.mpr hi
      obtain ⟨l, rfl⟩ := h₃
      rw [hcombe, faceMap_apply_apply hemono.injective, h₂]
    change ThomSpace.height (τ (comb w hw)) = 0
    rw [h₁]
    exact (show zeroLocus τ' from w.1.1).2
  have hcombb (w : Z' × B) (hw : w ∈ P) :
      (⟨comb w hw, hcombz w hw⟩ : zeroLocus τ) ∈
        {z : zeroLocus τ | ∃ i, z.1.1 i = 0} := by
    obtain ⟨j, hj⟩ := w.2.2.2
    exact ⟨j, (hcombJ w hw j).trans hj⟩
  have hfwdz (z : O) : (⟨ret z, by
      change ThomSpace.height (τ' (ret z)) = 0
      rw [← hretτ]
      exact (show zeroLocus τ from z.1.1).2⟩ : zeroLocus τ') ∈
        ({w : zeroLocus τ' | ∃ i, w.1.1 i = 0})ᶜ := by
    rintro ⟨l, hl⟩
    exact (div_pos (z.2.2 l) (hsum1 z)).ne' hl
  have hfwdt (z : O) : ∃ i : J, (show zeroLocus τ from z.1.1).1.1 i = 0 := by
    obtain ⟨i, hi⟩ := z.1.2
    by_cases hiJ : i ∈ J
    · exact ⟨⟨i, hiJ⟩, hi⟩
    · have h₂ : i ∈ range e := by
        rw [he, Finset.range_orderEmbOfFin]
        exact Finset.mem_compl.mpr hiJ
      obtain ⟨l, rfl⟩ := h₂
      exact absurd hi (z.2.2 l).ne'
  have hzc (i : Fin (m + 1)) : Continuous fun z : O => (show zeroLocus τ from z.1.1).1.1 i :=
    (hcoord i).comp continuous_subtype_val
  let φ : O ≃ₜ P :=
    { toFun := fun z => ⟨(⟨(⟨ret z, _⟩ : zeroLocus τ'), hfwdz z⟩,
          ⟨fun i => (show zeroLocus τ from z.1.1).1.1 i,
            fun i => (show zeroLocus τ from z.1.1).1.2.1 i, hfwdt z⟩), z.2.1⟩
      invFun := fun w => ⟨⟨(⟨comb w.1 w.2, hcombz w.1 w.2⟩ : zeroLocus τ), hcombb w.1 w.2⟩,
        by
          change (∑ i : J, (comb w.1 w.2).1 i) < δ
          rw [hcombs]
          exact w.2,
        fun l => by
          change 0 < (comb w.1 w.2).1 (e l)
          rw [hcombe]
          have h₁ : ∑ j, w.1.2.1 j < δ := w.2
          exact mul_pos (by linarith) (hwpos _ _)⟩
      left_inv := fun z => by
        refine Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext (funext fun i => ?_))))
        set x := (show zeroLocus τ from z.1.1).1 with hx
        change (comb _ _).1 i = x.1 i
        by_cases hi : i ∈ J
        · exact hcombJ _ _ ⟨i, hi⟩
        · have h₂ : i ∈ range e := by
            rw [he, Finset.range_orderEmbOfFin]
            exact Finset.mem_compl.mpr hi
          obtain ⟨l, rfl⟩ := h₂
          rw [hcombe]
          exact mul_div_cancel₀ _ (hsum1 z).ne'
      right_inv := fun w => by
        refine Subtype.ext (Prod.ext (Subtype.ext (Subtype.ext (Subtype.ext
          (funext fun l => ?_)))) (Subtype.ext (funext fun i => ?_)))
        · change (comb w.1 w.2).1 (e l) / (1 - ∑ i : J, (comb w.1 w.2).1 i) =
            (show zeroLocus τ' from w.1.1.1).1.1 l
          have h₁ : ∑ j, w.1.2.1 j < δ := w.2
          rw [hcombe, hcombs, mul_div_cancel_left₀ _ (by linarith : (0 : ℝ) <
            1 - ∑ j, w.1.2.1 j).ne']
        · exact hcombJ _ _ i
      continuous_toFun := by
        have h₁ : Continuous ret := by
          refine Continuous.subtype_mk (continuous_pi fun l => ?_) _
          exact (hzc (e l)).div
            (continuous_const.sub (continuous_finsetSum _ fun i _ => hzc i))
            fun z => (hsum1 z).ne'
        exact (((h₁.subtype_mk _).subtype_mk _).prodMk
          ((continuous_pi fun i : J => hzc i).subtype_mk _)).subtype_mk _
      continuous_invFun := by
        have hemb : Topology.IsInducing fun z : O => (show zeroLocus τ from z.1.1).1 :=
          (show Topology.IsInducing fun w : zeroLocus τ => w.1 from .subtypeVal).comp
            ((show Topology.IsInducing fun z : zeroBoundary τ => (show zeroLocus τ from z.1)
              from .subtypeVal).comp .subtypeVal)
        refine hemb.continuous_iff.mpr ?_
        have hZ : Continuous fun w : P => w.1.1.1 :=
          continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
        have hface : Continuous fun w : P =>
            faceMap (m := m) e (show zeroLocus τ' from w.1.1.1).1 :=
          (faceMap e).continuous.comp
            ((show Continuous fun z : zeroSpace τ' => (show zeroLocus τ' from z).1 from
              (show Continuous fun z : zeroLocus τ' => z.1 from continuous_subtype_val)).comp hZ)
        have htc (j : J) : Continuous fun w : P => w.1.2.1 j :=
          (continuous_apply j).comp (continuous_subtype_val.comp
            (continuous_snd.comp continuous_subtype_val))
        change Continuous fun w : P => comb w.1 w.2
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        have h₁ : Continuous fun w : P => (1 - ∑ j, w.1.2.1 j) *
            (faceMap (m := m) e (show zeroLocus τ' from w.1.1.1).1).1 i +
              if hi : i ∈ J then w.1.2.1 ⟨i, hi⟩ else 0 := by
          refine ((continuous_const.sub (continuous_finsetSum _ fun j _ => htc j)).mul
            ((continuous_apply i).comp (continuous_subtype_val.comp hface))).add ?_
          by_cases hi : i ∈ J
          · exact (htc ⟨i, hi⟩).congr fun w => by rw [dite_eq_left hi]
          · exact continuous_const.congr fun w => by rw [dite_eq_right hi]
        exact h₁.congr fun w => (hcombv _ _ i).symm }
  have hpk : k ≤ p := by
    have h₁ := (φ ⟨a, haO⟩).1.1
    set w := (show zeroLocus τ' from h₁.1).1 with hw
    have hy : simplexTail w ∈ openCoordinates p := by
      by_contra hc'
      refine h₁.2 ?_
      have h₂ := coordinatePoint_mem_boundary (y := ⟨_, simplexTail_mem w⟩) hc'
      rwa [coordinatePoint_simplexTail] at h₂
    have h0 : ThomSpace.height (simplexCoordinateMap τ' (simplexTail w)) = 0 := by
      rw [simplexCoordinateMap_simplexTail]
      exact (show zeroLocus τ' from h₁.1).2
    exact hinterior (simplexTail w) ⟨hy, show ThomSpace.height _ < r from h0.symm ▸ hr0⟩ h0
  obtain ⟨cs, -⟩ := exists_interior_chartedSpace hgood (d := p - k) (by omega)
  let ψ := orthantEquiv J
  have hfr : finrank ℝ ((Fin (p - k) → ℝ) ×
      LinearMap.ker (∑ i : J, LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i)) =
        finrank ℝ (Fin n → ℝ) := by
    have h₁ : Surjective ⇑(∑ i : J, (LinearMap.proj i : (J → ℝ) →ₗ[ℝ] ℝ)) := fun c => by
      obtain ⟨j⟩ := ‹Nonempty J›
      refine ⟨Pi.single j c, ?_⟩
      rw [LinearMap.sum_apply]
      simp only [LinearMap.proj_apply]
      rw [Finset.sum_pi_single']
      exact ite_eq_left (Finset.mem_univ j)
    have h₂ := LinearMap.finrank_range_add_finrank_ker
      (∑ i : J, LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i)
    rw [LinearMap.range_eq_top.mpr h₁, finrank_top, finrank_self,
      finrank_fintype_fun_eq_card] at h₂
    rw [finrank_prod, finrank_fin_fun, finrank_fin_fun]
    omega
  let Λ := ContinuousLinearEquiv.ofFinrankEq hfr
  set w₀ := φ ⟨a, haO⟩ with hw₀
  let χ := cs.chartAt w₀.1.1
  let U : TopologicalSpace.Opens (zeroBoundary τ) := ⟨O, hO⟩
  let V : TopologicalSpace.Opens (Z' × B) := ⟨P, hP⟩
  let c : OpenPartialHomeomorph (zeroBoundary τ) (Fin n → ℝ) :=
    (U.openPartialHomeomorphSubtypeCoe ⟨⟨a, haO⟩⟩).symm.trans
      (φ.toOpenPartialHomeomorph.trans
        ((V.openPartialHomeomorphSubtypeCoe ⟨w₀⟩).trans
          ((χ.prod ψ.toOpenPartialHomeomorph).trans
            Λ.toHomeomorph.toOpenPartialHomeomorph)))
  refine ⟨c, ?_⟩
  have h₁ : (U.openPartialHomeomorphSubtypeCoe ⟨⟨a, haO⟩⟩).symm a = ⟨a, haO⟩ :=
    (U.openPartialHomeomorphSubtypeCoe ⟨⟨a, haO⟩⟩).left_inv (x := ⟨a, haO⟩) trivial
  refine ⟨?_, ?_, trivial, ?_, trivial⟩
  · change a ∈ (U.openPartialHomeomorphSubtypeCoe ⟨⟨a, haO⟩⟩).target
    rw [U.openPartialHomeomorphSubtypeCoe_target]
    exact haO
  · exact trivial
  · change (V.openPartialHomeomorphSubtypeCoe ⟨w₀⟩)
      (φ ((U.openPartialHomeomorphSubtypeCoe ⟨⟨a, haO⟩⟩).symm a)) ∈ χ.source ×ˢ univ
    rw [h₁]
    exact ⟨mem_chart_source _ _, trivial⟩

theorem exists_boundary_chartedSpace {τ : C(Simplex m, ThomSpace q k Y)} (h : IsGoodSimplex τ)
    (hm : m = n + 1 + k) : Nonempty (ChartedSpace (Fin n → ℝ) (zeroBoundary τ)) := by
  choose c hc using exists_boundary_chart h hm
  exact ⟨{
    atlas := range c
    chartAt := c
    mem_chart_source := hc
    chart_mem_atlas := fun a => mem_range_self a }⟩

end Novikov
