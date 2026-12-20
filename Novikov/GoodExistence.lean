module

public import Novikov.GoodHomotopy

@[expose] public section

noncomputable section

open Set Function Filter Module Matrix OAI.Topology.SingularHomology OAI.Topology.HomotopyGroup
open scoped ContDiff Topology unitInterval

namespace Novikov

variable {m q k : ℕ} {Y : Type} [TopologicalSpace Y]

theorem IsCollared.eq_of_retract {τ : C(Simplex m, ThomSpace q k Y)} {δ : ℝ}
    (h : IsCollared τ δ) (hδ : δ < 1) (J : Finset (Fin (m + 1))) :
    ∀ x z : Simplex m, (∀ j ∈ J, z.1 j = 0) →
      (∀ l ∉ J, x.1 l = (1 - ∑ j ∈ J, x.1 j) * z.1 l) → ∑ j ∈ J, x.1 j ≤ δ → τ x = τ z := by
  induction J using Finset.induction_on with
  | empty =>
    intro x z _ hx _
    have he : x = z := Subtype.ext (funext fun l => by simpa using hx l (Finset.notMem_empty l))
    rw [he]
  | insert j J hj ih =>
    intro x z hz hx hs
    rw [Finset.sum_insert hj] at hs
    have h0 : 0 ≤ ∑ l ∈ J, x.1 l := Finset.sum_nonneg fun l _ => x.2.1 l
    have ha : 0 ≤ x.1 j := x.2.1 j
    have h1 : 0 < 1 - x.1 j := by linarith
    let w : Simplex m := ⟨fun l => (x.1 l - Pi.single (M := fun _ => ℝ) j (x.1 j) l) / (1 - x.1 j),
      fun l => by
        refine div_nonneg (sub_nonneg.mpr ?_) h1.le
        rcases eq_or_ne l j with rfl | hl
        · rw [Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hl]
          exact x.2.1 l,
      by
        rw [← Finset.sum_div, Finset.sum_sub_distrib, x.2.2, Finset.sum_pi_single',
          ite_eq_left (Finset.mem_univ j), div_self h1.ne']⟩
    have hwj : w.1 j = 0 := by
      change (x.1 j - Pi.single (M := fun _ => ℝ) j (x.1 j) j) / (1 - x.1 j) = 0
      rw [Pi.single_eq_same, sub_self, zero_div]
    have hwl (l) (hl : l ≠ j) : w.1 l = x.1 l / (1 - x.1 j) := by
      change (x.1 l - Pi.single (M := fun _ => ℝ) j (x.1 j) l) / (1 - x.1 j) = _
      rw [Pi.single_eq_of_ne hl, sub_zero]
    have hsum : ∑ l ∈ J, w.1 l = (∑ l ∈ J, x.1 l) / (1 - x.1 j) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun l hl => hwl l (ne_of_mem_of_not_mem hl hj)
    refine (h j x w (by linarith) hwj fun l hl => ?_).trans
      (ih w z (fun l hl => hz l (Finset.mem_insert_of_mem hl)) (fun l hl => ?_) ?_)
    · rw [hwl l hl, mul_div_cancel₀ _ h1.ne']
    · rcases eq_or_ne l j with rfl | hlj
      · rw [hwj, hz l (Finset.mem_insert_self _ _), mul_zero]
      · have h₂ := hx l (by simp [hlj, hl])
        rw [Finset.sum_insert hj] at h₂
        rw [hwl l hlj, hsum, h₂]
        field_simp
        ring
    · rw [hsum, div_le_iff₀ h1]
      nlinarith

theorem eq_of_retract_boundary {τ : C(Simplex (m + 1), ThomSpace q k Y)} {δ : ℝ}
    (h : ∀ i, IsCollared (τ.comp (facet i)) δ) (hδ : δ < 1) (J : Finset (Fin (m + 2)))
    (x z : Simplex (m + 1)) (hb : ∃ i, x.1 i = 0) (hz : ∀ j ∈ J, z.1 j = 0)
    (hx : ∀ l ∉ J, x.1 l = (1 - ∑ j ∈ J, x.1 j) * z.1 l) (hs : ∑ j ∈ J, x.1 j ≤ δ) :
    τ x = τ z := by
  obtain ⟨i, hi⟩ := hb
  have hzi : z.1 i = 0 := by
    by_cases hiJ : i ∈ J
    · exact hz i hiJ
    · have h₁ := hx i hiJ
      rw [hi, eq_comm, mul_eq_zero] at h₁
      exact h₁.resolve_left (by linarith)
  have hface (a : Simplex (m + 1)) (ha : a.1 i = 0) :
      ∃ b : Simplex m, facet i b = a ∧ ∀ l, b.1 l = a.1 (i.succAbove l) := by
    let b : Simplex m := ⟨fun l => a.1 (i.succAbove l), fun l => a.2.1 _, by
      have h₁ := a.2.2
      rw [Fin.sum_univ_succAbove _ i, ha, zero_add] at h₁
      exact h₁⟩
    refine ⟨b, Subtype.ext (funext fun l => ?_), fun _ => rfl⟩
    rcases eq_or_ne l i with rfl | hl
    · rw [facet_apply_self, ha]
    · obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hl
      rw [facet_apply_succAbove]
  obtain ⟨x', hx', hxc⟩ := hface x hi
  obtain ⟨z', hz', hzc⟩ := hface z hzi
  let J' : Finset (Fin (m + 1)) := Finset.univ.filter fun l => i.succAbove l ∈ J
  have hmem (l) : l ∈ J' ↔ i.succAbove l ∈ J := by simp [J']
  have hsum : ∑ l ∈ J', x'.1 l = ∑ j ∈ J, x.1 j := by
    have h₁ : J'.map i.succAboveEmb = J.erase i := by
      ext a
      rw [Finset.mem_map, Finset.mem_erase]
      constructor
      · rintro ⟨l, hl, rfl⟩
        exact ⟨Fin.succAbove_ne i l, (hmem l).mp hl⟩
      · rintro ⟨ha, haJ⟩
        obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq ha
        exact ⟨l, (hmem l).mpr haJ, rfl⟩
    rw [← Finset.sum_erase J (a := i) hi, ← h₁, Finset.sum_map]
    exact Finset.sum_congr rfl fun l _ => hxc l
  have h₂ := (h i).eq_of_retract hδ J' x' z'
    (fun l hl => (hzc l).trans (hz _ ((hmem l).mp hl)))
    (fun l hl => by
      rw [hxc, hzc, hsum]
      exact hx _ fun hc => hl ((hmem l).mpr hc))
    (hsum.trans_le hs)
  rwa [ContinuousMap.comp_apply, ContinuousMap.comp_apply, hx', hz'] at h₂

def collarProfile (ε t : ℝ) : ℝ := max 0 (min t (2 * t - 2 * ε))

theorem continuous_collarProfile (ε : ℝ) : Continuous (collarProfile ε) :=
  continuous_const.max (continuous_id.min
    ((continuous_const.mul continuous_id).sub continuous_const))

theorem collarProfile_nonneg (ε t : ℝ) : 0 ≤ collarProfile ε t := le_max_left _ _

theorem collarProfile_le {ε t : ℝ} (ht : 0 ≤ t) : collarProfile ε t ≤ t :=
  max_le ht (min_le_left _ _)

theorem sub_le_collarProfile {ε t : ℝ} (hε : 0 ≤ ε) : t - 2 * ε ≤ collarProfile ε t := by
  rcases le_total t (2 * ε) with h | h
  · exact (sub_nonpos.mpr h).trans (collarProfile_nonneg _ _)
  · exact le_trans (le_min (by linarith) (by linarith)) (le_max_right _ _)

theorem collarProfile_of_le {ε t : ℝ} (h : t ≤ ε) : collarProfile ε t = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

theorem collarProfile_of_ge {ε t : ℝ} (hε : 0 ≤ ε) (h : 2 * ε ≤ t) : collarProfile ε t = t := by
  unfold collarProfile
  rw [min_eq_left (by linarith), max_eq_right (by linarith)]

theorem exists_collaring (τ : C(Simplex (m + 1), ThomSpace q k Y)) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) (h : ∀ i, IsCollared (τ.comp (facet i)) δ) :
    ∃ (ρ₁ : C(Simplex (m + 1), ThomSpace q k Y)) (ε : ℝ), 0 < ε ∧ ε < 1 ∧
      (∀ x ∈ SimplexBoundary.boundary (m + 1), ρ₁ x = τ x) ∧ IsCollared ρ₁ ε ∧
      τ.HomotopicRel ρ₁ (SimplexBoundary.boundary (m + 1)) ∧
      ∀ i (x : Simplex (m + 1)) (z : Simplex m), x.1 i ≤ ε →
        (∀ l, x.1 (i.succAbove l) = (1 - x.1 i) * z.1 l) → ρ₁ x = τ (facet i z) := by
  set N : ℝ := (m : ℝ) + 2 with hN
  have hN2 : 2 ≤ N := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  set ε := δ / (8 * N) with hε
  have hε0 : 0 < ε := div_pos hδ (by linarith)
  have hNε : N * (8 * ε) = δ := by
    rw [hε]
    field_simp
  have hε16 : 16 * ε ≤ δ := by
    have h₁ := mul_le_mul_of_nonneg_right hN2 (by positivity : (0 : ℝ) ≤ 8 * ε)
    linarith
  have hcard (J : Finset (Fin (m + 2))) (f : Fin (m + 2) → ℝ) (c : ℝ) (hc : 0 ≤ c)
      (hf : ∀ j ∈ J, f j ≤ c) : ∑ j ∈ J, f j ≤ N * c := by
    refine (Finset.sum_le_card_nsmul J f c hf).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hc
    have h₁ : J.card ≤ m + 2 := by simpa using Finset.card_le_univ J
    rw [hN]
    exact_mod_cast h₁
  set S : Simplex (m + 1) → ℝ := fun x => ∑ l, collarProfile ε (x.1 l) with hS
  have hS12 (x : Simplex (m + 1)) : 1 / 2 ≤ S x := by
    have h₁ : ∑ l, (x.1 l - 2 * ε) ≤ S x :=
      Finset.sum_le_sum fun l _ => sub_le_collarProfile hε0.le
    rw [Finset.sum_sub_distrib, x.2.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h₁
    have h₂ : ((m + 1 + 1 : ℕ) : ℝ) = N := by
      rw [hN]
      push_cast
      ring
    rw [h₂] at h₁
    have h₃ : N * (2 * ε) = δ / 4 := by
      rw [← hNε]
      ring
    linarith
  have hS0 (x : Simplex (m + 1)) : 0 < S x := lt_of_lt_of_le (by norm_num) (hS12 x)
  let c : C(Simplex (m + 1), Simplex (m + 1)) :=
    ⟨fun x => ⟨fun l => collarProfile ε (x.1 l) / S x,
      fun l => div_nonneg (collarProfile_nonneg _ _) (hS0 x).le, by
        rw [← Finset.sum_div]
        exact div_self (hS0 x).ne'⟩, by
      refine Continuous.subtype_mk (continuous_pi fun l => ?_) _
      refine Continuous.div ((continuous_collarProfile ε).comp
        ((continuous_apply l).comp continuous_subtype_val)) ?_ fun x => (hS0 x).ne'
      exact continuous_finsetSum _ fun i _ => (continuous_collarProfile ε).comp
        ((continuous_apply i).comp continuous_subtype_val)⟩
  have hc (x : Simplex (m + 1)) (l) : (c x).1 l = collarProfile ε (x.1 l) / S x := rfl
  have hcle (x : Simplex (m + 1)) (l) : (c x).1 l ≤ 2 * x.1 l := by
    rw [hc, div_le_iff₀ (hS0 x)]
    refine (collarProfile_le (x.2.1 l)).trans ?_
    have h₁ := mul_le_mul_of_nonneg_left (hS12 x) (mul_nonneg zero_le_two (x.2.1 l))
    linarith
  have hc0 (x : Simplex (m + 1)) (l) (hl : x.1 l ≤ ε) : (c x).1 l = 0 := by
    rw [hc, collarProfile_of_le hl, zero_div]
  have key (x : Simplex (m + 1)) : ∃ z : Simplex (m + 1), ∀ (w : Simplex (m + 1)) (μ : ℝ),
      (∃ i, w.1 i = 0) → (∀ l, 2 * ε ≤ x.1 l → w.1 l = μ * x.1 l) →
        (∀ j, x.1 j < 2 * ε → w.1 j ≤ 8 * ε) → τ w = τ z := by
    let J := Finset.univ.filter fun j => x.1 j < 2 * ε
    have hJ (j) : j ∈ J ↔ x.1 j < 2 * ε := by simp [J]
    have hxs : ∑ j ∈ J, x.1 j < 1 := by
      refine lt_of_le_of_lt (hcard J x.1 (2 * ε) (by positivity)
        fun j hj => ((hJ j).mp hj).le) ?_
      have h₃ : N * (2 * ε) = δ / 4 := by
        rw [← hNε]
        ring
      linarith
    set s := ∑ j ∈ J, x.1 j with hs
    have h1s : 0 < 1 - s := sub_pos.mpr hxs
    have hcompl : ∑ l ∈ Jᶜ, x.1 l = 1 - s := by
      have h₁ := Finset.sum_add_sum_compl J x.1
      rw [x.2.2] at h₁
      linarith
    let z : Simplex (m + 1) := ⟨fun l => if l ∈ J then 0 else x.1 l / (1 - s),
      fun l => by
        dsimp only
        split_ifs
        · exact le_rfl
        · exact div_nonneg (x.2.1 l) h1s.le,
      by
        rw [← Finset.sum_add_sum_compl J, Finset.sum_eq_zero fun l hl => ite_eq_left hl,
          zero_add, Finset.sum_congr rfl fun l hl => ite_eq_right (Finset.mem_compl.mp hl),
          ← Finset.sum_div, hcompl, div_self h1s.ne']⟩
    refine ⟨z, fun w μ hw hwμ hwJ => ?_⟩
    have hws : ∑ j ∈ J, w.1 j ≤ δ :=
      (hcard J w.1 (8 * ε) (by positivity) fun j hj => hwJ j ((hJ j).mp hj)).trans_eq hNε
    have hwc : 1 - ∑ j ∈ J, w.1 j = μ * (1 - s) := by
      have h₁ := Finset.sum_add_sum_compl J w.1
      rw [w.2.2] at h₁
      have h₂ : ∑ l ∈ Jᶜ, w.1 l = μ * (1 - s) := by
        rw [← hcompl, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l hl =>
          hwμ l (not_lt.mp fun hc => Finset.mem_compl.mp hl ((hJ l).mpr hc))
      linarith
    refine eq_of_retract_boundary h hδ1 J w z hw (fun j hj => ite_eq_left hj)
      (fun l hl => ?_) hws
    change w.1 l = (1 - ∑ j ∈ J, w.1 j) * (if l ∈ J then 0 else x.1 l / (1 - s))
    rw [ite_eq_right hl, hwc, mul_assoc, mul_div_cancel₀ _ h1s.ne']
    exact hwμ l (not_lt.mp fun hc => hl ((hJ l).mpr hc))
  have hbound (x : Simplex (m + 1)) (j) (hj : x.1 j < 2 * ε) : x.1 j ≤ 8 * ε := by linarith
  have hcbound (x : Simplex (m + 1)) (j) (hj : x.1 j < 2 * ε) : (c x).1 j ≤ 8 * ε := by
    have := hcle x j
    linarith
  have hcμ (x : Simplex (m + 1)) (l) (hl : 2 * ε ≤ x.1 l) : (c x).1 l = (S x)⁻¹ * x.1 l := by
    rw [hc, collarProfile_of_ge hε0.le hl, inv_mul_eq_div]
  have hcb (x : Simplex (m + 1)) (hx : x ∈ SimplexBoundary.boundary (m + 1)) :
      ∃ i, (c x).1 i = 0 := by
    obtain ⟨i, hi⟩ := hx
    change x.1 i = 0 at hi
    exact ⟨i, hc0 x i (hi.trans_le hε0.le)⟩
  have hbd (x : Simplex (m + 1)) (hx : x ∈ SimplexBoundary.boundary (m + 1)) :
      τ (c x) = τ x := by
    obtain ⟨z, hz⟩ := key x
    rw [hz (c x) _ (hcb x hx) (hcμ x) (hcbound x),
      hz x 1 hx (fun l _ => (one_mul _).symm) (hbound x)]
  have hε1 : ε < 1 := by linarith
  have hcol : IsCollared (τ.comp c) ε := by
    intro i x z0 hxi hz0 hxz
    change τ (c x) = τ (c z0)
    obtain ⟨z, hz⟩ := key x
    have h1i : 0 < 1 - x.1 i := by linarith
    have hz0l (l) (hl : l ≠ i) : z0.1 l = x.1 l / (1 - x.1 i) := by
      rw [hxz l hl, mul_div_cancel_left₀ _ h1i.ne']
    have hzge (l) (hl : 2 * ε ≤ x.1 l) : l ≠ i ∧ x.1 l ≤ z0.1 l := by
      have hli : l ≠ i := fun hc => by
        rw [hc] at hl
        linarith
      refine ⟨hli, ?_⟩
      rw [hz0l l hli, le_div_iff₀ h1i]
      exact mul_le_of_le_one_right (x.2.1 l) (by linarith [x.2.1 i])
    rw [hz (c x) _ ⟨i, hc0 x i hxi⟩ (hcμ x) (hcbound x),
      hz (c z0) ((S z0)⁻¹ * (1 - x.1 i)⁻¹) ⟨i, hc0 z0 i (hz0.trans_le hε0.le)⟩]
    · intro l hl
      obtain ⟨hli, hle⟩ := hzge l hl
      rw [hcμ z0 l (hl.trans hle), hz0l l hli, div_eq_inv_mul, mul_assoc]
    · intro j hj
      rcases eq_or_ne j i with rfl | hji
      · rw [hc0 z0 j (hz0.trans_le hε0.le)]
        positivity
      · have h₁ : z0.1 j ≤ 2 * x.1 j := by
          rw [hz0l j hji, div_le_iff₀ h1i]
          have h₂ := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ 1 - x.1 i by linarith)
            (mul_nonneg zero_le_two (x.2.1 j))
          linarith
        have := hcle z0 j
        linarith
  let w (s : I) (x : Simplex (m + 1)) : Simplex (m + 1) :=
    ⟨fun l => (1 - (s : ℝ)) * x.1 l + s * (c x).1 l,
      fun l => add_nonneg (mul_nonneg (sub_nonneg.mpr s.2.2) (x.2.1 l))
        (mul_nonneg s.2.1 ((c x).2.1 l)), by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, x.2.2, (c x).2.2]
      ring⟩
  have hw : Continuous fun p : I × Simplex (m + 1) => w p.1 p.2 := by
    refine Continuous.subtype_mk (continuous_pi fun l => ?_) _
    have hs : Continuous fun p : I × Simplex (m + 1) => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have hx : Continuous fun p : I × Simplex (m + 1) => p.2.1 l :=
      (continuous_apply l).comp (continuous_subtype_val.comp continuous_snd)
    have hcx : Continuous fun p : I × Simplex (m + 1) => (c p.2).1 l :=
      (continuous_apply l).comp (continuous_subtype_val.comp (c.continuous.comp continuous_snd))
    exact ((continuous_const.sub hs).mul hx).add (hs.mul hcx)
  have hw0 (x : Simplex (m + 1)) : w 0 x = x := Subtype.ext (funext fun l => by
    change (1 - (0 : ℝ)) * x.1 l + 0 * (c x).1 l = x.1 l
    ring)
  have hw1 (x : Simplex (m + 1)) : w 1 x = c x := Subtype.ext (funext fun l => by
    change (1 - (1 : ℝ)) * x.1 l + 1 * (c x).1 l = (c x).1 l
    ring)
  have hrel (s : I) (x : Simplex (m + 1)) (hx : x ∈ SimplexBoundary.boundary (m + 1)) :
      τ (w s x) = τ x := by
    obtain ⟨z, hz⟩ := key x
    have hxb := hx
    obtain ⟨i, hi⟩ := hxb
    change x.1 i = 0 at hi
    have hwi : ∃ i, (w s x).1 i = 0 := ⟨i, by
      change (1 - (s : ℝ)) * x.1 i + s * (c x).1 i = 0
      rw [hi, hc0 x i (hi.trans_le hε0.le), mul_zero, mul_zero, add_zero]⟩
    rw [hz (w s x) ((1 - (s : ℝ)) + s * (S x)⁻¹) hwi,
      hz x 1 hx (fun l _ => (one_mul _).symm) (hbound x)]
    · intro l hl
      change (1 - (s : ℝ)) * x.1 l + s * (c x).1 l = _
      rw [hcμ x l hl]
      ring
    · intro j hj
      change (1 - (s : ℝ)) * x.1 j + s * (c x).1 j ≤ 8 * ε
      have h₁ := mul_le_mul_of_nonneg_left (hbound x j hj) (sub_nonneg.mpr s.2.2)
      have h₂ := mul_le_mul_of_nonneg_left (hcbound x j hj) s.2.1
      linarith
  refine ⟨τ.comp c, ε, hε0, hε1, hbd, hcol, ?_, fun i x z hxi hxz => ?_⟩
  · exact ⟨{ toFun := fun p => τ (w p.1 p.2)
             continuous_toFun := τ.continuous.comp hw
             map_zero_left := fun x => congrArg τ (hw0 x)
             map_one_left := fun x => congrArg τ (hw1 x)
             prop' := fun s x hx => hrel s x hx }⟩
  · have hb : facet i z ∈ SimplexBoundary.boundary (m + 1) := ⟨i, facet_apply_self i z⟩
    refine (hcol i x (facet i z) hxi (facet_apply_self i z) fun l hl => ?_).trans (hbd _ hb)
    obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hl
    rw [facet_apply_succAbove]
    exact hxz l'

def simplexTail (x : Simplex m) : Fin m → ℝ := fun i => x.1 i.succ

theorem continuous_simplexTail : Continuous (simplexTail : Simplex m → Fin m → ℝ) :=
  continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val

theorem simplexTail_mem (x : Simplex m) : simplexTail x ∈ closedCoordinates m := by
  refine ⟨fun i => x.2.1 _, ?_⟩
  have h := x.2.2
  rw [Fin.sum_univ_succ] at h
  change ∑ i : Fin m, x.1 i.succ ≤ 1
  linarith [x.2.1 0]

theorem coordinatePoint_simplexTail (x : Simplex m) :
    coordinatePoint ⟨simplexTail x, simplexTail_mem x⟩ = x := by
  refine Subtype.ext (funext fun i => ?_)
  cases i using Fin.cases with
  | succ j => rfl
  | zero =>
    have h := x.2.2
    rw [Fin.sum_univ_succ] at h
    change 1 - ∑ i : Fin m, x.1 i.succ = x.1 0
    linarith

theorem barycentric_simplexTail (x : Simplex m) : barycentric (simplexTail x) = x.1 :=
  funext fun i => by
    rw [← coordinatePoint_apply ⟨simplexTail x, simplexTail_mem x⟩, coordinatePoint_simplexTail]

theorem simplexCoordinateMap_simplexTail (τ : C(Simplex m, ThomSpace q k Y)) (x : Simplex m) :
    simplexCoordinateMap τ (simplexTail x) = τ x := by
  rw [simplexCoordinateMap_of_mem τ (simplexTail_mem x), coordinatePoint_simplexTail]

theorem isSelfAdjoint_orientedProjection (g : OrientedPlane q k) : IsSelfAdjoint g.projection := by
  obtain ⟨A, rfl⟩ := Quotient.exists_rep g
  change IsSelfAdjoint (frameProjection A.1)
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  unfold frameProjection
  rw [ContinuousLinearMap.adjoint_comp, adjoint_frameMap, adjoint_frameMap, transpose_transpose]

theorem norm_orientedProjection_le (g : OrientedPlane q k) : ‖g.projection‖ ≤ 1 := by
  obtain ⟨A, rfl⟩ := Quotient.exists_rep g
  exact norm_frameProjection_le A.2

namespace ThomSpace

omit [TopologicalSpace Y] in
theorem point_plane [Nonempty Y] (t : {t : ThomSpace q k Y // height t < 1}) :
    point (plane t) (vector t.1) (label t.1) = t.1 := by
  obtain ⟨t, ht⟩ := t
  obtain ⟨a, rfl⟩ := Quotient.exists_rep t
  change height (mk a) < 1 at ht
  have ha := not_isBase_of_height_lt ht
  change point (plane ⟨mk a, ht⟩) (vector (mk a)) (label (mk a)) = mk a
  rw [vector_mk_of_not_isBase ha, label_mk_of_not_isBase ha]
  rcases a with p | u
  · rw [plane_eq_of_eq_some (g := Quotient.mk _ (⟨p.1.1.1, p.1.2.1⟩ : Frame q k))
      (plane?_mk_of_not_isBase ha)]
    change mk (pointRep ⟨p.1.1.1, p.1.2.1⟩ (frameMap p.1.1.1 p.1.1.2) p.2) = mk (.inl p)
    have h₁ : frameMap p.1.1.1.transpose (frameMap p.1.1.1 p.1.1.2) = p.1.1.2 := by
      change (frameMap p.1.1.1.transpose).comp (frameMap p.1.1.1) p.1.1.2 = p.1.1.2
      rw [← frameMap_mul, p.1.2.1, frameMap_one]
      rfl
    refine congrArg (fun w : ThomFrame q k => mk (.inl (w, p.2))) (Subtype.ext ?_)
    change (p.1.1.1, clampToBall (frameMap p.1.1.1.transpose (frameMap p.1.1.1 p.1.1.2))) = p.1.1
    rw [h₁, clampToBall_of_le p.1.2.2]
  · exact (ha trivial).elim

omit [TopologicalSpace Y] in
theorem eq_base_of_isEmpty [IsEmpty Y] (t : ThomSpace q k Y) : t = base := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep t
  rcases a with p | u
  · exact isEmptyElim p.2
  · rfl

end ThomSpace

theorem smul_operator_of_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {c : ℝ} {X : V →L[ℝ] V} (h : c = 0 ∨ X = 0) : c • X = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  change c • X v = 0
  rcases h with rfl | rfl
  · exact zero_smul ℝ _
  · exact smul_zero c

theorem one_smul_operator {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (X : V →L[ℝ] V) : (1 : ℝ) • X = X :=
  ContinuousLinearMap.ext fun v => one_smul ℝ (X v)

theorem exists_blend [Nonempty Y] (τ : C(Simplex m, ThomSpace q k Y)) {r' δ₀ η : ℝ}
    (hr'0 : 0 < r') (hr'h : r' ≤ 1 / 2)
    (hmargin : ∀ P A : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q), P * P = P →
      ‖P‖ ≤ 1 → ‖A - P‖ < δ₀ → ‖reflectionDefect A‖ < 1 ∧ ‖idempotize A - P‖ < r' / 16)
    (hηδ : η < δ₀) (hη : η ≤ r' / 16)
    (A : Simplex m → EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (B : Simplex m → EuclideanSpace ℝ (Fin q)) (hA : Continuous A) (hB : Continuous B)
    (hAn : ∀ x, ‖A x‖ ≤ η) (hBn : ∀ x, ‖B x‖ ≤ η)
    (hAs : ∀ x, ThomSpace.height (τ x) < 1 → IsSelfAdjoint (A x))
    (hfar : ∀ x, r' / 2 ≤ ThomSpace.height (τ x) → A x = 0 ∧ B x = 0) :
    ∃ G : C(I × Simplex m, ThomSpace q k Y), (∀ x, G (0, x) = τ x) ∧
      (∀ (s : I) (x), A x = 0 → B x = 0 → G (s, x) = τ x) ∧
      ∀ x, ThomSpace.height (τ x) < 3 / 4 * r' →
        ∃ (g : OrientedPlane q k) (v : EuclideanSpace ℝ (Fin q)),
          G (1, x) = ThomSpace.point g v (ThomSpace.label (τ x)) ∧
          g.projection = idempotize (ThomSpace.projection (τ x) + A x) ∧
          v = idempotize (ThomSpace.projection (τ x) + A x) (ThomSpace.vector (τ x) + B x) ∧
          g.projection v = v ∧ ‖v‖ < 1 ∧ ‖v - ThomSpace.vector (τ x)‖ ≤ r' / 8 := by
  classical
  let h₀ : Simplex m → ℝ := fun x => ThomSpace.height (τ x)
  have hh₀ : Continuous h₀ := ThomSpace.continuous_height.comp τ.continuous
  let M : I × Simplex m → EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q) := fun p =>
    ThomSpace.projection (τ p.2) + (p.1 : ℝ) • A p.2
  let Qs := fun p : I × Simplex m => idempotize (M p)
  let vs := fun p : I × Simplex m =>
    Qs p (ThomSpace.vector (τ p.2) + (p.1 : ℝ) • B p.2)
  have h1 (x : Simplex m) (hx : h₀ x < 3 / 4 * r') : h₀ x < 1 := by linarith
  have hscale {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (s : I) (a : G) :
      ‖(s : ℝ) • a‖ ≤ ‖a‖ := by
    rw [norm_smul, Real.norm_of_nonneg s.2.1]
    exact mul_le_of_le_one_left (norm_nonneg _) s.2.2
  have hfacts (p : I × Simplex m) (hp : h₀ p.2 < 3 / 4 * r') :
      ‖reflectionDefect (M p)‖ < 1 ∧ Qs p * Qs p = Qs p ∧ IsSelfAdjoint (Qs p) ∧
        ‖Qs p - ThomSpace.projection (τ p.2)‖ < r' / 16 ∧ Qs p (vs p) = vs p ∧
        ‖vs p - ThomSpace.vector (τ p.2)‖ ≤ r' / 8 ∧ ‖vs p‖ < 1 := by
    obtain ⟨hdPP, hdPn, -, hdPv, hdvn⟩ := ThomSpace.data_of_height_lt (h1 p.2 hp)
    have hAP : ‖M p - ThomSpace.projection (τ p.2)‖ < δ₀ := by
      rw [show M p - ThomSpace.projection (τ p.2) = (p.1 : ℝ) • A p.2 from
        add_sub_cancel_left _ _]
      exact lt_of_le_of_lt ((hscale _ _).trans (hAn _)) hηδ
    obtain ⟨hdef, hnear⟩ := hmargin _ (M p) hdPP hdPn hAP
    have hPsa : IsSelfAdjoint (ThomSpace.projection (τ p.2)) := by
      have h₂ : (ThomSpace.plane ⟨τ p.2, h1 p.2 hp⟩).projection =
          ThomSpace.projection (τ p.2) := ThomSpace.projection_plane _
      exact h₂ ▸ isSelfAdjoint_orientedProjection _
    have hAsa : IsSelfAdjoint (M p) := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff', map_add, map_smulₛₗ, conj_trivial,
        ContinuousLinearMap.isSelfAdjoint_iff'.mp hPsa,
        ContinuousLinearMap.isSelfAdjoint_iff'.mp (hAs _ (h1 p.2 hp))]
    have hQQp : Qs p * Qs p = Qs p := idempotize_mul_self hdef
    have hQsa : IsSelfAdjoint (Qs p) := isSelfAdjoint_idempotize hAsa
    have hfix : Qs p (vs p) = vs p := DFunLike.congr_fun hQQp _
    have hQn : ‖Qs p‖ ≤ 1 := by
      have h₂ : ‖Qs p - (ThomSpace.plane ⟨τ p.2, h1 p.2 hp⟩).projection‖ < 1 := by
        rw [show (ThomSpace.plane ⟨τ p.2, h1 p.2 hp⟩).projection =
          ThomSpace.projection (τ p.2) from ThomSpace.projection_plane _]
        exact lt_of_lt_of_le hnear (by linarith)
      exact projection_transportPlane hQQp hQsa h₂ ▸ norm_orientedProjection_le _
    have hdiff : ‖vs p - ThomSpace.vector (τ p.2)‖ ≤ r' / 8 := by
      have h₂ : vs p - ThomSpace.vector (τ p.2) =
          (Qs p - ThomSpace.projection (τ p.2)) (ThomSpace.vector (τ p.2)) +
            Qs p ((p.1 : ℝ) • B p.2) := by
        rw [show vs p = Qs p (ThomSpace.vector (τ p.2)) + Qs p ((p.1 : ℝ) • B p.2) from
          map_add _ _ _, _root_.sub_apply, hdPv]
        abel
      have h₃ : ‖(Qs p - ThomSpace.projection (τ p.2)) (ThomSpace.vector (τ p.2))‖ ≤ r' / 16 := by
        refine ((Qs p - ThomSpace.projection (τ p.2)).le_opNorm _).trans ?_
        refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans hnear.le
        rw [hdvn]
        exact (h1 p.2 hp).le
      have h₄ : ‖Qs p ((p.1 : ℝ) • B p.2)‖ ≤ r' / 16 := by
        refine ((Qs p).le_of_opNorm_le hQn _).trans ?_
        rw [one_mul]
        exact (hscale _ _).trans ((hBn _).trans hη)
      rw [h₂]
      exact (norm_add_le _ _).trans (by linarith)
    refine ⟨hdef, hQQp, hQsa, hnear, hfix, hdiff, ?_⟩
    have h₂ := norm_le_norm_add_norm_sub' (vs p) (ThomSpace.vector (τ p.2))
    rw [hdvn] at h₂
    change ‖vs p‖ ≤ h₀ p.2 + _ at h₂
    linarith
  let G : I × Simplex m → ThomSpace q k Y := fun p =>
    if hp : h₀ p.2 < 3 / 4 * r' then
      ThomSpace.point (transportPlane (Qs p) (ThomSpace.plane ⟨τ p.2, h1 p.2 hp⟩)) (vs p)
        (ThomSpace.label (τ p.2))
    else τ p.2
  have hplane (p : I × Simplex m) (hp : h₀ p.2 < 3 / 4 * r') :
      ‖Qs p - (ThomSpace.plane ⟨τ p.2, h1 p.2 hp⟩).projection‖ < 1 := by
    rw [ThomSpace.projection_plane]
    exact lt_of_lt_of_le (hfacts p hp).2.2.2.1 (by linarith)
  have hproj (p : I × Simplex m) (hp : h₀ p.2 < 3 / 4 * r') :
      (transportPlane (Qs p) (ThomSpace.plane ⟨τ p.2, h1 p.2 hp⟩)).projection = Qs p :=
    projection_transportPlane (hfacts p hp).2.1 (hfacts p hp).2.2.1 (hplane p hp)
  have hstill (p : I × Simplex m) (hA0 : (p.1 : ℝ) • A p.2 = 0)
      (hE0 : (p.1 : ℝ) • B p.2 = 0) : G p = τ p.2 := by
    by_cases hp : h₀ p.2 < 3 / 4 * r'
    · obtain ⟨hdPP, -, -, hdPv, -⟩ := ThomSpace.data_of_height_lt (h1 p.2 hp)
      have hQp : Qs p = ThomSpace.projection (τ p.2) := by
        change idempotize (_ + _) = _
        rw [hA0, add_zero]
        exact idempotize_of_idem hdPP
      have hvp : vs p = ThomSpace.vector (τ p.2) := by
        change Qs p (_ + _) = _
        rw [hE0, add_zero, hQp]
        exact hdPv
      have hg : transportPlane (Qs p) (ThomSpace.plane ⟨τ p.2, h1 p.2 hp⟩) =
          ThomSpace.plane ⟨τ p.2, h1 p.2 hp⟩ := by
        rw [show Qs p = (ThomSpace.plane ⟨τ p.2, h1 p.2 hp⟩).projection from
          hQp.trans (ThomSpace.projection_plane ⟨τ p.2, h1 p.2 hp⟩).symm, transportPlane_self]
      rw [show G p = _ from dite_eq_left hp, hg, hvp]
      exact ThomSpace.point_plane ⟨τ p.2, h1 p.2 hp⟩
    · exact dite_eq_right hp
  have hhigh (p : I × Simplex m) (hp : r' / 2 ≤ h₀ p.2) : G p = τ p.2 :=
    hstill p (smul_operator_of_eq_zero (.inr (hfar _ hp).1))
      (by rw [(hfar _ hp).2]; exact smul_zero _)
  have hMc : Continuous fun p : {p : I × Simplex m | h₀ p.2 < 3 / 4 * r'} => M p.1 := by
    refine Continuous.add ?_ ?_
    · exact ThomSpace.continuousOn_projection.comp_continuous
        (τ.continuous.comp (continuous_snd.comp continuous_subtype_val)) fun p => h1 _ p.2
    · exact (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).smul
        (hA.comp (continuous_snd.comp continuous_subtype_val))
  have hQc : Continuous fun p : {p : I × Simplex m | h₀ p.2 < 3 / 4 * r'} => Qs p.1 :=
    contDiffOn_idempotize.continuousOn.comp_continuous hMc fun p => (hfacts _ p.2).1
  have hGc : Continuous G := by
    have hO : IsOpen {p : I × Simplex m | h₀ p.2 < 3 / 4 * r'} :=
      isOpen_lt (hh₀.comp continuous_snd) continuous_const
    have hG1 : ContinuousOn G {p : I × Simplex m | h₀ p.2 < 3 / 4 * r'} := by
      refine continuousOn_iff_continuous_domRestrict.mpr ?_
      have htau : Continuous fun p : {p : I × Simplex m | h₀ p.2 < 3 / 4 * r'} => τ p.1.2 :=
        τ.continuous.comp (continuous_snd.comp continuous_subtype_val)
      have hg : Continuous fun p : {p : I × Simplex m | h₀ p.2 < 3 / 4 * r'} =>
          ThomSpace.plane ⟨τ p.1.2, h1 _ p.2⟩ :=
        ThomSpace.continuous_plane.comp (htau.subtype_mk _)
      have htr := continuous_transportPlane hQc hg (fun p => (hfacts _ p.2).2.1)
        (fun p => (hfacts _ p.2).2.2.1) fun p => hplane _ p.2
      have hvsc : Continuous fun p : {p : I × Simplex m | h₀ p.2 < 3 / 4 * r'} => vs p.1 := by
        refine hQc.clm_apply (Continuous.add ?_ ?_)
        · exact ThomSpace.continuousOn_vector.comp_continuous htau fun p => h1 _ p.2
        · exact (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).smul
            (hB.comp (continuous_snd.comp continuous_subtype_val))
      have hlab : Continuous fun p : {p : I × Simplex m | h₀ p.2 < 3 / 4 * r'} =>
          ThomSpace.label (τ p.1.2) :=
        ThomSpace.continuousOn_label.comp_continuous htau fun p => h1 _ p.2
      exact (ThomSpace.continuous_point htr hvsc hlab).congr fun p =>
        (show G p.1 = _ from dite_eq_left p.2).symm
    refine continuous_iff_continuousAt.mpr fun p => ?_
    by_cases hp : h₀ p.2 < 3 / 4 * r'
    · exact hG1.continuousAt (hO.mem_nhds hp)
    · have h₂ : ∀ᶠ z : I × Simplex m in 𝓝 p, r' / 2 < h₀ z.2 :=
        (hh₀.comp continuous_snd).continuousAt.eventually_const_lt
          (show r' / 2 < h₀ p.2 by linarith [not_lt.mp hp])
      refine (τ.continuous.comp continuous_snd).continuousAt.congr ?_
      filter_upwards [h₂] with z hz
      exact (hhigh z hz.le).symm
  refine ⟨⟨G, hGc⟩, fun x => hstill (0, x) (smul_operator_of_eq_zero (.inl rfl)) (zero_smul ℝ _),
    fun s x hAx hBx => hstill (s, x) (smul_operator_of_eq_zero (.inr hAx))
      (by rw [show B (s, x).2 = 0 from hBx]; exact smul_zero _), fun x hx => ?_⟩
  obtain ⟨-, -, -, -, hfix, hdiff, hvn⟩ := hfacts (1, x) hx
  have hM : M (1, x) = ThomSpace.projection (τ x) + A x := by
    change _ + (1 : ℝ) • A x = _
    rw [one_smul_operator]
  have hQ1 : Qs (1, x) = idempotize (ThomSpace.projection (τ x) + A x) := congrArg idempotize hM
  refine ⟨transportPlane (Qs (1, x)) (ThomSpace.plane ⟨τ x, h1 x hx⟩), vs (1, x),
    dite_eq_left hx, (hproj (1, x) hx).trans hQ1, ?_, ?_, hvn, hdiff⟩
  · change Qs (1, x) (_ + (1 : ℝ) • B x) = _
    rw [one_smul, hQ1]
  · rw [hproj (1, x) hx]
    exact hfix

theorem exists_isGoodSimplex_of_collared (τ : C(Simplex m, ThomSpace q k Y)) {δ r : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (hc : IsCollared τ δ) (hr : 0 < r)
    (ht : IsTransverseOn τ (transverseDomain τ r ∩ {y | ∃ i, barycentric y i < δ})) :
    ∃ ρ₁ : C(Simplex m, ThomSpace q k Y), IsGoodSimplex ρ₁ ∧
      τ.HomotopicRel ρ₁ {x | ∃ i, x.1 i ≤ δ / 4} := by
  classical
  rcases isEmpty_or_nonempty Y with hY | hY
  · refine ⟨τ, ⟨⟨δ, hδ, hδ1, hc⟩, 1, one_pos, le_rfl, ?_⟩, .refl τ⟩
    have he : transverseDomain τ 1 = ∅ := by
      refine eq_empty_of_forall_notMem fun y hy => ?_
      have h₁ := hy.2
      rw [mem_preimage, ThomSpace.eq_base_of_isEmpty (simplexCoordinateMap τ y)] at h₁
      exact lt_irrefl (1 : ℝ) h₁
    rw [he]
    exact ⟨contDiffOn_empty, contDiffOn_empty, fun y hy => hy.elim⟩
  set r' := min r (1 / 2) with hr'
  have hr'0 : 0 < r' := lt_min hr (by norm_num)
  have hr'h : r' ≤ 1 / 2 := min_le_right _ _
  set U := transverseDomain τ r' with hUdef
  have hU : IsOpen U := isOpen_transverseDomain τ r'
  set P := sectionProjection τ with hPdef
  set v := sectionVector τ with hvdef
  have hU1 : ∀ y ∈ U, ThomSpace.height (simplexCoordinateMap τ y) < 1 := fun y hy =>
    lt_of_lt_of_le (show _ < r' from hy.2) (by linarith)
  have hmc : ContinuousOn (simplexCoordinateMap τ) U :=
    (continuousOn_simplexCoordinateMap τ).mono fun y hy => openCoordinates_subset hy.1
  have hPc : ContinuousOn P U := ThomSpace.continuousOn_projection.comp hmc hU1
  have hvc : ContinuousOn v U := ThomSpace.continuousOn_vector.comp hmc hU1
  have hd (y) (hy : y ∈ U) := ThomSpace.data_of_height_lt (hU1 y hy)
  have hPs : ∀ y ∈ U, IsSelfAdjoint (P y) := fun y hy => by
    have h₁ : (ThomSpace.plane ⟨_, hU1 y hy⟩).projection = P y := ThomSpace.projection_plane _
    exact h₁ ▸ isSelfAdjoint_orientedProjection _
  have hsub (c : ℝ) (hc : c ≤ δ) : ∀ y ∈ U, (∃ i, barycentric y i < c) →
      y ∈ transverseDomain τ r ∩ {y | ∃ i, barycentric y i < δ} := fun y hy h =>
    ⟨⟨hy.1, show ThomSpace.height (simplexCoordinateMap τ y) < r from
        lt_of_lt_of_le (show _ < r' from hy.2) (min_le_left _ _)⟩,
      h.imp fun _ hi => lt_of_lt_of_le hi hc⟩
  let C₁ : Set (Fin m → ℝ) := {y | ∃ i, barycentric y i ≤ δ / 4}
  let C₂ : Set (Fin m → ℝ) := {y | ∃ i, barycentric y i ≤ δ / 3}
  let W : Set (Fin m → ℝ) := {y | ∃ i, barycentric y i < δ / 2}
  have hclosed (c : ℝ) : IsClosed {y : Fin m → ℝ | ∃ i, barycentric y i ≤ c} := by
    rw [ofPred_exists]
    exact isClosed_iUnion_of_finite fun i =>
      isClosed_le (contDiff_barycentric i).continuous continuous_const
  have hopen (c : ℝ) : IsOpen {y : Fin m → ℝ | ∃ i, barycentric y i < c} := by
    rw [ofPred_exists]
    exact isOpen_iUnion fun i => isOpen_lt (contDiff_barycentric i).continuous continuous_const
  have hC : C₁ ⊆ interior C₂ := fun y ⟨i, hi⟩ => mem_interior.mpr
    ⟨{y | ∃ i, barycentric y i < δ / 3}, fun _ ⟨j, hj⟩ => ⟨j, hj.le⟩, hopen _,
      i, lt_of_le_of_lt hi (by linarith)⟩
  have hCW : C₂ ⊆ W := fun y ⟨i, hi⟩ => ⟨i, lt_of_le_of_lt hi (by linarith)⟩
  have hWU : ∀ y ∈ W ∩ U, y ∈ transverseDomain τ r ∩ {y | ∃ i, barycentric y i < δ} :=
    fun y hy => hsub (δ / 2) (by linarith) y hy.2 hy.1
  have hreg : ∀ y ∈ C₁ ∩ U, P y (v y) = 0 → ∀ a, P y a = a →
      ∃ u, fderiv ℝ (fun z => P z (v z)) y u = a := fun y hy h0 a ha => by
    obtain ⟨i, hi⟩ := hy.1
    exact ht.regular y (hsub δ le_rfl y hy.2 ⟨i, lt_of_le_of_lt hi (by linarith)⟩) h0 a ha
  obtain ⟨δ₀, hδ₀, hmargin⟩ := exists_idempotize_margin
    (𝔸 := EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (ε := r' / 16) (by linarith)
  set η := min (δ₀ / 2) (r' / 16) with hη
  have hηlt : η < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀)
  obtain ⟨Q, w, hQ, hw, hQQ, hQs, hQP, hwv, hQeq, hweq, hQreg⟩ :=
    exists_transverse_section U hU P v hPc hvc (fun y hy => (hd y hy).1) hPs
      (fun y hy => (hd y hy).2.1) (fun y hy => (hd y hy).2.2.2.1)
      (fun y hy => (hd y hy).2.2.2.2.trans_le (le_of_lt (hU1 y hy)))
      C₁ C₂ W (hclosed _) (hclosed _) (hopen _) hC hCW
      (ht.contDiffOn_projection.mono hWU) (ht.contDiffOn_vector.mono hWU) hreg
      (η := η) (lt_min (half_pos hδ₀) (by linarith))
  let h₀ : Simplex m → ℝ := fun x => ThomSpace.height (τ x)
  have hh₀ : Continuous h₀ := ThomSpace.continuous_height.comp τ.continuous
  have htail (x : Simplex m) : simplexCoordinateMap τ (simplexTail x) = τ x :=
    simplexCoordinateMap_simplexTail τ x
  have hPx (x : Simplex m) : P (simplexTail x) = ThomSpace.projection (τ x) :=
    congrArg ThomSpace.projection (htail x)
  have hvx (x : Simplex m) : v (simplexTail x) = ThomSpace.vector (τ x) :=
    congrArg ThomSpace.vector (htail x)
  let D : Simplex m → EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q) := fun x =>
    if simplexTail x ∈ U then Q (simplexTail x) - ThomSpace.projection (τ x) else 0
  let E : Simplex m → EuclideanSpace ℝ (Fin q) := fun x =>
    if simplexTail x ∈ U then w (simplexTail x) - ThomSpace.vector (τ x) else 0
  have hDn (x : Simplex m) : ‖D x‖ ≤ η := by
    by_cases hx : simplexTail x ∈ U
    · rw [show D x = _ from ite_eq_left hx, ← hPx]
      exact (hQP _ hx).le
    · rw [show D x = 0 from ite_eq_right hx, norm_zero]
      exact (lt_min (half_pos hδ₀) (by linarith : (0 : ℝ) < r' / 16)).le
  have hEn (x : Simplex m) : ‖E x‖ ≤ η := by
    by_cases hx : simplexTail x ∈ U
    · rw [show E x = _ from ite_eq_left hx, ← hvx]
      exact (hwv _ hx).le
    · rw [show E x = 0 from ite_eq_right hx, norm_zero]
      exact (lt_min (half_pos hδ₀) (by linarith : (0 : ℝ) < r' / 16)).le
  have hcol (x : Simplex m) (hx : ∃ i, x.1 i ≤ δ / 4) : D x = 0 ∧ E x = 0 := by
    by_cases hxU : simplexTail x ∈ U
    · have h₁ : simplexTail x ∈ C₁ := by
        change ∃ i, barycentric (simplexTail x) i ≤ δ / 4
        rwa [barycentric_simplexTail]
      have h₂ : simplexTail x ∈ C₂ := interior_subset (hC h₁)
      refine ⟨?_, ?_⟩
      · rw [show D x = _ from ite_eq_left hxU, hQeq ⟨h₂, hxU⟩, hPx, sub_self]
      · rw [show E x = _ from ite_eq_left hxU, hweq ⟨h₁, hxU⟩, hvx, sub_self]
    · exact ⟨ite_eq_right hxU, ite_eq_right hxU⟩
  let cut : ℝ → ℝ := fun h => max 0 (min 1 (2 - 4 * h / r'))
  have hcutc : Continuous cut := continuous_const.max (continuous_const.min
    (continuous_const.sub ((continuous_const.mul continuous_id).div_const _)))
  have hcut0 (h) : 0 ≤ cut h := le_max_left _ _
  have hcut1 (h) : cut h ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hcutz (h) (hh : r' / 2 ≤ h) : cut h = 0 := by
    refine max_eq_left ((min_le_right _ _).trans ?_)
    rw [sub_nonpos, le_div_iff₀ hr'0]
    linarith
  have hcuto (h) (hh : h ≤ r' / 4) : cut h = 1 := by
    change max 0 (min 1 (2 - 4 * h / r')) = 1
    have h₁ : 4 * h / r' ≤ 1 := by
      rw [div_le_one hr'0]
      linarith
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hcont {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (F : Simplex m → G)
      (g : (Fin m → ℝ) → Simplex m → G) (hF : ∀ x, simplexTail x ∈ U → F x = g (simplexTail x) x)
      (hg : ContinuousOn (fun x => g (simplexTail x) x) (simplexTail ⁻¹' U))
      (hF0 : ∀ x : Simplex m, (∃ i, x.1 i ≤ δ / 4) → F x = 0) :
      Continuous fun x => cut (h₀ x) • F x := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : h₀ x < r'
    · by_cases hxo : simplexTail x ∈ openCoordinates m
      · have hxU : simplexTail x ∈ U := ⟨hxo, by
          change ThomSpace.height (simplexCoordinateMap τ (simplexTail x)) < r'
          rw [htail]
          exact hx⟩
        have hnhds : simplexTail ⁻¹' U ∈ 𝓝 x :=
          (hU.preimage continuous_simplexTail).mem_nhds hxU
        refine ((hcutc.comp hh₀).continuousAt).smul ((hg.continuousAt hnhds).congr ?_)
        filter_upwards [hnhds] with z hz
        exact (hF z hz).symm
      · have hb : ∃ i, x.1 i = 0 := by
          have h₁ := coordinatePoint_mem_boundary
            (y := ⟨simplexTail x, simplexTail_mem x⟩) hxo
          rwa [coordinatePoint_simplexTail] at h₁
        obtain ⟨i, hi⟩ := hb
        have hev : (fun _ => (0 : G)) =ᶠ[𝓝 x] fun z => cut (h₀ z) • F z := by
          have h₁ : ∀ᶠ z : Simplex m in 𝓝 x, z.1 i < δ / 4 :=
            (show Continuous fun z : Simplex m => z.1 i from
              (continuous_apply i).comp continuous_subtype_val).continuousAt.eventually_lt_const
                (show x.1 i < δ / 4 by rw [hi]; linarith)
          filter_upwards [h₁] with z hz
          rw [hF0 z ⟨i, hz.le⟩, smul_zero]
        exact continuousAt_const.congr hev
    · have hev : (fun _ => (0 : G)) =ᶠ[𝓝 x] fun z => cut (h₀ z) • F z := by
        have h₁ : ∀ᶠ z in 𝓝 x, r' / 2 < h₀ z := hh₀.continuousAt.eventually
          (isOpen_Ioi.mem_nhds (show r' / 2 < h₀ x by linarith [not_lt.mp hx]))
        filter_upwards [h₁] with z hz
        rw [hcutz _ hz.le, zero_smul]
      exact continuousAt_const.congr hev
  have htm : MapsTo (simplexTail : Simplex m → _) (simplexTail ⁻¹' U) U := mapsTo_preimage _ _
  have htauU : ∀ x ∈ simplexTail ⁻¹' U, h₀ x < 1 := fun x hx => by
    have h₁ := hU1 _ hx
    rwa [htail] at h₁
  have hA : Continuous fun x => cut (h₀ x) • D x := by
    refine hcont D (fun y x => Q y - ThomSpace.projection (τ x)) (fun x hx => ite_eq_left hx)
      ?_ fun x hx => (hcol x hx).1
    exact (hQ.continuousOn.comp continuous_simplexTail.continuousOn htm).sub
      (ThomSpace.continuousOn_projection.comp τ.continuous.continuousOn htauU)
  have hB : Continuous fun x => cut (h₀ x) • E x := by
    refine hcont E (fun y x => w y - ThomSpace.vector (τ x)) (fun x hx => ite_eq_left hx)
      ?_ fun x hx => (hcol x hx).2
    exact (hw.continuousOn.comp continuous_simplexTail.continuousOn htm).sub
      (ThomSpace.continuousOn_vector.comp τ.continuous.continuousOn htauU)
  let A : I × Simplex m → EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q) := fun p =>
    ThomSpace.projection (τ p.2) + (p.1 : ℝ) • (cut (h₀ p.2) • D p.2)
  let Qs := fun p : I × Simplex m => idempotize (A p)
  let vs := fun p : I × Simplex m =>
    Qs p (ThomSpace.vector (τ p.2) + (p.1 : ℝ) • (cut (h₀ p.2) • E p.2))
  have h1 (x : Simplex m) (hx : h₀ x < 3 / 4 * r') : h₀ x < 1 := by linarith
  have hbound {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (h : ℝ) (a : G)
      (ha : ‖a‖ ≤ η) : ‖cut h • a‖ ≤ η := by
    rw [norm_smul, Real.norm_of_nonneg (hcut0 h)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hcut1 h)).trans ha
  have hDs (x : Simplex m) (hx1 : ThomSpace.height (τ x) < 1) :
      IsSelfAdjoint (cut (h₀ x) • D x) := by
    have hD : ContinuousLinearMap.adjoint (D x) = D x := by
      by_cases hx : simplexTail x ∈ U
      · rw [show D x = _ from ite_eq_left hx]
        have h₂ : (ThomSpace.plane ⟨τ x, hx1⟩).projection = ThomSpace.projection (τ x) :=
          ThomSpace.projection_plane _
        rw [map_sub, ContinuousLinearMap.isSelfAdjoint_iff'.mp (hQs _ hx),
          ContinuousLinearMap.isSelfAdjoint_iff'.mp (h₂ ▸ isSelfAdjoint_orientedProjection _)]
      · rw [show D x = 0 from ite_eq_right hx, map_zero]
    rw [ContinuousLinearMap.isSelfAdjoint_iff', map_smulₛₗ, conj_trivial, hD]
  obtain ⟨G, hGzero, hstill, hG1⟩ := exists_blend τ hr'0 hr'h hmargin
    (η := η) hηlt (min_le_right _ _) (fun x => cut (h₀ x) • D x) (fun x => cut (h₀ x) • E x) hA hB
    (fun x => hbound _ _ (hDn x)) (fun x => hbound _ _ (hEn x)) hDs
    (fun x hx => ⟨smul_operator_of_eq_zero (.inl (hcutz _ hx)),
      by rw [hcutz _ hx]; exact zero_smul ℝ _⟩)
  have hhigh (s : I) (x : Simplex m) (hp : r' / 2 ≤ h₀ x) : G (s, x) = τ x :=
    hstill s x (smul_operator_of_eq_zero (.inl (hcutz _ hp)))
      (by rw [hcutz _ hp]; exact zero_smul ℝ _)
  have hGcol (s : I) (x : Simplex m) (hx : ∃ i, x.1 i ≤ δ / 4) : G (s, x) = τ x :=
    hstill s x (smul_operator_of_eq_zero (.inr (hcol x hx).1))
      (by rw [(hcol x hx).2]; exact smul_zero _)
  let ρ₁ : C(Simplex m, ThomSpace q k Y) := G.comp
    ⟨fun x => (1, x), continuous_const.prodMk continuous_id⟩
  have hrel : τ.HomotopicRel ρ₁ {x | ∃ i, x.1 i ≤ δ / 4} :=
    ⟨{ toFun := G
       continuous_toFun := G.continuous
       map_zero_left := hGzero
       map_one_left := fun _ => rfl
       prop' := fun s x hx => hGcol s x hx }⟩
  have hσcol : IsCollared ρ₁ (δ / 4) := by
    intro i x z hx hz hxz
    change G (1, x) = G (1, z)
    rw [hGcol 1 x ⟨i, hx⟩, hGcol 1 z ⟨i, by rw [hz]; linarith⟩]
    exact hc i x z (by linarith) hz hxz
  have hlocal (y : Fin m → ℝ) (hy : y ∈ transverseDomain ρ₁ (r' / 8)) :
      y ∈ U ∧ sectionProjection ρ₁ y = Q y ∧ sectionVector ρ₁ y = Q y (w y) := by
    have hyc := openCoordinates_subset hy.1
    set x := coordinatePoint ⟨y, hyc⟩ with hx
    have hty : simplexTail x = y := rfl
    have hσx : simplexCoordinateMap ρ₁ y = G (1, x) := simplexCoordinateMap_of_mem ρ₁ hyc
    have hheight : ThomSpace.height (G (1, x)) < r' / 8 := hσx ▸ hy.2
    have hlt : h₀ x < r' / 2 := by
      by_contra hn
      rw [hhigh 1 x (not_lt.mp hn)] at hheight
      exact hn (lt_of_lt_of_le (show h₀ x < r' / 8 from hheight) (by linarith))
    have h34 : h₀ x < 3 / 4 * r' := by linarith
    obtain ⟨g, v₁, hG, hg, hv₁, hfix, hvn, hdiff⟩ := hG1 x h34
    have hex := ThomSpace.exists_point hfix hvn.le (ThomSpace.label (τ x))
    have hvsn : ‖v₁‖ < r' / 8 := by
      rw [← hex.1, ← hG]
      exact hheight
    have hsmall : h₀ x ≤ r' / 4 := by
      have h₂ := norm_le_norm_add_norm_sub' (ThomSpace.vector (τ x)) v₁
      rw [norm_sub_rev, (ThomSpace.data_of_height_lt (h1 x h34)).2.2.2.2] at h₂
      change h₀ x ≤ _ at h₂
      linarith
    have hyU : y ∈ U := ⟨hy.1, show ThomSpace.height (simplexCoordinateMap τ y) < r' by
      rw [← hty, htail]
      change h₀ x < r'
      linarith⟩
    have hxU : simplexTail x ∈ U := hty ▸ hyU
    have hM : ThomSpace.projection (τ x) + cut (h₀ x) • D x = Q y := by
      rw [hcuto _ hsmall, one_smul_operator, show D x = _ from ite_eq_left hxU, add_sub_cancel,
        hty]
    have hQx : g.projection = Q y := by
      rw [hg, hM]
      exact idempotize_of_idem (hQQ y hyU)
    have hvx' : v₁ = Q y (w y) := by
      rw [hv₁, hM, idempotize_of_idem (hQQ y hyU), hcuto _ hsmall, one_smul,
        show E x = _ from ite_eq_left hxU, add_sub_cancel, hty]
    obtain ⟨hp₁, hp₂⟩ := hex.2.2.1 hvn
    refine ⟨hyU, ?_, ?_⟩
    · change ThomSpace.projection (simplexCoordinateMap ρ₁ y) = Q y
      rw [hσx, hG, hp₁, hQx]
    · change ThomSpace.vector (simplexCoordinateMap ρ₁ y) = Q y (w y)
      rw [hσx, hG, hp₂, hvx']
  have hval (y) (hy : y ∈ transverseDomain ρ₁ (r' / 8)) : sectionValue ρ₁ y = Q y (w y) := by
    obtain ⟨hyU, hP, hv⟩ := hlocal y hy
    unfold sectionValue
    rw [hP, hv]
    exact DFunLike.congr_fun (hQQ y hyU) _
  have hsubU : transverseDomain ρ₁ (r' / 8) ⊆ U := fun y hy => (hlocal y hy).1
  refine ⟨ρ₁, ⟨⟨δ / 4, by linarith, by linarith, hσcol⟩, r' / 8, by linarith, by linarith,
    ?_, ?_, fun y hy h0 a ha => ?_⟩, hrel⟩
  · exact (hQ.mono hsubU).congr fun y hy => (hlocal y hy).2.1
  · exact ((hQ.clm_apply hw).mono hsubU).congr fun y hy => (hlocal y hy).2.2
  · obtain ⟨hyU, hP, -⟩ := hlocal y hy
    obtain ⟨u, hu⟩ := hQreg y hyU (hval y hy ▸ h0) a (by rwa [hP] at ha)
    have hev : sectionValue ρ₁ =ᶠ[𝓝 y] fun z => Q z (w z) := by
      filter_upwards [(isOpen_transverseDomain ρ₁ (r' / 8)).mem_nhds hy] with z hz
      exact hval z hz
    exact ⟨u, by rw [hev.fderiv_eq]; exact hu⟩

theorem isTransverseOn_of_retract {g : C(Simplex (m + 1), ThomSpace q k Y)}
    {τ : Fin (m + 2) → C(Simplex m, ThomSpace q k Y)} {ε r : ℝ} (hε1 : ε < 1)
    (ht : ∀ i, IsTransverseOn (τ i) (transverseDomain (τ i) r))
    (hσ : ∀ i (x : Simplex (m + 1)) (z : Simplex m), x.1 i ≤ ε →
      (∀ l, x.1 (i.succAbove l) = (1 - x.1 i) * z.1 l) → g x = τ i z) :
    IsTransverseOn g (transverseDomain g r ∩ {y | ∃ i, barycentric y i < ε}) := by
  have key (i : Fin (m + 2)) (y : Fin (m + 1) → ℝ) (hy : y ∈ transverseDomain g r)
      (hyi : barycentric y i < ε) :
      retractionCoordinates i y ∈ transverseDomain (τ i) r ∧
        DifferentiableAt ℝ (retractionCoordinates i) y ∧
        ContDiffAt ℝ ∞ (retractionCoordinates i) y ∧
        ∀ᶠ z in 𝓝 y, simplexCoordinateMap g z =
          simplexCoordinateMap (τ i) (retractionCoordinates i z) := by
    have hmap (z : Fin (m + 1) → ℝ) (hz : z ∈ openCoordinates (m + 1))
        (hzi : barycentric z i < ε) :
        retractionCoordinates i z ∈ openCoordinates m ∧
          simplexCoordinateMap g z = simplexCoordinateMap (τ i) (retractionCoordinates i z) := by
      have hpos := mem_openCoordinates_iff.mp hz
      have hi1 : barycentric z i ≠ 1 := (hzi.trans hε1).ne
      have h1 : 0 < 1 - barycentric z i := sub_pos.mpr (hzi.trans hε1)
      have hw : retractionCoordinates i z ∈ openCoordinates m := by
        refine mem_openCoordinates_iff.mpr fun l => ?_
        rw [barycentric_retractionCoordinates i hi1]
        exact div_pos (hpos _) h1
      refine ⟨hw, ?_⟩
      rw [simplexCoordinateMap_of_mem g (openCoordinates_subset hz),
        simplexCoordinateMap_of_mem (τ i) (openCoordinates_subset hw)]
      refine hσ i _ _ hzi.le fun l => ?_
      rw [coordinatePoint_apply, coordinatePoint_apply, coordinatePoint_apply,
        barycentric_retractionCoordinates i hi1]
      exact (mul_div_cancel₀ _ h1.ne').symm
    have h := hmap y hy.1 hyi
    have hsm : ContDiffAt ℝ ∞ (retractionCoordinates i) y := by
      refine contDiffAt_pi.mpr fun j => ?_
      exact (contDiff_barycentric _).contDiffAt.div
        (contDiffAt_const.sub (contDiff_barycentric i).contDiffAt)
        (sub_ne_zero.mpr (hyi.trans hε1).ne')
    refine ⟨⟨h.1, ?_⟩, hsm.differentiableAt (by simp), hsm, ?_⟩
    · change ThomSpace.height (simplexCoordinateMap (τ i) (retractionCoordinates i y)) < r
      rw [← h.2]
      exact hy.2
    · have hnear : ∀ᶠ z in 𝓝 y, barycentric z i < ε :=
        (contDiff_barycentric i).continuous.continuousAt.eventually_lt_const hyi
      filter_upwards [hnear, isOpen_openCoordinates.mem_nhds hy.1] with z hz hzo
      exact (hmap z hzo hz).2
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy h0 w hw => ?_⟩
  · obtain ⟨i, hi⟩ := hy.2
    obtain ⟨hr, -, hsm, hev⟩ := key i y hy.1 hi
    have h₁ := ((ht i).contDiffOn_projection.contDiffAt
      ((isOpen_transverseDomain (τ i) r).mem_nhds hr)).comp y hsm
    exact (h₁.congr_of_eventuallyEq (hev.mono fun z hz =>
      congrArg ThomSpace.projection hz)).contDiffWithinAt
  · obtain ⟨i, hi⟩ := hy.2
    obtain ⟨hr, -, hsm, hev⟩ := key i y hy.1 hi
    have h₁ := ((ht i).contDiffOn_vector.contDiffAt
      ((isOpen_transverseDomain (τ i) r).mem_nhds hr)).comp y hsm
    exact (h₁.congr_of_eventuallyEq (hev.mono fun z hz =>
      congrArg ThomSpace.vector hz)).contDiffWithinAt
  · obtain ⟨i, hi⟩ := hy.2
    obtain ⟨hr, hrd, -, hev⟩ := key i y hy.1 hi
    have hev' : sectionValue g =ᶠ[𝓝 y] sectionValue (τ i) ∘ retractionCoordinates i :=
      hev.mono fun z hz => congrArg (fun p => ThomSpace.projection p (ThomSpace.vector p)) hz
    have hval : sectionValue (τ i) (retractionCoordinates i y) = sectionValue g y :=
      hev'.eq_of_nhds.symm
    have hprj : sectionProjection (τ i) (retractionCoordinates i y) = sectionProjection g y :=
      (congrArg ThomSpace.projection hev.self_of_nhds).symm
    obtain ⟨u, hu⟩ := (ht i).regular _ hr (hval.trans h0) w (by rw [hprj]; exact hw)
    set t := barycentric y i with htdef
    have ht1 : t < 1 := hi.trans hε1
    set a := retractionCoordinates i y with ha
    have hfa : facetCoordinates i t a = y := by
      have h₁ (l : Fin (m + 2)) : barycentric (facetCoordinates i t a) l = barycentric y l := by
        rw [barycentric_facetCoordinates]
        rcases eq_or_ne l i with rfl | hl
        · rw [Fin.insertNth_apply_same, Pi.single_eq_same, mul_zero, zero_add, mul_one]
        · obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hl
          rw [Fin.insertNth_apply_succAbove, Pi.single_eq_of_ne hl, mul_zero, add_zero, ha,
            barycentric_retractionCoordinates i ht1.ne]
          exact mul_div_cancel₀ _ (sub_pos.mpr ht1).ne'
      exact funext fun j => h₁ j.succ
    have hfsm : DifferentiableAt ℝ (facetCoordinates i t) a := by
      refine differentiableAt_pi.mpr fun j => ?_
      refine (DifferentiableAt.const_mul ?_ _).add (differentiableAt_const _)
      rcases eq_or_ne j.succ i with hj | hj
      · rw [hj]
        simp only [Fin.insertNth_apply_same]
        exact differentiableAt_const _
      · obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hj
        rw [← hl]
        simp only [Fin.insertNth_apply_succAbove]
        exact (contDiff_barycentric (m := m) l).contDiffAt.differentiableAt
          (n := ∞) (by simp)
    have hid : retractionCoordinates i ∘ facetCoordinates i t = id := by
      funext z j
      change barycentric (facetCoordinates i t z) (i.succAbove j.succ) /
        (1 - barycentric (facetCoordinates i t z) i) = z j
      rw [barycentric_facetCoordinates, barycentric_facetCoordinates,
        Fin.insertNth_apply_succAbove, Pi.single_eq_of_ne (Fin.succAbove_ne i j.succ),
        Fin.insertNth_apply_same, Pi.single_eq_same, mul_zero, add_zero, mul_zero, zero_add,
        mul_one]
      exact mul_div_cancel_left₀ _ (sub_pos.mpr ht1).ne'
    have hcomp : (fderiv ℝ (retractionCoordinates i) y).comp
        (fderiv ℝ (facetCoordinates i t) a) = ContinuousLinearMap.id ℝ _ := by
      have h₁ := fderiv_comp a (hfa.symm ▸ hrd) hfsm
      rw [hid, fderiv_id, hfa] at h₁
      exact h₁.symm
    refine ⟨fderiv ℝ (facetCoordinates i t) a u, ?_⟩
    have hvd : DifferentiableAt ℝ (sectionValue (τ i)) a :=
      (ht i).differentiableAt_value (isOpen_transverseDomain (τ i) r) hr
    rw [hev'.fderiv_eq, fderiv_comp y hvd hrd]
    change fderiv ℝ (sectionValue (τ i)) a
      (((fderiv ℝ (retractionCoordinates i) y).comp (fderiv ℝ (facetCoordinates i t) a)) u) = w
    rw [hcomp]
    exact hu

theorem IsCollared.mono {τ : C(Simplex m, ThomSpace q k Y)} {δ δ' : ℝ} (h : IsCollared τ δ)
    (hδ : δ' ≤ δ) : IsCollared τ δ' :=
  fun i x z hx => h i x z (hx.trans hδ)

theorem IsTransverseOn.mono {τ : C(Simplex m, ThomSpace q k Y)} {U V : Set (Fin m → ℝ)}
    (h : IsTransverseOn τ U) (hV : V ⊆ U) : IsTransverseOn τ V :=
  ⟨h.contDiffOn_projection.mono hV, h.contDiffOn_vector.mono hV,
    fun y hy => h.regular y (hV hy)⟩

theorem exists_isGoodSimplex_point (τ : C(Simplex 0, ThomSpace q k Y)) :
    ∃ g : C(Simplex 0, ThomSpace q k Y), IsGoodSimplex g ∧ τ.Homotopic g := by
  have hc : IsCollared τ (1 / 2) := by
    intro i x z hx
    have h := x.2.2
    rw [Fin.sum_univ_one] at h
    change x.1 0 = 1 at h
    rw [Fin.fin_one_eq_zero i, h] at hx
    norm_num at hx
  have he : {y : Fin 0 → ℝ | ∃ i, barycentric y i < 1 / 2} = ∅ := by
    refine eq_empty_of_forall_notMem fun y ⟨i, hi⟩ => ?_
    have h := sum_barycentric y
    rw [Fin.sum_univ_one] at h
    rw [Fin.fin_one_eq_zero i, h] at hi
    norm_num at hi
  obtain ⟨g, hσ, H⟩ := exists_isGoodSimplex_of_collared τ (r := 1) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) hc one_pos (by
      rw [he, inter_empty]
      exact ⟨contDiffOn_empty, contDiffOn_empty, fun y hy => hy.elim⟩)
  exact ⟨g, hσ, H.homotopic⟩

theorem exists_isGoodSimplex_rel_boundary (τ : C(Simplex (m + 1), ThomSpace q k Y))
    (h : ∀ i, IsGoodSimplex (τ.comp (facet i))) :
    ∃ g : C(Simplex (m + 1), ThomSpace q k Y), IsGoodSimplex g ∧
      τ.HomotopicRel g (SimplexBoundary.boundary (m + 1)) := by
  choose δ hδ hδ1 hc using fun i => (h i).1
  choose r hr hr1 ht using fun i => (h i).2
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ δ Finset.univ_nonempty
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  obtain ⟨g₀, ε, hε, hε1, -, hcol, H₀, hret⟩ := exists_collaring τ (hδ i₀) (hδ1 i₀)
    fun i => (hc i).mono (hi₀ i (Finset.mem_univ i))
  have htr : IsTransverseOn g₀ (transverseDomain g₀ (r i₁) ∩ {y | ∃ i, barycentric y i < ε}) :=
    isTransverseOn_of_retract (τ := fun i => τ.comp (facet i)) hε1
      (fun i => (ht i).mono fun y hy => ⟨hy.1, show ThomSpace.height
        (simplexCoordinateMap (τ.comp (facet i)) y) < r i from
          lt_of_lt_of_le (show _ < r i₁ from hy.2) (hi₁ i (Finset.mem_univ i))⟩) hret
  obtain ⟨g, hσ, H₁⟩ := exists_isGoodSimplex_of_collared g₀ hε hε1 hcol (hr i₁) htr
  refine ⟨g, hσ, H₀.trans ?_⟩
  obtain ⟨H⟩ := H₁
  exact ⟨{ H with
    prop' := fun s x hx => H.prop' s x (by
      obtain ⟨i, hi⟩ := hx
      exact ⟨i, (show x.1 i = 0 from hi).trans_le (by positivity)⟩) }⟩

end Novikov
