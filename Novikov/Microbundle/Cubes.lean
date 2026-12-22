module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

noncomputable section

open Set Topology Filter Metric

namespace Novikov.Cubes

variable {N : ℕ}

def cube (k : ℕ) (m : Fin N → ℤ) : Set (Fin N → ℝ) :=
  {y | ∀ i, (m i : ℝ) ≤ 2 ^ k * y i ∧ 2 ^ k * y i ≤ m i + 1}

def Good (V : Set (Fin N → ℝ)) (k : ℕ) (m : Fin N → ℤ) : Prop :=
  ∀ y : Fin N → ℝ, (∀ i, (m i : ℝ) - 1 ≤ 2 ^ k * y i ∧ 2 ^ k * y i ≤ m i + 2) → y ∈ V

def Whitney (V : Set (Fin N → ℝ)) (k : ℕ) (m : Fin N → ℤ) : Prop :=
  Good V k m ∧ (k = 0 ∨ ¬ Good V (k - 1) fun i => m i / 2)

def floorAt (k : ℕ) (x : Fin N → ℝ) : Fin N → ℤ := fun i => ⌊(2 : ℝ) ^ k * x i⌋

theorem mem_cube_floorAt (k : ℕ) (x : Fin N → ℝ) : x ∈ cube k (floorAt k x) := fun _ =>
  ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩

theorem cube_subset_of_good {V : Set (Fin N → ℝ)} {k : ℕ} {m : Fin N → ℤ} (h : Good V k m) :
    cube k m ⊆ V := fun y hy => h y fun i =>
  ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩

theorem good_child {V : Set (Fin N → ℝ)} {k : ℕ} {m : Fin N → ℤ}
    (h : Good V k fun i => m i / 2) : Good V (k + 1) m := by
  intro y hy
  refine h y fun i => ?_
  have h₁ : (2 : ℝ) * ((m i / 2 : ℤ) : ℝ) ≤ m i := by
    exact_mod_cast (by omega : 2 * (m i / 2) ≤ m i)
  have h₂ : (m i : ℝ) ≤ 2 * ((m i / 2 : ℤ) : ℝ) + 1 := by
    exact_mod_cast (by omega : m i ≤ 2 * (m i / 2) + 1)
  have e : (2 : ℝ) ^ (k + 1) * y i = 2 * (2 ^ k * y i) := by rw [pow_succ]; ring
  have := hy i
  rw [e] at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem good_descendant {V : Set (Fin N → ℝ)} {k : ℕ} (d : ℕ) :
    ∀ m : Fin N → ℤ, Good V k (fun i => m i / 2 ^ d) → Good V (k + d) m := by
  induction d with
  | zero => intro m h; simpa using h
  | succ d ih =>
    intro m h
    refine good_child (ih _ ?_)
    have e : (fun i => m i / 2 / 2 ^ d) = fun i => m i / 2 ^ (d + 1) := by
      funext i
      rw [Int.ediv_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 2), pow_succ']
    rwa [e]

theorem ancestor_bounds (m : ℤ) (d : ℕ) :
    m / 2 ^ d * 2 ^ d ≤ m ∧ m + 1 ≤ (m / 2 ^ d + 1) * 2 ^ d := by
  have h0 : (0 : ℤ) < 2 ^ d := by positivity
  refine ⟨Int.ediv_mul_le _ h0.ne', ?_⟩
  have := Int.lt_ediv_add_one_mul_self m h0
  omega

theorem whitney_eq_of_mem_interior {V : Set (Fin N → ℝ)} {k k' : ℕ} {m m' : Fin N → ℤ}
    (h : Whitney V k m) (h' : Whitney V k' m') (hk : k ≤ k') {z : Fin N → ℝ} (hz : z ∈ cube k m)
    (hz' : ∀ i, (m' i : ℝ) < 2 ^ k' * z i ∧ 2 ^ k' * z i < m' i + 1) : k = k' ∧ m = m' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hm : m = fun i => m' i / 2 ^ d := by
    funext i
    have ha := ancestor_bounds (m' i) d
    set a := m' i / 2 ^ d
    have h2 : (0 : ℝ) < 2 ^ d := by positivity
    have e : (2 : ℝ) ^ (k + d) * z i = 2 ^ k * z i * 2 ^ d := by rw [pow_add]; ring
    have h₁ : (a : ℝ) * 2 ^ d ≤ m' i := by exact_mod_cast ha.1
    have h₂ : (m' i : ℝ) + 1 ≤ (a + 1) * 2 ^ d := by exact_mod_cast ha.2
    have h₃ := hz' i
    rw [e] at h₃
    have h₄ : (a : ℝ) < 2 ^ k * z i :=
      lt_of_mul_lt_mul_right (lt_of_le_of_lt h₁ h₃.1) h2.le
    have h₅ : 2 ^ k * z i < (a : ℝ) + 1 :=
      lt_of_mul_lt_mul_right (lt_of_lt_of_le h₃.2 h₂) h2.le
    have h₆ : m i < a + 1 := by exact_mod_cast lt_of_le_of_lt (hz i).1 h₅
    have h₇ : a < m i + 1 := by exact_mod_cast lt_of_lt_of_le h₄ (hz i).2
    omega
  have hd : d = 0 := by
    by_contra hd
    obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
    rcases h'.2 with h0 | h0
    · omega
    refine h0 ?_
    rw [show k + (e + 1) - 1 = k + e by omega]
    refine good_descendant e _ ?_
    have eq : (fun i => m' i / 2 / 2 ^ e) = m := by
      rw [hm]
      funext i
      change m' i / 2 / 2 ^ e = m' i / 2 ^ (e + 1)
      rw [Int.ediv_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 2), pow_succ']
    rw [eq]; exact h.1
  subst hd
  refine ⟨rfl, ?_⟩
  rw [hm]; simp

theorem exists_whitney {V : Set (Fin N → ℝ)} (hV : IsOpen V) {x : Fin N → ℝ} (hx : x ∈ V) :
    ∃ k, Whitney V k (floorAt k x) := by
  classical
  have hex : ∃ k, Good V k (floorAt k x) := by
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hV x hx
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 3 by positivity)
      (show (2 : ℝ)⁻¹ < 1 by norm_num)
    refine ⟨k, fun y hy => hb (mem_ball.mpr ((dist_pi_lt_iff hδ).mpr fun i => ?_))⟩
    have h2 : (0 : ℝ) < 2 ^ k := by positivity
    have hf := mem_cube_floorAt k x i
    have hyi := hy i
    have h : |2 ^ k * y i - 2 ^ k * x i| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [hf.1, hf.2, hyi.1, hyi.2]
    rw [← mul_sub, abs_mul, abs_of_pos h2] at h
    have h' : (1 : ℝ) < δ / 3 * 2 ^ k := by
      have := mul_lt_mul_of_pos_right hk h2
      rwa [← mul_pow, inv_mul_cancel₀ (two_ne_zero), one_pow] at this
    rw [Real.dist_eq]
    refine lt_of_mul_lt_mul_left (a := (2 : ℝ) ^ k) ?_ h2.le
    linarith [mul_comm δ ((2 : ℝ) ^ k)]
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · exact Or.inl h
  refine Or.inr fun hg => Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega) ?_
  have e : (fun i => floorAt (Nat.find hex) x i / 2) = floorAt (Nat.find hex - 1) x := by
    funext i
    have hs : (2 : ℝ) ^ (Nat.find hex) * x i = 2 * (2 ^ (Nat.find hex - 1) * x i) := by
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel h]
    change ⌊(2 : ℝ) ^ (Nat.find hex) * x i⌋ / 2 = ⌊(2 : ℝ) ^ (Nat.find hex - 1) * x i⌋
    rw [hs]
    set a := (2 : ℝ) ^ (Nat.find hex - 1) * x i
    have h₁ : 2 * ⌊a⌋ ≤ ⌊2 * a⌋ := Int.le_floor.mpr (by
      push_cast; linarith [Int.floor_le a])
    have h₂ : ⌊2 * a⌋ < 2 * ⌊a⌋ + 2 := Int.floor_lt.mpr (by
      push_cast; linarith [Int.lt_floor_add_one a])
    omega
  rwa [e] at hg

theorem exists_level_bound {V : Set (Fin N → ℝ)} (hV : IsOpen V) {x : Fin N → ℝ} (hx : x ∈ V) :
    ∃ (δ : ℝ) (K : ℕ), 0 < δ ∧ ball x δ ⊆ V ∧
      ∀ y ∈ ball x δ, ∀ k m, Whitney V k m → y ∈ cube k m → k ≤ K := by
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hV x hx
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 8 by positivity)
    (show (2 : ℝ)⁻¹ < 1 by norm_num)
  refine ⟨δ / 4, K, by positivity, (ball_subset_ball (by linarith)).trans hb,
    fun y hy k m h hym => ?_⟩
  by_contra hk
  rw [not_le] at hk
  rcases h.2 with h0 | h0
  · omega
  refine h0 fun z hz => hb (mem_ball.mpr ((dist_pi_lt_iff hδ).mpr fun i => ?_))
  have h2 : (0 : ℝ) < 2 ^ (k - 1) := by positivity
  have hs : (2 : ℝ) ^ k * y i = 2 * (2 ^ (k - 1) * y i) := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ k by omega), pow_succ]
    ring
  have h₁ : (2 : ℝ) * ((m i / 2 : ℤ) : ℝ) ≤ m i := by
    exact_mod_cast (by omega : 2 * (m i / 2) ≤ m i)
  have h₂ : (m i : ℝ) ≤ 2 * ((m i / 2 : ℤ) : ℝ) + 1 := by
    exact_mod_cast (by omega : m i ≤ 2 * (m i / 2) + 1)
  have hyi := hym i
  rw [hs] at hyi
  have hzi := hz i
  have h : |2 ^ (k - 1) * z i - 2 ^ (k - 1) * y i| ≤ 3 := by
    rw [abs_le]; constructor <;> linarith [hzi.1, hzi.2, hyi.1, hyi.2]
  rw [← mul_sub, abs_mul, abs_of_pos h2] at h
  have h' : (1 : ℝ) < δ / 8 * 2 ^ (k - 1) := by
    have h3 : (2 : ℝ)⁻¹ ^ (k - 1) < δ / 8 := lt_of_le_of_lt
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hK
    have := mul_lt_mul_of_pos_right h3 h2
    rwa [← mul_pow, inv_mul_cancel₀ (two_ne_zero), one_pow] at this
  have hzy : |z i - y i| < 3 * δ / 8 := by
    refine lt_of_mul_lt_mul_left (a := (2 : ℝ) ^ (k - 1)) ?_ h2.le
    linarith [mul_comm δ ((2 : ℝ) ^ (k - 1))]
  have hyx : |y i - x i| < δ / 4 := by
    have := (dist_le_pi_dist y x i).trans_lt (mem_ball.mp hy)
    rwa [Real.dist_eq] at this
  rw [Real.dist_eq]
  have := abs_sub_le (z i) (y i) (x i)
  linarith

def levelSet (V : Set (Fin N → ℝ)) (x : Fin N → ℝ) : Set ℕ :=
  {k | ∃ m, Whitney V k m ∧ x ∈ cube k m}

def level (V : Set (Fin N → ℝ)) (x : Fin N → ℝ) : ℕ := sSup (levelSet V x)

section Level

variable {V : Set (Fin N → ℝ)} (hV : IsOpen V)
include hV

theorem bddAbove_levelSet {x : Fin N → ℝ} (hx : x ∈ V) : BddAbove (levelSet V x) := by
  obtain ⟨δ, K, hδ, -, h⟩ := exists_level_bound hV hx
  exact ⟨K, fun k ⟨m, hm, hxm⟩ => h x (mem_ball_self hδ) k m hm hxm⟩

theorem level_mem {x : Fin N → ℝ} (hx : x ∈ V) : level V x ∈ levelSet V x := by
  obtain ⟨k, hk⟩ := exists_whitney hV hx
  have hne : (levelSet V x).Nonempty := ⟨k, _, hk, mem_cube_floorAt k x⟩
  exact Nat.sSup_mem hne (bddAbove_levelSet hV hx)

theorem le_level {x : Fin N → ℝ} (hx : x ∈ V) {k : ℕ} {m : Fin N → ℤ} (h : Whitney V k m)
    (hxm : x ∈ cube k m) : k ≤ level V x :=
  le_csSup (bddAbove_levelSet hV hx) ⟨m, h, hxm⟩

end Level

@[ext]
structure Cell (N : ℕ) where
  level : ℕ
  corner : Fin N → ℤ
  free : Finset (Fin N)

def Cell.carrier (c : Cell N) : Set (Fin N → ℝ) :=
  {y | (∀ i ∈ c.free, (c.corner i : ℝ) ≤ 2 ^ c.level * y i ∧
      2 ^ c.level * y i ≤ c.corner i + 1) ∧
    ∀ i ∉ c.free, 2 ^ c.level * y i = c.corner i}

def Cell.interior (c : Cell N) : Set (Fin N → ℝ) :=
  {y | (∀ i ∈ c.free, (c.corner i : ℝ) < 2 ^ c.level * y i ∧
      2 ^ c.level * y i < c.corner i + 1) ∧
    ∀ i ∉ c.free, 2 ^ c.level * y i = c.corner i}

theorem Cell.interior_subset_carrier (c : Cell N) : c.interior ⊆ c.carrier := fun _ h =>
  ⟨fun i hi => ⟨(h.1 i hi).1.le, (h.1 i hi).2.le⟩, h.2⟩

open Classical in
def cellOf (V : Set (Fin N → ℝ)) (x : Fin N → ℝ) : Cell N :=
  ⟨level V x, floorAt (level V x) x,
    Finset.univ.filter fun i => Int.fract ((2 : ℝ) ^ level V x * x i) ≠ 0⟩

theorem mem_free_cellOf {V : Set (Fin N → ℝ)} {x : Fin N → ℝ} {i : Fin N} :
    i ∈ (cellOf V x).free ↔ Int.fract ((2 : ℝ) ^ level V x * x i) ≠ 0 := by
  simp [cellOf]

theorem eq_floor_of_notMem_free {V : Set (Fin N → ℝ)} {x : Fin N → ℝ} {i : Fin N}
    (h : i ∉ (cellOf V x).free) :
    (2 : ℝ) ^ level V x * x i = floorAt (level V x) x i := by
  rw [mem_free_cellOf, not_not] at h
  exact sub_eq_zero.mp h

theorem mem_interior_cellOf (V : Set (Fin N → ℝ)) (x : Fin N → ℝ) :
    x ∈ (cellOf V x).interior := by
  refine ⟨fun i hi => ?_, fun i hi => eq_floor_of_notMem_free hi⟩
  rw [mem_free_cellOf] at hi
  have h₁ : (0 : ℝ) < Int.fract ((2 : ℝ) ^ level V x * x i) :=
    lt_of_le_of_ne (Int.fract_nonneg _) hi.symm
  refine ⟨?_, Int.lt_floor_add_one _⟩
  exact sub_pos.mp h₁

section Cells

variable {V : Set (Fin N → ℝ)} (hV : IsOpen V)
include hV

omit hV in
theorem carrier_cellOf_subset_cube {x : Fin N → ℝ} {k : ℕ} {m : Fin N → ℤ}
    (hk : k = level V x) (hxm : x ∈ cube k m) : (cellOf V x).carrier ⊆ cube k m := by
  subst hk
  intro y hy i
  have hxi := hxm i
  by_cases hi : i ∈ (cellOf V x).free
  · have h := (mem_interior_cellOf V x).1 i hi
    change (floorAt (level V x) x i : ℝ) < 2 ^ level V x * x i ∧
      2 ^ level V x * x i < floorAt (level V x) x i + 1 at h
    have e : m i = floorAt (level V x) x i := by
      have h₁ : m i < floorAt (level V x) x i + 1 := by
        exact_mod_cast lt_of_le_of_lt hxi.1 h.2
      have h₂ : floorAt (level V x) x i < m i + 1 := by
        exact_mod_cast lt_of_lt_of_le h.1 hxi.2
      omega
    have := hy.1 i hi
    change (floorAt (level V x) x i : ℝ) ≤ 2 ^ level V x * y i ∧
      2 ^ level V x * y i ≤ floorAt (level V x) x i + 1 at this
    rwa [e]
  · have h₁ := eq_floor_of_notMem_free hi
    have h₂ := hy.2 i hi
    change 2 ^ level V x * y i = floorAt (level V x) x i at h₂
    rw [h₂, ← h₁]; exact hxi

theorem cellOf_eq_of_mem_interior {x y : Fin N → ℝ} (hx : x ∈ V)
    (hy : y ∈ (cellOf V x).interior) : y ∈ V ∧ cellOf V y = cellOf V x := by
  obtain ⟨m, hm, hxm⟩ := level_mem hV hx
  have hyQ : y ∈ cube (level V x) m :=
    carrier_cellOf_subset_cube rfl hxm ((cellOf V x).interior_subset_carrier hy)
  have hyV : y ∈ V := cube_subset_of_good hm.1 hyQ
  have hle : level V x ≤ level V y := le_level hV hyV hm hyQ
  have hge : level V y ≤ level V x := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨m', hm', hym'⟩ := level_mem hV hyV
    set L := level V x with hL
    set k' := level V y with hk'
    let c : Fin N → ℝ := fun i => (m' i + 1 / 2) / 2 ^ k'
    let w : Fin N → ℝ := c - y
    have hz : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ i,
        (m' i : ℝ) < 2 ^ k' * (y + ε • w) i ∧ 2 ^ k' * (y + ε • w) i < m' i + 1 := by
      intro ε h0 h1 i
      have h2 : (0 : ℝ) < 2 ^ k' := by positivity
      have e : (2 : ℝ) ^ k' * (y + ε • w) i =
          (1 - ε) * (2 ^ k' * y i) + ε * (m' i + 1 / 2) := by
        simp only [w, c, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        field_simp
        ring
      have hyi := hym' i
      rw [e]
      have a₁ := mul_le_mul_of_nonneg_left hyi.1 (sub_nonneg.mpr h1)
      have a₂ := mul_le_mul_of_nonneg_left hyi.2 (sub_nonneg.mpr h1)
      exact ⟨by linarith, by linarith⟩
    have hcont : ∀ v : Fin N → ℝ, Tendsto (fun ε : ℝ => v + ε • w) (𝓝[>] 0) (𝓝 v) := by
      intro v
      have h : Tendsto (fun ε : ℝ => v + ε • w) (𝓝 0) (𝓝 (v + (0 : ℝ) • w)) :=
        (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
      rw [zero_smul, add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    obtain ⟨δ, K, hδ, hbV, hbK⟩ := exists_level_bound hV hx
    have hfin : {q : ℕ × (Fin N → ℤ) | q.1 ≤ K ∧ Whitney V q.1 q.2 ∧
        (cube q.1 q.2 ∩ ball x δ).Nonempty}.Finite := by
      have hb : ∀ q : ℕ, q ≤ K → {a : Fin N → ℤ | (cube q a ∩ ball x δ).Nonempty}.Finite := by
        intro q _
        refine Set.Finite.subset (Set.Finite.pi (t := fun i =>
          Icc (⌊(2 : ℝ) ^ q * (x i - δ)⌋ - 1) (⌈(2 : ℝ) ^ q * (x i + δ)⌉))
          fun i => finite_Icc _ _) ?_
        rintro a ⟨z, hz, hzb⟩ i -
        have h2 : (0 : ℝ) < 2 ^ q := by positivity
        have hzi : |z i - x i| < δ := by
          have := (dist_le_pi_dist z x i).trans_lt (mem_ball.mp hzb)
          rwa [Real.dist_eq] at this
        rw [abs_lt] at hzi
        have b₁ := mul_lt_mul_of_pos_left
          (show x i - δ < z i by linarith [hzi.1]) h2
        have b₂ := mul_lt_mul_of_pos_left
          (show z i < x i + δ by linarith [hzi.2]) h2
        have c₁ := Int.floor_le ((2 : ℝ) ^ q * (x i - δ))
        have c₂ := Int.le_ceil ((2 : ℝ) ^ q * (x i + δ))
        have d₁ : (⌊(2 : ℝ) ^ q * (x i - δ)⌋ : ℝ) < a i + 1 := by
          linarith [(hz i).2]
        have d₂ : (a i : ℝ) < ⌈(2 : ℝ) ^ q * (x i + δ)⌉ := by
          linarith [(hz i).1]
        have e₁ : ⌊(2 : ℝ) ^ q * (x i - δ)⌋ < a i + 1 := by exact_mod_cast d₁
        have e₂ : a i < ⌈(2 : ℝ) ^ q * (x i + δ)⌉ := by exact_mod_cast d₂
        exact ⟨by omega, e₂.le⟩
      refine Set.Finite.subset (Set.Finite.biUnion (finite_Iic K) fun q hq =>
        (hb q hq).image fun a => (q, a)) ?_
      rintro ⟨q, a⟩ ⟨h1, -, h3⟩
      exact mem_iUnion₂.mpr ⟨q, h1, a, h3, rfl⟩
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ q ∈ {q : ℕ × (Fin N → ℤ) | q.1 ≤ K ∧ Whitney V q.1 q.2 ∧
        (cube q.1 q.2 ∩ ball x δ).Nonempty}, x + ε • w ∈ cube q.1 q.2 := by
      filter_upwards [(hcont x).eventually (ball_mem_nhds x hδ)] with ε hε
      have hxV := hbV hε
      obtain ⟨m₂, hm₂, hxm₂⟩ := level_mem hV hxV
      exact ⟨(_, m₂), ⟨hbK _ hε _ _ hm₂ hxm₂, hm₂, _, hxm₂, hε⟩, hxm₂⟩
    have hfreq : ∃ q ∈ {q : ℕ × (Fin N → ℤ) | q.1 ≤ K ∧ Whitney V q.1 q.2 ∧
        (cube q.1 q.2 ∩ ball x δ).Nonempty}, ∃ᶠ ε : ℝ in 𝓝[>] 0, x + ε • w ∈ cube q.1 q.2 := by
      by_contra hc
      push Not at hc
      have := (hfin.eventually_all (p := fun q ε => x + ε • w ∉ cube q.1 q.2)).mpr
        fun q hq => hc q hq
      obtain ⟨ε, h₁, h₂⟩ := (hev.and this).exists
      obtain ⟨q, hq, hqm⟩ := h₁
      exact h₂ q hq hqm
    obtain ⟨⟨j, a⟩, ⟨-, hW, -⟩, hf⟩ := hfreq
    have hclosed : IsClosed (cube j a) := by
      have e : cube j a = ⋂ i, {y : Fin N → ℝ | (a i : ℝ) ≤ 2 ^ j * y i} ∩
          {y | 2 ^ j * y i ≤ a i + 1} := by
        ext y; simp [cube]
      rw [e]
      exact isClosed_iInter fun i =>
        (isClosed_le continuous_const (continuous_const.mul (continuous_apply i))).inter
          (isClosed_le (continuous_const.mul (continuous_apply i)) continuous_const)
    have hxa : x ∈ cube j a := hclosed.mem_of_frequently_of_tendsto hf (hcont x)
    by_cases hjL : j ≤ L
    swap
    · exact hjL (le_level hV hx hW hxa)
    have h2j : (0 : ℝ) < 2 ^ j := by positivity
    have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, x + ε • w ∈ cube j a → y + ε • w ∈ cube j a := by
      have hnear : ∀ i ∈ (cellOf V x).free, ∀ᶠ ε : ℝ in 𝓝[>] 0,
          (a i : ℝ) ≤ 2 ^ j * (y + ε • w) i ∧ 2 ^ j * (y + ε • w) i ≤ a i + 1 := by
        intro i hi
        have hxi := (mem_interior_cellOf V x).1 i hi
        have hyi := hy.1 i hi
        change (floorAt L x i : ℝ) < 2 ^ L * x i ∧ 2 ^ L * x i < floorAt L x i + 1 at hxi
        change (floorAt L x i : ℝ) < 2 ^ L * y i ∧ 2 ^ L * y i < floorAt L x i + 1 at hyi
        set b := floorAt L x i
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjL
        have h2d : (0 : ℝ) < 2 ^ d := by positivity
        have hsplit : ∀ t : ℝ, (2 : ℝ) ^ L * t = 2 ^ j * t * 2 ^ d := fun t => by
          rw [hd, pow_add]; ring
        rw [hsplit] at hxi hyi
        have hax := hxa i
        have k₁ : (a : Fin N → ℤ) i * 2 ^ d ≤ b := by
          have h : (a i : ℝ) * 2 ^ d < b + 1 :=
            lt_of_le_of_lt (mul_le_mul_of_nonneg_right hax.1 h2d.le) hxi.2
          have : a i * 2 ^ d < b + 1 := by exact_mod_cast h
          omega
        have k₂ : b + 1 ≤ (a i + 1) * 2 ^ d := by
          have h : (b : ℝ) < (a i + 1) * 2 ^ d :=
            lt_of_lt_of_le hxi.1 (mul_le_mul_of_nonneg_right hax.2 h2d.le)
          have : b < (a i + 1) * 2 ^ d := by exact_mod_cast h
          omega
        have r₁ : (a i : ℝ) * 2 ^ d ≤ b := by exact_mod_cast k₁
        have r₂ : (b : ℝ) + 1 ≤ (a i + 1) * 2 ^ d := by exact_mod_cast k₂
        have s₁ : (a i : ℝ) < 2 ^ j * y i :=
          lt_of_mul_lt_mul_right (lt_of_le_of_lt r₁ hyi.1) h2d.le
        have s₂ : 2 ^ j * y i < (a i : ℝ) + 1 :=
          lt_of_mul_lt_mul_right (lt_of_lt_of_le hyi.2 r₂) h2d.le
        have hc : Tendsto (fun ε : ℝ => 2 ^ j * (y + ε • w) i) (𝓝[>] 0) (𝓝 (2 ^ j * y i)) :=
          ((continuous_const.mul (continuous_apply i)).tendsto y).comp (hcont y)
        filter_upwards [hc.eventually (isOpen_Ioo.mem_nhds ⟨s₁, s₂⟩)] with ε hε
        exact ⟨hε.1.le, hε.2.le⟩
      have := (cellOf V x).free.finite_toSet.eventually_all.mpr hnear
      filter_upwards [this] with ε hε hx' i
      by_cases hi : i ∈ (cellOf V x).free
      · exact hε i hi
      have e : y i = x i := by
        have h₁ := eq_floor_of_notMem_free hi
        have h₂ := hy.2 i hi
        change 2 ^ L * y i = floorAt L x i at h₂
        rw [← h₁] at h₂
        exact mul_left_cancel₀ (by positivity) h₂
      have : (y + ε • w) i = (x + ε • w) i := by simp [e]
      rw [this]; exact hx' i
    have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ≤ 1 :=
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one)
    obtain ⟨ε, hxε, hsm, hε1, hε0⟩ :=
      (hf.and_eventually (hsmall.and (h1.and self_mem_nhdsWithin))).exists
    have := whitney_eq_of_mem_interior hW hm' (hjL.trans hlt.le) (hsm hxε) (hz ε hε0 hε1)
    omega
  have hlev : level V y = level V x := le_antisymm hge hle
  refine ⟨hyV, ?_⟩
  have hfloor : floorAt (level V x) y = floorAt (level V x) x := by
    funext i
    by_cases hi : i ∈ (cellOf V x).free
    · have h := hy.1 i hi
      exact Int.floor_eq_iff.mpr ⟨h.1.le, h.2⟩
    · have h := hy.2 i hi
      change 2 ^ level V x * y i = floorAt (level V x) x i at h
      change ⌊(2 : ℝ) ^ level V x * y i⌋ = _
      rw [h, Int.floor_intCast]
  refine Cell.ext hlev ?_ ?_
  · change floorAt (level V y) y = floorAt (level V x) x
    rw [hlev, hfloor]
  · ext i
    rw [mem_free_cellOf, mem_free_cellOf, hlev]
    by_cases hi : i ∈ (cellOf V x).free
    · have h := hy.1 i hi
      change (floorAt (level V x) x i : ℝ) < 2 ^ level V x * y i ∧
        2 ^ level V x * y i < floorAt (level V x) x i + 1 at h
      have hfy : ⌊(2 : ℝ) ^ level V x * y i⌋ = floorAt (level V x) x i := congrFun hfloor i
      have h₁ : Int.fract ((2 : ℝ) ^ level V x * y i) ≠ 0 := by
        rw [Int.fract, hfy]; exact (sub_pos.mpr h.1).ne'
      exact iff_of_true h₁ (mem_free_cellOf.mp hi)
    · have h := hy.2 i hi
      change 2 ^ level V x * y i = floorAt (level V x) x i at h
      have h₁ : Int.fract ((2 : ℝ) ^ level V x * y i) = 0 := by rw [h, Int.fract_intCast]
      have h₂ : Int.fract ((2 : ℝ) ^ level V x * x i) = 0 := by
        rw [eq_floor_of_notMem_free hi, Int.fract_intCast]
      rw [h₁, h₂]

theorem cellOf_of_mem_carrier {x y : Fin N → ℝ} (hx : x ∈ V) (hy : y ∈ (cellOf V x).carrier) :
    y ∈ V ∧ (cellOf V y).carrier ⊆ (cellOf V x).carrier ∧
      (cellOf V y).free ⊆ (cellOf V x).free ∧
      (y ∉ (cellOf V x).interior → (cellOf V y).free.card < (cellOf V x).free.card) := by
  obtain ⟨m, hm, hxm⟩ := level_mem hV hx
  have hyQ : y ∈ cube (level V x) m := carrier_cellOf_subset_cube rfl hxm hy
  have hyV : y ∈ V := cube_subset_of_good hm.1 hyQ
  have hle : level V x ≤ level V y := le_level hV hyV hm hyQ
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  have h2d : (0 : ℝ) < 2 ^ d := by positivity
  have hsplit : ∀ t : ℝ, (2 : ℝ) ^ level V y * t = 2 ^ level V x * t * 2 ^ d := fun t => by
    rw [hd, pow_add]; ring
  have hint : ∀ i, ∀ a : ℤ, (2 : ℝ) ^ level V x * y i = a →
      Int.fract ((2 : ℝ) ^ level V y * y i) = 0 := by
    intro i a h
    have e : (2 : ℝ) ^ level V y * y i = ((a * 2 ^ d : ℤ) : ℝ) := by
      rw [hsplit, h]; push_cast; ring
    rw [e, Int.fract_intCast]
  have hfree : (cellOf V y).free ⊆ (cellOf V x).free := by
    intro i hi
    by_contra hn
    exact mem_free_cellOf.mp hi (hint i _ (hy.2 i hn))
  refine ⟨hyV, fun z hz => ?_, hfree, fun hyi => ?_⟩
  swap
  · refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset hfree).mpr ?_)
    by_contra hc
    push Not at hc
    refine hyi ⟨fun i hi => ?_, hy.2⟩
    have h := hy.1 i hi
    have hne : ∀ a : ℤ, (2 : ℝ) ^ level V x * y i ≠ a := fun a ha =>
      mem_free_cellOf.mp (hc i hi) (hint i a ha)
    refine ⟨lt_of_le_of_ne h.1 fun e => hne _ e.symm, lt_of_le_of_ne h.2 fun e => ?_⟩
    exact hne ((cellOf V x).corner i + 1) (by push_cast; exact e)
  change (∀ i ∈ (cellOf V x).free, ((cellOf V x).corner i : ℝ) ≤ 2 ^ level V x * z i ∧
      2 ^ level V x * z i ≤ (cellOf V x).corner i + 1) ∧
    ∀ i ∉ (cellOf V x).free, 2 ^ level V x * z i = (cellOf V x).corner i
  have hzy : ∀ i ∉ (cellOf V y).free, z i = y i := by
    intro i hi
    have h₁ := hz.2 i hi
    have h₂ := eq_floor_of_notMem_free hi
    change 2 ^ level V y * z i = floorAt (level V y) y i at h₁
    rw [← h₂] at h₁
    exact mul_left_cancel₀ (by positivity) h₁
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  swap
  · rw [hzy i fun h => hi (hfree h)]; exact hy.2 i hi
  by_cases hiy : i ∈ (cellOf V y).free
  swap
  · rw [hzy i hiy]; exact hy.1 i hi
  have h := hy.1 i hi
  set b := (cellOf V x).corner i
  have hzi := hz.1 i hiy
  change (floorAt (level V y) y i : ℝ) ≤ 2 ^ level V y * z i ∧
    2 ^ level V y * z i ≤ floorAt (level V y) y i + 1 at hzi
  have hyi := (mem_interior_cellOf V y).1 i hiy
  change (floorAt (level V y) y i : ℝ) < 2 ^ level V y * y i ∧
    2 ^ level V y * y i < floorAt (level V y) y i + 1 at hyi
  set a := floorAt (level V y) y i
  rw [hsplit] at hyi hzi
  have k₁ : b * 2 ^ d ≤ a := by
    have h' : (b : ℝ) * 2 ^ d < a + 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right h.1 h2d.le) hyi.2
    have : b * 2 ^ d < a + 1 := by exact_mod_cast h'
    omega
  have k₂ : a + 1 ≤ (b + 1) * 2 ^ d := by
    have h' : (a : ℝ) < (b + 1) * 2 ^ d :=
      lt_of_lt_of_le hyi.1 (mul_le_mul_of_nonneg_right h.2 h2d.le)
    have : a < (b + 1) * 2 ^ d := by exact_mod_cast h'
    omega
  have r₁ : (b : ℝ) * 2 ^ d ≤ a := by exact_mod_cast k₁
  have r₂ : (a : ℝ) + 1 ≤ (b + 1) * 2 ^ d := by exact_mod_cast k₂
  exact ⟨le_of_mul_le_mul_right (r₁.trans hzi.1) h2d,
    le_of_mul_le_mul_right (hzi.2.trans r₂) h2d⟩

end Cells

end Novikov.Cubes
