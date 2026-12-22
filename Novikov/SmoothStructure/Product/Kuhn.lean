module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Data.Int.Interval

@[expose] public section

open Set Function

namespace Novikov

def weights (k : ℕ) : Set (Fin k → ℝ) :=
  {w | (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1}

theorem isCompact_weights (k : ℕ) : IsCompact (weights k) := by
  have c : IsClosed (weights k) := by
    refine IsClosed.inter (s₁ := {w : Fin k → ℝ | ∀ j, 0 ≤ w j})
      (s₂ := {w | ∑ j, w j = 1}) ?_ (isClosed_eq (continuous_finsetSum _ fun j _ =>
        continuous_apply j) continuous_const)
    rw [show {w : Fin k → ℝ | ∀ j, 0 ≤ w j} = ⋂ j, {w | 0 ≤ w j} by
      ext
      simp]
    exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
  refine (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset c
    fun w hw j _ => ⟨hw.1 j, ?_⟩
  rw [← hw.2]
  exact Finset.single_le_sum (fun i _ => hw.1 i) (Finset.mem_univ j)

structure KuhnSimplex (m : ℕ) where
  dim : ℕ
  vertex : Fin (dim + 1) → Fin m → ℤ
  strictMono : StrictMono vertex
  near : ∀ i, vertex (Fin.last dim) i ≤ vertex 0 i + 1

namespace KuhnSimplex

variable {m : ℕ} (S T : KuhnSimplex m)

def point (δ : ℝ) (w : Fin (S.dim + 1) → ℝ) : Fin m → ℝ :=
  fun i => δ * ∑ j, w j * (S.vertex j i : ℝ)

def hull (δ : ℝ) : Set (Fin m → ℝ) :=
  S.point δ '' weights (S.dim + 1)

theorem continuous_point (δ : ℝ) : Continuous (S.point δ) := by
  refine continuous_pi fun i => continuous_const.mul (continuous_finsetSum _ fun j _ => ?_)
  exact (continuous_apply j).mul continuous_const

theorem isCompact_hull (δ : ℝ) : IsCompact (S.hull δ) :=
  (isCompact_weights _).image (S.continuous_point δ)

theorem vertex_zero_le (j : Fin (S.dim + 1)) (i : Fin m) : S.vertex 0 i ≤ S.vertex j i :=
  S.strictMono.monotone (Fin.zero_le _) i

theorem vertex_le (j : Fin (S.dim + 1)) (i : Fin m) : S.vertex j i ≤ S.vertex 0 i + 1 :=
  (S.strictMono.monotone (Fin.le_last _) i).trans (S.near i)

theorem point_sub_vertex {δ : ℝ} (hδ : 0 ≤ δ) {w : Fin (S.dim + 1) → ℝ}
    (hw : w ∈ weights (S.dim + 1)) (i : Fin m) :
    δ * S.vertex 0 i ≤ S.point δ w i ∧ S.point δ w i ≤ δ * (S.vertex 0 i + 1) := by
  have lo : (S.vertex 0 i : ℝ) ≤ ∑ j, w j * (S.vertex j i : ℝ) := by
    calc (S.vertex 0 i : ℝ) = ∑ j, w j * (S.vertex 0 i : ℝ) := by
          rw [← Finset.sum_mul, hw.2, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (by exact_mod_cast S.vertex_zero_le j i) (hw.1 j)
  have hi : ∑ j, w j * (S.vertex j i : ℝ) ≤ S.vertex 0 i + 1 := by
    calc ∑ j, w j * (S.vertex j i : ℝ) ≤ ∑ j, w j * ((S.vertex 0 i : ℝ) + 1) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (by exact_mod_cast S.vertex_le j i) (hw.1 j)
      _ = _ := by rw [← Finset.sum_mul, hw.2, one_mul]
  exact ⟨mul_le_mul_of_nonneg_left lo hδ, mul_le_mul_of_nonneg_left hi hδ⟩

theorem dist_le_of_mem_hull {δ : ℝ} (hδ : 0 ≤ δ) {x y : Fin m → ℝ} (hx : x ∈ S.hull δ)
    (hy : y ∈ S.hull δ) : dist x y ≤ δ := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  refine (dist_pi_le_iff hδ).2 fun i => ?_
  have h1 := S.point_sub_vertex hδ ha i
  have h2 := S.point_sub_vertex hδ hb i
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

def shape (z : Fin m → ℝ) : Set (Fin m → ℤ) :=
  insert (fun i => ⌊z i⌋) {v | ∃ t, 0 < t ∧ (∃ i, z i - ⌊z i⌋ = t) ∧
    v = fun i => ⌊z i⌋ + if t ≤ z i - ⌊z i⌋ then 1 else 0}

theorem range_vertex_eq_shape {w : Fin (S.dim + 1) → ℝ} (w0 : ∀ j, 0 < w j)
    (w1 : ∑ j, w j = 1) :
    range S.vertex = shape fun i => ∑ j, w j * (S.vertex j i : ℝ) := by
  classical
  set z : Fin m → ℝ := fun i => ∑ j, w j * (S.vertex j i : ℝ) with hz
  obtain ⟨A, hA⟩ : ∃ A : Fin (S.dim + 1) → Fin m → Prop,
      ∀ j i, A j i ↔ S.vertex j i = S.vertex 0 i + 1 :=
    ⟨fun j i => S.vertex j i = S.vertex 0 i + 1, fun _ _ => Iff.rfl⟩
  have val : ∀ j i, S.vertex j i = S.vertex 0 i + if A j i then 1 else 0 := by
    intro j i
    have h1 := S.vertex_zero_le j i
    have h2 := S.vertex_le j i
    by_cases h : A j i
    · rw [ite_eq_left h]
      exact (hA j i).1 h
    · rw [ite_eq_right h]
      have h' : S.vertex j i ≠ S.vertex 0 i + 1 := fun e => h ((hA j i).2 e)
      omega
  have mono : ∀ j k i, j ≤ k → A j i → A k i := by
    intro j k i h a
    have h1 : S.vertex j i ≤ S.vertex k i := S.strictMono.monotone h i
    have h2 := S.vertex_le k i
    have a' := (hA j i).1 a
    exact (hA k i).2 (by omega)
  have not0 : ∀ i, ¬A 0 i := fun i h => by
    have := (hA 0 i).1 h
    omega
  have new : ∀ j : Fin (S.dim + 1), j ≠ 0 → ∃ i, A j i ∧ ∀ k < j, ¬A k i := by
    intro j hj
    obtain ⟨p, rfl⟩ := Fin.eq_succ_of_ne_zero hj
    have lt := S.strictMono (Fin.castSucc_lt_succ (i := p))
    obtain ⟨-, i, hi⟩ := Pi.lt_def.1 lt
    have h1 := S.vertex_zero_le p.castSucc i
    have h2 := S.vertex_le p.succ i
    refine ⟨i, ?_, fun k hk a => ?_⟩
    · exact (hA p.succ i).2 (by omega)
    · have := (hA _ _).1 (mono k p.castSucc i (Fin.le_castSucc_iff.2 hk) a)
      omega
  set s : Fin m → ℝ := fun i => ∑ j, w j * (if A j i then 1 else 0) with hs
  have zs : ∀ i, z i = S.vertex 0 i + s i := by
    intro i
    change ∑ j, w j * (S.vertex j i : ℝ) = _
    have : ∀ j, w j * (S.vertex j i : ℝ)
        = w j * (S.vertex 0 i : ℝ) + w j * (if A j i then 1 else 0) := by
      intro j
      have e : (S.vertex j i : ℝ) = (S.vertex 0 i : ℝ) + if A j i then 1 else 0 := by
        refine (congrArg (fun q : ℤ => (q : ℝ)) (val j i)).trans ?_
        push_cast
        rfl
      rw [e, mul_add]
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib, ← Finset.sum_mul, w1,
      one_mul]
  have s0 : ∀ i, 0 ≤ s i := fun i => Finset.sum_nonneg fun j _ =>
    mul_nonneg (w0 j).le (by split_ifs <;> norm_num)
  have s1 : ∀ i, s i < 1 := by
    intro i
    rw [← w1]
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨0, Finset.mem_univ _, ?_⟩
    · exact mul_le_of_le_one_right (w0 j).le (by split_ifs <;> norm_num)
    · rw [ite_eq_right (not0 i), mul_zero]
      exact w0 0
  have fl : ∀ i, ⌊z i⌋ = S.vertex 0 i := by
    intro i
    rw [Int.floor_eq_iff, zs]
    exact ⟨by linarith [s0 i], by linarith [s1 i]⟩
  have fr : ∀ i, z i - ⌊z i⌋ = s i := by
    intro i
    rw [fl, zs]
    ring
  set tail : Fin (S.dim + 1) → ℝ := fun j => ∑ k ∈ Finset.Ici j, w k with htail
  have level : ∀ i j, A j i → (∀ k < j, ¬A k i) → s i = tail j := by
    intro i j a least
    change ∑ k, w k * (if A k i then 1 else 0) = ∑ k ∈ Finset.Ici j, w k
    have : ∀ k, w k * (if A k i then 1 else 0) = if k ∈ Finset.Ici j then w k else 0 := by
      intro k
      rcases lt_or_ge k j with h | h
      · rw [ite_eq_right (least k h), mul_zero, ite_eq_right (by simpa using h)]
      · rw [ite_eq_left (mono j k i h a), mul_one, ite_eq_left (by simpa using h)]
    rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_ite_mem, Finset.univ_inter]
  have anti : ∀ j k : Fin (S.dim + 1), j < k → tail k < tail j := by
    intro j k h
    refine Finset.sum_lt_sum_of_subset (i := j) (Finset.Ici_subset_Ici.2 h.le) (by simp)
      (by simpa using h) (w0 j) fun l _ _ => (w0 l).le
  have first : ∀ i j, A j i → ∃ k ≤ j, A k i ∧ ∀ l < k, ¬A l i := by
    intro i j a
    have ex : ∃ n, ∃ h : n < S.dim + 1, A ⟨n, h⟩ i := ⟨j.1, j.2, a⟩
    obtain ⟨h, a'⟩ := Nat.find_spec ex
    refine ⟨⟨Nat.find ex, h⟩, Nat.find_le ⟨j.2, a⟩, a', fun l hl al => ?_⟩
    exact Nat.find_min ex hl ⟨l.2, al⟩
  have iff : ∀ i j, j ≠ 0 → (tail j ≤ s i ↔ A j i) := by
    intro i j hj
    constructor
    · intro h
      by_contra na
      by_cases some : ∃ k, A k i
      · obtain ⟨k, ak⟩ := some
        obtain ⟨l, -, al, least⟩ := first i k ak
        have jl : j < l := by
          by_contra c
          exact na (mono l j i (not_lt.1 c) al)
        rw [level i l al least] at h
        exact (anti j l jl).not_ge h
      · have : s i = 0 := by
          change ∑ k, w k * (if A k i then 1 else 0) = 0
          exact Finset.sum_eq_zero fun k _ => by rw [ite_eq_right fun a => some ⟨k, a⟩, mul_zero]
        rw [this] at h
        refine h.not_gt (Finset.sum_pos (fun k _ => w0 k) ⟨j, by simp⟩)
    · intro a
      obtain ⟨k, kj, ak, least⟩ := first i j a
      rw [level i k ak least]
      rcases eq_or_lt_of_le kj with rfl | h
      · exact le_rfl
      · exact (anti k j h).le
  have tpos : ∀ j, 0 < tail j := fun j => Finset.sum_pos (fun k _ => w0 k) ⟨j, by simp⟩
  have vj : ∀ j : Fin (S.dim + 1), j ≠ 0 →
      S.vertex j = fun i => ⌊z i⌋ + if tail j ≤ z i - ⌊z i⌋ then 1 else 0 := by
    intro j hj
    funext i
    refine (val j i).trans ?_
    rw [fr, fl]
    congr 1
    exact if_congr (iff i j hj).symm rfl rfl
  have v0 : S.vertex 0 = fun i => ⌊z i⌋ := funext fun i => (fl i).symm
  ext v
  constructor
  · rintro ⟨j, rfl⟩
    by_cases hj : j = 0
    · rw [hj, v0]
      exact mem_insert _ _
    refine mem_insert_of_mem _ ⟨tail j, tpos j, ?_, vj j hj⟩
    obtain ⟨i, a, least⟩ := new j hj
    exact ⟨i, by rw [fr, level i j a least]⟩
  · rintro (rfl | ⟨t, t0, ⟨i, it⟩, rfl⟩)
    · exact ⟨0, v0⟩
    rw [fr] at it
    have some : ∃ k, A k i := by
      by_contra c
      have : s i = 0 := by
        change ∑ k, w k * (if A k i then 1 else 0) = 0
        exact Finset.sum_eq_zero fun k _ => by rw [ite_eq_right fun a => c ⟨k, a⟩, mul_zero]
      rw [← it, this] at t0
      exact lt_irrefl _ t0
    obtain ⟨k, ak⟩ := some
    obtain ⟨l, -, al, least⟩ := first i k ak
    have l0 : l ≠ 0 := fun h => not0 i (h ▸ al)
    refine ⟨l, ?_⟩
    rw [vj l l0, ← level i l al least, it]

def face (J : Finset (Fin (S.dim + 1))) (k : ℕ) (hk : J.card = k + 1) : KuhnSimplex m where
  dim := k
  vertex := S.vertex ∘ J.orderEmbOfFin hk
  strictMono := S.strictMono.comp (J.orderEmbOfFin hk).strictMono
  near i := by
    have h1 := S.vertex_le (J.orderEmbOfFin hk (Fin.last k)) i
    have h2 := S.vertex_zero_le (J.orderEmbOfFin hk 0) i
    change S.vertex _ i ≤ S.vertex _ i + 1
    omega

theorem sum_orderEmb (J : Finset (Fin (S.dim + 1))) (k : ℕ) (hk : J.card = k + 1)
    (f : Fin (S.dim + 1) → ℝ) : ∑ l, f (J.orderEmbOfFin hk l) = ∑ j ∈ J, f j := by
  conv_rhs => rw [← J.map_orderEmbOfFin_univ hk]
  rw [Finset.sum_map]
  rfl

theorem point_face {δ : ℝ} {J : Finset (Fin (S.dim + 1))} {k : ℕ} (hk : J.card = k + 1)
    {w : Fin (S.dim + 1) → ℝ} (h : ∀ j ∉ J, w j = 0) :
    (S.face J k hk).point δ (w ∘ J.orderEmbOfFin hk) = S.point δ w := by
  funext i
  refine congrArg (δ * ·) ?_
  change ∑ l, w (J.orderEmbOfFin hk l) * (S.vertex (J.orderEmbOfFin hk l) i : ℝ)
    = ∑ j, w j * (S.vertex j i : ℝ)
  rw [S.sum_orderEmb J k hk fun j => w j * (S.vertex j i : ℝ)]
  exact Finset.sum_subset (Finset.subset_univ J) fun j _ hj => by rw [h j hj, zero_mul]

theorem exists_face_pos {δ : ℝ} {w : Fin (S.dim + 1) → ℝ}
    (hw : w ∈ weights (S.dim + 1)) :
    ∃ (J : Finset (Fin (S.dim + 1))) (k : ℕ) (hk : J.card = k + 1),
      (∀ j, j ∈ J ↔ 0 < w j) ∧
      (∀ l, 0 < w (J.orderEmbOfFin hk l)) ∧ ∑ l, w (J.orderEmbOfFin hk l) = 1 ∧
      (S.face J k hk).point δ (w ∘ J.orderEmbOfFin hk) = S.point δ w := by
  classical
  set J := Finset.univ.filter fun j => 0 < w j with hJ
  have mem : ∀ j, j ∈ J ↔ 0 < w j := fun j => by simp [J]
  have zero : ∀ j ∉ J, w j = 0 := fun j hj =>
    le_antisymm (not_lt.1 fun h => hj ((mem j).2 h)) (hw.1 j)
  have sum : ∑ j ∈ J, w j = 1 := by
    rw [← hw.2]
    exact Finset.sum_subset (Finset.subset_univ J) fun j _ hj => zero j hj
  have ne : J.Nonempty := by
    refine Finset.nonempty_of_sum_ne_zero (f := w) ?_
    rw [sum]
    exact one_ne_zero
  have hk : J.card = J.card - 1 + 1 := (Nat.sub_add_cancel ne.card_pos).symm
  refine ⟨J, _, hk, mem, fun l => (mem _).1 (J.orderEmbOfFin_mem hk l), ?_, S.point_face hk zero⟩
  rw [S.sum_orderEmb J _ hk w, sum]

theorem hull_face_subset {δ : ℝ} {J : Finset (Fin (S.dim + 1))} {k : ℕ} (hk : J.card = k + 1) :
    (S.face J k hk).hull δ ⊆ S.hull δ := by
  classical
  rintro _ ⟨a, ha, rfl⟩
  let w : Fin (S.dim + 1) → ℝ := fun j =>
    if h : j ∈ range (J.orderEmbOfFin hk) then a h.choose else 0
  have we : ∀ l, w (J.orderEmbOfFin hk l) = a l := by
    intro l
    have h : J.orderEmbOfFin hk l ∈ range (J.orderEmbOfFin hk) := mem_range_self l
    have e : h.choose = l := (J.orderEmbOfFin hk).injective h.choose_spec
    change dite _ _ _ = _
    rw [dite_eq_left h, e]
  have zero : ∀ j ∉ J, w j = 0 := fun j hj => dite_eq_right fun h => by
    rw [J.range_orderEmbOfFin hk] at h
    exact hj h
  have sum : ∑ j, w j = 1 := by
    rw [← ha.2, ← Finset.sum_subset (Finset.subset_univ J) fun j _ hj => zero j hj,
      ← S.sum_orderEmb J k hk w]
    exact Finset.sum_congr rfl fun l _ => we l
  refine ⟨w, ⟨fun j => ?_, sum⟩, ?_⟩
  · change 0 ≤ dite _ _ _
    split_ifs
    exacts [ha.1 _, le_rfl]
  · rw [← S.point_face hk zero]
    exact congrArg _ (funext we)

theorem range_vertex_subset_of_mem {δ : ℝ} (hδ : δ ≠ 0) {w : Fin (S.dim + 1) → ℝ}
    (w0 : ∀ j, 0 < w j) (w1 : ∑ j, w j = 1) (h : S.point δ w ∈ T.hull δ) :
    range S.vertex ⊆ range T.vertex := by
  obtain ⟨u, hu, e⟩ := h
  obtain ⟨J, k, hk, -, upos, usum, up⟩ := T.exists_face_pos (δ := δ) hu
  have z : (fun i => ∑ j, w j * (S.vertex j i : ℝ))
      = fun i => ∑ l, (u ∘ J.orderEmbOfFin hk) l * ((T.face J k hk).vertex l i : ℝ) := by
    funext i
    have h1 := congrFun (up.trans e) i
    exact (mul_left_cancel₀ hδ h1).symm
  rw [S.range_vertex_eq_shape w0 w1, z]
  have q := (T.face J k hk).range_vertex_eq_shape (w := u ∘ J.orderEmbOfFin hk) upos usum
  refine Eq.trans_subset q.symm ?_
  rintro _ ⟨l, rfl⟩
  exact ⟨_, rfl⟩

theorem exists_mem_hull {δ : ℝ} (hδ : 0 < δ) (x : Fin m → ℝ) :
    ∃ S : KuhnSimplex m, x ∈ S.hull δ := by
  classical
  set z : Fin m → ℝ := fun i => x i / δ with hz
  set f : Fin m → ℝ := fun i => Int.fract (z i) with hf
  set σ := Tuple.sort fun i => -f i with hσ
  have mono : Monotone ((fun i => -f i) ∘ σ) := Tuple.monotone_sort _
  let v : Fin (m + 1) → Fin m → ℤ := fun j i => ⌊z i⌋ + if (σ.symm i : ℕ) < j then 1 else 0
  have sm : StrictMono v := by
    refine Fin.strictMono_iff_lt_succ.2 fun j => Pi.lt_def.2 ⟨fun i => ?_, σ j, ?_⟩
    · change ⌊z i⌋ + _ ≤ ⌊z i⌋ + _
      refine add_le_add_right ?_ _
      simp only [Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
    · change ⌊z (σ j)⌋ + _ < ⌊z (σ j)⌋ + _
      refine add_lt_add_right ?_ _
      simp
  let S : KuhnSimplex m := ⟨m, v, sm, fun i => by
    change ⌊z i⌋ + _ ≤ ⌊z i⌋ + _ + 1
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ite_false, add_zero]
    split_ifs <;> omega⟩
  let g : ℕ → ℝ := fun j => if j = 0 then 1 else if h : j - 1 < m then f (σ ⟨j - 1, h⟩) else 0
  have g0 : g 0 = 1 := ite_eq_left rfl
  have gs : ∀ j (h : j < m), g (j + 1) = f (σ ⟨j, h⟩) := fun j h => by
    change ite _ _ _ = _
    rw [ite_eq_right (Nat.succ_ne_zero j), dite_eq_left (show j + 1 - 1 < m by omega)]
    congr 2
  have gm : g (m + 1) = 0 := by
    change ite _ _ _ = _
    rw [ite_eq_right (Nat.succ_ne_zero m), dite_eq_right (by omega)]
  have anti : ∀ j < m + 1, g (j + 1) ≤ g j := by
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
    · rw [gs j h]
      cases j with
      | zero =>
        rw [g0]
        exact (Int.fract_lt_one _).le
      | succ j =>
        rw [gs j (by omega)]
        have := mono (show (⟨j, by omega⟩ : Fin m) ≤ ⟨j + 1, h⟩ from Nat.le_succ j)
        exact neg_le_neg_iff.1 this
    · subst h
      rw [gm]
      cases j with
      | zero => rw [g0]; exact zero_le_one
      | succ j =>
        rw [gs j (by omega)]
        exact Int.fract_nonneg _
  let w : Fin (m + 1) → ℝ := fun j => g j - g (j + 1)
  have tail : ∀ a ≤ m + 1, ∑ j ∈ Finset.Ico a (m + 1), (g j - g (j + 1)) = g a := by
    intro a ha
    rw [Finset.sum_Ico_eq_sum_range]
    have := Finset.sum_range_sub' (fun j => g (a + j)) (m + 1 - a)
    simp only [Nat.add_sub_cancel' ha, add_zero] at this
    exact this.trans (by rw [gm, sub_zero])
  have wsum : ∑ j, w j = 1 := by
    change ∑ j : Fin (m + 1), (g j - g (j + 1)) = 1
    rw [Fin.sum_univ_eq_sum_range fun j => g j - g (j + 1), Finset.range_eq_Ico,
      tail 0 (Nat.zero_le _), g0]
  refine ⟨S, w, ⟨fun j => sub_nonneg.2 (anti j j.2), wsum⟩, ?_⟩
  funext i
  change δ * ∑ j : Fin (m + 1), w j * (v j i : ℝ) = x i
  have each : ∀ j : Fin (m + 1), w j * (v j i : ℝ)
      = w j * (⌊z i⌋ : ℝ) + if (σ.symm i : ℕ) < j then w j else 0 := by
    intro j
    change w j * ((⌊z i⌋ + if (σ.symm i : ℕ) < j then 1 else 0 : ℤ) : ℝ) = _
    split_ifs <;> push_cast <;> ring
  have rest : ∑ j : Fin (m + 1), (if (σ.symm i : ℕ) < j then w j else 0) = f i := by
    have p : (σ.symm i : ℕ) < m := (σ.symm i).2
    change ∑ j : Fin (m + 1), (if (σ.symm i : ℕ) < j then g j - g (j + 1) else 0) = f i
    rw [Fin.sum_univ_eq_sum_range fun j => if (σ.symm i : ℕ) < j then g j - g (j + 1) else 0,
      ← Finset.sum_filter]
    have e : (Finset.range (m + 1)).filter (fun j => (σ.symm i : ℕ) < j)
        = Finset.Ico ((σ.symm i : ℕ) + 1) (m + 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [e, tail _ (by omega), gs _ p]
    exact congrArg f (σ.apply_symm_apply i)
  rw [Finset.sum_congr rfl fun j _ => each j, Finset.sum_add_distrib, ← Finset.sum_mul, wsum,
    one_mul, rest, show (⌊z i⌋ : ℝ) + f i = z i from Int.floor_add_fract _]
  exact mul_div_cancel₀ _ hδ.ne'

theorem finite_meeting {δ : ℝ} (hδ : 0 < δ) {K : Set (Fin m → ℝ)} (hK : Bornology.IsBounded K) :
    {S : KuhnSimplex m | (S.hull δ ∩ K).Nonempty}.Finite := by
  classical
  obtain ⟨R, hR⟩ := hK.subset_closedBall (0 : Fin m → ℝ)
  obtain ⟨N, hN⟩ := exists_nat_ge (R / δ + 2)
  let B : Set (Fin m → ℤ) := Set.pi univ fun _ => Icc (-(N : ℤ)) N
  have Bf : B.Finite := Set.Finite.pi fun _ => finite_Icc _ _
  have dimle : ∀ S : KuhnSimplex m, S.dim ≤ m := by
    intro S
    have strict : StrictMono fun j => ∑ i, (S.vertex j i - S.vertex 0 i) := by
      intro a b h
      obtain ⟨le, i, lt⟩ := Pi.lt_def.1 (S.strictMono h)
      exact Finset.sum_lt_sum (fun k _ => sub_le_sub_right (le k) _)
        ⟨i, Finset.mem_univ _, sub_lt_sub_right lt _⟩
    have range : ∀ j, (∑ i, (S.vertex j i - S.vertex 0 i)) ∈ Finset.Icc (0 : ℤ) m := by
      intro j
      refine Finset.mem_Icc.2 ⟨Finset.sum_nonneg fun i _ => sub_nonneg.2 (S.vertex_zero_le j i), ?_⟩
      refine (Finset.sum_le_sum (g := fun _ => (1 : ℤ)) fun i _ => ?_).trans (by simp)
      have := S.vertex_le j i
      omega
    have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := Finset.Icc (0 : ℤ) m)
      (fun j => ∑ i, (S.vertex j i - S.vertex 0 i)) (fun j _ => range j)
      strict.injective.injOn
    simp at this
    omega
  let data : KuhnSimplex m → Σ k, Fin (k + 1) → Fin m → ℤ := fun S => ⟨S.dim, S.vertex⟩
  have inj : Injective data := by
    rintro ⟨a, va, _, _⟩ ⟨b, vb, _, _⟩ h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
    subst h1
    cases eq_of_heq h2
    rfl
  let T : Set (Σ k, Fin (k + 1) → Fin m → ℤ) :=
    ⋃ k ∈ Iic m, Sigma.mk k '' Set.pi univ fun _ => B
  have Tf : T.Finite := (finite_Iic m).biUnion fun k _ => (Set.Finite.pi fun _ => Bf).image _
  refine (Tf.preimage inj.injOn).subset fun S hS => ?_
  obtain ⟨_, ⟨w, hw, rfl⟩, hK'⟩ := hS
  refine mem_biUnion (show S.dim ∈ Iic m from dimle S) ⟨S.vertex, fun j _ i _ => ?_, rfl⟩
  have h1 := S.point_sub_vertex hδ.le hw i
  have h2 : |S.point δ w i| ≤ R := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ i).trans (mem_closedBall_zero_iff.1 (hR hK'))
  obtain ⟨h3, h4⟩ := abs_le.1 h2
  have lo : -(R / δ) - 1 ≤ S.vertex 0 i := by
    have : -R ≤ δ * (S.vertex 0 i + 1) := h3.trans h1.2
    have : -R / δ ≤ S.vertex 0 i + 1 := by
      rw [div_le_iff₀ hδ, mul_comm]
      exact this
    rw [neg_div] at this
    linarith
  have hi : (S.vertex 0 i : ℝ) ≤ R / δ := by
    rw [le_div_iff₀ hδ, mul_comm]
    exact h1.1.trans h4
  have a := S.vertex_zero_le j i
  have b := S.vertex_le j i
  have a' : (S.vertex 0 i : ℝ) ≤ S.vertex j i := by exact_mod_cast a
  have b' : (S.vertex j i : ℝ) ≤ S.vertex 0 i + 1 := by exact_mod_cast b
  have l : (-(N : ℝ)) ≤ S.vertex j i := by linarith
  have u : (S.vertex j i : ℝ) ≤ N := by linarith
  exact ⟨by exact_mod_cast l, by exact_mod_cast u⟩

theorem linearIndependent_edges :
    LinearIndependent ℝ fun (j : Fin S.dim) (i : Fin m) =>
      ((S.vertex j.succ i - S.vertex 0 i : ℤ) : ℝ) := by
  classical
  refine Fintype.linearIndependent_iff.2 fun c hc => ?_
  have new : ∀ j : Fin S.dim, ∃ i, ∀ l : Fin S.dim,
      S.vertex l.succ i - S.vertex 0 i = if j ≤ l then 1 else 0 := by
    intro j
    obtain ⟨le, i, lt⟩ := Pi.lt_def.1 (S.strictMono (Fin.castSucc_lt_succ (i := j)))
    refine ⟨i, fun l => ?_⟩
    have h1 := S.vertex_zero_le j.castSucc i
    have h2 := S.vertex_le j.succ i
    split_ifs with h
    · have h3 : S.vertex j.succ i ≤ S.vertex l.succ i :=
        S.strictMono.monotone (Fin.succ_le_succ_iff.2 h) i
      have h4 := S.vertex_le l.succ i
      omega
    · have h3 : S.vertex l.succ i ≤ S.vertex j.castSucc i := S.strictMono.monotone
        (show l.succ ≤ j.castSucc from
          Fin.le_castSucc_iff.2 (Fin.succ_lt_succ_iff.2 (not_le.1 h))) i
      have h4 := S.vertex_zero_le l.succ i
      omega
  have tail : ∀ j : Fin S.dim, ∑ l ∈ Finset.Ici j, c l = 0 := by
    intro j
    obtain ⟨i, hi⟩ := new j
    have h := congrFun hc i
    rw [Finset.sum_apply] at h
    have each : ∀ l, (c l • fun i => ((S.vertex l.succ i - S.vertex 0 i : ℤ) : ℝ)) i
        = if l ∈ Finset.Ici j then c l else 0 := by
      intro l
      change c l * ((S.vertex l.succ i - S.vertex 0 i : ℤ) : ℝ) = _
      rw [hi l]
      by_cases h : j ≤ l
      · rw [ite_eq_left h, ite_eq_left (by simpa using h), Int.cast_one, mul_one]
      · rw [ite_eq_right h, ite_eq_right (by simpa using h), Int.cast_zero, mul_zero]
    rw [Finset.sum_congr rfl fun l _ => each l, Finset.sum_ite_mem, Finset.univ_inter] at h
    exact h
  intro j
  induction h : S.dim - j using Nat.strong_induction_on generalizing j with
  | _ n ih =>
    have split := tail j
    rw [← Finset.Ioi_insert, Finset.sum_insert (by simp)] at split
    have rest : ∑ l ∈ Finset.Ioi j, c l = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      have lt : j < l := Finset.mem_Ioi.1 hl
      have := l.2
      exact ih (S.dim - l) (by omega) l rfl
    rwa [rest, add_zero] at split

end KuhnSimplex

end Novikov
