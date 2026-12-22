module

public import Novikov.LefschetzDuality.Collar
public import Mathlib.Topology.PartitionOfUnity

@[expose] public section

noncomputable section

open Set Function Topology unitInterval

namespace Novikov.LefschetzDuality

universe u

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] {A : Set X}

structure LocalCollar (A : Set X) where
  weight : C(A, ℝ)
  weight_nonneg (a : A) : 0 ≤ weight a
  core : Set A
  isCompact_core : IsCompact core
  support_subset : closure (support weight) ⊆ core
  map : C(core × I, X)
  injective : Injective map
  zero (a : core) : map (a, 0) = a.1.1
  mem_iff (z : core × I) : map z ∈ A ↔ z.2 = 0
  isOpen : IsOpen (map '' {z | 0 < weight z.1.1 ∧ (z.2 : ℝ) < 1})

abbrev Extended (A : Set X) : Type u :=
  {p : X × ℝ // p.2 = 0 ∨ (p.1 ∈ A ∧ p.2 ∈ Icc (-1 : ℝ) 0)}

omit [CompactSpace X] [T2Space X] in
lemma isClosed_extended (hA : IsClosed A) :
    IsClosed {p : X × ℝ | p.2 = 0 ∨ (p.1 ∈ A ∧ p.2 ∈ Icc (-1 : ℝ) 0)} :=
  (isClosed_eq continuous_snd continuous_const).union
    ((hA.preimage continuous_fst).inter (isClosed_Icc.preimage continuous_snd))

def stretchLine (m l u : ℝ) : ℝ :=
  if -m ≤ u then 1 - (1 - u) * (1 + m + l) / (1 + m) else max (-1) (u - l)

lemma stretchLine_of_le {m l u : ℝ} (h : -m ≤ u) :
    stretchLine m l u = 1 - (1 - u) * (1 + m + l) / (1 + m) := ite_eq_left h

lemma continuous_stretchLine {Y : Type*} [TopologicalSpace Y] {m l u : Y → ℝ} (hm : Continuous m)
    (hl : Continuous l) (hu : Continuous u) (hm0 : ∀ y, 0 ≤ m y)
    (h1 : ∀ y, m y + l y ≤ 1) : Continuous fun y => stretchLine (m y) (l y) (u y) := by
  have hne : ∀ y, 1 + m y ≠ 0 := fun y => by linarith [hm0 y]
  refine continuous_if_le hm.neg hu ?_ ?_ fun y hy => ?_
  · exact (continuous_const.sub (((continuous_const.sub hu).mul
      ((continuous_const.add hm).add hl)).div (continuous_const.add hm) hne)).continuousOn
  · exact (continuous_const.max (hu.sub hl)).continuousOn
  · change -m y = u y at hy
    rw [← hy, max_eq_right (by linarith [h1 y]), sub_neg_eq_add,
      mul_div_cancel_left₀ _ (hne y)]
    ring

lemma stretchLine_one {m l : ℝ} (hm : 0 ≤ m) : stretchLine m l 1 = 1 := by
  rw [stretchLine_of_le (by linarith), sub_self, zero_mul, zero_div, sub_zero]

lemma stretchLine_zero {m u : ℝ} (hm : 0 ≤ m) (hu : -1 ≤ u) : stretchLine m 0 u = u := by
  unfold stretchLine
  split_ifs
  · rw [add_zero, mul_div_assoc, div_self (by linarith), mul_one, sub_sub_cancel]
  · rw [sub_zero, max_eq_right hu]

lemma stretchLine_bottom {m l : ℝ} (hm : 0 ≤ m) : stretchLine m l (-m) = -m - l := by
  rw [stretchLine_of_le le_rfl, sub_neg_eq_add, mul_comm, mul_div_assoc,
    div_self (by linarith), mul_one]
  ring

lemma strictMonoOn_stretchLine {m l : ℝ} (hm : 0 ≤ m) (hl : 0 ≤ l) :
    StrictMonoOn (stretchLine m l) (Ici (-m)) := by
  intro u hu v hv h
  rw [stretchLine_of_le hu, stretchLine_of_le hv]
  refine sub_lt_sub_left ?_ _
  refine div_lt_div_of_pos_right (mul_lt_mul_of_pos_right ?_ (by linarith)) (by linarith)
  linarith

lemma stretchLine_ge {m l u : ℝ} (hm : 0 ≤ m) (hl : 0 ≤ l) (h : -m ≤ u) :
    -m - l ≤ stretchLine m l u := by
  rw [← stretchLine_bottom (l := l) hm]
  exact (strictMonoOn_stretchLine hm hl).monotoneOn self_mem_Ici h h

lemma stretchLine_le {m l u : ℝ} (hm : 0 ≤ m) (hl : 0 ≤ l) (h : -m ≤ u) (h1 : u ≤ 1) :
    stretchLine m l u ≤ 1 := by
  rw [← stretchLine_one (l := l) hm]
  exact (strictMonoOn_stretchLine hm hl).monotoneOn h (show -m ≤ 1 by linarith) h1

lemma exists_stretchLine_eq {m l v : ℝ} (hm : 0 ≤ m) (h : -m - l ≤ v)
    (h1 : v ≤ 1) : ∃ u ∈ Icc (-m) 1, stretchLine m l u = v := by
  have hc : ContinuousOn (stretchLine m l) (Icc (-m) 1) := by
    have e : EqOn (stretchLine m l) (fun u => 1 - (1 - u) * (1 + m + l) / (1 + m))
        (Icc (-m) 1) := fun u hu => stretchLine_of_le hu.1
    refine ContinuousOn.congr ?_ e
    exact (continuous_const.sub (((continuous_const.sub continuous_id).mul
      continuous_const).div_const _)).continuousOn
  exact intermediate_value_Icc (by linarith) hc
    ⟨(stretchLine_bottom hm).le.trans h, h1.trans (stretchLine_one hm).ge⟩

namespace LocalCollar

variable (c : LocalCollar A)

omit [CompactSpace X] [T2Space X] in
lemma weight_eq_zero {a : A} (ha : a ∉ c.core) : c.weight a = 0 := by
  by_contra h
  exact ha (c.support_subset (subset_closure h))

def lineFun (z : c.core × Icc (-1 : ℝ) 1) : X × ℝ :=
  if (z.2 : ℝ) ≤ 0 then (z.1.1.1, (z.2 : ℝ))
  else (c.map (z.1, projIcc 0 1 zero_le_one (z.2 : ℝ)), 0)

omit [CompactSpace X] [T2Space X] in
lemma continuous_lineFun : Continuous c.lineFun := by
  refine continuous_if_le (continuous_subtype_val.comp continuous_snd) continuous_const ?_ ?_
    fun z hz => ?_
  · exact ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp continuous_snd)).continuousOn
  · exact ((c.map.continuous.comp (continuous_fst.prodMk (continuous_projIcc.comp
      (continuous_subtype_val.comp continuous_snd)))).prodMk continuous_const).continuousOn
  · have e : projIcc (0 : ℝ) 1 zero_le_one (z.2 : ℝ) = 0 := by
      rw [hz]
      exact projIcc_left _
    change (z.1.1.1, (z.2 : ℝ)) = (c.map (z.1, projIcc 0 1 zero_le_one (z.2 : ℝ)), (0 : ℝ))
    rw [e, c.zero, hz]

omit [CompactSpace X] [T2Space X] in
lemma lineFun_mem (z : c.core × Icc (-1 : ℝ) 1) :
    (c.lineFun z).2 = 0 ∨ ((c.lineFun z).1 ∈ A ∧ (c.lineFun z).2 ∈ Icc (-1 : ℝ) 0) := by
  unfold lineFun
  split_ifs with h
  · exact .inr ⟨z.1.1.2, z.2.2.1, h⟩
  · exact .inl rfl

def lineMap : C(c.core × Icc (-1 : ℝ) 1, Extended A) :=
  ⟨fun z => ⟨c.lineFun z, c.lineFun_mem z⟩, c.continuous_lineFun.subtype_mk _⟩

omit [CompactSpace X] [T2Space X] in
lemma lineMap_neg (z : c.core × Icc (-1 : ℝ) 1) (h : (z.2 : ℝ) ≤ 0) :
    (c.lineMap z).1 = (z.1.1.1, (z.2 : ℝ)) := by
  change c.lineFun z = _
  exact ite_eq_left h

omit [CompactSpace X] [T2Space X] in
lemma lineMap_pos (z : c.core × Icc (-1 : ℝ) 1) (h : 0 ≤ (z.2 : ℝ)) :
    (c.lineMap z).1 = (c.map (z.1, projIcc 0 1 zero_le_one (z.2 : ℝ)), 0) := by
  by_cases h0 : (z.2 : ℝ) ≤ 0
  · have e : (z.2 : ℝ) = 0 := le_antisymm h0 h
    rw [c.lineMap_neg z h0, e, projIcc_left, show (⟨0, left_mem_Icc.mpr zero_le_one⟩ :
      I) = 0 from rfl, c.zero]
  · change c.lineFun z = _
    exact ite_eq_right h0

lemma projIcc_eq_of_mem {u : ℝ} (h : 0 ≤ u) (h1 : u ≤ 1) :
    (projIcc (0 : ℝ) 1 zero_le_one u : ℝ) = u := by
  rw [projIcc_of_mem zero_le_one ⟨h, h1⟩]

omit [CompactSpace X] [T2Space X] in
lemma lineMap_injective : Injective c.lineMap := by
  have key : ∀ z w : c.core × Icc (-1 : ℝ) 1, c.lineMap z = c.lineMap w →
      (z.2 : ℝ) ≤ 0 → (w.2 : ℝ) ≤ 0 → z = w := by
    intro z w h hz hw
    have h1 := congrArg Subtype.val h
    rw [c.lineMap_neg z hz, c.lineMap_neg w hw] at h1
    exact Prod.ext (Subtype.ext (Subtype.ext (congrArg Prod.fst h1)))
      (Subtype.ext (congrArg Prod.snd h1))
  have pos : ∀ z w : c.core × Icc (-1 : ℝ) 1, c.lineMap z = c.lineMap w →
      0 < (z.2 : ℝ) → 0 ≤ (w.2 : ℝ) := by
    intro z w h hz
    by_contra hw
    have h1 := congrArg (fun p : Extended A => p.1.2) h
    rw [show (c.lineMap z).1.2 = 0 by rw [c.lineMap_pos z hz.le],
      show (c.lineMap w).1.2 = (w.2 : ℝ) by rw [c.lineMap_neg w (not_le.mp hw).le]] at h1
    exact hw h1.le
  have both : ∀ z w : c.core × Icc (-1 : ℝ) 1, c.lineMap z = c.lineMap w →
      0 ≤ (z.2 : ℝ) → 0 ≤ (w.2 : ℝ) → z = w := by
    intro z w h hz hw
    have h1 := congrArg (fun p : Extended A => p.1.1) h
    rw [show (c.lineMap z).1.1 = c.map (z.1, projIcc 0 1 zero_le_one (z.2 : ℝ)) by
        rw [c.lineMap_pos z hz],
      show (c.lineMap w).1.1 = c.map (w.1, projIcc 0 1 zero_le_one (w.2 : ℝ)) by
        rw [c.lineMap_pos w hw]] at h1
    have h2 := c.injective h1
    refine Prod.ext (congrArg (fun q : c.core × I => q.1) h2) (Subtype.ext ?_)
    have h3 := congrArg (fun q : c.core × I => (q.2 : ℝ)) h2
    change (projIcc (0 : ℝ) 1 zero_le_one (z.2 : ℝ) : ℝ) =
      (projIcc (0 : ℝ) 1 zero_le_one (w.2 : ℝ) : ℝ) at h3
    rwa [projIcc_eq_of_mem hz z.2.2.2, projIcc_eq_of_mem hw w.2.2.2] at h3
  intro z w h
  rcases lt_or_ge 0 (z.2 : ℝ) with hz | hz
  · exact both z w h hz.le (pos z w h hz)
  · rcases lt_or_ge 0 (w.2 : ℝ) with hw | hw
    · exact both z w h (pos w z h.symm hw) hw.le
    · exact key z w h hz hw

omit [CompactSpace X] in
theorem lineEmbedding : IsClosedEmbedding c.lineMap := by
  have : CompactSpace c.core := isCompact_iff_compactSpace.mp c.isCompact_core
  exact c.lineMap.continuous.isClosedEmbedding c.lineMap_injective

structure State (A : Set X) where
  height : C(A, ℝ)
  height_nonneg (a : A) : 0 ≤ height a

def region (m : C(A, ℝ)) : Set (Extended A) :=
  {p | p.1.2 = 0 ∨ ∃ h : p.1.1 ∈ A, -m ⟨p.1.1, h⟩ ≤ p.1.2}

omit [CompactSpace X] [T2Space X] in
lemma mem_region_line (m : C(A, ℝ)) (hm : ∀ a, 0 ≤ m a) (z : c.core × Icc (-1 : ℝ) 1) :
    c.lineMap z ∈ region m ↔ -m z.1.1 ≤ (z.2 : ℝ) := by
  rcases le_or_gt (z.2 : ℝ) 0 with h | h
  · change (c.lineMap z).1.2 = 0 ∨ (∃ h' : (c.lineMap z).1.1 ∈ A,
      -m ⟨_, h'⟩ ≤ (c.lineMap z).1.2) ↔ _
    have e := c.lineMap_neg z h
    have e1 : (c.lineMap z).1.1 = z.1.1.1 := congrArg Prod.fst e
    have e2 : (c.lineMap z).1.2 = (z.2 : ℝ) := congrArg Prod.snd e
    constructor
    · rintro (h0 | ⟨h', hh⟩)
      · rw [e2] at h0
        rw [h0]
        exact neg_nonpos.mpr (hm _)
      · have e3 : (⟨_, h'⟩ : A) = z.1.1 := Subtype.ext e1
        rwa [e3, e2] at hh
    · intro hh
      have h' : (c.lineMap z).1.1 ∈ A := e1 ▸ z.1.1.2
      have e3 : (⟨_, h'⟩ : A) = z.1.1 := Subtype.ext e1
      exact .inr ⟨h', by rwa [e3, e2]⟩
  · refine iff_of_true (.inl ?_) (le_of_lt ((neg_nonpos.mpr (hm _)).trans_lt h))
    exact congrArg Prod.snd (c.lineMap_pos z h.le)

variable (m : C(A, ℝ)) (hm : ∀ a, 0 ≤ m a) (hm1 : ∀ a, m a + c.weight a ≤ 1)

def slide (z : c.core × Icc (-1 : ℝ) 1) : c.core × Icc (-1 : ℝ) 1 :=
  (z.1, projIcc (-1) 1 (by norm_num) (stretchLine (m z.1.1) (c.weight z.1.1) z.2))

omit [CompactSpace X] [T2Space X] in
include hm hm1 in
lemma continuous_slide : Continuous (c.slide m) := by
  have h1 : Continuous fun z : c.core × Icc (-1 : ℝ) 1 => z.1.1 :=
    continuous_subtype_val.comp continuous_fst
  exact continuous_fst.prodMk (continuous_projIcc.comp (continuous_stretchLine
    (m.continuous.comp h1) (c.weight.continuous.comp h1)
    (continuous_subtype_val.comp continuous_snd) (fun _ => hm _) fun _ => hm1 _))

omit [CompactSpace X] [T2Space X] in
include hm hm1 in
lemma slide_of_le (z : c.core × Icc (-1 : ℝ) 1) (h : -m z.1.1 ≤ (z.2 : ℝ)) :
    ((c.slide m z).2 : ℝ) = stretchLine (m z.1.1) (c.weight z.1.1) z.2 := by
  have h1 := stretchLine_ge (hm z.1.1) (c.weight_nonneg z.1.1) h
  have h2 := stretchLine_le (hm z.1.1) (c.weight_nonneg z.1.1) h z.2.2.2
  have h3 := hm1 z.1.1
  change (projIcc (-1 : ℝ) 1 (by norm_num)
    (stretchLine (m z.1.1) (c.weight z.1.1) z.2) : ℝ) = _
  rw [projIcc_of_mem _ ⟨by linarith, h2⟩]

omit [CompactSpace X] [T2Space X] in
include hm in
lemma slide_still (z : c.core × Icc (-1 : ℝ) 1)
    (h : c.weight z.1.1 = 0 ∨ (z.2 : ℝ) = 1) : c.slide m z = z := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change (projIcc (-1 : ℝ) 1 (by norm_num)
    (stretchLine (m z.1.1) (c.weight z.1.1) z.2) : ℝ) = z.2
  have e : stretchLine (m z.1.1) (c.weight z.1.1) z.2 = z.2 := by
    rcases h with h | h
    · rw [h, stretchLine_zero (hm _) z.2.2.1]
    · rw [h, stretchLine_one (hm _)]
  rw [e, projIcc_val]

open Classical in
def pushFun (p : Extended A) : Extended A :=
  if h : p ∈ Set.range (c.lineMap) then c.lineMap (c.slide m h.choose) else p

omit [CompactSpace X] [T2Space X] in
lemma pushFun_line (z : c.core × Icc (-1 : ℝ) 1) :
    c.pushFun m (c.lineMap z) = c.lineMap (c.slide m z) := by
  unfold pushFun
  rw [dite_eq_left (mem_range_self z)]
  exact congrArg (fun w => c.lineMap (c.slide m w))
    (c.lineMap_injective (mem_range_self (f := c.lineMap) z).choose_spec)

omit [CompactSpace X] [T2Space X] in
lemma pushFun_of_not {p : Extended A} (h : p ∉ Set.range (c.lineMap)) :
    c.pushFun m p = p := dite_eq_right h

def inner : Set (Extended A) :=
  c.lineMap '' {z | 0 < c.weight z.1.1 ∧ (z.2 : ℝ) < 1}

omit [CompactSpace X] [T2Space X] in
lemma isOpen_inner (hA : IsClosed A) : IsOpen c.inner := by
  have hW : IsOpen {a : A | 0 < c.weight a} := isOpen_lt continuous_const c.weight.continuous
  obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.mp hW
  have hOmem : ∀ a : A, a.1 ∈ O ↔ 0 < c.weight a := fun a => by
    change a ∈ Subtype.val ⁻¹' O ↔ _
    rw [hOW]
    rfl
  set N := c.map '' {z | 0 < c.weight z.1.1 ∧ (z.2 : ℝ) < 1} with hN
  have e : c.inner = {p : Extended A | (p.1.2 < 0 ∧ p.1.1 ∈ O) ∨
      (p.1.1 ∈ N ∧ (p.1.1 ∈ A → p.1.1 ∈ O))} := by
    ext p
    constructor
    · rintro ⟨z, ⟨hw, h1⟩, rfl⟩
      rcases lt_or_ge (z.2 : ℝ) 0 with h | h
      · have e := c.lineMap_neg z h.le
        left
        rw [show (c.lineMap z).1.2 = (z.2 : ℝ) from congrArg Prod.snd e,
          show (c.lineMap z).1.1 = z.1.1.1 from congrArg Prod.fst e]
        exact ⟨h, (hOmem _).mpr hw⟩
      · have e := c.lineMap_pos z h
        right
        rw [show (c.lineMap z).1.1 = c.map (z.1, projIcc 0 1 zero_le_one (z.2 : ℝ)) from
          congrArg Prod.fst e]
        refine ⟨⟨_, ⟨hw, ?_⟩, rfl⟩, fun hA' => ?_⟩
        · rw [projIcc_eq_of_mem h z.2.2.2]
          exact h1
        · have h0 := (c.mem_iff _).mp hA'
          have h0' : projIcc (0 : ℝ) 1 zero_le_one (z.2 : ℝ) = 0 := h0
          rw [h0', c.zero]
          exact (hOmem _).mpr hw
    · rintro (⟨h, hp⟩ | ⟨⟨z, ⟨hw, h1⟩, hz⟩, hAO⟩)
      · rcases p.2 with h0 | ⟨hpA, hpI⟩
        · exact absurd h0 h.ne
        have hw : 0 < c.weight ⟨p.1.1, hpA⟩ := (hOmem ⟨p.1.1, hpA⟩).mp hp
        have hcore : (⟨p.1.1, hpA⟩ : A) ∈ c.core :=
          c.support_subset (subset_closure hw.ne')
        refine ⟨(⟨_, hcore⟩, ⟨p.1.2, hpI.1, hpI.2.trans zero_le_one⟩),
          ⟨hw, h.trans one_pos⟩, Subtype.ext ?_⟩
        rw [c.lineMap_neg _ h.le]
      · rcases p.2 with h0 | ⟨hpA, hpI⟩
        · have hz2 : (-1 : ℝ) ≤ (z.2 : ℝ) := by linarith [z.2.2.1]
          refine ⟨(z.1, ⟨z.2, hz2, z.2.2.2⟩), ⟨hw, h1⟩, Subtype.ext ?_⟩
          rw [c.lineMap_pos _ z.2.2.1]
          refine Prod.ext ?_ h0.symm
          rw [← hz]
          change c.map (z.1, projIcc 0 1 _ (z.2 : ℝ)) = _
          rw [projIcc_val]
        · have h0 := (c.mem_iff z).mp (hz ▸ hpA)
          have hz1 : z.1.1.1 = p.1.1 := by
            have e : z = (z.1, 0) := Prod.ext rfl h0
            rw [← hz, e, c.zero]
          have hcore : (⟨p.1.1, hpA⟩ : A) ∈ c.core := by
            have e : (⟨p.1.1, hpA⟩ : A) = z.1.1 := Subtype.ext hz1.symm
            exact e ▸ z.1.2
          have hw' : 0 < c.weight ⟨p.1.1, hpA⟩ := (hOmem ⟨p.1.1, hpA⟩).mp (hAO hpA)
          refine ⟨(⟨_, hcore⟩, ⟨p.1.2, hpI.1, hpI.2.trans zero_le_one⟩),
            ⟨hw', hpI.2.trans_lt one_pos⟩, Subtype.ext ?_⟩
          rw [c.lineMap_neg _ hpI.2]
  rw [e]
  have h1 : Continuous fun p : Extended A => p.1.1 := continuous_fst.comp continuous_subtype_val
  have h2 : Continuous fun p : Extended A => p.1.2 := continuous_snd.comp continuous_subtype_val
  refine IsOpen.union ((isOpen_lt h2 continuous_const).inter (hO.preimage h1)) ?_
  refine (c.isOpen.preimage h1).inter ?_
  have e' : {p : Extended A | p.1.1 ∈ A → p.1.1 ∈ O} =
      (fun p : Extended A => p.1.1) ⁻¹' (Aᶜ ∪ O) :=
    Set.ext fun p => imp_iff_not_or
  change IsOpen {p : Extended A | p.1.1 ∈ A → p.1.1 ∈ O}
  rw [e']
  exact (hA.isOpen_compl.union hO).preimage h1

omit [CompactSpace X] in
include hm hm1 in
lemma continuous_pushFun (hA : IsClosed A) : Continuous (c.pushFun m) := by
  have : CompactSpace c.core := isCompact_iff_compactSpace.mp c.isCompact_core
  have hcover : Set.range (c.lineMap) ∪ (c.inner)ᶜ = univ :=
    eq_univ_of_forall fun p => by
      by_cases h : p ∈ c.inner
      · obtain ⟨z, -, rfl⟩ := h
        exact .inl (mem_range_self z)
      · exact .inr h
  have h1 : ContinuousOn (c.pushFun m) (Set.range (c.lineMap)) := by
    rw [← image_univ]
    refine (c.lineEmbedding).isInducing.continuousOn_image_iff.mpr ?_
    refine (((c.lineMap).continuous.comp
      (c.continuous_slide m hm hm1)).continuousOn).congr fun z _ => ?_
    exact c.pushFun_line m z
  have h2 : ContinuousOn (c.pushFun m) (c.inner)ᶜ := by
    refine continuousOn_id.congr fun p hp => ?_
    by_cases h : p ∈ Set.range (c.lineMap)
    · obtain ⟨z, rfl⟩ := h
      rw [c.pushFun_line, c.slide_still m hm]
      · rfl
      by_contra hne
      push Not at hne
      exact hp ⟨z, ⟨lt_of_le_of_ne (c.weight_nonneg _) hne.1.symm,
        lt_of_le_of_ne z.2.2.2 hne.2⟩, rfl⟩
    · exact c.pushFun_of_not m h
  have h := h1.union_of_isClosed h2 (c.lineEmbedding).isClosed_range
    (c.isOpen_inner hA).isClosed_compl
  rwa [hcover, continuousOn_univ] at h

omit [CompactSpace X] [T2Space X] in
lemma mem_range_of_mem_core {p : Extended A} (h : p.1.1 ∈ A) (hp : p.1.2 < 0)
    (hc : (⟨p.1.1, h⟩ : A) ∈ c.core) : p ∈ Set.range (c.lineMap) := by
  rcases p.2 with h0 | ⟨_, hI⟩
  · exact absurd h0 hp.ne
  refine ⟨(⟨_, hc⟩, ⟨p.1.2, hI.1, hI.2.trans zero_le_one⟩), Subtype.ext ?_⟩
  rw [c.lineMap_neg _ hp.le]

omit [CompactSpace X] [T2Space X] in
lemma weight_eq_zero_of_not_mem_range {p : Extended A} (h : p ∉ Set.range (c.lineMap))
    (hA' : p.1.1 ∈ A) : c.weight ⟨p.1.1, hA'⟩ = 0 ∨ p.1.2 = 0 := by
  rcases p.2 with h0 | ⟨_, hI⟩
  · exact .inr h0
  rcases lt_or_eq_of_le hI.2 with h1 | h1
  · left
    exact c.weight_eq_zero fun hc => h (c.mem_range_of_mem_core hA' h1 hc)
  · exact .inr h1

omit [CompactSpace X] [T2Space X] in
include hm hm1 in
lemma injOn_pushFun : InjOn (c.pushFun m) (region m) := by
  intro p hp q hq he
  by_cases h1 : p ∈ Set.range (c.lineMap) <;> by_cases h2 : q ∈ Set.range (c.lineMap)
  · obtain ⟨z, rfl⟩ := h1
    obtain ⟨w, rfl⟩ := h2
    rw [c.pushFun_line, c.pushFun_line] at he
    have h3 := c.lineMap_injective he
    have hz := (c.mem_region_line m hm z).mp hp
    have hw := (c.mem_region_line m hm w).mp hq
    have h4' := congrArg Prod.fst h3
    have h4 : z.1 = w.1 := h4'
    have h5 := congrArg (fun q : c.core × Icc (-1 : ℝ) 1 => (q.2 : ℝ)) h3
    change ((c.slide m z).2 : ℝ) = ((c.slide m w).2 : ℝ) at h5
    rw [c.slide_of_le m hm hm1 z hz, c.slide_of_le m hm hm1 w hw, ← h4] at h5
    rw [← h4] at hw
    have h6 := (strictMonoOn_stretchLine (hm z.1.1) (c.weight_nonneg z.1.1)).injOn hz hw h5
    exact congrArg _ (Prod.ext h4 (Subtype.ext h6))
  · obtain ⟨z, rfl⟩ := h1
    rw [c.pushFun_line, c.pushFun_of_not m h2] at he
    exact absurd (he ▸ mem_range_self _) h2
  · obtain ⟨w, rfl⟩ := h2
    rw [c.pushFun_line, c.pushFun_of_not m h1] at he
    exact absurd (he ▸ mem_range_self _ : p ∈ Set.range (c.lineMap)) h1
  · rwa [c.pushFun_of_not m h1, c.pushFun_of_not m h2] at he

omit [CompactSpace X] [T2Space X] in
include hm hm1 in
lemma image_pushFun : c.pushFun m '' region m = region (m + c.weight) := by
  have hm' : ∀ a, 0 ≤ (m + c.weight) a := fun a => add_nonneg (hm a) (c.weight_nonneg a)
  have hout : ∀ p : Extended A, p ∉ Set.range (c.lineMap) →
      (p ∈ region m ↔ p ∈ region (m + c.weight)) := by
    intro p hp
    refine or_congr Iff.rfl (exists_congr fun h => ?_)
    rcases c.weight_eq_zero_of_not_mem_range hp h with h0 | h0
    · change _ ↔ -(m ⟨p.1.1, h⟩ + c.weight ⟨p.1.1, h⟩) ≤ p.1.2
      rw [h0, add_zero]
    · change -m ⟨p.1.1, h⟩ ≤ p.1.2 ↔ -(m ⟨p.1.1, h⟩ + c.weight ⟨p.1.1, h⟩) ≤ p.1.2
      rw [h0]
      exact iff_of_true (neg_nonpos.mpr (hm _)) (neg_nonpos.mpr (hm' _))
  refine Subset.antisymm ?_ fun q hq => ?_
  · rintro _ ⟨p, hp, rfl⟩
    by_cases h : p ∈ Set.range (c.lineMap)
    · obtain ⟨z, rfl⟩ := h
      have hz := (c.mem_region_line m hm z).mp hp
      rw [c.pushFun_line, c.mem_region_line _ hm']
      change -(m z.1.1 + c.weight z.1.1) ≤ ((c.slide m z).2 : ℝ)
      rw [c.slide_of_le m hm hm1 z hz, neg_add']
      exact stretchLine_ge (hm _) (c.weight_nonneg _) hz
    · rw [c.pushFun_of_not m h]
      exact (hout p h).mp hp
  · by_cases h : q ∈ Set.range (c.lineMap)
    · obtain ⟨z, rfl⟩ := h
      have hz := (c.mem_region_line _ hm' z).mp hq
      change -(m z.1.1 + c.weight z.1.1) ≤ (z.2 : ℝ) at hz
      rw [neg_add'] at hz
      obtain ⟨u, hu, he⟩ := exists_stretchLine_eq (hm z.1.1) hz z.2.2.2
      have hu1 : -1 ≤ u := by
        have h3 := hm1 z.1.1
        have h4 := c.weight_nonneg z.1.1
        linarith [hu.1]
      refine ⟨c.lineMap (z.1, ⟨u, hu1, hu.2⟩), (c.mem_region_line m hm _).mpr hu.1, ?_⟩
      rw [c.pushFun_line]
      refine congrArg _ (Prod.ext rfl (Subtype.ext ?_))
      rw [c.slide_of_le m hm hm1 _ hu.1]
      exact he
    · exact ⟨q, (hout q h).mpr hq, c.pushFun_of_not m h⟩

end LocalCollar

open LocalCollar in
omit [CompactSpace X] in
lemma exists_extendedMap (hA : IsClosed A) {ι : Type*} (c : ι → LocalCollar A) (R : Set X)
    (hR : ∀ i, range (c i).map ⊆ R) (L : List ι)
    (hL : ∀ a : A, (L.map fun i => (c i).weight a).sum ≤ 1) :
    ∃ (h : C(X, Extended A)) (m : C(A, ℝ)), (∀ a, 0 ≤ m a) ∧
      (∀ a, m a = (L.map fun i => (c i).weight a).sum) ∧ Injective h ∧
      Set.range h = region m ∧ (∀ a : A, (h a.1).1 = (a.1, -m a)) ∧
      ∀ y ∉ R, (h y).1 = (y, 0) := by
  induction L with
  | nil =>
    let h₀ : C(X, Extended A) := ⟨fun x => ⟨(x, 0), .inl rfl⟩,
      (continuous_id.prodMk continuous_const).subtype_mk _⟩
    refine ⟨h₀, 0, fun _ => le_rfl, fun _ => rfl, fun x y e =>
      congrArg (fun p : Extended A => p.1.1) e, ?_, fun a => ?_, fun _ _ => rfl⟩
    · refine Subset.antisymm (range_subset_iff.mpr fun x => .inl rfl) fun p hp => ?_
      refine ⟨p.1.1, Subtype.ext (Prod.ext rfl ?_)⟩
      change (0 : ℝ) = p.1.2
      rcases hp with h0 | ⟨hpA, hle⟩
      · exact h0.symm
      change -(0 : ℝ) ≤ p.1.2 at hle
      rw [neg_zero] at hle
      rcases p.2 with h0 | ⟨_, hI⟩
      · exact h0.symm
      · exact le_antisymm hle hI.2
    · change (a.1, (0 : ℝ)) = (a.1, -(0 : ℝ))
      rw [neg_zero]
  | cons i L ih =>
    have hL' : ∀ a : A, (L.map fun i => (c i).weight a).sum ≤ 1 := fun a => by
      have h1 := hL a
      rw [List.map_cons, List.sum_cons] at h1
      linarith [(c i).weight_nonneg a]
    obtain ⟨h, m, hm, hsum, hinj, hrange, hA', hR'⟩ := ih hL'
    have hm1 : ∀ a, m a + (c i).weight a ≤ 1 := fun a => by
      have h1 := hL a
      rw [List.map_cons, List.sum_cons, ← hsum] at h1
      linarith
    let φ : C(Extended A, Extended A) :=
      ⟨(c i).pushFun m, (c i).continuous_pushFun m hm hm1 hA⟩
    have hreg : ∀ x, h x ∈ region m := fun x => hrange ▸ mem_range_self x
    refine ⟨φ.comp h, m + (c i).weight, fun a => add_nonneg (hm a) ((c i).weight_nonneg a),
      fun a => ?_, fun x y e => hinj ((c i).injOn_pushFun m hm hm1 (hreg x) (hreg y) e),
      ?_, fun a => ?_, fun y hy => ?_⟩
    · rw [List.map_cons, List.sum_cons, ← hsum, add_comm]
      rfl
    · change Set.range (φ ∘ h) = _
      rw [range_comp, hrange]
      exact (c i).image_pushFun m hm hm1
    · change ((c i).pushFun m (h a.1)).1 = (a.1, -(m a + (c i).weight a))
      have e := hA' a
      by_cases hc : a ∈ (c i).core
      · have h1 : m a ≤ 1 := by linarith [hm1 a, (c i).weight_nonneg a]
        let z : (c i).core × Icc (-1 : ℝ) 1 :=
          (⟨a, hc⟩, ⟨-m a, neg_le_neg h1, (neg_nonpos.mpr (hm a)).trans zero_le_one⟩)
        have hz : h a.1 = (c i).lineMap z := by
          refine Subtype.ext (e.trans ?_)
          rw [(c i).lineMap_neg z (neg_nonpos.mpr (hm a))]
        have hz2 : -m z.1.1 ≤ (z.2 : ℝ) := le_refl (-m a)
        rw [hz, (c i).pushFun_line]
        have hs : (((c i).slide m z).2 : ℝ) = -(m a + (c i).weight a) := by
          rw [(c i).slide_of_le m hm hm1 z hz2]
          change stretchLine (m a) ((c i).weight a) (-m a) = _
          rw [stretchLine_bottom (hm a), neg_add']
        have hle : (((c i).slide m z).2 : ℝ) ≤ 0 := by
          rw [hs, neg_nonpos]
          exact add_nonneg (hm a) ((c i).weight_nonneg a)
        rw [(c i).lineMap_neg _ hle, hs]
        rfl
      · have h0 := (c i).weight_eq_zero hc
        rw [h0, add_zero]
        by_cases hr : h a.1 ∈ Set.range ((c i).lineMap)
        · obtain ⟨z, hz⟩ := hr
          have h1 : (z.2 : ℝ) ≤ 0 ∨ 0 < (z.2 : ℝ) := le_or_gt _ _
          have hw : (c i).weight z.1.1 = 0 := by
            rcases h1 with h1 | h1
            · have h2 := congrArg Subtype.val hz
              rw [(c i).lineMap_neg z h1, e] at h2
              have h3 : z.1.1 = a := Subtype.ext (congrArg Prod.fst h2)
              rw [h3, h0]
            · have h2 := congrArg Subtype.val hz
              rw [(c i).lineMap_pos z h1.le, e] at h2
              have h3 : (c i).map (z.1, projIcc 0 1 zero_le_one (z.2 : ℝ)) = a.1 :=
                congrArg Prod.fst h2
              have h4 := ((c i).mem_iff _).mp (h3 ▸ a.2)
              have h5 := congrArg (fun q : I => (q : ℝ)) h4
              change (projIcc (0 : ℝ) 1 zero_le_one (z.2 : ℝ) : ℝ) = 0 at h5
              rw [projIcc_eq_of_mem h1.le z.2.2.2] at h5
              exact absurd h5 h1.ne'
          rw [← hz, (c i).pushFun_line, (c i).slide_still m hm z (.inl hw), hz, e]
        · rw [(c i).pushFun_of_not m hr, e]
    · change ((c i).pushFun m (h y)).1 = (y, 0)
      have e := hR' y hy
      have hr : h y ∉ Set.range ((c i).lineMap) := by
        rintro ⟨z, hz⟩
        refine hy (hR i ?_)
        have h2 := congrArg Subtype.val hz
        rw [e] at h2
        rcases le_or_gt (z.2 : ℝ) 0 with h1 | h1
        · rw [(c i).lineMap_neg z h1] at h2
          have h3 : z.1.1.1 = y := congrArg Prod.fst h2
          exact ⟨(z.1, 0), ((c i).zero z.1).trans h3⟩
        · rw [(c i).lineMap_pos z h1.le] at h2
          exact ⟨_, congrArg Prod.fst h2⟩
      rw [(c i).pushFun_of_not m hr, e]

theorem exists_collar_of_localCollars (hA : IsClosed A) {ι : Type*} [Fintype ι]
    (c : ι → LocalCollar A) (R : Set X) (hR : ∀ i, range (c i).map ⊆ R)
    (hsum : ∀ a : A, ∑ i, (c i).weight a = 1) : ∃ C : Collar A, range C.map ⊆ R := by
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA.isCompact
  have hL : ∀ a : A, ((Finset.univ : Finset ι).toList.map fun i => (c i).weight a).sum =
      1 := fun a => (Finset.sum_map_toList _ _).trans (hsum a)
  obtain ⟨h, m, hm, hmsum, hinj, hrange, hA', hR'⟩ :=
    exists_extendedMap hA c R hR Finset.univ.toList fun a => (hL a).le
  have hm1 : ∀ a, m a = 1 := fun a => (hmsum a).trans (hL a)
  have : CompactSpace (Extended A) :=
    isCompact_iff_compactSpace.mp (IsCompact.of_isClosed_subset
      (isCompact_univ.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 0))) (isClosed_extended hA)
      fun p hp => by
        refine ⟨mem_univ _, ?_⟩
        rcases hp with h0 | ⟨_, hI⟩
        · rw [h0]
          exact ⟨by norm_num, le_rfl⟩
        · exact hI)
  have hsurj : Surjective h := by
    intro p
    have hp : p ∈ LocalCollar.region m := by
      rcases p.2 with h0 | ⟨hpA, hI⟩
      · exact .inl h0
      · refine .inr ⟨hpA, ?_⟩
        rw [hm1]
        exact hI.1
    rwa [← hrange] at hp
  let e : X ≃ₜ Extended A := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective h ⟨hinj, hsurj⟩) h.continuous
  let k : A × I → Extended A := fun z => ⟨(z.1.1, (z.2 : ℝ) - 1),
    .inr ⟨z.1.2, by linarith [z.2.2.1], by linarith [z.2.2.2]⟩⟩
  have hk : Continuous k := ((continuous_subtype_val.comp continuous_fst).prodMk
    ((continuous_subtype_val.comp continuous_snd).sub continuous_const)).subtype_mk _
  have hkinj : Injective k := by
    intro z w hzw
    have h1 := congrArg Subtype.val hzw
    refine Prod.ext (Subtype.ext (congrArg Prod.fst h1)) (Subtype.ext ?_)
    exact sub_left_inj.mp (congrArg Prod.snd h1)
  have hkc : IsClosedEmbedding k := hk.isClosedEmbedding hkinj
  have hC : IsClosedEmbedding fun z => e.symm (k z) := e.symm.isClosedEmbedding.comp hkc
  refine ⟨⟨fun z => e.symm (k z), hC, fun a => ?_, ?_⟩, ?_⟩
  · refine e.injective ((e.apply_symm_apply _).trans (Subtype.ext ?_))
    change (a.1, (0 : ℝ) - 1) = (h a.1).1
    rw [hA', hm1, zero_sub]
  · have himage : (fun z => e.symm (k z)) '' {z | (z.2 : ℝ) < 1} =
        h ⁻¹' {p | p.1.2 < 0} := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        change (e (e.symm (k z))).1.2 < 0
        rw [e.apply_symm_apply]
        exact sub_neg.mpr hz
      · intro hx
        change (h x).1.2 < 0 at hx
        rcases (h x).2 with h0 | ⟨hpA, hI⟩
        · exact absurd h0 hx.ne
        have h1 : (h x).1.2 + 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hI.1], by linarith⟩
        refine ⟨(⟨_, hpA⟩, ⟨_, h1⟩), by
          change (h x).1.2 + 1 < 1
          linarith, e.injective ((e.apply_symm_apply _).trans (Subtype.ext ?_))⟩
        change ((h x).1.1, (h x).1.2 + 1 - 1) = (h x).1
        rw [add_sub_cancel_right]
    rw [himage]
    exact (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const).preimage
      h.continuous
  · rintro _ ⟨z, rfl⟩
    change e.symm (k z) ∈ R
    by_contra hR0
    have h1 := hR' _ hR0
    have h2 : h (e.symm (k z)) = k z := e.apply_symm_apply _
    rw [h2] at h1
    have h3 : z.1.1 = e.symm (k z) := congrArg Prod.fst h1
    obtain ⟨i, hi⟩ : ∃ i, (c i).weight z.1 ≠ 0 := by
      by_contra hall
      push Not at hall
      have := hsum z.1
      rw [Finset.sum_eq_zero fun i _ => hall i] at this
      exact zero_ne_one this
    have hz : z.1 ∈ (c i).core := (c i).support_subset (subset_closure hi)
    refine hR0 ?_
    rw [← h3]
    exact hR i ⟨(⟨z.1, hz⟩, 0), (c i).zero _⟩

theorem exists_collar_of_locally (hA : IsClosed A) (R : Set X)
    (h : ∀ a : A, ∃ (U K : Set A), IsOpen U ∧ a ∈ U ∧ U ⊆ K ∧ IsCompact K ∧
      ∃ κ : C(K × I, X), Injective κ ∧ (∀ z : K, κ (z, 0) = z.1.1) ∧
        (∀ z : K × I, κ z ∈ A ↔ z.2 = 0) ∧
        IsOpen (κ '' {z | z.1.1 ∈ U ∧ (z.2 : ℝ) < 1}) ∧ range κ ⊆ R) :
    ∃ C : Collar A, range C.map ⊆ R := by
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA.isCompact
  choose U K hUo haU hUK hKc κ hinj hzero hmem hopen hR using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (U := fun a => U a) hUo
    fun a _ => mem_iUnion.mpr ⟨a, haU a⟩
  obtain ⟨φ, hφ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ (ι := t)
    (fun i => U i.1) (fun i => hUo _) (fun a ha => by
      obtain ⟨i, hi, hai⟩ := mem_iUnion₂.mp (ht ha)
      exact mem_iUnion.mpr ⟨⟨i, hi⟩, hai⟩)
  have hsup : ∀ i : t, closure (support (φ i)) ⊆ U i.1 := fun i => hφ i
  let c : t → LocalCollar A := fun i =>
    { weight := φ i
      weight_nonneg := φ.nonneg i
      core := K i.1
      isCompact_core := hKc _
      support_subset := (hsup i).trans (hUK _)
      map := κ i.1
      injective := hinj _
      zero := hzero _
      mem_iff := hmem _
      isOpen := by
        have : CompactSpace (K i.1) := isCompact_iff_compactSpace.mp (hKc _)
        have hW : IsOpen {a : A | 0 < φ i a} := isOpen_lt continuous_const (φ i).continuous
        obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.mp hW
        have hOmem : ∀ a : A, a.1 ∈ O ↔ 0 < φ i a := fun a => by
          change a ∈ Subtype.val ⁻¹' O ↔ _
          rw [hOW]
          rfl
        have hWU : ∀ a : A, 0 < φ i a → a ∈ U i.1 := fun a ha =>
          hsup i (subset_closure ha.ne')
        set N := κ i.1 '' {z | z.1.1 ∈ U i.1 ∧ (z.2 : ℝ) < 1} with hN
        set D := κ i.1 '' {z | φ i z.1.1 = 0} with hD
        have hDc : IsClosed D := ((isClosed_eq ((φ i).continuous.comp
          (continuous_subtype_val.comp continuous_fst)) continuous_const).isCompact.image
            (κ i.1).continuous).isClosed
        have e : κ i.1 '' {z | 0 < φ i z.1.1 ∧ (z.2 : ℝ) < 1} = N \ D := by
          ext x
          constructor
          · rintro ⟨z, ⟨hw, h1⟩, rfl⟩
            refine ⟨⟨z, ⟨hWU _ hw, h1⟩, rfl⟩, fun ⟨w, hw0, he⟩ => ?_⟩
            have h2 := hinj _ he
            rw [h2] at hw0
            exact hw.ne' hw0
          · rintro ⟨⟨z, ⟨_, h1⟩, rfl⟩, hD'⟩
            refine ⟨z, ⟨lt_of_le_of_ne (φ.nonneg i _) fun h0 => ?_, h1⟩, rfl⟩
            exact hD' ⟨z, h0.symm, rfl⟩
        rw [e]
        exact (hopen i.1).sdiff hDc }
  refine exists_collar_of_localCollars hA c R (fun i => hR _) fun a => ?_
  have h1 := φ.sum_eq_one (mem_univ a)
  rwa [finsum_eq_sum_of_fintype] at h1

end Novikov.LefschetzDuality
