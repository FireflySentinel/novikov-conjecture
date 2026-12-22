module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section

noncomputable section

open Set Topology Function

namespace Novikov

variable {K E : Type} [TopologicalSpace K] [TopologicalSpace E] {k : ℕ}

structure RadialChart (π : E → K) (s : K → E) (k : ℕ) where
  base : Set K
  isOpen_base : IsOpen base
  equiv : (π ⁻¹' base) ≃ₜ base × (Fin k → ℝ)
  projection : ∀ z, ((equiv z).1 : K) = π z.1
  zero : ∀ b : base, ∃ h : s b.1 ∈ π ⁻¹' base, equiv ⟨s b.1, h⟩ = (b, 0)

namespace RadialChart

variable {π : E → K} {s : K → E} (c : RadialChart π s k)

theorem projection_symm (b : c.base) (v : Fin k → ℝ) : π (c.equiv.symm (b, v)).1 = b.1 := by
  have h := c.projection (c.equiv.symm (b, v))
  rw [c.equiv.apply_symm_apply] at h
  exact h.symm

def coordinate (z : E) (h : π z ∈ c.base) : Fin k → ℝ := (c.equiv ⟨z, h⟩).2

theorem equiv_eq (z : E) (h : π z ∈ c.base) :
    c.equiv ⟨z, h⟩ = (⟨π z, h⟩, c.coordinate z h) :=
  Prod.ext (Subtype.ext (c.projection ⟨z, h⟩)) rfl

theorem symm_coordinate (z : E) (h : π z ∈ c.base) :
    (c.equiv.symm (⟨π z, h⟩, c.coordinate z h)).1 = z := by
  rw [← c.equiv_eq z h, c.equiv.symm_apply_apply]

theorem coordinate_symm (b : c.base) (v : Fin k → ℝ) (h : π (c.equiv.symm (b, v)).1 ∈ c.base) :
    c.coordinate (c.equiv.symm (b, v)).1 h = v := by
  have e : (⟨(c.equiv.symm (b, v)).1, h⟩ : π ⁻¹' c.base) = c.equiv.symm (b, v) := rfl
  unfold coordinate
  rw [e, c.equiv.apply_symm_apply]

variable (μ : K → ℝ)

open Classical in
def push (a : ℝ) (z : E) : E :=
  if h : π z ∈ c.base then
    (c.equiv.symm (⟨π z, h⟩, (1 + a * μ (π z)) • c.coordinate z h)).1
  else z

theorem projection_push (a : ℝ) (z : E) : π (c.push μ a z) = π z := by
  unfold push
  split
  · exact c.projection_symm _ _
  · rfl

theorem push_of_mem (a : ℝ) (z : E) (h : π z ∈ c.base) :
    c.push μ a z = (c.equiv.symm (⟨π z, h⟩, (1 + a * μ (π z)) • c.coordinate z h)).1 :=
  dite_eq_left h

theorem coordinate_push (a : ℝ) (z : E) (h : π z ∈ c.base)
    (h' : π (c.push μ a z) ∈ c.base) :
    c.coordinate (c.push μ a z) h' = (1 + a * μ (π z)) • c.coordinate z h := by
  have e : (⟨c.push μ a z, h'⟩ : π ⁻¹' c.base) =
      c.equiv.symm (⟨π z, h⟩, (1 + a * μ (π z)) • c.coordinate z h) :=
    Subtype.ext (c.push_of_mem μ a z h)
  unfold coordinate
  rw [e, c.equiv.apply_symm_apply]
  rfl

theorem push_eq_self (a : ℝ) (z : E) (h : μ (π z) = 0) : c.push μ a z = z := by
  by_cases hz : π z ∈ c.base
  · rw [c.push_of_mem μ a z hz, h, mul_zero, add_zero, one_smul, c.symm_coordinate]
  · exact dite_eq_right hz

theorem continuous_push [T2Space K] (hμc : Continuous μ) (C : Set K) (hC : IsClosed C)
    (hCb : C ⊆ c.base) (hsupp : ∀ b ∉ C, μ b = 0) (hπ : Continuous π) :
    Continuous fun p : {a : ℝ // 0 ≤ a} × E => c.push μ p.1.1 p.2 := by
  let W₁ : Set ({a : ℝ // 0 ≤ a} × E) := (fun p => π p.2) ⁻¹' c.base
  let W₂ : Set ({a : ℝ // 0 ≤ a} × E) := (fun p => π p.2) ⁻¹' Cᶜ
  have h₁ : IsOpen W₁ := c.isOpen_base.preimage (hπ.comp continuous_snd)
  have h₂ : IsOpen W₂ := hC.isOpen_compl.preimage (hπ.comp continuous_snd)
  refine continuous_iff_continuousAt.mpr fun p => ?_
  by_cases hp : π p.2 ∈ C
  · refine ContinuousOn.continuousAt (s := W₁) ?_ (h₁.mem_nhds (hCb hp))
    rw [continuousOn_iff_continuous_domRestrict]
    let Z : W₁ → π ⁻¹' c.base := fun q => ⟨q.1.2, q.2⟩
    have hZ : Continuous Z := (continuous_snd.comp continuous_subtype_val).subtype_mk _
    have hm : Continuous fun q : W₁ => 1 + q.1.1.1 * μ (π q.1.2) :=
      continuous_const.add ((continuous_subtype_val.comp
        (continuous_fst.comp continuous_subtype_val)).mul
          (hμc.comp (hπ.comp (continuous_snd.comp continuous_subtype_val))))
    have he := c.equiv.continuous.comp hZ
    have hF : Continuous fun q : W₁ => c.equiv.symm ((c.equiv (Z q)).1,
        (1 + q.1.1.1 * μ (π q.1.2)) • (c.equiv (Z q)).2) :=
      c.equiv.symm.continuous.comp
        ((continuous_fst.comp he).prodMk (hm.smul (continuous_snd.comp he)))
    refine (continuous_subtype_val.comp hF).congr fun q => ?_
    change (c.equiv.symm ((c.equiv (Z q)).1, (1 + q.1.1.1 * μ (π q.1.2)) • (c.equiv (Z q)).2)).1 =
      c.push μ q.1.1.1 q.1.2
    have e : (c.equiv (Z q)).1 = ⟨π q.1.2, q.2⟩ := Subtype.ext (c.projection (Z q))
    rw [c.push_of_mem μ _ _ q.2, e]
    rfl
  · have h : ContinuousOn (fun q : {a : ℝ // 0 ≤ a} × E => q.2) W₂ := continuousOn_snd
    refine (h.congr fun q hq => ?_).continuousAt (h₂.mem_nhds hp)
    exact c.push_eq_self μ _ _ (hsupp _ hq)

open Classical in
def unpush (a : ℝ) (z : E) : E :=
  if h : π z ∈ c.base then
    (c.equiv.symm (⟨π z, h⟩, (1 + a * μ (π z))⁻¹ • c.coordinate z h)).1
  else z

theorem projection_unpush (a : ℝ) (z : E) : π (c.unpush μ a z) = π z := by
  unfold unpush
  split
  · exact c.projection_symm _ _
  · rfl

theorem unpush_eq_self (a : ℝ) (z : E) (h : μ (π z) = 0) : c.unpush μ a z = z := by
  by_cases hz : π z ∈ c.base
  · unfold unpush
    rw [dite_eq_left hz, h, mul_zero, add_zero, inv_one, one_smul, c.symm_coordinate]
  · exact dite_eq_right hz

theorem push_unpush (a : ℝ) (z : E) (ha : 1 + a * μ (π z) ≠ 0) :
    c.push μ a (c.unpush μ a z) = z := by
  by_cases hz : π z ∈ c.base
  · have h' : π (c.unpush μ a z) ∈ c.base := by rwa [c.projection_unpush]
    have e : c.coordinate (c.unpush μ a z) h' = (1 + a * μ (π z))⁻¹ • c.coordinate z hz := by
      have e₁ : (⟨c.unpush μ a z, h'⟩ : π ⁻¹' c.base) =
          c.equiv.symm (⟨π z, hz⟩, (1 + a * μ (π z))⁻¹ • c.coordinate z hz) :=
        Subtype.ext (dite_eq_left hz)
      unfold coordinate
      rw [e₁, c.equiv.apply_symm_apply]
      rfl
    rw [c.push_of_mem μ _ _ h', e]
    have e₂ : (⟨π (c.unpush μ a z), h'⟩ : c.base) = ⟨π z, hz⟩ :=
      Subtype.ext (c.projection_unpush μ a z)
    rw [e₂, c.projection_unpush, smul_inv_smul₀ ha, c.symm_coordinate]
  · have e : c.unpush μ a z = z := dite_eq_right hz
    rw [e]
    exact dite_eq_right hz

theorem unpush_push (a : ℝ) (z : E) (ha : 1 + a * μ (π z) ≠ 0) :
    c.unpush μ a (c.push μ a z) = z := by
  by_cases hz : π z ∈ c.base
  · have h' : π (c.push μ a z) ∈ c.base := by rwa [c.projection_push]
    have e := c.coordinate_push μ a z hz h'
    have e₂ : (⟨π (c.push μ a z), h'⟩ : c.base) = ⟨π z, hz⟩ :=
      Subtype.ext (c.projection_push μ a z)
    unfold unpush
    rw [dite_eq_left h', e, e₂, c.projection_push, inv_smul_smul₀ ha, c.symm_coordinate]
  · have e : c.push μ a z = z := dite_eq_right hz
    rw [e]
    exact dite_eq_right hz

theorem continuous_unpush [T2Space K] (hμ : ∀ b, 0 ≤ μ b) (hμc : Continuous μ) (C : Set K)
    (hC : IsClosed C) (hCb : C ⊆ c.base) (hsupp : ∀ b ∉ C, μ b = 0) (hπ : Continuous π) :
    Continuous fun p : {a : ℝ // 0 ≤ a} × E => c.unpush μ p.1.1 p.2 := by
  let W₁ : Set ({a : ℝ // 0 ≤ a} × E) := (fun p => π p.2) ⁻¹' c.base
  let W₂ : Set ({a : ℝ // 0 ≤ a} × E) := (fun p => π p.2) ⁻¹' Cᶜ
  have h₁ : IsOpen W₁ := c.isOpen_base.preimage (hπ.comp continuous_snd)
  have h₂ : IsOpen W₂ := hC.isOpen_compl.preimage (hπ.comp continuous_snd)
  refine continuous_iff_continuousAt.mpr fun p => ?_
  by_cases hp : π p.2 ∈ C
  · refine ContinuousOn.continuousAt (s := W₁) ?_ (h₁.mem_nhds (hCb hp))
    rw [continuousOn_iff_continuous_domRestrict]
    let Z : W₁ → π ⁻¹' c.base := fun q => ⟨q.1.2, q.2⟩
    have hZ : Continuous Z := (continuous_snd.comp continuous_subtype_val).subtype_mk _
    have hm : Continuous fun q : W₁ => (1 + q.1.1.1 * μ (π q.1.2))⁻¹ := by
      refine (continuous_const.add ((continuous_subtype_val.comp
        (continuous_fst.comp continuous_subtype_val)).mul
          (hμc.comp (hπ.comp (continuous_snd.comp continuous_subtype_val))))).inv₀ fun q => ?_
      exact (add_pos_of_pos_of_nonneg one_pos (mul_nonneg q.1.1.2 (hμ _))).ne'
    have he := c.equiv.continuous.comp hZ
    have hF : Continuous fun q : W₁ => c.equiv.symm ((c.equiv (Z q)).1,
        (1 + q.1.1.1 * μ (π q.1.2))⁻¹ • (c.equiv (Z q)).2) :=
      c.equiv.symm.continuous.comp
        ((continuous_fst.comp he).prodMk (hm.smul (continuous_snd.comp he)))
    refine (continuous_subtype_val.comp hF).congr fun q => ?_
    change (c.equiv.symm ((c.equiv (Z q)).1,
      (1 + q.1.1.1 * μ (π q.1.2))⁻¹ • (c.equiv (Z q)).2)).1 = c.unpush μ q.1.1.1 q.1.2
    have e : (c.equiv (Z q)).1 = ⟨π q.1.2, q.2⟩ := Subtype.ext (c.projection (Z q))
    unfold unpush
    rw [dite_eq_left (show π q.1.2 ∈ c.base from q.2), e]
    rfl
  · have h : ContinuousOn (fun q : {a : ℝ // 0 ≤ a} × E => q.2) W₂ := continuousOn_snd
    refine (h.congr fun q hq => ?_).continuousAt (h₂.mem_nhds hp)
    exact c.unpush_eq_self μ _ _ (hsupp _ hq)

end RadialChart

theorem exists_transfer_radius {π : E → K} {s : K → E} (c d : RadialChart π s k) [T2Space K]
    (C : Set K) (hC : IsCompact C) (hCc : C ⊆ c.base) (hCd : C ⊆ d.base) (R : ℝ) :
    ∃ R' : ℝ, ∀ z (hzc : π z ∈ c.base) (hzd : π z ∈ d.base), π z ∈ C → R' < ‖c.coordinate z hzc‖ →
      R < ‖d.coordinate z hzd‖ := by
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let F : C × Metric.closedBall (0 : Fin k → ℝ) (max R 0) → ℝ := fun p =>
    ‖(c.equiv ⟨(d.equiv.symm (⟨p.1.1, hCd p.1.2⟩, p.2.1)).1, by
      change π _ ∈ c.base
      rw [d.projection_symm]
      exact hCc p.1.2⟩).2‖
  have hF : Continuous F := by
    refine continuous_norm.comp (continuous_snd.comp (c.equiv.continuous.comp
      (Continuous.subtype_mk (continuous_subtype_val.comp (d.equiv.symm.continuous.comp ?_)) _)))
    exact (Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _).prodMk
      (continuous_subtype_val.comp continuous_snd)
  have : CompactSpace (Metric.closedBall (0 : Fin k → ℝ) (max R 0)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨M, hM⟩ := (isCompact_range hF).bddAbove
  refine ⟨M, fun z hzc hzd hz h => ?_⟩
  by_contra hcon
  have hv : d.coordinate z hzd ∈ Metric.closedBall (0 : Fin k → ℝ) (max R 0) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_trans (not_lt.mp hcon) (le_max_left _ _)
  have h₁ := hM (mem_range_self (⟨π z, hz⟩, ⟨_, hv⟩) (f := F))
  have e : (d.equiv.symm (⟨π z, hzd⟩, d.coordinate z hzd)).1 = z := d.symm_coordinate z hzd
  have h₂ : F (⟨π z, hz⟩, ⟨_, hv⟩) = ‖c.coordinate z hzc‖ := by
    change ‖(c.equiv ⟨(d.equiv.symm (⟨π z, _⟩, d.coordinate z hzd)).1, _⟩).2‖ = _
    unfold RadialChart.coordinate
    exact congrArg (fun w : π ⁻¹' c.base => ‖(c.equiv w).2‖) (Subtype.ext e)
  rw [h₂] at h₁
  exact absurd h (not_lt.mpr h₁)

theorem exists_positive_radius {π : E → K} {s : K → E} (c d : RadialChart π s k) [T2Space K]
    (C : Set K) (hC : IsCompact C) (hCc : C ⊆ c.base) (hCd : C ⊆ d.base) (δ : ℝ) (hδ : 0 < δ) :
    ∃ δ' > 0, ∀ z (hzc : π z ∈ c.base) (hzd : π z ∈ d.base), π z ∈ C → δ ≤ ‖c.coordinate z hzc‖ →
      δ' ≤ ‖d.coordinate z hzd‖ := by
  let G : C × (Fin k → ℝ) → ℝ := fun p =>
    ‖(c.equiv ⟨(d.equiv.symm (⟨p.1.1, hCd p.1.2⟩, p.2)).1, by
      change π _ ∈ c.base
      rw [d.projection_symm]
      exact hCc p.1.2⟩).2‖
  have hG : Continuous G := by
    refine continuous_norm.comp (continuous_snd.comp (c.equiv.continuous.comp
      (Continuous.subtype_mk (continuous_subtype_val.comp (d.equiv.symm.continuous.comp ?_)) _)))
    exact (Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _).prodMk
      continuous_snd
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  have key (z : E) (hzc : π z ∈ c.base) (hzd : π z ∈ d.base) (hz : π z ∈ C) :
      G (⟨π z, hz⟩, d.coordinate z hzd) = ‖c.coordinate z hzc‖ := by
    change ‖(c.equiv ⟨(d.equiv.symm (⟨π z, _⟩, d.coordinate z hzd)).1, _⟩).2‖ = _
    unfold RadialChart.coordinate
    exact congrArg (fun w : π ⁻¹' c.base => ‖(c.equiv w).2‖) (Subtype.ext (d.symm_coordinate z hzd))
  have h0 (b : C) : G (b, 0) = 0 := by
    obtain ⟨hd, ed⟩ := d.zero ⟨b.1, hCd b.2⟩
    obtain ⟨hc, ec⟩ := c.zero ⟨b.1, hCc b.2⟩
    have e : (d.equiv.symm (⟨b.1, hCd b.2⟩, 0)).1 = s b.1 := by
      rw [← ed, d.equiv.symm_apply_apply]
    change ‖(c.equiv ⟨(d.equiv.symm (⟨b.1, hCd b.2⟩, 0)).1, _⟩).2‖ = 0
    rw [show (⟨(d.equiv.symm (⟨b.1, hCd b.2⟩, 0)).1, by rw [e]; exact hc⟩ : π ⁻¹' c.base) =
      ⟨s b.1, hc⟩ from Subtype.ext e, ec]
    exact norm_zero
  have hopen : IsOpen (G ⁻¹' Iio δ) := isOpen_Iio.preimage hG
  have hsub : (univ : Set C) ×ˢ ({0} : Set (Fin k → ℝ)) ⊆ G ⁻¹' Iio δ := by
    rintro ⟨b, v⟩ ⟨-, hv⟩
    change v = 0 at hv
    change G (b, v) < δ
    rw [hv, h0]
    exact hδ
  obtain ⟨U, V, -, hV, hUu, h0V, hUV⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    hopen hsub
  obtain ⟨δ', hδ', hball⟩ := Metric.isOpen_iff.mp hV 0 (h0V rfl)
  refine ⟨δ', hδ', fun z hzc hzd hz h => ?_⟩
  by_contra hcon
  have hv : d.coordinate z hzd ∈ V := hball (by
    rw [Metric.mem_ball, dist_zero_right]
    exact not_le.mp hcon)
  have h₁ : G (⟨π z, hz⟩, d.coordinate z hzd) < δ := hUV ⟨hUu (mem_univ _), hv⟩
  rw [key z hzc hzd hz] at h₁
  exact absurd h (not_le.mpr h₁)

structure RadialAtlas (π : E → K) (s : K → E) (k m : ℕ) where
  chart : Fin m → RadialChart π s k
  weight : Fin m → C(K, ℝ)
  support : Fin m → Set K
  isCompact_support : ∀ j, IsCompact (support j)
  support_subset : ∀ j, support j ⊆ (chart j).base
  weight_nonneg : ∀ j b, 0 ≤ weight j b
  weight_zero : ∀ j, ∀ b ∉ support j, weight j b = 0
  weight_large : ∀ b, ∃ j, 1 / (m : ℝ) ≤ weight j b

namespace RadialAtlas

variable {π : E → K} {s : K → E} {m : ℕ} (A : RadialAtlas π s k m)

def pushList (l : List (Fin m)) (a : ℝ) (z : E) : E :=
  l.foldl (fun w j => (A.chart j).push (A.weight j) a w) z

def unpushList (l : List (Fin m)) (a : ℝ) (z : E) : E :=
  l.foldr (fun j w => (A.chart j).unpush (A.weight j) a w) z

theorem projection_pushList (l : List (Fin m)) (a : ℝ) (z : E) : π (A.pushList l a z) = π z := by
  induction l generalizing z with
  | nil => rfl
  | cons j l ih => exact (ih _).trans ((A.chart j).projection_push _ _ _)

theorem factor_ne_zero (j : Fin m) {a : ℝ} (ha : 0 ≤ a) (b : K) : 1 + a * A.weight j b ≠ 0 :=
  (add_pos_of_pos_of_nonneg one_pos (mul_nonneg ha (A.weight_nonneg j b))).ne'

theorem unpushList_pushList (l : List (Fin m)) {a : ℝ} (ha : 0 ≤ a) (z : E) :
    A.unpushList l a (A.pushList l a z) = z := by
  induction l generalizing z with
  | nil => rfl
  | cons j l ih =>
    change (A.chart j).unpush (A.weight j) a (A.unpushList l a (A.pushList l a
      ((A.chart j).push (A.weight j) a z))) = z
    rw [ih, (A.chart j).unpush_push _ _ _ (A.factor_ne_zero j ha _)]

theorem pushList_unpushList (l : List (Fin m)) {a : ℝ} (ha : 0 ≤ a) (z : E) :
    A.pushList l a (A.unpushList l a z) = z := by
  induction l generalizing z with
  | nil => rfl
  | cons j l ih =>
    change A.pushList l a ((A.chart j).push (A.weight j) a
      ((A.chart j).unpush (A.weight j) a (A.unpushList l a z))) = z
    rw [(A.chart j).push_unpush _ _ _ (A.factor_ne_zero j ha _), ih]

variable [T2Space K]

theorem continuous_pushList (hπ : Continuous π) (l : List (Fin m)) :
    Continuous fun p : {a : ℝ // 0 ≤ a} × E => A.pushList l p.1.1 p.2 := by
  induction l with
  | nil => exact continuous_snd
  | cons j l ih =>
    exact ih.comp (continuous_fst.prodMk ((A.chart j).continuous_push (A.weight j)
      (A.weight j).continuous (A.support j) (A.isCompact_support j).isClosed (A.support_subset j)
      (A.weight_zero j) hπ))

theorem continuous_unpushList (hπ : Continuous π) (l : List (Fin m)) :
    Continuous fun p : {a : ℝ // 0 ≤ a} × E => A.unpushList l p.1.1 p.2 := by
  induction l with
  | nil => exact continuous_snd
  | cons j l ih =>
    exact ((A.chart j).continuous_unpush (A.weight j) (A.weight_nonneg j) (A.weight j).continuous
      (A.support j) (A.isCompact_support j).isClosed (A.support_subset j) (A.weight_zero j)
      hπ).comp (continuous_fst.prodMk ih)

def Far (T : ℝ) (z : E) : Prop :=
  ∀ j, π z ∈ A.support j → ∀ h : π z ∈ (A.chart j).base, T ≤ ‖(A.chart j).coordinate z h‖

def Somewhere (T : ℝ) (z : E) : Prop :=
  ∃ j, π z ∈ A.support j ∧ ∃ h : π z ∈ (A.chart j).base, T ≤ ‖(A.chart j).coordinate z h‖

theorem exists_far_of_somewhere (T : ℝ) : ∃ T', ∀ z, A.Somewhere T' z → A.Far T z := by
  have h (p : Fin m × Fin m) := exists_transfer_radius (A.chart p.1) (A.chart p.2)
    (A.support p.1 ∩ A.support p.2)
    ((A.isCompact_support p.1).inter (A.isCompact_support p.2))
    (inter_subset_left.trans (A.support_subset p.1))
    (inter_subset_right.trans (A.support_subset p.2)) T
  choose R hR using h
  obtain ⟨M, hM⟩ := (Set.finite_range R).bddAbove
  refine ⟨M + 1, fun z ⟨i, hi, hib, hT⟩ j hj hjb => ?_⟩
  have h₁ : R (i, j) < ‖(A.chart i).coordinate z hib‖ :=
    lt_of_le_of_lt (hM (mem_range_self (i, j))) (lt_of_lt_of_le (lt_add_one M) hT)
  exact (hR (i, j) z hib hjb ⟨hi, hj⟩ h₁).le

theorem exists_far_positive (δ : ℝ) (hδ : 0 < δ) :
    ∃ δ' > 0, ∀ z, A.Somewhere δ z → A.Far δ' z := by
  have h (p : Fin m × Fin m) := exists_positive_radius (A.chart p.1) (A.chart p.2)
    (A.support p.1 ∩ A.support p.2)
    ((A.isCompact_support p.1).inter (A.isCompact_support p.2))
    (inter_subset_left.trans (A.support_subset p.1))
    (inter_subset_right.trans (A.support_subset p.2)) δ hδ
  choose d hd hR using h
  have hfin : ∀ S : Finset (Fin m × Fin m), ∃ δ' > 0, ∀ p ∈ S, δ' ≤ d p := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1, one_pos, fun _ hp => absurd hp (Finset.notMem_empty _)⟩
    | insert a S _ ih =>
      obtain ⟨e, he, h⟩ := ih
      refine ⟨min (d a) e, lt_min (hd a) he, fun p hp => ?_⟩
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (h p hp)
  obtain ⟨δ', hδ', h⟩ := hfin Finset.univ
  refine ⟨δ', hδ', fun z ⟨i, hi, hib, hT⟩ j hj hjb => ?_⟩
  exact le_trans (h (i, j) (Finset.mem_univ _)) (hR (i, j) z hib hjb ⟨hi, hj⟩ hT)

omit [T2Space K] in
theorem norm_le_norm_push (j : Fin m) {a : ℝ} (ha : 0 ≤ a) (z : E) (h : π z ∈ (A.chart j).base)
    (h' : π ((A.chart j).push (A.weight j) a z) ∈ (A.chart j).base) :
    (1 + a * A.weight j (π z)) * ‖(A.chart j).coordinate z h‖ =
      ‖(A.chart j).coordinate ((A.chart j).push (A.weight j) a z) h'‖ := by
  rw [(A.chart j).coordinate_push (A.weight j) a z h h', norm_smul, Real.norm_of_nonneg]
  exact add_nonneg zero_le_one (mul_nonneg ha (A.weight_nonneg j _))

omit [T2Space K] in
theorem somewhere_push (j : Fin m) {a : ℝ} (ha : 0 ≤ a) (T T' : ℝ)
    (hT : ∀ z, A.Somewhere T' z → A.Far T z) (hTT : ∀ z, A.Somewhere T' z → A.Somewhere T z)
    (z : E) (hz : A.Somewhere T' z) : A.Somewhere T ((A.chart j).push (A.weight j) a z) := by
  by_cases hw : A.weight j (π z) = 0
  · rw [(A.chart j).push_eq_self _ _ _ hw]
    exact hTT z hz
  · have hs : π z ∈ A.support j := by
      by_contra h
      exact hw (A.weight_zero j _ h)
    have hb : π z ∈ (A.chart j).base := A.support_subset j hs
    have hp : π ((A.chart j).push (A.weight j) a z) = π z := (A.chart j).projection_push _ _ _
    refine ⟨j, hp ▸ hs, hp ▸ hb, ?_⟩
    refine le_trans (hT z hz j hs hb) (le_trans ?_
      (A.norm_le_norm_push j ha z hb (hp ▸ hb)).le)
    exact le_mul_of_one_le_left (norm_nonneg _)
      (le_add_of_nonneg_right (mul_nonneg ha (A.weight_nonneg j _)))

theorem exists_somewhere_pushList (T : ℝ) (n : ℕ) : ∃ T', ∀ l : List (Fin m), l.length = n →
    ∀ a : ℝ, 0 ≤ a → ∀ z, A.Somewhere T' z → A.Somewhere T (A.pushList l a z) := by
  induction n with
  | zero =>
    refine ⟨T, fun l hl a _ z hz => ?_⟩
    rw [List.length_eq_zero_iff.mp hl]
    exact hz
  | succ n ih =>
    obtain ⟨T₁, h₁⟩ := ih
    obtain ⟨T₂, h₂⟩ := A.exists_far_of_somewhere T₁
    refine ⟨max T₂ T₁, fun l hl a ha z hz => ?_⟩
    obtain ⟨j, l', rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    have mono : ∀ (u v : ℝ) w, u ≤ v → A.Somewhere v w → A.Somewhere u w :=
      fun u v w huv ⟨i, hi, hib, h⟩ => ⟨i, hi, hib, le_trans huv h⟩
    refine h₁ l' (Nat.succ_injective hl) a ha _ (A.somewhere_push j ha T₁ (max T₂ T₁)
      (fun w hw => h₂ w (mono _ _ w (le_max_left _ _) hw))
      (fun w hw => mono _ _ w (le_max_right _ _) hw) z hz)

theorem exists_far_pushList (T δ : ℝ) (hδ : 0 < δ) (hm : 0 < m) :
    ∃ a₀ : ℝ, 0 ≤ a₀ ∧ ∀ a, a₀ ≤ a → ∀ z, A.Somewhere δ z →
      A.Far T (A.pushList (List.finRange m) a z) := by
  obtain ⟨T₁, h₁⟩ := A.exists_far_of_somewhere T
  have hlow : ∀ n : ℕ, ∃ d > 0, ∀ l : List (Fin m), l.length = n → ∀ a : ℝ, 0 ≤ a → ∀ z,
      A.Somewhere δ z → A.Somewhere d (A.pushList l a z) := by
    intro n
    induction n generalizing δ with
    | zero =>
      refine ⟨δ, hδ, fun l hl a _ z hz => ?_⟩
      rw [List.length_eq_zero_iff.mp hl]
      exact hz
    | succ n ih =>
      obtain ⟨d, hd, h⟩ := A.exists_far_positive δ hδ
      obtain ⟨e, he, h'⟩ := ih (min d δ) (lt_min hd hδ)
      refine ⟨e, he, fun l hl a ha z hz => ?_⟩
      obtain ⟨j, l', rfl⟩ := List.exists_cons_of_length_eq_add_one hl
      have mono : ∀ (u v : ℝ) w, u ≤ v → A.Somewhere v w → A.Somewhere u w :=
        fun u v w huv ⟨i, hi, hib, h⟩ => ⟨i, hi, hib, le_trans huv h⟩
      refine h' l' (Nat.succ_injective hl) a ha _ (A.somewhere_push j ha (min d δ) δ
        (fun w hw i hi hib => le_trans (min_le_left _ _) (h w hw i hi hib))
        (fun w hw => mono _ _ w (min_le_right _ _) hw) z hz)
  have key (j : Fin m) : ∃ a₀ : ℝ, 0 ≤ a₀ ∧ ∀ a, a₀ ≤ a → ∀ z, A.Somewhere δ z →
      1 / (m : ℝ) ≤ A.weight j (π z) → A.Far T (A.pushList (List.finRange m) a z) := by
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (List.mem_finRange j)
    obtain ⟨d, hd, hdl⟩ := hlow l₁.length
    obtain ⟨d', hd', hfar⟩ := A.exists_far_positive d hd
    obtain ⟨M, hM⟩ := A.exists_somewhere_pushList T₁ l₂.length
    refine ⟨max 0 (M * m / d'), le_max_left _ _, fun a ha z hz hw => ?_⟩
    have ha0 : 0 ≤ a := le_trans (le_max_left _ _) ha
    let w := A.pushList l₁ a z
    have hwp : π w = π z := A.projection_pushList _ _ _
    have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hs : π z ∈ A.support j := by
      by_contra h
      rw [A.weight_zero j _ h] at hw
      exact absurd hw (not_le.mpr (one_div_pos.mpr hmpos))
    have hsw : π w ∈ A.support j := hwp ▸ hs
    have hbw : π w ∈ (A.chart j).base := A.support_subset j hsw
    have hdw : d' ≤ ‖(A.chart j).coordinate w hbw‖ :=
      hfar w (hdl l₁ rfl a ha0 z hz) j hsw hbw
    let v := (A.chart j).push (A.weight j) a w
    have hvp : π v = π w := (A.chart j).projection_push _ _ _
    have hsv : A.Somewhere M v := by
      refine ⟨j, hvp ▸ hsw, hvp ▸ hbw, ?_⟩
      refine le_trans ?_ (A.norm_le_norm_push j ha0 w hbw (hvp ▸ hbw)).le
      have h₂ : M * m / d' ≤ a := le_trans (le_max_right _ _) ha
      have h₃ : M ≤ a / m * d' := by
        rw [div_le_iff₀ hd'] at h₂
        rw [div_mul_eq_mul_div, le_div_iff₀ hmpos]
        exact h₂
      have h₄ : a / m ≤ 1 + a * A.weight j (π w) := by
        have h₅ := mul_le_mul_of_nonneg_left (hwp ▸ hw) ha0
        rw [mul_one_div] at h₅
        linarith
      exact le_trans h₃ (mul_le_mul h₄ hdw hd'.le
        (add_nonneg zero_le_one (mul_nonneg ha0 (A.weight_nonneg j _))))
    have e : A.pushList (List.finRange m) a z = A.pushList l₂ a v := by
      unfold pushList
      rw [hl, List.foldl_append]
      rfl
    rw [e]
    exact h₁ _ (hM l₂ rfl a ha0 v hsv)
  choose a₀ ha₀ h using key
  obtain ⟨M, hM⟩ := (Set.finite_range a₀).bddAbove
  refine ⟨max M 0, le_max_right _ _, fun a ha z hz => ?_⟩
  obtain ⟨j, hj⟩ := A.weight_large (π z)
  exact h j a (le_trans (hM (mem_range_self j)) (le_trans (le_max_left _ _) ha)) z hz hj

end RadialAtlas

end Novikov
