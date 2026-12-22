module

public import Novikov.SmoothCobordism.Slide.CoverHomology
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section

noncomputable section

open Set Function Filter Topology unitInterval
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.SmoothCobordism.HandleHomology

universe u

structure DescendingFlow {X : Type*} [TopologicalSpace X] (φ : ℝ → X → X) (F : X → ℝ) (α β : ℝ) :
    Prop where
  continuous : Continuous (uncurry φ)
  zero : ∀ x, φ 0 x = x
  add : ∀ s t x, φ s (φ t x) = φ (s + t) x
  continuous_value : Continuous F
  antitone : ∀ x, Antitone fun t => F (φ t x)
  strict : ∀ x, F x ∈ Icc α β → ∀ t, 0 < t → F (φ t x) < F x

theorem subsingleton_relative_of_deformation {X : Type*} [TopologicalSpace X] {E : Type u}
    [TopologicalSpace E] (p : C(E, X)) (hp : IsCoveringMap p) {A Y : Set X} (H : C(I × Y, X))
    (H0 : ∀ y, H (0, y) = y.1) (hY : ∀ z, H z ∈ Y) (hA : ∀ s (y : Y), y.1 ∈ A → H (s, y) ∈ A)
    (H1 : ∀ y, H (1, y) ∈ A) (n : ℕ) :
    Subsingleton (Relative.Homology ℤ (Subtype.val ⁻¹' (p ⁻¹' A) : Set (p ⁻¹' Y)) n) := by
  set W : Set E := p ⁻¹' Y with hW
  set U : Set W := Subtype.val ⁻¹' (p ⁻¹' A) with hU
  let q : C(W, Y) := ⟨fun w => ⟨p w.1, w.2⟩,
    (p.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let H' : C(I × W, X) := H.comp ((ContinuousMap.id I).prodMap q)
  let ι : C(W, E) := ⟨Subtype.val, continuous_subtype_val⟩
  have H'0 (y : W) : H' (0, y) = p (ι y) := H0 (q y)
  set G := hp.liftHomotopy H' ι H'0 with hG
  have hpG (z) : p (G z) = H' z := congrFun (hp.liftHomotopy_lifts H' ι H'0) z
  have hG0 (y : W) : G (0, y) = y.1 := hp.liftHomotopy_zero H' ι H'0 y
  have hGW (z) : G z ∈ W := show p (G z) ∈ Y by
    rw [hpG]
    exact hY _
  have hGU (z : I × W) (hz : z.2 ∈ U) : G z ∈ p ⁻¹' A := show p (G z) ∈ A by
    rw [hpG]
    exact hA _ (q z.2) hz
  have hG1 (y : W) : G (1, y) ∈ p ⁻¹' A := show p (G (1, y)) ∈ A by
    rw [hpG]
    exact H1 (q y)
  let f : C(U, W) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(W, U) := ⟨fun y => ⟨⟨G (1, y), hGW _⟩, hG1 y⟩,
    ((G.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _).subtype_mk _⟩
  have v : (f.comp g).Homotopic (.id W) := by
    refine ContinuousMap.Homotopic.symm ⟨?_⟩
    exact
      { toFun := fun z => ⟨G z, hGW z⟩
        continuous_toFun := G.continuous.subtype_mk _
        map_zero_left := fun y => Subtype.ext (hG0 y)
        map_one_left := fun _ => rfl }
  have u : (g.comp f).Homotopic (.id U) := by
    refine ContinuousMap.Homotopic.symm ⟨?_⟩
    exact
      { toFun := fun z => ⟨⟨G (z.1, z.2.1), hGW _⟩, hGU (z.1, z.2.1) z.2.2⟩
        continuous_toFun := ((G.continuous.comp (continuous_fst.prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _).subtype_mk _
        map_zero_left := fun y => Subtype.ext (Subtype.ext (hG0 y.1))
        map_one_left := fun _ => rfl }
  exact Slide.subsingleton_relative_of_bijective U
    (fun m => Homology.quasiIso_of_homotopy_inverse ℤ f g u v m) n

namespace DescendingFlow

variable {X : Type*} [TopologicalSpace X] {φ : ℝ → X → X} {F : X → ℝ} {α β ℓ : ℝ}
  (h : DescendingFlow φ F α β)

include h

theorem value_le (x : X) {t : ℝ} (ht : 0 ≤ t) : F (φ t x) ≤ F x := by
  have := h.antitone x ht
  simpa only [h.zero] using this

theorem exists_reaching [CompactSpace X] (hℓ : α < ℓ) {x : X} (hx : F x ≤ β) :
    ∃ t, 0 ≤ t ∧ F (φ t x) ≤ ℓ := by
  set K : Set X := F ⁻¹' Icc ℓ β with hK
  have hKc : IsCompact K := (isClosed_Icc.preimage h.continuous_value).isCompact
  have h1 : Continuous fun y => F y - F (φ 1 y) :=
    h.continuous_value.sub (h.continuous_value.comp
      (h.continuous.comp (continuous_const.prodMk continuous_id)))
  obtain ⟨δ, hδ, hmin⟩ : ∃ δ > 0, ∀ y ∈ K, δ ≤ F y - F (φ 1 y) := by
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun y hy => by rw [he] at hy; exact hy.elim⟩
    obtain ⟨y, hy, hy'⟩ := hKc.exists_isMinOn hne h1.continuousOn
    exact ⟨_, sub_pos.2 (h.strict y ⟨hℓ.le.trans hy.1, hy.2⟩ 1 one_pos), fun z hz => hy' hz⟩
  have key : ∀ n : ℕ, F (φ n x) ≤ max ℓ (β - n * δ) := by
    intro n
    induction n with
    | zero => simpa [h.zero] using Or.inr hx
    | succ n ih =>
      have hadd : φ ((n + 1 : ℕ) : ℝ) x = φ 1 (φ n x) := by
        rw [h.add, Nat.cast_succ, add_comm]
      rw [hadd]
      rcases le_or_gt (F (φ n x)) ℓ with hle | hlt
      · exact le_max_of_le_left ((h.value_le _ zero_le_one).trans hle)
      have hmem : φ n x ∈ K := ⟨hlt.le, (h.value_le x n.cast_nonneg).trans hx⟩
      have h₂ := hmin _ hmem
      have h₃ : F (φ n x) ≤ β - n * δ := (le_max_iff.1 ih).resolve_left hlt.not_ge
      refine le_max_of_le_right ?_
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_ge ((β - ℓ) / δ)
  have : β - n * δ ≤ ℓ := by
    have := (div_le_iff₀ hδ).1 hn
    linarith
  exact ⟨n, n.cast_nonneg, (key n).trans (max_le le_rfl this)⟩

theorem exists_hittingTime [CompactSpace X] (hℓ : α < ℓ) (hℓ' : ℓ ≤ β) :
    ∃ τ : C({x : X // F x ≤ β}, ℝ), ∀ x, 0 ≤ τ x ∧ F (φ (τ x) x.1) ≤ ℓ := by
  let T (x : {x : X // F x ≤ β}) : Set ℝ := Ici 0 ∩ (fun t => F (φ t x.1)) ⁻¹' Iic ℓ
  have hc (x : X) : Continuous fun t => F (φ t x) :=
    h.continuous_value.comp (h.continuous.comp (continuous_id.prodMk continuous_const))
  have hbdd (x) : BddBelow (T x) := ⟨0, fun _ ht => ht.1⟩
  have hmem (x) : sInf (T x) ∈ T x :=
    (isClosed_Ici.inter (isClosed_Iic.preimage (hc x.1))).csInf_mem
      (h.exists_reaching hℓ x.2) (hbdd x)
  have hcy (t : ℝ) : Continuous fun y : {x : X // F x ≤ β} => F (φ t y.1) :=
    h.continuous_value.comp
      (h.continuous.comp (continuous_const.prodMk continuous_subtype_val))
  have hgt (t : ℝ) (ht : 0 ≤ t) (y) : t < sInf (T y) ↔ ℓ < F (φ t y.1) := by
    constructor
    · intro hlt
      by_contra hle
      exact (csInf_le (hbdd y) ⟨ht, not_lt.1 hle⟩).not_gt hlt
    · intro hlt
      by_contra hle
      exact ((h.antitone y.1 (not_lt.1 hle)).trans (hmem y).2).not_gt hlt
  have hlt (t : ℝ) (ht : 0 < t) (y) : sInf (T y) < t ↔ F (φ t y.1) < ℓ := by
    constructor
    · intro hst
      rcases (hmem y).2.lt_or_eq with hv | hv
      · exact (h.antitone y.1 hst.le).trans_lt hv
      have hv' : F (φ (sInf (T y)) y.1) = ℓ := hv
      have := h.strict _ (show F (φ (sInf (T y)) y.1) ∈ Icc α β by
        rw [hv']; exact ⟨hℓ.le, hℓ'⟩) (t - sInf (T y)) (sub_pos.2 hst)
      rwa [h.add, sub_add_cancel, hv'] at this
    · intro hv
      have : ∀ᶠ s in 𝓝[<] t, 0 < s ∧ F (φ s y.1) < ℓ :=
        nhdsWithin_le_nhds (((eventually_gt_nhds ht).and
          ((hc y.1).continuousAt.eventually_lt_const hv)))
      obtain ⟨s, ⟨hs0, hsℓ⟩, hst⟩ := (this.and self_mem_nhdsWithin).exists
      exact (csInf_le (hbdd y) ⟨hs0.le, hsℓ.le⟩).trans_lt hst
  refine ⟨⟨fun x => sInf (T x), continuous_iff_lower_upperSemicontinuous.2 ⟨?_, ?_⟩⟩,
    fun x => ⟨(hmem x).1, (hmem x).2⟩⟩
  · refine lowerSemicontinuous_iff_isOpen_preimage.2 fun t => ?_
    rcases lt_or_ge t 0 with ht | ht
    · convert isOpen_univ
      exact eq_univ_of_forall fun y => ht.trans_le (hmem y).1
    · convert isOpen_lt continuous_const (hcy t) using 1
      exact Set.ext (hgt t ht)
  · refine upperSemicontinuous_iff_isOpen_preimage.2 fun t => ?_
    rcases le_or_gt t 0 with ht | ht
    · convert isOpen_empty
      exact eq_empty_of_forall_notMem fun y hy => (ht.trans (hmem y).1).not_gt hy
    · convert isOpen_lt (hcy t) continuous_const using 1
      exact Set.ext (hlt t ht)

theorem subsingleton_relative [CompactSpace X] {E : Type u} [TopologicalSpace E] (p : C(E, X))
    (hp : IsCoveringMap p) (hℓ : α < ℓ) (hℓ' : ℓ ≤ β) {A Y : Set X}
    (hA : ∀ x ∈ A, ∀ t, 0 ≤ t → φ t x ∈ A) (hY : ∀ x ∈ Y, ∀ t, 0 ≤ t → φ t x ∈ Y)
    (hℓA : ∀ x ∈ Y, F x ≤ ℓ → x ∈ A) (hYβ : ∀ x ∈ Y, F x ≤ β) (n : ℕ) :
    Subsingleton (Relative.Homology ℤ (Subtype.val ⁻¹' (p ⁻¹' A) : Set (p ⁻¹' Y)) n) := by
  obtain ⟨τ, hτ⟩ := h.exists_hittingTime hℓ hℓ'
  have hYβ' (y : Y) : F y.1 ≤ β := hYβ _ y.2
  let H : C(I × Y, X) := ⟨fun z => φ (z.1.1 * τ ⟨z.2.1, hYβ' z.2⟩) z.2.1,
    h.continuous.comp (((continuous_subtype_val.comp continuous_fst).mul
      (τ.continuous.comp ((continuous_subtype_val.comp continuous_snd).subtype_mk _))).prodMk
        (continuous_subtype_val.comp continuous_snd))⟩
  have ht (z : I × Y) : 0 ≤ z.1.1 * τ ⟨z.2.1, hYβ' z.2⟩ := mul_nonneg z.1.2.1 (hτ _).1
  refine subsingleton_relative_of_deformation p hp H (fun y => ?_) (fun z => hY _ z.2.2 _ (ht z))
    (fun s y hy => hA _ hy _ (ht (s, y))) (fun y => ?_) n
  · change φ (0 * _) y.1 = y.1
    rw [zero_mul, h.zero]
  · change φ (1 * _) y.1 ∈ A
    rw [one_mul]
    exact hℓA _ (hY _ y.2 _ (hτ _).1) (hτ _).2

end DescendingFlow

end Novikov.SmoothCobordism.HandleHomology
