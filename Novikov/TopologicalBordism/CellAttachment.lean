module

public import Novikov.Microbundle.Basic
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

noncomputable section

open Set Topology Filter

namespace Novikov

structure RadialGauge (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  μ : E → ℝ
  continuous : Continuous μ
  smul : ∀ (c : ℝ) (v : E), 0 ≤ c → μ (c • v) = c * μ v
  pos : ∀ v : E, v ≠ 0 → 0 < μ v

namespace RadialGauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : RadialGauge E)

theorem μ_zero : G.μ 0 = 0 := by
  have h := G.smul 0 0 le_rfl
  rwa [zero_smul, zero_mul] at h

theorem nonneg (v : E) : 0 ≤ G.μ v := by
  by_cases h : v = 0
  · rw [h, G.μ_zero]
  · exact (G.pos v h).le

theorem eq_zero_of_nonpos {v : E} (h : G.μ v ≤ 0) : v = 0 := by
  by_contra c
  exact absurd (G.pos v c) (not_lt.mpr h)

def disk : Set E := {v | G.μ v ≤ 1}

theorem exists_norm_le [FiniteDimensional ℝ E] : ∃ C : ℝ, ∀ v, ‖v‖ ≤ C * G.μ v := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  by_cases h : (Metric.sphere (0 : E) 1).Nonempty
  · obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn h G.continuous.continuousOn
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu
    refine ⟨(G.μ u)⁻¹, fun v => ?_⟩
    by_cases hv : v = 0
    · rw [hv, norm_zero, G.μ_zero, mul_zero]
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hm : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have h1 : G.μ u ≤ G.μ (‖v‖⁻¹ • v) := hmin hm
    rw [G.smul _ _ (inv_nonneg.mpr hn.le)] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hn.le
    rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul] at h2
    rw [inv_mul_eq_div, le_div_iff₀ (G.pos u hu0)]
    exact h2
  · refine ⟨0, fun v => ?_⟩
    by_cases hv : v = 0
    · rw [hv, norm_zero, zero_mul]
    refine absurd ⟨‖v‖⁻¹ • v, ?_⟩ h
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

theorem isCompact_disk [FiniteDimensional ℝ E] : IsCompact G.disk := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨C, hC⟩ := G.exists_norm_le
  refine (isCompact_closedBall (0 : E) (max C 0)).of_isClosed_subset
    (isClosed_le G.continuous continuous_const) fun v hv => ?_
  rw [mem_closedBall_zero_iff]
  exact (hC v).trans ((mul_le_mul_of_nonneg_right (le_max_left C 0) (G.nonneg v)).trans
    (mul_le_of_le_one_right (le_max_right _ _) hv))

def cone (z : E × ℝ) : ℝ := max ((G.μ z.1 - (z.2 - 2 / 3)) * (3 / 2)) (3 * (z.2 - 2 / 3))

theorem continuous_cone : Continuous G.cone :=
  (((G.continuous.comp continuous_fst).sub (continuous_snd.sub continuous_const)).mul
    continuous_const).max (continuous_const.mul (continuous_snd.sub continuous_const))

theorem cone_pos {z : E × ℝ} (h : z ≠ (0, 2 / 3)) : 0 < G.cone z := by
  unfold cone
  rw [lt_max_iff]
  by_cases hs : z.2 ≤ 2 / 3
  · left
    by_cases hb : z.1 = 0
    · have hs' : z.2 < 2 / 3 := lt_of_le_of_ne hs fun e => h (Prod.ext hb e)
      rw [hb, G.μ_zero]
      linarith
    · have := G.pos _ hb
      nlinarith
  · right
    linarith [not_le.mp hs]

def radialPoint (z : E × ℝ) : E × ℝ :=
  ((G.cone z)⁻¹ • z.1, 2 / 3 + (G.cone z)⁻¹ * (z.2 - 2 / 3))

theorem continuousOn_radialPoint : ContinuousOn G.radialPoint {z | z ≠ (0, 2 / 3)} := by
  have h : ContinuousOn (fun z => (G.cone z)⁻¹) {z : E × ℝ | z ≠ (0, 2 / 3)} :=
    G.continuous_cone.continuousOn.inv₀ fun z hz => (G.cone_pos hz).ne'
  exact (h.smul continuousOn_fst).prodMk
    (continuousOn_const.add (h.mul (continuousOn_snd.sub continuousOn_const)))

theorem radialPoint_spec {z : E × ℝ} (h : z ≠ (0, 2 / 3)) :
    G.μ (G.radialPoint z).1 ≤ (G.radialPoint z).2 ∧ (G.radialPoint z).2 ≤ 1 ∧
      (G.μ (G.radialPoint z).1 = (G.radialPoint z).2 ∨ (G.radialPoint z).2 = 1) := by
  have hc := G.cone_pos h
  set c := G.cone z with hcd
  have hμ : G.μ (G.radialPoint z).1 = c⁻¹ * G.μ z.1 := G.smul _ _ (inv_nonneg.mpr hc.le)
  have h2 : (G.radialPoint z).2 = 2 / 3 + c⁻¹ * (z.2 - 2 / 3) := rfl
  have key : max ((c⁻¹ * G.μ z.1 - c⁻¹ * (z.2 - 2 / 3)) * (3 / 2))
      (3 * (c⁻¹ * (z.2 - 2 / 3))) = 1 := by
    have e1 : (c⁻¹ * G.μ z.1 - c⁻¹ * (z.2 - 2 / 3)) * (3 / 2) =
        c⁻¹ * ((G.μ z.1 - (z.2 - 2 / 3)) * (3 / 2)) := by ring
    have e2 : 3 * (c⁻¹ * (z.2 - 2 / 3)) = c⁻¹ * (3 * (z.2 - 2 / 3)) := by ring
    rw [e1, e2, ← mul_max_of_nonneg _ _ (inv_nonneg.mpr hc.le)]
    exact inv_mul_cancel₀ hc.ne'
  rw [hμ, h2]
  have h3 := (le_max_left _ _).trans key.le
  have h4 := (le_max_right _ _).trans key.le
  refine ⟨by linarith, by linarith, ?_⟩
  rcases max_cases ((c⁻¹ * G.μ z.1 - c⁻¹ * (z.2 - 2 / 3)) * (3 / 2))
    (3 * (c⁻¹ * (z.2 - 2 / 3))) with ⟨e, -⟩ | ⟨e, -⟩
  · left
    rw [e] at key
    linarith
  · right
    rw [e] at key
    linarith

theorem radialPoint_eq_self {z : E × ℝ} (h1 : G.μ z.1 ≤ z.2) (h2 : z.2 ≤ 1)
    (h3 : G.μ z.1 = z.2 ∨ z.2 = 1) : G.radialPoint z = z := by
  have hc : G.cone z = 1 := by
    unfold cone
    rcases h3 with h | h
    · rw [h]
      refine (max_eq_left ?_).trans (by ring)
      linarith
    · rw [h] at h1 ⊢
      refine (max_eq_right ?_).trans (by norm_num)
      linarith
  unfold radialPoint
  rw [hc, inv_one, one_smul, one_mul, add_sub_cancel]

end RadialGauge

def cutRatio (δ τ : ℝ) : ℝ := if τ ≤ δ * (1 - τ) then τ / (δ * (1 - τ)) else 1

theorem cutRatio_nonneg {δ τ : ℝ} (hτ : 0 ≤ τ) (h : τ ≤ 1) (hδ : 0 ≤ δ) : 0 ≤ cutRatio δ τ := by
  unfold cutRatio
  split
  · exact div_nonneg hτ (mul_nonneg hδ (by linarith))
  · exact zero_le_one

theorem cutRatio_le_one {δ τ : ℝ} (h : τ ≤ 1) (hδ : 0 ≤ δ) : cutRatio δ τ ≤ 1 := by
  unfold cutRatio
  split
  · next hc => exact div_le_one_of_le₀ hc (mul_nonneg hδ (by linarith))
  · exact le_rfl

theorem cutRatio_mul_le {δ τ : ℝ} (hτ : 0 ≤ τ) (h : τ < 1) (hδ : 0 ≤ δ) :
    cutRatio δ τ * δ ≤ τ / (1 - τ) := by
  have h1 : 0 < 1 - τ := by linarith
  unfold cutRatio
  split
  · rcases hδ.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]
      exact div_nonneg hτ h1.le
    · rw [div_mul_eq_mul_div, mul_comm τ δ, mul_div_mul_left _ _ h0.ne']
  · next hc =>
    rw [one_mul, le_div_iff₀ h1]
    exact (not_le.mp hc).le

theorem isEuclideanNeighborhoodRetract_of_cell {Y E : Type*} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (G : RadialGauge E) (X : Set Y) (hX : IsClosed X) (hXr : IsEuclideanNeighborhoodRetract X)
    (Φ : C(E, Y)) (hS : ∀ v, G.μ v = 1 → Φ v ∈ X)
    (hi : ∀ v w, G.μ v < 1 → G.μ w ≤ 1 → Φ v = Φ w → v = w)
    (hd : ∀ v, G.μ v < 1 → Φ v ∉ X) (hcover : ∀ y, y ∈ X ∨ ∃ v, G.μ v ≤ 1 ∧ Φ v = y) :
    IsEuclideanNeighborhoodRetract Y := by
  classical
  obtain ⟨N, V, hV, a, ρ, hρ⟩ := hXr
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  let ι : X → Fin N → ℝ := fun x => (a x).1
  have hι : Continuous ι := continuous_subtype_val.comp a.continuous
  have hιV (x : X) : ι x ∈ V := (a x).2
  have hρι (x : X) (h : ι x ∈ V) : ρ ⟨ι x, h⟩ = x := hρ x
  have hcpX : CompactSpace X := isCompact_iff_compactSpace.mp hX.isCompact
  have hrange : IsClosed (range ι) := (isCompact_range hι).isClosed
  let S : Set E := {v | G.μ v = 1}
  have hSc : IsClosed S := isClosed_eq G.continuous continuous_const
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq hSc
    (⟨fun v : S => ι ⟨Φ v.1, hS v.1 v.2⟩,
      hι.comp ((Φ.continuous.comp continuous_subtype_val).subtype_mk _)⟩ : C(S, Fin N → ℝ))
  have hFS (v : E) (h : G.μ v = 1) : F v = ι ⟨Φ v, hS v h⟩ := DFunLike.congr_fun hF ⟨v, h⟩
  let D : Set E := G.disk
  have : CompactSpace D := isCompact_iff_compactSpace.mp G.isCompact_disk
  let unit (v : E) : E := (G.μ v)⁻¹ • v
  have hunit (v : E) (h : 0 < G.μ v) : G.μ (unit v) = 1 := by
    change G.μ ((G.μ v)⁻¹ • v) = 1
    rw [G.smul _ _ (inv_nonneg.mpr h.le), inv_mul_cancel₀ h.ne']
  let inner (v : E) : (Fin N → ℝ) × E × ℝ := (F ((2 : ℝ) • v), (2 : ℝ) • v, 1)
  let outer (v : E) : (Fin N → ℝ) × E × ℝ :=
    (F (unit v), (2 - 2 * G.μ v) • unit v, 2 - 2 * G.μ v)
  let g (v : E) : (Fin N → ℝ) × E × ℝ := if G.μ v ≤ 1 / 2 then inner v else outer v
  have hgc : Continuous g := by
    refine continuous_if_le G.continuous continuous_const ?_ ?_ fun v hv => ?_
    · exact ((F.continuous.comp (continuous_const_smul 2)).prodMk
        ((continuous_const_smul 2).prodMk continuous_const)).continuousOn
    · have hne : ∀ v ∈ {v : E | 1 / 2 ≤ G.μ v}, G.μ v ≠ 0 := fun v (hv : 1 / 2 ≤ G.μ v) =>
        (lt_of_lt_of_le (by norm_num) hv).ne'
      have hu : ContinuousOn unit {v | 1 / 2 ≤ G.μ v} :=
        (G.continuous.continuousOn.inv₀ hne).smul continuousOn_id
      have hr : ContinuousOn (fun v => 2 - 2 * G.μ v) {v | 1 / 2 ≤ G.μ v} :=
        continuousOn_const.sub (continuousOn_const.mul G.continuous.continuousOn)
      exact (F.continuous.comp_continuousOn hu).prodMk ((hr.smul hu).prodMk hr)
    · have e : unit v = (2 : ℝ) • v := by
        change (G.μ v)⁻¹ • v = _
        rw [hv]
        norm_num
      change (F ((2 : ℝ) • v), (2 : ℝ) • v, (1 : ℝ)) =
        (F (unit v), (2 - 2 * G.μ v) • unit v, 2 - 2 * G.μ v)
      rw [e, hv]
      norm_num
  have hg1 (v : E) (h : G.μ v = 1) : g v = (ι ⟨Φ v, hS v h⟩, 0, 0) := by
    have h2 : ¬G.μ v ≤ 1 / 2 := by
      rw [h]
      norm_num
    have e : unit v = v := by
      change (G.μ v)⁻¹ • v = v
      rw [h, inv_one, one_smul]
    change (if G.μ v ≤ 1 / 2 then inner v else outer v) = _
    rw [ite_eq_right h2]
    change (F (unit v), (2 - 2 * G.μ v) • unit v, 2 - 2 * G.μ v) = _
    rw [e, h, hFS v h]
    norm_num
  have hg3 (v : E) (h : G.μ v < 1) : 0 < (g v).2.2 := by
    change 0 < (if G.μ v ≤ 1 / 2 then inner v else outer v).2.2
    split
    · exact one_pos
    · change 0 < 2 - 2 * G.μ v
      linarith
  have hginj (v w : E) (hv : G.μ v < 1) (hw : G.μ w < 1) (e : g v = g w) : v = w := by
    change (if G.μ v ≤ 1 / 2 then inner v else outer v) =
      (if G.μ w ≤ 1 / 2 then inner w else outer w) at e
    split at e <;> split at e <;> rename_i hv2 hw2
    · have h := congrArg (fun z => z.2.1) e
      exact smul_right_injective E (two_ne_zero' ℝ) h
    · have h : (1 : ℝ) = 2 - 2 * G.μ w := congrArg (fun z => z.2.2) e
      exact absurd (not_le.mp hw2) (not_lt.mpr (by linarith))
    · have h : 2 - 2 * G.μ v = 1 := congrArg (fun z => z.2.2) e
      exact absurd (not_le.mp hv2) (not_lt.mpr (by linarith))
    · have h3 : 2 - 2 * G.μ v = 2 - 2 * G.μ w := congrArg (fun z => z.2.2) e
      have hm : G.μ v = G.μ w := by linarith
      have h2 : (2 - 2 * G.μ v) • unit v = (2 - 2 * G.μ w) • unit w := congrArg (fun z => z.2.1) e
      rw [← h3] at h2
      have h4 : unit v = unit w := smul_right_injective E (show 2 - 2 * G.μ v ≠ 0 by linarith) h2
      have hv0 : G.μ v ≠ 0 := (lt_trans (by norm_num) (not_le.mp hv2)).ne'
      change (G.μ v)⁻¹ • v = (G.μ w)⁻¹ • w at h4
      rw [← hm] at h4
      exact smul_right_injective E (inv_ne_zero hv0) h4
  let q : X ⊕ D → Y := Sum.elim Subtype.val fun v => Φ v.1
  have hqc : Continuous q :=
    continuous_subtype_val.sumElim (Φ.continuous.comp continuous_subtype_val)
  have hqs : Function.Surjective q := by
    intro y
    rcases hcover y with h | ⟨v, hv, e⟩
    · exact ⟨.inl ⟨y, h⟩, rfl⟩
    · exact ⟨.inr ⟨v, hv⟩, e⟩
  have hqq : IsQuotientMap q := hqc.isClosedMap.isQuotientMap hqc hqs
  let e₀ : X ⊕ D → (Fin N → ℝ) × E × ℝ := Sum.elim (fun x => (ι x, 0, 0)) fun v => g v.1
  have he₀c : Continuous e₀ :=
    (hι.prodMk continuous_const).sumElim (hgc.comp continuous_subtype_val)
  have hmix (x : X) (v : D) (h : x.1 = Φ v.1) : g v.1 = (ι x, 0, 0) := by
    have h1 : G.μ v.1 = 1 := le_antisymm v.2 (not_lt.mp fun c => hd v.1 c (h ▸ x.2))
    rw [hg1 v.1 h1]
    exact congrArg (fun x : X => (ι x, (0 : E), (0 : ℝ))) (Subtype.ext h.symm)
  have hfib (s t : X ⊕ D) (h : q s = q t) : e₀ s = e₀ t := by
    rcases s with x | v <;> rcases t with x' | w
    · have e : x = x' := Subtype.ext h
      rw [e]
    · exact (hmix x w h).symm
    · exact hmix x' v h.symm
    · change g v.1 = g w.1
      change Φ v.1 = Φ w.1 at h
      by_cases hv : G.μ v.1 < 1
      · rw [hi v.1 w.1 hv w.2 h]
      by_cases hw : G.μ w.1 < 1
      · rw [hi w.1 v.1 hw v.2 h.symm]
      have hv1 : G.μ v.1 = 1 := le_antisymm v.2 (not_lt.mp hv)
      have hw1 : G.μ w.1 = 1 := le_antisymm w.2 (not_lt.mp hw)
      rw [hg1 _ hv1, hg1 _ hw1]
      exact congrArg (fun x : X => (ι x, (0 : E), (0 : ℝ))) (Subtype.ext h)
  let e : Y → (Fin N → ℝ) × E × ℝ := fun y => e₀ (Function.surjInv hqs y)
  have heq (s : X ⊕ D) : e (q s) = e₀ s := hfib _ _ (Function.surjInv_eq hqs (q s))
  have hec : Continuous e := by
    rw [hqq.continuous_iff, show e ∘ q = e₀ from funext heq]
    exact he₀c
  have hιinj : Function.Injective ι := fun x x' h => by
    have h' : a x = a x' := Subtype.ext h
    rw [← hρ x, ← hρ x', h']
  have hemix (x : X) (v : D) (h : (ι x, (0 : E), (0 : ℝ)) = g v.1) : q (.inl x) = q (.inr v) := by
    have h3 : (g v.1).2.2 = 0 := (congrArg (fun z => z.2.2) h).symm
    have hv : G.μ v.1 = 1 := le_antisymm v.2 (not_lt.mp fun c => (hg3 v.1 c).ne' h3)
    rw [hg1 v.1 hv] at h
    have h1 : ι x = ι ⟨Φ v.1, hS v.1 hv⟩ := congrArg Prod.fst h
    exact congrArg Subtype.val (hιinj h1)
  have heinj : Function.Injective e := by
    intro y y' h
    obtain ⟨s, rfl⟩ := hqs y
    obtain ⟨t, rfl⟩ := hqs y'
    rw [heq, heq] at h
    rcases s with x | v <;> rcases t with x' | w
    · have h1 : ι x = ι x' := congrArg Prod.fst h
      rw [hιinj h1]
    · exact hemix x w h
    · exact (hemix x' v h.symm).symm
    · change g v.1 = g w.1 at h
      by_cases hv : G.μ v.1 < 1
      · have hw : G.μ w.1 < 1 := by
          refine lt_of_le_of_ne w.2 fun c => ?_
          have h3 := hg3 v.1 hv
          rw [h, hg1 w.1 c] at h3
          exact lt_irrefl _ h3
        exact congrArg Φ (hginj v.1 w.1 hv hw h)
      have hv1 : G.μ v.1 = 1 := le_antisymm v.2 (not_lt.mp hv)
      have hw1 : G.μ w.1 = 1 := by
        refine le_antisymm w.2 (not_lt.mp fun c => ?_)
        have h3 := hg3 w.1 c
        rw [← h, hg1 v.1 hv1] at h3
        exact lt_irrefl _ h3
      rw [hg1 _ hv1, hg1 _ hw1] at h
      have h1 : ι ⟨Φ v.1, hS _ hv1⟩ = ι ⟨Φ w.1, hS _ hw1⟩ := congrArg Prod.fst h
      exact congrArg Subtype.val (hιinj h1)
  have hee : IsEmbedding e := (hec.isClosedEmbedding heinj).isEmbedding
  let U₀ : Set ((Fin N → ℝ) × E × ℝ) := {z | z.2 ≠ (0, 2 / 3)}
  have hU₀ : IsOpen U₀ := isOpen_ne.preimage continuous_snd
  let β (z : (Fin N → ℝ) × E × ℝ) : E := (G.radialPoint z.2).1
  let τ (z : (Fin N → ℝ) × E × ℝ) : ℝ := (G.radialPoint z.2).2
  let f (z : (Fin N → ℝ) × E × ℝ) : Fin N → ℝ := F ((τ z)⁻¹ • β z)
  let δ (z : (Fin N → ℝ) × E × ℝ) : ℝ := ‖z.1 - f z‖
  let p (z : (Fin N → ℝ) × E × ℝ) : Fin N → ℝ := z.1 + cutRatio (δ z) (τ z) • (f z - z.1)
  let σ (z : (Fin N → ℝ) × E × ℝ) : ℝ := max 0 (τ z - δ z * (1 - τ z))
  have hrad : ContinuousOn (fun z : (Fin N → ℝ) × E × ℝ => G.radialPoint z.2) U₀ :=
    G.continuousOn_radialPoint.comp continuousOn_snd fun z hz => hz
  have hβ : ContinuousOn β U₀ := continuous_fst.comp_continuousOn hrad
  have hτ : ContinuousOn τ U₀ := continuous_snd.comp_continuousOn hrad
  have hspec (z) (hz : z ∈ U₀) : G.μ (β z) ≤ τ z ∧ τ z ≤ 1 ∧ (G.μ (β z) = τ z ∨ τ z = 1) :=
    G.radialPoint_spec hz
  have hτ0 (z) (hz : z ∈ U₀) : 0 ≤ τ z := (G.nonneg _).trans (hspec z hz).1
  have hδ0 (z) : 0 ≤ δ z := norm_nonneg _
  have hpa (z) (hz : z ∈ U₀) : ‖p z - z.1‖ = cutRatio (δ z) (τ z) * δ z := by
    change ‖z.1 + cutRatio (δ z) (τ z) • (f z - z.1) - z.1‖ = _
    rw [add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (cutRatio_nonneg (hτ0 z hz) (hspec z hz).2.1 (hδ0 z)), norm_sub_rev]
  have hpδ (z) (hz : z ∈ U₀) : ‖p z - z.1‖ ≤ δ z := by
    rw [hpa z hz]
    exact mul_le_of_le_one_left (hδ0 z) (cutRatio_le_one (hspec z hz).2.1 (hδ0 z))
  have hστ (z) (hz : z ∈ U₀) : σ z ≤ τ z :=
    max_le (hτ0 z hz)
      (sub_le_self _ (mul_nonneg (hδ0 z) (by linarith [(hspec z hz).2.1])))
  have hσ0 (z) : 0 ≤ σ z := le_max_left _ _
  have hσpos (z) (h : σ z ≠ 0) : δ z * (1 - τ z) < τ z ∧ σ z = τ z - δ z * (1 - τ z) := by
    have h0 : 0 < τ z - δ z * (1 - τ z) := by
      refine not_le.mp fun c => h ?_
      exact max_eq_left c
    exact ⟨by linarith, max_eq_right h0.le⟩
  have hσzero (z) (h : σ z = 0) : τ z ≤ δ z * (1 - τ z) := by
    have h1 : τ z - δ z * (1 - τ z) ≤ σ z := le_max_right _ _
    linarith
  have htend0 {z₀ : (Fin N → ℝ) × E × ℝ} (hz₀ : z₀ ∈ U₀) (h0 : τ z₀ = 0) :
      Tendsto (fun z => τ z / (1 - τ z)) (𝓝 z₀) (𝓝 0) := by
    have h := (hτ.continuousAt (hU₀.mem_nhds hz₀)).tendsto
    have h2 := h.div ((tendsto_const_nhds (x := (1 : ℝ))).sub h) (by rw [h0]; norm_num)
    rwa [h0, zero_div] at h2
  have hf (z₀) (hz₀ : z₀ ∈ U₀) (h0 : τ z₀ ≠ 0) : ContinuousAt f z₀ :=
    F.continuous.continuousAt.comp (((hτ.continuousAt (hU₀.mem_nhds hz₀)).inv₀ h0).smul
      (hβ.continuousAt (hU₀.mem_nhds hz₀)))
  have hfst (z₀ : (Fin N → ℝ) × E × ℝ) : Tendsto Prod.fst (𝓝 z₀) (𝓝 z₀.1) :=
    continuous_fst.continuousAt
  have hδc (z₀) (hz₀ : z₀ ∈ U₀) (h0 : τ z₀ ≠ 0) : ContinuousAt δ z₀ :=
    (continuous_fst.continuousAt.sub (hf z₀ hz₀ h0)).norm
  have hp0 (z) (h : τ z = 0) : p z = z.1 := by
    change z.1 + cutRatio (δ z) (τ z) • (f z - z.1) = z.1
    have e : cutRatio (δ z) (τ z) = 0 := by
      rw [h]
      unfold cutRatio
      rw [ite_eq_left (mul_nonneg (hδ0 z) (by norm_num)), zero_div]
    rw [e, zero_smul, add_zero]
  have hpc : ContinuousOn p U₀ := by
    intro z₀ hz₀
    refine ContinuousAt.continuousWithinAt ?_
    have near : ∀ᶠ z in 𝓝 z₀, z ∈ U₀ := hU₀.mem_nhds hz₀
    have squeeze (b : (Fin N → ℝ) × E × ℝ → ℝ) (hb : Tendsto b (𝓝 z₀) (𝓝 0))
        (hle : ∀ᶠ z in 𝓝 z₀, ‖p z - z.1‖ ≤ b z) (h0 : p z₀ = z₀.1) : ContinuousAt p z₀ := by
      have h1 : Tendsto (fun z => p z - z.1) (𝓝 z₀) (𝓝 0) := squeeze_zero_norm' hle hb
      have h2 := h1.add (hfst z₀)
      simp only [sub_add_cancel, zero_add] at h2
      rw [ContinuousAt, h0]
      exact h2
    by_cases h0 : τ z₀ = 0
    · refine squeeze _ (htend0 hz₀ h0) ?_ (hp0 _ h0)
      have h1 : ∀ᶠ z in 𝓝 z₀, τ z < 1 :=
        (hτ.continuousAt (hU₀.mem_nhds hz₀)).eventually_lt_const (by rw [h0]; exact one_pos)
      filter_upwards [near, h1] with z hz hz1
      rw [hpa z hz]
      exact cutRatio_mul_le (hτ0 z hz) hz1 (hδ0 z)
    have hτc := hτ.continuousAt (hU₀.mem_nhds hz₀)
    have hfc := hf z₀ hz₀ h0
    by_cases hδz : δ z₀ = 0
    · refine squeeze δ ?_ (near.mono hpδ) ?_
      · have h := (hδc z₀ hz₀ h0).tendsto
        rwa [hδz] at h
      · have h := hpδ z₀ hz₀
        rw [hδz] at h
        exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
    have hτpos : 0 < τ z₀ := lt_of_le_of_ne (hτ0 z₀ hz₀) (Ne.symm h0)
    have hr : ContinuousAt (fun z => cutRatio (δ z) (τ z)) z₀ := by
      have hden : ContinuousAt (fun z => δ z * (1 - τ z)) z₀ :=
        (hδc z₀ hz₀ h0).mul (continuousAt_const.sub hτc)
      by_cases h1 : τ z₀ = 1
      · have h2 : ∀ᶠ z in 𝓝 z₀, δ z * (1 - τ z) < τ z :=
          hden.eventually_lt hτc (by rw [h1, sub_self, mul_zero]; exact one_pos)
        refine (continuousAt_const (y := (1 : ℝ))).congr ?_
        filter_upwards [h2] with z hz
        exact (ite_eq_right (not_le.mpr hz)).symm
      have hpos : 0 < δ z₀ * (1 - τ z₀) := by
        refine mul_pos (lt_of_le_of_ne (hδ0 _) (Ne.symm hδz)) ?_
        have h2 := lt_of_le_of_ne (hspec z₀ hz₀).2.1 h1
        linarith
      have h2 : ∀ᶠ z in 𝓝 z₀, 0 < δ z * (1 - τ z) := hden.eventually_const_lt hpos
      refine ContinuousAt.congr (f := fun z => min 1 (τ z / (δ z * (1 - τ z))))
        (continuousAt_const.min (hτc.div hden hpos.ne')) ?_
      filter_upwards [h2] with z hz
      unfold cutRatio
      split
      · next hc => exact min_eq_right ((div_le_one hz).mpr hc)
      · next hc => exact min_eq_left ((one_le_div hz).mpr (not_le.mp hc).le)
    exact continuous_fst.continuousAt.add (hr.smul (hfc.sub continuous_fst.continuousAt))
  have hσc : ContinuousOn σ U₀ := by
    intro z₀ hz₀
    refine ContinuousAt.continuousWithinAt ?_
    have hτc := hτ.continuousAt (hU₀.mem_nhds hz₀)
    by_cases h0 : τ z₀ = 0
    · have h1 : σ z₀ = 0 := le_antisymm (h0 ▸ hστ z₀ hz₀) (hσ0 _)
      rw [ContinuousAt, h1]
      refine squeeze_zero' (.of_forall hσ0) ?_ (h0 ▸ hτc.tendsto)
      filter_upwards [hU₀.mem_nhds hz₀] with z hz
      exact hστ z hz
    exact continuousAt_const.max (hτc.sub ((hδc z₀ hz₀ h0).mul (continuousAt_const.sub hτc)))
  let W : Set ((Fin N → ℝ) × E × ℝ) :=
    (U₀ ∩ p ⁻¹' V) ∪ ((U₀ ∩ τ ⁻¹' Ioi (1 / 2)) ∩ δ ⁻¹' Iio (1 / 2))
  have hWo : IsOpen W := by
    refine (hpc.isOpen_inter_preimage hU₀ hV).union ?_
    have h1 : IsOpen (U₀ ∩ τ ⁻¹' Ioi (1 / 2)) := hτ.isOpen_inter_preimage hU₀ isOpen_Ioi
    refine ContinuousOn.isOpen_inter_preimage (fun z hz => ?_) h1 isOpen_Iio
    exact (hδc z hz.1 (lt_trans (by norm_num) (show 1 / 2 < τ z from hz.2)).ne').continuousWithinAt
  have hWU : W ⊆ U₀ := by
    rintro z (h | h)
    · exact h.1
    · exact h.1.1
  have hWp (z) (hz : z ∈ W) (h : σ z = 0) : p z ∈ V := by
    rcases hz with hz | hz
    · exact hz.2
    have h1 : 1 / 2 < τ z := hz.1.2
    have h2 : δ z < 1 / 2 := hz.2
    have h3 := hσzero z h
    have h4 : τ z ≤ 1 := (hspec z hz.1.1).2.1
    have h5 := hδ0 z
    nlinarith
  let v (z : (Fin N → ℝ) × E × ℝ) : E := (1 - σ z / 2) • ((τ z)⁻¹ • β z)
  let ret : W → Y := fun z =>
    if h : σ z.1 = 0 then (ρ ⟨p z.1, hWp z.1 z.2 h⟩).1 else Φ (v z.1)
  let E₂ : (Fin N → ℝ) × E × ℝ → (Fin N → ℝ) × E × ℝ := fun z => (e (if h : z ∈ W then ret ⟨z, h⟩
    else Φ 0))
  have hcore (z) (hz : z ∈ U₀) (h : σ z ≠ 0) :
      G.μ (v z) ≤ 1 ∧ e (Φ (v z)) = (f z, (σ z / τ z) • β z, σ z) := by
    have hτpos : 0 < τ z := lt_of_lt_of_le (lt_of_le_of_ne (hσ0 z) (Ne.symm h)) (hστ z hz)
    have hσ1 : σ z ≤ 1 := (hστ z hz).trans (hspec z hz).2.1
    have hσp : 0 < σ z := lt_of_le_of_ne (hσ0 z) (Ne.symm h)
    set u := (τ z)⁻¹ • β z with hu
    have hμu : G.μ u ≤ 1 := by
      rw [hu, G.smul _ _ (inv_nonneg.mpr hτpos.le), inv_mul_le_iff₀ hτpos, mul_one]
      exact (hspec z hz).1
    have hμv : G.μ (v z) = (1 - σ z / 2) * G.μ u := G.smul _ _ (by linarith)
    have hv1 : G.μ (v z) ≤ 1 := by
      rw [hμv]
      exact (mul_le_mul (by linarith) hμu (G.nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hsm : (σ z / τ z) • β z = σ z • u := by
      rw [hu, smul_smul, div_eq_mul_inv]
    refine ⟨hv1, ?_⟩
    have he : e (Φ (v z)) = g (v z) := heq (.inr ⟨v z, hv1⟩)
    rw [he, hsm]
    change (if G.μ (v z) ≤ 1 / 2 then inner (v z) else outer (v z)) = (F u, σ z • u, σ z)
    have hside : τ z ≠ 1 → G.μ u = 1 := by
      intro h1
      have h2 := (hspec z hz).2.2.resolve_right h1
      rw [hu, G.smul _ _ (inv_nonneg.mpr hτpos.le), h2, inv_mul_cancel₀ hτpos.ne']
    have htop : σ z = 1 → (2 : ℝ) • v z = u := by
      intro h1
      change (2 : ℝ) • ((1 - σ z / 2) • u) = u
      rw [h1, smul_smul]
      norm_num
    split
    · next hle =>
      have h1 : σ z = 1 := by
        by_cases ht : τ z = 1
        · have h2 := (hσpos z h).2
          have h3 : δ z = 0 ∨ δ z ≠ 0 := em _
          rw [h2, ht, sub_self, mul_zero, sub_zero]
        · rw [hμv, hside ht, mul_one] at hle
          linarith
      change (F ((2 : ℝ) • v z), (2 : ℝ) • v z, (1 : ℝ)) = _
      rw [htop h1, h1, one_smul]
    · next hle =>
      have ht : τ z ≠ 1 := by
        intro ht
        refine hle ?_
        have h1 : σ z = 1 := by rw [(hσpos z h).2, ht, sub_self, mul_zero, sub_zero]
        rw [hμv, h1]
        have := G.nonneg u
        nlinarith
      have h1 : G.μ (v z) = 1 - σ z / 2 := by rw [hμv, hside ht, mul_one]
      have h2 : unit (v z) = u := by
        change (G.μ (v z))⁻¹ • ((1 - σ z / 2) • u) = u
        rw [h1, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
      change (F (unit (v z)), (2 - 2 * G.μ (v z)) • unit (v z), 2 - 2 * G.μ (v z)) = _
      rw [h2, h1, show 2 - 2 * (1 - σ z / 2) = σ z by ring]
  have hsidef (z) (hz : z ∈ U₀) (h : σ z ≠ 0) (ht : τ z < 1) :
      ∃ x : X, f z = ι x := by
    have hτpos : 0 < τ z := lt_of_lt_of_le (lt_of_le_of_ne (hσ0 z) (Ne.symm h)) (hστ z hz)
    have h2 := (hspec z hz).2.2.resolve_right ht.ne
    have h3 : G.μ ((τ z)⁻¹ • β z) = 1 := by
      rw [G.smul _ _ (inv_nonneg.mpr hτpos.le), h2, inv_mul_cancel₀ hτpos.ne']
    exact ⟨_, hFS _ h3⟩
  have he₂ (z) (hz : z ∈ W) : E₂ z = (if σ z = 0 then
      (if h : p z ∈ V then ι (ρ ⟨p z, h⟩) else 0) else f z, (σ z / τ z) • β z, σ z) := by
    change e (if h : z ∈ W then ret ⟨z, h⟩ else Φ 0) = _
    rw [dite_eq_left hz]
    by_cases h : σ z = 0
    · have h1 : ret ⟨z, hz⟩ = (ρ ⟨p z, hWp z hz h⟩).1 := dite_eq_left h
      rw [h1, ite_eq_left h, dite_eq_left (hWp z hz h), h, zero_div, zero_smul]
      exact heq (.inl (ρ ⟨p z, hWp z hz h⟩))
    · have h1 : ret ⟨z, hz⟩ = Φ (v z) := dite_eq_right h
      rw [h1, ite_eq_right h]
      exact (hcore z (hWU hz) h).2
  have he₂c : ContinuousOn E₂ W := by
    intro z₀ hz₀
    refine ContinuousAt.continuousWithinAt ?_
    have hzU := hWU hz₀
    have near : ∀ᶠ z in 𝓝 z₀, z ∈ W := hWo.mem_nhds hz₀
    refine ContinuousAt.congr (f := fun z => (if σ z = 0 then
      (if h : p z ∈ V then ι (ρ ⟨p z, h⟩) else 0) else f z, (σ z / τ z) • β z, σ z)) ?_
      (near.mono fun z hz => (he₂ z hz).symm)
    have hτc := hτ.continuousAt (hU₀.mem_nhds hzU)
    have hβc := hβ.continuousAt (hU₀.mem_nhds hzU)
    have hσa := hσc.continuousAt (hU₀.mem_nhds hzU)
    have hpa' := hpc.continuousAt (hU₀.mem_nhds hzU)
    refine ContinuousAt.prodMk ?_ (ContinuousAt.prodMk ?_ hσa)
    swap
    · by_cases h0 : τ z₀ = 0
      · have hb0 : β z₀ = 0 := G.eq_zero_of_nonpos (h0 ▸ (hspec z₀ hzU).1)
        rw [ContinuousAt, hb0, smul_zero]
        have h1 : Tendsto (fun z => ‖β z‖) (𝓝 z₀) (𝓝 0) := by
          have h := hβc.tendsto.norm
          rwa [hb0, norm_zero] at h
        refine squeeze_zero_norm' ?_ h1
        filter_upwards [hU₀.mem_nhds hzU] with z hz
        have h2 : σ z / τ z ≤ 1 := div_le_one_of_le₀ (hστ z hz) (hτ0 z hz)
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hσ0 z) (hτ0 z hz))]
        exact mul_le_of_le_one_left (norm_nonneg _) h2
      · exact (hσa.div hτc h0).smul hβc
    by_cases hσz : σ z₀ = 0
    swap
    · have h0 : τ z₀ ≠ 0 := fun h => hσz (le_antisymm (h ▸ hστ z₀ hzU) (hσ0 _))
      refine (hf z₀ hzU h0).congr ?_
      filter_upwards [hσa.eventually_ne hσz] with z hz
      exact (ite_eq_right hz).symm
    have hτ1 : τ z₀ < 1 := by
      refine lt_of_le_of_ne (hspec z₀ hzU).2.1 fun h => ?_
      have h1 := hσzero z₀ hσz
      rw [h, sub_self, mul_zero] at h1
      exact absurd h1 (by norm_num)
    have hτn : ∀ᶠ z in 𝓝 z₀, τ z < 1 := hτc.eventually_lt_const hτ1
    let k (z) : Fin N → ℝ := if σ z = 0 then p z else f z
    have hk0 : k z₀ = p z₀ := ite_eq_left hσz
    have hp₀V : p z₀ ∈ V := hWp z₀ hz₀ hσz
    have hkc : ContinuousAt k z₀ := by
      by_cases h0 : τ z₀ = 0
      · have h1 : Tendsto (fun z => k z - p z) (𝓝 z₀) (𝓝 0) := by
          have hb := (htend0 hzU h0).const_mul 2
          rw [mul_zero] at hb
          refine squeeze_zero_norm' ?_ hb
          filter_upwards [hU₀.mem_nhds hzU, hτn] with z hz hz1
          have hnn : 0 ≤ τ z / (1 - τ z) := div_nonneg (hτ0 z hz) (by linarith)
          by_cases h : σ z = 0
          · have e : k z = p z := ite_eq_left h
            rw [e, sub_self, norm_zero]
            linarith
          have e : k z = f z := ite_eq_right h
          have hδt : δ z ≤ τ z / (1 - τ z) := by
            rw [le_div_iff₀ (by linarith)]
            exact (hσpos z h).1.le
          have h2 : ‖f z - z.1‖ = δ z := norm_sub_rev _ _
          have h3 := norm_sub_le_norm_sub_add_norm_sub (f z) z.1 (p z)
          rw [h2, norm_sub_rev z.1] at h3
          rw [e]
          linarith [hpδ z hz]
        have h2 := h1.add hpa'.tendsto
        simp only [sub_add_cancel, zero_add] at h2
        rw [ContinuousAt, hk0]
        exact h2
      have hfc := hf z₀ hzU h0
      by_cases hsn : ∀ᶠ z in 𝓝 z₀, σ z = 0
      · refine hpa'.congr ?_
        filter_upwards [hsn] with z hz
        exact (ite_eq_left hz).symm
      have hτpos : 0 < τ z₀ := lt_of_le_of_ne (hτ0 z₀ hzU) (Ne.symm h0)
      have hpf : p z₀ = f z₀ := by
        have h1 := hσzero z₀ hσz
        have h2 : δ z₀ * (1 - τ z₀) ≤ τ z₀ := by
          refine not_lt.mp fun hlt => hsn ?_
          have hden : ContinuousAt (fun z => δ z * (1 - τ z)) z₀ :=
            (hδc z₀ hzU h0).mul (continuousAt_const.sub hτc)
          filter_upwards [hτc.eventually_lt hden hlt] with z hz
          exact max_eq_left (by linarith)
        have h3 : τ z₀ = δ z₀ * (1 - τ z₀) := le_antisymm h1 h2
        have h4 : cutRatio (δ z₀) (τ z₀) = 1 := by
          unfold cutRatio
          rw [ite_eq_left h1, ← h3, div_self hτpos.ne']
        change z₀.1 + cutRatio (δ z₀) (τ z₀) • (f z₀ - z₀.1) = f z₀
        rw [h4, one_smul, add_sub_cancel]
      rw [ContinuousAt, hk0]
      refine Tendsto.if' hpa'.tendsto ?_
      rw [hpf]
      exact hfc.tendsto
    have hkV : ∀ᶠ z in 𝓝 z₀, k z ∈ V := by
      have h := hkc.tendsto
      rw [hk0] at h
      exact h.eventually (hV.mem_nhds hp₀V)
    let m (y : Fin N → ℝ) : Fin N → ℝ := if h : y ∈ V then ι (ρ ⟨y, h⟩) else 0
    have hm : ContinuousOn m V := by
      rw [continuousOn_iff_continuous_domRestrict]
      have e : V.domRestrict m = fun y : V => ι (ρ y) := funext fun y => dite_eq_left y.2
      rw [e]
      exact hι.comp ρ.continuous
    have hmk : ContinuousAt (fun z => m (k z)) z₀ := by
      refine ContinuousAt.comp (g := m) ?_ hkc
      rw [hk0]
      exact hm.continuousAt (hV.mem_nhds hp₀V)
    refine hmk.congr ?_
    filter_upwards [near, hτn, hkV] with z hz hz1 hzk
    change m (k z) = if σ z = 0 then m (p z) else f z
    by_cases h : σ z = 0
    · rw [ite_eq_left h, show k z = p z from ite_eq_left h]
    · rw [ite_eq_right h]
      have e : k z = f z := ite_eq_right h
      obtain ⟨x, hx⟩ := hsidef z (hWU hz) h hz1
      have hxV : f z ∈ V := e ▸ hzk
      rw [e]
      change (if h : f z ∈ V then ι (ρ ⟨f z, h⟩) else 0) = f z
      rw [dite_eq_left hxV]
      have e2 : (⟨f z, hxV⟩ : V) = ⟨ι x, hιV x⟩ := Subtype.ext hx
      rw [e2, hρι x, hx]
  have hretc : Continuous ret := by
    rw [hee.continuous_iff]
    have h : e ∘ ret = fun z : W => E₂ z.1 := by
      funext z
      change e (ret z) = e (if h : z.1 ∈ W then ret ⟨z.1, h⟩ else Φ 0)
      rw [dite_eq_left z.2]
    rw [h]
    exact continuousOn_iff_continuous_domRestrict.mp he₂c
  have heW (y : Y) : ∃ h : e y ∈ W, ret ⟨e y, h⟩ = y := by
    obtain ⟨s, rfl⟩ := hqs y
    have hX' (x : X) : ∃ h : e x.1 ∈ W, ret ⟨e x.1, h⟩ = x.1 := by
      have e1 : e x.1 = (ι x, 0, 0) := heq (.inl x)
      have hr : G.radialPoint ((0 : E), (0 : ℝ)) = (0, 0) :=
        G.radialPoint_eq_self (G.μ_zero).le zero_le_one (Or.inl G.μ_zero)
      have hτz : τ (ι x, 0, 0) = 0 := congrArg Prod.snd hr
      have hU : (ι x, (0 : E), (0 : ℝ)) ∈ U₀ := fun c => by
        have h := congrArg Prod.snd c
        norm_num at h
      have hp : p (ι x, 0, 0) = ι x := hp0 _ hτz
      have hσz : σ (ι x, 0, 0) = 0 := le_antisymm ((hστ _ hU).trans hτz.le) (hσ0 _)
      have hW : (ι x, (0 : E), (0 : ℝ)) ∈ W := Or.inl ⟨hU, by
        change p _ ∈ V
        rw [hp]
        exact hιV x⟩
      refine ⟨e1 ▸ hW, ?_⟩
      have e2 : (⟨e x.1, e1 ▸ hW⟩ : W) = ⟨(ι x, 0, 0), hW⟩ := Subtype.ext e1
      rw [e2]
      refine (dite_eq_left hσz).trans ?_
      have e3 : (⟨p (ι x, 0, 0), hWp _ hW hσz⟩ : V) = ⟨ι x, hιV x⟩ := Subtype.ext hp
      rw [e3, hρι x]
    rcases s with x | w
    · exact hX' x
    by_cases hw : G.μ w.1 < 1
    swap
    · have hw1 : G.μ w.1 = 1 := le_antisymm w.2 (not_lt.mp hw)
      exact hX' ⟨Φ w.1, hS _ hw1⟩
    have key (z : (Fin N → ℝ) × E × ℝ) (u : E) (s : ℝ) (hz : z = (F u, s • u, s))
        (hs : 0 < s) (hs1 : s ≤ 1) (hu : G.μ u ≤ 1) (hu1 : s < 1 → G.μ u = 1) :
        ∃ h : z ∈ W, ret ⟨z, h⟩ = Φ ((1 - s / 2) • u) := by
      have hμ : G.μ (s • u) = s * G.μ u := G.smul _ _ hs.le
      have hr : G.radialPoint (s • u, s) = (s • u, s) := by
        refine G.radialPoint_eq_self ?_ hs1 ?_
        · change G.μ (s • u) ≤ s
          rw [hμ]
          exact mul_le_of_le_one_right hs.le hu
        · rcases hs1.lt_or_eq with h | h
          · left
            change G.μ (s • u) = s
            rw [hμ, hu1 h, mul_one]
          · exact Or.inr h
      have hU : z ∈ U₀ := by
        intro c
        rw [hz] at c
        have h1 : s = 2 / 3 := congrArg Prod.snd c
        have h2 : s • u = 0 := congrArg Prod.fst c
        have h3 := hu1 (by rw [h1]; norm_num)
        rw [(smul_eq_zero.mp h2).resolve_left hs.ne', G.μ_zero] at h3
        exact zero_ne_one h3
      have hτz : τ z = s := by
        rw [hz]
        exact congrArg Prod.snd hr
      have hβz : β z = s • u := by
        rw [hz]
        exact congrArg Prod.fst hr
      have hun : (τ z)⁻¹ • β z = u := by rw [hτz, hβz, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
      have hfz : f z = F u := congrArg F hun
      have hδz : δ z = 0 := by
        change ‖z.1 - f z‖ = 0
        rw [hfz, hz, sub_self, norm_zero]
      have hσz : σ z = s := by
        change max 0 (τ z - δ z * (1 - τ z)) = s
        rw [hδz, zero_mul, sub_zero, hτz, max_eq_right hs.le]
      have hW : z ∈ W := by
        by_cases hhalf : 1 / 2 < s
        · refine Or.inr ⟨⟨hU, ?_⟩, ?_⟩
          · change 1 / 2 < τ z
            rwa [hτz]
          · change δ z < 1 / 2
            rw [hδz]
            norm_num
        refine Or.inl ⟨hU, ?_⟩
        have hμu := hu1 (lt_of_le_of_lt (not_lt.mp hhalf) (by norm_num))
        have h1 : p z = z.1 := by
          have h := hpδ z hU
          rw [hδz] at h
          exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
        change p z ∈ V
        rw [h1, hz]
        change F u ∈ V
        rw [hFS u hμu]
        exact hιV _
      refine ⟨hW, ?_⟩
      have hne : σ z ≠ 0 := by rw [hσz]; exact hs.ne'
      refine (dite_eq_right hne).trans (congrArg Φ ?_)
      change (1 - σ z / 2) • ((τ z)⁻¹ • β z) = _
      rw [hun, hσz]
    have e1 : e (Φ w.1) = g w.1 := heq (.inr w)
    change ∃ h : e (Φ w.1) ∈ W, ret ⟨e (Φ w.1), h⟩ = Φ w.1
    by_cases hhalf : G.μ w.1 ≤ 1 / 2
    · have hz : e (Φ w.1) = (F ((2 : ℝ) • w.1), (1 : ℝ) • (2 : ℝ) • w.1, 1) := by
        rw [e1, one_smul]
        exact ite_eq_left hhalf
      have hμ2 : G.μ ((2 : ℝ) • w.1) ≤ 1 := by
        rw [G.smul _ _ zero_le_two]
        linarith
      obtain ⟨h, hr⟩ := key _ _ 1 hz one_pos le_rfl hμ2 fun c => absurd c (lt_irrefl _)
      refine ⟨h, hr.trans (congrArg Φ ?_)⟩
      rw [smul_smul]
      norm_num
    · have h0 : 0 < G.μ w.1 := lt_trans (by norm_num) (not_le.mp hhalf)
      have hz : e (Φ w.1) = (F (unit w.1), (2 - 2 * G.μ w.1) • unit w.1, 2 - 2 * G.μ w.1) := by
        rw [e1]
        exact ite_eq_right hhalf
      obtain ⟨h, hr⟩ := key _ _ _ hz (by linarith) (by linarith [not_le.mp hhalf])
        (hunit _ h0).le fun _ => hunit _ h0
      refine ⟨h, hr.trans (congrArg Φ ?_)⟩
      change (1 - (2 - 2 * G.μ w.1) / 2) • ((G.μ w.1)⁻¹ • w.1) = w.1
      rw [smul_smul, show 1 - (2 - 2 * G.μ w.1) / 2 = G.μ w.1 by ring, mul_inv_cancel₀ h0.ne',
        one_smul]
  let n := Module.finrank ℝ ((Fin N → ℝ) × E × ℝ)
  let L : ((Fin N → ℝ) × E × ℝ) ≃L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  have hmem (z : L '' W) : L.symm z.1 ∈ W := by
    obtain ⟨w, hw, h⟩ := z.2
    rw [← h, L.symm_apply_apply]
    exact hw
  let i : C(Y, L '' W) :=
    ⟨fun y => ⟨L (e y), mem_image_of_mem _ (heW y).choose⟩,
      (L.continuous.comp hec).subtype_mk _⟩
  let r : C(L '' W, Y) :=
    ⟨fun z => ret ⟨L.symm z.1, hmem z⟩,
      hretc.comp ((L.symm.continuous.comp continuous_subtype_val).subtype_mk _)⟩
  refine ⟨n, L '' W, L.toHomeomorph.isOpenMap W hWo, i, r, fun y => ?_⟩
  obtain ⟨h, hr⟩ := heW y
  have e1 : (⟨L.symm (L (e y)), hmem (i y)⟩ : W) = ⟨e y, h⟩ := Subtype.ext (L.symm_apply_apply _)
  exact (congrArg ret e1).trans hr

end Novikov
