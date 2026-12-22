module

public import Novikov.SmoothCobordism.Slide.Ordered
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Novikov.SmoothCobordism.Slide.Needs
public import Novikov.SmoothCobordism.Rearrange.Orbits
import Novikov.SmoothCobordism.Slide.Zero
import Novikov.SmoothCobordism.Slide.MorseReverse
import Novikov.SmoothCobordism.Slide.Orbit
import Novikov.SmoothCobordism.Rearrange.Order
import Novikov.SmoothCobordism.Rearrange.Values
import Novikov.SmoothCobordism.Level.Manifold
import Novikov.SmoothCobordism.Level.Sphere
import Novikov.SmoothCobordism.Cancel.Straighten
import Novikov.SmoothCobordism.Cancel.Product
import Novikov.SmoothCobordism.Cancel.Boundary

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.RelativeCobordism.MorseFunction.GradientLikeField

universe u

open Novikov.SmoothCobordism.Slide Rearrange

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

theorem IsOrdered.of_toFun_eq {g : c.MorseFunction} {η : g.GradientLikeField}
    {ξ : f.GradientLikeField} (hξ : ξ.IsOrdered) (ht : η.toFun = ξ.toFun)
    (hi : ∀ l, η.criticalOfIndex l = ξ.criticalOfIndex l) : η.IsOrdered := by
  intro l m p q hp hq hne htraj
  rw [hi] at hp hq
  rw [rightHandSet_congr ht, leftHandSet_congr ht] at htraj
  exact hξ l m p q hp hq hne htraj

theorem exists_value_eq_of_tendsto (η : f.GradientLikeField) {x q : c.total} {a : ℝ}
    (hx : f x ∈ Ioo (0 : ℝ) 1) (hq : q ∈ f.criticalPoints) (hxq : x ∈ η.leftHandSet q)
    (haq : a < f q) (hlow : ∃ T ≤ (0 : ℝ), f (flow η T x) < a) :
    ∃ t : ℝ, f (flow η t x) = a := by
  obtain ⟨T, hT, hTv⟩ := hlow
  have hlim : Tendsto (fun t => f (flow η t x)) atTop (𝓝 (f q)) :=
    (f.contMDiff.continuous.tendsto q).comp ((mem_leftHandSet_iff η hx hq).mp hxq)
  obtain ⟨S, hS, hS0⟩ := ((hlim.eventually (lt_mem_nhds haq)).and
    (eventually_ge_atTop (0 : ℝ))).exists
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (hT.trans hS0)
    (f.contMDiff.continuous.comp (continuous_flow_time η x)).continuousOn
    (show a ∈ Icc (f (flow η T x)) (f (flow η S x)) from ⟨hTv.le, hS.le⟩)
  exact ⟨t, ht⟩

theorem exists_cancel_zero_one (hk : 4 ≤ k) (ξ : f.GradientLikeField)
    {p q : c.total} (hp : p ∈ ξ.criticalOfIndex 0) (hq : q ∈ ξ.criticalOfIndex 1)
    {a b₀ b₁ : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb₀ : 0 < b₀) (hpa : b₀ < f p ∧ f p < a)
    (hqa : a < f q ∧ f q < b₁) (hb₁ : b₁ < 1)
    (honly : ∀ r ∈ f.criticalPoints, f r ∈ Icc b₀ b₁ → r = p ∨ r = q)
    (hreg : ∀ r ∈ f.criticalPoints, f r ≠ a)
    (hlow : ∀ r ∈ f.criticalPoints, r ≠ q → a ≤ f r →
      ¬(ξ.rightHandSet r ∩ ξ.leftHandSet q).Nonempty)
    {w w' : c.total} (hw : f w = a) (hw' : f w' = a) (hwq : w ∈ ξ.leftHandSet q)
    (hw'q : w' ∈ ξ.leftHandSet q) (hwp : w ∈ ξ.rightHandSet p)
    (hw'p : w' ∉ ξ.rightHandSet p) :
    ∃ (g : c.MorseFunction) (η : g.GradientLikeField),
      (∀ n, η.criticalOfIndex n = ξ.criticalOfIndex n \ {p, q}) ∧
      ∀ᶠ x in 𝓝ˢ ((cobordismModel (k + 1)).boundary c.total), g x = f x := by
  obtain ⟨hpc, -⟩ := id hp
  obtain ⟨hqc, -⟩ := id hq
  obtain ⟨L⟩ := exists_level f (by omega : 1 ≤ k) ha.1 ha.2 hreg
  have hmem : ∀ z, f z = a → ∃ y, L.incl y = z := fun z hz => by
    change z ∈ range L.incl
    rw [L.range_eq]
    exact hz
  obtain ⟨x, hx⟩ := hmem w hw
  obtain ⟨x', hx'⟩ := hmem w' hw'
  obtain ⟨y, z, -, hyz, -, -⟩ :=
    exists_leftHandSet_pair ξ hq L ha.1 hqa.1 hlow
  have hxq : x ∈ L.incl ⁻¹' ξ.leftHandSet q := by rwa [mem_preimage, hx]
  have hx'q : x' ∈ L.incl ⁻¹' ξ.leftHandSet q := by rwa [mem_preimage, hx']
  have hne : x ≠ x' := by
    intro h
    exact hw'p (by rwa [← hx', ← h, hx])
  have hone : L.incl ⁻¹' ξ.rightHandSet p ∩ L.incl ⁻¹' ξ.leftHandSet q = {x} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨by rwa [mem_preimage, hx], hxq⟩)
    rintro u ⟨hup, huq⟩
    by_contra hux
    have hux' : u ≠ x' := by
      rintro rfl
      rw [mem_preimage, hx'] at hup
      exact hw'p hup
    rw [hyz] at hxq hx'q huq
    simp only [mem_insert_iff, mem_singleton_iff] at hxq hx'q huq hux
    rcases hxq with rfl | rfl <;> rcases hx'q with rfl | rfl <;> rcases huq with rfl | rfl <;>
      first | exact hux rfl | exact hux' rfl | exact hne rfl
  have hfc : Continuous f := f.contMDiff.continuous
  have hcl : IsClosed (range c.side) :=
    (isCompact_range c.side_isSmoothEmbedding.contMDiff.continuous).isClosed
  set W : Set c.total := f ⁻¹' Ioo b₀ b₁ ∩ (range c.side)ᶜ with hWdef
  have hW : IsOpen W := (isOpen_Ioo.preimage hfc).inter hcl.isOpen_compl
  have hpq : f p < f q := hpa.2.trans hqa.1
  have hWt : ξ.trajectory p q ⊆ W := by
    intro u hu
    refine ⟨?_, notMem_side_of_mem_trajectory ξ hpc hqc hu⟩
    rcases hu with rfl | rfl | ⟨h₁, h₂⟩
    · exact ⟨hpa.1, hpq.trans hqa.2⟩
    · exact ⟨hpa.1.trans hpq, hqa.2⟩
    · exact ⟨hpa.1.trans_le (Cancel.le_value_of_mem_rightHandSet ξ h₁),
        (Cancel.value_le_of_mem_leftHandSet ξ h₂).trans_lt hqa.2⟩
  obtain ⟨ξ₁, hidx, hoff, l', m, ⟨S⟩⟩ := Cancel.exists_straightening ξ (l := 0) hp hq L hb₀ hpa
    hqa hb₁ honly ⟨x, hone⟩ (by
      intro u _ _ i j hi _ _ _ y _ hy _
      have hinj : Injective (show EuclideanSpace ℝ (Fin (k + 2 - 0 - 1)) →L[ℝ] (Fin (k + 1) → ℝ)
          from mfderiv (𝓡 (k + 2 - 0 - 1)) (manifoldModel (k + 1)) i y) :=
        (hi.isImmersion.isImmersionOfComplement_complement y).mfderiv_injective (by simp)
      have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by
          rw [finrank_euclideanSpace_fin, Module.finrank_fin_fun]
          omega)
        (f := (show EuclideanSpace ℝ (Fin (k + 2 - 0 - 1)) →L[ℝ] (Fin (k + 1) → ℝ)
          from mfderiv (𝓡 (k + 2 - 0 - 1)) (manifoldModel (k + 1)) i y).toLinearMap)).1 hinj
      rw [LinearMap.range_eq_top.mpr hsurj, top_sup_eq])
    hW hWt (disjoint_left.mpr fun u hu => hu.2)
  obtain ⟨g, η, -, hη, hgf, hηf⟩ := Cancel.exists_cancel_of_straightening S hpc hqc hb₀ hb₁
    (fun u hu => hu.1) (disjoint_left.mpr fun u hu => hu.2) hpq honly
  obtain ⟨g', η', -, -, hidx', hbd⟩ := Cancel.exists_agree_nhds_boundary ξ η hb₀ hb₁ hgf
    fun x hx => by
      have hxW : x ∉ W := fun h => h.2 hx
      exact (hηf hxW).trans (hoff x hxW)
  exact ⟨g', η', fun n => (hidx' n).trans ((hη n).trans (by rw [hidx n])), hbd⟩

theorem exists_eliminate_zero_step (hk : 4 ≤ k) {E : Type u} [TopologicalSpace E]
    [SimplyConnectedSpace E] {π : Type u} [Group π] [MulAction π E] [ContinuousConstSMul π E]
    (p : C(E, c.total)) (hp : IsQuotientCoveringMap p π) (ξ : f.GradientLikeField)
    (hξ : ξ.IsOrdered) (hV : Nonempty V) {z : c.total} (hz : z ∈ ξ.criticalOfIndex 0) :
    ∃ (g : c.MorseFunction) (η : g.GradientLikeField), η.IsOrdered ∧
      (η.criticalOfIndex 0).ncard < (ξ.criticalOfIndex 0).ncard ∧
      (∀ l, η.criticalOfIndex l ⊆ ξ.criticalOfIndex l) ∧
      ∀ᶠ x in 𝓝ˢ ((cobordismModel (k + 1)).boundary c.total), g x = f x := by
  classical
  set val : ℕ → ℝ := fun i => if i = 0 then 1 / 8 else if i = 1 then 3 / 8 else bandValue k i
    with hval
  have hden : (0 : ℝ) < 2 * (k + 3) := by positivity
  have hband : ∀ i, 2 ≤ i → i ≤ k + 2 → bandValue k i ∈ Ioo (1 / 2 : ℝ) 1 := by
    intro i h2 hi
    have h2' : (2 : ℝ) ≤ i := by exact_mod_cast h2
    have hi' : (i : ℝ) ≤ k + 2 := by exact_mod_cast hi
    have h₁ : 0 < (i : ℝ) / (2 * (k + 3)) := div_pos (by linarith) hden
    have h₃ : (i : ℝ) / (2 * (k + 3)) < 1 / 2 := by
      rw [div_lt_iff₀ hden]
      linarith
    unfold bandValue
    constructor <;> linarith
  have hbandmono : ∀ i j, i < j → bandValue k i < bandValue k j := by
    intro i j hij
    have : (i : ℝ) < j := by exact_mod_cast hij
    unfold bandValue
    gcongr
  have hidx : ∀ r ∈ f.criticalPoints, ∃ i, i ≤ k + 2 ∧ r ∈ ξ.criticalOfIndex i :=
    fun r hr => ⟨ξ.index r hr, ξ.index_le r hr, hr, rfl⟩
  have huniq : ∀ r i j, r ∈ ξ.criticalOfIndex i → r ∈ ξ.criticalOfIndex j → i = j := by
    rintro r i j ⟨_, h⟩ ⟨_, h'⟩
    exact h.symm.trans h'
  set a : c.total → ℝ := fun r => if h : r ∈ f.criticalPoints then val (ξ.index r h) else 1 / 2
    with ha
  have haval : ∀ i r, r ∈ ξ.criticalOfIndex i → a r = val i := by
    rintro i r ⟨hr, h⟩
    simp only [ha, dite_eq_left hr, h]
  have hvalmem : ∀ i ≤ k + 2, val i ∈ Ioo (0 : ℝ) 1 := by
    intro i hi
    simp only [hval]
    split_ifs with h0 h1
    · norm_num
    · norm_num
    · have := hband i (by omega) hi
      exact ⟨by linarith [this.1], this.2⟩
  have hvalmono : ∀ i j, i < j → j ≤ k + 2 → val i < val j := by
    intro i j hij hj
    have hj0 : j ≠ 0 := by omega
    by_cases hj1 : j = 1
    · have hi0 : i = 0 := by omega
      simp only [hval, hi0, hj1, ite_true, one_ne_zero, ite_false]
      norm_num
    have hj2 : 2 ≤ j := by omega
    have hbj := (hband j hj2 hj).1
    simp only [hval, ite_eq_right hj0, ite_eq_right hj1]
    split_ifs with h0 h1
    · linarith
    · linarith
    · exact hbandmono i j hij
  have hmono : ∀ r ∈ f.criticalPoints, ∀ s ∈ f.criticalPoints, r ≠ s →
      (ξ.rightHandSet r ∩ ξ.leftHandSet s).Nonempty → a r < a s := by
    intro r hr s hs hne htraj
    obtain ⟨i, -, hi⟩ := hidx r hr
    obtain ⟨j, hj, hj'⟩ := hidx s hs
    rw [haval i r hi, haval j s hj']
    exact hvalmono i j (hξ i j r s hi hj' hne htraj) hj
  obtain ⟨g₁, η₁, hc₁, ht₁, hi₁, hv₁⟩ := ξ.exists_values a (fun r hr => by
    obtain ⟨i, hi, hri⟩ := hidx r hr
    rw [haval i r hri]
    exact hvalmem i hi) hmono
  have hg₁ : ∀ i r, r ∈ η₁.criticalOfIndex i → g₁ r = val i := by
    intro i r hr
    rw [hi₁] at hr
    rw [hv₁ r hr.1, haval i r hr]
  obtain ⟨q, hq, w, w', hw, hw', hwq, hw'q, hwz, hw'z⟩ :=
    exists_one_handle_single_end p hp η₁ hV (z := z)
      (fun r hr => by rw [hg₁ 0 r hr]; simp [hval])
      (fun r hr => by rw [hg₁ 1 r hr]; simp [hval])
      (fun i hi r hr => by
        rw [hg₁ i r hr]
        simp only [hval, ite_eq_right (show i ≠ 0 by omega), ite_eq_right (show i ≠ 1 by omega)])
      (by rw [hi₁]; exact hz)
  rw [hi₁] at hq
  rw [leftHandSet_congr ht₁] at hwq hw'q
  rw [rightHandSet_congr ht₁] at hwz hw'z
  set a' : c.total → ℝ := fun r =>
    if r = z then 1 / 8 else if r = q then 3 / 8
    else if r ∈ ξ.criticalOfIndex 0 then 1 / 16
    else if r ∈ ξ.criticalOfIndex 1 then 7 / 16 else a r with ha'
  have hzq : z ≠ q := fun h => by
    have := huniq z 0 1 hz (h ▸ hq)
    omega
  have ha'z : a' z = 1 / 8 := by simp [ha']
  have ha'q : a' q = 3 / 8 := by simp [ha', hzq.symm]
  have ha'0 : ∀ r ∈ ξ.criticalOfIndex 0, a' r ∈ Icc (1 / 16 : ℝ) (1 / 8) := by
    intro r hr
    have hrq : r ≠ q := fun h => by
      have := huniq r 0 1 hr (h ▸ hq)
      omega
    simp only [ha', ite_eq_right hrq, ite_eq_left hr]
    split_ifs <;> constructor <;> norm_num
  have ha'1 : ∀ r ∈ ξ.criticalOfIndex 1, a' r ∈ Icc (3 / 8 : ℝ) (7 / 16) := by
    intro r hr
    have hrz : r ≠ z := fun h => by
      have := huniq r 1 0 hr (h ▸ hz)
      omega
    have hr0 : r ∉ ξ.criticalOfIndex 0 := fun h => by
      have := huniq r 1 0 hr h
      omega
    simp only [ha', ite_eq_right hrz, ite_eq_right hr0, ite_eq_left hr]
    split_ifs <;> constructor <;> norm_num
  have ha'2 : ∀ i, 2 ≤ i → ∀ r ∈ ξ.criticalOfIndex i, a' r = bandValue k i := by
    intro i hi r hr
    have hrz : r ≠ z := fun h => by
      have := huniq r i 0 hr (h ▸ hz)
      omega
    have hrq : r ≠ q := fun h => by
      have := huniq r i 1 hr (h ▸ hq)
      omega
    have hr0 : r ∉ ξ.criticalOfIndex 0 := fun h => by
      have := huniq r i 0 hr h
      omega
    have hr1 : r ∉ ξ.criticalOfIndex 1 := fun h => by
      have := huniq r i 1 hr h
      omega
    simp only [ha', ite_eq_right hrz, ite_eq_right hrq, ite_eq_right hr0, ite_eq_right hr1]
    rw [haval i r hr]
    simp only [hval, ite_eq_right (show i ≠ 0 by omega), ite_eq_right (show i ≠ 1 by omega)]
  have ha'mem : ∀ r ∈ f.criticalPoints, a' r ∈ Ioo (0 : ℝ) 1 := by
    intro r hr
    obtain ⟨i, hi, hri⟩ := hidx r hr
    match i, hi, hri with
    | 0, _, hri =>
      have := ha'0 r hri
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    | 1, _, hri =>
      have := ha'1 r hri
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    | i + 2, hi, hri =>
      rw [ha'2 _ (by omega) r hri]
      have := hband (i + 2) (by omega) hi
      exact ⟨by linarith [this.1], this.2⟩
  have ha'mono : ∀ r ∈ f.criticalPoints, ∀ s ∈ f.criticalPoints, r ≠ s →
      (ξ.rightHandSet r ∩ ξ.leftHandSet s).Nonempty → a' r < a' s := by
    intro r hr s hs hne htraj
    obtain ⟨i, hi, hri⟩ := hidx r hr
    obtain ⟨j, hj, hsj⟩ := hidx s hs
    have hij := hξ i j r s hri hsj hne htraj
    have hjlow : 2 ≤ j → 1 / 2 < a' s := fun h => by
      rw [ha'2 j h s hsj]
      exact (hband j h hj).1
    match i, j, hij, hri, hsj with
    | 0, 1, _, hri, hsj => linarith [(ha'0 r hri).2, (ha'1 s hsj).1]
    | 0, j + 2, _, hri, _ => linarith [(ha'0 r hri).2, hjlow (by omega)]
    | 1, j + 2, _, hri, _ => linarith [(ha'1 r hri).2, hjlow (by omega)]
    | i + 2, j + 2, hij, hri, hsj =>
      rw [ha'2 _ (by omega) r hri, ha'2 _ (by omega) s hsj]
      exact hbandmono _ _ hij
    | 0, 0, h, _, _ => omega
    | 1, 0, h, _, _ => omega
    | 1, 1, h, _, _ => omega
    | i + 2, 0, h, _, _ => omega
    | i + 2, 1, h, _, _ => omega
  obtain ⟨g₂, η₂, hc₂, ht₂, hi₂, hv₂, hbd₂⟩ := ξ.exists_values_fixing a' ha'mem ha'mono
  have hη₂ : η₂.IsOrdered := hξ.of_toFun_eq ht₂ hi₂
  have hg₂ : ∀ r ∈ f.criticalPoints, g₂ r = a' r := hv₂
  have hzc : z ∈ g₂.criticalPoints := hc₂ ▸ hz.1
  have hqc : q ∈ g₂.criticalPoints := hc₂ ▸ hq.1
  have hgz : g₂ z = 1 / 8 := (hg₂ z hz.1).trans ha'z
  have hgq : g₂ q = 3 / 8 := (hg₂ q hq.1).trans ha'q
  have hcross : ∀ x, g₁ x = 1 / 4 → x ∈ ξ.leftHandSet q →
      g₂ x ∈ Ioo (0 : ℝ) 1 ∧ ∃ t : ℝ, g₂ (flow η₂ t x) = 1 / 4 := by
    intro x hx hxq
    have hxI : g₂ x ∈ Ioo (0 : ℝ) 1 :=
      (apply_mem_Ioo_iff g₁ g₂ x).mp (by rw [hx]; norm_num)
    have hxq' : x ∈ η₂.leftHandSet q := by rwa [leftHandSet_congr ht₂]
    have hxc : x ∉ f.criticalPoints := by
      intro h
      obtain ⟨i, -, hi⟩ := hidx x h
      have h₁ := hg₁ i x (by rwa [hi₁])
      rw [hx] at h₁
      simp only [hval] at h₁
      split_ifs at h₁ with h0 h1
      · norm_num at h₁
      · norm_num at h₁
      · have := (hband i (by omega) (by
          obtain ⟨_, h⟩ := hi
          exact h ▸ ξ.index_le x _)).1
        linarith
    refine ⟨hxI, exists_value_eq_of_tendsto η₂ hxI hqc hxq' (by rw [hgq]; norm_num) ?_⟩
    rcases tendsto_criticalPoint_or_tendsto_zero η₂ hxI with ⟨r, hr, hlim⟩ | hlim
    · have hrf : r ∈ f.criticalPoints := hc₂ ▸ hr
      have hxr : x ∈ η₂.rightHandSet r := (mem_rightHandSet_iff η₂ hxI hr).mpr hlim
      rw [rightHandSet_congr ht₂] at hxr
      have hrq : r ≠ q := by
        rintro rfl
        have hright : Tendsto (fun t => g₂ (flow η₂ t x)) atTop (𝓝 (g₂ r)) :=
          (g₂.contMDiff.continuous.tendsto r).comp ((mem_leftHandSet_iff η₂ hxI hqc).mp hxq')
        have hleft : Tendsto (fun t => g₂ (flow η₂ t x)) atBot (𝓝 (g₂ r)) :=
          (g₂.contMDiff.continuous.tendsto r).comp hlim
        have hcst : ∀ t, g₂ (flow η₂ t x) = g₂ r := fun t =>
          le_antisymm ((monotone_value_flow η₂ x).ge_of_tendsto hright t)
            ((monotone_value_flow η₂ x).le_of_tendsto hleft t)
        have h := strictMono_value_flow η₂ hxI (hc₂ ▸ hxc) (show (0 : ℝ) < 1 by norm_num)
        change g₂ (flow η₂ 0 x) < g₂ (flow η₂ 1 x) at h
        rw [hcst, hcst] at h
        exact lt_irrefl _ h
      obtain ⟨i, -, hi⟩ := hidx r hrf
      have hi0 : i = 0 := by
        have := hξ i 1 r q hi hq hrq ⟨x, hxr, hxq⟩
        omega
      subst hi0
      have hlt : g₂ r < 1 / 4 := by
        rw [hg₂ r hrf]
        linarith [(ha'0 r hi).2]
      have hg : Tendsto (fun t => g₂ (flow η₂ t x)) atBot (𝓝 (g₂ r)) :=
        (g₂.contMDiff.continuous.tendsto r).comp hlim
      obtain ⟨T, h, h'⟩ := ((hg.eventually (gt_mem_nhds hlt)).and
        (eventually_le_atBot (0 : ℝ))).exists
      exact ⟨T, h', h⟩
    · obtain ⟨T, h, h'⟩ := ((hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by
        norm_num))).and (eventually_le_atBot (0 : ℝ))).exists
      exact ⟨T, h', h⟩
  obtain ⟨hwI, t, ht⟩ := hcross w hw hwq
  obtain ⟨hw'I, t', ht'⟩ := hcross w' hw' hw'q
  have hleft : ∀ x, g₂ x ∈ Ioo (0 : ℝ) 1 → x ∈ ξ.leftHandSet q → ∀ s,
      flow η₂ s x ∈ η₂.leftHandSet q := by
    intro x hx hxq s
    exact (flow_mem_leftHandSet_iff hx hqc s).mpr (by rwa [leftHandSet_congr ht₂])
  have hqidx : q ∈ η₂.criticalOfIndex 1 := by rwa [hi₂]
  have hzidx : z ∈ η₂.criticalOfIndex 0 := by rwa [hi₂]
  obtain ⟨g₃, η₃, h₃, hbd₃⟩ := exists_cancel_zero_one hk η₂ hzidx hqidx (a := 1 / 4)
    (b₀ := 3 / 32) (b₁ := 13 / 32) (by norm_num) (by norm_num) (by rw [hgz]; norm_num)
    (by rw [hgq]; norm_num) (by norm_num)
    (fun r hr h => by
      have hrf : r ∈ f.criticalPoints := hc₂ ▸ hr
      rw [hg₂ r hrf] at h
      obtain ⟨i, hi, hri⟩ := hidx r hrf
      by_contra hcon
      rw [not_or] at hcon
      match i, hi, hri with
      | 0, _, hri =>
        have : a' r = 1 / 16 := by
          have hrq : r ≠ q := hcon.2
          simp only [ha', ite_eq_right hcon.1, ite_eq_right hrq, ite_eq_left hri]
        rw [this] at h
        norm_num at h
      | 1, _, hri =>
        have : a' r = 7 / 16 := by
          have hr0 : r ∉ ξ.criticalOfIndex 0 := fun h => by
            have := huniq r 1 0 hri h
            omega
          simp only [ha', ite_eq_right hcon.1, ite_eq_right hcon.2, ite_eq_right hr0, ite_eq_left hri]
        rw [this] at h
        norm_num at h
      | i + 2, hi, hri =>
        rw [ha'2 _ (by omega) r hri] at h
        have := (hband (i + 2) (by omega) hi).1
        linarith [h.2])
    (fun r hr h => by
      have hrf : r ∈ f.criticalPoints := hc₂ ▸ hr
      rw [hg₂ r hrf] at h
      obtain ⟨i, hi, hri⟩ := hidx r hrf
      match i, hi, hri with
      | 0, _, hri => linarith [(ha'0 r hri).2]
      | 1, _, hri => linarith [(ha'1 r hri).1]
      | i + 2, hi, hri =>
        rw [ha'2 _ (by omega) r hri] at h
        have := (hband (i + 2) (by omega) hi).1
        linarith)
    (fun r hr hrq hle htraj => by
      have hrf : r ∈ f.criticalPoints := hc₂ ▸ hr
      rw [hg₂ r hrf] at hle
      rw [rightHandSet_congr ht₂, leftHandSet_congr ht₂] at htraj
      obtain ⟨i, -, hri⟩ := hidx r hrf
      have hi0 : i = 0 := by
        have := hξ i 1 r q hri hq hrq htraj
        omega
      subst hi0
      linarith [(ha'0 r hri).2])
    (w := flow η₂ t w) (w' := flow η₂ t' w') ht ht' (hleft w hwI hwq t)
    (hleft w' hw'I hw'q t') (by
      refine (flow_mem_rightHandSet_iff hwI hzc t).mpr ?_
      rwa [rightHandSet_congr ht₂]) (by
      intro h
      have := (flow_mem_rightHandSet_iff hw'I hzc t').mp h
      rw [rightHandSet_congr ht₂] at this
      exact hw'z this)
  obtain ⟨η₄, hη₄, hord⟩ := η₃.exists_field_transverse_order
  have hsub : ∀ l, η₄.criticalOfIndex l = ξ.criticalOfIndex l \ {z, q} := fun l => by
    rw [hη₄, h₃, hi₂]
  refine ⟨g₃, η₄, hord, ?_, fun l => (hsub l).subset.trans sdiff_subset, by
    filter_upwards [hbd₃, hbd₂] with x h₁ h₂ using h₁.trans h₂⟩
  have hfin : (ξ.criticalOfIndex 0).Finite :=
    ξ.finite_criticalPoints.subset fun r hr => hr.1
  refine ncard_lt_ncard ?_ hfin
  rw [hsub]
  exact ⟨sdiff_subset, fun h => (h hz).2 (Or.inl rfl)⟩

theorem exists_eliminate_zero (hk : 4 ≤ k) {E : Type u} [TopologicalSpace E]
    [SimplyConnectedSpace E] {π : Type u} [Group π] [MulAction π E] [ContinuousConstSMul π E]
    (p : C(E, c.total)) (hp : IsQuotientCoveringMap p π) (hV : Nonempty V)
    (ξ : f.GradientLikeField) (hξ : ξ.IsOrdered) :
    ∃ (g : c.MorseFunction) (η : g.GradientLikeField), η.IsOrdered ∧
      η.criticalOfIndex 0 = ∅ ∧ (∀ l, η.criticalOfIndex l ⊆ ξ.criticalOfIndex l) ∧
      ∀ᶠ x in 𝓝ˢ ((cobordismModel (k + 1)).boundary c.total), g x = f x := by
  induction hn : (ξ.criticalOfIndex 0).ncard using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    rcases eq_empty_or_nonempty (ξ.criticalOfIndex 0) with h | ⟨z, hz⟩
    · exact ⟨f, ξ, hξ, h, fun _ => Subset.rfl, Eventually.of_forall fun _ => rfl⟩
    obtain ⟨g, η, hη, hlt, hsub, hbd⟩ := exists_eliminate_zero_step hk p hp ξ hξ hV hz
    obtain ⟨g', η', hη', h0, hsub', hbd'⟩ := ih _ (hn ▸ hlt) η hη rfl
    refine ⟨g', η', hη', h0, fun l => (hsub' l).trans (hsub l), ?_⟩
    filter_upwards [hbd', hbd] with x h₁ h₂ using h₁.trans h₂

end Novikov.SmoothCobordism.RelativeCobordism.MorseFunction.GradientLikeField
