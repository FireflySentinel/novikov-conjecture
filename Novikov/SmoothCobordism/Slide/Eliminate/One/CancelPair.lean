module

public import Novikov.SmoothCobordism.Slide.Ordered
public import Novikov.SmoothCobordism.Slide.Needs
public import Novikov.SmoothCobordism.Level.Manifold
public import Novikov.SmoothCobordism.Level.Sphere
public import Novikov.SmoothCobordism.Slide.LevelDiffeomorph
public import Novikov.SmoothCobordism.Rearrange.Values
public import Novikov.SmoothCobordism.Cancel.Boundary

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {g : c.MorseFunction}

theorem exists_cancel_one_two (hk : 4 ≤ k) (η : g.GradientLikeField) (hη : η.IsOrdered)
    (h₀ : η.criticalOfIndex 0 = ∅) {z Q : c.total} (hz : z ∈ η.criticalOfIndex 1)
    (hQ : Q ∈ η.criticalOfIndex 2) {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1)
    (hreg : ∀ r ∈ g.criticalPoints, g r ≠ b)
    (hlow : ∀ r (hr : r ∈ g.criticalPoints), g r < b → η.index r hr = 1) (hzb : g z < b)
    (L : g.Level b) (γ : HandleSphere 2 → L.manifold)
    (hγ : ContMDiff (𝓡 1) (manifoldModel (k + 1)) ∞ γ)
    (hγQ : ∀ θ, L.incl (γ θ) ∈ η.leftHandSet Q) (S : HandleSphere (k + 1) → L.manifold)
    (hS : Manifold.IsSmoothEmbedding (𝓡 k) (manifoldModel (k + 1)) ∞ S)
    (hSr : range S = L.incl ⁻¹' η.rightHandSet z)
    (s₀ : HandleSphere (k + 1)) (θ₀ : HandleSphere 2) (hγS : γ θ₀ = S s₀)
    (hone : ∀ x : L.manifold, L.incl x ∈ η.leftHandSet Q → L.incl x ∈ η.rightHandSet z → x = S s₀)
    (htr : LinearMap.range (show EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin (k + 1) → ℝ) from
          mfderiv (𝓡 k) (manifoldModel (k + 1)) S s₀).toLinearMap ⊔
        LinearMap.range (show EuclideanSpace ℝ (Fin 1) →L[ℝ] (Fin (k + 1) → ℝ) from
          mfderiv (𝓡 1) (manifoldModel (k + 1)) γ θ₀).toLinearMap = ⊤) :
    ∃ (g' : c.MorseFunction) (η' : g'.GradientLikeField),
      (∀ l, η'.criticalOfIndex l = η.criticalOfIndex l \ {z, Q}) ∧
      ∀ᶠ x in 𝓝ˢ ((cobordismModel (k + 1)).boundary c.total), g' x = g x := by
  classical
  obtain ⟨hzc, hzi⟩ := id hz
  obtain ⟨hQc, hQi⟩ := id hQ
  have huniq : ∀ r i j, r ∈ η.criticalOfIndex i → r ∈ η.criticalOfIndex j → i = j := by
    rintro r i j ⟨_, h⟩ ⟨_, h'⟩
    exact h.symm.trans h'
  have hidx : ∀ r ∈ g.criticalPoints, ∃ i, 1 ≤ i ∧ i ≤ k + 2 ∧ r ∈ η.criticalOfIndex i := by
    intro r hr
    refine ⟨η.index r hr, Nat.one_le_iff_ne_zero.2 fun e => ?_, η.index_le r hr, hr, rfl⟩
    have h : r ∈ η.criticalOfIndex 0 := ⟨hr, e⟩
    rw [h₀] at h
    exact h
  have hzQ : z ≠ Q := fun e => by
    have := huniq z 1 2 hz (e ▸ hQ)
    omega
  obtain ⟨a, haval⟩ : ∃ a : c.total → ℝ, ∀ i r, r ∈ η.criticalOfIndex i →
      a r = if i = 1 then (if r = z then 1 / 4 else 1 / 8)
        else if i = 2 then (if r = Q then 1 / 2 else 5 / 8)
        else 3 / 4 + (i : ℝ) / (4 * (k + 3)) := by
    refine ⟨fun r => if h : r ∈ g.criticalPoints then
      (if η.index r h = 1 then (if r = z then 1 / 4 else 1 / 8)
        else if η.index r h = 2 then (if r = Q then 1 / 2 else 5 / 8)
        else 3 / 4 + (η.index r h : ℝ) / (4 * (k + 3))) else 1 / 2, fun i r => ?_⟩
    rintro ⟨hr, h⟩
    simp only [dite_eq_left hr, h]
  have hclass : ∀ i r, r ∈ η.criticalOfIndex i → 1 ≤ i → i ≤ k + 2 →
      (i = 1 ∧ (r = z ∧ a r = 1 / 4 ∨ r ≠ z ∧ a r = 1 / 8)) ∨
      (i = 2 ∧ (r = Q ∧ a r = 1 / 2 ∨ r ≠ Q ∧ a r = 5 / 8)) ∨
      (3 ≤ i ∧ a r = 3 / 4 + (i : ℝ) / (4 * (k + 3)) ∧ 3 / 4 < a r ∧ a r < 1) := by
    intro i r hr hi1 hi2
    have h := haval i r hr
    by_cases h1 : i = 1
    · rw [ite_eq_left h1] at h
      refine Or.inl ⟨h1, ?_⟩
      by_cases hrz : r = z
      · rw [ite_eq_left hrz] at h
        exact Or.inl ⟨hrz, h⟩
      · rw [ite_eq_right hrz] at h
        exact Or.inr ⟨hrz, h⟩
    rw [ite_eq_right h1] at h
    by_cases h2 : i = 2
    · rw [ite_eq_left h2] at h
      refine Or.inr (Or.inl ⟨h2, ?_⟩)
      by_cases hrQ : r = Q
      · rw [ite_eq_left hrQ] at h
        exact Or.inl ⟨hrQ, h⟩
      · rw [ite_eq_right hrQ] at h
        exact Or.inr ⟨hrQ, h⟩
    rw [ite_eq_right h2] at h
    have hD : (0 : ℝ) < 4 * (k + 3) := by positivity
    have hi0 : (0 : ℝ) < i := by exact_mod_cast hi1
    have hik : (i : ℝ) ≤ k + 2 := by exact_mod_cast hi2
    have h3 : 0 < (i : ℝ) / (4 * (k + 3)) := div_pos hi0 hD
    have h4 : (i : ℝ) / (4 * (k + 3)) < 1 / 4 := by
      rw [div_lt_iff₀ hD]
      linarith
    exact Or.inr (Or.inr ⟨by omega, h, by linarith, by linarith⟩)
  have haz : a z = 1 / 4 := by
    rw [haval 1 z hz, ite_eq_left rfl, ite_eq_left rfl]
  have haQ : a Q = 1 / 2 := by
    rw [haval 2 Q hQ, ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left rfl]
  have hlow1 : ∀ r ∈ g.criticalPoints, ∀ j, r ∈ η.criticalOfIndex j → j < 2 → a r ≤ 1 / 4 := by
    intro r hr j hj hj2
    obtain ⟨i, hi1, hi2, hi⟩ := hidx r hr
    obtain rfl := huniq r i j hi hj
    rcases hclass i r hi hi1 hi2 with ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact h.le
    · rw [h]
      norm_num
    · omega
    · omega
  have hhigh2 : ∀ r ∈ g.criticalPoints, ∀ j, r ∈ η.criticalOfIndex j → 1 < j → 1 / 2 ≤ a r := by
    intro r hr j hj hj1
    obtain ⟨i, hi1, hi2, hi⟩ := hidx r hr
    obtain rfl := huniq r i j hi hj
    rcases hclass i r hi hi1 hi2 with ⟨h, -⟩ | ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩ | ⟨-, -, h, -⟩
    · omega
    · exact h.ge
    · rw [h]
      norm_num
    · linarith
  have hamem : ∀ r ∈ g.criticalPoints, a r ∈ Ioo (0 : ℝ) 1 := by
    intro r hr
    obtain ⟨i, hi1, hi2, hi⟩ := hidx r hr
    rcases hclass i r hi hi1 hi2 with ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩ | ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩ | ⟨-, -, h, h'⟩
    iterate 4
      rw [h]
      norm_num
    exact ⟨by linarith, h'⟩
  have hmono : ∀ p ∈ g.criticalPoints, ∀ q ∈ g.criticalPoints, p ≠ q →
      (η.rightHandSet p ∩ η.leftHandSet q).Nonempty → a p < a q := by
    intro p hp q hq hne htraj
    obtain ⟨i, hi1, hi2, hi⟩ := hidx p hp
    obtain ⟨j, hj1, hj2, hj⟩ := hidx q hq
    have hij := hη i j p q hi hj hne htraj
    by_cases hj' : j < 3
    · have h1 := hlow1 p hp i hi (by omega)
      have h2 := hhigh2 q hq j hj (by omega)
      linarith
    rcases hclass j q hj hj1 hj2 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, hq', hq'', -⟩
    · omega
    · omega
    rcases hclass i p hi hi1 hi2 with ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩ | ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩ | ⟨-, h, -⟩
    iterate 4 linarith
    have hD : (0 : ℝ) < 4 * (k + 3) := by positivity
    have hcast : (i : ℝ) < j := by exact_mod_cast hij
    have hdiv := div_lt_div_of_pos_right hcast hD
    linarith
  obtain ⟨g1, η1, hc1, hf1, hidx1, hv1, hbd1⟩ := η.exists_values_fixing a hamem hmono
  have hzc1 : z ∈ g1.criticalPoints := hc1.symm ▸ hzc
  have hQc1 : Q ∈ g1.criticalPoints := hc1.symm ▸ hQc
  have hgz : g1 z = 1 / 4 := (hv1 z hzc).trans haz
  have hgQ : g1 Q = 1 / 2 := (hv1 Q hQc).trans haQ
  have hz1 : z ∈ η1.criticalOfIndex 1 := by rwa [hidx1]
  have hQ1 : Q ∈ η1.criticalOfIndex 2 := by rwa [hidx1]
  have hcase : ∀ r ∈ g1.criticalPoints, r = z ∨ r = Q ∨ g1 r < 3 / 16 ∨ 9 / 16 < g1 r := by
    intro r hr
    have hr' : r ∈ g.criticalPoints := hc1 ▸ hr
    obtain ⟨i, hi1, hi2, hi⟩ := hidx r hr'
    rw [hv1 r hr']
    rcases hclass i r hi hi1 hi2 with ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩ | ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩ | ⟨-, -, h, -⟩
    · exact Or.inl h
    · refine Or.inr (Or.inr (Or.inl ?_))
      rw [h]
      norm_num
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr (Or.inr ?_))
      rw [h]
      norm_num
    · exact Or.inr (Or.inr (Or.inr (by linarith)))
  have hreg1 : ∀ r ∈ g1.criticalPoints, g1 r ≠ 3 / 8 := by
    intro r hr h
    rcases hcase r hr with rfl | rfl | h' | h'
    · rw [hgz] at h
      norm_num at h
    · rw [hgQ] at h
      norm_num at h
    · rw [h] at h'
      norm_num at h'
    · rw [h] at h'
      norm_num at h'
  obtain ⟨L1⟩ := g1.exists_level (by omega : 1 ≤ k) (by norm_num : (0 : ℝ) < 3 / 8)
    (by norm_num : (3 : ℝ) / 8 < 1) hreg1
  obtain ⟨S1, hS1, hS1r, -⟩ := exists_rightHandSphere η1 hz1 (by omega : 1 ≠ k + 1) L1
    (by norm_num : (3 : ℝ) / 8 < 1) (by rw [hgz]; norm_num) fun r hr hne hle hn => by
      have hr' : r ∈ g.criticalPoints := hc1 ▸ hr
      rw [rightHandSet_congr hf1, leftHandSet_congr hf1] at hn
      obtain ⟨j, -, -, hj⟩ := hidx r hr'
      have h1 := hhigh2 r hr' j hj (hη 1 j z r hz hj hne.symm hn)
      rw [hv1 r hr'] at hle
      linarith
  obtain ⟨T1, hT1, hT1r, -⟩ := exists_leftHandSphereEmbedding η1 hQ1 (by omega : 2 ≠ 1) L1
    (by norm_num : (0 : ℝ) < 3 / 8) (by rw [hgQ]; norm_num) fun r hr hne hle hn => by
      have hr' : r ∈ g.criticalPoints := hc1 ▸ hr
      rw [rightHandSet_congr hf1, leftHandSet_congr hf1] at hn
      obtain ⟨j, -, -, hj⟩ := hidx r hr'
      have h1 := hlow1 r hr' j hj (hη j 2 r Q hj hQ hne hn)
      rw [hv1 r hr'] at hle
      linarith
  have hval : ∀ x, g (L.incl x) = b := fun x => by
    have h : L.incl x ∈ g.toFun ⁻¹' {b} := L.range_eq ▸ mem_range_self x
    exact h
  have hval1 : ∀ y, g1 (L1.incl y) = 3 / 8 := fun y => by
    have h : L1.incl y ∈ g1.toFun ⁻¹' {(3 / 8 : ℝ)} := L1.range_eq ▸ mem_range_self y
    exact h
  have hI : ∀ x, g1 (L.incl x) ∈ Ioo (0 : ℝ) 1 := fun x =>
    (apply_mem_Ioo_iff g g1 _).1 (by rw [hval]; exact hb)
  have hnc : ∀ x, L.incl x ∉ g1.criticalPoints := fun x h =>
    hreg _ (hc1 ▸ h) (hval x)
  have hSmem : ∀ x, L.incl x ∈ η.rightHandSet z → L.incl x ∈ hitSet η1 (3 / 8) := by
    intro x hx
    have hbot : Tendsto (fun t => flow η1 t (L.incl x)) atBot (𝓝 z) :=
      (mem_rightHandSet_iff η1 (hI x) hzc1).1 (by rwa [rightHandSet_congr hf1])
    obtain ⟨t₁, h₁⟩ := (((g1.contMDiff.continuous.tendsto z).comp hbot).eventually
      (gt_mem_nhds (show g1 z < 3 / 8 by rw [hgz]; norm_num))).exists
    obtain ⟨t₂, h₂⟩ : ∃ t, 3 / 8 < g1 (flow η1 t (L.incl x)) := by
      rcases tendsto_criticalPoint_or_tendsto_one η1 (hI x) with ⟨p, hp, ht⟩ | ht
      · have hpz : p ≠ z := by
          rintro rfl
          have hm := strictMono_value_flow η1 (hI x) (hnc x) (zero_lt_one' ℝ)
          have h0 := le_value_of_tendsto_atBot hbot 0
          have h1 := value_le_of_tendsto_atTop ht 1
          exact absurd (h1.trans h0) (not_le.2 hm)
        have hp' : p ∈ g.criticalPoints := hc1 ▸ hp
        obtain ⟨j, -, -, hj⟩ := hidx p hp'
        have hmem : L.incl x ∈ η.leftHandSet p := by
          rw [← leftHandSet_congr hf1]
          exact (mem_leftHandSet_iff η1 (hI x) hp).2 ht
        have h1 := hhigh2 p hp' j hj (hη 1 j z p hz hj hpz.symm ⟨_, hx, hmem⟩)
        rw [← hv1 p hp'] at h1
        exact (((g1.contMDiff.continuous.tendsto p).comp ht).eventually
          (lt_mem_nhds (show 3 / 8 < g1 p by linarith))).exists
      · exact (ht.eventually (lt_mem_nhds (by norm_num : (3 : ℝ) / 8 < 1))).exists
    exact ⟨hI x, hnc x, exists_value_eq_of_lt h₁.le h₂.le⟩
  have hγmem : ∀ x, L.incl x ∈ η.leftHandSet Q → L.incl x ∈ hitSet η1 (3 / 8) := by
    intro x hx
    have htop : Tendsto (fun t => flow η1 t (L.incl x)) atTop (𝓝 Q) :=
      (mem_leftHandSet_iff η1 (hI x) hQc1).1 (by rwa [leftHandSet_congr hf1])
    obtain ⟨t₂, h₂⟩ := (((g1.contMDiff.continuous.tendsto Q).comp htop).eventually
      (lt_mem_nhds (show 3 / 8 < g1 Q by rw [hgQ]; norm_num))).exists
    obtain ⟨t₁, h₁⟩ : ∃ t, g1 (flow η1 t (L.incl x)) < 3 / 8 := by
      rcases tendsto_criticalPoint_or_tendsto_zero η1 (hI x) with ⟨p, hp, ht⟩ | ht
      · have hpQ : p ≠ Q := by
          rintro rfl
          have hm := strictMono_value_flow η1 (hI x) (hnc x) (zero_lt_one' ℝ)
          have h0 := le_value_of_tendsto_atBot ht 0
          have h1 := value_le_of_tendsto_atTop htop 1
          exact absurd (h1.trans h0) (not_le.2 hm)
        have hp' : p ∈ g.criticalPoints := hc1 ▸ hp
        obtain ⟨j, -, -, hj⟩ := hidx p hp'
        have hmem : L.incl x ∈ η.rightHandSet p := by
          rw [← rightHandSet_congr hf1]
          exact (mem_rightHandSet_iff η1 (hI x) hp).2 ht
        have h1 := hlow1 p hp' j hj (hη j 2 p Q hj hQ hpQ ⟨_, hmem, hx⟩)
        rw [← hv1 p hp'] at h1
        exact (((g1.contMDiff.continuous.tendsto p).comp ht).eventually
          (gt_mem_nhds (show g1 p < 3 / 8 by linarith))).exists
      · exact (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 3 / 8))).exists
    exact ⟨hI x, hnc x, exists_value_eq_of_lt h₁.le h₂.le⟩
  have hSz : ∀ s, L.incl (S s) ∈ η.rightHandSet z := fun s => by
    have h : S s ∈ range S := mem_range_self s
    rwa [hSr] at h
  have : Nonempty L.manifold := ⟨S s₀⟩
  have : Nonempty L1.manifold := by
    have h : hitPoint η1 (3 / 8) (L.incl (S s₀)) ∈ g1.toFun ⁻¹' {(3 / 8 : ℝ)} :=
      value_hitPoint (hSmem _ (hSz s₀))
    rw [← L1.range_eq] at h
    obtain ⟨y, -⟩ := h
    exact ⟨y⟩
  obtain ⟨Φ, hsrc, htgt, hΦ⟩ := exists_level_partialDiffeomorph hf1 L L1
  have hsrcS : ∀ s, S s ∈ Φ.source := fun s => by
    rw [hsrc]
    exact hSmem _ (hSz s)
  have hsrcγ : ∀ θ, γ θ ∈ Φ.source := fun θ => by
    rw [hsrc]
    exact hγmem _ (hγQ θ)
  have hΦr : ∀ x ∈ Φ.source, ∀ p ∈ g1.criticalPoints,
      (L1.incl (Φ x) ∈ η1.rightHandSet p ↔ L.incl x ∈ η1.rightHandSet p) := by
    intro x hx p hp
    rw [hΦ x hx]
    exact flow_mem_rightHandSet_iff (hI x) hp _
  have hΦl : ∀ x ∈ Φ.source, ∀ p ∈ g1.criticalPoints,
      (L1.incl (Φ x) ∈ η1.leftHandSet p ↔ L.incl x ∈ η1.leftHandSet p) := by
    intro x hx p hp
    rw [hΦ x hx]
    exact flow_mem_leftHandSet_iff (hI x) hp _
  have hΦS : ∀ s, Φ (S s) ∈ range S1 := fun s => by
    rw [hS1r, mem_preimage, hΦr _ (hsrcS s) z hzc1, rightHandSet_congr hf1]
    exact hSz s
  have hΦγ : ∀ θ, Φ (γ θ) ∈ range T1 := fun θ => by
    rw [hT1r, mem_preimage, hΦl _ (hsrcγ θ) Q hQc1, leftHandSet_congr hf1]
    exact hγQ θ
  have hbQ : b < g Q := by
    refine lt_of_le_of_ne (not_lt.1 fun h => ?_) (hreg Q hQc).symm
    have := hlow Q hQc h
    omega
  have hcross : ∀ w, w ∈ range S1 → w ∈ range T1 → w = Φ (S s₀) := by
    intro w hw1 hw2
    rw [hS1r, mem_preimage] at hw1
    rw [hT1r, mem_preimage] at hw2
    have hwI : g (L1.incl w) ∈ Ioo (0 : ℝ) 1 :=
      (apply_mem_Ioo_iff g1 g _).1 (by rw [hval1]; norm_num)
    have hwc : L1.incl w ∉ g.criticalPoints := fun h => hreg1 _ (hc1.symm ▸ h) (hval1 w)
    have hwt : w ∈ Φ.target := by
      rw [htgt]
      have hbot := (mem_rightHandSet_iff η hwI hzc).1 (by rwa [← rightHandSet_congr hf1])
      have htop := (mem_leftHandSet_iff η hwI hQc).1 (by rwa [← leftHandSet_congr hf1])
      obtain ⟨t₁, h₁⟩ := (((g.contMDiff.continuous.tendsto z).comp hbot).eventually
        (gt_mem_nhds hzb)).exists
      obtain ⟨t₂, h₂⟩ := (((g.contMDiff.continuous.tendsto Q).comp htop).eventually
        (lt_mem_nhds hbQ)).exists
      exact ⟨hwI, hwc, exists_value_eq_of_lt h₁.le h₂.le⟩
    have hu : Φ.toPartialEquiv.symm w ∈ Φ.source := Φ.toPartialEquiv.map_target hwt
    have hwu : Φ (Φ.toPartialEquiv.symm w) = w := Φ.toPartialEquiv.right_inv hwt
    have hu1 : L.incl (Φ.toPartialEquiv.symm w) ∈ η.rightHandSet z := by
      rw [← rightHandSet_congr hf1, ← hΦr _ hu z hzc1, hwu]
      exact hw1
    have hu2 : L.incl (Φ.toPartialEquiv.symm w) ∈ η.leftHandSet Q := by
      rw [← leftHandSet_congr hf1, ← hΦl _ hu Q hQc1, hwu]
      exact hw2
    rw [← hone _ hu2 hu1, hwu]
  obtain ⟨s1, hs1⟩ := hΦS s₀
  obtain ⟨y1, hy1⟩ : Φ (S s₀) ∈ range T1 := hγS ▸ hΦγ θ₀
  have hone' : ∃! y, T1 y ∈ range S1 := by
    refine ⟨y1, by change T1 y1 ∈ range S1; rw [hy1]; exact hΦS s₀, fun y hy => ?_⟩
    exact hT1.isEmbedding.injective ((hcross _ hy (mem_range_self y)).trans hy1.symm)
  have htr' : Whitney.IsTransverse (EuclideanSpace ℝ (Fin (1 + 1 - 1)))
      (EuclideanSpace ℝ (Fin (k + 2 - 1 - 1))) (manifoldModel (k + 1)) T1 S1 := by
    intro y y' h
    have hy : y = y1 := hone'.unique ⟨y', h.symm⟩ (by rw [hy1]; exact hΦS s₀)
    have hy' : y' = s1 := hS1.isEmbedding.injective (by rw [← h, hy, hy1, hs1])
    rw [hy, hy']
    have hFS : ContMDiff (𝓡 k) (manifoldModel (k + 1)) ∞ (Φ ∘ S) :=
      Φ.contMDiffOn_toFun.comp_contMDiff hS.contMDiff hsrcS
    have hFγ : ContMDiff (𝓡 1) (manifoldModel (k + 1)) ∞ (Φ ∘ γ) :=
      Φ.contMDiffOn_toFun.comp_contMDiff hγ hsrcγ
    have hrS := GradientLikeField.range_mfderiv_le (y := s₀) (z := s1) hFS hS1
      (range_subset_iff.2 hΦS) hs1.symm
    have hrγ := GradientLikeField.range_mfderiv_le (y := θ₀) (z := y1) hFγ hT1
      (range_subset_iff.2 hΦγ) ((congrArg Φ hγS).trans hy1.symm)
    have hΦd : MDifferentiableAt (manifoldModel (k + 1)) (manifoldModel (k + 1)) Φ (S s₀) :=
      (Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds (hsrcS s₀))).mdifferentiableAt
        (by simp)
    have hdS := mfderiv_comp s₀ hΦd (hS.contMDiff.mdifferentiableAt (by simp))
    have hdγ := mfderiv_comp_of_eq (x := θ₀) hΦd (hγ.mdifferentiableAt (by simp)) hγS
    set dΦ : (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) :=
      mfderiv (manifoldModel (k + 1)) (manifoldModel (k + 1)) Φ (S s₀) with hdΦ
    set dS : EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin (k + 1) → ℝ) :=
      mfderiv (𝓡 k) (manifoldModel (k + 1)) S s₀ with hdSd
    set dγ : EuclideanSpace ℝ (Fin 1) →L[ℝ] (Fin (k + 1) → ℝ) :=
      mfderiv (𝓡 1) (manifoldModel (k + 1)) γ θ₀ with hdγd
    set dS1 : EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin (k + 1) → ℝ) :=
      mfderiv (𝓡 k) (manifoldModel (k + 1)) S1 s1 with hdS1
    set dT1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] (Fin (k + 1) → ℝ) :=
      mfderiv (𝓡 1) (manifoldModel (k + 1)) T1 y1 with hdT1
    have hsurj : Surjective dΦ :=
      ((Φ.isLocalDiffeomorphAt _ _ _ (hsrcS s₀)).mfderivToContinuousLinearEquiv
        (by simp)).surjective
    have h1 : ∀ v, dΦ (dS v) ∈ LinearMap.range dS1.toLinearMap := fun v =>
      hrS ⟨v, DFunLike.congr_fun hdS v⟩
    have he : ∀ p, p = S s₀ → ∀ w : Fin (k + 1) → ℝ, (show Fin (k + 1) → ℝ from
        mfderiv (manifoldModel (k + 1)) (manifoldModel (k + 1)) Φ p w) = dΦ w := by
      rintro p rfl w
      rfl
    have h2 : ∀ v, dΦ (dγ v) ∈ LinearMap.range dT1.toLinearMap := fun v =>
      hrγ ⟨v, (DFunLike.congr_fun hdγ v).trans (he _ hγS (dγ v))⟩
    have htr0 : LinearMap.range dS.toLinearMap ⊔ LinearMap.range dγ.toLinearMap = ⊤ := htr
    have hsup : LinearMap.range dT1.toLinearMap ⊔ LinearMap.range dS1.toLinearMap = ⊤ := by
      have hmap : (LinearMap.range dS.toLinearMap ⊔ LinearMap.range dγ.toLinearMap).map
          dΦ.toLinearMap ≤ LinearMap.range dT1.toLinearMap ⊔ LinearMap.range dS1.toLinearMap := by
        rw [Submodule.map_sup]
        refine sup_le ?_ ?_
        · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
          exact Submodule.mem_sup_right (h1 v)
        · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
          exact Submodule.mem_sup_left (h2 v)
      rw [htr0, Submodule.map_top, LinearMap.range_eq_top.2 (by exact hsurj)] at hmap
      exact top_le_iff.1 hmap
    intro v
    have hv : v ∈ (⊤ : Submodule ℝ (Fin (k + 1) → ℝ)) := Submodule.mem_top
    rw [← hsup] at hv
    obtain ⟨_, ⟨v₁, rfl⟩, _, ⟨v₂, rfl⟩, hv'⟩ := Submodule.mem_sup.1 hv
    exact ⟨(v₁, v₂), hv'⟩
  have hside : IsOpen (range c.side)ᶜ :=
    (isCompact_range c.side_isSmoothEmbedding.contMDiff.continuous).isClosed.isOpen_compl
  obtain ⟨g2, η2, -, hη2, hgf, hηf⟩ := η1.exists_cancel (l := 1) hz1 hQ1 (b₀ := 3 / 16)
    (b₁ := 9 / 16) L1 (by norm_num) (by rw [hgz]; norm_num) (by rw [hgQ]; norm_num)
    (by norm_num)
    (fun r hr h => by
      rcases hcase r hr with h' | h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr h'
      · exact absurd h.1 (not_le.2 h')
      · exact absurd h.2 (not_le.2 h'))
    S1 T1 hS1 hT1 hS1r hT1r hone' htr' hside
    (fun x hx => GradientLikeField.notMem_side_of_mem_trajectory η1 hzc1 hQc1 hx)
  obtain ⟨g', η', -, -, hidx', hbd⟩ := Cancel.exists_agree_nhds_boundary η1 η2
    (by norm_num : (0 : ℝ) < 3 / 16) (by norm_num : (9 : ℝ) / 16 < 1) hgf
    fun x hx => hηf (not_not_intro hx)
  refine ⟨g', η', fun l => ?_, ?_⟩
  · rw [hidx', hη2, hidx1]
  · filter_upwards [hbd, hbd1] with x h h'
    exact h.trans h'

end Novikov.SmoothCobordism.Slide
