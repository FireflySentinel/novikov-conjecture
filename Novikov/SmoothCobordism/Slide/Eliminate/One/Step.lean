module

public import Novikov.SmoothCobordism.Slide.Eliminate.One.Circle
public import Novikov.SmoothCobordism.Slide.Eliminate.One.Orbits
public import Novikov.SmoothCobordism.Slide.Eliminate.One.Birth
public import Novikov.SmoothCobordism.Slide.Eliminate.One.Move
public import Novikov.SmoothCobordism.Slide.Eliminate.One.Finish
public import Novikov.SmoothCobordism.Slide.Eliminate.One.Chart
public import Novikov.SmoothCobordism.Slide.Eliminate.One.Homotopy
public import Novikov.SmoothCobordism.Slide.Eliminate.One.Derivative
public import Novikov.SmoothCobordism.Slide.Eliminate.Zero
public import Novikov.SmoothCobordism.HandleSlide.Birth
public import Novikov.SmoothCobordism.Rearrange.Order

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology TopologicalSpace Module
open scoped Manifold ContDiff unitInterval

namespace Novikov.SmoothCobordism.Slide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level LevelGroup

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

theorem exists_trade_one [ConnectedSpace c.total] [PathConnectedSpace V] (hk : 4 ≤ k)
    (hlr : Reflects ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩)
    (hls : ∀ v : V, Surjective (FundamentalGroup.map
      ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩ v))
    (ξ : f.GradientLikeField) (hξ : ξ.IsOrdered) (h₀ : ξ.criticalOfIndex 0 = ∅)
    (htop : ξ.criticalOfIndex (k + 2) = ∅) {z : c.total} (hz : z ∈ ξ.criticalOfIndex 1) :
    ∃ (g : c.MorseFunction) (η : g.GradientLikeField), η.IsOrdered ∧
      (η.criticalOfIndex 1).ncard < (ξ.criticalOfIndex 1).ncard ∧
      (∀ l, l ≠ 3 → η.criticalOfIndex l ⊆ ξ.criticalOfIndex l) ∧
      ∀ᶠ x in 𝓝ˢ ((cobordismModel (k + 1)).boundary c.total), g x = f x := by
  classical
  have huniq : ∀ {g : c.MorseFunction} (η : g.GradientLikeField) r i j,
      r ∈ η.criticalOfIndex i → r ∈ η.criticalOfIndex j → i = j := by
    rintro g η r i j ⟨_, h⟩ ⟨_, h'⟩
    exact h.symm.trans h'
  have hidx : ∀ r ∈ f.criticalPoints, ∃ i, 1 ≤ i ∧ i ≤ k + 2 ∧ r ∈ ξ.criticalOfIndex i := by
    intro r hr
    refine ⟨ξ.index r hr, Nat.one_le_iff_ne_zero.2 fun e => ?_, ξ.index_le r hr, hr, rfl⟩
    have h : r ∈ ξ.criticalOfIndex 0 := ⟨hr, e⟩
    rw [h₀] at h
    exact h
  set val : ℕ → ℝ := fun i =>
    if i = 1 then 1 / 4 else if i = 2 then 1 / 2 else 3 / 4 + (i : ℝ) / (8 * (k + 3)) with hval
  have hden : (0 : ℝ) < 8 * (k + 3) := by positivity
  have hfrac : ∀ i : ℕ, i ≤ k + 2 → (i : ℝ) / (8 * (k + 3)) < 1 / 8 := by
    intro i hi
    have hi' : (i : ℝ) ≤ k + 2 := by exact_mod_cast hi
    rw [div_lt_iff₀ hden]
    linarith
  have hfrac0 : ∀ i : ℕ, 0 ≤ (i : ℝ) / (8 * (k + 3)) := fun i => by positivity
  have hv1 : val 1 = 1 / 4 := by simp [hval]
  have hv2 : val 2 = 1 / 2 := by simp [hval]
  have hv3 : ∀ i, 3 ≤ i → i ≤ k + 2 → 3 / 4 ≤ val i ∧ val i < 7 / 8 := by
    intro i h3 hi
    simp only [hval, ite_eq_right (show i ≠ 1 by omega), ite_eq_right (show i ≠ 2 by omega)]
    exact ⟨by linarith [hfrac0 i], by linarith [hfrac i hi]⟩
  have hvcase : ∀ i, 1 ≤ i → i ≤ k + 2 → (i = 1 ∧ val i = 1 / 4) ∨ (i = 2 ∧ val i = 1 / 2) ∨
      (3 ≤ i ∧ 3 / 4 ≤ val i ∧ val i < 7 / 8) := by
    intro i h1 hi
    rcases (show i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with h | h | h
    · exact Or.inl ⟨h, by rw [h, hv1]⟩
    · exact Or.inr (Or.inl ⟨h, by rw [h, hv2]⟩)
    · exact Or.inr (Or.inr ⟨h, hv3 i h hi⟩)
  have hvmono : ∀ i j, 1 ≤ i → i < j → j ≤ k + 2 → val i < val j := by
    intro i j hi hij hj
    rcases hvcase i hi (by omega) with ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, -⟩ <;>
      rcases hvcase j (by omega) hj with ⟨h2, e2⟩ | ⟨h2, e2⟩ | ⟨h2, e2, -⟩
    all_goals try omega
    · rw [e1, e2]
      norm_num
    · linarith
    · linarith
    simp only [hval, ite_eq_right (show i ≠ 1 by omega), ite_eq_right (show i ≠ 2 by omega),
      ite_eq_right (show j ≠ 1 by omega), ite_eq_right (show j ≠ 2 by omega)]
    have hc : (i : ℝ) < j := by exact_mod_cast hij
    have := div_lt_div_of_pos_right hc hden
    linarith
  set a₁ : c.total → ℝ := fun r =>
    if h : r ∈ f.criticalPoints then val (ξ.index r h) else 1 / 2 with ha₁
  have ha₁v : ∀ i r, r ∈ ξ.criticalOfIndex i → a₁ r = val i := by
    rintro i r ⟨hr, h⟩
    simp only [ha₁, dite_eq_left hr, h]
  obtain ⟨g₁, η₁, hc₁, ht₁, hi₁, hg₁, hbd₁⟩ := ξ.exists_values_fixing a₁ (fun r hr => by
      obtain ⟨i, h1, h2, hi⟩ := hidx r hr
      rw [ha₁v i r hi]
      rcases hvcase i h1 h2 with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e, e'⟩
      · rw [e]
        norm_num
      · rw [e]
        norm_num
      · exact ⟨by linarith, by linarith⟩)
    fun p hp q hq hne htraj => by
      obtain ⟨i, h1, h2, hi⟩ := hidx p hp
      obtain ⟨j, h1', h2', hj⟩ := hidx q hq
      rw [ha₁v i p hi, ha₁v j q hj]
      exact hvmono i j h1 (hξ i j p q hi hj hne htraj) h2'
  have hη₁ : η₁.IsOrdered := hξ.of_toFun_eq ht₁ hi₁
  have hg₁v : ∀ r ∈ g₁.criticalPoints, ∃ i, 1 ≤ i ∧ i ≤ k + 2 ∧ r ∈ η₁.criticalOfIndex i ∧
      g₁ r = val i := by
    intro r hr
    rw [hc₁] at hr
    obtain ⟨i, h1, h2, hi⟩ := hidx r hr
    exact ⟨i, h1, h2, by rw [hi₁]; exact hi, by rw [hg₁ r hr, ha₁v i r hi]⟩
  have hz₁ : z ∈ η₁.criticalOfIndex 1 := by rwa [hi₁]
  have hzc₁ : z ∈ g₁.criticalPoints := hz₁.1
  have hgz : g₁ z = 1 / 4 := by
    rw [hg₁ z hz.1, ha₁v 1 z hz, hv1]
  have hb₀ : ∀ p ∈ g₁.criticalPoints, 1 / 8 < g₁ p := by
    intro p hp
    obtain ⟨i, h1, h2, -, e⟩ := hg₁v p hp
    rcases hvcase i h1 h2 with ⟨-, e'⟩ | ⟨-, e'⟩ | ⟨-, e', -⟩ <;> rw [e] <;> linarith
  have hlow₁ : ∀ p (hp : p ∈ g₁.criticalPoints), g₁ p < 3 / 8 → η₁.index p hp = 1 := by
    intro p hp h
    obtain ⟨i, h1, h2, hi, e⟩ := hg₁v p hp
    have h1i : i = 1 := by
      rcases hvcase i h1 h2 with ⟨hi1, -⟩ | ⟨-, e'⟩ | ⟨-, e', -⟩
      · exact hi1
      · linarith
      · linarith
    exact huniq η₁ p _ _ ⟨hp, rfl⟩ (h1i ▸ hi)
  have hmid₁ : ∀ p (hp : p ∈ g₁.criticalPoints), g₁ p < 5 / 8 → η₁.index p hp ≤ 2 := by
    intro p hp h
    obtain ⟨i, h1, h2, hi, e⟩ := hg₁v p hp
    have h1i : i ≤ 2 := by
      rcases hvcase i h1 h2 with ⟨hi1, -⟩ | ⟨hi1, -⟩ | ⟨-, e', -⟩
      · omega
      · omega
      · linarith
    exact (huniq η₁ p _ _ ⟨hp, rfl⟩ hi).trans_le h1i
  have hne₁ : ∀ p ∈ g₁.criticalPoints, g₁ p ≠ 3 / 8 ∧ g₁ p ≠ 5 / 8 := by
    intro p hp
    obtain ⟨i, h1, h2, -, e⟩ := hg₁v p hp
    rcases hvcase i h1 h2 with ⟨-, e'⟩ | ⟨-, e'⟩ | ⟨-, e', -⟩ <;> rw [e] <;>
      exact ⟨fun h => by linarith, fun h => by linarith⟩
  have hreg₁ : ∀ p ∈ g₁.criticalPoints, g₁ p ≠ 3 / 8 := fun p hp => (hne₁ p hp).1
  have hreg₂ : ∀ p ∈ g₁.criticalPoints, g₁ p ≠ 5 / 8 := fun p hp => (hne₁ p hp).2
  have hI38 : (3 / 8 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hI58 : (5 / 8 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨L₁⟩ := exists_level g₁ (by omega : 1 ≤ k) hI38.1 hI38.2 hreg₁
  obtain ⟨S₁, hS₁, hS₁r, hS₁i⟩ := exists_rightHandSphere η₁ (p := z) (l := 1) hz₁ (by omega) L₁
    hI38.2 (by rw [hgz]; norm_num) fun r hr hne hle => by
    have hr1 := hlow₁ r hr (lt_of_le_of_ne hle (hreg₁ r hr))
    rintro ⟨x, h1, h2⟩
    have := hη₁ 1 1 z r hz₁ ⟨hr, hr1⟩ hne.symm ⟨x, h1, h2⟩
    omega
  obtain ⟨γ₁, s₁, θ₁, hγs, hγi, hγd, hγint, hγθ, hγhit, hγright, hγtr, hγnull⟩ :=
    exists_dual_circle (b₀ := 1 / 8) (b₁ := 3 / 8) (b₂ := 5 / 8) hk hlr hls η₁ hη₁ (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hb₀ hlow₁ hmid₁ hreg₁ hreg₂ (z := z) hz₁
      (by rw [hgz]; norm_num) L₁ S₁ hS₁ hS₁r hS₁i
  set γc : HandleSphere 2 → c.total := fun θ => L₁.incl (γ₁ θ) with hγc
  have hγcs : ContMDiff (𝓡 1) (cobordismModel (k + 1)) ∞ γc :=
    L₁.isSmoothEmbedding.contMDiff.comp hγs
  have hγcl : ∀ θ, γc θ ∈ levelSet g₁ (3 / 8) := fun θ =>
    incl_mem_levelSet η₁ L₁ hI38 hreg₁ (ManifoldInterior.mk (γ₁ θ) (hγint θ))
  set γ₂ : HandleSphere 2 → c.total := fun θ => hitPoint η₁ (5 / 8) (γc θ) with hγ₂
  have hγ₂s : ContMDiff (𝓡 1) (cobordismModel (k + 1)) ∞ γ₂ := fun θ =>
    ((contMDiffOn_hitPoint η₁ (5 / 8)).contMDiffAt
      ((isOpen_hitSet η₁ (5 / 8)).mem_nhds (hγhit θ))).comp θ (hγcs θ)
  have hγ₂l : ∀ θ, γ₂ θ ∈ levelSet g₁ (5 / 8) := fun θ =>
    levelPush_mem_levelSet η₁ (mem_interior_of_mem_levelSet g₁ hI38 (hγcl θ)) (hγhit θ)
  have hγτ : Continuous fun θ => hitTime η₁ (5 / 8) (γc θ) := by
    refine continuous_iff_continuousAt.2 fun θ => ?_
    have hmem : γc θ ∈ levelDomain η₁ (5 / 8) := ⟨(hγhit θ).1, (hγhit θ).2.2⟩
    have h1 : ContinuousAt (levelTime η₁ (5 / 8)) (γc θ) :=
      (continuousOn_levelTime hreg₂).continuousAt ((isOpen_levelDomain hreg₂).mem_nhds hmem)
    exact ContinuousAt.comp (f := γc) h1 hγcs.continuous.continuousAt
  have hγ₂null : (pathOfCircle hγ₂s.continuous).Homotopic (Path.refl _) :=
    homotopic_refl_hitPoint η₁ hγcs.continuous hγ₂s.continuous hγτ (hγnull hγcs.continuous)
  obtain ⟨h, hsm, hmem, hhθ⟩ := exists_level_disc_of_path η₁ hI58 hreg₂ (by omega)
    (fun r hr h => by have := hmid₁ r hr h; omega)
    (fun r hr h => by
      obtain ⟨i, h1, h2, hi, e⟩ := hg₁v r hr
      have h3 : 3 ≤ i := by
        rcases hvcase i h1 h2 with ⟨-, e'⟩ | ⟨-, e'⟩ | ⟨h3, -⟩
        · linarith
        · linarith
        · exact h3
      have := huniq η₁ r _ _ ⟨hr, rfl⟩ hi
      omega) hγ₂s hγ₂l hγ₂null
  have h10 : η₁.criticalOfIndex 0 = ∅ := (hi₁ 0).trans h₀
  have h1top : η₁.criticalOfIndex (k + 2) = ∅ := (hi₁ _).trans htop
  obtain ⟨x₀, Z, hx₀, hint, hZc, hx₀Z, hhand, hsat⟩ := exists_birth_point η₁ h10 h1top
    (by omega) (a := 1 / 16) (b := 5 / 8) (lo := 1 / 4) (hi := 7 / 8) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun r hr => by
      obtain ⟨i, h1, h2, -, e⟩ := hg₁v r hr
      rcases hvcase i h1 h2 with ⟨-, e'⟩ | ⟨-, e'⟩ | ⟨-, e', e''⟩ <;> rw [e] <;>
        exact ⟨by linarith, by linarith⟩) hsm fun x hx => (hmem x hx).2
  have hreg₀ : ∀ r ∈ g₁.criticalPoints, g₁ r ≠ 1 / 16 := fun r hr e => by
    have := hb₀ r hr
    rw [e] at this
    norm_num at this
  obtain ⟨g₂, ζ, P, Q, C, hCc, hCi, hPC, hQC, heq, hζoff, hg₂c, hPf, hQf, hQa, haP, hζidx, hold,
      hζo, ⟨β, κ, ρ, hρ, hβc, hκc, hκβ, hβorb, hβlt, hCorb, cv, hcv, hβv⟩, -⟩ :=
    HandleSlide.exists_birth_local (p := 2) (m := k - 1) (by omega) (by omega) g₁ η₁
      (a := 1 / 16) (by norm_num) hreg₀ x₀ hx₀ hint Z hZc hx₀Z hhand
  have hfield : ∀ y ∉ C, field ζ y = field η₁ y := by
    intro y hy
    change speed (g₂ y) • ζ.toFun y = speed (g₁ y) • η₁.toFun y
    rw [hζoff y hy]
    exact congrArg (fun r => speed r • η₁.toFun y) (heq hy)
  have hfield' : ∀ y ∉ C, field η₁ y = field ζ y := fun y hy => (hfield y hy).symm
  have hζo₁ : ζ.IsOrdered := hζo hη₁
  have hPc : P ∈ g₂.criticalPoints := by
    rw [hg₂c]
    exact Or.inr (Or.inl rfl)
  have hQc : Q ∈ g₂.criticalPoints := by
    rw [hg₂c]
    exact Or.inr (Or.inr rfl)
  have hPζ : P ∈ ζ.criticalOfIndex 3 := (hζidx P 3).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hQζ : Q ∈ ζ.criticalOfIndex 2 := (hζidx Q 2).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hζ0 : ζ.criticalOfIndex 0 = ∅ := by
    refine eq_empty_of_forall_notMem fun y hy => ?_
    rcases (hζidx y 0).1 hy with h | ⟨-, h⟩ | ⟨-, h⟩
    · rw [h10] at h
      exact h
    · omega
    · omega
  have hCcpt : IsCompact C := hCc.isCompact
  have hsatC : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ t,
      flow η₁ t (h x) ∉ C := by
    intro x hx t hm
    obtain ⟨w, hw, τ, e⟩ := hCorb _ hm
    obtain ⟨τ', z', -, hz', e'⟩ := hβorb w hw
    refine hz' ?_
    have e1 : z' = flow η₁ (-τ' + (-τ + t)) (h x) := by
      rw [← flow_flow, ← flow_flow, e, flow_neg_flow, e', flow_neg_flow]
    rw [e1]
    exact hsat x hx _
  have hgreg : ∀ r ∈ g₁.criticalPoints, r ∉ C := fun r hr => (hold r hr).1
  set w3 : ℕ → ℝ := fun i => 13 / 16 + (i : ℝ) / (32 * (k + 3)) with hw3
  have hw3d : (0 : ℝ) < 32 * (k + 3) := by positivity
  have hw3b : ∀ i, i ≤ k + 2 → 13 / 16 ≤ w3 i ∧ w3 i < 7 / 8 := by
    intro i hi
    have h1 : 0 ≤ (i : ℝ) / (32 * (k + 3)) := by positivity
    have h2 : (i : ℝ) / (32 * (k + 3)) < 1 / 16 := by
      have hi' : (i : ℝ) ≤ k + 2 := by exact_mod_cast hi
      rw [div_lt_iff₀ hw3d]
      linarith
    exact ⟨by simp only [hw3]; linarith, by simp only [hw3]; linarith⟩
  have hw3m : ∀ i j, i < j → w3 i < w3 j := by
    intro i j hij
    have hc : (i : ℝ) < j := by exact_mod_cast hij
    have := div_lt_div_of_pos_right hc hw3d
    simp only [hw3]
    linarith
  set a₃ : c.total → ℝ := fun r =>
    if r = Q then 3 / 4 else if r = P then w3 3
    else if h : r ∈ g₁.criticalPoints then
      (if η₁.index r h = 1 then 1 / 4 else if η₁.index r h = 2 then 1 / 2 else w3 (η₁.index r h))
    else 1 / 2 with ha₃
  have hPQ : P ≠ Q := fun e => by
    have := huniq ζ P 3 2 hPζ (e ▸ hQζ)
    omega
  have ha₃Q : a₃ Q = 3 / 4 := by simp only [ha₃, ite_eq_left rfl]
  have ha₃P : a₃ P = w3 3 := by simp [ha₃, hPQ]
  have ha₃o : ∀ r ∈ g₁.criticalPoints, ∀ i, r ∈ η₁.criticalOfIndex i →
      a₃ r = if i = 1 then 1 / 4 else if i = 2 then 1 / 2 else w3 i := by
    intro r hr i hi
    have h1 : r ≠ Q := fun e => hQf (e ▸ hr)
    have h2 : r ≠ P := fun e => hPf (e ▸ hr)
    have h3 : η₁.index r hr = i := huniq η₁ r _ _ ⟨hr, rfl⟩ hi
    simp only [ha₃, ite_eq_right h1, ite_eq_right h2, dite_eq_left hr, h3]
  have hclass : ∀ r ∈ g₂.criticalPoints, ∀ i, r ∈ ζ.criticalOfIndex i →
      (i = 1 ∧ r ∈ g₁.criticalPoints ∧ r ∈ η₁.criticalOfIndex i ∧ a₃ r = 1 / 4) ∨
      (i = 2 ∧ r ∈ g₁.criticalPoints ∧ r ∈ η₁.criticalOfIndex i ∧ a₃ r = 1 / 2) ∨
      (i = 2 ∧ r = Q ∧ a₃ r = 3 / 4) ∨ (3 ≤ i ∧ i ≤ k + 2 ∧ a₃ r = w3 i) := by
    intro r hr i hi
    have hik : i ≤ k + 2 := by
      obtain ⟨hr', e⟩ := hi
      exact e ▸ ζ.index_le r hr'
    rcases (hζidx r i).1 hi with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨hrc, -⟩ := id h
      have h1 : 1 ≤ i := Nat.one_le_iff_ne_zero.2 fun e => by
        rw [e, h10] at h
        exact h
      have e := ha₃o r hrc i h
      rcases (show i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with h3 | h3 | h3
      · rw [ite_eq_left h3] at e
        exact Or.inl ⟨h3, hrc, h, e⟩
      · rw [ite_eq_right (show i ≠ 1 by omega), ite_eq_left h3] at e
        exact Or.inr (Or.inl ⟨h3, hrc, h, e⟩)
      · rw [ite_eq_right (show i ≠ 1 by omega), ite_eq_right (show i ≠ 2 by omega)] at e
        exact Or.inr (Or.inr (Or.inr ⟨h3, hik, e⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨le_rfl, hik, ha₃P⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ha₃Q⟩))
  have hζidx' : ∀ r ∈ g₂.criticalPoints, ∃ i, r ∈ ζ.criticalOfIndex i := fun r hr =>
    ⟨ζ.index r hr, hr, rfl⟩
  obtain ⟨g₃, η₃, hc₃, ht₃, hi₃, hg₃, hbd₃⟩ := ζ.exists_values_fixing a₃ (fun r hr => by
      obtain ⟨i, hi⟩ := hζidx' r hr
      rcases hclass r hr i hi with ⟨-, -, -, e⟩ | ⟨-, -, -, e⟩ | ⟨-, -, e⟩ | ⟨-, h2, e⟩
      · rw [e]
        norm_num
      · rw [e]
        norm_num
      · rw [e]
        norm_num
      · rw [e]
        exact ⟨by linarith [(hw3b i h2).1], by linarith [(hw3b i h2).2]⟩)
    fun p hp q hq hne htraj => by
      obtain ⟨i, hi⟩ := hζidx' p hp
      obtain ⟨j, hj⟩ := hζidx' q hq
      have hij := hζo₁ i j p q hi hj hne htraj
      rcases hclass p hp i hi with ⟨h1, -, -, e⟩ | ⟨h1, -, -, e⟩ | ⟨h1, -, e⟩ | ⟨h1, h1', e⟩ <;>
        rcases hclass q hq j hj with ⟨h2, -, -, e'⟩ | ⟨h2, -, -, e'⟩ | ⟨h2, -, e'⟩ |
          ⟨h2, h2', e'⟩ <;> rw [e, e']
      all_goals try (exfalso; omega)
      all_goals try (norm_num; done)
      all_goals try linarith [(hw3b j h2').1]
      exact hw3m i j hij
  have hg₃v : ∀ r ∈ g₃.criticalPoints, ∀ i, r ∈ η₃.criticalOfIndex i →
      (i = 1 ∧ r ∈ g₁.criticalPoints ∧ r ∈ η₁.criticalOfIndex i ∧ g₃ r = 1 / 4) ∨
      (i = 2 ∧ r ∈ g₁.criticalPoints ∧ r ∈ η₁.criticalOfIndex i ∧ g₃ r = 1 / 2) ∨
      (i = 2 ∧ r = Q ∧ g₃ r = 3 / 4) ∨ (3 ≤ i ∧ 13 / 16 ≤ g₃ r ∧ g₃ r < 7 / 8) := by
    intro r hr i hi
    rw [hc₃] at hr
    rw [hi₃] at hi
    have e := hg₃ r hr
    rcases hclass r hr i hi with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1, h2, h3, e.trans h4⟩
    · exact Or.inr (Or.inl ⟨h1, h2, h3, e.trans h4⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, e.trans h3⟩))
    · rw [e, h3]
      exact Or.inr (Or.inr (Or.inr ⟨h1, hw3b i h2⟩))
  have hg₃idx : ∀ r ∈ g₃.criticalPoints, ∃ i, r ∈ η₃.criticalOfIndex i := fun r hr =>
    ⟨η₃.index r hr, hr, rfl⟩
  have hη₃ : η₃.IsOrdered := hζo₁.of_toFun_eq ht₃ hi₃
  have hg₃ne : ∀ r ∈ g₃.criticalPoints, g₃ r ≠ 3 / 8 ∧ g₃ r ∉ Icc (5 / 8 : ℝ) (11 / 16) := by
    intro r hr
    obtain ⟨i, hi⟩ := hg₃idx r hr
    have key : g₃ r = 1 / 4 ∨ g₃ r = 1 / 2 ∨ g₃ r = 3 / 4 ∨ 13 / 16 ≤ g₃ r := by
      rcases hg₃v r hr i hi with ⟨-, -, -, e⟩ | ⟨-, -, -, e⟩ | ⟨-, -, e⟩ | ⟨-, e, -⟩
      exacts [Or.inl e, Or.inr (Or.inl e), Or.inr (Or.inr (Or.inl e)), Or.inr (Or.inr (Or.inr e))]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases key with e | e | e | e <;> linarith
    · have h1 := h.1
      have h2 := h.2
      rcases key with e | e | e | e <;> linarith
  have hg₃reg₁ : ∀ r ∈ g₃.criticalPoints, g₃ r ≠ 3 / 8 := fun r hr => (hg₃ne r hr).1
  have hg₃reg₂ : ∀ r ∈ g₃.criticalPoints, g₃ r ≠ 5 / 8 := fun r hr e =>
    (hg₃ne r hr).2 ⟨e.ge, e.le.trans (by norm_num)⟩
  have hg₃low : ∀ r (hr : r ∈ g₃.criticalPoints), g₃ r < 5 / 8 → η₃.index r hr ≤ 2 ∧
      r ∈ g₁.criticalPoints ∧ g₁ r < 5 / 8 := by
    intro r hr h
    obtain ⟨i, hi⟩ := hg₃idx r hr
    have hidxr := huniq η₃ r _ _ ⟨hr, rfl⟩ hi
    rcases hg₃v r hr i hi with ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩ | ⟨-, -, e⟩ | ⟨-, e, -⟩
    · obtain ⟨j, hj1, hj2, hj, e⟩ := hg₁v r h2
      have hij := huniq η₁ r _ _ h3 hj
      refine ⟨by omega, h2, ?_⟩
      rw [e, show j = 1 by omega, hv1]
      norm_num
    · obtain ⟨j, hj1, hj2, hj, e⟩ := hg₁v r h2
      have hij := huniq η₁ r _ _ h3 hj
      refine ⟨by omega, h2, ?_⟩
      rw [e, show j = 2 by omega, hv2]
      norm_num
    · rw [e] at h
      norm_num at h
    · linarith
  have hg₃high : ∀ r (hr : r ∈ g₃.criticalPoints), 5 / 8 < g₃ r → 2 ≤ η₃.index r hr ∧
      (r = P ∨ r = Q ∨ r ∈ g₁.criticalPoints ∧ 5 / 8 < g₁ r) := by
    intro r hr h
    obtain ⟨i, hi⟩ := hg₃idx r hr
    have hidxr := huniq η₃ r _ _ ⟨hr, rfl⟩ hi
    rcases hg₃v r hr i hi with ⟨-, -, -, e⟩ | ⟨-, -, -, e⟩ | ⟨h1, h2, -⟩ | ⟨h1, -⟩
    · rw [e] at h
      norm_num at h
    · rw [e] at h
      norm_num at h
    · exact ⟨by omega, Or.inr (Or.inl h2)⟩
    refine ⟨by omega, ?_⟩
    rw [hi₃] at hi
    rcases (hζidx r i).1 hi with h' | ⟨h', -⟩ | ⟨h', -⟩
    · refine Or.inr (Or.inr ⟨h'.1, ?_⟩)
      obtain ⟨j, hj1, hj2, hj, e⟩ := hg₁v r h'.1
      have hij := huniq η₁ r _ _ h' hj
      rcases hvcase j hj1 hj2 with ⟨hj', -⟩ | ⟨hj', -⟩ | ⟨-, e', -⟩
      · omega
      · omega
      · rw [e]
        linarith
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
  have hPQcrit : ∀ u, u ∉ C → u ∉ g₁.criticalPoints → u ∉ g₃.criticalPoints := by
    intro u huC hu hm
    rw [hc₃, hg₂c] at hm
    rcases hm with hm | rfl | rfl
    exacts [hu hm, huC hPC, huC hQC]
  have hleftold : ∀ r ∈ g₁.criticalPoints, η₃.leftHandSet r = η₁.leftHandSet r ∧
      η₃.rightHandSet r = η₁.rightHandSet r := fun r hr =>
    ⟨(leftHandSet_congr ht₃ r).trans (hold r hr).2.1,
      (rightHandSet_congr ht₃ r).trans (hold r hr).2.2.1⟩
  have hg₂pos : ∀ y ∈ C, g₂ y ∈ Ioo (0 : ℝ) 1 := by
    intro y hy
    exact value_mem_Ioo_of_isInteriorPoint g₂ (hCi y hy)
  have hback0 : ∀ u, g₁ u ∈ Ioo (0 : ℝ) 1 → (∀ t ≤ (0 : ℝ), flow η₁ t u ∉ C) →
      ∀ r ∈ g₂.criticalPoints, r ∈ C → ¬Tendsto (fun t => flow ζ t u) atBot (𝓝 r) := by
    intro u huI hfree r hr hrC ht
    have heqf : ∀ t ≤ (0 : ℝ), flow ζ t u = flow η₁ t u := fun t ht0 =>
      flow_eq_of_field_eq η₁ ζ hfield t fun τ hτ => by
        rw [uIcc_of_ge ht0] at hτ
        exact hfree τ hτ.2
    have ht' : Tendsto (fun t => flow η₁ t u) atBot (𝓝 r) :=
      ht.congr' ((eventually_le_atBot (0 : ℝ)).mono fun t ht0 => heqf t ht0)
    rcases tendsto_criticalPoint_or_tendsto_zero η₁ huI with ⟨q, hq, hlim⟩ | hlim
    · exact hgreg q hq (tendsto_nhds_unique ht' hlim ▸ hrC)
    have h1 : Tendsto (fun t => g₂ (flow η₁ t u)) atBot (𝓝 (g₂ r)) :=
      (g₂.contMDiff.continuous.tendsto r).comp ht'
    have h2 : Tendsto (fun t => g₂ (flow η₁ t u)) atBot (𝓝 0) :=
      hlim.congr' ((eventually_le_atBot (0 : ℝ)).mono fun t ht0 => (heq (hfree t ht0)).symm)
    have h3 := tendsto_nhds_unique h1 h2
    exact (mem_Ioo_of_mem_criticalPoints hr).1.ne' h3
  have hnew : ∀ u, g₁ u ∈ Ioo (0 : ℝ) 1 → u ∉ C → u ∉ g₁.criticalPoints →
      (∀ r ∈ g₁.criticalPoints, g₁ r < 5 / 8 → u ∉ η₁.leftHandSet r) →
      (∀ r ∈ g₁.criticalPoints, 5 / 8 < g₁ r → u ∉ η₁.rightHandSet r) →
      (∀ t ≤ (0 : ℝ), flow η₁ t u ∉ C) → u ∈ hitSet η₃ (5 / 8) := by
    intro u huI huC huc hL hR hfree
    have huI₃ : g₃ u ∈ Ioo (0 : ℝ) 1 := (apply_mem_Ioo_iff g₁ g₃ u).1 huI
    refine mem_hitSet_of_regular (η := η₃) hI58 hg₃reg₂ huI₃ (hPQcrit u huC huc)
      (fun r hr hrb hm => ?_) fun r hr hrb hm => ?_
    · obtain ⟨-, hr1, hr1b⟩ := hg₃low r hr hrb
      rw [(hleftold r hr1).1] at hm
      exact hL r hr1 hr1b hm
    · obtain ⟨-, h'⟩ := hg₃high r hr hrb
      have hPQ' : ∀ q ∈ g₂.criticalPoints, q ∈ C → u ∈ η₃.rightHandSet q → False := by
        intro q hq hqC hm
        rw [rightHandSet_congr ht₃] at hm
        have huI₂ : g₂ u ∈ Ioo (0 : ℝ) 1 := (apply_mem_Ioo_iff g₁ g₂ u).1 huI
        exact hback0 u huI hfree q hq hqC ((mem_rightHandSet_iff ζ huI₂ hq).1 hm)
      rcases h' with rfl | rfl | ⟨hr1, hr1b⟩
      · exact hPQ' _ hPc hPC hm
      · exact hPQ' _ hQc hQC hm
      · rw [(hleftold r hr1).2] at hm
        exact hR r hr1 hr1b hm
  have hh1 : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      h x ∈ hitSet η₃ (5 / 8) := by
    intro x hx
    obtain ⟨hxi, hxh⟩ := hmem x hx
    refine hnew _ hxh.1 (by have := hsatC x hx 0; rwa [flow_zero] at this) hxh.2.1
      (fun r hr hrb => notMem_leftHandSet_of_hit η₁ hxh hr hrb)
      (fun r hr hrb => notMem_rightHandSet_of_hit η₁ hxh hr hrb) fun t _ => hsatC x hx t
  have hθball : ∀ θ : HandleSphere 2,
      (θ : EuclideanSpace ℝ (Fin 2)) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun θ =>
    sphere_subset_closedBall θ.2
  set γ₃ : HandleSphere 2 → c.total := fun θ => hitPoint η₃ (5 / 8) (h θ) with hγ₃
  have hγ₂c : ∀ θ, γ₂ θ = flow η₁ (hitTime η₁ (5 / 8) (γc θ)) (γc θ) := fun θ => rfl
  have hγch : ∀ θ : HandleSphere 2,
      γc θ = flow η₁ (-hitTime η₁ (5 / 8) (γc θ)) (h θ) := by
    intro θ
    rw [hhθ θ, hγ₂c, flow_neg_flow]
  have hγcfree : ∀ θ t, flow η₁ t (γc θ) ∉ C := by
    intro θ t
    rw [hγch θ, flow_flow]
    exact hsatC _ (hθball θ) _
  have hζfree : ∀ u, (∀ t, flow η₁ t u ∉ C) → ∀ t, flow ζ t u = flow η₁ t u := fun u hu t =>
    flow_eq_of_field_eq η₁ ζ hfield t fun τ _ => hu τ
  have hhI : ∀ θ : HandleSphere 2, g₂ (h θ) ∈ Ioo (0 : ℝ) 1 := fun θ =>
    (apply_mem_Ioo_iff g₁ g₂ _).1 (hmem _ (hθball θ)).2.1
  have hγ₃orb : ∀ θ : HandleSphere 2, ∃ s, γ₃ θ = flow η₁ s (h θ) := by
    intro θ
    obtain ⟨s, hs⟩ := exists_flow_eq_flow (ξ := ζ) (η := η₃) ht₃ (hhI θ)
      (hitTime η₃ (5 / 8) (h θ))
    refine ⟨s, ?_⟩
    change flow η₃ (hitTime η₃ (5 / 8) (h θ)) (h θ) = flow η₁ s (h θ)
    rw [hs]
    exact hζfree _ (hsatC _ (hθball θ)) s
  have hγ₃c : ∀ θ : HandleSphere 2, ∃ s, γc θ = flow η₁ s (γ₃ θ) := by
    intro θ
    obtain ⟨s, hs⟩ := hγ₃orb θ
    refine ⟨-hitTime η₁ (5 / 8) (γc θ) + -s, ?_⟩
    rw [hs, flow_flow, neg_add_cancel_right]
    exact hγch θ
  have hγ₃free : ∀ θ t, flow η₁ t (γ₃ θ) ∉ C := by
    intro θ t
    obtain ⟨s, hs⟩ := hγ₃orb θ
    rw [hs, flow_flow]
    exact hsatC _ (hθball θ) _
  have hγ₃l : ∀ θ : HandleSphere 2, γ₃ θ ∈ levelSet g₃ (5 / 8) := fun θ =>
    levelPush_mem_levelSet η₃ (hmem _ (hθball θ)).1 (hh1 _ (hθball θ))
  have hγ₃s : ContMDiff (𝓡 1) (cobordismModel (k + 1)) ∞ γ₃ := by
    intro θ
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
    refine ContMDiffAt.comp θ (g := hitPoint η₃ (5 / 8))
      (f := fun θ : HandleSphere 2 => h θ) ((contMDiffOn_hitPoint η₃ (5 / 8)).contMDiffAt
        ((isOpen_hitSet η₃ (5 / 8)).mem_nhds (hh1 _ (hθball θ)))) ?_
    exact ((hsm _ (hθball θ)).self_of_nhds).comp θ
      (contMDiff_coe_sphere (m := ∞) (n := 1)).contMDiffAt
  have hγcback : ∀ θ : HandleSphere 2, hitPoint η₁ (3 / 8) (γ₃ θ) = γc θ := by
    intro θ
    obtain ⟨s, hs⟩ := hγ₃c θ
    have hI : g₁ (γ₃ θ) ∈ Ioo (0 : ℝ) 1 := (apply_mem_Ioo_iff g₃ g₁ _).1
      ((hγ₃l θ).1 ▸ hI58)
    have hnc : γ₃ θ ∉ g₁.criticalPoints := by
      intro hm
      exact flow_notMem_criticalPoints η₁
        (fun hc => hreg₁ _ hc (hγcl θ).1) (-s) (by
          have e : flow η₁ (-s) (γc θ) = γ₃ θ := by rw [hs, flow_neg_flow]
          rw [e]
          exact hm)
    have h1 : g₁ (flow η₁ s (γ₃ θ)) = 3 / 8 := by
      rw [← hs]
      exact (hγcl θ).1
    exact (hitPoint_eq_of_value η₁ hI hnc h1).2.trans hs.symm
  have hγ₃i : Injective γ₃ := by
    intro θ θ' e
    have h1 : γc θ = γc θ' := by rw [← hγcback θ, ← hγcback θ', e]
    exact hγi (L₁.isSmoothEmbedding.isEmbedding.injective h1)
  obtain ⟨L₃⟩ := exists_level g₃ (by omega : 1 ≤ k) hI58.1 hI58.2 hg₃reg₂
  set e₃ := levelHomeo η₃ L₃ hI58 hg₃reg₂ with he₃
  set G : HandleSphere 2 → LevelInt L₃ := fun θ => e₃.symm ⟨γ₃ θ, hγ₃l θ⟩ with hG
  have hGv : ∀ θ, L₃.incl (G θ).val = γ₃ θ := fun θ =>
    incl_levelHomeo_symm η₃ L₃ hI58 hg₃reg₂ _
  have hQ₃ : Q ∈ η₃.criticalOfIndex 2 := by
    rw [hi₃]
    exact hQζ
  have hgQ : g₃ Q = 3 / 4 := (hg₃ Q hQc).trans ha₃Q
  have hQc₃ : Q ∈ g₃.criticalPoints := hQ₃.1
  obtain ⟨T, hT, hTr, hTi⟩ := exists_leftHandSphereEmbedding η₃ (p := Q) (l := 2) hQ₃ (by omega)
    L₃ hI58.1 (by rw [hgQ]; norm_num) fun r hr hne hle => by
    have h2 := (hg₃high r hr (lt_of_le_of_ne hle (hg₃reg₂ r hr).symm)).1
    rintro ⟨x, h1, h2'⟩
    have := hη₃ _ 2 r Q ⟨hr, rfl⟩ hQ₃ hne ⟨x, h1, h2'⟩
    omega
  set T' : HandleSphere 2 → LevelInt L₃ := fun θ =>
    ManifoldInterior.mk (T θ) (hTi (mem_range_self θ)) with hT'
  have hTQ : ∀ θ, L₃.incl (T θ) ∈ η₃.leftHandSet Q := fun θ => by
    have h : T θ ∈ L₃.incl ⁻¹' η₃.leftHandSet Q := hTr ▸ mem_range_self θ
    exact h
  have hTl : ∀ θ, L₃.incl (T θ) ∈ levelSet g₃ (5 / 8) := fun θ =>
    incl_mem_levelSet η₃ L₃ hI58 hg₃reg₂ (T' θ)
  have hβdata : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin (k - 1))) ρ,
      β w ∈ (cobordismModel (k + 1)).interior c.total ∧ β w ∈ hitSet η₃ (5 / 8) ∧
      β w ∉ C ∧ g₁ (β w) = cv ∧ ∀ t ≤ (0 : ℝ), flow η₁ t (β w) ∉ C := by
    intro w hw
    obtain ⟨τ, z', hz'a, hz'Z, e⟩ := hβorb w hw
    have hz'I : g₁ z' ∈ Ioo (0 : ℝ) 1 := by
      rw [hz'a]
      norm_num
    have hwI : g₁ (β w) ∈ Ioo (0 : ℝ) 1 := by
      rw [e]
      exact value_flow_mem_Ioo η₁ hz'I τ
    have hwC : β w ∉ C := fun hm => lt_irrefl _ (hβlt w hw _ hm)
    have hcvlt : cv < 1 / 4 := hcv.trans (by norm_num)
    have hwc : β w ∉ g₁.criticalPoints := fun hm => by
      have h1 := hb₀ _ hm
      obtain ⟨i, h1', h2', -, e'⟩ := hg₁v _ hm
      rw [(hβv w hw).1] at e'
      rcases hvcase i h1' h2' with ⟨-, e''⟩ | ⟨-, e''⟩ | ⟨-, e'', -⟩ <;> linarith
    have hfree : ∀ t ≤ (0 : ℝ), flow η₁ t (β w) ∉ C := by
      intro t ht hm
      have h1 := hβlt w hw _ hm
      have h2 := monotone_value_flow η₁ (β w) ht
      simp only [flow_zero] at h2
      exact absurd h1 (not_lt.2 h2)
    have hwint : β w ∈ (cobordismModel (k + 1)).interior c.total := (hβv w hw).2
    have hzhand : ∀ r ∈ g₁.criticalPoints, z' ∉ η₁.leftHandSet r ∧ z' ∉ η₁.rightHandSet r :=
      fun r hr => ⟨fun hm => hz'Z (hhand z' hz'a r hr (Or.inl hm)),
        fun hm => hz'Z (hhand z' hz'a r hr (Or.inr hm))⟩
    refine ⟨hwint, hnew _ hwI hwC hwc (fun r hr _ hm => ?_) (fun r hr _ hm => ?_) hfree, hwC,
      (hβv w hw).1, hfree⟩
    · rw [e] at hm
      exact (hzhand r hr).1 ((flow_mem_leftHandSet_iff (ξ := η₁) hz'I hr τ).1 hm)
    · rw [e] at hm
      exact (hzhand r hr).2 ((flow_mem_rightHandSet_iff (ξ := η₁) hz'I hr τ).1 hm)
  have hζ₃ : ζ.toFun = η₃.toFun := ht₃.symm
  have hg₁2 : ∀ r ∈ g₁.criticalPoints, r ∈ η₁.criticalOfIndex 2 → g₁ r = 1 / 2 := by
    intro r hr h2
    obtain ⟨j, -, -, hj, e⟩ := hg₁v r hr
    rw [e, huniq η₁ r _ _ hj h2, hv2]
  have hγ₃I : ∀ θ, g₁ (γ₃ θ) ∈ Ioo (0 : ℝ) 1 := fun θ =>
    (apply_mem_Ioo_iff g₃ g₁ _).1 ((hγ₃l θ).1 ▸ hI58)
  have hmiss : ∀ θ, ∀ r ∈ g₁.criticalPoints, r ∈ η₁.criticalOfIndex 2 →
      γ₃ θ ∉ η₃.rightHandSet r := by
    intro θ r hr h2 hm
    rw [(hleftold r hr).2] at hm
    obtain ⟨s, hs⟩ := hγ₃c θ
    have h1 : γc θ ∈ η₁.rightHandSet r := by
      rw [hs]
      exact (flow_mem_rightHandSet_iff (ξ := η₁) (hγ₃I θ) hr s).2 hm
    have h3 := η₁.le_value_of_mem_rightHandSet h1
    rw [hg₁2 r hr h2, (hγcl θ).1] at h3
    norm_num at h3
  have hback : ∀ θ, γ₃ θ ∈ hitSet η₁ (3 / 8) := by
    intro θ
    obtain ⟨s, hs⟩ := hγ₃c θ
    refine ⟨hγ₃I θ, fun hc => hg₃reg₂ _ (by
      rw [hc₃, hg₂c]
      exact Or.inl hc) (hγ₃l θ).1, s, ?_⟩
    rw [← hs]
    exact (hγcl θ).1
  have hgQ' : 11 / 16 < g₃ Q := by
    rw [hgQ]
    norm_num
  have hband : ∀ r ∈ g₃.criticalPoints, g₃ r ∉ Icc (5 / 8 : ℝ) (11 / 16) := fun r hr =>
    (hg₃ne r hr).2
  obtain ⟨η₄, hη₄, hn₄, heq₄, hγQ, hγonly⟩ := exists_move_circle hk η₃ hη₃ hQ₃ hgQ' hband
    (fun r hr h => (hg₃low r hr h).1) (fun r hr h => (hg₃high r hr h).1)
    (fun r hr h => by
      obtain ⟨hrc, -⟩ := id hr
      rcases hg₃v r hrc 2 hr with ⟨h', -⟩ | ⟨-, -, -, e⟩ | ⟨-, e, -⟩ | ⟨h', -⟩
      · omega
      · rw [e] at h
        norm_num at h
      · exact e
      · omega)
    L₃ T hT hTr hTi hγ₃s hγ₃i
    (injective_mfderiv_of_hitPoint η₁ L₁ hγs hγd hγ₃s hback hγcback)
    hγ₃l hTl (homotopic_of_chart (by omega : 1 ≤ k) ζ η₃ hI58 hg₃reg₂ (fun r hr h => by
        have := (hg₃low r hr h).1
        omega) (fun r hr h => by
        have := (hg₃high r hr h).1
        have := η₃.index_le r hr
        omega) hρ hβc hκc hκβ (fun w hw => ⟨(hβdata w hw).1, (hβdata w hw).2.1⟩)
      (L₃.isSmoothEmbedding.isEmbedding.continuous.comp hT.isEmbedding.continuous)
      (fun θ => exists_birth_chart (S := ball 0 ρ) η₁ ζ η₃ hCc hg₂pos hPC heq hfield hζ₃ hg₂c hQf
        (hQa.trans haP) (fun r hr => ⟨(hold r hr).2.2.1, (hold r hr).2.2.2.2⟩) hc₃ hI58 hg₃reg₂ β
        (fun w hw => ⟨(hβdata w hw).2.2.1, (hβdata w hw).2.2.2.1, (hβdata w hw).2.2.2.2⟩) hCorb _
        (hTl θ).1 (hTQ θ))
      (fun x hx => ((hsm x hx).self_of_nhds.continuousAt).continuousWithinAt)
      (fun x hx => ⟨(hmem x hx).1, hh1 x hx⟩) _ _ (fun _ => rfl) (fun _ => rfl))
    (fun θ r hr h => by
      obtain ⟨hrc, -⟩ := id hr
      rcases hg₃v r hrc 2 hr with ⟨h', -⟩ | ⟨-, h1, h2, -⟩ | ⟨-, -, e⟩ | ⟨h', -⟩
      · omega
      · exact hmiss θ r h1 h2
      · rw [e] at h
        norm_num at h
      · omega)
  have h30 : η₃.criticalOfIndex 0 = ∅ := (hi₃ 0).trans hζ0
  have h40 : η₄.criticalOfIndex 0 = ∅ := (hn₄ 0).trans h30
  have hz₃ : z ∈ η₃.criticalOfIndex 1 := by
    rw [hi₃]
    exact (hζidx z 1).2 (Or.inl hz₁)
  have hz₄ : z ∈ η₄.criticalOfIndex 1 := by rwa [hn₄]
  have hQ₄ : Q ∈ η₄.criticalOfIndex 2 := by rwa [hn₄]
  have hgz₃ : g₃ z < 3 / 8 := by
    rcases hg₃v z hz₃.1 1 hz₃ with ⟨-, -, -, e⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩
    · rw [e]
      norm_num
    all_goals omega
  have hlow₄ : ∀ r (hr : r ∈ g₃.criticalPoints), g₃ r < 3 / 8 → η₄.index r hr = 1 := by
    intro r hr h
    have h1 : r ∈ η₄.criticalOfIndex (η₄.index r hr) := ⟨hr, rfl⟩
    have h2 : r ∈ η₃.criticalOfIndex (η₄.index r hr) := by rwa [hn₄] at h1
    rcases hg₃v r hr _ h2 with ⟨h', -⟩ | ⟨-, -, -, e⟩ | ⟨-, -, e⟩ | ⟨-, e, -⟩
    · exact h'
    · rw [e] at h
      norm_num at h
    · rw [e] at h
      norm_num at h
    · linarith
  have horb : ∀ u, g₁ u ∈ Ioo (0 : ℝ) 1 → ∀ t, (∀ τ ∈ uIcc 0 t, flow η₁ τ u ∉ C) →
      ∃ s, flow η₁ t u = flow η₃ s u := by
    intro u hu t hfree
    obtain ⟨s, hs⟩ := exists_flow_eq_flow (ξ := η₃) (η := ζ) hζ₃
      ((apply_mem_Ioo_iff g₁ g₃ u).1 hu) t
    exact ⟨s, (flow_eq_of_field_eq η₁ ζ hfield t hfree).symm.trans hs⟩
  obtain ⟨g₅, η₅, h5idx, hbd₅⟩ := exists_cancel_moved hk η₃ η₄ hη₄ h40 heq₄ hz₄ hQ₄ hgz₃ hgQ'
    hg₃reg₁ hg₃reg₂ hlow₄ η₁ hreg₁ L₁ S₁ hS₁ hS₁r γ₁ hγs s₁ θ₁ hγθ hγtr
    (fun θ hm => (hγright θ z hzc₁ (by rw [hgz]; norm_num) hm).2) (hleftold z hzc₁).2 hγ₃s hγ₃l
    hγQ hγonly (fun θ r hr h3 h5 => by
      obtain ⟨i, hi⟩ := hg₃idx r hr
      rcases hg₃v r hr i hi with ⟨-, -, -, e⟩ | ⟨h', h1, h2, -⟩ | ⟨-, -, e⟩ | ⟨-, e, -⟩
      · rw [e] at h3
        norm_num at h3
      · exact hmiss θ r h1 (h' ▸ h2)
      · rw [e] at h5
        norm_num at h5
      · linarith) hγ₃free horb hγ₃c
  obtain ⟨η, hη5, hηo⟩ := η₅.exists_field_transverse_order
  have hsub : ∀ l, l ≠ 3 → η.criticalOfIndex l ⊆ ξ.criticalOfIndex l \ {z} := by
    intro l hl y hy
    rw [hη5, h5idx, hn₄, hi₃] at hy
    obtain ⟨hy1, hy2⟩ := hy
    rw [mem_insert_iff, mem_singleton_iff, not_or] at hy2
    refine ⟨?_, hy2.1⟩
    rcases (hζidx y l).1 hy1 with h | ⟨-, h⟩ | ⟨h, -⟩
    · rwa [hi₁] at h
    · exact absurd h hl
    · exact absurd h hy2.2
  refine ⟨g₅, η, hηo, ?_, fun l hl => (hsub l hl).trans sdiff_subset, ?_⟩
  · have hfin : (ξ.criticalOfIndex 1).Finite :=
      ξ.finite_criticalPoints.subset fun y hy => hy.1
    exact (ncard_le_ncard (hsub 1 (by omega)) hfin.sdiff).trans_lt
      (ncard_sdiff_singleton_lt_of_mem hz hfin)
  · have hC₂ : ∀ᶠ x in 𝓝ˢ ((cobordismModel (k + 1)).boundary c.total), g₂ x = g₁ x := by
      have hsubC : (cobordismModel (k + 1)).boundary c.total ⊆ Cᶜ := by
        intro y hy hyC
        rw [← ModelWithCorners.compl_interior] at hy
        exact hy (hCi y hyC)
      filter_upwards [hCc.isOpen_compl.mem_nhdsSet.2 hsubC] with x hx
      exact heq hx
    filter_upwards [hbd₅, hbd₃, hC₂, hbd₁] with x h5 h3 h2 h1
    exact h5.trans (h3.trans (h2.trans h1))

end Novikov.SmoothCobordism.Slide
