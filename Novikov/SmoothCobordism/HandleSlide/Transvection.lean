module

public import Novikov.SmoothCobordism.HandleSlide.SlideCore

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.SmoothCobordism.HandleSlide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level Slide Slide.Inverse Whitney LevelGroup SphereSum

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}
  {ξ : f.GradientLikeField} {q s α β : ℕ} {x : c.total}

theorem exists_handle_slide [PathConnectedSpace V]
    (hlr : Reflects ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩)
    (hls : ∀ v : V, Surjective (FundamentalGroup.map
      ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩ v))
    (m : Marking ξ q s α β x) (hord : ξ.IsOrdered)
    (hmin : ∀ p ∈ f.criticalPoints, ∀ l, p ∈ ξ.criticalOfIndex l → q + 2 ≤ l)
    (hsep : ∀ p ∈ f.criticalPoints, f p < m.value ↔ p ∈ ξ.criticalOfIndex (q + 2))
    (hreg : ∀ p ∈ f.criticalPoints, f p ≠ m.value) {i j : Fin α} (hij : i ≠ j) :
    ∃ (g : c.MorseFunction) (η : g.GradientLikeField) (m' : Marking η q s α β x),
      g.criticalPoints = f.criticalPoints ∧
      (∀ᶠ y in 𝓝ˢ ((cobordismModel (k + 1)).boundary c.total), g y = f y) ∧
      (∀ l, η.criticalOfIndex l = ξ.criticalOfIndex l) ∧ η.IsOrdered ∧
      m'.low = m.low ∧ m'.high = m.high ∧
      (∀ p ∈ g.criticalPoints, g p < m'.value ↔ p ∈ η.criticalOfIndex (q + 2)) ∧
      (∀ p ∈ g.criticalPoints, g p ≠ m'.value) ∧
      (∀ a b, m'.entry a b = if a = i then m.entry i b + m.entry j b else m.entry a b) ∧
      ∀ [ConnectedSpace c.total] (u : Fin α → MonoidAlgebra ℤ (FundamentalGroup c.total x))
        (z : OAI.Topology.SingularHomology.Relative.Homology ℤ (coverProj c x ⁻¹' range c.lower)
          (q + 3)),
        m'.Represents u z ↔ m.Represents (Matrix.vecMul u (1 + Matrix.single i j 1)) z := by
  classical
  have hlowm : ∀ b, m.low b ∈ ξ.criticalOfIndex (q + 2) := fun b =>
    m.range_low ▸ mem_range_self b
  have hhighm : ∀ a, m.high a ∈ ξ.criticalOfIndex (q + 3) := fun a =>
    m.range_high ▸ mem_range_self a
  obtain ⟨N, hN⟩ : ∃ N : c.total → ℕ, ∀ p ∈ f.criticalPoints, ∀ l,
      p ∈ ξ.criticalOfIndex l ↔ N p = l := by
    refine ⟨fun p => if hp : p ∈ f.criticalPoints then ξ.index p hp else 0, fun p hp l => ?_⟩
    simp only [dite_eq_left hp]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hp, h⟩⟩
  have hNi : N (m.high i) = q + 3 := (hN _ (hhighm i).1 _).1 (hhighm i)
  obtain ⟨a, ha⟩ : ∃ a : c.total → ℝ, a = fun p => if N p = q + 2 then 1 / 8 else
      if p = m.high i then 3 / 4 else if N p = q + 3 then 1 / 2 else 1 - 1 / ((N p : ℝ) + 8) :=
    ⟨_, rfl⟩
  have hge : ∀ p ∈ f.criticalPoints, q + 2 ≤ N p := fun p hp =>
    hmin p hp _ ((hN p hp _).2 rfl)
  have ha2 : ∀ p, N p = q + 2 → a p = 1 / 8 := fun p h => by
    rw [ha]
    exact ite_eq_left h
  have haj : a (m.high i) = 3 / 4 := by
    rw [ha]
    change (if N (m.high i) = q + 2 then _ else _) = _
    rw [ite_eq_right (by omega), ite_eq_left rfl]
  have ha3 : ∀ p, N p = q + 3 → p ≠ m.high i → a p = 1 / 2 := fun p h hne => by
    rw [ha]
    change (if N p = q + 2 then _ else _) = _
    rw [ite_eq_right (by omega), ite_eq_right hne, ite_eq_left h]
  have ha4 : ∀ p, q + 4 ≤ N p → a p = 1 - 1 / ((N p : ℝ) + 8) := fun p h => by
    have hne : p ≠ m.high i := fun e => by
      rw [e, hNi] at h
      omega
    rw [ha]
    change (if N p = q + 2 then _ else _) = _
    rw [ite_eq_right (by omega), ite_eq_right hne, ite_eq_right (by omega)]
  have hbig : ∀ p, q + 4 ≤ N p → 3 / 4 < a p ∧ a p < 1 := by
    intro p h
    have h₁ : (12 : ℝ) ≤ (N p : ℝ) + 8 := by
      have h₂ : 4 ≤ N p := by omega
      have : (4 : ℝ) ≤ (N p : ℝ) := by exact_mod_cast h₂
      linarith
    have h₃ : 1 / ((N p : ℝ) + 8) ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) h₁
    have h₄ : 0 < 1 / ((N p : ℝ) + 8) := by positivity
    rw [ha4 p h]
    constructor <;> linarith
  have hsplit : ∀ p ∈ f.criticalPoints, N p = q + 2 ∧ a p = 1 / 8 ∨
      N p = q + 3 ∧ p ≠ m.high i ∧ a p = 1 / 2 ∨ p = m.high i ∧ a p = 3 / 4 ∨
      q + 4 ≤ N p ∧ 3 / 4 < a p := by
    intro p hp
    have h := hge p hp
    by_cases h2 : N p = q + 2
    · exact Or.inl ⟨h2, ha2 p h2⟩
    by_cases h3 : N p = q + 3
    · by_cases he : p = m.high i
      · exact Or.inr (Or.inr (Or.inl ⟨he, he ▸ haj⟩))
      · exact Or.inr (Or.inl ⟨h3, he, ha3 p h3 he⟩)
    exact Or.inr (Or.inr (Or.inr ⟨by omega, (hbig p (by omega)).1⟩))
  have haI : ∀ p ∈ f.criticalPoints, a p ∈ Ioo (0 : ℝ) 1 := by
    intro p hp
    rcases hsplit p hp with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩ | ⟨h, -⟩
    · rw [h]
      norm_num
    · rw [h]
      norm_num
    · rw [h]
      norm_num
    · exact ⟨by linarith [(hbig p h).1], (hbig p h).2⟩
  have hmono : ∀ r ∈ f.criticalPoints, ∀ r' ∈ f.criticalPoints, r ≠ r' →
      (ξ.rightHandSet r ∩ ξ.leftHandSet r').Nonempty → a r < a r' := by
    intro r hr r' hr' hne hw
    have hlt : N r < N r' := hord _ _ r r' ((hN r hr _).2 rfl) ((hN r' hr' _).2 rfl) hne hw
    have h2 := hge r hr
    rcases hsplit r' hr' with ⟨h', -⟩ | ⟨h', -, e'⟩ | ⟨rfl, e'⟩ | ⟨h', -⟩
    · omega
    · rw [e', ha2 r (by omega)]
      norm_num
    · rw [hNi] at hlt
      rw [e', ha2 r (by omega)]
      norm_num
    rcases hsplit r hr with ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, e⟩ | ⟨h, -⟩
    · linarith [(hbig r' h').1]
    · linarith [(hbig r' h').1]
    · linarith [(hbig r' h').1]
    rw [ha4 r h, ha4 r' h']
    have h₁ : (N r : ℝ) + 8 < (N r' : ℝ) + 8 := by
      have : (N r : ℝ) < (N r' : ℝ) := by exact_mod_cast hlt
      linarith
    have h₂ := one_div_lt_one_div_of_lt (by positivity) h₁
    linarith
  obtain ⟨g, η₀, hgc, hηξ, hηidx, hga, hbd⟩ := ξ.exists_values_fixing a haI hmono
  have hsepT : ∀ r ∈ f.criticalPoints, f r < m.value ∧ g r < 1 / 4 ∨
      m.value < f r ∧ 1 / 4 < g r := by
    intro r hr
    rcases hsplit r hr with ⟨h, e⟩ | h
    · refine Or.inl ⟨(hsep r hr).2 ((hN r hr _).2 h), ?_⟩
      rw [hga r hr, e]
      norm_num
    have hN2 : N r ≠ q + 2 := by
      rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · omega
      · rw [h, hNi]
        omega
      · omega
    refine Or.inr ⟨lt_of_le_of_ne (le_of_not_gt fun h' =>
      hN2 ((hN r hr _).1 ((hsep r hr).1 h'))) (hreg r hr).symm, ?_⟩
    rw [hga r hr]
    rcases h with ⟨-, -, e⟩ | ⟨-, e⟩ | ⟨-, e⟩
    · rw [e]
      norm_num
    · rw [e]
      norm_num
    · linarith
  have : Nonempty m.level.manifold := ⟨m.sphere i m.spherePoint⟩
  obtain ⟨m₀, hv₀, hl₀, hh₀, he₀, hP, -⟩ := exists_marking_transport_represents m hηξ hηidx
    (v := 1 / 4) (by norm_num) hsepT
  have hηord : η₀.IsOrdered := by
    intro l l' r r' hr hr' hne hw
    rw [rightHandSet_congr hηξ, leftHandSet_congr hηξ] at hw
    exact hord l l' r r' (hηidx l ▸ hr) (hηidx l' ▸ hr') hne hw
  have hval : ∀ p ∈ g.criticalPoints, p ∈ η₀.criticalOfIndex (q + 2) ∧ g p = 1 / 8 ∨
      p ∈ η₀.criticalOfIndex (q + 3) ∧ p ≠ m₀.high i ∧ g p = 1 / 2 ∨
      p = m₀.high i ∧ g p = 3 / 4 ∨
      (∃ l, q + 4 ≤ l ∧ p ∈ η₀.criticalOfIndex l) ∧ 3 / 4 < g p := by
    intro p hp
    rw [hgc] at hp
    rw [hga p hp, hh₀, hηidx, hηidx]
    rcases hsplit p hp with ⟨h, e⟩ | ⟨h, hne, e⟩ | ⟨h, e⟩ | ⟨h, e⟩
    · exact Or.inl ⟨(hN p hp _).2 h, e⟩
    · exact Or.inr (Or.inl ⟨(hN p hp _).2 h, hne, e⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h, e⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨⟨N p, h, by
        rw [hηidx]
        exact (hN p hp _).2 rfl⟩, e⟩))
  obtain ⟨η, m', h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ :=
    exists_slide_core (ξ := η₀) hlr hls m₀ hηord hij hv₀ hval
  have hout : ∀ p ∈ g.criticalPoints, (g p < m'.value ↔ p ∈ η.criticalOfIndex (q + 2)) ∧
      g p ≠ m'.value := by
    intro p hp
    rw [hgc] at hp
    rw [h₃, hv₀, hga p hp, h₁, hηidx, hN p hp]
    rcases hsplit p hp with ⟨h, e⟩ | ⟨h, -, e⟩ | ⟨h, e⟩ | ⟨h, e⟩
    · rw [e]
      exact ⟨⟨fun _ => h, fun _ => by norm_num⟩, by norm_num⟩
    · rw [e]
      exact ⟨⟨fun h' => absurd h' (by norm_num), fun h' => by omega⟩, by norm_num⟩
    · rw [e]
      refine ⟨⟨fun h' => absurd h' (by norm_num), fun h' => ?_⟩, by norm_num⟩
      rw [h, hNi] at h'
      omega
    · exact ⟨⟨fun h' => by linarith, fun h' => by omega⟩, by linarith⟩
  refine ⟨g, η, m', hgc, hbd, fun l => (h₁ l).trans (hηidx l), h₂, h₄.trans hl₀, h₅.trans hh₀,
    fun p hp => (hout p hp).1, fun p hp => (hout p hp).2, fun a b => ?_, ?_⟩
  · rw [h₆]
    split_ifs <;> simp only [he₀]
  · intro _ u z
    exact (h₇ u z).trans ⟨fun h => hP.2 _ z h, fun h => hP.1 _ z h⟩

end Novikov.SmoothCobordism.HandleSlide
