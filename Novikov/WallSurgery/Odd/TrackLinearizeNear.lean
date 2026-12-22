module

public import Novikov.WallSurgery.Odd.TrackLinearizeData

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix MulOpposite Filter
open scoped Manifold ContDiff Matrix unitInterval Classical

namespace Novikov.WallSurgery.Odd

open Novikov.Wall
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover IsPoincarePair)
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.SmoothCobordism.Slide (ManifoldInterior)

universe u v

section

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {M : Type u} [TopologicalSpace M]
  {k : ℕ} [ChartedSpace (ManifoldHalfSpace (2 * k + 1)) M]
  [IsManifold (manifoldModel (2 * k + 1)) ∞ M]
  {U : UniversalCover π Y} {φ : C(M, Y)} {ι : Type}

local notation "S" => HandleSphere (k + 1)

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "N" => ManifoldInterior (manifoldModel (2 * k + 1)) M

variable {c : ι → ℝ × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) →
    ManifoldInterior (manifoldModel (2 * k + 1)) M} {t₀ : ℝ} {i j : ι}
  {α β : EuclideanSpace ℝ (Fin k) → HandleSphere (k + 1)}
  {Q Qi : ℝ → ManifoldInterior (manifoldModel (2 * k + 1)) M →
    ManifoldInterior (manifoldModel (2 * k + 1)) M}
  {Θ : FingerSpace k → ManifoldInterior (manifoldModel (2 * k + 1)) M} {ρ : ℝ}

theorem mem_ball_fingerSpace {u v : F₂} {y : ℝ}
    (hu : ‖u‖ < ρ) (hy : |y| < ρ) (hv : ‖v‖ < ρ) :
    ((u, y, v) : FingerSpace k) ∈ ball (0 : FingerSpace k) ρ := by
  rw [mem_ball_zero_iff]
  exact max_lt hu (max_lt (by rwa [Real.norm_eq_abs]) hv)

theorem IsCrossingChart.exists_far [T2Space M] (h : IsCrossingChart c t₀ i j α β Q Qi Θ ρ)
    (hc : ∀ l, Continuous (c l)) :
    ∃ η > 0, ∀ v : F₂, ρ / 4 ≤ ‖v‖ → ‖v‖ ≤ ρ / 2 → ∀ σ₁ σ₂ : ℝ, ∀ w' : F₁,
      |σ₁ - t₀| < η → |σ₂ - t₀| < η → ‖w'‖ < η → ∀ q : FingerSpace k, ‖q‖ ≤ ρ / 2 →
        ‖q.2.2‖ ≤ ρ / 8 → Θ q ≠ Qi σ₁ (c j (σ₂, (β v, w'))) := by
  have hρ := h.pos
  set M₀ : Set N := Θ '' (closedBall 0 (ρ / 2) ∩ {v : FingerSpace k | ‖v.2.2‖ ≤ ρ / 8}) with hM₀
  have hM₀c : IsClosed M₀ := by
    have h₁ : IsCompact (closedBall (0 : FingerSpace k) (ρ / 2) ∩ {v | ‖v.2.2‖ ≤ ρ / 8}) :=
      (isCompact_closedBall _ _).inter_right
        (isClosed_le (continuous_snd.snd).norm continuous_const)
    exact (h₁.image_of_continuousOn (h.smooth_Θ.continuousOn.mono fun v hv =>
      closedBall_subset_ball (by linarith) hv.1)).isClosed
  set O : Set (F₂ × ((ℝ × ℝ) × F₁)) :=
    {q | Qi q.2.1.1 (c j (q.2.1.2, (β q.1, q.2.2))) ∉ M₀} with hO
  have hOo : IsOpen O := by
    refine hM₀c.isOpen_compl.preimage (h.smooth_Qi.continuous.comp
      ((continuous_snd.fst.fst).prodMk ((hc j).comp
        ((continuous_snd.fst.snd).prodMk ((h.smooth_β.continuous.comp continuous_fst).prodMk
          continuous_snd.snd)))))
  set An : Set F₂ := closedBall 0 (ρ / 2) \ ball 0 (ρ / 4) with hAn
  have hsubO : An ×ˢ {(((t₀, t₀), 0) : (ℝ × ℝ) × F₁)} ⊆ O := by
    rintro ⟨v, p⟩ ⟨hv, hp⟩
    obtain rfl : p = ((t₀, t₀), 0) := hp
    have hvρ : ‖v‖ ≤ ρ / 2 := mem_closedBall_zero_iff.1 hv.1
    have hv4 : ρ / 4 ≤ ‖v‖ := not_lt.1 fun h' => hv.2 (mem_ball_zero_iff.2 h')
    have hvlt : ‖v‖ < ρ := by linarith
    have h00 : ‖(0 : F₂)‖ < ρ := by rwa [norm_zero]
    change Qi t₀ (c j (t₀, (β v, 0))) ∉ M₀
    have e : Qi t₀ (c j (t₀, (β v, 0))) = Θ (0, 0, v) := by
      rw [h.sheetZ t₀ v (by rwa [sub_self, abs_zero]) hvlt, sub_self]
    rw [e]
    rintro ⟨q, ⟨hq₁, hq₂⟩, hq⟩
    have h' := h.inj_Θ (closedBall_subset_ball (by linarith) hq₁)
      (mem_ball_fingerSpace h00 (by rwa [abs_zero]) hvlt) hq
    rw [h'] at hq₂
    change ‖v‖ ≤ ρ / 8 at hq₂
    linarith
  obtain ⟨u₁, v₁, -, hv₁, hu₁, h0v, huv⟩ := generalized_tube_lemma
    ((isCompact_closedBall (0 : F₂) (ρ / 2)).diff isOpen_ball) isCompact_singleton hOo hsubO
  obtain ⟨η, hη, hb'⟩ := Metric.isOpen_iff.1 hv₁ _ (h0v rfl)
  refine ⟨η, hη, fun v hv4 hv2 σ₁ σ₂ w' h₁ h₂ h₃ q hq hq' e => ?_⟩
  have hvA : v ∈ An := ⟨mem_closedBall_zero_iff.2 hv2, fun h' =>
    (not_lt.2 hv4) (mem_ball_zero_iff.1 h')⟩
  have hp : (((σ₁, σ₂), w') : (ℝ × ℝ) × F₁) ∈ ball ((t₀, t₀), (0 : F₁)) η := by
    rw [mem_ball, Prod.dist_eq, Prod.dist_eq]
    exact max_lt (max_lt (by rwa [Real.dist_eq]) (by rwa [Real.dist_eq]))
      (by rwa [dist_zero_right])
  have h' : ((v, ((σ₁, σ₂), w')) : F₂ × ((ℝ × ℝ) × F₁)) ∈ O := huv ⟨hu₁ hvA, hb' hp⟩
  exact h' ⟨q, ⟨mem_closedBall_zero_iff.2 hq, hq'⟩, e⟩

theorem IsCrossingChart.exists_near [T2Space M] [Finite ι]
    (h : IsCrossingChart c t₀ i j α β Q Qi Θ ρ) (hc : ∀ l, Continuous (c l)) :
    ∃ η > 0, ∀ τ, |τ - t₀| < η → ∀ l a, ∀ q : FingerSpace k, ‖q‖ < η →
      Qi τ (c l (τ, (a, 0))) = Θ q →
        (l = i ∧ a ∈ α '' ball 0 (ρ / 8)) ∨ (l = j ∧ a ∈ β '' ball 0 (ρ / 8)) := by
  have hρ := h.pos
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have h8 : (0 : F₂) ∈ ball (0 : F₂) (ρ / 8) := mem_ball_self (by positivity)
  have h00 : ‖(0 : F₂)‖ < ρ := by rwa [norm_zero]
  have hx0 : c i (t₀, (α 0, 0)) = Θ (0, 0, 0) := by
    have h' := h.sheetX t₀ (by rwa [sub_self, abs_zero]) 0 h00
    rwa [h.base] at h'
  set Good : Set (ι × S) := ({i} ×ˢ (α '' ball 0 (ρ / 8))) ∪ ({j} ×ˢ (β '' ball 0 (ρ / 8)))
    with hGood
  have hGo : IsOpen Good :=
    ((isOpen_discrete _).prod (h.open_α.isOpenMap _ isOpen_ball)).union
      ((isOpen_discrete _).prod (h.open_β.isOpenMap _ isOpen_ball))
  have : CompactSpace S := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  set Yc : ι × (S × ℝ) → N := fun q => Qi q.2.2 (c q.1 (q.2.2, (q.2.1, 0))) with hYc
  have hYcc : Continuous Yc := continuous_prod_of_discrete_left.2 fun l =>
    h.smooth_Qi.continuous.comp (continuous_snd.prodMk ((hc l).comp
      (continuous_snd.prodMk (continuous_fst.prodMk continuous_const))))
  set O : Set ((ι × S) × (N × ℝ)) := {q | Yc (q.1.1, (q.1.2, q.2.2)) ≠ q.2.1} with hO
  have hOo : IsOpen O := isOpen_ne_fun (hYcc.comp ((continuous_fst.fst).prodMk
    ((continuous_fst.snd).prodMk continuous_snd.snd))) continuous_snd.fst
  have hsubO : Goodᶜ ×ˢ {(c i (t₀, (α 0, 0)), t₀)} ⊆ O := by
    rintro ⟨⟨l, a⟩, q⟩ ⟨hp, hq⟩
    obtain rfl : q = (c i (t₀, (α 0, 0)), t₀) := hq
    change Qi t₀ (c l (t₀, (a, 0))) ≠ c i (t₀, (α 0, 0))
    rw [h.base]
    intro e
    have hne : (l, a) ≠ (i, α 0) := fun e' => by
      have h₁ : l = i := congrArg Prod.fst e'
      have h₂ : a = α 0 := congrArg Prod.snd e'
      exact hp (Or.inl ⟨h₁, 0, h8, h₂.symm⟩)
    rcases h.unique _ _ _ _ e hne with ⟨h₁, -⟩ | ⟨h₁, -⟩
    · exact hne h₁
    · have h₂ : l = j := congrArg Prod.fst h₁
      have h₃ : a = β 0 := congrArg Prod.snd h₁
      exact hp (Or.inr ⟨h₂, 0, h8, h₃.symm⟩)
  obtain ⟨u₁, v₁, -, hv₁, hu₁, h0v, huv⟩ := generalized_tube_lemma
    hGo.isClosed_compl.isCompact isCompact_singleton hOo hsubO
  obtain ⟨W, hW, I₁, hI₁, hWI⟩ := mem_nhds_prod_iff.1 (hv₁.mem_nhds (h0v rfl))
  obtain ⟨δ', hδ', hI⟩ := Metric.mem_nhds_iff.1 hI₁
  obtain ⟨η₁, hη₁, hW₁⟩ : ∃ η₁ > 0, ∀ v : FingerSpace k, ‖v‖ < η₁ → Θ v ∈ W := by
    have h₀ : ContinuousAt Θ 0 := h.smooth_Θ.continuousOn.continuousAt (ball_mem_nhds 0 hρ)
    have h' : Θ ⁻¹' W ∈ 𝓝 (0 : FingerSpace k) :=
      h₀.preimage_mem_nhds (by
        change W ∈ 𝓝 (Θ (0, 0, 0))
        rwa [← hx0])
    obtain ⟨η₁, hη₁, h''⟩ := Metric.mem_nhds_iff.1 h'
    exact ⟨η₁, hη₁, fun v hv => h'' (mem_ball_zero_iff.2 hv)⟩
  refine ⟨min δ' η₁, lt_min hδ' hη₁, fun τ hτ l a q hq e => ?_⟩
  by_contra hn
  have hmem : (l, a) ∈ Goodᶜ := fun h' => by
    rcases h' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact hn (Or.inl ⟨h₁, h₂⟩)
    · exact hn (Or.inr ⟨h₁, h₂⟩)
  have hY : Qi τ (c l (τ, (a, 0))) ∈ W := by
    rw [e]
    exact hW₁ q (hq.trans_le (min_le_right _ _))
  have h' : (((l, a), (Qi τ (c l (τ, (a, 0))), τ)) : (ι × S) × (N × ℝ)) ∈ O :=
    huv ⟨hu₁ hmem, hWI ⟨hY, hI (by
      rw [mem_ball, Real.dist_eq]
      exact hτ.trans_le (min_le_left _ _))⟩⟩
  exact h' rfl

end

end Novikov.WallSurgery.Odd
