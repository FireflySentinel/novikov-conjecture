module

public import Novikov.WallSurgery.Odd.TrackImmersion

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module MeasureTheory
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

variable {k : ℕ} {ι : Type} {Ω : Type*} [TopologicalSpace Ω]
  [ChartedSpace (Fin (2 * k + 1) → ℝ) Ω] [IsManifold 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ Ω]

local notation "S" => HandleSphere (k + 1)

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "V" => Fin (2 * k + 1) → ℝ

omit [IsManifold 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ Ω] in
theorem injective_mfderiv_tubeCore (g : ℝ × (S × F₁) → Ω)
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, V) ∞ g) (t : ℝ) (a : S)
    (h₁ : Injective (mfderiv (tubeModel (k + 1) k) 𝓘(ℝ, V) (fun p => g (t, p)) (a, 0))) :
    Injective (mfderiv (𝓡 (k + 1 - 1)) 𝓘(ℝ, V) (fun b => g (t, (b, 0))) a) := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hinc : MDifferentiableAt (𝓡 (k + 1 - 1)) (tubeModel (k + 1) k)
      (fun b : S => (b, (0 : F₁))) a :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hGm : MDifferentiableAt (tubeModel (k + 1) k) 𝓘(ℝ, V) (fun p => g (t, p)) (a, 0) :=
    (hg.comp (contMDiff_const.prodMk contMDiff_id) (a, 0)).mdifferentiableAt hne
  have c := mfderiv_comp a hGm hinc
  change Injective (mfderiv (𝓡 (k + 1 - 1)) 𝓘(ℝ, V) ((fun p => g (t, p)) ∘ fun b => (b, 0)) a)
  rw [c]
  refine h₁.comp ?_
  have c₂ := mfderiv_comp (I' := tubeModel (k + 1) k) a
    (g := fun p : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) => p.1)
    (f := fun b => (b, 0)) mdifferentiableAt_fst hinc
  change mfderiv (𝓡 (k + 1 - 1)) (𝓡 (k + 1 - 1)) id a = _ at c₂
  rw [mfderiv_id] at c₂
  intro v w hvw
  exact (DFunLike.congr_fun c₂ v).trans ((congrArg _ hvw).trans (DFunLike.congr_fun c₂ w).symm)

theorem exists_collision_margin [Finite ι] [TopologicalSpace ι] [DiscreteTopology ι] [T2Space Ω]
    (G : ι → ℝ × (S × F₁) → Ω)
    (hG : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, V) ∞ (G i))
    (hslice₀ : ∀ (i : ι) (t : ℝ) (a : S),
      Injective (mfderiv (𝓡 (k + 1 - 1)) 𝓘(ℝ, V) (fun b => G i (t, (b, 0))) a))
    (h0 : Injective fun x : ι × S => G x.1 (0, (x.2, 0)))
    (h1 : Injective fun x : ι × S => G x.1 (1, (x.2, 0))) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : ι × S, x ≠ y →
      G x.1 (t, (x.2, 0)) = G y.1 (t, (y.2, 0)) → t ∈ Ioo ε (1 - ε) := by
  let core₀ (t : ℝ) (x : ι × HandleSphere (k + 1)) := G x.1 (t, (x.2, 0))
  have hcore₀ : Continuous fun w : ℝ × (ι × HandleSphere (k + 1)) => core₀ w.1 w.2 := by
    have e : Continuous fun w : (ℝ × HandleSphere (k + 1)) × ι => core₀ w.1.1 (w.2, w.1.2) :=
      continuous_prod_of_discrete_right.2 fun i =>
        (hG i).continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
    exact e.comp ((continuous_fst.prodMk (continuous_snd.comp continuous_snd)).prodMk
      (continuous_fst.comp continuous_snd))
  have loc₀ (t : ℝ) (i : ι) (a : HandleSphere (k + 1))
      (f : (Fin (0 : ℕ) → ℝ) × ℝ × HandleSphere (k + 1) →
        Ω) (hf : f = fun w => G i (w.2.1, (w.2.2,
            0))) :
      ∀ᶠ w in 𝓝 ((t, a, a) : ℝ × HandleSphere (k + 1) × HandleSphere (k + 1)),
        G i (w.1, (w.2.1, 0)) = G i (w.1, (w.2.2, 0)) → w.2.1 = w.2.2 := by
    have hfs : ContMDiffAt (𝓘(ℝ, Fin 0 → ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 (k + 1 - 1))))
        𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ f (0, t, a) := by
      rw [hf]
      exact (hG i).contMDiffAt.comp _ ((contMDiffAt_fst.comp _ contMDiffAt_snd).prodMk
        ((contMDiffAt_snd.comp _ contMDiffAt_snd).prodMk contMDiffAt_const))
    have h := eventually_eq_imp_eq_of_injective_mfderiv (k := k + 1 - 1) f t a hfs
      (by
        rw [hf]
        exact hslice₀ i t a)
    have l : Tendsto (fun w : ℝ × HandleSphere (k + 1) × HandleSphere (k + 1) =>
        ((0 : Fin 0 → ℝ), w)) (𝓝 (t, a, a)) (𝓝 (0, t, a, a)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [l.eventually h] with w hw e
    refine hw ?_
    rw [hf]
    exact e
  have near₀ (t : ℝ) (x : ι × HandleSphere (k + 1)) :
      ∀ᶠ w in 𝓝 ((t, x, x) : ℝ × (ι × HandleSphere (k + 1)) × (ι × HandleSphere (k + 1))),
        core₀ w.1 w.2.1 = core₀ w.1 w.2.2 → w.2.1 = w.2.2 := by
    have h := loc₀ t x.1 x.2 _ rfl
    have hc : ContinuousAt (fun w : ℝ × (ι × HandleSphere (k + 1)) × (ι × HandleSphere (k + 1)) =>
        (w.1, w.2.1.2, w.2.2.2)) (t, x, x) := by fun_prop
    have hi : ∀ᶠ w in 𝓝 ((t, x, x) :
        ℝ × (ι × HandleSphere (k + 1)) × (ι × HandleSphere (k + 1))),
        w.2.1.1 = x.1 ∧ w.2.2.1 = x.1 := by
      have o : IsOpen ({x.1} : Set ι) := isOpen_discrete _
      have c₁ : Continuous fun w : ℝ × (ι × HandleSphere (k + 1)) × (ι × HandleSphere (k + 1)) =>
          w.2.1.1 := by fun_prop
      have c₂ : Continuous fun w : ℝ × (ι × HandleSphere (k + 1)) × (ι × HandleSphere (k + 1)) =>
          w.2.2.1 := by fun_prop
      exact Filter.Eventually.and
        (c₁.continuousAt.preimage_mem_nhds (x := (t, x, x)) (o.mem_nhds (mem_singleton x.1)))
        (c₂.continuousAt.preimage_mem_nhds (x := (t, x, x)) (o.mem_nhds (mem_singleton x.1)))
    filter_upwards [hc.tendsto.eventually h, hi] with w hw hwi e
    obtain ⟨t', ⟨i, a⟩, ⟨j, b⟩⟩ := w
    obtain ⟨rfl, rfl⟩ := hwi
    exact congrArg (Prod.mk _) (hw e)
  let N₀ : Set (ℝ × (ι × HandleSphere (k + 1)) × (ι × HandleSphere (k + 1))) :=
    interior {w | core₀ w.1 w.2.1 = core₀ w.1 w.2.2 → w.2.1 = w.2.2}
  let D : Set (ℝ × (ι × HandleSphere (k + 1)) × (ι × HandleSphere (k + 1))) :=
    {w | w.1 ∈ Icc (0 : ℝ) 1 ∧ w.2.1 ≠ w.2.2 ∧ core₀ w.1 w.2.1 = core₀ w.1 w.2.2}
  have hDe : D = (Icc (0 : ℝ) 1 ×ˢ univ) ∩ {w | core₀ w.1 w.2.1 = core₀ w.1 w.2.2} ∩ N₀ᶜ := by
    ext w
    constructor
    · rintro ⟨ht, hxy, e⟩
      exact ⟨⟨⟨ht, mem_univ _⟩, e⟩, fun h => hxy (interior_subset h e)⟩
    · rintro ⟨⟨⟨ht, -⟩, e⟩, hN⟩
      refine ⟨ht, fun h => hN ?_, e⟩
      obtain ⟨t, x, y⟩ := w
      obtain rfl : x = y := h
      exact mem_interior_iff_mem_nhds.2 (near₀ t x)
  have hDc : IsCompact D := by
    rw [hDe]
    refine ((isCompact_Icc.prod isCompact_univ).inter_right (isClosed_eq ?_ ?_)).inter_right
      isOpen_interior.isClosed_compl
    · exact hcore₀.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    · exact hcore₀.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have inner : ∀ w ∈ D, w.1 ∈ Ioo (0 : ℝ) 1 := by
    rintro ⟨t, x, y⟩ ⟨ht, hxy, e⟩
    refine ⟨lt_of_le_of_ne ht.1 fun h => hxy ?_, lt_of_le_of_ne ht.2 fun h => hxy ?_⟩
    · change core₀ t x = core₀ t y at e
      change 0 = t at h
      rw [← h] at e
      exact h0 e
    · change core₀ t x = core₀ t y at e
      change t = 1 at h
      rw [h] at e
      exact h1 e
  obtain ⟨ε, hε0, hε4, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ ∀ w ∈ D, w.1 ∈ Ioo ε (1 - ε) := by
    rcases D.eq_empty_or_nonempty with h | h
    · exact ⟨1 / 4, by norm_num, le_rfl, fun w hw => (h.subset hw).elim⟩
    obtain ⟨a, ha, hmin⟩ := hDc.exists_isMinOn h continuous_fst.continuousOn
    obtain ⟨b, hb, hmax⟩ := hDc.exists_isMaxOn h continuous_fst.continuousOn
    have h₁ := (inner a ha).1
    have h₂ := (inner b hb).2
    refine ⟨min (min (a.1 / 2) ((1 - b.1) / 2)) (1 / 4), lt_min (lt_min (by linarith)
      (by linarith)) (by norm_num), min_le_right _ _, fun w hw => ?_⟩
    have l₁ : min (min (a.1 / 2) ((1 - b.1) / 2)) (1 / 4) ≤ a.1 / 2 :=
      (min_le_left _ _).trans (min_le_left _ _)
    have l₂ : min (min (a.1 / 2) ((1 - b.1) / 2)) (1 / 4) ≤ (1 - b.1) / 2 :=
      (min_le_left _ _).trans (min_le_right _ _)
    have m₁ : a.1 ≤ w.1 := hmin hw
    have m₂ : w.1 ≤ b.1 := hmax hw
    constructor <;> linarith
  exact ⟨ε, hε0, hε4, fun t ht x y hxy e => hε (t, x, y) ⟨ht, hxy, e⟩⟩

end Novikov.WallSurgery.Odd
