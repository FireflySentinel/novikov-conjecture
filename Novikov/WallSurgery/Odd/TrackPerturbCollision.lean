module

public import Novikov.WallSurgery.Odd.TrackImmersion
public import Novikov.WallSurgery.Odd.TrackPerturb

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module MeasureTheory
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

variable {k : ℕ} {ι : Type} [Fintype ι] {Ω : Type*} [TopologicalSpace Ω]
  [ChartedSpace (Fin (2 * k + 1) → ℝ) Ω] [IsManifold 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ Ω]

local notation "S" => HandleSphere (k + 1)

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "V" => Fin (2 * k + 1) → ℝ

theorem eventually_perturbation_near [TopologicalSpace ι] [DiscreteTopology ι]
    (A : SmoothCobordism.Whitney.Ambient V Ω) (G : ι → ℝ × (S × F₁) → Ω)
    (c : ℝ × (S × F₁) → ℝ)
    (hG : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, V) ∞ (G i))
    (hcs : ContMDiff (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, ℝ) ∞ c)
    (hslice₀ : ∀ (i : ι) (t : ℝ) (a : S),
      Injective (mfderiv (𝓡 (k + 1 - 1)) 𝓘(ℝ, V) (fun b => G i (t, (b, 0))) a))
    (t₀ : ℝ) (x₀ : ι × S) :
    ∀ᶠ y in 𝓝 ((0, (t₀, x₀, x₀)) : CubicParameter ι k A.N × (ℝ × (ι × S) × (ι × S))),
      A.retract (perturbation A G c y.1 y.2.2.1.1 (y.2.1, (y.2.2.1.2, 0))) =
        A.retract (perturbation A G c y.1 y.2.2.2.1 (y.2.1, (y.2.2.2.2, 0))) →
          y.2.2.1 = y.2.2.2 := by
  let w (θ : CubicParameter ι k A.N) (i : ι) (q : ℝ × (S × F₁)) := perturbation A G c θ i q
  have hw := contMDiff_perturbation A G c hG hcs
  have w0 (i q) : w 0 i q = A.e (G i q) := perturbation_zero A G c i q
  obtain ⟨i, a₀⟩ := x₀
  let f : CubicParameter ι k A.N × ℝ × HandleSphere (k + 1) →
      Ω :=
    fun y => A.retract (w y.1 i (y.2.1, (y.2.2, 0)))
  have f0 (t a) : f (0, t, a) = G i (t, (a, 0)) := by
    change A.retract (w 0 i (t, (a, 0))) = _
    rw [w0, A.retract_e]
  have hfs : ContMDiffAt (𝓘(ℝ, CubicParameter ι k A.N).prod (𝓘(ℝ, ℝ).prod (𝓡 (k + 1 - 1))))
      𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ f (0, t₀, a₀) := by
    have hin : ContMDiff (𝓘(ℝ, CubicParameter ι k A.N).prod (𝓘(ℝ, ℝ).prod (𝓡 (k + 1 - 1))))
        (𝓘(ℝ, CubicParameter ι k A.N).prod (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k))) ∞
        (fun y : CubicParameter ι k A.N × ℝ × HandleSphere (k + 1) =>
          (y.1, (y.2.1, (y.2.2, (0 : EuclideanSpace ℝ (Fin (k + 1))))))) :=
      contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk
        ((contMDiff_snd.comp contMDiff_snd).prodMk contMDiff_const))
    have hr : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) 𝓘(ℝ, V) ∞ A.retract
        (w 0 i (t₀, (a₀, 0))) := by
      rw [w0]
      exact (A.contMDiffAt_retract _).self_of_nhds
    exact hr.comp (f := fun y : CubicParameter ι k A.N × ℝ × HandleSphere (k + 1) =>
      w y.1 i (y.2.1, (y.2.2, 0))) (0, t₀, a₀) ((hw i).comp hin _)
  have h := eventually_eq_imp_eq_of_injective_mfderiv (k := k + 1 - 1) f t₀ a₀ hfs (by
    have e : (fun a => f (0, t₀, a)) = fun a => G i (t₀, (a, 0)) := funext fun a => f0 t₀ a
    rw [e]
    exact hslice₀ i t₀ a₀)
  have hc : ContinuousAt (fun y : CubicParameter ι k A.N ×
      (ℝ × (ι × HandleSphere (k + 1)) × (ι × HandleSphere (k + 1))) =>
      (y.1, y.2.1, y.2.2.1.2, y.2.2.2.2)) (0, (t₀, (i, a₀), (i, a₀))) := by fun_prop
  have hi : ∀ᶠ y in 𝓝 ((0, (t₀, (i, a₀), (i, a₀))) : CubicParameter ι k A.N ×
      (ℝ × (ι × HandleSphere (k + 1)) × (ι × HandleSphere (k + 1)))),
      y.2.2.1.1 = i ∧ y.2.2.2.1 = i := by
    have o : IsOpen ({i} : Set ι) := isOpen_discrete _
    have c₁ : Continuous fun y : CubicParameter ι k A.N ×
        (ℝ × (ι × HandleSphere (k + 1)) × (ι × HandleSphere (k + 1))) => y.2.2.1.1 := by
      fun_prop
    have c₂ : Continuous fun y : CubicParameter ι k A.N ×
        (ℝ × (ι × HandleSphere (k + 1)) × (ι × HandleSphere (k + 1))) => y.2.2.2.1 := by
      fun_prop
    exact Filter.Eventually.and
      (c₁.continuousAt.preimage_mem_nhds (x := (0, (t₀, (i, a₀), (i, a₀))))
        (o.mem_nhds (mem_singleton i)))
      (c₂.continuousAt.preimage_mem_nhds (x := (0, (t₀, (i, a₀), (i, a₀))))
        (o.mem_nhds (mem_singleton i)))
  filter_upwards [hc.tendsto.eventually h, hi] with y hy hyi e
  obtain ⟨θ, t, ⟨j, a⟩, ⟨j', b⟩⟩ := y
  change j = i ∧ j' = i at hyi
  obtain ⟨rfl, rfl⟩ := hyi
  exact congrArg (Prod.mk _) (hy e)

theorem eventually_perturbation_diagonal [TopologicalSpace ι] [DiscreteTopology ι]
    (A : SmoothCobordism.Whitney.Ambient V Ω) (G : ι → ℝ × (S × F₁) → Ω)
    (c : ℝ × (S × F₁) → ℝ)
    (hG : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, V) ∞ (G i))
    (hcs : ContMDiff (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, ℝ) ∞ c)
    (hslice₀ : ∀ (i : ι) (t : ℝ) (a : S),
      Injective (mfderiv (𝓡 (k + 1 - 1)) 𝓘(ℝ, V) (fun b => G i (t, (b, 0))) a)) :
    ∀ᶠ θ in 𝓝 (0 : CubicParameter ι k A.N), ∀ d ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set (ι × S)),
      ∀ᶠ w' in 𝓝 ((d.1, d.2, d.2) : ℝ × (ι × S) × (ι × S)),
        A.retract (perturbation A G c θ w'.2.1.1 (w'.1, (w'.2.1.2, 0))) =
          A.retract (perturbation A G c θ w'.2.2.1 (w'.1, (w'.2.2.2, 0))) → w'.2.1 = w'.2.2 := by
  have near := eventually_perturbation_near A G c hG hcs hslice₀
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ (univ : Set (ι × HandleSphere (k + 1)))) :=
    isCompact_Icc.prod isCompact_univ
  refine hK.eventually_forall_of_forall_eventually fun d _ => ?_
  obtain ⟨t₀, x₀⟩ := d
  have tz : Tendsto (fun z : CubicParameter ι k A.N × (ℝ × (ι × HandleSphere (k + 1))) =>
      (z.1, (z.2.1, z.2.2, z.2.2))) (𝓝 (0, (t₀, x₀))) (𝓝 (0, (t₀, x₀, x₀))) := by
    refine Continuous.tendsto ?_ (0, (t₀, x₀))
    fun_prop
  filter_upwards [tz.eventually (near t₀ x₀).eventually_nhds] with z hz
  exact ((continuous_const.prodMk continuous_id : Continuous
    fun w' : ℝ × (ι × HandleSphere (k + 1)) × (ι × HandleSphere (k + 1)) =>
      (z.1, w')).tendsto _).eventually hz

theorem eventually_perturbation_collision [TopologicalSpace ι] [DiscreteTopology ι] [T2Space Ω]
    (A : SmoothCobordism.Whitney.Ambient V Ω) (G : ι → ℝ × (S × F₁) → Ω)
    (c : ℝ × (S × F₁) → ℝ)
    (hG : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, V) ∞ (G i))
    (hcs : ContMDiff (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, ℝ) ∞ c)
    (hslice₀ : ∀ (i : ι) (t : ℝ) (a : S),
      Injective (mfderiv (𝓡 (k + 1 - 1)) 𝓘(ℝ, V) (fun b => G i (t, (b, 0))) a))
    {ε : ℝ} (hε0 : 0 < ε)
    (hmid : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : ι × S, x ≠ y →
      G x.1 (t, (x.2, 0)) = G y.1 (t, (y.2, 0)) → t ∈ Ioo ε (1 - ε)) :
    ∀ᶠ θ in 𝓝 (0 : CubicParameter ι k A.N), ∀ d ∈ Icc (0 : ℝ) 1 ×ˢ
      (univ : Set ((ι × S) × (ι × S))),
      d.2.1 ≠ d.2.2 → A.retract (perturbation A G c θ d.2.1.1 (d.1, (d.2.1.2, 0))) =
        A.retract (perturbation A G c θ d.2.2.1 (d.1, (d.2.2.2, 0))) →
          d.1 ∈ Ioo (ε / 2) (1 - ε / 2) := by
  let w (θ : CubicParameter ι k A.N) (i : ι) (q : ℝ × (S × F₁)) := perturbation A G c θ i q
  have hw := contMDiff_perturbation A G c hG hcs
  have w0 (i q) : w 0 i q = A.e (G i q) := perturbation_zero A G c i q
  have near := eventually_perturbation_near A G c hG hcs hslice₀
  let core₀ (t : ℝ) (x : ι × HandleSphere (k + 1)) := G x.1 (t, (x.2, 0))
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ
      (univ : Set ((ι × HandleSphere (k + 1)) × (ι × HandleSphere (k + 1))))) :=
    isCompact_Icc.prod isCompact_univ
  refine hK.eventually_forall_of_forall_eventually fun d hd' => ?_
  obtain ⟨t₀, x, y⟩ := d
  have hcont (z : ℝ × (ι × HandleSphere (k + 1)) × (ι × HandleSphere (k + 1))) :
      ∀ u : ℝ × (ι × HandleSphere (k + 1)) × (ι × HandleSphere (k + 1)) →
        ι × HandleSphere (k + 1), Continuous u →
        ContinuousAt (fun p : CubicParameter ι k A.N ×
          (ℝ × (ι × HandleSphere (k + 1)) × (ι × HandleSphere (k + 1))) =>
          A.retract (w p.1 (u p.2).1 (p.2.1, ((u p.2).2, 0)))) (0, z) := by
    intro u hu
    have c₁ : ∀ j : ι, Continuous fun p : CubicParameter ι k A.N × (ℝ × HandleSphere (k + 1)) =>
        w p.1 j (p.2.1, (p.2.2, 0)) := fun j =>
      (hw j).continuous.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).prodMk continuous_const)))
    have c₂ : Continuous fun p : (CubicParameter ι k A.N × (ℝ × HandleSphere (k + 1))) × ι =>
        w p.1.1 p.2 (p.1.2.1, (p.1.2.2, 0)) := continuous_prod_of_discrete_right.2 c₁
    have c₃ : Continuous fun p : CubicParameter ι k A.N ×
        (ℝ × (ι × HandleSphere (k + 1)) × (ι × HandleSphere (k + 1))) =>
        w p.1 (u p.2).1 (p.2.1, ((u p.2).2, 0)) :=
      c₂.comp ((continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        (continuous_snd.comp (hu.comp continuous_snd)))).prodMk
          (continuous_fst.comp (hu.comp continuous_snd)))
    refine ContinuousAt.comp (g := A.retract) ?_ c₃.continuousAt
    have hr : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) 𝓘(ℝ, V) ∞ A.retract
        (w 0 (u z).1 (z.1, ((u z).2, 0))) := by
      rw [w0]
      exact (A.contMDiffAt_retract _).self_of_nhds
    exact hr.continuousAt
  have h₁ := hcont (t₀, x, y) (fun z => z.2.1) (by fun_prop)
  have h₂ := hcont (t₀, x, y) (fun z => z.2.2) (by fun_prop)
  have val₁ : A.retract (w 0 x.1 (t₀, (x.2, 0))) = core₀ t₀ x := by rw [w0, A.retract_e]
  have val₂ : A.retract (w 0 y.1 (t₀, (y.2, 0))) = core₀ t₀ y := by rw [w0, A.retract_e]
  have goal : ∀ᶠ p in 𝓝 ((0, (t₀, x, y)) : CubicParameter ι k A.N ×
      (ℝ × (ι × HandleSphere (k + 1)) × (ι × HandleSphere (k + 1)))),
      p.2.2.1 ≠ p.2.2.2 → A.retract (w p.1 p.2.2.1.1 (p.2.1, (p.2.2.1.2, 0))) =
        A.retract (w p.1 p.2.2.2.1 (p.2.1, (p.2.2.2.2, 0))) →
        p.2.1 ∈ Ioo (ε / 2) (1 - ε / 2) := by
    by_cases hxy : x = y
    · subst hxy
      exact (near t₀ x).mono fun p hp hne' e => absurd (hp e) hne'
    by_cases hc : core₀ t₀ x = core₀ t₀ y
    · have ht := hmid t₀ hd'.1 x y hxy hc
      have o : ∀ᶠ p in 𝓝 ((0, (t₀, x, y)) : CubicParameter ι k A.N ×
          (ℝ × (ι × HandleSphere (k + 1)) × (ι × HandleSphere (k + 1)))),
          p.2.1 ∈ Ioo (ε / 2) (1 - ε / 2) := by
        have c : Continuous fun p : CubicParameter ι k A.N ×
            (ℝ × (ι × HandleSphere (k + 1)) × (ι × HandleSphere (k + 1))) => p.2.1 := by fun_prop
        refine c.continuousAt.preimage_mem_nhds (x := (0, (t₀, x, y)))
          (isOpen_Ioo.mem_nhds ?_)
        change t₀ ∈ Ioo (ε / 2) (1 - ε / 2)
        exact ⟨lt_trans (by linarith) ht.1, lt_trans ht.2 (by linarith)⟩
      exact o.mono fun p hp _ _ => hp
    · have hne' : ∀ᶠ p in 𝓝 ((0, (t₀, x, y)) : CubicParameter ι k A.N ×
          (ℝ × (ι × HandleSphere (k + 1)) × (ι × HandleSphere (k + 1)))),
          A.retract (w p.1 p.2.2.1.1 (p.2.1, (p.2.2.1.2, 0))) ≠
            A.retract (w p.1 p.2.2.2.1 (p.2.1, (p.2.2.2.2, 0))) := by
        refine (h₁.prodMk h₂).preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds ?_)
        change A.retract (w 0 x.1 (t₀, (x.2, 0))) ≠ A.retract (w 0 y.1 (t₀, (y.2, 0)))
        rw [val₁, val₂]
        exact hc
      exact hne'.mono fun p hp _ e => absurd e hp
  rw [nhds_prod_eq] at goal ⊢
  exact goal

end Novikov.WallSurgery.Odd
