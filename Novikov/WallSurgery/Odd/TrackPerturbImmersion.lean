module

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

omit [IsManifold 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ Ω] in
theorem eventually_perturbation_immersion
    (A : SmoothCobordism.Whitney.Ambient V Ω) (G : ι → ℝ × (S × F₁) → Ω)
    (c : ℝ × (S × F₁) → ℝ)
    (hG : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, V) ∞ (G i))
    (hc : ContMDiff (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, ℝ) ∞ c)
    (hGi : ∀ (i : ι) (t : ℝ) (p : S × F₁),
      Injective (mfderiv (tubeModel (k + 1) k) 𝓘(ℝ, V) (fun p => G i (t, p)) p))
    (W : Set (EuclideanSpace ℝ (Fin A.N))) (hWo : IsOpen W) (hAW : ∀ y, A.e y ∈ W)
    (hret : ∀ z ∈ W, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) 𝓘(ℝ, V) ∞ A.retract z) :
    ∀ᶠ θ in 𝓝 (0 : CubicParameter ι k A.N), ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ p ∈ (univ : Set S) ×ˢ closedBall (0 : F₁) 1,
        perturbation A G c θ i (t, p) ∈ W ∧ Injective (mfderiv (tubeModel (k + 1) k)
          𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))
          (fun p => A.e (A.retract (perturbation A G c θ i (t, p)))) p) := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let w (θ : CubicParameter ι k A.N) (i : ι) (q : ℝ × (S × F₁)) := perturbation A G c θ i q
  have hw := contMDiff_perturbation A G c hG hc
  have w0 (i q) : w 0 i q = A.e (G i q) := perturbation_zero A G c i q
  refine eventually_all.2 fun i => ?_
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ ((univ : Set (HandleSphere (k + 1))) ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) :=
    isCompact_Icc.prod (isCompact_univ.prod (isCompact_closedBall _ _))
  have key : ∀ᶠ θ in 𝓝 (0 : CubicParameter ι k A.N), ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ
      ((univ : Set (HandleSphere (k + 1))) ×ˢ
        closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1),
      w θ i y ∈ W ∧ Injective (mfderiv (tubeModel (k + 1) k)
        𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) (fun p => A.e (A.retract (w θ i (y.1, p)))) y.2) := by
    refine hK.eventually_forall_of_forall_eventually fun y₀ _ => ?_
    obtain ⟨t₀, p₀⟩ := y₀
    let φ := extChartAt (tubeModel (k + 1) k) p₀
    let F : (CubicParameter ι k A.N × ℝ) × (EuclideanSpace ℝ (Fin (k + 1 - 1)) × EuclideanSpace
        ℝ (Fin (k + 1))) →
        EuclideanSpace ℝ (Fin A.N) := fun y => A.e (A.retract (w y.1.1 i (y.1.2, φ.symm y.2)))
    let Dm : Set ((CubicParameter ι k A.N × ℝ) ×
        (EuclideanSpace ℝ (Fin (k + 1 - 1)) × EuclideanSpace ℝ (Fin (k + 1)))) :=
      (univ ×ˢ φ.target) ∩ (fun y => w y.1.1 i (y.1.2, φ.symm y.2)) ⁻¹' W
    have hpair : ContMDiffOn (𝓘(ℝ, CubicParameter ι k A.N × ℝ).prod
          𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1 - 1)) × EuclideanSpace ℝ (Fin (k + 1))))
        (𝓘(ℝ, CubicParameter ι k A.N).prod (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k))) ∞
        (fun y : (CubicParameter ι k A.N × ℝ) ×
            (EuclideanSpace ℝ (Fin (k + 1 - 1)) × EuclideanSpace ℝ (Fin (k + 1))) =>
          (y.1.1, (y.1.2, φ.symm y.2))) (univ ×ˢ φ.target) := by
      have c₁ : ContMDiff (𝓘(ℝ, CubicParameter ι k A.N × ℝ).prod
          𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1 - 1)) × EuclideanSpace ℝ (Fin (k + 1))))
          𝓘(ℝ, CubicParameter ι k A.N) ∞ (fun y : (CubicParameter ι k A.N × ℝ) ×
            (EuclideanSpace ℝ (Fin (k + 1 - 1)) × EuclideanSpace ℝ (Fin (k + 1))) => y.1.1) :=
        contDiff_fst.contMDiff.comp contMDiff_fst
      have c₂ : ContMDiff (𝓘(ℝ, CubicParameter ι k A.N × ℝ).prod
          𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1 - 1)) × EuclideanSpace ℝ (Fin (k + 1))))
          𝓘(ℝ, ℝ) ∞ (fun y : (CubicParameter ι k A.N × ℝ) ×
            (EuclideanSpace ℝ (Fin (k + 1 - 1)) × EuclideanSpace ℝ (Fin (k + 1))) => y.1.2) :=
        contDiff_snd.contMDiff.comp contMDiff_fst
      exact c₁.contMDiffOn.prodMk (c₂.contMDiffOn.prodMk ((contMDiffOn_extChartAt_symm p₀).comp
        contMDiff_snd.contMDiffOn fun y (hy : y ∈ (univ : Set (CubicParameter ι k A.N × ℝ)) ×ˢ
            φ.target) => hy.2))
    have hDo : IsOpen Dm :=
      ((hw i).continuous.comp_continuousOn hpair.continuousOn).isOpen_inter_preimage
        (isOpen_univ.prod (isOpen_extChartAt_target p₀)) hWo
    have hF : ContDiffOn ℝ ∞ F Dm := by
      rw [← contMDiffOn_iff_contDiffOn, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      intro y hy
      have h₁ := (hpair y hy.1).contMDiffAt
        ((isOpen_univ.prod (isOpen_extChartAt_target p₀)).mem_nhds hy.1)
      have h₂ := ((hw i) (y.1.1, (y.1.2, φ.symm y.2))).comp y h₁
      exact (A.contMDiff.contMDiffAt.comp y ((hret _ (hy.2)).comp y h₂)).contMDiffWithinAt
    let dF := fun y => (fderiv ℝ F y).comp (ContinuousLinearMap.inr ℝ (CubicParameter ι k A.N × ℝ)
      (EuclideanSpace ℝ (Fin (k + 1 - 1)) × EuclideanSpace ℝ (Fin (k + 1))))
    have hdF : ContinuousOn dF Dm :=
      (hF.continuousOn_fderiv_of_isOpen hDo (by simp)).clm_comp continuousOn_const
    have hsl (y) (hy : y ∈ Dm) : HasFDerivAt (fun z => F (y.1, z)) (dF y) y.2 := by
      have h₁ : HasFDerivAt F (fderiv ℝ F y) y :=
        ((hF.contDiffAt (hDo.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
      exact h₁.comp y.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) y.1 y.2)
    have h00 : (((0 : CubicParameter ι k A.N), t₀), φ p₀) ∈ Dm := by
      refine ⟨⟨mem_univ _, mem_extChartAt_target p₀⟩, ?_⟩
      change w 0 i (t₀, φ.symm (φ p₀)) ∈ W
      rw [w0]
      exact hAW _
    have hinj0 : Injective (dF (((0 : CubicParameter ι k A.N), t₀), φ p₀)) := by
      rw [← (hsl _ h00).fderiv]
      have e : (fun z => F (((0 : CubicParameter ι k A.N), t₀), z)) =
          (A.e ∘ fun p => G i (t₀, p)) ∘ φ.symm := funext fun z => by
        change A.e (A.retract (w 0 i (t₀, φ.symm z))) = _
        rw [w0, A.retract_e]
        rfl
      have hAg : ContMDiff (tubeModel (k + 1) k) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞
          (A.e ∘ fun p => G i (t₀, p)) :=
        A.contMDiff.comp ((hG i).comp (contMDiff_const.prodMk contMDiff_id))
      have hm : mfderiv (tubeModel (k + 1) k) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))
          (A.e ∘ fun p => G i (t₀, p)) p₀ =
          fderiv ℝ ((A.e ∘ fun p => G i (t₀, p)) ∘ φ.symm) (φ p₀) := by
        rw [((hAg p₀).mdifferentiableAt hne).mfderiv, (tubeModel (k + 1) k).range_eq_univ,
          fderivWithin_univ]
        rfl
      change Injective (fderiv ℝ (fun z => F (((0 : CubicParameter ι k A.N), t₀), z)) (φ p₀))
      rw [e]
      have h₁ : Injective (mfderiv (tubeModel (k + 1) k)
          𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) (A.e ∘ fun p => G i (t₀, p)) p₀) := by
        have hGm : MDifferentiableAt (tubeModel (k + 1) k) 𝓘(ℝ, Fin (2 * k + 1) → ℝ)
            (fun p => G i (t₀, p)) p₀ :=
          ((hG i).comp (contMDiff_const.prodMk contMDiff_id) p₀).mdifferentiableAt hne
        rw [mfderiv_comp p₀ (A.contMDiff.mdifferentiableAt hne) hGm]
        refine (A.injective_mfderiv _).comp ?_
        exact hGi i t₀ p₀
      rw [hm] at h₁
      exact h₁
    have hev : ∀ᶠ y in 𝓝 (((0 : CubicParameter ι k A.N), t₀), φ p₀), y ∈ Dm ∧ Injective (dF y)
        := by
      refine Filter.Eventually.and (hDo.mem_nhds h00) ?_
      exact (hdF.continuousAt (hDo.mem_nhds h00)).preimage_mem_nhds
        (ContinuousLinearMap.isOpen_injective.mem_nhds hinj0)
    have hlim : Tendsto (fun y : CubicParameter ι k A.N × (ℝ × (HandleSphere (k + 1) ×
        EuclideanSpace ℝ (Fin (k + 1)))) => ((y.1, y.2.1), φ y.2.2)) (𝓝 (0, (t₀, p₀)))
        (𝓝 (((0 : CubicParameter ι k A.N), t₀), φ p₀)) := by
      refine (continuousAt_fst.prodMk (continuous_fst.comp continuous_snd).continuousAt
        ).prodMk_nhds ?_
      exact ContinuousAt.comp (g := φ) (f := fun y : CubicParameter ι k A.N × (ℝ × (HandleSphere
          (k + 1) ×
        EuclideanSpace ℝ (Fin (k + 1)))) => y.2.2) (x := ((0 : CubicParameter ι k A.N), (t₀, p₀)))
        (continuousAt_extChartAt p₀) (by fun_prop)
    have hsrc : ∀ᶠ y in 𝓝 ((0 : CubicParameter ι k A.N), (t₀, p₀)), y.2.2 ∈ φ.source := by
      have c : ContinuousAt (fun y : CubicParameter ι k A.N × (ℝ × (HandleSphere (k + 1) ×
          EuclideanSpace ℝ (Fin (k + 1)))) => y.2.2) (0, (t₀, p₀)) := by fun_prop
      exact c.preimage_mem_nhds (extChartAt_source_mem_nhds p₀)
    filter_upwards [hlim.eventually hev, hsrc] with y hy hs
    obtain ⟨θ, t, p⟩ := y
    have hq : w θ i (t, p) ∈ W := by
      have h : w θ i (t, φ.symm (φ p)) ∈ W := hy.1.2
      rwa [φ.left_inv hs] at h
    refine ⟨hq, ?_⟩
    have hFz : DifferentiableAt ℝ (fun z => F ((θ, t), z)) (φ p) :=
      (hsl _ hy.1).differentiableAt
    have hs' : p ∈ (chartAt (ModelProd (EuclideanSpace ℝ (Fin (k + 1 - 1)))
        (EuclideanSpace ℝ (Fin (k + 1)))) p₀).source := by
      rwa [← extChartAt_source (tubeModel (k + 1) k)]
    have e : (fun p => A.e (A.retract (w θ i (t, p)))) =ᶠ[𝓝 p]
        (fun z => F ((θ, t), z)) ∘ φ := by
      filter_upwards [(isOpen_extChartAt_source p₀).mem_nhds hs] with p' hp'
      change _ = A.e (A.retract (w θ i (t, φ.symm (φ p'))))
      rw [φ.left_inv hp']
    change Injective (mfderiv (tubeModel (k + 1) k) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))
      (fun p => A.e (A.retract (w θ i (t, p)))) p)
    rw [e.mfderiv_eq, mfderiv_comp p hFz.mdifferentiableAt
      (mdifferentiableAt_extChartAt hs'), mfderiv_eq_fderiv, (hsl _ hy.1).fderiv]
    exact hy.2.comp (isInvertible_mfderiv_extChartAt hs).bijective.injective
  filter_upwards [key] with θ hθ t ht p hp
  exact hθ (t, p) ⟨ht, hp⟩

omit [IsManifold 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ Ω] in
theorem injective_mfderiv_retract_perturbation
    (A : SmoothCobordism.Whitney.Ambient V Ω) (G : ι → ℝ × (S × F₁) → Ω)
    (c : ℝ × (S × F₁) → ℝ)
    (hGi : ∀ (i : ι) (t : ℝ) (p : S × F₁),
      Injective (mfderiv (tubeModel (k + 1) k) 𝓘(ℝ, V) (fun p => G i (t, p)) p))
    (hoff : ∀ q : ℝ × (S × F₁), q.1 ∉ Icc (0 : ℝ) 1 ∨ 1 ≤ ‖q.2.2‖ → c q = 0)
    (θ : CubicParameter ι k A.N)
    (hK : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, V) ∞
      fun q => A.retract (perturbation A G c θ i q))
    (hgood : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ (univ : Set S) ×ˢ closedBall (0 : F₁) 1,
      Injective (mfderiv (tubeModel (k + 1) k) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))
        (fun p => A.e (A.retract (perturbation A G c θ i (t, p)))) p))
    (i : ι) (t : ℝ) (pt : S × F₁) :
    Injective (mfderiv (tubeModel (k + 1) k) 𝓘(ℝ, V)
      (fun p => A.retract (perturbation A G c θ i (t, p))) pt) := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  by_cases h : t ∈ Icc (0 : ℝ) 1 ∧ ‖pt.2‖ ≤ 1
  · have hi := hgood i t h.1 pt ⟨mem_univ _, mem_closedBall_zero_iff.2 h.2⟩
    have hm : MDifferentiableAt (tubeModel (k + 1) k) 𝓘(ℝ, V)
        (fun p => A.retract (perturbation A G c θ i (t, p))) pt :=
      ((hK i).comp (contMDiff_const.prodMk contMDiff_id) pt).mdifferentiableAt hne
    have d := mfderiv_comp pt (A.contMDiff.mdifferentiableAt hne) hm
    intro a b hab
    refine hi ?_
    exact (DFunLike.congr_fun d a).trans ((congrArg _ hab).trans (DFunLike.congr_fun d b).symm)
  · have KG (p : S × F₁) (h : c (t, p) = 0) :
        A.retract (perturbation A G c θ i (t, p)) = G i (t, p) := by
      rw [perturbation_of_eq_zero A G c θ i _ h, A.retract_e]
    have e : (fun p => A.retract (perturbation A G c θ i (t, p))) =ᶠ[𝓝 pt]
        fun p => G i (t, p) := by
      by_cases h₁ : t ∈ Icc (0 : ℝ) 1
      · have h₂ : 1 < ‖pt.2‖ := not_le.1 fun hle => h ⟨h₁, hle⟩
        have o : ∀ᶠ p in 𝓝 pt, 1 < ‖p.2‖ :=
          (isOpen_lt continuous_const continuous_snd.norm).mem_nhds h₂
        exact o.mono fun p hp => KG p (hoff (t, p) (Or.inr hp.le))
      · exact Eventually.of_forall fun p => KG p (hoff (t, p) (Or.inl h₁))
    rw [e.mfderiv_eq]
    exact hGi i t pt

end Novikov.WallSurgery.Odd
