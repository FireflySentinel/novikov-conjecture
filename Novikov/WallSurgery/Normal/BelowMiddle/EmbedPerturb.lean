module

public import Novikov.HomotopySphere.OddSurgery.Representation.Embedding

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module OAI OAI.DifferentialTopology
open OAI.GeometricTopology.SmoothEmbedding
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Normal

open SmoothCobordism (CompactManifold SurgeryTube HandleSphere)
open SmoothCobordism.Slide (ManifoldInterior)
open HomotopySphere.OddSurgery.Representation (fibreScale fibreScale_zero contDiff_fibreScale
  norm_fibreScale_lt fibreScale_injective isLocalDiffeomorph_fibreScale
  isLocalDiffeomorphAt_prodMap_id)
open HomotopySphere

universe u

theorem eventually_injective_mfderiv_perturbation {q m n : ℕ} {Ω : Type u} [TopologicalSpace Ω] [ChartedSpace (Fin n → ℝ) Ω]
    [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ Ω]
    (A : SmoothCobordism.Whitney.Ambient (Fin n → ℝ) Ω)
    (g' : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → Ω)
    (hg's : ContMDiff (tubeModel q m) 𝓘(ℝ, Fin n → ℝ) ∞ g')
    (hg'd : ∀ p, Injective (mfderiv (tubeModel q m) 𝓘(ℝ, Fin n → ℝ) g' p))
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (w : P × (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) → EuclideanSpace ℝ (Fin A.N))
    (hw : ContMDiff (𝓘(ℝ, P).prod (tubeModel q m)) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞ w)
    (hw0 : ∀ p, w (0, p) = A.e (g' p))
    (hwout : ∀ s p, 1 < ‖p.2‖ → w (s, p) = A.e (g' p)) :
    ∀ᶠ s in 𝓝 (0 : P), ∀ p, (∀ᶠ z in 𝓝 (w (s, p)),
        ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) 𝓘(ℝ, Fin n → ℝ) ∞ A.retract z) ∧
      Injective (mfderiv (tubeModel q m) 𝓘(ℝ, Fin n → ℝ) (fun p => A.retract (w (s, p))) p) := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hAg : ContMDiff (tubeModel q m) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞ (A.e ∘ g') :=
    A.contMDiff.comp hg's
  let O : Set (EuclideanSpace ℝ (Fin A.N)) := {z | ∀ᶠ z' in 𝓝 z,
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) 𝓘(ℝ, Fin n → ℝ) ∞ A.retract z'}
  have hO : IsOpen O := isOpen_setOfPred_eventually_nhds
  have hAO (y : Ω) : A.e y ∈ O := A.contMDiffAt_retract y
  let G : P × (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) → Ω := fun y₀ =>
    A.retract (w y₀)
  have hG (y₀) (hq : w y₀ ∈ O) : ContMDiffAt (𝓘(ℝ, P).prod (tubeModel _ _))
      𝓘(ℝ, Fin n → ℝ) ∞ G y₀ := (Filter.Eventually.self_of_nhds hq).comp y₀ (hw y₀)
  change ∀ᶠ s in 𝓝 (0 : P), ∀ p, w (s, p) ∈ O ∧
    Injective (mfderiv (tubeModel q m) 𝓘(ℝ, Fin n → ℝ) (fun p => G (s, p)) p)
  have hK : IsCompact ((univ : Set (HandleSphere q)) ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    isCompact_univ.prod (isCompact_closedBall _ _)
  have hcpt : ∀ᶠ s in 𝓝 (0 : P), ∀ p ∈ (univ : Set (HandleSphere q)) ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, w (s, p) ∈ O ∧
        Injective (mfderiv (tubeModel q m) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))
          (fun p => A.e (G (s, p))) p) := by
    refine hK.eventually_forall_of_forall_eventually fun p₀ _ => ?_
    let φ := extChartAt (tubeModel q m) p₀
    let F : P × (EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) →
        EuclideanSpace ℝ (Fin A.N) := fun y₀ => A.e (G (y₀.1, φ.symm y₀.2))
    let D : Set (P × (EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1)))) :=
      (univ ×ˢ φ.target) ∩ (fun y₀ => w (y₀.1, φ.symm y₀.2)) ⁻¹' O
    have hpair : ContMDiffOn (𝓘(ℝ, P).prod
          𝓘(ℝ, EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))))
        (𝓘(ℝ, P).prod (tubeModel q m)) ∞ (fun y₀ => (y₀.1, φ.symm y₀.2))
        (univ ×ˢ φ.target) :=
      contMDiff_fst.contMDiffOn.prodMk ((contMDiffOn_extChartAt_symm p₀).comp
        contMDiff_snd.contMDiffOn fun y₀ (hq : y₀ ∈ (univ : Set P) ×ˢ φ.target) => hq.2)
    have hDo : IsOpen D :=
      (hw.continuous.comp_continuousOn hpair.continuousOn).isOpen_inter_preimage
        (isOpen_univ.prod (isOpen_extChartAt_target p₀)) hO
    have hF : ContDiffOn ℝ ∞ F D := by
      rw [← contMDiffOn_iff_contDiffOn, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      intro y₀ hq
      have h₁ := (hpair y₀ hq.1).contMDiffAt
        ((isOpen_univ.prod (isOpen_extChartAt_target p₀)).mem_nhds hq.1)
      exact (A.contMDiff.contMDiffAt.comp y₀ ((hG _ hq.2).comp y₀ h₁)).contMDiffWithinAt
    let dF := fun y₀ => (fderiv ℝ F y₀).comp (ContinuousLinearMap.inr ℝ P
      (EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))))
    have hdF : ContinuousOn dF D :=
      (hF.continuousOn_fderiv_of_isOpen hDo (by simp)).clm_comp continuousOn_const
    have hslice (y₀) (hq : y₀ ∈ D) : HasFDerivAt (fun z => F (y₀.1, z)) (dF y₀) y₀.2 := by
      have h₁ : HasFDerivAt F (fderiv ℝ F y₀) y₀ :=
        ((hF.contDiffAt (hDo.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
      exact h₁.comp y₀.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) y₀.1 y₀.2)
    have hpart (y₀) (hq : y₀ ∈ D) : fderiv ℝ (fun z => F (y₀.1, z)) y₀.2 = dF y₀ :=
      (hslice y₀ hq).fderiv
    have h0 : ((0 : P), φ p₀) ∈ D := by
      refine ⟨⟨mem_univ _, mem_extChartAt_target p₀⟩, ?_⟩
      change w (0, φ.symm (φ p₀)) ∈ O
      rw [extChartAt_to_inv, hw0]
      exact hAO _
    have hinj0 : Injective (dF (0, φ p₀)) := by
      rw [← hpart _ h0]
      have e : (fun z => F (0, z)) = (A.e ∘ g') ∘ φ.symm := funext fun z => by
        change A.e (A.retract (w (0, φ.symm z))) = _
        rw [hw0, A.retract_e]
        rfl
      have hm : mfderiv (tubeModel q m) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) (A.e ∘ g') p₀ =
          fderiv ℝ ((A.e ∘ g') ∘ φ.symm) (φ p₀) := by
        rw [((hAg p₀).mdifferentiableAt hne).mfderiv,
          (tubeModel q m).range_eq_univ, fderivWithin_univ]
        rfl
      change Injective (fderiv ℝ (fun z => F (0, z)) (φ p₀))
      rw [e]
      have h₁ : Injective (mfderiv (tubeModel q m)
          𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) (A.e ∘ g') p₀) := by
        rw [mfderiv_comp p₀ (A.contMDiff.mdifferentiableAt hne) ((hg's p₀).mdifferentiableAt hne)]
        exact (A.injective_mfderiv _).comp (hg'd p₀)
      rw [hm] at h₁
      exact h₁
    have hev : ∀ᶠ y₀ in 𝓝 ((0 : P), φ p₀), y₀ ∈ D ∧ Injective (dF y₀) := by
      refine Filter.Eventually.and (hDo.mem_nhds h0) ?_
      exact (hdF.continuousAt (hDo.mem_nhds h0)).preimage_mem_nhds
        (ContinuousLinearMap.isOpen_injective.mem_nhds hinj0)
    have hlim : Tendsto (fun y₀ : P × (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) =>
        (y₀.1, φ y₀.2)) (𝓝 (0, p₀)) (𝓝 (0, φ p₀)) :=
      continuousAt_fst.prodMk (ContinuousAt.comp (g := φ) (f := Prod.snd)
        (x := ((0 : P), p₀)) (continuousAt_extChartAt p₀) continuousAt_snd)
    have hsrc : ∀ᶠ y₀ in 𝓝 ((0 : P), p₀), y₀.2 ∈ φ.source :=
      continuousAt_snd.preimage_mem_nhds (extChartAt_source_mem_nhds p₀)
    filter_upwards [hlim.eventually hev, hsrc] with y₀ hq hs
    have hqO : w (y₀.1, y₀.2) ∈ O := by
      have h : w (y₀.1, φ.symm (φ y₀.2)) ∈ O := hq.1.2
      rwa [φ.left_inv hs] at h
    refine ⟨hqO, ?_⟩
    have hFz : DifferentiableAt ℝ (fun z => F (y₀.1, z)) (φ y₀.2) :=
      (hslice _ hq.1).differentiableAt
    have hs' : y₀.2 ∈ (chartAt (ModelProd (EuclideanSpace ℝ (Fin (q - 1)))
        (EuclideanSpace ℝ (Fin (m + 1)))) p₀).source := by
      rwa [← extChartAt_source (tubeModel q m)]
    have e : (fun p => A.e (G (y₀.1, p))) =ᶠ[𝓝 y₀.2] (fun z => F (y₀.1, z)) ∘ φ := by
      filter_upwards [(isOpen_extChartAt_source p₀).mem_nhds hs] with p hp
      change _ = A.e (G (y₀.1, φ.symm (φ p)))
      rw [φ.left_inv hp]
    rw [e.mfderiv_eq, mfderiv_comp y₀.2 hFz.mdifferentiableAt
      (mdifferentiableAt_extChartAt hs'), mfderiv_eq_fderiv, hpart _ hq.1]
    exact hq.2.comp (isInvertible_mfderiv_extChartAt hs).bijective.injective
  filter_upwards [hcpt] with s hs p
  by_cases hp : p.2 ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1
  · obtain ⟨h₁, h₂⟩ := hs p ⟨mem_univ _, hp⟩
    refine ⟨h₁, ?_⟩
    have hGs : MDifferentiableAt (tubeModel q m) 𝓘(ℝ, Fin n → ℝ)
        (fun p => G (s, p)) p :=
      (((hG _ h₁).comp p (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt hne :)
    have e := mfderiv_comp p (A.contMDiff.mdifferentiableAt hne) hGs
    intro a b hab
    refine h₂ ?_
    exact (DFunLike.congr_fun e a).trans ((congrArg _ hab).trans (DFunLike.congr_fun e b).symm)
  · have h1 : 1 < ‖p.2‖ := by
      rwa [mem_closedBall_zero_iff, not_le] at hp
    have hoff : ∀ᶠ p' in 𝓝 p, 1 < ‖p'.2‖ :=
      (isOpen_lt continuous_const continuous_snd.norm).mem_nhds h1
    refine ⟨by
      rw [hwout s p hoff.self_of_nhds]
      exact hAO _, ?_⟩
    have e : (fun p => G (s, p)) =ᶠ[𝓝 p] g' := hoff.mono fun p' hp' => by
      change A.retract (w (s, p')) = _
      rw [hwout s p' hp', A.retract_e]
    rw [e.mfderiv_eq]
    exact hg'd p

end Novikov.WallSurgery.Normal
