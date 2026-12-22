module

public import Novikov.SmoothStructure.Smooth
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

@[expose] public section

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff

namespace Novikov

theorem contDiffOn_of_rightInverse {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {g : F → E}
    {s : Set E} {t : Set F} (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t)
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContinuousOn g t) (hm : MapsTo g t s)
    (hr : ∀ y ∈ t, f (g y) = y)
    (hd : ∀ y ∈ t, ∃ L : E ≃L[ℝ] F, fderivWithin ℝ f s (g y) = (L : E →L[ℝ] F)) :
    ContDiffOn ℝ ∞ g t := by
  have key : ∀ y ∈ t, HasFDerivWithinAt g (fderivWithin ℝ f s (g y)).inverse t y := by
    intro y hy
    obtain ⟨L, hL⟩ := hd y hy
    rw [hL, ContinuousLinearMap.inverse_equiv]
    refine HasFDerivWithinAt.of_local_left_inverse (f := f) (s := t) (t := s) ?_ ?_ hy ?_
    · exact tendsto_nhdsWithin_iff.2 ⟨hg y hy, eventually_mem_nhdsWithin.mono hm⟩
    · rw [← hL]
      exact ((hf (g y) (hm hy)).differentiableWithinAt (by simp)).hasFDerivWithinAt
    · exact eventually_mem_nhdsWithin.mono hr
  have df : ContDiffOn ℝ ∞ (fderivWithin ℝ f s) s := hf.fderivWithin hs (by simp)
  refine contDiffOn_infty.2 fun n => ?_
  induction n with
  | zero => exact contDiffOn_zero.2 hg
  | succ n ih =>
    refine (contDiffOn_succ_iff_fderivWithin ht).2
      ⟨fun y hy => (key y hy).differentiableWithinAt, fun h => absurd h (WithTop.natCast_ne_top n), ?_⟩
    have inner : ContDiffOn ℝ n (fun y => fderivWithin ℝ f s (g y)) t :=
      (df.of_le (by exact_mod_cast le_top)).comp ih hm
    have outer : ContDiffOn ℝ n (fun y => (fderivWithin ℝ f s (g y)).inverse) t := by
      intro y hy
      obtain ⟨L, hL⟩ := hd y hy
      have : ContDiffAt ℝ n (ContinuousLinearMap.inverse : (E →L[ℝ] F) → F →L[ℝ] E)
          (fderivWithin ℝ f s (g y)) := by
        rw [hL]
        exact contDiffAt_map_inverse L
      exact this.comp_contDiffWithinAt y (inner y hy)
    exact outer.congr fun y hy => (key y hy).fderivWithin (ht y hy)

theorem contMDiffOn_of_rightInverse {E H H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E H'}
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    {f : M → N} {g : N → M} {s : Set M} {t : Set N} (hs : IsOpen s) (ht : IsOpen t)
    (hf : ContMDiffOn I J ∞ f s) (hg : ContinuousOn g t) (hm : MapsTo g t s)
    (hr : ∀ y ∈ t, f (g y) = y)
    (hd : ∀ y ∈ t, Injective (mfderiv I J f (g y)))
    (hsur : ∀ y ∈ t, Surjective (mfderiv I J f (g y))) :
    ContMDiffOn J I ∞ g t := by
  intro y₀ hy₀
  set x₀ := g y₀ with hx₀
  set a := extChartAt I x₀ with ha
  set b := extChartAt J y₀ with hb
  set t' : Set N := t ∩ b.source ∩ g ⁻¹' (s ∩ a.source) with ht'
  have ht'o : IsOpen t' := by
    have : IsOpen (t ∩ g ⁻¹' (s ∩ a.source)) :=
      hg.isOpen_inter_preimage ht (hs.inter (isOpen_extChartAt_source x₀))
    have e : t' = (t ∩ g ⁻¹' (s ∩ a.source)) ∩ b.source := by
      ext z
      simp only [ht', mem_inter_iff]
      tauto
    rw [e]
    exact this.inter (isOpen_extChartAt_source y₀)
  have hy₀' : y₀ ∈ t' :=
    ⟨⟨hy₀, mem_extChartAt_source y₀⟩, hm hy₀, mem_extChartAt_source x₀⟩
  set S : Set E := a.target ∩ a.symm ⁻¹' (s ∩ f ⁻¹' b.source) with hS
  set T : Set E := b.target ∩ b.symm ⁻¹' t' with hT
  have hfc : ContinuousOn f s := hf.continuousOn
  have hSu : UniqueDiffOn ℝ S := by
    have o : IsOpen (s ∩ f ⁻¹' b.source) :=
      hfc.isOpen_inter_preimage hs (isOpen_extChartAt_source y₀)
    obtain ⟨u, hu, e⟩ := continuousOn_iff'.1 (continuousOn_extChartAt_symm (I := I) x₀) _ o
    rw [hS, inter_comm, e]
    exact (uniqueDiffOn_extChartAt_target x₀).inter hu |> fun h => by rwa [inter_comm] at h
  have hTu : UniqueDiffOn ℝ T := by
    obtain ⟨u, hu, e⟩ := continuousOn_iff'.1 (continuousOn_extChartAt_symm (I := J) y₀) _ ht'o
    rw [hT, inter_comm, e]
    exact (uniqueDiffOn_extChartAt_target y₀).inter hu |> fun h => by rwa [inter_comm] at h
  set F : E → E := b ∘ f ∘ a.symm with hF
  set G : E → E := a ∘ g ∘ b.symm with hG
  have hFS : ContDiffOn ℝ ∞ F S := by
    have := (contMDiffOn_iff.1 hf).2 x₀ y₀
    exact this
  have hGc : ContinuousOn G T := by
    have c1 : ContinuousOn b.symm T :=
      (continuousOn_extChartAt_symm (I := J) y₀).mono inter_subset_left
    have c2 : ContinuousOn (g ∘ b.symm) T :=
      hg.comp c1 fun w hw => hw.2.1.1
    exact (continuousOn_extChartAt (I := I) x₀).comp c2 fun w hw => hw.2.2.2
  have hGm : MapsTo G T S := by
    intro w hw
    have hz := hw.2
    have gz : g (b.symm w) ∈ a.source := hz.2.2
    refine ⟨a.map_source gz, ?_⟩
    simp only [mem_preimage, hG, comp_apply, a.left_inv gz]
    exact ⟨hz.2.1, by rw [mem_preimage, hr _ hz.1.1]; exact hz.1.2⟩
  have hFG : ∀ w ∈ T, F (G w) = w := by
    intro w hw
    have gz : g (b.symm w) ∈ a.source := hw.2.2.2
    simp only [hF, hG, comp_apply, a.left_inv gz, hr _ hw.2.1.1]
    exact b.right_inv hw.1
  have hFd : ∀ w ∈ T, ∃ L : E ≃L[ℝ] E, fderivWithin ℝ F S (G w) = (L : E →L[ℝ] E) := by
    intro w hw
    set z := b.symm w with hz
    set x := g z with hx
    have hzt : z ∈ t := hw.2.1.1
    have hxa : x ∈ a.source := hw.2.2.2
    have hxs : x ∈ s := hw.2.2.1
    have hfx : f x = z := hr z hzt
    have hzb : f x ∈ b.source := hfx.symm ▸ hw.2.1.2
    have hGw : G w = a x := rfl
    have hsx : MDifferentiableAt I J f x :=
      (hf.contMDiffAt (hs.mem_nhds hxs)).mdifferentiableAt (by simp)
    have hxS : a x ∈ S := hGw ▸ hGm hw
    have d : fderivWithin ℝ F S (a x) =
        (mfderiv J 𝓘(ℝ, E) b (f x)).comp
          ((mfderiv I J f x).comp (mfderivWithin 𝓘(ℝ, E) I a.symm (range I) (a x))) := by
      have h1 : HasMFDerivWithinAt 𝓘(ℝ, E) I a.symm S (a x)
          (mfderivWithin 𝓘(ℝ, E) I a.symm (range I) (a x)) := by
        have := (mdifferentiableWithinAt_extChartAt_symm (I := I) (x := x₀) (z := a x)
          (a.map_source hxa)).hasMFDerivWithinAt
        refine this.mono fun v hv => ?_
        exact extChartAt_target_subset_range x₀ hv.1
      have h2 : HasMFDerivAt I J f (a.symm (a x)) (mfderiv I J f x) := by
        rw [a.left_inv hxa]
        exact hsx.hasMFDerivAt
      have h3 : HasMFDerivAt J 𝓘(ℝ, E) b (f (a.symm (a x))) (mfderiv J 𝓘(ℝ, E) b (f x)) := by
        rw [a.left_inv hxa]
        exact (mdifferentiableAt_extChartAt (I := J) (x := y₀)
          (by simpa only [hb, extChartAt_source] using hzb)).hasMFDerivAt
      have h := h3.comp_hasMFDerivWithinAt (a x) (h2.comp_hasMFDerivWithinAt (a x) h1)
      have e := h.mfderivWithin ((hSu _ hxS).uniqueMDiffWithinAt)
      rw [mfderivWithin_eq_fderivWithin] at e
      exact e
    have i1 : (mfderivWithin 𝓘(ℝ, E) I a.symm (range I) (a x)).IsInvertible :=
      isInvertible_mfderivWithin_extChartAt_symm (a.map_source hxa)
    have i3 : (mfderiv J 𝓘(ℝ, E) b (f x)).IsInvertible :=
      isInvertible_mfderiv_extChartAt (by simpa only [hb] using hzb)
    have i2 : (mfderiv I J f x).IsInvertible := by
      have key : ∀ A : E →L[ℝ] E, Injective A → Surjective A → A.IsInvertible := by
        intro A h1 h2
        exact ⟨(LinearEquiv.ofBijective (A : E →ₗ[ℝ] E) ⟨h1, h2⟩).toContinuousLinearEquivOfContinuous
          A.continuous, ContinuousLinearMap.ext fun v => rfl⟩
      exact key _ (hd z hzt) (hsur z hzt)
    obtain ⟨L, hL⟩ := i3.comp (i2.comp i1)
    exact ⟨L, by rw [hGw, d]; exact hL.symm⟩
  have hGT : ContDiffOn ℝ ∞ G T :=
    contDiffOn_of_rightInverse hSu hTu hFS hGc hGm hFG hFd
  have hat : ContMDiffOn J I ∞ g t' := by
    refine (contMDiffOn_iff_of_subset_source' (x := y₀) (y := x₀) (fun z hz => by simpa only [hb, extChartAt_source] using hz.1.2)
      (fun z hz => by simpa only [ha, extChartAt_source] using hz.2.2)).2 (hGT.mono ?_)
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨b.map_source hz.1.2, by rw [mem_preimage, b.left_inv hz.1.2]; exact hz⟩
  exact (hat.contMDiffAt (ht'o.mem_nhds hy₀')).contMDiffWithinAt

end Novikov
