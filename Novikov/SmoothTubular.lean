module

public import OAI.DifferentialTopology.ManifoldRetracts
public import OAI.DifferentialTopology.TangentSpaces
public import Novikov.SimplexCoordinates

@[expose] public section

noncomputable section

open Set Function Module Filter OAI.DifferentialTopology
open scoped ContDiff Topology Manifold

namespace Novikov

structure TubularEmbedding (M : Type) [TopologicalSpace M] (n N : ℕ)
    [ChartedSpace (Fin n → ℝ) M] where
  embed : M → Fin N → ℝ
  isEmbedding : Topology.IsEmbedding embed
  embed_mem : ∀ x, embed x ∈ openCoordinates N
  neighbourhood : Set (Fin N → ℝ)
  isOpen_neighbourhood : IsOpen neighbourhood
  embed_mem_neighbourhood : ∀ x, embed x ∈ neighbourhood
  retraction : (Fin N → ℝ) → (Fin N → ℝ)
  contDiffOn_retraction : ContDiffOn ℝ ∞ retraction neighbourhood
  retraction_mem : ∀ y, retraction y ∈ range embed
  retraction_embed : ∀ x, retraction (embed x) = embed x
  finrank_tangent : ∀ x,
    finrank ℝ (LinearMap.range (fderiv ℝ retraction (embed x)).toLinearMap) = n
  contMDiff_embed : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin N → ℝ) ∞ embed
  proj : (Fin N → ℝ) → M
  contMDiffOn_proj : ContMDiffOn 𝓘(ℝ, Fin N → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ proj neighbourhood
  embed_proj : ∀ y ∈ neighbourhood, embed (proj y) = retraction y

theorem exists_tubularEmbedding_forall (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [Nonempty M] {n : ℕ} [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M] :
    ∃ d : ℕ, ∀ N, d ≤ N → Nonempty (TubularEmbedding M n N) := by
  obtain ⟨g, hdim, hsm⟩ := exists_retract_of_manifold (I := 𝓘(ℝ, Fin n → ℝ)) (X := M)
  have hgerm (x : M) : InverseGerms (extChartAt 𝓘(ℝ, Fin n → ℝ) x)
      (extChartAt 𝓘(ℝ, Fin n → ℝ) x).symm x :=
    hsm x x (mem_extChartAt_source (I := 𝓘(ℝ, Fin n → ℝ)) x)
  have hembed : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Ambient M) ∞ (embed : M → Ambient M) := by
    intro x
    have h : ContDiffAt ℝ ∞ (ambientMap (extChartAt 𝓘(ℝ, Fin n → ℝ) x).symm)
        (extChartAt 𝓘(ℝ, Fin n → ℝ) x x) :=
      ((hgerm x).inverseSmoothAt.smoothAmbient).self_of_nhds
    rw [ambientMap_eq_comp] at h
    rw [contMDiffAt_iff]
    exact ⟨(SmoothRetract.isEmbedding (X := M)).continuous.continuousAt, h.contDiffWithinAt⟩
  let d := finrank ℝ (Ambient M)
  refine ⟨d, fun N hdN => ?_⟩
  let a : Ambient M ≃L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_fin_fun])
  let L : Ambient M →L[ℝ] (Fin N → ℝ) :=
    ((Function.ExtendByZero.linearMap ℝ ℝ (Fin.castLE hdN)).comp
      a.toLinearEquiv.toLinearMap).toContinuousLinearMap
  let R : (Fin N → ℝ) →L[ℝ] Ambient M :=
    (a.symm.toLinearEquiv.toLinearMap.comp
      (LinearMap.funLeft ℝ ℝ (Fin.castLE hdN))).toContinuousLinearMap
  have hRL (v : Ambient M) : R (L v) = v := by
    change a.symm (fun i => Function.extend (Fin.castLE hdN) (a v) 0 (Fin.castLE hdN i)) = v
    have h : (fun i => Function.extend (Fin.castLE hdN) (a v) 0 (Fin.castLE hdN i)) = a v :=
      funext fun i => (Fin.castLE_injective hdN).extend_apply _ _ i
    rw [h, a.symm_apply_apply]
  have hbound : ∃ C > 0, ∀ x : M, ‖L (embed x)‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_range
      (L.continuous.comp (SmoothRetract.isEmbedding (X := M)).continuous)).isBounded.exists_norm_le
    exact ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _),
      fun x => (hC _ ⟨x, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨C, hC, hCb⟩ := hbound
  let c : Fin N → ℝ := fun _ => 1 / (2 * (N + 1))
  let t : ℝ := 1 / (4 * (N + 1) * C)
  have ht : 0 < t := by positivity
  let e : M → Fin N → ℝ := fun x => c + t • L (embed x)
  let back : (Fin N → ℝ) → Ambient M := fun y => R (t⁻¹ • (y - c))
  have hback (x : M) : back (e x) = embed x := by
    change R (t⁻¹ • (c + t • L (embed x) - c)) = embed x
    rw [add_sub_cancel_left, inv_smul_smul₀ ht.ne', hRL]
  have hbackc : ContDiff ℝ ∞ back :=
    R.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul t⁻¹)
  let π : Ambient M → Ambient M := embed ∘ retract (X := M)
  let ρ : (Fin N → ℝ) → Fin N → ℝ := fun y => e (retract (X := M) (back y))
  have hρ : ρ = fun y => c + t • L (π (back y)) := rfl
  let W : Set (Ambient M) := interior {u | ContDiffAt ℝ ∞ π u}
  have hW (x : M) : embed x ∈ W :=
    mem_interior_iff_mem_nhds.mpr (SmoothRetract.smoothProjection x)
  have hρc : ContDiffOn ℝ ∞ ρ (back ⁻¹' W) := by
    intro y hy
    have h : ContDiffAt ℝ ∞ π (back y) := interior_subset (s := {u | ContDiffAt ℝ ∞ π u}) hy
    rw [hρ]
    exact (contDiffAt_const.add ((L.contDiff.contDiffAt.comp y
      (h.comp y hbackc.contDiffAt)).const_smul t)).contDiffWithinAt
  have hproj : ∀ u ∈ W, ContMDiffAt 𝓘(ℝ, Ambient M) 𝓘(ℝ, Fin n → ℝ) ∞
      (retract (X := M)) u := by
    intro u hu
    have hπ : ContDiffAt ℝ ∞ π u := interior_subset (s := {u | ContDiffAt ℝ ∞ π u}) hu
    have hc : ContinuousAt (retract (X := M)) u :=
      (SmoothRetract.isEmbedding (X := M)).tendsto_nhds_iff.mpr (by
        change Tendsto π (𝓝 u) (𝓝 (π u))
        exact hπ.continuousAt)
    have h : ContDiffAt ℝ ∞ (ambientMap (extChartAt 𝓘(ℝ, Fin n → ℝ) (retract (X := M) u)))
        (π u) :=
      ((hgerm (retract (X := M) u)).smoothAt.smoothAmbient).self_of_nhds
    rw [ambientMap_eq_comp] at h
    rw [contMDiffAt_iff]
    refine ⟨hc, ((h.comp u hπ).congr_of_eventuallyEq
      (Eventually.of_forall fun v => ?_)).contDiffWithinAt⟩
    change extChartAt 𝓘(ℝ, Fin n → ℝ) (retract (X := M) u) (retract (X := M) v) =
      extChartAt 𝓘(ℝ, Fin n → ℝ) (retract (X := M) u)
        (retract (X := M) (embed (retract (X := M) v)))
    rw [SmoothRetract.retract_embed]
  have hec : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin N → ℝ) ∞ e :=
    (contDiff_const.add (L.contDiff.const_smul t)).contMDiff.comp hembed
  refine ⟨
    { embed := e
      isEmbedding := ?_
      embed_mem := ?_
      neighbourhood := back ⁻¹' W
      isOpen_neighbourhood := isOpen_interior.preimage hbackc.continuous
      embed_mem_neighbourhood := fun x => by
        change back (e x) ∈ W
        rw [hback]
        exact hW x
      retraction := ρ
      contDiffOn_retraction := hρc
      retraction_mem := fun y => ⟨_, rfl⟩
      retraction_embed := fun x => by
        change e (retract (back (e x))) = e x
        rw [hback, SmoothRetract.retract_embed]
      finrank_tangent := ?_
      contMDiff_embed := hec
      proj := fun y => retract (X := M) (back y)
      contMDiffOn_proj := fun y hy =>
        ((hproj _ hy).comp y hbackc.contMDiff.contMDiffAt).contMDiffWithinAt
      embed_proj := fun _ _ => rfl }⟩
  · have hec : Continuous e :=
      continuous_const.add ((L.continuous.comp (SmoothRetract.isEmbedding (X := M)).continuous).const_smul t)
    refine (hec.isClosedEmbedding fun x y hxy => ?_).isEmbedding
    have h := congrArg back hxy
    rw [hback, hback] at h
    exact (SmoothRetract.isEmbedding (X := M)).injective h
  · intro x
    have hcoord (i : Fin N) : |t * L (embed x) i| ≤ 1 / (4 * (N + 1)) := by
      have h₁ : |L (embed x) i| ≤ C := by
        rw [← Real.norm_eq_abs]
        exact (norm_le_pi_norm _ i).trans (hCb x)
      rw [abs_mul, abs_of_pos ht]
      refine (mul_le_mul_of_nonneg_left h₁ ht.le).trans_eq ?_
      simp only [t]
      field_simp
    have hval (i : Fin N) : e x i = 1 / (2 * (N + 1)) + t * L (embed x) i := rfl
    have hhalf : (1 : ℝ) / (4 * (N + 1)) < 1 / (2 * (N + 1)) :=
      one_div_lt_one_div_of_lt (by positivity) (by
        have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        linarith)
    refine ⟨fun i => ?_, ?_⟩
    · have h := abs_le.mp (hcoord i)
      rw [hval]
      linarith [h.1]
    · have hle (i : Fin N) : e x i ≤ 3 / (4 * (N + 1)) := by
        have h := abs_le.mp (hcoord i)
        rw [hval]
        refine (add_le_add_right h.2 _).trans_eq ?_
        field_simp
        ring
      refine (Finset.sum_le_sum fun i _ => hle i).trans_lt ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc',
        div_lt_one (by positivity)]
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      linarith
  · intro x
    have hπ : HasFDerivAt π (tangentProjection x) (embed x) := by
      have h : ContDiffAt ℝ ∞ π (embed x) :=
        interior_subset (s := {u | ContDiffAt ℝ ∞ π u}) (hW x)
      have he : ambientMap (X := M) id = π := by
        rw [ambientMap_eq_comp]
        rfl
      change HasFDerivAt π (fderiv ℝ (ambientMap id) (embed x)) (embed x)
      rw [he]
      exact (h.differentiableAt (by simp)).hasFDerivAt
    have hb : HasFDerivAt back (t⁻¹ • R) (e x) := by
      have h : HasFDerivAt (fun y : Fin N → ℝ => t⁻¹ • (y - c))
          (t⁻¹ • ContinuousLinearMap.id ℝ (Fin N → ℝ)) (e x) :=
        ((hasFDerivAt_id _).sub_const c).const_smul t⁻¹
      exact (R.hasFDerivAt.comp (e x) h).congr_fderiv (by ext v; simp)
    have hd : HasFDerivAt ρ (L.comp ((tangentProjection x).comp R)) (e x) := by
      have h₁ : HasFDerivAt π (tangentProjection x) (back (e x)) := by rwa [hback]
      have h₂ := (((L.hasFDerivAt.comp (e x) (h₁.comp (e x) hb)).const_smul t).const_add c)
      rw [hρ]
      refine h₂.congr_fderiv ?_
      ext v
      simp [smul_smul, mul_inv_cancel₀ ht.ne']
    rw [hd.fderiv]
    have hrange : LinearMap.range (L.comp ((tangentProjection x).comp R)).toLinearMap =
        (tangentSpace x).map L.toLinearMap := by
      apply le_antisymm
      · rintro _ ⟨v, rfl⟩
        exact ⟨_, ⟨R v, rfl⟩, rfl⟩
      · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
        exact ⟨L u, by
          change L (tangentProjection x (R (L u))) = L (tangentProjection x u)
          rw [hRL]⟩
    have hLi : Injective L.toLinearMap := LeftInverse.injective (g := R) hRL
    rw [hrange, ← (Submodule.equivMapOfInjective _ hLi (tangentSpace x)).finrank_eq]
    exact (hdim x).trans (finrank_fin_fun ℝ)

theorem exists_tubularEmbedding (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [Nonempty M] {n : ℕ} [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M] (N₀ : ℕ) :
    ∃ N, N₀ ≤ N ∧ Nonempty (TubularEmbedding M n N) := by
  obtain ⟨d, h⟩ := exists_tubularEmbedding_forall M (n := n)
  exact ⟨max d N₀, le_max_right _ _, h _ (le_max_left _ _)⟩

end Novikov
