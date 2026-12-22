module

public import Novikov.TopologicalBordism.LocalDegree
public import Novikov.Microbundle.Kister
public import OAI.GeometricTopology.InvarianceOfDomain.Embeddings

@[expose] public section

noncomputable section

open Set Function Topology Filter Metric

namespace Novikov

variable {n : ℕ}

structure IsEmbeddingGerm (f : (Fin n → ℝ) → (Fin n → ℝ)) : Prop where
  zero : f 0 = 0
  exists_ball : ∃ r : ℝ, 0 < r ∧ ContinuousOn f (closedBall 0 r) ∧ InjOn f (closedBall 0 r)

namespace IsEmbeddingGerm

variable {f g : (Fin n → ℝ) → (Fin n → ℝ)}

theorem of_injective (hc : Continuous f) (hi : Injective f) (h0 : f 0 = 0) : IsEmbeddingGerm f :=
  ⟨h0, 1, one_pos, hc.continuousOn, hi.injOn⟩

theorem isPunctureGermOn {r : ℝ} (hr : 0 < r) (hc : ContinuousOn f (closedBall 0 r))
    (hi : InjOn f (closedBall 0 r)) (h0 : f 0 = 0) : IsPunctureGermOn f r := by
  refine ⟨hr, hc, fun v hv => ?_⟩
  have hv' : v ∈ closedBall (0 : Fin n → ℝ) r := by rwa [mem_closedBall, dist_zero_right]
  refine ⟨fun h => hi hv' (mem_closedBall_self hr.le) (h.trans h0.symm), fun h => ?_⟩
  rw [h, h0]

theorem isPunctureGerm (hf : IsEmbeddingGerm f) : IsPunctureGerm f := by
  obtain ⟨r, hr, hc, hi⟩ := hf.exists_ball
  exact ⟨r, isPunctureGermOn hr hc hi hf.zero⟩

theorem continuousAt (hf : IsEmbeddingGerm f) : ContinuousAt f 0 := by
  obtain ⟨r, hr, hc, -⟩ := hf.exists_ball
  exact hc.continuousAt (closedBall_mem_nhds _ hr)

theorem comp (hg : IsEmbeddingGerm g) (hf : IsEmbeddingGerm f) : IsEmbeddingGerm (g ∘ f) := by
  refine ⟨by rw [comp_apply, hf.zero, hg.zero], ?_⟩
  obtain ⟨r, hr, hc, hi⟩ := hf.exists_ball
  obtain ⟨s, hs, hc', hi'⟩ := hg.exists_ball
  have h : f ⁻¹' closedBall 0 s ∈ 𝓝 0 :=
    hf.continuousAt (hf.zero.symm ▸ closedBall_mem_nhds _ hs)
  obtain ⟨δ, hδ, hsub⟩ := nhds_basis_closedBall.mem_iff.mp h
  have h1 : closedBall (0 : Fin n → ℝ) (min r δ) ⊆ closedBall 0 r :=
    closedBall_subset_closedBall (min_le_left _ _)
  have h2 : MapsTo f (closedBall (0 : Fin n → ℝ) (min r δ)) (closedBall 0 s) := fun v hv =>
    hsub (closedBall_subset_closedBall (min_le_right _ _) hv)
  exact ⟨min r δ, lt_min hr hδ, hc'.comp (hc.mono h1) h2, hi'.comp (hi.mono h1) h2⟩

theorem degree_comp (hg : IsEmbeddingGerm g) (hf : IsEmbeddingGerm f) :
    germDegree (g ∘ f) = germDegree g * germDegree f := by
  obtain ⟨r, hr⟩ := hf.isPunctureGerm
  obtain ⟨s, hs⟩ := hg.isPunctureGerm
  rw [germDegree_eq_localDegree_germMap hr, germDegree_eq_localDegree_germMap hs,
    ← localDegree_comp _ _ (punctureMap_germMap hs) (punctureMap_germMap hr)]
  refine germDegree_eq_localDegree _ _ ?_ (hg.comp hf).isPunctureGerm
  have h1 : ∀ᶠ v in 𝓝 (0 : Fin n → ℝ), ‖v‖ ≤ r := by
    filter_upwards [closedBall_mem_nhds (0 : Fin n → ℝ) hr.pos] with v hv
    rwa [mem_closedBall, dist_zero_right] at hv
  have h2 : ∀ᶠ v in 𝓝 (0 : Fin n → ℝ), ‖f v‖ ≤ s := by
    filter_upwards [hf.continuousAt (hf.zero.symm ▸ closedBall_mem_nhds _ hs.pos :
      closedBall (0 : Fin n → ℝ) s ∈ 𝓝 (f 0))] with v hv
    rwa [mem_preimage, mem_closedBall, dist_zero_right] at hv
  filter_upwards [h1, h2] with v hv1 hv2
  change g (f v) = germMap hs (germMap hr v)
  rw [germMap_apply_of_le hr hv1, germMap_apply_of_le hs hv2]

theorem exists_openPartialHomeomorph (hf : IsEmbeddingGerm f) :
    ∃ e : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ), 0 ∈ e.source ∧ (e : _ → _) = f := by
  obtain ⟨r, hr, hc, hi⟩ := hf.exists_ball
  have hsub : ball (0 : Fin n → ℝ) r ⊆ closedBall 0 r := ball_subset_closedBall
  have ho (O : Set (Fin n → ℝ)) (hO : IsOpen O) (hOr : O ⊆ ball 0 r) : IsOpen (f '' O) :=
    OAI.GeometricTopology.InvarianceOfDomain.open_eqdim rfl (hc.mono (hOr.trans hsub))
      (hi.mono (hOr.trans hsub)) hO
  have hopen : IsOpenMap ((ball (0 : Fin n → ℝ) r).domRestrict f) := by
    intro O hO
    have h := ho (Subtype.val '' O) (isOpen_ball.isOpenMap_subtype_val O hO)
      (Subtype.coe_image_subset _ _)
    rwa [image_image] at h
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict
    (InjOn.toPartialEquiv f (ball 0 r) (hi.mono hsub)) (hc.mono hsub) hopen isOpen_ball,
    mem_ball_self hr, rfl⟩

theorem degree_mul_self (hf : IsEmbeddingGerm f) : germDegree f * germDegree f = 1 := by
  obtain ⟨e, h0, he⟩ := hf.exists_openPartialHomeomorph
  have h := germDegree_mul_self e h0 (by rw [he]; exact hf.zero)
  rwa [he] at h

end IsEmbeddingGerm

theorem germDegree_eq_of_homotopy {r : ℝ} (hr : 0 < r)
    (G : unitInterval × (Fin n → ℝ) → (Fin n → ℝ))
    (hG : ContinuousOn G (univ ×ˢ closedBall 0 r))
    (hi : ∀ t, InjOn (fun v => G (t, v)) (closedBall 0 r)) (h0 : ∀ t, G (t, 0) = 0) :
    germDegree (fun v => G (0, v)) = germDegree fun v => G (1, v) := by
  have hc (t : unitInterval) : ContinuousOn (fun v => G (t, v)) (closedBall 0 r) :=
    hG.comp (continuousOn_const.prodMk continuousOn_id) fun v hv => ⟨mem_univ _, hv⟩
  have h (t : unitInterval) : IsPunctureGermOn (fun v => G (t, v)) r :=
    IsEmbeddingGerm.isPunctureGermOn hr (hc t) (hi t) (h0 t)
  have hmem (v : Fin n → ℝ) : ballRetraction n r hr v ∈ closedBall (0 : Fin n → ℝ) r := by
    rw [mem_closedBall, dist_zero_right]
    exact norm_ballRetraction_le hr v
  rw [germDegree_eq_localDegree_germMap (h 0), germDegree_eq_localDegree_germMap (h 1)]
  let T : ContinuousMap.Homotopy (germMap (h 0)) (germMap (h 1)) :=
    { toFun := fun w => G (w.1, ballRetraction n r hr w.2)
      continuous_toFun := hG.comp_continuous
        (continuous_fst.prodMk ((ballRetraction n r hr).continuous.comp continuous_snd))
        fun w => ⟨mem_univ _, hmem _⟩
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }
  exact localDegree_eq_of_homotopy _ _ T fun t x hx => punctureMap_germMap (h t) hx

theorem exists_homeomorph_eventuallyEq_of_injective {f : (Fin n → ℝ) → (Fin n → ℝ)} (hc : Continuous f)
    (hi : Injective f) (h0 : f 0 = 0) :
    ∃ σ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ), σ 0 = 0 ∧ (σ : _ → _) =ᶠ[𝓝 0] f := by
  obtain ⟨Φ, hΦ, hb, hz, hg⟩ := Kister.exists_extension n
  let g : Kister.Embeddings n := ⟨⟨f, hc⟩, hi, h0⟩
  have hc' : Continuous fun v => Φ (g, v) := hΦ.comp (continuous_const.prodMk continuous_id)
  have ho : IsOpenMap fun v => Φ (g, v) := fun O hO =>
    OAI.GeometricTopology.InvarianceOfDomain.open_eqdim rfl hc'.continuousOn
      (hb g).injective.injOn hO
  refine ⟨(Equiv.ofBijective _ (hb g)).toHomeomorphOfContinuousOpen hc' ho, hz g, ?_⟩
  have h := (Continuous.prodMk (continuous_const (y := g))
    (continuous_id (X := Fin n → ℝ))).continuousAt.eventually (hg g)
  exact h

end Novikov
