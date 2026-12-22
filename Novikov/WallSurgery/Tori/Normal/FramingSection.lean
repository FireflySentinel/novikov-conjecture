module

public import Novikov.WallSurgery.Tori.Normal.FramingAux
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff
open Matrix

namespace Novikov.WallSurgery.Tori

theorem exists_smooth_section {d N K : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (ManifoldHalfSpace d) M] [IsManifold (manifoldModel d) ∞ M]
    (Q : M → EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) (hQ : ∀ x u, ‖Q x u‖ ≤ ‖u‖)
    (σ₀ : C(M, Fibre K →L[ℝ] EuclideanSpace ℝ (Fin N))) (hfix : ∀ x w, Q x (σ₀ x w) = σ₀ x w)
    (hinj : ∀ x, Injective (σ₀ x)) (Z : Set M) (hZ : IsClosed Z)
    (g : M → Fibre K →L[ℝ] EuclideanSpace ℝ (Fin N)) (O : Set M) (hO : IsOpen O) (hZO : Z ⊆ O)
    (hg : ContMDiffOn (manifoldModel d) 𝓘(ℝ, Fibre K →L[ℝ] EuclideanSpace ℝ (Fin N)) ∞ g O)
    (hgZ : ∀ x ∈ Z, g x = σ₀ x) :
    ∃ σ : M → Fibre K →L[ℝ] EuclideanSpace ℝ (Fin N),
      ContMDiff (manifoldModel d) 𝓘(ℝ, Fibre K →L[ℝ] EuclideanSpace ℝ (Fin N)) ∞ σ ∧
      (∀ x ∈ Z, σ x = g x) ∧ ∀ x w, Q x (σ x w) = 0 → w = 0 := by
  obtain ⟨c, hc, hbound⟩ : ∃ c : ℝ, 0 < c ∧ ∀ x w, c * ‖w‖ ≤ ‖σ₀ x w‖ := by
    set S : Set (M × Fibre K) := univ ×ˢ sphere 0 1 with hS
    have hSc : IsCompact S := isCompact_univ.prod (isCompact_sphere _ _)
    have hf : Continuous fun p : M × Fibre K => ‖σ₀ p.1 p.2‖ :=
      ((σ₀.continuous.comp continuous_fst).clm_apply continuous_snd).norm
    have hhom : ∀ (c : ℝ), (∀ p ∈ S, c ≤ ‖σ₀ p.1 p.2‖) → ∀ x w, c * ‖w‖ ≤ ‖σ₀ x w‖ := by
      intro c h x w
      rcases eq_or_ne w 0 with rfl | hw
      · simp
      have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
      have h₁ := h (x, ‖w‖⁻¹ • w) ⟨mem_univ _, mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])⟩
      rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_eq_div, le_div_iff₀ hn] at h₁
      exact h₁
    rcases S.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, hhom 1 fun p hp => by
        rw [he] at hp
        exact hp.elim⟩
    obtain ⟨p, hp, hmin⟩ := hSc.exists_isMinOn hne hf.continuousOn
    refine ⟨‖σ₀ p.1 p.2‖, norm_pos_iff.2 fun h => ?_, hhom _ fun q hq => hmin hq⟩
    have h₁ : p.2 = 0 := hinj p.1 (h.trans (map_zero _).symm)
    have h₂ := mem_sphere_zero_iff_norm.1 hp.2
    rw [h₁, norm_zero] at h₂
    exact zero_ne_one h₂
  set δ := c / 2 with hδ
  have hδ0 : 0 < δ := half_pos hc
  classical
  set t : M → Set (Fibre K →L[ℝ] EuclideanSpace ℝ (Fin N)) := fun x =>
    if x ∈ Z then {σ₀ x} else ball (σ₀ x) δ with ht
  have htc : ∀ x, Convex ℝ (t x) := fun x => by
    rw [ht]
    dsimp only
    split_ifs
    · exact convex_singleton _
    · exact convex_ball _ _
  have hmem : ∀ x (A : Fibre K →L[ℝ] EuclideanSpace ℝ (Fin N)), (x ∈ Z → A = σ₀ x) →
      ‖A - σ₀ x‖ < δ → A ∈ t x := by
    intro x A h₁ h₂
    rw [ht]
    dsimp only
    split_ifs with h
    · exact h₁ h
    · exact mem_ball_iff_norm.2 h₂
  have hloc : ∀ x : M, ∃ U ∈ 𝓝 x, ∃ g' : M → Fibre K →L[ℝ] EuclideanSpace ℝ (Fin N),
      ContMDiffOn (manifoldModel d) 𝓘(ℝ, Fibre K →L[ℝ] EuclideanSpace ℝ (Fin N)) ∞ g' U ∧
      ∀ z ∈ U, g' z ∈ t z := by
    intro x
    by_cases hx : x ∈ Z
    · have hxO := hZO hx
      have hcont : ContinuousAt (fun z => ‖g z - σ₀ z‖) x :=
        ((hg.continuousOn.continuousAt (hO.mem_nhds hxO)).sub σ₀.continuous.continuousAt).norm
      have h0 : ‖g x - σ₀ x‖ < δ := by
        rw [hgZ x hx, sub_self, norm_zero]
        exact hδ0
      refine ⟨O ∩ {z | ‖g z - σ₀ z‖ < δ}, inter_mem (hO.mem_nhds hxO)
        (hcont.eventually_lt_const h0), g, hg.mono inter_subset_left, fun z hz => ?_⟩
      exact hmem z _ (hgZ z) hz.2
    · have hcont : ContinuousAt (fun z => ‖σ₀ x - σ₀ z‖) x :=
        (continuousAt_const.sub σ₀.continuous.continuousAt).norm
      have h0 : ‖σ₀ x - σ₀ x‖ < δ := by
        rw [sub_self, norm_zero]
        exact hδ0
      refine ⟨Zᶜ ∩ {z | ‖σ₀ x - σ₀ z‖ < δ}, inter_mem (hZ.isOpen_compl.mem_nhds hx)
        (hcont.eventually_lt_const h0), fun _ => σ₀ x, contMDiffOn_const, fun z hz => ?_⟩
      exact hmem z _ (fun h => absurd h hz.1) hz.2
  obtain ⟨σ, hσ⟩ := exists_contMDiffMap_forall_mem_convex_of_local (manifoldModel d)
    (n := (⊤ : ℕ∞)) htc hloc
  have hσZ : ∀ x ∈ Z, σ x = σ₀ x := fun x hx => by
    have h := hσ x
    rw [ht] at h
    dsimp only at h
    rwa [ite_eq_left hx] at h
  have hσn : ∀ x, ‖σ x - σ₀ x‖ ≤ δ := fun x => by
    by_cases hx : x ∈ Z
    · rw [hσZ x hx, sub_self, norm_zero]
      exact hδ0.le
    have h := hσ x
    rw [ht] at h
    dsimp only at h
    rw [ite_eq_right hx] at h
    exact (mem_ball_iff_norm.1 h).le
  refine ⟨σ, σ.contMDiff, fun x hx => (hσZ x hx).trans (hgZ x hx).symm, fun x w h => ?_⟩
  have h₁ : σ₀ x w = Q x (σ₀ x w - σ x w) := by
    rw [map_sub, h, sub_zero, hfix]
  have h₂ : ‖σ₀ x w‖ ≤ δ * ‖w‖ := by
    refine (le_of_eq (congrArg norm h₁)).trans ((hQ x _).trans ?_)
    rw [← _root_.sub_apply, ← norm_neg, ← _root_.neg_apply, neg_sub]
    exact ((σ x - σ₀ x).le_opNorm w).trans (mul_le_mul_of_nonneg_right (hσn x) (norm_nonneg _))
  have h₃ := (hbound x w).trans h₂
  have h₄ : ‖w‖ ≤ 0 := by
    rw [hδ] at h₃
    nlinarith
  exact norm_le_zero_iff.1 h₄

theorem injective_coprod_of_normal {k n K : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (S : TubeLift k n K →L[ℝ] TubeLift k n K) (hS : Injective S)
    (D : V →L[ℝ] TubeLift k n K) (hD : Injective D)
    (Q : Matrix (Fin (n + k + 2 + K)) (Fin (n + k + 2 + K)) ℝ)
    (hQD : ∀ v, Q *ᵥ gaussCoords k n K (D v, 0) = 0)
    (hQw : ∀ w, Q *ᵥ gaussCoords k n K (0, w) = 0)
    (σ : Fibre K →L[ℝ] EuclideanSpace ℝ (Fin (n + k + 2 + K)))
    (hσ : ∀ w, Matrix.toEuclideanCLM (𝕜 := ℝ) Q (σ w) = 0 → w = 0) :
    Injective ((S.comp D).coprod (S.comp ((liftProjection k n K).comp σ))) := by
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  obtain ⟨v, w⟩ := p
  have h₁ : D v + liftProjection k n K (σ w) = 0 := by
    refine hS ?_
    rw [map_add, map_zero]
    exact hp
  set r := gaussInverse k n K (σ w).ofLp with hr
  have hr₁ : liftProjection k n K (σ w) = r.1 := rfl
  have h₂ : D v = -r.1 := by
    rw [← hr₁]
    exact eq_neg_of_add_eq_zero_left h₁
  have h₃ : Q *ᵥ gaussCoords k n K (r.1, 0) = 0 := by
    have h := hQD v
    have e : gaussCoords k n K (D v, 0) = -gaussCoords k n K (r.1, 0) := by
      rw [h₂, ← map_neg]
      exact congrArg _ (Prod.ext rfl neg_zero.symm)
    rw [e, mulVec_neg, neg_eq_zero] at h
    exact h
  have h₄ : (σ w).ofLp = gaussCoords k n K (r.1, 0) + gaussCoords k n K (0, r.2) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta, hr, gaussCoords_gaussInverse]
  have h₅ : w = 0 := by
    refine hσ w ?_
    refine congrArg (WithLp.toLp 2) ?_
    change Q *ᵥ (σ w).ofLp = 0
    rw [h₄, mulVec_add, h₃, hQw, add_zero]
  subst h₅
  rw [map_zero, map_zero, add_zero] at h₁
  rw [hD (h₁.trans (map_zero D).symm)]
  rfl

end Novikov.WallSurgery.Tori
