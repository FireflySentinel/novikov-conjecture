module

public import Novikov.WallSurgery.Tori.Normal.Tube

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff Real ComplexConjugate

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

namespace TubeData

variable {k n K : ℕ} {y : StructureRep k n} (d : TubeData y K) {γ : Twist k K}
  {τ : y.manifold → Fibre K →L[ℝ] TubeLift k n K} {ε : ℝ}

def IsTwisted (τ : y.manifold → Fibre K →L[ℝ] TubeLift k n K) (γ : Twist k K) : Prop :=
  ∀ x (u : HandleSphere k), 5 / 8 ≤ nrm x →
    ((y.map x).1 : EuclideanSpace ℝ (Fin k)) = nrm x • (u : EuclideanSpace ℝ (Fin k)) →
    τ x = (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) (Fibre K)).comp
      (γ u : Fibre K →L[ℝ] Fibre K)

structure IsRadius (τ : y.manifold → Fibre K →L[ℝ] TubeLift k n K) (ε : ℝ) : Prop where
  pos : 0 < ε
  small : ∀ x (w : Fibre K), ‖w‖ < ε → ‖(τ x w).1.1‖ < 1 / 16
  inj : InjOn (d.push τ) ({x | ‖d.disc x‖ ≤ 11 / 16} ×ˢ ball 0 ε)
  good : ∀ p ∈ {x | ‖d.disc x‖ ≤ 11 / 16} ×ˢ ball (0 : Fibre K) ε,
    (∃ e : OpenPartialHomeomorph (y.manifold × Fibre K)
        ((EuclideanSpace ℝ (Fin k) × Torus n) × Fibre K),
      p ∈ e.source ∧ EqOn (d.push τ) e e.source) ∧
    ∃ x₀ θ₀, p.1 ∈ d.localDomain x₀ ∧
      Injective (mfderiv ((manifoldModel (k + n)).prod 𝓘(ℝ, Fibre K))
        𝓘(ℝ, TubeLift k n K) (d.localLift τ x₀ θ₀) p)

def pushR (τ : y.manifold → Fibre K →L[ℝ] TubeLift k n K) (ε : ℝ) (q : y.manifold × Fibre K) :
    (EuclideanSpace ℝ (Fin k) × Torus n) × Fibre K :=
  d.push τ (q.1, d.radius ε q)

theorem continuous_pushR (hτ : Continuous τ) : Continuous (d.pushR τ ε) :=
  (d.continuous_push hτ).comp (continuous_fst.prodMk (d.continuous_radius ε))

theorem norm_radius_lt_of (h : d.IsRadius τ ε) (q : y.manifold × Fibre K)
    (hq : ‖d.disc q.1‖ ≤ 11 / 16) : ‖d.radius ε q‖ < ε :=
  d.norm_radius_lt h.pos (d.lam_eq_one hq)

theorem exists_direction_of_nrm {x : y.manifold} (hx : 5 / 8 ≤ nrm x) : ∃ u : HandleSphere k,
    ((y.map x).1 : EuclideanSpace ℝ (Fin k)) = nrm x • (u : EuclideanSpace ℝ (Fin k)) :=
  exists_direction (lt_of_lt_of_le (by norm_num) hx)

theorem pushR_std (hγ : IsTwisted τ γ) (q : y.manifold × Fibre K) (hq : 5 / 8 ≤ nrm q.1)
    (u : HandleSphere k)
    (hu : ((y.map q.1).1 : EuclideanSpace ℝ (Fin k)) = nrm q.1 • (u : EuclideanSpace ℝ (Fin k))) :
    d.pushR τ ε q = ((((y.map q.1).1 : EuclideanSpace ℝ (Fin k)), (y.map q.1).2),
      (γ u : Fibre K →L[ℝ] Fibre K) (d.radius ε q)) :=
  d.push_of_nrm hγ hq hu _

theorem norm_pushR_lt (h : d.IsRadius τ ε) (q : y.manifold × Fibre K) (hq : nrm q.1 ≤ 5 / 8) :
    ‖(d.pushR τ ε q).1.1‖ < 11 / 16 := by
  have h₁ : ‖d.disc q.1‖ ≤ 5 / 8 := d.norm_disc_le_of_le le_rfl hq
  have h₂ := h.small q.1 _ (d.norm_radius_lt_of h q (h₁.trans (by norm_num)))
  change ‖d.disc q.1 + (τ q.1 (d.radius ε q)).1.1‖ < 11 / 16
  exact (norm_add_le _ _).trans_lt (by linarith)

theorem norm_pushR_le (h : d.IsRadius τ ε) (hγ : IsTwisted τ γ) (q : y.manifold × Fibre K) :
    ‖(d.pushR τ ε q).1.1‖ ≤ 1 := by
  rcases le_or_gt (5 / 8) (nrm q.1) with hq | hq
  · obtain ⟨u, hu⟩ := exists_direction_of_nrm hq
    rw [d.pushR_std hγ q hq u hu]
    exact norm_coe_disc_le _
  · exact (d.norm_pushR_lt h q hq.le).le.trans (by norm_num)

theorem radius_injective (q q' : y.manifold × Fibre K) (h : q.1 = q'.1)
    (h' : d.radius ε q = d.radius ε q') : q.2 = q'.2 := by
  have h₁ := congrArg (growRad (d.lam q.1 / ε ^ 2)) h'
  change growRad _ (shrinkRad (d.lam q.1 / ε ^ 2) q.2) =
    growRad (d.lam q.1 / ε ^ 2) (shrinkRad (d.lam q'.1 / ε ^ 2) q'.2) at h₁
  rwa [← h, growRad_shrinkRad (d.lam_div_nonneg ε q.1),
    growRad_shrinkRad (d.lam_div_nonneg ε q.1)] at h₁

theorem pushR_injective_std (hγ : IsTwisted τ γ) (q q' : y.manifold × Fibre K)
    (h : 5 / 8 ≤ nrm q.1) (h' : 5 / 8 ≤ nrm q'.1) (e : d.pushR τ ε q = d.pushR τ ε q') :
    q = q' := by
  obtain ⟨u, hu⟩ := exists_direction_of_nrm h
  obtain ⟨u', hu'⟩ := exists_direction_of_nrm h'
  rw [d.pushR_std hγ q h u hu, d.pushR_std hγ q' h' u' hu'] at e
  have e₁ : ((y.map q.1).1 : EuclideanSpace ℝ (Fin k)) = (y.map q'.1).1 :=
    congrArg (fun z => z.1.1) e
  have e₃ : (y.map q.1).2 = (y.map q'.1).2 := congrArg (fun z => z.1.2) e
  have e₂ : (γ u : Fibre K →L[ℝ] Fibre K) (d.radius ε q) =
      (γ u' : Fibre K →L[ℝ] Fibre K) (d.radius ε q') := congrArg (fun z => z.2) e
  have hx : q.1 = q'.1 := injective_of_nrm (lt_of_lt_of_le (by norm_num) h)
    (lt_of_lt_of_le (by norm_num) h') (Prod.ext (Subtype.ext e₁) e₃)
  have huu : u = u' := by
    have h0 : nrm q.1 ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 5 / 8) h).ne'
    have h1 : nrm q.1 • (u : EuclideanSpace ℝ (Fin k)) =
        nrm q.1 • (u' : EuclideanSpace ℝ (Fin k)) := by
      rw [← hu, e₁, hu', hx]
    exact Subtype.ext (smul_right_injective (EuclideanSpace ℝ (Fin k)) h0 h1)
  rw [← huu] at e₂
  have hr : d.radius ε q = d.radius ε q' := by
    have h₁ := congrArg (((γ u)⁻¹ : (Fibre K →L[ℝ] Fibre K)ˣ) : Fibre K →L[ℝ] Fibre K) e₂
    change ((((γ u)⁻¹ : (Fibre K →L[ℝ] Fibre K)ˣ) : Fibre K →L[ℝ] Fibre K) *
      (γ u : Fibre K →L[ℝ] Fibre K)) (d.radius ε q) =
      ((((γ u)⁻¹ : (Fibre K →L[ℝ] Fibre K)ˣ) : Fibre K →L[ℝ] Fibre K) *
      (γ u : Fibre K →L[ℝ] Fibre K)) (d.radius ε q') at h₁
    rwa [Units.inv_mul] at h₁
  exact Prod.ext hx (d.radius_injective q q' hx hr)

theorem pushR_injective (h : d.IsRadius τ ε) (hγ : IsTwisted τ γ) :
    Injective (d.pushR τ ε) := by
  have hB : ∀ q q' : y.manifold × Fibre K, 11 / 16 ≤ nrm q.1 → nrm q'.1 < 5 / 8 →
      d.pushR τ ε q ≠ d.pushR τ ε q' := by
    intro q q' hq hq' e
    have h₁ : 5 / 8 ≤ nrm q.1 := le_trans (by norm_num) hq
    obtain ⟨u, hu⟩ := exists_direction_of_nrm h₁
    have h₂ := d.norm_pushR_lt h q' hq'.le
    rw [← e, d.pushR_std hγ q h₁ u hu] at h₂
    exact absurd h₂ (not_lt.2 hq)
  intro q q' e
  by_cases h₁ : 11 / 16 ≤ nrm q.1
  · rcases le_or_gt (5 / 8) (nrm q'.1) with h₂ | h₂
    · exact d.pushR_injective_std hγ q q' (le_trans (by norm_num) h₁) h₂ e
    · exact absurd e (hB q q' h₁ h₂)
  by_cases h₂ : 11 / 16 ≤ nrm q'.1
  · rcases le_or_gt (5 / 8) (nrm q.1) with h₃ | h₃
    · exact d.pushR_injective_std hγ q q' h₃ (le_trans (by norm_num) h₂) e
    · exact absurd e.symm (hB q' q h₂ h₃)
  have hq : ‖d.disc q.1‖ ≤ 11 / 16 := d.norm_disc_le_of_le (by norm_num) (not_le.1 h₁).le
  have hq' : ‖d.disc q'.1‖ ≤ 11 / 16 := d.norm_disc_le_of_le (by norm_num) (not_le.1 h₂).le
  have h₃ : (q.1, d.radius ε q) = (q'.1, d.radius ε q') :=
    h.inj (x₁ := (q.1, d.radius ε q)) ⟨hq, mem_ball_zero_iff.2 (d.norm_radius_lt_of h q hq)⟩
      (x₂ := (q'.1, d.radius ε q')) ⟨hq', mem_ball_zero_iff.2 (d.norm_radius_lt_of h q' hq')⟩ e
  obtain ⟨hx, hr⟩ := Prod.ext_iff.1 h₃
  exact Prod.ext hx (d.radius_injective q q' hx hr)

end TubeData

end Novikov.WallSurgery.Tori
