module

public import Novikov.WallSurgery.Tori.Normal.TubeEmbedInj

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff Real ComplexConjugate

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

namespace TubeData

variable {k n K : ℕ} {y : StructureRep k n} (d : TubeData y K) {γ : Twist k K}
  {τ : y.manifold → Fibre K →L[ℝ] TubeLift k n K} {ε : ℝ}

theorem injective_mfderiv_core (hτ : ContMDiff (manifoldModel (k + n))
      𝓘(ℝ, Fibre K →L[ℝ] TubeLift k n K) ∞ τ) (h : d.IsRadius τ ε) (x₀ : y.manifold)
    (θ₀ : Fin n → ℝ) {p : y.manifold × Fibre K} (hp : p.1 ∈ d.localDomain x₀)
    (hq : ‖d.disc p.1‖ < 11 / 16) :
    Injective (mfderiv ((manifoldModel (k + n)).prod 𝓘(ℝ, Fibre K)) 𝓘(ℝ, TubeLift k n K)
      (fun q => d.localLift τ x₀ θ₀ (q.1, d.radius ε q)) p) := by
  have hε := h.pos
  set I := (manifoldModel (k + n)).prod 𝓘(ℝ, Fibre K) with hI
  obtain ⟨c₁, hc₁⟩ : ∃ c : ℝ, c = 1 / ε ^ 2 := ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := by
    rw [hc₁]
    positivity
  set m : y.manifold × Fibre K → y.manifold × Fibre K := fun q => (q.1, shrinkRad c₁ q.2)
    with hm
  have hrad : ∀ q : y.manifold × Fibre K, ‖d.disc q.1‖ < 11 / 16 →
      d.radius ε q = shrinkRad c₁ q.2 := fun q hq' => by
    change shrinkRad (d.lam q.1 / ε ^ 2) q.2 = _
    rw [d.lam_eq_one hq'.le, hc₁]
  have hmp : m p ∈ {x | ‖d.disc x‖ ≤ 11 / 16} ×ˢ ball (0 : Fibre K) ε := by
    refine ⟨hq.le, mem_ball_zero_iff.2 ?_⟩
    have h₁ := d.norm_radius_lt_of h p hq.le
    rwa [hrad p hq] at h₁
  obtain ⟨x₁, θ₁, hx₁, hi⟩ := (h.good _ hmp).2
  have hms : ContMDiffAt I I ∞ m p := by
    have h₁ : ContDiffAt ℝ ∞ (shrinkRad (K := K) c₁) p.2 :=
      (contDiffAt_shrinkRad (p := (c₁, p.2)) hc₁0).comp p.2
        (contDiffAt_const.prodMk contDiffAt_id)
    exact contMDiffAt_fst.prodMk (ContMDiffAt.comp (g := shrinkRad (K := K) c₁) p h₁.contMDiffAt
      contMDiffAt_snd)
  set m' : y.manifold × Fibre K → y.manifold × Fibre K := fun q => (q.1, growRad c₁ q.2)
    with hm'
  have hms' : ContMDiffAt I I ∞ m' (m p) := by
    have h₁ : ContDiffAt ℝ ∞ (growRad (K := K) c₁) (shrinkRad c₁ p.2) :=
      contDiffAt_growRad (mul_norm_shrinkRad_lt hc₁0 p.2)
    exact contMDiffAt_fst.prodMk (ContMDiffAt.comp (g := growRad (K := K) c₁) (m p) h₁.contMDiffAt
      contMDiffAt_snd)
  have hmi : Injective (mfderiv I I m p) :=
    injective_mfderiv_of_leftInverse (hms.mdifferentiableAt (by simp))
      (hms'.mdifferentiableAt (by simp))
      (Eventually.of_forall fun q => Prod.ext rfl (growRad_shrinkRad hc₁0 q.2))
  have hLm : (fun q => d.localLift τ x₀ θ₀ (q.1, d.radius ε q)) =ᶠ[𝓝 p]
      d.localLift τ x₀ θ₀ ∘ m := by
    have hnear : ∀ᶠ q : y.manifold × Fibre K in 𝓝 p, ‖d.disc q.1‖ < 11 / 16 :=
      (d.contMDiff_disc.continuous.norm.comp continuous_fst).continuousAt.eventually_lt_const hq
    filter_upwards [hnear] with q hq'
    exact congrArg (fun w => d.localLift τ x₀ θ₀ (q.1, w)) (hrad q hq')
  have hmpd : (m p).1 ∈ d.localDomain x₀ := hp
  have hi' : Injective (mfderiv I 𝓘(ℝ, TubeLift k n K) (d.localLift τ x₀ θ₀) (m p)) := by
    rw [d.mfderiv_localLift hτ x₀ θ₀ hmpd]
    rw [d.mfderiv_localLift hτ x₁ θ₁ hx₁] at hi
    exact hi
  have hcomp := mfderiv_comp p (I' := I) (g := d.localLift τ x₀ θ₀) (f := m)
    ((d.contMDiffAt_localLift hτ x₀ θ₀ hmpd).mdifferentiableAt (by simp))
    (hms.mdifferentiableAt (by simp))
  have e := (hLm.mfderiv_eq (I := I) (I' := 𝓘(ℝ, TubeLift k n K))).trans hcomp
  intro a b hab
  have ha := DFunLike.congr_fun e a
  have hb := DFunLike.congr_fun e b
  exact hmi (hi' (ha.symm.trans (hab.trans hb)))

theorem exists_smooth_lift (hτ : ContMDiff (manifoldModel (k + n))
      𝓘(ℝ, Fibre K →L[ℝ] TubeLift k n K) ∞ τ) (h : d.IsRadius τ ε) (hγ : IsTwisted τ γ)
    (p : y.manifold × Fibre K) :
    ∃ U ∈ 𝓝 p, ∃ L : y.manifold × Fibre K → TubeLift k n K,
      ContMDiffOn ((manifoldModel (k + n)).prod 𝓘(ℝ, Fibre K)) 𝓘(ℝ, TubeLift k n K) ∞ L U ∧
      (∀ q ∈ U, tubeProj k n K (L q) = d.pushR τ ε q) ∧
      Injective (mfderiv ((manifoldModel (k + n)).prod 𝓘(ℝ, Fibre K))
        𝓘(ℝ, TubeLift k n K) L p) := by
  obtain ⟨θ₀, hθ⟩ := d.exists_angle p.1
  have hρ : ContMDiff ((manifoldModel (k + n)).prod 𝓘(ℝ, Fibre K))
      ((manifoldModel (k + n)).prod 𝓘(ℝ, Fibre K)) ∞ (fun q => (q.1, d.radius ε q)) :=
    contMDiff_fst.prodMk (d.contMDiff_radius ε)
  refine ⟨Prod.fst ⁻¹' d.localDomain p.1,
    continuous_fst.continuousAt.preimage_mem_nhds
      ((d.isOpen_localDomain p.1).mem_nhds (d.mem_localDomain p.1)),
    fun q => d.localLift τ p.1 θ₀ (q.1, d.radius ε q), ?_,
    fun q _ => d.tubeProj_localLift τ p.1 hθ _, ?_⟩
  · intro q hq
    exact ((d.contMDiffAt_localLift hτ p.1 θ₀ (p := (q.1, d.radius ε q)) hq).comp q
      (hρ q)).contMDiffWithinAt
  · rcases lt_or_ge (5 / 8) (nrm p.1) with hp | hp
    · exact d.injective_mfderiv_std hτ hγ p.1 θ₀ (d.mem_localDomain p.1) hp
    · exact d.injective_mfderiv_core hτ h p.1 θ₀ (d.mem_localDomain p.1)
        ((d.norm_disc_le_of_le le_rfl hp).trans_lt (by norm_num))

end TubeData

end Novikov.WallSurgery.Tori
