module

public import Novikov.WallSurgery.Tori.Normal.TubeEmbedOpen
public import Novikov.WallSurgery.Tori.Normal.TubeEmbedSmooth

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff Real ComplexConjugate

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

namespace TubeData

variable {k n K : ℕ} {y : StructureRep k n} (d : TubeData y K) {γ : Twist k K}
  {τ : y.manifold → Fibre K →L[ℝ] TubeLift k n K} {ε : ℝ}

theorem tubeMap_collar (h : d.IsRadius τ ε) (hγ : IsTwisted τ γ) (a : collarDomain k n ⊤)
    (ha : (a.1.2.2 : ℝ) ≤ 1 / 2) (v : Fibre K) :
    d.tubeMap τ ε (y.collar.toFun a, v) =
      (collarPoint a.1, (γ a.1.1 : Fibre K →L[ℝ] Fibre K) v) := by
  have hy : y.map (y.collar.toFun a) = collarPoint a.1 := y.collar.map_toFun a
  have hn : nrm (y.collar.toFun a) = 1 - (a.1.2.2 : ℝ) / 2 := by
    change ‖((y.map (y.collar.toFun a)).1 : EuclideanSpace ℝ (Fin k))‖ = _
    rw [hy, norm_collarPoint]
  have h₁ : 3 / 4 ≤ nrm (y.collar.toFun a) := by
    rw [hn]
    linarith
  have h₂ : 5 / 8 ≤ nrm (y.collar.toFun a) := le_trans (by norm_num) h₁
  have hu : ((y.map (y.collar.toFun a)).1 : EuclideanSpace ℝ (Fin k)) =
      nrm (y.collar.toFun a) • (a.1.1 : EuclideanSpace ℝ (Fin k)) := by
    rw [hn, hy]
    rfl
  have hr : d.radius ε (y.collar.toFun a, v) = v := by
    have h0 : d.lam (y.collar.toFun a) = 0 :=
      d.lam_eq_zero (by rw [d.norm_disc_of_le h₂]; exact h₁)
    change shrinkRad (d.lam _ / ε ^ 2) v = v
    rw [h0, zero_div, shrinkRad, zero_mul, add_zero, Real.sqrt_one, inv_one, one_smul]
  have hp := d.pushR_std (ε := ε) hγ (y.collar.toFun a, v) h₂ _ hu
  rw [hr] at hp
  refine Prod.ext (Prod.ext (Subtype.ext ?_) ?_) ?_
  · exact ((d.coe_tubeMap h hγ _).trans (congrArg (fun z => z.1.1) hp)).trans
      (congrArg (fun z : Target k n => (z.1 : EuclideanSpace ℝ (Fin k))) hy)
  · exact (congrArg (fun z => z.1.2) hp).trans (congrArg Prod.snd hy)
  · exact congrArg (fun z => z.2) hp

theorem tubeMap_zero (x : y.manifold) : (d.tubeMap τ ε (x, 0)).1 = d.map x := by
  have h₁ : d.pushR τ ε (x, 0) = ((d.disc x, fun i => circleAngle (d.circ x i) (d.norm_circ x i)),
      d.fib x) := by
    have h : d.radius ε (x, 0) = 0 := smul_zero _
    change d.push τ (x, d.radius ε (x, 0)) = _
    rw [h, d.push_zero]
  rw [d.map_eq]
  change (discPoint (d.pushR τ ε (x, 0)).1.1, (d.pushR τ ε (x, 0)).1.2) = _
  rw [h₁]

theorem twistedEmbedding (hτ : ContMDiff (manifoldModel (k + n))
      𝓘(ℝ, Fibre K →L[ℝ] TubeLift k n K) ∞ τ) (hγ : IsTwisted τ γ)
    (hb : ∀ x, Injective ((d.deriv x).coprod (τ x))) :
    Nonempty (TwistedEmbedding K γ y) := by
  obtain ⟨ε, hε, hsmall, hinj, hgood⟩ := d.exists_radius hτ hb
  have h : d.IsRadius τ ε := ⟨hε, hsmall, hinj, hgood⟩
  have hsm : ∀ p, ∃ U ∈ 𝓝 p, ∃ L : y.manifold × Fibre K → TubeLift k n K,
      ContMDiffOn ((manifoldModel (k + n)).prod 𝓘(ℝ, Fibre K)) 𝓘(ℝ, TubeLift k n K) ∞ L U ∧
      (∀ q ∈ U, ((d.tubeMap τ ε q).1.1 : EuclideanSpace ℝ (Fin k)) = (L q).1.1 ∧
        (d.tubeMap τ ε q).1.2 = torusMk (L q).1.2 ∧ (d.tubeMap τ ε q).2 = (L q).2) ∧
      (mfderiv ((manifoldModel (k + n)).prod 𝓘(ℝ, Fibre K))
        𝓘(ℝ, TubeLift k n K) L p).IsInvertible := by
    intro p
    obtain ⟨U, hU, L, hLs, hLp, hLi⟩ := d.exists_smooth_lift hτ h hγ p
    refine ⟨U, hU, L, hLs, fun q hq => ?_, ?_⟩
    · have e := hLp q hq
      exact ⟨(d.coe_tubeMap h hγ q).trans (congrArg (fun z => z.1.1) e).symm,
        (congrArg (fun z => z.1.2) e).symm, (congrArg (fun z => z.2) e).symm⟩
    · exact isInvertible_of_injective_of_finrank (V := (Fin (k + n) → ℝ) × Fibre K)
        (W := TubeLift k n K) _ hLi (by simp [Module.finrank_prod])
  have hopen : IsOpenEmbedding (d.tubeMap τ ε) :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap (d.continuous_tubeMap hτ.continuous)
      (d.injective_tubeMap h hγ) (d.isOpenMap_tubeMap h hγ)
  refine ⟨⟨d.tubeMap τ ε, hopen, hsm, d.tubeMap_collar h hγ, ?_⟩⟩
  have hzero : (⟨fun x => (d.tubeMap τ ε (x, 0)).1, continuous_fst.comp
      (hopen.continuous.comp (continuous_id.prodMk continuous_const))⟩ :
        C(y.manifold, Target k n)) = d.map := ContinuousMap.ext d.tubeMap_zero
  rw [hzero]
  obtain ⟨H⟩ := d.homotopic
  refine ⟨{ toHomotopy := H.toHomotopy, prop' := fun t x hx => H.prop' t x ?_ }⟩
  obtain ⟨a, ha, rfl⟩ := hx
  change 5 / 8 ≤ ‖((y.map (y.collar.toFun a)).1 : EuclideanSpace ℝ (Fin k))‖
  rw [y.collar.map_toFun, norm_collarPoint]
  have h : (a.1.2.2 : ℝ) ≤ 1 / 2 := ha
  linarith

end TubeData

end Novikov.WallSurgery.Tori
