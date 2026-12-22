module

public import Novikov.WallSurgery.Odd.DualBelt
public import Novikov.WallSurgery.Odd.DualTransport
public import Novikov.WallSurgery.Odd.Independence
public import Novikov.WallSurgery.Odd.RepresentingTubes
public import Novikov.WallSurgery.Realization.CornerTransfer

@[expose] public section

noncomputable section

open Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff InnerProductSpace

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover IsPoincarePair Orientation sphereSign sphereSplit)
open Novikov.SmoothCobordism (CompactManifold closedModel RelativeCobordism SurgeryTube Surgery
  HandleSphere openUnitBall)

universe u v

section Shift

variable {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type v} [TopologicalSpace Y] {M : Type u}
  [TopologicalSpace M] {U : UniversalCover π Y} {φ : C(M, Y)} {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [IsManifold J ∞ M] {k : ℕ}

theorem tubeSign_eq_at [FiniteDimensional ℝ E] (o : Orientation J w U φ)
    (e : (Fin (k + (k + 1)) → ℝ) ≃L[ℝ] E) (g : FramedTube U φ k)
    (hg : IsLocalDiffeomorph (tubeModel (k + 1) k) J ∞ fun p => (g p).1.1)
    (a : HandleSphere (k + 1)) (v : EuclideanSpace ℝ (Fin (k + 1))) :
    tubeSign o e g a = (o.sign (g (a, v)) : ℤ) * sphereSign k a *
      (SignType.sign (LinearMap.det (tubeSplit k ∘ₗ e.symm.toContinuousLinearMap.toLinearMap ∘ₗ
        (show EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] E from
          mfderiv (tubeModel (k + 1) k) J (fun p => (g p).1.1) (a, v)).toLinearMap)) : ℤ) := by
  set τ : unitInterval → HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) →
      HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) :=
    fun t p => (p.1, p.2 + (t : ℝ) • v) with hτ
  have hτd (t : unitInterval) (p : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) :
      HasMFDerivAt (tubeModel (k + 1) k) (tubeModel (k + 1) k) (τ t) p
        (ContinuousLinearMap.id ℝ
          (EuclideanSpace ℝ (Fin (k + 1 - 1)) × EuclideanSpace ℝ (Fin (k + 1)))) := by
    have h₁ : HasMFDerivAt (𝓡 (k + 1 - 1)) (𝓡 (k + 1 - 1))
        (id : HandleSphere (k + 1) → HandleSphere (k + 1)) p.1
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (k + 1 - 1)))) := hasMFDerivAt_id p.1
    have h₂ : HasMFDerivAt (𝓡 (k + 1)) (𝓡 (k + 1))
        (fun w : EuclideanSpace ℝ (Fin (k + 1)) => w + (t : ℝ) • v) p.2
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (k + 1)))) :=
      ((hasFDerivAt_id p.2).add_const _).hasMFDerivAt
    refine (HasMFDerivAt.prodMap (p := p) h₁ h₂).congr_mfderiv ?_
    rw [h₁.mfderiv, h₂.mfderiv]
    rfl
  let G : C(unitInterval × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))),
      Cover U φ) :=
    ⟨fun q => g (τ q.1 q.2), g.continuous.comp (by
      change Continuous fun q : unitInterval ×
        (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) =>
          (q.2.1, q.2.2 + (q.1 : ℝ) • v)
      fun_prop)⟩
  let g₁ : FramedTube U φ k :=
    G.comp ((ContinuousMap.const _ (1 : unitInterval)).prodMk (ContinuousMap.id _))
  have hder (t : unitInterval) (p : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) :
      HasMFDerivAt (tubeModel (k + 1) k) J (fun p => (G (t, p)).1.1) p
        (mfderiv (tubeModel (k + 1) k) J (fun p => (g p).1.1) (τ t p)) :=
    (((hg.contMDiff.mdifferentiable (by simp) (τ t p)).hasMFDerivAt).comp p
      (hτd t p)).congr_mfderiv (ContinuousLinearMap.ext fun _ => rfl)
  have hb : ∀ t p, Bijective (mfderiv (tubeModel (k + 1) k) J (fun p => (G (t, p)).1.1) p) := by
    intro t p
    rw [(hder t p).mfderiv, ← (hg (τ t p)).mfderivToContinuousLinearEquiv_coe (by simp)]
    exact ((hg (τ t p)).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hc : Continuous fun q : unitInterval × TangentBundle (tubeModel (k + 1) k)
      (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) =>
        tangentMap (tubeModel (k + 1) k) J (fun p => (G (q.1, p)).1.1) q.2 := by
    let P := equivTangentBundleProd (𝓡 (k + 1 - 1)) (HandleSphere (k + 1)) (𝓡 (k + 1))
      (EuclideanSpace ℝ (Fin (k + 1)))
    let V := tangentBundleModelSpaceHomeomorph (𝓡 (k + 1))
    let h : unitInterval × TangentBundle (tubeModel (k + 1) k)
        (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) →
          TangentBundle (tubeModel (k + 1) k)
            (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) := fun q =>
      P.symm ((P q.2).1, V.symm ((V (P q.2).2).1 + (q.1 : ℝ) • v, (V (P q.2).2).2))
    have hP : Continuous fun q : unitInterval × TangentBundle (tubeModel (k + 1) k)
        (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) => P q.2 :=
      (contMDiff_equivTangentBundleProd (n := ∞)).continuous.comp continuous_snd
    have hV : Continuous fun q : unitInterval × TangentBundle (tubeModel (k + 1) k)
        (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) => V (P q.2).2 :=
      V.continuous.comp (continuous_snd.comp hP)
    have hh : Continuous h := by
      refine (contMDiff_equivTangentBundleProd_symm (n := ∞)).continuous.comp
        ((continuous_fst.comp hP).prodMk (V.symm.continuous.comp ?_))
      exact ((continuous_fst.comp hV).add
        ((continuous_subtype_val.comp continuous_fst).smul continuous_const)).prodMk
          (continuous_snd.comp hV)
    have e : (fun q : unitInterval × TangentBundle (tubeModel (k + 1) k)
        (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) =>
          tangentMap (tubeModel (k + 1) k) J (fun p => (G (q.1, p)).1.1) q.2) =
        tangentMap (tubeModel (k + 1) k) J (fun p => (g p).1.1) ∘ h := by
      funext q
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      change mfderiv (tubeModel (k + 1) k) J (fun p => (G (q.1, p)).1.1) q.2.proj q.2.2 =
        mfderiv (tubeModel (k + 1) k) J (fun p => (g p).1.1) (h q).proj (h q).2
      rw [(hder q.1 q.2.proj).mfderiv]
      rfl
    rw [e]
    exact (hg.contMDiff.continuous_tangentMap (by simp)).comp hh
  have h := tubeSign_of_regularHomotopy o e G g g₁ (fun p => by
    change g (p.1, p.2 + ((0 : unitInterval) : ℝ) • v) = g p
    rw [Set.Icc.coe_zero, zero_smul, add_zero]) (fun _ => rfl) hb hc a
  have h₁ : g₁ (a, 0) = g (a, v) := by
    change g (a, 0 + ((1 : unitInterval) : ℝ) • v) = _
    rw [Set.Icc.coe_one, one_smul, zero_add]
  have h₂ : mfderiv (tubeModel (k + 1) k) J (fun p => (g₁ p).1.1) (a, 0) =
      mfderiv (tubeModel (k + 1) k) J (fun p => (g p).1.1) (a, v) := by
    have e : τ 1 (a, 0) = (a, v) := by
      change (a, 0 + ((1 : unitInterval) : ℝ) • v) = _
      rw [Set.Icc.coe_one, one_smul, zero_add]
    refine (hder 1 (a, 0)).mfderiv.trans ?_
    rw [e]
  rw [← h]
  change (o.sign (g₁ (a, 0)) : ℤ) * sphereSign k a *
    (SignType.sign (LinearMap.det (tubeSplit k ∘ₗ e.symm.toContinuousLinearMap.toLinearMap ∘ₗ
      (show EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] E from
        mfderiv (tubeModel (k + 1) k) J (fun p => (g₁ p).1.1) (a, 0)).toLinearMap)) : ℤ) = _
  rw [h₁, h₂]

end Shift

section Frame

theorem det_swap_prod_line (F : Type*) [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (c₁ c₂ c₃ : ℝ) (L : F × (ℝ × F) →ₗ[ℝ] F × (ℝ × F))
    (hL : ∀ u α β, L (u, (α, β)) = (c₁ • β, (c₂ * α, c₃ • u))) :
    LinearMap.det L = c₁ ^ Module.finrank ℝ F * (c₂ * c₃ ^ Module.finrank ℝ F) *
      (-1) ^ Module.finrank ℝ F := by
  let S : F × (ℝ × F) →ₗ[ℝ] F × (ℝ × F) :=
    (LinearMap.snd ℝ ℝ F ∘ₗ LinearMap.snd ℝ F (ℝ × F)).prod
      ((LinearMap.fst ℝ ℝ F ∘ₗ LinearMap.snd ℝ F (ℝ × F)).prod (LinearMap.fst ℝ F (ℝ × F)))
  let D : F × (ℝ × F) →ₗ[ℝ] F × (ℝ × F) :=
    (c₁ • (LinearMap.id : F →ₗ[ℝ] F)).prodMap
      ((c₂ • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).prodMap (c₃ • (LinearMap.id : F →ₗ[ℝ] F)))
  let N : F × (ℝ × F) →ₗ[ℝ] F × (ℝ × F) :=
    (LinearMap.id : F →ₗ[ℝ] F).prodMap
      ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap ((-1 : ℝ) • (LinearMap.id : F →ₗ[ℝ] F)))
  let f : F × (ℝ × F) →ₗ[ℝ] F × (ℝ × F) :=
    (LinearMap.fst ℝ F (ℝ × F) + LinearMap.snd ℝ ℝ F ∘ₗ LinearMap.snd ℝ F (ℝ × F)).prod
      ((LinearMap.fst ℝ ℝ F ∘ₗ LinearMap.snd ℝ F (ℝ × F)).prod
        (LinearMap.fst ℝ F (ℝ × F) - LinearMap.snd ℝ ℝ F ∘ₗ LinearMap.snd ℝ F (ℝ × F)))
  have hf : Injective f := fun p q h => by
    have h₁ : p.1 + p.2.2 = q.1 + q.2.2 := congrArg Prod.fst h
    have h₂ : p.2.1 = q.2.1 := congrArg (fun z => z.2.1) h
    have h₃ : p.1 - p.2.2 = q.1 - q.2.2 := congrArg (fun z => z.2.2) h
    have h₄ : p.1 = q.1 := by
      have : (2 : ℝ) • p.1 = (2 : ℝ) • q.1 := by
        have e := congrArg₂ (· + ·) h₁ h₃
        rw [two_smul, two_smul]
        calc p.1 + p.1 = (p.1 + p.2.2) + (p.1 - p.2.2) := by abel
          _ = (q.1 + q.2.2) + (q.1 - q.2.2) := e
          _ = q.1 + q.1 := by abel
      exact smul_right_injective F two_ne_zero this
    rw [h₄] at h₁
    exact Prod.ext h₄ (Prod.ext h₂ (add_left_cancel h₁))
  let eq := LinearEquiv.ofInjectiveEndo f hf
  have hD : L = D ∘ₗ S := by
    refine LinearMap.ext fun ⟨u, α, β⟩ => ?_
    rw [hL]
    rfl
  have hS : S ∘ₗ (eq : F × (ℝ × F) →ₗ[ℝ] F × (ℝ × F)) =
      (eq : F × (ℝ × F) →ₗ[ℝ] F × (ℝ × F)) ∘ₗ N := by
    refine LinearMap.ext fun ⟨u, α, β⟩ => ?_
    change (u - β, (α, u + β)) = (u + (-1 : ℝ) • β, (α, u - (-1 : ℝ) • β))
    rw [neg_one_smul, ← sub_eq_add_neg, sub_neg_eq_add]
  have hdS : LinearMap.det S = (-1) ^ Module.finrank ℝ F := by
    have e : S = (eq : F × (ℝ × F) →ₗ[ℝ] F × (ℝ × F)) ∘ₗ N ∘ₗ
        (eq.symm : F × (ℝ × F) →ₗ[ℝ] F × (ℝ × F)) := by
      rw [← LinearMap.comp_assoc, ← hS, LinearMap.comp_assoc, LinearEquiv.comp_symm,
        LinearMap.comp_id]
    rw [e, LinearMap.det_conj]
    change LinearMap.det ((LinearMap.id : F →ₗ[ℝ] F).prodMap
      ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap ((-1 : ℝ) • (LinearMap.id : F →ₗ[ℝ] F)))) = _
    rw [LinearMap.det_prodMap, LinearMap.det_prodMap, LinearMap.det_id, LinearMap.det_id,
      one_mul, one_mul, LinearMap.det_smul, LinearMap.det_id, mul_one]
  rw [hD, LinearMap.det_comp, hdS]
  change LinearMap.det ((c₁ • (LinearMap.id : F →ₗ[ℝ] F)).prodMap
    ((c₂ • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).prodMap (c₃ • (LinearMap.id : F →ₗ[ℝ] F)))) * _ = _
  rw [LinearMap.det_prodMap, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_smul,
    LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id, Module.finrank_self, pow_one, mul_one,
    mul_one, mul_one]

theorem hasFDerivAt_normalize {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {z : V} (hz : z ≠ 0) :
    ∃ D : V →L[ℝ] V, HasFDerivAt (fun y : V => ‖y‖⁻¹ • y) D z ∧
      ∀ y, D y = ‖z‖⁻¹ • y - (‖z‖⁻¹ ^ 3 * ⟪z, y⟫_ℝ) • z := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have h₁ := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.sqrt (pow_ne_zero 2 hn)
  have h₂ : HasFDerivAt (fun y : V => ‖y‖)
      ((1 / (2 * Real.sqrt (‖z‖ ^ 2))) • (2 • innerSL ℝ z)) z :=
    h₁.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y =>
      (Real.sqrt_sq (norm_nonneg y)).symm)
  have h₃ := (hasDerivAt_inv hn).comp_hasFDerivAt z h₂
  refine ⟨_, h₃.smul (hasFDerivAt_id z), fun y => ?_⟩
  change ‖z‖⁻¹ • y + (-(‖z‖ ^ 2)⁻¹ *
    ((1 / (2 * Real.sqrt (‖z‖ ^ 2))) * ((2 : ℕ) • ⟪z, y⟫_ℝ))) • z = _
  rw [Real.sqrt_sq (norm_nonneg z), sub_eq_add_neg, ← neg_smul]
  congr 2
  rw [nsmul_eq_mul]
  push_cast
  field_simp

theorem hasFDerivAt_sqrt_ratio {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {s c : ℝ} (hs : 0 < s) (hc : 0 ≤ c) {z : V} (hz : z ≠ 0) :
    ∃ (d : ℝ) (D : V →L[ℝ] ℝ), 0 < d ∧
      HasFDerivAt (fun y : V => Real.sqrt (s ^ 2 * ‖y‖ ^ 2 / (1 + c * ‖y‖ ^ 2))) D z ∧
        ∀ y, D y = d * ⟪z, y⟫_ℝ := by
  have hn : 0 < ‖z‖ ^ 2 := pow_pos (norm_pos_iff.2 hz) 2
  have hden : 0 < 1 + c * ‖z‖ ^ 2 := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hc hn.le)
  have hF : HasDerivAt (fun q : ℝ => s ^ 2 * q / (1 + c * q))
      (s ^ 2 / (1 + c * ‖z‖ ^ 2) ^ 2) (‖z‖ ^ 2) := by
    refine (((hasDerivAt_id (‖z‖ ^ 2)).const_mul (s ^ 2)).div
      (((hasDerivAt_id (‖z‖ ^ 2)).const_mul c).const_add 1) hden.ne').congr_deriv ?_
    simp only [id_eq]
    ring
  have hpos : 0 < s ^ 2 * ‖z‖ ^ 2 / (1 + c * ‖z‖ ^ 2) :=
    div_pos (mul_pos (pow_pos hs 2) hn) hden
  have h' := hF.comp_hasFDerivAt z (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have h := h'.sqrt (show ((fun q : ℝ => s ^ 2 * q / (1 + c * q)) ∘ fun y : V => ‖y‖ ^ 2) z ≠ 0
    from hpos.ne')
  refine ⟨s ^ 2 / (1 + c * ‖z‖ ^ 2) ^ 2 /
    Real.sqrt (s ^ 2 * ‖z‖ ^ 2 / (1 + c * ‖z‖ ^ 2)), _,
    div_pos (div_pos (pow_pos hs 2) (pow_pos hden 2)) (Real.sqrt_pos.2 hpos), h, fun y => ?_⟩
  change (1 / (2 * Real.sqrt (s ^ 2 * ‖z‖ ^ 2 / (1 + c * ‖z‖ ^ 2)))) *
    (s ^ 2 / (1 + c * ‖z‖ ^ 2) ^ 2 * ((2 : ℕ) • ⟪z, y⟫_ℝ)) = _
  rw [nsmul_eq_mul]
  push_cast
  ring

variable {k : ℕ}

theorem hasMFDerivAt_sphereVal (a : HandleSphere (k + 1)) :
    HasMFDerivAt (𝓡 (k + 1 - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
      ((↑) : HandleSphere (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) a (sphereTangent k a) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact ((contMDiff_coe_sphere (m := ∞) (n := k)).mdifferentiable (by simp) a).hasMFDerivAt

theorem mfderiv_sphereRetract {z : EuclideanSpace ℝ (Fin (k + 1))} (hz : z ≠ 0) (α : ℝ)
    (β : EuclideanSpace ℝ (Fin k)) :
    (show EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin k) from
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) (𝓡 (k + 1 - 1)) (sphereRetract k) z)
      (α • (sphereRetract k z : EuclideanSpace ℝ (Fin (k + 1))) +
        sphereTangent k (sphereRetract k z) β) = ‖z‖⁻¹ • β := by
  obtain ⟨D, hD, hDv⟩ := hasFDerivAt_normalize hz
  have hr := ((contMDiffAt_sphereRetract (k := k) hz).mdifferentiableAt (by simp)).hasMFDerivAt
  have hc := (hasMFDerivAt_sphereVal (sphereRetract k z)).comp z hr
  have hx : (sphereRetract k z : EuclideanSpace ℝ (Fin (k + 1))) = ‖z‖⁻¹ • z := by
    rw [sphereRetract, dite_eq_right hz]
  have he : (((↑) : HandleSphere (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) ∘ sphereRetract k)
      =ᶠ[𝓝 z] fun y => ‖y‖⁻¹ • y := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hz] with y hy
    change (sphereRetract k y : EuclideanSpace ℝ (Fin (k + 1))) = _
    rw [sphereRetract, dite_eq_right (show y ≠ 0 from hy)]
  have huniq := hc.mfderiv.symm.trans
    ((hD.hasMFDerivAt.congr_of_eventuallyEq he).mfderiv)
  refine injective_sphereTangent k (sphereRetract k z) ?_
  refine (DFunLike.congr_fun huniq _).trans ?_
  change D _ = sphereTangent k (sphereRetract k z) (‖z‖⁻¹ • β)
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have h₁ : ⟪(sphereRetract k z : EuclideanSpace ℝ (Fin (k + 1))),
      (sphereRetract k z : EuclideanSpace ℝ (Fin (k + 1)))⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  have h₂ : z = ‖z‖ • (sphereRetract k z : EuclideanSpace ℝ (Fin (k + 1))) := by
    rw [hx, smul_inv_smul₀ hn]
  have h₃ : ⟪z, α • (sphereRetract k z : EuclideanSpace ℝ (Fin (k + 1))) +
      sphereTangent k (sphereRetract k z) β⟫_ℝ = ‖z‖ * α := by
    conv_lhs => arg 2; rw [h₂]
    rw [real_inner_smul_left, inner_add_right, real_inner_smul_right, h₁, inner_sphereTangent,
      mul_one, add_zero]
  have h₄ : (‖z‖⁻¹ ^ 3 * (‖z‖ * α)) • z =
      (‖z‖⁻¹ * α) • (sphereRetract k z : EuclideanSpace ℝ (Fin (k + 1))) := by
    rw [hx, smul_smul]
    congr 1
    field_simp
  rw [hDv, h₃, h₄, map_smul, smul_add, smul_smul, add_sub_cancel_left]

theorem exists_sphereFrame (a : HandleSphere (k + 1)) :
    ∃ (S : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin k))
      (E : (ℝ × EuclideanSpace ℝ (Fin k)) ≃ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin k)),
      (∀ v, S v = sphereSplit k v) ∧
      (∀ r u, S.symm (E (r, u)) =
        r • (a : EuclideanSpace ℝ (Fin (k + 1))) + sphereTangent k a u) ∧
      (SignType.sign (LinearMap.det (E : ℝ × EuclideanSpace ℝ (Fin k) →ₗ[ℝ]
        ℝ × EuclideanSpace ℝ (Fin k))) : ℤ) = sphereSign k a := by
  have hinj : Injective (sphereSplit k) := fun x y h => by
    refine PiLp.ext fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · exact congrArg Prod.fst h
    · exact congrArg (fun q : ℝ × EuclideanSpace ℝ (Fin k) => q.2 i) h
  let S : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin k) :=
    LinearMap.linearEquivOfInjective (sphereSplit k) hinj (by
      rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin,
        finrank_euclideanSpace_fin, Nat.add_comm])
  let N : ℝ × EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
    (LinearMap.toSpanSingleton ℝ _ (a : EuclideanSpace ℝ (Fin (k + 1)))).coprod
      (sphereTangent k a).toLinearMap
  have hne : LinearMap.det (sphereSplit k ∘ₗ N) ≠ 0 := det_sphereFrame_ne_zero a
  let E := LinearMap.equivOfDetNeZero (sphereSplit k ∘ₗ N) hne
  refine ⟨S, E, fun _ => rfl, fun r u => ?_, rfl⟩
  exact S.symm_apply_eq.2 rfl

end Frame

section Belt

variable {d k : ℕ} {Y : Type u} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y}

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem tubeSign_dual_belt (hk : 2 ≤ k) (hX : IsPoincarePair w U (A : Set Y) (2 * k) z)
    {P Q : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z}
    {T : SurgeryTube P.manifold (k + 1) k} {s : Surgery T Q.manifold}
    {B : CompactManifold.{u} (closedModel (2 * k))}
    {c : RelativeCobordism P.manifold Q.manifold B} (τ : SurgeryTrace T s c)
    (G : NormalBordism P.toNormalMap Q.toNormalMap c) {a : ℝ} (ha : 0 < a)
    (R : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
    (f : FramedTube U P.map k)
    (hf : IsFramedTube P.framing P.degreeOne.orientation (oddCoordinates k) f)
    (h0 : ∀ p, (f p).1.1 = T.toFun (p.1, R (Novikov.HomotopySphere.OddSurgery.Representation.fibreScale a p.2))) (g' : FramedTube U Q.map k)
    (hg' : ∀ p, (g' p).1.1 = s.new (beltMap k ha R p)) (x : HandleSphere (k + 1)) :
    tubeSign Q.degreeOne.orientation (oddCoordinates k) g' x = 1 := by
  set ρ := dualFlip k with hρ
  have hsmall : ∀ v, a * ‖beltBall k a v‖ < 1 := by
    intro v
    have h1 : ‖(Homeomorph.unitBall (ρ v) : EuclideanSpace ℝ (Fin (k + 1)))‖ < 1 :=
      mem_ball_zero_iff.1 (Homeomorph.unitBall (ρ v)).2
    have h2 : ‖beltBall k a v‖ ≤ dualScale a := by
      rw [beltBall, norm_smul, Real.norm_of_nonneg (dualScale_pos ha).le]
      exact mul_le_of_le_one_right (dualScale_pos ha).le h1.le
    refine (mul_le_mul_of_nonneg_left h2 ha.le).trans_lt ?_
    refine (mul_lt_mul_of_pos_left (dualScale_lt_inv ha) ha).trans_eq ?_
    exact mul_inv_cancel₀ ha.ne'
  have hsqrt : ∀ v, 0 < Real.sqrt (1 - a ^ 2 * ‖beltBall k a v‖ ^ 2) := by
    intro v
    refine Real.sqrt_pos.2 ?_
    have h1 := hsmall v
    have h2 : 0 ≤ a * ‖beltBall k a v‖ := mul_nonneg ha.le (norm_nonneg _)
    nlinarith
  have hbpos : ∀ v, ∃ t : ℝ, 0 < t ∧ beltBall k a v = t • ρ v := by
    intro v
    have hq : (0 : ℝ) < 1 + ‖ρ v‖ ^ 2 := by positivity
    refine ⟨dualScale a * (Real.sqrt (1 + ‖ρ v‖ ^ 2))⁻¹,
      mul_pos (dualScale_pos ha) (inv_pos.2 (Real.sqrt_pos.2 hq)), ?_⟩
    rw [mul_smul]
    rfl
  have hbne : ∀ v, v ≠ 0 → beltBall k a v ≠ 0 := by
    intro v hv
    obtain ⟨t, ht, e⟩ := hbpos v
    rw [e]
    exact smul_ne_zero ht.ne' ((map_ne_zero_iff ρ ρ.injective).2 hv)
  let rad : EuclideanSpace ℝ (Fin (k + 1)) → ℝ := fun v =>
    ‖beltBall k a v‖ / Real.sqrt (1 - a ^ 2 * ‖beltBall k a v‖ ^ 2)
  have radpos : ∀ v, v ≠ 0 → 0 < rad v := fun v hv =>
    div_pos (norm_pos_iff.2 (hbne v hv)) (hsqrt v)
  have hs : 0 < dualScale a := dualScale_pos ha
  have hsa : a * dualScale a < 1 :=
    (mul_lt_mul_of_pos_left (dualScale_lt_inv ha) ha).trans_eq (mul_inv_cancel₀ ha.ne')
  have hcoef : 0 ≤ 1 - a ^ 2 * dualScale a ^ 2 := by
    have h1 : 0 ≤ a * dualScale a := (mul_pos ha hs).le
    nlinarith
  have hrad : rad = fun v => Real.sqrt (dualScale a ^ 2 * ‖v‖ ^ 2 /
      (1 + (1 - a ^ 2 * dualScale a ^ 2) * ‖v‖ ^ 2)) := by
    funext v
    have hq : (0 : ℝ) < 1 + ‖v‖ ^ 2 := by positivity
    have hb : ‖beltBall k a v‖ ^ 2 = dualScale a ^ 2 * ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2) := by
      have e : (Homeomorph.unitBall (ρ v) : EuclideanSpace ℝ (Fin (k + 1))) =
          (Real.sqrt (1 + ‖ρ v‖ ^ 2))⁻¹ • ρ v := rfl
      rw [beltBall, ← hρ, e, ρ.norm_map, norm_smul, norm_smul, norm_inv,
        Real.norm_of_nonneg hs.le, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow,
        inv_pow, Real.sq_sqrt hq.le, ρ.norm_map]
      ring
    have h1 : 0 < 1 - a ^ 2 * ‖beltBall k a v‖ ^ 2 := Real.sqrt_pos.1 (hsqrt v)
    have h2 : ‖beltBall k a v‖ = Real.sqrt (‖beltBall k a v‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm
    change ‖beltBall k a v‖ / Real.sqrt (1 - a ^ 2 * ‖beltBall k a v‖ ^ 2) = _
    conv_lhs => arg 1; rw [h2]
    rw [← Real.sqrt_div' _ h1.le, hb]
    congr 1
    have h3 : (0 : ℝ) < 1 + (1 - a ^ 2 * dualScale a ^ 2) * ‖v‖ ^ 2 :=
      add_pos_of_pos_of_nonneg one_pos (mul_nonneg hcoef (sq_nonneg _))
    have h4 : 1 - a ^ 2 * (dualScale a ^ 2 * ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2)) =
        (1 + (1 - a ^ 2 * dualScale a ^ 2) * ‖v‖ ^ 2) / (1 + ‖v‖ ^ 2) := by
      field_simp
      ring
    rw [h4, div_div_div_cancel_right₀ hq.ne']
  let Ψ : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) →
      HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) := fun p =>
    (sphereRetract k (ρ p.2), rad p.2 • (p.1 : EuclideanSpace ℝ (Fin (k + 1))))
  have hΨ2 : ∀ p : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)), p.2 ≠ 0 →
      (Ψ p).2 ≠ 0 := fun p hp =>
    smul_ne_zero (radpos p.2 hp).ne' (ne_zero_of_mem_unit_sphere p.1)
  have hR0 : ∀ v : EuclideanSpace ℝ (Fin (k + 1)), v ≠ 0 → R (Novikov.HomotopySphere.OddSurgery.Representation.fibreScale a v) ≠ 0 := by
    intro v hv
    rw [Ne, map_eq_zero_iff R R.injective]
    exact smul_ne_zero (inv_ne_zero
      (Novikov.HomotopySphere.OddSurgery.Representation.sqrt_fibreScale_pos a v).ne') hv
  have hTinj := T.isSmoothOpenEmbedding.isOpenEmbedding.injective
  have hmem0 : ∀ p : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)), p.2 ≠ 0 →
      (f p).1.1 ∈ T.complement := by
    rintro p hp ⟨y, hy⟩
    rw [h0] at hy
    exact hR0 p.2 hp (congrArg Prod.snd (hTinj hy)).symm
  have key : ∀ p : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)), ∀ hp : p.2 ≠ 0,
      s.new (beltMap k ha R p) = s.old ⟨(f (Ψ p)).1.1, hmem0 _ (hΨ2 p hp)⟩ := by
    intro p hp
    refine ((s.old_eq_new _ _ _).2 ⟨hbne p.2 hp, sphereRetract k (ρ p.2), ?_, ?_⟩).symm
    · change beltBall k a p.2 = ‖beltBall k a p.2‖ • _
      obtain ⟨t, ht, e⟩ := hbpos p.2
      have hρv : ρ p.2 ≠ 0 := (map_ne_zero_iff ρ ρ.injective).2 hp
      have hr : (sphereRetract k (ρ p.2) : EuclideanSpace ℝ (Fin (k + 1))) =
          ‖ρ p.2‖⁻¹ • ρ p.2 := by
        rw [sphereRetract, dite_eq_right hρv]
      rw [hr, e, norm_smul, Real.norm_of_nonneg ht.le, smul_smul, mul_assoc,
        mul_inv_cancel₀ (norm_ne_zero_iff.2 hρv), mul_one]
    · change (f (Ψ p)).1.1 = T.toFun (sphereRetract k (ρ p.2),
        ‖beltBall k a p.2‖ • (sphereIsometry k R p.1 : EuclideanSpace ℝ (Fin (k + 1))))
      rw [h0, coe_sphereIsometry]
      have h1 : 0 < 1 - a ^ 2 * ‖beltBall k a p.2‖ ^ 2 := Real.sqrt_pos.1 (hsqrt p.2)
      have e : Novikov.HomotopySphere.OddSurgery.Representation.fibreScale a (Ψ p).2 =
          ‖beltBall k a p.2‖ • (p.1 : EuclideanSpace ℝ (Fin (k + 1))) := by
        have hn : ‖(Ψ p).2‖ = rad p.2 := by
          change ‖rad p.2 • (p.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = _
          rw [norm_smul, Real.norm_of_nonneg (radpos p.2 hp).le, norm_eq_of_mem_sphere, mul_one]
        have h2 : 1 + a ^ 2 * rad p.2 ^ 2 = (1 - a ^ 2 * ‖beltBall k a p.2‖ ^ 2)⁻¹ := by
          change 1 + a ^ 2 * (‖beltBall k a p.2‖ /
            Real.sqrt (1 - a ^ 2 * ‖beltBall k a p.2‖ ^ 2)) ^ 2 = _
          have h3 := h1.ne'
          rw [div_pow, Real.sq_sqrt h1.le]
          field_simp
          ring
        change (Real.sqrt (1 + a ^ 2 * ‖(Ψ p).2‖ ^ 2))⁻¹ • (Ψ p).2 = _
        rw [hn, h2, Real.sqrt_inv, inv_inv]
        change Real.sqrt (1 - a ^ 2 * ‖beltBall k a p.2‖ ^ 2) •
          ((‖beltBall k a p.2‖ / Real.sqrt (1 - a ^ 2 * ‖beltBall k a p.2‖ ^ 2)) •
            (p.1 : EuclideanSpace ℝ (Fin (k + 1)))) = _
        rw [smul_smul, mul_div_cancel₀ _ (hsqrt p.2).ne']
      rw [e, map_smul]
  set e1 : EuclideanSpace ℝ (Fin (k + 1)) := (basePoint k).1 with he1d
  have he1 : e1 ≠ 0 := ne_zero_of_mem_unit_sphere (basePoint k)
  have hρ1 : ρ e1 ≠ 0 := (map_ne_zero_iff ρ ρ.injective).2 he1
  set p₀ : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) := (x, e1) with hp₀
  set x' : HandleSphere (k + 1) := sphereRetract k (ρ e1) with hx'
  obtain ⟨dr, Dr, hdr, hDr, hDrv⟩ := hasFDerivAt_sqrt_ratio
    (V := EuclideanSpace ℝ (Fin (k + 1))) hs hcoef he1
  rw [← hrad] at hDr
  set Dret : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) (𝓡 (k + 1 - 1)) (sphereRetract k) (ρ e1)
    with hDret
  let ρL : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
    ρ.toContinuousLinearEquiv
  have h₁ : HasMFDerivAt (tubeModel (k + 1) k) (𝓡 (k + 1 - 1))
      (fun p => sphereRetract k (ρ p.2)) p₀
      ((Dret.comp ρL).comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin k))
        (EuclideanSpace ℝ (Fin (k + 1))))) := by
    have hr : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) (𝓡 (k + 1 - 1)) (sphereRetract k)
        (ρ e1) Dret :=
      ((contMDiffAt_sphereRetract (k := k) hρ1).mdifferentiableAt (by simp)).hasMFDerivAt
    have hρd : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) ρ e1 ρL :=
      (ρL.hasFDerivAt).hasMFDerivAt
    exact (hr.comp e1 hρd).comp p₀ (hasMFDerivAt_snd (I := 𝓡 (k + 1 - 1))
      (I' := 𝓡 (k + 1)) p₀)
  have hradm : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) 𝓘(ℝ) rad e1 :=
    hDr.differentiableAt.mdifferentiableAt
  have hsm : MDifferentiableAt (tubeModel (k + 1) k) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
      (fun p : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) =>
        rad p.2 • (p.1 : EuclideanSpace ℝ (Fin (k + 1)))) p₀ :=
    (hradm.comp p₀ (mdifferentiableAt_snd (I := 𝓡 (k + 1 - 1)) (I' := 𝓡 (k + 1)))).smul
      ((hasMFDerivAt_sphereVal x).mdifferentiableAt.comp p₀
        (mdifferentiableAt_fst (I := 𝓡 (k + 1 - 1)) (I' := 𝓡 (k + 1))))
  set D₂ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (k + 1)) :=
    mfderiv (tubeModel (k + 1) k) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
      (fun p : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) =>
        rad p.2 • (p.1 : EuclideanSpace ℝ (Fin (k + 1)))) p₀ with hD₂
  have h₂ : ∀ (u : EuclideanSpace ℝ (Fin k)) (v : EuclideanSpace ℝ (Fin (k + 1))),
      D₂ (u, v) = rad e1 • sphereTangent k x u + Dr v • (x : EuclideanSpace ℝ (Fin (k + 1))) := by
    intro u v
    have ha' : HasMFDerivAt (𝓡 (k + 1 - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
        (fun y : HandleSphere (k + 1) => rad e1 • (y : EuclideanSpace ℝ (Fin (k + 1)))) x
        (rad e1 • sphereTangent k x) := (hasMFDerivAt_sphereVal x).const_smul (rad e1)
    have hb' : HasMFDerivAt (𝓡 (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
        (fun y : EuclideanSpace ℝ (Fin (k + 1)) => rad y • (x : EuclideanSpace ℝ (Fin (k + 1)))) e1
        (Dr.smulRight (x : EuclideanSpace ℝ (Fin (k + 1)))) :=
      (hDr.smul_const (x : EuclideanSpace ℝ (Fin (k + 1)))).hasMFDerivAt
    have h := mfderiv_prod_eq_add_comp (I := 𝓡 (k + 1 - 1)) (I' := 𝓡 (k + 1)) (p := p₀) hsm
    have h' : D₂ = (rad e1 • sphereTangent k x).comp (ContinuousLinearMap.fst ℝ
          (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin (k + 1)))) +
        (Dr.smulRight (x : EuclideanSpace ℝ (Fin (k + 1)))).comp (ContinuousLinearMap.snd ℝ
          (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin (k + 1)))) := by
      refine h.trans ?_
      rw [ha'.mfderiv, hb'.mfderiv]
      rfl
    rw [h']
    rfl
  set C : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)) :=
    ((Dret.comp ρL).comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin k))
      (EuclideanSpace ℝ (Fin (k + 1))))).prod D₂ with hC
  have hΨd : HasMFDerivAt (tubeModel (k + 1) k) (tubeModel (k + 1) k) Ψ p₀ C :=
    h₁.prodMk hsm.hasMFDerivAt
  have hfd : IsLocalDiffeomorph (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞
      fun p => (f p).1.1 := hf.isSmoothOpenEmbedding.isLocalDiffeomorph
  have hgd : IsLocalDiffeomorph (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞
      fun p => (g' p).1.1 := by
    have hbelt := isSmoothOpenEmbedding_beltMap k ha R
    rw [show (fun p => (g' p).1.1) = s.new ∘ beltMap k ha R from funext hg']
    exact fun p => IsLocalDiffeomorphAt.comp (hf := hbelt.isLocalDiffeomorph p)
      (hg := s.new_isSmoothOpenEmbedding.isLocalDiffeomorph _)
  set y : T.complement := ⟨(f (Ψ p₀)).1.1, hmem0 _ (hΨ2 p₀ he1)⟩ with hy
  let H : P.manifold → Q.manifold := extend (Subtype.val : T.complement → P.manifold) s.old
    (fun _ => s.old y)
  have hH : H ∘ (Subtype.val : T.complement → P.manifold) = s.old :=
    funext fun m => by
      change extend (Subtype.val : T.complement → P.manifold) s.old (fun _ => s.old y) m.1 = _
      exact Subtype.val_injective.extend_apply s.old _ m
  have hold := s.old_isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff
  have hHs : MDifferentiableAt (manifoldModel (2 * k + 1)) (manifoldModel (2 * k + 1)) H y.1 := by
    refine ((contMDiffAt_subtype_iff (U := T.complement) (x := y) (f := H)
      (I := manifoldModel (2 * k + 1)) (I' := manifoldModel (2 * k + 1)) (n := ∞)).1 ?_).mdifferentiableAt
        (by simp)
    change ContMDiffAt _ _ ∞ (H ∘ (Subtype.val : T.complement → P.manifold)) y
    rw [hH]
    exact hold y
  set Dold : (Fin (2 * k + 1) → ℝ) →L[ℝ] (Fin (2 * k + 1) → ℝ) :=
    mfderiv (manifoldModel (2 * k + 1)) (manifoldModel (2 * k + 1)) s.old y with hDold
  have hHd : (show (Fin (2 * k + 1) → ℝ) →L[ℝ] (Fin (2 * k + 1) → ℝ) from
      mfderiv (manifoldModel (2 * k + 1)) (manifoldModel (2 * k + 1)) H y.1) = Dold := by
    have hv : MDifferentiableAt (manifoldModel (2 * k + 1)) (manifoldModel (2 * k + 1))
        (Subtype.val : T.complement → P.manifold) y :=
      (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
    have hc := mfderiv_comp y (g := H) (f := (Subtype.val : T.complement → P.manifold)) hHs hv
    rw [hH] at hc
    refine ContinuousLinearMap.ext fun v => ?_
    refine Eq.trans ?_ (DFunLike.congr_fun hc v).symm
    exact (congrArg _ (Novikov.WallSurgery.Realization.mfderiv_opens_val
      (I := manifoldModel (2 * k + 1)) y v)).symm
  set Df : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ]
      (Fin (2 * k + 1) → ℝ) :=
    mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) (fun p => (f p).1.1) (Ψ p₀)
    with hDf
  have hfun : (fun p => (g' p).1.1) =ᶠ[𝓝 p₀] H ∘ (fun p => (f p).1.1) ∘ Ψ := by
    have ho : IsOpen {p : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) | p.2 ≠ 0} :=
      isOpen_ne_fun continuous_snd continuous_const
    filter_upwards [ho.mem_nhds (show p₀.2 ≠ 0 from he1)] with p hp
    change (g' p).1.1 = H (f (Ψ p)).1.1
    rw [hg', key p hp]
    exact (congrFun hH ⟨_, hmem0 _ (hΨ2 p hp)⟩).symm
  have hDg : (show EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ]
        (Fin (2 * k + 1) → ℝ) from
      mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) (fun p => (g' p).1.1) p₀) =
      Dold.comp (Df.comp C) := by
    have hfm : HasMFDerivAt (tubeModel (k + 1) k) (manifoldModel (2 * k + 1))
        (fun p => (f p).1.1) (Ψ p₀) Df :=
      (hfd.contMDiff.mdifferentiable (by simp) _).hasMFDerivAt
    have h := (hHs.hasMFDerivAt).comp p₀ (hfm.comp p₀ hΨd)
    refine (h.congr_of_eventuallyEq hfun).mfderiv.trans ?_
    rw [← hHd]
    rfl
  have hsign := orientation_sign_surgery (by omega : 1 ≤ k) hX τ G y (hf.isInteriorPoint (Ψ p₀))
    (f (Ψ p₀)) rfl (g' p₀) ((hg' p₀).trans (key p₀ he1))
  obtain ⟨S, E₁, hS₁, hE₁, hsE₁⟩ := exists_sphereFrame x
  obtain ⟨S', E₂, hS₂, hE₂, hsE₂⟩ := exists_sphereFrame x'
  have hSS : S' = S := LinearEquiv.ext fun v => (hS₂ v).trans (hS₁ v).symm
  rw [hSS] at hE₂
  obtain ⟨c₂, hc₂⟩ : ∃ c : ℝ, c = dr * ‖e1‖ := ⟨_, rfl⟩
  have hn1 : 0 < ‖e1‖ := norm_pos_iff.2 he1
  have hc₂pos : 0 < c₂ := hc₂ ▸ mul_pos hdr hn1
  let M : EuclideanSpace ℝ (Fin k) × (ℝ × EuclideanSpace ℝ (Fin k)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin k) × (ℝ × EuclideanSpace ℝ (Fin k)) :=
    (‖e1‖⁻¹ • (LinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin k)) ∘ₗ
        LinearMap.snd ℝ (EuclideanSpace ℝ (Fin k)) (ℝ × EuclideanSpace ℝ (Fin k)))).prod
      ((c₂ • (LinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin k)) ∘ₗ
          LinearMap.snd ℝ (EuclideanSpace ℝ (Fin k)) (ℝ × EuclideanSpace ℝ (Fin k)))).prod
        (rad e1 • LinearMap.fst ℝ (EuclideanSpace ℝ (Fin k)) (ℝ × EuclideanSpace ℝ (Fin k))))
  have hdM : LinearMap.det M = ‖e1‖⁻¹ ^ k * (c₂ * rad e1 ^ k) * (-1) ^ k := by
    have h := det_swap_prod_line (EuclideanSpace ℝ (Fin k)) ‖e1‖⁻¹ c₂ (rad e1) M
      (fun _ _ _ => rfl)
    rwa [finrank_euclideanSpace_fin] at h
  let T0 : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1))) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin k) × (ℝ × EuclideanSpace ℝ (Fin k)) :=
    (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin k))).prodCongr S
  let A₁ : EuclideanSpace ℝ (Fin k) × (ℝ × EuclideanSpace ℝ (Fin k)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin k) × (ℝ × EuclideanSpace ℝ (Fin k)) :=
    LinearMap.id.prodMap (E₁ : ℝ × EuclideanSpace ℝ (Fin k) →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin k))
  let A₂ : EuclideanSpace ℝ (Fin k) × (ℝ × EuclideanSpace ℝ (Fin k)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin k) × (ℝ × EuclideanSpace ℝ (Fin k)) :=
    LinearMap.id.prodMap (E₂.symm : ℝ × EuclideanSpace ℝ (Fin k) →ₗ[ℝ]
      ℝ × EuclideanSpace ℝ (Fin k))
  let Sg : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)) :=
    LinearMap.id.prodMap (ρ.toLinearEquiv : EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (k + 1)))
  have hCeq : C.toLinearMap = ((T0.symm : EuclideanSpace ℝ (Fin k) ×
        (ℝ × EuclideanSpace ℝ (Fin k)) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) ×
          EuclideanSpace ℝ (Fin (k + 1))) ∘ₗ (A₁ ∘ₗ M ∘ₗ A₂) ∘ₗ
        (T0 : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin k) × (ℝ × EuclideanSpace ℝ (Fin k)))) ∘ₗ Sg := by
    refine LinearMap.ext fun ⟨u, v⟩ => ?_
    set q : ℝ × EuclideanSpace ℝ (Fin k) := E₂.symm (S (ρ v)) with hq
    have hρv : ρ v = q.1 • (x' : EuclideanSpace ℝ (Fin (k + 1))) + sphereTangent k x' q.2 := by
      have h := hE₂ q.1 q.2
      rw [Prod.mk.eta, hq, E₂.apply_symm_apply, S.symm_apply_apply] at h
      exact h
    have hfirst : Dret (ρ v) = ‖e1‖⁻¹ • q.2 := by
      have h := mfderiv_sphereRetract (k := k) hρ1 q.1 q.2
      rw [← hx', ← hρv, ρ.norm_map] at h
      exact h
    have hinner : ⟪e1, v⟫_ℝ = ‖e1‖ * q.1 := by
      have hx1 : ρ e1 = ‖e1‖ • (x' : EuclideanSpace ℝ (Fin (k + 1))) := by
        have e : (x' : EuclideanSpace ℝ (Fin (k + 1))) = ‖ρ e1‖⁻¹ • ρ e1 := by
          rw [hx', sphereRetract, dite_eq_right hρ1]
        rw [e, ρ.norm_map, smul_inv_smul₀ hn1.ne']
      have h1 : ⟪(x' : EuclideanSpace ℝ (Fin (k + 1))),
          (x' : EuclideanSpace ℝ (Fin (k + 1)))⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
      rw [← ρ.inner_map_map e1 v, hx1, hρv, real_inner_smul_left, inner_add_right,
        real_inner_smul_right, h1, inner_sphereTangent, mul_one, add_zero]
    have hlast : S.symm (E₁ (c₂ * q.1, rad e1 • u)) =
        rad e1 • sphereTangent k x u + Dr v • (x : EuclideanSpace ℝ (Fin (k + 1))) := by
      rw [hE₁, map_smul, hDrv, hinner, hc₂, mul_assoc]
      exact add_comm _ _
    refine Prod.ext ?_ ?_
    · exact hfirst
    · change D₂ (u, v) = S.symm (E₁ (c₂ * q.1, rad e1 • u))
      rw [h₂, hlast]
  have hdC : LinearMap.det C.toLinearMap =
      LinearMap.det (E₁ : ℝ × EuclideanSpace ℝ (Fin k) →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin k)) *
        LinearMap.det M *
        LinearMap.det (E₂.symm : ℝ × EuclideanSpace ℝ (Fin k) →ₗ[ℝ]
          ℝ × EuclideanSpace ℝ (Fin k)) *
        LinearMap.det (ρ.toLinearEquiv : EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin (k + 1))) := by
    have h := LinearMap.det_conj (A₁ ∘ₗ M ∘ₗ A₂) T0.symm
    rw [LinearEquiv.symm_symm] at h
    have hA₁ : LinearMap.det A₁ = LinearMap.det (E₁ : ℝ × EuclideanSpace ℝ (Fin k) →ₗ[ℝ]
        ℝ × EuclideanSpace ℝ (Fin k)) := by
      refine (LinearMap.det_prodMap _ _).trans ?_
      rw [LinearMap.det_id, one_mul]
    have hA₂ : LinearMap.det A₂ = LinearMap.det (E₂.symm : ℝ × EuclideanSpace ℝ (Fin k) →ₗ[ℝ]
        ℝ × EuclideanSpace ℝ (Fin k)) := by
      refine (LinearMap.det_prodMap _ _).trans ?_
      rw [LinearMap.det_id, one_mul]
    have hSg : LinearMap.det Sg = LinearMap.det (ρ.toLinearEquiv :
        EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1))) := by
      refine (LinearMap.det_prodMap _ _).trans ?_
      rw [LinearMap.det_id, one_mul]
    rw [hCeq, LinearMap.det_comp, h, LinearMap.det_comp, LinearMap.det_comp, hA₁, hA₂, hSg,
      ← mul_assoc (LinearMap.det _) (LinearMap.det M)]
  have hρdet : (-1 : ℝ) ^ k * LinearMap.det (ρ.toLinearEquiv :
      EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1))) = 1 := by
    by_cases hev : Even k
    · have e : (ρ.toLinearEquiv : EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin (k + 1))) = LinearMap.id := by
        rw [hρ, dualFlip, ite_eq_left hev]
        rfl
      rw [e, LinearMap.det_id, hev.neg_one_pow, one_mul]
    · have e : (ρ.toLinearEquiv : EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin (k + 1))) = ((lastReflection k).toLinearEquiv :
            EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1))) := by
        rw [hρ, dualFlip, ite_eq_right hev]
      rw [e, det_lastReflection, (Nat.not_even_iff_odd.1 hev).neg_one_pow]
      norm_num
  have hsC : (SignType.sign (LinearMap.det C.toLinearMap) : ℤ) =
      sphereSign k x * sphereSign k x' := by
    have hpos : 0 < ‖e1‖⁻¹ ^ k * (c₂ * rad e1 ^ k) :=
      mul_pos (pow_pos (inv_pos.2 hn1) k) (mul_pos hc₂pos (pow_pos (radpos e1 he1) k))
    have hinv : SignType.sign (LinearMap.det (E₂.symm : ℝ × EuclideanSpace ℝ (Fin k) →ₗ[ℝ]
        ℝ × EuclideanSpace ℝ (Fin k))) = SignType.sign (LinearMap.det
          (E₂ : ℝ × EuclideanSpace ℝ (Fin k) →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin k))) := by
      rw [LinearEquiv.det_coe_symm]
      rcases lt_trichotomy (LinearMap.det (E₂ : ℝ × EuclideanSpace ℝ (Fin k) →ₗ[ℝ]
        ℝ × EuclideanSpace ℝ (Fin k))) 0 with h | h | h
      · rw [sign_neg h, sign_neg (inv_lt_zero.2 h)]
      · rw [h, inv_zero]
      · rw [sign_pos h, sign_pos (inv_pos.2 h)]
    have he : LinearMap.det C.toLinearMap =
        LinearMap.det (E₁ : ℝ × EuclideanSpace ℝ (Fin k) →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin k)) *
          LinearMap.det (E₂.symm : ℝ × EuclideanSpace ℝ (Fin k) →ₗ[ℝ]
            ℝ × EuclideanSpace ℝ (Fin k)) * (‖e1‖⁻¹ ^ k * (c₂ * rad e1 ^ k)) := by
      rw [hdC, hdM]
      linear_combination (LinearMap.det (E₁ : ℝ × EuclideanSpace ℝ (Fin k) →ₗ[ℝ]
        ℝ × EuclideanSpace ℝ (Fin k)) * (‖e1‖⁻¹ ^ k * (c₂ * rad e1 ^ k)) *
          LinearMap.det (E₂.symm : ℝ × EuclideanSpace ℝ (Fin k) →ₗ[ℝ]
            ℝ × EuclideanSpace ℝ (Fin k))) * hρdet
    rw [he, sign_mul, sign_mul, sign_pos hpos, mul_one, hinv, SignType.coe_mul, hsE₁, hsE₂]
  have hPs := tubeSign_eq_at P.degreeOne.orientation (oddCoordinates k) f hfd (Ψ p₀).1 (Ψ p₀).2
  rw [hf.tubeSign_eq, Prod.mk.eta] at hPs
  have hunit : ∀ b : HandleSphere (k + 1), sphereSign k b * sphereSign k b = 1 := by
    intro b
    refine Int.isUnit_mul_self ?_
    have h := hf.tubeSign_eq b
    unfold tubeSign at h
    dsimp only at h
    exact isUnit_of_dvd_one ⟨_, by rw [← h, mul_comm (_ : ℤ) (sphereSign k b), mul_assoc]⟩
  have hQs := tubeSign_eq_at Q.degreeOne.orientation (oddCoordinates k) g' hgd x e1
  rw [hQs, ← hp₀, hDg]
  let T1 : (Fin (2 * k + 1) → ℝ) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)) :=
    ((oddCoordinates k).symm.trans (tubeSplitEquiv k)).toLinearEquiv
  have hdet : LinearMap.det (tubeSplit k ∘ₗ
        (oddCoordinates k).symm.toContinuousLinearMap.toLinearMap ∘ₗ
          (Dold.comp (Df.comp C)).toLinearMap) =
      LinearMap.det Dold.toLinearMap * (LinearMap.det (tubeSplit k ∘ₗ
        (oddCoordinates k).symm.toContinuousLinearMap.toLinearMap ∘ₗ Df.toLinearMap) *
          LinearMap.det C.toLinearMap) := by
    have e : tubeSplit k ∘ₗ (oddCoordinates k).symm.toContinuousLinearMap.toLinearMap ∘ₗ
          (Dold.comp (Df.comp C)).toLinearMap =
        ((T1 : (Fin (2 * k + 1) → ℝ) →ₗ[ℝ] _) ∘ₗ Dold.toLinearMap ∘ₗ
          (T1.symm : _ →ₗ[ℝ] (Fin (2 * k + 1) → ℝ))) ∘ₗ
            ((tubeSplit k ∘ₗ (oddCoordinates k).symm.toContinuousLinearMap.toLinearMap ∘ₗ
              Df.toLinearMap) ∘ₗ C.toLinearMap) := by
      refine LinearMap.ext fun q => ?_
      change T1 (Dold (Df (C q))) = T1 (Dold (T1.symm (T1 (Df (C q)))))
      rw [T1.symm_apply_apply]
    rw [e, LinearMap.det_comp, LinearMap.det_conj, LinearMap.det_comp]
  rw [hdet, sign_mul, sign_mul, SignType.coe_mul, SignType.coe_mul, hsC]
  change (Q.degreeOne.orientation.sign (g' p₀) : ℤ) *
      (SignType.sign (LinearMap.det Dold.toLinearMap) : ℤ) =
    (P.degreeOne.orientation.sign (f (Ψ p₀)) : ℤ) at hsign
  have hΨ1 : (Ψ p₀).1 = x' := rfl
  rw [hΨ1] at hPs
  have h1 := hunit x
  have h2 := hunit x'
  change 1 = (P.degreeOne.orientation.sign (f (Ψ p₀)) : ℤ) * sphereSign k x' *
    (SignType.sign (LinearMap.det (tubeSplit k ∘ₗ
      (oddCoordinates k).symm.toContinuousLinearMap.toLinearMap ∘ₗ Df.toLinearMap)) : ℤ) at hPs
  set oQ : ℤ := (Q.degreeOne.orientation.sign (g' p₀) : ℤ)
  set oP : ℤ := (P.degreeOne.orientation.sign (f (Ψ p₀)) : ℤ)
  set dO : ℤ := (SignType.sign (LinearMap.det Dold.toLinearMap) : ℤ)
  set dF : ℤ := (SignType.sign (LinearMap.det (tubeSplit k ∘ₗ
    (oddCoordinates k).symm.toContinuousLinearMap.toLinearMap ∘ₗ Df.toLinearMap)) : ℤ)
  linear_combination (sphereSign k x * sphereSign k x * dF * sphereSign k x') *
    hsign - (sphereSign k x * sphereSign k x) * hPs + h1

end Belt

end Novikov.WallSurgery.Odd
