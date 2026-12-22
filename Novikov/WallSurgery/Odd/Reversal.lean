module

public import Novikov.WallSurgery.Odd.Relations
public import Novikov.HomotopySphere.OddSurgery.Linking.Sphere

@[expose] public section

noncomputable section

open Set Function Metric Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.Wall
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover sphereClass sphereSign sphereSplit
  FramingExtendsIn Orientation)
open Novikov.SmoothCobordism (HandleSphere IsSmoothOpenEmbedding)

universe u v

section Reflection

variable (k : ℕ)

def lastReflection :
    EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    if i = Fin.last k then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

theorem lastReflection_apply (x : EuclideanSpace ℝ (Fin (k + 1))) (i : Fin (k + 1)) :
    lastReflection k x i = if i = Fin.last k then -x i else x i := by
  change (if i = Fin.last k then LinearIsometryEquiv.neg ℝ
    else LinearIsometryEquiv.refl ℝ ℝ) (x i) = _
  split_ifs <;> rfl

theorem lastReflection_lastReflection (x : EuclideanSpace ℝ (Fin (k + 1))) :
    lastReflection k (lastReflection k x) = x := by
  ext i
  simp only [lastReflection_apply]
  split_ifs
  · exact neg_neg _
  · rfl

theorem ofLp_lastReflection (x : EuclideanSpace ℝ (Fin (k + 1))) :
    WithLp.ofLp (lastReflection k x) = reflectionEquiv k (WithLp.ofLp x) := by
  rw [Novikov.HomotopySphere.OddSurgery.reflectionEquiv_apply]
  funext i
  rw [lastReflection_apply]
  by_cases h : i = Fin.last k
  · subst h
    rw [update_self, ite_eq_left rfl]
  · rw [update_of_ne h, ite_eq_right h]

theorem det_lastReflection :
    LinearMap.det ((lastReflection k).toLinearEquiv :
      EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1))) = -1 := by
  have h : ((lastReflection k).toLinearEquiv :
      EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1))) =
      ((WithLp.linearEquiv 2 ℝ (Fin (k + 1) → ℝ)).symm : (Fin (k + 1) → ℝ) →ₗ[ℝ] _) ∘ₗ
        (reflectionEquiv k).toLinearEquiv.toLinearMap ∘ₗ
        ((WithLp.linearEquiv 2 ℝ (Fin (k + 1) → ℝ)).symm.symm : _ →ₗ[ℝ] (Fin (k + 1) → ℝ)) := by
    refine LinearMap.ext fun x => ?_
    change lastReflection k x = WithLp.toLp 2 (reflectionEquiv k (WithLp.ofLp x))
    rw [← ofLp_lastReflection]
  rw [h, LinearMap.det_conj, det_reflectionEquiv]

def sphereReflection : HandleSphere (k + 1) ≃ₘ⟮𝓡 (k + 1 - 1), 𝓡 (k + 1 - 1)⟯
    HandleSphere (k + 1) :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hm : ∀ z : HandleSphere (k + 1),
      lastReflection k z.1 ∈ sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := fun z => by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]
  have hs : ContMDiff (𝓡 k) (𝓡 k) ∞
      (Set.codRestrict (fun z : HandleSphere (k + 1) => lastReflection k z.1) _ hm) :=
    ((lastReflection k).toContinuousLinearEquiv.contDiff.contMDiff.comp
      contMDiff_coe_sphere).codRestrict_sphere hm
  { toFun := Set.codRestrict (fun z : HandleSphere (k + 1) => lastReflection k z.1) _ hm
    invFun := Set.codRestrict (fun z : HandleSphere (k + 1) => lastReflection k z.1) _ hm
    left_inv := fun z => Subtype.ext (lastReflection_lastReflection k z.1)
    right_inv := fun z => Subtype.ext (lastReflection_lastReflection k z.1)
    contMDiff_toFun := hs
    contMDiff_invFun := hs }

theorem coe_sphereReflection (z : HandleSphere (k + 1)) :
    (sphereReflection k z).1 = lastReflection k z.1 := rfl

theorem sphereReflection_basePoint (hk : 1 ≤ k) : sphereReflection k (basePoint k) = basePoint k := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  rw [coe_sphereReflection, lastReflection_apply]
  split_ifs with h
  · have h0 : (basePoint k).1 i = 0 := by
      subst h
      change (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ)) (Fin.last k) = 0
      rw [PiLp.single_apply, ite_eq_right]
      exact fun e => by
        have := congrArg Fin.val e
        simp at this
        omega
    rw [h0, neg_zero]
  · rfl

theorem homology_sphereReflection (hk : 1 ≤ k) (c : Homology ℤ (HandleSphere (k + 1)) k) :
    (inducedMap ℤ (⟨sphereReflection k, (sphereReflection k).continuous⟩ :
      C(HandleSphere (k + 1), HandleSphere (k + 1)))).homologyMap k c = -c := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
  have hne : ∀ z : HandleSphere (d + 1 + 1), WithLp.ofLp z.1 ≠ 0 := fun z h => by
    have h0 : z.1 = 0 := (WithLp.ofLp_eq_zero 2).1 h
    exact ne_zero_of_mem_unit_sphere z h0
  let j : C(HandleSphere (d + 1 + 1), puncturedSpace (Fin (d + 1 + 1) → ℝ)) :=
    ⟨fun z => ⟨WithLp.ofLp z.1, hne z⟩,
      ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val).subtype_mk _⟩
  have hn : ∀ v : puncturedSpace (Fin (d + 1 + 1) → ℝ),
      ‖(WithLp.toLp 2 v.1 : EuclideanSpace ℝ (Fin (d + 1 + 1)))‖ ≠ 0 := fun v h =>
    v.2 ((WithLp.toLp_eq_zero 2).1 (norm_eq_zero.1 h))
  have hr : Continuous fun v : puncturedSpace (Fin (d + 1 + 1) → ℝ) =>
      (WithLp.toLp 2 v.1 : EuclideanSpace ℝ (Fin (d + 1 + 1))) :=
    (PiLp.continuous_toLp 2 _).comp continuous_subtype_val
  have hmem : ∀ v : puncturedSpace (Fin (d + 1 + 1) → ℝ),
      ‖(WithLp.toLp 2 v.1 : EuclideanSpace ℝ (Fin (d + 1 + 1)))‖⁻¹ • WithLp.toLp 2 v.1 ∈
        sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 1))) 1 := fun v => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hn v)]
  have hcont : Continuous fun v : puncturedSpace (Fin (d + 1 + 1) → ℝ) =>
      ‖(WithLp.toLp 2 v.1 : EuclideanSpace ℝ (Fin (d + 1 + 1)))‖⁻¹ • WithLp.toLp 2 v.1 :=
    (hr.norm.inv₀ hn).smul hr
  let r : C(puncturedSpace (Fin (d + 1 + 1) → ℝ), HandleSphere (d + 1 + 1)) :=
    ⟨fun v => ⟨_, hmem v⟩, hcont.subtype_mk _⟩
  have hrj : r.comp j = ContinuousMap.id _ := ContinuousMap.ext fun z => Subtype.ext (by
    change ‖(WithLp.toLp 2 (WithLp.ofLp z.1) : EuclideanSpace ℝ (Fin (d + 1 + 1)))‖⁻¹ •
      WithLp.toLp 2 (WithLp.ofLp z.1) = z.1
    rw [WithLp.toLp_ofLp, norm_eq_of_mem_sphere, inv_one, one_smul])
  have inj : ∀ x : Homology ℤ (HandleSphere (d + 1 + 1)) (d + 1),
      (inducedMap ℤ r).homologyMap (d + 1) ((inducedMap ℤ j).homologyMap (d + 1) x) = x := by
    intro x
    rw [← LinearMap.comp_apply, ← ChainMap.homologyMap_comp, ← inducedMap_comp, hrj,
      inducedMap_id, ChainMap.homologyMap_id, LinearMap.id_apply]
  have hcomm : j.comp ⟨sphereReflection (d + 1), (sphereReflection (d + 1)).continuous⟩ =
      (puncturedMap (reflectionEquiv (d + 1))).comp j :=
    ContinuousMap.ext fun z => Subtype.ext (ofLp_lastReflection (d + 1) z.1)
  have key : (inducedMap ℤ j).homologyMap (d + 1)
      ((inducedMap ℤ (⟨sphereReflection (d + 1), (sphereReflection (d + 1)).continuous⟩ :
        C(HandleSphere (d + 1 + 1), HandleSphere (d + 1 + 1)))).homologyMap (d + 1) c) =
      (inducedMap ℤ j).homologyMap (d + 1) (-c) := by
    rw [← LinearMap.comp_apply, ← ChainMap.homologyMap_comp, ← inducedMap_comp, hcomm,
      inducedMap_comp, ChainMap.homologyMap_comp, LinearMap.comp_apply, map_neg]
    exact puncturedReflection_top d _
  have h := congrArg ((inducedMap ℤ r).homologyMap (d + 1)) key
  rwa [inj, inj] at h

def tubeReflection : (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)))
    ≃ₘ⟮tubeModel (k + 1) k, tubeModel (k + 1) k⟯
      (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) :=
  (sphereReflection k).prodCongr (lastReflection k).toContinuousLinearEquiv.toDiffeomorph

def tubeReflectionMap : C(HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)),
    HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) :=
  ⟨tubeReflection k, (tubeReflection k).continuous⟩

theorem tubeReflectionMap_apply (a : HandleSphere (k + 1)) (b : EuclideanSpace ℝ (Fin (k + 1))) :
    tubeReflectionMap k (a, b) = (sphereReflection k a, lastReflection k b) := rfl

theorem tubeReflectionMap_zero (a : HandleSphere (k + 1)) :
    tubeReflectionMap k (a, 0) = (sphereReflection k a, 0) := by
  rw [tubeReflectionMap_apply, map_zero]

theorem surjective_tubeReflectionMap : Surjective (tubeReflectionMap k) :=
  (tubeReflection k).surjective

theorem tubeReflection_coreSphere :
    (tubeReflectionMap k).comp (coreSphere k) =
      (coreSphere k).comp ⟨sphereReflection k, (sphereReflection k).continuous⟩ :=
  ContinuousMap.ext fun z => tubeReflectionMap_zero k z

theorem tubeReflection_meridian (hk : 1 ≤ k) :
    (tubeReflectionMap k).comp (meridian k) =
      (meridian k).comp ⟨sphereReflection k, (sphereReflection k).continuous⟩ :=
  ContinuousMap.ext fun _ => Prod.ext (sphereReflection_basePoint k hk) rfl

theorem tubeReflection_parallel (hk : 1 ≤ k) :
    (tubeReflectionMap k).comp (parallel k) =
      (parallel k).comp ⟨sphereReflection k, (sphereReflection k).continuous⟩ :=
  ContinuousMap.ext fun _ =>
    Prod.ext rfl (congrArg Subtype.val (sphereReflection_basePoint k hk))

theorem sphereImage_comp_sphereReflection (hk : 1 ≤ k) {Z : Type*} [TopologicalSpace Z]
    (g : C(HandleSphere (k + 1), Z)) :
    (sphereImage (g.comp ⟨sphereReflection k, (sphereReflection k).continuous⟩) :
      Homology ℤ Z k) = -sphereImage g := by
  rw [sphereImage, inducedMap_comp, ChainMap.homologyMap_comp, LinearMap.comp_apply,
    homology_sphereReflection k hk, map_neg]
  rfl

theorem mfderiv_coe_sphereReflection (z : HandleSphere (k + 1))
    (v : EuclideanSpace ℝ (Fin (k + 1 - 1))) :
    (show EuclideanSpace ℝ (Fin (k + 1)) from
      mfderiv (𝓡 (k + 1 - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
        ((↑) : HandleSphere (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) (sphereReflection k z)
        (mfderiv (𝓡 (k + 1 - 1)) (𝓡 (k + 1 - 1)) (sphereReflection k) z v)) =
      lastReflection k (mfderiv (𝓡 (k + 1 - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
        ((↑) : HandleSphere (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) z v) := by
    set R := lastReflection k
    set σ := sphereReflection k
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    have hco : MDifferentiable (𝓡 (k + 1 - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
        ((↑) : HandleSphere (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) :=
      (contMDiff_coe_sphere (m := ∞) (n := k)).mdifferentiable (by simp)
    have h₁ := mfderiv_comp (I' := 𝓡 (k + 1 - 1)) z (hco (σ z))
      (σ.mdifferentiable (by simp) z)
    have h₂ := mfderiv_comp (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))) z
      (R.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.mdifferentiableAt) (hco z)
    have h₃ : ((↑) : HandleSphere (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) ∘ σ =
        R.toContinuousLinearEquiv.toContinuousLinearMap ∘ (↑) := rfl
    rw [h₃, h₂, ContinuousLinearMap.mfderiv_eq] at h₁
    exact (DFunLike.congr_fun h₁ v).symm
end Reflection

section Framed

variable {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type v} [TopologicalSpace Y] {M : Type u}
  [TopologicalSpace M] {U : UniversalCover π Y} {φ : C(M, Y)} {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [IsManifold J ∞ M] {k s : ℕ} {ξ : ProjectionBundle Y}

omit [IsManifold J ∞ M] in
theorem mfderiv_comp_tubeReflection
    (f : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) → M)
    (hf : ContMDiff (tubeModel (k + 1) k) J ∞ f) (z : HandleSphere (k + 1)) :
    ∀ (v' : EuclideanSpace ℝ (Fin (k + 1 - 1))) (e' : EuclideanSpace ℝ (Fin (k + 1))),
      mfderiv (tubeModel (k + 1) k) J (f ∘ tubeReflectionMap k) (z, 0) (v', e') =
        mfderiv (tubeModel (k + 1) k) J f (sphereReflection k z, 0)
          (mfderiv (𝓡 (k + 1 - 1)) (𝓡 (k + 1 - 1)) (sphereReflection k) z v',
            lastReflection k e') := by
    set R := lastReflection k
    set σ := sphereReflection k
    let RR := R.toContinuousLinearEquiv.toContinuousLinearMap
    intro v' e'
    have h₁ : MDifferentiableAt (tubeModel (k + 1) k) (tubeModel (k + 1) k)
        (tubeReflection k) (z, 0) := (tubeReflection k).mdifferentiable (by simp) _
    have h₂ : MDifferentiableAt (tubeModel (k + 1) k) J f (tubeReflection k (z, 0)) :=
      (hf _).mdifferentiableAt (by simp)
    change mfderiv (tubeModel (k + 1) k) J (f ∘ tubeReflection k) (z, 0) (v', e') = _
    rw [mfderiv_comp _ h₂ h₁]
    have h₃ : mfderiv (tubeModel (k + 1) k) (tubeModel (k + 1) k) (tubeReflection k) (z, 0)
        (v', e') = (mfderiv (𝓡 (k + 1 - 1)) (𝓡 (k + 1 - 1)) σ z v', R e') := by
      change mfderiv (tubeModel (k + 1) k) (tubeModel (k + 1) k) (Prod.map σ R) (z, 0) (v', e') = _
      have hR : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) R 0 = RR :=
        RR.mfderiv_eq
      have hR' : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) R 0 := RR.differentiableAt.mdifferentiableAt
      have hP := mfderiv_prodMap (p := (z, (0 : EuclideanSpace ℝ (Fin (k + 1)))))
        (σ.mdifferentiable (by simp) z) hR'
      exact (DFunLike.congr_fun hP (v', e')).trans (Prod.ext rfl (DFunLike.congr_fun hR e'))
    have h₄ : tubeReflection k (z, 0) = (σ z, 0) := tubeReflectionMap_zero k z
    change mfderiv (tubeModel (k + 1) k) J f (tubeReflection k (z, 0))
      (mfderiv (tubeModel (k + 1) k) (tubeModel (k + 1) k) (tubeReflection k) (z, 0) (v', e')) = _
    rw [h₃]
    exact congrArg (fun p => (mfderiv (tubeModel (k + 1) k) J f p :
      EuclideanSpace ℝ (Fin (k + 1 - 1)) × EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] E)
        (mfderiv (𝓡 (k + 1 - 1)) (𝓡 (k + 1 - 1)) σ z v', R e')) h₄
theorem framingExtends_reflection (F : StableFraming J (ξ.pullback φ) s)
    (f : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) → M)
    (hf : ContMDiff (tubeModel (k + 1) k) J ∞ f)
    (β : SphereDatum φ (k + 1)) (hβ : ∀ z, β.sphere z = f (z, 0))
    (h : FramingExtendsIn F f β.disc) :
    ∃ γ : SphereDatum φ (k + 1), (∀ z, γ.sphere z = f (tubeReflectionMap k (z, 0))) ∧
      FramingExtendsIn F (f ∘ tubeReflectionMap k) γ.disc := by
  set R := lastReflection k
  set σ := sphereReflection k
  have hB : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
      R x.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := fun x => by
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.1 x.2
  let B : C(closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
      closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    ⟨fun x => ⟨R x.1, hB x⟩, (R.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨⟨β.sphere.comp ⟨σ, σ.continuous⟩, β.disc.comp B, fun z => β.disc_sphere (σ z)⟩,
    fun z => ?_, ?_⟩
  · rw [tubeReflectionMap_zero]
    exact hβ (σ z)
  obtain ⟨j, Φ, hc, hp, hb, he⟩ := h
  let RR := R.toContinuousLinearEquiv.toContinuousLinearMap
  let L : ((EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1))) ×
      (Fin ξ.amb → ℝ) × (Fin (s + j) → ℝ)) →L[ℝ]
      ((EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1))) ×
      (Fin ξ.amb → ℝ) × (Fin (s + j) → ℝ)) :=
    (RR.prodMap RR).prodMap (ContinuousLinearMap.id ℝ ((Fin ξ.amb → ℝ) × (Fin (s + j) → ℝ)))
  refine ⟨j, fun x => (Φ (B x)).comp L, (hc.comp B.continuous).clm_comp continuous_const,
    fun x h w c => hp (B x) (R h.1, R h.2) w c, fun x => ?_, ?_⟩
  · have hL' : BijOn L {p | ξ.proj (β.disc (B x)) p.2.1 = p.2.1}
        {p | ξ.proj (β.disc (B x)) p.2.1 = p.2.1} := by
      have inv : ∀ q, L (L q) = q := fun q =>
        Prod.ext (Prod.ext (lastReflection_lastReflection k _)
          (lastReflection_lastReflection k _)) rfl
      refine ⟨fun q hq => hq, fun a _ b _ hab => ?_, fun q hq => ⟨L q, hq, inv q⟩⟩
      rw [← inv a, ← inv b, hab]
    exact (hb (B x)).comp hL'
  intro z v r e w c y
  have hD := mfderiv_comp_tubeReflection (J := J) f hf z
  have hι := mfderiv_coe_sphereReflection k z v
  have key := he (σ z) (mfderiv (𝓡 (k + 1 - 1)) (𝓡 (k + 1 - 1)) σ z v) r (R e) w c
  have hy : y = F.toFun (f (σ z, 0))
      (mfderiv (tubeModel (k + 1) k) J f (σ z, 0)
        (mfderiv (𝓡 (k + 1 - 1)) (𝓡 (k + 1 - 1)) σ z v, R e), w,
        fun i => c (Fin.castAdd j i)) := by
    have h0 : (f ∘ tubeReflectionMap k) (z, 0) = f (σ z, 0) :=
      congrArg f (tubeReflectionMap_zero k z)
    dsimp only [y]
    rw [hD, h0]
  rw [hy]
  refine Eq.trans ?_ key
  change Φ (sphereToBall (σ z)) ((R (_ + r • z.1), R e), w, c) = _
  rw [map_add, map_smul, ← hι]
  rfl

omit [IsManifold J ∞ M] in
theorem tubeSign_reflection (o : Orientation J w U φ)
    (e : (Fin (k + (k + 1)) → ℝ) ≃L[ℝ] E) (f : FramedTube U φ k)
    (hf : ContMDiff (tubeModel (k + 1) k) J ∞ fun p => (f p).1.1) (a : HandleSphere (k + 1)) :
    tubeSign o e (f.comp (tubeReflectionMap k)) a = tubeSign o e f (sphereReflection k a) := by
  set σ := sphereReflection k
  set R := lastReflection k
  let Dσ : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    mfderiv (𝓡 (k + 1 - 1)) (𝓡 (k + 1 - 1)) σ a
  let D : HandleSphere (k + 1) →
      EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] E := fun b =>
    mfderiv (tubeModel (k + 1) k) J (fun p => (f p).1.1) (b, 0)
  let D' : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] E :=
    mfderiv (tubeModel (k + 1) k) J (fun p => (f (tubeReflectionMap k p)).1.1) (a, 0)
  let N : HandleSphere (k + 1) →
      ℝ × EuclideanSpace ℝ (Fin k) →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin k) := fun b =>
    sphereSplit k ∘ₗ (LinearMap.toSpanSingleton ℝ _ (b : EuclideanSpace ℝ (Fin (k + 1)))).coprod
      (show EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) from
        mfderiv (𝓡 (k + 1 - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
          ((↑) : HandleSphere (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) b).toLinearMap
  let A : Module.End ℝ (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1))) :=
    tubeSplit k ∘ₗ e.symm.toContinuousLinearMap.toLinearMap ∘ₗ (D (σ a)).toLinearMap
  have hA : (tubeSplit k ∘ₗ e.symm.toContinuousLinearMap.toLinearMap ∘ₗ D'.toLinearMap) =
      A ∘ₗ Dσ.toLinearMap.prodMap
        (R.toLinearEquiv : EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] _) := by
    have h : D' = (D (σ a)).comp
        (Dσ.prodMap R.toContinuousLinearEquiv.toContinuousLinearMap) :=
      ContinuousLinearMap.ext fun p =>
        mfderiv_comp_tubeReflection (J := J) (fun p => (f p).1.1) hf a p.1 p.2
    rw [h]
    rfl
  have hN : N (σ a) ∘ₗ LinearMap.id.prodMap Dσ.toLinearMap =
      sphereSplit k ∘ₗ (R.toLinearEquiv : EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] _) ∘ₗ
        (LinearMap.toSpanSingleton ℝ _ (a : EuclideanSpace ℝ (Fin (k + 1)))).coprod
          (show EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) from
            mfderiv (𝓡 (k + 1 - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
              ((↑) : HandleSphere (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) a).toLinearMap := by
    refine LinearMap.ext fun p => congrArg (sphereSplit k) ?_
    change p.1 • R a.1 + _ = R (p.1 • a.1 + _)
    rw [map_add, map_smul]
    exact congrArg _ (mfderiv_coe_sphereReflection k a p.2)
  have hinj : Injective (sphereSplit k) := fun x y h => by
    refine PiLp.ext fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · exact congrArg Prod.fst h
    · exact congrArg (fun q : ℝ × EuclideanSpace ℝ (Fin k) => q.2 i) h
  let S : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin k) :=
    LinearMap.linearEquivOfInjective (sphereSplit k) hinj (by
      rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin,
        finrank_euclideanSpace_fin, Nat.add_comm])
  have hR : LinearMap.det (R.toLinearEquiv :
      EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1))) = -1 :=
    det_lastReflection k
  have hdetN : LinearMap.det (N (σ a)) * LinearMap.det Dσ.toLinearMap =
      -LinearMap.det (N a) := by
    have h : N (σ a) ∘ₗ LinearMap.id.prodMap Dσ.toLinearMap =
        (S.toLinearMap ∘ₗ (R.toLinearEquiv : EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] _) ∘ₗ
          S.symm.toLinearMap) ∘ₗ N a := by
      rw [hN]
      refine LinearMap.ext fun p => ?_
      change sphereSplit k (R _) = S (R (S.symm (S _)))
      rw [S.symm_apply_apply]
      rfl
    have h' := congrArg LinearMap.det h
    rw [LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_id, one_mul, LinearMap.det_comp,
      LinearMap.det_conj, hR, neg_one_mul] at h'
    exact h'
  have hDσ : LinearMap.det Dσ.toLinearMap ≠ 0 := by
    have h₁ := mfderiv_comp (I' := 𝓡 (k + 1 - 1)) a
      (σ.mdifferentiable (by simp) (σ a)) (σ.mdifferentiable (by simp) a)
    have h₂ : (σ : HandleSphere (k + 1) → HandleSphere (k + 1)) ∘ σ = id :=
      funext fun b => Subtype.ext (lastReflection_lastReflection k b.1)
    rw [h₂, mfderiv_id] at h₁
    let B : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
      mfderiv (𝓡 (k + 1 - 1)) (𝓡 (k + 1 - 1)) σ (σ a)
    have h₃ : B.toLinearMap ∘ₗ Dσ.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v => (DFunLike.congr_fun h₁ v).symm
    have h₄ := congrArg LinearMap.det h₃
    rw [LinearMap.det_comp, LinearMap.det_id] at h₄
    exact right_ne_zero_of_mul_eq_one h₄
  have hpt : f (tubeReflectionMap k (a, 0)) = f (σ a, 0) :=
    congrArg f (tubeReflectionMap_zero k a)
  change (o.sign (f (tubeReflectionMap k (a, 0))) : ℤ) * (SignType.sign (LinearMap.det (N a)) : ℤ) *
      (SignType.sign (LinearMap.det
        (tubeSplit k ∘ₗ e.symm.toContinuousLinearMap.toLinearMap ∘ₗ D'.toLinearMap)) : ℤ) =
    (o.sign (f (σ a, 0)) : ℤ) * (SignType.sign (LinearMap.det (N (σ a))) : ℤ) *
      (SignType.sign (LinearMap.det A) : ℤ)
  have hN' : LinearMap.det (N a) =
      -(LinearMap.det (N (σ a)) * LinearMap.det Dσ.toLinearMap) := by
    rw [hdetN, neg_neg]
  have hA' : LinearMap.det
      (tubeSplit k ∘ₗ e.symm.toContinuousLinearMap.toLinearMap ∘ₗ D'.toLinearMap) =
      -(LinearMap.det A * LinearMap.det Dσ.toLinearMap) := by
    rw [hA, LinearMap.det_comp, LinearMap.det_prodMap, hR, mul_neg_one, mul_neg]
  have hsq : (SignType.sign (LinearMap.det Dσ.toLinearMap) : ℤ) *
      (SignType.sign (LinearMap.det Dσ.toLinearMap) : ℤ) = 1 := by
    rcases lt_or_gt_of_ne hDσ with h | h
    · rw [sign_neg h]
      rfl
    · rw [sign_pos h]
      rfl
  rw [hpt, hN', hA', Left.sign_neg, Left.sign_neg, sign_mul, sign_mul]
  simp only [SignType.coe_neg, SignType.coe_mul]
  linear_combination ((o.sign (f (σ a, 0)) : ℤ) * (SignType.sign (LinearMap.det (N (σ a))) : ℤ) *
    (SignType.sign (LinearMap.det A) : ℤ)) * hsq

theorem isFramedTube_reflection {F : StableFraming J (ξ.pullback φ) s}
    {o : Orientation J w U φ} {e : (Fin (k + (k + 1)) → ℝ) ≃L[ℝ] E} {f : FramedTube U φ k}
    (h : IsFramedTube F o e f) : IsFramedTube F o e (f.comp (tubeReflectionMap k)) := by
  have hs : ContMDiff (tubeModel (k + 1) k) J ∞ fun p => (f p).1.1 :=
    h.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff
  refine ⟨⟨h.isSmoothOpenEmbedding.isOpenEmbedding.comp
      (tubeReflection k).toHomeomorph.isOpenEmbedding, fun p => ?_⟩,
    fun p => h.isInteriorPoint _, ?_, fun a => ?_⟩
  · exact IsLocalDiffeomorphAt.comp (hf := (tubeReflection k).isLocalDiffeomorph p)
      (hg := h.isSmoothOpenEmbedding.isLocalDiffeomorph _)
  · obtain ⟨β, hβ, hF⟩ := h.framed
    exact framingExtends_reflection F _ hs β hβ hF
  · rw [tubeSign_reflection o e f hs, h.tubeSign_eq]

end Framed

section Reverse

variable {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type v} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover π Y} {ξ : ProjectionBundle Y} {k : ℕ} {z : Chains ℤ U.space (2 * k + 1)}
  {ι : Type*} [Fintype ι] {P : DegreeOneNormalMap.{u} w U A ξ k z}

theorem exists_reverse_tubes (hk : 1 ≤ k) (c : ι → ℤˣ) (f : ι → FramedTube U P.map k)
    (hf : P.IsTubeSystem f) :
    ∃ (g : ι → FramedTube U P.map k) (hg : P.IsTubeSystem g),
      (∀ i, coreClass g i = (c i : ℤ) • coreClass f i) ∧
        ∀ x : ι ⊕ ι → OrientedGroupRing w, x ∈ hg.relations ↔
          (fun t => (((Sum.elim c c t : ℤˣ) : ℤ) : OrientedGroupRing w) * x t) ∈ hf.relations := by
  have choice : ∀ i, ∃ (τ : C(HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)),
      HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))))
      (σ : C(HandleSphere (k + 1), HandleSphere (k + 1))),
      IsFramedTube P.framing P.degreeOne.orientation (oddCoordinates k) ((f i).comp τ) ∧
      Surjective τ ∧ Surjective σ ∧ τ.comp (coreSphere k) = (coreSphere k).comp σ ∧
      τ.comp (meridian k) = (meridian k).comp σ ∧ τ.comp (parallel k) = (parallel k).comp σ ∧
      ∀ (Z : Type max u v) [TopologicalSpace Z] (g : C(HandleSphere (k + 1), Z)),
        (sphereImage (g.comp σ) : Homology ℤ Z k) = (c i : ℤ) • sphereImage g := by
    intro i
    rcases Int.units_eq_one_or (c i) with h | h
    · refine ⟨ContinuousMap.id _, ContinuousMap.id _, hf.framed i, surjective_id, surjective_id,
        rfl, rfl, rfl, fun Z _ g => ?_⟩
      rw [h, Units.val_one, one_smul]
      rfl
    · refine ⟨tubeReflectionMap k, ⟨sphereReflection k, (sphereReflection k).continuous⟩,
        isFramedTube_reflection (hf.framed i), surjective_tubeReflectionMap k,
        (sphereReflection k).surjective, tubeReflection_coreSphere k, tubeReflection_meridian k hk, tubeReflection_parallel k hk,
        fun Z _ g => ?_⟩
      rw [h, Units.val_neg, Units.val_one, neg_one_zsmul]
      exact sphereImage_comp_sphereReflection k hk g
  choose τ σ hfr hsur hsurσ hcore hmer hpar hcl using choice
  set g : ι → FramedTube U P.map k := fun i => (f i).comp (τ i)
  have hrange : ∀ i, (range fun p => (g i p).1.1) = range fun p => (f i p).1.1 := fun i =>
    (hsur i).range_comp fun p => (f i p).1.1
  have hg : P.IsTubeSystem g := ⟨hfr, fun i j hij => by
    change Disjoint (range fun p => (g i p).1.1) (range fun p => (g j p).1.1)
    rw [hrange, hrange]
    exact hf.disjoint hij⟩
  refine ⟨g, hg, fun i => ?_, fun x => ?_⟩
  · change (sphereImage (((f i).comp (τ i)).comp (coreSphere k)) :
      Homology ℤ (Cover U P.map) k) = _
    rw [ContinuousMap.comp_assoc, hcore, ← ContinuousMap.comp_assoc, hcl]
    rfl
  have hC : coreUnion g = coreUnion f := by
    refine iUnion_congr fun i => ?_
    have h : (fun a => (g i (a, 0)).1.1) = (fun a => (f i (a, 0)).1.1) ∘ σ i :=
      funext fun a => congrArg (fun q => (f i q).1.1) (DFunLike.congr_fun (hcore i) a)
    rw [h]
    exact (hsurσ i).range_comp _
  have hb : ∀ t, boundarySpheres g t =
      (boundarySpheres f t).comp (σ (Sum.elim id id t)) := by
    rintro (i | i)
    · change ((f i).comp (τ i)).comp (meridian k) = ((f i).comp (meridian k)).comp (σ i)
      rw [ContinuousMap.comp_assoc, hmer, ← ContinuousMap.comp_assoc]
    · change ((f i).comp (τ i)).comp (parallel k) = ((f i).comp (parallel k)).comp (σ i)
      rw [ContinuousMap.comp_assoc, hpar, ← ContinuousMap.comp_assoc]
  have hg' : ∀ t a, (boundarySpheres g t a).1.1 ∈ (coreUnion f)ᶜ := fun t a =>
    hC ▸ hg.boundary_notMem t a
  rw [DegreeOneNormalMap.IsTubeSystem.relations,
    relationsOff_congr hC hg.boundary_notMem hg', DegreeOneNormalMap.IsTubeSystem.relations,
    mem_relationsOff, mem_relationsOff]
  refine Iff.of_eq (congrArg (· = 0) (Finset.sum_congr rfl fun t _ => ?_))
  have hlift : liftOff (coreUnion f) (boundarySpheres g t) (hg' t) =
      (liftOff (coreUnion f) (boundarySpheres f t) (hf.boundary_notMem t)).comp
        (σ (Sum.elim id id t)) := by
    refine ContinuousMap.ext fun a => Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
    · exact congrArg (fun q : C(HandleSphere (k + 1), Cover U P.map) => (q a).1.1) (hb t)
    · exact congrArg (fun q : C(HandleSphere (k + 1), Cover U P.map) => (q a).1.2) (hb t)
  have hsign : Sum.elim c c t = c (Sum.elim id id t) := by
    rcases t with i | i <;> rfl
  rw [hlift, hcl, hsign, ← zsmul_eq_mul, op_smul, smul_assoc]
  exact smul_comm _ _ _

end Reverse

end Novikov.WallSurgery.Odd
