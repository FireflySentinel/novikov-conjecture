module

public import Novikov.WallSurgery.Odd.FingerChart
public import Novikov.WallSurgery.Odd.FingerStraight
public import Novikov.WallSurgery.Immersion.TubeCharts

@[expose] public section

noncomputable section

open Set Function Metric Topology Module
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (sphereClass)
open scoped RealInnerProductSpace

namespace Novikov.WallSurgery.Odd

variable {k : ℕ}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "S" => HandleSphere (k + 1)

theorem coordinateInclusion_initCoords_add (v : F₁) :
    coordinateInclusion k (k + 1) (initCoords k v) + lastCoord k v • pole k = v := by
  ext i
  change (if h : (i : ℕ) < k then (initCoords k v) ⟨i, h⟩ else 0) +
    lastCoord k v * (pole k) i = v i
  have hp : (pole k) i = if i = Fin.last k then 1 else 0 := by
    change (EuclideanSpace.single (Fin.last k) (1 : ℝ)) i = _
    rw [PiLp.single_apply]
  rw [hp]
  by_cases h : (i : ℕ) < k
  · have h' : i ≠ Fin.last k := fun e => by rw [e, Fin.val_last] at h; omega
    rw [dite_eq_left h, ite_eq_right h', mul_zero, add_zero]
    rfl
  · have h' : i = Fin.last k := Fin.ext (by rw [Fin.val_last]; omega)
    rw [dite_eq_right h, ite_eq_left h', mul_one, zero_add, h']
    rfl

theorem lastCoord_coordinateInclusion_zero (x : F₂) :
    lastCoord k (coordinateInclusion k (k + 1) x) = 0 := by
  change (if h : (Fin.last k : ℕ) < k then x ⟨(Fin.last k : ℕ), h⟩ else 0) = 0
  rw [dite_eq_right (by rw [Fin.val_last]; omega)]

theorem initCoords_pole : initCoords k (pole k) = 0 := by
  ext i
  change (EuclideanSpace.single (Fin.last k) (1 : ℝ)) i.castSucc = 0
  rw [PiLp.single_apply, ite_eq_right (Fin.castSucc_lt_last i).ne]

theorem lastCoord_pole_one : lastCoord k (pole k) = 1 := by
  change (EuclideanSpace.single (Fin.last k) (1 : ℝ)) (Fin.last k) = 1
  rw [PiLp.single_apply, ite_eq_left rfl]

def joinCoords (k : ℕ) : (EuclideanSpace ℝ (Fin k) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1)) where
  toFun p := coordinateInclusion k (k + 1) p.1 + p.2 • pole k
  map_add' p q := by
    rw [Prod.fst_add, Prod.snd_add, map_add, add_smul]
    abel
  map_smul' c p := by
    rw [Prod.smul_fst, Prod.smul_snd, map_smul, smul_assoc, RingHom.id_apply, smul_add]
  invFun v := (initCoords k v, lastCoord k v)
  left_inv p := by
    refine Prod.ext ?_ ?_
    · change initCoords k (coordinateInclusion k (k + 1) p.1 + p.2 • pole k) = p.1
      rw [map_add, map_smul, initCoords_coordinateInclusion, initCoords_pole, smul_zero, add_zero]
    · change lastCoord k (coordinateInclusion k (k + 1) p.1 + p.2 • pole k) = p.2
      rw [map_add, map_smul, lastCoord_coordinateInclusion_zero, lastCoord_pole_one, zero_add,
        smul_eq_mul, mul_one]
  right_inv v := coordinateInclusion_initCoords_add v

def flipCoords (k : ℕ) : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin k) :=
  (joinCoords k).symm.trans
    ((LinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin k)) ℝ).trans
      ((LinearEquiv.neg ℝ).prodCongr (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin k)))))

theorem flipCoords_apply (v : F₁) : flipCoords k v = (-lastCoord k v, initCoords k v) := rfl

theorem sphereImage_id_sphere :
    (sphereImage (ContinuousMap.id S) : OAI.Topology.SingularHomology.Homology ℤ S k) =
      sphereClass k := by
  change OAI.Topology.SingularHomology.Homology.map ℤ (ContinuousMap.id S) k (sphereClass k) =
    sphereClass k
  rw [OAI.Topology.SingularHomology.Homology.map_id]
  rfl

theorem det_reflection_orthogonal {v : F₁} (hv : v ≠ 0) :
    LinearMap.det ((ℝ ∙ v)ᗮ.reflection.toLinearEquiv : F₁ →ₗ[ℝ] F₁) = -1 := by
  have h := Submodule.det_reflection (ℝ ∙ v)ᗮ
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at h
  exact h

theorem exists_sphere_isometry (hk : 2 ≤ k) (ε : ℤˣ) {v : F₁} (hv : v ≠ 0) :
    ∃ τ : F₁ ≃ₗᵢ[ℝ] F₁,
      (sphereImage (sphereIso τ) : OAI.Topology.SingularHomology.Homology ℤ S k) =
        (ε : ℤ) • sphereClass k ∧ LinearMap.det (τ.toLinearEquiv : F₁ →ₗ[ℝ] F₁) = (ε : ℤ) ∧
      (∀ x, ⟪v, x⟫ = 0 → τ x = x) ∧ ∀ y, τ (τ y) = y := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · refine ⟨LinearIsometryEquiv.refl ℝ F₁, ?_, ?_, fun _ _ => rfl, fun _ => rfl⟩
    · rw [Units.val_one, one_smul]
      exact sphereImage_id_sphere
    · rw [Units.val_one, Int.cast_one]
      exact LinearMap.det_id
  · refine ⟨(ℝ ∙ v)ᗮ.reflection, ?_, ?_, fun x hx => ?_,
      fun y => Submodule.reflection_reflection _ y⟩
    · rw [Units.val_neg, Units.val_one, neg_smul, one_smul, ← sphereImage_id_sphere]
      exact sphereImage_comp_reflection (le_trans one_le_two hk) v hv (ContinuousMap.id S)
        (sphereIso (ℝ ∙ v)ᗮ.reflection) fun _ => rfl
    · rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      exact det_reflection_orthogonal hv
    · exact Submodule.reflection_mem_subspace_eq_self
        (Submodule.mem_orthogonal_singleton_iff_inner_right.2 hx)

theorem det_swap_factor :
    LinearMap.det ((LinearEquiv.prodComm ℝ F₂ F₂ : (F₂ × F₂) ≃ₗ[ℝ] F₂ × F₂) :
      F₂ × F₂ →ₗ[ℝ] F₂ × F₂) = (-1) ^ k := by
  let C : (F₂ × F₂) ≃ₗ[ℝ] F₂ × F₂ :=
    { toFun := fun p => (p.1 + p.2, p.1 - p.2)
      map_add' := fun p q => Prod.ext (add_add_add_comm _ _ _ _) (add_sub_add_comm _ _ _ _)
      map_smul' := fun c p => Prod.ext (smul_add _ _ _).symm (smul_sub _ _ _).symm
      invFun := fun p => ((2 : ℝ)⁻¹ • (p.1 + p.2), (2 : ℝ)⁻¹ • (p.1 - p.2))
      left_inv := fun p => Prod.ext (by module) (by module)
      right_inv := fun p => Prod.ext (by module) (by module) }
  have h : ((LinearEquiv.prodComm ℝ F₂ F₂ : (F₂ × F₂) ≃ₗ[ℝ] F₂ × F₂) :
      F₂ × F₂ →ₗ[ℝ] F₂ × F₂) = (C.symm : F₂ × F₂ →ₗ[ℝ] F₂ × F₂) ∘ₗ
      (LinearMap.id.prodMap ((-1 : ℝ) • LinearMap.id)) ∘ₗ (C : F₂ × F₂ →ₗ[ℝ] F₂ × F₂) := by
    refine LinearMap.ext fun p => (C.eq_symm_apply).2 ?_
    refine Prod.ext (add_comm _ _) ?_
    change p.2 - p.1 = (-1 : ℝ) • (p.1 - p.2)
    module
  rw [h]
  refine (LinearMap.det_conj _ C.symm).trans ?_
  rw [LinearMap.det_prodMap, LinearMap.det_id, LinearMap.det_smul, LinearMap.det_id,
    finrank_euclideanSpace_fin, one_mul, mul_one]

def crossCoords (k : ℕ) : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1))) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)) :=
  (LinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin k)) ∘ₗ LinearMap.id ∘ₗ 0).smulRight 0 +
    ((initCoords k).toLinearMap ∘ₗ LinearMap.snd ℝ _ _).prod
      ((coordinateInclusion k (k + 1)).toLinearMap ∘ₗ LinearMap.fst ℝ _ _ -
        ((lastCoord k).toLinearMap ∘ₗ LinearMap.snd ℝ _ _).smulRight (pole k))

theorem crossCoords_apply (x : F₂) (v : F₁) :
    crossCoords k (x, v) =
      (initCoords k v, coordinateInclusion k (k + 1) x - lastCoord k v • pole k) := by
  refine Prod.ext ?_ ?_
  · change _ • (0 : F₂) + initCoords k v = _
    rw [smul_zero, zero_add]
  · change _ • (0 : F₁) + (coordinateInclusion k (k + 1) x - lastCoord k v • pole k) = _
    rw [smul_zero, zero_add]

theorem det_crossCoords : LinearMap.det (crossCoords k) = (-1) ^ (k + 1) := by
  let G : (F₂ × F₁) ≃ₗ[ℝ] (F₂ × F₂) × ℝ :=
    ((LinearEquiv.refl ℝ F₂).prodCongr (joinCoords k).symm).trans
      (LinearEquiv.prodAssoc ℝ F₂ F₂ ℝ).symm
  have h : crossCoords k = (G.symm : (F₂ × F₂) × ℝ →ₗ[ℝ] F₂ × F₁) ∘ₗ
      (((LinearEquiv.prodComm ℝ F₂ F₂ : (F₂ × F₂) ≃ₗ[ℝ] F₂ × F₂) :
        F₂ × F₂ →ₗ[ℝ] F₂ × F₂).prodMap ((-1 : ℝ) • LinearMap.id)) ∘ₗ
      (G : F₂ × F₁ →ₗ[ℝ] (F₂ × F₂) × ℝ) := by
    refine LinearMap.ext fun p => (G.eq_symm_apply).2 ?_
    obtain ⟨x, v⟩ := p
    rw [crossCoords_apply]
    refine Prod.ext (Prod.ext rfl ?_) ?_
    · change initCoords k (coordinateInclusion k (k + 1) x - lastCoord k v • pole k) = x
      rw [map_sub, map_smul, initCoords_coordinateInclusion, initCoords_pole, smul_zero, sub_zero]
    · change lastCoord k (coordinateInclusion k (k + 1) x - lastCoord k v • pole k) =
        (-1 : ℝ) • lastCoord k v
      rw [map_sub, map_smul, lastCoord_coordinateInclusion_zero, lastCoord_pole_one, zero_sub,
        smul_eq_mul, mul_one, neg_one_smul]
  rw [h]
  refine (LinearMap.det_conj _ G.symm).trans ?_
  rw [LinearMap.det_prodMap, det_swap_factor, LinearMap.det_smul, LinearMap.det_id, finrank_self,
    pow_one, mul_one, pow_succ]

structure IsFingerFrame (ℓ : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
    (m : EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin k)) (ε : ℤˣ) : Prop where
  det : LinearMap.det (fingerTransition m ℓ) < 0
  base : ∃ e' : EuclideanSpace ℝ (Fin k), ‖e'‖ = 1 ∧ ℓ (e', 0) = (basePoint k).1
  mbase : m (basePoint k).1 = (-1, 0)
  iso : ∃ τ : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)),
    (∀ x u, ℓ (x, u) = τ (coordinateInclusion k (k + 1) x + u • pole k)) ∧
      (sphereImage (sphereIso τ) :
        OAI.Topology.SingularHomology.Homology ℤ (HandleSphere (k + 1)) k) =
          (ε : ℤ) • sphereClass k
  miso : ∃ R : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)),
    (∀ y, m.symm (-lastCoord k y, initCoords k y) = R y) ∧
      (sphereImage (sphereIso R) :
        OAI.Topology.SingularHomology.Homology ℤ (HandleSphere (k + 1)) k) =
          ((-1) ^ k * (ε : ℤ)) • sphereClass k

theorem exists_fingerFrame_det (hk : 2 ≤ k) (ε : ℤˣ) :
    ∃ (ℓ : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
      (m : EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin k)),
      IsFingerFrame ℓ m ε ∧ ∃ τ : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ (Fin (k + 1)),
        LinearMap.det (τ.toLinearEquiv : EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin (k + 1))) = (ε : ℤ) ∧
        ∀ x u, ℓ (x, u) = τ (coordinateInclusion k (k + 1) x + u • pole k) := by
  set e₀ : F₁ := (basePoint k).1 with he₀
  have he₀' : e₀ = EuclideanSpace.single 0 1 := rfl
  set e' : F₂ := EuclideanSpace.single ⟨0, by omega⟩ 1 with he'
  have he'1 : ‖e'‖ = 1 := by rw [he', PiLp.norm_single, norm_one]
  have hincl : coordinateInclusion k (k + 1) e' = e₀ := by
    rw [he₀']
    ext i
    change (if h : (i : ℕ) < k then e' ⟨i, h⟩ else 0) =
      (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ)) i
    by_cases h : (i : ℕ) < k
    · rw [dite_eq_left h, he', PiLp.single_apply, PiLp.single_apply]
      simp only [Fin.ext_iff, Fin.val_zero]
    · have h3 : i ≠ 0 := fun h3 => h (by rw [h3, Fin.val_zero]; omega)
      rw [dite_eq_right h, PiLp.single_apply, ite_eq_right h3]
  have he₀n : ‖e₀‖ = 1 := by rw [he₀', PiLp.norm_single, norm_one]
  have hpn : ‖pole k‖ = 1 := by
    change ‖EuclideanSpace.single (Fin.last k) (1 : ℝ)‖ = 1
    rw [PiLp.norm_single, norm_one]
  have hpe : ⟪pole k, e₀⟫ = 0 := by
    rw [← hincl]
    change ⟪EuclideanSpace.single (Fin.last k) (1 : ℝ), _⟫ = 0
    rw [EuclideanSpace.inner_single_left, map_one, one_mul]
    exact lastCoord_coordinateInclusion_zero e'
  have hp0 : pole k ≠ 0 := norm_ne_zero_iff.1 (by rw [hpn]; exact one_ne_zero)
  have hne : e₀ - pole k ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [← h, real_inner_self_eq_norm_sq, he₀n, one_pow] at hpe
    exact one_ne_zero hpe
  set e₁ : F₁ := EuclideanSpace.single ⟨1, by omega⟩ 1 with he₁
  have he₁0 : e₁ ≠ 0 := norm_ne_zero_iff.1 (by
    rw [he₁, PiLp.norm_single, norm_one]; exact one_ne_zero)
  have he₁e : ⟪e₁, e₀⟫ = 0 := by
    rw [he₁, he₀', EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_apply,
      ite_eq_right]
    exact fun h => one_ne_zero (congrArg Fin.val h)
  set δ : ℤˣ := (-1) ^ (k + 1) * ε with hδ
  obtain ⟨τ, hτ1, hτ2, hτ3, -⟩ := exists_sphere_isometry hk ε hp0
  obtain ⟨ρ, hρ1, hρ2, hρ3, hρρ⟩ := exists_sphere_isometry hk δ he₁0
  set σ : F₁ ≃ₗᵢ[ℝ] F₁ := (ℝ ∙ (e₀ - pole k))ᗮ.reflection with hσ
  have hσe : σ e₀ = pole k := Submodule.reflection_sub (he₀n.trans hpn.symm)
  have hρe : ρ e₀ = e₀ := hρ3 _ he₁e
  set ℓ : (F₂ × ℝ) ≃L[ℝ] F₁ :=
    ((joinCoords k).trans τ.toLinearEquiv).toContinuousLinearEquiv with hℓ
  set m : F₁ ≃L[ℝ] ℝ × F₂ :=
    ((ρ.toLinearEquiv.trans σ.toLinearEquiv).trans (flipCoords k)).toContinuousLinearEquiv with hm
  have hmv : ∀ v, m v = (-lastCoord k (σ (ρ v)), initCoords k (σ (ρ v))) := fun v => rfl
  have hℓv : ∀ x u, ℓ (x, u) = τ (coordinateInclusion k (k + 1) x + u • pole k) := fun x u => rfl
  have hρsymm : ∀ y, ρ.symm y = ρ y := fun y => by
    rw [LinearIsometryEquiv.symm_apply_eq, hρρ]
  refine ⟨ℓ, m, ⟨?_, ⟨e', he'1, ?_⟩, ?_, ⟨τ, hℓv, hτ1⟩, ⟨σ.trans ρ, fun y => ?_, ?_⟩⟩,
    τ, hτ2, hℓv⟩
  · have h : fingerTransition m ℓ = (LinearMap.id.prodMap (τ.toLinearEquiv : F₁ →ₗ[ℝ] F₁)) ∘ₗ
        crossCoords k ∘ₗ (LinearMap.id.prodMap
          ((σ.toLinearEquiv : F₁ →ₗ[ℝ] F₁) ∘ₗ (ρ.toLinearEquiv : F₁ →ₗ[ℝ] F₁))) := by
      refine LinearMap.ext fun p => ?_
      obtain ⟨x, v⟩ := p
      change (initCoords k (σ (ρ v)), ℓ (x, -lastCoord k (σ (ρ v)))) =
        LinearMap.id.prodMap (τ.toLinearEquiv : F₁ →ₗ[ℝ] F₁) (crossCoords k (x, σ (ρ v)))
      rw [crossCoords_apply, hℓv, neg_smul, ← sub_eq_add_neg]
      rfl
    rw [h, LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_prodMap,
      LinearMap.det_id, one_mul, one_mul, LinearMap.det_comp, det_crossCoords, hτ2, hρ2,
      det_reflection_orthogonal hne]
    have h1 : ((δ : ℤ) : ℝ) = (-1) ^ (k + 1) * ((ε : ℤ) : ℝ) := by
      rw [hδ]
      push_cast
      rfl
    have h2 : ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or ε with h | h <;> rw [h] <;> norm_num
    have h3 : ((-1 : ℝ) ^ (k + 1)) * (-1) ^ (k + 1) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [h1]
    have h4 : ((ε : ℤ) : ℝ) * ((-1) ^ (k + 1) * (-1 * ((-1) ^ (k + 1) * ((ε : ℤ) : ℝ)))) =
        -((((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ)) * (((-1 : ℝ) ^ (k + 1)) * (-1) ^ (k + 1))) := by ring
    rw [h4, h2, h3]
    norm_num
  · rw [hℓv, zero_smul, add_zero, hincl]
    exact hτ3 _ hpe
  · change m e₀ = _
    rw [hmv, hρe, hσe, lastCoord_pole_one, initCoords_pole]
  · rw [ContinuousLinearEquiv.symm_apply_eq]
    have h : σ (ρ (ρ (σ y))) = y := by
      rw [hρρ]
      exact Submodule.reflection_reflection _ y
    change (-lastCoord k y, initCoords k y) = m (ρ (σ y))
    rw [hmv, h]
  · have h : (sphereImage (sphereIso (σ.trans ρ)) :
        OAI.Topology.SingularHomology.Homology ℤ S k) = -sphereImage (sphereIso ρ) :=
      sphereImage_comp_reflection (le_trans one_le_two hk) _ hne (sphereIso ρ) (sphereIso σ)
        fun _ => rfl
    rw [h, hρ1, ← neg_smul, hδ]
    congr 1
    push_cast
    rw [pow_succ]
    ring

theorem exists_fingerFrame (hk : 2 ≤ k) (ε : ℤˣ) :
    ∃ (ℓ : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
      (m : EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin k)),
      IsFingerFrame ℓ m ε := by
  obtain ⟨ℓ, m, h, -⟩ := exists_fingerFrame_det hk ε
  exact ⟨ℓ, m, h⟩

end Novikov.WallSurgery.Odd
