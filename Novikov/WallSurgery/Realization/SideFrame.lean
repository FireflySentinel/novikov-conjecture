module

public import Novikov.WallSurgery.Realization.SideHomotopy

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module Bundle
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Realization

open Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel IsCorner
  RelativeCobordism)
open Novikov.SmoothCobordism.MorseExistence
open Novikov.WallSurgery.Normal

universe u v

def lastIso (k : ℕ) : ((Fin (k + 1) → ℝ) × ℝ) ≃L[ℝ] Model k :=
  (ContinuousLinearEquiv.refl ℝ (Fin (k + 1) → ℝ)).prodCongr
    (((EuclideanSpace.equiv (Fin 1) ℝ).trans
      (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)).symm)

theorem lastIso_apply {k : ℕ} (a : Fin (k + 1) → ℝ) (r : ℝ) :
    lastIso k (a, r) = (a, r • unitUp) := by
  refine Prod.ext rfl ((eq_smul_unitUp _).trans ?_)
  rfl

theorem lastIso_symm_apply {k : ℕ} (y : Model k) : (lastIso k).symm y = (y.1, y.2 0) :=
  rfl

theorem oneTangent_eq_unitUp (t : unitInterval) (ht : (t : ℝ) < 1) :
    (show EuclideanSpace ℝ (Fin 1) from (1 : TangentSpace (𝓡∂ 1) t)) = unitUp := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have h := dtau_apply_of_lt t ht (1 : TangentSpace (𝓡∂ 1) t)
  have k := mfderiv_subtypeVal_Icc_one (x := (0 : ℝ)) (y := 1) t
  have e : (show EuclideanSpace ℝ (Fin 1) from (1 : TangentSpace (𝓡∂ 1) t)) 0 = 1 :=
    h.symm.trans k
  exact (eq_smul_unitUp _).trans (by rw [e, one_smul])

section Side

variable {k : ℕ} {Y U : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} (c : RelativeCobordism Y U B)

theorem contMDiff_side :
    ContMDiff ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) ∞ c.side :=
  c.side_isSmoothEmbedding.isImmersion.contMDiff

theorem mfderiv_reverse_side (b : B) (z : Fin k → ℝ) (w : EuclideanSpace ℝ (Fin 1)) :
    (show Model k from mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1))
        c.reverse.side (b, 0) (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from (z, w))) =
      mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.side (b, 1)
        (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from
          (z, mfderiv (𝓡∂ 1) (𝓡∂ 1) unitInterval.symm (0 : unitInterval) w)) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have ds : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) unitInterval.symm (0 : unitInterval) :=
    (Novikov.SmoothCobordism.contMDiff_unitInterval_symm _).mdifferentiableAt hn
  have s0 : unitInterval.symm (0 : unitInterval) = 1 := unitInterval.symm_zero
  have d : MDifferentiableAt ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.side
      (b, unitInterval.symm 0) := (contMDiff_side c).mdifferentiableAt hn
  have P := HasMFDerivAt.prodMap (p := (b, (0 : unitInterval)))
    (mdifferentiableAt_id (I := closedModel k) (x := b)).hasMFDerivAt ds.hasMFDerivAt
  have h := (d.hasMFDerivAt.comp (b, (0 : unitInterval)) P).mfderiv
  have v := DFunLike.congr_fun h (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from (z, w))
  refine v.trans ?_
  have bs : ∀ q : B × unitInterval, q = (b, 1) → ∀ w : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1),
      (show Model k from mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.side q w) =
        mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.side (b, 1) w := by
    rintro q rfl w
    rfl
  refine (bs (b, unitInterval.symm 0) (by rw [s0]) _).trans ?_
  refine congrArg (fun u : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) => (show Model k from
    mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.side (b, 1) u))
    (Prod.ext ?_ rfl)
  change mfderiv (closedModel k) (closedModel k) (id : B → B) b z = z
  rw [mfderiv_id]
  rfl

theorem mfderiv_symm_one :
    (show EuclideanSpace ℝ (Fin 1) from mfderiv (𝓡∂ 1) (𝓡∂ 1) unitInterval.symm (0 : unitInterval)
        (1 : TangentSpace (𝓡∂ 1) (0 : unitInterval))) =
      -(show EuclideanSpace ℝ (Fin 1) from (1 : TangentSpace (𝓡∂ 1) (1 : unitInterval))) := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have ds : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) unitInterval.symm (0 : unitInterval) :=
    (Novikov.SmoothCobordism.contMDiff_unitInterval_symm _).mdifferentiableAt hn
  have dv := (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := 1)).mdifferentiable
    one_ne_zero
  have c₁ := (dv (unitInterval.symm 0)).hasMFDerivAt.comp (0 : unitInterval) ds.hasMFDerivAt
  have c₂ := (hasMFDerivAt_const (I := 𝓡∂ 1) (I' := 𝓘(ℝ)) (1 : ℝ) (0 : unitInterval)).sub
    (dv 0).hasMFDerivAt
  have fe : (Subtype.val : unitInterval → ℝ) ∘ unitInterval.symm =
      (fun _ => (1 : ℝ)) - (Subtype.val : unitInterval → ℝ) := funext fun t => rfl
  rw [fe] at c₁
  have k₁ := DFunLike.congr_fun (c₁.mfderiv.symm.trans c₂.mfderiv)
    (1 : TangentSpace (𝓡∂ 1) (0 : unitInterval))
  have one : ∀ t : unitInterval, (show ℝ from mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) t
      (1 : TangentSpace (𝓡∂ 1) t)) = 1 := fun t => mfderiv_subtypeVal_Icc_one t
  have rhs : (show ℝ from mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ)
      (unitInterval.symm 0) (mfderiv (𝓡∂ 1) (𝓡∂ 1) unitInterval.symm (0 : unitInterval)
        (1 : TangentSpace (𝓡∂ 1) (0 : unitInterval)))) = -1 := by
    refine k₁.trans ?_
    change (0 : ℝ) - (show ℝ from mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) 0
      (1 : TangentSpace (𝓡∂ 1) (0 : unitInterval))) = -1
    rw [one, zero_sub]
  have gen : ∀ t : unitInterval, t = 1 → ∀ w : EuclideanSpace ℝ (Fin 1),
      (show ℝ from mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) t w) = -1 →
      w = -(show EuclideanSpace ℝ (Fin 1) from (1 : TangentSpace (𝓡∂ 1) (1 : unitInterval))) := by
    rintro t rfl w hw
    have inj : Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) 1) :=
      ((isSmoothEmbedding_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)).isImmersion.isImmersionAt
        (1 : unitInterval)).mfderiv_injective hn
    refine inj (hw.trans ?_)
    refine Eq.symm ((map_neg (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) 1)
      (1 : TangentSpace (𝓡∂ 1) (1 : unitInterval))).trans ?_)
    exact congrArg Neg.neg (one 1)
  exact gen _ unitInterval.symm_zero _ rhs

def frameMap (b : B) (t : unitInterval) (ea e2 : Model k) :
    (((Fin k → ℝ) × ℝ) × ℝ) →L[ℝ] Model k :=
  (show ((Fin k → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] Model k from
      mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.side (b, t)).comp
      ((ContinuousLinearMap.inl ℝ (Fin k → ℝ) (EuclideanSpace ℝ (Fin 1))).comp
        ((ContinuousLinearMap.fst ℝ (Fin k → ℝ) ℝ).comp (ContinuousLinearMap.fst ℝ _ ℝ))) +
    ((ContinuousLinearMap.snd ℝ (Fin k → ℝ) ℝ).comp (ContinuousLinearMap.fst ℝ _ ℝ)).smulRight ea +
    (ContinuousLinearMap.snd ℝ ((Fin k → ℝ) × ℝ) ℝ).smulRight e2

theorem frameMap_apply (b : B) (t : unitInterval) (ea e2 : Model k) (z : Fin k → ℝ) (α β : ℝ) :
    frameMap c b t ea e2 ((z, α), β) = (show Model k from
      mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.side (b, t)
        (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from (z, 0))) + α • ea + β • e2 :=
  rfl

theorem injective_frameMap_of_eq {b : B} {t : unitInterval} {ea e2 : Model k}
    (h : ∀ (z : Fin k → ℝ) (α β : ℝ), (show Model k from
      mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.side (b, t)
        (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from (z, 0))) + α • ea + β • e2 = 0 →
      z = 0 ∧ α = 0 ∧ β = 0) : Injective (frameMap c b t ea e2) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨⟨z, α⟩, β⟩ := x
  rw [frameMap_apply] at hx
  obtain ⟨rfl, rfl, rfl⟩ := h z α β hx
  rfl

def frameEquiv {b : B} {t : unitInterval} {ea e2 : Model k}
    (h : Injective (frameMap c b t ea e2)) : (((Fin k → ℝ) × ℝ) × ℝ) ≃L[ℝ] Model k :=
  (LinearMap.linearEquivOfInjective (frameMap c b t ea e2).toLinearMap h (by
    rw [finrank_prod, finrank_prod, finrank_fin_fun, finrank_self, finrank_model]
    )).toContinuousLinearEquiv

theorem frameEquiv_apply {b : B} {t : unitInterval} {ea e2 : Model k}
    (h : Injective (frameMap c b t ea e2)) (x : ((Fin k → ℝ) × ℝ) × ℝ) :
    frameEquiv c h x = frameMap c b t ea e2 x :=
  rfl

theorem injective_frameMap_transverse (b : B) (t : unitInterval) (ea : Model k)
    (h : ea ∉ range fun z : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) => (show Model k from
      mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.side (b, t) z)) :
    Injective (frameMap c b t ea (show Model k from
      mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.side (b, t)
        (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from
          (0, (1 : TangentSpace (𝓡∂ 1) t))))) := by
  set D : ((Fin k → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] Model k :=
    mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.side (b, t) with hD
  set o : EuclideanSpace ℝ (Fin 1) := (1 : TangentSpace (𝓡∂ 1) t) with ho
  have hon : o ≠ 0 := oneTangent_ne_zero t
  refine injective_frameMap_of_eq c fun z α β hx => ?_
  change D (z, 0) + α • ea + β • D (0, o) = 0 at hx
  have e : D (z, β • o) + α • ea = 0 := by
    have s : ((z, β • o) : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1)) = (z, 0) + β • (0, o) := by
      refine Prod.ext ?_ ?_
      · change z = z + β • (0 : Fin k → ℝ)
        rw [smul_zero, add_zero]
      · change β • o = 0 + β • o
        rw [zero_add]
    rw [s, map_add, map_smul, ← hx]
    abel
  have α0 : α = 0 := by
    by_contra hα
    refine h ⟨-(α⁻¹ • (z, β • o)), ?_⟩
    change D (-(α⁻¹ • (z, β • o))) = ea
    rw [map_neg, map_smul, eq_neg_of_add_eq_zero_left e, smul_neg, neg_neg, inv_smul_smul₀ hα]
  rw [α0, zero_smul, add_zero] at e
  have k := (injective_iff_map_eq_zero D).1 (mfderiv_side_injective c (b, t)) _ e
  obtain ⟨k₁, k₂⟩ := Prod.ext_iff.1 k
  exact ⟨k₁, α0, (smul_eq_zero.1 k₂).resolve_right hon⟩

variable {c} {col : B × unitInterval → Y} (e : EndData c col)

theorem EndData.injective_frameMap (b : B) (a₁ a₂ : Fin (k + 1) → ℝ)
    (r₁ r₂ : EuclideanSpace ℝ (Fin 1)) (ha : a₁ 0 ≠ 0) (hr : r₂ ≠ 0) (h : r₁ = 0 ∨ a₂ = 0) :
    Injective (frameMap c b 0 (e.frame b (a₁, r₁)) (e.frame b (a₂, r₂))) := by
  obtain ⟨l, lu, lD, -, -⟩ := exists_boundary_coordinate c.boundary₀ e.col_zero e.col_local b
  set D : (Fin k → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) :=
    mfderiv (closedModel k) (manifoldModel (k + 1)) c.boundary₀.toFun b with hD
  have Di : Injective D :=
    (c.boundary₀.isSmoothEmbedding.isImmersion.isImmersionAt b).mfderiv_injective (by simp)
  refine injective_frameMap_of_eq c fun z α β hx => ?_
  have s : (show Model k from mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1))
      c.side (b, 0) (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from (z, 0))) =
      e.frame b (D z, 0) := e.side_zero_eq b z
  rw [s, ← map_smul, ← map_smul, ← map_add, ← map_add] at hx
  have k₀ := (e.frame_bijective b).1 (hx.trans (map_zero (e.frame b)).symm)
  obtain ⟨k₁, k₂⟩ := Prod.ext_iff.1 k₀
  change D z + α • a₁ + β • a₂ = 0 at k₁
  change 0 + α • r₁ + β • r₂ = 0 at k₂
  rw [zero_add] at k₂
  have key : β • a₂ = 0 → α = 0 ∧ z = 0 := by
    intro h₂
    rw [h₂, add_zero] at k₁
    have m := congrArg l k₁
    rw [map_add, map_smul, map_zero] at m
    have m' : α • l a₁ = 0 := (zero_add _).symm.trans
      ((congrArg (· + α • l a₁) (lD z).symm).trans m)
    rw [smul_eq_mul, lu] at m'
    have α0 : α = 0 := (mul_eq_zero.1 m').resolve_right ha
    rw [α0, zero_smul, add_zero] at k₁
    exact ⟨α0, (injective_iff_map_eq_zero D).1 Di z k₁⟩
  rcases h with h | h
  · rw [h, smul_zero, zero_add] at k₂
    have β0 : β = 0 := (smul_eq_zero.1 k₂).resolve_right hr
    obtain ⟨α0, z0⟩ := key (by rw [β0, zero_smul])
    exact ⟨z0, α0, β0⟩
  · obtain ⟨α0, z0⟩ := key (by rw [h, smul_zero])
    rw [α0, zero_smul, zero_add] at k₂
    exact ⟨z0, α0, (smul_eq_zero.1 k₂).resolve_right hr⟩

include e in
theorem EndData.exists_transverse (b : B) :
    ∃ v : Model k, v ∈ posTangentConeAt (range (cobordismModel (k + 1)))
        (extChartAt (cobordismModel (k + 1)) (c.side (b, 0)) (c.side (b, 0))) ∧
      v ∉ range fun z : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) => (show Model k from
        mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.side (b, 0) z) :=
  ⟨e.frame b (fun _ => 1, 0), (e.transverse_iff b _).2 ⟨_, rfl, one_pos, le_rfl⟩⟩

end Side

end Novikov.WallSurgery.Realization
