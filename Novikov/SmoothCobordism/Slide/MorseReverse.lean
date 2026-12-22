module

public import Novikov.SmoothCobordism.Slide.Critical
public import Novikov.SmoothCobordism.Slide.Reverse
public import Mathlib.Geometry.Manifold.IntegralCurve.Transform

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism

universe u

namespace RelativeCobordism

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}

theorem reverse_reverse (c : RelativeCobordism V V' B) : c.reverse.reverse = c := by
  obtain ⟨boundary₀, boundary₁, total, lower, upper, side, _, _, _, _, _, _, _, _, _, _, _⟩ := c
  have h : (fun p => side (p.1, unitInterval.symm (unitInterval.symm p.2))) = side :=
    funext fun p => by rw [unitInterval.symm_symm]
  simp only [reverse, h]

theorem IsHCobordism.reverse (hc : c.IsHCobordism) : c.reverse.IsHCobordism :=
  ⟨hc.upper, hc.lower⟩

namespace MorseFunction

theorem isCriticalPoint_one_sub {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ) f x) (v : E) :
    (show ℝ from mfderiv I 𝓘(ℝ) (fun y => 1 - f y) x v) =
      -(show ℝ from mfderiv I 𝓘(ℝ) f x v) := by
  have h : HasMFDerivAt I 𝓘(ℝ) (fun y => 1 - f y) x _ :=
    (hasMFDerivAt_const (1 : ℝ) x).sub hf.hasMFDerivAt
  rw [h.mfderiv]
  change ((0 : E →L[ℝ] ℝ) - (show E →L[ℝ] ℝ from mfderiv I 𝓘(ℝ) f x)) v = _
  rw [zero_sub]
  rfl

theorem mfderiv_one_sub_eq_zero_iff {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ) f x) :
    IsCriticalPoint I (fun y => 1 - f y) x ↔ IsCriticalPoint I f x := by
  constructor
  · intro h
    refine ContinuousLinearMap.ext fun v => ?_
    have h' := isCriticalPoint_one_sub hf v
    unfold IsCriticalPoint at h
    rw [h] at h'
    exact neg_eq_zero.mp h'.symm
  · intro h
    refine ContinuousLinearMap.ext fun v => ?_
    refine (isCriticalPoint_one_sub hf v).trans ?_
    unfold IsCriticalPoint at h
    rw [h]
    exact neg_zero

def reverse (f : c.MorseFunction) : c.reverse.MorseFunction where
  toFun x := 1 - f x
  contMDiff := contMDiff_const.sub f.contMDiff
  mem_Icc x := ⟨sub_nonneg.mpr (f.mem_Icc x).2, sub_le_self _ (f.mem_Icc x).1⟩
  eq_zero_iff x := by
    change 1 - f x = 0 ↔ x ∈ range c.upper
    rw [sub_eq_zero, eq_comm]
    exact f.eq_one_iff x
  eq_one_iff x := by
    change 1 - f x = 1 ↔ x ∈ range c.lower
    rw [sub_eq_self]
    exact f.eq_zero_iff x
  apply_side b t := by
    change 1 - f (c.side (b, unitInterval.symm t)) = t
    rw [f.apply_side, unitInterval.coe_symm_eq, sub_sub_cancel]
  isInteriorPoint_of_isCriticalPoint x hx :=
    f.isInteriorPoint_of_isCriticalPoint x
      ((mfderiv_one_sub_eq_zero_iff (f.contMDiff.mdifferentiableAt (by simp))).mp hx)
  isNondegenerate x hx := by
    have h := f.isNondegenerate x
      ((mfderiv_one_sub_eq_zero_iff (f.contMDiff.mdifferentiableAt (by simp))).mp hx)
    refine ⟨hx, fun v w hvw => h.2 ?_⟩
    have e : fderiv ℝ (fderiv ℝ (writtenInExtChartAt (cobordismModel (k + 1)) 𝓘(ℝ) x
        fun y => 1 - f y)) (extChartAt (cobordismModel (k + 1)) x x) =
        -fderiv ℝ (fderiv ℝ (writtenInExtChartAt (cobordismModel (k + 1)) 𝓘(ℝ) x f))
          (extChartAt (cobordismModel (k + 1)) x x) := by
      have e₁ : fderiv ℝ (writtenInExtChartAt (cobordismModel (k + 1)) 𝓘(ℝ) x fun y => 1 - f y) =
          -fderiv ℝ (writtenInExtChartAt (cobordismModel (k + 1)) 𝓘(ℝ) x f) := by
        funext z
        exact fderiv_const_sub (1 : ℝ)
      rw [e₁, fderiv_neg]
    rw [e] at hvw
    exact neg_injective hvw

theorem criticalPoints_reverse (f : c.MorseFunction) :
    f.reverse.criticalPoints = f.criticalPoints :=
  Set.ext fun _ => mfderiv_one_sub_eq_zero_iff (f.contMDiff.mdifferentiableAt (by simp))

namespace GradientLikeField

variable {f : c.MorseFunction} (ξ : f.GradientLikeField)

def swapEquiv {a b n : ℕ} (h : b = a) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin b)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin n)) :=
  (ContinuousLinearEquiv.prodComm ℝ _ _).trans
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr h)).toContinuousLinearEquiv.prodCongr
      (ContinuousLinearEquiv.refl ℝ _))

theorem exists_criticalChart_reverse {p : c.total} (C : f.CriticalChart ξ.toFun p) :
    ∃ C' : f.reverse.CriticalChart (fun x => -ξ.toFun x) p, C'.index = k + 2 - C.index := by
  have hidx : k + 2 - (k + 2 - C.index) = C.index := by have := C.index_le; omega
  set e := swapEquiv (n := k + 2 - C.index) hidx with he
  let U : Opens (EuclideanSpace ℝ (Fin (k + 2 - C.index)) ×
      EuclideanSpace ℝ (Fin (k + 2 - (k + 2 - C.index)))) :=
    ⟨e ⁻¹' C.domain, C.domain.isOpen.preimage e.continuous⟩
  let h : U → C.domain := fun z => ⟨e z, z.2⟩
  let h' : C.domain → U := fun z => ⟨e.symm z, by
    change e (e.symm (z : _)) ∈ C.domain
    rw [e.apply_symm_apply]
    exact z.2⟩
  have hsm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 2 - C.index)) ×
        EuclideanSpace ℝ (Fin (k + 2 - (k + 2 - C.index))))
      𝓘(ℝ, EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (k + 2 - C.index))) ∞ h := by
    refine (ContMDiff.iff_comp_isImmersion (Manifold.IsImmersion.of_opens C.domain)).mpr
      ⟨(e.continuous.comp continuous_subtype_val).subtype_mk _, ?_⟩
    exact e.contDiff.contMDiff.comp contMDiff_subtype_val
  have hsm' : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin C.index) ×
        EuclideanSpace ℝ (Fin (k + 2 - C.index)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 2 - C.index)) ×
        EuclideanSpace ℝ (Fin (k + 2 - (k + 2 - C.index)))) ∞ h' := by
    refine (ContMDiff.iff_comp_isImmersion (Manifold.IsImmersion.of_opens U)).mpr
      ⟨(e.symm.continuous.comp continuous_subtype_val).subtype_mk _, ?_⟩
    exact e.symm.contDiff.contMDiff.comp contMDiff_subtype_val
  let H : U ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 2 - C.index)) ×
        EuclideanSpace ℝ (Fin (k + 2 - (k + 2 - C.index)))),
      𝓘(ℝ, EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (k + 2 - C.index)))⟯ C.domain :=
    { toFun := h
      invFun := h'
      left_inv := fun z => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun z => Subtype.ext (e.apply_symm_apply _)
      contMDiff_toFun := hsm
      contMDiff_invFun := hsm' }
  have h0 : (0 : EuclideanSpace ℝ (Fin (k + 2 - C.index)) ×
      EuclideanSpace ℝ (Fin (k + 2 - (k + 2 - C.index)))) ∈ U := by
    change e 0 ∈ C.domain
    rw [map_zero]
    exact C.zero_mem
  have hopen : IsSmoothOpenEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 2 - C.index)) ×
      EuclideanSpace ℝ (Fin (k + 2 - (k + 2 - C.index)))) (cobordismModel (k + 1))
      (C.toFun ∘ H) :=
    ⟨C.isSmoothOpenEmbedding.isOpenEmbedding.comp H.toHomeomorph.isOpenEmbedding,
      fun z => IsLocalDiffeomorphAt.comp (hf := H.isLocalDiffeomorph z)
        (hg := C.isSmoothOpenEmbedding.isLocalDiffeomorph (H z))⟩
  have hfst : ∀ z : EuclideanSpace ℝ (Fin (k + 2 - C.index)) ×
      EuclideanSpace ℝ (Fin (k + 2 - (k + 2 - C.index))), ‖(e z).1‖ = ‖z.2‖ := fun z =>
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hidx)).norm_map z.2
  have hneg : ∀ z : EuclideanSpace ℝ (Fin (k + 2 - C.index)) ×
      EuclideanSpace ℝ (Fin (k + 2 - (k + 2 - C.index))),
      e (-z.1, z.2) = -(-(e z).1, (e z).2) := by
    intro z
    refine Prod.ext ?_ ?_
    · change _ = - -(e z).1
      rw [neg_neg]
      rfl
    · rfl
  refine ⟨{
    index := k + 2 - C.index
    index_le := Nat.sub_le _ _
    domain := U
    zero_mem := h0
    toFun := C.toFun ∘ H
    isSmoothOpenEmbedding := hopen
    apply_zero := ?_
    value := ?_
    field := ?_ }, rfl⟩
  · change C.toFun ⟨e 0, _⟩ = p
    refine (congrArg C.toFun (Subtype.ext (map_zero e))).trans C.apply_zero
  · intro z
    change 1 - f (C.toFun (h z)) = 1 - f p - ‖z.1.1‖ ^ 2 + ‖z.1.2‖ ^ 2
    rw [C.value, ← hfst z.1]
    change 1 - (f p - ‖(e z.1).1‖ ^ 2 + ‖z.1.1‖ ^ 2) = _
    ring
  · intro z
    have hH : ∀ v, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 2 - C.index)) ×
          EuclideanSpace ℝ (Fin (k + 2 - (k + 2 - C.index))))
        𝓘(ℝ, EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (k + 2 - C.index)))
        h z v = e v := by
      intro v
      have h₁ := (GradientLikeField.hasMFDerivAt_opens_val C.domain (h z)).comp z
        (hsm.mdifferentiableAt (x := z) (by simp)).hasMFDerivAt
      have h₂ := (e.hasFDerivAt (x := z.1)).hasMFDerivAt.comp z
        (GradientLikeField.hasMFDerivAt_opens_val U z)
      exact DFunLike.congr_fun (hasMFDerivAt_unique h₁ h₂) v
    have hcomp : ∀ v, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 2 - C.index)) ×
          EuclideanSpace ℝ (Fin (k + 2 - (k + 2 - C.index)))) (cobordismModel (k + 1))
        (C.toFun ∘ h) z v =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (k + 2 - C.index)))
          (cobordismModel (k + 1)) C.toFun (h z) (e v) := by
      intro v
      rw [mfderiv_comp z ((C.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff
        (h z)).mdifferentiableAt (by simp)) (hsm.mdifferentiableAt (by simp))]
      exact congrArg _ (hH v)
    refine (hcomp _).trans ?_
    refine (congrArg _ (hneg z.1)).trans ((map_neg _ _).trans ?_)
    exact congrArg (fun y : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) => -y) (C.field (h z))

def reverse : f.reverse.GradientLikeField where
  toFun x := -ξ.toFun x
  contMDiff := fun x => (ξ.contMDiff x).neg_section
  pos x hx := by
    rw [criticalPoints_reverse] at hx
    have h := isCriticalPoint_one_sub (I := cobordismModel (k + 1)) (x := x)
      (f.contMDiff.mdifferentiableAt (by simp)) (-ξ.toFun x)
    change (0 : ℝ) < mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) (fun y => 1 - f y) x (-ξ.toFun x)
    refine lt_of_lt_of_eq (ξ.pos x hx) ?_
    refine Eq.trans ?_ h.symm
    rw [map_neg]
    exact (neg_neg _).symm
  criticalChart p hp := by
    rw [criticalPoints_reverse] at hp
    obtain ⟨C⟩ := ξ.criticalChart p hp
    obtain ⟨C', -⟩ := ξ.exists_criticalChart_reverse C
    exact ⟨C'⟩
  side b t := by
    obtain ⟨v, hv, hξ⟩ := ξ.side b (unitInterval.symm t)
    have hunitInterval.symmunitInterval.symm : unitInterval.symm ∘ unitInterval.symm = id := funext unitInterval.symm_symm
    have hunitInterval.symmd : ∀ s, MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) unitInterval.symm s := fun s =>
      contMDiff_unitInterval_symm.mdifferentiableAt (by simp)
    let w : EuclideanSpace ℝ (Fin 1) := mfderiv (𝓡∂ 1) (𝓡∂ 1) unitInterval.symm (unitInterval.symm t) (-v)
    have hw : mfderiv (𝓡∂ 1) (𝓡∂ 1) unitInterval.symm t w = -(show EuclideanSpace ℝ (Fin 1) from v) := by
      have h₁ : HasMFDerivAt (𝓡∂ 1) (𝓡∂ 1) unitInterval.symm (unitInterval.symm (unitInterval.symm t)) (mfderiv (𝓡∂ 1) (𝓡∂ 1) unitInterval.symm t) := by
        rw [show unitInterval.symm (unitInterval.symm t) = t from unitInterval.symm_symm t]
        exact (hunitInterval.symmd t).hasMFDerivAt
      have h₂ := h₁.comp (unitInterval.symm t) (hunitInterval.symmd (unitInterval.symm t)).hasMFDerivAt
      rw [hunitInterval.symmunitInterval.symm] at h₂
      have h₃ := DFunLike.congr_fun (hasMFDerivAt_unique h₂ (hasMFDerivAt_id (unitInterval.symm t))) (-v)
      exact h₃
    have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) t :=
      (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)).mdifferentiableAt (by simp)
    have hval' : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) (unitInterval.symm t) :=
      (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)).mdifferentiableAt (by simp)
    refine ⟨w, ?_, ?_⟩
    · have h₁ : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) (unitInterval.symm (unitInterval.symm t))
          (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) t) := by
        rw [show unitInterval.symm (unitInterval.symm t) = t from unitInterval.symm_symm t]
        exact hval.hasMFDerivAt
      have h₂ := h₁.comp (unitInterval.symm t) (hunitInterval.symmd (unitInterval.symm t)).hasMFDerivAt
      have h₃ : (Subtype.val : unitInterval → ℝ) ∘ unitInterval.symm = fun s : unitInterval => 1 - (s : ℝ) :=
        rfl
      rw [h₃] at h₂
      have h₄ := DFunLike.congr_fun h₂.mfderiv (-v)
      have h₅ := isCriticalPoint_one_sub hval' (-v)
      change (show ℝ from mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) t w) = 1
      refine h₄.symm.trans (h₅.trans ?_)
      rw [map_neg]
      exact (neg_neg _).trans hv
    · have hside : MDifferentiableAt ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.side
          (b, unitInterval.symm t) :=
        c.side_isSmoothEmbedding.isImmersion.contMDiff.mdifferentiableAt (by simp)
      have hprod : HasMFDerivAt ((closedModel k).prod (𝓡∂ 1)) ((closedModel k).prod (𝓡∂ 1))
          (Prod.map id unitInterval.symm : B × unitInterval → B × unitInterval) (b, t)
          ((mfderiv (closedModel k) (closedModel k) (id : B → B) b).prodMap
            (mfderiv (𝓡∂ 1) (𝓡∂ 1) unitInterval.symm t)) :=
        (mdifferentiableAt_id.hasMFDerivAt).prodMap (hunitInterval.symmd t).hasMFDerivAt
      have hcomp := hside.hasMFDerivAt.comp (b, t) hprod
      change -ξ.toFun (c.side (b, unitInterval.symm t)) =
        mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1))
          (c.side ∘ Prod.map id unitInterval.symm) (b, t) ((0, w) : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1))
      rw [hcomp.mfderiv, hξ]
      refine (map_neg _ _).symm.trans (congrArg _ ?_)
      change -((0, v) : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1)) =
        (mfderiv (closedModel k) (closedModel k) (id : B → B) b (0 : Fin k → ℝ),
          mfderiv (𝓡∂ 1) (𝓡∂ 1) unitInterval.symm t w)
      rw [hw]
      refine Prod.ext ?_ rfl
      change -(0 : Fin k → ℝ) = mfderiv (closedModel k) (closedModel k) (id : B → B) b 0
      rw [neg_zero]
      exact (map_zero _).symm

theorem index_reverse (p : c.total) (hp : p ∈ f.reverse.criticalPoints) (hp' : p ∈ f.criticalPoints) :
    ξ.reverse.index p hp = k + 2 - ξ.index p hp' := by
  obtain ⟨C⟩ := ξ.criticalChart p hp'
  obtain ⟨C', hC'⟩ := ξ.exists_criticalChart_reverse C
  rw [← CriticalChart.index_eq_index ξ.reverse C' hp, hC',
    CriticalChart.index_eq_index ξ C hp']

theorem index_le (p : c.total) (hp : p ∈ f.criticalPoints) : ξ.index p hp ≤ k + 2 :=
  (Classical.choice (ξ.criticalChart p hp)).index_le

theorem leftHandSet_reverse (p : c.total) : ξ.reverse.leftHandSet p = ξ.rightHandSet p := by
  ext x
  constructor
  · rintro ⟨γ, h0, hγ, hlim⟩
    refine ⟨γ ∘ (· * (-1)), show γ (0 * -1) = x by rw [zero_mul]; exact h0, ?_, ?_⟩
    · have h := hγ.comp_mul (-1)
      have e₁ : ((-1 : ℝ) • ξ.reverse.toFun) = ξ.toFun := by
        funext y
        change (-1 : ℝ) • -ξ.toFun y = ξ.toFun y
        exact (neg_one_smul ℝ _).trans (neg_neg _)
      have e₂ : {t : ℝ | t * -1 ∈ Ici 0} = Iic 0 := by
        ext t
        simp
      rwa [e₁, e₂] at h
    · exact hlim.comp (by simpa using tendsto_neg_atBot_atTop)
  · rintro ⟨γ, h0, hγ, hlim⟩
    refine ⟨γ ∘ (· * (-1)), show γ (0 * -1) = x by rw [zero_mul]; exact h0, ?_, ?_⟩
    · have h := hγ.comp_mul (-1)
      have e₁ : ((-1 : ℝ) • ξ.toFun) = ξ.reverse.toFun := by
        funext y
        change (-1 : ℝ) • ξ.toFun y = -ξ.toFun y
        exact neg_one_smul ℝ _
      have e₂ : {t : ℝ | t * -1 ∈ Iic 0} = Ici 0 := by
        ext t
        simp
      rwa [e₁, e₂] at h
    · exact hlim.comp (by simpa using tendsto_neg_atTop_atBot)

theorem rightHandSet_reverse (p : c.total) : ξ.reverse.rightHandSet p = ξ.leftHandSet p := by
  ext x
  constructor
  · rintro ⟨γ, h0, hγ, hlim⟩
    refine ⟨γ ∘ (· * (-1)), show γ (0 * -1) = x by rw [zero_mul]; exact h0, ?_, ?_⟩
    · have h := hγ.comp_mul (-1)
      have e₁ : ((-1 : ℝ) • ξ.reverse.toFun) = ξ.toFun := by
        funext y
        change (-1 : ℝ) • -ξ.toFun y = ξ.toFun y
        exact (neg_one_smul ℝ _).trans (neg_neg _)
      have e₂ : {t : ℝ | t * -1 ∈ Iic 0} = Ici 0 := by
        ext t
        simp
      rwa [e₁, e₂] at h
    · exact hlim.comp (by simpa using tendsto_neg_atTop_atBot)
  · rintro ⟨γ, h0, hγ, hlim⟩
    refine ⟨γ ∘ (· * (-1)), show γ (0 * -1) = x by rw [zero_mul]; exact h0, ?_, ?_⟩
    · have h := hγ.comp_mul (-1)
      have e₁ : ((-1 : ℝ) • ξ.toFun) = ξ.reverse.toFun := by
        funext y
        change (-1 : ℝ) • ξ.toFun y = -ξ.toFun y
        exact neg_one_smul ℝ _
      have e₂ : {t : ℝ | t * -1 ∈ Ici 0} = Iic 0 := by
        ext t
        simp
      rwa [e₁, e₂] at h
    · exact hlim.comp (by simpa using tendsto_neg_atBot_atTop)

end GradientLikeField

end MorseFunction

end RelativeCobordism

end Novikov.SmoothCobordism
