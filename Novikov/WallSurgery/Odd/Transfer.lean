module

public import Novikov.WallSurgery.Odd.BoundaryClass
public import Novikov.WallSurgery.Odd.HalfChart
public import Novikov.WallSurgery.Even.CoverEquivalence
public import Novikov.HomotopySphere.RelativeFundamentalChain
public import Novikov.NullBordism
public import Novikov.HomotopySphere.Disc.Glue

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module CategoryTheory
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.Topology.HomotopyGroup
open OAI.AlgebraicGeometry.CycleClass.Geometric
open Novikov.LefschetzDuality
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover Orientation DegreeOneData IsNormalFrame
  BundleOrientation framingAt IsFramingOrientation IsOrientationChain twistRelations
  simplexCoord simplexCoord_injective simplexCoord_ne_zero_of_mem_boundary continuous_simplexCoord)
open Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel RelativeCobordism
  BoundaryParametrization)

universe u v

def detSign (x : ℝ) : ℤˣ := if 0 < x then 1 else -1

theorem detSign_coe {x : ℝ} (hx : x ≠ 0) : (detSign x : ℤ) = (SignType.sign x : ℤ) := by
  unfold detSign
  rcases lt_or_gt_of_ne hx with h | h
  · rw [ite_eq_right (not_lt.2 h.le), sign_neg h]
    rfl
  · rw [ite_eq_left h, sign_pos h]
    rfl

theorem signType_coe_mul (x y : ℝ) :
    (SignType.sign (x * y) : ℤ) = (SignType.sign x : ℤ) * (SignType.sign y : ℤ) := by
  rw [sign_mul, SignType.coe_mul]

theorem signType_coe_mul_self {x : ℝ} (hx : x ≠ 0) :
    (SignType.sign x : ℤ) * (SignType.sign x : ℤ) = 1 := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [sign_neg h]
    rfl
  · rw [sign_pos h]
    rfl

section Frame

variable {Y : Type v} [TopologicalSpace Y] {ξ : ProjectionBundle Y}

theorem exists_isNormalFrame (y : Y) :
    ∃ β : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ), IsNormalFrame ξ y β := by
  have h : finrank ℝ (Fin ξ.rank → ℝ) = finrank ℝ (LinearMap.range (ξ.proj y).toLinearMap) := by
    rw [finrank_fin_fun, ξ.finrank_range]
  let e := LinearEquiv.ofFinrankEq _ _ h
  refine ⟨((LinearMap.range (ξ.proj y).toLinearMap).subtype ∘ₗ
    e.toLinearMap).toContinuousLinearMap, ?_, fun v => ?_⟩
  · exact (Submodule.injective_subtype _).comp e.injective
  · obtain ⟨u, hu⟩ := (e v).2
    change ξ.proj y (e v).1 = (e v).1
    rw [← hu]
    exact DFunLike.congr_fun (ξ.idem y) u

theorem exists_frame_change {y : Y} {β β' : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)}
    (h : IsNormalFrame ξ y β) (h' : IsNormalFrame ξ y β') :
    ∃ g : (Fin ξ.rank → ℝ) ≃L[ℝ] (Fin ξ.rank → ℝ), β' = β.comp g.toContinuousLinearMap := by
  have hrange : ∀ γ : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ), IsNormalFrame ξ y γ →
      LinearMap.range γ.toLinearMap = LinearMap.range (ξ.proj y).toLinearMap := by
    intro γ hγ
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact ⟨γ v, hγ.2 v⟩
    · rw [LinearMap.finrank_range_of_inj (f := γ.toLinearMap) hγ.1, finrank_fin_fun,
        ξ.finrank_range]
  let e := LinearEquiv.ofInjective β.toLinearMap h.1
  let e' := LinearEquiv.ofInjective β'.toLinearMap h'.1
  let g : (Fin ξ.rank → ℝ) ≃ₗ[ℝ] (Fin ξ.rank → ℝ) :=
    e'.trans ((LinearEquiv.ofEq _ _ ((hrange β' h').trans (hrange β h).symm)).trans e.symm)
  refine ⟨g.toContinuousLinearEquiv, ContinuousLinearMap.ext fun v => ?_⟩
  change β' v = β (g v)
  have h₁ : β (g v) = (e (g v)).1 := rfl
  rw [h₁]
  change β' v = (e (e.symm _)).1
  rw [e.apply_symm_apply]
  rfl

end Frame

section Sign

variable {Y : Type v} [TopologicalSpace Y] {M : Type u} [TopologicalSpace M] {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M] {ξ : ProjectionBundle Y}
  {φ : C(M, Y)} {s : ℕ} (F : StableFraming J (ξ.pullback φ) s)

theorem det_framingAt_ne_zero (m : M) {β : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)}
    (hβ : IsNormalFrame ξ (φ m) β) : LinearMap.det (framingAt F m β) ≠ 0 := by
  have hinj : Injective (framingAt F m β) := by
    intro a b hab
    have h := (F.bijOn m).injOn
      (x₁ := (show TangentSpace J m from a.1, β a.2.1, a.2.2)) (hβ.2 _)
      (x₂ := (show TangentSpace J m from b.1, β b.2.1, b.2.2)) (hβ.2 _) hab
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    obtain ⟨h₂, h₃⟩ := Prod.ext_iff.1 h₂
    exact Prod.ext h₁ (Prod.ext (hβ.1 h₂) h₃)
  exact (LinearEquiv.isUnit_det' (LinearEquiv.ofInjectiveEndo _ hinj)).ne_zero

theorem framingAt_comp (m : M) (β : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ))
    (g : (Fin ξ.rank → ℝ) ≃L[ℝ] (Fin ξ.rank → ℝ)) :
    LinearMap.det (framingAt F m (β.comp g.toContinuousLinearMap)) =
      LinearMap.det (framingAt F m β) *
        LinearMap.det g.toContinuousLinearMap.toLinearMap := by
  have e : framingAt F m (β.comp g.toContinuousLinearMap) = framingAt F m β ∘ₗ
      LinearMap.prodMap LinearMap.id
        (LinearMap.prodMap g.toContinuousLinearMap.toLinearMap LinearMap.id) := rfl
  rw [e, LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_prodMap, LinearMap.det_id,
    LinearMap.det_id, one_mul, mul_one]

variable {π : Type} [Group π] {w : π →* ℤˣ} {U : UniversalCover π Y}
  (ε : BundleOrientation w U ξ)

def frameAt (y : Y) : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ) :=
  (exists_isNormalFrame (ξ := ξ) y).choose

theorem isNormalFrame_frameAt (y : Y) : IsNormalFrame ξ y (frameAt (ξ := ξ) y) :=
  (exists_isNormalFrame y).choose_spec

def framingSign (x : Cover U φ) : ℤˣ :=
  ε.sign x.1.2 (frameAt (φ x.1.1)) *
    detSign (LinearMap.det (framingAt F x.1.1 (frameAt (φ x.1.1))))

theorem framingSign_eq (x : Cover U φ) (β : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ))
    (hβ : IsNormalFrame ξ (φ x.1.1) β) :
    (framingSign F ε x : ℤ) =
      ε.sign x.1.2 β * (SignType.sign (LinearMap.det (framingAt F x.1.1 β)) : ℤ) := by
  have h₀ := isNormalFrame_frameAt (ξ := ξ) (φ x.1.1)
  obtain ⟨g, hg⟩ := exists_frame_change h₀ hβ
  have hg0 : LinearMap.det g.toContinuousLinearMap.toLinearMap ≠ 0 :=
    (LinearEquiv.isUnit_det' g.toLinearEquiv).ne_zero
  have he : IsNormalFrame ξ (U.proj x.1.2) (frameAt (ξ := ξ) (φ x.1.1)) := x.2 ▸ h₀
  unfold framingSign
  rw [Units.val_mul, detSign_coe (det_framingAt_ne_zero F _ h₀), hg,
    ε.frame_change _ _ g he, framingAt_comp, signType_coe_mul]
  have h := signType_coe_mul_self hg0
  linear_combination (-(((ε.sign x.1.2 (frameAt (φ x.1.1))) : ℤ) *
    (SignType.sign (LinearMap.det (framingAt F x.1.1 (frameAt (φ x.1.1)))) : ℤ))) * h

omit [FiniteDimensional ℝ E] in
theorem framingSign_compatible [FiniteDimensional ℝ E] (x : Cover U φ) :
    ∀ᶠ y in 𝓝 x, (framingSign F ε y : ℤ) = framingSign F ε x *
      (SignType.sign (show E →L[ℝ] E from mfderiv J J (chartAt H x.1.1) y.1.1).det : ℤ) := by
  set m₀ := x.1.1 with hm₀
  set β₀ := frameAt (ξ := ξ) (φ m₀) with hβ₀
  have h₀ : IsNormalFrame ξ (φ m₀) β₀ := isNormalFrame_frameAt _
  let β : M → (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ) := fun m => (ξ.proj (φ m)).comp β₀
  have hβc : Continuous β := (ξ.proj.continuous.comp φ.continuous).clm_comp continuous_const
  have hβm₀ : β m₀ = β₀ := ContinuousLinearMap.ext fun v => h₀.2 v
  have hframe : ∀ᶠ m in 𝓝 m₀, IsNormalFrame ξ (φ m) (β m) := by
    have hinj : ∀ᶠ m in 𝓝 m₀, Injective (β m) := by
      have h : {f : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ) | Injective f} ∈ 𝓝 (β m₀) := by
        rw [hβm₀]
        exact ContinuousLinearMap.isOpen_injective.mem_nhds h₀.1
      exact hβc.continuousAt h
    filter_upwards [hinj] with m hm
    exact ⟨hm, fun v => DFunLike.congr_fun (ξ.idem (φ m)) (β₀ v)⟩
  have hbase : Tendsto (fun y : Cover U φ => y.1.1) (𝓝 x) (𝓝 m₀) :=
    (continuous_fst.comp continuous_subtype_val).continuousAt
  have hε : ∀ᶠ y in 𝓝 x, ε.sign y.1.2 (β y.1.1) = ε.sign x.1.2 β₀ := by
    let S := {p : U.space × ((Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) //
      IsNormalFrame ξ (U.proj p.1) p.2}
    have hx : IsNormalFrame ξ (U.proj x.1.2) β₀ := x.2 ▸ h₀
    have hloc := ε.isLocallyConstant.eventually_eq (⟨(x.1.2, β₀), hx⟩ : S)
    rw [nhds_subtype_eq_comap, eventually_comap] at hloc
    have ht : Tendsto (fun y : Cover U φ => (y.1.2, β y.1.1)) (𝓝 x) (𝓝 (x.1.2, β₀)) := by
      have h₁ : Continuous fun y : Cover U φ => (y.1.2, β y.1.1) :=
        (continuous_snd.comp continuous_subtype_val).prodMk
          (hβc.comp (continuous_fst.comp continuous_subtype_val))
      have h₂ := h₁.continuousAt (x := x)
      rwa [ContinuousAt, ← hm₀, hβm₀] at h₂
    filter_upwards [ht.eventually hloc, hbase.eventually hframe] with y hy hy'
    have hy'' : IsNormalFrame ξ (U.proj y.1.2) (β y.1.1) := y.2 ▸ hy'
    exact hy ⟨(y.1.2, β y.1.1), hy''⟩ rfl
  let t := trivializationAt E (TangentSpace J) m₀
  let τ : M → E →L[ℝ] E := fun m => t.symmL ℝ m
  let Φ : M → (E × (Fin ξ.rank → ℝ) × (Fin s → ℝ)) →ₗ[ℝ]
      E × (Fin ξ.rank → ℝ) × (Fin s → ℝ) := fun m =>
    framingAt F m (β m) ∘ₗ LinearMap.prodMap (τ m).toLinearMap LinearMap.id
  have hΦc : ContinuousOn (fun m => (Φ m).toContinuousLinearMap) t.baseSet := by
    refine continuousOn_clm_apply.2 fun a => ?_
    have h₁ : ContinuousOn (fun m => (⟨m, t.symm m a.1⟩ : TangentBundle J M))
        t.baseSet := by
      have h := t.continuousOn_symm.comp (s := t.baseSet)
        (continuousOn_id.prodMk (continuousOn_const (c := a.1)))
        fun m hm => ⟨hm, mem_univ _⟩
      exact h
    have h₂ : ContinuousOn (fun m => (β m) a.2.1) t.baseSet :=
      (hβc.clm_apply continuous_const).continuousOn
    exact (F.continuous.comp_continuousOn (h₁.prodMk (h₂.prodMk
      (continuousOn_const (c := a.2.2))))).congr fun m hm => by
        change F.toFun m (t.symmL ℝ m a.1, β m a.2.1, a.2.2) =
          F.toFun m (t.symm m a.1, β m a.2.1, a.2.2)
        rw [t.symmL_apply hm]
  have hdet : ∀ᶠ m in 𝓝 m₀, (SignType.sign (LinearMap.det (Φ m)) : ℤ) =
      SignType.sign (LinearMap.det (Φ m₀)) ∧ LinearMap.det (Φ m₀) ≠ 0 ∧ m ∈ t.baseSet := by
    have hm₀' : m₀ ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' m₀
    have hcd : ContinuousAt (fun m => LinearMap.det (Φ m)) m₀ :=
      ContinuousLinearMap.continuous_det.continuousAt.comp
        (hΦc.continuousAt (t.open_baseSet.mem_nhds hm₀'))
    have hne : LinearMap.det (Φ m₀) ≠ 0 := by
      have h₁ : LinearMap.det (framingAt F m₀ (β m₀)) ≠ 0 := by
        rw [hβm₀]
        exact det_framingAt_ne_zero F _ h₀
      have h₂ : LinearMap.det (τ m₀).toLinearMap ≠ 0 := by
        let e := t.continuousLinearEquivAt ℝ m₀ hm₀'
        have h : (τ m₀).toLinearMap = e.symm.toLinearEquiv.toLinearMap :=
          LinearMap.ext fun v => by
            change t.symmL ℝ m₀ v = e.symm v
            rw [t.symm_continuousLinearEquivAt_eq hm₀']
        rw [h]
        exact (LinearEquiv.isUnit_det' e.symm.toLinearEquiv).ne_zero
      change LinearMap.det (framingAt F m₀ (β m₀) ∘ₗ
        LinearMap.prodMap (τ m₀).toLinearMap LinearMap.id) ≠ 0
      rw [LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_id, mul_one]
      exact mul_ne_zero h₁ h₂
    have hs : ∀ᶠ m in 𝓝 m₀, (SignType.sign (LinearMap.det (Φ m)) : ℤ) =
        SignType.sign (LinearMap.det (Φ m₀)) := by
      rcases lt_or_gt_of_ne hne with h | h
      · filter_upwards [hcd.eventually_lt_const h] with m hm
        rw [sign_neg hm, sign_neg h]
      · filter_upwards [hcd.eventually_const_lt h] with m hm
        rw [sign_pos hm, sign_pos h]
    filter_upwards [hs, t.open_baseSet.mem_nhds hm₀'] with m h₁ h₂
    exact ⟨h₁, hne, h₂⟩
  have hsrc : ∀ᶠ m in 𝓝 m₀, m ∈ (chartAt H m₀).source :=
    (chartAt H m₀).open_source.mem_nhds (mem_chart_source H m₀)
  filter_upwards [hε, hbase.eventually hframe, hbase.eventually hdet, hbase.eventually hsrc]
    with y h₁ h₂ h₃ h₄
  set m := y.1.1 with hm
  obtain ⟨h₃, hne, hmb⟩ := h₃
  set D : E →L[ℝ] E := show E →L[ℝ] E from mfderiv J J (chartAt H m₀) m with hD
  have hDτ : D.toLinearMap ∘ₗ (τ m).toLinearMap = LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    have h : D = t.continuousLinearMapAt ℝ m := by
      refine ContinuousLinearMap.ext fun v => ?_
      rw [hD, mfderiv_chartAt_eq_tangentCoordChange h₄]
      change tangentCoordChange J m m₀ m v = t.linearMapAt ℝ m v
      rw [t.coe_linearMapAt_of_mem hmb]
      rfl
    change D (t.symmL ℝ m v) = v
    rw [h]
    exact t.continuousLinearMapAt_symmL hmb v
  have hdetD : LinearMap.det D.toLinearMap * LinearMap.det (τ m).toLinearMap = 1 := by
    rw [← LinearMap.det_comp, hDτ, LinearMap.det_id]
  have hD0 : LinearMap.det D.toLinearMap ≠ 0 := left_ne_zero_of_mul_eq_one hdetD
  have hτ : (SignType.sign (LinearMap.det (τ m).toLinearMap) : ℤ) =
      SignType.sign (LinearMap.det D.toLinearMap) := by
    have h := congrArg (fun r : ℝ => (SignType.sign r : ℤ)) hdetD
    simp only [signType_coe_mul, sign_one, SignType.coe_one] at h
    have h' := signType_coe_mul_self hD0
    linear_combination (SignType.sign (LinearMap.det D.toLinearMap) : ℤ) * h -
      (SignType.sign (LinearMap.det (τ m).toLinearMap) : ℤ) * h'
  have hΦ : LinearMap.det (Φ m) =
      LinearMap.det (framingAt F m (β m)) * LinearMap.det (τ m).toLinearMap := by
    change LinearMap.det (framingAt F m (β m) ∘ₗ
      LinearMap.prodMap (τ m).toLinearMap LinearMap.id) = _
    rw [LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_id, mul_one]
  have hΦ₀ : (SignType.sign (LinearMap.det (Φ m₀)) : ℤ) =
      SignType.sign (LinearMap.det (framingAt F m₀ β₀)) := by
    have hm₀' : m₀ ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' m₀
    have h : (τ m₀).toLinearMap = LinearMap.id := by
      refine LinearMap.ext fun v => ?_
      have h : t.continuousLinearMapAt ℝ m₀ = ContinuousLinearMap.id ℝ E := by
        refine ContinuousLinearMap.ext fun u => ?_
        change t.linearMapAt ℝ m₀ u = u
        rw [t.coe_linearMapAt_of_mem hm₀']
        change tangentCoordChange J m₀ m₀ m₀ u = u
        exact tangentCoordChange_self (mem_extChartAt_source m₀)
      change t.symmL ℝ m₀ v = v
      have h' := t.symmL_continuousLinearMapAt (R := ℝ) hm₀' v
      rwa [h] at h'
    have e : LinearMap.det (Φ m₀) = LinearMap.det (framingAt F m₀ β₀) := by
      change LinearMap.det (framingAt F m₀ (β m₀) ∘ₗ
        LinearMap.prodMap (τ m₀).toLinearMap LinearMap.id) = _
      rw [h, hβm₀, LinearMap.prodMap_id, LinearMap.comp_id]
    rw [e]
  rw [framingSign_eq F ε y (β m) h₂, framingSign_eq F ε x β₀ h₀, h₁, mul_assoc]
  refine congrArg _ ?_
  have h₅ : (SignType.sign (LinearMap.det (framingAt F m (β m))) : ℤ) *
      SignType.sign (LinearMap.det (τ m).toLinearMap) =
        SignType.sign (LinearMap.det (framingAt F m₀ β₀)) := by
    rw [← signType_coe_mul, ← hΦ, h₃, hΦ₀]
  rw [hτ] at h₅
  change (SignType.sign (LinearMap.det (framingAt F m (β m))) : ℤ) =
    SignType.sign (LinearMap.det (framingAt F m₀ β₀)) * SignType.sign (LinearMap.det D.toLinearMap)
  have h' := signType_coe_mul_self hD0
  linear_combination (SignType.sign (LinearMap.det D.toLinearMap) : ℤ) * h₅ -
    (SignType.sign (LinearMap.det (framingAt F m (β m))) : ℤ) * h'

def framingOrientation : Orientation J w U φ where
  sign := framingSign F ε
  compatible := framingSign_compatible F ε
  equivariant g x := by
    have hf : IsNormalFrame ξ (U.proj x.1.2) (frameAt (ξ := ξ) (φ x.1.1)) :=
      x.2 ▸ isNormalFrame_frameAt _
    have h : ε.sign (g • x.1.2) (frameAt (φ x.1.1)) =
        w g * ε.sign x.1.2 (frameAt (φ x.1.1)) := ε.equivariant g _ _ hf
    exact (congrArg (· * detSign (LinearMap.det (framingAt F x.1.1 (frameAt (φ x.1.1))))) h).trans
      (mul_assoc _ _ _)

end Sign

section Deck

variable {π : Type} [Group π] {E M : Type*} [TopologicalSpace E] [TopologicalSpace M]
  [MulAction π E] [ContinuousConstSMul π E] {f : C(E, M)}

theorem exists_liftChains (hf : IsQuotientCoveringMap f π) (k : ℕ) :
    ∃ L : Chains ℤ M k →ₗ[ℤ] Chains ℤ E k, (∀ c, push ℤ f k (L c) = c) ∧
      (∀ c, c - L (push ℤ f k c) ∈ twistRelations (E := E) (1 : π →* ℤˣ) k) ∧
      ∀ (S : Set M) c, c ∈ supportedIn ℤ S k → L c ∈ supportedIn ℤ (f ⁻¹' S) k := by
  have : ContractibleSpace (Simplex k) :=
    (OAI.Analysis.FunctionSimplex.convex_stdSimplex ℝ (Fin (k + 1))).contractibleSpace
      ⟨_, (vertex (0 : Fin (k + 1))).2⟩
  have : LocallyPathConnectedSpace (Simplex k) :=
    (OAI.Analysis.FunctionSimplex.convex_stdSimplex ℝ (Fin (k + 1))).locallyPathConnectedSpace
  have hex : ∀ τ : C(Simplex k, M), ∃ l : C(Simplex k, E), f.comp l = τ := by
    intro τ
    obtain ⟨e, he⟩ := hf.surjective (τ (vertex 0))
    obtain ⟨l, ⟨-, hl⟩, -⟩ :=
      hf.isCoveringMap.existsUnique_continuousMap_lifts τ (vertex 0) e he
    exact ⟨l, ContinuousMap.ext fun a => congrFun hl a⟩
  choose l hl using hex
  set L : Chains ℤ M k →ₗ[ℤ] Chains ℤ E k :=
    linearExtend fun τ : C(Simplex k, M) => generator (l τ) with hL
  have hLg : ∀ τ : C(Simplex k, M), L (generator τ) = generator (l τ) := fun τ =>
    linearExtend_generator ..
  have hpL : ∀ c, push ℤ f k (L c) = c := by
    intro c
    have h : (push ℤ f k) ∘ₗ L = LinearMap.id := by
      refine Chains.hom_ext fun τ => ?_
      change push ℤ f k (L (generator τ)) = generator τ
      rw [hLg, push_generator, hl]
    exact LinearMap.congr_fun h c
  have htw : ∀ c, c - L (push ℤ f k c) ∈ twistRelations (E := E) (1 : π →* ℤˣ) k := by
    have hg : ∀ s : C(Simplex k, E), generator s - L (push ℤ f k (generator s)) ∈
        twistRelations (E := E) (1 : π →* ℤˣ) k := by
      intro s
      set t := l (f.comp s) with ht
      have h0 : f (s (vertex 0)) = f (t (vertex 0)) :=
        (DFunLike.congr_fun (hl (f.comp s)) (vertex 0)).symm
      obtain ⟨g, hg⟩ := hf.apply_eq_iff_mem_orbit.1 h0
      have hfs : ∀ (g : π) x, f (g • x) = f x := fun g x =>
        hf.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩
      have e : (translate π g : C(E, E)).comp t = s := by
        obtain ⟨u, -, huniq⟩ := hf.isCoveringMap.existsUnique_continuousMap_lifts
          (f.comp s) (vertex 0) (s (vertex 0)) rfl
        have h1 : (translate π g : C(E, E)).comp t = u := by
          refine huniq _ ⟨hg, funext fun a => ?_⟩
          change f (g • t a) = f (s a)
          rw [hfs]
          exact DFunLike.congr_fun (hl (f.comp s)) a
        have h2 : s = u := huniq _ ⟨rfl, rfl⟩
        rw [h1, ← h2]
      rw [push_generator, hLg, ← ht, ← e, ← push_generator ℤ (translate π g)]
      refine Submodule.subset_span ⟨(g, generator t), ?_⟩
      change push ℤ (translate π g) k (generator t) - (((1 : π →* ℤˣ) g : ℤˣ) : ℤ) •
        generator t = _
      rw [MonoidHom.one_apply, Units.val_one, one_smul]
    intro c
    induction c using Chains.induction with
    | z => simp only [map_zero, sub_self, zero_mem]
    | add x y hx hy =>
      rw [map_add, map_add, add_sub_add_comm]
      exact add_mem hx hy
    | unit s r =>
      rw [map_smul, map_smul, ← smul_sub]
      exact Submodule.smul_mem _ _ (hg s)
  refine ⟨L, hpL, htw, fun S c hc => ?_⟩
  have e : c = ∑ τ ∈ c.support, c τ • generator τ := by
    conv_lhs => rw [← Finsupp.sum_single c]
    refine Finset.sum_congr rfl fun τ _ => ?_
    exact (Finsupp.smul_single_one τ (c τ)).symm
  rw [e, map_sum]
  refine Submodule.sum_mem _ fun τ hτ => ?_
  rw [map_smul, hLg]
  refine Submodule.smul_mem _ _ (generator_mem_supported fun a => ?_)
  change f (l τ a) ∈ S
  rw [show f (l τ a) = τ a from DFunLike.congr_fun (hl τ) a]
  exact (Finsupp.mem_supported ℤ c).1 hc hτ a

theorem eventually_sum_push_mem (hf : IsQuotientCoveringMap f π) (x : E) (k : ℕ)
    {t : Chains ℤ E k} (ht : t ∈ twistRelations (E := E) (1 : π →* ℤˣ) k) :
    ∀ᶠ S : Finset π in atTop,
      ∑ g ∈ S, push ℤ (translate π g) k t ∈ supportedIn ℤ ({x}ᶜ : Set E) k := by
  classical
  have hfin : ∀ u : Chains ℤ E k, ∃ F : Finset π, ∀ h ∉ F,
      push ℤ (translate π h) k u ∈ supportedIn ℤ ({x}ᶜ : Set E) k := by
    intro u
    induction u using Chains.induction with
    | z => exact ⟨∅, fun _ _ => by rw [map_zero]; exact zero_mem _⟩
    | add a b ha hb =>
      obtain ⟨F, hF⟩ := ha
      obtain ⟨G, hG⟩ := hb
      refine ⟨F ∪ G, fun h hh => ?_⟩
      rw [Finset.mem_union, not_or] at hh
      rw [map_add]
      exact add_mem (hF h hh.1) (hG h hh.2)
    | unit τ r =>
      have hfinite : {h : π | ∃ a, h • τ a = x}.Finite := by
        choose U hU hdis using fun p : E => hf.disjoint p
        obtain ⟨s, -, hs⟩ := (isCompact_range τ.continuous).elim_nhds_subcover
          (fun p => interior (U p)) fun p _ => interior_mem_nhds.2 (hU p)
        have hsub : {h : π | ∃ a, h • τ a = x} ⊆
            ⋃ p ∈ s, {h : π | ∃ a, τ a ∈ U p ∧ h • τ a = x} := by
          rintro h ⟨a, ha⟩
          obtain ⟨p, hp, hap⟩ := mem_iUnion₂.1 (hs (mem_range_self a))
          exact mem_iUnion₂.2 ⟨p, hp, a, interior_subset hap, ha⟩
        refine (s.finite_toSet.biUnion fun p _ => Set.Subsingleton.finite ?_).subset hsub
        rintro h₁ ⟨a₁, hu₁, e₁⟩ h₂ ⟨a₂, hu₂, e₂⟩
        have e : (h₂⁻¹ * h₁) • τ a₁ = τ a₂ := by
          rw [mul_smul, e₁, ← e₂, inv_smul_smul]
        have h := hdis p (h₂⁻¹ * h₁) ⟨τ a₂, ⟨τ a₁, hu₁, e⟩, hu₂⟩
        exact (inv_mul_eq_one.1 h).symm
      refine ⟨hfinite.toFinset, fun h hh => ?_⟩
      rw [map_smul, push_generator]
      refine Submodule.smul_mem _ _ (generator_mem_supported fun a e => hh ?_)
      exact hfinite.mem_toFinset.2 ⟨a, e⟩
  refine Submodule.span_induction (p := fun t _ => ∀ᶠ S : Finset π in atTop,
    ∑ g ∈ S, push ℤ (translate π g) k t ∈ supportedIn ℤ ({x}ᶜ : Set E) k) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨⟨g₀, u⟩, rfl⟩
    obtain ⟨F, hF⟩ := hfin u
    filter_upwards [eventually_ge_atTop (F ∪ F.image (· * g₀⁻¹))] with S hS
    have hcomp : ∀ g, push ℤ (translate π g) k (push ℤ (translate π g₀) k u) =
        push ℤ (translate π (g * g₀)) k u := by
      intro g
      rw [push_comp]
      have e : (translate π g : C(E, E)).comp (translate π g₀) = translate π (g * g₀) :=
        ContinuousMap.ext fun y => (mul_smul g g₀ y).symm
      rw [e]
    set S' := S.map (Equiv.mulRight g₀).toEmbedding with hS'
    have h1 : F ⊆ S := Finset.union_subset_left hS
    have h2 : F ⊆ S' := by
      intro h hh
      refine Finset.mem_map.2 ⟨h * g₀⁻¹, ?_, ?_⟩
      · exact Finset.union_subset_right hS (Finset.mem_image_of_mem (· * g₀⁻¹) hh)
      · change h * g₀⁻¹ * g₀ = h
        rw [inv_mul_cancel_right]
    have hsum : ∑ g ∈ S, push ℤ (translate π g) k
        (push ℤ (translate π g₀) k u - (((1 : π →* ℤˣ) g₀ : ℤˣ) : ℤ) • u) =
        ∑ h ∈ S' \ F, push ℤ (translate π h) k u -
          ∑ h ∈ S \ F, push ℤ (translate π h) k u := by
      rw [MonoidHom.one_apply, Units.val_one, one_smul, Finset.sum_sdiff_eq_sub h2,
        Finset.sum_sdiff_eq_sub h1, sub_sub_sub_cancel_right, hS', Finset.sum_map,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [map_sub, hcomp]
      rfl
    change ∑ g ∈ S, push ℤ (translate π g) k
      (push ℤ (translate π g₀) k u - (((1 : π →* ℤˣ) g₀ : ℤˣ) : ℤ) • u) ∈ _
    rw [hsum]
    exact sub_mem (Submodule.sum_mem _ fun h hh => hF h (Finset.mem_sdiff.1 hh).2)
      (Submodule.sum_mem _ fun h hh => hF h (Finset.mem_sdiff.1 hh).2)
  · exact Eventually.of_forall fun S => by
      simp only [map_zero, Finset.sum_const_zero, zero_mem]
  · intro a b _ _ ha hb
    filter_upwards [ha, hb] with S h1 h2
    simp only [map_add, Finset.sum_add_distrib]
    exact add_mem h1 h2
  · intro r a _ ha
    filter_upwards [ha] with S h
    simp only [map_smul, ← Finset.smul_sum]
    exact Submodule.smul_mem _ _ h

theorem push_twistRelations_eq_zero (hf : ∀ (g : π) x, f (g • x) = f x) (k : ℕ)
    {t : Chains ℤ E k} (ht : t ∈ twistRelations (E := E) (1 : π →* ℤˣ) k) :
    push ℤ f k t = 0 := by
  refine Submodule.span_induction (p := fun y _ => push ℤ f k y = 0) ?_ (map_zero _)
    (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
    (fun a x _ hx => by rw [map_smul, hx, smul_zero]) ht
  rintro _ ⟨⟨g, d⟩, rfl⟩
  have e : f.comp (translate π g) = f := ContinuousMap.ext fun x => hf g x
  rw [map_sub, map_zsmul, push_comp, e, MonoidHom.one_apply, Units.val_one, one_smul, sub_self]

end Deck

section BaseSign

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {M : Type u} [TopologicalSpace M]
  {U : UniversalCover π Y} {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [IsManifold J ∞ M] {ξ : ProjectionBundle Y} {φ : C(M, Y)} {s : ℕ}
  (F : StableFraming J (ξ.pullback φ) s) (ε : BundleOrientation 1 U ξ)

def liftPoint (U : UniversalCover π Y) (φ : C(M, Y)) (m : M) : Cover U φ :=
  ⟨(m, (U.isQuotientCoveringMap.surjective (φ m)).choose),
    (U.isQuotientCoveringMap.surjective (φ m)).choose_spec.symm⟩

def baseSign (m : M) : ℤˣ := framingSign F ε (liftPoint U φ m)

theorem framingSign_eq_baseSign (x : Cover U φ) : framingSign F ε x = baseSign F ε x.1.1 := by
  have hb := Even.Cover.isQuotientCoveringMap_base U φ
  obtain ⟨g, hg⟩ := hb.apply_eq_iff_mem_orbit.1
    (show Even.Cover.base U φ x = Even.Cover.base U φ (liftPoint U φ x.1.1) from rfl)
  have h := (framingOrientation F ε).equivariant g (liftPoint U φ x.1.1)
  rw [MonoidHom.one_apply, one_mul] at h
  change framingSign F ε (g • liftPoint U φ x.1.1) = baseSign F ε x.1.1 at h
  rw [← h]
  exact congrArg _ hg.symm

theorem baseSign_eq_det (x : Cover U φ) (β : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ))
    (hβ : IsNormalFrame ξ (φ x.1.1) β) : (baseSign F ε x.1.1 : ℤ) =
      ε.sign x.1.2 β * (SignType.sign (LinearMap.det (framingAt F x.1.1 β)) : ℤ) := by
  rw [← framingSign_eq_baseSign]
  exact framingSign_eq F ε x β hβ

theorem eventually_baseSign (a : M) : ∀ᶠ m in 𝓝 a, (baseSign F ε m : ℤ) = baseSign F ε a *
    (SignType.sign (show E →L[ℝ] E from mfderiv J J (chartAt H a) m).det : ℤ) := by
  have hb := Even.Cover.isQuotientCoveringMap_base U φ
  have hopen : IsOpenMap (Even.Cover.base U φ) :=
    hb.isCoveringMap.isLocalHomeomorph.isOpenMap
  have h := framingSign_compatible F ε (liftPoint U φ a)
  refine hopen.nhds_le (liftPoint U φ a) ?_
  rw [mem_map]
  filter_upwards [h] with y hy
  change (baseSign F ε y.1.1 : ℤ) = baseSign F ε a *
    (SignType.sign (show E →L[ℝ] E from mfderiv J J (chartAt H a) y.1.1).det : ℤ)
  rw [← framingSign_eq_baseSign]
  exact hy

end BaseSign

section Framings

variable {Y : Type v} [TopologicalSpace Y] {M : Type u} [TopologicalSpace M] {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M] {ξ : ProjectionBundle Y}
  {φ : C(M, Y)} {s t : ℕ}

theorem det_framingAt_stabilize (F : StableFraming J (ξ.pullback φ) s) (j : ℕ) (m : M)
    (β : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) :
    LinearMap.det (framingAt (F.stabilize j) m β) = LinearMap.det (framingAt F m β) := by
  set e := (splitStab E (Fin ξ.rank → ℝ) s j).toLinearEquiv with he
  have h : framingAt (F.stabilize j) m β = e.symm.toLinearMap ∘ₗ
      (framingAt F m β).prodMap LinearMap.id ∘ₗ e.symm.symm.toLinearMap :=
    LinearMap.ext fun _ => rfl
  rw [h, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, mul_one]

omit [FiniteDimensional ℝ E] in
theorem det_framingAt_cast (F : StableFraming J (ξ.pullback φ) s) (h : s = t) (m : M)
    (β : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) :
    LinearMap.det (framingAt (h ▸ F) m β) = LinearMap.det (framingAt F m β) := by
  subst h
  rfl

theorem sign_det_framingAt_of_stablyHomotopic {F : StableFraming J (ξ.pullback φ) s}
    {F' : StableFraming J (ξ.pullback φ) t} (h : F.StablyHomotopic F') (m : M)
    (β : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) (hβ : IsNormalFrame ξ (φ m) β) :
    SignType.sign (LinearMap.det (framingAt F m β)) =
      SignType.sign (LinearMap.det (framingAt F' m β)) := by
  obtain ⟨j, k, hjk, Φ, h0, h1, hc⟩ := h
  set d : unitInterval → ℝ := fun τ => LinearMap.det (framingAt (Φ τ) m β) with hd
  have hd0 : d 0 = LinearMap.det (framingAt F m β) := by
    change LinearMap.det (framingAt (Φ 0) m β) = _
    rw [h0, det_framingAt_cast, det_framingAt_stabilize]
  have hd1 : d 1 = LinearMap.det (framingAt F' m β) := by
    change LinearMap.det (framingAt (Φ 1) m β) = _
    rw [h1, det_framingAt_stabilize]
  have hcont : Continuous d := by
    have h : Continuous fun τ => (framingAt (Φ τ) m β).toContinuousLinearMap := by
      refine continuous_clm_apply.2 fun z => ?_
      exact hc.comp (continuous_id.prodMk (continuous_const (y :=
        ((⟨m, z.1⟩ : TangentBundle J M), β z.2.1, z.2.2))))
    exact ContinuousLinearMap.continuous_det.comp h
  have hne : ∀ τ, d τ ≠ 0 := fun τ => det_framingAt_ne_zero (Φ τ) m hβ
  have hsign : ∀ a b : unitInterval, 0 < d a → 0 < d b := by
    intro a b ha
    rcases lt_or_gt_of_ne (hne b) with hb | hb
    · obtain ⟨τ, hτ⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨b, hb.le⟩ ⟨a, ha.le⟩
      exact absurd hτ (hne τ)
    · exact hb
  rw [← hd0, ← hd1]
  rcases lt_or_gt_of_ne (hne 0) with h | h
  · have h' : d 1 < 0 := by
      rcases lt_or_gt_of_ne (hne 1) with h1 | h1
      · exact h1
      · exact absurd (hsign 1 0 h1) h.not_gt
    rw [sign_neg h, sign_neg h']
  · rw [sign_pos h, sign_pos (hsign 0 1 h)]

end Framings

section Boundary

variable {Y : Type v} [TopologicalSpace Y] {n t : ℕ} {M N : Type u} [TopologicalSpace M]
  [ChartedSpace (ManifoldHalfSpace (n + 1)) M] [IsManifold (manifoldModel (n + 1)) ∞ M]
  [TopologicalSpace N] [ChartedSpace (ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1)) N]
  [IsManifold (cobordismModel (n + 1)) ∞ N] {ξ : ProjectionBundle Y} {φ : C(M, Y)} {ψ : C(N, Y)}

theorem det_framingAt_of_isBoundaryRestriction
    (G : StableFraming (cobordismModel (n + 1)) (ξ.pullback ψ) t) (f : M → N)
    (ν : (x : M) → TangentSpace (cobordismModel (n + 1)) (f x))
    (F : StableFraming (manifoldModel (n + 1)) (ξ.pullback φ) (t + 1))
    (h : ∀ x (v : TangentSpace (manifoldModel (n + 1)) x) (w : Fin ξ.amb → ℝ)
      (c : Fin (t + 1) → ℝ),
      let y := G.toFun (f x) (mfderiv (manifoldModel (n + 1)) (cobordismModel (n + 1)) f x v +
        c (Fin.last t) • ν x, w, fun i => c i.castSucc)
      F.toFun x (v, w, c) = (y.1.1, y.2.1, Fin.snoc (α := fun _ => ℝ) y.2.2 (y.1.2 0)))
    (x : M) (β : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) :
    LinearMap.det (framingAt F x β) = LinearMap.det (framingAt G (f x) β) *
      LinearMap.det (boundaryFrame (show (Fin (n + 1) → ℝ) →L[ℝ]
        (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (manifoldModel (n + 1)) (cobordismModel (n + 1)) f x)
        (-(show (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from ν x))) := by
  set D : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
    mfderiv (manifoldModel (n + 1)) (cobordismModel (n + 1)) f x with hD
  set w : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) := ν x with hw
  set Ψ : (((Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.rank → ℝ) × (Fin t → ℝ)) ≃ₗ[ℝ]
      (Fin (n + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (t + 1) → ℝ) :=
    { toFun := fun p => (p.1.1, p.2.1, Fin.snoc (α := fun _ => ℝ) p.2.2 (p.1.2 0))
      map_add' := fun p q => by
        refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
        induction i using Fin.lastCases with
        | last => simp
        | cast i => simp
      map_smul' := fun r p => by
        refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
        induction i using Fin.lastCases with
        | last => simp
        | cast i => simp
      invFun := fun q => ((q.1, EuclideanSpace.single 0 (q.2.2 (Fin.last t))), q.2.1,
        Fin.init (α := fun _ => ℝ) q.2.2)
      left_inv := fun p => by
        refine Prod.ext (Prod.ext rfl (PiLp.ext fun i => ?_))
          (Prod.ext rfl (Fin.init_snoc (α := fun _ => ℝ) _ _))
        rw [Subsingleton.elim i 0]
        simp
      right_inv := fun q => by
        refine Prod.ext rfl (Prod.ext rfl ?_)
        change Fin.snoc (α := fun _ => ℝ) (Fin.init (α := fun _ => ℝ) q.2.2)
          (EuclideanSpace.single (0 : Fin 1) (q.2.2 (Fin.last t)) 0) = q.2.2
        rw [PiLp.single_apply, ite_eq_left rfl]
        exact Fin.snoc_init_self _ } with hΨ
  set S : (((Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.rank → ℝ) × (Fin t → ℝ))
      →ₗ[ℝ] ((Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.rank → ℝ) × (Fin t → ℝ) :=
    (boundaryFrame D (-w)).prodMap LinearMap.id with hS
  have e : framingAt F x β = Ψ.toLinearMap ∘ₗ (framingAt G (f x) β ∘ₗ S) ∘ₗ
      Ψ.symm.toLinearMap := by
    refine LinearMap.ext fun p => ?_
    obtain ⟨v, o, c⟩ := p
    have h1 := h x v (β o) c
    have e1 : S (Ψ.symm (v, o, c)) = ((D v + c (Fin.last t) • w, o,
        fun i => c i.castSucc)) := by
      change (boundaryFrame D (-w) (v, EuclideanSpace.single 0 (c (Fin.last t))), o,
        Fin.init (α := fun _ => ℝ) c) = _
      rw [boundaryFrame_apply, PiLp.single_apply, ite_eq_left rfl, smul_neg, sub_neg_eq_add]
      rfl
    change F.toFun x (v, β o, c) = Ψ (framingAt G (f x) β (S (Ψ.symm (v, o, c))))
    rw [e1]
    exact h1
  rw [e, LinearMap.det_conj, LinearMap.det_comp, hS, LinearMap.det_prodMap, LinearMap.det_id,
    mul_one]

end Boundary

section Germs

variable {M : Type u} [TopologicalSpace M] {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [ChartedSpace H M]

theorem germClass_eq_sign_smul_chart {Z : Type} [TopologicalSpace Z] [T2Space Z] {n : ℕ}
    (i : C(Z, M)) (x : M) (T : (Fin (n + 1) → ℝ) ≃L[ℝ] E) {δ : ℝ} (hδ : 0 < δ)
    (k : C(Fin (n + 1) → ℝ, Z)) (hk : IsOpenEmbedding k)
    (hkx : ∀ u, i (k u) ∈ (chartAt H x).source ∧
      extChartAt J x (i (k u)) = extChartAt J x x + δ • T (squashChart (n + 1) u))
    (g : C(Fin (n + 1) → ℝ, Z)) (hg : IsOpenEmbedding g) (y : Z) (hy : g 0 = y)
    (hm : MapsTo g {0}ᶜ {y}ᶜ) (h0 : y ∈ (hk.toOpenPartialHomeomorph k).symm.source)
    (L : (Fin (n + 1) → ℝ) →L[ℝ] E) (hL : HasFDerivAt (fun u => extChartAt J x (i (g u))) L 0)
    (hdet : (T.symm.toContinuousLinearMap.comp L).det ≠ 0) :
    germClass g hm = (SignType.sign (T.symm.toContinuousLinearMap.comp L).det : ℤ) •
      relativeEquivChains (TopCat.of Z) ({y}ᶜ : Set Z) (n + 1)
        (chartLocalClass (n + 1) (hk.toOpenPartialHomeomorph k).symm y h0) := by
  subst hy
  set e := (hk.toOpenPartialHomeomorph k).symm with he
  have hinv : ∀ u, e (k u) = u := fun u => hk.toOpenPartialHomeomorph_left_inv k
  set w₀ := e (g 0) with hw₀
  have hkw : k w₀ = g 0 := by
    obtain ⟨u, hu⟩ : g 0 ∈ range k := by
      have h := h0
      change g 0 ∈ (hk.toOpenPartialHomeomorph k).target at h
      rwa [hk.toOpenPartialHomeomorph_target] at h
    rw [hw₀, ← hu, hinv]
  set v : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
    fun u => T.symm (δ⁻¹ • (extChartAt J x (i (g u)) - extChartAt J x x)) with hv
  have hchart : ∀ u w, k w = g u → v u = squashChart (n + 1) w := by
    intro u w h
    change T.symm (δ⁻¹ • (extChartAt J x (i (g u)) - extChartAt J x x)) = squashChart (n + 1) w
    rw [← h, (hkx w).2, add_sub_cancel_left, inv_smul_smul₀ hδ.ne', T.symm_apply_apply]
  have hv0 : v 0 = squashChart (n + 1) w₀ := hchart 0 w₀ hkw
  set Dw : (Fin (n + 1) → ℝ) ≃L[ℝ] Fin (n + 1) → ℝ :=
    (LinearMap.equivOfDetNeZero (squashDerivative w₀ : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ)
      (det_squashDerivative_pos w₀).ne').toContinuousLinearEquiv with hDw
  have hDwc : (Dw : (Fin (n + 1) → ℝ) →L[ℝ] Fin (n + 1) → ℝ) = squashDerivative w₀ :=
    ContinuousLinearMap.ext fun _ => rfl
  have hw₀s : w₀ ∈ (squashChart (n + 1)).source := mem_univ _
  have hsymm : (squashChart (n + 1)).symm (v 0) = w₀ := by
    rw [hv0]
    exact (squashChart (n + 1)).left_inv hw₀s
  have hsd : HasFDerivAt (squashChart (n + 1)).symm
      (Dw.symm : (Fin (n + 1) → ℝ) →L[ℝ] Fin (n + 1) → ℝ) (v 0) := by
    refine (squashChart (n + 1)).hasFDerivAt_symm (f' := Dw) ?_ ?_
    · rw [hv0]
      exact (squashChart (n + 1)).map_source hw₀s
    · rw [hsymm, hDwc]
      exact hasFDerivAt_squashChart w₀
  set M' : (Fin (n + 1) → ℝ) →L[ℝ] Fin (n + 1) → ℝ :=
    (Dw.symm : (Fin (n + 1) → ℝ) →L[ℝ] Fin (n + 1) → ℝ).comp
      (δ⁻¹ • T.symm.toContinuousLinearMap.comp L) with hM'
  have hvd : HasFDerivAt v (δ⁻¹ • T.symm.toContinuousLinearMap.comp L) 0 := by
    have h := (T.symm.toContinuousLinearMap.hasFDerivAt).comp (0 : Fin (n + 1) → ℝ)
      ((hL.sub_const (extChartAt J x x)).const_smul δ⁻¹)
    rw [ContinuousLinearMap.comp_smul] at h
    exact h
  have hed : HasFDerivAt (e ∘ g) M' 0 := by
    refine (hsd.comp (0 : Fin (n + 1) → ℝ) hvd).congr_of_eventuallyEq ?_
    have hmem : ∀ᶠ u in 𝓝 (0 : Fin (n + 1) → ℝ), g u ∈ range k := by
      refine g.continuous.continuousAt.eventually_mem (hk.isOpen_range.mem_nhds ?_)
      exact ⟨w₀, hkw⟩
    filter_upwards [hmem] with u hu
    obtain ⟨w, hw⟩ := hu
    change e (g u) = (squashChart (n + 1)).symm (v u)
    rw [hchart u w hw, ← hw, hinv]
    exact ((squashChart (n + 1)).left_inv (mem_univ _)).symm
  have hdM : M'.det = (LinearMap.det (squashDerivative w₀ :
      (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ))⁻¹ *
        (δ⁻¹ ^ (n + 1) * (T.symm.toContinuousLinearMap.comp L).det) := by
    change LinearMap.det (Dw.symm.toLinearEquiv.toLinearMap ∘ₗ
      (δ⁻¹ • (T.symm.toContinuousLinearMap.comp L).toLinearMap)) = _
    rw [LinearMap.det_comp, LinearMap.det_smul, finrank_fin_fun]
    exact congrArg (· * _) (LinearEquiv.det_coe_symm Dw.toLinearEquiv)
  have hpos1 : 0 < (LinearMap.det (squashDerivative w₀ :
      (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ))⁻¹ := inv_pos.2 (det_squashDerivative_pos w₀)
  have hpos2 : 0 < δ⁻¹ ^ (n + 1) := pow_pos (inv_pos.2 hδ) _
  have hM0 : M'.det ≠ 0 := by
    rw [hdM]
    exact mul_ne_zero hpos1.ne' (mul_ne_zero hpos2.ne' hdet)
  have hs : SignType.sign M'.det = SignType.sign (T.symm.toContinuousLinearMap.comp L).det := by
    rw [hdM, sign_mul, sign_mul, sign_pos hpos1, sign_pos hpos2, one_mul, one_mul]
  rw [← hs]
  exact relativeEquivChains_germ_eq_sign_smul e g hg hm h0 M' hed hM0

theorem exists_boundaryCollar_manifold {n : ℕ} {M B : Type u} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (ManifoldHalfSpace (n + 1)) M]
    [IsManifold (manifoldModel (n + 1)) ∞ M] [TopologicalSpace B] [T2Space B] [CompactSpace B]
    [SecondCountableTopology B] [ChartedSpace (Fin n → ℝ) B] [IsManifold (closedModel n) ∞ B]
    (b : B → M) (hb : Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞ b)
    (hr : range b ⊆ (manifoldModel (n + 1)).boundary M) {M₀ : Type} [TopologicalSpace M₀]
    [T2Space M₀] (eM : M₀ ≃ₜ M)
    (A : Set M₀) (hA : A = eM ⁻¹' range b) : Nonempty (ManifoldCollar (TopCat.of M₀) A) := by
  rcases isEmpty_or_nonempty B with hB | hB
  · have hA0 : A = ∅ := by
      rw [hA, range_eq_empty b, preimage_empty]
    have : IsEmpty A := by
      rw [hA0]
      infer_instance
    have : IsEmpty (∅ : Set M₀) := inferInstance
    exact ⟨{ carrier := ∅
             closed_carrier := isClosed_empty
             chart := Homeomorph.empty
             zero_apply := fun a => isEmptyElim a
             open_initial := by
               have e : (Subtype.val ∘ (Homeomorph.empty : (A × unitInterval) ≃ₜ (∅ : Set M₀))) ''
                   {p : A × unitInterval | (p.2 : ℝ) < 1} = ∅ := by
                 rw [image_eq_empty]
                 exact Subsingleton.elim _ _
               rw [e]
               exact isOpen_empty }⟩
  · obtain ⟨c, hc, hc0⟩ := Novikov.HomotopySphere.exists_collar hb hr
    have htime : ∀ t : unitInterval,
        (Novikov.HomotopySphere.halfLine t.1 t.2.1).1 0 = t.1 := fun t => rfl
    have hbe : IsEmbedding b := hb.isEmbedding
    let ψ : B ≃ₜ range b := hbe.toHomeomorph
    let α : A ≃ₜ B := (eM.sets (s := A) (t := range b) hA).trans ψ.symm
    have hα : ∀ a : A, b (α a) = eM a.1 := fun a => by
      change (ψ (ψ.symm ⟨eM a.1, _⟩)).1 = _
      rw [ψ.apply_symm_apply]
    let κ : A × unitInterval → M₀ := fun p =>
      eM.symm (c (α p.1, Novikov.HomotopySphere.halfLine p.2.1 p.2.2.1))
    have hhalf : Continuous fun t : unitInterval =>
        Novikov.HomotopySphere.halfLine t.1 t.2.1 := by
      refine Continuous.subtype_mk ?_ _
      exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_subtype_val)
    have hκ : Continuous κ := eM.symm.continuous.comp
      (hc.isOpenEmbedding.continuous.comp ((α.continuous.comp continuous_fst).prodMk
        (hhalf.comp continuous_snd)))
    have hκinj : Injective κ := by
      intro p q h
      have h' := hc.isOpenEmbedding.injective (eM.symm.injective h)
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h'
      refine Prod.ext (α.injective h₁) (Subtype.ext ?_)
      exact congrArg (fun v : EuclideanHalfSpace 1 => v.1 0) h₂
    have hAc : IsClosed A := by
      rw [hA]
      exact (isCompact_range hbe.continuous).isClosed.preimage eM.continuous
    have : CompactSpace A := by
      have : CompactSpace M₀ := eM.symm.compactSpace
      exact isCompact_iff_compactSpace.1 hAc.isCompact
    exact ⟨{ carrier := range κ
             closed_carrier := (isCompact_range hκ).isClosed
             chart := (hκ.isClosedEmbedding hκinj).isEmbedding.toHomeomorph
             zero_apply := fun a => by
               change eM.symm (c (α a, Novikov.HomotopySphere.halfLine 0 le_rfl)) = a.1
               rw [hc0, hα, eM.symm_apply_apply]
             open_initial := by
               have himage : (Subtype.val ∘ (hκ.isClosedEmbedding hκinj).isEmbedding.toHomeomorph) ''
                   {p : A × unitInterval | (p.2 : ℝ) < 1} =
                   eM.symm '' (c '' (univ ×ˢ {v : EuclideanHalfSpace 1 | v.1 0 < 1})) := by
                 ext y
                 constructor
                 · rintro ⟨p, hp, rfl⟩
                   exact ⟨_, ⟨(α p.1, Novikov.HomotopySphere.halfLine p.2.1 p.2.2.1),
                     ⟨mem_univ _, hp⟩, rfl⟩, rfl⟩
                 · rintro ⟨_, ⟨⟨z, v⟩, ⟨-, hv⟩, rfl⟩, rfl⟩
                   have h0 : 0 ≤ v.1 0 := v.2
                   refine ⟨(α.symm z, ⟨v.1 0, h0, le_of_lt hv⟩), hv, ?_⟩
                   change eM.symm (c (α (α.symm z),
                     Novikov.HomotopySphere.halfLine (v.1 0) h0)) = _
                   rw [α.apply_symm_apply, Novikov.HomotopySphere.halfLine_coordinate]
               rw [himage]
               refine eM.symm.isOpenMap _ (hc.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod ?_))
               exact isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp
                 continuous_subtype_val) continuous_const }⟩

end Germs

theorem germChain_sub_mem_of_hasFDerivAt {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace (n + 1)) M] {Z : Type} [TopologicalSpace Z] [T2Space Z]
    (i : Z ≃ₜ M) (x : M) {δ : ℝ} (hδ : 0 < δ) (h : C(Fin (n + 1) → ℝ, M))
    (hho : IsOpenEmbedding h)
    (hh : ∀ u, h u ∈ (chartAt (ManifoldHalfSpace (n + 1)) x).source ∧
      extChartAt (manifoldModel (n + 1)) x (h u) = extChartAt (manifoldModel (n + 1)) x x +
        δ • (ContinuousLinearEquiv.refl ℝ (Fin (n + 1) → ℝ)) (squashChart (n + 1) u))
    (g : C(Fin (n + 1) → ℝ, Z)) (hg : IsOpenEmbedding g) (y : Z) (hy : g 0 = y) {c : ℝ}
    (hc : 0 < c)
    (hd : HasFDerivAt (fun u => extChartAt (manifoldModel (n + 1)) x (i (g u)))
      (c • ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ)) 0) (hiy : i y = x) :
    germChain g - germChain ((⟨i.symm, i.symm.continuous⟩ : C(M, Z)).comp h) ∈
      pointBoundaries y n := by
  set k : C(Fin (n + 1) → ℝ, Z) := (⟨i.symm, i.symm.continuous⟩ : C(M, Z)).comp h with hk
  have hko : IsOpenEmbedding k := i.symm.isOpenEmbedding.comp hho
  have hh0 : h 0 = x := by
    refine (extChartAt (manifoldModel (n + 1)) x).injOn ?_ (mem_extChartAt_source x) ?_
    · rw [extChartAt_source]
      exact (hh 0).1
    · rw [(hh 0).2, squashChart_zero, map_zero, smul_zero, add_zero]
  have hk0 : k 0 = y := by
    change i.symm (h 0) = y
    rw [hh0, ← hiy, i.symm_apply_apply]
  have hgm : MapsTo g {0}ᶜ {y}ᶜ := fun u hu e => hu (hg.injective (e.trans hy.symm))
  have hkm : MapsTo k {0}ᶜ {y}ᶜ := fun u hu e => hu (hko.injective (e.trans hk0.symm))
  have h0 : y ∈ (hko.toOpenPartialHomeomorph k).symm.source := by
    change y ∈ (hko.toOpenPartialHomeomorph k).target
    rw [hko.toOpenPartialHomeomorph_target]
    exact ⟨0, hk0⟩
  have hdet : ((ContinuousLinearEquiv.refl ℝ (Fin (n + 1) → ℝ)).symm.toContinuousLinearMap.comp
      (c • ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ))).det = c ^ (n + 1) := by
    change LinearMap.det (c • (LinearMap.id : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ)) = _
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_fin_fun]
  have h1 := germClass_eq_sign_smul_chart (J := manifoldModel (n + 1)) (n := n)
    ⟨i, i.continuous⟩ x (ContinuousLinearEquiv.refl ℝ (Fin (n + 1) → ℝ)) hδ k hko
    (fun u => by
      change i (i.symm (h u)) ∈ _ ∧ extChartAt (manifoldModel (n + 1)) x (i (i.symm (h u))) = _
      rw [i.apply_symm_apply]
      exact hh u)
    g hg y hy hgm h0 (c • ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ)) hd
    (hdet ▸ (pow_pos hc _).ne')
  rw [hdet, sign_pos (pow_pos hc _), SignType.coe_one, one_smul] at h1
  have h2 : germClass k hkm = relativeEquivChains (TopCat.of Z) ({y}ᶜ : Set Z) (n + 1)
      (chartLocalClass (n + 1) (hko.toOpenPartialHomeomorph k).symm y h0) := by
    have key : ∀ (y : Z) (hy : k 0 = y) (hm : MapsTo k {0}ᶜ {y}ᶜ)
        (hs : y ∈ (hko.toOpenPartialHomeomorph k).symm.source),
        germClass k hm = relativeEquivChains (TopCat.of Z) ({y}ᶜ : Set Z) (n + 1)
          (chartLocalClass (n + 1) (hko.toOpenPartialHomeomorph k).symm y hs) := by
      intro y hy hm hs
      subst hy
      exact (relativeEquivChains_chartLocalClass (n + 1) k hko hm hs).symm
    exact key y hk0 hkm h0
  rw [← h2, germClass_eq_relativeClass, germClass_eq_relativeClass] at h1
  have h3 := mem_pointBoundaries_of_relativeClass_eq 1 (boundary_germChain g hgm)
    (boundary_germChain k hkm) (by rw [one_zsmul]; exact h1)
  rwa [one_zsmul] at h3

theorem nonempty_chartedSpace_of_germs {Z : Type*} [TopologicalSpace Z] {N : ℕ}
    (h : ∀ z : Z, ∃ k : C(Fin N → ℝ, Z), IsOpenEmbedding k ∧ k 0 = z) :
    Nonempty (ChartedSpace (Fin N → ℝ) Z) := by
  choose k hk hk0 using h
  let χ : Z → OpenPartialHomeomorph Z (Fin N → ℝ) := fun z =>
    ((hk z).toOpenPartialHomeomorph (k z)).symm
  refine ⟨{ atlas := range χ
            chartAt := χ
            mem_chart_source := fun z => ?_
            chart_mem_atlas := fun z => mem_range_self z }⟩
  change z ∈ ((hk z).toOpenPartialHomeomorph (k z)).target
  rw [(hk z).toOpenPartialHomeomorph_target]
  exact ⟨0, hk0 z⟩

section Transfer

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {U : UniversalCover π Y}
  {A : Set Y} {ξ : ProjectionBundle Y} {n : ℕ} {z : Chains ℤ U.space (n + 1)}

theorem exists_boundary_homeomorph_of_normalBordant {P Q : NormalMap.{u} ξ (n + 1)}
    (h : NormalBordant P Q) :
    ∃ e : (manifoldModel (n + 1)).boundary Q.manifold ≃ₜ
        (manifoldModel (n + 1)).boundary P.manifold, ∀ x, Q.map x.1 = P.map (e x).1 := by
  obtain ⟨B, c, ⟨G⟩⟩ := h
  have h₀ := c.boundary₀.isSmoothEmbedding.isEmbedding
  have h₁ := c.boundary₁.isSmoothEmbedding.isEmbedding
  let e : (manifoldModel (n + 1)).boundary Q.manifold ≃ₜ
      (manifoldModel (n + 1)).boundary P.manifold :=
    (Homeomorph.setCongr c.boundary₁.range_eq.symm).trans
      (h₁.toHomeomorph.symm.trans (h₀.toHomeomorph.trans
        (Homeomorph.setCongr c.boundary₀.range_eq)))
  refine ⟨e, fun x => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b, h₁.toHomeomorph b = Homeomorph.setCongr c.boundary₁.range_eq.symm x :=
    ⟨_, h₁.toHomeomorph.apply_symm_apply _⟩
  have hx : x.1 = c.boundary₁.toFun b := (congrArg Subtype.val hb).symm
  have he : (e x).1 = c.boundary₀.toFun b := by
    change (h₀.toHomeomorph (h₁.toHomeomorph.symm
      (Homeomorph.setCongr c.boundary₁.range_eq.symm x))).1 = _
    rw [← hb, h₁.toHomeomorph.symm_apply_apply]
    rfl
  rw [hx, he, ← G.map_upper, ← c.side_one, G.map_side]

theorem exists_germ_sub_mem_of_isOrientationChain {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (ManifoldHalfSpace (n + 1)) M] [IsManifold (manifoldModel (n + 1)) ∞ M]
    {φ : C(M, Y)} (o : Orientation (manifoldModel (n + 1)) 1 U φ)
    (lift : Chains ℤ (Cover U φ) (n + 1))
    (hl : IsOrientationChain (manifoldModel (n + 1)) o (ContinuousLinearEquiv.refl ℝ _) lift)
    (hbd : boundary ℤ n (push ℤ (Even.Cover.base U φ) (n + 1) lift) ∈
      supportedIn ℤ ((manifoldModel (n + 1)).boundary M) n)
    (m : M) (hm : (manifoldModel (n + 1)).IsInteriorPoint m) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ h : C(Fin (n + 1) → ℝ, M), IsOpenEmbedding h ∧
      (∀ u, h u ∈ (chartAt (ManifoldHalfSpace (n + 1)) m).source ∧
        (manifoldModel (n + 1)).IsInteriorPoint (h u) ∧
        extChartAt (manifoldModel (n + 1)) m (h u) = extChartAt (manifoldModel (n + 1)) m m +
          δ • (ContinuousLinearEquiv.refl ℝ (Fin (n + 1) → ℝ)) (squashChart (n + 1) u)) ∧
      push ℤ (Even.Cover.base U φ) (n + 1) lift -
        ((o.sign (liftPoint U φ m) : ℤ) * simplexSign n) • germChain h ∈ pointBoundaries m n := by
  set cM : Chains ℤ M (n + 1) := push ℤ (Even.Cover.base U φ) (n + 1) lift with hcM
  set κ := simplexSign n with hκ
  have hbP := Even.Cover.isQuotientCoveringMap_base U φ
  have hmb : m ∉ (manifoldModel (n + 1)).boundary M :=
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hm
  have hcMbd : boundary ℤ n cM ∈ supportedIn ℤ ((manifoldModel (n + 1)).boundary M) n := hbd
  set xh := liftPoint U φ m with hxh
  obtain ⟨s, ⟨r, hr, hs⟩, hcen, hsum⟩ := hl xh hm
  have hfib : ∀ a, Even.Cover.base U φ (s a) = Even.Cover.base U φ xh → s a = xh := by
    intro a ha
    refine hcen a ?_
    have h := (hs a).2
    rw [show (s a).1.1 = xh.1.1 from ha, left_eq_add, smul_eq_zero] at h
    exact (ContinuousLinearEquiv.refl ℝ _).map_eq_zero_iff.1 (h.resolve_left hr.ne')
  have hz : (supportedComplex ℤ ({Even.Cover.base U φ xh}ᶜ : Set M)).projection.f
      (n + 1) cM ∈ (Relative.complex ℤ
        ({Even.Cover.base U φ xh}ᶜ : Set M)).cycles (n + 1) :=
    (supportedComplex ℤ _).projection_mem_cycles.2
      (supportedComplex_mono (subset_compl_singleton_iff.2 hmb) _ hcMbd)
  have hμ : (supportedComplex ℤ ({Even.Cover.base U φ xh}ᶜ : Set M)).projection.f
      (n + 1) (generator ((Even.Cover.base U φ).comp s)) ∈ (Relative.complex ℤ
        ({Even.Cover.base U φ xh}ᶜ : Set M)).cycles (n + 1) := by
    refine (supportedComplex ℤ _).projection_mem_cycles.2 ?_
    change boundary ℤ n (generator ((Even.Cover.base U φ).comp s)) ∈
      supportedIn ℤ ({Even.Cover.base U φ xh}ᶜ : Set M) n
    rw [boundary_generator]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (generator_mem_supported fun q h => ?_)
    have h1 := hfib _ h
    have h2 := (hs (facet i q)).2
    rw [h1, left_eq_add, smul_eq_zero] at h2
    exact simplexCoord_ne_zero_of_mem_boundary (SimplexBoundary.facet_mem_boundary i q)
      ((ContinuousLinearEquiv.refl ℝ _).map_eq_zero_iff.1 (h2.resolve_left hr.ne'))
  have h1 := Even.push_sub_mem_of_sum hbP lift s xh (o.sign xh) hz hfib hμ (by
    filter_upwards [hsum] with S hS
    simpa only [MonoidHom.one_apply, Units.val_one, one_smul] using hS)
  obtain ⟨δm, hδm, h, hho, hh⟩ := exists_germ (manifoldModel (n + 1)) hm
    (ContinuousLinearEquiv.refl ℝ (Fin (n + 1) → ℝ))
  have h2 := simplex_sub_germ_mem (manifoldModel (n + 1)) m
    (ContinuousLinearEquiv.refl ℝ (Fin (n + 1) → ℝ)) ((Even.Cover.base U φ).comp s) hr
    hs h hδm (fun u => ⟨(hh u).1, (hh u).2.2⟩)
  have h3 : cM - ((o.sign xh : ℤ) * κ) • germChain h ∈ pointBoundaries m n := by
    have e : cM - ((o.sign xh : ℤ) * κ) • germChain h =
        (cM - (o.sign xh : ℤ) • generator ((Even.Cover.base U φ).comp s)) +
          (o.sign xh : ℤ) •
            (generator ((Even.Cover.base U φ).comp s) - (κ : ℤ) • germChain h) := by
      rw [smul_sub, smul_smul]
      abel
    rw [e]
    exact add_mem h1 (Submodule.smul_mem _ _ h2)
  exact ⟨δm, hδm, h, hho, hh, h3⟩

theorem exists_bordismChains_of_normalBordism {P Q : NormalMap.{u} ξ (n + 1)}
    {B : CompactManifold.{u} (closedModel n)} {c : RelativeCobordism P.manifold Q.manifold B}
    (G : NormalBordism P Q c) (ε : BundleOrientation 1 U ξ) :
    ∃ (a : Chains ℤ Q.manifold (n + 1)) (b : Chains ℤ P.manifold (n + 1)),
      boundary ℤ n a ∈ supportedIn ℤ (range c.boundary₁.toFun) n ∧
      boundary ℤ n b ∈ supportedIn ℤ (range c.boundary₀.toFun) n ∧
      (∀ (T : Type v) [TopologicalSpace T] (F : C(c.total, T)) (P' : C(P.manifold, T))
        (Q' : C(Q.manifold, T)), (∀ x, F (c.lower x) = P' x) → (∀ x, F (c.upper x) = Q' x) →
        (∀ b t, F (c.side (b, t)) = P' (c.boundary₀.toFun b)) →
        push ℤ Q' (n + 1) a - push ℤ P' (n + 1) b ∈ LinearMap.range (boundary ℤ (n + 1))) ∧
      (∀ x : Q.manifold, (manifoldModel (n + 1)).IsInteriorPoint x →
        ∃ σ : C(Fin (n + 1) → ℝ, Q.manifold), ∃ cst : ℝ, 0 < cst ∧ IsOpenEmbedding σ ∧ σ 0 = x ∧
          HasFDerivAt (fun u => extChartAt (manifoldModel (n + 1)) x (σ u))
            (cst • ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ)) 0 ∧
          a - (baseSign Q.framing ε x : ℤ) • germChain σ ∈ pointBoundaries x n) ∧
      ∀ x : P.manifold, (manifoldModel (n + 1)).IsInteriorPoint x →
        ∃ σ : C(Fin (n + 1) → ℝ, P.manifold), ∃ cst : ℝ, 0 < cst ∧ IsOpenEmbedding σ ∧ σ 0 = x ∧
          HasFDerivAt (fun u => extChartAt (manifoldModel (n + 1)) x (σ u))
            (cst • ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ)) 0 ∧
          b - (baseSign P.framing ε x : ℤ) • germChain σ ∈ pointBoundaries x n := by
  set J := cobordismModel (n + 1) with hJ
  set Ab := J.boundary c.total with hAdef
  have hAc : IsClosed Ab :=
    Novikov.HomotopySphere.EvenSurgery.Closing.isClosed_cobordismBoundary
  set sW := baseSign G.framing ε with hsW
  have := Novikov.HomotopySphere.small_of_secondCountable c.total
  have := Novikov.HomotopySphere.small_of_secondCountable P.manifold
  have := Novikov.HomotopySphere.small_of_secondCountable Q.manifold
  have := Novikov.HomotopySphere.small_of_secondCountable B
  let W₀ := Shrink.{0} c.total
  let : TopologicalSpace W₀ := TopologicalSpace.induced (equivShrink c.total).symm inferInstance
  let eW : W₀ ≃ₜ c.total := (equivShrink c.total).symm.toHomeomorphOfIsInducing ⟨rfl⟩
  have : T2Space W₀ := eW.symm.t2Space
  have : CompactSpace W₀ := eW.symm.compactSpace
  let MP₀ := Shrink.{0} P.manifold
  let : TopologicalSpace MP₀ :=
    TopologicalSpace.induced (equivShrink P.manifold).symm inferInstance
  let eP : MP₀ ≃ₜ P.manifold :=
    (equivShrink P.manifold).symm.toHomeomorphOfIsInducing ⟨rfl⟩
  have : T2Space MP₀ := eP.symm.t2Space
  have : CompactSpace MP₀ := eP.symm.compactSpace
  let MQ₀ := Shrink.{0} Q.manifold
  let : TopologicalSpace MQ₀ :=
    TopologicalSpace.induced (equivShrink Q.manifold).symm inferInstance
  let eQ : MQ₀ ≃ₜ Q.manifold :=
    (equivShrink Q.manifold).symm.toHomeomorphOfIsInducing ⟨rfl⟩
  have : T2Space MQ₀ := eQ.symm.t2Space
  have : CompactSpace MQ₀ := eQ.symm.compactSpace
  let B₀ := Shrink.{0} B
  let : TopologicalSpace B₀ := TopologicalSpace.induced (equivShrink B).symm inferInstance
  let eB : B₀ ≃ₜ B := (equivShrink B).symm.toHomeomorphOfIsInducing ⟨rfl⟩
  have : CompactSpace B₀ := eB.symm.compactSpace
  let : ChartedSpace (ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1)) W₀ :=
    chartedSpaceOfHomeomorph eW
  have : IsManifold J ∞ W₀ := isManifold_chartedSpaceOfHomeomorph J eW
  set A₀ : Set W₀ := eW ⁻¹' Ab with hA₀
  have hA₀c : IsClosed A₀ := hAc.preimage eW.continuous
  have hbd₀ : J.boundary W₀ = A₀ := rfl
  obtain ⟨C⟩ := Novikov.HomotopySphere.EvenSurgery.Closing.exists_boundaryCollar
    (n := n) (W := W₀)
  have hcol : Nonempty (ManifoldCollar (TopCat.of W₀) A₀) := by
    rw [← hbd₀]
    exact ⟨{ carrier := range C.map
             closed_carrier := C.closedEmbedding.isClosed_range
             chart := C.closedEmbedding.isEmbedding.toHomeomorph
             zero_apply := C.zero
             open_initial := C.open_initial }⟩
  obtain ⟨K⟩ := hcol
  have hint : ∀ x : c.total, x ∉ Ab → J.IsInteriorPoint x := fun x hx =>
    (J.isInteriorPoint_or_isBoundaryPoint x).resolve_right hx
  have hgW : ∀ x : c.total, x ∉ Ab → ∃ δ : ℝ, 0 < δ ∧ ∃ g : C(Fin (n + 2) → ℝ, c.total),
      IsOpenEmbedding g ∧ ∀ u, g u ∈ (chartAt (ModelProd (ManifoldHalfSpace (n + 1))
        (EuclideanHalfSpace 1)) x).source ∧ J.IsInteriorPoint (g u) ∧
        extChartAt J x (g u) = extChartAt J x x + δ • collarFrame n (squashChart (n + 2) u) :=
    fun x hx => exists_germ J (hint x hx) (collarFrame n)
  choose δ hδ g hgo hg using hgW
  have hA₀o : IsOpen (A₀ᶜ) := hA₀c.isOpen_compl
  set Z := ↥(A₀ᶜ) with hZ
  let ι : C(Z, c.total) := ⟨fun z => eW z.1, eW.continuous.comp continuous_subtype_val⟩
  have hι : ∀ z : Z, ι z ∉ Ab := fun z => z.2
  have hιo : IsOpenEmbedding ι := eW.isOpenEmbedding.comp hA₀o.isOpenEmbedding_subtypeVal
  have hmemZ : ∀ (z : Z) u, eW.symm (g (ι z) (hι z) u) ∈ A₀ᶜ := by
    intro z u h
    change eW (eW.symm (g (ι z) (hι z) u)) ∈ Ab at h
    rw [eW.apply_symm_apply] at h
    exact (J.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hg _ (hι z) u).2.1 h
  let k : Z → C(Fin (n + 2) → ℝ, Z) := fun z =>
    ⟨fun u => ⟨eW.symm (g (ι z) (hι z) u), hmemZ z u⟩,
      (eW.symm.continuous.comp (g (ι z) (hι z)).continuous).subtype_mk _⟩
  have hιk : ∀ z u, ι (k z u) = g (ι z) (hι z) u := fun z u => eW.apply_symm_apply _
  have hko : ∀ z, IsOpenEmbedding (k z) := fun z =>
    (hA₀o.isOpenEmbedding_subtypeVal.of_comp_iff (k z)).1
      (eW.symm.isOpenEmbedding.comp (hgo (ι z) (hι z)))
  have hkx : ∀ (z : Z) u, ι (k z u) ∈ (chartAt (ModelProd (ManifoldHalfSpace (n + 1))
      (EuclideanHalfSpace 1)) (ι z)).source ∧
      extChartAt J (ι z) (ι (k z u)) =
        extChartAt J (ι z) (ι z) + δ (ι z) (hι z) • collarFrame n (squashChart (n + 2) u) := by
    intro z u
    rw [hιk]
    exact ⟨(hg _ (hι z) u).1, (hg _ (hι z) u).2.2⟩
  have hk0 : ∀ z, k z 0 = z := by
    intro z
    refine hιo.injective ((extChartAt J (ι z)).injOn ?_ (mem_extChartAt_source (ι z)) ?_)
    · rw [extChartAt_source]
      exact (hkx z 0).1
    · rw [(hkx z 0).2, squashChart_zero, map_zero, smul_zero, add_zero]
  have hkm : ∀ z, MapsTo (k z) {0}ᶜ {z}ᶜ := fun z u hu e =>
    hu ((hko z).injective (e.trans (hk0 z).symm))
  let e : ∀ z : Z, OpenPartialHomeomorph Z (Fin (n + 2) → ℝ) := fun z =>
    ((hko z).toOpenPartialHomeomorph (k z)).symm
  have he : ∀ z w, w ∈ range (k z) → w ∈ (e z).source := by
    intro z w hw
    change w ∈ ((hko z).toOpenPartialHomeomorph (k z)).target
    rwa [(hko z).toOpenPartialHomeomorph_target]
  let : ChartedSpace (Fin (n + 1 + 1) → ℝ) Z :=
    { atlas := range e
      chartAt := e
      mem_chart_source := fun z => he z z ⟨0, hk0 z⟩
      chart_mem_atlas := fun z => mem_range_self z }
  let o : ∀ z : Z, Relative.Homology ℤ ({z}ᶜ : Set Z) (n + 1 + 1) := fun z =>
    (sW (ι z) : ℤ) • germClass (k z) (hkm z)
  have hchart : ∀ z : Z, germClass (k z) (hkm z) =
      relativeEquivChains (TopCat.of Z) ({z}ᶜ : Set Z) (n + 2)
        (chartLocalClass (n + 2) (e z) z (he z z ⟨0, hk0 z⟩)) := by
    intro z
    have hz : k z 0 ∈ (e z).source := he z _ (mem_range_self _)
    have h := relativeEquivChains_chartLocalClass (n + 2) (k z) (hko z)
      (show MapsTo (k z) {0}ᶜ {k z 0}ᶜ by rw [hk0]; exact hkm z) hz
    have key : ∀ (y : Z) (hy : k z 0 = y) (hm : MapsTo (k z) {0}ᶜ {y}ᶜ) (hs : y ∈ (e z).source),
        germClass (k z) hm = relativeEquivChains (TopCat.of Z) ({y}ᶜ : Set Z) (n + 2)
          (chartLocalClass (n + 2) (e z) y hs) := by
      intro y hy hm hs
      subst hy
      exact h.symm
    exact key z (hk0 z) (hkm z) _
  have hcompat : CompatibleLocalClasses (n + 1 + 1) o := by
    refine compatibleLocalClasses_of_charts o fun x => ⟨e x, he x x ⟨0, hk0 x⟩, sW (ι x), ?_⟩
    have h1 : ∀ᶠ y in 𝓝 x, y ∈ range (k x) :=
      (hko x).isOpen_range.mem_nhds ⟨0, hk0 x⟩
    have h2 := ι.continuous.continuousAt.eventually (eventually_baseSign G.framing ε (ι x))
    filter_upwards [h1, h2] with y hy hsy hys
    obtain ⟨u, hu⟩ := hy
    have hsrc : ι y ∈ (chartAt (ModelProd (ManifoldHalfSpace (n + 1))
        (EuclideanHalfSpace 1)) (ι x)).source := hu ▸ (hkx x u).1
    set D := tangentCoordChange J (ι y) (ι x) (ι y) with hD
    have hDm : (show ((Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
        ((Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) from
          mfderiv J J (chartAt (ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1))
            (ι x)) (ι y)) = D := mfderiv_chartAt_eq_tangentCoordChange hsrc
    have hy1 : ι y ∈ (extChartAt J (ι x)).source := by rwa [extChartAt_source]
    have hy2 : ι y ∈ (extChartAt J (ι y)).source := mem_extChartAt_source _
    have hyi : J.IsInteriorPoint (ι y) := hint _ (hι y)
    have hcc : HasFDerivAt (extChartAt J (ι x) ∘ (extChartAt J (ι y)).symm) D
        (extChartAt J (ι y) (ι y)) :=
      (hasFDerivWithinAt_tangentCoordChange ⟨hy2, hy1⟩).hasFDerivAt
        (mem_of_superset (isOpen_interior.mem_nhds (J.isInteriorPoint_iff.1 hyi))
          (interior_subset.trans (extChartAt_target_subset_range (ι y))))
    set L : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
      D.comp (δ (ι y) (hι y) • (collarFrame n).toContinuousLinearMap) with hL
    have hLd : HasFDerivAt (fun u => extChartAt J (ι x) (ι (k y u))) L 0 := by
      have h1 : HasFDerivAt (fun u => extChartAt J (ι y) (ι (k y u)))
          (δ (ι y) (hι y) • (collarFrame n).toContinuousLinearMap) 0 := by
        have h : HasFDerivAt (squashChart (n + 2))
            (ContinuousLinearMap.id ℝ (Fin (n + 2) → ℝ)) 0 :=
          squashDerivative_zero (n + 2) ▸ hasFDerivAt_squashChart 0
        have h' := (((collarFrame n).toContinuousLinearMap.hasFDerivAt.comp
          (0 : Fin (n + 2) → ℝ) h).const_smul (δ (ι y) (hι y))).const_add
            (extChartAt J (ι y) (ι y))
        rw [ContinuousLinearMap.comp_id] at h'
        exact h'.congr_of_eventuallyEq (Eventually.of_forall fun u => (hkx y u).2)
      have h2 : HasFDerivAt (extChartAt J (ι x) ∘ (extChartAt J (ι y)).symm) D
          (extChartAt J (ι y) (ι (k y 0))) := by
        rw [hk0]
        exact hcc
      refine (h2.comp (0 : Fin (n + 2) → ℝ) h1).congr_of_eventuallyEq
        (Eventually.of_forall fun u => ?_)
      change _ = extChartAt J (ι x) ((extChartAt J (ι y)).symm
        (extChartAt J (ι y) (ι (k y u))))
      rw [(extChartAt J (ι y)).left_inv (by rw [extChartAt_source]; exact (hkx y u).1)]
    have hDD : D.det * (tangentCoordChange J (ι x) (ι y) (ι y)).det = 1 := by
      have h : D.comp (tangentCoordChange J (ι x) (ι y) (ι y)) =
          ContinuousLinearMap.id ℝ _ := by
        refine ContinuousLinearMap.ext fun v => ?_
        change tangentCoordChange J (ι y) (ι x) (ι y)
          (tangentCoordChange J (ι x) (ι y) (ι y) v) = v
        rw [tangentCoordChange_comp ⟨⟨hy1, hy2⟩, hy1⟩, tangentCoordChange_self hy1]
      have h' := congrArg (fun f : ((Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
          ((Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) => LinearMap.det f.toLinearMap) h
      change LinearMap.det (D.toLinearMap ∘ₗ
        (tangentCoordChange J (ι x) (ι y) (ι y)).toLinearMap) = LinearMap.det LinearMap.id at h'
      rwa [LinearMap.det_comp, LinearMap.det_id] at h'
    have hD0 : D.det ≠ 0 := left_ne_zero_of_mul_eq_one hDD
    have hdet : ((collarFrame n).symm.toContinuousLinearMap.comp L).det =
        δ (ι y) (hι y) ^ (n + 2) * D.det := by
      have h : (collarFrame n).symm.toContinuousLinearMap.toLinearMap ∘ₗ L.toLinearMap =
          δ (ι y) (hι y) • ((collarFrame n).symm.toLinearEquiv.toLinearMap ∘ₗ D.toLinearMap ∘ₗ
            (collarFrame n).symm.toLinearEquiv.symm.toLinearMap) := by
        refine LinearMap.ext fun v => ?_
        change (collarFrame n).symm (D (δ (ι y) (hι y) • collarFrame n v)) =
          δ (ι y) (hι y) • (collarFrame n).symm (D (collarFrame n v))
        rw [map_smul, map_smul]
      change LinearMap.det ((collarFrame n).symm.toContinuousLinearMap.toLinearMap ∘ₗ
        L.toLinearMap) = _
      rw [h, LinearMap.det_smul, LinearMap.det_conj, finrank_fin_fun]
    have hdet0 : ((collarFrame n).symm.toContinuousLinearMap.comp L).det ≠ 0 := by
      rw [hdet]
      exact mul_ne_zero (pow_ne_zero _ (hδ _ _).ne') hD0
    have hgy := germClass_eq_sign_smul_chart (J := J) (n := n + 1) ι (ι x) (collarFrame n)
      (hδ _ (hι x)) (k x) (hko x) (hkx x) (k y) (hko y) y (hk0 y) (hkm y) hys L hLd hdet0
    have hs : SignType.sign ((collarFrame n).symm.toContinuousLinearMap.comp L).det =
        SignType.sign D.det := by
      rw [hdet, sign_mul, sign_pos (pow_pos (hδ _ _) _), one_mul]
    change (sW (ι y) : ℤ) • germClass (k y) (hkm y) = _
    have hsy' : (sW (ι y) : ℤ) = sW (ι x) * (SignType.sign D.det : ℤ) := by
      rw [← hDm]
      exact hsy
    rw [hgy, hs, smul_smul, hsy', mul_assoc, signType_coe_mul_self hD0, mul_one]
  have hgen : ∀ z : Z, ∃ f : Relative.Homology ℤ ({z}ᶜ : Set Z) (n + 1 + 1) ≃ₗ[ℤ] ℤ,
      f (o z) = 1 := by
    intro z
    have hpre : ({0}ᶜ : Set (Fin (n + 2) → ℝ)) = k z ⁻¹' ({z}ᶜ) := by
      ext u
      refine ⟨fun hu => hkm z hu, fun hu h => hu ?_⟩
      rw [mem_singleton_iff.1 h, hk0]
      rfl
    have hcov : range (k z) ∪ ({z}ᶜ : Set Z) = univ := by
      refine eq_univ_of_forall fun w => ?_
      by_cases hw : w = z
      · exact Or.inl ⟨0, (hk0 z).trans hw.symm⟩
      · exact Or.inr hw
    have hq := relativeExcision_of_preimage (k z) hpre (hkm z) isOpen_compl_singleton
      (hko z) hcov
    set q := (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (n + 2) → ℝ)) ({z}ᶜ : Set Z) (k z)
      (hkm z)).homologyEquiv hq (n + 2) with hqdef
    have h1 : (q.symm.trans (RealLocalHomology.Cycles.topEquiv (n + 2)))
        (germClass (k z) (hkm z)) = 1 := by
      change RealLocalHomology.Cycles.topEquiv (n + 2) (q.symm (germClass (k z) (hkm z))) = 1
      have h : q.symm (germClass (k z) (hkm z)) = localStandardClass (n + 2) :=
        q.symm_apply_apply _
      rw [h, localStandardClass, LinearEquiv.apply_symm_apply]
    refine ⟨(q.symm.trans (RealLocalHomology.Cycles.topEquiv (n + 2))).trans
      (LinearEquiv.smulOfUnit (sW (ι z))), ?_⟩
    change (sW (ι z) : ℤˣ) • ((q.symm.trans (RealLocalHomology.Cycles.topEquiv (n + 2)))
      ((sW (ι z) : ℤ) • germClass (k z) (hkm z))) = 1
    rw [map_zsmul, h1, Units.smul_def, smul_eq_mul, smul_eq_mul, mul_one, ← Units.val_mul,
      Int.units_mul_self, Units.val_one]
  have hmapA : ∀ {X : Type u} {X₀ : Type} [TopologicalSpace X] [TopologicalSpace X₀] (eX : X₀ ≃ₜ X)
      (f : X → c.total), range (fun x => eW.symm (f (eX x))) = eW ⁻¹' range f := by
    intro X X₀ _ _ eX f
    ext w
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨eX x, (eW.apply_symm_apply _).symm⟩
    · rintro ⟨x, hx⟩
      refine ⟨eX.symm x, ?_⟩
      change eW.symm (f (eX (eX.symm x))) = w
      rw [eX.apply_symm_apply, hx, eW.symm_apply_apply]
  have hlc : Continuous c.lower := c.lower_isSmoothEmbedding.isEmbedding.continuous
  have huc : Continuous c.upper := c.upper_isSmoothEmbedding.isEmbedding.continuous
  have hsc : Continuous c.side := c.side_isSmoothEmbedding.isEmbedding.continuous
  have h0c : Continuous c.boundary₀.toFun := c.boundary₀.isSmoothEmbedding.isEmbedding.continuous
  have h1c : Continuous c.boundary₁.toFun := c.boundary₁.isSmoothEmbedding.isEmbedding.continuous
  let lower₀ : C(MP₀, W₀) := ⟨fun x => eW.symm (c.lower (eP x)),
    eW.symm.continuous.comp (hlc.comp eP.continuous)⟩
  let upper₀ : C(MQ₀, W₀) := ⟨fun x => eW.symm (c.upper (eQ x)),
    eW.symm.continuous.comp (huc.comp eQ.continuous)⟩
  let side₀ : C(B₀ × unitInterval, W₀) := ⟨fun p => eW.symm (c.side (eB p.1, p.2)),
    eW.symm.continuous.comp (hsc.comp
      ((eB.continuous.comp continuous_fst).prodMk continuous_snd))⟩
  let dP : C(B₀, MP₀) := ⟨fun b => eP.symm (c.boundary₀.toFun (eB b)),
    eP.symm.continuous.comp (h0c.comp eB.continuous)⟩
  let dQ : C(B₀, MQ₀) := ⟨fun b => eQ.symm (c.boundary₁.toFun (eB b)),
    eQ.symm.continuous.comp (h1c.comp eB.continuous)⟩
  have hlower : Injective lower₀ := fun x y h =>
    eP.injective (c.lower_isSmoothEmbedding.isEmbedding.injective (eW.symm.injective h))
  have hupper : Injective upper₀ := fun x y h =>
    eQ.injective (c.upper_isSmoothEmbedding.isEmbedding.injective (eW.symm.injective h))
  have hside : Injective side₀ := by
    intro p q h
    have h' := c.side_isSmoothEmbedding.isEmbedding.injective (eW.symm.injective h)
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
    exact Prod.ext (eB.injective h1) h2
  have hdisj : Disjoint (range lower₀) (range upper₀) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact Set.disjoint_left.1 c.disjoint_lower_upper ⟨eP x, rfl⟩ ⟨eQ y, eW.symm.injective hy⟩
  have hside0 : ∀ b, side₀ (b, 0) = lower₀ (dP b) := by
    intro b
    change eW.symm (c.side (eB b, 0)) =
      eW.symm (c.lower (eP (eP.symm (c.boundary₀.toFun (eB b)))))
    rw [eP.apply_symm_apply, c.side_zero]
  have hside1 : ∀ b, side₀ (b, 1) = upper₀ (dQ b) := by
    intro b
    change eW.symm (c.side (eB b, 1)) =
      eW.symm (c.upper (eQ (eQ.symm (c.boundary₁.toFun (eB b)))))
    rw [eQ.apply_symm_apply, c.side_one]
  have hsl : ∀ p, side₀ p ∈ range lower₀ → p.2 = 0 := by
    rintro p ⟨x, hx⟩
    exact c.eq_zero_of_side_mem_lower (eB p.1, p.2) ⟨eP x, eW.symm.injective hx⟩
  have hsu : ∀ p, side₀ p ∈ range upper₀ → p.2 = 1 := by
    rintro p ⟨x, hx⟩
    exact c.eq_one_of_side_mem_upper (eB p.1, p.2) ⟨eQ x, eW.symm.injective hx⟩
  have hA₀eq : A₀ = range lower₀ ∪ range side₀ ∪ range upper₀ := by
    have e1 : range lower₀ = eW ⁻¹' range c.lower := hmapA eP c.lower
    have e2 : range upper₀ = eW ⁻¹' range c.upper := hmapA eQ c.upper
    have e3 : range side₀ = eW ⁻¹' range c.side :=
      hmapA (eB.prodCongr (Homeomorph.refl unitInterval)) c.side
    rw [e1, e2, e3, ← preimage_union, ← preimage_union, ← c.boundary_total]
  obtain ⟨a, b, ha, hb, hpush, hlocQ, hlocP⟩ := exists_bordismChains.{v} (n := n) lower₀ upper₀
    side₀ dP dQ hlower hupper hside hdisj hside0 hside1 hsl hsu A₀ hA₀eq hA₀c K o hcompat hgen
  have hrP : range dP = eP ⁻¹' range c.boundary₀.toFun := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨eB y, (eP.apply_symm_apply _).symm⟩
    · rintro ⟨y, hy⟩
      refine ⟨eB.symm y, ?_⟩
      change eP.symm (c.boundary₀.toFun (eB (eB.symm y))) = x
      rw [eB.apply_symm_apply, hy, eP.symm_apply_apply]
  have hrQ : range dQ = eQ ⁻¹' range c.boundary₁.toFun := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨eB y, (eQ.apply_symm_apply _).symm⟩
    · rintro ⟨y, hy⟩
      refine ⟨eB.symm y, ?_⟩
      change eQ.symm (c.boundary₁.toFun (eB (eB.symm y))) = x
      rw [eB.apply_symm_apply, hy, eQ.symm_apply_apply]
  have key : ∀ (M : CompactManifold.{u} (manifoldModel (n + 1))) (j : M → c.total),
      ContMDiff (manifoldModel (n + 1)) J ∞ j → (∀ x, j x ∈ Ab) →
      ∀ (m : M), (manifoldModel (n + 1)).IsInteriorPoint m →
      ∀ (w : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) (s : ℤˣ),
      LinearMap.det (boundaryFrame (show (Fin (n + 1) → ℝ) →L[ℝ]
        (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (manifoldModel (n + 1)) J j m) w) ≠ 0 →
      (s : ℤ) = sW (j m) * (SignType.sign (LinearMap.det (boundaryFrame
        (show (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (manifoldModel (n + 1)) J j m) w)) : ℤ) →
      ∃ (lam : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
        (σ : C(Fin (n + 1) → ℝ, M)) (cst : ℝ),
        (∀ v ∈ posTangentConeAt (range J) (extChartAt J (j m) (j m)), 0 ≤ lam v) ∧
        lam w ≠ 0 ∧ 0 < cst ∧ IsOpenEmbedding σ ∧ σ 0 = m ∧
        HasFDerivAt (fun u => extChartAt (manifoldModel (n + 1)) m (σ u))
          (cst • ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ)) 0 ∧
        ∃ f : C(NNReal × (Fin (n + 1) → ℝ), W₀), ∃ hf : IsOpenEmbedding f,
          (∀ u, f (0, u) = eW.symm (j (σ u))) ∧ (∀ t u, f (t, u) ∈ A₀ → t = 0) ∧
          ∃ hp : f (1 / 4, 0) ∉ A₀,
            ManifoldCollar.pushedClass (W := TopCat.of W₀) (n + 1) (f (1 / 4, 0)) hp
                (o ⟨f (1 / 4, 0), hp⟩) =
              ((s : ℤ) * (SignType.sign (lam w) : ℤ)) •
                (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (n + 2) → ℝ))
                  ({f (1 / 4, 0)}ᶜ : Set W₀) (halfCoordinates f)
                  (halfCoordinates_mapsTo f hf.injective)).homologyMap (n + 2)
                    (localStandardClass (n + 2)) := by
    intro M j hjs hjA m hm w s hdetw hsm
    have hN : {p : c.total | (sW p : ℤ) = sW (j m) *
        (SignType.sign (show ((Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
          ((Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) from
            mfderiv J J (chartAt (ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1))
              (j m)) p).det : ℤ)} ∈ 𝓝 (j m) := eventually_baseSign G.framing ε (j m)
    obtain ⟨lam, σ, cst, f, g', L, H, hfo, hlam, hcst, hσo, hσ0, hσd, hfj, hfA, hg'o, hg'0,
      hg'N, hg'a, hg's, hLd, hsign, hlw, hH⟩ := exists_halfChart j hjs hjA hm w hdetw hN
    let p := g' 0
    let f₀ : C(NNReal × (Fin (n + 1) → ℝ), W₀) :=
      ⟨fun q => eW.symm (f q), eW.symm.continuous.comp f.continuous⟩
    have hf₀ : IsOpenEmbedding f₀ := eW.symm.isOpenEmbedding.comp hfo
    have hf₀A : ∀ t u, f₀ (t, u) ∈ A₀ → t = 0 := by
      intro t u h
      change eW (eW.symm (f (t, u))) ∈ Ab at h
      rw [eW.apply_symm_apply] at h
      exact hfA t u h
    have hpA : f₀ (1 / 4, 0) ∉ A₀ := by
      intro h
      change eW (eW.symm (f (1 / 4, 0))) ∈ Ab at h
      rw [eW.apply_symm_apply, ← hg'0] at h
      exact hg's 0 h
    refine ⟨lam, σ, cst, hlam, hlw, hcst, hσo, hσ0, hσd, f₀, hf₀, fun u => ?_, hf₀A, hpA, ?_⟩
    · exact congrArg eW.symm (hfj u)
    set z : Z := ⟨f₀ (1 / 4, 0), hpA⟩ with hz
    have hιz : ι z = p := by
      change eW (eW.symm (f (1 / 4, 0))) = p
      rw [eW.apply_symm_apply]
      exact hg'0.symm
    have hg'Z : ∀ y, eW.symm (g' y) ∈ A₀ᶜ := by
      intro y h
      change eW (eW.symm (g' y)) ∈ Ab at h
      rw [eW.apply_symm_apply] at h
      exact hg's y h
    let gZ : C(Fin (n + 2) → ℝ, Z) := ⟨fun y => ⟨eW.symm (g' y), hg'Z y⟩,
      (eW.symm.continuous.comp g'.continuous).subtype_mk _⟩
    have hgZo : IsOpenEmbedding gZ :=
      (hA₀o.isOpenEmbedding_subtypeVal.of_comp_iff gZ).1 (eW.symm.isOpenEmbedding.comp hg'o)
    have hgZ0 : gZ 0 = z := by
      refine Subtype.ext ?_
      change eW.symm (g' 0) = eW.symm (f (1 / 4, 0))
      exact congrArg eW.symm hg'0
    have hgZm : MapsTo gZ {0}ᶜ {z}ᶜ := fun y hy h =>
      hy (hgZo.injective (h.trans hgZ0.symm))
    have hpa : p ∈ (extChartAt J (j m)).source := by rwa [extChartAt_source]
    have hpp : p ∈ (extChartAt J p).source := mem_extChartAt_source _
    have hpi : J.IsInteriorPoint p := hint p (hg's 0)
    have hpr : range J ∈ 𝓝 (extChartAt J (j m) p) :=
      mem_interior_iff_mem_nhds.1 (interior_mono (by
        rw [OpenPartialHomeomorph.extend_target]
        exact inter_subset_right) ((J.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
          (chart_mem_atlas _ (j m)) hg'a).1 hpi))
    set D := tangentCoordChange J (j m) p p with hD
    set F := tangentCoordChange J p (j m) p with hF
    have hDF : D.det * F.det = 1 := by
      have h : D.comp F = ContinuousLinearMap.id ℝ _ := by
        refine ContinuousLinearMap.ext fun v => ?_
        change tangentCoordChange J (j m) p p (tangentCoordChange J p (j m) p v) = v
        rw [tangentCoordChange_comp ⟨⟨hpp, hpa⟩, hpp⟩, tangentCoordChange_self hpp]
      have h' := congrArg (fun f : ((Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
          ((Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) => LinearMap.det f.toLinearMap) h
      change LinearMap.det (D.toLinearMap ∘ₗ F.toLinearMap) = LinearMap.det LinearMap.id at h'
      rwa [LinearMap.det_comp, LinearMap.det_id] at h'
    have hD0 : D.det ≠ 0 := left_ne_zero_of_mul_eq_one hDF
    have hF0 : F.det ≠ 0 := right_ne_zero_of_mul_eq_one hDF
    have hsDF : (SignType.sign D.det : ℤ) = SignType.sign F.det := by
      have h := congrArg (fun r : ℝ => (SignType.sign r : ℤ)) hDF
      simp only [signType_coe_mul, sign_one, SignType.coe_one] at h
      linear_combination (SignType.sign F.det : ℤ) * h -
        (SignType.sign D.det : ℤ) * signType_coe_mul_self hF0
    have hcc : HasFDerivAt (extChartAt J p ∘ (extChartAt J (j m)).symm) D
        (extChartAt J (j m) p) :=
      (hasFDerivWithinAt_tangentCoordChange ⟨hpa, hpp⟩).hasFDerivAt hpr
    set L' : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
      D.comp L with hL'
    have hL'd : HasFDerivAt (fun y => extChartAt J p (ι (gZ y))) L' 0 := by
      have hιg : ∀ y, ι (gZ y) = g' y := fun y => eW.apply_symm_apply _
      have h2 : HasFDerivAt (extChartAt J p ∘ (extChartAt J (j m)).symm) D
          (extChartAt J (j m) (g' 0)) := hcc
      refine (h2.comp (0 : Fin (n + 2) → ℝ) hLd).congr_of_eventuallyEq ?_
      have hev : ∀ᶠ y in 𝓝 (0 : Fin (n + 2) → ℝ), g' y ∈ (extChartAt J (j m)).source :=
        g'.continuous.continuousAt.eventually_mem
          ((isOpen_extChartAt_source (j m)).mem_nhds hpa)
      filter_upwards [hev] with y hy
      change extChartAt J p (ι (gZ y)) =
        extChartAt J p ((extChartAt J (j m)).symm (extChartAt J (j m) (g' y)))
      rw [hιg, (extChartAt J (j m)).left_inv hy]
    have hdet : ((collarFrame n).symm.toContinuousLinearMap.comp L').det =
        D.det * ((collarFrame n).symm.toContinuousLinearMap.comp L).det := by
      have h : (collarFrame n).symm.toContinuousLinearMap.toLinearMap ∘ₗ L'.toLinearMap =
          ((collarFrame n).symm.toLinearEquiv.toLinearMap ∘ₗ D.toLinearMap ∘ₗ
            (collarFrame n).symm.toLinearEquiv.symm.toLinearMap) ∘ₗ
          ((collarFrame n).symm.toContinuousLinearMap.toLinearMap ∘ₗ L.toLinearMap) := by
        refine LinearMap.ext fun v => ?_
        change (collarFrame n).symm (D (L v)) =
          (collarFrame n).symm (D (collarFrame n ((collarFrame n).symm (L v))))
        rw [(collarFrame n).apply_symm_apply]
      change LinearMap.det ((collarFrame n).symm.toContinuousLinearMap.toLinearMap ∘ₗ
        L'.toLinearMap) = _
      rw [h, LinearMap.det_comp, LinearMap.det_conj]
      rfl
    have hsL : SignType.sign ((collarFrame n).symm.toContinuousLinearMap.comp L).det ≠ 0 := by
      rw [hsign]
      exact mul_ne_zero (sign_ne_zero.2 hdetw) (sign_ne_zero.2 hlw)
    have hdet0 : ((collarFrame n).symm.toContinuousLinearMap.comp L').det ≠ 0 := by
      rw [hdet]
      exact mul_ne_zero hD0 (sign_ne_zero.1 hsL)
    have hzs : z ∈ (e z).source := he z z ⟨0, hk0 z⟩
    have hkx' : ∀ u, ι (k z u) ∈ (chartAt (ModelProd (ManifoldHalfSpace (n + 1))
        (EuclideanHalfSpace 1)) p).source ∧
        extChartAt J p (ι (k z u)) =
          extChartAt J p p + δ (ι z) (hι z) • collarFrame n (squashChart (n + 2) u) := by
      intro u
      have h := hkx z u
      rw [show extChartAt J p = extChartAt J (ι z) by rw [hιz],
        show p = ι z from hιz.symm]
      exact h
    have hgz := germClass_eq_sign_smul_chart (J := J) (n := n + 1) ι p (collarFrame n)
      (hδ _ (hι z)) (k z) (hko z) hkx' gZ hgZo z hgZ0 hgZm hzs L' hL'd hdet0
    have hsL' : (SignType.sign ((collarFrame n).symm.toContinuousLinearMap.comp L').det : ℤ) =
        SignType.sign D.det * (SignType.sign (LinearMap.det (boundaryFrame
          (show (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
            mfderiv (manifoldModel (n + 1)) J j m) w)) * SignType.sign (lam w)) := by
      rw [hdet, signType_coe_mul, hsign, SignType.coe_mul]
    have hsp : (sW p : ℤ) = sW (j m) * (SignType.sign F.det : ℤ) := by
      have hDm : (show ((Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
          ((Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) from
            mfderiv J J (chartAt (ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1))
              (j m)) p) = F := mfderiv_chartAt_eq_tangentCoordChange hg'a
      rw [← hDm]
      exact hg'N
    have hoz : o z = ((s : ℤ) * (SignType.sign (lam w) : ℤ)) • germClass gZ hgZm := by
      have h1 : germClass (k z) (hkm z) =
          (SignType.sign ((collarFrame n).symm.toContinuousLinearMap.comp L').det : ℤ) •
            germClass gZ hgZm := by
        have h2 : (SignType.sign ((collarFrame n).symm.toContinuousLinearMap.comp L').det : ℤ) *
            SignType.sign ((collarFrame n).symm.toContinuousLinearMap.comp L').det = 1 :=
          signType_coe_mul_self hdet0
        rw [hgz, smul_smul, h2, one_smul]
        exact hchart z
      change (sW (ι z) : ℤ) • germClass (k z) (hkm z) = _
      rw [h1, smul_smul, hιz, hsp, hsL', hsm, hsDF]
      refine congrArg (· • germClass gZ hgZm) ?_
      have h2 := signType_coe_mul_self hF0
      linear_combination (sW (j m) : ℤ) * (SignType.sign (LinearMap.det (boundaryFrame
        (show (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (manifoldModel (n + 1)) J j m) w)) : ℤ) * (SignType.sign (lam w) : ℤ) * h2
    change (Relative.inducedMap ℤ ({z}ᶜ : Set Z) ({f₀ (1 / 4, 0)}ᶜ : Set W₀)
      (Chains.inclusion (X := W₀) A₀ᶜ) _).homologyMap (n + 2) (o z) = _
    have hincl : MapsTo (Chains.inclusion (X := W₀) A₀ᶜ) ({z}ᶜ : Set Z)
        ({f₀ (1 / 4, 0)}ᶜ : Set W₀) := fun _ hy h => hy (Subtype.ext h)
    rw [hoz, map_zsmul]
    refine congrArg (((s : ℤ) * (SignType.sign (lam w) : ℤ)) • ·) ?_
    have hc := relativeInducedMap_comp gZ (Chains.inclusion (X := W₀) A₀ᶜ) hgZm hincl (n + 2)
      (localStandardClass (n + 2))
    refine hc.trans ?_
    let H₀ : ContinuousMap.Homotopy (halfCoordinates f₀)
        ((Chains.inclusion (X := W₀) A₀ᶜ).comp gZ) :=
      { toFun := fun q => eW.symm (H q)
        continuous_toFun := eW.symm.continuous.comp H.continuous
        map_zero_left := fun y => by
          rw [H.apply_zero]
          rfl
        map_one_left := fun y => by
          change eW.symm (H (1, y)) = eW.symm (g' y)
          rw [H.apply_one] }
    refine (relative_homologyMap_eq_of_homotopy H₀ _ _
      (halfCoordinates_mapsTo f₀ hf₀.injective) (hincl.comp hgZm) (fun τ y hy h => ?_)
      (n + 2) (localStandardClass (n + 2))).symm
    exact hH τ y hy (eW.symm.injective h)
  have hcs : ∀ x : Q.manifold, (manifoldModel (n + 1)).IsBoundaryPoint x →
      x ∈ range c.boundary₁.toFun := fun x hx => by
    rw [c.boundary₁.range_eq]
    exact hx
  have hintM : ∀ (M : CompactManifold.{u} (manifoldModel (n + 1))) (x : M),
      x ∉ (manifoldModel (n + 1)).boundary M → (manifoldModel (n + 1)).IsInteriorPoint x :=
    fun M x hx => ((manifoldModel (n + 1)).isInteriorPoint_or_isBoundaryPoint x).resolve_right hx
  have hA_upper : ∀ x, c.upper x ∈ Ab := fun x => by
    rw [hAdef, c.boundary_total]
    exact Or.inr ⟨x, rfl⟩
  have hA_lower : ∀ x, c.lower x ∈ Ab := fun x => by
    rw [hAdef, c.boundary_total]
    exact Or.inl (Or.inl ⟨x, rfl⟩)
  have hupper_s : ContMDiff (manifoldModel (n + 1)) J ∞ c.upper :=
    c.upper_isSmoothEmbedding.contMDiff
  have hlower_s : ContMDiff (manifoldModel (n + 1)) J ∞ c.lower :=
    c.lower_isSmoothEmbedding.contMDiff
  have hframe : ∀ (R : NormalMap.{u} ξ (n + 1)) (j : R.manifold → c.total)
      (ν : (x : R.manifold) → TangentSpace J (j x))
      (F : StableFraming (manifoldModel (n + 1)) (ξ.pullback R.map) (G.stab + 1)),
      (∀ x, G.map (j x) = R.map x) →
      IsBoundaryRestriction G.framing j ν F → R.framing.StablyHomotopic F → ∀ m : R.manifold,
      LinearMap.det (boundaryFrame (show (Fin (n + 1) → ℝ) →L[ℝ]
          (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
            mfderiv (manifoldModel (n + 1)) J j m)
          (-(show (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from ν m))) ≠ 0 ∧
        (baseSign R.framing ε m : ℤ) = sW (j m) * (SignType.sign (LinearMap.det
          (boundaryFrame (show (Fin (n + 1) → ℝ) →L[ℝ]
            (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
              mfderiv (manifoldModel (n + 1)) J j m)
            (-(show (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from ν m)))) : ℤ) := by
    intro R j ν F hmap hres hstab m
    set β := frameAt (ξ := ξ) (R.map m) with hβdef
    have hβ : IsNormalFrame ξ (R.map m) β := isNormalFrame_frameAt _
    have hβ' : IsNormalFrame ξ (G.map (j m)) β := by rwa [hmap]
    have h1 := det_framingAt_of_isBoundaryRestriction G.framing j ν F hres m β
    have h2 := sign_det_framingAt_of_stablyHomotopic hstab m β hβ
    have hF0 := det_framingAt_ne_zero F m hβ
    rw [h1] at hF0 h2
    refine ⟨right_ne_zero_of_mul hF0, ?_⟩
    obtain ⟨l, hl⟩ := U.isQuotientCoveringMap.surjective (R.map m)
    have e1 := baseSign_eq_det R.framing ε (⟨(m, l), hl.symm⟩ : Cover U R.map) β hβ
    have e2 := baseSign_eq_det G.framing ε
      (⟨(j m, l), (hmap m).trans hl.symm⟩ : Cover U G.map) β hβ'
    change (baseSign R.framing ε m : ℤ) =
      ε.sign l β * (SignType.sign (LinearMap.det (framingAt R.framing m β)) : ℤ) at e1
    change (sW (j m) : ℤ) = ε.sign l β *
      (SignType.sign (LinearMap.det (framingAt G.framing (j m) β)) : ℤ) at e2
    rw [e1, e2, h2, signType_coe_mul, mul_assoc]
  obtain ⟨FQ, hresQ, hstabQ⟩ := G.restrict_upper
  obtain ⟨FP, hresP, hstabP⟩ := G.restrict_lower
  have hQloc : ∀ x : MQ₀, x ∉ range dQ → ∃ σ : C(Fin (n + 1) → ℝ, Q.manifold), ∃ cst : ℝ,
      0 < cst ∧ IsOpenEmbedding σ ∧ σ 0 = eQ x ∧
      HasFDerivAt (fun u => extChartAt (manifoldModel (n + 1)) (eQ x) (σ u))
        (cst • ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ)) 0 ∧
      ∃ σ₀ : C(Fin (n + 1) → ℝ, MQ₀), (∀ u, eQ (σ₀ u) = σ u) ∧
        a - (baseSign Q.framing ε (eQ x) : ℤ) • germChain σ₀ ∈ pointBoundaries x n := by
    intro x hx
    have hm : (manifoldModel (n + 1)).IsInteriorPoint (eQ x) := by
      refine hintM Q.manifold _ fun h => hx ?_
      rw [hrQ]
      exact hcs _ h
    have hfr := hframe Q c.upper (fun y => -G.inward' y) FQ G.map_upper hresQ hstabQ (eQ x)
    set w : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) := G.inward' (eQ x) with hw
    have hwe : -(show (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from -G.inward' (eQ x)) = w :=
      neg_neg _
    rw [hwe] at hfr
    obtain ⟨lam, σ, cst, hlam, hlw, hcst, hσo, hσ0, hσd, f, hf, hf0, hfA, hp, hpc⟩ :=
      key Q.manifold c.upper hupper_s hA_upper (eQ x) hm w (baseSign Q.framing ε (eQ x))
        hfr.1 hfr.2
    have hpos : 0 < lam w := by
      refine lt_of_le_of_ne (hlam w ?_) hlw.symm
      exact G.isInwardNormal_inward'.mem_cone (eQ x)
    let σ₀ : C(Fin (n + 1) → ℝ, MQ₀) := ⟨fun u => eQ.symm (σ u),
      eQ.symm.continuous.comp σ.continuous⟩
    have hσ₀0 : σ₀ 0 = x := by
      change eQ.symm (σ 0) = x
      rw [hσ0, eQ.symm_apply_apply]
    refine ⟨σ, cst, hcst, hσo, hσ0, hσd, σ₀, fun u => eQ.apply_symm_apply _, ?_⟩
    refine hlocQ x hx σ₀ hσ₀0 (fun u hu h => hu ?_) f hf (fun u => ?_) hfA hp _ ?_
    · exact hσo.injective (eQ.symm.injective (h.trans hσ₀0.symm))
    · rw [hf0]
      change eW.symm (c.upper (σ u)) = eW.symm (c.upper (eQ (eQ.symm (σ u))))
      rw [eQ.apply_symm_apply]
    · rw [hpc, sign_pos hpos, SignType.coe_one, mul_one]
  have hPloc : ∀ x : MP₀, x ∉ range dP → ∃ σ : C(Fin (n + 1) → ℝ, P.manifold), ∃ cst : ℝ,
      0 < cst ∧ IsOpenEmbedding σ ∧ σ 0 = eP x ∧
      HasFDerivAt (fun u => extChartAt (manifoldModel (n + 1)) (eP x) (σ u))
        (cst • ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ)) 0 ∧
      ∃ σ₀ : C(Fin (n + 1) → ℝ, MP₀), (∀ u, eP (σ₀ u) = σ u) ∧
        b - (baseSign P.framing ε (eP x) : ℤ) • germChain σ₀ ∈ pointBoundaries x n := by
    intro x hx
    have hm : (manifoldModel (n + 1)).IsInteriorPoint (eP x) := by
      refine hintM P.manifold _ fun h => hx ?_
      rw [hrP]
      change eP x ∈ range c.boundary₀.toFun
      rw [c.boundary₀.range_eq]
      exact h
    have hfr := hframe P c.lower G.inward FP G.map_lower hresP hstabP (eP x)
    set w : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
      -(show (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from G.inward (eP x)) with hw
    obtain ⟨lam, σ, cst, hlam, hlw, hcst, hσo, hσ0, hσd, f, hf, hf0, hfA, hp, hpc⟩ :=
      key P.manifold c.lower hlower_s hA_lower (eP x) hm w (baseSign P.framing ε (eP x))
        hfr.1 hfr.2
    have hneg : lam w < 0 := by
      refine lt_of_le_of_ne ?_ hlw
      have h := hlam _ (G.isInwardNormal_inward.mem_cone (eP x))
      rw [hw, map_neg]
      exact neg_nonpos.2 h
    let σ₀ : C(Fin (n + 1) → ℝ, MP₀) := ⟨fun u => eP.symm (σ u),
      eP.symm.continuous.comp σ.continuous⟩
    have hσ₀0 : σ₀ 0 = x := by
      change eP.symm (σ 0) = x
      rw [hσ0, eP.symm_apply_apply]
    refine ⟨σ, cst, hcst, hσo, hσ0, hσd, σ₀, fun u => eP.apply_symm_apply _, ?_⟩
    have h := hlocP x hx σ₀ hσ₀0 (fun u hu h => hu
      (hσo.injective (eP.symm.injective (h.trans hσ₀0.symm)))) f hf (fun u => by
        rw [hf0]
        change eW.symm (c.lower (σ u)) = eW.symm (c.lower (eP (eP.symm (σ u))))
        rw [eP.apply_symm_apply]) hfA hp (-(baseSign P.framing ε (eP x) : ℤ)) (by
        rw [hpc, sign_neg hneg, SignType.coe_neg_one, mul_neg_one])
    rwa [neg_neg] at h
  refine ⟨push ℤ (⟨eQ, eQ.continuous⟩ : C(MQ₀, Q.manifold)) (n + 1) a,
    push ℤ (⟨eP, eP.continuous⟩ : C(MP₀, P.manifold)) (n + 1) b, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← push_boundary]
    refine push_supportedIn ℤ _ (A := range dQ) (fun q hq => ?_) _ ha
    rw [hrQ] at hq
    exact hq
  · rw [← push_boundary]
    refine push_supportedIn ℤ _ (A := range dP) (fun q hq => ?_) _ hb
    rw [hrP] at hq
    exact hq
  · intro T _ F P' Q' h₁ h₂ h₃
    have h := hpush T (F.comp ⟨eW, eW.continuous⟩) (P'.comp ⟨eP, eP.continuous⟩)
      (Q'.comp ⟨eQ, eQ.continuous⟩)
      (fun y => by
        change F (eW (eW.symm (c.lower (eP y)))) = P' (eP y)
        rw [eW.apply_symm_apply, h₁])
      (fun y => by
        change F (eW (eW.symm (c.upper (eQ y)))) = Q' (eQ y)
        rw [eW.apply_symm_apply, h₂])
      (fun b t => by
        change F (eW (eW.symm (c.side (eB b, t)))) =
          P' (eP (eP.symm (c.boundary₀.toFun (eB b))))
        rw [eW.apply_symm_apply, eP.apply_symm_apply, h₃])
    rw [push_comp ℤ (⟨eQ, eQ.continuous⟩ : C(MQ₀, Q.manifold)) Q',
      push_comp ℤ (⟨eP, eP.continuous⟩ : C(MP₀, P.manifold)) P']
    exact h
  · intro x hx
    have hx₀ : eQ.symm x ∉ range dQ := by
      rw [hrQ]
      change eQ (eQ.symm x) ∉ range c.boundary₁.toFun
      rw [eQ.apply_symm_apply, c.boundary₁.range_eq]
      exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hx
    obtain ⟨σ, cst, hcst, hσo, hσ0, hσd, σ₀, hσ₀, h⟩ := hQloc (eQ.symm x) hx₀
    rw [eQ.apply_symm_apply] at hσ0 hσd h
    refine ⟨σ, cst, hcst, hσo, hσ0, hσd, ?_⟩
    have h' := push_mem_pointBoundaries (⟨eQ, eQ.continuous⟩ : C(MQ₀, Q.manifold))
      (x := eQ.symm x) (y := x)
      (fun q hq => (eQ.symm_apply_apply q).symm.trans (congrArg eQ.symm hq)) h
    have e : push ℤ (⟨eQ, eQ.continuous⟩ : C(MQ₀, Q.manifold)) (n + 1)
        (germChain σ₀) = germChain σ := by
      rw [germChain, germChain, push_comp]
      exact congrArg (fun f => push ℤ f (n + 1) (modelChain (n + 1))) (ContinuousMap.ext hσ₀)
    rw [map_sub, map_zsmul, e] at h'
    exact h'
  · intro x hx
    have hx₀ : eP.symm x ∉ range dP := by
      rw [hrP]
      change eP (eP.symm x) ∉ range c.boundary₀.toFun
      rw [eP.apply_symm_apply, c.boundary₀.range_eq]
      exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hx
    obtain ⟨σ, cst, hcst, hσo, hσ0, hσd, σ₀, hσ₀, h⟩ := hPloc (eP.symm x) hx₀
    rw [eP.apply_symm_apply] at hσ0 hσd h
    refine ⟨σ, cst, hcst, hσo, hσ0, hσd, ?_⟩
    have h' := push_mem_pointBoundaries (⟨eP, eP.continuous⟩ : C(MP₀, P.manifold))
      (x := eP.symm x) (y := x)
      (fun q hq => (eP.symm_apply_apply q).symm.trans (congrArg eP.symm hq)) h
    have e : push ℤ (⟨eP, eP.continuous⟩ : C(MP₀, P.manifold)) (n + 1)
        (germChain σ₀) = germChain σ := by
      rw [germChain, germChain, push_comp]
      exact congrArg (fun f => push ℤ f (n + 1) (modelChain (n + 1))) (ContinuousMap.ext hσ₀)
    rw [map_sub, map_zsmul, e] at h'
    exact h'

theorem exists_orientationChain_of_normalBordant (P Q : NormalMap.{u} ξ (n + 1))
    (h : NormalBordant P Q)
    (d : DegreeOneData (manifoldModel (n + 1)) 1 U A P.map n (ContinuousLinearEquiv.refl ℝ _) z)
    (ε : BundleOrientation 1 U ξ)
    (hd : ∀ (x : Cover U P.map) β, IsNormalFrame ξ (P.map x.1.1) β → (d.orientation.sign x : ℤ) =
      ε.sign x.1.2 β * (SignType.sign (LinearMap.det (framingAt P.framing x.1.1 β)) : ℤ)) :
    ∃ c : Chains ℤ (Cover U Q.map) (n + 1),
      IsOrientationChain (manifoldModel (n + 1)) (framingOrientation Q.framing ε)
        (ContinuousLinearEquiv.refl ℝ _) c ∧
      boundary ℤ n c ∈ supportedIn ℤ
          (Cover.base U Q.map ⁻¹' (manifoldModel (n + 1)).boundary Q.manifold) n ⊔
        twistRelations (E := Cover U Q.map) (1 : π →* ℤˣ) n ∧
      push ℤ (Cover.map U Q.map) (n + 1) c - z ∈
        LinearMap.range (boundary ℤ (n + 1)) ⊔ supportedIn ℤ (U.proj ⁻¹' A) (n + 1) ⊔
          twistRelations (E := U.space) (1 : π →* ℤˣ) (n + 1) := by
  obtain ⟨B, c, ⟨G⟩⟩ := h
  obtain ⟨a', b', ha', hb', hpush, hQloc', hPloc'⟩ := exists_bordismChains_of_normalBordism G ε
  have := Novikov.HomotopySphere.small_of_secondCountable P.manifold
  let MP₀ := Shrink.{0} P.manifold
  let : TopologicalSpace MP₀ :=
    TopologicalSpace.induced (equivShrink P.manifold).symm inferInstance
  let eP : MP₀ ≃ₜ P.manifold :=
    (equivShrink P.manifold).symm.toHomeomorphOfIsInducing ⟨rfl⟩
  have : T2Space MP₀ := eP.symm.t2Space
  have : CompactSpace MP₀ := eP.symm.compactSpace
  let b : Chains ℤ MP₀ (n + 1) :=
    push ℤ (⟨eP.symm, eP.symm.continuous⟩ : C(P.manifold, MP₀)) (n + 1) b'
  have hbb : push ℤ (⟨eP, eP.continuous⟩ : C(MP₀, P.manifold)) (n + 1) b = b' := by
    change push ℤ (⟨eP, eP.continuous⟩ : C(MP₀, P.manifold)) (n + 1)
      (push ℤ (⟨eP.symm, eP.symm.continuous⟩ : C(P.manifold, MP₀)) (n + 1) b') = b'
    rw [push_comp]
    have e : (⟨eP, eP.continuous⟩ : C(MP₀, P.manifold)).comp
        (⟨eP.symm, eP.symm.continuous⟩ : C(P.manifold, MP₀)) = ContinuousMap.id _ :=
      ContinuousMap.ext fun y => eP.apply_symm_apply y
    rw [e, push_id]
  let RP : Set MP₀ := eP ⁻¹' range c.boundary₀.toFun
  have hrP : RP = eP ⁻¹' range c.boundary₀.toFun := rfl
  have hintM : ∀ (M : CompactManifold.{u} (manifoldModel (n + 1))) (x : M),
      x ∉ (manifoldModel (n + 1)).boundary M → (manifoldModel (n + 1)).IsInteriorPoint x :=
    fun M x hx => ((manifoldModel (n + 1)).isInteriorPoint_or_isBoundaryPoint x).resolve_right hx
  have hb : boundary ℤ n b ∈ supportedIn ℤ RP n := by
    change boundary ℤ n (push ℤ (⟨eP.symm, eP.symm.continuous⟩ : C(P.manifold, MP₀)) (n + 1) b') ∈ _
    rw [← push_boundary]
    refine push_supportedIn ℤ _ (A := range c.boundary₀.toFun) (fun q hq => ?_) _ hb'
    change eP (eP.symm q) ∈ range c.boundary₀.toFun
    rwa [eP.apply_symm_apply]
  have hPloc : ∀ x : MP₀, x ∉ RP → ∃ σ : C(Fin (n + 1) → ℝ, P.manifold), ∃ cst : ℝ,
      0 < cst ∧ IsOpenEmbedding σ ∧ σ 0 = eP x ∧
      HasFDerivAt (fun u => extChartAt (manifoldModel (n + 1)) (eP x) (σ u))
        (cst • ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ)) 0 ∧
      ∃ σ₀ : C(Fin (n + 1) → ℝ, MP₀), (∀ u, eP (σ₀ u) = σ u) ∧
        b - (baseSign P.framing ε (eP x) : ℤ) • germChain σ₀ ∈ pointBoundaries x n := by
    intro x hx
    have hm : (manifoldModel (n + 1)).IsInteriorPoint (eP x) := by
      refine hintM P.manifold _ fun h => hx ?_
      change eP x ∈ range c.boundary₀.toFun
      rw [c.boundary₀.range_eq]
      exact h
    obtain ⟨σ, cst, hcst, hσo, hσ0, hσd, h⟩ := hPloc' (eP x) hm
    let eP' : C(P.manifold, MP₀) := ⟨eP.symm, eP.symm.continuous⟩
    refine ⟨σ, cst, hcst, hσo, hσ0, hσd, eP'.comp σ, fun u => eP.apply_symm_apply _, ?_⟩
    have h' := push_mem_pointBoundaries eP' (x := eP x) (y := x)
      (fun q hq => (eP.apply_symm_apply q).symm.trans (congrArg eP hq)) h
    have e : push ℤ eP' (n + 1) (germChain σ) = germChain (eP'.comp σ) := by
      rw [germChain, germChain, push_comp]
    rw [map_sub, map_zsmul, e] at h'
    exact h'
  have := Novikov.HomotopySphere.small_of_secondCountable Q.manifold
  let MQ₀ := Shrink.{0} Q.manifold
  let : TopologicalSpace MQ₀ :=
    TopologicalSpace.induced (equivShrink Q.manifold).symm inferInstance
  let eQ : MQ₀ ≃ₜ Q.manifold :=
    (equivShrink Q.manifold).symm.toHomeomorphOfIsInducing ⟨rfl⟩
  have : T2Space MQ₀ := eQ.symm.t2Space
  have : CompactSpace MQ₀ := eQ.symm.compactSpace
  let a : Chains ℤ MQ₀ (n + 1) :=
    push ℤ (⟨eQ.symm, eQ.symm.continuous⟩ : C(Q.manifold, MQ₀)) (n + 1) a'
  have haa : push ℤ (⟨eQ, eQ.continuous⟩ : C(MQ₀, Q.manifold)) (n + 1) a = a' := by
    change push ℤ (⟨eQ, eQ.continuous⟩ : C(MQ₀, Q.manifold)) (n + 1)
      (push ℤ (⟨eQ.symm, eQ.symm.continuous⟩ : C(Q.manifold, MQ₀)) (n + 1) a') = a'
    rw [push_comp]
    have e : (⟨eQ, eQ.continuous⟩ : C(MQ₀, Q.manifold)).comp
        (⟨eQ.symm, eQ.symm.continuous⟩ : C(Q.manifold, MQ₀)) = ContinuousMap.id _ :=
      ContinuousMap.ext fun y => eQ.apply_symm_apply y
    rw [e, push_id]
  have ha : boundary ℤ n a ∈ supportedIn ℤ (eQ ⁻¹' range c.boundary₁.toFun) n := by
    change boundary ℤ n (push ℤ (⟨eQ.symm, eQ.symm.continuous⟩ : C(Q.manifold, MQ₀)) (n + 1) a') ∈ _
    rw [← push_boundary]
    refine push_supportedIn ℤ _ (A := range c.boundary₁.toFun) (fun q hq => ?_) _ ha'
    change eQ (eQ.symm q) ∈ range c.boundary₁.toFun
    rwa [eQ.apply_symm_apply]
  have hQloc : ∀ x : MQ₀, x ∉ eQ ⁻¹' range c.boundary₁.toFun →
      ∃ σ : C(Fin (n + 1) → ℝ, Q.manifold), ∃ cst : ℝ,
      0 < cst ∧ IsOpenEmbedding σ ∧ σ 0 = eQ x ∧
      HasFDerivAt (fun u => extChartAt (manifoldModel (n + 1)) (eQ x) (σ u))
        (cst • ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ)) 0 ∧
      ∃ σ₀ : C(Fin (n + 1) → ℝ, MQ₀), (∀ u, eQ (σ₀ u) = σ u) ∧
        a - (baseSign Q.framing ε (eQ x) : ℤ) • germChain σ₀ ∈ pointBoundaries x n := by
    intro x hx
    have hm : (manifoldModel (n + 1)).IsInteriorPoint (eQ x) := by
      refine hintM Q.manifold _ fun h => hx ?_
      change eQ x ∈ range c.boundary₁.toFun
      rw [c.boundary₁.range_eq]
      exact h
    obtain ⟨σ, cst, hcst, hσo, hσ0, hσd, h⟩ := hQloc' (eQ x) hm
    let eQ' : C(Q.manifold, MQ₀) := ⟨eQ.symm, eQ.symm.continuous⟩
    refine ⟨σ, cst, hcst, hσo, hσ0, hσd, eQ'.comp σ, fun u => eQ.apply_symm_apply _, ?_⟩
    have h' := push_mem_pointBoundaries eQ' (x := eQ x) (y := x)
      (fun q hq => (eQ.apply_symm_apply q).symm.trans (congrArg eQ hq)) h
    have e : push ℤ eQ' (n + 1) (germChain σ) = germChain (eQ'.comp σ) := by
      rw [germChain, germChain, push_comp]
    rw [map_sub, map_zsmul, e] at h'
    exact h'
  set κ := simplexSign n with hκ
  have hQm : ∀ m : Q.manifold, (manifoldModel (n + 1)).IsInteriorPoint m →
      eQ.symm m ∉ eQ ⁻¹' range c.boundary₁.toFun := by
    intro m hm h
    change eQ (eQ.symm m) ∈ range c.boundary₁.toFun at h
    rw [eQ.apply_symm_apply, c.boundary₁.range_eq] at h
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hm h
  set cM : Chains ℤ P.manifold (n + 1) := push ℤ (Even.Cover.base U P.map) (n + 1) d.chain
    with hcM
  set c₀ : Chains ℤ MP₀ (n + 1) :=
    push ℤ (⟨eP.symm, eP.symm.continuous⟩ : C(P.manifold, MP₀)) (n + 1) cM with hc₀
  have hbP := Even.Cover.isQuotientCoveringMap_base U P.map
  have hbQ := Even.Cover.isQuotientCoveringMap_base U Q.map
  have hcMbd : boundary ℤ n cM ∈
      supportedIn ℤ ((manifoldModel (n + 1)).boundary P.manifold) n := by
    rw [hcM, ← push_boundary]
    obtain ⟨y, hy, t, ht, hyt⟩ := Submodule.mem_sup.1 d.boundary_chain
    rw [← hyt, map_add, push_twistRelations_eq_zero (π := π) (f := Even.Cover.base U P.map)
      (fun _ _ => rfl) n ht, add_zero]
    exact push_supportedIn ℤ (Even.Cover.base U P.map) (mapsTo_preimage _ _) _ hy
  have hPdiff : ∀ x : MP₀, x ∉ RP → c₀ - (κ : ℤ) • b ∈ pointBoundaries x n := by
    intro x hx
    have hm : (manifoldModel (n + 1)).IsInteriorPoint (eP x) := by
      refine hintM P.manifold _ fun h => hx ?_
      rw [hrP]
      change eP x ∈ range c.boundary₀.toFun
      rw [c.boundary₀.range_eq]
      exact h
    set m := eP x with hmx
    have hmb : m ∉ (manifoldModel (n + 1)).boundary P.manifold :=
      (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hm
    obtain ⟨δm, hδm, h, hho, hh, h3⟩ := exists_germ_sub_mem_of_isOrientationChain d.orientation
      d.chain d.isOrientationChain (by rw [← hcM]; exact hcMbd) m hm
    set xh := liftPoint U P.map m with hxh
    have hsign : (d.orientation.sign xh : ℤ) = baseSign P.framing ε m := by
      have hβ : IsNormalFrame ξ (P.map xh.1.1) (frameAt (ξ := ξ) (P.map xh.1.1)) :=
        isNormalFrame_frameAt _
      exact (hd xh _ hβ).trans (baseSign_eq_det P.framing ε xh _ hβ).symm
    have h4 := push_mem_pointBoundaries (⟨eP.symm, eP.symm.continuous⟩ : C(P.manifold, MP₀))
      (x := m) (y := x) (fun q hq => by
        rw [hmx, ← hq]
        exact (eP.apply_symm_apply q).symm) h3
    obtain ⟨σ, cst, hcst, hσo, hσ0, hσd, σ₀, hσ₀, hb'⟩ := hPloc x hx
    have hσ₀o : IsOpenEmbedding σ₀ := by
      have e : ⇑σ₀ = eP.symm ∘ σ := funext fun u => eP.injective (by
        rw [hσ₀]
        exact (eP.apply_symm_apply _).symm)
      rw [e]
      exact eP.symm.isOpenEmbedding.comp hσo
    have h5 := germChain_sub_mem_of_hasFDerivAt eP m hδm h hho
      (fun u => ⟨(hh u).1, (hh u).2.2⟩) σ₀ hσ₀o x (eP.injective (by
        rw [hσ₀, hσ0]
      )) hcst (hσd.congr_of_eventuallyEq (Eventually.of_forall fun u => by
        change extChartAt (manifoldModel (n + 1)) m (eP (σ₀ u)) = _
        rw [hσ₀])) hmx.symm
    rw [map_sub, map_zsmul] at h4
    have hgh : push ℤ (⟨eP.symm, eP.symm.continuous⟩ : C(P.manifold, MP₀)) (n + 1)
        (germChain h) =
        germChain ((⟨eP.symm, eP.symm.continuous⟩ : C(P.manifold, MP₀)).comp h) := by
      rw [germChain, germChain, push_comp]
    rw [hgh] at h4
    rw [← hc₀] at h4
    have e : c₀ - (κ : ℤ) • b =
        (c₀ - ((d.orientation.sign xh : ℤ) * κ) •
          germChain ((⟨eP.symm, eP.symm.continuous⟩ : C(P.manifold, MP₀)).comp h)) -
        ((d.orientation.sign xh : ℤ) * κ) • (germChain σ₀ -
          germChain ((⟨eP.symm, eP.symm.continuous⟩ : C(P.manifold, MP₀)).comp h)) -
        (κ : ℤ) • (b - (baseSign P.framing ε m : ℤ) • germChain σ₀) := by
      rw [← hsign]
      simp only [smul_sub, smul_smul]
      rw [mul_comm (κ : ℤ) (d.orientation.sign xh : ℤ)]
      abel
    rw [e]
    exact sub_mem (sub_mem h4 (Submodule.smul_mem _ _ h5)) (Submodule.smul_mem _ _ hb')
  have hc₀bd : boundary ℤ n (c₀ - (κ : ℤ) • b) ∈ supportedIn ℤ (RP) n := by
    rw [map_sub, map_zsmul]
    refine sub_mem ?_ (Submodule.smul_mem _ _ hb)
    rw [hc₀, ← push_boundary]
    refine push_supportedIn ℤ _ (A := (manifoldModel (n + 1)).boundary P.manifold)
      (fun q hq => ?_) _ hcMbd
    rw [hrP]
    change eP (eP.symm q) ∈ range c.boundary₀.toFun
    rw [eP.apply_symm_apply, c.boundary₀.range_eq]
    exact hq
  have hrPc : IsClosed (RP) := (isCompact_range
    c.boundary₀.isSmoothEmbedding.isEmbedding.continuous).isClosed.preimage eP.continuous
  obtain ⟨KP⟩ := exists_boundaryCollar_manifold c.boundary₀.toFun
    c.boundary₀.isSmoothEmbedding c.boundary₀.range_eq.le eP (RP) hrP
  have hcsP : Nonempty (ChartedSpace (Fin (n + 1) → ℝ) ↥(RP)ᶜ) := by
    refine nonempty_chartedSpace_of_germs fun q => ?_
    have hm : (manifoldModel (n + 1)).IsInteriorPoint (eP q.1) := by
      refine hintM P.manifold _ fun h => q.2 ((Set.ext_iff.1 hrP q.1).2 ?_)
      change eP q.1 ∈ range c.boundary₀.toFun
      rw [c.boundary₀.range_eq]
      exact h
    obtain ⟨δm, hδm, h, hho, hh⟩ := exists_germ (manifoldModel (n + 1)) hm
      (ContinuousLinearEquiv.refl ℝ (Fin (n + 1) → ℝ))
    have hmem : ∀ u, eP.symm (h u) ∈ (RP)ᶜ := by
      intro u hu
      have hu' := (Set.ext_iff.1 hrP _).1 hu
      change eP (eP.symm (h u)) ∈ range c.boundary₀.toFun at hu'
      rw [eP.apply_symm_apply, c.boundary₀.range_eq] at hu'
      exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hh u).2.1 hu'
    let k : C(Fin (n + 1) → ℝ, ↥(RP)ᶜ) :=
      ⟨fun u => ⟨eP.symm (h u), hmem u⟩,
        (eP.symm.continuous.comp h.continuous).subtype_mk _⟩
    refine ⟨k, (hrPc.isOpen_compl.isOpenEmbedding_subtypeVal.of_comp_iff k).1
      (eP.symm.isOpenEmbedding.comp hho), Subtype.ext ?_⟩
    have hh0 : h 0 = eP q.1 := by
      refine (extChartAt (manifoldModel (n + 1)) (eP q.1)).injOn ?_
        (mem_extChartAt_source _) ?_
      · rw [extChartAt_source]
        exact (hh 0).1
      · rw [(hh 0).2.2, squashChart_zero, map_zero, smul_zero, add_zero]
    change eP.symm (h 0) = q.1
    rw [hh0, eP.symm_apply_apply]
  obtain ⟨csP⟩ := hcsP
  have huniq := mem_boundaries_of_forall_mem_pointBoundaries hrPc KP (c₀ - (κ : ℤ) • b) hc₀bd
    hPdiff
  set cQ : Chains ℤ Q.manifold (n + 1) :=
    (κ : ℤ) • push ℤ (⟨eQ, eQ.continuous⟩ : C(MQ₀, Q.manifold)) (n + 1) a with hcQ
  obtain ⟨LQ, hLp, hLt, hLs⟩ := exists_liftChains hbQ (n + 1)
  obtain ⟨LQ₀, hLp₀, hLt₀, hLs₀⟩ := exists_liftChains hbQ n
  obtain ⟨LQ₂, hLp₂, hLt₂, -⟩ := exists_liftChains hbQ (n + 2)
  have hLbd : ∀ y : Chains ℤ Q.manifold (n + 1), boundary ℤ n (LQ y) - LQ₀ (boundary ℤ n y) ∈
      twistRelations (E := Cover U Q.map) (1 : π →* ℤˣ) n := by
    intro y
    have h := hLt₀ (boundary ℤ n (LQ y))
    rwa [push_boundary, hLp] at h
  have hLbd₂ : ∀ y : Chains ℤ Q.manifold (n + 2),
      LQ (boundary ℤ (n + 1) y) - boundary ℤ (n + 1) (LQ₂ y) ∈
        twistRelations (E := Cover U Q.map) (1 : π →* ℤˣ) (n + 1) := by
    intro y
    have h := hLt (boundary ℤ (n + 1) (LQ₂ y))
    rw [push_boundary, hLp₂] at h
    rw [← neg_sub]
    exact neg_mem h
  have hQbd : boundary ℤ n cQ ∈
      supportedIn ℤ ((manifoldModel (n + 1)).boundary Q.manifold) n := by
    rw [hcQ, map_zsmul, ← push_boundary]
    refine Submodule.smul_mem _ _ (push_supportedIn ℤ _ (A := eQ ⁻¹' range c.boundary₁.toFun)
      (fun q hq => ?_) _ ha)
    change eQ q ∈ (manifoldModel (n + 1)).boundary Q.manifold
    rw [← c.boundary₁.range_eq]
    exact hq
  refine ⟨LQ cQ, ?_, ?_, ?_⟩
  · classical
    intro x hx
    set m := x.1.1 with hmx
    have hm : (manifoldModel (n + 1)).IsInteriorPoint m := hx
    obtain ⟨δm, hδm, h, hho, hh⟩ := exists_germ (manifoldModel (n + 1)) hm
      (ContinuousLinearEquiv.refl ℝ (Fin (n + 1) → ℝ))
    have hh0 : h 0 = m := by
      refine (extChartAt (manifoldModel (n + 1)) m).injOn ?_ (mem_extChartAt_source m) ?_
      · rw [extChartAt_source]
        exact (hh 0).1
      · rw [(hh 0).2.2, squashChart_zero, map_zero, smul_zero, add_zero]
    have hcoord : ∀ q : Simplex (n + 1), (1 / 2 : ℝ) • simplexCoord (n + 1) q ∈
        (squashChart (n + 1)).target := by
      intro q i _
      have h0 : 0 ≤ q.1 i.succ := q.2.1 _
      have h1 : q.1 i.succ ≤ 1 := (OAI.Analysis.FunctionSimplex.mem_Icc_of_mem_stdSimplex q.2 _).2
      have h2 : (0 : ℝ) ≤ (((n + 1 : ℕ) : ℝ) + 1)⁻¹ := by positivity
      have h3 : (((n + 1 : ℕ) : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
      change |1 / 2 * (q.1 i.succ - (((n + 1 : ℕ) : ℝ) + 1)⁻¹)| < 1
      rw [abs_lt]
      constructor <;> linarith
    let θ : C(Simplex (n + 1), Fin (n + 1) → ℝ) :=
      ⟨fun q => (squashChart (n + 1)).symm ((1 / 2 : ℝ) • simplexCoord (n + 1) q),
        (squashChart (n + 1)).continuousOn_symm.comp_continuous
          ((continuous_const_smul (1 / 2 : ℝ)).comp continuous_simplexCoord) hcoord⟩
    set τ : C(Simplex (n + 1), Q.manifold) := h.comp θ with hτ
    have hτs : ∀ q, τ q ∈ (chartAt (ManifoldHalfSpace (n + 1)) m).source ∧
        extChartAt (manifoldModel (n + 1)) m (τ q) = extChartAt (manifoldModel (n + 1)) m m +
          (δm / 2) • (ContinuousLinearEquiv.refl ℝ (Fin (n + 1) → ℝ))
            (simplexCoord (n + 1) q) := by
      intro q
      refine ⟨(hh (θ q)).1, ?_⟩
      change extChartAt (manifoldModel (n + 1)) m (h (θ q)) = _
      rw [(hh (θ q)).2.2, show squashChart (n + 1) (θ q) = (1 / 2 : ℝ) • simplexCoord (n + 1) q
        from (squashChart (n + 1)).right_inv (hcoord q), map_smul, smul_smul, mul_one_div]
    have : ContractibleSpace (Simplex (n + 1)) :=
      (OAI.Analysis.FunctionSimplex.convex_stdSimplex ℝ (Fin (n + 2))).contractibleSpace
        ⟨_, (vertex (0 : Fin (n + 2))).2⟩
    have : LocallyPathConnectedSpace (Simplex (n + 1)) :=
      (OAI.Analysis.FunctionSimplex.convex_stdSimplex ℝ (Fin (n + 2))).locallyPathConnectedSpace
    obtain ⟨q₀, hq₀⟩ : ∃ q₀ : Simplex (n + 1), simplexCoord (n + 1) q₀ = 0 := by
      refine Even.exists_simplexCoord_eq fun k => ?_
      have h : Even.coordShift (0 : Fin (n + 1) → ℝ) k = 0 := by
        have h := Even.coordShift_smul 0 (0 : Fin (n + 1) → ℝ) k
        rwa [zero_smul, zero_mul] at h
      rw [h, add_zero]
      positivity
    have hτ0 : τ q₀ = m := by
      have h0 : θ q₀ = 0 := by
        change (squashChart (n + 1)).symm ((1 / 2 : ℝ) • simplexCoord (n + 1) q₀) = 0
        rw [hq₀, smul_zero]
        conv_lhs => rw [← squashChart_zero (n + 1)]
        exact (squashChart (n + 1)).left_inv (mem_univ _)
      change h (θ q₀) = m
      rw [h0, hh0]
    obtain ⟨s, ⟨hs0, hsl'⟩, -⟩ := hbQ.isCoveringMap.existsUnique_continuousMap_lifts τ q₀ x
      (by rw [hτ0]; rfl)
    have hsτ : ∀ q, (s q).1.1 = τ q := fun q => congrFun hsl' q
    refine ⟨s, ⟨δm / 2, half_pos hδm, fun q => ?_⟩, fun q hq => ?_, ?_⟩
    · rw [hsτ]
      exact hτs q
    · rw [show q = q₀ from simplexCoord_injective (hq.trans hq₀.symm), hs0]
    have hx0 : eQ.symm m ∉ eQ ⁻¹' range c.boundary₁.toFun := hQm m hm
    obtain ⟨σ, cst, hcst, hσo, hσ0, hσd, σ₀, hσ₀, ha'⟩ := hQloc (eQ.symm m) hx0
    set x₀ := eQ.symm m with hx₀
    have hex : eQ x₀ = m := eQ.apply_symm_apply m
    have hσ₀o : IsOpenEmbedding σ₀ := by
      have e : ⇑σ₀ = eQ.symm ∘ σ := funext fun u => eQ.injective (by
        rw [hσ₀]
        exact (eQ.apply_symm_apply _).symm)
      rw [e]
      exact eQ.symm.isOpenEmbedding.comp hσo
    have h5 := germChain_sub_mem_of_hasFDerivAt eQ m hδm h hho
      (fun u => ⟨(hh u).1, (hh u).2.2⟩) σ₀ hσ₀o x₀ (eQ.injective (by
        rw [hσ₀, hσ0])) hcst (by
        rw [← hex]
        exact hσd.congr_of_eventuallyEq (Eventually.of_forall fun u => by
          change extChartAt (manifoldModel (n + 1)) (eQ x₀) (eQ (σ₀ u)) = _
          rw [hσ₀])) hex
    set eQc : C(MQ₀, Q.manifold) := ⟨eQ, eQ.continuous⟩ with heQc
    have hfib : ∀ z, eQc z = m → z = x₀ := fun z hz =>
      eQ.injective (hz.trans hex.symm)
    have h6 := push_mem_pointBoundaries eQc hfib ha'
    have h7 := push_mem_pointBoundaries eQc hfib h5
    rw [map_sub, map_zsmul, hex] at h6
    rw [map_sub] at h7
    have hgσ : push ℤ eQc (n + 1) (germChain σ₀) = germChain (eQc.comp σ₀) := by
      rw [germChain, germChain, push_comp]
    have hgh : push ℤ eQc (n + 1)
        (germChain ((⟨eQ.symm, eQ.symm.continuous⟩ : C(Q.manifold, MQ₀)).comp h)) =
        germChain h := by
      rw [germChain, germChain, push_comp]
      exact congrArg (fun f => push ℤ f (n + 1) (modelChain (n + 1)))
        (ContinuousMap.ext fun u => eQ.apply_symm_apply _)
    rw [hgσ] at h6
    rw [hgσ, hgh] at h7
    have h8 := simplex_sub_germ_mem (manifoldModel (n + 1)) m
      (ContinuousLinearEquiv.refl ℝ (Fin (n + 1) → ℝ)) τ (half_pos hδm) hτs h hδm
      (fun u => ⟨(hh u).1, (hh u).2.2⟩)
    set sQ : ℤ := (baseSign Q.framing ε m : ℤ) with hsQ
    have hd0 : cQ - sQ • generator τ ∈ pointBoundaries m n := by
      have e : cQ - sQ • generator τ =
          (κ : ℤ) • (push ℤ eQc (n + 1) a - sQ • germChain (eQc.comp σ₀)) +
            ((κ : ℤ) * sQ) • (germChain (eQc.comp σ₀) - germChain h) -
            sQ • (generator τ - (κ : ℤ) • germChain h) := by
        rw [hcQ]
        simp only [smul_sub, smul_smul]
        rw [mul_comm sQ (κ : ℤ)]
        abel
      rw [e]
      exact sub_mem (add_mem (Submodule.smul_mem _ _ h6) (Submodule.smul_mem _ _ h7))
        (Submodule.smul_mem _ _ h8)
    obtain ⟨_, ⟨w, rfl⟩, s₀, hs₀, hdec⟩ := Submodule.mem_sup.1 hd0
    have hgs : generator s - LQ (generator τ) ∈
        twistRelations (E := Cover U Q.map) (1 : π →* ℤˣ) (n + 1) := by
      have h := hLt (generator s)
      rw [push_generator] at h
      have e : (Even.Cover.base U Q.map).comp s = τ := ContinuousMap.ext hsτ
      rwa [e] at h
    set tw := (LQ (boundary ℤ (n + 1) w) - boundary ℤ (n + 1) (LQ₂ w)) -
      sQ • (generator s - LQ (generator τ)) with htw
    have htwm : tw ∈ twistRelations (E := Cover U Q.map) (1 : π →* ℤˣ) (n + 1) :=
      sub_mem (hLbd₂ w) (Submodule.smul_mem _ _ hgs)
    have hdecomp : LQ cQ - sQ • generator s =
        boundary ℤ (n + 1) (LQ₂ w) + LQ s₀ + tw := by
      have h := congrArg LQ hdec
      simp only [map_add, map_sub, map_zsmul] at h
      rw [htw, smul_sub]
      linear_combination (norm := abel) -h
    filter_upwards [eventually_sum_push_mem hbQ x (n + 1) htwm,
      eventually_ge_atTop ({1} : Finset π)] with S hS h1S
    have hsign : (((framingOrientation Q.framing ε).sign x : ℤˣ) : ℤ) = sQ := by
      change (framingSign Q.framing ε x : ℤ) = _
      rw [framingSign_eq_baseSign]
    simp only [MonoidHom.one_apply, Units.val_one, one_smul]
    rw [hsign]
    have h1 : (1 : π) ∈ S := h1S (Finset.mem_singleton_self 1)
    have htr1 : push ℤ (translate π (1 : π)) (n + 1) (generator s) = generator s := by
      rw [push_generator]
      exact congrArg _ (ContinuousMap.ext fun q => one_smul π (s q))
    have htotal : ∑ g ∈ S, push ℤ (translate π g) (n + 1) (LQ cQ) - sQ • generator s =
        boundary ℤ (n + 1) (∑ g ∈ S, push ℤ (translate π g) (n + 2) (LQ₂ w)) +
          (∑ g ∈ S, push ℤ (translate π g) (n + 1) (LQ s₀) +
            ∑ g ∈ S, push ℤ (translate π g) (n + 1) tw +
            sQ • ∑ g ∈ S.erase 1, push ℤ (translate π g) (n + 1) (generator s)) := by
      have h2 : ∑ g ∈ S, push ℤ (translate π g) (n + 1) (LQ cQ - sQ • generator s) =
          ∑ g ∈ S, push ℤ (translate π g) (n + 1) (LQ cQ) -
            sQ • ∑ g ∈ S, push ℤ (translate π g) (n + 1) (generator s) := by
        simp only [map_sub, map_zsmul, Finset.sum_sub_distrib, ← Finset.smul_sum]
      have h3 : ∑ g ∈ S, push ℤ (translate π g) (n + 1) (generator s) =
          generator s + ∑ g ∈ S.erase 1, push ℤ (translate π g) (n + 1) (generator s) := by
        rw [← Finset.add_sum_erase S _ h1, htr1]
      rw [hdecomp] at h2
      simp only [map_add, Finset.sum_add_distrib, push_boundary, ← map_sum] at h2
      rw [h3, smul_add] at h2
      simp only [map_sum] at h2 ⊢
      linear_combination (norm := abel) -h2
    rw [htotal]
    refine Submodule.add_mem_sup (LinearMap.mem_range_self _ _)
      (add_mem (add_mem (Submodule.sum_mem _ fun g _ => ?_) hS)
        (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g hg => ?_)))
    · refine push_supportedIn ℤ (translate π g)
        (A := Even.Cover.base U Q.map ⁻¹' {m}ᶜ) (U := {x}ᶜ)
        (fun y hy (e : g • y = x) => hy ?_) _ (hLs _ _ hs₀)
      change y.1.1 = m
      rw [hmx, ← e]
      rfl
    · rw [push_generator]
      refine generator_mem_supported fun q e => (Finset.mem_erase.1 hg).1 ?_
      change g • s q = x at e
      have h1 : τ q = m := by
        rw [← hsτ, hmx, ← e]
        rfl
      have h2 : simplexCoord (n + 1) q = 0 := by
        have h := (hτs q).2
        rw [h1, left_eq_add, smul_eq_zero] at h
        exact (ContinuousLinearEquiv.refl ℝ _).map_eq_zero_iff.1
          (h.resolve_left (half_pos hδm).ne')
      have h3 : s q = x := by
        rw [show q = q₀ from simplexCoord_injective (h2.trans hq₀.symm), hs0]
      rw [h3] at e
      obtain ⟨V, hV, hdis⟩ := hbQ.disjoint x
      exact hdis g ⟨x, ⟨x, mem_of_mem_nhds hV, e⟩, mem_of_mem_nhds hV⟩
  · have h := hLbd cQ
    exact Submodule.mem_sup.2 ⟨_, hLs₀ _ _ hQbd, _, h, add_sub_cancel _ _⟩
  · obtain ⟨LU, hUp, hUt, hUs⟩ := exists_liftChains U.isQuotientCoveringMap (n + 1)
    obtain ⟨LU₂, hUp₂, hUt₂, -⟩ := exists_liftChains U.isQuotientCoveringMap (n + 2)
    set pr : C(U.space, Y) := U.proj with hpr
    set X := push ℤ (Even.Cover.map U Q.map) (n + 1) (LQ cQ) - z with hX
    have hXpr : push ℤ pr (n + 1) X =
        push ℤ Q.map (n + 1) cQ - push ℤ pr (n + 1) z := by
      have e : pr.comp (Even.Cover.map U Q.map) = Q.map.comp (Even.Cover.base U Q.map) :=
        ContinuousMap.ext fun y => y.2.symm
      rw [hX, map_sub, push_comp, e, ← push_comp, hLp]
    have hmain : push ℤ pr (n + 1) X ∈
        LinearMap.range (boundary ℤ (n + 1)) ⊔ supportedIn ℤ A (n + 1) := by
      have h1 : push ℤ (Q.map.comp ⟨eQ, eQ.continuous⟩) (n + 1) a -
          push ℤ (P.map.comp ⟨eP, eP.continuous⟩) (n + 1) b ∈
          LinearMap.range (boundary ℤ (n + 1)) := by
        have h := hpush Y G.map P.map Q.map G.map_lower G.map_upper G.map_side
        rw [← push_comp ℤ (⟨eP, eP.continuous⟩ : C(MP₀, P.manifold)) P.map, hbb,
          ← push_comp ℤ (⟨eQ, eQ.continuous⟩ : C(MQ₀, Q.manifold)) Q.map, haa]
        exact h
      have h2 : push ℤ P.map (n + 1) (cM - (κ : ℤ) •
          push ℤ (⟨eP, eP.continuous⟩ : C(MP₀, P.manifold)) (n + 1) b) ∈
          LinearMap.range (boundary ℤ (n + 1)) ⊔ supportedIn ℤ A (n + 1) := by
        have hcM' : push ℤ (⟨eP, eP.continuous⟩ : C(MP₀, P.manifold)) (n + 1) c₀ = cM := by
          rw [hc₀, push_comp]
          have e : (⟨eP, eP.continuous⟩ : C(MP₀, P.manifold)).comp
              (⟨eP.symm, eP.symm.continuous⟩ : C(P.manifold, MP₀)) = ContinuousMap.id _ :=
            ContinuousMap.ext fun y => eP.apply_symm_apply y
          rw [e, push_id]
        obtain ⟨_, ⟨w, rfl⟩, r, hr, hwr⟩ := Submodule.mem_sup.1 huniq
        have h := congrArg (push ℤ (P.map.comp ⟨eP, eP.continuous⟩) (n + 1)) hwr
        simp only [map_add, push_boundary, map_sub, map_zsmul, ← push_comp] at h
        rw [hcM'] at h
        have h' : push ℤ P.map (n + 1) (cM - (κ : ℤ) •
            push ℤ (⟨eP, eP.continuous⟩ : C(MP₀, P.manifold)) (n + 1) b) =
            boundary ℤ (n + 1) (push ℤ (P.map.comp ⟨eP, eP.continuous⟩) (n + 2) w) +
              push ℤ (P.map.comp ⟨eP, eP.continuous⟩) (n + 1) r := by
          rw [map_sub, map_zsmul]
          simp only [← push_comp]
          exact h.symm
        rw [h']
        refine Submodule.add_mem_sup (LinearMap.mem_range_self _ _)
          (push_supportedIn ℤ _ (A := RP) (fun y hy => ?_) _ hr)
        rw [hrP] at hy
        change P.map (eP y) ∈ A
        refine d.maps_boundary ?_
        rw [← c.boundary₀.range_eq]
        exact hy
      have h3 : push ℤ P.map (n + 1) cM - push ℤ pr (n + 1) z ∈
          LinearMap.range (boundary ℤ (n + 1)) ⊔ supportedIn ℤ A (n + 1) := by
        obtain ⟨y, hy, t, ht, hyt⟩ := Submodule.mem_sup.1 d.push_chain
        obtain ⟨_, ⟨w, rfl⟩, r, hr, hwr⟩ := Submodule.mem_sup.1 hy
        have h := congrArg (push ℤ pr (n + 1)) hyt
        have e : pr.comp (Even.Cover.map U P.map) = P.map.comp (Even.Cover.base U P.map) :=
          ContinuousMap.ext fun y => y.2.symm
        rw [map_add, ← hwr, map_add, push_boundary, map_sub, push_comp, e, ← push_comp,
          push_twistRelations_eq_zero (π := π) (f := pr) (fun g y => U.proj_smul g y) (n + 1) ht,
          add_zero] at h
        rw [← h]
        exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _)
          (push_supportedIn ℤ pr (mapsTo_preimage _ _) _ hr)
      have e : push ℤ pr (n + 1) X =
          (κ : ℤ) • (push ℤ (Q.map.comp ⟨eQ, eQ.continuous⟩) (n + 1) a -
              push ℤ (P.map.comp ⟨eP, eP.continuous⟩) (n + 1) b) -
            push ℤ P.map (n + 1) (cM - (κ : ℤ) •
              push ℤ (⟨eP, eP.continuous⟩ : C(MP₀, P.manifold)) (n + 1) b) +
            (push ℤ P.map (n + 1) cM - push ℤ pr (n + 1) z) := by
        rw [hXpr, hcQ, map_zsmul, push_comp, map_sub (push ℤ P.map (n + 1)), map_zsmul,
          push_comp ℤ (⟨eP, eP.continuous⟩ : C(MP₀, P.manifold)) P.map, smul_sub]
        abel
      rw [e]
      exact add_mem (sub_mem (Submodule.smul_mem _ _ (Submodule.mem_sup_left h1)) h2) h3
    obtain ⟨_, ⟨y, rfl⟩, r, hr, hyr⟩ := Submodule.mem_sup.1 hmain
    have h4 : LU (boundary ℤ (n + 1) y) - boundary ℤ (n + 1) (LU₂ y) ∈
        twistRelations (E := U.space) (1 : π →* ℤˣ) (n + 1) := by
      have h := hUt (boundary ℤ (n + 1) (LU₂ y))
      rw [push_boundary, hUp₂] at h
      rw [← neg_sub]
      exact neg_mem h
    have h5 : X = boundary ℤ (n + 1) (LU₂ y) + LU r +
        ((X - LU (push ℤ pr (n + 1) X)) +
          (LU (boundary ℤ (n + 1) y) - boundary ℤ (n + 1) (LU₂ y))) := by
      have h := congrArg LU hyr
      rw [map_add] at h
      linear_combination (norm := abel) -h
    rw [h5]
    exact Submodule.add_mem_sup
      (Submodule.add_mem_sup (LinearMap.mem_range_self _ _) (hUs _ _ hr))
      (add_mem (hUt X) h4)

theorem nonempty_degreeOneData_of_normalBordant (P Q : NormalMap.{u} ξ (n + 1))
    (h : NormalBordant P Q)
    (d : DegreeOneData (manifoldModel (n + 1)) 1 U A P.map n (ContinuousLinearEquiv.refl ℝ _) z)
    (hd : IsFramingOrientation U P.framing d.orientation) :
    ∃ d' : DegreeOneData (manifoldModel (n + 1)) 1 U A Q.map n (ContinuousLinearEquiv.refl ℝ _) z,
      IsFramingOrientation U Q.framing d'.orientation := by
  obtain ⟨ε, hε⟩ := hd
  obtain ⟨c, hc, hcb, hcp⟩ := exists_orientationChain_of_normalBordant P Q h d ε hε
  obtain ⟨e, he⟩ := exists_boundary_homeomorph_of_normalBordant h
  obtain ⟨k, hk⟩ := d.boundary_equiv
  refine ⟨{ orientation := framingOrientation Q.framing ε
            chain := c
            isOrientationChain := hc
            boundary_chain := hcb
            push_chain := hcp
            maps_boundary := fun x hx => by
              have h' := d.maps_boundary (e ⟨x, hx⟩).2
              rwa [← he ⟨x, hx⟩] at h'
            boundary_equiv := ⟨e.toHomotopyEquiv.trans k, fun x => by
              change (k (e x) : Y) = _
              rw [hk, ← he]⟩ }, ε, fun x β hβ => framingSign_eq Q.framing ε x β hβ⟩

end Transfer

end Novikov.WallSurgery.Odd
