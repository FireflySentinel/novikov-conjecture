module

public import Novikov.WallSurgery.Realization.Rounding

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module Bundle
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Realization

open Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel)
open Novikov.SmoothCobordism.MorseExistence
open Novikov.WallSurgery.Normal

universe u

theorem mfderiv_opens_val {E H Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Z] [ChartedSpace H Z]
    {A : Opens Z} (z : A) (v : E) :
    (show E from mfderiv I I (Subtype.val : A → Z) z v) = v := by
  have h : HasMFDerivAt I I (Subtype.val : A → Z) z (ContinuousLinearMap.id ℝ E) := by
    refine ⟨continuous_subtype_val.continuousAt, ?_⟩
    have key : ∀ y ∈ (extChartAt I z).target,
        writtenInExtChartAt I I z (Subtype.val : A → Z) y = y := fun y hy => by
      change extChartAt I z ((extChartAt I z).symm y) = y
      exact (extChartAt I z).right_inv hy
    refine (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq ?_
      (key _ (mem_extChartAt_target z))
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) z] with y hy
    exact key y hy
  rw [h.mfderiv]
  rfl

def halfScale (c : ℝ) (v : Collaring.Time) : Collaring.Time :=
  Collaring.atTime (c * Collaring.time v)

theorem time_halfScale {c : ℝ} (hc : 0 ≤ c) (v : Collaring.Time) :
    Collaring.time (halfScale c v) = c * Collaring.time v :=
  Collaring.time_atTime_of_nonneg (mul_nonneg hc v.2)

theorem contMDiff_halfScale {c : ℝ} (hc : 0 ≤ c) : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (halfScale c) := by
  intro v
  refine contMDiffAt_of_model (𝓡∂ 1) ?_
  have e : (fun v => (𝓡∂ 1) (halfScale c v)) = fun v => c • (𝓡∂ 1) v := by
    funext v
    refine (eq_smul_unitUp _).trans (Eq.trans ?_ (congrArg (c • ·) (eq_smul_unitUp _)).symm)
    rw [smul_smul]
    exact congrArg (· • unitUp) (time_halfScale hc v)
  rw [e]
  exact ((c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).contMDiff.contMDiffAt).comp v
    (𝓡∂ 1).contMDiff.contMDiffAt

theorem halfScale_halfScale {a b : ℝ} (hb : 0 ≤ b) (h : a * b = 1) (v : Collaring.Time) :
    halfScale a (halfScale b v) = v := by
  unfold halfScale
  rw [show Collaring.time (Collaring.atTime (b * Collaring.time v)) = b * Collaring.time v from
    time_halfScale hb v, ← mul_assoc, h, one_mul]
  exact Collaring.atTime_time v

def halfScaleDiffeo (c : ℝ) (hc : 0 < c) : Collaring.Time ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ Collaring.Time where
  toFun := halfScale c
  invFun := halfScale c⁻¹
  left_inv v := halfScale_halfScale hc.le (inv_mul_cancel₀ hc.ne') v
  right_inv v := halfScale_halfScale (inv_nonneg.2 hc.le) (mul_inv_cancel₀ hc.ne') v
  contMDiff_toFun := contMDiff_halfScale hc.le
  contMDiff_invFun := contMDiff_halfScale (inv_nonneg.2 hc.le)

theorem exists_cornerTransfer {m : ℕ} {N : Type u} [TopologicalSpace N] [CompactSpace N]
    [ChartedSpace (Fin m → ℝ) N] [IsManifold (closedModel m) ∞ N] {Z : Type u}
    [TopologicalSpace Z] [T2Space Z]
    [ChartedSpace (ModelProd (ManifoldHalfSpace (m + 1)) (EuclideanHalfSpace 1)) Z]
    [IsManifold (cobordismModel (m + 1)) ∞ Z] [ChartedSpace (ManifoldHalfSpace (m + 2)) Z]
    [IsManifold (manifoldModel (m + 2)) ∞ Z] {B : CompactManifold.{u} (closedModel (m + 1))}
    {U : CompactManifold.{u} (manifoldModel (m + 2))}
    (κ : (N × unitInterval) × unitInterval → Z) (hκc : Continuous κ) (hκi : Injective κ)
    (hκ : ∀ c ∈ cornerQuad,
      IsLocalDiffeomorphAt (cornerDomainModel m) (cobordismModel (m + 1)) ∞ κ c)
    (hκs : ∀ y ∈ halfDisc, IsLocalDiffeomorphAt (halfDomainModel m) (manifoldModel (m + 2)) ∞
      (fun y => κ (rootC y)) y)
    (hid : ∀ x : Z, (∀ n, κ (originC n) ≠ x) →
      IsLocalDiffeomorphAt (cobordismModel (m + 1)) (manifoldModel (m + 2)) ∞ (id : Z → Z) x)
    (T : Z → (Fin (m + 2) → ℝ) ≃L[ℝ] Model m)
    (hTc : Continuous (fun η : TangentBundle (cobordismModel (m + 1)) Z =>
      (⟨η.proj, (T η.proj).symm η.2⟩ : TangentBundle (manifoldModel (m + 2)) Z)))
    (hTf : ∀ x : Z, (∀ c ∈ cornerQuad, (c.1.2 : ℝ) ^ 2 + (c.2 : ℝ) ^ 2 ≤ 1 / 16 → κ c ≠ x) →
      ∀ ξ, T x (mfderiv (cobordismModel (m + 1)) (manifoldModel (m + 2)) (id : Z → Z) x ξ) = ξ)
    (colZ : B × unitInterval → Z) (hZi : Injective colZ)
    (hZl : ∀ p : B × unitInterval, (p.2 : ℝ) < 1 → IsLocalDiffeomorphAt
      ((closedModel (m + 1)).prod (𝓡∂ 1)) (manifoldModel (m + 2)) ∞ colZ p)
    (colU : B × unitInterval → U) (hUi : Injective colU)
    (hUl : ∀ p : B × unitInterval, (p.2 : ℝ) < 1 → IsLocalDiffeomorphAt
      ((closedModel (m + 1)).prod (𝓡∂ 1)) (manifoldModel (m + 2)) ∞ colU p)
    (A : Opens Z) (hA : (A : Set Z) = colZ '' {p | (p.2 : ℝ) < 1}) (hκA : ∀ c, κ c ∈ A) :
    ∃ (Λ : A → U)
      (_ : ChartedSpace (ModelProd (ManifoldHalfSpace (m + 1)) (EuclideanHalfSpace 1)) U)
      (_ : IsManifold (cobordismModel (m + 1)) ∞ U) (T' : U → (Fin (m + 2) → ℝ) ≃L[ℝ] Model m),
      (∀ (a : A) (p : B × unitInterval), (p.2 : ℝ) < 1 → colZ p = a.1 → Λ a = colU p) ∧
      Injective Λ ∧
      IsLocalDiffeomorph (cobordismModel (m + 1)) (cobordismModel (m + 1)) ∞ Λ ∧
      IsLocalDiffeomorph (manifoldModel (m + 2)) (manifoldModel (m + 2)) ∞ Λ ∧
      (∀ x : U, (cobordismModel (m + 1)).IsBoundaryPoint x ↔
        (manifoldModel (m + 2)).IsBoundaryPoint x) ∧
      Continuous (fun η : TangentBundle (cobordismModel (m + 1)) U =>
        (⟨η.proj, (T' η.proj).symm η.2⟩ : TangentBundle (manifoldModel (m + 2)) U)) ∧
      ∀ (a : A) (v : Fin (m + 2) → ℝ),
        T' (Λ a) (mfderiv (manifoldModel (m + 2)) (manifoldModel (m + 2)) Λ a v) =
          mfderiv (cobordismModel (m + 1)) (cobordismModel (m + 1)) Λ a (T a.1 v) := by
  classical
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have mem : ∀ a : A, ∃ p : B × unitInterval, (p.2 : ℝ) < 1 ∧ colZ p = a.1 := fun a => by
    have h : a.1 ∈ (A : Set Z) := a.2
    rw [hA] at h
    exact h
  choose bZ bZ1 bZc using mem
  set Λ : A → U := fun a => colU (bZ a) with hΛ
  have Λcol : ∀ (a : A) (p : B × unitInterval), (p.2 : ℝ) < 1 → colZ p = a.1 → Λ a = colU p :=
    fun a p _ e => congrArg colU (hZi ((bZc a).trans e.symm))
  have Λi : Injective Λ := fun a a' e => by
    refine Subtype.ext ?_
    rw [← bZc a, ← bZc a', hUi e]
  have Λs : IsLocalDiffeomorph (manifoldModel (m + 2)) (manifoldModel (m + 2)) ∞ Λ := by
    intro a
    have h := hZl (bZ a) (bZ1 a)
    set σ := h.localInverse with hσ
    have am : a.1 ∈ σ.source := bZc a ▸ h.localInverse_mem_source
    have σa : σ a.1 = bZ a := by
      rw [← bZc a]
      exact h.localInverse_left_inv h.localInverse_mem_target
    have g := h.localInverse_isLocalDiffeomorphAt
    rw [bZc a] at g
    have v := isLocalDiffeomorphAt_val (J := manifoldModel (m + 2)) A a
    have h₁ := IsLocalDiffeomorphAt.comp (hf := v) (hg := g)
    have h₂ : IsLocalDiffeomorphAt ((closedModel (m + 1)).prod (𝓡∂ 1)) (manifoldModel (m + 2)) ∞
        colU (σ a.1) := by
      rw [σa]
      exact hUl _ (bZ1 a)
    have h₃ := IsLocalDiffeomorphAt.comp (hf := h₁) (hg := h₂)
    refine isLocalDiffeomorphAt_congr' h₃ ?_
    have s : ∀ᶠ a' : A in 𝓝 a, a'.1 ∈ σ.source :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (σ.open_source.mem_nhds am)
    have l : ∀ᶠ a' : A in 𝓝 a, ((σ a'.1).2 : ℝ) < 1 := by
      have c : ContinuousAt (fun a' : A => ((σ a'.1).2 : ℝ)) a := by
        have d : ContinuousAt σ a.1 :=
          (h.contMDiffOn_localInverse.contMDiffAt (σ.open_source.mem_nhds am)).continuousAt
        exact continuous_subtype_val.continuousAt.comp (continuous_snd.continuousAt.comp
          (d.comp continuous_subtype_val.continuousAt))
      refine c.eventually (gt_mem_nhds ?_)
      change ((σ a.1).2 : ℝ) < 1
      rw [σa]
      exact bZ1 a
    filter_upwards [s, l] with a' a₁ a₂
    exact (Λcol a' (σ a'.1) a₂ (h.localInverse_right_inv a₁)).symm
  have Λcont : Continuous Λ := continuous_iff_continuousAt.2 fun a => (Λs a).contMDiffAt.continuousAt
  set κs : (N × ℝ) × Collaring.Time → U := fun y => Λ ⟨κ (rootC y), hκA _⟩ with hκsd
  have κsc : Continuous κs :=
    Λcont.comp ((hκc.comp continuous_rootC).subtype_mk fun y => hκA (rootC y))
  have κsl : ∀ y ∈ halfDisc,
      IsLocalDiffeomorphAt (halfDomainModel m) (manifoldModel (m + 2)) ∞ κs y := by
    intro y hy
    have h := hκs y hy
    set g : (N × ℝ) × Collaring.Time → A := fun y => ⟨κ (rootC y), hκA _⟩ with hg
    have gl : IsLocalDiffeomorphAt (halfDomainModel m) (manifoldModel (m + 2)) ∞ g y := by
      have v := isLocalDiffeomorphAt_val (J := manifoldModel (m + 2)) A (g y)
      have h₁ := IsLocalDiffeomorphAt.comp (hf := h)
        (hg := v.localInverse_isLocalDiffeomorphAt)
      refine isLocalDiffeomorphAt_congr' h₁ ?_
      have m : ∀ᶠ z in 𝓝 y, κ (rootC z) ∈ v.localInverse.source :=
        (hκc.comp continuous_rootC).continuousAt.preimage_mem_nhds
          (v.localInverse.open_source.mem_nhds v.localInverse_mem_source)
      filter_upwards [m] with z hz
      exact Subtype.ext (v.localInverse_right_inv hz)
    exact IsLocalDiffeomorphAt.comp (hf := gl) (hg := Λs (g y))
  have κsi : InjOn κs halfDisc := fun y hy y' hy' e => by
    have h := hκi (Subtype.ext_iff.1 (Λi e))
    rw [← sqD_rootC hy, ← sqD_rootC hy', h]
  have κso : Continuous fun n : N => κs (originD n) :=
    κsc.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)
  obtain ⟨cu, sm, hl, hr⟩ := exists_unstraightening κs κsc.continuousOn κsl κsi κso
  have κq : ∀ c ∈ (cornerQuad : Set ((N × unitInterval) × unitInterval)),
      κs (sqD c) = Λ ⟨κ c, hκA c⟩ := fun c _ =>
    congrArg Λ (Subtype.ext (congrArg κ (rootC_sqD c)))
  have κo : ∀ n, κs (originD n) = Λ ⟨κ (originC n), hκA _⟩ := fun n => by
    rw [← sqD_originC n]
    exact κq _ (originC_mem n)
  have Λc : IsLocalDiffeomorph (cobordismModel (m + 1)) (cobordismModel (m + 1)) ∞ Λ := by
    intro a
    have v := isLocalDiffeomorphAt_val (J := cobordismModel (m + 1)) A a
    by_cases ha : ∃ c ∈ (cornerQuad : Set ((N × unitInterval) × unitInterval)), κ c = a.1
    · obtain ⟨c, hc, e⟩ := ha
      have h := hκ c hc
      set σ := h.localInverse with hσ
      have am : a.1 ∈ σ.source := e ▸ h.localInverse_mem_source
      have σa : σ a.1 = c := by
        rw [← e]
        exact h.localInverse_left_inv h.localInverse_mem_target
      have g := h.localInverse_isLocalDiffeomorphAt
      rw [e] at g
      have h₁ := IsLocalDiffeomorphAt.comp (hf := v) (hg := g)
      have h₂ : IsLocalDiffeomorphAt (cornerDomainModel m) (cobordismModel (m + 1)) ∞
          (fun c => κs (sqD c)) (σ a.1) := by
        rw [σa]
        exact hr c hc
      have h₃ := IsLocalDiffeomorphAt.comp (hf := h₁) (hg := h₂)
      refine isLocalDiffeomorphAt_congr' h₃ ?_
      have s : ∀ᶠ a' : A in 𝓝 a, a'.1 ∈ σ.source :=
        continuous_subtype_val.continuousAt.preimage_mem_nhds (σ.open_source.mem_nhds am)
      have l : ∀ᶠ a' : A in 𝓝 a, σ a'.1 ∈ cornerQuad := by
        have d : ContinuousAt σ a.1 :=
          (h.contMDiffOn_localInverse.contMDiffAt (σ.open_source.mem_nhds am)).continuousAt
        refine (d.comp continuous_subtype_val.continuousAt).preimage_mem_nhds
          (isOpen_cornerQuad.mem_nhds ?_)
        change σ a.1 ∈ cornerQuad
        rwa [σa]
      filter_upwards [s, l] with a' a₁ a₂
      change κs (sqD (σ a'.1)) = Λ a'
      rw [κq _ a₂]
      exact congrArg Λ (Subtype.ext (h.localInverse_right_inv a₁))
    · have no : ∀ n, κ (originC n) ≠ a.1 := fun n e => ha ⟨_, originC_mem n, e⟩
      have h₁ := IsLocalDiffeomorphAt.comp (hf := v) (hg := hid a.1 no)
      have w := isLocalDiffeomorphAt_val (J := manifoldModel (m + 2)) A a
      have g := w.localInverse_isLocalDiffeomorphAt
      have h₂ := IsLocalDiffeomorphAt.comp (hf := h₁) (hg := g)
      have back : w.localInverse a.1 = a := w.localInverse_left_inv w.localInverse_mem_target
      have h₃ : IsLocalDiffeomorphAt (manifoldModel (m + 2)) (manifoldModel (m + 2)) ∞ Λ
          (w.localInverse a.1) := by
        rw [back]
        exact Λs a
      have h₄ := IsLocalDiffeomorphAt.comp (hf := h₂) (hg := h₃)
      have h₅ : IsLocalDiffeomorphAt (manifoldModel (m + 2)) (cobordismModel (m + 1)) ∞
          (id : U → U) (Λ (w.localInverse a.1)) := by
        rw [back]
        refine hl _ fun n e => no n ?_
        rw [κo] at e
        exact Subtype.ext_iff.1 (Λi e)
      have h₆ := IsLocalDiffeomorphAt.comp (hf := h₄) (hg := h₅)
      refine isLocalDiffeomorphAt_congr' h₆ ?_
      have s : ∀ᶠ a' : A in 𝓝 a, a'.1 ∈ w.localInverse.source :=
        continuous_subtype_val.continuousAt.preimage_mem_nhds
          (w.localInverse.open_source.mem_nhds w.localInverse_mem_source)
      filter_upwards [s] with a' a₁
      change Λ (w.localInverse a'.1) = Λ a'
      exact congrArg Λ (Subtype.ext (w.localInverse_right_inv a₁))
  have bdO : ∀ n, (cobordismModel (m + 1)).IsBoundaryPoint (κs (originD n)) ∧
      (manifoldModel (m + 2)).IsBoundaryPoint (κs (originD n)) := by
    intro n
    have b₀ : (cornerDomainModel m).IsBoundaryPoint (originC n) := by
      have h : originC n ∈ (cornerDomainModel m).boundary ((N × unitInterval) × unitInterval) := by
        rw [ModelWithCorners.boundary_prod]
        refine Or.inl ⟨mem_univ _, ?_⟩
        rw [boundary_Icc]
        exact Or.inl rfl
      exact h
    have b₁ : (halfDomainModel m).IsBoundaryPoint (originD n) := by
      have h : originD n ∈ (halfDomainModel m).boundary ((N × ℝ) × Collaring.Time) := by
        rw [ModelWithCorners.boundary_of_boundaryless_left]
        refine ⟨mem_univ _, ?_⟩
        change (𝓡∂ 1).IsBoundaryPoint (0 : EuclideanHalfSpace 1)
        rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
        rfl
      exact h
    constructor
    · have h := ((hr _ (originC_mem n)).isBoundaryPoint_iff hn).1 b₀
      rwa [sqD_originC] at h
    · exact ((κsl _ (originD_mem n)).isBoundaryPoint_iff hn).1 b₁
  have bd : ∀ x : U, (cobordismModel (m + 1)).IsBoundaryPoint x ↔
      (manifoldModel (m + 2)).IsBoundaryPoint x := by
    intro x
    by_cases hx : ∃ n, κs (originD n) = x
    · obtain ⟨n, rfl⟩ := hx
      exact iff_of_true (bdO n).1 (bdO n).2
    · exact ((hl x fun n e => hx ⟨n, e⟩).isBoundaryPoint_iff hn).symm
  set F : A → (Fin (m + 2) → ℝ) ≃L[ℝ] Model m := fun a =>
    (show (Fin (m + 2) → ℝ) ≃L[ℝ] (Fin (m + 2) → ℝ) from
        (Λs a).mfderivToContinuousLinearEquiv hn).symm.trans
      ((T a.1).trans (show Model m ≃L[ℝ] Model m from (Λc a).mfderivToContinuousLinearEquiv hn))
    with hF
  have far : ∀ x : U, x ∉ range Λ → ∀ n, κs (originD n) ≠ x := fun x hx n e =>
    hx ⟨_, (κo n).symm.trans e⟩
  set G : (x : U) → x ∉ range Λ → (Fin (m + 2) → ℝ) ≃L[ℝ] Model m := fun x hx =>
    (show (Fin (m + 2) → ℝ) ≃L[ℝ] Model m from
      (hl x (far x hx)).mfderivToContinuousLinearEquiv hn) with hG
  set T' : U → (Fin (m + 2) → ℝ) ≃L[ℝ] Model m := fun x =>
    if hx : x ∈ range Λ then F (Classical.choose hx) else G x hx with hT'
  have T'F : ∀ a : A, T' (Λ a) = F a := fun a => by
    have h : Λ a ∈ range Λ := mem_range_self a
    rw [hT']
    refine (dite_eq_left h).trans ?_
    exact congrArg F (Λi (Classical.choose_spec h))
  have compat : ∀ (a : A) (v : Fin (m + 2) → ℝ),
      T' (Λ a) (mfderiv (manifoldModel (m + 2)) (manifoldModel (m + 2)) Λ a v) =
        mfderiv (cobordismModel (m + 1)) (cobordismModel (m + 1)) Λ a (T a.1 v) := by
    intro a v
    rw [T'F]
    exact congrArg (fun z : Fin (m + 2) → ℝ => (show Model m from
      mfderiv (cobordismModel (m + 1)) (cobordismModel (m + 1)) Λ a (T a.1 z)))
      (((Λs a).mfderivToContinuousLinearEquiv hn).symm_apply_apply v)
  refine ⟨Λ, cu, sm, T', Λcol, Λi, Λc, Λs, bd, ?_, compat⟩
  have key : ∀ (a : A) (v : Fin (m + 2) → ℝ),
      (T' (Λ a)).symm (mfderiv (cobordismModel (m + 1)) (cobordismModel (m + 1)) Λ a (T a.1 v)) =
        mfderiv (manifoldModel (m + 2)) (manifoldModel (m + 2)) Λ a v := fun a v =>
    (congrArg (T' (Λ a)).symm (compat a v)).symm.trans ((T' (Λ a)).symm_apply_apply _)
  have rangeO : IsOpen (range Λ) := by
    rw [← image_univ]
    exact isOpen_image_of_localDiffeoAt isOpen_univ fun a _ => Λs a
  set K : Set ((N × unitInterval) × unitInterval) :=
    {c | (c.1.2 : ℝ) ^ 2 + (c.2 : ℝ) ^ 2 ≤ 1 / 16} with hK
  have Kc : IsCompact (univ : Set ((N × unitInterval) × unitInterval)) := isCompact_univ
  have Kcl : IsClosed K := isClosed_le (((continuous_subtype_val.comp
    (continuous_snd.comp continuous_fst)).pow 2).add
      ((continuous_subtype_val.comp continuous_snd).pow 2)) continuous_const
  have Kimg : IsClosed ((fun c => Λ ⟨κ c, hκA c⟩) '' K) :=
    ((Kc.of_isClosed_subset Kcl (subset_univ _)).image
      (Λcont.comp (hκc.subtype_mk hκA))).isClosed
  have Kq : ∀ c ∈ K, c ∈ (cornerQuad : Set ((N × unitInterval) × unitInterval)) := by
    intro c hc
    have h : (c.1.2 : ℝ) ^ 2 + (c.2 : ℝ) ^ 2 ≤ 1 / 16 := hc
    constructor <;> nlinarith [c.1.2.2.1, c.2.2.1]
  have off : ∀ x : U, x ∉ (fun c => Λ ⟨κ c, hκA c⟩) '' K →
      ∀ ξ : Model m, (show Fin (m + 2) → ℝ from
          mfderiv (cobordismModel (m + 1)) (manifoldModel (m + 2)) (id : U → U) x ξ) =
        (T' x).symm ξ := by
    intro x hx ξ
    have no : ∀ n, κs (originD n) ≠ x := fun n e => hx ⟨originC n, by
      have h : (originC n : (N × unitInterval) × unitInterval) ∈ K := by
        change ((0 : unitInterval) : ℝ) ^ 2 + ((0 : unitInterval) : ℝ) ^ 2 ≤ 1 / 16
        norm_num
      exact h, (κo n).symm.trans e⟩
    have inv : ∀ w : Fin (m + 2) → ℝ,
        (show Fin (m + 2) → ℝ from mfderiv (cobordismModel (m + 1)) (manifoldModel (m + 2))
          (id : U → U) x (mfderiv (manifoldModel (m + 2)) (cobordismModel (m + 1)) (id : U → U) x
            w)) = w := by
      intro w
      have h := hl x no
      have eq : (fun y : U => (id : U → U) ((id : U → U) y)) = id := rfl
      have g : MDifferentiableAt (cobordismModel (m + 1)) (manifoldModel (m + 2)) (id : U → U) x := by
        have gi := h.localInverse_isLocalDiffeomorphAt
        have e : ∀ᶠ y in 𝓝 x, h.localInverse y = y := by
          filter_upwards [h.localInverse.open_source.mem_nhds h.localInverse_mem_source] with y hy
          exact h.localInverse_right_inv hy
        exact (isLocalDiffeomorphAt_congr' gi e).mdifferentiableAt hn
      have c := mfderiv_comp x g (h.mdifferentiableAt hn)
      change mfderiv (manifoldModel (m + 2)) (manifoldModel (m + 2)) (id : U → U) x = _ at c
      rw [mfderiv_id] at c
      exact (DFunLike.congr_fun c w).symm
    suffices h : ∀ w : Fin (m + 2) → ℝ, T' x w =
        mfderiv (manifoldModel (m + 2)) (cobordismModel (m + 1)) (id : U → U) x w by
      have e := h ((T' x).symm ξ)
      rw [ContinuousLinearEquiv.apply_symm_apply] at e
      exact (congrArg (fun ζ : Model m => (show Fin (m + 2) → ℝ from
        mfderiv (cobordismModel (m + 1)) (manifoldModel (m + 2)) (id : U → U) x ζ)) e).trans
          (inv _)
    intro w
    by_cases hr' : x ∈ range Λ
    swap
    · rw [hT']
      exact DFunLike.congr_fun (dite_eq_right hr') w
    obtain ⟨a, rfl⟩ := hr'
    have no₁ : ∀ n, κ (originC n) ≠ a.1 := fun n e => no n
      ((κo n).trans (congrArg Λ (Subtype.ext e)))
    have far₁ : ∀ c ∈ (cornerQuad : Set ((N × unitInterval) × unitInterval)),
        (c.1.2 : ℝ) ^ 2 + (c.2 : ℝ) ^ 2 ≤ 1 / 16 → κ c ≠ a.1 := fun c _ h e =>
      hx ⟨c, h, congrArg Λ (Subtype.ext e)⟩
    have h := hid a.1 no₁
    set D : Model m →L[ℝ] (Fin (m + 2) → ℝ) :=
      mfderiv (cobordismModel (m + 1)) (manifoldModel (m + 2)) (id : Z → Z) a.1 with hD
    have Ds : Surjective D := (h.mfderivToContinuousLinearEquiv hn).surjective
    obtain ⟨v, rfl⟩ := ((Λs a).mfderivToContinuousLinearEquiv hn).surjective w
    change T' (Λ a) (mfderiv (manifoldModel (m + 2)) (manifoldModel (m + 2)) Λ a v) =
      mfderiv (manifoldModel (m + 2)) (cobordismModel (m + 1)) (id : U → U) (Λ a)
        (mfderiv (manifoldModel (m + 2)) (manifoldModel (m + 2)) Λ a v)
    obtain ⟨ξ', hξ⟩ := Ds v
    refine (compat a v).trans ?_
    have Tv : T a.1 v = ξ' := by
      rw [← hξ]
      exact hTf a.1 far₁ ξ'
    rw [Tv]
    set j : A → A := id with hj
    have vc := isLocalDiffeomorphAt_val (J := cobordismModel (m + 1)) A a
    have vs := isLocalDiffeomorphAt_val (J := manifoldModel (m + 2)) A a
    have jd : MDifferentiableAt (cobordismModel (m + 1)) (manifoldModel (m + 2)) j a := by
      have h₁ := IsLocalDiffeomorphAt.comp (hf := vc) (hg := h)
      have h₂ := IsLocalDiffeomorphAt.comp (hf := h₁) (hg := vs.localInverse_isLocalDiffeomorphAt)
      refine (isLocalDiffeomorphAt_congr' h₂ ?_).mdifferentiableAt hn
      have s : ∀ᶠ a' : A in 𝓝 a, a'.1 ∈ vs.localInverse.source :=
        continuous_subtype_val.continuousAt.preimage_mem_nhds
          (vs.localInverse.open_source.mem_nhds vs.localInverse_mem_source)
      filter_upwards [s] with a' a₁
      exact Subtype.ext (vs.localInverse_right_inv a₁)
    have jv : (show Fin (m + 2) → ℝ from
        mfderiv (cobordismModel (m + 1)) (manifoldModel (m + 2)) j a ξ') = v := by
      have c₁ := mfderiv_comp a (vs.mdifferentiableAt hn) jd
      have c₂ := mfderiv_comp a (h.mdifferentiableAt hn) (vc.mdifferentiableAt hn)
      have e : (Subtype.val : A → Z) ∘ j = (id : Z → Z) ∘ (Subtype.val : A → Z) := rfl
      rw [e] at c₁
      have k := DFunLike.congr_fun (c₁.symm.trans c₂) ξ'
      have l := mfderiv_opens_val (I := manifoldModel (m + 2)) a
        (mfderiv (cobordismModel (m + 1)) (manifoldModel (m + 2)) j a ξ')
      have r := mfderiv_opens_val (I := cobordismModel (m + 1)) a ξ'
      exact (l.symm.trans k).trans ((congrArg D r).trans hξ)
    have ud : MDifferentiableAt (manifoldModel (m + 2)) (cobordismModel (m + 1)) (id : U → U)
        (Λ a) := (hl (Λ a) no).mdifferentiableAt hn
    have d₁ := mfderiv_comp a ((Λs a).mdifferentiableAt hn) jd
    have d₂ := mfderiv_comp a (I'' := cobordismModel (m + 1)) (g := (id : U → U)) (f := Λ ∘ j)
      ud (((Λs a).mdifferentiableAt hn).comp a jd)
    have d := DFunLike.congr_fun d₂ ξ'
    refine d.trans ?_
    exact congrArg (mfderiv (manifoldModel (m + 2)) (cobordismModel (m + 1)) (id : U → U) (Λ a))
      ((DFunLike.congr_fun d₁ ξ').trans (congrArg _ jv))
  refine continuous_iff_continuousAt.2 fun η₀ => ?_
  have pc : Continuous fun η : TangentBundle (cobordismModel (m + 1)) U => η.proj :=
    FiberBundle.continuous_proj _ _
  by_cases h₀ : η₀.proj ∈ range Λ
  · obtain ⟨a, ha⟩ := h₀
    set σ := (Λc a).localInverse with hσ
    have σm : Λ a ∈ σ.source := (Λc a).localInverse_mem_source
    set S : Set (TangentBundle (cobordismModel (m + 1)) U) := (fun η => η.proj) ⁻¹' σ.source
      with hS
    have So : IsOpen S := σ.open_source.preimage pc
    have m₀ : η₀ ∈ S := by
      change η₀.proj ∈ σ.source
      rw [← ha]
      exact σm
    have c₁ : ContinuousOn (tangentMap (cobordismModel (m + 1)) (cobordismModel (m + 1))
        ((Subtype.val : A → Z) ∘ σ)) S := by
      have s : ContMDiffOn (cobordismModel (m + 1)) (cobordismModel (m + 1)) ∞
          ((Subtype.val : A → Z) ∘ σ) σ.source :=
        contMDiff_subtype_val.comp_contMDiffOn (Λc a).contMDiffOn_localInverse
      have t := s.continuousOn_tangentMapWithin (by simp) σ.open_source.uniqueMDiffOn
      refine t.congr fun η hη => ?_
      exact (tangentMapWithin_eq_tangentMap (σ.open_source.uniqueMDiffOn _ hη)
        ((s.contMDiffAt (σ.open_source.mem_nhds hη)).mdifferentiableAt hn)).symm
    set Θ : TangentBundle (cobordismModel (m + 1)) Z → TangentBundle (manifoldModel (m + 2)) Z :=
      fun ζ => ⟨ζ.proj, (T ζ.proj).symm ζ.2⟩ with hΘ
    set w := isLocalDiffeomorphAt_val (J := manifoldModel (m + 2)) A a with hw
    have c₃ : ContinuousOn (tangentMap (manifoldModel (m + 2)) (manifoldModel (m + 2))
        (Λ ∘ w.localInverse)) ((fun ζ => ζ.proj) ⁻¹' w.localInverse.source) := by
      have s : ContMDiffOn (manifoldModel (m + 2)) (manifoldModel (m + 2)) ∞
          (Λ ∘ w.localInverse) w.localInverse.source :=
        (Λs.contMDiff).comp_contMDiffOn w.contMDiffOn_localInverse
      have t := s.continuousOn_tangentMapWithin (by simp) w.localInverse.open_source.uniqueMDiffOn
      refine t.congr fun η hη => ?_
      exact (tangentMapWithin_eq_tangentMap (w.localInverse.open_source.uniqueMDiffOn _ hη)
        ((s.contMDiffAt (w.localInverse.open_source.mem_nhds hη)).mdifferentiableAt hn)).symm
    have am : a.1 ∈ w.localInverse.source := w.localInverse_mem_source
    have σa : σ (Λ a) = a := (Λc a).localInverse_left_inv (Λc a).localInverse_mem_target
    set S' : Set (TangentBundle (cobordismModel (m + 1)) U) :=
      S ∩ (fun η => ((σ η.proj : A) : Z)) ⁻¹' w.localInverse.source with hS'
    have S'n : S' ∈ 𝓝 η₀ := by
      refine inter_mem (So.mem_nhds m₀) ?_
      have c : ContinuousAt (fun η : TangentBundle (cobordismModel (m + 1)) U =>
          ((σ η.proj : A) : Z)) η₀ := by
        have d : ContinuousAt σ η₀.proj :=
          ((Λc a).contMDiffOn_localInverse.contMDiffAt
            (σ.open_source.mem_nhds m₀)).continuousAt
        exact continuous_subtype_val.continuousAt.comp (d.comp pc.continuousAt)
      refine c.preimage_mem_nhds (w.localInverse.open_source.mem_nhds ?_)
      rw [← ha, σa]
      exact am
    have c : ContinuousOn (fun η => tangentMap (manifoldModel (m + 2)) (manifoldModel (m + 2))
        (Λ ∘ w.localInverse) (Θ (tangentMap (cobordismModel (m + 1)) (cobordismModel (m + 1))
          ((Subtype.val : A → Z) ∘ σ) η))) S' := by
      refine c₃.comp (hTc.comp_continuousOn (c₁.mono inter_subset_left)) fun η hη => ?_
      exact hη.2
    refine (c.continuousAt S'n).congr ?_
    filter_upwards [S'n] with η hη
    have h₁ : η.proj ∈ σ.source := hη.1
    have h₂ : ((σ η.proj : A) : Z) ∈ w.localInverse.source := hη.2
    have back : Λ (σ η.proj) = η.proj := (Λc a).localInverse_right_inv h₁
    have wb : w.localInverse ((σ η.proj : A) : Z) = σ η.proj := by
      refine Subtype.ext ?_
      exact w.localInverse_right_inv h₂
    set b : A := σ η.proj with hb
    have σd : MDifferentiableAt (cobordismModel (m + 1)) (cobordismModel (m + 1)) σ η.proj :=
      ((Λc a).contMDiffOn_localInverse.contMDiffAt (σ.open_source.mem_nhds h₁)).mdifferentiableAt hn
    set ξ₁ : Model m := mfderiv (cobordismModel (m + 1)) (cobordismModel (m + 1)) σ η.proj η.2
      with hξ₁
    have d₁ : (show Model m from mfderiv (cobordismModel (m + 1)) (cobordismModel (m + 1))
        ((Subtype.val : A → Z) ∘ σ) η.proj η.2) = ξ₁ := by
      have c := mfderiv_comp η.proj (contMDiff_subtype_val.mdifferentiableAt hn) σd
      exact (DFunLike.congr_fun c η.2).trans (mfderiv_opens_val (I := cobordismModel (m + 1)) b ξ₁)
    have d₂ : (show Model m from mfderiv (cobordismModel (m + 1)) (cobordismModel (m + 1)) Λ b ξ₁) =
        η.2 := by
      have c := mfderiv_comp η.proj (show MDifferentiableAt (cobordismModel (m + 1))
        (cobordismModel (m + 1)) Λ (σ η.proj) from (Λc _).mdifferentiableAt hn) σd
      have e : Λ ∘ σ =ᶠ[𝓝 η.proj] id := by
        filter_upwards [σ.open_source.mem_nhds h₁] with y hy
        exact (Λc a).localInverse_right_inv hy
      rw [e.mfderiv_eq, mfderiv_id] at c
      exact (DFunLike.congr_fun c η.2).symm
    set v₁ : Fin (m + 2) → ℝ := (T b.1).symm ξ₁ with hv₁
    have d₃ : (show Fin (m + 2) → ℝ from mfderiv (manifoldModel (m + 2)) (manifoldModel (m + 2))
        (Λ ∘ w.localInverse) b.1 v₁) =
        mfderiv (manifoldModel (m + 2)) (manifoldModel (m + 2)) Λ b v₁ := by
      have wd : MDifferentiableAt (manifoldModel (m + 2)) (manifoldModel (m + 2)) w.localInverse
          b.1 := (w.contMDiffOn_localInverse.contMDiffAt
        (w.localInverse.open_source.mem_nhds h₂)).mdifferentiableAt hn
      have c := mfderiv_comp b.1 (show MDifferentiableAt (manifoldModel (m + 2))
        (manifoldModel (m + 2)) Λ (w.localInverse b.1) from (Λs _).mdifferentiableAt hn) wd
      have wv : (show Fin (m + 2) → ℝ from mfderiv (manifoldModel (m + 2))
          (manifoldModel (m + 2)) w.localInverse b.1 v₁) = v₁ := by
        have c' := mfderiv_comp b.1 (contMDiff_subtype_val.mdifferentiableAt hn) wd
        have e : (Subtype.val : A → Z) ∘ w.localInverse =ᶠ[𝓝 b.1] id := by
          filter_upwards [w.localInverse.open_source.mem_nhds h₂] with y hy
          exact w.localInverse_right_inv hy
        rw [e.mfderiv_eq, mfderiv_id] at c'
        exact (mfderiv_opens_val (I := manifoldModel (m + 2)) (w.localInverse b.1) _).symm.trans
          (DFunLike.congr_fun c' v₁).symm
      refine (DFunLike.congr_fun c v₁).trans ?_
      have gen : ∀ q : A, q = b → (show Fin (m + 2) → ℝ from
          mfderiv (manifoldModel (m + 2)) (manifoldModel (m + 2)) Λ q v₁) =
          mfderiv (manifoldModel (m + 2)) (manifoldModel (m + 2)) Λ b v₁ := by
        rintro q rfl
        rfl
      exact (congrArg _ wv).trans (gen _ wb)
    have last : (T' η.proj).symm η.2 =
        mfderiv (manifoldModel (m + 2)) (manifoldModel (m + 2)) Λ b v₁ := by
      have k := key b v₁
      rw [hv₁, ContinuousLinearEquiv.apply_symm_apply] at k
      rw [← hv₁] at k
      have gen : ∀ x : U, Λ b = x → ∀ ζ : Model m, ζ = η.2 → (T' (Λ b)).symm ζ = (T' x).symm η.2 := by
        rintro x rfl ζ rfl
        rfl
      exact (gen _ back _ d₂).symm.trans k
    change tangentMap _ _ _ (Θ (tangentMap _ _ _ η)) = ⟨η.proj, (T' η.proj).symm η.2⟩
    have p₁ : (tangentMap (cobordismModel (m + 1)) (cobordismModel (m + 1))
        ((Subtype.val : A → Z) ∘ σ) η) = ⟨b.1, ξ₁⟩ :=
      TotalSpace.ext rfl (heq_of_eq d₁)
    rw [p₁]
    refine TotalSpace.ext ?_ (heq_of_eq ?_)
    · change Λ (w.localInverse b.1) = η.proj
      rw [wb]
      exact back
    · exact d₃.trans last.symm
  · set O : Set (TangentBundle (cobordismModel (m + 1)) U) :=
      (fun η => η.proj) ⁻¹' ((fun c => Λ ⟨κ c, hκA c⟩) '' K)ᶜ with hO
    have Oo : IsOpen O := Kimg.isOpen_compl.preimage pc
    have m₀ : η₀ ∈ O := fun ⟨c, _, e⟩ => h₀ ⟨_, e⟩
    have s : ContMDiffOn (cobordismModel (m + 1)) (manifoldModel (m + 2)) ∞ (id : U → U)
        ((fun c => Λ ⟨κ c, hκA c⟩) '' K)ᶜ := by
      intro x hx
      have no : ∀ n, κs (originD n) ≠ x := fun n e => hx ⟨originC n, by
        have h : (originC n : (N × unitInterval) × unitInterval) ∈ K := by
          change ((0 : unitInterval) : ℝ) ^ 2 + ((0 : unitInterval) : ℝ) ^ 2 ≤ 1 / 16
          norm_num
        exact h, (κo n).symm.trans e⟩
      have h := hl x no
      have e : ∀ᶠ y in 𝓝 x, h.localInverse y = y := by
        filter_upwards [h.localInverse.open_source.mem_nhds h.localInverse_mem_source] with y hy
        exact h.localInverse_right_inv hy
      exact (isLocalDiffeomorphAt_congr' h.localInverse_isLocalDiffeomorphAt
        e).contMDiffAt.contMDiffWithinAt
    have t := s.continuousOn_tangentMapWithin (by simp) Kimg.isOpen_compl.uniqueMDiffOn
    refine (t.continuousAt (Oo.mem_nhds m₀)).congr ?_
    filter_upwards [Oo.mem_nhds m₀] with η hη
    rw [tangentMapWithin_eq_tangentMap (Kimg.isOpen_compl.uniqueMDiffOn _ hη)
      ((s.contMDiffAt (Kimg.isOpen_compl.mem_nhds hη)).mdifferentiableAt hn)]
    exact TotalSpace.ext rfl (heq_of_eq (off η.proj hη η.2))

end Novikov.WallSurgery.Realization
