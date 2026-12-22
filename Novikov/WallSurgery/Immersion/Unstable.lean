module

public import Novikov.WallSurgery.Immersion.HirschDisc
public import Novikov.WallSurgery.Immersion.Tube

@[expose] public section

noncomputable section

open Set Function Metric Topology Module Bundle Novikov.WallSurgery.Smale
open Novikov.SmoothCobordism
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery

section Family

variable {q p q' p' n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
  {Z : Type*} [TopologicalSpace Z]

theorem IsImmersionFamilyOn.comp [IsManifold (closedModel n) ∞ M]
    {G : Z → EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p) → M}
    {W : Set (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p))}
    (hG : IsImmersionFamilyOn n G W) (hW : IsOpen W)
    {φ : EuclideanSpace ℝ (Fin q') × EuclideanSpace ℝ (Fin p') →
      EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)}
    {A : Set (EuclideanSpace ℝ (Fin q') × EuclideanSpace ℝ (Fin p'))} (hA : IsOpen A)
    (hφ : ∀ x ∈ A, ContDiffAt ℝ ∞ φ x) (hi : ∀ x ∈ A, Injective (fderiv ℝ φ x))
    (hm : MapsTo φ A W) : IsImmersionFamilyOn n (fun z => G z ∘ φ) A := by
  have hd : ∀ x ∈ A, MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin q') × EuclideanSpace ℝ (Fin p'))
      𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)) φ x := fun x hx =>
    (hφ x hx).contMDiffAt.mdifferentiableAt (n := ∞) (by simp)
  refine ⟨fun z => ⟨fun x hx => ?_, fun x hx => ?_⟩, fun t₀ x₀ hx₀ => ?_⟩
  · exact (((hG.isImmersionOn z).contMDiffOn.contMDiffAt (hW.mem_nhds (hm hx))).comp x
      (hφ x hx).contMDiffAt).contMDiffWithinAt
  · have h1 := ((hG.isImmersionOn z).contMDiffOn.contMDiffAt
      (hW.mem_nhds (hm hx))).mdifferentiableAt (by simp)
    rw [mfderiv_comp x h1 (hd x hx)]
    refine ((hG.isImmersionOn z).injective_mfderiv _ (hm hx)).comp ?_
    rw [mfderiv_eq_fderiv]
    exact hi x hx
  · obtain ⟨y, J, O, hJ, ht, hO, hx, hsrc, hfam⟩ := hG.smooth t₀ (φ x₀) (hm hx₀)
    have hc : ContinuousOn φ A := fun x hx => (hφ x hx).continuousAt.continuousWithinAt
    refine ⟨y, J, A ∩ φ ⁻¹' O, hJ, ht, hc.isOpen_inter_preimage hA hO, ⟨hx₀, hx⟩,
      fun t ht x hx => hsrc t ht _ hx.2, ?_⟩
    exact hfam.comp (f := fun _ => φ) (SmoothFamily.of_contDiffAt fun x hx => hφ x hx.1)
      fun _ x hx => hx.2

end Family

section Handle

variable {d m n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]

local notation "𝕍" => HandleSphere (d + 1) × EuclideanSpace ℝ (Fin (m + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (m + 1))
local notation "𝕀" => tubeModel (d + 1) m

def capStrip : Set 𝔽 := {w | ‖w.2‖ < 1 / 4}

theorem isOpen_capStrip : IsOpen (capStrip (d := d) (m := m)) :=
  isOpen_lt (continuous_norm.comp continuous_snd) continuous_const

theorem capTransition_mem_window {x : 𝔽} (hx : x ∈ capStrip) (h : 5 / 6 ≤ ‖x.1‖) :
    x.1 ≠ 0 ∧ capTransition x ∈ capWindow (1 / 4) := by
  have h0 : 0 < ‖x.1‖ := lt_of_lt_of_le (by norm_num) h
  refine ⟨norm_pos_iff.1 h0, ?_, hx⟩
  rw [norm_capTransition_fst, inv_lt_comm₀ h0 (by norm_num)]
  exact lt_of_lt_of_le (by norm_num) h

theorem one_sub_lt_norm_of_mem_capOverlap {ε : ℝ} (hε : 0 ≤ ε) {x : 𝔽} (hx : x ∈ capOverlap ε) :
    1 - ε < ‖x.1‖ := by
  have h0 : 0 < ‖x.1‖ := norm_pos_iff.2 hx.1
  have h1 := hx.2.2.1
  rw [norm_capTransition_fst, inv_lt_comm₀ h0 (by linarith)] at h1
  refine lt_of_le_of_lt ?_ h1
  rw [inv_eq_one_div, le_div_iff₀ (by linarith)]
  nlinarith [sq_nonneg ε]

def capCutoff (r : ℝ) : I := projIcc 0 1 zero_le_one (21 - 24 * r)

def capMix {X : Type*} (F : 𝔽 × 𝔽 → X) (Λ : I → 𝔽 × 𝔽 → X) (κ : I) (w : 𝔽 × 𝔽) : X :=
  if ‖w.1.1‖ ≤ 5 / 6 then F w else Λ (max (capCutoff ‖w.1.1‖) κ) (transT w)

theorem capMix_const {X : Type*} {F : 𝔽 × 𝔽 → X} {Λ : I → 𝔽 × 𝔽 → X} {κ : I} {w : 𝔽 × 𝔽}
    (h : 5 / 6 ≤ ‖w.1.1‖ → ∀ s, Λ s (transT w) = F w) : capMix F Λ κ w = F w := by
  by_cases hw : ‖w.1.1‖ ≤ 5 / 6
  · exact ite_eq_left hw
  rw [capMix, ite_eq_right hw, h (not_le.1 hw).le]

theorem capMix_one {X : Type*} {F : 𝔽 × 𝔽 → X} {Λ : I → 𝔽 × 𝔽 → X} {w : 𝔽 × 𝔽}
    (h : 5 / 6 ≤ ‖w.1.1‖ → Λ 1 (transT w) = F w) : capMix F Λ 1 w = F w := by
  by_cases hw : ‖w.1.1‖ ≤ 5 / 6
  · exact ite_eq_left hw
  have h1 : max (capCutoff ‖w.1.1‖) 1 = 1 := max_eq_right (capCutoff ‖w.1.1‖).2.2
  rw [capMix, ite_eq_right hw, h1, h (not_le.1 hw).le]

theorem capMix_far {X : Type*} {F : 𝔽 × 𝔽 → X} {Λ : I → 𝔽 × 𝔽 → X} {κ : I} {w : 𝔽 × 𝔽}
    (h : 7 / 8 ≤ ‖w.1.1‖) : capMix F Λ κ w = Λ κ (transT w) := by
  have h1 : capCutoff ‖w.1.1‖ = 0 := projIcc_of_le_left _ (by linarith)
  have h2 : max (0 : I) κ = κ := max_eq_right κ.2.1
  rw [capMix, ite_eq_right (not_le.2 (lt_of_lt_of_le (by norm_num) h)), h1, h2]

theorem continuousOn_transT :
    ContinuousOn (transT (d := d) (m := m)) {w : 𝔽 × 𝔽 | w.1.1 ≠ 0} := by
  have ho : IsOpen {x : 𝔽 | x.1 ≠ 0} := isOpen_ne.preimage continuous_fst
  have h : ContDiffOn ℝ ∞ (capTransition (d := d) (m := m)) {x : 𝔽 | x.1 ≠ 0} := fun x hx =>
    (contDiffAt_capTransition hx).contDiffWithinAt
  have h1 : ContinuousOn (fun w : 𝔽 × 𝔽 => capTransition w.1) {w : 𝔽 × 𝔽 | w.1.1 ≠ 0} :=
    h.continuousOn.comp continuousOn_fst fun w hw => hw
  have h2 : ContinuousOn (fun w : 𝔽 × 𝔽 => fderiv ℝ capTransition w.1)
      {w : 𝔽 × 𝔽 | w.1.1 ≠ 0} :=
    (h.continuousOn_fderiv_of_isOpen ho (by simp)).comp continuousOn_fst fun w hw => hw
  exact h1.prodMk (h2.clm_apply continuousOn_snd)

theorem continuousOn_capMix {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {F : Z → 𝔽 × 𝔽 → X} {Λ : Z → I → 𝔽 × 𝔽 → X} {κ : Z → I} {T : Set Z}
    (hF : ContinuousOn (fun w : Z × (𝔽 × 𝔽) => F w.1 w.2) (T ×ˢ (capStrip ×ˢ univ)))
    (hΛ : ContinuousOn (fun w : (Z × I) × (𝔽 × 𝔽) => Λ w.1.1 w.1.2 w.2)
      ((T ×ˢ univ) ×ˢ (capWindow (1 / 4) ×ˢ univ)))
    (hκ : Continuous κ)
    (h : ∀ z ∈ T, ∀ w : 𝔽 × 𝔽, w.1 ∈ capStrip → 5 / 6 ≤ ‖w.1.1‖ → Λ z 1 (transT w) = F z w) :
    ContinuousOn (fun w : Z × (𝔽 × 𝔽) => capMix (F w.1) (Λ w.1) (κ w.1) w.2)
      (T ×ˢ (capStrip ×ˢ univ)) := by
  have hr : Continuous fun w : Z × (𝔽 × 𝔽) => ‖w.2.1.1‖ :=
    continuous_norm.comp (continuous_fst.comp (continuous_fst.comp continuous_snd))
  refine ContinuousOn.if (fun w hw => ?_) (hF.mono inter_subset_left) ?_
  · have h5 : ‖w.2.1.1‖ = 5 / 6 := frontier_le_subset_eq hr continuous_const hw.2
    have h6 : capCutoff ‖w.2.1.1‖ = 1 := projIcc_of_right_le _ (by rw [h5]; norm_num)
    have h7 : max (1 : I) (κ w.1) = 1 := max_eq_left (κ w.1).2.2
    rw [h6, h7, h w.1 hw.1.1 w.2 hw.1.2.1 h5.ge]
  have hc : closure {w : Z × (𝔽 × 𝔽) | ¬‖w.2.1.1‖ ≤ 5 / 6} ⊆ {w | 5 / 6 ≤ ‖w.2.1.1‖} :=
    closure_minimal (fun w hw => (not_le.1 hw).le) (isClosed_le continuous_const hr)
  have h1 : ContinuousOn (fun w : Z × (𝔽 × 𝔽) => transT w.2)
      ((T ×ˢ (capStrip ×ˢ univ)) ∩ {w | 5 / 6 ≤ ‖w.2.1.1‖}) :=
    continuousOn_transT.comp continuousOn_snd fun w hw =>
      (capTransition_mem_window hw.1.2.1 hw.2).1
  have h2 : Continuous fun w : Z × (𝔽 × 𝔽) => (w.1, max (capCutoff ‖w.2.1.1‖) (κ w.1)) :=
    continuous_fst.prodMk ((continuous_projIcc.comp
      (continuous_const.sub (continuous_const.mul hr))).max (hκ.comp continuous_fst))
  refine ContinuousOn.mono ?_ (inter_subset_inter_right _ hc)
  exact hΛ.comp (h2.continuousOn.prodMk h1) fun w hw =>
    ⟨⟨hw.1.1, mem_univ _⟩, (capTransition_mem_window hw.1.2.1 hw.2).2, mem_univ _⟩

theorem isMonoAt_capMix {F : 𝔽 × 𝔽 → TangentBundle (closedModel n) M}
    {Λ : I → 𝔽 × 𝔽 → TangentBundle (closedModel n) M} {κ : I} {x : 𝔽} (hx : x ∈ capStrip)
    (hF : IsMonoAt fun v => F (x, v))
    (hΛ : ∀ s, ∀ y ∈ capWindow (d := d) (m := m) (1 / 4), IsMonoAt fun v => Λ s (y, v)) :
    IsMonoAt fun v => capMix F Λ κ (x, v) := by
  by_cases hw : ‖x.1‖ ≤ 5 / 6
  · have h1 : (fun v => capMix F Λ κ (x, v)) = fun v => F (x, v) :=
      funext fun v => ite_eq_left hw
    rw [h1]
    exact hF
  have h1 : (fun v => capMix F Λ κ (x, v)) =
      fun v => Λ (max (capCutoff ‖x.1‖) κ) (capTransition x, fderiv ℝ capTransition x v) :=
    funext fun v => ite_eq_right hw
  rw [h1]
  obtain ⟨h2, h3⟩ := capTransition_mem_window hx (not_le.1 hw).le
  exact (hΛ _ _ h3).comp (fderiv ℝ capTransition x).toLinearMap (injective_fderiv_capTransition h2)

theorem isMonoAt_bundleMonomorphism [IsManifold (closedModel n) ∞ M]
    (Φ : BundleMonomorphism 𝕀 (closedModel n) 𝕍 M 0) (x : 𝕍) :
    IsMonoAt fun X : 𝔽 => (Φ.toFun (⟨x, X⟩, 0)).1 := by
  obtain ⟨L, hL, h⟩ := Φ.linear x
  refine ⟨Φ.base x, LinearMap.fst ℝ _ _ ∘ₗ L ∘ₗ LinearMap.inl ℝ _ _, fun X Y hXY => ?_,
    fun X => ?_⟩
  · have h1 : L (X, 0) = L (Y, 0) := Prod.ext hXY (Subsingleton.elim _ _)
    exact congrArg Prod.fst (hL h1)
  · exact congrArg Prod.fst (h X 0)

theorem isMonoAt_handleChartT {G : TangentBundle 𝕀 𝕍 → TangentBundle (closedModel n) M}
    (u : ℝˣ) (b : Bool) {x : 𝔽} (h : IsMonoAt fun X : 𝔽 => G ⟨handleChart u b x, X⟩) :
    IsMonoAt fun v => G (handleChartT u b (x, v)) :=
  h.comp ((mfderiv 𝓘(ℝ, 𝔽) 𝕀 (capPar b) (handleScale u b x)).toLinearMap ∘ₗ
    (handleScale (d := d) (m := m) u b).toLinearEquiv.toLinearMap)
    ((injective_mfderiv_capPar b _).comp (handleScale u b).injective)

theorem isMonoAt_capShrinkT {G : TangentBundle 𝕀 𝕍 → TangentBundle (closedModel n) M} {r τ : ℝ}
    (hr : 0 < r) (hτ : τ ∈ I) {x : 𝕍} (h : IsMonoAt fun X : 𝔽 => G ⟨capShrink r τ x, X⟩) :
    IsMonoAt fun X : 𝔽 => G (capShrinkT r τ ⟨x, X⟩) := by
  obtain ⟨D, -, hD⟩ := hasFDerivAt_capRadial r τ x.2
  have hDi : Injective D := fun a b hab =>
    injective_capRadialDeriv hr hτ x.2 ((hD a).symm.trans (hab.trans (hD b)))
  have h1 := h.comp ((LinearMap.id : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _).prodMap D.toLinearMap)
    (Prod.map_injective.2 ⟨injective_id, hDi⟩)
  have h2 : (fun X : 𝔽 => G (capShrinkT r τ ⟨x, X⟩)) =
      fun X : 𝔽 => G ⟨capShrink r τ x, (X.1, D X.2)⟩ :=
    funext fun X => by
      rw [hD]
      rfl
  rw [h2]
  exact h1

theorem tangentMap_comp_capPar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : 𝕍 → M} (hg : ContMDiff 𝕀 (closedModel n) ∞ g) (L : E ≃L[ℝ] 𝔽) (b : Bool) (x v : E) :
    tangentMap 𝓘(ℝ, E) (closedModel n) (g ∘ capPar b ∘ L) ⟨x, v⟩ =
      tangentMap 𝕀 (closedModel n) g (capParT b (L x, L v)) := by
  have hL : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, 𝔽) L x := L.differentiableAt.mdifferentiableAt
  have hc : MDifferentiableAt 𝓘(ℝ, E) 𝕀 (capPar b ∘ L) x :=
    (mdifferentiableAt_capPar b (L x)).comp x hL
  have h1 := tangentMap_comp_at (I'' := closedModel n) (⟨x, v⟩ : TangentBundle 𝓘(ℝ, E) E)
    ((hg _).mdifferentiableAt (by simp)) hc
  have h2 := tangentMap_comp_at (I'' := 𝕀) (⟨x, v⟩ : TangentBundle 𝓘(ℝ, E) E)
    (mdifferentiableAt_capPar b (L x)) hL
  rw [h2, tangentMap_continuousLinearEquiv] at h1
  exact h1

theorem contMDiffOn_handleGlue {u : ℝˣ} (hu : 0 < (u : ℝ)) {a c : 𝔽 → M} {ε : ℝ} (hε : 0 < ε)
    (ha : ContMDiffOn 𝓘(ℝ, 𝔽) (closedModel n) ∞ a (capWindow ε))
    (hc : ContMDiffOn 𝓘(ℝ, 𝔽) (closedModel n) ∞ c (capWindow ε))
    (h : ∀ x ∈ capOverlap ε, c x = a (capTransition x)) :
    ContMDiffOn 𝕀 (closedModel n) ∞ (handleGlue u a c) (capTube ((u : ℝ) * ε)) := by
  have key : ∀ (b : Bool) (e : 𝔽 → M), ContMDiffOn 𝓘(ℝ, 𝔽) (closedModel n) ∞ e (capWindow ε) →
      ∀ p ∈ handleRegion u ε b,
        (∀ p' ∈ handleRegion u ε b, handleGlue u a c p' = e (handleCoord u b p')) →
        ContMDiffAt 𝕀 (closedModel n) ∞ (handleGlue u a c) p := by
    intro b e he p hp heq
    have h1 := (he.contMDiffAt ((isOpen_capWindow ε).mem_nhds hp.2)).comp p
      ((contMDiffOn_handleCoord u b).contMDiffAt ((isOpen_capDomain b).mem_nhds hp.1))
    exact h1.congr_of_eventuallyEq
      (Filter.eventually_of_mem ((isOpen_handleRegion u ε b).mem_nhds hp) heq)
  intro p hp
  refine ContMDiffAt.contMDiffWithinAt ?_
  rcases handleRegion_cover hu hε hp with hl | hh
  · exact key false a ha p hl fun p' hp' => handleGlue_of_low h hp'
  · exact key true c hc p hh fun p' hp' => handleGlue_of_high h hp'

theorem derivativeField_comp_transition {a : 𝔽 → M} {w : 𝔽 × 𝔽} (hw : w.1.1 ≠ 0)
    (ha : MDifferentiableAt 𝓘(ℝ, 𝔽) (closedModel n) a (capTransition w.1)) :
    derivativeField (n := n) (a ∘ capTransition) w = derivativeField a (transT w) := by
  have h := tangentMap_comp_at (I'' := closedModel n) (⟨w.1, w.2⟩ : TangentBundle 𝓘(ℝ, 𝔽) 𝔽) ha
    (mdifferentiableAt_capTransition hw)
  rw [tangentMap_capTransition] at h
  exact h

theorem injective_mfderiv_of_isMonoAt {g : 𝕍 → M} {x : 𝕍}
    (h : IsMonoAt fun X : 𝔽 => tangentMap 𝕀 (closedModel n) g ⟨x, X⟩) :
    Injective (mfderiv 𝕀 (closedModel n) g x) := by
  obtain ⟨y, L, hL, h⟩ := h
  intro X Y hXY
  have h2 : tangentMap 𝕀 (closedModel n) g ⟨x, X⟩ = tangentMap 𝕀 (closedModel n) g ⟨x, Y⟩ :=
    Bundle.TotalSpace.ext rfl (heq_of_eq hXY)
  exact hL (eq_of_heq (Bundle.TotalSpace.mk.inj ((h X).symm.trans (h2.trans (h Y)))).2)

theorem isImmersionOn_comp_capPar {q p : ℕ} {g : 𝕍 → M}
    (hg : IsSmoothImmersion 𝕀 (closedModel n) g) (b : Bool)
    (L : (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)) ≃L[ℝ] 𝔽)
    (U : Set (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p))) :
    IsImmersionOn n (g ∘ capPar b ∘ L) U := by
  have hL : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)) 𝓘(ℝ, 𝔽) ∞ L :=
    L.contDiff.contMDiff
  have hc := (contMDiff_capPar (d := d) (m := m) b).comp hL
  refine ⟨(hg.contMDiff.comp hc).contMDiffOn, fun x _ => ?_⟩
  have h1 := mfderiv_comp x ((hg.contMDiff (capPar b (L x))).mdifferentiableAt (by simp))
    ((hc x).mdifferentiableAt (by simp))
  have h2 := mfderiv_comp x (mdifferentiableAt_capPar (d := d) (m := m) b (L x))
    (L.differentiableAt.mdifferentiableAt)
  have h3 : Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)) 𝓘(ℝ, 𝔽)
      L x) := by
    rw [mfderiv_eq_fderiv, L.fderiv]
    exact L.injective
  have h4 : Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)) 𝕀
      (capPar b ∘ L) x) := by
    rw [h2]
    exact (injective_mfderiv_capPar b (L x)).comp h3
  change Injective (mfderiv _ _ (g ∘ (capPar b ∘ L)) x)
  rw [h1]
  exact (hg.injective_mfderiv _).comp h4

theorem derivativeField_overlap {a c : 𝔽 → M} {ε : ℝ}
    (ha : ContMDiffOn 𝓘(ℝ, 𝔽) (closedModel n) ∞ a (capWindow ε))
    (h : ∀ x ∈ capOverlap ε, c x = a (capTransition x)) {w : 𝔽 × 𝔽} (hw : w.1 ∈ capOverlap ε) :
    derivativeField (n := n) c w = derivativeField a (transT w) := by
  have h1 : c =ᶠ[𝓝 w.1] (a ∘ capTransition) :=
    Filter.eventually_of_mem ((isOpen_capOverlap ε).mem_nhds hw) h
  exact (tangentMap_congr_of_eventuallyEq
    (p := (⟨w.1, w.2⟩ : TangentBundle 𝓘(ℝ, 𝔽) 𝔽)) h1).trans (derivativeField_comp_transition hw.1
      ((ha.contMDiffAt ((isOpen_capWindow ε).mem_nhds hw.2.2)).mdifferentiableAt (by simp)))

theorem tangentMap_handleGlue {u : ℝˣ} (hu : 0 < (u : ℝ)) {a c : 𝔽 → M} {ε : ℝ} (hε : 0 < ε)
    (ha : ContMDiffOn 𝓘(ℝ, 𝔽) (closedModel n) ∞ a (capWindow ε))
    (hc : ContMDiffOn 𝓘(ℝ, 𝔽) (closedModel n) ∞ c (capWindow ε))
    (h : ∀ x ∈ capOverlap ε, c x = a (capTransition x)) {p : TangentBundle 𝕀 𝕍}
    (hp : p.proj ∈ capTube ((u : ℝ) * ε)) :
    tangentMap 𝕀 (closedModel n) (handleGlue u a c) p =
      handleGlueT u (derivativeField a) (derivativeField c) p := by
  have hd : ∀ w : 𝔽 × 𝔽, w.1 ∈ capOverlap ε →
      derivativeField (n := n) c w = derivativeField a (transT w) := fun w hw =>
    derivativeField_overlap ha h hw
  have key : ∀ (b : Bool) (e : 𝔽 → M), ContMDiffOn 𝓘(ℝ, 𝔽) (closedModel n) ∞ e (capWindow ε) →
      p.proj ∈ handleRegion u ε b →
      (∀ p' ∈ handleRegion u ε b, handleGlue u a c p' = e (handleCoord u b p')) →
      tangentMap 𝕀 (closedModel n) (handleGlue u a c) p =
        derivativeField e (handleCoordT u b p) := by
    intro b e he hb heq
    have h1 : handleGlue u a c =ᶠ[𝓝 p.proj] (e ∘ handleCoord u b) :=
      Filter.eventually_of_mem ((isOpen_handleRegion u ε b).mem_nhds hb) heq
    have h2 := tangentMap_comp_at (I'' := closedModel n) p
      ((he.contMDiffAt ((isOpen_capWindow ε).mem_nhds hb.2)).mdifferentiableAt (by simp))
      (mdifferentiableAt_handleCoord u hb.1)
    rw [tangentMap_handleCoord u hb.1] at h2
    exact (tangentMap_congr_of_eventuallyEq h1).trans h2
  rcases handleRegion_cover hu hε hp with hl | hh
  · rw [handleGlueT_of_low hd hl]
    exact key false a ha hl fun p' hp' => handleGlue_of_low h hp'
  · rw [handleGlueT_of_high hd hh]
    exact key true c hc hh fun p' hp' => handleGlue_of_high h hp'

variable [IsManifold (closedModel n) ∞ M]

def monoOfTangent (Θ : TangentBundle 𝕀 𝕍 → TangentBundle (closedModel n) M) (hc : Continuous Θ)
    (hm : IsMonoOn univ Θ) : BundleMonomorphism 𝕀 (closedModel n) 𝕍 M 0 where
  base x := (Θ ⟨x, (0 : 𝔽)⟩).proj
  toFun p := (Θ p.1, p.2)
  continuous_toFun := (hc.comp continuous_fst).prodMk continuous_snd
  linear x := by
    obtain ⟨y, L, hL, h⟩ := hm x (mem_univ _)
    have hy : (Θ ⟨x, (0 : 𝔽)⟩).proj = y := congrArg TotalSpace.proj (h 0)
    refine ⟨L.prodMap LinearMap.id, Prod.map_injective.2 ⟨hL, injective_id⟩, fun X w => ?_⟩
    change (Θ ⟨x, X⟩, w) = (⟨(Θ ⟨x, (0 : 𝔽)⟩).proj, L X⟩, w)
    rw [hy]
    exact congrArg (fun z => (z, w)) (h X)

theorem exists_regularHomotopy_of_tube {r : ℝ} (hr : 0 < r) {g₀ g₁ : 𝕍 → M}
    (h₀ : IsSmoothImmersion 𝕀 (closedModel n) g₀) (h₁ : IsSmoothImmersion 𝕀 (closedModel n) g₁)
    (K : I → BundleMonomorphism 𝕀 (closedModel n) 𝕍 M 0)
    (hK : Continuous fun w : I × (TangentBundle 𝕀 𝕍 × (Fin 0 → ℝ)) => (K w.1).toFun w.2)
    (h0 : K 0 = h₀.differential) (h1 : K 1 = h₁.differential) {H : I → 𝕍 → M}
    (hH : ∀ t, ContMDiffOn 𝕀 (closedModel n) ∞ (H t) (capTube r))
    {Θ : I × I → TangentBundle 𝕀 𝕍 → TangentBundle (closedModel n) M}
    (hΘ : ContinuousOn (fun w : (I × I) × TangentBundle 𝕀 𝕍 => Θ w.1 w.2)
      (univ ×ˢ (TotalSpace.proj ⁻¹' capTube r)))
    (hm : ∀ z, IsMonoOn (capTube r) (Θ z))
    (hd : ∀ t, EqOn (Θ (0, t)) (tangentMap 𝕀 (closedModel n) (H t))
      (TotalSpace.proj ⁻¹' capTube r))
    (hk : ∀ t, EqOn (Θ (1, t)) (fun p => ((K t).toFun (p, 0)).1) (TotalSpace.proj ⁻¹' capTube r))
    (he0 : ∀ s, EqOn (Θ (s, 0)) (tangentMap 𝕀 (closedModel n) g₀)
      (TotalSpace.proj ⁻¹' capTube r))
    (he1 : ∀ s, EqOn (Θ (s, 1)) (tangentMap 𝕀 (closedModel n) g₁)
      (TotalSpace.proj ⁻¹' capTube r)) :
    ∃ G : I → 𝕍 → M, ∃ hG : ∀ t, IsSmoothImmersion 𝕀 (closedModel n) (G t),
      Continuous (fun w : I × TangentBundle 𝕀 𝕍 => tangentMap 𝕀 (closedModel n) (G w.1) w.2) ∧
      G 0 = g₀ ∧ G 1 = g₁ ∧
      ∃ Λ : I × I → BundleMonomorphism 𝕀 (closedModel n) 𝕍 M 0,
        Continuous (fun w : (I × I) × (TangentBundle 𝕀 𝕍 × (Fin 0 → ℝ)) => (Λ w.1).toFun w.2) ∧
        (∀ t, Λ (0, t) = (hG t).differential) ∧ (∀ t, Λ (1, t) = K t) ∧
        (∀ s, Λ (s, 0) = h₀.differential) ∧ ∀ s, Λ (s, 1) = h₁.differential := by
  set PK : I → TangentBundle 𝕀 𝕍 → TangentBundle (closedModel n) M :=
    fun t p => ((K t).toFun (p, 0)).1 with hPK
  have hPKc : Continuous fun w : I × TangentBundle 𝕀 𝕍 => PK w.1 w.2 :=
    continuous_fst.comp (hK.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
  have hPK0 : PK 0 = tangentMap 𝕀 (closedModel n) g₀ := by
    funext p
    change ((K 0).toFun (p, 0)).1 = _
    rw [h0]
    rfl
  have hPK1 : PK 1 = tangentMap 𝕀 (closedModel n) g₁ := by
    funext p
    change ((K 1).toFun (p, 0)).1 = _
    rw [h1]
    rfl
  set α : I → ℝ := fun t => min 1 (min (3 * (t : ℝ)) (3 - 3 * (t : ℝ))) with hα
  have hαI : ∀ t, α t ∈ I := fun t =>
    ⟨le_min zero_le_one (le_min (by linarith [t.2.1]) (by linarith [t.2.2])), min_le_left _ _⟩
  have hαl : ∀ t : I, (t : ℝ) ≤ 1 / 3 → α t = 3 * t := fun t ht => by
    change min 1 (min (3 * (t : ℝ)) (3 - 3 * (t : ℝ))) = _
    rw [min_eq_left (show 3 * (t : ℝ) ≤ 3 - 3 * t by linarith),
      min_eq_right (show 3 * (t : ℝ) ≤ 1 by linarith)]
  have hαm : ∀ t : I, 1 / 3 ≤ (t : ℝ) → (t : ℝ) ≤ 2 / 3 → α t = 1 := fun t ht ht' =>
    min_eq_left (le_min (by linarith) (by linarith))
  set ρ : I → I := fun t => projIcc 0 1 zero_le_one (3 * (t : ℝ) - 1) with hρ
  have hρl : ∀ t : I, (t : ℝ) ≤ 1 / 3 → ρ t = 0 := fun t ht =>
    projIcc_of_le_left _ (by linarith)
  have hρr : ∀ t : I, 2 / 3 ≤ (t : ℝ) → ρ t = 1 := fun t ht =>
    projIcc_of_right_le _ (by linarith)
  have htv : Continuous fun t : I => (t : ℝ) := continuous_subtype_val
  have hαc : Continuous α :=
    continuous_const.min ((continuous_const.mul htv).min
      (continuous_const.sub (continuous_const.mul htv)))
  have hρc : Continuous ρ :=
    continuous_projIcc.comp ((continuous_const.mul htv).sub continuous_const)
  have hT1 : ∀ p : TangentBundle 𝕀 𝕍, (capShrinkT r 1 p).proj ∈ capTube r := fun p =>
    capShrink_one_mem hr p.proj
  have hsh : ∀ {Z : Type} [TopologicalSpace Z] (τ : Z → ℝ) (x : Z → TangentBundle 𝕀 𝕍),
      Continuous τ → Continuous x → Continuous fun z => capShrinkT r (τ z) (x z) :=
    fun τ x hτ hx => (continuous_capShrinkT r).comp (hτ.prodMk hx)
  set base : I → 𝕍 → M := fun t =>
    if (t : ℝ) ≤ 1 / 3 then g₀ else if (t : ℝ) ≤ 2 / 3 then H (ρ t) else g₁ with hbase
  set G : I → 𝕍 → M := fun t => base t ∘ capShrink r (α t) with hGd
  set D : I → I → TangentBundle 𝕀 𝕍 → TangentBundle (closedModel n) M := fun κ t p =>
    if (t : ℝ) ≤ 1 / 3 then PK 0 (capShrinkT r (α t) p)
    else if (t : ℝ) ≤ 2 / 3 then Θ (κ, ρ t) (capShrinkT r 1 p)
    else PK 1 (capShrinkT r (α t) p) with hDd
  set β : I → I → I := fun s t => projIcc 0 1 zero_le_one
    ((2 - 2 * (s : ℝ)) * (ρ t : ℝ) + (2 * (s : ℝ) - 1) * (t : ℝ)) with hβ
  set V : I × I → TangentBundle 𝕀 𝕍 → TangentBundle (closedModel n) M := fun z p =>
    if (z.1 : ℝ) ≤ 1 / 2 then D (projIcc 0 1 zero_le_one (2 * (z.1 : ℝ))) z.2 p
    else PK (β z.1 z.2) (capShrinkT r ((2 - 2 * (z.1 : ℝ)) * α z.2) p) with hVd
  have hDc : Continuous fun w : (I × I) × TangentBundle 𝕀 𝕍 => D w.1.1 w.1.2 w.2 := by
    have ht : Continuous fun w : (I × I) × TangentBundle 𝕀 𝕍 => (w.1.2 : ℝ) :=
      htv.comp (continuous_snd.comp continuous_fst)
    have ht2 : Continuous fun w : (I × I) × TangentBundle 𝕀 𝕍 => w.1.2 :=
      continuous_snd.comp continuous_fst
    have hs : Continuous fun w : (I × I) × TangentBundle 𝕀 𝕍 => capShrinkT r (α w.1.2) w.2 :=
      hsh _ _ (hαc.comp ht2) continuous_snd
    have hmid : Continuous fun w : (I × I) × TangentBundle 𝕀 𝕍 =>
        Θ (w.1.1, ρ w.1.2) (capShrinkT r 1 w.2) :=
      hΘ.comp_continuous (f := fun w : (I × I) × TangentBundle 𝕀 𝕍 =>
        ((w.1.1, ρ w.1.2), capShrinkT r 1 w.2))
        (((continuous_fst.comp continuous_fst).prodMk (hρc.comp ht2)).prodMk
          (hsh _ _ continuous_const continuous_snd)) fun w => ⟨mem_univ _, hT1 w.2⟩
    simp only [hDd]
    refine Continuous.if_le (hPKc.comp (continuous_const.prodMk hs))
      (Continuous.if_le hmid (hPKc.comp (continuous_const.prodMk hs)) ht continuous_const
        fun w hw => ?_) ht continuous_const fun w hw => ?_
    · rw [hρr _ hw.ge, hαm _ (by rw [hw]; norm_num) hw.le, he1 _ (hT1 w.2), hPK1]
    · have h23 : (w.1.2 : ℝ) ≤ 2 / 3 := by rw [hw]; norm_num
      rw [ite_eq_left h23, hρl _ hw.le, hαm _ hw.ge h23, he0 _ (hT1 w.2), hPK0]
  have hhalf : ∀ (t : I) (p : TangentBundle 𝕀 𝕍),
      D 1 t p = PK (ρ t) (capShrinkT r (α t) p) := by
    intro t p
    by_cases h3 : (t : ℝ) ≤ 1 / 3
    · rw [hρl t h3]
      change ite _ _ _ = _
      rw [ite_eq_left h3]
    have h3' := (not_le.1 h3).le
    by_cases h23 : (t : ℝ) ≤ 2 / 3
    · rw [hαm t h3' h23]
      change ite _ _ (ite _ _ _) = _
      rw [ite_eq_right h3, ite_eq_left h23]
      exact hk _ (hT1 p)
    · rw [hρr t (not_le.1 h23).le]
      change ite _ _ (ite _ _ _) = _
      rw [ite_eq_right h3, ite_eq_right h23]
  have hVc : Continuous fun w : (I × I) × TangentBundle 𝕀 𝕍 => V w.1 w.2 := by
    have hs : Continuous fun w : (I × I) × TangentBundle 𝕀 𝕍 => (w.1.1 : ℝ) :=
      htv.comp (continuous_fst.comp continuous_fst)
    have ht2 : Continuous fun w : (I × I) × TangentBundle 𝕀 𝕍 => w.1.2 :=
      continuous_snd.comp continuous_fst
    have h2s : Continuous fun w : (I × I) × TangentBundle 𝕀 𝕍 => 2 - 2 * (w.1.1 : ℝ) :=
      continuous_const.sub (continuous_const.mul hs)
    have hβc : Continuous fun w : (I × I) × TangentBundle 𝕀 𝕍 => β w.1.1 w.1.2 := by
      have h3 : Continuous fun w : (I × I) × TangentBundle 𝕀 𝕍 =>
          (2 - 2 * (w.1.1 : ℝ)) * (ρ w.1.2 : ℝ) + (2 * (w.1.1 : ℝ) - 1) * (w.1.2 : ℝ) :=
        (h2s.mul (htv.comp (hρc.comp ht2))).add
          (((continuous_const.mul hs).sub continuous_const).mul (htv.comp ht2))
      exact (continuous_projIcc (h := zero_le_one' ℝ)).comp h3
    have hτc : Continuous fun w : (I × I) × TangentBundle 𝕀 𝕍 =>
        (2 - 2 * (w.1.1 : ℝ)) * α w.1.2 := h2s.mul (hαc.comp ht2)
    simp only [hVd]
    refine Continuous.if_le (hDc.comp (f := fun w : (I × I) × TangentBundle 𝕀 𝕍 =>
        ((projIcc 0 1 zero_le_one (2 * (w.1.1 : ℝ)), w.1.2), w.2))
        (((continuous_projIcc.comp (continuous_const.mul hs)).prodMk ht2).prodMk continuous_snd))
      (hPKc.comp (hβc.prodMk (hsh _ _ hτc continuous_snd))) hs continuous_const fun w hw => ?_
    have e1 : (2 : ℝ) * w.1.1 = 1 := by rw [hw]; norm_num
    have e2 : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := projIcc_right _
    have e3 : (2 - 1) * (ρ w.1.2 : ℝ) + (1 - 1) * (w.1.2 : ℝ) = (ρ w.1.2 : ℝ) := by ring
    have e4 : (2 - 1) * α w.1.2 = α w.1.2 := by ring
    simp only [hβ, e1, e2, e3, e4, projIcc_val]
    exact hhalf _ _
  have hDm : ∀ κ t, IsMonoOn univ (D κ t) := by
    intro κ t x _
    have key : ∀ (e : I), IsMonoAt fun X : 𝔽 => PK e (capShrinkT r (α t) ⟨x, X⟩) := fun e =>
      isMonoAt_capShrinkT hr (hαI t) (isMonoAt_bundleMonomorphism (K e) _)
    by_cases h3 : (t : ℝ) ≤ 1 / 3
    · have h : (fun X : 𝔽 => D κ t ⟨x, X⟩) = fun X : 𝔽 => PK 0 (capShrinkT r (α t) ⟨x, X⟩) :=
        funext fun X => ite_eq_left h3
      rw [h]
      exact key 0
    by_cases h23 : (t : ℝ) ≤ 2 / 3
    · have h : (fun X : 𝔽 => D κ t ⟨x, X⟩) =
          fun X : 𝔽 => Θ (κ, ρ t) (capShrinkT r 1 ⟨x, X⟩) :=
        funext fun X => (ite_eq_right h3).trans (ite_eq_left h23)
      rw [h]
      exact isMonoAt_capShrinkT hr ⟨zero_le_one, le_rfl⟩
        (hm _ _ (capShrink_one_mem hr x))
    · have h : (fun X : 𝔽 => D κ t ⟨x, X⟩) = fun X : 𝔽 => PK 1 (capShrinkT r (α t) ⟨x, X⟩) :=
        funext fun X => (ite_eq_right h3).trans (ite_eq_right h23)
      rw [h]
      exact key 1
  have hVm : ∀ z, IsMonoOn univ (V z) := by
    intro z x hx
    by_cases hs : (z.1 : ℝ) ≤ 1 / 2
    · have h : (fun X : 𝔽 => V z ⟨x, X⟩) =
          fun X : 𝔽 => D (projIcc 0 1 zero_le_one (2 * (z.1 : ℝ))) z.2 ⟨x, X⟩ :=
        funext fun X => ite_eq_left hs
      rw [h]
      exact hDm _ _ x hx
    have h : (fun X : 𝔽 => V z ⟨x, X⟩) = fun X : 𝔽 =>
        PK (β z.1 z.2) (capShrinkT r ((2 - 2 * (z.1 : ℝ)) * α z.2) ⟨x, X⟩) :=
      funext fun X => ite_eq_right hs
    rw [h]
    have h2 : (2 - 2 * (z.1 : ℝ)) * α z.2 ∈ I := by
      have h3 : 0 ≤ 2 - 2 * (z.1 : ℝ) := by linarith [z.1.2.2]
      have h4 : 2 - 2 * (z.1 : ℝ) ≤ 1 := by linarith [not_le.1 hs]
      exact ⟨mul_nonneg h3 (hαI _).1, (mul_le_of_le_one_left (hαI _).1 h4).trans (hαI _).2⟩
    exact isMonoAt_capShrinkT hr h2 (isMonoAt_bundleMonomorphism (K _) _)
  have hGsm : ∀ t, ContMDiff 𝕀 (closedModel n) ∞ (G t) ∧
      ∀ p, tangentMap 𝕀 (closedModel n) (G t) p = D 0 t p := by
    intro t
    have key : ∀ (g : 𝕍 → M), ContMDiff 𝕀 (closedModel n) ∞ g → ∀ τ : ℝ,
        ContMDiff 𝕀 (closedModel n) ∞ (g ∘ capShrink r τ) ∧
        ∀ p, tangentMap 𝕀 (closedModel n) (g ∘ capShrink r τ) p =
          tangentMap 𝕀 (closedModel n) g (capShrinkT r τ p) := by
      intro g hg τ
      refine ⟨hg.comp (contMDiff_capShrink r τ), fun p => ?_⟩
      rw [tangentMap_comp_at p ((hg _).mdifferentiableAt (by simp))
        ((contMDiff_capShrink r τ _).mdifferentiableAt (by simp)), tangentMap_capShrink]
    by_cases h3 : (t : ℝ) ≤ 1 / 3
    · have h : G t = g₀ ∘ capShrink r (α t) := by
        change base t ∘ _ = _
        rw [show base t = g₀ from ite_eq_left h3]
      rw [h]
      refine ⟨(key g₀ h₀.contMDiff _).1, fun p => ?_⟩
      rw [(key g₀ h₀.contMDiff _).2, ← hPK0]
      exact (ite_eq_left h3).symm
    by_cases h23 : (t : ℝ) ≤ 2 / 3
    · have h : G t = H (ρ t) ∘ capShrink r 1 := by
        change base t ∘ capShrink r (α t) = _
        rw [show base t = H (ρ t) from (ite_eq_right h3).trans (ite_eq_left h23),
          hαm t (not_le.1 h3).le h23]
      have hat : ∀ x : 𝕍, ContMDiffAt 𝕀 (closedModel n) ∞ (H (ρ t)) (capShrink r 1 x) := fun x =>
        (hH _).contMDiffAt ((isOpen_capTube r).mem_nhds (capShrink_one_mem hr x))
      rw [h]
      refine ⟨fun x => (hat x).comp x (contMDiff_capShrink r 1 x), fun p => ?_⟩
      rw [tangentMap_comp_at p ((hat _).mdifferentiableAt (by simp))
        ((contMDiff_capShrink r 1 _).mdifferentiableAt (by simp)), tangentMap_capShrink,
        ← hd _ (hT1 p)]
      exact ((ite_eq_right h3).trans (ite_eq_left h23)).symm
    · have h : G t = g₁ ∘ capShrink r (α t) := by
        change base t ∘ _ = _
        rw [show base t = g₁ from (ite_eq_right h3).trans (ite_eq_right h23)]
      rw [h]
      refine ⟨(key g₁ h₁.contMDiff _).1, fun p => ?_⟩
      rw [(key g₁ h₁.contMDiff _).2, ← hPK1]
      exact ((ite_eq_right h3).trans (ite_eq_right h23)).symm
  have hV0 : ∀ t p, V (0, t) p = tangentMap 𝕀 (closedModel n) (G t) p := by
    intro t p
    have h : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
    have e : projIcc (0 : ℝ) 1 zero_le_one (2 * ((0 : I) : ℝ)) = 0 := by
      rw [Set.Icc.coe_zero, mul_zero]
      exact projIcc_left _
    rw [(hGsm t).2]
    change ite _ _ _ = _
    rw [ite_eq_left h, e]
  have hG : ∀ t, IsSmoothImmersion 𝕀 (closedModel n) (G t) := by
    refine fun t => ⟨(hGsm t).1, fun x => injective_mfderiv_of_isMonoAt ?_⟩
    have h : (fun X : 𝔽 => tangentMap 𝕀 (closedModel n) (G t) ⟨x, X⟩) =
        fun X : 𝔽 => V (0, t) ⟨x, X⟩ := funext fun X => (hV0 t _).symm
    rw [h]
    exact hVm (0, t) x (mem_univ _)
  have h00 : ((0 : I) : ℝ) ≤ 1 / 3 := by norm_num
  have h11 : ¬((1 : I) : ℝ) ≤ 1 / 3 := by norm_num
  have h12 : ¬((1 : I) : ℝ) ≤ 2 / 3 := by norm_num
  have hα0 : α 0 = 0 := by
    rw [hαl 0 h00, Set.Icc.coe_zero, mul_zero]
  have hα1 : α 1 = 0 := by
    change min 1 (min (3 * ((1 : I) : ℝ)) (3 - 3 * ((1 : I) : ℝ))) = 0
    norm_num
  have hcs : capShrink (d := d) (m := m) r 0 = id :=
    funext fun x => Prod.ext rfl (capRadial_zero r x.2)
  have hG0 : G 0 = g₀ := by
    change base 0 ∘ capShrink r (α 0) = g₀
    rw [show base 0 = g₀ from ite_eq_left h00, hα0, hcs, comp_id]
  have hG1 : G 1 = g₁ := by
    change base 1 ∘ capShrink r (α 1) = g₁
    rw [show base 1 = g₁ from (ite_eq_right h11).trans (ite_eq_right h12), hα1, hcs, comp_id]
  refine ⟨G, hG, ?_, hG0, hG1, fun z => monoOfTangent (V z)
    (hVc.comp (continuous_const.prodMk continuous_id)) (hVm z),
    (hVc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd), fun t => ?_, fun t => ?_, fun s => ?_, fun s => ?_⟩
  · refine (hVc.comp (f := fun w : I × TangentBundle 𝕀 𝕍 => (((0 : I), w.1), w.2))
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)).congr fun w => ?_
    exact hV0 _ _
  · refine BundleMonomorphism.ext_toFun fun p => ?_
    exact congrArg (fun z => (z, p.2)) (hV0 t p.1)
  · refine BundleMonomorphism.ext_toFun fun p => ?_
    have h : ¬((1 : I) : ℝ) ≤ 1 / 2 := by norm_num
    have eb : β 1 t = t := by
      change projIcc 0 1 zero_le_one _ = t
      rw [show (2 - 2 * ((1 : I) : ℝ)) * (ρ t : ℝ) + (2 * ((1 : I) : ℝ) - 1) * (t : ℝ) = t by
        rw [Set.Icc.coe_one]; ring, projIcc_val]
    have ea : (2 - 2 * ((1 : I) : ℝ)) * α t = 0 := by
      rw [Set.Icc.coe_one]; ring
    have hp : p.2 = 0 := Subsingleton.elim _ _
    have h2 : V (1, t) p.1 = PK t p.1 := by
      change ite _ _ _ = _
      rw [ite_eq_right h, eb, ea, capShrinkT_zero]
    refine Prod.ext ?_ (Subsingleton.elim _ _)
    change V (1, t) p.1 = ((K t).toFun p).1
    rw [h2]
    change ((K t).toFun (p.1, 0)).1 = _
    rw [← hp]
  · refine BundleMonomorphism.ext_toFun fun p => ?_
    refine congrArg (fun z => (z, p.2)) ?_
    rw [← hPK0]
    change ite _ _ _ = _
    split_ifs with hs
    · change ite _ _ _ = _
      rw [ite_eq_left h00, hα0, capShrinkT_zero]
    · have eb : β s 0 = 0 := by
        change projIcc 0 1 zero_le_one _ = 0
        rw [hρl 0 h00]
        simp
      rw [eb, hα0, mul_zero, capShrinkT_zero]
  · refine BundleMonomorphism.ext_toFun fun p => ?_
    refine congrArg (fun z => (z, p.2)) ?_
    rw [← hPK1]
    change ite _ _ _ = _
    split_ifs with hs
    · change ite _ _ (ite _ _ _) = _
      rw [ite_eq_right h11, ite_eq_right h12, hα1, capShrinkT_zero]
    · have eb : β s 1 = 1 := by
        change projIcc 0 1 zero_le_one _ = 1
        rw [hρr 1 (by norm_num)]
        have e : (2 - 2 * (s : ℝ)) * ((1 : I) : ℝ) + (2 * (s : ℝ) - 1) * ((1 : I) : ℝ) = 1 := by
          rw [Set.Icc.coe_one]; ring
        rw [e]
        exact projIcc_right _
      rw [eb, hα1, mul_zero, capShrinkT_zero]

end Handle

section Tube

variable {n q m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (Fin n → ℝ) M] [IsManifold (closedModel n) ∞ M]

omit [SecondCountableTopology M] in
theorem exists_immersion_tube_unstable (hqm : q + m = n) (hm : 0 < m)
    (Φ : BundleMonomorphism (tubeModel q m) (closedModel n)
      (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) M 0) :
    ∃ (g : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → M)
      (hg : IsSmoothImmersion (tubeModel q m) (closedModel n) g),
      hg.differential.Homotopic Φ := by
  cases q with
  | zero =>
    have : IsEmpty (HandleSphere 0) := ⟨fun x => by
      have h := mem_sphere_zero_iff_norm.1 x.2
      rw [Subsingleton.elim (x : EuclideanSpace ℝ (Fin 0)) 0, norm_zero] at h
      exact zero_ne_one h⟩
    have hg : IsSmoothImmersion (tubeModel 0 m) (closedModel n) Φ.base :=
      ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩
    have h : hg.differential = Φ :=
      BundleMonomorphism.ext_toFun fun p => isEmptyElim p.1.proj
    exact ⟨Φ.base, hg, ⟨⟨fun _ => Φ, Φ.continuous_toFun.comp continuous_snd, h.symm, rfl⟩⟩⟩
  | succ d =>
    obtain rfl : n = d + 1 + m := by omega
    set P : TangentBundle (tubeModel (d + 1) m)
        (HandleSphere (d + 1) × EuclideanSpace ℝ (Fin (m + 1))) →
        TangentBundle (closedModel (d + 1 + m)) M := fun p => (Φ.toFun (p, 0)).1 with hPd
    have hP : Continuous P :=
      continuous_fst.comp (Φ.continuous_toFun.comp (continuous_id.prodMk continuous_const))
    have hPm := isMonoAt_bundleMonomorphism Φ
    set F : Bool → _ := fun b w => P (handleChartT 1 b w) with hFd
    have hFc : ∀ b, Continuous (F b) := fun b => hP.comp (continuous_handleChartT 1 b)
    have hFm : ∀ b x, IsMonoAt fun v => F b (x, v) := fun b x =>
      isMonoAt_handleChartT (G := P) 1 b (hPm _)
    obtain ⟨h₀, himm, hH⟩ := exists_chart_immersion (hFc false) (hFm false)
    obtain ⟨H0, hH0c, hH0m, hH00, hH01⟩ := hH.exists_family
    rw [univ_prod_univ, continuousOn_univ] at hH0c
    have e0 : H0 0 = F false := funext fun w => hH00 (mem_univ w)
    have e1 : H0 1 = derivativeField h₀ := funext fun w => hH01 (mem_univ w)
    set C : I → _ := fun s =>
      capMix (F true) (fun κ => H0 (unitInterval.symm κ)) (unitInterval.symm s) with hCd
    have hCF : ∀ w, w.1 ∈ capStrip → 5 / 6 ≤ ‖w.1.1‖ →
        H0 (unitInterval.symm 1) (transT w) = F true w := by
      intro w hw h
      rw [unitInterval.symm_one, e0]
      change P (handleChartT 1 false (transT w)) = P (handleChartT 1 true w)
      exact congrArg P (handleChartT_transT 1 true (capTransition_mem_window hw h).1)
    have hC0 : ∀ w, w.1 ∈ capStrip → C 0 w = F true w := by
      intro w hw
      change capMix _ _ (unitInterval.symm 0) w = _
      rw [unitInterval.symm_zero]
      exact capMix_one fun h => hCF w hw h
    have hCc : ContinuousOn (fun w : I × (_ × _) => C w.1 w.2) (univ ×ˢ (capStrip ×ˢ univ)) := by
      refine continuousOn_capMix (F := fun _ => F true)
        (Λ := fun _ κ => H0 (unitInterval.symm κ)) (κ := unitInterval.symm)
        ((hFc true).comp continuous_snd).continuousOn ?_ unitInterval.continuous_symm
        fun _ _ w hw h => hCF w hw h
      exact (hH0c.comp (((unitInterval.continuous_symm.comp
        (continuous_snd.comp continuous_fst))).prodMk continuous_snd)).continuousOn
    have hCm : ∀ s x, x ∈ capStrip → IsMonoAt fun v => C s (x, v) := fun s x hx =>
      isMonoAt_capMix hx (hFm true x) fun κ y _ => hH0m _ y
    let Φ1 : FrameFieldOn (d + 1 + m) (M := M) (capStrip (d := d) (m := m)) :=
      ⟨C 1, hCc.comp (f := fun w => ((1 : I), w)) (continuous_const.prodMk
        continuous_id).continuousOn fun w hw => ⟨mem_univ _, hw⟩, fun x hx => hCm 1 x hx⟩
    set A : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (m + 1))) :=
      {x | 9 / 10 < ‖x.1‖} with hAd
    have hAo : IsOpen A := isOpen_lt continuous_const (continuous_norm.comp continuous_fst)
    have hRA : discRim d (m + 1) ⊆ A := fun x hx => by
      change 9 / 10 < ‖x.1‖
      rw [mem_sphere_zero_iff_norm.1 hx.1]
      norm_num
    have hKU : discCore d (m + 1) ⊆ capStrip := fun x hx => by
      change ‖x.2‖ < 1 / 4
      rw [mem_singleton_iff.1 hx.2, norm_zero]
      norm_num
    have hA0 : ∀ x ∈ A, x.1 ≠ 0 := fun x hx => norm_pos_iff.1 (lt_trans (by norm_num) hx)
    have hh : IsImmersionOn (d + 1 + m) (h₀ ∘ capTransition) A := by
      have hτ : ∀ x ∈ A, ContDiffAt ℝ ∞ (capTransition (d := d) (m := m)) x := fun x hx =>
        contDiffAt_capTransition (hA0 x hx)
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · exact ((himm.contMDiffOn.contMDiffAt Filter.univ_mem).comp x
          (hτ x hx).contMDiffAt).contMDiffWithinAt
      · rw [mfderiv_comp x ((himm.contMDiffOn.contMDiffAt Filter.univ_mem).mdifferentiableAt (by simp))
          (mdifferentiableAt_capTransition (hA0 x hx))]
        refine (himm.injective_mfderiv _ (mem_univ _)).comp ?_
        rw [mfderiv_eq_fderiv]
        exact injective_fderiv_capTransition (hA0 x hx)
    have hd₀ : ∀ x, MDifferentiableAt
        𝓘(ℝ, EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (m + 1))) (closedModel (d + 1 + m))
        h₀ x := fun x => (himm.contMDiffOn.contMDiffAt Filter.univ_mem).mdifferentiableAt (by simp)
    have hCfar : ∀ s w, 9 / 10 ≤ ‖w.1.1‖ → C s w = H0 s (transT w) := by
      intro s w h
      refine (capMix_far (le_trans (by norm_num) h)).trans ?_
      rw [unitInterval.symm_symm]
    obtain ⟨W, B, g₁, hW, hKW, -, hB, hRB, hBA, hg₁, hgB, hHo⟩ :=
      exists_immersion_disc_relative (q := d) (p := m + 1) (n := d + 1 + m) (by omega) (by omega)
        hAo hRA isOpen_capStrip hKU hh Φ1 fun w hw => by
          change C 1 w = _
          rw [hCfar 1 w hw.1.1.le, e1]
          exact (derivativeField_comp_transition (hA0 _ hw.1.1) (hd₀ _)).symm
    obtain ⟨H1, hH1c, hH10, hH11, hH1B⟩ := hHo.exists_family
    obtain ⟨ε, hε, hε', hεW, hεB⟩ := exists_capRadius hW hKW hB hRB
    have hov : capOverlap ε ⊆ B := fun x hx =>
      hεB x (one_sub_lt_norm_of_mem_capOverlap hε.le hx) hx.2.1.1 hx.2.1.2
    have hwW : capWindow ε ⊆ W := fun x hx => hεW x hx.1 hx.2
    have hwS : capWindow (d := d) (m := m) ε ⊆ capStrip := fun x hx =>
      lt_of_lt_of_le hx.2 (le_trans hε' (by norm_num))
    have hcompat : ∀ x ∈ capOverlap ε, g₁ x = h₀ (capTransition x) := fun x hx => hgB (hov hx)
    have ha : ContMDiffOn 𝓘(ℝ, _) (closedModel (d + 1 + m)) ∞ h₀ (capWindow ε) :=
      himm.contMDiffOn.mono (subset_univ _)
    have hc : ContMDiffOn 𝓘(ℝ, _) (closedModel (d + 1 + m)) ∞ g₁ (capWindow ε) :=
      hg₁.contMDiffOn.mono hwW
    have hu : (0 : ℝ) < ((1 : ℝˣ) : ℝ) := by simp
    set r : ℝ := ((1 : ℝˣ) : ℝ) * ε with hrd
    have hr : 0 < r := mul_pos hu hε
    set g := handleGlue 1 h₀ g₁ with hgd
    have hgs : ContMDiffOn (tubeModel (d + 1) m) (closedModel (d + 1 + m)) ∞ g (capTube r) :=
      contMDiffOn_handleGlue hu hε ha hc hcompat
    have hdcompat : ∀ w, w.1 ∈ capOverlap ε →
        derivativeField (n := d + 1 + m) g₁ w = derivativeField h₀ (transT w) := fun w hw =>
      derivativeField_overlap ha hcompat hw
    have hs1 : ∀ s w, w.1 ∈ capOverlap ε → C s w = H0 s (transT w) := fun s w hw =>
      hCfar s w (le_trans (by linarith) (one_sub_lt_norm_of_mem_capOverlap hε.le hw).le)
    have stageA : HomotopyThrough (IsMonoOn (capTube r)) (TotalSpace.proj ⁻¹' capTube r) P
        (handleGlueT 1 (derivativeField h₀) (C 1)) := by
      refine ⟨⟨fun s => handleGlueT 1 (H0 s) (C s), ?_, fun s p hp => ?_, fun p hp => ?_,
        fun p _ => ?_⟩⟩
      · exact continuousOn_handleGlueT hu hε (a := H0) (c := C) hH0c.continuousOn
          (hCc.mono (prod_mono_right (prod_mono_left hwS))) fun s _ w hw => hs1 s w hw
      · exact isMonoAt_handleGlueT hu hε (fun x _ => hH0m s x) (fun x hx => hCm s x (hwS hx))
          (hs1 s) hp
      · change handleGlueT 1 (H0 0) (C 0) p = P p
        rcases handleRegion_cover hu hε hp with hl | hh
        · rw [handleGlueT_of_low (hs1 0) hl, e0]
          exact congrArg P (handleChartT_coordT 1 hl.1)
        · rw [handleGlueT_of_high (hs1 0) hh, hC0 (handleCoordT 1 true p) (hwS hh.2)]
          exact congrArg P (handleChartT_coordT 1 hh.1)
      · change handleGlueT 1 (H0 1) (C 1) p = handleGlueT 1 (derivativeField h₀) (C 1) p
        rw [e1]
    have hs2 : ∀ s w, w.1 ∈ capOverlap ε →
        (H1 s).toFun w = derivativeField (n := d + 1 + m) h₀ (transT w) := fun s w hw =>
      (hH1B s ⟨hov hw, mem_univ _⟩).trans (hdcompat w hw)
    have stageB : HomotopyThrough (IsMonoOn (capTube r)) (TotalSpace.proj ⁻¹' capTube r)
        (handleGlueT 1 (derivativeField h₀) (C 1))
        (handleGlueT 1 (derivativeField h₀) (derivativeField g₁)) := by
      refine ⟨⟨fun s => handleGlueT 1 (derivativeField h₀) (H1 (unitInterval.symm s)).toFun, ?_,
        fun s p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩⟩
      · refine continuousOn_handleGlueT hu hε
          (a := fun _ : I => derivativeField (n := d + 1 + m) h₀)
          (c := fun s => (H1 (unitInterval.symm s)).toFun) ?_ ?_ fun s _ w hw => hs2 _ w hw
        · have h : (fun w : I × (_ × _) => derivativeField (n := d + 1 + m) h₀ w.2) =
              fun w => H0 1 w.2 := by rw [e1]
          rw [h]
          exact (hH0c.comp (continuous_const.prodMk continuous_snd)).continuousOn
        · exact hH1c.comp (f := fun w : I × (_ × _) => (unitInterval.symm w.1, w.2))
            ((unitInterval.continuous_symm.comp continuous_fst).prodMk
              continuous_snd).continuousOn fun w hw => ⟨mem_univ _, hwW hw.2.1, mem_univ _⟩
      · exact isMonoAt_handleGlueT hu hε (fun x _ => by rw [← e1]; exact hH0m 1 x)
          (fun x hx => (H1 _).linear x (hwW hx)) (hs2 _) hp
      · change handleGlueT 1 (derivativeField h₀) (H1 (unitInterval.symm 0)).toFun p =
          handleGlueT 1 (derivativeField h₀) (C 1) p
        rw [unitInterval.symm_zero]
        rcases handleRegion_cover hu hε hp with hl | hh
        · have h2 : ∀ w, w.1 ∈ capOverlap ε →
              C 1 w = derivativeField (n := d + 1 + m) h₀ (transT w) := fun w hw => by
            rw [hs1 1 w hw, e1]
          rw [handleGlueT_of_low (hs2 _) hl, handleGlueT_of_low h2 hl]
        · have h2 : ∀ w, w.1 ∈ capOverlap ε →
              C 1 w = derivativeField (n := d + 1 + m) h₀ (transT w) := fun w hw => by
            rw [hs1 1 w hw, e1]
          rw [handleGlueT_of_high (hs2 _) hh, handleGlueT_of_high h2 hh]
          exact hH11 ⟨hwW hh.2, mem_univ _⟩
      · change handleGlueT 1 (derivativeField h₀) (H1 (unitInterval.symm 1)).toFun p =
          handleGlueT 1 (derivativeField h₀) (derivativeField g₁) p
        rw [unitInterval.symm_one]
        rcases handleRegion_cover hu hε hp with hl | hh
        · rw [handleGlueT_of_low (hs2 _) hl, handleGlueT_of_low hdcompat hl]
        · rw [handleGlueT_of_high (hs2 _) hh, handleGlueT_of_high hdcompat hh]
          exact hH10 ⟨hwW hh.2, mem_univ _⟩
    set k := capShrinkT (d := d) (m := m) r 1 with hkd
    have hkc : Continuous k :=
      (continuous_capShrinkT r).comp (continuous_const.prodMk continuous_id)
    have hkm : ∀ p, (k p).proj ∈ capTube r := fun p => capShrink_one_mem hr p.proj
    have shrink : HomotopyThrough (IsMonoOn univ) univ P (P ∘ k) := by
      refine ⟨⟨fun τ p => P (capShrinkT r τ p), ?_, fun τ x _ => ?_, fun p _ => ?_,
        fun p _ => rfl⟩⟩
      · exact (hP.comp ((continuous_capShrinkT r).comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))).continuousOn
      · exact isMonoAt_capShrinkT hr τ.2 (hPm _)
      · change P (capShrinkT r 0 p) = P p
        rw [capShrinkT_zero]
    have total := shrink.trans ((stageA.trans stageB).comp (Q := IsMonoOn univ) (T := univ) hkc
      (fun p _ => hkm p) fun G hG x _ =>
        isMonoAt_capShrinkT hr ⟨zero_le_one, le_rfl⟩ (hG _ (capShrink_one_mem hr x)))
    have hgat : ∀ x, ContMDiffAt (tubeModel (d + 1) m) (closedModel (d + 1 + m)) ∞ g
        (capShrink r 1 x) := fun x =>
      hgs.contMDiffAt ((isOpen_capTube r).mem_nhds (capShrink_one_mem hr x))
    have hdg : ∀ p, tangentMap (tubeModel (d + 1) m) (closedModel (d + 1 + m))
        (g ∘ capShrink r 1) p =
        (handleGlueT 1 (derivativeField h₀) (derivativeField g₁) ∘ k) p := by
      intro p
      rw [tangentMap_comp_at p ((hgat _).mdifferentiableAt (by simp))
        ((contMDiff_capShrink r 1 _).mdifferentiableAt (by simp)), tangentMap_capShrink]
      exact tangentMap_handleGlue hu hε ha hc hcompat (hkm p)
    have hg' : IsSmoothImmersion (tubeModel (d + 1) m) (closedModel (d + 1 + m))
        (g ∘ capShrink r 1) := by
      refine ⟨fun x => (hgat x).comp x (contMDiff_capShrink r 1 x),
        fun x => injective_mfderiv_of_isMonoAt ?_⟩
      have h : (fun X => tangentMap (tubeModel (d + 1) m) (closedModel (d + 1 + m))
          (g ∘ capShrink r 1) ⟨x, X⟩) = fun X =>
          (handleGlueT 1 (derivativeField h₀) (derivativeField g₁) ∘ k) ⟨x, X⟩ :=
        funext fun X => hdg _
      obtain ⟨H, -, hHm, -, hH1'⟩ := total.exists_family
      have h2 : (fun X => H 1 ⟨x, X⟩) = fun X =>
          tangentMap (tubeModel (d + 1) m) (closedModel (d + 1 + m)) (g ∘ capShrink r 1) ⟨x, X⟩ :=
        funext fun X => (hH1' (mem_univ _)).trans (congrFun h X).symm
      exact Eq.mp (congrArg _ h2) (hHm 1 x (mem_univ _))
    exact ⟨g ∘ capShrink r 1, hg', homotopic_of_homotopyThrough
      (total.congr (fun _ _ => rfl) fun p _ => (hdg p).symm).symm⟩

omit [SecondCountableTopology M] in
theorem regularlyHomotopic_tube_unstable_differential (hqm : q + m = n) (hm : 0 < m)
    {g₀ g₁ : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → M}
    (h₀ : IsSmoothImmersion (tubeModel q m) (closedModel n) g₀)
    (h₁ : IsSmoothImmersion (tubeModel q m) (closedModel n) g₁)
    (K : unitInterval → BundleMonomorphism (tubeModel q m) (closedModel n)
      (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) M 0)
    (hK : Continuous fun w : unitInterval × (TangentBundle (tubeModel q m)
      (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) × (Fin 0 → ℝ)) => (K w.1).toFun w.2)
    (h0 : K 0 = h₀.differential) (h1 : K 1 = h₁.differential) :
    ∃ G : unitInterval → HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → M,
      ∃ hG : ∀ t, IsSmoothImmersion (tubeModel q m) (closedModel n) (G t),
        Continuous (fun w : unitInterval × TangentBundle (tubeModel q m)
          (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) =>
            tangentMap (tubeModel q m) (closedModel n) (G w.1) w.2) ∧
        G 0 = g₀ ∧ G 1 = g₁ ∧
        ∃ Λ : unitInterval × unitInterval → BundleMonomorphism (tubeModel q m) (closedModel n)
            (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) M 0,
          Continuous (fun w : (unitInterval × unitInterval) × (TangentBundle (tubeModel q m)
            (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) × (Fin 0 → ℝ)) =>
              (Λ w.1).toFun w.2) ∧
          (∀ t, Λ (0, t) = (hG t).differential) ∧ (∀ t, Λ (1, t) = K t) ∧
          (∀ s, Λ (s, 0) = h₀.differential) ∧ ∀ s, Λ (s, 1) = h₁.differential := by
  cases q with
  | zero =>
    have : IsEmpty (HandleSphere 0) := ⟨fun x => by
      have h := mem_sphere_zero_iff_norm.1 x.2
      rw [Subsingleton.elim (x : EuclideanSpace ℝ (Fin 0)) 0, norm_zero] at h
      exact zero_ne_one h⟩
    refine ⟨fun _ => g₀, fun _ => h₀,
      (h₀.contMDiff.continuous_tangentMap (by simp)).comp continuous_snd, rfl,
      funext fun x => isEmptyElim x, fun _ => h₀.differential,
      h₀.differential.continuous_toFun.comp continuous_snd, fun _ => rfl, fun t => ?_,
      fun _ => rfl, fun _ => ?_⟩
    · exact BundleMonomorphism.ext_toFun fun p => isEmptyElim p.1.proj
    · exact BundleMonomorphism.ext_toFun fun p => isEmptyElim p.1.proj
  | succ d =>
    obtain rfl : n = d + 1 + m := by omega
    set PK : I → TangentBundle (tubeModel (d + 1) m)
        (HandleSphere (d + 1) × EuclideanSpace ℝ (Fin (m + 1))) →
        TangentBundle (closedModel (d + 1 + m)) M :=
      fun t p => ((K t).toFun (p, 0)).1 with hPK
    have hPKc : Continuous fun w : I × TangentBundle (tubeModel (d + 1) m)
        (HandleSphere (d + 1) × EuclideanSpace ℝ (Fin (m + 1))) => PK w.1 w.2 :=
      continuous_fst.comp
        (hK.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
    have hPKm := fun t => isMonoAt_bundleMonomorphism (K t)
    have hPK0 : PK 0 = tangentMap (tubeModel (d + 1) m) (closedModel (d + 1 + m)) g₀ := by
      funext p
      change ((K 0).toFun (p, 0)).1 = _
      rw [h0]
      rfl
    have hPK1 : PK 1 = tangentMap (tubeModel (d + 1) m) (closedModel (d + 1 + m)) g₁ := by
      funext p
      change ((K 1).toFun (p, 0)).1 = _
      rw [h1]
      rfl
    have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin (d + 1 + m))) =
        finrank ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (m + 1))) := by
      simp only [finrank_prod, finrank_euclideanSpace_fin]
      omega
    set e := ContinuousLinearEquiv.ofFinrankEq hfin with hed
    let Z (t : I) : FrameFieldOn (d + 1 + m) (M := M)
        (univ : Set (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin (d + 1 + m)))) :=
      ⟨fun w => PK t (capParT false (e w.1, e w.2)),
        (hPKc.comp (continuous_const.prodMk ((continuous_capParT false).comp
          ((e.continuous.comp continuous_fst).prodMk
            (e.continuous.comp continuous_snd))))).continuousOn,
        fun x _ => (hPKm t (capPar false (e x))).comp
          ((mfderiv 𝓘(ℝ, _) (tubeModel (d + 1) m) (capPar false) (e x)).toLinearMap ∘ₗ
            e.toLinearEquiv.toLinearMap)
          ((injective_mfderiv_capPar false _).comp e.injective)⟩
    have hZd : ∀ (g : HandleSphere (d + 1) × EuclideanSpace ℝ (Fin (m + 1)) → M),
        ContMDiff (tubeModel (d + 1) m) (closedModel (d + 1 + m)) ∞ g → ∀ w,
        tangentMap (tubeModel (d + 1) m) (closedModel (d + 1 + m)) g
          (capParT false (e w.1, e w.2)) = derivativeField (g ∘ capPar false ∘ e) w :=
      fun g hg w => (tangentMap_comp_capPar hg e false w.1 w.2).symm
    have hRim : discRim 0 (d + 1 + m) ⊆ ∅ := fun x hx => by
      have h := mem_sphere_zero_iff_norm.1 hx.1
      rw [Subsingleton.elim x.1 0, norm_zero] at h
      exact (zero_ne_one h).elim
    have hZh : IsImmersionFamilyOn (d + 1 + m) (fun _ : I => g₀ ∘ capPar false ∘ e) ∅ :=
      ⟨fun _ => ⟨fun x hx => hx.elim, fun x hx => hx.elim⟩, fun _ x hx => hx.elim⟩
    obtain ⟨W0, -, G0, hW0, hKW0, -, -, -, -, hG0, hG00, hG01, -, Λ', hΛc, hΛ0, hΛ1, hΛs0,
        hΛs1, -⟩ :=
      exists_regularHomotopy_disc_relative (q := 0) (p := d + 1 + m) (n := d + 1 + m) (by omega)
        (by omega) isOpen_empty hRim isOpen_univ (subset_univ _) hZh
        (isImmersionOn_comp_capPar h₀ false e univ) (isImmersionOn_comp_capPar h₁ false e univ) Z
        ((hPKc.comp (continuous_fst.prodMk ((continuous_capParT false).comp
          ((e.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
            (e.continuous.comp (continuous_snd.comp continuous_snd)))))).continuousOn)
        (fun w _ => by
          change PK 0 _ = _
          rw [hPK0]
          exact hZd g₀ h₀.contMDiff w)
        (fun w _ => by
          change PK 1 _ = _
          rw [hPK1]
          exact hZd g₁ h₁.contMDiff w)
        fun t w hw => hw.1.1.elim
    have h00 : ((0 : EuclideanSpace ℝ (Fin 0)), (0 : EuclideanSpace ℝ (Fin (d + 1 + m)))) ∈ W0 :=
      hKW0 ⟨mem_closedBall_self zero_le_one, rfl⟩
    obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.1 hW0 _ h00
    set es : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ]
        EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin (d + 1 + m)) :=
      e.symm.toContinuousLinearMap with hes
    set l : ℝ := ρ / (2 * (‖es‖ + 1)) with hld
    have hl : 0 < l := div_pos hρ (by positivity)
    set u : ℝˣ := Units.mk0 l hl.ne' with hud
    have hu : 0 < (u : ℝ) := hl
    set M0 := (handleScale (d := d) (m := m) u false).trans e.symm with hM0d
    have hM0 : ∀ w ∈ capWindow (d := d) (m := m) (1 / 4), M0 w ∈ W0 := by
      intro w hw
      refine hρW (mem_ball_iff_norm.2 ?_)
      rw [Prod.mk_zero_zero, sub_zero]
      have h2 : ‖w‖ ≤ 5 / 4 := by
        rw [Prod.norm_def]
        exact max_le (hw.1.le.trans (by norm_num)) (hw.2.le.trans (by norm_num))
      change ‖es (l • w)‖ < ρ
      have h3 : (‖es‖ + 1) * l = ρ / 2 := by
        rw [hld]
        field_simp
      calc ‖es (l • w)‖ ≤ ‖es‖ * ‖l • w‖ := es.le_opNorm _
        _ = ‖es‖ * (l * ‖w‖) := by rw [norm_smul, Real.norm_of_nonneg hl.le]
        _ ≤ (‖es‖ + 1) * (l * (5 / 4)) :=
          mul_le_mul (le_add_of_nonneg_right zero_le_one)
            (mul_le_mul_of_nonneg_left h2 hl.le) (by positivity) (by positivity)
        _ < ρ := by
          rw [← mul_assoc, h3]
          linarith
    have heM : ∀ w, e (M0 w) = handleScale u false w := fun w => e.apply_symm_apply _
    set a : I → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (m + 1))) → M :=
      fun t => G0 t ∘ M0 with had
    set L0 : I × I → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (m + 1))) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (m + 1))) →
        TangentBundle (closedModel (d + 1 + m)) M :=
      fun z w => (Λ' z).toFun (M0 w.1, M0 w.2) with hL0d
    have hG0d : ∀ t, ∀ x ∈ capWindow (d := d) (m := m) (1 / 4),
        ContMDiffAt 𝓘(ℝ, _) (closedModel (d + 1 + m)) ∞ (G0 t) (M0 x) := fun t x hx =>
      (hG0.isImmersionOn t).contMDiffOn.contMDiffAt (hW0.mem_nhds (hM0 x hx))
    have haw : ∀ t, ContMDiffOn 𝓘(ℝ, _) (closedModel (d + 1 + m)) ∞ (a t) (capWindow (1 / 4)) :=
      fun t x hx => ((hG0d t x hx).comp x M0.contDiff.contMDiff.contMDiffAt).contMDiffWithinAt
    have L00 : ∀ t w, w.1 ∈ capWindow (1 / 4) → L0 (0, t) w = derivativeField (a t) w := by
      intro t w hw
      refine (hΛ0 t ⟨hM0 _ hw, mem_univ _⟩).trans ?_
      have h := tangentMap_comp_at (I'' := closedModel (d + 1 + m))
        (⟨w.1, w.2⟩ : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin (m + 1))) _)
        ((hG0d t _ hw).mdifferentiableAt (by simp)) M0.differentiableAt.mdifferentiableAt
      rw [tangentMap_continuousLinearEquiv] at h
      exact h.symm
    have hPZ : ∀ t w, PK t (capParT false (e (M0 w.1), e (M0 w.2))) =
        PK t (handleChartT u false w) := fun t w => by
      rw [heM, heM]
      rfl
    have L01 : ∀ t w, w.1 ∈ capWindow (1 / 4) → L0 (1, t) w = PK t (handleChartT u false w) :=
      fun t w hw => (hΛ1 t ⟨hM0 _ hw, mem_univ _⟩).trans (hPZ t w)
    have Ls0 : ∀ s w, w.1 ∈ capWindow (1 / 4) → L0 (s, 0) w = PK 0 (handleChartT u false w) := by
      intro s w hw
      refine (hΛs0 s ⟨hM0 _ hw, mem_univ _⟩).trans ?_
      rw [← hZd g₀ h₀.contMDiff, ← hPK0]
      exact hPZ 0 w
    have Ls1 : ∀ s w, w.1 ∈ capWindow (1 / 4) → L0 (s, 1) w = PK 1 (handleChartT u false w) := by
      intro s w hw
      refine (hΛs1 s ⟨hM0 _ hw, mem_univ _⟩).trans ?_
      rw [← hZd g₁ h₁.contMDiff, ← hPK1]
      exact hPZ 1 w
    have hL0c : ContinuousOn (fun w : (I × I) × (_ × _) => L0 w.1 w.2)
        (univ ×ˢ (capWindow (1 / 4) ×ˢ univ)) :=
      hΛc.comp (f := fun w : (I × I) × (_ × _) => (w.1, (M0 w.2.1, M0 w.2.2)))
        (continuous_fst.prodMk ((M0.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
          (M0.continuous.comp (continuous_snd.comp continuous_snd)))).continuousOn
        fun w hw => ⟨mem_univ _, hM0 _ hw.2.1, mem_univ _⟩
    have hL0m : ∀ z, ∀ x ∈ capWindow (d := d) (m := m) (1 / 4), IsMonoAt fun v => L0 z (x, v) :=
      fun z x hx => IsMonoAt.comp ((Λ' z).linear (M0 x) (hM0 x hx))
        M0.toLinearEquiv.toLinearMap M0.injective
    set A : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (m + 1))) :=
      {x | 9 / 10 < ‖x.1‖ ∧ ‖x.2‖ < 1 / 4} with hAd
    have hAo : IsOpen A :=
      (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).inter isOpen_capStrip
    have hRA : discRim d (m + 1) ⊆ A := fun x hx => by
      refine ⟨?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm.1 hx.1]
        norm_num
      · rw [mem_singleton_iff.1 hx.2, norm_zero]
        norm_num
    have hKU : discCore d (m + 1) ⊆ capStrip := fun x hx => by
      change ‖x.2‖ < 1 / 4
      rw [mem_singleton_iff.1 hx.2, norm_zero]
      norm_num
    have hAτ : ∀ x ∈ A, x.1 ≠ 0 ∧ capTransition x ∈ capWindow (1 / 4) := fun x hx =>
      capTransition_mem_window hx.2 (le_trans (by norm_num) hx.1.le)
    have hh : IsImmersionFamilyOn (d + 1 + m) (fun t => a t ∘ capTransition) A := by
      refine hG0.comp hW0 (φ := M0 ∘ capTransition) hAo
        (fun x hx => M0.contDiff.contDiffAt.comp x (contDiffAt_capTransition (hAτ x hx).1))
        (fun x hx => ?_) fun x hx => hM0 _ (hAτ x hx).2
      rw [M0.comp_fderiv]
      exact M0.injective.comp (injective_fderiv_capTransition (hAτ x hx).1)
    set C : I × I → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (m + 1))) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (m + 1))) →
        TangentBundle (closedModel (d + 1 + m)) M := fun z =>
      capMix (fun w => PK z.2 (handleChartT u true w)) (fun s => L0 (s, z.2)) z.1 with hCd
    have hCF : ∀ t w, w.1 ∈ capStrip → 5 / 6 ≤ ‖w.1.1‖ →
        L0 (1, t) (transT w) = PK t (handleChartT u true w) := by
      intro t w hw h
      obtain ⟨h2, h3⟩ := capTransition_mem_window hw h
      rw [L01 t (transT w) h3]
      exact congrArg (PK t) (handleChartT_transT u true h2)
    have hCc : ContinuousOn (fun w : (I × I) × (_ × _) => C w.1 w.2)
        (univ ×ˢ (capStrip ×ˢ univ)) := by
      refine continuousOn_capMix (F := fun z : I × I => fun w => PK z.2 (handleChartT u true w))
        (Λ := fun z s => L0 (s, z.2)) (κ := Prod.fst)
        (hPKc.comp ((continuous_snd.comp continuous_fst).prodMk
          ((continuous_handleChartT u true).comp continuous_snd))).continuousOn ?_
        continuous_fst fun z _ w hw h => hCF z.2 w hw h
      exact hL0c.comp (f := fun w : ((I × I) × I) × (_ × _) => ((w.1.2, w.1.1.2), w.2))
        (((continuous_snd.comp continuous_fst).prodMk
          (continuous_snd.comp (continuous_fst.comp continuous_fst))).prodMk
            continuous_snd).continuousOn fun w hw => ⟨mem_univ _, hw.2⟩
    have hCm : ∀ z x, x ∈ capStrip → IsMonoAt fun v => C z (x, v) := fun z x hx =>
      isMonoAt_capMix hx (isMonoAt_handleChartT (G := PK z.2) u true (hPKm z.2 _))
        fun s y hy => hL0m (s, z.2) y hy
    let Kf (t : I) : FrameFieldOn (d + 1 + m) (M := M) (capStrip (d := d) (m := m)) :=
      ⟨C (0, t), hCc.comp (f := fun w => (((0 : I), t), w)) (continuous_const.prodMk
        continuous_id).continuousOn fun w hw => ⟨mem_univ _, hw⟩, fun x hx => hCm (0, t) x hx⟩
    have hCfar : ∀ z w, 9 / 10 ≤ ‖w.1.1‖ → C z w = L0 (z.1, z.2) (transT w) := fun z w h =>
      capMix_far (le_trans (by norm_num) h)
    have hCends : ∀ (e' : I), (∀ s w, w.1 ∈ capWindow (1 / 4) →
          L0 (s, e') w = PK e' (handleChartT u false w)) → ∀ s w, w.1 ∈ capStrip →
        C (s, e') w = PK e' (handleChartT u true w) := by
      intro e' he s w hw
      refine capMix_const fun h s' => ?_
      obtain ⟨h2, h3⟩ := capTransition_mem_window hw h
      rw [he s' (transT w) h3]
      exact congrArg (PK e') (handleChartT_transT u true h2)
    have hUd : ∀ (g : HandleSphere (d + 1) × EuclideanSpace ℝ (Fin (m + 1)) → M),
        ContMDiff (tubeModel (d + 1) m) (closedModel (d + 1 + m)) ∞ g → ∀ w,
        tangentMap (tubeModel (d + 1) m) (closedModel (d + 1 + m)) g (handleChartT u true w) =
          derivativeField (g ∘ handleChart u true) w :=
      fun g hg w => (tangentMap_comp_capPar hg (handleScale u true) true w.1 w.2).symm
    obtain ⟨W, B, G1, hW, hKW, -, hB, hRB, hBA, hG1, hG10, hG11, hG1B, Λ1, hΛ1c, hΛ10, hΛ11,
        hΛ1s0, hΛ1s1, hΛ1B⟩ :=
      exists_regularHomotopy_disc_relative (q := d) (p := m + 1) (n := d + 1 + m) (by omega)
        (by omega) hAo hRA isOpen_capStrip hKU hh
        (isImmersionOn_comp_capPar h₀ true (handleScale u true) capStrip)
        (isImmersionOn_comp_capPar h₁ true (handleScale u true) capStrip) Kf
        (hCc.comp (f := fun w : I × (_ × _) => (((0 : I), w.1), w.2))
          ((continuous_const.prodMk continuous_fst).prodMk continuous_snd).continuousOn
          fun w hw => ⟨mem_univ _, hw.2⟩)
        (fun w hw => by
          change C (0, 0) w = _
          rw [hCends 0 Ls0 0 w hw.1, hPK0]
          exact hUd g₀ h₀.contMDiff w)
        (fun w hw => by
          change C (0, 1) w = _
          rw [hCends 1 Ls1 0 w hw.1, hPK1]
          exact hUd g₁ h₁.contMDiff w)
        fun t w hw => by
          change C (0, t) w = _
          obtain ⟨h2, h3⟩ := hAτ w.1 hw.1.1
          rw [hCfar (0, t) w hw.1.1.1.le, L00 t (transT w) h3]
          exact (derivativeField_comp_transition h2
            (((haw t).contMDiffAt ((isOpen_capWindow _).mem_nhds h3)).mdifferentiableAt
              (by simp))).symm
    obtain ⟨ε, hε, hε', hεW, hεB⟩ := exists_capRadius hW hKW hB hRB
    have hov : capOverlap ε ⊆ B := fun x hx =>
      hεB x (one_sub_lt_norm_of_mem_capOverlap hε.le hx) hx.2.1.1 hx.2.1.2
    have hwW : capWindow ε ⊆ W := fun x hx => hεW x hx.1 hx.2
    have hwS : capWindow (d := d) (m := m) ε ⊆ capStrip := fun x hx =>
      lt_of_lt_of_le hx.2 (le_trans hε' (by norm_num))
    have hw4 : capWindow (d := d) (m := m) ε ⊆ capWindow (1 / 4) := fun x hx =>
      ⟨lt_of_lt_of_le hx.1 (by linarith), lt_of_lt_of_le hx.2 (le_trans hε' (by norm_num))⟩
    have hcompat : ∀ t, ∀ x ∈ capOverlap ε, G1 t x = a t (capTransition x) := fun t x hx =>
      hG1B t (hov hx)
    have haε : ∀ t, ContMDiffOn 𝓘(ℝ, _) (closedModel (d + 1 + m)) ∞ (a t) (capWindow ε) :=
      fun t => (haw t).mono hw4
    have hcε : ∀ t, ContMDiffOn 𝓘(ℝ, _) (closedModel (d + 1 + m)) ∞ (G1 t) (capWindow ε) :=
      fun t => (hG1.isImmersionOn t).contMDiffOn.mono hwW
    have hdcompat : ∀ t w, w.1 ∈ capOverlap ε →
        derivativeField (n := d + 1 + m) (G1 t) w = derivativeField (a t) (transT w) :=
      fun t w hw => derivativeField_overlap (haε t) (hcompat t) hw
    have hfar : ∀ w : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (m + 1))) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (m + 1))),
        w.1 ∈ capOverlap ε → 9 / 10 ≤ ‖w.1.1‖ := fun w hw =>
      le_trans (by linarith) (one_sub_lt_norm_of_mem_capOverlap hε.le hw).le
    set q1 : I → I := fun s => projIcc 0 1 zero_le_one (2 * (s : ℝ)) with hq1
    set q2 : I → I := fun s => projIcc 0 1 zero_le_one (2 * (s : ℝ) - 1) with hq2
    have hsv : Continuous fun s : I => (s : ℝ) := continuous_subtype_val
    have hq1c : Continuous q1 :=
      (continuous_projIcc (h := zero_le_one' ℝ)).comp (continuous_const.mul hsv)
    have hq2c : Continuous q2 := (continuous_projIcc (h := zero_le_one' ℝ)).comp
      ((continuous_const.mul hsv).sub continuous_const)
    have q2l : ∀ s : I, (s : ℝ) ≤ 1 / 2 → q2 s = 0 := fun s hs =>
      projIcc_of_le_left _ (by linarith)
    have q20 : q2 0 = 0 := q2l 0 (by norm_num)
    have q21 : q2 1 = 1 := projIcc_of_right_le _ (by norm_num)
    have q10 : q1 0 = 0 := by
      change projIcc 0 1 zero_le_one (2 * ((0 : I) : ℝ)) = 0
      rw [Set.Icc.coe_zero, mul_zero]
      exact projIcc_left _
    set As : I × I → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (m + 1))) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (m + 1))) →
        TangentBundle (closedModel (d + 1 + m)) M := fun z => L0 (q2 z.1, z.2) with hAs
    set Cs : I × I → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (m + 1))) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (m + 1))) →
        TangentBundle (closedModel (d + 1 + m)) M := fun z w =>
      if (z.1 : ℝ) ≤ 1 / 2 then (Λ1 (q1 z.1, z.2)).toFun w else C (q2 z.1, z.2) w with hCs
    have hAC : ∀ z w, w.1 ∈ capOverlap ε → Cs z w = As z (transT w) := by
      intro z w hw
      by_cases hs : (z.1 : ℝ) ≤ 1 / 2
      · change ite _ _ _ = L0 (q2 z.1, z.2) (transT w)
        rw [ite_eq_left hs, q2l _ hs, hΛ1B _ z.2 ⟨hov hw, mem_univ _⟩]
        exact hCfar (0, z.2) w (hfar w hw)
      · change ite _ _ _ = L0 (q2 z.1, z.2) (transT w)
        rw [ite_eq_right hs]
        exact hCfar (q2 z.1, z.2) w (hfar w hw)
    have hAsc : ContinuousOn (fun w : (I × I) × (_ × _) => As w.1 w.2)
        (univ ×ˢ (capWindow ε ×ˢ univ)) :=
      hL0c.comp (f := fun w : (I × I) × (_ × _) => ((q2 w.1.1, w.1.2), w.2))
        (((hq2c.comp (continuous_fst.comp continuous_fst)).prodMk
          (continuous_snd.comp continuous_fst)).prodMk continuous_snd).continuousOn
        fun w hw => ⟨mem_univ _, hw4 hw.2.1, mem_univ _⟩
    have hCsc : ContinuousOn (fun w : (I × I) × (_ × _) => Cs w.1 w.2)
        (univ ×ˢ (capWindow ε ×ˢ univ)) := by
      have hs : Continuous fun w : (I × I) × ((EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin (m + 1))) × (EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin (m + 1)))) => (w.1.1 : ℝ) :=
        hsv.comp (continuous_fst.comp continuous_fst)
      refine ContinuousOn.if (fun w hw => ?_) (ContinuousOn.mono ?_ inter_subset_left)
        (ContinuousOn.mono ?_ inter_subset_left)
      · have h : (w.1.1 : ℝ) = 1 / 2 := frontier_le_subset_eq hs continuous_const hw.2
        have e1 : q1 w.1.1 = 1 := projIcc_of_right_le _ (by rw [h]; norm_num)
        rw [e1, q2l _ h.le]
        exact hΛ11 w.1.2 ⟨hwW hw.1.2.1, mem_univ _⟩
      · exact hΛ1c.comp (f := fun w : (I × I) × (_ × _) => ((q1 w.1.1, w.1.2), w.2))
          (((hq1c.comp (continuous_fst.comp continuous_fst)).prodMk
            (continuous_snd.comp continuous_fst)).prodMk continuous_snd).continuousOn
          fun w hw => ⟨mem_univ _, hwW hw.2.1, mem_univ _⟩
      · exact hCc.comp (f := fun w : (I × I) × (_ × _) => ((q2 w.1.1, w.1.2), w.2))
          (((hq2c.comp (continuous_fst.comp continuous_fst)).prodMk
            (continuous_snd.comp continuous_fst)).prodMk continuous_snd).continuousOn
          fun w hw => ⟨mem_univ _, hwS hw.2.1, mem_univ _⟩
    set r : ℝ := (u : ℝ) * ε with hrd
    set Θ : I × I → _ := fun z => handleGlueT u (As z) (Cs z) with hΘd
    have glue : ∀ (z : I × I) (f : TangentBundle (tubeModel (d + 1) m)
          (HandleSphere (d + 1) × EuclideanSpace ℝ (Fin (m + 1))) →
          TangentBundle (closedModel (d + 1 + m)) M),
        (∀ w, w.1 ∈ capWindow ε → As z w = f (handleChartT u false w)) →
        (∀ w, w.1 ∈ capWindow ε → Cs z w = f (handleChartT u true w)) →
        EqOn (Θ z) f (TotalSpace.proj ⁻¹' capTube r) := by
      intro z f hA hC p hp
      change handleGlueT u (As z) (Cs z) p = f p
      rcases handleRegion_cover hu hε hp with hl' | hh'
      · rw [handleGlueT_of_low (hAC z) hl', hA (handleCoordT u false p) hl'.2,
          handleChartT_coordT u hl'.1]
      · rw [handleGlueT_of_high (hAC z) hh', hC (handleCoordT u true p) hh'.2,
          handleChartT_coordT u hh'.1]
    refine exists_regularHomotopy_of_tube (r := r) (mul_pos hu hε) h₀ h₁ K hK h0 h1
      (H := fun t => handleGlue u (a t) (G1 t)) (Θ := Θ)
      (fun t => contMDiffOn_handleGlue hu hε (haε t) (hcε t) (hcompat t)) ?_ ?_ ?_ ?_ ?_ ?_
    · exact continuousOn_handleGlueT hu hε (a := As) (c := Cs) hAsc hCsc fun z _ w hw => hAC z w hw
    · intro z p hp
      refine isMonoAt_handleGlueT hu hε (fun x hx => hL0m _ x (hw4 hx)) (fun x hx => ?_)
        (hAC z) hp
      by_cases hs : (z.1 : ℝ) ≤ 1 / 2
      · have h : (fun v => Cs z (x, v)) = fun v => (Λ1 (q1 z.1, z.2)).toFun (x, v) :=
          funext fun v => ite_eq_left hs
        rw [h]
        exact (Λ1 _).linear x (hwW hx)
      · have h : (fun v => Cs z (x, v)) = fun v => C (q2 z.1, z.2) (x, v) :=
          funext fun v => ite_eq_right hs
        rw [h]
        exact hCm _ x (hwS hx)
    · intro t p hp
      change handleGlueT u (As (0, t)) (Cs (0, t)) p = _
      rw [tangentMap_handleGlue hu hε (haε t) (hcε t) (hcompat t) hp]
      have hA : ∀ w, w.1 ∈ capWindow ε → As (0, t) w = derivativeField (a t) w := fun w hw => by
        change L0 (q2 0, t) w = _
        rw [q20]
        exact L00 t w (hw4 hw)
      have hC : ∀ w, w.1 ∈ capWindow ε → Cs (0, t) w = derivativeField (G1 t) w := fun w hw => by
        change ite _ _ _ = _
        rw [ite_eq_left (show ((0 : I) : ℝ) ≤ 1 / 2 by norm_num), q10]
        exact hΛ10 t ⟨hwW hw, mem_univ _⟩
      rcases handleRegion_cover hu hε hp with hl' | hh'
      · rw [handleGlueT_of_low (hAC _) hl', handleGlueT_of_low (hdcompat t) hl']
        exact hA (handleCoordT u false p) hl'.2
      · rw [handleGlueT_of_high (hAC _) hh', handleGlueT_of_high (hdcompat t) hh']
        exact hC (handleCoordT u true p) hh'.2
    · intro t
      refine glue (1, t) (PK t) (fun w hw => ?_) fun w hw => ?_
      · change L0 (q2 1, t) w = _
        rw [q21]
        exact L01 t w (hw4 hw)
      · change ite _ _ _ = _
        rw [ite_eq_right (show ¬((1 : I) : ℝ) ≤ 1 / 2 by norm_num), q21]
        exact capMix_one fun h => hCF t w (hwS hw) h
    · intro s
      rw [← hPK0]
      refine glue (s, 0) (PK 0) (fun w hw => Ls0 _ w (hw4 hw)) fun w hw => ?_
      by_cases hs : (s : ℝ) ≤ 1 / 2
      · change ite _ _ _ = _
        rw [ite_eq_left hs, hΛ1s0 _ ⟨hwW hw, mem_univ _⟩, hPK0]
        exact (hUd g₀ h₀.contMDiff w).symm
      · change ite _ _ _ = _
        rw [ite_eq_right hs]
        exact hCends 0 Ls0 _ w (hwS hw)
    · intro s
      rw [← hPK1]
      refine glue (s, 1) (PK 1) (fun w hw => Ls1 _ w (hw4 hw)) fun w hw => ?_
      by_cases hs : (s : ℝ) ≤ 1 / 2
      · change ite _ _ _ = _
        rw [ite_eq_left hs, hΛ1s1 _ ⟨hwW hw, mem_univ _⟩, hPK1]
        exact (hUd g₁ h₁.contMDiff w).symm
      · change ite _ _ _ = _
        rw [ite_eq_right hs]
        exact hCends 1 Ls1 _ w (hwS hw)

omit [SecondCountableTopology M] in
theorem regularlyHomotopic_tube_unstable (hqm : q + m = n) (hm : 0 < m)
    {g₀ g₁ : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → M}
    (h₀ : IsSmoothImmersion (tubeModel q m) (closedModel n) g₀)
    (h₁ : IsSmoothImmersion (tubeModel q m) (closedModel n) g₁)
    (h : h₀.differential.Homotopic h₁.differential) :
    RegularlyHomotopic (tubeModel q m) (closedModel n) g₀ g₁ := by
  obtain ⟨K, hK, h0, h1⟩ := h.exists_family
  obtain ⟨G, hG, hc, hG0, hG1, -⟩ :=
    regularlyHomotopic_tube_unstable_differential hqm hm h₀ h₁ K hK h0 h1
  exact ⟨⟨G, hG, hc, hG0, hG1⟩⟩

end Tube

section Disc

variable {q p n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
  [IsManifold (closedModel n) ∞ M]

local notation "𝔽" => EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)

variable [T2Space M] [SecondCountableTopology M]

omit [SecondCountableTopology M] in
theorem exists_immersion_disc_rel (hqp : q + p = n) (hp : 0 < p) {A U : Set 𝔽} (hA : IsOpen A)
    (hRA : discRim q p ⊆ A) (hU : IsOpen U) (hKU : discCore q p ⊆ U) {h : 𝔽 → M}
    (hh : IsImmersionOn n h A) (Φ : FrameFieldOn n (M := M) U)
    (hΦ : EqOn Φ.toFun (derivativeField h) ((A ∩ U) ×ˢ univ)) :
    ∃ (W B : Set 𝔽) (g : 𝔽 → M), IsOpen W ∧ discCore q p ⊆ W ∧ W ⊆ U ∧ IsOpen B ∧
      discRim q p ⊆ B ∧ B ⊆ A ∩ W ∧ IsImmersionOn n g W ∧ EqOn g h B ∧
      FieldsHomotopicRel (U := W) B (derivativeField g) Φ.toFun :=
  exists_immersion_disc_relative hqp hp hA hRA hU hKU hh Φ hΦ

omit [SecondCountableTopology M] in
theorem regularlyHomotopic_disc_rel (hqp : q + p = n) (hp : 0 < p) {A U : Set 𝔽} (hA : IsOpen A)
    (hRA : discRim q p ⊆ A) (hU : IsOpen U) (hKU : discCore q p ⊆ U) (hAU : A ⊆ U)
    {g₀ g₁ : 𝔽 → M} (h₀ : IsImmersionOn n g₀ U) (h₁ : IsImmersionOn n g₁ U)
    (hd : FieldsHomotopicRel (n := n) (U := U) A (derivativeField g₀) (derivativeField g₁)) :
    ∃ (W B : Set 𝔽), IsOpen W ∧ discCore q p ⊆ W ∧ W ⊆ U ∧ IsOpen B ∧ discRim q p ⊆ B ∧
      B ⊆ A ∩ W ∧ RegularlyHomotopicOn n W B g₀ g₁ := by
  obtain ⟨H, hHc, hH0, hH1, hHA⟩ := hd.exists_family
  have hh : IsImmersionFamilyOn n (fun _ : unitInterval => g₀) A := by
    refine ⟨fun _ => ⟨h₀.contMDiffOn.mono hAU, fun x hx => h₀.injective_mfderiv x (hAU hx)⟩,
      fun t₀ x₀ hx₀ => ?_⟩
    set S : Set M := (extChartAt (closedModel n) (g₀ x₀)).source with hS
    have hSo : IsOpen S := isOpen_extChartAt_source _
    have hO : IsOpen (A ∩ g₀ ⁻¹' S) :=
      (h₀.contMDiffOn.continuousOn.mono hAU).isOpen_inter_preimage hA hSo
    refine ⟨g₀ x₀, univ, A ∩ g₀ ⁻¹' S, isOpen_univ, mem_univ _, hO,
      ⟨hx₀, mem_extChartAt_source _⟩, fun _ _ x hx => hx.2,
      Smale.SmoothFamily.of_contDiffAt fun x hx => ?_⟩
    have h1 : ContMDiffAt 𝓘(ℝ, 𝔽) (closedModel n) ∞ g₀ x :=
      (h₀.contMDiffOn x (hAU hx.1)).contMDiffAt (hU.mem_nhds (hAU hx.1))
    have h2 : ContMDiffAt (closedModel n) 𝓘(ℝ, Fin n → ℝ) ∞
        (extChartAt (closedModel n) (g₀ x₀)) (g₀ x) := by
      refine contMDiffAt_extChartAt' ?_
      rw [← extChartAt_source (closedModel n)]
      exact hx.2
    exact (h2.comp x h1).contDiffAt
  obtain ⟨W, B, G, hW, hKW, hWU, hB, hRB, hBA, hG, hG0, hG1, hGB, Λ, hΛc, hΛ0, -, -, -, -⟩ :=
    exists_regularHomotopy_disc_relative hqp hp hA hRA hU hKU hh h₀ h₁ H hHc hH0 hH1
      fun t w hw => hHA t ⟨hw.1.1, hw.2⟩
  refine ⟨W, B, hW, hKW, hWU, hB, hRB, hBA, ⟨⟨G, hG.isImmersionOn, ?_, hG0, hG1, hGB⟩⟩⟩
  refine (hΛc.comp (f := fun w : unitInterval × (𝔽 × 𝔽) => ((0, w.1), w.2))
    (by fun_prop) fun w hw => ⟨mem_univ _, hw.2⟩).congr fun w hw => ?_
  exact (hΛ0 w.1 hw.2).symm

end Disc

end Novikov.WallSurgery
