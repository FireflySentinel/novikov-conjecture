module

public import Novikov.WallSurgery.Immersion.TubeCharts

@[expose] public section

noncomputable section

open Set Function Metric Topology Module Bundle Novikov.WallSurgery.Smale
open Novikov.SmoothCobordism
open scoped Manifold ContDiff

namespace Novikov.WallSurgery

structure HomotopyThrough {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (P : (X → Y) → Prop) (S : Set X) (f g : X → Y) : Prop where
  exists_family : ∃ H : unitInterval → X → Y,
    ContinuousOn (fun w : unitInterval × X => H w.1 w.2) (univ ×ˢ S) ∧ (∀ t, P (H t)) ∧
    EqOn (H 0) f S ∧ EqOn (H 1) g S

namespace HomotopyThrough

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {P : (X → Y) → Prop} {S : Set X}
  {f g h : X → Y}

theorem symm (a : HomotopyThrough P S f g) : HomotopyThrough P S g f := by
  obtain ⟨H, hc, hP, h0, h1⟩ := a.exists_family
  refine ⟨⟨fun t => H (unitInterval.symm t), ?_, fun t => hP _, ?_, ?_⟩⟩
  · exact hc.comp (f := fun w : unitInterval × X => (unitInterval.symm w.1, w.2))
      (Continuous.continuousOn ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        continuous_snd)) fun w hw => ⟨mem_univ _, hw.2⟩
  · dsimp only
    rwa [unitInterval.symm_zero]
  · dsimp only
    rwa [unitInterval.symm_one]

theorem trans (a : HomotopyThrough P S f g) (b : HomotopyThrough P S g h) :
    HomotopyThrough P S f h := by
  obtain ⟨H, hc, hP, h0, h1⟩ := a.exists_family
  obtain ⟨H', hc', hP', h0', h1'⟩ := b.exists_family
  set c : unitInterval → X → Y := fun t x => if (t : ℝ) ≤ 1 / 2 then
    H (projIcc 0 1 zero_le_one (2 * t)) x else H' (projIcc 0 1 zero_le_one (2 * t - 1)) x with hcd
  have htc : Continuous fun w : unitInterval × X => (w.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hp0 : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := projIcc_left _
  have hp1 : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := projIcc_right _
  have h2 : ContinuousOn (fun w : unitInterval × X =>
      H (projIcc 0 1 zero_le_one (2 * (w.1 : ℝ))) w.2) (univ ×ˢ S) :=
    hc.comp (f := fun w : unitInterval × X => (projIcc 0 1 zero_le_one (2 * (w.1 : ℝ)), w.2))
      (Continuous.continuousOn ((continuous_projIcc.comp (continuous_const.mul htc)).prodMk
        continuous_snd)) fun w hw => ⟨mem_univ _, hw.2⟩
  have h3 : ContinuousOn (fun w : unitInterval × X =>
      H' (projIcc 0 1 zero_le_one (2 * (w.1 : ℝ) - 1)) w.2) (univ ×ˢ S) :=
    hc'.comp (f := fun w : unitInterval × X => (projIcc 0 1 zero_le_one (2 * (w.1 : ℝ) - 1), w.2))
      (Continuous.continuousOn ((continuous_projIcc.comp ((continuous_const.mul htc).sub
        continuous_const)).prodMk continuous_snd)) fun w hw => ⟨mem_univ _, hw.2⟩
  refine ⟨⟨c, ?_, fun t => ?_, fun x hx => ?_, fun x hx => ?_⟩⟩
  · refine ContinuousOn.if (fun w hw => ?_) (h2.mono inter_subset_left)
      (h3.mono inter_subset_left)
    have h4 : (w.1 : ℝ) = 1 / 2 := frontier_le_subset_eq htc continuous_const hw.2
    have h5 : w.2 ∈ S := hw.1.2
    rw [h4, show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self, hp0, hp1, h1 h5, h0' h5]
  · by_cases ht : (t : ℝ) ≤ 1 / 2
    · have h4 : c t = H (projIcc 0 1 zero_le_one (2 * t)) := funext fun x => ite_eq_left ht
      rw [h4]
      exact hP _
    · have h4 : c t = H' (projIcc 0 1 zero_le_one (2 * t - 1)) := funext fun x => ite_eq_right ht
      rw [h4]
      exact hP' _
  · have h4 : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
    simp only [hcd, ite_eq_left h4, Set.Icc.coe_zero, mul_zero, hp0]
    exact h0 hx
  · have h4 : ¬((1 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
    simp only [hcd, ite_eq_right h4, Set.Icc.coe_one]
    rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num, hp1]
    exact h1' hx

theorem comp {Z : Type*} [TopologicalSpace Z] {Q : (Z → Y) → Prop} {T : Set Z}
    (a : HomotopyThrough P S f g) {k : Z → X} (hk : Continuous k) (hm : MapsTo k T S)
    (hQ : ∀ F, P F → Q (F ∘ k)) : HomotopyThrough Q T (f ∘ k) (g ∘ k) := by
  obtain ⟨H, hc, hP, h0, h1⟩ := a.exists_family
  refine ⟨⟨fun t => H t ∘ k, ?_, fun t => hQ _ (hP t), fun z hz => h0 (hm hz),
    fun z hz => h1 (hm hz)⟩⟩
  exact hc.comp (f := fun w : unitInterval × Z => (w.1, k w.2))
    (continuous_fst.prodMk (hk.comp continuous_snd)).continuousOn
    fun w hw => ⟨mem_univ _, hm hw.2⟩

theorem congr (a : HomotopyThrough P S f g) {f' g' : X → Y} (hf : EqOn f f' S) (hg : EqOn g g' S) :
    HomotopyThrough P S f' g' := by
  obtain ⟨H, hc, hP, h0, h1⟩ := a.exists_family
  exact ⟨⟨H, hc, hP, h0.trans hf, h1.trans hg⟩⟩

end HomotopyThrough

section Mono

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
  {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']

def IsMonoAt (F : E → TangentBundle (closedModel n) M) : Prop :=
  ∃ y : M, ∃ L : E →ₗ[ℝ] Fin n → ℝ, Injective L ∧ ∀ v, F v = ⟨y, L v⟩

theorem IsMonoAt.comp {F : E → TangentBundle (closedModel n) M} (h : IsMonoAt F) (T : E' →ₗ[ℝ] E)
    (hT : Injective T) : IsMonoAt fun v => F (T v) := by
  obtain ⟨y, L, hL, hF⟩ := h
  exact ⟨y, L ∘ₗ T, hL.comp hT, fun v => hF _⟩

end Mono

theorem tangentMap_congr_of_eventuallyEq {E H E' H' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {V M : Type*} [TopologicalSpace V] [ChartedSpace H V] [TopologicalSpace M] [ChartedSpace H' M]
    {f g : V → M} {p : TangentBundle I V} (h : f =ᶠ[𝓝 p.proj] g) :
    tangentMap I J f p = tangentMap I J g p :=
  Bundle.TotalSpace.ext h.eq_of_nhds (heq_of_eq (DFunLike.congr_fun h.mfderiv_eq p.snd))

variable {d m n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]

local notation "𝕍" => HandleSphere (d + 1) × EuclideanSpace ℝ (Fin (m + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (m + 1))
local notation "𝕀" => tubeModel (d + 1) m

def capParT (b : Bool) (w : 𝔽 × 𝔽) : TangentBundle 𝕀 𝕍 :=
  tangentMap 𝓘(ℝ, 𝔽) 𝕀 (capPar b) ⟨w.1, w.2⟩

def capTangent (b : Bool) (p : TangentBundle 𝕀 𝕍) : 𝔽 × 𝔽 :=
  (capCoord b p.proj, (tangentMap 𝕀 𝓘(ℝ, 𝔽) (capCoord b) p).2)

def transT (w : 𝔽 × 𝔽) : 𝔽 × 𝔽 := (capTransition w.1, fderiv ℝ capTransition w.1 w.2)

theorem mdifferentiableAt_capPar (b : Bool) (w : 𝔽) :
    MDifferentiableAt 𝓘(ℝ, 𝔽) 𝕀 (capPar b) w :=
  (contMDiff_capPar b w).mdifferentiableAt (by simp)

theorem contMDiffAt_capCoord {b : Bool} {p : 𝕍} (hp : p ∈ capDomain b) :
    ContMDiffAt 𝕀 𝓘(ℝ, 𝔽) ∞ (capCoord b) p :=
  (contMDiffOn_capCoord b).contMDiffAt ((isOpen_capDomain b).mem_nhds hp)

theorem mdifferentiableAt_capCoord {b : Bool} {p : 𝕍} (hp : p ∈ capDomain b) :
    MDifferentiableAt 𝕀 𝓘(ℝ, 𝔽) (capCoord b) p :=
  (contMDiffAt_capCoord hp).mdifferentiableAt (by simp)

theorem continuous_capParT (b : Bool) : Continuous (capParT (d := d) (m := m) b) :=
  ((contMDiff_capPar b).continuous_tangentMap (by simp)).comp
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, 𝔽)).symm.continuous

theorem continuousOn_capTangent (b : Bool) :
    ContinuousOn (capTangent (d := d) (m := m) b) (TotalSpace.proj ⁻¹' capDomain b) := by
  have hu := (isOpen_capDomain (d := d) (m := m) b).uniqueMDiffOn (I := 𝕀)
  have h1 : ContinuousOn (tangentMap 𝕀 𝓘(ℝ, 𝔽) (capCoord b))
      (TotalSpace.proj ⁻¹' capDomain (d := d) (m := m) b) := by
    refine ((contMDiffOn_capCoord b).continuousOn_tangentMapWithin (by simp) hu).congr fun v hv => ?_
    exact (tangentMapWithin_eq_tangentMap ((isOpen_capDomain b).uniqueMDiffWithinAt hv)
      (mdifferentiableAt_capCoord hv)).symm
  have h2 := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, 𝔽)).continuous.comp_continuousOn h1
  exact h2

theorem capParT_capTangent {b : Bool} {p : TangentBundle 𝕀 𝕍} (hp : p.proj ∈ capDomain b) :
    capParT b (capTangent b p) = p := by
  have h1 := tangentMap_comp_at p (mdifferentiableAt_capPar b (capCoord b p.proj))
    (mdifferentiableAt_capCoord hp)
  have h2 : (capPar b ∘ capCoord b) =ᶠ[𝓝 p.proj] (id : 𝕍 → 𝕍) :=
    Filter.eventually_of_mem ((isOpen_capDomain b).mem_nhds hp) fun a ha => capPar_capCoord ha
  rw [tangentMap_congr_of_eventuallyEq h2, tangentMap_id] at h1
  exact h1.symm

theorem capTangent_capParT (b : Bool) (w : 𝔽 × 𝔽) : capTangent (m := m) b (capParT b w) = w := by
  have h1 := tangentMap_comp_at (I := 𝓘(ℝ, 𝔽)) (I'' := 𝓘(ℝ, 𝔽)) ⟨w.1, w.2⟩
    (mdifferentiableAt_capCoord (capPar_mem_capDomain (d := d) (m := m) b w.1))
    (mdifferentiableAt_capPar b w.1)
  have h2 : (capCoord b ∘ capPar b) = (id : 𝔽 → 𝔽) := funext (capCoord_capPar b)
  rw [h2, tangentMap_id] at h1
  exact Prod.ext (capCoord_capPar b w.1) (congrArg (fun q => q.2) h1.symm)

theorem injective_mfderiv_capPar (b : Bool) (w : 𝔽) :
    Injective (mfderiv 𝓘(ℝ, 𝔽) 𝕀 (capPar (d := d) (m := m) b) w) := by
  have h1 := mfderiv_comp w (mdifferentiableAt_capCoord (capPar_mem_capDomain (d := d) (m := m) b w))
    (mdifferentiableAt_capPar b w)
  have h2 : (capCoord b ∘ capPar b) = (id : 𝔽 → 𝔽) := funext (capCoord_capPar b)
  rw [h2, mfderiv_id] at h1
  intro u v huv
  have h3 := DFunLike.congr_fun h1 u
  have h4 := DFunLike.congr_fun h1 v
  change u = _ at h3
  change v = _ at h4
  exact h3.trans ((congrArg (mfderiv 𝕀 𝓘(ℝ, 𝔽) (capCoord b) (capPar b w)) huv).trans h4.symm)

theorem injective_mfderiv_capCoord {b : Bool} {p : 𝕍} (hp : p ∈ capDomain b) :
    Injective (mfderiv 𝕀 𝓘(ℝ, 𝔽) (capCoord b) p) := by
  have h1 := mfderiv_comp p (mdifferentiableAt_capPar b (capCoord b p))
    (mdifferentiableAt_capCoord hp)
  have h2 : (capPar b ∘ capCoord b) =ᶠ[𝓝 p] (id : 𝕍 → 𝕍) :=
    Filter.eventually_of_mem ((isOpen_capDomain b).mem_nhds hp) fun a ha => capPar_capCoord ha
  rw [h2.mfderiv_eq, mfderiv_id] at h1
  intro u v huv
  have h3 := DFunLike.congr_fun h1 u
  have h4 := DFunLike.congr_fun h1 v
  change u = _ at h3
  change v = _ at h4
  exact h3.trans ((congrArg (mfderiv 𝓘(ℝ, 𝔽) 𝕀 (capPar b) (capCoord b p)) huv).trans h4.symm)

theorem injective_fderiv_capTransition {w : 𝔽} (hw : w.1 ≠ 0) :
    Injective (fderiv ℝ (capTransition (d := d) (m := m)) w) := by
  have h1 := fderiv_comp w
    ((contDiffAt_capTransition (capTransition_fst_ne_zero hw)).differentiableAt (by simp))
    ((contDiffAt_capTransition hw).differentiableAt (by simp))
  have h2 : (capTransition ∘ capTransition : 𝔽 → 𝔽) = id := funext capTransition_capTransition
  rw [h2, fderiv_id] at h1
  intro u v huv
  have h3 := DFunLike.congr_fun h1 u
  have h4 := DFunLike.congr_fun h1 v
  change u = _ at h3
  change v = _ at h4
  exact h3.trans ((congrArg (fderiv ℝ capTransition (capTransition w)) huv).trans h4.symm)

theorem tangentMap_capTransition (w : 𝔽 × 𝔽) :
    tangentMap 𝓘(ℝ, 𝔽) 𝓘(ℝ, 𝔽) capTransition ⟨w.1, w.2⟩ = ⟨(transT w).1, (transT w).2⟩ := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  change mfderiv 𝓘(ℝ, 𝔽) 𝓘(ℝ, 𝔽) capTransition w.1 w.2 = fderiv ℝ capTransition w.1 w.2
  rw [mfderiv_eq_fderiv]
  rfl

theorem mdifferentiableAt_capTransition {w : 𝔽} (hw : w.1 ≠ 0) :
    MDifferentiableAt 𝓘(ℝ, 𝔽) 𝓘(ℝ, 𝔽) (capTransition (d := d) (m := m)) w :=
  (contDiffAt_capTransition hw).contMDiffAt.mdifferentiableAt (n := ∞) (by simp)

theorem capParT_transT (b : Bool) {w : 𝔽 × 𝔽} (hw : w.1.1 ≠ 0) :
    capParT (!b) (transT w) = capParT (m := m) b w := by
  have h1 := tangentMap_comp_at (I'' := 𝕀) (⟨w.1, w.2⟩ : TangentBundle 𝓘(ℝ, 𝔽) 𝔽)
    (mdifferentiableAt_capPar (!b) (capTransition w.1)) (mdifferentiableAt_capTransition hw)
  have h2 : (capPar (!b) ∘ capTransition) =ᶠ[𝓝 w.1] capPar (d := d) (m := m) b := by
    have ho : IsOpen {x : 𝔽 | x.1 ≠ 0} := isOpen_ne.preimage continuous_fst
    exact Filter.eventually_of_mem (ho.mem_nhds hw) fun x hx => capPar_capTransition b hx
  rw [tangentMap_congr_of_eventuallyEq
    (p := (⟨w.1, w.2⟩ : TangentBundle 𝓘(ℝ, 𝔽) 𝔽)) h2, tangentMap_capTransition] at h1
  exact h1.symm

def handleScale (u : ℝˣ) (b : Bool) : 𝔽 ≃L[ℝ] 𝔽 :=
  (ContinuousLinearEquiv.smulLeft (bif b then u⁻¹ else u)).prodCongr
    (ContinuousLinearEquiv.smulLeft u)

theorem handleScale_apply (u : ℝˣ) (b : Bool) (w : 𝔽) :
    handleScale (d := d) (m := m) u b w =
      (((bif b then u⁻¹ else u : ℝˣ) : ℝ) • w.1, (u : ℝ) • w.2) := rfl

theorem capTransition_handleScale (u : ℝˣ) (b : Bool) (w : 𝔽) :
    capTransition (handleScale u b w) = handleScale u (!b) (capTransition w) := by
  have key : ∀ (μ : ℝ), μ ≠ 0 → (‖μ • w.1‖ ^ 2)⁻¹ • μ • w.1 = μ⁻¹ • (‖w.1‖ ^ 2)⁻¹ • w.1 := by
    intro μ hμ
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, smul_smul, smul_smul]
    congr 1
    rw [mul_inv, sq μ, mul_inv]
    field_simp
  refine Prod.ext ?_ rfl
  have h : (((bif !b then u⁻¹ else u : ℝˣ) : ℝ)) = (((bif b then u⁻¹ else u : ℝˣ) : ℝ))⁻¹ := by
    cases b
    · exact Units.val_inv_eq_inv_val u
    · change (u : ℝ) = ((u⁻¹ : ℝˣ) : ℝ)⁻¹
      rw [Units.val_inv_eq_inv_val, inv_inv]
  change (‖((bif b then u⁻¹ else u : ℝˣ) : ℝ) • w.1‖ ^ 2)⁻¹ •
      ((bif b then u⁻¹ else u : ℝˣ) : ℝ) • w.1 =
    ((bif !b then u⁻¹ else u : ℝˣ) : ℝ) • (‖w.1‖ ^ 2)⁻¹ • w.1
  rw [h]
  exact key _ (Units.ne_zero _)

theorem handleScale_fst_ne_zero (u : ℝˣ) (b : Bool) {w : 𝔽} (hw : w.1 ≠ 0) :
    (handleScale u b w).1 ≠ 0 :=
  smul_ne_zero (Units.ne_zero (bif b then u⁻¹ else u)) hw

def handleChart (u : ℝˣ) (b : Bool) (w : 𝔽) : 𝕍 := capPar b (handleScale u b w)

def handleCoord (u : ℝˣ) (b : Bool) (p : 𝕍) : 𝔽 := (handleScale u b).symm (capCoord b p)

def handleChartT (u : ℝˣ) (b : Bool) (w : 𝔽 × 𝔽) : TangentBundle 𝕀 𝕍 :=
  capParT b (handleScale u b w.1, handleScale u b w.2)

def handleCoordT (u : ℝˣ) (b : Bool) (p : TangentBundle 𝕀 𝕍) : 𝔽 × 𝔽 :=
  ((handleScale u b).symm (capTangent b p).1, (handleScale u b).symm (capTangent b p).2)

theorem handleCoord_chart (u : ℝˣ) (b : Bool) (w : 𝔽) :
    handleCoord (m := m) u b (handleChart u b w) = w := by
  rw [handleCoord, handleChart, capCoord_capPar, ContinuousLinearEquiv.symm_apply_apply]

theorem handleChart_coord (u : ℝˣ) {b : Bool} {p : 𝕍} (hp : p ∈ capDomain b) :
    handleChart u b (handleCoord u b p) = p := by
  rw [handleChart, handleCoord, ContinuousLinearEquiv.apply_symm_apply, capPar_capCoord hp]

theorem handleChart_mem_capDomain (u : ℝˣ) (b : Bool) (w : 𝔽) :
    handleChart u b w ∈ capDomain (m := m) b :=
  capPar_mem_capDomain b _

theorem handleChartT_coordT (u : ℝˣ) {b : Bool} {p : TangentBundle 𝕀 𝕍}
    (hp : p.proj ∈ capDomain b) : handleChartT u b (handleCoordT u b p) = p := by
  simp only [handleChartT, handleCoordT, ContinuousLinearEquiv.apply_symm_apply]
  exact capParT_capTangent hp

theorem contMDiffOn_handleCoord (u : ℝˣ) (b : Bool) :
    ContMDiffOn 𝕀 𝓘(ℝ, 𝔽) ∞ (handleCoord (d := d) (m := m) u b) (capDomain b) :=
  (handleScale (d := d) (m := m) u b).symm.contDiff.contMDiff.comp_contMDiffOn
    (contMDiffOn_capCoord b)

theorem mdifferentiableAt_handleCoord (u : ℝˣ) {b : Bool} {p : 𝕍} (hp : p ∈ capDomain b) :
    MDifferentiableAt 𝕀 𝓘(ℝ, 𝔽) (handleCoord u b) p :=
  ((contMDiffOn_handleCoord u b).contMDiffAt ((isOpen_capDomain b).mem_nhds hp)).mdifferentiableAt
    (by simp)

theorem tangentMap_continuousLinearEquiv {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (L : E ≃L[ℝ] E') (x v : E) :
    tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E') L ⟨x, v⟩ = ⟨L x, L v⟩ := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') L x v = L v
  rw [mfderiv_eq_fderiv, L.fderiv]
  rfl

theorem tangentMap_handleCoord (u : ℝˣ) {b : Bool} {p : TangentBundle 𝕀 𝕍}
    (hp : p.proj ∈ capDomain b) :
    tangentMap 𝕀 𝓘(ℝ, 𝔽) (handleCoord u b) p =
      ⟨(handleCoordT u b p).1, (handleCoordT u b p).2⟩ := by
  have h := tangentMap_comp_at p (I'' := 𝓘(ℝ, 𝔽))
    ((handleScale (d := d) (m := m) u b).symm.differentiableAt.mdifferentiableAt
      (x := capCoord b p.proj))
    (mdifferentiableAt_capCoord hp)
  exact h.trans (tangentMap_continuousLinearEquiv (handleScale u b).symm _ _)

theorem continuous_handleChartT (u : ℝˣ) (b : Bool) :
    Continuous (handleChartT (d := d) (m := m) u b) :=
  (continuous_capParT b).comp
    (((handleScale (d := d) (m := m) u b).continuous.comp continuous_fst).prodMk
      ((handleScale (d := d) (m := m) u b).continuous.comp continuous_snd))

theorem continuousOn_handleCoordT (u : ℝˣ) (b : Bool) :
    ContinuousOn (handleCoordT (d := d) (m := m) u b) (TotalSpace.proj ⁻¹' capDomain b) := by
  have h : Continuous fun w : 𝔽 × 𝔽 =>
      ((handleScale u b).symm w.1, (handleScale u b).symm w.2) :=
    ((handleScale (d := d) (m := m) u b).symm.continuous.comp continuous_fst).prodMk
      ((handleScale (d := d) (m := m) u b).symm.continuous.comp continuous_snd)
  exact h.comp_continuousOn (continuousOn_capTangent b)

def capWindow (ε : ℝ) : Set 𝔽 := {w | ‖w.1‖ < 1 + ε ∧ ‖w.2‖ < ε}

theorem isOpen_capWindow (ε : ℝ) : IsOpen (capWindow (d := d) (m := m) ε) :=
  (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
    (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)

def capOverlap (ε : ℝ) : Set 𝔽 := {w | w.1 ≠ 0 ∧ w ∈ capWindow ε ∧ capTransition w ∈ capWindow ε}

theorem isOpen_capOverlap (ε : ℝ) : IsOpen (capOverlap (d := d) (m := m) ε) := by
  have ho : IsOpen {w : 𝔽 | w.1 ≠ 0} := isOpen_ne.preimage continuous_fst
  have hc : ContinuousOn (capTransition (d := d) (m := m)) {w : 𝔽 | w.1 ≠ 0} := fun w hw =>
    (contDiffAt_capTransition hw).continuousAt.continuousWithinAt
  have h := hc.isOpen_inter_preimage ho (isOpen_capWindow ε)
  have he : capOverlap (d := d) (m := m) ε =
      ({w : 𝔽 | w.1 ≠ 0} ∩ capTransition ⁻¹' capWindow ε) ∩ capWindow ε := by
    ext w
    exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
  rw [he]
  exact h.inter (isOpen_capWindow ε)

theorem handleCoord_transition (u : ℝˣ) {b : Bool} {p : 𝕍} (hp : p ∈ capDomain b)
    (h : (handleCoord u b p).1 ≠ 0) :
    p ∈ capDomain (!b) ∧ handleCoord u (!b) p = capTransition (handleCoord u b p) := by
  have h1 : handleChart u (!b) (capTransition (handleCoord u b p)) = p := by
    have h2 := handleScale_fst_ne_zero u b h
    rw [handleChart, ← capTransition_handleScale, capPar_capTransition b h2]
    exact handleChart_coord u hp
  refine ⟨h1 ▸ handleChart_mem_capDomain u (!b) _, ?_⟩
  conv_lhs => rw [← h1]
  exact handleCoord_chart u (!b) _

theorem handleChartT_transT (u : ℝˣ) (b : Bool) {w : 𝔽 × 𝔽} (hw : w.1.1 ≠ 0) :
    handleChartT (m := m) u (!b) (transT w) = handleChartT u b w := by
  have h2 := handleScale_fst_ne_zero u b hw
  have h3 : (fun x : 𝔽 => capTransition (handleScale u b x)) =
      fun x => handleScale u (!b) (capTransition x) :=
    funext fun x => capTransition_handleScale u b x
  have h4 := fderiv_comp w.1
    ((contDiffAt_capTransition h2).differentiableAt (by simp))
    (handleScale (d := d) (m := m) u b).differentiableAt
  have h5 := fderiv_comp w.1 (handleScale (d := d) (m := m) u (!b)).differentiableAt
    ((contDiffAt_capTransition hw).differentiableAt (by simp))
  rw [show (capTransition ∘ handleScale (d := d) (m := m) u b) =
    handleScale u (!b) ∘ capTransition from h3, h5, ContinuousLinearEquiv.fderiv,
    ContinuousLinearEquiv.fderiv] at h4
  have h6 : transT (handleScale u b w.1, handleScale u b w.2) =
      (handleScale u (!b) (transT w).1, handleScale u (!b) (transT w).2) :=
    Prod.ext (capTransition_handleScale u b w.1) (DFunLike.congr_fun h4 w.2).symm
  have h7 := capParT_transT (d := d) (m := m) b (w := (handleScale u b w.1, handleScale u b w.2)) h2
  rw [h6] at h7
  exact h7

theorem handleCoordT_transition (u : ℝˣ) {b : Bool} {p : TangentBundle 𝕀 𝕍}
    (hp : p.proj ∈ capDomain b) (h : (handleCoord u b p.proj).1 ≠ 0) :
    handleCoordT u (!b) p = transT (handleCoordT u b p) := by
  have h1 : handleChartT u (!b) (transT (handleCoordT u b p)) = p := by
    rw [handleChartT_transT u b h]
    exact handleChartT_coordT u hp
  conv_lhs => rw [← h1]
  simp only [handleCoordT, handleChartT, capTangent_capParT,
    ContinuousLinearEquiv.symm_apply_apply]

theorem capHeight_of_handleCoord_eq_zero (u : ℝˣ) {b : Bool} {p : 𝕍} (hp : p ∈ capDomain b)
    (h : (handleCoord u b p).1 = 0) : capHeight p = bif b then 1 else -1 := by
  have h0 : stereo d 1 (0 : 𝔼 d) = -pole d := by
    simp [stereo]
  have h1 : (handleScale u b (handleCoord u b p)).1 = 0 := by
    rw [handleScale_apply]
    exact (congrArg (_ • ·) h).trans (smul_zero _)
  conv_lhs => rw [← handleChart_coord u hp]
  change lastCoord d (capSign d b (stereo d 1 (handleScale u b (handleCoord u b p)).1)) = _
  rw [h1, h0]
  cases b
  · rw [lastCoord_capSign_false, map_neg, lastCoord_single]
    rfl
  · rw [lastCoord_capSign_true, map_neg, lastCoord_single, neg_neg]
    rfl

def handleRegion (u : ℝˣ) (ε : ℝ) (b : Bool) : Set 𝕍 :=
  {p | p ∈ capDomain b ∧ handleCoord u b p ∈ capWindow ε}

theorem isOpen_handleRegion (u : ℝˣ) (ε : ℝ) (b : Bool) :
    IsOpen (handleRegion (d := d) (m := m) u ε b) :=
  (contMDiffOn_handleCoord u b).continuousOn.isOpen_inter_preimage (isOpen_capDomain b)
    (isOpen_capWindow ε)

theorem handleRegion_cover {u : ℝˣ} (hu : 0 < (u : ℝ)) {ε : ℝ} (hε : 0 < ε) {p : 𝕍}
    (hp : p ∈ capTube ((u : ℝ) * ε)) :
    p ∈ handleRegion u ε false ∨ p ∈ handleRegion u ε true := by
  have h2 : ∀ b, ‖(handleCoord u b p).2‖ < ε := by
    intro b
    change ‖((u⁻¹ : ℝˣ) : ℝ) • p.2‖ < ε
    rw [norm_smul, Units.val_inv_eq_inv_val, norm_inv, Real.norm_of_nonneg hu.le,
      inv_mul_lt_iff₀ hu]
    exact hp
  have key : ∀ b, p ∈ capDomain b → ‖(handleCoord u b p).1‖ ≤ 1 → p ∈ handleRegion u ε b :=
    fun b hb h1 => ⟨hb, h1.trans_lt (lt_add_of_pos_right _ hε), h2 b⟩
  by_cases h : p ∈ capDomain false
  · rcases le_or_gt ‖(handleCoord u false p).1‖ 1 with h1 | h1
    · exact Or.inl (key false h h1)
    obtain ⟨h3, h4⟩ := handleCoord_transition u h (norm_pos_iff.1 (one_pos.trans h1))
    refine Or.inr (key true h3 ?_)
    rw [show (true : Bool) = !false from rfl, h4, norm_capTransition_fst]
    exact inv_le_one_of_one_le₀ h1.le
  have h1 : 1 ≤ lastCoord d p.1.1 := not_lt.1 h
  have h3 : p ∈ capDomain true := by
    change lastCoord d (capSign d true p.1.1) < 1
    rw [lastCoord_capSign_true]
    linarith
  refine Or.inr (key true h3 ?_)
  have h4 : initCoords d p.1.1 = 0 := by
    have h5 := norm_sq_init_last p.1.1
    rw [mem_sphere_zero_iff_norm.1 p.1.2] at h5
    have h6 : ‖initCoords d p.1.1‖ ^ 2 = 0 :=
      le_antisymm (by nlinarith) (sq_nonneg _)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h6)
  have h7 : (capCoord true p).1 = 0 := by
    change unstereo d 1 (lastFlip d p.1.1) = 0
    rw [unstereo, initCoords_lastFlip, h4, smul_zero]
  have h8 : (handleCoord u true p).1 = 0 := by
    change (((u⁻¹)⁻¹ : ℝˣ) : ℝ) • (capCoord true p).1 = 0
    rw [h7, smul_zero]
  rw [h8, norm_zero]
  exact zero_le_one

def handleLow (u : ℝˣ) (p : 𝕍) : Prop := p ∈ capDomain false ∧ ‖(handleCoord u false p).1‖ ≤ 1

open Classical in
def handleGlue {X : Type*} (u : ℝˣ) (a c : 𝔽 → X) (p : 𝕍) : X :=
  if handleLow u p then a (handleCoord u false p) else c (handleCoord u true p)

open Classical in
def handleGlueT {X : Type*} (u : ℝˣ) (a c : 𝔽 × 𝔽 → X) (p : TangentBundle 𝕀 𝕍) : X :=
  if handleLow u p.proj then a (handleCoordT u false p) else c (handleCoordT u true p)

theorem handle_low_cases (u : ℝˣ) {ε : ℝ} {p : 𝕍} (hp : p ∈ handleRegion u ε false)
    (h : ¬handleLow u p) : (handleCoord u false p).1 ≠ 0 ∧ p ∈ capDomain true ∧
      handleCoord u true p = capTransition (handleCoord u false p) ∧
      handleCoord u true p ∈ capOverlap ε := by
  have h1 : 1 < ‖(handleCoord u false p).1‖ := not_le.1 fun hc => h ⟨hp.1, hc⟩
  have h2 : (handleCoord u false p).1 ≠ 0 := norm_pos_iff.1 (one_pos.trans h1)
  have h3 := handleCoord_transition u hp.1 h2
  have h4 : p ∈ capDomain true := h3.1
  have h5 : handleCoord u true p = capTransition (handleCoord u false p) := h3.2
  refine ⟨h2, h4, h5, ?_, ?_, ?_⟩
  · rw [h5]
    exact capTransition_fst_ne_zero h2
  · rw [h5]
    refine ⟨?_, hp.2.2⟩
    rw [norm_capTransition_fst]
    exact (inv_lt_one_of_one_lt₀ h1).trans_le
      (le_add_of_nonneg_right ((norm_nonneg _).trans hp.2.2.le))
  · rw [h5, capTransition_capTransition]
    exact hp.2

theorem handle_high_cases (u : ℝˣ) {ε : ℝ} {p : 𝕍} (hp : p ∈ handleRegion u ε true)
    (h : handleLow u p) : (handleCoord u true p).1 ≠ 0 ∧
      handleCoord u false p = capTransition (handleCoord u true p) ∧
      handleCoord u true p ∈ capOverlap ε := by
  have h1 : (handleCoord u true p).1 ≠ 0 := by
    intro h0
    by_cases h2 : (handleCoord u false p).1 = 0
    · have h3 := capHeight_of_handleCoord_eq_zero u h.1 h2
      have h4 := capHeight_of_handleCoord_eq_zero u hp.1 h0
      have h5 : (-1 : ℝ) = 1 := h3.symm.trans h4
      norm_num at h5
    · have h3 : handleCoord u true p = capTransition (handleCoord u false p) :=
        (handleCoord_transition u h.1 h2).2
      exact capTransition_fst_ne_zero h2 (h3 ▸ h0)
  have h3 : handleCoord u false p = capTransition (handleCoord u true p) :=
    (handleCoord_transition u hp.1 h1).2
  refine ⟨h1, h3, h1, hp.2, ?_⟩
  rw [← h3]
  exact ⟨h.2.trans_lt (lt_add_of_pos_right _ ((norm_nonneg _).trans_lt hp.2.2)),
    h3 ▸ hp.2.2⟩

theorem handleGlue_of_low {X : Type*} {u : ℝˣ} {a c : 𝔽 → X} {ε : ℝ}
    (hc : ∀ x ∈ capOverlap ε, c x = a (capTransition x)) {p : 𝕍}
    (hp : p ∈ handleRegion u ε false) : handleGlue u a c p = a (handleCoord u false p) := by
  by_cases h : handleLow u p
  · exact ite_eq_left h
  obtain ⟨-, -, h1, h2⟩ := handle_low_cases u hp h
  rw [handleGlue, ite_eq_right h, hc _ h2, h1, capTransition_capTransition]

theorem handleGlue_of_high {X : Type*} {u : ℝˣ} {a c : 𝔽 → X} {ε : ℝ}
    (hc : ∀ x ∈ capOverlap ε, c x = a (capTransition x)) {p : 𝕍}
    (hp : p ∈ handleRegion u ε true) : handleGlue u a c p = c (handleCoord u true p) := by
  by_cases h : handleLow u p
  swap
  · exact ite_eq_right h
  obtain ⟨-, h1, h2⟩ := handle_high_cases u hp h
  rw [handleGlue, ite_eq_left h, hc _ h2, h1]

theorem handleGlueT_of_low {X : Type*} {u : ℝˣ} {a c : 𝔽 × 𝔽 → X} {ε : ℝ}
    (hc : ∀ w : 𝔽 × 𝔽, w.1 ∈ capOverlap ε → c w = a (transT w)) {p : TangentBundle 𝕀 𝕍}
    (hp : p.proj ∈ handleRegion u ε false) : handleGlueT u a c p = a (handleCoordT u false p) := by
  by_cases h : handleLow u p.proj
  · exact ite_eq_left h
  obtain ⟨h0, h3, h1, h2⟩ := handle_low_cases u hp h
  have h4 : handleCoordT u false p = transT (handleCoordT u true p) :=
    handleCoordT_transition u (b := true) h3
      (h1 ▸ capTransition_fst_ne_zero h0)
  have h5 : (handleCoordT u true p).1 = handleCoord u true p.proj := rfl
  rw [handleGlueT, ite_eq_right h, hc _ (h5 ▸ h2), h4]

theorem handleGlueT_of_high {X : Type*} {u : ℝˣ} {a c : 𝔽 × 𝔽 → X} {ε : ℝ}
    (hc : ∀ w : 𝔽 × 𝔽, w.1 ∈ capOverlap ε → c w = a (transT w)) {p : TangentBundle 𝕀 𝕍}
    (hp : p.proj ∈ handleRegion u ε true) : handleGlueT u a c p = c (handleCoordT u true p) := by
  by_cases h : handleLow u p.proj
  swap
  · exact ite_eq_right h
  obtain ⟨h0, -, h2⟩ := handle_high_cases u hp h
  have h4 : handleCoordT u false p = transT (handleCoordT u true p) :=
    handleCoordT_transition u (b := true) hp.1 h0
  have h5 : (handleCoordT u true p).1 = handleCoord u true p.proj := rfl
  rw [handleGlueT, ite_eq_left h, hc _ (h5 ▸ h2), h4]

theorem continuousOn_handleGlueT {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {u : ℝˣ} (hu : 0 < (u : ℝ)) {a c : Z → 𝔽 × 𝔽 → X} {ε : ℝ} (hε : 0 < ε) {T : Set Z}
    (ha : ContinuousOn (fun w : Z × (𝔽 × 𝔽) => a w.1 w.2) (T ×ˢ (capWindow ε ×ˢ univ)))
    (hc : ContinuousOn (fun w : Z × (𝔽 × 𝔽) => c w.1 w.2) (T ×ˢ (capWindow ε ×ˢ univ)))
    (h : ∀ z ∈ T, ∀ w : 𝔽 × 𝔽, w.1 ∈ capOverlap ε → c z w = a z (transT w)) :
    ContinuousOn (fun w : Z × TangentBundle 𝕀 𝕍 => handleGlueT u (a w.1) (c w.1) w.2)
      (T ×ˢ (TotalSpace.proj ⁻¹' capTube ((u : ℝ) * ε))) := by
  have hproj : Continuous fun w : Z × TangentBundle 𝕀 𝕍 => w.2.proj :=
    (FiberBundle.continuous_proj _ _).comp continuous_snd
  have key : ∀ (b : Bool) (e : Z → 𝔽 × 𝔽 → X),
      ContinuousOn (fun w : Z × (𝔽 × 𝔽) => e w.1 w.2) (T ×ˢ (capWindow ε ×ˢ univ)) →
      ContinuousOn (fun w : Z × TangentBundle 𝕀 𝕍 => e w.1 (handleCoordT u b w.2))
        (T ×ˢ (TotalSpace.proj ⁻¹' handleRegion u ε b)) := by
    intro b e he
    have h1 : ContinuousOn (fun w : Z × TangentBundle 𝕀 𝕍 => (w.1, handleCoordT u b w.2))
        (T ×ˢ (TotalSpace.proj ⁻¹' handleRegion u ε b)) :=
      continuousOn_fst.prodMk ((continuousOn_handleCoordT u b).comp continuousOn_snd
        fun w hw => hw.2.1)
    exact he.comp h1 fun w hw => ⟨hw.1, hw.2.2, mem_univ _⟩
  intro w hw
  have lift : ∀ (b : Bool) (e : Z → 𝔽 × 𝔽 → X), w.2.proj ∈ handleRegion u ε b →
      ContinuousOn (fun w : Z × (𝔽 × 𝔽) => e w.1 w.2) (T ×ˢ (capWindow ε ×ˢ univ)) →
      (∀ z : Z × TangentBundle 𝕀 𝕍, z.1 ∈ T → z.2.proj ∈ handleRegion u ε b →
        handleGlueT u (a z.1) (c z.1) z.2 = e z.1 (handleCoordT u b z.2)) →
      ContinuousWithinAt (fun w : Z × TangentBundle 𝕀 𝕍 => handleGlueT u (a w.1) (c w.1) w.2)
        (T ×ˢ (TotalSpace.proj ⁻¹' capTube ((u : ℝ) * ε))) w := by
    intro b e hb he heq
    have ho : IsOpen {w : Z × TangentBundle 𝕀 𝕍 | w.2.proj ∈ handleRegion u ε b} :=
      (isOpen_handleRegion u ε b).preimage hproj
    refine (continuousWithinAt_inter (ho.mem_nhds hb)).1 ?_
    have h2 : ContinuousWithinAt (fun w : Z × TangentBundle 𝕀 𝕍 =>
        handleGlueT u (a w.1) (c w.1) w.2) (T ×ˢ (TotalSpace.proj ⁻¹' handleRegion u ε b)) w :=
      (key b e he w ⟨hw.1, hb⟩).congr (fun z hz => heq z hz.1 hz.2) (heq w hw.1 hb)
    exact h2.mono fun z hz => ⟨hz.1.1, hz.2⟩
  rcases handleRegion_cover hu hε hw.2 with hl | hh
  · exact lift false a hl ha fun z hz hr => handleGlueT_of_low (h z.1 hz) hr
  · exact lift true c hh hc fun z hz hr => handleGlueT_of_high (h z.1 hz) hr

theorem isMonoAt_handleCoordT {a : 𝔽 × 𝔽 → TangentBundle (closedModel n) M} (u : ℝˣ) {b : Bool}
    {p : 𝕍} (hp : p ∈ capDomain b) (ha : IsMonoAt fun v => a (handleCoord u b p, v)) :
    IsMonoAt fun X : 𝔽 => a (handleCoordT u b (⟨p, X⟩ : TangentBundle 𝕀 𝕍)) :=
  ha.comp ((handleScale (d := d) (m := m) u b).symm.toLinearEquiv.toLinearMap ∘ₗ
    (mfderiv 𝕀 𝓘(ℝ, 𝔽) (capCoord b) p).toLinearMap)
    ((handleScale u b).symm.injective.comp (injective_mfderiv_capCoord hp))

theorem isMonoAt_handleGlueT {u : ℝˣ} (hu : 0 < (u : ℝ))
    {a c : 𝔽 × 𝔽 → TangentBundle (closedModel n) M} {ε : ℝ} (hε : 0 < ε)
    (ha : ∀ x ∈ capWindow (d := d) (m := m) ε, IsMonoAt fun v => a (x, v))
    (hc : ∀ x ∈ capWindow (d := d) (m := m) ε, IsMonoAt fun v => c (x, v))
    (h : ∀ w : 𝔽 × 𝔽, w.1 ∈ capOverlap ε → c w = a (transT w))
    {p : 𝕍} (hp : p ∈ capTube ((u : ℝ) * ε)) :
    IsMonoAt fun X : 𝔽 => handleGlueT u a c (⟨p, X⟩ : TangentBundle 𝕀 𝕍) := by
  rcases handleRegion_cover hu hε hp with hl | hh
  · have h1 : (fun X : 𝔽 => handleGlueT u a c (⟨p, X⟩ : TangentBundle 𝕀 𝕍)) =
        fun X : 𝔽 => a (handleCoordT u false (⟨p, X⟩ : TangentBundle 𝕀 𝕍)) :=
      funext fun X => handleGlueT_of_low h hl
    rw [h1]
    exact isMonoAt_handleCoordT u hl.1 (ha _ hl.2)
  · have h1 : (fun X : 𝔽 => handleGlueT u a c (⟨p, X⟩ : TangentBundle 𝕀 𝕍)) =
        fun X : 𝔽 => c (handleCoordT u true (⟨p, X⟩ : TangentBundle 𝕀 𝕍)) :=
      funext fun X => handleGlueT_of_high h hh
    rw [h1]
    exact isMonoAt_handleCoordT u hh.1 (hc _ hh.2)

end Novikov.WallSurgery
