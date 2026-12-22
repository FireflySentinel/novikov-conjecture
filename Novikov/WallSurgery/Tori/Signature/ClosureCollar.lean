module

public import Novikov.SmoothStructure.Collar.Boundary
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Geometry.Manifold.Algebra.Structures

@[expose] public section

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open Novikov.HomotopySphere
open SmoothCobordism (closedModel)

def bandCutoff (α β x : ℝ) : ℝ := Real.smoothTransition ((β ^ 2 - x ^ 2) / (β ^ 2 - α ^ 2))

theorem contDiff_bandCutoff (α β : ℝ) : ContDiff ℝ ∞ (bandCutoff α β) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)

theorem bandCutoff_eq_one {α β x : ℝ} (h : α ^ 2 < β ^ 2) (hx : x ^ 2 ≤ α ^ 2) :
    bandCutoff α β x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [one_le_div (by linarith)]
  linarith

theorem sq_lt_of_bandCutoff_ne_zero {α β x : ℝ} (h : α ^ 2 < β ^ 2) (hx : bandCutoff α β x ≠ 0) :
    x ^ 2 < β ^ 2 := by
  by_contra hn
  refine hx (Real.smoothTransition.zero_of_nonpos ?_)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

theorem coordinate_derivative_pos {b : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace (b + 1)) M] [IsManifold (manifoldModel (b + 1)) ∞ M]
    {p : M} (hp : p ∈ (manifoldModel (b + 1)).boundary M) {f : M → ℝ}
    (hf : ContMDiffAt (manifoldModel (b + 1)) 𝓘(ℝ, ℝ) ∞ f p) (hf0 : ∀ᶠ q in 𝓝 p, 0 ≤ f q)
    (hfb : ∀ᶠ q in 𝓝 p, q ∈ (manifoldModel (b + 1)).boundary M → f q = 0)
    {c : ℝ → M} (hc0 : c 0 = p) (hcc : ContinuousWithinAt c (Ici 0) 0)
    (hcd : DifferentiableWithinAt ℝ (extChartAt (manifoldModel (b + 1)) p ∘ c) (Ici 0) 0)
    (hfc : ∀ᶠ t in 𝓝[Ici 0] 0, f (c t) = t) :
    0 < fderivWithin ℝ (f ∘ (extChartAt (manifoldModel (b + 1)) p).symm) (closedHalfSpace b)
      (extChartAt (manifoldModel (b + 1)) p p) (Pi.single 0 1) := by
  set ψ := extChartAt (manifoldModel (b + 1)) p with hψ
  set y₀ := ψ p with hy₀
  set e₀ : Fin (b + 1) → ℝ := Pi.single 0 1 with he₀
  have hy₀0 : y₀ 0 = 0 := coordinate_extChartAt_eq_zero (mem_extChartAt_source p) hp
  have hψp : ψ.symm y₀ = p := extChartAt_to_inv p
  have hH : y₀ ∈ closedHalfSpace b := hy₀0.ge
  have huniq : UniqueDiffWithinAt ℝ (closedHalfSpace b) y₀ := by
    have h := uniqueDiffOn_closedHalfSpace_inter (n := b) isOpen_univ
    rw [inter_univ] at h
    exact h y₀ hH
  have htarget : ψ.target ∈ 𝓝[closedHalfSpace b] y₀ := by
    have h := extChartAt_target_mem_nhdsWithin (I := manifoldModel (b + 1)) p
    rwa [range_manifoldModel] at h
  have hsymm : ContinuousWithinAt ψ.symm (closedHalfSpace b) y₀ :=
    ((continuousOn_extChartAt_symm p) y₀ (mem_extChartAt_target p)).mono_of_mem_nhdsWithin htarget
  have hd : DifferentiableWithinAt ℝ (f ∘ ψ.symm) (closedHalfSpace b) y₀ := by
    have h₁ := contMDiffWithinAt_extChartAt_symm_target (I := manifoldModel (b + 1)) (n := ∞) p
      (mem_extChartAt_target p)
    rw [← hψ, ← hy₀] at h₁
    have h₂ := (hψp.symm ▸ hf : ContMDiffAt _ _ ∞ f (ψ.symm y₀)).comp_contMDiffWithinAt y₀ h₁
    exact (h₂.contDiffWithinAt.differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin htarget
  set D := fderivWithin ℝ (f ∘ ψ.symm) (closedHalfSpace b) y₀ with hD
  have hDd : HasFDerivWithinAt (f ∘ ψ.symm) D (closedHalfSpace b) y₀ := hd.hasFDerivWithinAt
  have hfp : f p = 0 := hfb.self_of_nhds hp
  have tangent : ∀ v : Fin (b + 1) → ℝ, v 0 = 0 → D v = 0 := by
    intro v hv
    have line : HasDerivAt (fun t : ℝ => y₀ + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y₀
    have mem : ∀ t : ℝ, y₀ + t • v ∈ closedHalfSpace b := fun t => by
      change 0 ≤ (y₀ + t • v) 0
      rw [Pi.add_apply, Pi.smul_apply, hv, smul_zero, add_zero, hy₀0]
    have lc : Tendsto (fun t : ℝ => y₀ + t • v) (𝓝 0) (𝓝[closedHalfSpace b] y₀) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall mem⟩
      have h := line.continuousAt.tendsto
      simpa using h
    have zero : (f ∘ ψ.symm) ∘ (fun t : ℝ => y₀ + t • v) =ᶠ[𝓝 0] fun _ => 0 := by
      have h₁ : ∀ᶠ y in 𝓝[closedHalfSpace b] y₀,
          ψ.symm y ∈ (manifoldModel (b + 1)).boundary M → f (ψ.symm y) = 0 :=
        hsymm.tendsto.eventually (hψp.symm ▸ hfb)
      have h₂ : ∀ᶠ y in 𝓝[closedHalfSpace b] y₀, y ∈ ψ.target := htarget
      filter_upwards [lc.eventually h₁, lc.eventually h₂] with t ht ht'
      refine ht ?_
      have hs := ψ.map_target ht'
      rw [hψ, extChartAt_source] at hs
      refine (mem_boundary_iff_coordinate (chart_mem_atlas _ p) hs).2 ?_
      have e : ψ (ψ.symm (y₀ + t • v)) 0 = (y₀ + t • v) 0 := by rw [ψ.right_inv ht']
      rw [Pi.add_apply, Pi.smul_apply, hv, smul_zero, add_zero, hy₀0] at e
      exact e
    have h₃ := (show HasFDerivWithinAt (f ∘ ψ.symm) D (closedHalfSpace b)
      ((fun t : ℝ => y₀ + t • v) 0) by simpa using hDd).comp_hasDerivWithinAt (x := (0 : ℝ))
        (s := univ) (line.hasDerivWithinAt) fun t _ => mem t
    rw [hasDerivWithinAt_univ] at h₃
    exact h₃.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq zero)
  have nonzero : D ≠ 0 := by
    intro h0
    have h₁ : MapsTo (ψ ∘ c) (Ici 0 ∩ c ⁻¹' ψ.source) (closedHalfSpace b) := fun t ht => by
      have h := ψ.map_source ht.2
      rw [hψ, extChartAt_target, range_manifoldModel] at h
      exact h.2
    have nhds : c ⁻¹' ψ.source ∈ 𝓝[Ici 0] (0 : ℝ) :=
      hcc.preimage_mem_nhdsWithin ((isOpen_extChartAt_source p).mem_nhds
        (hc0.symm ▸ mem_extChartAt_source p))
    have h₂ : HasDerivWithinAt (ψ ∘ c) (derivWithin (ψ ∘ c) (Ici 0) 0)
        (Ici 0 ∩ c ⁻¹' ψ.source) 0 := hcd.hasDerivWithinAt.mono inter_subset_left
    have e0 : (ψ ∘ c) 0 = y₀ := by rw [comp_apply, hc0]
    have h₃ := (show HasFDerivWithinAt (f ∘ ψ.symm) D (closedHalfSpace b) ((ψ ∘ c) 0) by
      rw [e0]; exact hDd).comp_hasDerivWithinAt (x := (0 : ℝ)) h₂ h₁
    have h₄ : HasDerivWithinAt (fun t : ℝ => t) (D (derivWithin (ψ ∘ c) (Ici 0) 0))
        (Ici 0 ∩ c ⁻¹' ψ.source) 0 := by
      refine h₃.congr_of_eventuallyEq ?_ ?_
      · have h₅ : ∀ᶠ t in 𝓝[Ici 0 ∩ c ⁻¹' ψ.source] (0 : ℝ), f (c t) = t :=
          nhdsWithin_mono _ inter_subset_left hfc
        have h₆ : ∀ᶠ t in 𝓝[Ici 0 ∩ c ⁻¹' ψ.source] (0 : ℝ), t ∈ Ici 0 ∩ c ⁻¹' ψ.source :=
          self_mem_nhdsWithin
        filter_upwards [h₅, h₆] with t ht ht'
        change t = f (ψ.symm (ψ (c t)))
        rw [ψ.left_inv ht'.2, ht]
      · change (0 : ℝ) = f (ψ.symm (ψ (c 0)))
        rw [hc0, ψ.left_inv (mem_extChartAt_source p), hfp]
    have uniq : UniqueDiffWithinAt ℝ (Ici 0 ∩ c ⁻¹' ψ.source) (0 : ℝ) := by
      have h := (uniqueDiffOn_Ici (0 : ℝ)) 0 self_mem_Ici
      exact h.mono_nhds (nhdsWithin_le_of_mem (inter_mem self_mem_nhdsWithin nhds))
    have h₇ := uniq.eq_deriv _ h₄ (hasDerivWithinAt_id (0 : ℝ) _)
    rw [h0] at h₇
    exact zero_ne_one h₇
  have nonneg : 0 ≤ D e₀ := by
    have line : HasDerivAt (fun t : ℝ => y₀ + t • e₀) e₀ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₀).const_add y₀
    have mem : MapsTo (fun t : ℝ => y₀ + t • e₀) (Ici 0) (closedHalfSpace b) := fun t ht => by
      change 0 ≤ (y₀ + t • e₀) 0
      rw [Pi.add_apply, Pi.smul_apply, he₀, Pi.single_eq_same, smul_eq_mul, mul_one, hy₀0,
        zero_add]
      exact ht
    have h₃ := (show HasFDerivWithinAt (f ∘ ψ.symm) D (closedHalfSpace b)
      ((fun t : ℝ => y₀ + t • e₀) 0) by simpa using hDd).comp_hasDerivWithinAt (x := (0 : ℝ))
        (s := Ici 0) line.hasDerivWithinAt mem
    have h₄ := hasDerivWithinAt_iff_tendsto_slope.1 h₃
    rw [Ici_sdiff_left] at h₄
    refine ge_of_tendsto h₄ ?_
    have lc : Tendsto (fun t : ℝ => y₀ + t • e₀) (𝓝[>] 0) (𝓝[closedHalfSpace b] y₀) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h := line.continuousAt.tendsto
        simp only [zero_smul, add_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mem (le_of_lt ht)
    have h₅ : ∀ᶠ y in 𝓝[closedHalfSpace b] y₀, 0 ≤ f (ψ.symm y) :=
      hsymm.tendsto.eventually (hψp.symm ▸ hf0)
    filter_upwards [lc.eventually h₅, self_mem_nhdsWithin] with t ht ht'
    rw [slope_def_field]
    refine div_nonneg ?_ (by rw [sub_zero]; exact le_of_lt ht')
    change 0 ≤ f (ψ.symm (y₀ + t • e₀)) - f (ψ.symm (y₀ + (0 : ℝ) • e₀))
    rw [zero_smul, add_zero, hψp, hfp, sub_zero]
    exact ht
  refine lt_of_le_of_ne nonneg fun h => nonzero ?_
  refine ContinuousLinearMap.ext fun v => ?_
  have e : v = v 0 • e₀ + (v - v 0 • e₀) := by abel
  have t : (v - v 0 • e₀) 0 = 0 := by
    rw [Pi.sub_apply, Pi.smul_apply, he₀, Pi.single_eq_same, smul_eq_mul, mul_one, sub_self]
  rw [zero_apply, e, map_add, map_smul, tangent _ t, ← h, smul_zero, add_zero]

theorem exists_collar_germ {b : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (ManifoldHalfSpace (b + 1)) M] [IsManifold (manifoldModel (b + 1)) ∞ M]
    [Nonempty ((manifoldModel (b + 1)).boundary M)] {F H : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace H] (IP : ModelWithCorners ℝ F H) {P : Type}
    [TopologicalSpace P] [ChartedSpace H P]
    (γ : P × ℝ × EuclideanHalfSpace 1 → M) {α0 : ℝ} (hα : 0 < α0) {K : Set P} (hK : IsCompact K)
    (hKp : ∀ p, ∃ p' ∈ K, ∀ θ s, γ (p, θ, s) = γ (p', θ, s))
    (hγ : ∀ z : P × ℝ × EuclideanHalfSpace 1, |z.2.1| < α0 → z.2.2.1 0 < α0 →
      IsLocalDiffeomorphAt (IP.prod (𝓘(ℝ).prod (𝓡∂ 1))) (manifoldModel (b + 1)) ∞ γ z)
    (hb : ∀ z : P × ℝ × EuclideanHalfSpace 1, |z.2.1| < α0 → z.2.2.1 0 < α0 →
      (γ z ∈ (manifoldModel (b + 1)).boundary M ↔ z.2.2.1 0 = 0))
    (hu : ∀ z z' : P × ℝ × EuclideanHalfSpace 1, |z.2.1| < α0 → z.2.2.1 0 < α0 →
      |z'.2.1| < α0 → z'.2.2.1 0 < α0 → γ z = γ z' → z.2.1 = z'.2.1 ∧ z.2.2 = z'.2.2 ∧
        ∀ s : EuclideanHalfSpace 1, s.1 0 < α0 → γ (z.1, z.2.1, s) = γ (z'.1, z.2.1, s)) :
    ∃ (κ : (manifoldModel (b + 1)).boundary M × EuclideanHalfSpace 1 → M) (ε : ℝ),
      0 < ε ∧ ε < α0 ∧
      (∀ v : (manifoldModel (b + 1)).boundary M × EuclideanHalfSpace 1, v.2.1 0 < ε →
        IsLocalDiffeomorphAt ((closedModel b).prod (𝓡∂ 1)) (manifoldModel (b + 1)) ∞ κ v) ∧
      InjOn κ {v | v.2.1 0 < ε} ∧
      (∀ x, κ (x, halfLine 0 le_rfl) = x) ∧
      ∀ p θ (s : EuclideanHalfSpace 1)
        (h : γ (p, θ, halfLine 0 le_rfl) ∈ (manifoldModel (b + 1)).boundary M),
        |θ| ≤ ε → s.1 0 < ε → κ (⟨γ (p, θ, halfLine 0 le_rfl), h⟩, s) = γ (p, θ, s) := by
  classical
  have : CompactSpace ((manifoldModel (b + 1)).boundary M) :=
    isCompact_iff_compactSpace.1 (Collaring.isClosed_manifoldBoundary).isCompact
  set i : (manifoldModel (b + 1)).boundary M → M := Subtype.val with hival
  have hi : Manifold.IsSmoothEmbedding (closedModel b) (manifoldModel (b + 1)) ∞ i :=
    Collaring.boundary_isSmoothEmbedding
  have hbr : range i ⊆ (manifoldModel (b + 1)).boundary M := by
    rintro _ ⟨x, rfl⟩
    exact x.2
  set z0 : EuclideanHalfSpace 1 := halfLine 0 le_rfl with hz0
  have z00 : z0.1 0 = 0 := rfl
  have z0α : z0.1 0 < α0 := by
    rw [z00]
    exact hα
  have max0 : halfLine (max (0 : ℝ) 0) (le_max_right _ _) = z0 :=
    Subtype.ext (congrArg timeCoordinate (max_self (0 : ℝ)))
  have hcont : Continuous fun t : ℝ => halfLine (max t 0) (le_max_right _ _) :=
    Continuous.subtype_mk (contMDiff_timeCoordinate.continuous.comp
      (continuous_id.max continuous_const)) _
  have zz : ∀ s : EuclideanHalfSpace 1, s.1 0 = 0 → s = z0 := fun s hs => by
    refine Subtype.ext (PiLp.ext fun j => ?_)
    rw [Subsingleton.elim j 0, hs]
    rfl
  have coordmax : ∀ s : EuclideanHalfSpace 1, halfLine (max (s.1 0) 0) (le_max_right _ _) = s :=
    fun s => by
      refine Subtype.ext (PiLp.ext fun j => ?_)
      rw [Subsingleton.elim j 0]
      exact max_eq_left s.2
  set R : Set (P × ℝ × EuclideanHalfSpace 1) := {z | |z.2.1| < α0 ∧ z.2.2.1 0 < α0} with hR
  have sc : Continuous fun s : EuclideanHalfSpace 1 => s.1 0 :=
    contMDiff_halfLineCoordinate.continuous
  have Ro : IsOpen R :=
    (isOpen_lt (continuous_abs.comp (continuous_fst.comp continuous_snd))
      continuous_const).inter (isOpen_lt (sc.comp (continuous_snd.comp continuous_snd))
      continuous_const)
  have γc : ContinuousOn γ R := fun z hz =>
    (hγ z hz.1 hz.2).contMDiffAt.continuousAt.continuousWithinAt
  set I : Set M := γ '' R with hI
  have inv : ∀ z (hz : z ∈ R), ∀ᶠ w in 𝓝 (γ z), (hγ z hz.1 hz.2).localInverse w ∈ R ∧
      γ ((hγ z hz.1 hz.2).localInverse w) = w := by
    intro z hz
    set d := hγ z hz.1 hz.2 with hd
    have h₁ : ∀ᶠ w in 𝓝 (γ z), d.localInverse w ∈ R := by
      have c := d.contMDiffAt_localInverse.continuousAt
      have e : d.localInverse (γ z) = z := d.localInverse_left_inv d.localInverse_mem_target
      exact c.preimage_mem_nhds (by rw [e]; exact Ro.mem_nhds hz)
    filter_upwards [h₁, d.localInverse_eventuallyEq_right] with w hw hw'
    exact ⟨hw, hw'⟩
  have Io : IsOpen I := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    filter_upwards [inv z hz] with w hw
    exact ⟨_, hw.1, hw.2⟩
  set θ0 : M → ℝ := fun w => if h : w ∈ I then h.choose.2.1 else 0 with hθ0
  set f0 : M → ℝ := fun w => if h : w ∈ I then h.choose.2.2.1 0 else 0 with hf0def
  set r0 : M → M := fun w => if h : w ∈ I then γ (h.choose.1, h.choose.2.1, z0) else w with hr0def
  have coords : ∀ z ∈ R, θ0 (γ z) = z.2.1 ∧ f0 (γ z) = z.2.2.1 0 ∧
      r0 (γ z) = γ (z.1, z.2.1, z0) := by
    intro z hz
    have h : γ z ∈ I := mem_image_of_mem _ hz
    have c := h.choose_spec
    obtain ⟨e₁, e₂, e₃⟩ := hu h.choose z c.1.1 c.1.2 hz.1 hz.2 c.2
    refine ⟨?_, ?_, ?_⟩
    · rw [hθ0]
      exact (dite_eq_left h).trans e₁
    · rw [hf0def]
      exact (dite_eq_left h).trans (congrArg (fun s : EuclideanHalfSpace 1 => s.1 0) e₂)
    · rw [hr0def]
      refine (dite_eq_left h).trans ?_
      rw [e₃ z0 z0α, e₁]
  have smooth : ∀ z ∈ R,
      ContMDiffAt (manifoldModel (b + 1)) 𝓘(ℝ, ℝ) ∞ θ0 (γ z) ∧
      ContMDiffAt (manifoldModel (b + 1)) 𝓘(ℝ, ℝ) ∞ f0 (γ z) ∧
      ContMDiffAt (manifoldModel (b + 1)) (manifoldModel (b + 1)) ∞ r0 (γ z) := by
    intro z hz
    set d := hγ z hz.1 hz.2 with hd
    have e : d.localInverse (γ z) = z := d.localInverse_left_inv d.localInverse_mem_target
    have s := d.contMDiffAt_localInverse
    have ev : ∀ᶠ w in 𝓝 (γ z), d.localInverse w ∈ R ∧ γ (d.localInverse w) = w := inv z hz
    refine ⟨?_, ?_, ?_⟩
    · have h : ContMDiffAt (manifoldModel (b + 1)) 𝓘(ℝ, ℝ) ∞
          (fun w => (d.localInverse w).2.1) (γ z) :=
        (contMDiffAt_fst.comp _ (contMDiffAt_snd.comp _ s) :)
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [ev] with w hw
      have c := (coords _ hw.1).1
      rwa [hw.2] at c
    · have h : ContMDiffAt (manifoldModel (b + 1)) 𝓘(ℝ, ℝ) ∞
          (fun w => (d.localInverse w).2.2.1 0) (γ z) :=
        contMDiff_halfLineCoordinate.contMDiffAt.comp _
          (contMDiffAt_snd.comp _ (contMDiffAt_snd.comp _ s) :)
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [ev] with w hw
      have c := (coords _ hw.1).2.1
      rwa [hw.2] at c
    · have h₀ : (z.1, z.2.1, z0) ∈ R := ⟨hz.1, z0α⟩
      have g := (hγ _ h₀.1 h₀.2).contMDiffAt
      have p : ContMDiffAt (manifoldModel (b + 1)) (IP.prod (𝓘(ℝ).prod (𝓡∂ 1))) ∞
          (fun w => ((d.localInverse w).1, (d.localInverse w).2.1, z0)) (γ z) :=
        (contMDiffAt_fst.comp _ s).prodMk
          ((contMDiffAt_fst.comp _ (contMDiffAt_snd.comp _ s)).prodMk contMDiffAt_const)
      have h : ContMDiffAt (manifoldModel (b + 1)) (manifoldModel (b + 1)) ∞
          (fun w => γ ((d.localInverse w).1, (d.localInverse w).2.1, z0)) (γ z) := by
        refine ContMDiffAt.comp (γ z) ?_ p
        rw [e]
        exact g
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [ev] with w hw
      have c := (coords _ hw.1).2.2
      rwa [hw.2] at c
  set α1 : ℝ := α0 / 2 with hα1
  set α2 : ℝ := 3 * α0 / 4 with hα2
  have h12 : α1 ^ 2 < α2 ^ 2 := by
    rw [hα1, hα2]
    nlinarith
  have small : ∀ x : ℝ, x ^ 2 < α2 ^ 2 → |x| < α2 := fun x hx =>
    abs_lt_of_sq_lt_sq hx (by rw [hα2]; positivity)
  set ρ : M → ℝ := fun w => if w ∈ I then bandCutoff α1 α2 (θ0 w) * bandCutoff α1 α2 (f0 w) else 0
    with hρdef
  have ρ01 : ∀ w, 0 ≤ ρ w ∧ ρ w ≤ 1 := fun w => by
    simp only [hρdef]
    split_ifs
    · exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
        (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
          (Real.smoothTransition.nonneg _) zero_le_one).trans (one_mul (1 : ℝ)).le⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have f0n : ∀ w, 0 ≤ f0 w := fun w => by
    simp only [hf0def]
    split_ifs with h
    · exact h.choose.2.2.2
    · exact le_rfl
  set K0 : Set M := γ '' (K ×ˢ (Icc (-α2) α2 ×ˢ {s : EuclideanHalfSpace 1 | s.1 0 ≤ α2})) with hK0
  have α20 : α2 < α0 := by
    rw [hα2]
    linarith
  have halfc : IsCompact {s : EuclideanHalfSpace 1 | s.1 0 ≤ α2} := by
    have e : {s : EuclideanHalfSpace 1 | s.1 0 ≤ α2} =
        (fun t : Icc (0 : ℝ) α2 => halfLine t.1 t.2.1) '' univ := by
      ext s
      constructor
      · intro hs
        exact ⟨⟨s.1 0, s.2, hs⟩, mem_univ _, halfLine_coordinate s⟩
      · rintro ⟨t, -, rfl⟩
        exact t.2.2
    rw [e]
    refine isCompact_univ.image (Continuous.subtype_mk ?_ _)
    exact contMDiff_timeCoordinate.continuous.comp continuous_subtype_val
  have K0R : K ×ˢ (Icc (-α2) α2 ×ˢ {s : EuclideanHalfSpace 1 | s.1 0 ≤ α2}) ⊆ R :=
    fun z hz => ⟨(abs_le.2 hz.2.1).trans_lt α20, lt_of_le_of_lt hz.2.2 α20⟩
  have K0c : IsCompact K0 :=
    (hK.prod (isCompact_Icc.prod halfc)).image_of_continuousOn (γc.mono K0R)
  have ρsupp : ∀ w, ρ w ≠ 0 → w ∈ K0 := by
    intro w hw
    simp only [hρdef] at hw
    split_ifs at hw with h
    · obtain ⟨z, hz, rfl⟩ := h
      have c := coords z hz
      rw [c.1, c.2.1] at hw
      have a := small _ (sq_lt_of_bandCutoff_ne_zero h12 (left_ne_zero_of_mul hw))
      have a' := small _ (sq_lt_of_bandCutoff_ne_zero h12 (right_ne_zero_of_mul hw))
      obtain ⟨p', hp', e⟩ := hKp z.1
      exact ⟨(p', z.2.1, z.2.2),
        ⟨hp', abs_le.1 a.le, (le_abs_self _).trans a'.le⟩, (e _ _).symm⟩
    · exact absurd rfl hw
  have K0I : K0 ⊆ I := image_mono K0R
  have ρsmooth : ContMDiff (manifoldModel (b + 1)) 𝓘(ℝ, ℝ) ∞ ρ := by
    intro w
    by_cases hw : w ∈ I
    · obtain ⟨z, hz, rfl⟩ := hw
      have s := smooth z hz
      have c : ContMDiffAt (manifoldModel (b + 1)) 𝓘(ℝ, ℝ) ∞
          (fun w => bandCutoff α1 α2 (θ0 w) * bandCutoff α1 α2 (f0 w)) (γ z) :=
        ((contDiff_bandCutoff α1 α2).contMDiff.contMDiffAt.comp _ s.1).smul
          ((contDiff_bandCutoff α1 α2).contMDiff.contMDiffAt.comp _ s.2.1)
      refine c.congr_of_eventuallyEq ?_
      filter_upwards [Io.mem_nhds (mem_image_of_mem γ hz)] with w hw
      exact ite_eq_left hw
    · have h : ρ =ᶠ[𝓝 w] fun _ => 0 := by
        filter_upwards [K0c.isClosed.isOpen_compl.mem_nhds fun h => hw (K0I h)] with v hv
        by_contra h
        exact hv (ρsupp v h)
      exact contMDiffAt_const.congr_of_eventuallyEq h
  obtain ⟨f1, hf1, f10, f1b, f1d⟩ := exists_boundaryFunction (n := b) (W := M)
  set f : M → ℝ := fun w => ρ w * f0 w + (1 - ρ w) * f1 w with hfdef
  have ρI : ∀ w, w ∉ I → ρ w = 0 := fun w hw => ite_eq_right hw
  have away : ∀ w, w ∉ I → ρ =ᶠ[𝓝 w] fun _ => 0 := fun w hw => by
    filter_upwards [K0c.isClosed.isOpen_compl.mem_nhds fun h => hw (K0I h)] with v hv
    by_contra h
    exact hv (ρsupp v h)
  have fsmooth : ContMDiff (manifoldModel (b + 1)) 𝓘(ℝ, ℝ) ∞ f := by
    intro w
    by_cases hw : w ∈ I
    · obtain ⟨z, hz, rfl⟩ := hw
      exact ((ρsmooth _).smul (smooth z hz).2.1).add
        ((contMDiffAt_const.sub (ρsmooth _)).smul (hf1 _))
    · refine (hf1 w).congr_of_eventuallyEq ?_
      filter_upwards [away w hw] with v hv
      simp [hfdef, hv]
  have fn : ∀ w, 0 ≤ f w := fun w =>
    add_nonneg (mul_nonneg (ρ01 w).1 (f0n w))
      (mul_nonneg (sub_nonneg.2 (ρ01 w).2) (f10 w))
  have f0b : ∀ w ∈ I, w ∈ (manifoldModel (b + 1)).boundary M → f0 w = 0 := by
    rintro _ ⟨z, hz, rfl⟩ h
    rw [(coords z hz).2.1]
    exact (hb z hz.1 hz.2).1 h
  have fb : ∀ w ∈ (manifoldModel (b + 1)).boundary M, f w = 0 := by
    intro w hw
    by_cases h : w ∈ I
    · simp [hfdef, f0b w h hw, f1b w hw]
    · simp [hfdef, ρI w h, f1b w hw]
  have fd : ∀ p ∈ (manifoldModel (b + 1)).boundary M,
      0 < fderivWithin ℝ (f ∘ (extChartAt (manifoldModel (b + 1)) p).symm) (closedHalfSpace b)
        (extChartAt (manifoldModel (b + 1)) p p) (Pi.single 0 1) := by
    intro p hp
    set ψ := extChartAt (manifoldModel (b + 1)) p with hψ
    set y₀ := ψ p with hy₀
    have hψp : ψ.symm y₀ = p := extChartAt_to_inv p
    have hsymm : ContinuousWithinAt ψ.symm (closedHalfSpace b) y₀ := by
      have htarget : ψ.target ∈ 𝓝[closedHalfSpace b] y₀ := by
        have h := extChartAt_target_mem_nhdsWithin (I := manifoldModel (b + 1)) p
        rwa [range_manifoldModel] at h
      exact ((continuousOn_extChartAt_symm p) y₀
        (mem_extChartAt_target p)).mono_of_mem_nhdsWithin htarget
    by_cases hpI : p ∈ I
    swap
    · have h : f ∘ ψ.symm =ᶠ[𝓝[closedHalfSpace b] y₀] f1 ∘ ψ.symm := by
        have a : ∀ᶠ w in 𝓝 p, f w = f1 w := by
          filter_upwards [away p hpI] with v hv
          simp [hfdef, hv]
        exact hsymm.tendsto.eventually (hψp.symm ▸ a)
      rw [h.fderivWithin_eq (by
        change f (ψ.symm y₀) = f1 (ψ.symm y₀)
        rw [hψp]
        simp [hfdef, ρI p hpI])]
      exact f1d p hp
    have huniq : UniqueDiffWithinAt ℝ (closedHalfSpace b) y₀ := by
      have h := uniqueDiffOn_closedHalfSpace_inter (n := b) isOpen_univ
      rw [inter_univ] at h
      exact h y₀ (coordinate_extChartAt_eq_zero (mem_extChartAt_source p) hp).ge
    have hsd : ∀ q : M → ℝ, ContMDiffAt (manifoldModel (b + 1)) 𝓘(ℝ, ℝ) ∞ q p →
        DifferentiableWithinAt ℝ (q ∘ ψ.symm) (closedHalfSpace b) y₀ := fun q hq => by
      have htarget : ψ.target ∈ 𝓝[closedHalfSpace b] y₀ := by
        have h := extChartAt_target_mem_nhdsWithin (I := manifoldModel (b + 1)) p
        rwa [range_manifoldModel] at h
      have h₁ := contMDiffWithinAt_extChartAt_symm_target (I := manifoldModel (b + 1)) (n := ∞) p
        (mem_extChartAt_target p)
      rw [← hψ, ← hy₀] at h₁
      have h₂ := (hψp.symm ▸ hq : ContMDiffAt _ _ ∞ q (ψ.symm y₀)).comp_contMDiffWithinAt y₀ h₁
      exact (h₂.contDiffWithinAt.differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin htarget
    obtain ⟨z, hz, hzp⟩ := hpI
    have z20 : z.2.2.1 0 = 0 := (hb z hz.1 hz.2).1 (hzp ▸ hp)
    have s := smooth z hz
    rw [hzp] at s
    set c : ℝ → M := fun t => γ (z.1, z.2.1, halfLine (max t 0) (le_max_right _ _)) with hc
    have hm0 : halfLine (max (0 : ℝ) 0) (le_max_right _ _) = z0 :=
      zz _ (max_self (0 : ℝ))
    have c0 : c 0 = p := by
      rw [← hzp]
      change γ (z.1, z.2.1, halfLine (max (0 : ℝ) 0) (le_max_right _ _)) = γ z
      rw [hm0, ← zz _ z20]
    have ch : ContMDiffWithinAt 𝓘(ℝ) (𝓡∂ 1) ∞
        (fun t : ℝ => halfLine (max t 0) (le_max_right _ _)) (Ici 0) 0 := by
      have h : ContMDiffOn 𝓘(ℝ) (𝓡∂ 1) ∞
          (fun t : ℝ => halfLine (max t 0) (le_max_right _ _)) (Ici 0) := by
        refine contMDiff_halfLine (contMDiff_timeCoordinate.contMDiffOn.congr fun t ht => ?_)
        change timeCoordinate (max t 0) = timeCoordinate t
        rw [max_eq_left ht]
      exact h 0 self_mem_Ici
    have h₀ : (z.1, z.2.1, z0) ∈ R := ⟨hz.1, z0α⟩
    have cs : ContMDiffWithinAt 𝓘(ℝ) (manifoldModel (b + 1)) ∞ c (Ici 0) 0 := by
      have g := (hγ _ h₀.1 h₀.2).contMDiffAt
      have q : ContMDiffWithinAt 𝓘(ℝ) (IP.prod (𝓘(ℝ).prod (𝓡∂ 1))) ∞
          (fun t : ℝ => (z.1, z.2.1, halfLine (max t 0) (le_max_right _ _))) (Ici 0) 0 :=
        contMDiffWithinAt_const.prodMk (contMDiffWithinAt_const.prodMk ch)
      refine ContMDiffAt.comp_contMDiffWithinAt (0 : ℝ) ?_ q
      rw [hm0]
      exact g
    have cd : DifferentiableWithinAt ℝ (ψ ∘ c) (Ici 0) 0 := by
      have e : ContMDiffAt (manifoldModel (b + 1)) 𝓘(ℝ, Fin (b + 1) → ℝ) ∞ ψ (c 0) := by
        rw [c0]
        exact contMDiffAt_extChartAt
      exact ((e.comp_contMDiffWithinAt 0 cs).contDiffWithinAt).differentiableWithinAt (by simp)
    have fc : ∀ᶠ t in 𝓝[Ici 0] 0, f0 (c t) = t := by
      have h₁ : ∀ᶠ t in 𝓝[Ici 0] (0 : ℝ), t < α0 :=
        nhdsWithin_le_nhds (Iio_mem_nhds hα)
      filter_upwards [h₁, self_mem_nhdsWithin] with t ht ht0
      have m : max t 0 = t := max_eq_left ht0
      have hz' : (z.1, z.2.1, halfLine (max t 0) (le_max_right _ _)) ∈ R :=
        ⟨hz.1, show max t 0 < α0 by rwa [m]⟩
      rw [hc]
      exact (coords _ hz').2.1.trans m
    have d0 := coordinate_derivative_pos hp s.2.1 (Eventually.of_forall f0n)
      (by
        filter_upwards [Io.mem_nhds (hzp ▸ mem_image_of_mem γ hz : p ∈ I)] with q hq
        exact f0b q hq) c0 cs.continuousWithinAt cd fc
    have d1 := f1d p hp
    have D0 := (hsd f0 s.2.1).hasFDerivWithinAt
    have D1 := (hsd f1 (hf1 p)).hasFDerivWithinAt
    have Dρ := (hsd ρ (ρsmooth p)).hasFDerivWithinAt
    have D := (Dρ.mul D0).add (((hasFDerivWithinAt_const (1 : ℝ) y₀ _).sub Dρ).mul D1)
    have e : f ∘ ψ.symm = (ρ ∘ ψ.symm) * (f0 ∘ ψ.symm) +
        ((fun _ => (1 : ℝ)) - ρ ∘ ψ.symm) * (f1 ∘ ψ.symm) := rfl
    rw [e, D.fderivWithin huniq]
    have v0 : (f0 ∘ ψ.symm) y₀ = 0 := by
      change f0 (ψ.symm y₀) = 0
      rw [hψp]
      exact f0b p (hzp ▸ mem_image_of_mem γ hz) hp
    have v1 : (f1 ∘ ψ.symm) y₀ = 0 := by
      change f1 (ψ.symm y₀) = 0
      rw [hψp]
      exact f1b p hp
    have vρ : (ρ ∘ ψ.symm) y₀ = ρ p := by
      change ρ (ψ.symm y₀) = ρ p
      rw [hψp]
    simp only [add_apply, smul_apply, Pi.sub_apply, v0, v1, vρ, zero_smul, add_zero,
      smul_eq_mul]
    rcases eq_or_lt_of_le (ρ01 p).1 with h | h
    · rw [← h, zero_mul, zero_add, sub_zero, one_mul]
      exact d1
    · exact add_pos_of_pos_of_nonneg (mul_pos h d0)
        (mul_nonneg (sub_nonneg.2 (ρ01 p).2) d1.le)
  obtain ⟨A, _, _, _, e, ρa, U, hU, heU, he, hρa, hρe⟩ :=
    exists_ambient_retraction (n := b) ((manifoldModel (b + 1)).boundary M)
  have hinj : Injective i := Subtype.val_injective
  have hclosed : IsClosed (range i) := (isCompact_range hi.isEmbedding.continuous).isClosed
  set t : M → Set A := fun w => {a | ∀ x, i x = w → a = e x} with ht
  have hconv : ∀ w, Convex ℝ (t w) := fun w => by
    by_cases hw : w ∈ range i
    · obtain ⟨x, rfl⟩ := hw
      have : t (i x) = {e x} := by
        ext a
        refine ⟨fun h => h x rfl, fun h y hy => ?_⟩
        rw [hinj hy]
        exact h
      rw [this]
      exact convex_singleton _
    · have : t w = univ := eq_univ_of_forall fun a x hx => absurd ⟨x, hx⟩ hw
      rw [this]
      exact convex_univ
  have hloc : ∀ w : M, ∃ O ∈ 𝓝 w, ∃ g : M → A,
      ContMDiffOn (manifoldModel (b + 1)) 𝓘(ℝ, A) ∞ g O ∧ ∀ y ∈ O, g y ∈ t y := fun w => by
    by_cases hw : w ∈ range i
    · obtain ⟨x, rfl⟩ := hw
      obtain ⟨O, τ, hO, hxO, hτ, hτi⟩ := exists_local_extension hi x
      refine ⟨O, hO.mem_nhds hxO, e ∘ τ, he.comp_contMDiffOn hτ, fun y hy z hz => ?_⟩
      subst hz
      rw [comp_apply, hτi z hy]
    · exact ⟨(range i)ᶜ, hclosed.isOpen_compl.mem_nhds hw, fun _ => 0, contMDiffOn_const,
        fun y hy x hx => absurd ⟨x, hx⟩ hy⟩
  obtain ⟨g1, hg1⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    (I := manifoldModel (b + 1)) (n := (⊤ : ℕ∞)) hconv hloc
  have g1i : ∀ x, g1 (i x) = e x := fun x => hg1 (i x) x rfl
  obtain ⟨x0⟩ := ‹Nonempty ((manifoldModel (b + 1)).boundary M)›
  set r1 : M → (manifoldModel (b + 1)).boundary M := fun w =>
    if h : r0 w ∈ (manifoldModel (b + 1)).boundary M then ⟨r0 w, h⟩ else x0 with hr1
  have r1b : ∀ z ∈ R, ∃ h : γ (z.1, z.2.1, z0) ∈ (manifoldModel (b + 1)).boundary M,
      r1 (γ z) = ⟨_, h⟩ := by
    intro z hz
    have h₀ : (z.1, z.2.1, z0) ∈ R := ⟨hz.1, z0α⟩
    have h := (hb _ h₀.1 h₀.2).2 z00
    refine ⟨h, ?_⟩
    have e := (coords z hz).2.2
    have h' : r0 (γ z) ∈ (manifoldModel (b + 1)).boundary M := e.symm ▸ h
    exact (dite_eq_left h').trans (Subtype.ext e)
  have r1s : ∀ z ∈ R, ContMDiffAt (manifoldModel (b + 1)) 𝓘(ℝ, A) ∞ (e ∘ r1) (γ z) := by
    intro z hz
    obtain ⟨h, e1⟩ := r1b z hz
    set x : (manifoldModel (b + 1)).boundary M := ⟨_, h⟩ with hx
    obtain ⟨O, τ, hO, hxO, hτ, hτi⟩ := exists_local_extension hi x
    have rz : r0 (γ z) = i x := (coords z hz).2.2
    have rc := (smooth z hz).2.2
    have m : ∀ᶠ w in 𝓝 (γ z), r0 w ∈ O :=
      rc.continuousAt.preimage_mem_nhds (by rw [rz]; exact hO.mem_nhds hxO)
    have c : ContMDiffAt (manifoldModel (b + 1)) 𝓘(ℝ, A) ∞ (e ∘ τ ∘ r0) (γ z) := by
      refine he.contMDiffAt.comp _ (ContMDiffAt.comp _ ?_ rc)
      rw [rz]
      exact hτ.contMDiffAt (hO.mem_nhds hxO)
    refine c.congr_of_eventuallyEq ?_
    filter_upwards [m, Io.mem_nhds (mem_image_of_mem γ hz)] with w hw ⟨z', hz', hzw⟩
    obtain ⟨h', e'⟩ := r1b z' hz'
    have v : r0 w = i (r1 w) := by
      rw [← hzw, (coords z' hz').2.2, e']
    change e (r1 w) = e (τ (r0 w))
    rw [v, hτi _ (v ▸ hw)]
  set g : M → A := fun w => ρ w • e (r1 w) + (1 - ρ w) • g1 w with hg
  have gs : ContMDiff (manifoldModel (b + 1)) 𝓘(ℝ, A) ∞ g := by
    intro w
    by_cases hw : w ∈ I
    · obtain ⟨z, hz, rfl⟩ := hw
      exact ((ρsmooth _).smul (r1s z hz)).add
        ((contMDiffAt_const.sub (ρsmooth _)).smul (g1.contMDiff _))
    · refine (g1.contMDiff w).congr_of_eventuallyEq ?_
      filter_upwards [away w hw] with v hv
      simp [hg, hv]
  have gi : ∀ x, g (i x) = e x := fun x => by
    have h : ρ (i x) • e (r1 (i x)) = ρ (i x) • e x := by
      by_cases h : ρ (i x) = 0
      · rw [h, zero_smul, zero_smul]
      have hI' : i x ∈ I := by
        by_contra hn
        exact h (ρI _ hn)
      obtain ⟨z, hz, hzx⟩ := hI'
      have z20 : z.2.2.1 0 = 0 := (hb z hz.1 hz.2).1 (hzx ▸ x.2)
      have ez : (z.1, z.2.1, z0) = z := by rw [← zz _ z20]
      obtain ⟨h', e'⟩ := r1b z hz
      rw [← hzx, e']
      congr 2
      refine Subtype.ext ?_
      change γ (z.1, z.2.1, z0) = x.1
      rw [ez, hzx]
    change ρ (i x) • e (r1 (i x)) + (1 - ρ (i x)) • g1 (i x) = e x
    rw [h, g1i, ← add_smul, add_sub_cancel, one_smul]
  set Ω : Set M := g ⁻¹' U with hΩdef
  set r : M → (manifoldModel (b + 1)).boundary M := ρa ∘ g with hr
  have hΩ : IsOpen Ω := hU.preimage gs.continuous
  have hiΩ : range i ⊆ Ω := by
    rintro _ ⟨x, rfl⟩
    rw [hΩdef, mem_preimage, gi]
    exact heU (mem_range_self x)
  have hrs : ContMDiffOn (manifoldModel (b + 1)) (closedModel b) ∞ r Ω :=
    hρa.comp gs.contMDiffOn fun _ hw => hw
  have hri : ∀ x, r (i x) = x := fun x => by
    rw [hr, comp_apply, gi, hρe]
  choose N V Θ hNo hVo hiN hNΩ hΦN hΘV hleft hright hΘs using
    exists_local_collar hi hbr fsmooth fn fb fd hΩ hiΩ hrs hri
  set Φ : M → (manifoldModel (b + 1)).boundary M × EuclideanHalfSpace 1 :=
    fun w => (r w, halfLine (f w) (fn w)) with hΦ
  have hhalf : Continuous fun w => halfLine (f w) (fn w) :=
    Continuous.subtype_mk (contMDiff_timeCoordinate.continuous.comp fsmooth.continuous) _
  have hΦc : ContinuousOn Φ Ω := hrs.continuousOn.prodMk hhalf.continuousOn
  have hΦi : ∀ x, Φ (i x) = (x, z0) := fun x => by
    refine Prod.ext (hri x) (Subtype.ext ?_)
    change timeCoordinate (f (i x)) = timeCoordinate 0
    rw [fb _ x.2]
  have hinjr : InjOn Φ (range i) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    rw [hΦi, hΦi] at h
    exact congrArg (fun v => i v.1) h
  have : T2Space (EuclideanHalfSpace 1) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0})
  obtain ⟨T, hT, hinjt⟩ := hinjr.exists_mem_nhdsSet (isCompact_range hi.isEmbedding.continuous)
    (by
      rintro _ ⟨x, rfl⟩
      exact hΦc.continuousAt (hΩ.mem_nhds (hiΩ (mem_range_self x))))
    (by
      rintro _ ⟨x, rfl⟩
      refine ⟨N x, (hNo x).mem_nhds (hiN x), fun a ha b' hb' h => ?_⟩
      rw [← hleft x a ha, ← hleft x b' hb']
      exact congrArg (Θ x) h)
  set W : Set M := interior T ∩ ⋃ x, N x with hW
  have Wo : IsOpen W := isOpen_interior.inter (isOpen_iUnion hNo)
  have iW : ∀ x, i x ∈ W := fun x =>
    ⟨subset_interior_iff_mem_nhdsSet.2 hT (mem_range_self x), mem_iUnion.2 ⟨x, hiN x⟩⟩
  have Winj : InjOn Φ W := hinjt.mono fun w hw => interior_subset hw.1
  have WΩ : W ⊆ Ω := fun w hw => by
    obtain ⟨x, hx⟩ := mem_iUnion.1 hw.2
    exact hNΩ x hx
  have img : ∀ x, ∀ w ∈ N x, w ∈ W → ∀ᶠ v in 𝓝 (Φ w), Θ x v ∈ W ∧ Θ x v ∈ N x ∧ Φ (Θ x v) = v := by
    intro x w hw hwW
    have m : Φ w ∈ V x := hΦN x hw
    have c := (hΘs x).continuousOn.continuousAt ((hVo x).mem_nhds m)
    have e : Θ x (Φ w) = w := hleft x w hw
    have h₁ : ∀ᶠ v in 𝓝 (Φ w), Θ x v ∈ W ∩ N x :=
      c.preimage_mem_nhds (by rw [e]; exact (Wo.inter (hNo x)).mem_nhds ⟨hwW, hw⟩)
    filter_upwards [h₁, (hVo x).mem_nhds m] with v hv hv'
    exact ⟨hv.1, hv.2, hright x v hv'⟩
  set O : Set ((manifoldModel (b + 1)).boundary M × EuclideanHalfSpace 1) := Φ '' W with hO
  have Oo : IsOpen O := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨x, hx⟩ := mem_iUnion.1 hw.2
    filter_upwards [img x w hx hw] with v hv
    exact ⟨_, hv.1, hv.2.2⟩
  have : Nonempty M := ⟨i x0⟩
  set κ : (manifoldModel (b + 1)).boundary M × EuclideanHalfSpace 1 → M := invFunOn Φ W with hκ
  have κW : ∀ v ∈ O, κ v ∈ W := fun v hv => invFunOn_mem hv
  have Φκ : ∀ v ∈ O, Φ (κ v) = v := fun v hv => invFunOn_eq hv
  have κΦ : ∀ w ∈ W, κ (Φ w) = w := fun w hw =>
    Winj (κW _ (mem_image_of_mem _ hw)) hw (Φκ _ (mem_image_of_mem _ hw))
  have tube : ∃ ε0 > 0, ∀ x (s : EuclideanHalfSpace 1), s.1 0 < ε0 → (x, s) ∈ O := by
    have h : (univ : Set ((manifoldModel (b + 1)).boundary M)) ×ˢ {z0} ⊆ O := by
      rintro ⟨x, s⟩ ⟨-, hs⟩
      obtain rfl : s = z0 := hs
      exact ⟨i x, iW x, hΦi x⟩
    obtain ⟨u, v, -, hv, hu', hv', huv⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton Oo h
    have m0 : halfLine (max (0 : ℝ) 0) (le_max_right _ _) ∈ v := by
      rw [max0]
      exact hv' rfl
    obtain ⟨ε0, ε00, hball⟩ := Metric.isOpen_iff.1 (hv.preimage hcont) 0 m0
    refine ⟨ε0, ε00, fun x s hs => huv ⟨hu' (mem_univ x), ?_⟩⟩
    have m : s.1 0 ∈ Metric.ball (0 : ℝ) ε0 := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ s.1 0 from s.2)]
      exact hs
    have r := hball m
    rwa [mem_preimage, coordmax] at r
  obtain ⟨ε0, ε00, tube⟩ := tube
  have germW : ∃ ε1 > 0, ∀ p ∈ K, ∀ θ (s : EuclideanHalfSpace 1), |θ| < ε1 → s.1 0 < ε1 →
      γ (p, θ, s) ∈ W := by
    have o : IsOpen (R ∩ γ ⁻¹' W) := γc.isOpen_inter_preimage Ro Wo
    have h : K ×ˢ ({((0 : ℝ), z0)} : Set (ℝ × EuclideanHalfSpace 1)) ⊆ R ∩ γ ⁻¹' W := by
      rintro ⟨p, q⟩ ⟨-, hq⟩
      obtain rfl : q = (0, z0) := hq
      have m : (p, (0 : ℝ), z0) ∈ R := ⟨by simpa using hα, z0α⟩
      refine ⟨m, ?_⟩
      exact iW ⟨_, (hb _ m.1 m.2).2 z00⟩
    obtain ⟨u, v, -, hv, hu', hv', huv⟩ := generalized_tube_lemma hK isCompact_singleton o h
    have hpair : Continuous fun q : ℝ × ℝ => (q.1, halfLine (max q.2 0) (le_max_right _ _)) :=
      continuous_fst.prodMk (hcont.comp continuous_snd)
    have m0 : ((0 : ℝ), halfLine (max (0 : ℝ) 0) (le_max_right _ _)) ∈ v := by
      rw [max0]
      exact hv' rfl
    obtain ⟨ε1, ε10, hball⟩ := Metric.isOpen_iff.1 (hv.preimage hpair) (0, 0) m0
    refine ⟨ε1, ε10, fun p hp θ s hθ hs => ?_⟩
    have m : (θ, s.1 0) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) ε1 := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
        abs_of_nonneg (show 0 ≤ s.1 0 from s.2)]
      exact max_lt hθ hs
    have r := hball m
    rw [mem_preimage, coordmax] at r
    exact (huv ⟨hu' hp, r⟩).2
  obtain ⟨ε1, ε10, germW⟩ := germW
  set ε : ℝ := min (min ε0 ε1) α1 / 2 with hε
  have α10 : 0 < α1 := by
    rw [hα1]
    positivity
  have εpos : 0 < ε := by
    rw [hε]
    have := lt_min (lt_min ε00 ε10) α10
    positivity
  have εle : ε < ε0 ∧ ε < ε1 ∧ ε < α1 := by
    have m := lt_min (lt_min ε00 ε10) α10
    have h : ε < min (min ε0 ε1) α1 := by
      rw [hε]
      linarith
    exact ⟨h.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
      h.trans_le ((min_le_left _ _).trans (min_le_right _ _)), h.trans_le (min_le_right _ _)⟩
  have κs : ContMDiffOn ((closedModel b).prod (𝓡∂ 1)) (manifoldModel (b + 1)) ∞ κ O := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := hv
    obtain ⟨x, hx⟩ := mem_iUnion.1 hw.2
    have m : Φ w ∈ V x := hΦN x hx
    have c := (hΘs x).contMDiffAt ((hVo x).mem_nhds m)
    refine (c.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [img x w hx hw] with v hv
    conv_lhs => rw [← hv.2.2]
    exact κΦ _ hv.1
  have Φs : ContMDiffOn (manifoldModel (b + 1)) ((closedModel b).prod (𝓡∂ 1)) ∞ Φ W := by
    refine (hrs.mono WΩ).prodMk (contMDiff_halfLine ?_)
    exact (contMDiff_timeCoordinate.comp fsmooth).contMDiffOn
  let Ψ : PartialDiffeomorph ((closedModel b).prod (𝓡∂ 1)) (manifoldModel (b + 1))
      ((manifoldModel (b + 1)).boundary M × EuclideanHalfSpace 1) M ∞ :=
    { toFun := κ
      invFun := Φ
      source := O
      target := W
      map_source' := κW
      map_target' := fun w hw => mem_image_of_mem _ hw
      left_inv' := Φκ
      right_inv' := κΦ
      open_source := Oo
      open_target := Wo
      contMDiffOn_toFun := κs
      contMDiffOn_invFun := Φs }
  refine ⟨κ, ε, εpos, ?_, fun v hv => ?_, fun v hv v' hv' h => ?_, fun x => ?_, ?_⟩
  · refine εle.2.2.trans ?_
    rw [hα1]
    linarith
  · exact Ψ.isLocalDiffeomorphAt _ _ _ (tube v.1 v.2 (hv.trans εle.1))
  · have m := tube v.1 v.2 (lt_trans hv εle.1)
    have m' := tube v'.1 v'.2 (lt_trans hv' εle.1)
    have e₁ : Φ (κ v) = v := Φκ _ m
    have e₂ : Φ (κ v') = v' := Φκ _ m'
    calc v = Φ (κ v) := e₁.symm
      _ = Φ (κ v') := congrArg Φ h
      _ = v' := e₂
  · conv_lhs => rw [← hΦi x]
    exact κΦ _ (iW x)
  · intro p θ s h hθ hs
    obtain ⟨p', hp', ep⟩ := hKp p
    have m : (p, θ, s) ∈ R :=
      ⟨(hθ.trans_lt εle.2.2).trans (by rw [hα1]; linarith),
        (hs.trans εle.2.2).trans (by rw [hα1]; linarith)⟩
    have wW : γ (p, θ, s) ∈ W := by
      rw [ep]
      exact germW p' hp' θ s (hθ.trans_lt εle.2.1) (hs.trans εle.2.1)
    have c := coords _ m
    have ρ1 : ρ (γ (p, θ, s)) = 1 := by
      have mI : γ (p, θ, s) ∈ I := mem_image_of_mem _ m
      refine (ite_eq_left mI).trans ?_
      rw [c.1, c.2.1, bandCutoff_eq_one h12, bandCutoff_eq_one h12, mul_one]
      · exact pow_le_pow_left₀ s.2 (hs.trans εle.2.2).le 2
      · rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hθ.trans εle.2.2.le) 2
    have fv : f (γ (p, θ, s)) = s.1 0 := by
      change ρ _ * f0 _ + (1 - ρ _) * f1 _ = _
      rw [ρ1, one_mul, sub_self, zero_mul, add_zero]
      exact c.2.1
    obtain ⟨h', e'⟩ := r1b _ m
    have rv : r (γ (p, θ, s)) = ⟨γ (p, θ, z0), h⟩ := by
      have gv : g (γ (p, θ, s)) = e (r1 (γ (p, θ, s))) := by
        change ρ _ • e (r1 _) + (1 - ρ _) • g1 _ = _
        rw [ρ1, one_smul, sub_self, zero_smul, add_zero]
      change ρa (g (γ (p, θ, s))) = _
      rw [gv, hρe, e']
    have Φv : Φ (γ (p, θ, s)) = (⟨γ (p, θ, z0), h⟩, s) := by
      refine Prod.ext rv (Subtype.ext (PiLp.ext fun j => ?_))
      rw [Subsingleton.elim j 0]
      exact fv
    rw [← Φv]
    exact κΦ _ wW

end Novikov.WallSurgery.Tori
