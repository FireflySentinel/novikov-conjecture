module

public import Novikov.SmoothCobordism.Basic
public import Novikov.Transversality.LevelSet
public import Novikov.Transversality.Tubular
public import OAI.Analysis.Sard.CriticalValues
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Topology.Algebra.Monoid

@[expose] public section

noncomputable section

open Set Function Topology Filter Module MeasureTheory
open Novikov.SmoothCobordism
open scoped Manifold ContDiff

namespace Novikov.EndCollar

universe u

theorem isLocalDiffeomorphAt_of_hasMFDerivAt {E F H G M N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace G] {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ F G} [I.Boundaryless] [J.Boundaryless] [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace G N]
    [IsManifold J ∞ N] {f : M → N} {O : Set M} (hO : IsOpen O) (hf : ContMDiffOn I J ∞ f O)
    {x : M} (hx : x ∈ O) (A : E ≃L[ℝ] F) (hA : HasMFDerivAt I J f x (A : E →L[ℝ] F)) :
    IsLocalDiffeomorphAt I J ∞ f x := by
  let c : OpenPartialHomeomorph M E :=
    (chartAt H x).trans I.toHomeomorph.toOpenPartialHomeomorph
  let d : OpenPartialHomeomorph N F :=
    (chartAt G (f x)).trans J.toHomeomorph.toOpenPartialHomeomorph
  have hcs : c.source = (chartAt H x).source := by
    ext y
    simp [c]
  have hds : d.source = (chartAt G (f x)).source := by
    ext y
    simp [d]
  have hxc : x ∈ c.source := by
    rw [hcs]
    exact mem_chart_source H x
  have hfxd : f x ∈ d.source := by
    rw [hds]
    exact mem_chart_source G (f x)
  have hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source := by
    rw [hcs]
    exact contMDiffOn_extChartAt
  have hd : ContMDiffOn J 𝓘(ℝ, F) ∞ d d.source := by
    rw [hds]
    exact contMDiffOn_extChartAt
  have hct : c.target = (extChartAt I x).target := by
    ext v
    simp [c, I.range_eq_univ]
  have hdt : d.target = (extChartAt J (f x)).target := by
    ext v
    simp [d, J.range_eq_univ]
  have hci : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target := by
    rw [hct]
    exact contMDiffOn_extChartAt_symm x
  have hdi : ContMDiffOn 𝓘(ℝ, F) J ∞ d.symm d.target := by
    rw [hdt]
    exact contMDiffOn_extChartAt_symm (f x)
  set g : E → F := fun v => d (f (c.symm v)) with hg
  set U : Set E := c.target ∩ c.symm ⁻¹' (O ∩ f ⁻¹' d.source) with hU
  have hUo : IsOpen U :=
    c.isOpen_inter_preimage_symm (hf.continuousOn.isOpen_inter_preimage hO d.open_source)
  have hgU : ContDiffOn ℝ ∞ g U := by
    rw [← contMDiffOn_iff_contDiffOn]
    refine hd.comp (hf.comp (hci.mono inter_subset_left) fun v hv => hv.2.1) fun v hv => hv.2.2
  have hu : c x ∈ U := by
    refine ⟨c.map_source hxc, ?_⟩
    change c.symm (c x) ∈ O ∩ f ⁻¹' d.source
    rw [c.left_inv hxc]
    exact ⟨hx, hfxd⟩
  have hgA : HasFDerivAt g (A : E →L[ℝ] F) (c x) := by
    have h : HasFDerivWithinAt g (A : E →L[ℝ] F) (range I) (c x) := hA.2
    rwa [I.range_eq_univ, hasFDerivWithinAt_univ] at h
  have hgx : ContDiffAt ℝ ∞ g (c x) := hgU.contDiffAt (hUo.mem_nhds hu)
  let T := hgx.toOpenPartialHomeomorph g hgA (by simp)
  have hT : (T : E → F) = g := hgx.toOpenPartialHomeomorph_coe hgA (by simp)
  set V : Set E := U ∩ fderiv ℝ g ⁻¹' range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F) with hV
  have hVo : IsOpen V :=
    (hgU.continuousOn_fderiv_of_isOpen hUo (by simp)).isOpen_inter_preimage hUo
      ContinuousLinearEquiv.isOpen
  let P : OpenPartialHomeomorph M N := (c.trans (T.restrOpen V hVo)).trans d.symm
  have hPsource : ∀ y ∈ P.source, y ∈ c.source ∧ c y ∈ V := fun y hy => ⟨hy.1.1, hy.1.2.2⟩
  have hPf : EqOn f P P.source := fun y hy => by
    obtain ⟨hyc, hyV⟩ := hPsource y hy
    have h1 := hyV.1.2
    change c.symm (c y) ∈ O ∩ f ⁻¹' d.source at h1
    rw [c.left_inv hyc] at h1
    change f y = d.symm (T (c y))
    rw [hT]
    change f y = d.symm (d (f (c.symm (c y))))
    rw [c.left_inv hyc, d.left_inv h1.2]
  have hxP : x ∈ P.source := by
    have hxV : c x ∈ V := ⟨hu, A, hgA.fderiv.symm⟩
    refine ⟨⟨hxc, hgx.mem_toOpenPartialHomeomorph_source hgA (by simp), hxV⟩, ?_⟩
    change T (c x) ∈ d.target
    rw [hT]
    change d (f (c.symm (c x))) ∈ d.target
    rw [c.left_inv hxc]
    exact d.map_source hfxd
  have hPO : P.source ⊆ O := fun y hy => by
    obtain ⟨hyc, hyV⟩ := hPsource y hy
    have h1 := hyV.1.2
    change c.symm (c y) ∈ O ∩ f ⁻¹' d.source at h1
    rw [c.left_inv hyc] at h1
    exact h1.1
  have hTi : ∀ w ∈ P.target, ContDiffAt ℝ ∞ T.symm (d w) := fun w hw => by
    have hwT : d w ∈ T.target := hw.2.1.1
    have hwV : T.symm (d w) ∈ V := hw.2.1.2
    obtain ⟨B, hB⟩ := hwV.2
    have hga : ContDiffAt ℝ ∞ g (T.symm (d w)) := hgU.contDiffAt (hUo.mem_nhds hwV.1)
    have h1 : HasFDerivAt T (B : E →L[ℝ] F) (T.symm (d w)) := by
      rw [hT, hB]
      exact (hga.differentiableAt (by simp)).hasFDerivAt
    have h2 : ContDiffAt ℝ ∞ T (T.symm (d w)) := by
      rw [hT]
      exact hga
    exact T.contDiffAt_symm hwT h1 h2
  let Ψ : PartialDiffeomorph I J M N ∞ :=
    { toFun := f
      invFun := P.toPartialEquiv.symm
      source := P.source
      target := P.target
      map_source' := fun y hy => by
        rw [hPf hy]
        exact P.toPartialEquiv.map_source hy
      map_target' := fun w hw => P.toPartialEquiv.map_target hw
      left_inv' := fun y hy => by
        rw [hPf hy]
        exact P.toPartialEquiv.left_inv hy
      right_inv' := fun w hw =>
        (hPf (P.toPartialEquiv.map_target hw)).trans (P.toPartialEquiv.right_inv hw)
      open_source := P.open_source
      open_target := P.open_target
      contMDiffOn_toFun := hf.mono hPO
      contMDiffOn_invFun := by
        intro w hw
        change ContMDiffWithinAt J I ∞ (fun w => c.symm (T.symm (d w))) P.target w
        have hwd : w ∈ d.source := hw.1
        have hwV : T.symm (d w) ∈ V := hw.2.1.2
        have h1 : ContMDiffAt J 𝓘(ℝ, F) ∞ d w := hd.contMDiffAt (d.open_source.mem_nhds hwd)
        have h2 : ContMDiffAt J 𝓘(ℝ, E) ∞ (fun w => T.symm (d w)) w :=
          (hTi w hw).contMDiffAt.comp w h1
        have h3 : ContMDiffAt 𝓘(ℝ, E) I ∞ c.symm (T.symm (d w)) :=
          hci.contMDiffAt (c.open_target.mem_nhds hwV.1.1)
        exact (h3.comp w h2).contMDiffWithinAt }
  exact Ψ.isLocalDiffeomorphAt I J ∞ (show x ∈ Ψ.source from hxP)

theorem exists_partialDiffeomorph_of_isLocalDiffeomorphAt {E F H G M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace G] {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ F G} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N]
    [ChartedSpace G N] {f : M → N} {x : M} (hf : IsLocalDiffeomorphAt I J ∞ f x) :
    ∃ Ψ : PartialDiffeomorph I J M N ∞, x ∈ Ψ.source ∧ EqOn f Ψ Ψ.source := by
  refine ⟨hf.localInverse.symm, hf.localInverse_mem_target, fun y hy => ?_⟩
  have h1 : hf.localInverse.toPartialEquiv.symm y ∈ hf.localInverse.source :=
    hf.localInverse.toPartialEquiv.map_target hy
  have h2 := hf.localInverse_right_inv h1
  change f (hf.localInverse.toPartialEquiv (hf.localInverse.toPartialEquiv.symm y)) =
    hf.localInverse.toPartialEquiv.symm y at h2
  rw [hf.localInverse.toPartialEquiv.right_inv hy] at h2
  exact h2

theorem exists_regularValue {n : ℕ} {W : Type*} [TopologicalSpace W] [SecondCountableTopology W]
    [ChartedSpace (Fin n → ℝ) W] [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ W] {f : W → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ∞ f) {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Ioo a b, ∀ x, f x = t → mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) f x ≠ 0 := by
  obtain ⟨s, hs, hcov⟩ := TopologicalSpace.countable_cover_nhds
    fun x : W => (chartAt (Fin n → ℝ) x).open_source.mem_nhds (mem_chart_source _ x)
  set C : Set W := {x | mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) f x = 0} with hC
  have hnull : volume (f '' C) = 0 := by
    have hsub : f '' C ⊆ ⋃ p ∈ s, (f ∘ (chartAt (Fin n → ℝ) p).symm) ''
        ((chartAt (Fin n → ℝ) p).target ∩
          {v | ¬Surjective (fderiv ℝ (f ∘ (chartAt (Fin n → ℝ) p).symm) v)}) := by
      rintro _ ⟨x, hx, rfl⟩
      have hxc : x ∈ ⋃ p ∈ s, (chartAt (Fin n → ℝ) p).source := by
        rw [hcov]
        exact mem_univ x
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hxc
      set e := chartAt (Fin n → ℝ) p with he
      refine mem_iUnion₂.2 ⟨p, hp, e x, ⟨e.map_source hxp, ?_⟩, ?_⟩
      · have hsymm : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) e.symm (e x) :=
          mdifferentiableAt_atlas_symm (chart_mem_atlas _ p) (e.map_source hxp)
        have hfx : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) f (e.symm (e x)) :=
          hf.mdifferentiableAt (by simp)
        have h0 : mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) f (e.symm (e x)) = 0 := by
          rw [e.left_inv hxp]
          exact hx
        have h1 := (hfx.hasMFDerivAt.comp (e x) hsymm.hasMFDerivAt).congr_mfderiv
          (show _ = (0 : (Fin n → ℝ) →L[ℝ] ℝ) by
            rw [h0]
            exact ContinuousLinearMap.zero_comp _)
        have h3 : HasFDerivAt (f ∘ e.symm) (0 : (Fin n → ℝ) →L[ℝ] ℝ) (e x) :=
          hasMFDerivAt_iff_hasFDerivAt.1 h1
        have h2 : fderiv ℝ (f ∘ e.symm) (e x) = 0 := h3.fderiv
        change ¬Surjective (fderiv ℝ (f ∘ e.symm) (e x))
        intro hsur
        obtain ⟨v, hv⟩ := hsur 1
        rw [h2] at hv
        exact zero_ne_one (α := ℝ) hv
      · change f (e.symm (e x)) = f x
        rw [e.left_inv hxp]
    refine measure_mono_null hsub ((measure_biUnion_null_iff hs).2 fun p _ => ?_)
    refine OAI.Analysis.Sard.measure_criticalValues volume _ _
      (chartAt (Fin n → ℝ) p).open_target fun v hv => ?_
    have h : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ∞ (f ∘ (chartAt (Fin n → ℝ) p).symm)
        (chartAt (Fin n → ℝ) p).target := hf.comp_contMDiffOn contMDiffOn_chart_symm
    exact (contMDiffOn_iff_contDiffOn.1 h).contDiffAt
      ((chartAt (Fin n → ℝ) p).open_target.mem_nhds hv)
  have hne : (Ioo a b \ f '' C).Nonempty := by
    refine nonempty_of_measure_ne_zero (μ := volume) ?_
    rw [measure_sdiff_null hnull, Real.volume_Ioo]
    simpa using hab
  obtain ⟨t, ht, htC⟩ := hne
  exact ⟨t, ht, fun x hx h => htC ⟨x, h, hx⟩⟩

def lineShrink (ε t : ℝ) : ℝ := ε / Real.sqrt (1 + t ^ 2) * t

def lineGrow (ε y : ℝ) : ℝ := y / Real.sqrt (ε ^ 2 - y ^ 2)

theorem contDiff_lineShrink (ε : ℝ) : ContDiff ℝ ∞ (lineShrink ε) := by
  have h : ∀ t : ℝ, (0 : ℝ) < 1 + t ^ 2 := fun t => by positivity
  have hs : ContDiff ℝ ∞ fun t : ℝ => Real.sqrt (1 + t ^ 2) :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt fun t => (h t).ne'
  exact (contDiff_const.div hs fun t => (Real.sqrt_pos.2 (h t)).ne').mul contDiff_id

theorem contDiffAt_lineGrow {ε y : ℝ} (hy : |y| < ε) : ContDiffAt ℝ ∞ (lineGrow ε) y := by
  have h : (0 : ℝ) < ε ^ 2 - y ^ 2 := by
    have := abs_lt.1 hy
    nlinarith
  have hs : ContDiffAt ℝ ∞ (fun y : ℝ => Real.sqrt (ε ^ 2 - y ^ 2)) y :=
    (contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt h.ne'
  exact contDiffAt_id.div hs (Real.sqrt_pos.2 h).ne'

theorem lineShrink_nonneg {ε t : ℝ} (hε : 0 < ε) : 0 ≤ lineShrink ε t ↔ 0 ≤ t := by
  have h : (0 : ℝ) < 1 + t ^ 2 := by positivity
  exact mul_nonneg_iff_of_pos_left (div_pos hε (Real.sqrt_pos.2 h))

theorem sq_sub_lineShrink_sq (ε t : ℝ) :
    ε ^ 2 - lineShrink ε t ^ 2 = (ε / Real.sqrt (1 + t ^ 2)) ^ 2 := by
  have h : (0 : ℝ) < 1 + t ^ 2 := by positivity
  rw [lineShrink, mul_pow, div_pow, Real.sq_sqrt h.le]
  field_simp
  ring

theorem abs_lineShrink_lt {ε t : ℝ} (hε : 0 < ε) : |lineShrink ε t| < ε := by
  have h : (0 : ℝ) < 1 + t ^ 2 := by positivity
  refine abs_lt_of_sq_lt_sq ?_ hε.le
  have h1 := sq_sub_lineShrink_sq ε t
  have h2 : 0 < (ε / Real.sqrt (1 + t ^ 2)) ^ 2 := by
    have := div_pos hε (Real.sqrt_pos.2 h)
    positivity
  linarith

theorem lineGrow_lineShrink {ε : ℝ} (hε : 0 < ε) (t : ℝ) : lineGrow ε (lineShrink ε t) = t := by
  have h : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hq := div_pos hε (Real.sqrt_pos.2 h)
  rw [lineGrow, sq_sub_lineShrink_sq, Real.sqrt_sq hq.le, lineShrink,
    mul_div_cancel_left₀ _ hq.ne']

theorem lineShrink_lineGrow {ε y : ℝ} (hε : 0 < ε) (hy : |y| < ε) :
    lineShrink ε (lineGrow ε y) = y := by
  have h : (0 : ℝ) < ε ^ 2 - y ^ 2 := by
    have := abs_lt.1 hy
    nlinarith
  have hr := Real.sqrt_pos.2 h
  have h1 : 1 + (y / Real.sqrt (ε ^ 2 - y ^ 2)) ^ 2 = (ε / Real.sqrt (ε ^ 2 - y ^ 2)) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt h.le]
    field_simp
    ring
  rw [lineShrink, lineGrow, h1, Real.sqrt_sq (div_pos hε hr).le]
  field_simp

theorem exists_bicollar_level {m : ℕ} {W : Type u} [TopologicalSpace W] [T2Space W]
    [SecondCountableTopology W] [ChartedSpace (Fin (m + 2) → ℝ) W]
    [IsManifold (closedModel (m + 2)) ∞ W] {f : W → ℝ}
    (hf : ContMDiff (closedModel (m + 2)) 𝓘(ℝ) ∞ f) (a : ℝ)
    (hreg : ∀ x, f x = a → mfderiv (closedModel (m + 2)) 𝓘(ℝ) f x ≠ 0)
    (hcpt : IsCompact (f ⁻¹' {a})) :
    ∃ (S : CompactManifold.{u} (closedModel (m + 1))) (β : S × ℝ → W),
      IsSmoothOpenEmbedding ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) (closedModel (m + 2)) β ∧
      β ⁻¹' {x | a ≤ f x} = univ ×ˢ Ici (0 : ℝ) ∧
      frontier {x | a ≤ f x} = range fun s => β (s, 0) := by
  classical
  rcases (f ⁻¹' {a}).eq_empty_or_nonempty with hempty | hne
  · obtain ⟨S, hS⟩ : ∃ S : CompactManifold.{u} (closedModel (m + 1)), IsEmpty S := by
      let _ := ChartedSpace.empty (Fin (m + 1) → ℝ) PEmpty.{u + 1}
      have : HasGroupoid PEmpty.{u + 1} (contDiffGroupoid ∞ (closedModel (m + 1))) :=
        ⟨fun h _ => h.elim⟩
      have : IsManifold (closedModel (m + 1)) ∞ PEmpty.{u + 1} := IsManifold.mk' _ _ _
      exact ⟨{ carrier := PEmpty.{u + 1} }, inferInstanceAs (IsEmpty PEmpty.{u + 1})⟩
    have hne : ∀ x, f x ≠ a := fun x hx => eq_empty_iff_forall_notMem.1 hempty x hx
    let β : S × ℝ → W := fun p => isEmptyElim p.1
    refine ⟨S, β, ⟨?_, fun p => isEmptyElim p.1⟩, ?_, ?_⟩
    · refine IsOpenEmbedding.of_continuous_injective_isOpenMap
        (continuous_iff_continuousAt.2 fun p => isEmptyElim p.1) (fun p => isEmptyElim p.1)
        fun s _ => ?_
      convert isOpen_empty
      refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨p, -, -⟩ := hx
      exact isEmptyElim p.1
    · exact Set.ext fun p => isEmptyElim p.1
    · have hclopen : IsClopen {x | a ≤ f x} := by
        refine ⟨isClosed_le continuous_const hf.continuous, ?_⟩
        rw [show {x | a ≤ f x} = {x | a < f x} from
          Set.ext fun x => ⟨fun h => lt_of_le_of_ne h (Ne.symm (hne x)), le_of_lt (α := ℝ)⟩]
        exact isOpen_lt continuous_const hf.continuous
      rw [hclopen.frontier_eq]
      refine (eq_empty_of_forall_notMem fun x hx => ?_).symm
      obtain ⟨y, -⟩ := hx
      exact isEmptyElim y
  set g : W → Fin 1 → ℝ := fun x _ => f x - a with hg
  have hgs : ContMDiff 𝓘(ℝ, Fin (m + 2) → ℝ) 𝓘(ℝ, Fin 1 → ℝ) ∞ g :=
    contMDiff_pi_module_iff.2 fun _ => hf.sub contMDiff_const
  set L : Set W := Transversality.levelSet g univ with hL
  have hmem : ∀ x, x ∈ L ↔ f x = a := fun x => by
    refine ⟨fun h => ?_, fun h => ⟨mem_univ _, ?_⟩⟩
    · exact sub_eq_zero.1 (congrFun (show g x = 0 from h.2) 0)
    · exact funext fun _ => sub_eq_zero.2 h
  have hsurj : ∀ z : L, Surjective
      (mfderiv 𝓘(ℝ, Fin (m + 2) → ℝ) 𝓘(ℝ, Fin 1 → ℝ) g z.1) := fun z => by
    have h1 : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, Fin 1 → ℝ) (fun t : ℝ => fun _ : Fin 1 => t - a) (f z.1)
        (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ) :=
      (hasFDerivAt_pi.2 fun _ => (hasFDerivAt_id (f z.1)).sub_const a).hasMFDerivAt
    have h2 := (h1.comp z.1 (hf.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    change Surjective (mfderiv 𝓘(ℝ, Fin (m + 2) → ℝ) 𝓘(ℝ, Fin 1 → ℝ)
      ((fun t : ℝ => fun _ : Fin 1 => t - a) ∘ f) z.1)
    rw [h2]
    intro w
    set D : (Fin (m + 2) → ℝ) →L[ℝ] ℝ := mfderiv (closedModel (m + 2)) 𝓘(ℝ) f z.1 with hD
    obtain ⟨v, hv⟩ : ∃ v, D v ≠ 0 := by
      by_contra h
      push Not at h
      exact hreg z.1 ((hmem z.1).1 z.2) (ContinuousLinearMap.ext h)
    refine ⟨(w 0 / D v) • v, funext fun i => ?_⟩
    change D ((w 0 / D v) • v) = w i
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv, Subsingleton.elim i 0]
  have hslice : ∀ z : L, ∃ T : Transversality.SliceChart (m := m + 2) (m + 1) g univ,
      z.1 ∈ T.θ.source := fun z =>
    (Transversality.exists_sliceChart isOpen_univ hgs.contMDiffOn (mem_univ z.1) (hsurj z)).2
      (m + 1) (by omega)
  choose sc hsc using hslice
  let _ : ChartedSpace (Fin (m + 1) → ℝ) L := Transversality.levelCharts sc hsc
  have _ : IsManifold 𝓘(ℝ, Fin (m + 1) → ℝ) ∞ L := Transversality.isManifold_levelCharts sc hsc
  have hLf : L = f ⁻¹' {a} := Set.ext hmem
  have _ : CompactSpace L := isCompact_iff_compactSpace.1 (hLf ▸ hcpt)
  have _ : Nonempty L := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨⟨x, (hmem x).2 hx⟩⟩
  let S : CompactManifold.{u} (closedModel (m + 1)) := { carrier := L }
  have hvs : ContMDiff 𝓘(ℝ, Fin (m + 1) → ℝ) 𝓘(ℝ, Fin (m + 2) → ℝ) ∞
      (Subtype.val : L → W) := Transversality.contMDiff_val_levelSet sc hsc
  obtain ⟨N, e, he, hemb, hed⟩ := Transversality.exists_closedEmbedding (m := m + 2) W
  have hje : IsClosedEmbedding fun y : L => e y.1 := by
    refine hemb.comp (IsClosed.isClosedEmbedding_subtypeVal (hLf ▸ ?_))
    exact isClosed_singleton.preimage hf.continuous
  have hjs : ContMDiff 𝓘(ℝ, Fin (m + 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞
      fun y : L => e y.1 := he.comp hvs
  have hjd : ∀ y : L, Injective (mfderiv 𝓘(ℝ, Fin (m + 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
      (fun y : L => e y.1) y) := fun y => by
    have h := mfderiv_comp y (he.mdifferentiableAt (x := y.1) (by simp))
      (hvs.mdifferentiableAt (x := y) (by simp))
    change Injective (mfderiv 𝓘(ℝ, Fin (m + 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
      (e ∘ Subtype.val) y)
    rw [h]
    exact (hed y.1).comp (Transversality.injective_mfderiv_val_levelSet sc hsc y)
  obtain ⟨π, hπ, hπs⟩ := Transversality.exists_smooth_nearestPoint (k := m + 1) _ hje hjs hjd
  set ρ : W → L := fun w => π (e w) with hρ
  have hρj : ∀ y : L, ρ y.1 = y := hπ
  set O : Set W := interior {w | ContMDiffAt (closedModel (m + 2)) (closedModel (m + 1)) ∞ ρ w}
    with hO
  have hLO : ∀ y : L, y.1 ∈ O := fun y => by
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [(he.continuous.tendsto y.1).eventually (hπs y)] with w hw
    exact hw.comp w he.contMDiffAt
  set Φ : W → L × ℝ := fun w => (ρ w, f w - a) with hΦ
  have hρs : ∀ w ∈ O, ContMDiffAt (closedModel (m + 2)) (closedModel (m + 1)) ∞ ρ w :=
    fun w hw => interior_subset (s := {w | ContMDiffAt (closedModel (m + 2))
      (closedModel (m + 1)) ∞ ρ w}) hw
  have hΦs : ContMDiffOn (closedModel (m + 2)) ((closedModel (m + 1)).prod 𝓘(ℝ)) ∞ Φ O :=
    fun w hw => ((hρs w hw).prodMk (hf.sub contMDiff_const).contMDiffAt).contMDiffWithinAt
  have hΦl : ∀ y : L, IsLocalDiffeomorphAt (closedModel (m + 2))
      ((closedModel (m + 1)).prod 𝓘(ℝ)) ∞ Φ y.1 := fun y => by
    have hρd : MDifferentiableAt (closedModel (m + 2)) (closedModel (m + 1)) ρ y.1 :=
      (hρs y.1 (hLO y)).mdifferentiableAt (by simp)
    set P : (Fin (m + 2) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) :=
      mfderiv (closedModel (m + 2)) (closedModel (m + 1)) ρ y.1 with hP
    set D : (Fin (m + 2) → ℝ) →L[ℝ] ℝ := mfderiv (closedModel (m + 2)) 𝓘(ℝ) f y.1 with hD
    set J : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 2) → ℝ) :=
      mfderiv (closedModel (m + 1)) (closedModel (m + 2)) (Subtype.val : L → W) y with hJ
    have hvd := hvs.mdifferentiableAt (x := y) (by simp)
    have hPJ : ∀ u, P (J u) = u := fun u => by
      have h := mfderiv_comp_of_eq hρd hvd (y := y.1) rfl
      rw [show ρ ∘ (Subtype.val : L → W) = id from funext hρj, mfderiv_id] at h
      exact (DFunLike.congr_fun h u).symm
    have hDJ : ∀ u, D (J u) = 0 := fun u => by
      have h := mfderiv_comp_of_eq (hf.mdifferentiableAt (x := y.1) (by simp)) hvd (y := y.1) rfl
      rw [show f ∘ (Subtype.val : L → W) = fun _ => a from funext fun z => (hmem z.1).1 z.2,
        mfderiv_const] at h
      exact (DFunLike.congr_fun h u).symm
    obtain ⟨v, hv⟩ : ∃ v, D v = 1 := by
      obtain ⟨v, hv⟩ : ∃ v, D v ≠ 0 := by
        by_contra h
        push Not at h
        exact hreg y.1 ((hmem y.1).1 y.2) (ContinuousLinearMap.ext h)
      exact ⟨(D v)⁻¹ • v, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]⟩
    have hsur : Surjective (P.prod D) := fun q => by
      refine ⟨J q.1 + q.2 • (v - J (P v)), Prod.ext ?_ ?_⟩
      · change P (J q.1 + q.2 • (v - J (P v))) = q.1
        rw [map_add, map_smul, map_sub, hPJ, hPJ, sub_self, smul_zero, add_zero]
      · change D (J q.1 + q.2 • (v - J (P v))) = q.2
        rw [map_add, map_smul, map_sub, hDJ, hDJ, sub_zero, zero_add, hv, smul_eq_mul, mul_one]
    have hinj : Injective (P.prod D) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (P.prod D : (Fin (m + 2) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) × ℝ))
        (by simp)).2 hsur
    let A : (Fin (m + 2) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ) × ℝ :=
      (LinearEquiv.ofBijective
        (P.prod D : (Fin (m + 2) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) × ℝ)
        ⟨hinj, hsur⟩).toContinuousLinearEquiv
    refine isLocalDiffeomorphAt_of_hasMFDerivAt isOpen_interior hΦs (hLO y) A ?_
    have h1 := hρd.hasMFDerivAt
    have h2 : HasMFDerivAt (closedModel (m + 2)) 𝓘(ℝ) (fun w => f w - a) y.1 D := by
      have h := ((hasFDerivAt_id (f y.1)).sub_const a).hasMFDerivAt.comp y.1
        (hf.mdifferentiableAt (x := y.1) (by simp)).hasMFDerivAt
      exact h.congr_mfderiv (ContinuousLinearMap.id_comp _)
    exact h1.prodMk h2
  have hΦinj : InjOn Φ (f ⁻¹' {a}) := fun x hx x' hx' h => by
    have h1 := congrArg Prod.fst h
    change ρ x = ρ x' at h1
    rw [hρj ⟨x, (hmem x).2 hx⟩, hρj ⟨x', (hmem x').2 hx'⟩] at h1
    exact congrArg Subtype.val h1
  obtain ⟨t, ht, htinj⟩ := hΦinj.exists_mem_nhdsSet hcpt
    (fun x hx => (hΦl ⟨x, (hmem x).2 hx⟩).contMDiffAt.continuousAt)
    (fun x hx => by
      obtain ⟨Ψ, hx', hΨ⟩ :=
        exists_partialDiffeomorph_of_isLocalDiffeomorphAt (hΦl ⟨x, (hmem x).2 hx⟩)
      refine ⟨Ψ.source, Ψ.open_source.mem_nhds hx', fun p hp q hq h => ?_⟩
      exact Ψ.toPartialEquiv.injOn hp hq ((hΨ hp).symm.trans (h.trans (hΨ hq))))
  set O' : Set W := interior t ∩ {w | IsLocalDiffeomorphAt (closedModel (m + 2))
    ((closedModel (m + 1)).prod 𝓘(ℝ)) ∞ Φ w} with hO'
  have hO'o : IsOpen O' := by
    refine isOpen_interior.inter (isOpen_iff_mem_nhds.2 fun w hw => ?_)
    obtain ⟨Ψ, hw', hΨ⟩ := exists_partialDiffeomorph_of_isLocalDiffeomorphAt hw
    refine Filter.mem_of_superset (Ψ.open_source.mem_nhds hw') fun p hp => ?_
    let Ξ : PartialDiffeomorph (closedModel (m + 2)) ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ))
        W (L × ℝ) ∞ :=
      { toFun := Φ
        invFun := Ψ.toPartialEquiv.symm
        source := Ψ.source
        target := Ψ.target
        map_source' := fun q hq => by
          rw [hΨ hq]
          exact Ψ.toPartialEquiv.map_source hq
        map_target' := fun q hq => Ψ.toPartialEquiv.map_target hq
        left_inv' := fun q hq => by
          rw [hΨ hq]
          exact Ψ.toPartialEquiv.left_inv hq
        right_inv' := fun q hq =>
          (hΨ (Ψ.toPartialEquiv.map_target hq)).trans (Ψ.toPartialEquiv.right_inv hq)
        open_source := Ψ.open_source
        open_target := Ψ.open_target
        contMDiffOn_toFun := Ψ.contMDiffOn_toFun.congr hΨ
        contMDiffOn_invFun := Ψ.contMDiffOn_invFun }
    exact Ξ.isLocalDiffeomorphAt _ _ _ (show p ∈ Ξ.source from hp)
  have hLO' : ∀ y : L, y.1 ∈ O' := fun y =>
    ⟨mem_interior_iff_mem_nhds.2 (nhds_le_nhdsSet (x := y.1) (s := f ⁻¹' {a}) ((hmem y.1).1 y.2) ht),
      hΦl y⟩
  have hO'inj : InjOn Φ O' := htinj.mono fun w hw => interior_subset hw.1
  have hΦc : ContinuousOn Φ O' := fun w hw => hw.2.contMDiffAt.continuousAt.continuousWithinAt
  have himage : IsOpen (Φ '' O') := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨Ψ, hw', hΨ⟩ := exists_partialDiffeomorph_of_isLocalDiffeomorphAt hw.2
    have hopen : IsOpen (Ψ.target ∩ Ψ.toPartialEquiv.symm ⁻¹' O') :=
      Ψ.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage Ψ.open_target hO'o
    refine Filter.mem_of_superset (hopen.mem_nhds ⟨?_, ?_⟩) ?_
    · rw [hΨ hw']
      exact Ψ.toPartialEquiv.map_source hw'
    · change Ψ.toPartialEquiv.symm (Φ w) ∈ O'
      rw [hΨ hw']
      exact (Ψ.toPartialEquiv.left_inv hw').symm ▸ hw
    · rintro q ⟨hq, hq'⟩
      exact ⟨_, hq', (hΨ (Ψ.toPartialEquiv.map_target hq)).trans (Ψ.toPartialEquiv.right_inv hq)⟩
  obtain ⟨ε, hε, htube⟩ : ∃ ε > (0 : ℝ), (univ : Set L) ×ˢ Ioo (-ε) ε ⊆ Φ '' O' := by
    have hsub : (univ : Set L) ×ˢ ({0} : Set ℝ) ⊆ Φ '' O' := by
      rintro ⟨y, s⟩ ⟨-, hs⟩
      refine ⟨y.1, hLO' y, Prod.ext (hρj y) ?_⟩
      change f y.1 - a = s
      rw [(hmem y.1).1 y.2, sub_self]
      exact (mem_singleton_iff.1 hs).symm
    obtain ⟨u, v, -, hv, hu, h0, huv⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton himage hsub
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0 rfl)
    refine ⟨ε, hε, (prod_mono hu fun s hs => hball ?_).trans huv⟩
    rw [Real.ball_eq_Ioo, zero_sub, zero_add]
    exact hs
  have _ : Nonempty W := hne.to_type
  set G : L × ℝ → W := invFunOn Φ O' with hG
  have hGl : ∀ w ∈ O', G (Φ w) = w := fun w hw => hO'inj.leftInvOn_invFunOn hw
  have hGmem : ∀ q ∈ Φ '' O', G q ∈ O' ∧ Φ (G q) = q := fun q hq =>
    ⟨invFunOn_mem hq, invFunOn_eq hq⟩
  have hGs : ∀ q ∈ Φ '' O', ContMDiffAt ((closedModel (m + 1)).prod 𝓘(ℝ)) (closedModel (m + 2))
      ∞ G q := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨Ψ, hw', hΨ⟩ := exists_partialDiffeomorph_of_isLocalDiffeomorphAt hw.2
    have hq : Φ w ∈ Ψ.target := by
      rw [hΨ hw']
      exact Ψ.toPartialEquiv.map_source hw'
    have hback : Ψ.toPartialEquiv.symm (Φ w) = w := by
      rw [hΨ hw']
      exact Ψ.toPartialEquiv.left_inv hw'
    have hsmooth := Ψ.contMDiffOn_invFun.contMDiffAt (Ψ.open_target.mem_nhds hq)
    refine hsmooth.congr_of_eventuallyEq ?_
    have h1 : ∀ᶠ q in 𝓝 (Φ w), Ψ.toPartialEquiv.symm q ∈ O' :=
      hsmooth.continuousAt.eventually
        (hO'o.mem_nhds (show Ψ.toPartialEquiv.symm (Φ w) ∈ O' from hback.symm ▸ hw))
    filter_upwards [h1, Ψ.open_target.mem_nhds hq] with q hq1 hq2
    have h2 : Φ (Ψ.toPartialEquiv.symm q) = q :=
      (hΨ (Ψ.toPartialEquiv.map_target hq2)).trans (Ψ.toPartialEquiv.right_inv hq2)
    change G q = Ψ.toPartialEquiv.symm q
    rw [← hGl _ hq1, h2]
  set β : L × ℝ → W := fun p => G (p.1, lineShrink ε p.2) with hβ
  have hin : ∀ p : L × ℝ, (p.1, lineShrink ε p.2) ∈ Φ '' O' := fun p =>
    htube ⟨mem_univ _, abs_lt.1 (abs_lineShrink_lt hε)⟩
  have hfβ : ∀ p : L × ℝ, ρ (β p) = p.1 ∧ f (β p) - a = lineShrink ε p.2 := fun p => by
    have h := (hGmem _ (hin p)).2
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  set target : Set W := O' ∩ Φ ⁻¹' (univ ×ˢ Ioo (-ε) ε) with htarget
  have htgt : ∀ w ∈ target, |f w - a| < ε := fun w hw => abs_lt.2 hw.2.2
  let B : PartialDiffeomorph ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) (closedModel (m + 2))
      (L × ℝ) W ∞ :=
    { toFun := β
      invFun := fun w => (ρ w, lineGrow ε (f w - a))
      source := univ
      target := target
      map_source' := fun p _ => by
        refine ⟨(hGmem _ (hin p)).1, ?_⟩
        change Φ (β p) ∈ univ ×ˢ Ioo (-ε) ε
        rw [show Φ (β p) = (p.1, lineShrink ε p.2) from (hGmem _ (hin p)).2]
        exact ⟨mem_univ _, abs_lt.1 (abs_lineShrink_lt hε)⟩
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun p _ => by
        refine Prod.ext (hfβ p).1 ?_
        change lineGrow ε (f (β p) - a) = p.2
        rw [(hfβ p).2, lineGrow_lineShrink hε]
      right_inv' := fun w hw => by
        change G (ρ w, lineShrink ε (lineGrow ε (f w - a))) = w
        rw [lineShrink_lineGrow hε (htgt w hw)]
        exact hGl w hw.1
      open_source := isOpen_univ
      open_target := hΦc.isOpen_inter_preimage hO'o (isOpen_univ.prod isOpen_Ioo)
      contMDiffOn_toFun := fun p _ => by
        have h1 : ContMDiff ((closedModel (m + 1)).prod 𝓘(ℝ)) ((closedModel (m + 1)).prod 𝓘(ℝ))
            ∞ fun p : L × ℝ => (p.1, lineShrink ε p.2) :=
          contMDiff_fst.prodMk ((contDiff_lineShrink ε).contMDiff.comp contMDiff_snd)
        exact ((hGs _ (hin p)).comp p h1.contMDiffAt).contMDiffWithinAt
      contMDiffOn_invFun := fun w hw => by
        have h1 : ContMDiffAt (closedModel (m + 2)) (closedModel (m + 1)) ∞ ρ w :=
          contMDiffAt_fst.comp w hw.1.2.contMDiffAt
        have h2 : ContMDiffAt (closedModel (m + 2)) 𝓘(ℝ) ∞ (fun w => lineGrow ε (f w - a)) w :=
          (contDiffAt_lineGrow (htgt w hw)).contMDiffAt.comp w
            (hf.sub contMDiff_const).contMDiffAt
        exact (h1.prodMk h2).contMDiffWithinAt }
  have hopen : IsOpenEmbedding β := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuousOn_univ.1 B.contMDiffOn_toFun.continuousOn)
      (fun p q h => B.toPartialEquiv.injOn (mem_univ p) (mem_univ q) h) fun s hs => ?_
    have h : β '' s = target ∩ B.toPartialEquiv.symm ⁻¹' s := by
      refine Subset.antisymm ?_ fun w hw => ?_
      · rintro _ ⟨p, hp, rfl⟩
        refine ⟨B.toPartialEquiv.map_source (mem_univ p), ?_⟩
        change B.toPartialEquiv.symm (B.toPartialEquiv p) ∈ s
        rwa [B.toPartialEquiv.left_inv (mem_univ p)]
      · exact ⟨_, hw.2, B.toPartialEquiv.right_inv hw.1⟩
    rw [h]
    exact B.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage B.open_target hs
  have hpre : β ⁻¹' {x | a ≤ f x} = univ ×ˢ Ici (0 : ℝ) := by
    ext p
    change a ≤ f (β p) ↔ p ∈ univ ×ˢ Ici (0 : ℝ)
    rw [← sub_nonneg, (hfβ p).2, lineShrink_nonneg hε, mem_prod, mem_Ici]
    exact (and_iff_right (mem_univ _)).symm
  refine ⟨S, β, ⟨hopen, fun p => B.isLocalDiffeomorphAt _ _ _ (show p ∈ B.source from
    mem_univ p)⟩, hpre, ?_⟩
  have hlevel : ∀ y : L, β (y, 0) = y.1 := fun y => by
    have h : Φ y.1 = (y, lineShrink ε 0) := by
      refine Prod.ext (hρj y) ?_
      change f y.1 - a = lineShrink ε 0
      rw [(hmem y.1).1 y.2, sub_self, lineShrink, mul_zero]
    change G (y, lineShrink ε 0) = y.1
    rw [← h]
    exact hGl _ (hLO' y)
  have hclosed : IsClosed {x | a ≤ f x} := isClosed_le continuous_const hf.continuous
  rw [hclosed.frontier_eq]
  refine Subset.antisymm (fun x hx => ?_) ?_
  · have hxa : f x = a := by
      refine le_antisymm (le_of_not_gt fun h => hx.2 ?_) hx.1
      exact interior_maximal (fun w (hw : a < f w) => show a ≤ f w from hw.le)
        (isOpen_lt continuous_const hf.continuous) h
    exact ⟨⟨x, (hmem x).2 hxa⟩, hlevel _⟩
  · rintro _ ⟨y, rfl⟩
    have h0 : (y, (0 : ℝ)) ∈ β ⁻¹' {x | a ≤ f x} := by
      rw [hpre]
      exact ⟨mem_univ _, self_mem_Ici⟩
    refine ⟨h0, fun h => ?_⟩
    have h1 : (y, (0 : ℝ)) ∈ interior (β ⁻¹' {x | a ≤ f x}) :=
      preimage_interior_subset_interior_preimage hopen.continuous h
    rw [hpre, interior_prod_eq, interior_univ, interior_Ici] at h1
    exact lt_irrefl (0 : ℝ) h1.2

theorem exists_initial_level {m : ℕ} {W : Type u} [TopologicalSpace W]
    [ChartedSpace (Fin (m + 2) → ℝ) W] [IsManifold (closedModel (m + 2)) ∞ W]
    (h : W ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 × ℝ) (r : ℝ) :
    ∃ (S : CompactManifold.{u} (closedModel (m + 1))) (β : S × ℝ → W) (side : Set W),
      IsSmoothOpenEmbedding ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) (closedModel (m + 2)) β ∧
      IsClosed side ∧ β ⁻¹' side = univ ×ˢ Ici (0 : ℝ) ∧
      frontier side = (range fun s => β (s, 0)) ∧ side ⊆ {x | r ≤ (h x).2} ∧
      ∃ b : ℝ, {x | b ≤ (h x).2} ⊆ side := by
  have : T2Space W := h.symm.t2Space
  have : SecondCountableTopology W := h.secondCountableTopology
  have : LocallyCompactSpace W := ChartedSpace.locallyCompactSpace (Fin (m + 2) → ℝ) W
  have : SigmaCompactSpace W := sigmaCompactSpace_of_locallyCompact_secondCountable
  set p : W → ℝ := fun x => (h x).2 with hp
  have hpc : Continuous p := continuous_snd.comp h.continuous
  obtain ⟨g, hg, -⟩ := hpc.exists_contMDiff_approx (closedModel (m + 2)) ⊤
    (ε := fun _ => 1) continuous_const fun _ => one_pos
  have hgs : ContMDiff (closedModel (m + 2)) 𝓘(ℝ) ∞ g := g.contMDiff
  have hgp : ∀ x, p x - 1 < g x ∧ g x < p x + 1 := fun x => by
    have h1 := hg x
    rw [Real.dist_eq, abs_lt] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  obtain ⟨a, ha, hreg⟩ := exists_regularValue hgs (show r + 2 < r + 3 by linarith)
  have hsub : g ⁻¹' {a} ⊆ h ⁻¹' (univ ×ˢ Icc (a - 1) (a + 1)) := fun x (hx : g x = a) =>
    ⟨mem_univ _, by
      have := hgp x
      exact ⟨by change a - 1 ≤ p x; linarith, by change p x ≤ a + 1; linarith⟩⟩
  have hcpt : IsCompact (g ⁻¹' {a}) :=
    (h.isCompact_preimage.2 (isCompact_univ.prod isCompact_Icc)).of_isClosed_subset
      (isClosed_singleton.preimage hgs.continuous) hsub
  obtain ⟨S, β, hβ, hpre, hfr⟩ := exists_bicollar_level hgs a hreg hcpt
  refine ⟨S, β, {x | a ≤ g x}, hβ, isClosed_le continuous_const hgs.continuous, hpre, hfr,
    fun x (hx : a ≤ g x) => ?_, a + 1, fun x (hx : a + 1 ≤ p x) => ?_⟩
  · change r ≤ p x
    linarith [(hgp x).2, ha.1]
  · change a ≤ g x
    linarith [(hgp x).1]

end Novikov.EndCollar
