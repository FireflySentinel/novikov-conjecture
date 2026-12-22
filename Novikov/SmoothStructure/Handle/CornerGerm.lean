module

public import Novikov.SmoothStructure.Handle.CollarUniqueness
public import Novikov.SmoothStructure.Product.ModelChange
public import Novikov.HomotopySphere.ProductModel
public import Novikov.SmoothCobordism.Basic
public import Mathlib.Geometry.Manifold.Instances.Icc

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.EndCobordism

open DiffStructure Collaring

def shrink (v : Time) : unitInterval :=
  ⟨time v / (1 + time v), div_nonneg (time_nonneg v) (by linarith [time_nonneg v]),
    (div_le_one (by linarith [time_nonneg v])).2 (by linarith [time_nonneg v])⟩

def stretchTime (u : ℝ) : Time := atTime (u / (1 - u))

theorem shrink_lt_one (v : Time) : (shrink v : ℝ) < 1 :=
  (div_lt_one (by linarith [time_nonneg v])).2 (lt_one_add _)

theorem stretchTime_shrink (v : Time) : stretchTime (shrink v) = v := by
  have h : 1 + time v ≠ 0 := by
    have := time_nonneg v
    positivity
  have e : (shrink v : ℝ) / (1 - (shrink v : ℝ)) = time v := by
    change time v / (1 + time v) / (1 - time v / (1 + time v)) = time v
    rw [one_sub_div h, add_sub_cancel_right]
    field_simp
  rw [stretchTime, e, atTime_time]

theorem shrink_stretchTime {u : unitInterval} (hu : (u : ℝ) < 1) : shrink (stretchTime u) = u := by
  have h : (0 : ℝ) < 1 - u := sub_pos.2 hu
  have e : time (stretchTime u) = u / (1 - u) :=
    time_atTime_of_nonneg (div_nonneg u.2.1 h.le)
  refine Subtype.ext ?_
  change time (stretchTime u) / (1 + time (stretchTime u)) = u
  rw [e, one_add_div h.ne', sub_add_cancel]
  field_simp

theorem shrink_zero : shrink (atTime 0) = 0 := by
  refine Subtype.ext ?_
  change time (atTime 0) / (1 + time (atTime 0)) = 0
  rw [time_atTime_of_nonneg le_rfl, zero_div]

theorem contMDiff_shrink : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ shrink := by
  have a : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ fun v => time v / (1 + time v) :=
    contMDiff_time.div₀ (contMDiff_const.add contMDiff_time) fun v => by
      have := time_nonneg v
      positivity
  have m : ∀ v : Time, time v / (1 + time v) ∈ Icc (0 : ℝ) 1 := fun v => (shrink v).2
  have b := (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp_contMDiff a m
  refine b.congr fun v => ?_
  exact (projIcc_of_mem zero_le_one (m v)).symm

theorem contMDiffOn_stretchTime :
    ContMDiffOn (𝓡∂ 1) (𝓡∂ 1) ∞ (fun u : unitInterval => stretchTime u) {u | (u : ℝ) < 1} := by
  have c : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ fun u : unitInterval => (u : ℝ) :=
    contMDiff_subtypeVal_Icc
  have a : ContMDiffOn (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (fun u : unitInterval => (u : ℝ) / (1 - u))
      {u | (u : ℝ) < 1} :=
    c.contMDiffOn.div₀ (contMDiff_const.sub c).contMDiffOn fun u hu => (sub_pos.2 hu).ne'
  refine contMDiffOn_atTime.comp a fun u hu => ?_
  exact div_nonneg u.2.1 (sub_pos.2 hu).le

theorem isOpenEmbedding_shrink : IsOpenEmbedding shrink := by
  let e : OpenPartialHomeomorph Time unitInterval :=
    { toFun := shrink
      invFun := fun u => stretchTime u
      source := univ
      target := {u | (u : ℝ) < 1}
      map_source' := fun v _ => shrink_lt_one v
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun v _ => stretchTime_shrink v
      right_inv' := fun _ hu => shrink_stretchTime hu
      open_source := isOpen_univ
      open_target := isOpen_lt continuous_subtype_val continuous_const
      continuousOn_toFun := contMDiff_shrink.continuous.continuousOn
      continuousOn_invFun := contMDiffOn_stretchTime.continuousOn }
  exact e.isOpenEmbedding rfl

theorem shrink_le_half {v : Time} : (shrink v : ℝ) ≤ 1 / 2 ↔ time v ≤ 1 := by
  have h : (0 : ℝ) < 1 + time v := by linarith [time_nonneg v]
  change time v / (1 + time v) ≤ 1 / 2 ↔ time v ≤ 1
  rw [div_le_iff₀ h]
  constructor <;> intro <;> linarith

def half (v : Time) : Time := atTime (shrink v)

theorem time_half (v : Time) : time (half v) = shrink v :=
  time_atTime_of_nonneg (shrink v).2.1

theorem time_half_lt_one (v : Time) : time (half v) < 1 := by
  rw [time_half]
  exact shrink_lt_one v

theorem time_half_le {v : Time} : time (half v) ≤ 1 / 2 ↔ time v ≤ 1 := by
  rw [time_half]
  exact shrink_le_half

theorem stretch_half (v : Time) : stretchTime (time (half v)) = v := by
  rw [time_half]
  exact stretchTime_shrink v

theorem half_stretch {w : Time} (hw : time w < 1) : half (stretchTime (time w)) = w := by
  have e := shrink_stretchTime (u := ⟨time w, time_nonneg w, hw.le⟩) hw
  change atTime (shrink (stretchTime (time w))) = w
  rw [show shrink (stretchTime (time w)) = ⟨time w, time_nonneg w, hw.le⟩ from e]
  exact atTime_time w

theorem half_zero : half (atTime 0) = atTime 0 := by
  rw [half, shrink_zero]
  rfl

theorem contMDiff_half : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ half := by
  have a : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ fun v => (shrink v : ℝ) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_shrink
  exact contMDiffOn_atTime.comp_contMDiff a fun v => (shrink v).2.1

theorem isOpenEmbedding_half : IsOpenEmbedding half := by
  have s : ContinuousOn (fun w : Time => stretchTime (time w)) {w | time w < 1} := by
    have d : ContinuousOn (fun w : Time => time w / (1 - time w)) {w | time w < 1} :=
      continuous_time.continuousOn.div (continuous_const.sub continuous_time).continuousOn
        fun w hw => (sub_pos.2 hw).ne'
    exact continuous_atTime.comp_continuousOn d
  let e : OpenPartialHomeomorph Time Time :=
    { toFun := half
      invFun := fun w => stretchTime (time w)
      source := univ
      target := {w | time w < 1}
      map_source' := fun v _ => time_half_lt_one v
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun v _ => stretch_half v
      right_inv' := fun _ hw => half_stretch hw
      open_source := isOpen_univ
      open_target := isOpen_lt continuous_time continuous_const
      continuousOn_toFun := contMDiff_half.continuous.continuousOn
      continuousOn_invFun := s }
  exact e.isOpenEmbedding rfl

theorem contMDiffOn_invFun_of_isSmoothOpenEmbedding {E H E' H' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {P X : Type*} [TopologicalSpace P] [ChartedSpace H P] [TopologicalSpace X]
    [ChartedSpace H' X] [Nonempty P] {c : P → X}
    (h : SmoothCobordism.IsSmoothOpenEmbedding I J c) :
    ContMDiffOn J I ∞ (Function.invFun c) (range c) := by
  rintro _ ⟨p, rfl⟩
  have hp := h.isLocalDiffeomorph p
  have inj := h.isOpenEmbedding.injective
  have ev : Function.invFun c =ᶠ[𝓝 (c p)] hp.localInverse := by
    filter_upwards [hp.localInverse.open_source.mem_nhds hp.localInverse_mem_source] with y hy
    conv_lhs => rw [← hp.localInverse_right_inv hy]
    exact Function.leftInverse_invFun inj _
  have s : ContMDiffAt J I ∞ hp.localInverse (c p) :=
    hp.contMDiffOn_localInverse.contMDiffAt
      (hp.localInverse_open_source.mem_nhds hp.localInverse_mem_source)
  exact (s.congr_of_eventuallyEq ev).contMDiffWithinAt

def cornerEquiv (k : ℕ) :
    DiffStructure.ModelEquiv (((SmoothCobordism.closedModel k).prod 𝓘(ℝ, ℝ)).prod (𝓡∂ 1))
      (manifoldModel (k + 1 + 1)) where
  base :=
    ((show ((Fin k → ℝ) × ℝ) ≃ₜ (Fin (k + 1) → ℝ) from
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun v => (Fin.init v, v (Fin.last k))
        left_inv := fun p => Prod.ext (Fin.init_snoc (α := fun _ => ℝ) p.2 p.1)
          (Fin.snoc_last (α := fun _ => ℝ) p.2 p.1)
        right_inv := fun v => Fin.snoc_init_self (α := fun _ => ℝ) v
        continuous_toFun := by
          refine continuous_pi fun i => ?_
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [Fin.snoc_last]
            exact continuous_snd
          · simp only [Fin.snoc_castSucc]
            exact (continuous_apply j).comp continuous_fst
        continuous_invFun := (continuous_pi fun i => continuous_apply i.castSucc).prodMk
          (continuous_apply _) }).prodCongr (Homeomorph.refl (EuclideanHalfSpace 1))).trans
      (HomotopySphere.halfSpaceProdHomeomorph (k + 1))
  linear :=
    ((show ((Fin k → ℝ) × ℝ) ≃L[ℝ] (Fin (k + 1) → ℝ) from
      LinearEquiv.toContinuousLinearEquiv
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun v => (Fin.init v, v (Fin.last k))
          map_add' := fun a b => by
            funext i
            refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
          map_smul' := fun c a => by
            funext i
            refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
          left_inv := fun p => Prod.ext (Fin.init_snoc (α := fun _ => ℝ) p.2 p.1)
            (Fin.snoc_last (α := fun _ => ℝ) p.2 p.1)
          right_inv := fun v => Fin.snoc_init_self (α := fun _ => ℝ) v }).prodCongr
            (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1)))).trans
      (HomotopySphere.vectorProdLinearEquiv (k + 1))
  comm _ := rfl

theorem exists_extension {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {P X : Type*}
    [TopologicalSpace P] [ChartedSpace H P] [TopologicalSpace X] [ChartedSpace H' X]
    (c : P → X) (hc : IsOpenEmbedding c) (cs : ContMDiff I J ∞ c) (ci : X → P)
    (ic : ∀ p, ci (c p) = p) (cis : ContMDiffOn J I ∞ ci (range c)) (K : Set X) (hK : IsClosed K)
    (Kr : K ⊆ range c) (G : P ≃ P) (Gs : ContMDiff I I ∞ G) (Gi : ContMDiff I I ∞ G.symm)
    (hG : ∀ p, c p ∉ K → G p = p) :
    ∃ F : X ≃ₜ X, ContMDiff J J ∞ F ∧ ContMDiff J J ∞ F.symm ∧ (∀ p, F (c p) = c (G p)) ∧
      (∀ z, z ∉ range c → F z = z) := by
  classical
  have ext : ∀ A : P → P, ContMDiff I I ∞ A → (∀ p, c p ∉ K → A p = p) →
      ∃ F : X → X, ContMDiff J J ∞ F ∧ (∀ p, F (c p) = c (A p)) ∧
        ∀ z, z ∉ range c → F z = z := by
    intro A As hA
    set F : X → X := fun z => if z ∈ range c then c (A (ci z)) else z with hF
    have Fc : ∀ p, F (c p) = c (A p) := fun p => by
      simp only [hF, ite_eq_left (mem_range_self p), ic]
    have Fo : ∀ z, z ∉ range c → F z = z := fun z hz => by
      simp only [hF, ite_eq_right hz]
    refine ⟨F, fun z => ?_, Fc, Fo⟩
    by_cases hz : z ∈ K
    · have a : ContMDiffOn J J ∞ (c ∘ A ∘ ci) (range c) :=
        (cs.comp As).comp_contMDiffOn cis
      have b : ContMDiffOn J J ∞ F (range c) := a.congr fun y hy => by
        obtain ⟨p, rfl⟩ := hy
        rw [Fc, comp_apply, comp_apply, ic]
      exact b.contMDiffAt (hc.isOpen_range.mem_nhds (Kr hz))
    · have e : F =ᶠ[𝓝 z] id := by
        filter_upwards [hK.isOpen_compl.mem_nhds hz] with y hy
        by_cases h : y ∈ range c
        · obtain ⟨p, rfl⟩ := h
          rw [Fc, hA p hy]
          rfl
        · exact Fo y h
      exact contMDiffAt_id.congr_of_eventuallyEq e
  have hG' : ∀ p, c p ∉ K → G.symm p = p := fun p hp => by
    conv_lhs => rw [← hG p hp]
    exact G.symm_apply_apply p
  obtain ⟨F, Fs, Fc, Fo⟩ := ext G Gs hG
  obtain ⟨F', Fs', Fc', Fo'⟩ := ext G.symm Gi hG'
  have l : ∀ (A B : X → X) (a b : P → P), (∀ p, A (c p) = c (a p)) → (∀ z, z ∉ range c → A z = z) →
      (∀ p, B (c p) = c (b p)) → (∀ z, z ∉ range c → B z = z) → (∀ p, b (a p) = p) →
      ∀ z, B (A z) = z := by
    intro A B a b Ac Ao Bc Bo h z
    by_cases hz : z ∈ range c
    · obtain ⟨p, rfl⟩ := hz
      rw [Ac, Bc, h]
    · rw [Ao z hz, Bo z hz]
  exact ⟨{ toFun := F, invFun := F', left_inv := l F F' _ _ Fc Fo Fc' Fo' G.symm_apply_apply,
           right_inv := l F' F _ _ Fc' Fo' Fc Fo G.apply_symm_apply,
           continuous_toFun := Fs.continuous, continuous_invFun := Fs'.continuous },
    Fs, Fs', Fc, Fo⟩

theorem exists_collar_extension {p : ℕ} {N : Type*} [TopologicalSpace N] [T2Space N]
    [SigmaCompactSpace N] [ChartedSpace (ManifoldHalfSpace p) N]
    [IsManifold (manifoldModel p) ∞ N] {E' H' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {X : Type*}
    [TopologicalSpace X] [ChartedSpace H' X]
    (c : N × Time → X) (hc : IsOpenEmbedding c) (cs : ContMDiff (collarModel p) J ∞ c)
    (ci : X → N × Time) (ic : ∀ z, ci (c z) = z) (cis : ContMDiffOn J (collarModel p) ∞ ci (range c))
    (hK : IsClosed (c '' {z | time z.2 ≤ 1}))
    (f : X ≃ₜ X) (U : Set X) (hU : IsOpen U) (fs : ContMDiffOn J J ∞ f U)
    (fi : ContMDiffOn J J ∞ f.symm (f '' U)) (f0 : ∀ x, c (x, atTime 0) ∈ U)
    (fx : ∀ x, f (c (x, atTime 0)) = c (x, atTime 0)) (B : Set N)
    (hB : ∀ x ∈ B, ∀ v, c (x, v) ∈ U ∧ f (c (x, v)) = c (x, v)) :
    ∃ (G : X ≃ₜ X) (W : Set (N × Time)), ContMDiff J J ∞ G ∧ ContMDiff J J ∞ G.symm ∧
      IsOpen W ∧ (∀ x, (x, atTime 0) ∈ W) ∧ (∀ z ∈ W, G (c z) = f (c z)) ∧
      (∀ x, G (c (x, atTime 0)) = c (x, atTime 0)) ∧ (∀ x ∈ B, ∀ v, G (c (x, v)) = c (x, v)) ∧
      (∀ z, z ∉ c '' {z | time z.2 ≤ 1} → G z = z) := by
  set V : Set X := range c ∩ (U ∩ f ⁻¹' range c) with hV
  have Vo : IsOpen V := hc.isOpen_range.inter (hU.inter (hc.isOpen_range.preimage f.continuous))
  have ci_r : ∀ y ∈ range c, c (ci y) = y := by
    rintro _ ⟨z, rfl⟩
    rw [ic]
  set W' : Set X := range c ∩ (f '' U ∩ f.symm ⁻¹' range c) with hW'
  have W'o : IsOpen W' :=
    hc.isOpen_range.inter ((f.isOpenMap U hU).inter (hc.isOpen_range.preimage f.symm.continuous))
  set k : CollarEmbedding p N :=
    { toFun := fun z => ci (f (c z))
      invFun := fun z => ci (f.symm (c z))
      source := c ⁻¹' V
      target := c ⁻¹' W'
      map_source' := fun z hz => by
        change c (ci (f (c z))) ∈ W'
        rw [ci_r _ hz.2.2]
        refine ⟨hz.2.2, mem_image_of_mem f hz.2.1, ?_⟩
        rw [mem_preimage, f.symm_apply_apply]
        exact mem_range_self z
      map_target' := fun z hz => by
        change c (ci (f.symm (c z))) ∈ V
        rw [ci_r _ hz.2.2]
        obtain ⟨y, hy, e⟩ := hz.2.1
        refine ⟨hz.2.2, ?_, ?_⟩
        · rw [← e, f.symm_apply_apply]
          exact hy
        · rw [mem_preimage, f.apply_symm_apply]
          exact mem_range_self z
      left_inv' := fun z hz => by
        rw [ci_r _ hz.2.2, f.symm_apply_apply, ic]
      right_inv' := fun z hz => by
        rw [ci_r _ hz.2.2, f.apply_symm_apply, ic]
      open_source := Vo.preimage hc.continuous
      open_target := W'o.preimage hc.continuous
      contMDiffOn_toFun := by
        have a : ContMDiffOn (collarModel p) J ∞ (f ∘ c) (c ⁻¹' V) :=
          fs.comp cs.contMDiffOn fun z hz => hz.2.1
        exact cis.comp a fun z hz => hz.2.2
      contMDiffOn_invFun := by
        have a : ContMDiffOn (collarModel p) J ∞ (f.symm ∘ c) (c ⁻¹' W') :=
          fi.comp cs.contMDiffOn fun z hz => hz.2.1
        exact cis.comp a fun z hz => hz.2.2
      zero_mem := fun x => by
        refine ⟨mem_range_self _, f0 x, ?_⟩
        rw [mem_preimage, fx]
        exact mem_range_self _
      map_zero := fun x => by
            rw [fx, ic] } with hk
  have kB : ∀ x ∈ B, ∀ v, (x, v) ∈ k.source ∧ k.toFun (x, v) = (x, v) := by
    intro x hx v
    obtain ⟨h1, h2⟩ := hB x hx v
    refine ⟨⟨mem_range_self _, h1, ?_⟩, ?_⟩
    · rw [mem_preimage, h2]
      exact mem_range_self _
    · change ci (f (c (x, v))) = (x, v)
      rw [h2, ic]
  obtain ⟨Hm, W, Wo, W0, Wk, Hfar, -, -, HB, -⟩ := exists_collar_isotopy (p := p) (M := N) k
    (C := ∅) isClosed_empty (O := ∅) isOpen_empty (fun _ h => h.elim) (fun _ h => h.elim)
    (N := univ) isOpen_univ (fun _ => mem_univ _) (δ := fun _ => 1) continuous_const
    (fun _ => one_pos) (B := B) kB
  set H1 := Hm.slice 1 with hH1
  have H1e : ∀ z, H1 z = (Hm.toDiffeomorph (1, z)).2 := fun z => rfl
  have far : ∀ z, c z ∉ c '' {z | time z.2 ≤ 1} → H1 z = z := by
    intro z hz
    have : 1 ≤ time z.2 := le_of_lt (not_le.1 fun h => hz (mem_image_of_mem c h))
    rw [H1e, Hfar 1 z this]
  obtain ⟨G, Gs, Gi, Gc, Go⟩ := exists_extension (I := collarModel p) (J := J) c hc cs ci ic cis
    (c '' {z | time z.2 ≤ 1}) hK (image_subset_range _ _) H1.toEquiv H1.contMDiff
    H1.symm.contMDiff far
  have W1 : ∀ x, H1 (x, atTime 0) = (x, atTime 0) := by
    intro x
    rw [H1e, (Wk _ (W0 x)).2]
    exact k.map_zero x
  refine ⟨G, W, Gs, Gi, Wo, W0, fun z hz => ?_, fun x => ?_, fun x hx v => ?_, fun z hz => ?_⟩
  · have h := Wk z hz
    change G (c z) = f (c z)
    rw [Gc]
    change c (H1 z) = f (c z)
    rw [H1e, h.2]
    exact ci_r _ h.1.2.2
  · rw [Gc]
    exact congrArg c (W1 x)
  · rw [Gc]
    refine congrArg c ?_
    change (Hm.toDiffeomorph (1, (x, v))).2 = (x, v)
    rw [HB x hx 1 v]
  · by_cases h : z ∈ range c
    · obtain ⟨y, rfl⟩ := h
      rw [Gc]
      exact congrArg c (far y hz)
    · exact Go z h

end Novikov.EndCobordism
