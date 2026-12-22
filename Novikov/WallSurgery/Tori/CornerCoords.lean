module

public import Novikov.WallSurgery.Tori.CornerCobordismApply

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.SmoothCobordism (closedModel CompactManifold BoundaryParametrization
  HandleSphere)
open _root_.Novikov.WallSurgery.Normal (exists_boundaryManifold)

variable {k n p : ℕ}

def cornerAtTime (a : collarDomain k n ⊤) (s : ℝ) : collarDomain k n ⊤ :=
  ⟨(a.1.1, a.1.2.1, projIcc 0 1 zero_le_one (min s (3 / 4))), trivial, by
    change (projIcc (0 : ℝ) 1 zero_le_one (min s (3 / 4)) : ℝ) < 1
    rw [coe_projIcc]
    exact max_lt one_pos (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _))
      (by norm_num))⟩

theorem cornerAtTime_time (a : collarDomain k n ⊤) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 3 / 4) :
    ((cornerAtTime a s).1.2.2 : ℝ) = s := by
  change (projIcc (0 : ℝ) 1 zero_le_one (min s (3 / 4)) : ℝ) = s
  rw [min_eq_left h1, projIcc_of_mem zero_le_one ⟨h0, h1.trans (by norm_num)⟩]

theorem cornerAtTime_self (a : collarDomain k n ⊤) {s : ℝ} (hs : (a.1.2.2 : ℝ) = s)
    (h1 : s ≤ 3 / 4) : cornerAtTime a s = a := by
  have h0 : 0 ≤ s := hs ▸ a.1.2.2.2.1
  refine Subtype.ext (Prod.ext rfl (Prod.ext rfl (Subtype.ext ?_)))
  exact (cornerAtTime_time a h0 h1).trans hs.symm

theorem cornerAtTime_atTime (a : collarDomain k n ⊤) (s t : ℝ) :
    cornerAtTime (cornerAtTime a s) t = cornerAtTime a t := rfl

def CollarEquiv (a b : collarDomain k n ⊤) : Prop :=
  a.1.1 = b.1.1 ∧ torusMk a.1.2.1 = torusMk b.1.2.1 ∧ a.1.2.2 = b.1.2.2

theorem collar_eq_iff_equiv (z : StructureRep k n) (a b : collarDomain k n ⊤) :
    z.collar.toFun a = z.collar.toFun b ↔ CollarEquiv a b := z.collar.eq_iff a b

theorem CollarEquiv.atTime {a b : collarDomain k n ⊤} (h : CollarEquiv a b) (s : ℝ) :
    CollarEquiv (cornerAtTime a s) (cornerAtTime b s) := ⟨h.1, h.2.1, rfl⟩

theorem contMDiffAt_cornerAtTime {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {g : M → collarDomain k n ⊤} {s : M → ℝ} {x : M}
    (hg : ContMDiffAt J (collarModel k n) ∞ g x) (hs : ContMDiffAt J 𝓘(ℝ) ∞ s x)
    (h0 : ∀ᶠ w in 𝓝 x, 0 ≤ s w) (h1 : s x < 3 / 4) :
    ContMDiffAt J (collarModel k n) ∞ (fun w => cornerAtTime (g w) (s w)) x := by
  have hv : ContMDiffAt J (collarModel k n) ∞ (fun w => (g w).1) x :=
    (ContMDiffAt.subtypeVal_comp_iff _ _ _).2 hg
  refine (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 ?_
  refine (contMDiff_fst.contMDiffAt.comp x hv).prodMk
    ((contMDiff_fst.contMDiffAt.comp x (contMDiff_snd.contMDiffAt.comp x hv)).prodMk
      (Normal.contMDiffAt_interval ?_))
  refine hs.congr_of_eventuallyEq ?_
  filter_upwards [h0, hs.continuousAt.eventually_lt_const h1] with w hw hw'
  exact cornerAtTime_time (g w) hw hw'.le

theorem contMDiffAt_of_comp_isSmoothEmbedding {E₁ H₁ E₂ H₂ E₃ H₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [TopologicalSpace H₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    [TopologicalSpace H₃] {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
    {I₃ : ModelWithCorners ℝ E₃ H₃} {M B V : Type*} [TopologicalSpace M] [ChartedSpace H₁ M]
    [TopologicalSpace B] [ChartedSpace H₂ B] [IsManifold I₂ ∞ B] [TopologicalSpace V]
    [ChartedSpace H₃ V] [IsManifold I₃ ∞ V] {f : B → V}
    (hf : Manifold.IsSmoothEmbedding I₂ I₃ ∞ f) {g : M → B} {h : M → V} {x : M}
    (he : ∀ᶠ w in 𝓝 x, f (g w) = h w) (hh : ContMDiffAt I₁ I₃ ∞ h x) :
    ContMDiffAt I₁ I₂ ∞ g x := by
  have hc : ContinuousAt g x := by
    refine hf.isEmbedding.isInducing.continuousAt_iff.2 ?_
    exact hh.continuousAt.congr (he.mono fun _ e => e.symm)
  refine (ContMDiffAt.iff_comp_isImmersionAtOfComplement
    (hf.isImmersion.isImmersionOfComplement_complement (g x))).2 ⟨hc, ?_⟩
  exact hh.congr_of_eventuallyEq he

structure CornerCoords (k n : ℕ) {p : ℕ} (B : CompactManifold.{0} (closedModel p)) where
  pt : B → collarDomain k n ⊤
  R : collarDomain k n ⊤ → B
  zero : ∀ b, ((pt b).1.2.2 : ℝ) = 0
  smooth_pt : ∀ b₀, ∃ P : B → collarDomain k n ⊤,
    ContMDiffAt (closedModel p) (collarModel k n) ∞ P b₀ ∧ ∀ᶠ b in 𝓝 b₀, CollarEquiv (P b) (pt b)
  smooth_R : ContMDiff (collarModel k n) (closedModel p) ∞ R
  R_equiv : ∀ a a', CollarEquiv a a' → R a = R a'
  R_pt : ∀ b, R (pt b) = b
  R_zero : ∀ a, R (cornerAtTime a 0) = R a
  pt_R : ∀ a, CollarEquiv (pt (R a)) (cornerAtTime a 0)

namespace CornerCoords

variable {B : CompactManifold.{0} (closedModel p)} (C : CornerCoords k n B)
  (z : StructureRep k n) (V : CompactManifold.{0} (manifoldModel (p + 1)))
  (e : z.manifold ≃ₘ⟮manifoldModel (k + n), manifoldModel (p + 1)⟯ V)

def kappa (x : B × EuclideanHalfSpace 1) : V :=
  e (z.collar.toFun (cornerAtTime (C.pt x.1) (halfValue x.2)))

theorem contMDiffAt_kappa {x : B × EuclideanHalfSpace 1} (hx : halfValue x.2 < 3 / 4) :
    ContMDiffAt ((closedModel p).prod (𝓡∂ 1)) (manifoldModel (p + 1)) ∞ (C.kappa z V e) x := by
  obtain ⟨P, hP, hPe⟩ := C.smooth_pt x.1
  have h : ContMDiffAt ((closedModel p).prod (𝓡∂ 1)) (collarModel k n) ∞
      (fun w : B × EuclideanHalfSpace 1 => cornerAtTime (P w.1) (halfValue w.2)) x :=
    contMDiffAt_cornerAtTime (hP.comp x contMDiffAt_fst)
      (contMDiff_halfValue.contMDiffAt.comp x contMDiffAt_snd)
      (Eventually.of_forall fun w => halfValue_nonneg w.2) hx
  have h' := e.contMDiff.contMDiffAt.comp x
    (z.collar.isLocalDiffeomorph.contMDiff.contMDiffAt.comp x h)
  refine h'.congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt.eventually hPe] with w hw
  exact congrArg e ((collar_eq_iff_equiv z _ _).2 (hw.atTime _)).symm

theorem time_atTime (b : B) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 3 / 4) :
    ((cornerAtTime (C.pt b) s).1.2.2 : ℝ) = s := cornerAtTime_time _ h0 h1

theorem R_atTime (b : B) (s : ℝ) : C.R (cornerAtTime (C.pt b) s) = b := by
  rw [← C.R_zero, cornerAtTime_atTime,
    cornerAtTime_self (C.pt b) (C.zero b) (by norm_num), C.R_pt]

theorem isLocalDiffeomorphAt_kappa {x : B × EuclideanHalfSpace 1} (hx : halfValue x.2 < 1 / 2) :
    IsLocalDiffeomorphAt ((closedModel p).prod (𝓡∂ 1)) (manifoldModel (p + 1)) ∞
      (C.kappa z V e) x := by
  set a₁ := cornerAtTime (C.pt x.1) (halfValue x.2) with ha₁
  have hcol := z.collar.isLocalDiffeomorph a₁
  set L := hcol.localInverse with hL
  have hLs : ∀ᶠ v in 𝓝 (C.kappa z V e x), ContMDiffAt (manifoldModel (p + 1))
      (collarModel k n) ∞ (fun v => L (e.symm v)) v ∧ z.collar.toFun (L (e.symm v)) = e.symm v := by
    have h₀ : e.symm (C.kappa z V e x) = z.collar.toFun a₁ := e.symm_apply_apply _
    have ht : Tendsto e.symm (𝓝 (C.kappa z V e x)) (𝓝 (z.collar.toFun a₁)) :=
      h₀ ▸ e.symm.continuous.continuousAt
    have h₁ : ∀ᶠ w in 𝓝 (z.collar.toFun a₁), w ∈ L.source :=
      L.open_source.mem_nhds hcol.localInverse_mem_source
    filter_upwards [ht.eventually h₁, ht.eventually hcol.localInverse_eventuallyEq_right]
      with v hv hv'
    exact ⟨(L.contMDiffOn_toFun.contMDiffAt (L.open_source.mem_nhds hv)).comp v
      e.symm.contMDiff.contMDiffAt, hv'⟩
  have hLx : CollarEquiv (L (e.symm (C.kappa z V e x))) a₁ := by
    refine (collar_eq_iff_equiv z _ _).1 ?_
    exact hLs.self_of_nhds.2.trans (e.symm_apply_apply _)
  set G : V → B × EuclideanHalfSpace 1 := fun v =>
    (C.R (L (e.symm v)), HomotopySphere.halfLine ((L (e.symm v)).1.2.2 : ℝ)
      (L (e.symm v)).1.2.2.2.1) with hG
  have htime : ∀ᶠ v in 𝓝 (C.kappa z V e x), ((L (e.symm v)).1.2.2 : ℝ) < 1 / 2 := by
    have hc : ContinuousAt (fun v => ((L (e.symm v)).1.2.2 : ℝ)) (C.kappa z V e x) :=
      (continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp
        continuous_subtype_val))).continuousAt.comp hLs.self_of_nhds.1.continuousAt
    refine hc.eventually_lt_const ?_
    change ((L (e.symm (C.kappa z V e x))).1.2.2 : ℝ) < 1 / 2
    have e₁ : ((L (e.symm (C.kappa z V e x))).1.2.2 : ℝ) = halfValue x.2 :=
      (congrArg Subtype.val hLx.2.2).trans
        (C.time_atTime x.1 (halfValue_nonneg _) (hx.le.trans (by norm_num)))
    rw [e₁]
    exact hx
  refine isLocalDiffeomorphAt_of_germ (g := G) ?_ ?_ ?_ ?_
  · have h : ∀ᶠ w : B × EuclideanHalfSpace 1 in 𝓝 x, halfValue w.2 < 3 / 4 :=
      (continuous_halfValue.comp continuous_snd).continuousAt.eventually_lt_const
        (hx.trans (by norm_num))
    exact h.mono fun w hw => C.contMDiffAt_kappa z V e hw
  · filter_upwards [eventually_eventually_nhds.2 hLs] with v hv
    have h₁ := hv.self_of_nhds.1
    refine ContMDiffAt.prodMk (C.smooth_R.contMDiffAt.comp v h₁) ?_
    refine contMDiffAt_halfLine_comp (fun w => (L (e.symm w)).1.2.2.2.1) ?_
    have h₂ : ContMDiff (collarModel k n) 𝓘(ℝ) ∞
        (fun a : collarDomain k n ⊤ => (a.1.2.2 : ℝ)) :=
      contMDiff_subtypeVal_Icc.comp
        (contMDiff_snd.comp (contMDiff_snd.comp contMDiff_subtype_val))
    exact h₂.contMDiffAt.comp v h₁
  · have hc : ContinuousAt (C.kappa z V e) x :=
      (C.contMDiffAt_kappa z V e (hx.trans (by norm_num))).continuousAt
    have h : ∀ᶠ w : B × EuclideanHalfSpace 1 in 𝓝 x, halfValue w.2 < 1 / 2 :=
      (continuous_halfValue.comp continuous_snd).continuousAt.eventually_lt_const hx
    filter_upwards [hc.eventually hLs, h] with w hw hw'
    have h₁ : CollarEquiv (L (e.symm (C.kappa z V e w)))
        (cornerAtTime (C.pt w.1) (halfValue w.2)) := by
      refine (collar_eq_iff_equiv z _ _).1 ?_
      exact hw.2.trans (e.symm_apply_apply _)
    have h₂ : ((L (e.symm (C.kappa z V e w))).1.2.2 : ℝ) = halfValue w.2 :=
      (congrArg Subtype.val h₁.2.2).trans
        (C.time_atTime w.1 (halfValue_nonneg _) (hw'.le.trans (by norm_num)))
    refine Prod.ext ?_ (Subtype.ext (PiLp.ext fun i => ?_))
    · exact (C.R_equiv _ _ h₁).trans (C.R_atTime _ _)
    · rw [Subsingleton.elim i 0]
      exact h₂
  · filter_upwards [hLs, htime] with v hv hv'
    set a := L (e.symm v) with ha
    have h₁ : CollarEquiv (cornerAtTime (C.pt (C.R a)) (a.1.2.2 : ℝ)) a := by
      have h := (C.pt_R a).atTime (a.1.2.2 : ℝ)
      rwa [cornerAtTime_atTime, cornerAtTime_self a rfl (hv'.le.trans (by norm_num))] at h
    change e (z.collar.toFun (cornerAtTime (C.pt (C.R a)) (a.1.2.2 : ℝ))) = v
    rw [(collar_eq_iff_equiv z _ _).2 h₁, hv.2]
    exact e.apply_symm_apply v

theorem injOn_kappa : InjOn (C.kappa z V e) {x | x.2.1 0 < 1 / 2} := by
  intro x hx x' hx' h
  have h₁ := (collar_eq_iff_equiv z _ _).1 (e.injective h)
  have hs : halfValue x.2 = halfValue x'.2 := by
    have h₂ := congrArg Subtype.val h₁.2.2
    rwa [C.time_atTime x.1 (halfValue_nonneg _) (le_trans (le_of_lt hx) (by norm_num)),
      C.time_atTime x'.1 (halfValue_nonneg _) (le_trans (le_of_lt hx') (by norm_num))] at h₂
  have hb : x.1 = x'.1 := by
    have h₂ := C.R_equiv _ _ h₁
    rwa [C.R_atTime, C.R_atTime] at h₂
  refine Prod.ext hb (Subtype.ext (PiLp.ext fun i => ?_))
  rw [Subsingleton.elim i 0]
  exact hs

theorem kappa_zero (b : B) : C.kappa z V e (b, HomotopySphere.halfLine 0 le_rfl) =
    e (z.collar.toFun (C.pt b)) := by
  change e (z.collar.toFun (cornerAtTime (C.pt b) 0)) = _
  rw [cornerAtTime_self (C.pt b) (C.zero b) (by norm_num)]

theorem range_kappa_zero
    (he : ∀ q, e q ∈ (manifoldModel (p + 1)).boundary V ↔
      q ∈ (manifoldModel (k + n)).boundary z.manifold) :
    range (fun b => C.kappa z V e (b, HomotopySphere.halfLine 0 le_rfl)) =
      (manifoldModel (p + 1)).boundary V := by
  refine Subset.antisymm ?_ fun v hv => ?_
  · rintro _ ⟨b, rfl⟩
    change C.kappa z V e (b, _) ∈ _
    rw [C.kappa_zero]
    exact (he _).2 (collar_boundary_of_eq_zero z.collar _ (C.zero b))
  · have hq : e.symm v ∈ (manifoldModel (k + n)).boundary z.manifold := by
      rw [← he, e.apply_symm_apply]
      exact hv
    obtain ⟨a, ha, haq⟩ := exists_collar_zero z (z.norm_map _ hq)
    refine ⟨C.R a, ?_⟩
    change C.kappa z V e (C.R a, _) = v
    have h : CollarEquiv (C.pt (C.R a)) a := by
      have h := C.pt_R a
      rwa [cornerAtTime_self a ha (by norm_num)] at h
    rw [C.kappa_zero, (collar_eq_iff_equiv z _ _).2 h, haq, e.apply_symm_apply]

theorem isSmoothEmbedding_kappa_zero :
    Manifold.IsSmoothEmbedding (closedModel p) (manifoldModel (p + 1)) ∞
      (fun b => C.kappa z V e (b, HomotopySphere.halfLine 0 le_rfl)) := by
  have h0 : halfValue (HomotopySphere.halfLine 0 le_rfl) < 1 / 2 := by
    rw [halfValue_halfLine]
    norm_num
  have hc : Continuous fun b => C.kappa z V e (b, HomotopySphere.halfLine 0 le_rfl) :=
    continuous_iff_continuousAt.2 fun b => ContinuousAt.comp
      (f := fun b : B => (b, HomotopySphere.halfLine 0 le_rfl))
      (C.isLocalDiffeomorphAt_kappa z V e (x := (b, HomotopySphere.halfLine 0 le_rfl))
        h0).contMDiffAt.continuousAt (continuous_id.prodMk continuous_const).continuousAt
  have hi : Injective fun b => C.kappa z V e (b, HomotopySphere.halfLine 0 le_rfl) := by
    intro a b h
    have h₁ := C.injOn_kappa z V e (x₁ := (a, HomotopySphere.halfLine 0 le_rfl)) h0
      (x₂ := (b, HomotopySphere.halfLine 0 le_rfl)) h0 h
    exact (Prod.ext_iff.1 h₁).1
  refine ⟨?_, (hc.isClosedEmbedding hi).isEmbedding⟩
  set E : ((Fin p → ℝ) × ℝ) ≃L[ℝ] (Fin (p + 1) → ℝ) :=
    ((ContinuousLinearEquiv.prodComm ℝ (Fin p → ℝ) ℝ).trans
      (Fin.consEquivL ℝ fun _ : Fin (p + 1) => ℝ)) with hE
  refine Manifold.IsImmersionOfComplement.isImmersion (F := ℝ) fun b₀ => ?_
  set c := chartAt (Fin p → ℝ) b₀ with hc'
  set h₀ := c b₀ with hh₀
  have hb : c.symm h₀ = b₀ := c.left_inv (mem_chart_source _ b₀)
  have hμ : IsLocalDiffeomorphAt (closedModel p) (closedModel p) ∞ c.symm h₀ := by
    have hmax : c ∈ IsManifold.maximalAtlas (closedModel p) ∞ B := IsManifold.chart_mem_maximalAtlas _
    refine isLocalDiffeomorphAt_of_germ (g := c) ?_ ?_ ?_ ?_
    · filter_upwards [c.open_target.mem_nhds (c.map_source (mem_chart_source _ b₀))] with w hw
      exact (contMDiffOn_symm_of_mem_maximalAtlas hmax).contMDiffAt (c.open_target.mem_nhds hw)
    · rw [hb]
      filter_upwards [c.open_source.mem_nhds (mem_chart_source _ b₀)] with w hw
      exact (contMDiffOn_of_mem_maximalAtlas hmax).contMDiffAt (c.open_source.mem_nhds hw)
    · filter_upwards [c.open_target.mem_nhds (c.map_source (mem_chart_source _ b₀))] with w hw
      exact c.right_inv hw
    · rw [hb]
      filter_upwards [c.open_source.mem_nhds (mem_chart_source _ b₀)] with w hw
      exact c.left_inv hw
  set g : (Fin p → ℝ) → ManifoldHalfSpace (p + 1) := fun w => halfPointCons 0 le_rfl w with hg
  set M : ManifoldHalfSpace (p + 1) → B × EuclideanHalfSpace 1 := fun w =>
    (c.symm (Fin.tail w.1), HomotopySphere.halfLine (w.1 0) (halfSpace_nonneg w)) with hM
  have hMg : M (g h₀) = (b₀, HomotopySphere.halfLine 0 le_rfl) :=
    Prod.ext ((congrArg c.symm (tail_halfPointCons _ _ _)).trans hb) rfl
  have hMd : IsLocalDiffeomorphAt (manifoldModel (p + 1)) ((closedModel p).prod (𝓡∂ 1)) ∞ M
      (g h₀) := by
    have hmax : c ∈ IsManifold.maximalAtlas (closedModel p) ∞ B := IsManifold.chart_mem_maximalAtlas _
    have htail : Continuous fun w : ManifoldHalfSpace (p + 1) => Fin.tail w.1 :=
      (tailCLM p).continuous.comp continuous_subtype_val
    have ht₀ : Fin.tail (g h₀).1 = h₀ := tail_halfPointCons _ _ _
    set Mi : B × EuclideanHalfSpace 1 → ManifoldHalfSpace (p + 1) := fun q =>
      halfPointCons (halfValue q.2) (halfValue_nonneg _) (c q.1) with hMi
    refine isLocalDiffeomorphAt_of_germ (g := Mi) ?_ ?_ ?_ ?_
    · have h : ∀ᶠ w in 𝓝 (g h₀), (Fin.tail w.1 : Fin p → ℝ) ∈ c.target := by
        refine htail.continuousAt.preimage_mem_nhds (c.open_target.mem_nhds ?_)
        rw [ht₀]
        exact c.map_source (mem_chart_source _ b₀)
      filter_upwards [h] with w hw
      refine ContMDiffAt.prodMk ?_ ?_
      · exact ((contMDiffOn_symm_of_mem_maximalAtlas hmax).contMDiffAt
          (c.open_target.mem_nhds hw)).comp w (contMDiff_tailOfHalfSpace p).contMDiffAt
      · exact contMDiffAt_halfLine_comp (fun q => halfSpace_nonneg q)
          (contMDiff_firstOfHalfSpace p).contMDiffAt
    · rw [hMg]
      have h : ∀ᶠ q : B × EuclideanHalfSpace 1 in 𝓝 (b₀, HomotopySphere.halfLine 0 le_rfl),
          q.1 ∈ c.source :=
        continuous_fst.continuousAt.preimage_mem_nhds
          (c.open_source.mem_nhds (mem_chart_source _ b₀))
      filter_upwards [h] with q hq
      have h₁ : ContMDiffAt ((closedModel p).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
          (fun q : B × EuclideanHalfSpace 1 => halfValue q.2) q :=
        contMDiff_halfValue.contMDiffAt.comp q contMDiffAt_snd
      have h₂ : ContMDiffAt ((closedModel p).prod (𝓡∂ 1)) 𝓘(ℝ, Fin p → ℝ) ∞
          (fun q : B × EuclideanHalfSpace 1 => c q.1) q :=
        ((contMDiffOn_of_mem_maximalAtlas hmax).contMDiffAt
          (c.open_source.mem_nhds hq)).comp q contMDiffAt_fst
      exact contMDiffAt_halfPointCons (fun q => halfValue_nonneg q.2) h₁ h₂
    · have h : ∀ᶠ w in 𝓝 (g h₀), (Fin.tail w.1 : Fin p → ℝ) ∈ c.target := by
        refine htail.continuousAt.preimage_mem_nhds (c.open_target.mem_nhds ?_)
        rw [ht₀]
        exact c.map_source (mem_chart_source _ b₀)
      filter_upwards [h] with w hw
      change halfPointCons (w.1 0) _ (c (c.symm (Fin.tail w.1))) = w
      refine Subtype.ext ?_
      change Fin.cons (w.1 0) (c (c.symm (Fin.tail w.1))) = w.1
      rw [c.right_inv hw, Fin.cons_self_tail]
    · rw [hMg]
      have h : ∀ᶠ q : B × EuclideanHalfSpace 1 in 𝓝 (b₀, HomotopySphere.halfLine 0 le_rfl),
          q.1 ∈ c.source :=
        continuous_fst.continuousAt.preimage_mem_nhds
          (c.open_source.mem_nhds (mem_chart_source _ b₀))
      filter_upwards [h] with q hq
      refine Prod.ext ?_ (Subtype.ext (PiLp.ext fun i => ?_))
      · change c.symm (Fin.tail (halfPointCons _ _ (c q.1)).1) = q.1
        rw [tail_halfPointCons, c.left_inv hq]
      · rw [Subsingleton.elim i 0]
        rfl
  have hΛ : IsLocalDiffeomorphAt (manifoldModel (p + 1)) (manifoldModel (p + 1)) ∞
      (C.kappa z V e ∘ M) (g h₀) := by
    have h := C.isLocalDiffeomorphAt_kappa z V e (x := M (g h₀)) (by rw [hMg]; exact h0)
    exact IsLocalDiffeomorphAt.comp (K := manifoldModel (p + 1)) (P := V) hMd h
  have h := isImmersionAt_of_parametrization (F := ℝ) (I := closedModel p)
    (J := manifoldModel (p + 1))
    (f := fun b => C.kappa z V e (b, HomotopySphere.halfLine 0 le_rfl)) (μ := c.symm) (h₀ := h₀)
    (Λ := C.kappa z V e ∘ M) (g := g) E hc.continuousAt hμ hΛ
    (by
      refine Continuous.subtype_mk ?_ _
      exact continuous_pi fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · exact continuous_const
        · exact continuous_apply j)
    (Eventually.of_forall fun w => ⟨rfl, by
      change _ = C.kappa z V e (M (g w))
      have e₁ : M (g w) = (c.symm w, HomotopySphere.halfLine 0 le_rfl) :=
        Prod.ext (congrArg c.symm (tail_halfPointCons _ _ _)) rfl
      rw [e₁]⟩)
  rwa [hb] at h

end CornerCoords

theorem exists_cornerCoords (y : StructureRep k n) (V : CompactManifold.{0} (manifoldModel (p + 1)))
    (d : y.manifold ≃ₘ⟮manifoldModel (k + n), manifoldModel (p + 1)⟯ V)
    (hd : ∀ q, d q ∈ (manifoldModel (p + 1)).boundary V ↔
      q ∈ (manifoldModel (k + n)).boundary y.manifold) :
    ∃ B : CompactManifold.{0} (closedModel p), Nonempty (CornerCoords k n B) := by
  obtain ⟨B, ⟨β⟩⟩ := exists_boundaryManifold V
  have hβ : ∀ b, d.symm (β b) ∈ (manifoldModel (k + n)).boundary y.manifold := by
    intro b
    rw [← hd, d.apply_symm_apply, ← β.range_eq]
    exact mem_range_self b
  have hpt : ∀ b, ∃ a : collarDomain k n ⊤, (a.1.2.2 : ℝ) = 0 ∧
      y.collar.toFun a = d.symm (β b) := fun b => exists_collar_zero y (y.norm_map _ (hβ b))
  choose pt zero hpt using hpt
  have hbd : ∀ a : collarDomain k n ⊤, d (y.collar.toFun (cornerAtTime a 0)) ∈ range β := by
    intro a
    have h : d (y.collar.toFun (cornerAtTime a 0)) ∈ (manifoldModel (p + 1)).boundary V :=
      (hd _).2 (collar_boundary_of_eq_zero y.collar _
        (cornerAtTime_time a le_rfl (by norm_num)))
    rw [← β.range_eq] at h
    exact h
  choose R hR using hbd
  have hβi : Injective β := β.isSmoothEmbedding.isEmbedding.injective
  have hptR : ∀ a, CollarEquiv (pt (R a)) (cornerAtTime a 0) := fun a => by
    refine (collar_eq_iff_equiv y _ _).1 ?_
    rw [hpt, hR, d.symm_apply_apply]
  refine ⟨B, ⟨{ pt := pt
                R := R
                zero := zero
                smooth_pt := fun b₀ => ?_
                smooth_R := fun a₀ => ?_
                R_equiv := fun a a' h => hβi (by
                  rw [hR, hR, (collar_eq_iff_equiv y _ _).2 (h.atTime 0)])
                R_pt := fun b => hβi (by
                  rw [hR, cornerAtTime_self (pt b) (zero b) (by norm_num), hpt,
                    d.apply_symm_apply])
                R_zero := fun a => hβi (by rw [hR, hR, cornerAtTime_atTime])
                pt_R := hptR }⟩⟩
  · have hcol := y.collar.isLocalDiffeomorph (pt b₀)
    set L := hcol.localInverse with hL
    have hc : Continuous fun b => d.symm (β b) :=
      d.symm.continuous.comp β.isSmoothEmbedding.isEmbedding.continuous
    have ht : Tendsto (fun b => d.symm (β b)) (𝓝 b₀) (𝓝 (y.collar.toFun (pt b₀))) := by
      rw [hpt]
      exact hc.continuousAt
    refine ⟨fun b => L (d.symm (β b)), ?_, ?_⟩
    · have h₁ : ContMDiffAt (manifoldModel (k + n)) (collarModel k n) ∞ L (d.symm (β b₀)) := by
        rw [← hpt]
        exact hcol.contMDiffAt_localInverse
      exact h₁.comp b₀ (d.symm.contMDiff.contMDiffAt.comp b₀
        β.isSmoothEmbedding.contMDiff.contMDiffAt)
    · filter_upwards [ht.eventually hcol.localInverse_eventuallyEq_right] with b hb
      refine (collar_eq_iff_equiv y _ _).1 ?_
      rw [hpt]
      exact hb
  · refine contMDiffAt_of_comp_isSmoothEmbedding β.isSmoothEmbedding
      (Eventually.of_forall hR) ?_
    have h₁ : ContMDiffAt (collarModel k n) (collarModel k n) ∞
        (fun a : collarDomain k n ⊤ => cornerAtTime a 0) a₀ :=
      contMDiffAt_cornerAtTime (g := id) (s := fun _ => 0) contMDiffAt_id contMDiffAt_const
        (Eventually.of_forall fun _ => le_rfl) (by norm_num)
    exact d.contMDiff.contMDiffAt.comp a₀
      (y.collar.isLocalDiffeomorph.contMDiff.contMDiffAt.comp a₀ h₁)

end Novikov.WallSurgery.Tori
