module

public import Novikov.WallSurgery.Tori.Cover
public import Novikov.SmoothCobordism.Slide.Transfer
public import Novikov.WallSurgery.Normal.Trace

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (CompactManifold cobordismModel closedModel RelativeCobordism
  BoundaryParametrization IsCorner)
open _root_.Novikov.WallSurgery.Normal (ProjectionBundle StableFraming NormalMap NormalBordism
  NormalBordant IsInwardNormal IsBoundaryRestriction splitStab appendStab)

variable {j n : ℕ}

structure IsCoverLift {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E H) {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H M'] (l : Fin n → ℕ) (p : M' → M)
    (f' : M' → Target j n) (f : M → Target j n) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph I J ∞ p
  comm : ∀ q, f (p q) = coverMap l (f' q)
  existsUnique : ∀ a z, f a = coverMap l z → ∃! q, p q = a ∧ f' q = z

theorem IsCoverLift.ext {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I J : ModelWithCorners ℝ E H} {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H M'] {l : Fin n → ℕ} {p : M' → M}
    {f' : M' → Target j n} {f : M → Target j n} (h : IsCoverLift I J l p f' f) {q q' : M'}
    (h₁ : p q = p q') (h₂ : f' q = f' q') : q = q' :=
  (h.existsUnique (p q) (f' q) (h.comm q)).unique ⟨rfl, rfl⟩ ⟨h₁.symm, h₂.symm⟩

theorem exists_pullbackCover_model {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (l : Fin n → ℕ) (hl : ∀ i, l i ≠ 0)
    (N : CompactManifold.{0} I) (f : C(N, Target j n)) :
    ∃ (N' : CompactManifold.{0} I) (pr : C(N', N)) (f' : C(N', Target j n)),
      IsCoverLift I I l pr f' f ∧ ∀ q, ∀ᶠ w in 𝓝 q, chartAt H q w = chartAt H (pr q) (pr w) := by
  set P := {q : N × Target j n // f q.1 = coverMap l q.2} with hP
  have : CompactSpace P := isCompact_iff_compactSpace.1
    ((isClosed_eq (f.continuous.comp continuous_fst)
      ((coverMap l).continuous.comp continuous_snd)).isCompact)
  have sec : ∀ q : P, ∃ (e : OpenPartialHomeomorph P N), q ∈ e.source ∧ (∀ w, e w = w.1.1) ∧
      e.source = {w | w.1.2 ∈ e.source.image (fun w => w.1.2)} := by
    intro q
    obtain ⟨s, hs, hcs⟩ := isLocalHomeomorph_coverMap (j := j) l hl q.1.2
    have key : ∀ a, f a ∈ s.target → f a = coverMap l (s.symm (f a)) := fun a ha => by
      rw [hcs]
      exact (s.right_inv ha).symm
    classical
    let inv : N → P := fun a => if h : f a ∈ s.target then ⟨(a, s.symm (f a)), key a h⟩ else q
    have hinv : ∀ a (h : f a ∈ s.target), inv a = ⟨(a, s.symm (f a)), key a h⟩ := fun a h =>
      dite_eq_left h
    have hfs : ∀ w : P, w.1.2 ∈ s.source → f w.1.1 = s w.1.2 := fun w _ =>
      w.2.trans (congrFun hcs _)
    have hback : ∀ w : P, w.1.2 ∈ s.source → inv w.1.1 = w := fun w hw => by
      have h : f w.1.1 ∈ s.target := by
        rw [hfs w hw]
        exact s.map_source hw
      rw [hinv _ h]
      refine Subtype.ext (Prod.ext rfl ?_)
      change s.symm (f w.1.1) = w.1.2
      rw [hfs w hw, s.left_inv hw]
    let e : OpenPartialHomeomorph P N :=
      { toFun := fun w => w.1.1
        invFun := inv
        source := {w | w.1.2 ∈ s.source}
        target := {a | f a ∈ s.target}
        map_source' := fun w hw => by
          change f w.1.1 ∈ s.target
          rw [hfs w hw]
          exact s.map_source hw
        map_target' := fun a ha => by
          change (inv a).1.2 ∈ s.source
          rw [hinv a ha]
          exact s.map_target ha
        left_inv' := hback
        right_inv' := fun a ha => by
          rw [hinv a ha]
        open_source := s.open_source.preimage (continuous_snd.comp continuous_subtype_val)
        open_target := s.open_target.preimage f.continuous
        continuousOn_toFun := (continuous_fst.comp continuous_subtype_val).continuousOn
        continuousOn_invFun := by
          rw [continuousOn_iff_continuous_domRestrict]
          have h : Continuous fun a : {a | f a ∈ s.target} => s.symm (f a.1) :=
            s.continuousOn_symm.comp_continuous (f.continuous.comp continuous_subtype_val)
              fun a => a.2
          have h' : Continuous fun a : {a | f a ∈ s.target} =>
              (⟨(a.1, s.symm (f a.1)), key a.1 a.2⟩ : P) :=
            Continuous.subtype_mk (continuous_subtype_val.prodMk h) _
          exact h'.congr fun a => (hinv a.1 a.2).symm }
    refine ⟨e, hs, fun _ => rfl, Set.ext fun w => ⟨fun hw => ⟨w, hw, rfl⟩, ?_⟩⟩
    rintro ⟨w', hw', h⟩
    change w.1.2 ∈ s.source
    rw [← h]
    exact hw'
  choose e he hev _ using sec
  set S : Set (OpenPartialHomeomorph P H) :=
    {c | ∃ q, ∃ d ∈ atlas H N, c = (e q).trans d} with hS
  have cov : ∀ q : P, ∃ c ∈ S, q ∈ c.source := fun q => by
    refine ⟨_, ⟨q, chartAt _ (e q q), chart_mem_atlas _ _, rfl⟩, he q, ?_⟩
    exact mem_chart_source _ _
  have tr : ∀ c ∈ S, ∀ c' ∈ S, ContMDiffOn (I) (I) ∞
      (c.symm.trans c') (c.symm.trans c').source := by
    rintro _ ⟨q, d, hd, rfl⟩ _ ⟨q', d', hd', rfl⟩
    have hmax : d ∈ IsManifold.maximalAtlas (I) ∞ N :=
      IsManifold.subset_maximalAtlas hd
    have hmax' : d' ∈ IsManifold.maximalAtlas (I) ∞ N :=
      IsManifold.subset_maximalAtlas hd'
    have hT : ContMDiffOn (I) (I) ∞
        ((e q).symm.trans (e q').symm.symm) ((e q).symm.trans (e q').symm.symm).source := by
      refine contMDiffOn_id.congr fun a ha => ?_
      change e q' ((e q).symm a) = a
      rw [hev, ← hev q]
      exact (e q).right_inv ha.1
    have h := contMDiffOn_transition (I := I) (J := I)
      (J' := I) (e q).symm (e q').symm d d'
      (contMDiffOn_symm_of_mem_maximalAtlas hmax) (contMDiffOn_of_mem_maximalAtlas hmax') hT
    simpa only [OpenPartialHomeomorph.symm_symm] using h
  let cs : ChartedSpace H P :=
    { atlas := S
      chartAt := fun q => (e q).trans (chartAt H (e q q))
      mem_chart_source := fun q => ⟨he q, mem_chart_source _ _⟩
      chart_mem_atlas := fun q => ⟨q, chartAt H (e q q), chart_mem_atlas _ _, rfl⟩ }
  have : HasGroupoid P (contDiffGroupoid ∞ I) := ⟨fun {c c'} hc hc' => by
    refine mem_contDiffGroupoid_of_contMDiffOn _ (tr c hc c' hc') ?_
    have h' := tr c' hc' c hc
    have h₁ : (c.symm.trans c').symm = c'.symm.trans c := by
      rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,OpenPartialHomeomorph.symm_symm]
    have h₂ : (c.symm.trans c').target = (c'.symm.trans c).source := by
      rw [← h₁,OpenPartialHomeomorph.symm_source]
    rwa [h₁,h₂]⟩
  have := IsManifold.mk' I ∞ P
  have : SecondCountableTopology P :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let N' : CompactManifold.{0} I :=
    { carrier := P }
  let pr : C(N', N) := ⟨fun q : P => q.1.1, continuous_fst.comp continuous_subtype_val⟩
  let f' : C(N', Target j n) := ⟨fun q : P => q.1.2, continuous_snd.comp continuous_subtype_val⟩
  have chart_eq : ∀ (q w : N'), chartAt H q w = chartAt H (pr q) (pr w) := fun q w => by
    change chartAt H (e q q) (e q w) = chartAt H (pr q) (pr w)
    rw [hev q q,hev q w]
    rfl
  refine ⟨N', pr, f', ⟨fun q => ?_, fun q => q.2, fun a z h => ⟨⟨(a, z), h⟩, ⟨rfl, rfl⟩, ?_⟩⟩,
    fun q => Filter.Eventually.of_forall fun w => chart_eq q w⟩
  swap
  · intro w hw
    exact Subtype.ext (Prod.ext hw.1 hw.2)
  set d := chartAt H (pr q) with hd
  set c := chartAt H q with hc
  have hdm : d ∈ IsManifold.maximalAtlas I ∞ N := IsManifold.chart_mem_maximalAtlas _
  have hcm : c ∈ IsManifold.maximalAtlas I ∞ N' := IsManifold.chart_mem_maximalAtlas _
  have hsrc : ∀ w : N', w ∈ c.source ↔ w ∈ (e q).source ∧ pr w ∈ d.source := fun w => by
    have e₁ : e q w = pr w := hev q w
    have e₂ : d = chartAt H (e q q) := by rw [hd,hev q q]; rfl
    change w ∈ (e q).source ∧ e q w ∈ (chartAt H (e q q)).source ↔ _
    rw [← e₂,e₁]
  have hcf : ∀ w, c w = d (pr w) := fun w => chart_eq q w
  have hpr : ∀ w : N', e q w = pr w := hev q
  let Φ : PartialDiffeomorph I I N' N ∞ :=
    { toFun := pr
      invFun := (e q).symm
      source := c.source
      target := (e q).target ∩ d.source
      map_source' := fun w hw => by
        obtain ⟨h₁, h₂⟩ := (hsrc w).1 hw
        exact ⟨hpr w ▸ (e q).map_source h₁, h₂⟩
      map_target' := fun a ha => by
        refine (hsrc _).2 ⟨(e q).map_target ha.1, ?_⟩
        rw [← hpr]
        exact ((e q).right_inv ha.1).symm ▸ ha.2
      left_inv' := fun w hw => by
        rw [← hpr]
        exact (e q).left_inv ((hsrc w).1 hw).1
      right_inv' := fun a ha => by
        rw [← hpr]
        exact (e q).right_inv ha.1
      open_source := c.open_source
      open_target := (e q).open_target.inter d.open_source
      contMDiffOn_toFun := by
        have h := (contMDiffOn_symm_of_mem_maximalAtlas hdm).comp
          (contMDiffOn_of_mem_maximalAtlas hcm) fun w (hw : w ∈ c.source) => by
            change c w ∈ d.target
            rw [hcf]
            exact d.map_source ((hsrc w).1 hw).2
        refine h.congr fun w hw => ?_
        change pr w = d.symm (c w)
        rw [hcf,d.left_inv ((hsrc w).1 hw).2]
      contMDiffOn_invFun := by
        have key : ∀ a ∈ (e q).target ∩ d.source, (e q).symm a ∈ c.source ∧
            c ((e q).symm a) = d a := fun a ha => by
          have h₁ : pr ((e q).symm a) = a := by
            rw [← hpr]
            exact (e q).right_inv ha.1
          refine ⟨(hsrc _).2 ⟨(e q).map_target ha.1, h₁.symm ▸ ha.2⟩, ?_⟩
          rw [hcf,h₁]
        have h := (contMDiffOn_symm_of_mem_maximalAtlas hcm).comp
          ((contMDiffOn_of_mem_maximalAtlas hdm).mono
            (inter_subset_right : (e q).target ∩ d.source ⊆ d.source)) fun a ha => by
            change d a ∈ c.target
            rw [← (key a ha).2]
            exact c.map_source (key a ha).1
        refine h.congr fun a ha => ?_
        change (e q).symm a = c.symm (d a)
        rw [← (key a ha).2,c.left_inv (key a ha).1] }
  exact Φ.isLocalDiffeomorphAt I I ∞ (mem_chart_source H q)

section Lift

variable {E₁ H₁ E₂ H₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M M' N N' : Type*} [TopologicalSpace M] [ChartedSpace H₁ M] [TopologicalSpace M']
  [ChartedSpace H₁ M'] [TopologicalSpace N] [ChartedSpace H₂ N] [TopologicalSpace N']
  [ChartedSpace H₂ N'] {l : Fin n → ℕ} {prM : M' → M} {uM' : M' → Target j n}
  {uM : M → Target j n} {prN : N' → N} {uN' : N' → Target j n} {uN : N → Target j n}
  {g : M → N}

theorem exists_coverLift (hl : ∀ i, l i ≠ 0) (hM : IsCoverLift I₁ I₁ l prM uM' uM)
    (hN : IsCoverLift I₂ I₂ l prN uN' uN) (hg : ContMDiff I₁ I₂ ∞ g) (huM : Continuous uM')
    (huN : Continuous uN') (comm : ∀ a, uN (g a) = uM a) :
    ∃ g' : M' → N', (∀ q, prN (g' q) = g (prM q)) ∧ (∀ q, uN' (g' q) = uM' q) ∧
      ContMDiff I₁ I₂ ∞ g' := by
  have hex : ∀ q, ∃ r, prN r = g (prM q) ∧ uN' r = uM' q := fun q =>
    (hN.existsUnique (g (prM q)) (uM' q) (by rw [comm, hM.comm])).exists
  choose g' h₁ h₂ using hex
  refine ⟨g', h₁, h₂, fun q => ?_⟩
  set v := hN.isLocalDiffeomorph (g' q) with hv
  have hgp : Continuous fun w => g (prM w) :=
    hg.continuous.comp hM.isLocalDiffeomorph.contMDiff.continuous
  have h0 : g (prM q) = prN (g' q) := (h₁ q).symm
  have hcont : ContinuousAt (fun w => v.localInverse (g (prM w))) q := by
    have h := v.continuousAt_localInverse
    rw [← h0] at h
    exact h.comp (f := fun w => g (prM w)) hgp.continuousAt
  have hright : ∀ᶠ w in 𝓝 q, prN (v.localInverse (g (prM w))) = g (prM w) := by
    have h := v.localInverse_eventuallyEq_right
    rw [← h0] at h
    exact hgp.continuousAt.eventually h
  have hf : ∀ᶠ w in 𝓝 q, uN' (v.localInverse (g (prM w))) = uM' w := by
    refine eventually_eq_of_coverMap l hl (f := fun w => uN' (v.localInverse (g (prM w))))
      (g := uM') (huN.continuousAt.comp hcont) huM.continuousAt ?_ ?_
    · filter_upwards [hright] with w hw
      rw [← hN.comm, hw, comm, hM.comm]
    · rw [h0, v.localInverse_left_inv v.localInverse_mem_target]
      exact h₂ q
  have heq : g' =ᶠ[𝓝 q] fun w => v.localInverse (g (prM w)) := by
    filter_upwards [hright, hf] with w hw hw'
    exact hN.ext ((h₁ w).trans hw.symm) ((h₂ w).trans hw'.symm)
  refine ContMDiffAt.congr_of_eventuallyEq ?_ heq
  have hsm : ContMDiffAt I₂ I₂ ∞ v.localInverse (g (prM q)) := by
    rw [h0]
    exact v.contMDiffAt_localInverse
  exact hsm.comp q ((hg.comp hM.isLocalDiffeomorph.contMDiff) q)

theorem exists_composedChart [IsManifold I₁ ∞ M] [IsManifold I₁ ∞ M'] {p : M' → M} {x : M'}
    (hp : IsLocalDiffeomorphAt I₁ I₁ ∞ p x) (κ : OpenPartialHomeomorph M H₁)
    (hκ : κ ∈ IsManifold.maximalAtlas I₁ ∞ M) {W : Set M'} (hW : IsOpen W) (hxW : x ∈ W)
    (hxκ : p x ∈ κ.source) :
    ∃ e ∈ IsManifold.maximalAtlas I₁ ∞ M', x ∈ e.source ∧
      ∀ q ∈ e.source, q ∈ W ∧ p q ∈ κ.source ∧ e.extend I₁ q = κ.extend I₁ (p q) := by
  obtain ⟨ψ, hψx, hψ⟩ := SmoothCobordism.Slide.exists_partialDiffeomorph_eqOn hp
  set ψo := ψ.toOpenPartialHomeomorph.restr W with hψo
  have hs : ψo.source = ψ.source ∩ W := by
    rw [hψo, OpenPartialHomeomorph.restr_source' _ _ hW]
    rfl
  have he : ∀ q ∈ ψo.source, ψo q = p q := fun q hq => by
    rw [hs] at hq
    exact (hψ hq.1).symm
  have hc : ContMDiffOn I₁ I₁ ∞ ψo ψo.source :=
    ψ.contMDiffOn_toFun.mono fun q hq => by
      rw [hs] at hq
      exact hq.1
  have hc' : ContMDiffOn I₁ I₁ ∞ ψo.symm ψo.target :=
    ψ.contMDiffOn_invFun.mono fun q hq => hq.1
  refine ⟨ψo.trans κ, ?_, ?_, fun q hq => ?_⟩
  · refine DiffStructure.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · exact (contMDiffOn_of_mem_maximalAtlas hκ).comp (hc.mono fun q hq => hq.1)
        fun q hq => hq.2
    · exact hc'.comp ((contMDiffOn_symm_of_mem_maximalAtlas hκ).mono fun v hv => hv.1)
        fun v hv => hv.2
  · have hx : x ∈ ψo.source := hs ▸ ⟨hψx, hxW⟩
    exact ⟨hx, by
      change ψo x ∈ κ.source
      rwa [he x hx]⟩
  · have hq₁ : q ∈ ψo.source := hq.1
    have hq₂ : ψo q ∈ κ.source := hq.2
    rw [he q hq₁] at hq₂
    refine ⟨(hs ▸ hq₁ : q ∈ ψ.source ∩ W).2, hq₂, ?_⟩
    change I₁ (κ (ψo q)) = I₁ (κ (p q))
    rw [he q hq₁]

theorem isSmoothEmbedding_coverLift [IsManifold I₁ ∞ M] [IsManifold I₁ ∞ M']
    [IsManifold I₂ ∞ N] [IsManifold I₂ ∞ N'] [CompactSpace M'] [T2Space N']
    (hM : IsCoverLift I₁ I₁ l prM uM' uM) (hN : IsCoverLift I₂ I₂ l prN uN' uN)
    (hg : Manifold.IsSmoothEmbedding I₁ I₂ ∞ g) {g' : M' → N'}
    (h₁ : ∀ q, prN (g' q) = g (prM q)) (h₂ : ∀ q, uN' (g' q) = uM' q)
    (hc : ContMDiff I₁ I₂ ∞ g') : Manifold.IsSmoothEmbedding I₁ I₂ ∞ g' := by
  have hinj : Injective g' := fun q q' h => by
    refine hM.ext (hg.isEmbedding.injective ?_) ?_
    · rw [← h₁, ← h₁, h]
    · rw [← h₂, ← h₂, h]
  refine ⟨?_, (hc.continuous.isClosedEmbedding hinj).isEmbedding⟩
  have hF : Manifold.IsImmersionOfComplement hg.isImmersion.complement I₁ I₂ ∞ g' := by
    intro x
    have hx := hg.isImmersion.isImmersionOfComplement_complement (prM x)
    have pN := hN.isLocalDiffeomorph (g' x)
    obtain ⟨ψ, hψx, hψ⟩ := SmoothCobordism.Slide.exists_partialDiffeomorph_eqOn pN
    have hW : IsOpen (g' ⁻¹' ψ.source) := ψ.open_source.preimage hc.continuous
    obtain ⟨d, hdmax, hdx, hd⟩ := exists_composedChart pN hx.codChart
      hx.codChart_mem_maximalAtlas ψ.open_source hψx (by
        rw [h₁]
        exact hx.mem_codChart_source)
    obtain ⟨e, hemax, hex, he⟩ := exists_composedChart (hM.isLocalDiffeomorph x) hx.domChart
      hx.domChart_mem_maximalAtlas (hW.inter (d.open_source.preimage hc.continuous))
      ⟨hψx, hdx⟩ hx.mem_domChart_source
    refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt hc.continuous.continuousAt
      hx.equiv e d hex hdx hemax hdmax ?_
    intro v hv
    have hq : (e.extend I₁).symm v ∈ e.source := by
      have h := (e.extend I₁).map_target hv
      rwa [OpenPartialHomeomorph.extend_source] at h
    obtain ⟨hqW, hqs, hqe⟩ := he _ hq
    have hqv : e.extend I₁ ((e.extend I₁).symm v) = v := (e.extend I₁).right_inv hv
    set q := (e.extend I₁).symm v
    have hdq := (hd _ hqW.2).2.2
    have hv' : v ∈ (hx.domChart.extend I₁).target := by
      rw [← hqv, hqe]
      exact (hx.domChart.extend I₁).map_source (by rwa [OpenPartialHomeomorph.extend_source])
    have hqq : (hx.domChart.extend I₁).symm v = prM q := by
      rw [← hqv, hqe]
      exact (hx.domChart.extend I₁).left_inv (by rwa [OpenPartialHomeomorph.extend_source])
    have w := hx.writtenInCharts hv'
    change d.extend I₂ (g' q) = _
    rw [hdq, h₁, ← hqq]
    exact w
  exact hF.isImmersion

theorem range_coverLift (hM : IsCoverLift I₁ I₁ l prM uM' uM)
    (hN : IsCoverLift I₂ I₂ l prN uN' uN) (comm : ∀ a, uN (g a) = uM a) {g' : M' → N'}
    (h₁ : ∀ q, prN (g' q) = g (prM q)) (h₂ : ∀ q, uN' (g' q) = uM' q) :
    range g' = prN ⁻¹' range g := by
  ext w
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨prM q, (h₁ q).symm⟩
  · rintro ⟨a, ha⟩
    obtain ⟨q, hq₁, hq₂⟩ := (hM.existsUnique a (uN' w) (by
      rw [← comm, ha, hN.comm])).exists
    refine ⟨q, hN.ext ?_ ?_⟩
    · rw [h₁, hq₁, ha]
    · rw [h₂, hq₂]

end Lift

theorem isCorner_of_localDiffeomorph {k : ℕ} {W W' : Type*} [TopologicalSpace W]
    [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) W]
    [IsManifold (cobordismModel (k + 1)) ∞ W] [TopologicalSpace W']
    [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) W']
    [IsManifold (cobordismModel (k + 1)) ∞ W'] {p : W' → W} {x : W'}
    (hp : IsLocalDiffeomorphAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ p x)
    (h : IsCorner (n := k + 1) (p x)) : IsCorner (n := k + 1) x := by
  set κ := chartAt (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) (p x) with hκ
  have hκm : κ ∈ IsManifold.maximalAtlas (cobordismModel (k + 1)) ∞ W :=
    IsManifold.chart_mem_maximalAtlas _
  have hκx : p x ∈ κ.source := mem_chart_source _ _
  obtain ⟨e, hem, hex, he⟩ := exists_composedChart hp κ hκm isOpen_univ (mem_univ x) hκx
  have h0 := SmoothCobordism.MorseExistence.coord_extend_eq_zero_of_isCorner hκm hκx h 0
  have h1 := SmoothCobordism.MorseExistence.coord_extend_eq_zero_of_isCorner hκm hκx h 1
  rw [← (he x hex).2.2] at h0 h1
  exact Normal.isCorner_of_chart hem hex h0 h1


section Framing

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M] [IsManifold I ∞ M'] {l : Fin n → ℕ}
  {pr : M' → M} {f' : C(M', Target j n)} {f : C(M, Target j n)} {ξ : ProjectionBundle (Target j n)}
  {s t : ℕ}

def coverFraming (h : IsCoverLift I I l pr f' f) (F : StableFraming I (ξ.pullback f) s)
    (A : E ≃L[ℝ] E) : StableFraming I ((ξ.pullback (coverMap l)).pullback f') s where
  toFun q := (A.symm.toContinuousLinearMap.prodMap
      (ContinuousLinearMap.id ℝ ((Fin ξ.rank → ℝ) × (Fin s → ℝ)))).comp
    ((F.toFun (pr q)).comp ((show E →L[ℝ] E from mfderiv I I pr q).prodMap
      (ContinuousLinearMap.id ℝ ((Fin ξ.amb → ℝ) × (Fin s → ℝ)))))
  continuous := by
    have ht : Continuous (tangentMap I I pr) :=
      h.isLocalDiffeomorph.contMDiff.continuous_tangentMap (by simp)
    have h₁ : Continuous fun p : TangentBundle I M' × (Fin ξ.amb → ℝ) × (Fin s → ℝ) =>
        (tangentMap I I pr p.1, p.2) := (ht.comp continuous_fst).prodMk continuous_snd
    exact (A.symm.toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ
      ((Fin ξ.rank → ℝ) × (Fin s → ℝ)))).continuous.comp (F.continuous.comp h₁)
  apply_proj q v w u := by
    have e : ξ.proj (coverMap l (f' q)) = ξ.proj (f (pr q)) := by rw [h.comm]
    refine congrArg (A.symm.toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ
      ((Fin ξ.rank → ℝ) × (Fin s → ℝ)))) ?_
    change F.toFun (pr q) (mfderiv I I pr q v, ξ.proj (coverMap l (f' q)) w, u) =
      F.toFun (pr q) (mfderiv I I pr q v, w, u)
    rw [e]
    exact F.apply_proj (pr q) _ w u
  bijOn q := by
    have e : ξ.proj (coverMap l (f' q)) = ξ.proj (f (pr q)) := by rw [h.comm]
    set D := (h.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) q) with hD
    set Φ := D.toLinearEquiv.toEquiv.prodCongr
      (Equiv.refl ((Fin ξ.amb → ℝ) × (Fin s → ℝ))) with hΦ
    have h₁ : BijOn Φ {p | ((ξ.pullback (coverMap l)).pullback f').proj q p.2.1 = p.2.1}
        {p | (ξ.pullback f).proj (pr q) p.2.1 = p.2.1} := by
      refine Φ.bijOn fun p => ?_
      change ξ.proj (f (pr q)) p.2.1 = p.2.1 ↔ ξ.proj (coverMap l (f' q)) p.2.1 = p.2.1
      rw [e]
    have h₃ := (A.symm.toLinearEquiv.toEquiv.prodCongr
      (Equiv.refl ((Fin ξ.rank → ℝ) × (Fin s → ℝ)))).bijective.bijOn_univ
    refine h₃.comp ((F.bijOn (pr q)).comp (h₁.congr fun p _ => Prod.ext ?_ rfl))
    exact congrFun (congrArg DFunLike.coe
      (h.isLocalDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp) (x := q))) p.1

theorem stableFraming_ext {η : ProjectionBundle M} {F G : StableFraming I η s}
    (h : ∀ x, F.toFun x = G.toFun x) : F = G := by
  cases F
  cases G
  congr
  exact funext h

theorem coverFraming_stabilize [FiniteDimensional ℝ E] (h : IsCoverLift I I l pr f' f)
    (F : StableFraming I (ξ.pullback f) s) (A : E ≃L[ℝ] E) (k : ℕ) :
    coverFraming h (F.stabilize k) A = (coverFraming h F A).stabilize k :=
  stableFraming_ext fun _ => ContinuousLinearMap.ext fun _ => rfl

theorem coverFraming_homotopic (h : IsCoverLift I I l pr f' f)
    {F G : StableFraming I (ξ.pullback f) s} (A : E ≃L[ℝ] E) (hFG : F.Homotopic G) :
    (coverFraming h F A).Homotopic (coverFraming h G A) := by
  obtain ⟨Φ, h₀, h₁, hc⟩ := hFG
  refine ⟨fun t => coverFraming h (Φ t) A, by simp only [h₀], by simp only [h₁], ?_⟩
  have ht : Continuous (tangentMap I I pr) :=
    h.isLocalDiffeomorph.contMDiff.continuous_tangentMap (by simp)
  have h₂ : Continuous fun p : unitInterval × TangentBundle I M' × (Fin ξ.amb → ℝ) × (Fin s → ℝ) =>
      (p.1, tangentMap I I pr p.2.1, p.2.2) :=
    continuous_fst.prodMk ((ht.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))
  exact (A.symm.toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ
    ((Fin ξ.rank → ℝ) × (Fin s → ℝ)))).continuous.comp (hc.comp h₂)

theorem coverFraming_stablyHomotopic [FiniteDimensional ℝ E] (h : IsCoverLift I I l pr f' f)
    {F : StableFraming I (ξ.pullback f) s} {G : StableFraming I (ξ.pullback f) t} (A : E ≃L[ℝ] E)
    (hFG : F.StablyHomotopic G) :
    (coverFraming h F A).StablyHomotopic (coverFraming h G A) := by
  obtain ⟨a, b, e, hab⟩ := hFG
  refine ⟨a, b, e, ?_⟩
  have key : ∀ {m : ℕ} (e : s + a = m) (F' : StableFraming I (ξ.pullback f) (s + a)),
      coverFraming h (e ▸ F') A = e ▸ coverFraming h F' A := by
    intro m e F'
    subst e
    rfl
  have h' := coverFraming_homotopic h A hab
  rwa [key e,coverFraming_stabilize,coverFraming_stabilize] at h'

end Framing

theorem mapsTo_posTangentConeAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {χ : E → F} {L : E →L[ℝ] F} {s : Set E} {a : E}
    (h : HasFDerivWithinAt χ L s a) :
    MapsTo L (posTangentConeAt s a) (posTangentConeAt (χ '' s) (χ a)) := by
  intro y hy
  obtain ⟨α, l, hl, c, d, hd, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hy
  have hin : Tendsto (fun i => a + d i) l (𝓝[s] a) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hds⟩
    simpa using tendsto_const_nhds.add hd
  have ho := h.isLittleO.comp_tendsto hin
  have ho' : (fun i => c i • (χ (a + d i) - χ a - L (d i))) =o[l] fun i => c i • d i := by
    have e : ((fun x' => x' - a) ∘ fun i => a + d i) = d := funext fun i => add_sub_cancel_left a _
    have e' : ((fun x' => χ x' - χ a - L (x' - a)) ∘ fun i => a + d i) =
        fun i => χ (a + d i) - χ a - L (d i) := funext fun i => by
      rw [comp_apply,add_sub_cancel_left]
    rw [e,e'] at ho
    exact (Asymptotics.isBigO_refl (fun i => (c i : ℝ)) l).smul_isLittleO ho
  have h0 : Tendsto (fun i => c i • (χ (a + d i) - χ a - L (d i))) l (𝓝 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).1 (ho'.trans_isBigO (hcd.isBigO_one ℝ))
  have h1 : Tendsto (fun i => c i • (χ (a + d i) - χ a)) l (𝓝 (L y)) := by
    have h2 := h0.add ((L.continuous.tendsto y).comp hcd)
    rw [zero_add] at h2
    refine h2.congr fun i => ?_
    rw [comp_apply,show L (c i • d i) = c i • L (d i) from L.map_smul_of_tower (c i) (d i),
      ← smul_add,sub_add_cancel]
  refine mem_tangentConeAt_of_seq l c (fun i => χ (a + d i) - χ a) ?_ ?_ h1
  · have h3 : Tendsto (fun i => χ (a + d i)) l (𝓝 (χ a)) := h.continuousWithinAt.tendsto.comp hin
    have h4 := h3.sub_const (χ a)
    rwa [sub_self] at h4
  · filter_upwards [hds] with i hi
    exact ⟨a + d i, hi, (add_sub_cancel _ _).symm⟩

section Inward

variable {E₁ H₁ E₂ H₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M M' N N' : Type*} [TopologicalSpace M] [ChartedSpace H₁ M] [TopologicalSpace M']
  [ChartedSpace H₁ M'] [TopologicalSpace N] [ChartedSpace H₂ N] [TopologicalSpace N']
  [ChartedSpace H₂ N'] {prM : M' → M} {prN : N' → N} {g : M → N} {g' : M' → N'}

def liftVector (prM : M' → M) (hN : IsLocalDiffeomorph I₂ I₂ ∞ prN) (g' : M' → N')
    (ν : (x : M) → TangentSpace I₂ (g x)) (x : M') : TangentSpace I₂ (g' x) :=
  (hN.mfderivToContinuousLinearEquiv (by simp) (g' x)).symm (show E₂ from ν (prM x))

omit [TopologicalSpace M] [TopologicalSpace M'] in
theorem mfderiv_liftVector (hN : IsLocalDiffeomorph I₂ I₂ ∞ prN)
    (ν : (x : M) → TangentSpace I₂ (g x)) (x : M') :
    (show E₂ →L[ℝ] E₂ from mfderiv I₂ I₂ prN (g' x)) (liftVector prM hN g' ν x) = ν (prM x) := by
  have e := (hN.mfderivToContinuousLinearEquiv (by simp) (g' x)).apply_symm_apply
    (show E₂ from ν (prM x))
  rw [← hN.mfderivToContinuousLinearEquiv_coe (by simp)]
  exact e

theorem isInwardNormal_coverLift [IsManifold I₂ ∞ N] [IsManifold I₂ ∞ N']
    (hM : IsLocalDiffeomorph I₁ I₁ ∞ prM) (hN : IsLocalDiffeomorph I₂ I₂ ∞ prN)
    (hg : ContMDiff I₁ I₂ ∞ g) (hg' : ContMDiff I₁ I₂ ∞ g') (h₁ : ∀ q, prN (g' q) = g (prM q))
    (ν : (x : M) → TangentSpace I₂ (g x)) (h : IsInwardNormal I₁ I₂ g ν) :
    IsInwardNormal I₁ I₂ g' (liftVector prM hN g' ν) := by
  have local_inverse : ∀ x : M', ∀ y : N, y = prN (g' x) →
      (hN (g' x)).localInverse y = g' x ∧
        ∀ u : E₂, (show E₂ →L[ℝ] E₂ from mfderiv I₂ I₂ (hN (g' x)).localInverse y) u =
          (hN.mfderivToContinuousLinearEquiv (by simp) (g' x)).symm u := by
    intro x y hy
    set v := hN (g' x) with hv
    have hb : v.localInverse (prN (g' x)) = g' x :=
      v.localInverse_left_inv v.localInverse_mem_target
    subst hy
    refine ⟨hb, fun u => ?_⟩
    have d₁ : MDifferentiableAt I₂ I₂ v.localInverse (prN (g' x)) :=
      v.contMDiffAt_localInverse.mdifferentiableAt (by simp)
    have d₂ : MDifferentiableAt I₂ I₂ prN (v.localInverse (prN (g' x))) :=
      (hN _).mdifferentiableAt (by simp)
    have c := mfderiv_comp (prN (g' x)) d₂ d₁
    have e : prN ∘ v.localInverse =ᶠ[𝓝 (prN (g' x))] id := v.localInverse_eventuallyEq_right
    rw [e.mfderiv_eq,mfderiv_id,hb] at c
    apply (hN.mfderivToContinuousLinearEquiv (by simp) (g' x)).injective
    refine Eq.trans ?_ (ContinuousLinearEquiv.apply_symm_apply _ u).symm
    have c' := DFunLike.congr_fun c u
    rw [← hN.mfderivToContinuousLinearEquiv_coe (by simp)] at c'
    exact c'.symm
  refine ⟨?_, fun x => ?_, fun x => ?_⟩
  · refine continuous_iff_continuousAt.mpr fun x₀ => ?_
    set v := hN (g' x₀) with hv
    have ho : IsOpen v.localInverse.source := v.localInverse_open_source
    have hsm : ContMDiffOn I₂ I₂ ∞ v.localInverse v.localInverse.source :=
      v.localInverse.contMDiffOn
    have hT := hsm.continuousOn_tangentMapWithin (by simp) ho.uniqueMDiffOn
    have hbase : g (prM x₀) ∈ v.localInverse.source := by
      rw [← h₁]
      exact v.localInverse_mem_source
    have hTat : ContinuousAt (tangentMapWithin I₂ I₂ v.localInverse v.localInverse.source)
        (⟨g (prM x₀), ν (prM x₀)⟩ : TangentBundle I₂ N) :=
      hT.continuousAt ((ho.preimage (FiberBundle.continuous_proj E₂ (TangentSpace I₂))).mem_nhds
        hbase)
    have hcomp : ContinuousAt (fun x => tangentMapWithin I₂ I₂ v.localInverse v.localInverse.source
        (⟨g (prM x), ν (prM x)⟩ : TangentBundle I₂ N)) x₀ :=
      hTat.comp (f := fun x => (⟨g (prM x), ν (prM x)⟩ : TangentBundle I₂ N))
        (h.continuous.comp hM.contMDiff.continuous).continuousAt
    refine hcomp.congr ?_
    have hev : ∀ᶠ x in 𝓝 x₀, g' x ∈ v.localInverse.target :=
      hg'.continuous.continuousAt.preimage_mem_nhds
        (v.localInverse.open_target.mem_nhds v.localInverse_mem_target)
    have hev' : ∀ᶠ x in 𝓝 x₀, g (prM x) ∈ v.localInverse.source :=
      (hg.continuous.comp hM.contMDiff.continuous).continuousAt.preimage_mem_nhds
        (ho.mem_nhds hbase)
    filter_upwards [hev, hev'] with x hx hs
    have hb : v.localInverse (g (prM x)) = g' x := by
      rw [← h₁]
      exact v.localInverse_eqOn_left hx
    have hd : ∀ u : E₂, (show E₂ →L[ℝ] E₂ from mfderiv I₂ I₂ v.localInverse (g (prM x))) u =
        (hN.mfderivToContinuousLinearEquiv (by simp) (g' x)).symm u := by
      intro u
      have d₁ : MDifferentiableAt I₂ I₂ v.localInverse (g (prM x)) :=
        ((hsm _ hs).contMDiffAt (ho.mem_nhds hs)).mdifferentiableAt (by simp)
      have d₂ : MDifferentiableAt I₂ I₂ prN (v.localInverse (g (prM x))) :=
        (hN _).mdifferentiableAt (by simp)
      have c := mfderiv_comp (g (prM x)) d₂ d₁
      have e : prN ∘ v.localInverse =ᶠ[𝓝 (g (prM x))] id := by
        filter_upwards [ho.mem_nhds hs] with y hy
        exact v.localInverse_right_inv hy
      rw [e.mfderiv_eq,mfderiv_id,hb] at c
      apply (hN.mfderivToContinuousLinearEquiv (by simp) (g' x)).injective
      refine Eq.trans ?_ (ContinuousLinearEquiv.apply_symm_apply _ u).symm
      have c' := DFunLike.congr_fun c u
      rw [← hN.mfderivToContinuousLinearEquiv_coe (by simp)] at c'
      exact c'.symm
    rw [tangentMapWithin_eq_tangentMap (ho.uniqueMDiffWithinAt hs)
      (((hsm _ hs).contMDiffAt (ho.mem_nhds hs)).mdifferentiableAt (by simp))]
    have key : ∀ (a b : N') (_ : a = b) (p : E₂) (q : E₂), p = q →
        (⟨a, p⟩ : TangentBundle I₂ N') = ⟨b, q⟩ := by
      rintro a b rfl p q rfl
      rfl
    exact key _ _ hb _ _ (hd _)
  · have hy := (local_inverse x (prN (g' x)) rfl)
    set v := hN (g' x) with hv
    have d₁ : MDifferentiableAt I₂ I₂ v.localInverse (prN (g' x)) :=
      v.contMDiffAt_localInverse.mdifferentiableAt (by simp)
    have hd := d₁.hasMFDerivAt.2
    have hmem := h.mem_cone (prM x)
    have m := mapsTo_posTangentConeAt hd (x := show E₂ from ν (prM x)) (by rw [h₁]; exact hmem)
    have hbase : writtenInExtChartAt I₂ I₂ (prN (g' x)) v.localInverse
        (extChartAt I₂ (prN (g' x)) (prN (g' x))) = extChartAt I₂ (g' x) (g' x) := by
      simp only [writtenInExtChartAt, comp_apply, hy.1, extChartAt_to_inv]
    have hsub : writtenInExtChartAt I₂ I₂ (prN (g' x)) v.localInverse '' range I₂ ⊆ range I₂ := by
      rintro _ ⟨z, -, rfl⟩
      exact mem_range_self _
    have m' := tangentConeAt_mono hsub (hbase ▸ m)
    have key : ∀ (y : N) (_ : y = prN (g' x)),
        (show E₂ →L[ℝ] E₂ from mfderiv I₂ I₂ v.localInverse (prN (g' x))) (show E₂ from ν (prM x)) =
          liftVector prM hN g' ν x := fun _ _ => hy.2 _
    change (show E₂ from liftVector prM hN g' ν x) ∈ tangentConeAt NNReal (range I₂) _
    rw [← key _ rfl]
    exact m'
  · rintro ⟨u, hu⟩
    refine h.notMem_range (prM x) ⟨mfderiv I₁ I₁ prM x u, ?_⟩
    have d₁ : MDifferentiableAt I₁ I₂ g' x := (hg' x).mdifferentiableAt (by simp)
    have d₂ : MDifferentiableAt I₂ I₂ prN (g' x) := (hN _).mdifferentiableAt (by simp)
    have d₃ : MDifferentiableAt I₁ I₂ g (prM x) := (hg _).mdifferentiableAt (by simp)
    have d₄ : MDifferentiableAt I₁ I₁ prM x := (hM x).mdifferentiableAt (by simp)
    have c₁ := mfderiv_comp_apply x d₂ d₁ u
    have c₂ := mfderiv_comp_apply x d₃ d₄ u
    have e : prN ∘ g' = g ∘ prM := funext h₁
    rw [e] at c₁
    refine c₂.symm.trans (c₁.trans ?_)
    rw [hu]
    exact mfderiv_liftVector hN ν x

end Inward


section Bordism

variable {l : Fin n → ℕ} {k : ℕ} {ξ : ProjectionBundle (Target j n)}
  {A : (Fin (k + 1) → ℝ) ≃L[ℝ] (Fin (k + 1) → ℝ)}

structure IsCoverNormalMap {N : ℕ} (l : Fin n → ℕ) (A : (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ))
    (P : NormalMap.{0} ξ N) (P' : NormalMap.{0} (ξ.pullback (coverMap l)) N)
    (pr : P'.manifold → P.manifold) : Prop where
  isCoverLift : IsCoverLift (manifoldModel N) (manifoldModel N) l pr P'.map P.map
  stab_eq : P'.stab = P.stab
  framing_eq : P'.framing = stab_eq ▸ coverFraming isCoverLift P.framing A

theorem exists_coverNormalMap (hl : ∀ i, l i ≠ 0) (P : NormalMap.{0} ξ (k + 1)) :
    ∃ (P' : NormalMap.{0} (ξ.pullback (coverMap l)) (k + 1)) (pr : P'.manifold → P.manifold),
      IsCoverNormalMap l A P P' pr ∧ ∀ q, ∀ᶠ v in 𝓝 q, chartAt (ManifoldHalfSpace (k + 1)) q v =
        chartAt (ManifoldHalfSpace (k + 1)) (pr q) (pr v) := by
  obtain ⟨M, pr, f', h, hc⟩ :=
    exists_pullbackCover_model (manifoldModel (k + 1)) l hl P.manifold P.map
  exact ⟨⟨M, f', P.stab, coverFraming h P.framing A⟩, pr, ⟨h, rfl, rfl⟩, hc⟩

theorem exists_coverNormalBordant (hl : ∀ i, l i ≠ 0) {P Q : NormalMap.{0} ξ (k + 1)}
    {P' : NormalMap.{0} (ξ.pullback (coverMap l)) (k + 1)} {pr : P'.manifold → P.manifold}
    (hP : IsCoverNormalMap l A P P' pr) (hPQ : NormalBordant P Q) :
    ∃ (Q' : NormalMap.{0} (ξ.pullback (coverMap l)) (k + 1)) (prQ : Q'.manifold → Q.manifold),
      IsCoverNormalMap l A Q Q' prQ ∧ (∀ q, ∀ᶠ v in 𝓝 q, chartAt (ManifoldHalfSpace (k + 1)) q v =
        chartAt (ManifoldHalfSpace (k + 1)) (prQ q) (prQ v)) ∧ NormalBordant P' Q' := by
  obtain ⟨B, c, ⟨G⟩⟩ := hPQ
  obtain ⟨Q', prQ, hQ, hQc⟩ := exists_coverNormalMap (A := A) hl Q
  refine ⟨Q', prQ, hQ, hQc, ?_⟩
  obtain ⟨W, prW, uW, hW, -⟩ :=
    exists_pullbackCover_model (cobordismModel (k + 1)) l hl c.total G.map
  set fB : C(B, Target j n) := P.map.comp
    ⟨c.boundary₀.toFun, c.boundary₀.isSmoothEmbedding.isEmbedding.continuous⟩ with hfB
  obtain ⟨B', prB, uB, hB, -⟩ := exists_pullbackCover_model (closedModel k) l hl B fB
  have hP' := hP.isCoverLift
  have hQ' := hQ.isCoverLift
  have hQP : ∀ b, Q.map (c.boundary₁.toFun b) = fB b := fun b => by
    rw [← G.map_upper,← c.side_one,G.map_side]
    rfl
  obtain ⟨bd₀, bd₀p, bd₀u, bd₀s⟩ := exists_coverLift hl hB hP'
    c.boundary₀.isSmoothEmbedding.contMDiff uB.continuous P'.map.continuous (fun _ => rfl)
  obtain ⟨bd₁, bd₁p, bd₁u, bd₁s⟩ := exists_coverLift hl hB hQ'
    c.boundary₁.isSmoothEmbedding.contMDiff uB.continuous Q'.map.continuous hQP
  obtain ⟨low, lowp, lowu, lows⟩ := exists_coverLift hl hP' hW
    c.lower_isSmoothEmbedding.contMDiff P'.map.continuous uW.continuous G.map_lower
  obtain ⟨up, upp, upu, ups⟩ := exists_coverLift hl hQ' hW
    c.upper_isSmoothEmbedding.contMDiff Q'.map.continuous uW.continuous G.map_upper
  have hS : IsCoverLift ((closedModel k).prod (𝓡∂ 1)) ((closedModel k).prod (𝓡∂ 1)) l
      (Prod.map prB (id : unitInterval → unitInterval)) (fun p => uB p.1) (fun p => fB p.1) := by
    refine ⟨fun p => ?_, fun p => hB.comm p.1, fun a z h => ?_⟩
    · exact _root_.Novikov.WallSurgery.Normal.isLocalDiffeomorphAt_prodMap
        (hB.isLocalDiffeomorph p.1) ((Diffeomorph.refl (𝓡∂ 1) unitInterval ∞).isLocalDiffeomorph p.2)
    · obtain ⟨b, ⟨hb₁, hb₂⟩, hb⟩ := hB.existsUnique a.1 z h
      refine ⟨(b, a.2), ⟨Prod.ext hb₁ rfl, hb₂⟩, fun q hq => ?_⟩
      have e := Prod.ext_iff.1 hq.1
      exact Prod.ext (hb q.1 ⟨e.1, hq.2⟩) e.2
  have hSm : ∀ p : B × unitInterval, G.map (c.side p) = fB p.1 := fun p => G.map_side p.1 p.2
  have huS : Continuous fun p : B' × unitInterval => uB p.1 := uB.continuous.comp continuous_fst
  obtain ⟨sd, sdp, sdu, sds⟩ := exists_coverLift hl hS hW
    c.side_isSmoothEmbedding.contMDiff huS uW.continuous hSm
  have side_zero : ∀ b, sd (b, 0) = low (bd₀ b) := fun b => by
    refine hW.ext ?_ ?_
    · rw [sdp,lowp,bd₀p]
      exact c.side_zero _
    · rw [sdu,lowu,bd₀u]
  have side_one : ∀ b, sd (b, 1) = up (bd₁ b) := fun b => by
    refine hW.ext ?_ ?_
    · rw [sdp,upp,bd₁p]
      exact c.side_one _
    · rw [sdu,upu,bd₁u]
  have bdP := hP'.isLocalDiffeomorph.preimage_boundary (by simp : (∞ : ℕ∞ω) ≠ 0)
  have bdQ := hQ'.isLocalDiffeomorph.preimage_boundary (by simp : (∞ : ℕ∞ω) ≠ 0)
  have bdW := hW.isLocalDiffeomorph.preimage_boundary (by simp : (∞ : ℕ∞ω) ≠ 0)
  let c' : RelativeCobordism P'.manifold Q'.manifold B' :=
    { boundary₀ :=
        { toFun := bd₀
          isSmoothEmbedding := isSmoothEmbedding_coverLift hB hP'
            c.boundary₀.isSmoothEmbedding bd₀p bd₀u bd₀s
          range_eq := by
            rw [range_coverLift (uN := P.map) (g := c.boundary₀.toFun) hB hP' (fun _ => rfl)
              bd₀p bd₀u,c.boundary₀.range_eq]
            exact bdP }
      boundary₁ :=
        { toFun := bd₁
          isSmoothEmbedding := isSmoothEmbedding_coverLift hB hQ'
            c.boundary₁.isSmoothEmbedding bd₁p bd₁u bd₁s
          range_eq := by
            rw [range_coverLift (uN := Q.map) (g := c.boundary₁.toFun) hB hQ' hQP bd₁p bd₁u,
              c.boundary₁.range_eq]
            exact bdQ }
      total := W
      lower := low
      upper := up
      side := sd
      lower_isSmoothEmbedding := isSmoothEmbedding_coverLift hP' hW c.lower_isSmoothEmbedding
        lowp lowu lows
      upper_isSmoothEmbedding := isSmoothEmbedding_coverLift hQ' hW c.upper_isSmoothEmbedding
        upp upu ups
      side_isSmoothEmbedding := isSmoothEmbedding_coverLift hS hW c.side_isSmoothEmbedding
        sdp sdu sds
      disjoint_lower_upper := by
        rw [Set.disjoint_left]
        rintro w ⟨x, rfl⟩ ⟨y, hy⟩
        refine Set.disjoint_left.1 c.disjoint_lower_upper (mem_range_self (pr x))
          ⟨prQ y, ?_⟩
        rw [← upp,hy,lowp]
      side_zero := side_zero
      side_one := side_one
      eq_zero_of_side_mem_lower := fun p hp => by
        obtain ⟨x, hx⟩ := hp
        refine c.eq_zero_of_side_mem_lower (prB p.1, p.2) ⟨pr x, ?_⟩
        rw [← lowp,hx,sdp]
        rfl
      eq_one_of_side_mem_upper := fun p hp => by
        obtain ⟨x, hx⟩ := hp
        refine c.eq_one_of_side_mem_upper (prB p.1, p.2) ⟨prQ x, ?_⟩
        rw [← upp,hx,sdp]
        rfl
      boundary_total := by
        rw [← bdW,c.boundary_total,preimage_union,preimage_union,
          range_coverLift (uN := G.map) (g := c.lower) hP' hW G.map_lower lowp lowu,
          range_coverLift (uN := G.map) (g := c.upper) hQ' hW G.map_upper upp upu,
          range_coverLift (uN := G.map) (g := c.side) hS hW hSm sdp sdu]
      isCorner_side_zero := fun b => by
        refine isCorner_of_localDiffeomorph (hW.isLocalDiffeomorph (sd (b, 0))) ?_
        rw [sdp]
        exact c.isCorner_side_zero (prB b)
      isCorner_side_one := fun b => by
        refine isCorner_of_localDiffeomorph (hW.isLocalDiffeomorph (sd (b, 1))) ?_
        rw [sdp]
        exact c.isCorner_side_one (prB b) }
  set AW : ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ]
      (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
    A.prodCongr (ContinuousLinearEquiv.refl ℝ _) with hAW
  have restrict : ∀ (R : NormalMap.{0} ξ (k + 1))
      (R' : NormalMap.{0} (ξ.pullback (coverMap l)) (k + 1)) (prR : R'.manifold → R.manifold)
      (hR : IsCoverNormalMap l A R R' prR) (g : R.manifold → c.total) (g' : R'.manifold → W)
      (hg : ContMDiff (manifoldModel (k + 1)) (cobordismModel (k + 1)) ∞ g)
      (hg' : ContMDiff (manifoldModel (k + 1)) (cobordismModel (k + 1)) ∞ g')
      (comm : ∀ x, prW (g' x) = g (prR x))
      (ν : (x : R.manifold) → TangentSpace (cobordismModel (k + 1)) (g x))
      (e : ℝ),
      (∃ F : StableFraming (manifoldModel (k + 1)) (ξ.pullback R.map) (G.stab + 1),
        IsBoundaryRestriction G.framing g (fun x => e • ν x) F ∧ R.framing.StablyHomotopic F) →
      ∃ F : StableFraming (manifoldModel (k + 1)) ((ξ.pullback (coverMap l)).pullback R'.map)
          (G.stab + 1),
        IsBoundaryRestriction (coverFraming hW G.framing AW) g'
          (fun x => e • liftVector prR hW.isLocalDiffeomorph g' ν x) F ∧
          R'.framing.StablyHomotopic F := by
    intro R R' prR hR g g' hg hg' comm ν e ⟨F, hF, hsh⟩
    refine ⟨coverFraming hR.isCoverLift F A, fun x v w c₀ => ?_, ?_⟩
    swap
    · have h := coverFraming_stablyHomotopic hR.isCoverLift A hsh
      have key : ∀ (s : ℕ) (hs : s = R.stab),
          (hs ▸ coverFraming hR.isCoverLift R.framing A).StablyHomotopic
            (coverFraming hR.isCoverLift F A) := by
        intro s hs
        subst hs
        exact h
      rw [hR.framing_eq]
      exact key _ hR.stab_eq
    have hd : (show ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
          ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) from
          mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) prW (g' x))
          (mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) g' x v +
            c₀ (Fin.last G.stab) • (e • liftVector prR hW.isLocalDiffeomorph g' ν x)) =
        mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) g (prR x)
            (mfderiv (manifoldModel (k + 1)) (manifoldModel (k + 1)) prR x v) +
          c₀ (Fin.last G.stab) • (e • ν (prR x)) := by
      have d₁ : MDifferentiableAt (manifoldModel (k + 1)) (cobordismModel (k + 1)) g' x :=
        (hg' x).mdifferentiableAt (by simp)
      have d₂ : MDifferentiableAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) prW (g' x) :=
        (hW.isLocalDiffeomorph _).mdifferentiableAt (by simp)
      have d₃ : MDifferentiableAt (manifoldModel (k + 1)) (cobordismModel (k + 1)) g (prR x) :=
        (hg _).mdifferentiableAt (by simp)
      have d₄ : MDifferentiableAt (manifoldModel (k + 1)) (manifoldModel (k + 1)) prR x :=
        (hR.isCoverLift.isLocalDiffeomorph x).mdifferentiableAt (by simp)
      have c₁ := mfderiv_comp_apply x d₂ d₁ v
      have c₂ := mfderiv_comp_apply x d₃ d₄ v
      have e' : prW ∘ g' = g ∘ prR := funext comm
      rw [e'] at c₁
      have c₃ := c₁.symm.trans c₂
      have c₄ := mfderiv_liftVector (prM := prR) (g' := g') hW.isLocalDiffeomorph ν x
      refine (map_add _ _ _).trans ?_
      refine congrArg₂ (· + ·) c₃ ?_
      refine (map_smul _ _ _).trans (congrArg _ ((map_smul _ _ _).trans (congrArg _ c₄)))
    have hy := hF (prR x) (mfderiv (manifoldModel (k + 1)) (manifoldModel (k + 1)) prR x v) w c₀
    have hy' : (coverFraming hW G.framing AW).toFun (g' x)
        (mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) g' x v +
          c₀ (Fin.last G.stab) • (e • liftVector prR hW.isLocalDiffeomorph g' ν x), w,
          fun i => c₀ i.castSucc) =
        (AW.symm.toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ
          ((Fin ξ.rank → ℝ) × (Fin G.stab → ℝ))))
          (G.framing.toFun (g (prR x))
            (mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) g (prR x)
                (mfderiv (manifoldModel (k + 1)) (manifoldModel (k + 1)) prR x v) +
              c₀ (Fin.last G.stab) • (e • ν (prR x)), w, fun i => c₀ i.castSucc)) := by
      refine congrArg (AW.symm.toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ
        ((Fin ξ.rank → ℝ) × (Fin G.stab → ℝ)))) ?_
      have key : ∀ (p : c.total) (_ : p = g (prR x)) (a b : (Fin (k + 1) → ℝ) ×
          EuclideanSpace ℝ (Fin 1)) (_ : a = b) (u : Fin ξ.amb → ℝ) (s : Fin G.stab → ℝ),
          G.framing.toFun p (a, u, s) = G.framing.toFun (g (prR x)) (b, u, s) := by
        rintro p rfl a b rfl u s
        rfl
      exact key _ (comm x) _ _ hd _ _
    dsimp only
    rw [hy']
    change (coverFraming hR.isCoverLift F A).toFun x (v, w, c₀) = _
    change (A.symm.toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ
      ((Fin ξ.rank → ℝ) × (Fin (G.stab + 1) → ℝ))))
      (F.toFun (prR x) (mfderiv (manifoldModel (k + 1)) (manifoldModel (k + 1)) prR x v, w, c₀)) = _
    rw [hy]
    rfl
  have one : ∀ (R' : Type) [TopologicalSpace R'] [ChartedSpace (ManifoldHalfSpace (k + 1)) R']
      (g' : R' → W) (ν : (x : R') → TangentSpace (cobordismModel (k + 1)) (g' x)),
      (fun x => (1 : ℝ) • ν x) = ν := fun R' _ _ g' ν => funext fun x => one_smul ℝ _
  obtain ⟨Fl, hFl, hshl⟩ := restrict P P' pr hP c.lower low c.lower_isSmoothEmbedding.contMDiff
    lows lowp G.inward 1 (by
      obtain ⟨F, hF, h⟩ := G.restrict_lower
      refine ⟨F, ?_, h⟩
      rw [show (fun x => (1 : ℝ) • G.inward x) = G.inward from funext fun x => one_smul ℝ _]
      exact hF)
  obtain ⟨Fu, hFu, hshu⟩ := restrict Q Q' prQ hQ c.upper up c.upper_isSmoothEmbedding.contMDiff
    ups upp G.inward' (-1) (by
      obtain ⟨F, hF, h⟩ := G.restrict_upper
      refine ⟨F, ?_, h⟩
      rw [show (fun x => (-1 : ℝ) • G.inward' x) = fun x => -G.inward' x from
        funext fun x => neg_one_smul ℝ _]
      exact hF)
  refine ⟨B', c', ⟨{
    map := uW
    map_lower := lowu
    map_upper := upu
    map_side := fun b t => by
      change uW (sd (b, t)) = P'.map (bd₀ b)
      rw [sdu,bd₀u]
    stab := G.stab
    framing := coverFraming hW G.framing AW
    inward := liftVector pr hW.isLocalDiffeomorph low G.inward
    isInwardNormal_inward := isInwardNormal_coverLift hP'.isLocalDiffeomorph
      hW.isLocalDiffeomorph c.lower_isSmoothEmbedding.contMDiff lows lowp G.inward
      G.isInwardNormal_inward
    restrict_lower := ⟨Fl, by
      rw [show (fun x => (1 : ℝ) • liftVector pr hW.isLocalDiffeomorph low G.inward x) =
        liftVector pr hW.isLocalDiffeomorph low G.inward from funext fun x => one_smul ℝ _] at hFl
      exact hFl, hshl⟩
    inward' := liftVector prQ hW.isLocalDiffeomorph up G.inward'
    isInwardNormal_inward' := isInwardNormal_coverLift hQ'.isLocalDiffeomorph
      hW.isLocalDiffeomorph c.upper_isSmoothEmbedding.contMDiff ups upp G.inward'
      G.isInwardNormal_inward'
    restrict_upper := ⟨Fu, by
      rw [show (fun x => (-1 : ℝ) • liftVector prQ hW.isLocalDiffeomorph up G.inward' x) =
        fun x => -liftVector prQ hW.isLocalDiffeomorph up G.inward' x from
        funext fun x => neg_one_smul ℝ _] at hFu
      exact hFu, hshu⟩ }⟩⟩

end Bordism

end Novikov.WallSurgery.Tori
