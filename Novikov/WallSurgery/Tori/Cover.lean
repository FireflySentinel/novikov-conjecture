module

public import Novikov.WallSurgery.Tori.Tools
public import Novikov.SmoothCobordism.Flow
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (CompactManifold HandleSphere)
open _root_.Novikov.WallSurgery.Normal (appendStab ProjectionBundle StableFraming)

variable {j k m n : ℕ}

theorem isLocalHomeomorph_coverMap (l : Fin n → ℕ) (hl : ∀ i, l i ≠ 0) :
    IsLocalHomeomorph (coverMap (j := j) l) := by
  intro z
  have h : ∀ i, ∃ e : OpenPartialHomeomorph (AddCircle (1 : ℝ)) (AddCircle (1 : ℝ)),
      z.2 i ∈ e.source ∧ (fun u : AddCircle (1 : ℝ) => l i • u) = e := by
    intro i
    have : NeZero (l i) := ⟨hl i⟩
    exact (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ)
      (l i)).isCoveringMap.isLocalHomeomorph (z.2 i)
  choose e he hf using h
  refine ⟨(OpenPartialHomeomorph.refl (Disc j)).prod (OpenPartialHomeomorph.pi e),
    ⟨mem_univ _, fun i _ => he i⟩, funext fun w => Prod.ext rfl (funext fun i => ?_)⟩
  exact congrFun (hf i) (w.2 i)

theorem isCoveringMap_coverMap (l : Fin n → ℕ) (hl : ∀ i, l i ≠ 0) :
    IsCoveringMap (coverMap (j := j) l) :=
  isLocalHomeomorph_iff_isCoveringMap.1 (isLocalHomeomorph_coverMap l hl)

theorem exists_pullbackCover (l : Fin n → ℕ) (hl : ∀ i, l i ≠ 0)
    (N : CompactManifold.{0} (manifoldModel m)) (f : C(N, Target j n)) :
    ∃ (N' : CompactManifold.{0} (manifoldModel m)) (pr : C(N', N)) (f' : C(N', Target j n)),
      IsCoverSquare m l pr f' f := by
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
  set S : Set (OpenPartialHomeomorph P (ManifoldHalfSpace m)) :=
    {c | ∃ q, ∃ d ∈ atlas (ManifoldHalfSpace m) N, c = (e q).trans d} with hS
  have cov : ∀ q : P, ∃ c ∈ S, q ∈ c.source := fun q => by
    refine ⟨_, ⟨q, chartAt _ (e q q), chart_mem_atlas _ _, rfl⟩, he q, ?_⟩
    exact mem_chart_source _ _
  have tr : ∀ c ∈ S, ∀ c' ∈ S, ContMDiffOn (manifoldModel m) (manifoldModel m) ∞
      (c.symm.trans c') (c.symm.trans c').source := by
    rintro _ ⟨q, d, hd, rfl⟩ _ ⟨q', d', hd', rfl⟩
    have hmax : d ∈ IsManifold.maximalAtlas (manifoldModel m) ∞ N :=
      IsManifold.subset_maximalAtlas hd
    have hmax' : d' ∈ IsManifold.maximalAtlas (manifoldModel m) ∞ N :=
      IsManifold.subset_maximalAtlas hd'
    have hT : ContMDiffOn (manifoldModel m) (manifoldModel m) ∞
        ((e q).symm.trans (e q').symm.symm) ((e q).symm.trans (e q').symm.symm).source := by
      refine contMDiffOn_id.congr fun a ha => ?_
      change e q' ((e q).symm a) = a
      rw [hev, ← hev q]
      exact (e q).right_inv ha.1
    have h := contMDiffOn_transition (I := manifoldModel m) (J := manifoldModel m)
      (J' := manifoldModel m) (e q).symm (e q').symm d d'
      (contMDiffOn_symm_of_mem_maximalAtlas hmax) (contMDiffOn_of_mem_maximalAtlas hmax') hT
    simpa only [OpenPartialHomeomorph.symm_symm] using h
  obtain ⟨ρ, hρ⟩ := exists_diffStructure_of_atlas (I := manifoldModel m) S cov tr
  let _ := ρ.chartedSpace
  have := ρ.isManifold
  have : SecondCountableTopology P :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let N' : CompactManifold.{0} (manifoldModel m) :=
    { carrier := P
      charts := ρ.chartedSpace
      smooth := ρ.isManifold }
  let pr : C(N', N) := ⟨fun q : P => q.1.1, continuous_fst.comp continuous_subtype_val⟩
  let f' : C(N', Target j n) := ⟨fun q : P => q.1.2, continuous_snd.comp continuous_subtype_val⟩
  refine ⟨N', pr, f', fun q => ?_, fun q => q.2, fun a z h => ⟨⟨(a, z), h⟩, ⟨rfl, rfl⟩, ?_⟩⟩
  swap
  · intro w hw
    exact Subtype.ext (Prod.ext hw.1 hw.2)
  set a := pr q with ha
  have haq : e q q = a := hev q q
  have hsrc : a ∈ (e q).target := haq ▸ (e q).map_source (he q)
  have hinv : (e q).symm a = q := by
    rw [← haq]
    exact (e q).left_inv (he q)
  have g := isLocalDiffeomorphAt_of_chart (I := manifoldModel m) (J := manifoldModel m) ρ
    (e q).symm (chartAt (ManifoldHalfSpace m) a) (hρ ⟨q, _, chart_mem_atlas _ a, rfl⟩)
    (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas a))
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas a)) hsrc
    (mem_chart_source _ a)
  have gi := g.localInverse_isLocalDiffeomorphAt
  have hev' := g.localInverse_eventuallyEq_left
  rw [hinv] at gi
  refine isLocalDiffeomorphAt_congr gi ?_
  have hn : (e q).source ∈ 𝓝 (show N' from q) := by
    have : (e q).source = (fun w : P => w.1.1) ⁻¹' (e q).target ∩ (e q).source := by
      refine Set.ext fun w => ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
      change w.1.1 ∈ (e q).target
      rw [← hev q w]
      exact (e q).map_source h
    have hc := ((isLocalDiffeomorphAt_of_chart (I := manifoldModel m) (J := manifoldModel m) ρ
      (e q).symm (chartAt (ManifoldHalfSpace m) a) (hρ ⟨q, _, chart_mem_atlas _ a, rfl⟩)
      (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas a))
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas a)) hsrc
      (mem_chart_source _ a))).localInverse_open_source.mem_nhds
        g.localInverse_mem_source
    have h1 : ∀ᶠ w in 𝓝 (show N' from q), w ∈ (e q).source := by
      have ho : IsOpen (X := N') (e q).source := (e q).open_source
      exact ho.mem_nhds (he q)
    exact h1
  have hall : ∀ᶠ b in 𝓝 a, b ∈ (e q).target ∧ g.localInverse ((e q).symm b) = b := by
    have h1 : ∀ᶠ b in 𝓝 a, b ∈ (e q).target := (e q).open_target.mem_nhds hsrc
    exact h1.and hev'
  have hc : Tendsto (fun w : N' => pr w) (𝓝 q) (𝓝 a) := pr.continuous.continuousAt
  filter_upwards [hn, hc.eventually hall] with w h1 h2
  have h3 : (e q).symm (pr w) = w := by
    have h4 : pr w = e q w := (hev q w).symm
    rw [h4]
    exact (e q).left_inv h1
  have h5 := h2.2
  rw [h3] at h5
  exact h5.symm

def scaleCollar {O : Opens (HandleSphere j)} (l : Fin n → ℕ) (a : collarDomain j n O) :
    collarDomain j n O :=
  ⟨(a.1.1, fun i => (l i : ℝ) * a.1.2.1 i, a.1.2.2), a.2⟩

theorem continuous_scaleCollar {O : Opens (HandleSphere j)} (l : Fin n → ℕ) :
    Continuous (scaleCollar (O := O) l) :=
  Continuous.subtype_mk (by fun_prop) _

theorem collarPoint_scaleCollar {O : Opens (HandleSphere j)} (l : Fin n → ℕ)
    (a : collarDomain j n O) :
    (collarPoint (scaleCollar l a).1 : Target j n) = coverMap l (collarPoint a.1) := by
  refine Prod.ext rfl (funext fun i => ?_)
  change (((l i : ℝ) * a.1.2.1 i : ℝ) : AddCircle (1 : ℝ)) = l i • (a.1.2.1 i : AddCircle (1 : ℝ))
  rw [← nsmul_eq_mul, AddCircle.coe_nsmul]

def diagonalScale (l : Fin n → ℕ) (hl : ∀ i, l i ≠ 0) : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
  (LinearEquiv.piCongrRight fun i =>
    LinearEquiv.smulOfUnit (Units.mk0 (l i : ℝ) (Nat.cast_ne_zero.2 (hl i)))).toContinuousLinearEquiv

theorem isLocalDiffeomorphAt_scaleCollar {O : Opens (HandleSphere j)} (l : Fin n → ℕ)
    (hl : ∀ i, l i ≠ 0) (a : collarDomain j n O) :
    IsLocalDiffeomorphAt (collarModel j n) (collarModel j n) ∞ (scaleCollar l) a := by
  set F : (HandleSphere j × (Fin n → ℝ) × unitInterval) ≃ₘ⟮collarModel j n, collarModel j n⟯
      (HandleSphere j × (Fin n → ℝ) × unitInterval) :=
    (Diffeomorph.refl (𝓡 (j - 1)) (HandleSphere j) ∞).prodCongr
      ((diagonalScale l hl).toDiffeomorph.prodCongr
        (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞)) with hF
  have v₁ := isLocalDiffeomorphAt_opensVal (I := collarModel j n) (collarDomain j n O) a
  have v₂ := isLocalDiffeomorphAt_opensVal (I := collarModel j n) (collarDomain j n O)
    (scaleCollar l a)
  have hinv := v₂.localInverse_isLocalDiffeomorphAt
  have hF' := F.isLocalDiffeomorph a.1
  have hev : ∀ᶠ b in 𝓝 a, v₂.localInverse (scaleCollar l b).1 = scaleCollar l b :=
    (continuous_scaleCollar l).continuousAt.eventually v₂.localInverse_eventuallyEq_left
  refine isLocalDiffeomorphAt_chain (I₂ := collarModel j n) (I₃ := collarModel j n)
    inferInstance inferInstance inferInstance inferInstance Subtype.val F v₂.localInverse
    v₁ hF' hinv ?_
  filter_upwards [hev] with b hb
  exact hb.symm

theorem exists_coverCollar {O : Opens (HandleSphere j)} {l : Fin n → ℕ} (hl : ∀ i, l i ≠ 0)
    {M M' : Type} [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace (j + n)) M]
    [TopologicalSpace M'] [ChartedSpace (ManifoldHalfSpace (j + n)) M'] (pr : C(M', M))
    (f' : C(M', Target j n)) (f : C(M, Target j n)) (hp : IsCoverSquare (j + n) l pr f' f)
    (C : Collar f O) :
    ∃ C' : Collar f' O, ∀ a, pr (C'.toFun a) = C.toFun (scaleCollar l a) := by
  have hmap : ∀ a : collarDomain j n O,
      f (C.toFun (scaleCollar l a)) = coverMap l (collarPoint a.1) := fun a => by
    rw [C.map_toFun, collarPoint_scaleCollar]
  have hex : ∀ a : collarDomain j n O,
      ∃ q, pr q = C.toFun (scaleCollar l a) ∧ f' q = collarPoint a.1 := fun a =>
    (hp.2.2 _ _ (hmap a)).exists
  choose c hc using hex
  have uniq : ∀ q q', pr q = pr q' → f' q = f' q' → q = q' := fun q q' h₁ h₂ =>
    (hp.2.2 (pr q) (f' q) (hp.2.1 q)).unique ⟨rfl, rfl⟩ ⟨h₁.symm, h₂.symm⟩
  have hc' : ∀ a₀, ∀ᶠ a in 𝓝 a₀, c a = (hp.1 (c a₀)).localInverse (C.toFun (scaleCollar l a)) := by
    intro a₀
    set g := hp.1 (c a₀) with hg
    set w : collarDomain j n O → M' := fun a => g.localInverse (C.toFun (scaleCollar l a))
      with hw
    have hcont : Continuous fun a : collarDomain j n O => C.toFun (scaleCollar l a) :=
      C.isLocalDiffeomorph.contMDiff.continuous.comp (continuous_scaleCollar l)
    have h0 : C.toFun (scaleCollar l a₀) = pr (c a₀) := (hc a₀).1.symm
    have hwc : ContinuousAt w a₀ := by
      have h := g.continuousAt_localInverse
      rw [← h0] at h
      exact h.comp (f := fun a => C.toFun (scaleCollar l a)) hcont.continuousAt
    have hw0 : w a₀ = c a₀ := by
      change g.localInverse (C.toFun (scaleCollar l a₀)) = c a₀
      rw [h0]
      exact g.localInverse_left_inv g.localInverse_mem_target
    have hpw : ∀ᶠ a in 𝓝 a₀, pr (w a) = C.toFun (scaleCollar l a) := by
      have h := g.localInverse_eventuallyEq_right
      rw [← h0] at h
      exact hcont.continuousAt.eventually h
    have hfw : ∀ᶠ a in 𝓝 a₀, f' (w a) = collarPoint a.1 := by
      refine eventually_eq_of_coverMap l hl (f := fun a => f' (w a))
        (g := fun a : collarDomain j n O => (collarPoint a.1 : Target j n))
        (f'.continuous.continuousAt.comp hwc)
        (continuous_collarPoint.comp continuous_subtype_val).continuousAt ?_ ?_
      · filter_upwards [hpw] with a ha
        rw [← hp.2.1, ha, hmap]
      · rw [hw0]
        exact (hc a₀).2
    filter_upwards [hpw, hfw] with a h₁ h₂
    exact uniq _ _ ((hc a).1.trans h₁.symm) ((hc a).2.trans h₂.symm)
  have cd : IsLocalDiffeomorph (collarModel j n) (manifoldModel (j + n)) ∞ c := by
    intro a₀
    set g := hp.1 (c a₀) with hg
    have h0 : C.toFun (scaleCollar l a₀) = pr (c a₀) := (hc a₀).1.symm
    have h₁ := isLocalDiffeomorphAt_scaleCollar l hl a₀
    have h₂ := C.isLocalDiffeomorph (scaleCollar l a₀)
    have h₃ := g.localInverse_isLocalDiffeomorphAt
    rw [← h0] at h₃
    exact isLocalDiffeomorphAt_chain (I₂ := collarModel j n) (I₃ := manifoldModel (j + n))
      inferInstance inferInstance inferInstance inferInstance (scaleCollar l) C.toFun
      g.localInverse h₁ h₂ h₃ (hc' a₀)
  refine ⟨
    { toFun := c
      isLocalDiffeomorph := cd
      eq_iff := fun a b => ?_
      map_toFun := fun a => (hc a).2
      range_toFun := ?_ }, fun a => (hc a).1⟩
  · constructor
    · intro h
      refine (collarPoint_eq_iff (n := n) a.1 b.1).1 ?_
      rw [← (hc a).2, ← (hc b).2, h]
    · intro h
      have h₁ : (collarPoint a.1 : Target j n) = collarPoint b.1 :=
        (collarPoint_eq_iff a.1 b.1).2 h
      refine uniq _ _ ?_ (by rw [(hc a).2, (hc b).2, h₁])
      rw [(hc a).1, (hc b).1]
      refine (C.eq_iff _ _).2 ((collarPoint_eq_iff (n := n) _ _).1 ?_)
      rw [collarPoint_scaleCollar, collarPoint_scaleCollar, h₁]
  · ext q
    constructor
    · rintro ⟨a, rfl⟩
      change f' (c a) ∈ collarImage j n O
      rw [(hc a).2]
      have h₀ : (0 : ℝ) ≤ a.1.2.2 := a.1.2.2.2.1
      have h₁ : (a.1.2.2 : ℝ) < 1 := a.2.2
      exact ⟨a.1.1, a.2.1, 1 - (a.1.2.2 : ℝ) / 2, ⟨by linarith, by linarith⟩, rfl⟩
    · intro hq
      obtain ⟨u, hu, r, hr, hz⟩ := hq
      choose t ht using fun i => QuotientAddGroup.mk_surjective ((f' q).2 i)
      have hs : 2 * (1 - r) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
      set a₀ : collarDomain j n O := ⟨(u, t, ⟨2 * (1 - r), hs⟩), hu, by
        change 2 * (1 - r) < 1
        linarith [hr.1]⟩ with ha₀
      have hfq : f' q = collarPoint a₀.1 := by
        refine Prod.ext (Subtype.ext ?_) (funext fun i => (ht i).symm)
        change ((f' q).1 : EuclideanSpace ℝ (Fin j)) =
          (1 - 2 * (1 - r) / 2) • (u : EuclideanSpace ℝ (Fin j))
        rw [hz, show 1 - 2 * (1 - r) / 2 = r by ring]
      have hfpr : f (pr q) ∈ collarImage j n O := by
        rw [hp.2.1, hfq, ← collarPoint_scaleCollar]
        have h₀ : (0 : ℝ) ≤ (scaleCollar l a₀).1.2.2 := (scaleCollar l a₀).1.2.2.2.1
        have h₁ : ((scaleCollar l a₀).1.2.2 : ℝ) < 1 := (scaleCollar l a₀).2.2
        exact ⟨(scaleCollar l a₀).1.1, (scaleCollar l a₀).2.1,
          1 - ((scaleCollar l a₀).1.2.2 : ℝ) / 2, ⟨by linarith, by linarith⟩, rfl⟩
      have hr' : pr q ∈ range C.toFun := by
        rw [C.range_toFun]
        exact hfpr
      obtain ⟨b, hb⟩ := hr'
      have hbs : C.toFun b = C.toFun (scaleCollar l a₀) := by
        refine (C.eq_iff _ _).2 ((collarPoint_eq_iff (n := n) _ _).1 ?_)
        rw [collarPoint_scaleCollar, ← hfq, ← hp.2.1, ← hb, C.map_toFun]
      refine ⟨a₀, uniq _ _ ?_ (by rw [(hc a₀).2, hfq])⟩
      rw [(hc a₀).1, ← hbs, hb]

section Pullback

variable {A B E : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace E]

theorem quotient_cancel_right {x y z : B} (p q : Path.Homotopic.Quotient x y)
    (r : Path.Homotopic.Quotient y z) (h : p.trans r = q.trans r) : p = q := by
  have h' := congrArg (fun s => s.trans r.symm) h
  simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl] using h'

theorem quotient_conj {x y w : B} (γ δ : Path.Homotopic.Quotient x y)
    (α : Path.Homotopic.Quotient y w) (β : Path.Homotopic.Quotient y w)
    (h : γ.trans α = δ.trans β) : (γ.symm.trans δ).trans β = α := by
  rw [Path.Homotopic.Quotient.trans_assoc, ← h, ← Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

theorem evalAt_trans_eq {f₀ f₁ f₂ : C(A, B)} (F : ContinuousMap.Homotopy f₀ f₁)
    (G : ContinuousMap.Homotopy f₁ f₂) (a : A) :
    (F.trans G).evalAt a = (F.evalAt a).trans (G.evalAt a) := by
  refine Path.ext (funext fun t => ?_)
  change (F.trans G) (t, a) = ((F.evalAt a).trans (G.evalAt a)) t
  rw [ContinuousMap.Homotopy.trans_apply, Path.trans_apply]
  split_ifs <;> rfl

theorem exists_adjoint_homotopy (f : C(A, B)) (g : C(B, A))
    (H : ContinuousMap.Homotopy (f.comp g) (ContinuousMap.id B))
    (K : ContinuousMap.Homotopy (g.comp f) (ContinuousMap.id A)) :
    ∃ K' : ContinuousMap.Homotopy (g.comp f) (ContinuousMap.id A), ∀ a,
      Path.Homotopic ((K'.evalAt a).map f.continuous) (H.evalAt (f a)) := by
  let K₁ : ContinuousMap.Homotopy ((g.comp f).comp (g.comp f)) (g.comp f) :=
    K.comp (ContinuousMap.Homotopy.refl (g.comp f))
  let K₂ : ContinuousMap.Homotopy ((g.comp f).comp (g.comp f)) (g.comp f) :=
    (ContinuousMap.Homotopy.refl g).comp (H.comp (ContinuousMap.Homotopy.refl f))
  refine ⟨(K₁.symm.trans K₂).trans K, fun a => Path.Homotopic.Quotient.exact ?_⟩
  set α : Path.Homotopic.Quotient (f (g (f a))) (f a) :=
    Path.Homotopic.Quotient.mk (H.evalAt (f a)) with hα
  set β : Path.Homotopic.Quotient (f (g (f a))) (f a) :=
    Path.Homotopic.Quotient.mk ((K.evalAt a).map f.continuous) with hβ
  set γ : Path.Homotopic.Quotient (f (g (f (g (f a))))) (f (g (f a))) :=
    Path.Homotopic.Quotient.mk (((K.evalAt a).map f.continuous).map (f.comp g).continuous) with hγ
  set δ : Path.Homotopic.Quotient (f (g (f (g (f a))))) (f (g (f a))) :=
    Path.Homotopic.Quotient.mk (H.evalAt (f (g (f a)))) with hδ
  set ε : Path.Homotopic.Quotient (f (g (f (g (f a))))) (f (g (f a))) :=
    Path.Homotopic.Quotient.mk ((H.evalAt (f a)).map (f.comp g).continuous) with hε
  have h₁ : ε.trans α = δ.trans α := by
    have h := Path.Homotopic.map_trans_evalAt H (H.evalAt (f a))
    exact Path.Homotopic.Quotient.eq.2 h
  have h₂ : γ.trans α = δ.trans β := by
    have h := Path.Homotopic.map_trans_evalAt H ((K.evalAt a).map f.continuous)
    exact Path.Homotopic.Quotient.eq.2 h
  have h₃ : Path.Homotopic.Quotient.mk ((K.evalAt (g (f a))).map f.continuous) = γ := by
    have h := Path.Homotopic.map_trans_evalAt K (K.evalAt a)
    have h' : (Path.Homotopic.Quotient.mk ((K.evalAt a).map (g.comp f).continuous) :
        Path.Homotopic.Quotient (g (f (g (f a)))) (g (f a))) =
        Path.Homotopic.Quotient.mk (K.evalAt (g (f a))) :=
      quotient_cancel_right _ _ (Path.Homotopic.Quotient.mk (K.evalAt a))
        (Path.Homotopic.Quotient.eq.2 h)
    exact (congrArg (fun q => q.map f) h'.symm :)
  have h₄ : ε = δ := quotient_cancel_right _ _ α h₁
  have key : (γ.symm.trans δ).trans β = α := quotient_conj γ δ α β h₂
  have e : (((K₁.symm.trans K₂).trans K).evalAt a).map f.continuous =
      ((((K.evalAt (g (f a))).map f.continuous).symm.trans
        ((H.evalAt (f a)).map (f.comp g).continuous)).trans ((K.evalAt a).map f.continuous) :
          Path (f (g (f a))) (f a)) := by
    rw [evalAt_trans_eq, evalAt_trans_eq, Path.map_trans, Path.map_trans]
    rfl
  refine (congrArg Path.Homotopic.Quotient.mk e).trans ?_
  change ((Path.Homotopic.Quotient.mk ((K.evalAt (g (f a))).map f.continuous) :
    Path.Homotopic.Quotient (f (g (f (g (f a))))) (f (g (f a)))).symm.trans ε).trans β = α
  rw [h₄]
  exact (congrArg (fun q => (q.symm.trans δ).trans β) h₃).trans key

theorem exists_homotopyEquiv_pullback (g : ContinuousMap.HomotopyEquiv A B) (π : C(E, B))
    (hπ : IsCoveringMap π) :
    ∃ h : ContinuousMap.HomotopyEquiv {q : A × E // g.toFun q.1 = π q.2} E,
      ∀ q, h.toFun q = q.1.2 := by
  obtain ⟨H⟩ := g.right_inv
  obtain ⟨K₀⟩ := g.left_inv
  obtain ⟨K, hK⟩ := exists_adjoint_homotopy g.toFun g.invFun H K₀
  set P := {q : A × E // g.toFun q.1 = π q.2} with hP
  set H' : C(unitInterval × E, B) := ⟨fun x => H (unitInterval.symm x.1, π x.2),
    H.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      (π.continuous.comp continuous_snd))⟩ with hH'
  have H0 : ∀ e, H' (0, e) = π ((ContinuousMap.id E) e) := fun e => by
    change H (unitInterval.symm 0, π e) = π e
    rw [unitInterval.symm_zero]
    exact H.apply_one _
  set L := hπ.liftHomotopy H' (ContinuousMap.id E) H0 with hL
  have Lp : ∀ x, π (L x) = H' x := fun x =>
    congrFun (hπ.liftHomotopy_lifts H' (ContinuousMap.id E) H0) x
  have L0 : ∀ e, L (0, e) = e := fun e => hπ.liftHomotopy_zero H' (ContinuousMap.id E) H0 e
  have L1 : ∀ e, g.toFun (g.invFun (π e)) = π (L (1, e)) := fun e => by
    rw [Lp]
    change _ = H (unitInterval.symm 1, π e)
    rw [unitInterval.symm_one]
    exact (H.apply_zero _).symm
  set h' : C(E, P) := ⟨fun e => ⟨(g.invFun (π e), L (1, e)), L1 e⟩,
    Continuous.subtype_mk ((g.invFun.continuous.comp π.continuous).prodMk
      (L.continuous.comp (Continuous.prodMk_right 1))) _⟩ with hh'
  set s : C(P, E) := ⟨fun q => q.1.2, continuous_snd.comp continuous_subtype_val⟩ with hs
  set M' : C(unitInterval × P, B) := ⟨fun x => g.toFun (K (unitInterval.symm x.1, x.2.1.1)),
    g.toFun.continuous.comp (K.continuous.comp ((unitInterval.continuous_symm.comp
      continuous_fst).prodMk (continuous_fst.comp (continuous_subtype_val.comp
        continuous_snd))))⟩ with hM'
  have M0 : ∀ q : P, M' (0, q) = π (s q) := fun q => by
    change g.toFun (K (unitInterval.symm 0, q.1.1)) = π q.1.2
    rw [unitInterval.symm_zero, K.apply_one]
    exact q.2
  set M := hπ.liftHomotopy M' s M0 with hM
  have Mp : ∀ x, π (M x) = M' x := fun x => congrFun (hπ.liftHomotopy_lifts M' s M0) x
  have Mz : ∀ q, M (0, q) = q.1.2 := fun q => hπ.liftHomotopy_zero M' s M0 q
  have M1 : ∀ q : P, M (1, q) = L (1, q.1.2) := by
    intro q
    set γ₀ : C(unitInterval, B) := ⟨fun t => M' (t, q),
      M'.continuous.comp (Continuous.prodMk_left q)⟩ with hγ₀
    set γ₁ : C(unitInterval, B) := ⟨fun t => H' (t, q.1.2),
      H'.continuous.comp (Continuous.prodMk_left q.1.2)⟩ with hγ₁
    have h₀ : γ₀ 0 = π q.1.2 := M0 q
    have h₁ : γ₁ 0 = π q.1.2 := H0 q.1.2
    have hrel : γ₀.HomotopicRel γ₁ {0, 1} := by
      have h := (hK q.1.1).symm₂
      have e₀ : ∀ t, γ₀ t = ((K.evalAt q.1.1).map g.toFun.continuous).symm t := fun _ => rfl
      have e₁ : ∀ t, γ₁ t = (H.evalAt (g.toFun q.1.1)).symm t := fun t => by
        change H (unitInterval.symm t, π q.1.2) = H (unitInterval.symm t, g.toFun q.1.1)
        rw [q.2]
      have f₀ : γ₀ = ((K.evalAt q.1.1).map g.toFun.continuous).symm.toContinuousMap :=
        ContinuousMap.ext e₀
      have f₁ : γ₁ = (H.evalAt (g.toFun q.1.1)).symm.toContinuousMap := ContinuousMap.ext e₁
      rw [f₀, f₁]
      exact h
    have key := hπ.liftPath_apply_one_eq_of_homotopicRel hrel q.1.2 h₀ h₁
    exact key
  have gp : ∀ x : unitInterval × P,
      g.toFun (K (x.1, x.2.1.1)) = π (M (unitInterval.symm x.1, x.2)) := fun x => by
    rw [Mp]
    change _ = g.toFun (K (unitInterval.symm (unitInterval.symm x.1), x.2.1.1))
    rw [unitInterval.symm_symm]
  have gc : Continuous fun x : unitInterval × P =>
      (K (x.1, x.2.1.1), M (unitInterval.symm x.1, x.2)) :=
    (K.continuous.comp (continuous_fst.prodMk
      (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))).prodMk
        (M.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
          continuous_snd))
  set G : C(unitInterval × P, P) :=
    ⟨fun x => ⟨(K (x.1, x.2.1.1), M (unitInterval.symm x.1, x.2)), gp x⟩,
      Continuous.subtype_mk gc gp⟩ with hG
  have left : (h'.comp s).Homotopic (ContinuousMap.id P) := by
    refine ⟨{ toContinuousMap := G, map_zero_left := fun q => ?_, map_one_left := fun q => ?_ }⟩
    · refine Subtype.ext (Prod.ext ?_ ?_)
      · change K (0, q.1.1) = g.invFun (π q.1.2)
        rw [K.apply_zero, ← q.2]
        rfl
      · change M (unitInterval.symm 0, q) = L (1, q.1.2)
        rw [unitInterval.symm_zero]
        exact M1 q
    · refine Subtype.ext (Prod.ext ?_ ?_)
      · exact K.apply_one _
      · change M (unitInterval.symm 1, q) = q.1.2
        rw [unitInterval.symm_one]
        exact Mz q
  have right : (s.comp h').Homotopic (ContinuousMap.id E) :=
    Nonempty.intro (ContinuousMap.Homotopy.symm
      { toContinuousMap := L, map_zero_left := L0, map_one_left := fun _ => rfl })
  exact ⟨⟨s, h', left, right⟩, fun _ => rfl⟩

end Pullback

section NormalCover

theorem mdifferentiable_collarCoord {O : Opens (HandleSphere j)} :
    ContMDiff (collarModel j n) 𝓘(ℝ, (Fin j → ℝ) × (Fin n → ℝ)) ∞
      (collarCoord (j := j) (n := n) (O := O)) := by
  have key : ContMDiff (collarModel j n) 𝓘(ℝ, (Fin j → ℝ) × (Fin n → ℝ)) ∞
      (fun y : HandleSphere j × (Fin n → ℝ) × unitInterval =>
        (WithLp.ofLp ((1 - (y.2.2 : ℝ) / 2) • (y.1 : EuclideanSpace ℝ (Fin j))), y.2.1)) := by
    have h₁ : ContMDiff (collarModel j n) 𝓘(ℝ, ℝ) ∞
        (fun y : HandleSphere j × (Fin n → ℝ) × unitInterval => 1 - (y.2.2 : ℝ) / 2) := by
      have h : ContDiff ℝ ∞ (fun s : ℝ => 1 - s / 2) := contDiff_const.sub (contDiff_id.div_const 2)
      exact h.contMDiff.comp (contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp contMDiff_snd))
    have h₂ : ContMDiff (collarModel j n) 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) ∞
        (fun y : HandleSphere j × (Fin n → ℝ) × unitInterval => (y.1 : EuclideanSpace ℝ (Fin j))) :=
      (contMDiff_coe_handleSphere j).comp contMDiff_fst
    have h₃ : ContMDiff (collarModel j n) 𝓘(ℝ, Fin n → ℝ) ∞
        (fun y : HandleSphere j × (Fin n → ℝ) × unitInterval => y.2.1) :=
      contMDiff_fst.comp contMDiff_snd
    exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin j => ℝ).contDiff.contMDiff.comp
      (h₁.smul h₂)).prodMk_space h₃
  exact key.comp contMDiff_subtype_val

def scaleFrame (j : ℕ) (l : Fin n → ℕ) (hl : ∀ i, l i ≠ 0) :
    (Fin (j + n) → ℝ) ≃L[ℝ] (Fin (j + n) → ℝ) :=
  ((appendStab j n).symm.trans
    ((ContinuousLinearEquiv.refl ℝ (Fin j → ℝ)).prodCongr (diagonalScale l hl))).trans
      (appendStab j n)

theorem exists_normalCover {O : Opens (HandleSphere j)} {ξ : Coefficient j n O} (x : NormalRep ξ)
    (l : Fin n → ℕ) (hl : ∀ i, l i ≠ 0) :
    ∃ (x' : NormalRep (ξ.cover l)) (pr : C(x'.manifold, x.manifold)),
      IsCoverSquare (j + n) l pr x'.map x.map ∧
        (∀ a, pr (x'.collar.toFun a) = x.collar.toFun (scaleCollar l a)) ∧
          IsNormalCover l ⟨ξ.cover l, x'⟩ ⟨ξ, x⟩ := by
  obtain ⟨N', pr, f', hp⟩ := exists_pullbackCover (m := j + n) l hl x.manifold x.map
  obtain ⟨C', hC'⟩ := exists_coverCollar hl pr f' x.map hp x.collar
  have hpd : ∀ q, MDifferentiableAt (manifoldModel (j + n)) (manifoldModel (j + n)) pr q :=
    fun q => (hp.1 q).mdifferentiableAt (by simp)
  set A := scaleFrame j l hl with hA
  set F : (q : N') → (TangentSpace (manifoldModel (j + n)) q × (Fin ξ.bundle.amb → ℝ) ×
      (Fin x.stab → ℝ)) →L[ℝ] (Fin (j + n) → ℝ) × (Fin ξ.bundle.rank → ℝ) × (Fin x.stab → ℝ) :=
    fun q => (A.symm.toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ
      ((Fin ξ.bundle.rank → ℝ) × (Fin x.stab → ℝ)))).comp
      ((x.framing.toFun (pr q)).comp
        ((show TangentSpace (manifoldModel (j + n)) q →L[ℝ]
            TangentSpace (manifoldModel (j + n)) (pr q) from
          mfderiv (manifoldModel (j + n)) (manifoldModel (j + n)) pr q).prodMap
          (ContinuousLinearMap.id ℝ ((Fin ξ.bundle.amb → ℝ) × (Fin x.stab → ℝ))))) with hF
  have proj_eq : ∀ q, (ξ.cover l).bundle.proj (f' q) = ξ.bundle.proj (x.map (pr q)) := fun q => by
    change ξ.bundle.proj (coverMap l (f' q)) = _
    rw [hp.2.1]
  let framing : StableFraming (manifoldModel (j + n)) ((ξ.cover l).bundle.pullback f') x.stab :=
    { toFun := F
      continuous := by
        have ht : Continuous (tangentMap (manifoldModel (j + n)) (manifoldModel (j + n)) pr) :=
          hp.1.contMDiff.continuous_tangentMap (by simp)
        have h₁ : Continuous fun p : TangentBundle (manifoldModel (j + n)) N' ×
            (Fin ξ.bundle.amb → ℝ) × (Fin x.stab → ℝ) =>
            (tangentMap (manifoldModel (j + n)) (manifoldModel (j + n)) pr p.1, p.2) :=
          (ht.comp continuous_fst).prodMk continuous_snd
        exact (A.symm.toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ
          ((Fin ξ.bundle.rank → ℝ) × (Fin x.stab → ℝ)))).continuous.comp
            (x.framing.continuous.comp h₁)
      apply_proj := fun q v w u => by
        change (A.symm.toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ
            ((Fin ξ.bundle.rank → ℝ) × (Fin x.stab → ℝ)))) (x.framing.toFun (pr q)
              (mfderiv (manifoldModel (j + n)) (manifoldModel (j + n)) pr q v,
                (ξ.cover l).bundle.proj (f' q) w, u)) =
          (A.symm.toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ
            ((Fin ξ.bundle.rank → ℝ) × (Fin x.stab → ℝ)))) (x.framing.toFun (pr q)
              (mfderiv (manifoldModel (j + n)) (manifoldModel (j + n)) pr q v, w, u))
        rw [proj_eq]
        exact congrArg _ (x.framing.apply_proj (pr q) _ w u)
      bijOn := fun q => by
        set D := (hp.1.mfderivToContinuousLinearEquiv (by simp) q) with hD
        set Φ := D.toLinearEquiv.toEquiv.prodCongr
          (Equiv.refl ((Fin ξ.bundle.amb → ℝ) × (Fin x.stab → ℝ))) with hΦ
        have h₁ : BijOn Φ {p | (ξ.cover l).bundle.proj (f' q) p.2.1 = p.2.1}
            {p | ξ.bundle.proj (x.map (pr q)) p.2.1 = p.2.1} := by
          refine Φ.bijOn fun p => ?_
          change ξ.bundle.proj (x.map (pr q)) p.2.1 = p.2.1 ↔
            (ξ.cover l).bundle.proj (f' q) p.2.1 = p.2.1
          rw [proj_eq]
          exact Iff.rfl
        have h₂ := x.framing.bijOn (pr q)
        have h₃ := (A.symm.toLinearEquiv.toEquiv.prodCongr
          (Equiv.refl ((Fin ξ.bundle.rank → ℝ) × (Fin x.stab → ℝ)))).bijective.bijOn_univ
        refine h₃.comp (h₂.comp (h₁.congr fun p _ => Prod.ext ?_ rfl))
        exact congrFun (congrArg DFunLike.coe
          (hp.1.mfderivToContinuousLinearEquiv_coe (by simp) (x := q))) p.1 }
  have hco : ∀ (p p' : x.manifold) (_ : p = p') (v : Fin (j + n) → ℝ) (w u),
      x.framing.toFun p (v, w, u) = x.framing.toFun p' (v, w, u) := by
    rintro p _ rfl v w u
    rfl
  have framing_collar : ∀ a : collarDomain j n O, (a.1.2.2 : ℝ) ≤ 1 / 2 → ∀ v w u,
      framing.toFun (C'.toFun a)
        (mfderiv (collarModel j n) (manifoldModel (j + n)) C'.toFun a v, w, u) =
      (appendStab j n (mfderiv (collarModel j n) 𝓘(ℝ, (Fin j → ℝ) × (Fin n → ℝ)) collarCoord a v),
        (ξ.cover l).triv (f' (C'.toFun a)) w, u) := by
    intro a ha v w u
    have d₁ : MDifferentiableAt (collarModel j n) (manifoldModel (j + n)) C'.toFun a :=
      (C'.isLocalDiffeomorph a).mdifferentiableAt (by simp)
    have d₂ : MDifferentiableAt (collarModel j n) (collarModel j n) (scaleCollar l) a :=
      (isLocalDiffeomorphAt_scaleCollar l hl a).mdifferentiableAt (by simp)
    have d₃ : MDifferentiableAt (collarModel j n) (manifoldModel (j + n)) x.collar.toFun
        (scaleCollar l a) :=
      (x.collar.isLocalDiffeomorph _).mdifferentiableAt (by simp)
    have e₁ : (fun b => pr (C'.toFun b)) = fun b => x.collar.toFun (scaleCollar l b) := funext hC'
    have c₁ := mfderiv_comp_apply a (hpd (C'.toFun a)) d₁ v
    have c₂ := mfderiv_comp_apply a d₃ d₂ v
    have c₃ : mfderiv (manifoldModel (j + n)) (manifoldModel (j + n)) pr (C'.toFun a)
          (mfderiv (collarModel j n) (manifoldModel (j + n)) C'.toFun a v) =
        mfderiv (collarModel j n) (manifoldModel (j + n)) x.collar.toFun (scaleCollar l a)
          (mfderiv (collarModel j n) (collarModel j n) (scaleCollar l) a v) := by
      refine c₁.symm.trans (Eq.trans ?_ c₂)
      exact congrArg (fun f => mfderiv (collarModel j n) (manifoldModel (j + n)) f a v) e₁
    set L : ((Fin j → ℝ) × (Fin n → ℝ)) ≃L[ℝ] ((Fin j → ℝ) × (Fin n → ℝ)) :=
      (ContinuousLinearEquiv.refl ℝ (Fin j → ℝ)).prodCongr (diagonalScale l hl) with hL
    have e₂ : (fun b : collarDomain j n O => collarCoord (scaleCollar l b)) =
        fun b => L (collarCoord b) := rfl
    have m₁ : MDifferentiableAt (collarModel j n) 𝓘(ℝ, (Fin j → ℝ) × (Fin n → ℝ))
        (collarCoord (j := j) (n := n) (O := O)) a :=
      (mdifferentiable_collarCoord a).mdifferentiableAt (by simp)
    have m₂ : MDifferentiableAt (collarModel j n) 𝓘(ℝ, (Fin j → ℝ) × (Fin n → ℝ))
        (collarCoord (j := j) (n := n) (O := O)) (scaleCollar l a) :=
      (mdifferentiable_collarCoord _).mdifferentiableAt (by simp)
    have c₄ : mfderiv (collarModel j n) 𝓘(ℝ, (Fin j → ℝ) × (Fin n → ℝ)) collarCoord
          (scaleCollar l a) (mfderiv (collarModel j n) (collarModel j n) (scaleCollar l) a v) =
        L (mfderiv (collarModel j n) 𝓘(ℝ, (Fin j → ℝ) × (Fin n → ℝ)) collarCoord a v) := by
      have h₁ := mfderiv_comp_apply a m₂ d₂ v
      have h₂ := mfderiv_comp_apply a (L.differentiableAt (x := collarCoord a)).mdifferentiableAt
        m₁ v
      refine h₁.symm.trans (Eq.trans ?_ (h₂.trans ?_))
      · exact congrArg (fun f => mfderiv (collarModel j n) 𝓘(ℝ, (Fin j → ℝ) × (Fin n → ℝ)) f a v)
          e₂
      · rw [mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
        rfl
    have t : x.map (x.collar.toFun (scaleCollar l a)) = coverMap l (f' (C'.toFun a)) := by
      rw [← hC', hp.2.1]
    have c₅ : x.framing.toFun (pr (C'.toFun a))
          (mfderiv (manifoldModel (j + n)) (manifoldModel (j + n)) pr (C'.toFun a)
            (mfderiv (collarModel j n) (manifoldModel (j + n)) C'.toFun a v), w, u) =
        x.framing.toFun (x.collar.toFun (scaleCollar l a))
          (mfderiv (collarModel j n) (manifoldModel (j + n)) x.collar.toFun (scaleCollar l a)
            (mfderiv (collarModel j n) (collarModel j n) (scaleCollar l) a v), w, u) :=
      (hco _ _ (hC' a) _ w u).trans (congrArg (fun z : Fin (j + n) → ℝ =>
        x.framing.toFun (x.collar.toFun (scaleCollar l a)) (z, w, u)) c₃)
    change (A.symm.toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ
        ((Fin ξ.bundle.rank → ℝ) × (Fin x.stab → ℝ)))) (x.framing.toFun (pr (C'.toFun a))
          (mfderiv (manifoldModel (j + n)) (manifoldModel (j + n)) pr (C'.toFun a)
            (mfderiv (collarModel j n) (manifoldModel (j + n)) C'.toFun a v), w, u)) = _
    refine (congrArg (A.symm.toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ
      ((Fin ξ.bundle.rank → ℝ) × (Fin x.stab → ℝ))))
        (c₅.trans (x.framing_collar (scaleCollar l a) ha _ _ _))).trans ?_
    rw [c₄, t]
    refine Prod.ext ?_ rfl
    change A.symm (appendStab j n (L _)) = appendStab j n _
    refine A.injective ?_
    rw [A.apply_symm_apply]
    exact congrArg (fun z => appendStab j n (L z)) ((appendStab j n).symm_apply_apply
      (show (Fin j → ℝ) × (Fin n → ℝ) from
        mfderiv (collarModel j n) 𝓘(ℝ, (Fin j → ℝ) × (Fin n → ℝ)) collarCoord a v)).symm
  let x' : NormalRep (ξ.cover l) :=
    { manifold := N'
      map := f'
      norm_map := fun q hq => by
        have h₁ : pr q ∈ (manifoldModel (j + n)).boundary x.manifold := by
          rw [← hp.1.preimage_boundary (by simp)] at hq
          exact hq
        have h₂ := x.norm_map _ h₁
        rw [hp.2.1] at h₂
        exact h₂
      collar := C'
      stab := x.stab
      framing := framing
      framing_collar := framing_collar }
  refine ⟨x', pr, hp, hC', IsNormalCover.mk pr hp rfl fun q v w u => ?_⟩
  refine ⟨?_, rfl, rfl⟩
  change (x.framing.toFun (pr q) (mfderiv (manifoldModel (j + n)) (manifoldModel (j + n)) pr q v,
      w, u)).1 = A (A.symm (x.framing.toFun (pr q)
        (mfderiv (manifoldModel (j + n)) (manifoldModel (j + n)) pr q v, w, u)).1)
  rw [A.apply_symm_apply]

theorem hemisphere_injOn {v w : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (h : hemisphere v = hemisphere w) : v = w := by
  have hlast := congrArg (fun z : EuclideanSpace ℝ (Fin (k + 1)) => z (Fin.last k)) h
  simp only [hemisphere, PiLp.toLp_apply, Fin.snoc_last] at hlast
  have hπ := Real.pi_pos
  have mem : ∀ u : EuclideanSpace ℝ (Fin k), ‖u‖ ≤ 1 → Real.pi / 2 * ‖u‖ ∈ Icc 0 Real.pi :=
    fun u hu => ⟨mul_nonneg (by linarith) (norm_nonneg _),
      (mul_le_of_le_one_right (by linarith) hu).trans (by linarith)⟩
  have hn : ‖v‖ = ‖w‖ :=
    mul_left_cancel₀ (by linarith : Real.pi / 2 ≠ 0) (Real.injOn_cos (mem v hv) (mem w hw) hlast)
  refine PiLp.ext fun i => ?_
  have hi := congrArg (fun z : EuclideanSpace ℝ (Fin (k + 1)) => z i.castSucc) h
  simp only [hemisphere, PiLp.toLp_apply, Fin.snoc_castSucc, ← hn] at hi
  rcases eq_or_ne ‖v‖ 0 with h0 | h0
  · have hv0 : v = 0 := norm_eq_zero.1 h0
    have hw0 : w = 0 := norm_eq_zero.1 (hn.symm.trans h0)
    rw [hv0, hw0]
  · have hpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) h0.symm
    have hs : 0 < Real.sin (Real.pi / 2 * ‖v‖) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos (by linarith) hpos)
        (lt_of_le_of_lt (mul_le_of_le_one_right (by linarith) hv) (by linarith))
    exact mul_left_cancel₀ (div_pos hs hpos).ne' hi

theorem exists_isNormalCover {k n : ℕ} (l : Fin n → ℕ) (hl : ∀ i, l i ≠ 0)
    (d : LData k n) : ∃ d' : LData k n, IsNormalCover l d'.1 d.1 ∧
      ∀ y y', IsBoundary d y → IsBoundary d' y' → IsStructureCover l y' y := by
  obtain ⟨⟨ξ, x⟩, hx⟩ := d
  obtain ⟨x', pr, hp, _, hcov⟩ := exists_normalCover x l hl
  have hbd : ∀ q, q ∈ (manifoldModel (k + 1 + n)).boundary x'.manifold ↔
      pr q ∈ (manifoldModel (k + 1 + n)).boundary x.manifold := fun q => by
    rw [← hp.1.preimage_boundary (by simp)]
    rfl
  have htop : ∀ q, x'.map q ∈ upperTarget k n ↔ x.map (pr q) ∈ upperTarget k n := fun q => by
    rw [hp.2.1]
    rfl
  have hface : ∀ q, q ∈ upperFace x' ↔ pr q ∈ upperFace x := fun q =>
    and_congr (hbd q) (htop q)
  have hx' : IsUpperEquiv x' := by
    obtain ⟨g, hg⟩ := hx
    set π : C(upperTarget k n, upperTarget k n) :=
      ⟨fun z => ⟨coverMap l z.1, z.2⟩, Continuous.subtype_mk
        ((coverMap l).continuous.comp continuous_subtype_val) _⟩ with hπ
    have hcov : IsCoveringMapOn (coverMap (j := k + 1) l) (upperTarget k n) := fun z _ =>
      isCoveringMap_coverMap l hl z
    have hπc : IsCoveringMap π := hcov.isCoveringMap_restrictPreimage
    obtain ⟨h, hh⟩ := exists_homotopyEquiv_pullback g π hπc
    set P := {q : upperFace x × upperTarget k n // g.toFun q.1 = π q.2} with hP
    have hcomm : ∀ q : upperFace x',
        g.toFun ⟨pr q.1, (hface _).1 q.2⟩ = π ⟨x'.map q.1, q.2.2⟩ := fun q => by
      refine Subtype.ext ?_
      rw [hg]
      change x.map (pr q.1) = coverMap l (x'.map q.1)
      exact hp.2.1 q.1
    set f : upperFace x' → P := fun q =>
      ⟨(⟨pr q.1, (hface _).1 q.2⟩, ⟨x'.map q.1, q.2.2⟩), hcomm q⟩ with hf
    have hfc : Continuous f :=
      Continuous.subtype_mk ((Continuous.subtype_mk (pr.continuous.comp continuous_subtype_val)
        _).prodMk (Continuous.subtype_mk (x'.map.continuous.comp continuous_subtype_val) _)) _
    have hfb : Bijective f := by
      constructor
      · intro q q' h
        have h₁ : pr q.1 = pr q'.1 := congrArg (fun p : P => p.1.1.1) h
        have h₂ : x'.map q.1 = x'.map q'.1 := congrArg (fun p : P => p.1.2.1) h
        exact Subtype.ext ((hp.2.2 (pr q.1) (x'.map q.1) (hp.2.1 q.1)).unique ⟨rfl, rfl⟩
          ⟨h₁.symm, h₂.symm⟩)
      · rintro ⟨⟨a, z⟩, haz⟩
        have h₁ : x.map a.1 = coverMap l z.1 := by
          have h := congrArg Subtype.val haz
          rwa [hg] at h
        obtain ⟨q, hq₁, hq₂⟩ := (hp.2.2 a.1 z.1 h₁).exists
        have hq : q ∈ upperFace x' := by
          rw [hface, hq₁]
          exact a.2
        exact ⟨⟨q, hq⟩, Subtype.ext (Prod.ext (Subtype.ext hq₁) (Subtype.ext hq₂))⟩
    have hcl : IsClosed (upperFace x') := by
      refine ((manifoldModel (k + 1 + n)).isClosed_boundary (M := x'.manifold) (n := ∞)
        (by simp)).inter ?_
      have h : IsClosed (upperTarget k n) := by
        have h₁ : IsClosed (upperHemisphere k) :=
          (isClosed_eq continuous_norm continuous_const).inter
            (isClosed_le continuous_const (PiLp.continuous_apply 2 _ (Fin.last k)))
        exact h₁.preimage (continuous_subtype_val.comp continuous_fst)
      exact h.preimage x'.map.continuous
    have : CompactSpace (upperFace x') := isCompact_iff_compactSpace.1 hcl.isCompact
    set e : upperFace x' ≃ₜ P :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb) hfc with he
    exact ⟨e.toHomotopyEquiv.trans h, fun p => congrArg Subtype.val (hh (e p))⟩
  refine ⟨⟨⟨ξ.cover l, x'⟩, hx'⟩, hcov, fun y y' hy hy' => ?_⟩
  obtain ⟨i, hi, hir, him⟩ := hy
  obtain ⟨i', hi', hir', him'⟩ := hy'
  change y.manifold → x.manifold at i
  change y'.manifold → x'.manifold at i'
  change range i = upperFace x at hir
  change range i' = upperFace x' at hir'
  have him₁ : ∀ a, ((x.map (i a)).1 : EuclideanSpace ℝ (Fin (k + 1))) =
      hemisphere ((y.map a).1 : EuclideanSpace ℝ (Fin k)) ∧ (x.map (i a)).2 = (y.map a).2 := him
  have him₂ : ∀ a, ((x'.map (i' a)).1 : EuclideanSpace ℝ (Fin (k + 1))) =
      hemisphere ((y'.map a).1 : EuclideanSpace ℝ (Fin k)) ∧ (x'.map (i' a)).2 = (y'.map a).2 := him'
  have mem : ∀ q, pr (i' q) ∈ range i := fun q => by
    rw [hir, ← hface, ← hir']
    exact mem_range_self q
  choose p hip using mem
  have hi0 : Manifold.IsSmoothEmbedding (manifoldModel (k + n)) (manifoldModel (k + 1 + n)) ∞ i :=
    hi
  have hi0' : Manifold.IsSmoothEmbedding (manifoldModel (k + n)) (manifoldModel (k + 1 + n)) ∞ i' :=
    hi'
  have hps : ContMDiff (manifoldModel (k + n)) (manifoldModel (k + n)) ∞ p := by
    refine _root_.Novikov.SmoothCobordism.UnitField.contMDiff_of_comp_isSmoothEmbedding hi0 ?_
    have e : i ∘ p = fun q => pr (i' q) := funext hip
    rw [e]
    exact hp.1.contMDiff.comp hi0'.contMDiff
  have disc : ∀ (a : y.manifold) (z : Target k n), y.map a = coverMap l z →
      ∃ q, p q = a ∧ y'.map q = z := by
    intro a z haz
    set w : Target (k + 1) n := (⟨hemisphere (z.1 : EuclideanSpace ℝ (Fin k)), by
      have h₁ : ((x.map (i a)).1 : EuclideanSpace ℝ (Fin (k + 1))) =
          hemisphere (z.1 : EuclideanSpace ℝ (Fin k)) := by
        rw [(him₁ a).1, haz]
        rfl
      rw [← h₁]
      exact (x.map (i a)).1.2⟩, z.2) with hw
    have h₁ : x.map (i a) = coverMap l w := by
      refine Prod.ext (Subtype.ext ?_) ?_
      · rw [(him₁ a).1, haz]
        rfl
      · rw [(him₁ a).2, haz]
        rfl
    obtain ⟨q', hq₁, hq₂⟩ := (hp.2.2 (i a) w h₁).exists
    have hq : q' ∈ range i' := by
      rw [hir', hface, hq₁, ← hir]
      exact mem_range_self a
    obtain ⟨q, hq⟩ := hq
    refine ⟨q, hi0.isEmbedding.injective ?_, Prod.ext (Subtype.ext ?_) ?_⟩
    · rw [hip, hq, hq₁]
    · refine hemisphere_injOn (norm_coe_disc_le _) (norm_coe_disc_le _) ?_
      rw [← (him₂ q).1, hq, hq₂]
    · rw [← (him₂ q).2, hq, hq₂]
  have comm : ∀ q, y.map (p q) = coverMap l (y'.map q) := fun q => by
    have h₁ : x.map (i (p q)) = coverMap l (x'.map (i' q)) := by rw [hip, hp.2.1]
    refine Prod.ext (Subtype.ext ?_) ?_
    · refine hemisphere_injOn (norm_coe_disc_le _) (norm_coe_disc_le _) ?_
      rw [← (him₁ (p q)).1, h₁]
      exact (him₂ q).1
    · rw [← (him₁ (p q)).2, h₁]
      change (fun j => l j • (x'.map (i' q)).2 j) = fun j => l j • (y'.map q).2 j
      rw [(him₂ q).2]
  have inj : ∀ q q', p q = p q' → y'.map q = y'.map q' → q = q' := by
    intro q q' h₁ h₂
    refine hi0'.isEmbedding.injective ((hp.2.2 (pr (i' q)) (x'.map (i' q)) (hp.2.1 _)).unique
      ⟨rfl, rfl⟩ ⟨?_, ?_⟩)
    · rw [← hip q, ← hip q', h₁]
    · refine Prod.ext (Subtype.ext ?_) ?_
      · rw [(him₂ q').1, (him₂ q).1, h₂]
      · rw [(him₂ q').2, (him₂ q).2, h₂]
  refine ⟨p, fun q => ?_, comm, fun a z haz => ?_⟩
  swap
  · obtain ⟨q, hq₁, hq₂⟩ := disc a z haz
    exact ⟨q, ⟨hq₁, hq₂⟩, fun q' hq' => inj q' q (hq'.1.trans hq₁.symm) (hq'.2.trans hq₂.symm)⟩
  have g := hp.1 (i' q)
  set σ := g.localInverse with hσ
  have hbase : pr (i' q) = i (p q) := (hip q).symm
  have hσc : ContinuousAt σ (i (p q)) := by
    rw [← hbase]
    exact g.continuousAt_localInverse
  have hσ0 : σ (i (p q)) = i' q := by
    rw [← hbase]
    exact g.localInverse_left_inv g.localInverse_mem_target
  have hσr : ∀ᶠ b in 𝓝 (p q), pr (σ (i b)) = i b := by
    have h := g.localInverse_eventuallyEq_right
    rw [hbase] at h
    exact hi0.contMDiff.continuous.continuousAt.eventually h
  have hσs : ∀ᶠ b in 𝓝 (p q), ContMDiffAt (manifoldModel (k + n)) (manifoldModel (k + 1 + n)) ∞
      (fun b => σ (i b)) b := by
    have h₁ : ∀ᶠ c in 𝓝 (i (p q)), ContMDiffAt (manifoldModel (k + 1 + n))
        (manifoldModel (k + 1 + n)) ∞ σ c := by
      have h := g.localInverse_open_source.mem_nhds g.localInverse_mem_source
      rw [hbase] at h
      filter_upwards [h] with c hc
      exact (g.localInverse.contMDiffOn c hc).contMDiffAt
        (g.localInverse_open_source.mem_nhds hc)
    filter_upwards [hi0.contMDiff.continuous.continuousAt.eventually h₁] with b hb
    exact hb.comp b hi0.contMDiff.contMDiffAt
  have hmem : ∀ᶠ b in 𝓝 (p q), σ (i b) ∈ range i' := by
    filter_upwards [hσr] with b hb
    rw [hir', hface, hb, ← hir]
    exact mem_range_self b
  obtain ⟨U, hU, hUo, hbU⟩ := _root_.mem_nhds_iff.1 (hσr.and (hσs.and hmem))
  have : Nonempty y'.manifold := ⟨q⟩
  set r : y.manifold → y'.manifold := fun b => invFun i' (σ (i b)) with hr
  have hr1 : ∀ b ∈ U, i' (r b) = σ (i b) := fun b hb => invFun_eq (hU hb).2.2
  have hrs : ContMDiffOn (manifoldModel (k + n)) (manifoldModel (k + n)) ∞ r U := by
    intro b hb
    let V : Opens y.manifold := ⟨U, hUo⟩
    have h : ContMDiff (manifoldModel (k + n)) (manifoldModel (k + n)) ∞
        (fun c : V => r c.1) := by
      refine _root_.Novikov.SmoothCobordism.UnitField.contMDiff_of_comp_isSmoothEmbedding hi0' ?_
      intro c
      have e : (i' ∘ fun c : V => r c.1) = (fun b => σ (i b)) ∘ Subtype.val :=
        funext fun c => hr1 c.1 c.2
      rw [e]
      exact (hU c.2).2.1.comp c contMDiff_subtype_val.contMDiffAt
    exact (contMDiffAt_subtype_iff.1 (h ⟨b, hb⟩)).contMDiffWithinAt
  have hrp : ∀ b ∈ U, p (r b) = b := fun b hb => by
    refine hi0.isEmbedding.injective ?_
    rw [hip, hr1 b hb, (hU hb).1]
  have hq0 : r (p q) = q := by
    refine hi0'.isEmbedding.injective ?_
    rw [hr1 _ hbU, hσ0]
  set W : Set y'.manifold := p ⁻¹' U ∩ (fun w => r (p w)) ⁻¹' {w | True} ∩
    interior {w | r (p w) = w} with hW
  have hev : ∀ᶠ w in 𝓝 q, r (p w) = w := by
    have h₁ : ∀ᶠ w in 𝓝 q, p w ∈ U := hps.continuous.continuousAt.preimage_mem_nhds
      (hUo.mem_nhds hbU)
    have h₂ : ∀ᶠ w in 𝓝 q, σ (i (p w)) = i' w := by
      have h := g.localInverse_eventuallyEq_left
      have hc : ContinuousAt (fun w => i' w) q := hi0'.contMDiff.continuous.continuousAt
      filter_upwards [hc.eventually h] with w hw
      change σ (pr (i' w)) = i' w at hw
      rwa [← hip w] at hw
    filter_upwards [h₁, h₂] with w hw₁ hw₂
    refine hi0'.isEmbedding.injective ?_
    rw [hr1 _ hw₁, hw₂]
  obtain ⟨O, hO, hOo, hqO⟩ := _root_.mem_nhds_iff.1 hev
  let Φ : PartialDiffeomorph (manifoldModel (k + n)) (manifoldModel (k + n)) y'.manifold
      y.manifold ∞ :=
    { toFun := p
      invFun := r
      source := O ∩ p ⁻¹' U
      target := U ∩ r ⁻¹' O
      map_source' := fun w hw => ⟨hw.2, by
        change r (p w) ∈ O
        rw [show r (p w) = w from hO hw.1]
        exact hw.1⟩
      map_target' := fun b hb => ⟨hb.2, by
        change p (r b) ∈ U
        rw [hrp b hb.1]
        exact hb.1⟩
      left_inv' := fun w hw => hO hw.1
      right_inv' := fun b hb => hrp b hb.1
      open_source := hOo.inter (hUo.preimage hps.continuous)
      open_target := hrs.continuousOn.isOpen_inter_preimage hUo hOo
      contMDiffOn_toFun := hps.contMDiffOn
      contMDiffOn_invFun := hrs.mono inter_subset_left }
  exact Φ.isLocalDiffeomorphAt _ _ _ ⟨hqO, hbU⟩

end NormalCover

end Novikov.WallSurgery.Tori
