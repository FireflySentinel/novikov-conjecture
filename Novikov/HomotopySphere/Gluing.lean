module

public import Novikov.HomotopySphere.Collar
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel IsSmoothOpenEmbedding CompactManifold)

variable {n : ℕ}

section Descent

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {U X : Type*} [TopologicalSpace U] [ChartedSpace H U]
  [IsManifold I ∞ U] [TopologicalSpace X]

theorem exists_manifold_of_surjective (π : U → X) (hπ : IsLocalHomeomorph π) (hs : Surjective π)
    (hg : ∀ a b, π a = π b → ∃ g : U → U, ContMDiffAt I I ∞ g a ∧ g a = b ∧
      ∀ᶠ v in 𝓝 a, π (g v) = π v) :
    ∃ (_ : ChartedSpace H X) (_ : IsManifold I ∞ X),
      (∀ a, ContMDiffAt I I ∞ π a) ∧
        ∀ a, ∃ σ : OpenPartialHomeomorph U X, a ∈ σ.source ∧ ⇑σ = π ∧
          ContMDiffOn I I ∞ σ.symm σ.target := by
  choose σ hσa hσ using hπ
  have hπσ : ∀ a, π = σ a := hσ
  set c : U → OpenPartialHomeomorph X H := fun a => (σ a).symm.trans (chartAt H a) with hc
  have hcsource : ∀ a, π a ∈ (c a).source := fun a => by
    have h₁ : π a = σ a a := congrFun (hπσ a) a
    refine ⟨h₁ ▸ (σ a).map_source (hσa a), ?_⟩
    change (σ a).symm (π a) ∈ (chartAt H a).source
    rw [h₁, (σ a).left_inv (hσa a)]
    exact mem_chart_source H a
  choose s hsurj using hs
  let cs : ChartedSpace H X :=
    { atlas := range c
      chartAt := fun x => c (s x)
      mem_chart_source := fun x => by
        have h := hcsource (s x)
        rwa [hsurj] at h
      chart_mem_atlas := fun x => mem_range_self _ }
  have hcont : Continuous π := by
    refine continuous_iff_continuousAt.2 fun a => ?_
    rw [hπσ a]
    exact (σ a).continuousAt (hσa a)
  have hkey : ∀ (a b : U) (z : U), z ∈ (σ a).source → π z ∈ (σ b).target →
      ∃ g : U → U, ContMDiffAt I I ∞ g z ∧ g z = (σ b).symm (π z) ∧
        ∀ᶠ v in 𝓝 z, (σ b).symm (π v) = g v := by
    intro a b z _ hz
    have h₁ : π ((σ b).symm (π z)) = π z := by
      conv_lhs => rw [hπσ b]
      rw [← hπσ b]
      have := (σ b).right_inv hz
      rwa [← hπσ b] at this
    obtain ⟨g, hgs, hgz, hgπ⟩ := hg z _ h₁.symm
    refine ⟨g, hgs, hgz, ?_⟩
    have h₂ : (σ b).symm (π z) ∈ (σ b).source := (σ b).map_target hz
    have h₃ : ∀ᶠ v in 𝓝 z, g v ∈ (σ b).source :=
      hgs.continuousAt.preimage_mem_nhds (by
        rw [hgz]
        exact (σ b).open_source.mem_nhds h₂)
    filter_upwards [hgπ, h₃] with v hv hv'
    rw [← hv]
    conv_lhs => rw [hπσ b]
    exact (σ b).left_inv hv'
  have hcompat : ∀ a b, ContDiffOn ℝ ∞ (I ∘ ((c a).symm.trans (c b)) ∘ I.symm)
      (I.symm ⁻¹' ((c a).symm.trans (c b)).source ∩ range I) := by
    intro a b y hy
    obtain ⟨⟨hy₁, hy₂⟩, hyr⟩ := hy
    set z := (chartAt H a).symm (I.symm y) with hz
    have hy₁' : I.symm y ∈ (chartAt H a).target ∧ z ∈ (σ a).source := by
      have := hy₁
      simp only [hc, OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.trans_target,
        OpenPartialHomeomorph.symm_target, mem_inter_iff, mem_preimage] at this
      exact this
    have hcz : (c a).symm (I.symm y) = π z := (congrFun (hπσ a) z).symm
    have hy₂' : π z ∈ (σ b).target ∧ (σ b).symm (π z) ∈ (chartAt H b).source := by
      have h : π z ∈ (c b).source := hcz ▸ hy₂
      exact ⟨h.1, h.2⟩
    obtain ⟨g, hgs, hgz, hge⟩ := hkey a b z hy₁'.2 hy₂'.1
    have hza : ContMDiffWithinAt 𝓘(ℝ, E) I ∞ ((chartAt H a).extend I).symm (range I) y := by
      have h₁ := contMDiffOn_extend_symm (I := I) (n := ∞)
        (IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) a)
      have h₂ : I '' (chartAt H a).target = I.symm ⁻¹' (chartAt H a).target ∩ range I :=
        I.image_eq _
      have h₃ : y ∈ I '' (chartAt H a).target := h₂ ▸ ⟨hy₁'.1, hyr⟩
      refine (h₁ y h₃).mono_of_mem_nhdsWithin ?_
      rw [h₂, inter_comm]
      exact inter_mem_nhdsWithin _
        (((chartAt H a).open_target.preimage I.continuous_symm).mem_nhds hy₁'.1)
    have hzz : ((chartAt H a).extend I).symm y = z := rfl
    have hgy : ContMDiffWithinAt 𝓘(ℝ, E) I ∞ (g ∘ ((chartAt H a).extend I).symm) (range I) y :=
      (hzz.symm ▸ hgs : ContMDiffAt I I ∞ g (((chartAt H a).extend I).symm y)).comp_contMDiffWithinAt
        y hza
    have hgb : g z ∈ (chartAt H b).source := hgz ▸ hy₂'.2
    have hb : ContMDiffAt I 𝓘(ℝ, E) ∞ ((chartAt H b).extend I) (g z) :=
      contMDiffAt_extChartAt' hgb
    have hcomp := (show ContMDiffAt I 𝓘(ℝ, E) ∞ ((chartAt H b).extend I)
        ((g ∘ ((chartAt H a).extend I).symm) y) from hb).comp_contMDiffWithinAt y hgy
    have h₄ := hcomp.contDiffWithinAt
    refine (h₄.mono inter_subset_right).congr_of_eventuallyEq ?_ ?_
    · have h₅ : ∀ᶠ w in 𝓝 y, (σ b).symm (π ((chartAt H a).symm (I.symm w))) =
          g ((chartAt H a).symm (I.symm w)) := by
        have h₆ : ContinuousAt (fun w => (chartAt H a).symm (I.symm w)) y :=
          ((chartAt H a).continuousAt_symm hy₁'.1).comp I.continuous_symm.continuousAt
        exact h₆.tendsto.eventually hge
      filter_upwards [nhdsWithin_le_nhds h₅] with w hw
      change I (chartAt H b ((σ b).symm (σ a ((chartAt H a).symm (I.symm w))))) =
        I (chartAt H b (g ((chartAt H a).symm (I.symm w))))
      rw [← hπσ a, hw]
    · change I (chartAt H b ((σ b).symm (σ a z))) = I (chartAt H b (g z))
      rw [← hπσ a, hgz]
  have : IsManifold I ∞ X := by
    refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
    obtain ⟨a, rfl⟩ := he
    obtain ⟨b, rfl⟩ := he'
    exact hcompat a b
  have hsmooth : ∀ a, ContMDiffAt I I ∞ π a := fun a => by
    refine contMDiffAt_iff_target.2 ⟨hcont.continuousAt, ?_⟩
    set b := s (π a) with hb
    have hπb : π b = π a := hsurj _
    obtain ⟨g, hgs, hgz, hge⟩ := hkey a b a (hσa a) (by
      rw [← hπb, congrFun (hπσ b) b]
      exact (σ b).map_source (hσa b))
    have hgb : g a ∈ (chartAt H b).source := by
      have h₁ : (σ b).symm (π a) = b := by
        rw [← hπb, congrFun (hπσ b) b]
        exact (σ b).left_inv (hσa b)
      rw [hgz, h₁]
      exact mem_chart_source H b
    have h₂ : ContMDiffAt I 𝓘(ℝ, E) ∞ (((chartAt H b).extend I) ∘ g) a :=
      (contMDiffAt_extChartAt' hgb).comp a hgs
    refine h₂.congr_of_eventuallyEq ?_
    filter_upwards [hge] with v hv
    change I (chartAt H b ((σ b).symm (π v))) = I (chartAt H b (g v))
    rw [hv]
  refine ⟨cs, this, hsmooth, fun a => ⟨σ a, hσa a, (hπσ a).symm, fun x hx => ?_⟩⟩
  set b := s x with hb
  have hπb : π b = x := hsurj x
  have hxb : x ∈ (σ b).target := by
    rw [← hπb, congrFun (hπσ b) b]
    exact (σ b).map_source (hσa b)
  have hbx : (σ b).symm x = b := by
    rw [← hπb, congrFun (hπσ b) b]
    exact (σ b).left_inv (hσa b)
  have hxa : π ((σ a).symm x) = x := by
    rw [congrFun (hπσ a)]
    exact (σ a).right_inv hx
  obtain ⟨g, hgs, hgz, hgπ⟩ := hg b ((σ a).symm x) (by rw [hπb, hxa])
  have hback : ContMDiffAt I I ∞ (σ b).symm x := by
    have h₁ : ContMDiffOn I I ∞ (chartAt H x) (chartAt H x).source :=
      contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)
    have h₂ : x ∈ (chartAt H x).source := mem_chart_source H x
    have h₃ : (chartAt H x) x = chartAt H b b := by
      change chartAt H b ((σ b).symm x) = chartAt H b b
      rw [hbx]
    have h₄ : ContMDiffAt I I ∞ (chartAt H b).symm (chartAt H x x) :=
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas
        (I := I) (n := ∞) b)).contMDiffAt ((chartAt H b).open_target.mem_nhds
          (h₃ ▸ (chartAt H b).map_source (mem_chart_source H b)))
    refine (h₄.comp x (h₁.contMDiffAt ((chartAt H x).open_source.mem_nhds h₂))).congr_of_eventuallyEq
      ?_
    filter_upwards [(chartAt H x).open_source.mem_nhds h₂] with y hy
    change (σ b).symm y = (chartAt H b).symm (chartAt H b ((σ b).symm y))
    exact ((chartAt H b).left_inv hy.2).symm
  have h₅ : ContMDiffAt I I ∞ (g ∘ (σ b).symm) x :=
    (hbx.symm ▸ hgs : ContMDiffAt I I ∞ g ((σ b).symm x)).comp x hback
  refine (h₅.congr_of_eventuallyEq ?_).contMDiffWithinAt
  have h₆ : ∀ᶠ y in 𝓝 x, π (g ((σ b).symm y)) = π ((σ b).symm y) :=
    ((σ b).continuousAt_symm hxb).tendsto.eventually (hbx.symm ▸ hgπ)
  have h₇ : ∀ᶠ y in 𝓝 x, g ((σ b).symm y) ∈ (σ a).source := by
    refine (h₅.continuousAt).preimage_mem_nhds ((σ a).open_source.mem_nhds ?_)
    rw [comp_apply, hbx, hgz]
    exact (σ a).map_target hx
  filter_upwards [h₆, h₇, (σ b).open_target.mem_nhds hxb] with y hy₁ hy₂ hy₃
  have h₈ : π ((σ b).symm y) = y := by
    rw [congrFun (hπσ b)]
    exact (σ b).right_inv hy₃
  change (σ a).symm y = g ((σ b).symm y)
  conv_lhs => rw [← h₈, ← hy₁, congrFun (hπσ a)]
  exact (σ a).left_inv hy₂

end Descent

def Bicollar (_n : ℕ) (M : Type u) : Type u :=
  M × ℝ

namespace Bicollar

variable {M : Type u}

instance [TopologicalSpace M] : TopologicalSpace (Bicollar n M) :=
  inferInstanceAs (TopologicalSpace (M × ℝ))

def expEmbedding (p : (Fin n → ℝ) × ℝ) : ManifoldHalfSpace (n + 1) :=
  ⟨Fin.cons (Real.exp p.2) p.1, fun i hi => by
    obtain rfl : i = 0 := Fin.ext hi
    exact (Real.exp_pos _).le⟩

def expInverse (q : ManifoldHalfSpace (n + 1)) : (Fin n → ℝ) × ℝ :=
  (Fin.tail q.1, Real.log (q.1 0))

theorem isOpen_positive : IsOpen {q : ManifoldHalfSpace (n + 1) | 0 < q.1 0} :=
  isOpen_lt continuous_const ((continuous_apply 0).comp continuous_subtype_val)

def expPartialHomeomorph (n : ℕ) :
    OpenPartialHomeomorph ((Fin n → ℝ) × ℝ) (ManifoldHalfSpace (n + 1)) where
  toFun := expEmbedding
  invFun := expInverse
  source := univ
  target := {q | 0 < q.1 0}
  map_source' := fun p _ => Real.exp_pos p.2
  map_target' := fun _ _ => mem_univ _
  left_inv' := fun p _ => Prod.ext (by rfl) (Real.log_exp p.2)
  right_inv' := fun q hq => by
    refine Subtype.ext (funext fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Real.exp_log hq
    · rfl
  open_source := isOpen_univ
  open_target := isOpen_positive
  continuousOn_toFun := (Continuous.subtype_mk (Continuous.finCons (A := fun _ => ℝ)
    (Real.continuous_exp.comp continuous_snd) continuous_fst) _).continuousOn
  continuousOn_invFun := by
    refine ContinuousOn.prodMk ?_ ?_
    · exact (continuous_pi fun i => (continuous_apply i.succ).comp
        continuous_subtype_val).continuousOn
    · exact ((continuous_apply 0).comp continuous_subtype_val).continuousOn.log fun q hq => hq.ne'

variable [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]

def chart (c : OpenPartialHomeomorph M (Fin n → ℝ)) :
    OpenPartialHomeomorph (Bicollar n M) (ManifoldHalfSpace (n + 1)) :=
  (show OpenPartialHomeomorph (Bicollar n M) ((Fin n → ℝ) × ℝ) from
    c.prod (OpenPartialHomeomorph.refl ℝ)).trans (expPartialHomeomorph n)

instance : ChartedSpace (ManifoldHalfSpace (n + 1)) (Bicollar n M) where
  atlas := chart '' atlas (Fin n → ℝ) M
  chartAt x := chart (chartAt (Fin n → ℝ) x.1)
  mem_chart_source x := ⟨⟨mem_chart_source _ x.1, mem_univ _⟩, mem_univ _⟩
  chart_mem_atlas x := mem_image_of_mem _ (chart_mem_atlas _ x.1)

variable [IsManifold (closedModel n) ∞ M]

theorem contDiffOn_cons_tail {τ : (Fin n → ℝ) → (Fin n → ℝ)} {s : Set (Fin n → ℝ)}
    (hτ : ContDiffOn ℝ ∞ τ s) {T : Set (Fin (n + 1) → ℝ)} (hT : MapsTo Fin.tail T s) :
    ContDiffOn ℝ ∞ (fun v : Fin (n + 1) → ℝ => (Fin.cons (v 0) (τ (Fin.tail v)) :
      Fin (n + 1) → ℝ)) T := by
  have htail : ContDiff ℝ ∞ fun v : Fin (n + 1) → ℝ => Fin.tail v :=
    contDiff_pi.2 fun i => (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (n + 1) => ℝ) i.succ).contDiff
  refine contDiffOn_pi.2 fun j => ?_
  refine Fin.cases ?_ (fun k => ?_) j
  · exact (ContinuousLinearMap.contDiff (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (n + 1) => ℝ) 0)).contDiffOn
  · simpa using contDiffOn_pi.1 (hτ.comp htail.contDiffOn hT) k

instance : IsManifold (manifoldModel (n + 1)) ∞ (Bicollar n M) := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  obtain ⟨a, ha, rfl⟩ := he
  obtain ⟨b, hb, rfl⟩ := he'
  have h := (HasGroupoid.compatible (G := contDiffGroupoid ∞ (closedModel n)) ha hb).1
  change ContDiffOn ℝ ∞ (id ∘ (a.symm.trans b) ∘ id)
    (id ⁻¹' (a.symm.trans b).source ∩ range id) at h
  rw [range_id, inter_univ] at h
  have hdata : ∀ v ∈ (manifoldModel (n + 1)).symm ⁻¹' ((chart a).symm.trans (chart b)).source ∩
      range (manifoldModel (n + 1)), 0 < v 0 ∧ Fin.tail v ∈ (a.symm.trans b).source ∧
        ((manifoldModel (n + 1)).symm v).1 = v := by
    rintro v ⟨hv, hr⟩
    rw [range_manifoldModel] at hr
    have e : ((manifoldModel (n + 1)).symm v).1 = v :=
      (manifoldModel (n + 1)).right_inv (by rwa [range_manifoldModel])
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hv
    have h₁' : 0 < ((manifoldModel (n + 1)).symm v).1 0 := h₁
    rw [e] at h₁'
    refine ⟨h₁', ?_, e⟩
    have h₄ := h₂
    have h₅ := h₃.1.1
    refine ⟨?_, ?_⟩
    · have := h₄.1
      change Fin.tail ((manifoldModel (n + 1)).symm v).1 ∈ a.target at this
      rwa [e] at this
    · change a.symm (Fin.tail ((manifoldModel (n + 1)).symm v).1) ∈ b.source at h₅
      rwa [e] at h₅
  refine (contDiffOn_cons_tail h fun v hv => (hdata v hv).2.1).congr fun v hv => ?_
  obtain ⟨h₀, h₁, h₂⟩ := hdata v hv
  change (Fin.cons (Real.exp (Real.log (((manifoldModel (n + 1)).symm v).1 0)))
    (b (a.symm (Fin.tail ((manifoldModel (n + 1)).symm v).1))) : Fin (n + 1) → ℝ) = _
  rw [h₂, Real.exp_log h₀]
  rfl

theorem contMDiff_toProd :
    ContMDiff (manifoldModel (n + 1)) ((closedModel n).prod 𝓘(ℝ, ℝ)) ∞
      fun x : Bicollar n M => ((x.1, x.2) : M × ℝ) := fun x => by
  set c := chartAt (Fin n → ℝ) x.1 with hc
  have hx : x ∈ (chart (n := n) c).source := ⟨⟨mem_chart_source _ x.1, mem_univ _⟩, mem_univ _⟩
  have hchart : ContMDiffAt (manifoldModel (n + 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞
      (fun y => (chart (n := n) c y).1) x :=
    contMDiffAt_extChartAt (I := manifoldModel (n + 1)) (x := x)
  have hpos : 0 < (chart (n := n) c x).1 0 := Real.exp_pos _
  have htail : ContDiff ℝ ∞ fun v : Fin (n + 1) → ℝ => Fin.tail v :=
    contDiff_pi.2 fun i => (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (n + 1) => ℝ) i.succ).contDiff
  have h₁ : ContMDiffAt (manifoldModel (n + 1)) (closedModel n) ∞
      (fun y => c.symm (Fin.tail (chart (n := n) c y).1)) x := by
    have h₂ : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) (closedModel n) ∞ c.symm
        (Fin.tail (chart (n := n) c x).1) :=
      (contMDiffOn_chart_symm (I := closedModel n) (n := ∞) (x := x.1)).contMDiffAt
        (c.open_target.mem_nhds (mem_chart_target (Fin n → ℝ) x.1))
    exact h₂.comp x (htail.contMDiff.contMDiffAt.comp x hchart)
  have h₃ : ContMDiffAt (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) ∞
      (fun y => Real.log ((chart (n := n) c y).1 0)) x := by
    have h₄ : ContDiffAt ℝ ∞ (fun v : Fin (n + 1) → ℝ => Real.log (v 0))
        (chart (n := n) c x).1 := (ContinuousLinearMap.contDiff (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (n + 1) => ℝ) 0)).contDiffAt.log hpos.ne'
    exact h₄.contMDiffAt.comp x hchart
  refine (h₁.prodMk h₃).congr_of_eventuallyEq ?_
  filter_upwards [(chart (n := n) c).open_source.mem_nhds hx] with y hy
  refine Prod.ext ?_ ?_
  · exact (c.left_inv hy.1.1).symm
  · exact (Real.log_exp y.2).symm

def mk (p : M × ℝ) : Bicollar n M :=
  p

omit [IsManifold (closedModel n) ∞ M] in
theorem contMDiff_mk :
    ContMDiff ((closedModel n).prod 𝓘(ℝ, ℝ)) (manifoldModel (n + 1)) ∞
      (mk (n := n) (M := M)) := fun p => by
  have hcont : Continuous (mk (n := n) (M := M)) := continuous_id
  refine contMDiffAt_iff_target.2 ⟨hcont.continuousAt, ?_⟩
  set c := chartAt (Fin n → ℝ) p.1 with hc
  have h₁ : ContMDiffAt ((closedModel n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Fin n → ℝ) ∞ (fun q => c q.1) p :=
    (contMDiffAt_extChartAt (I := closedModel n) (n := ∞) (x := p.1)).comp p contMDiffAt_fst
  have h₂ : ContMDiffAt ((closedModel n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun q => Real.exp q.2) p :=
    Real.contDiff_exp.contMDiff.contMDiffAt.comp p contMDiffAt_snd
  change ContMDiffAt ((closedModel n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞
    (fun q : M × ℝ => (Fin.cons (Real.exp q.2) (c q.1) : Fin (n + 1) → ℝ)) p
  refine contMDiffAt_pi_module_iff.2 fun j => ?_
  refine Fin.cases ?_ (fun k => ?_) j
  · exact h₂
  · exact contMDiffAt_pi_module_iff.1 h₁ k

end Bicollar

section Side

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
  [IsManifold (closedModel n) ∞ M]
  {W : Type u} [TopologicalSpace W] [ChartedSpace (ManifoldHalfSpace (n + 1)) W]
  [IsManifold (manifoldModel (n + 1)) ∞ W]

def collarTime (t : ℝ) : EuclideanHalfSpace 1 :=
  halfLine (max t 0) (le_max_right _ _)

theorem collarTime_coordinate (t : ℝ) : (collarTime t).1 0 = max t 0 :=
  rfl

theorem collarTime_coordinate_self (s : EuclideanHalfSpace 1) : collarTime (s.1 0) = s := by
  refine Subtype.ext ?_
  change timeCoordinate (max (s.1 0) 0) = s.1
  have h : 0 ≤ s.1 0 := s.2
  rw [max_eq_left h, timeCoordinate_apply_zero]

theorem continuous_collarTime : Continuous collarTime :=
  ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun _ => continuous_id.max continuous_const)).subtype_mk _

theorem contMDiffOn_collarTime : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ collarTime (Ioi 0) := by
  refine contMDiff_halfLine (contMDiff_timeCoordinate.contMDiffOn.congr fun t ht => ?_)
  change timeCoordinate (max t 0) = timeCoordinate t
  rw [max_eq_left (le_of_lt ht)]

omit [IsManifold (closedModel n) ∞ M] [IsManifold (manifoldModel (n + 1)) ∞ W] in
theorem contMDiffAt_collar_side {κ : M × EuclideanHalfSpace 1 → W}
    (hκ : IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) κ)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) {x : M} {t : ℝ} (ht : 0 < σ t) :
    ContMDiffAt ((closedModel n).prod 𝓘(ℝ, ℝ)) (manifoldModel (n + 1)) ∞
      (fun p : M × ℝ => κ (p.1, collarTime (σ p.2))) (x, t) := by
  have h₁ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ collarTime (σ t) :=
    contMDiffOn_collarTime.contMDiffAt (Ioi_mem_nhds ht)
  have h₂ : ContMDiffAt ((closedModel n).prod 𝓘(ℝ, ℝ)) (𝓡∂ 1) ∞
      (fun p : M × ℝ => collarTime (σ p.2)) (x, t) := by
    have h₃ : ContMDiffAt ((closedModel n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun p : M × ℝ => σ p.2) (x, t) := hσ.contMDiff.contMDiffAt.comp (x, t) contMDiffAt_snd
    exact h₁.comp (x, t) h₃
  exact (hκ.isLocalDiffeomorph.contMDiff _).comp (x, t) (contMDiffAt_fst.prodMk h₂)

theorem contMDiffAt_opens {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {N Y : Type*} [TopologicalSpace N]
    [ChartedSpace H N] [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y] {S : Opens Y}
    {f : N → S} {x : N} (h : ContMDiffAt I J ∞ (fun y => (f y : Y)) x) : ContMDiffAt I J ∞ f x :=
  contMDiffAt_iff_target.2
    ⟨IsInducing.subtypeVal.continuousAt_iff.2 h.continuousAt, (contMDiffAt_iff_target.1 h).2⟩

theorem exists_smooth_inverse {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {N Y : Type*} [TopologicalSpace N]
    [ChartedSpace H N] [TopologicalSpace Y] [ChartedSpace H' Y] [Nonempty N] {f : N → Y}
    (hf : IsSmoothOpenEmbedding I J f) :
    ∃ g : Y → N, (∀ a, g (f a) = a) ∧ ∀ a, ContMDiffAt J I ∞ g (f a) := by
  have hinj : Injective f := hf.isOpenEmbedding.injective
  refine ⟨invFun f, leftInverse_invFun hinj, fun a => ?_⟩
  have h := hf.isLocalDiffeomorph a
  refine (h.localInverse.contMDiffOn_toFun.contMDiffAt
    (h.localInverse.open_source.mem_nhds h.localInverse_mem_source)).congr_of_eventuallyEq ?_
  filter_upwards [h.localInverse_eventuallyEq_right] with y hy
  change f (h.localInverse y) = y at hy
  conv_lhs => rw [← hy]
  exact leftInverse_invFun hinj _

theorem exists_collar_transition {X U : Type u} [TopologicalSpace X] [TopologicalSpace U]
    [ChartedSpace (ManifoldHalfSpace (n + 1)) U] [Nonempty M] (π : U → X)
    {κ : M × EuclideanHalfSpace 1 → W}
    (hκ : IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) κ)
    {S : Opens W} (hS : ∀ x t, 0 < t.1 0 → κ (x, t) ∈ S) (s : S → X) (hsinj : Injective s)
    {inS : S → U} {outS : U → S}
    (hinS : ContMDiff (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ inS)
    (houtS : ∀ w, ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ outS (inS w))
    (hlS : ∀ w, outS (inS w) = w) (hrS : ∀ w, ∀ᶠ v in 𝓝 (inS w), inS (outS v) = v)
    (hπS : ∀ w, π (inS w) = s w) {β : M × ℝ → X} {inB : Bicollar n M → U} {outB : U → Bicollar n M}
    (hinB : ContMDiff (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ inB)
    (houtB : ∀ b, ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ outB (inB b))
    (hlB : ∀ b, outB (inB b) = b) (hrB : ∀ b, ∀ᶠ v in 𝓝 (inB b), inB (outB v) = v)
    (hπB : ∀ b, π (inB b) = β (b.1, b.2)) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hσσ : ∀ t, σ (σ t) = t)
    (hβ : ∀ (x : M) (t : ℝ) (ht : 0 < σ t), β (x, t) =
      s ⟨κ (x, collarTime (σ t)), hS _ _ (lt_of_lt_of_le ht (le_max_left _ _))⟩)
    (hcross : ∀ (w : S) (x : M) (t : ℝ), s w = β (x, t) → 0 < σ t)
    {w : S} {x : M} {t : ℝ} (h : s w = β (x, t)) :
    (∃ g : U → U, ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ g (inS w) ∧
        g (inS w) = inB (Bicollar.mk (x, t)) ∧ ∀ᶠ v in 𝓝 (inS w), π (g v) = π v) ∧
      ∃ g : U → U, ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ g
          (inB (Bicollar.mk (x, t))) ∧
        g (inB (Bicollar.mk (x, t))) = inS w ∧
          ∀ᶠ v in 𝓝 (inB (Bicollar.mk (x, t))), π (g v) = π v := by
  classical
  have ht : 0 < σ t := hcross w x t h
  have hw : (w : W) = κ (x, collarTime (σ t)) := by
    have h₁ := hsinj (h.trans (hβ x t ht))
    exact congrArg Subtype.val h₁
  have hsw (w' : S) (p : M × EuclideanHalfSpace 1) (hp : 0 < p.2.1 0) (e : (w' : W) = κ p) :
      s w' = β (p.1, σ (p.2.1 0)) := by
    have h₁ : 0 < σ (σ (p.2.1 0)) := by rwa [hσσ]
    rw [hβ p.1 (σ (p.2.1 0)) h₁]
    refine congrArg s (Subtype.ext ?_)
    change (w' : W) = κ (p.1, collarTime (σ (σ (p.2.1 0))))
    rw [hσσ, collarTime_coordinate_self, e]
  constructor
  · obtain ⟨κi, hκi, hκs⟩ := exists_smooth_inverse hκ
    set q : U → M × EuclideanHalfSpace 1 := fun v => κi (outS v) with hq
    have hqs : ContMDiffAt (manifoldModel (n + 1)) ((closedModel n).prod (𝓡∂ 1)) ∞ q (inS w) := by
      have h₁ : ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞
          (fun v => (outS v : W)) (inS w) :=
        (contMDiff_subtype_val.contMDiffAt).comp (inS w) (houtS w)
      have h₂ : ContMDiffAt (manifoldModel (n + 1)) ((closedModel n).prod (𝓡∂ 1)) ∞ κi
          ((fun v => (outS v : W)) (inS w)) := by
        change ContMDiffAt _ _ ∞ κi (outS (inS w) : W)
        rw [hlS, hw]
        exact hκs _
      exact h₂.comp (inS w) h₁
    have hq0 : q (inS w) = (x, collarTime (σ t)) := by
      change κi (outS (inS w) : W) = _
      rw [hlS, hw, hκi]
    set g : U → U := fun v => inB (Bicollar.mk ((q v).1, σ ((q v).2.1 0))) with hg
    have hpair : ContMDiffAt (manifoldModel (n + 1)) ((closedModel n).prod 𝓘(ℝ, ℝ)) ∞
        (fun v => ((q v).1, σ ((q v).2.1 0))) (inS w) := by
      refine (contMDiffAt_fst.comp (inS w) hqs).prodMk ?_
      have h₁ := contMDiff_halfLineCoordinate.contMDiffAt.comp (inS w)
        (contMDiffAt_snd.comp (inS w) hqs)
      exact hσ.contMDiff.contMDiffAt.comp (inS w) h₁
    refine ⟨g, ?_, ?_, ?_⟩
    · exact hinB.contMDiffAt.comp (inS w) (Bicollar.contMDiff_mk.contMDiffAt.comp (inS w) hpair)
    · change inB (Bicollar.mk ((q (inS w)).1, σ ((q (inS w)).2.1 0))) = _
      rw [hq0]
      change inB (Bicollar.mk (x, σ (max (σ t) 0))) = _
      rw [max_eq_left ht.le, hσσ]
    · have h₁ : ∀ᶠ v in 𝓝 (inS w), 0 < (q v).2.1 0 := by
        have hc : ContinuousAt (fun v => (q v).2.1 0) (inS w) :=
          (contMDiff_halfLineCoordinate.continuous.continuousAt).comp
            (continuous_snd.continuousAt.comp hqs.continuousAt)
        refine hc.tendsto.eventually_const_lt ?_
        rw [hq0]
        exact lt_of_lt_of_le ht (le_max_left _ _)
      have h₂ : ∀ᶠ v in 𝓝 (inS w), (outS v : W) ∈ range κ := by
        have hc : ContinuousAt (fun v => (outS v : W)) (inS w) :=
          continuous_subtype_val.continuousAt.comp (houtS w).continuousAt
        refine hc.preimage_mem_nhds (hκ.isOpenEmbedding.isOpen_range.mem_nhds ?_)
        rw [hlS, hw]
        exact mem_range_self _
      filter_upwards [h₁, h₂, hrS w] with v hv₁ hv₂ hv₃
      have h₃ : κ (q v) = outS v := by
        obtain ⟨p, hp⟩ := hv₂
        change κ (κi (outS v : W)) = _
        rw [← hp, hκi]
      change π (inB _) = π v
      rw [hπB]
      conv_rhs => rw [← hv₃, hπS]
      exact (hsw (outS v) (q v) hv₁ h₃.symm).symm
  · set G : Bicollar n M → S := fun b =>
      if hb : κ (b.1, collarTime (σ b.2)) ∈ S then ⟨_, hb⟩ else w with hG
    set g : U → U := fun v => inS (G (outB v)) with hg
    set b₀ : Bicollar n M := Bicollar.mk (x, t) with hb₀
    have hev : ∀ᶠ b in 𝓝 b₀, 0 < σ b.2 := by
      have hc : Continuous fun b : Bicollar n M => σ b.2 := hσ.continuous.comp continuous_snd
      exact hc.continuousAt.tendsto.eventually_const_lt ht
    have hGev : ∀ᶠ b in 𝓝 b₀, (G b : W) = κ (b.1, collarTime (σ b.2)) := by
      filter_upwards [hev] with b hb
      have hm : κ (b.1, collarTime (σ b.2)) ∈ S :=
        hS _ _ (lt_of_lt_of_le hb (le_max_left _ _))
      exact congrArg Subtype.val (dite_eq_left hm)
    have hG0 : G b₀ = w := Subtype.ext (hGev.self_of_nhds.trans hw.symm)
    have hGs : ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ G b₀ := by
      refine contMDiffAt_opens ?_
      have h₁ : ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞
          (fun b : Bicollar n M => κ (b.1, collarTime (σ b.2))) b₀ := by
        have h₂ := contMDiffAt_collar_side hκ hσ (x := x) (t := t) ht
        have h₃ := Bicollar.contMDiff_toProd (n := n) (M := M) b₀
        exact ContMDiffAt.comp (g := fun p : M × ℝ => κ (p.1, collarTime (σ p.2)))
          (f := fun b : Bicollar n M => ((b.1, b.2) : M × ℝ)) b₀ h₂ h₃
      exact h₁.congr_of_eventuallyEq hGev
    have hb : outB (inB b₀) = b₀ := hlB b₀
    refine ⟨g, ?_, ?_, ?_⟩
    · have h₁ : ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ G
          (outB (inB b₀)) := hb.symm ▸ hGs
      exact hinS.contMDiffAt.comp (inB b₀) (h₁.comp (inB b₀) (houtB b₀))
    · change inS (G (outB (inB b₀))) = inS w
      rw [hb, hG0]
    · have hc : Tendsto outB (𝓝 (inB b₀)) (𝓝 b₀) := by
        have h₁ := (houtB b₀).continuousAt.tendsto
        rwa [hb] at h₁
      filter_upwards [hc.eventually (hev.and hGev), hrB b₀] with v hv₁ hv₂
      change π (inS (G (outB v))) = π v
      rw [hπS]
      conv_rhs => rw [← hv₂, hπB]
      rw [hβ _ _ hv₁.1]
      exact congrArg s (Subtype.ext hv₁.2)

end Side

theorem exists_partialDiffeomorph_of_inverse {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {V Y : Type*}
    [TopologicalSpace V] [ChartedSpace H V] [TopologicalSpace Y] [ChartedSpace H Y] [Nonempty V]
    {f : V → Y} {S : Set V} (hS : IsOpen S) (hinj : InjOn f S) (himage : IsOpen (f '' S))
    (hf : ContMDiffOn I I ∞ f S) (hinv : ∀ a ∈ S, ∃ g : Y → V, ContMDiffAt I I ∞ g (f a) ∧
      ∀ᶠ y in 𝓝 (f a), g y ∈ S ∧ f (g y) = y) :
    ∃ F : PartialDiffeomorph I I V Y ∞, F.source = S ∧ EqOn f F S := by
  refine ⟨{
    toFun := f
    invFun := invFunOn f S
    source := S
    target := f '' S
    map_source' := fun a ha => mem_image_of_mem f ha
    map_target' := fun y hy => invFunOn_mem hy
    left_inv' := fun a ha => hinj.leftInvOn_invFunOn ha
    right_inv' := fun y hy => invFunOn_eq hy
    open_source := hS
    open_target := himage
    contMDiffOn_toFun := hf
    contMDiffOn_invFun := ?_ }, rfl, fun _ _ => rfl⟩
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨g, hg, hge⟩ := hinv a ha
  refine (hg.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hge] with y hy
  have h : y ∈ f '' S := ⟨g y, hy.1, hy.2⟩
  exact hinj (invFunOn_mem h) hy.1 ((invFunOn_eq h).trans hy.2.symm)

theorem exists_glued (M : CompactManifold.{u} (closedModel n)) [Nonempty M]
    (W₁ W₂ : CompactManifold.{u} (manifoldModel (n + 1)))
    (κ₁ : M × EuclideanHalfSpace 1 → W₁) (κ₂ : M × EuclideanHalfSpace 1 → W₂)
    (h₁ : IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) κ₁)
    (h₂ : IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) κ₂) :
    ∃ (W : CompactManifold.{u} (manifoldModel (n + 1))) (j₁ : C(W₁, W)) (j₂ : C(W₂, W)),
      Injective j₁ ∧ Injective j₂ ∧
      (∀ x, j₁ (κ₁ (x, halfLine 0 le_rfl)) = j₂ (κ₂ (x, halfLine 0 le_rfl))) ∧
      range j₁ ∪ range j₂ = univ ∧
      (∀ a b, j₁ a = j₂ b →
        ∃ x, a = κ₁ (x, halfLine 0 le_rfl) ∧ b = κ₂ (x, halfLine 0 le_rfl)) ∧
      (∃ F : PartialDiffeomorph (manifoldModel (n + 1)) (manifoldModel (n + 1)) W₁ W ∞,
        F.source = (range fun x => κ₁ (x, halfLine 0 le_rfl))ᶜ ∧ EqOn j₁ F F.source) ∧
      (∃ F : PartialDiffeomorph (manifoldModel (n + 1)) (manifoldModel (n + 1)) W₂ W ∞,
        F.source = (range fun x => κ₂ (x, halfLine 0 le_rfl))ᶜ ∧ EqOn j₂ F F.source) ∧
      (manifoldModel (n + 1)).boundary W =
        j₁ '' ((manifoldModel (n + 1)).boundary W₁ \ range fun x => κ₁ (x, halfLine 0 le_rfl)) ∪
          j₂ '' ((manifoldModel (n + 1)).boundary W₂ \
            range fun x => κ₂ (x, halfLine 0 le_rfl)) := by
  have : Nonempty (ManifoldHalfSpace (n + 1)) := ⟨⟨0, fun _ _ => le_rfl⟩⟩
  have : T2Space (EuclideanHalfSpace 1) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0})
  set z : EuclideanHalfSpace 1 := halfLine 0 le_rfl with hz
  set i₁ : M → W₁ := fun x => κ₁ (x, z) with hi₁
  set i₂ : M → W₂ := fun x => κ₂ (x, z) with hi₂
  have hz0 : ∀ t : EuclideanHalfSpace 1, t.1 0 = 0 → t = z := fun t ht => by
    refine Subtype.ext ?_
    exact (timeCoordinate_apply_zero t.1).symm.trans (congrArg timeCoordinate ht)
  have hct0 : ∀ t : ℝ, t ≤ 0 → collarTime t = z := fun t ht => by
    refine Subtype.ext ?_
    change timeCoordinate (max t 0) = timeCoordinate 0
    rw [max_eq_right ht]
  have hzc : Continuous fun x : M => ((x, z) : M × EuclideanHalfSpace 1) :=
    continuous_id.prodMk continuous_const
  have hi₁c : Continuous i₁ := h₁.isOpenEmbedding.continuous.comp hzc
  have hi₂c : Continuous i₂ := h₂.isOpenEmbedding.continuous.comp hzc
  have hi₁i : Injective i₁ := fun x y h => (Prod.ext_iff.1 (h₁.isOpenEmbedding.injective h)).1
  have hi₂i : Injective i₂ := fun x y h => (Prod.ext_iff.1 (h₂.isOpenEmbedding.injective h)).1
  set R : W₁ ⊕ W₂ → W₁ ⊕ W₂ → Prop := fun a b => a = b ∨
    (∃ x, a = Sum.inl (i₁ x) ∧ b = Sum.inr (i₂ x)) ∨
      (∃ x, a = Sum.inr (i₂ x) ∧ b = Sum.inl (i₁ x)) with hR
  have hRe : Equivalence R := by
    refine ⟨fun a => Or.inl rfl, fun {a b} h => ?_, fun {a b c} h h' => ?_⟩
    · rcases h with rfl | ⟨x, ha, hb⟩ | ⟨x, ha, hb⟩
      exacts [Or.inl rfl, Or.inr (Or.inr ⟨x, hb, ha⟩), Or.inr (Or.inl ⟨x, hb, ha⟩)]
    · rcases h with rfl | ⟨x, ha, hb⟩ | ⟨x, ha, hb⟩
      · exact h'
      · rcases h' with rfl | ⟨y, hb', hc⟩ | ⟨y, hb', hc⟩
        · exact Or.inr (Or.inl ⟨x, ha, hb⟩)
        · exact absurd (hb.symm.trans hb') Sum.inr_ne_inl
        · have e : x = y := hi₂i (Sum.inr_injective (hb.symm.trans hb'))
          exact Or.inl (by rw [ha, hc, e])
      · rcases h' with rfl | ⟨y, hb', hc⟩ | ⟨y, hb', hc⟩
        · exact Or.inr (Or.inr ⟨x, ha, hb⟩)
        · have e : x = y := hi₁i (Sum.inl_injective (hb.symm.trans hb'))
          exact Or.inl (by rw [ha, hc, e])
        · exact absurd (hb.symm.trans hb') Sum.inl_ne_inr
  let S : Setoid (W₁ ⊕ W₂) := ⟨R, hRe⟩
  set X := Quotient S with hX
  set q : W₁ ⊕ W₂ → X := Quotient.mk S with hq
  have hqc : Continuous q := continuous_quotient_mk'
  have hquot : IsQuotientMap q := isQuotientMap_quotient_mk'
  have hqeq : ∀ a b, q a = q b ↔ R a b := fun a b => Quotient.eq
  have hll : ∀ a b : W₁, q (Sum.inl a) = q (Sum.inl b) → a = b := fun a b h => by
    rcases (hqeq _ _).1 h with h | ⟨x, _, h⟩ | ⟨x, h, _⟩
    exacts [Sum.inl_injective h, absurd h Sum.inl_ne_inr, absurd h Sum.inl_ne_inr]
  have hrr : ∀ a b : W₂, q (Sum.inr a) = q (Sum.inr b) → a = b := fun a b h => by
    rcases (hqeq _ _).1 h with h | ⟨x, h, _⟩ | ⟨x, _, h⟩
    exacts [Sum.inr_injective h, absurd h Sum.inr_ne_inl, absurd h Sum.inr_ne_inl]
  have hlr : ∀ (a : W₁) (b : W₂), q (Sum.inl a) = q (Sum.inr b) → ∃ x, a = i₁ x ∧ b = i₂ x :=
    fun a b h => by
    rcases (hqeq _ _).1 h with h | ⟨x, ha, hb⟩ | ⟨x, ha, _⟩
    · exact absurd h Sum.inl_ne_inr
    · exact ⟨x, Sum.inl_injective ha, Sum.inr_injective hb⟩
    · exact absurd ha Sum.inl_ne_inr
  have hglue : ∀ x, q (Sum.inl (i₁ x)) = q (Sum.inr (i₂ x)) := fun x =>
    (hqeq _ _).2 (Or.inr (Or.inl ⟨x, rfl, rfl⟩))
  have hqclosed : IsClosedMap q := fun C hC => by
    rw [← hquot.isClosed_preimage]
    have e : q ⁻¹' (q '' C) = C ∪ (Sum.inr '' (i₂ '' (i₁ ⁻¹' (Sum.inl ⁻¹' C)))) ∪
        (Sum.inl '' (i₁ '' (i₂ ⁻¹' (Sum.inr ⁻¹' C)))) := by
      ext a
      constructor
      · rintro ⟨b, hb, h⟩
        rcases (hqeq _ _).1 h with rfl | ⟨x, hbx, hax⟩ | ⟨x, hbx, hax⟩
        · exact Or.inl (Or.inl hb)
        · refine Or.inl (Or.inr ⟨i₂ x, ⟨x, ?_, rfl⟩, hax.symm⟩)
          change Sum.inl (i₁ x) ∈ C
          exact hbx ▸ hb
        · refine Or.inr ⟨i₁ x, ⟨x, ?_, rfl⟩, hax.symm⟩
          change Sum.inr (i₂ x) ∈ C
          exact hbx ▸ hb
      · rintro ((h | ⟨_, ⟨x, hx, rfl⟩, rfl⟩) | ⟨_, ⟨x, hx, rfl⟩, rfl⟩)
        · exact mem_image_of_mem q h
        · exact ⟨_, hx, hglue x⟩
        · exact ⟨_, hx, (hglue x).symm⟩
    rw [e]
    have hC₁ : IsClosed (i₁ ⁻¹' (Sum.inl ⁻¹' C)) := (hC.preimage continuous_inl).preimage hi₁c
    have hC₂ : IsClosed (i₂ ⁻¹' (Sum.inr ⁻¹' C)) := (hC.preimage continuous_inr).preimage hi₂c
    exact (hC.union (IsClosedEmbedding.inr.isClosedMap _
      (hC₁.isCompact.image hi₂c).isClosed)).union
        (IsClosedEmbedding.inl.isClosedMap _ (hC₂.isCompact.image hi₁c).isClosed)
  have hqs : Surjective q := Quotient.mk_surjective
  have : T1Space X := ⟨fun x => by
    obtain ⟨a, rfl⟩ := hqs x
    rw [← image_singleton]
    exact hqclosed _ isClosed_singleton⟩
  have : NormalSpace X := by
    refine ⟨fun A B hA hB hAB => ?_⟩
    obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ :=
      NormalSpace.normal (q ⁻¹' A) (q ⁻¹' B) (hA.preimage hqc) (hB.preimage hqc) (hAB.preimage q)
    refine ⟨(q '' Uᶜ)ᶜ, (q '' Vᶜ)ᶜ, (hqclosed _ hU.isClosed_compl).isOpen_compl,
      (hqclosed _ hV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
    · rintro x hx ⟨a, ha, rfl⟩
      exact ha (hAU hx)
    · rintro x hx ⟨a, ha, rfl⟩
      exact ha (hBV hx)
    · refine disjoint_left.2 fun x hxU hxV => ?_
      obtain ⟨a, rfl⟩ := hqs x
      have haU : a ∈ U := by_contra fun h => hxU (mem_image_of_mem q h)
      have haV : a ∈ V := by_contra fun h => hxV (mem_image_of_mem q h)
      exact hUV.le_bot ⟨haU, haV⟩
  set C₁ : Opens W₁ := ⟨(range i₁)ᶜ, (isCompact_range hi₁c).isClosed.isOpen_compl⟩ with hC₁
  set C₂ : Opens W₂ := ⟨(range i₂)ᶜ, (isCompact_range hi₂c).isClosed.isOpen_compl⟩ with hC₂
  set s₁ : C₁ → X := fun w => q (Sum.inl w.1) with hs₁
  set s₂ : C₂ → X := fun w => q (Sum.inr w.1) with hs₂
  set β : M × ℝ → X := fun p => if p.2 ≤ 0 then q (Sum.inl (κ₁ (p.1, collarTime (-p.2))))
    else q (Sum.inr (κ₂ (p.1, collarTime p.2))) with hβ
  have hβneg : ∀ (x : M) (t : ℝ), t ≤ 0 → β (x, t) = q (Sum.inl (κ₁ (x, collarTime (-t)))) :=
    fun x t ht => ite_eq_left ht
  have hβpos : ∀ (x : M) (t : ℝ), 0 ≤ t → β (x, t) = q (Sum.inr (κ₂ (x, collarTime t))) :=
    fun x t ht => by
    rcases ht.lt_or_eq with h | h
    · exact ite_eq_right h.not_ge
    · subst h
      rw [hβneg x 0 le_rfl, neg_zero, hct0 0 le_rfl]
      exact hglue x
  have hβc : Continuous β := by
    have hc : ∀ g : ℝ → ℝ, Continuous g →
        Continuous fun p : M × ℝ => ((p.1, collarTime (g p.2)) : M × EuclideanHalfSpace 1) :=
      fun g hg => continuous_fst.prodMk (continuous_collarTime.comp (hg.comp continuous_snd))
    refine continuous_if_le continuous_snd continuous_const
      (hqc.comp (continuous_inl.comp (h₁.isOpenEmbedding.continuous.comp
        (hc _ continuous_neg)))).continuousOn
      (hqc.comp (continuous_inr.comp (h₂.isOpenEmbedding.continuous.comp
        (hc _ continuous_id)))).continuousOn fun p hp => ?_
    rw [hp, neg_zero, hct0 0 le_rfl]
    exact hglue p.1
  have hc₁ : ∀ (x : M) (t : ℝ), 0 < t → κ₁ (x, collarTime t) ∈ C₁ := by
    rintro x t ht ⟨y, hy⟩
    have h := congrArg (fun p : M × EuclideanHalfSpace 1 => p.2.1 0)
      (h₁.isOpenEmbedding.injective hy)
    change (0 : ℝ) = max t 0 at h
    rw [max_eq_left ht.le] at h
    exact ht.ne h
  have hc₂ : ∀ (x : M) (t : ℝ), 0 < t → κ₂ (x, collarTime t) ∈ C₂ := by
    rintro x t ht ⟨y, hy⟩
    have h := congrArg (fun p : M × EuclideanHalfSpace 1 => p.2.1 0)
      (h₂.isOpenEmbedding.injective hy)
    change (0 : ℝ) = max t 0 at h
    rw [max_eq_left ht.le] at h
    exact ht.ne h
  have hs₁i : Injective s₁ := fun a b h => Subtype.ext (hll _ _ h)
  have hs₂i : Injective s₂ := fun a b h => Subtype.ext (hrr _ _ h)
  have hcross₁ : ∀ (w : C₁) (x : M) (t : ℝ), s₁ w = β (x, t) → 0 < -t := by
    intro w x t h
    by_contra hn
    have ht : 0 ≤ t := by linarith
    rw [hβpos x t ht] at h
    obtain ⟨y, hy, _⟩ := hlr _ _ h
    exact w.2 ⟨y, hy.symm⟩
  have hcross₂ : ∀ (w : C₂) (x : M) (t : ℝ), s₂ w = β (x, t) → 0 < t := by
    intro w x t h
    by_contra hn
    rw [hβneg x t (le_of_not_gt hn)] at h
    obtain ⟨y, _, hy⟩ := hlr _ _ h.symm
    exact w.2 ⟨y, hy.symm⟩
  have hs₁₂ : ∀ (w : C₁) (w' : C₂), s₁ w ≠ s₂ w' := fun w w' h => by
    obtain ⟨y, hy, _⟩ := hlr _ _ h
    exact w.2 ⟨y, hy.symm⟩
  have hβ₁ : ∀ x t x' t', t ≤ 0 → 0 < t' → β (x, t) ≠ β (x', t') := by
    intro x t x' t' ht ht' h
    rw [hβneg x t ht, hβpos x' t' ht'.le] at h
    obtain ⟨y, _, hy⟩ := hlr _ _ h
    exact (hc₂ x' t' ht') ⟨y, hy.symm⟩
  have hβi : Injective β := by
    rintro ⟨x, t⟩ ⟨x', t'⟩ h
    rcases le_or_gt t 0 with ht | ht <;> rcases le_or_gt t' 0 with ht' | ht'
    · rw [hβneg x t ht, hβneg x' t' ht'] at h
      have e := h₁.isOpenEmbedding.injective (hll _ _ h)
      have e₂ := congrArg (fun p : M × EuclideanHalfSpace 1 => p.2.1 0) e
      change max (-t) 0 = max (-t') 0 at e₂
      rw [max_eq_left (by linarith), max_eq_left (by linarith), neg_inj] at e₂
      exact Prod.ext (Prod.ext_iff.1 e).1 e₂
    · exact absurd h (hβ₁ x t x' t' ht ht')
    · exact absurd h.symm (hβ₁ x' t' x t ht' ht)
    · rw [hβpos x t ht.le, hβpos x' t' ht'.le] at h
      have e := h₂.isOpenEmbedding.injective (hrr _ _ h)
      have e₂ := congrArg (fun p : M × EuclideanHalfSpace 1 => p.2.1 0) e
      change max t 0 = max t' 0 at e₂
      rw [max_eq_left ht.le, max_eq_left ht'.le] at e₂
      exact Prod.ext (Prod.ext_iff.1 e).1 e₂
  have hopen : ∀ O : Set X, IsOpen (Sum.inl ⁻¹' (q ⁻¹' O)) →
      IsOpen (Sum.inr ⁻¹' (q ⁻¹' O)) → IsOpen O := fun O ho₁ ho₂ => by
    rw [← hquot.isOpen_preimage, isOpen_sum_iff]
    exact ⟨ho₁, ho₂⟩
  have hs₁o : IsOpenMap s₁ := fun O hO => by
    refine hopen _ ?_ ?_
    · have e : Sum.inl ⁻¹' (q ⁻¹' (s₁ '' O)) = Subtype.val '' O := by
        ext a
        constructor
        · rintro ⟨w, hw, h⟩
          exact ⟨w, hw, hll _ _ h⟩
        · rintro ⟨w, hw, rfl⟩
          exact ⟨w, hw, rfl⟩
      rw [e]
      exact C₁.isOpen.isOpenMap_subtype_val _ hO
    · have e : Sum.inr ⁻¹' (q ⁻¹' (s₁ '' O)) = ∅ := by
        refine eq_empty_of_forall_notMem fun b ⟨w, _, h⟩ => ?_
        obtain ⟨y, hy, _⟩ := hlr _ _ h
        exact w.2 ⟨y, hy.symm⟩
      rw [e]
      exact isOpen_empty
  have hs₂o : IsOpenMap s₂ := fun O hO => by
    refine hopen _ ?_ ?_
    · have e : Sum.inl ⁻¹' (q ⁻¹' (s₂ '' O)) = ∅ := by
        refine eq_empty_of_forall_notMem fun a ⟨w, _, h⟩ => ?_
        obtain ⟨y, _, hy⟩ := hlr _ _ h.symm
        exact w.2 ⟨y, hy.symm⟩
      rw [e]
      exact isOpen_empty
    · have e : Sum.inr ⁻¹' (q ⁻¹' (s₂ '' O)) = Subtype.val '' O := by
        ext a
        constructor
        · rintro ⟨w, hw, h⟩
          exact ⟨w, hw, hrr _ _ h⟩
        · rintro ⟨w, hw, rfl⟩
          exact ⟨w, hw, rfl⟩
      rw [e]
      exact C₂.isOpen.isOpenMap_subtype_val _ hO
  have hβo : IsOpenMap β := fun O hO => by
    refine hopen _ ?_ ?_
    · have e : Sum.inl ⁻¹' (q ⁻¹' (β '' O)) =
          κ₁ '' ((fun p : M × EuclideanHalfSpace 1 => (p.1, -(p.2.1 0))) ⁻¹' O) := by
        ext a
        constructor
        · rintro ⟨⟨x, t⟩, hm, h⟩
          rcases le_or_gt t 0 with ht | ht
          · rw [hβneg x t ht] at h
            refine ⟨(x, collarTime (-t)), ?_, hll _ _ h⟩
            change (x, -(max (-t) 0)) ∈ O
            rwa [max_eq_left (by linarith), neg_neg]
          · rw [hβpos x t ht.le] at h
            obtain ⟨y, _, hy⟩ := hlr _ _ h.symm
            exact absurd ⟨y, hy.symm⟩ (hc₂ x t ht)
        · rintro ⟨p, hp, rfl⟩
          have h0 : 0 ≤ p.2.1 0 := p.2.2
          refine ⟨_, hp, ?_⟩
          rw [hβneg _ _ (neg_nonpos.2 h0), neg_neg, collarTime_coordinate_self]
      rw [e]
      refine h₁.isOpenEmbedding.isOpenMap _ (hO.preimage (continuous_fst.prodMk ?_))
      exact (contMDiff_halfLineCoordinate.continuous.comp continuous_snd).neg
    · have e : Sum.inr ⁻¹' (q ⁻¹' (β '' O)) =
          κ₂ '' ((fun p : M × EuclideanHalfSpace 1 => (p.1, p.2.1 0)) ⁻¹' O) := by
        ext a
        constructor
        · rintro ⟨⟨x, t⟩, hm, h⟩
          rcases le_or_gt 0 t with ht | ht
          · rw [hβpos x t ht] at h
            refine ⟨(x, collarTime t), ?_, hrr _ _ h⟩
            change (x, max t 0) ∈ O
            rwa [max_eq_left ht]
          · rw [hβneg x t ht.le] at h
            obtain ⟨y, hy, _⟩ := hlr _ _ h
            exact absurd ⟨y, hy.symm⟩ (hc₁ x (-t) (neg_pos.2 ht))
        · rintro ⟨p, hp, rfl⟩
          have h0 : 0 ≤ p.2.1 0 := p.2.2
          refine ⟨_, hp, ?_⟩
          rw [hβpos _ _ h0, collarTime_coordinate_self]
      rw [e]
      refine h₂.isOpenEmbedding.isOpenMap _ (hO.preimage (continuous_fst.prodMk ?_))
      exact contMDiff_halfLineCoordinate.continuous.comp continuous_snd
  set U := C₁ ⊕ (C₂ ⊕ Bicollar n M) with hU
  set π : U → X := Sum.elim s₁ (Sum.elim s₂ β) with hπ
  have hs₁c : Continuous s₁ := hqc.comp (continuous_inl.comp continuous_subtype_val)
  have hs₂c : Continuous s₂ := hqc.comp (continuous_inr.comp continuous_subtype_val)
  have hπc : Continuous π := hs₁c.sumElim (hs₂c.sumElim hβc)
  have hπo : IsOpenMap π := isOpenMap_sumElim.2 ⟨hs₁o, isOpenMap_sumElim.2 ⟨hs₂o, hβo⟩⟩
  have hπs : Surjective π := fun x => by
    obtain ⟨a | b, rfl⟩ := hqs x
    · by_cases ha : a ∈ range i₁
      · obtain ⟨y, rfl⟩ := ha
        refine ⟨Sum.inr (Sum.inr (Bicollar.mk (y, 0))), ?_⟩
        change β (y, 0) = _
        rw [hβneg y 0 le_rfl, neg_zero, hct0 0 le_rfl]
      · exact ⟨Sum.inl ⟨a, ha⟩, rfl⟩
    · by_cases hb : b ∈ range i₂
      · obtain ⟨y, rfl⟩ := hb
        refine ⟨Sum.inr (Sum.inr (Bicollar.mk (y, 0))), ?_⟩
        change β (y, 0) = _
        rw [hβpos y 0 le_rfl, hct0 0 le_rfl]
      · exact ⟨Sum.inr (Sum.inl ⟨b, hb⟩), rfl⟩
  have hlocal : IsLocalHomeomorph π := by
    refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun u => ?_
    have key : ∀ V : Set U, IsOpen V → u ∈ V → InjOn π V →
        ∃ V' ∈ 𝓝 u, IsOpenEmbedding (V'.domRestrict π) := fun V hV hu hinj =>
      ⟨V, hV.mem_nhds hu, IsOpenEmbedding.of_continuous_injective_isOpenMap
        (hπc.comp continuous_subtype_val) hinj.injective
        (hπo.comp hV.isOpenMap_subtype_val)⟩
    rcases u with w | w | b
    · refine key (range Sum.inl) isOpen_range_inl (mem_range_self w) ?_
      rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩ h
      exact congrArg Sum.inl (hs₁i h)
    · refine key (range (Sum.inr ∘ Sum.inl))
        (isOpenMap_inr.comp isOpenMap_inl).isOpen_range (mem_range_self w) ?_
      rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩ h
      exact congrArg (Sum.inr ∘ Sum.inl) (hs₂i h)
    · refine key (range (Sum.inr ∘ Sum.inr))
        (isOpenMap_inr.comp isOpenMap_inr).isOpen_range (mem_range_self b) ?_
      rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩ h
      exact congrArg (Sum.inr ∘ Sum.inr) (hβi h)
  have : Nonempty M := inferInstance
  have hne₁ : Nonempty C₁ :=
    ⟨⟨_, hc₁ (Classical.arbitrary M) 1 one_pos⟩⟩
  have hne₂ : Nonempty C₂ :=
    ⟨⟨_, hc₂ (Classical.arbitrary M) 1 one_pos⟩⟩
  set in₁ : C₁ → U := Sum.inl with hin₁
  set in₂ : C₂ → U := Sum.inr ∘ Sum.inl with hin₂
  set inB : Bicollar n M → U := Sum.inr ∘ Sum.inr with hinB
  have hsm₁ : ContMDiff (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ in₁ :=
    ContMDiff.inl
  have hsm₂ : ContMDiff (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ in₂ :=
    ContMDiff.inr.comp ContMDiff.inl
  have hsmB : ContMDiff (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ inB :=
    ContMDiff.inr.comp ContMDiff.inr
  set b₀ : Bicollar n M := Bicollar.mk (Classical.arbitrary M, 0) with hb₀
  set w₁ : C₁ := Classical.arbitrary C₁ with hw₁
  set w₂ : C₂ := Classical.arbitrary C₂ with hw₂
  set out₁ : U → C₁ := Sum.elim id (Sum.elim (fun _ => w₁) fun _ => w₁) with hout₁
  set out₂ : U → C₂ := Sum.elim (fun _ => w₂) (Sum.elim id fun _ => w₂) with hout₂
  set outB : U → Bicollar n M := Sum.elim (fun _ => b₀) (Sum.elim (fun _ => b₀) id) with houtB
  have ho₁ : ContMDiff (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ out₁ :=
    contMDiff_id.sumElim (contMDiff_const.sumElim contMDiff_const)
  have ho₂ : ContMDiff (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ out₂ :=
    contMDiff_const.sumElim (contMDiff_id.sumElim contMDiff_const)
  have hoB : ContMDiff (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ outB :=
    contMDiff_const.sumElim (contMDiff_const.sumElim contMDiff_id)
  have hr₁ : ∀ w : C₁, ∀ᶠ v in 𝓝 (in₁ w), in₁ (out₁ v) = v := fun w => by
    filter_upwards [isOpen_range_inl.mem_nhds (mem_range_self w)] with v ⟨a, ha⟩
    subst ha
    rfl
  have hr₂ : ∀ w : C₂, ∀ᶠ v in 𝓝 (in₂ w), in₂ (out₂ v) = v := fun w => by
    filter_upwards [(isOpenMap_inr.comp isOpenMap_inl).isOpen_range.mem_nhds
      (mem_range_self w)] with v ⟨a, ha⟩
    subst ha
    rfl
  have hrB : ∀ b : Bicollar n M, ∀ᶠ v in 𝓝 (inB b), inB (outB v) = v := fun b => by
    filter_upwards [(isOpenMap_inr.comp isOpenMap_inr).isOpen_range.mem_nhds
      (mem_range_self b)] with v ⟨a, ha⟩
    subst ha
    rfl
  have hT₁ : ∀ (w : C₁) (x : M) (t : ℝ), s₁ w = β (x, t) → _ := fun w x t h =>
    exists_collar_transition (n := n) π h₁ (S := C₁)
      (fun y τ hτ => by
        rw [← collarTime_coordinate_self τ]
        exact hc₁ y _ hτ)
      s₁ hs₁i (inS := in₁) (outS := out₁) hsm₁ (fun w => ho₁.contMDiffAt) (fun _ => rfl) hr₁
      (fun _ => rfl) (β := β) (inB := inB) (outB := outB) hsmB (fun b => hoB.contMDiffAt)
      (fun _ => rfl) hrB (fun _ => rfl) (σ := Neg.neg) contDiff_neg neg_neg
      (fun y τ hτ => hβneg y τ (neg_pos.1 hτ).le) hcross₁ h
  have hT₂ : ∀ (w : C₂) (x : M) (t : ℝ), s₂ w = β (x, t) → _ := fun w x t h =>
    exists_collar_transition (n := n) π h₂ (S := C₂)
      (fun y τ hτ => by
        rw [← collarTime_coordinate_self τ]
        exact hc₂ y _ hτ)
      s₂ hs₂i (inS := in₂) (outS := out₂) hsm₂ (fun w => ho₂.contMDiffAt) (fun _ => rfl) hr₂
      (fun _ => rfl) (β := β) (inB := inB) (outB := outB) hsmB (fun b => hoB.contMDiffAt)
      (fun _ => rfl) hrB (fun _ => rfl) (σ := id) contDiff_id (fun _ => rfl)
      (fun y τ hτ => hβpos y τ (le_of_lt hτ)) hcross₂ h
  have hsame : ∀ u : U, ∃ g : U → U,
      ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ g u ∧ g u = u ∧
        ∀ᶠ v in 𝓝 u, π (g v) = π v := fun u =>
    ⟨id, contMDiffAt_id, rfl, Eventually.of_forall fun _ => rfl⟩
  have htrans : ∀ a b : U, π a = π b → ∃ g : U → U,
      ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ g a ∧ g a = b ∧
        ∀ᶠ v in 𝓝 a, π (g v) = π v := by
    rintro (w | w | ⟨x, t⟩) (w' | w' | ⟨x', t'⟩) h
    · obtain rfl := hs₁i h
      exact hsame _
    · exact absurd h (hs₁₂ w w')
    · exact (hT₁ w x' t' h).1
    · exact absurd h.symm (hs₁₂ w' w)
    · obtain rfl := hs₂i h
      exact hsame _
    · exact (hT₂ w x' t' h).1
    · exact (hT₁ w' x t h.symm).2
    · exact (hT₂ w' x t h.symm).2
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hβi h)
      exact hsame _
  obtain ⟨cs, hX, hπsm, hσ⟩ := exists_manifold_of_surjective (I := manifoldModel (n + 1)) π hlocal
    hπs htrans
  have : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (ManifoldHalfSpace (n + 1)) X
  let W : CompactManifold.{u} (manifoldModel (n + 1)) := { carrier := X }
  set j₁ : C(W₁, X) := ⟨fun a => q (Sum.inl a), hqc.comp continuous_inl⟩ with hj₁
  set j₂ : C(W₂, X) := ⟨fun b => q (Sum.inr b), hqc.comp continuous_inr⟩ with hj₂
  have hF₁ : ∃ F : PartialDiffeomorph (manifoldModel (n + 1)) (manifoldModel (n + 1)) W₁ X ∞,
      F.source = (C₁ : Set W₁) ∧ EqOn j₁ F F.source := by
    have : Nonempty W₁ := ⟨w₁.1⟩
    obtain ⟨F, hF, he⟩ := exists_partialDiffeomorph_of_inverse (I := manifoldModel (n + 1))
      (f := j₁) (S := (C₁ : Set W₁)) C₁.isOpen (fun a _ b _ h => hll a b h)
      (by
        have e : j₁ '' (C₁ : Set W₁) = s₁ '' univ := by
          rw [image_univ]
          exact image_eq_range _ _
        rw [e]
        exact hs₁o _ isOpen_univ)
      (fun a ha => by
        have h : ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞
            (fun w : C₁ => j₁ w) ⟨a, ha⟩ :=
          (hπsm (in₁ ⟨a, ha⟩)).comp _ hsm₁.contMDiffAt
        exact (contMDiffAt_subtype_iff.1 h).contMDiffWithinAt)
      (fun a ha => by
        obtain ⟨σ, hσa, hσπ, hσs⟩ := hσ (in₁ ⟨a, ha⟩)
        have hmem : j₁ a ∈ σ.target := by
          have h := σ.map_source hσa
          rw [hσπ] at h
          exact h
        have hback : σ.symm (j₁ a) = in₁ ⟨a, ha⟩ := by
          have h := σ.left_inv hσa
          rw [hσπ] at h
          exact h
        have hs := hσs.contMDiffAt (σ.open_target.mem_nhds hmem)
        refine ⟨fun y => (out₁ (σ.symm y)).1,
          (contMDiff_subtype_val.contMDiffAt.comp _ ho₁.contMDiffAt).comp _ hs, ?_⟩
        have h₁ : ∀ᶠ y in 𝓝 (j₁ a), σ.symm y ∈ range in₁ := by
          refine (σ.continuousAt_symm hmem).preimage_mem_nhds ?_
          rw [hback]
          exact isOpen_range_inl.mem_nhds (mem_range_self _)
        filter_upwards [h₁, σ.open_target.mem_nhds hmem] with y ⟨v, hv⟩ hy
        have h₂ : s₁ v = y := by
          have h := σ.right_inv hy
          rw [hσπ, ← hv] at h
          exact h
        rw [← hv]
        exact ⟨v.2, h₂⟩)
    exact ⟨F, hF, hF ▸ he⟩
  have hF₂ : ∃ F : PartialDiffeomorph (manifoldModel (n + 1)) (manifoldModel (n + 1)) W₂ X ∞,
      F.source = (C₂ : Set W₂) ∧ EqOn j₂ F F.source := by
    have : Nonempty W₂ := ⟨w₂.1⟩
    obtain ⟨F, hF, he⟩ := exists_partialDiffeomorph_of_inverse (I := manifoldModel (n + 1))
      (f := j₂) (S := (C₂ : Set W₂)) C₂.isOpen (fun a _ b _ h => hrr a b h)
      (by
        have e : j₂ '' (C₂ : Set W₂) = s₂ '' univ := by
          rw [image_univ]
          exact image_eq_range _ _
        rw [e]
        exact hs₂o _ isOpen_univ)
      (fun a ha => by
        have h : ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞
            (fun w : C₂ => j₂ w) ⟨a, ha⟩ :=
          (hπsm (in₂ ⟨a, ha⟩)).comp _ hsm₂.contMDiffAt
        exact (contMDiffAt_subtype_iff.1 h).contMDiffWithinAt)
      (fun a ha => by
        obtain ⟨σ, hσa, hσπ, hσs⟩ := hσ (in₂ ⟨a, ha⟩)
        have hmem : j₂ a ∈ σ.target := by
          have h := σ.map_source hσa
          rw [hσπ] at h
          exact h
        have hback : σ.symm (j₂ a) = in₂ ⟨a, ha⟩ := by
          have h := σ.left_inv hσa
          rw [hσπ] at h
          exact h
        have hs := hσs.contMDiffAt (σ.open_target.mem_nhds hmem)
        refine ⟨fun y => (out₂ (σ.symm y)).1,
          (contMDiff_subtype_val.contMDiffAt.comp _ ho₂.contMDiffAt).comp _ hs, ?_⟩
        have h₁ : ∀ᶠ y in 𝓝 (j₂ a), σ.symm y ∈ range in₂ := by
          refine (σ.continuousAt_symm hmem).preimage_mem_nhds ?_
          rw [hback]
          exact (isOpenMap_inr.comp isOpenMap_inl).isOpen_range.mem_nhds (mem_range_self _)
        filter_upwards [h₁, σ.open_target.mem_nhds hmem] with y ⟨v, hv⟩ hy
        have h₂ : s₂ v = y := by
          have h := σ.right_inv hy
          rw [hσπ, ← hv] at h
          exact h
        rw [← hv]
        exact ⟨v.2, h₂⟩)
    exact ⟨F, hF, hF ▸ he⟩
  have hn0 : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hbd₁ : ∀ a ∈ (C₁ : Set W₁), j₁ a ∈ (manifoldModel (n + 1)).boundary X ↔
      a ∈ (manifoldModel (n + 1)).boundary W₁ := fun a ha => by
    obtain ⟨F, hF, he⟩ := hF₁
    have haF : a ∈ F.source := hF.symm ▸ ha
    have h := (F.isLocalDiffeomorphAt _ _ _ haF).isBoundaryPoint_iff hn0
    rw [he haF]
    exact h.symm
  have hbd₂ : ∀ b ∈ (C₂ : Set W₂), j₂ b ∈ (manifoldModel (n + 1)).boundary X ↔
      b ∈ (manifoldModel (n + 1)).boundary W₂ := fun b hb => by
    obtain ⟨F, hF, he⟩ := hF₂
    have hbF : b ∈ F.source := hF.symm ▸ hb
    have h := (F.isLocalDiffeomorphAt _ _ _ hbF).isBoundaryPoint_iff hn0
    rw [he hbF]
    exact h.symm
  have hint : ∀ x : M, j₁ (i₁ x) ∉ (manifoldModel (n + 1)).boundary X := fun x h => by
    set b : Bicollar n M := Bicollar.mk (x, 0) with hb
    have hbx : π (inB b) = j₁ (i₁ x) := by
      change β (x, 0) = _
      rw [hβneg x 0 le_rfl, neg_zero, hct0 0 le_rfl]
      rfl
    obtain ⟨σ, hσa, hσπ, hσs⟩ := hσ (inB b)
    let F : PartialDiffeomorph (manifoldModel (n + 1)) (manifoldModel (n + 1)) U X ∞ :=
      { toPartialEquiv := σ.toPartialEquiv
        open_source := σ.open_source
        open_target := σ.open_target
        contMDiffOn_toFun := by
          change ContMDiffOn _ _ ∞ σ σ.source
          rw [hσπ]
          exact fun a _ => (hπsm a).contMDiffWithinAt
        contMDiffOn_invFun := hσs }
    have h₁ := (F.isLocalDiffeomorphAt _ _ _ hσa).isBoundaryPoint_iff hn0
    have h₂ : F (inB b) = j₁ (i₁ x) := by
      change σ (inB b) = _
      rw [hσπ, hbx]
    rw [h₂] at h₁
    have h₃ : inB b ∈ (manifoldModel (n + 1)).boundary U := h₁.2 h
    have h₄ : b ∈ (manifoldModel (n + 1)).boundary (Bicollar n M) := by
      rw [ModelWithCorners.boundary_disjointUnion] at h₃
      rcases h₃ with ⟨_, _, e⟩ | ⟨v, hv, e⟩
      · exact absurd e Sum.inl_ne_inr
      obtain rfl := Sum.inr_injective e
      rw [ModelWithCorners.boundary_disjointUnion] at hv
      rcases hv with ⟨_, _, e'⟩ | ⟨v', hv', e'⟩
      · exact absurd e' Sum.inl_ne_inr
      obtain rfl := Sum.inr_injective e'
      exact hv'
    have h₅ := (mem_boundary_iff_coordinate (W := Bicollar n M)
      (c := Bicollar.chart (chartAt (Fin n → ℝ) x)) (mem_image_of_mem _ (chart_mem_atlas _ x))
      (w := b) ⟨⟨mem_chart_source _ x, mem_univ _⟩, mem_univ _⟩).1 h₄
    exact (Real.exp_pos (0 : ℝ)).ne' h₅
  refine ⟨W, j₁, j₂, fun a b h => hll a b h, fun a b h => hrr a b h, hglue, ?_,
    fun a b h => hlr a b h, ?_, ?_, ?_⟩
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨a | b, rfl⟩ := hqs x
    exacts [Or.inl ⟨a, rfl⟩, Or.inr ⟨b, rfl⟩]
  · exact hF₁
  · exact hF₂
  · change (manifoldModel (n + 1)).boundary X =
      j₁ '' ((manifoldModel (n + 1)).boundary W₁ \ range i₁) ∪
        j₂ '' ((manifoldModel (n + 1)).boundary W₂ \ range i₂)
    refine Subset.antisymm (fun x hx => ?_) ?_
    · obtain ⟨a | b, rfl⟩ := hqs x
      · by_cases ha : a ∈ range i₁
        · obtain ⟨y, rfl⟩ := ha
          exact absurd hx (hint y)
        · exact Or.inl ⟨a, ⟨(hbd₁ a ha).1 hx, ha⟩, rfl⟩
      · by_cases hb : b ∈ range i₂
        · obtain ⟨y, rfl⟩ := hb
          have e : q (Sum.inr (i₂ y)) = j₁ (i₁ y) := (hglue y).symm
          exact absurd (e ▸ hx) (hint y)
        · exact Or.inr ⟨b, ⟨(hbd₂ b hb).1 hx, hb⟩, rfl⟩
    · rintro _ (⟨a, ⟨ha, hna⟩, rfl⟩ | ⟨b, ⟨hb, hnb⟩, rfl⟩)
      exacts [(hbd₁ a hna).2 ha, (hbd₂ b hnb).2 hb]

theorem isSmoothEmbedding_comp_of_eqOn_source {M V Y : Type u} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℝ) M] [TopologicalSpace V]
    [ChartedSpace (ManifoldHalfSpace (n + 1)) V] [IsManifold (manifoldModel (n + 1)) ∞ V]
    [TopologicalSpace Y] [ChartedSpace (ManifoldHalfSpace (n + 1)) Y]
    [IsManifold (manifoldModel (n + 1)) ∞ Y] {f : M → V}
    (hf : Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞ f) {j : V → Y}
    (hc : Continuous (j ∘ f)) (hi : Injective (j ∘ f)) [CompactSpace M] [T2Space Y]
    (F : PartialDiffeomorph (manifoldModel (n + 1)) (manifoldModel (n + 1)) V Y ∞)
    (hF : ∀ x, f x ∈ F.source) (he : EqOn j F F.source) :
    Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞ (j ∘ f) := by
  refine ⟨?_, (hc.isClosedEmbedding hi).isEmbedding⟩
  have h := hf.isImmersion
  refine Manifold.IsImmersionOfComplement.isImmersion (F := h.complement) fun x => ?_
  have hx := h.isImmersionOfComplement_complement x
  set e : OpenPartialHomeomorph V Y := F.toOpenPartialHomeomorph with hedef
  set cod := e.symm.trans hx.codChart with hcod
  have hfx : f x ∈ e.source := hF x
  have hej : ∀ y ∈ e.source, e y = j y := fun y hy => (he hy).symm
  have hcodmem : cod ∈ IsManifold.maximalAtlas (manifoldModel (n + 1)) ∞ Y := by
    refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · exact (contMDiffOn_of_mem_maximalAtlas hx.codChart_mem_maximalAtlas).comp
        (F.contMDiffOn_invFun.mono fun y hy => hy.1) fun y hy => hy.2
    · exact F.contMDiffOn_toFun.comp
        ((contMDiffOn_symm_of_mem_maximalAtlas hx.codChart_mem_maximalAtlas).mono
          fun y hy => hy.1) fun y hy => hy.2
  have hsymm : e.symm (j (f x)) = f x := by
    rw [← hej _ hfx]
    exact e.left_inv hfx
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt hc.continuousAt hx.equiv
    hx.domChart cod hx.mem_domChart_source ?_ hx.domChart_mem_maximalAtlas hcodmem ?_
  · refine ⟨?_, ?_⟩
    · change j (f x) ∈ e.target
      rw [← hej _ hfx]
      exact e.map_source hfx
    · change e.symm (j (f x)) ∈ hx.codChart.source
      rw [hsymm]
      exact hx.mem_codChart_source
  · intro w hw
    have h₁ := hx.writtenInCharts hw
    set y := (hx.domChart.extend (closedModel n)).symm w with hy
    have hys : f y ∈ e.source := hF y
    have h₂ : e.symm (j (f y)) = f y := by
      rw [← hej _ hys]
      exact e.left_inv hys
    change manifoldModel (n + 1) (hx.codChart (e.symm (j (f y)))) = _
    rw [h₂]
    exact h₁

theorem isSmoothEmbedding_comp_of_eqOn {M V Y : Type u} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℝ) M] [TopologicalSpace V]
    [ChartedSpace (ManifoldHalfSpace (n + 1)) V] [IsManifold (manifoldModel (n + 1)) ∞ V]
    [TopologicalSpace Y] [ChartedSpace (ManifoldHalfSpace (n + 1)) Y]
    [IsManifold (manifoldModel (n + 1)) ∞ Y] {f : M → V}
    (hf : Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞ f) {j : V → Y}
    (hj : Continuous j) (hji : Injective j) [CompactSpace M] [T2Space Y]
    (F : PartialDiffeomorph (manifoldModel (n + 1)) (manifoldModel (n + 1)) V Y ∞)
    (hF : ∀ x, f x ∈ F.source) (he : EqOn j F F.source) :
    Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞ (j ∘ f) :=
  isSmoothEmbedding_comp_of_eqOn_source hf (hj.comp hf.isEmbedding.continuous)
    (hji.comp hf.isEmbedding.injective) F hF he

end Novikov.HomotopySphere
