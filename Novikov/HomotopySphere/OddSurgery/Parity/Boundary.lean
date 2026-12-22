module

public import Novikov.HomotopySphere.EvenSurgery.FundamentalChain
public import Novikov.LefschetzDuality.Statements
public import Novikov.LefschetzDuality.RelativeDuality
public import Novikov.LefschetzDuality.Orientation
public import Novikov.LefschetzDuality.Connelly
public import Novikov.CollaredFundamentalClass
public import Novikov.SmoothCobordism.MorseExistence.Quadrant

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace OAI.Topology.SingularHomology
open OAI.Topology.SingularHomology.Chains
open Novikov.LefschetzDuality Novikov.SmoothCobordism
open scoped Manifold ContDiff unitInterval NNReal

namespace Novikov.HomotopySphere.OddSurgery.Parity

universe u

section Fundamental

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] {A : Set X} {n : ℕ}

theorem exists_isFundamentalChain_of_simplyConnected [SimplyConnectedSpace X]
    (hX : IsCollaredManifold n A) : ∃ z : Chains ℤ X (n + 1), IsFundamentalChain A n z := by
  obtain ⟨⟨C⟩, hA⟩ := hX.exists_collar
  obtain ⟨_⟩ := hX.interiorCharts
  have := EvenSurgery.small_of_secondCountable X
  let Y := Shrink.{0} X
  let : TopologicalSpace Y := TopologicalSpace.induced (equivShrink X).symm inferInstance
  let g : Y ≃ₜ X := (equivShrink X).symm.toHomeomorphOfIsInducing ⟨rfl⟩
  have : T2Space Y := g.symm.t2Space
  have : CompactSpace Y := g.symm.compactSpace
  have : SimplyConnectedSpace Y := g.toHomotopyEquiv.simplyConnectedSpace
  let B : Set Y := g ⁻¹' A
  have hB : IsClosed B := hA.preimage g.continuous
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB.isCompact
  let α : B ≃ₜ A := g.sets (s := B) (t := A) rfl
  have hα (b : B) : (α b).1 = g b.1 := rfl
  let κ : B × I → Y := fun p => g.symm (C.map (α p.1, p.2))
  have hκ : IsClosedEmbedding κ :=
    g.symm.isClosedEmbedding.comp (C.closedEmbedding.comp
      (α.prodCongr (Homeomorph.refl I)).isClosedEmbedding)
  have hκ0 (b : B) : κ (b, 0) = b := by
    change g.symm (C.map (α b, 0)) = b.1
    rw [C.zero, hα, g.symm_apply_apply]
  have hκopen : IsOpen (κ '' {p | (p.2 : ℝ) < 1}) := by
    have e : κ '' {p | (p.2 : ℝ) < 1} = g.symm '' (C.map '' {p | (p.2 : ℝ) < 1}) := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨_, ⟨(α p.1, p.2), hp, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        refine ⟨(α.symm p.1, p.2), hp, ?_⟩
        change g.symm (C.map (α (α.symm p.1), p.2)) = g.symm (C.map p)
        rw [α.apply_symm_apply]
    rw [e]
    exact g.symm.isOpenMap _ C.open_initial
  let C' : Collar B := ⟨κ, hκ, hκ0, hκopen⟩
  let K : ManifoldCollar (TopCat.of Y) B :=
    { carrier := range κ
      closed_carrier := hκ.isClosed_range
      chart := hκ.isEmbedding.toHomeomorph
      zero_apply := hκ0
      open_initial := hκopen }
  let e : (Bᶜ : Set Y) ≃ₜ (Aᶜ : Set X) := g.sets (by
    rw [preimage_compl])
  let : ChartedSpace (Aᶜ : Set X) (Bᶜ : Set Y) :=
    e.toOpenPartialHomeomorph.singletonChartedSpace rfl
  let : ChartedSpace (Fin (n + 1) → ℝ) (Bᶜ : Set Y) :=
    ChartedSpace.comp (Fin (n + 1) → ℝ) (Aᶜ : Set X) (Bᶜ : Set Y)
  have : SimplyConnectedSpace (Bᶜ : Set Y) := by
    let i : C((Bᶜ : Set Y), Y) := ⟨Subtype.val, continuous_subtype_val⟩
    have hdc : Continuous (C'.deform awayParameter) :=
      C'.continuous_deform awayParameter awayParameter_one
    have h0 (y : Y) : C'.deform awayParameter (0, y) = y := by
      by_cases h : y ∈ range C'.map
      · obtain ⟨q, rfl⟩ := h
        rw [C'.deform_map, awayParameter_zero]
      · exact C'.deform_of_not _ _ h
    let r : C(Y, (Bᶜ : Set Y)) :=
      ⟨fun y => ⟨C'.deform awayParameter (1, y), away_one_not_mem (C := C') y⟩,
        (hdc.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
    let E : ContinuousMap.HomotopyEquiv (Bᶜ : Set Y) Y :=
      { toFun := i
        invFun := r
        left_inv := ContinuousMap.Homotopic.symm
          ⟨{ toFun := fun p => ⟨C'.deform awayParameter (p.1, p.2.1),
                deform_not_mem (C := C') (fun _ _ hs => awayParameter_pos hs) p.1 p.2.2⟩
             continuous_toFun := (hdc.comp (continuous_fst.prodMk
               (continuous_subtype_val.comp continuous_snd))).subtype_mk _
             map_zero_left := fun y => Subtype.ext (h0 y.1)
             map_one_left := fun _ => rfl }⟩
        right_inv := ContinuousMap.Homotopic.symm
          ⟨{ toFun := fun p => C'.deform awayParameter (p.1, p.2)
             continuous_toFun := hdc
             map_zero_left := h0
             map_one_left := fun _ => rfl }⟩ }
    exact E.simplyConnectedSpace
  obtain ⟨o, ho⟩ := exists_isGeneratorSystem (M := (Bᶜ : Set Y)) (d := n + 1)
  obtain ⟨D, -⟩ := K.exists_collaredFundamentalCycle_of_compatible hB n o ho.compatible
    ho.generator
  refine ⟨push ℤ (g : C(Y, X)) (n + 1) D.chain, ?_, fun x hx => ?_⟩
  · have h : Chains.boundary ℤ n D.chain ∈ supportedIn ℤ B n := by
      rw [D.edge_eq]
      exact push_inclusion_mem ℤ B _
    rw [← push_boundary]
    exact push_supportedIn ℤ (g : C(Y, X)) (fun y hy => hy) _ h
  · have hy : g.symm x ∉ B := fun h => hx (by
      change g (g.symm x) ∈ A at h
      rwa [g.apply_symm_apply] at h)
    obtain ⟨e₁, he₁⟩ := D.localOrientation (g.symm x) hy
    have hgen : IsLocalGenerator (n + 1) (g.symm x) D.chain :=
      ⟨(supportedComplex ℤ ({g.symm x}ᶜ : Set Y)).projection_mem_cycles.mpr
        (ManifoldCollar.integralRelativeChainClass_cycle D.chain D.edge D.edge_eq _ hy), e₁, he₁⟩
    have h := EvenSurgery.isLocalGenerator_push_homeomorph g (n + 1) (g.symm x) D.chain hgen
    rwa [g.apply_symm_apply] at h

end Fundamental

section Corner

variable (m : ℕ)

def quadrantHomeomorph :
    ModelProd (ManifoldHalfSpace (m + 1)) (EuclideanHalfSpace 1) ≃ₜ
      ℝ≥0 × (Fin (m + 1) → ℝ) where
  toFun p := (⟨min (p.1.1 0) (p.2.1 0), le_min (p.1.2 0 rfl) p.2.2⟩,
    Fin.cons (p.1.1 0 - p.2.1 0) (Fin.tail p.1.1))
  invFun q := (⟨Fin.cons ((q.1 : ℝ) + max (q.2 0) 0) (Fin.tail q.2), fun i hi => by
      obtain rfl : i = 0 := Fin.ext hi
      exact add_nonneg q.1.2 (le_max_right _ _)⟩,
    HomotopySphere.halfLine ((q.1 : ℝ) + max (-q.2 0) 0)
      (add_nonneg q.1.2 (le_max_right _ _)))
  left_inv p := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext (PiLp.ext fun i => ?_))
    · change Fin.cons (min (p.1.1 0) (p.2.1 0) + max (p.1.1 0 - p.2.1 0) 0)
        (Fin.tail p.1.1) = p.1.1
      have h : min (p.1.1 0) (p.2.1 0) + max (p.1.1 0 - p.2.1 0) 0 = p.1.1 0 := by
        rcases le_total (p.1.1 0) (p.2.1 0) with h | h
        · rw [min_eq_left h, max_eq_right (by linarith), add_zero]
        · rw [min_eq_right h, max_eq_left (by linarith)]
          ring
      rw [h, Fin.cons_self_tail]
    · rw [Fin.fin_one_eq_zero i]
      change min (p.1.1 0) (p.2.1 0) + max (-(p.1.1 0 - p.2.1 0)) 0 = p.2.1 0
      rcases le_total (p.1.1 0) (p.2.1 0) with h | h
      · rw [min_eq_left h, max_eq_left (by linarith)]
        ring
      · rw [min_eq_right h, max_eq_right (by linarith), add_zero]
  right_inv q := by
    have h0 : (0 : ℝ) ≤ q.1 := q.1.2
    have key : min ((q.1 : ℝ) + max (q.2 0) 0) ((q.1 : ℝ) + max (-q.2 0) 0) = q.1 ∧
        ((q.1 : ℝ) + max (q.2 0) 0) - ((q.1 : ℝ) + max (-q.2 0) 0) = q.2 0 := by
      rcases le_total (q.2 0) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith : (0 : ℝ) ≤ -q.2 0), add_zero]
        exact ⟨min_eq_left (by linarith), by ring⟩
      · rw [max_eq_left h, max_eq_right (by linarith : -q.2 0 ≤ 0), add_zero]
        exact ⟨min_eq_right (by linarith), by ring⟩
    refine Prod.ext (NNReal.eq key.1) ?_
    change Fin.cons (((q.1 : ℝ) + max (q.2 0) 0) - ((q.1 : ℝ) + max (-q.2 0) 0))
      (Fin.tail (Fin.cons ((q.1 : ℝ) + max (q.2 0) 0) (Fin.tail q.2) : Fin (m + 1) → ℝ)) = q.2
    rw [key.2, Fin.tail_cons, Fin.cons_self_tail]
  continuous_toFun := by
    have h1 : Continuous fun p : ModelProd (ManifoldHalfSpace (m + 1)) (EuclideanHalfSpace 1) =>
        p.1.1 := continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun p : ModelProd (ManifoldHalfSpace (m + 1)) (EuclideanHalfSpace 1) =>
        p.2.1 0 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp
        (continuous_subtype_val.comp continuous_snd)
    have h3 := (continuous_apply (0 : Fin (m + 1))).comp h1
    exact ((h3.min h2).subtype_mk _).prodMk ((h3.sub h2).finCons
      (continuous_pi fun j => (continuous_apply j.succ).comp h1))
  continuous_invFun := by
    have h1 : Continuous fun q : ℝ≥0 × (Fin (m + 1) → ℝ) => (q.1 : ℝ) :=
      NNReal.continuous_coe.comp continuous_fst
    have h2 : Continuous fun q : ℝ≥0 × (Fin (m + 1) → ℝ) => q.2 0 :=
      (continuous_apply 0).comp continuous_snd
    exact (((h1.add (h2.max continuous_const)).finCons
      (continuous_pi fun j => (continuous_apply j.succ).comp continuous_snd)).subtype_mk _).prodMk
      (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun _ => h1.add (h2.neg.max continuous_const))) _)

def consChart : OpenPartialHomeomorph (ℝ≥0 × (Fin (m + 1) → ℝ)) (Fin (m + 2) → ℝ) where
  toFun q := Fin.cons (q.1 : ℝ) q.2
  invFun w := (Real.toNNReal (w 0), Fin.tail w)
  source := {q | 0 < (q.1 : ℝ)}
  target := {w | 0 < w 0}
  map_source' _ h := h
  map_target' w (h : 0 < w 0) := by
    change 0 < (Real.toNNReal (w 0) : ℝ)
    rwa [Real.coe_toNNReal _ h.le]
  left_inv' q _ := by
    refine Prod.ext ?_ ?_
    · change Real.toNNReal (q.1 : ℝ) = q.1
      exact Real.toNNReal_coe
    · exact Fin.tail_cons (α := fun _ : Fin (m + 2) => ℝ) (q.1 : ℝ) q.2
  right_inv' w (h : 0 < w 0) := by
    change Fin.cons ((Real.toNNReal (w 0) : ℝ)) (Fin.tail w) = w
    rw [Real.coe_toNNReal _ h.le, Fin.cons_self_tail]
  open_source := isOpen_lt continuous_const (NNReal.continuous_coe.comp continuous_fst)
  open_target := isOpen_lt continuous_const (continuous_apply 0)
  continuousOn_toFun := by
    refine (continuous_pi fun i => ?_).continuousOn
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      exact NNReal.continuous_coe.comp continuous_fst
    · simp only [Fin.cons_succ]
      exact (continuous_apply j).comp continuous_snd
  continuousOn_invFun :=
    ((continuous_real_toNNReal.comp (continuous_apply 0)).prodMk
      (continuous_pi fun j => continuous_apply j.succ)).continuousOn

variable {m} (T : CompactManifold.{u} (cobordismModel (m + 1)))

def cornerChart (x : T) : OpenPartialHomeomorph T (ℝ≥0 × (Fin (m + 1) → ℝ)) :=
  (chartAt (ModelProd (ManifoldHalfSpace (m + 1)) (EuclideanHalfSpace 1)) x).trans
    (quadrantHomeomorph m).toOpenPartialHomeomorph

lemma mem_cornerChart_source (x : T) : x ∈ (cornerChart T x).source :=
  ⟨mem_chart_source _ x, mem_univ _⟩

lemma mem_boundary_iff_cornerChart (x y : T) (hy : y ∈ (cornerChart T x).source) :
    y ∈ (cobordismModel (m + 1)).boundary T ↔ (cornerChart T x y).1 = 0 := by
  have hy' : y ∈ (chartAt (ModelProd (ManifoldHalfSpace (m + 1)) (EuclideanHalfSpace 1))
      x).source := hy.1
  refine (MorseExistence.mem_boundary_iff (IsManifold.chart_mem_maximalAtlas x) hy').trans ?_
  set p := chartAt (ModelProd (ManifoldHalfSpace (m + 1)) (EuclideanHalfSpace 1)) x y with hp
  have h1 : (0 : ℝ) ≤ p.1.1 0 := p.1.2 0 rfl
  have h2 : (0 : ℝ) ≤ p.2.1 0 := p.2.2
  have e : (cornerChart T x y).1 = 0 ↔ min (p.1.1 0) (p.2.1 0) = 0 := by
    rw [← NNReal.coe_eq_zero]
    exact Iff.rfl
  rw [e, Fin.exists_fin_two]
  change p.1.1 0 = 0 ∨ p.2.1 0 = 0 ↔ _
  constructor
  · rintro (h | h)
    · rw [h, min_eq_left h2]
    · rw [h, min_eq_right h1]
  · intro h
    rcases le_total (p.1.1 0) (p.2.1 0) with h' | h'
    · exact Or.inl ((min_eq_left h').symm.trans h)
    · exact Or.inr ((min_eq_right h').symm.trans h)

lemma isClosed_boundary_cobordism : IsClosed ((cobordismModel (m + 1)).boundary T) := by
  refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun x hx => ?_)
  refine ⟨(cornerChart T x).source ∩ cornerChart T x ⁻¹' {q | q.1 ≠ 0}, ?_, ?_, ?_⟩
  · exact fun y hy h => hy.2 ((mem_boundary_iff_cornerChart T x y hy.1).1 h)
  · exact (cornerChart T x).isOpen_inter_preimage
      (isOpen_ne_fun continuous_fst continuous_const)
  · exact ⟨mem_cornerChart_source T x, fun h =>
      hx ((mem_boundary_iff_cornerChart T x x (mem_cornerChart_source T x)).2 h)⟩

theorem isCollaredManifold_boundary_cobordism :
    IsCollaredManifold (m + 1) ((cobordismModel (m + 1)).boundary T) := by
  set A := (cobordismModel (m + 1)).boundary T with hAdef
  have hA : IsClosed A := isClosed_boundary_cobordism T
  have hzero (x y : T) (hy : y ∈ (cornerChart T x).source) :
      y ∈ A ↔ (cornerChart T x y).1 = 0 := mem_boundary_iff_cornerChart T x y hy
  have hsymm (x : T) (q : ℝ≥0 × (Fin (m + 1) → ℝ)) (hq : q ∈ (cornerChart T x).target) :
      (cornerChart T x).symm q ∈ A ↔ q.1 = 0 := by
    rw [hzero x _ ((cornerChart T x).map_target hq), (cornerChart T x).right_inv hq]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨C, -⟩ : ∃ C : Collar A, range C.map ⊆ univ := by
      refine exists_collar_of_locally hA univ fun a => ?_
      set ψ := cornerChart T a.1 with hψ
      have hsrc : a.1 ∈ ψ.source := mem_cornerChart_source T a.1
      set p := (ψ a.1).2 with hp
      have ha0 : ψ a.1 = (0, p) := Prod.ext ((hzero a.1 a.1 hsrc).1 a.2) rfl
      have hmem : ((0 : ℝ≥0), p) ∈ ψ.target := ha0 ▸ ψ.map_source hsrc
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ψ.open_target _ hmem
      obtain ⟨r, hr0, hrε⟩ : ∃ r : ℝ≥0, 0 < r ∧ (r : ℝ) < ε := by
        refine ⟨⟨ε / 2, by positivity⟩, ?_, ?_⟩
        · exact NNReal.coe_pos.1 (half_pos hε)
        · exact half_lt_self hε
      have htar (s : ℝ≥0) (v : Fin (m + 1) → ℝ) (hs : s ≤ r) (hv : v ∈ closedBall p r) :
          (s, v) ∈ ψ.target := by
        refine hball (mem_ball.2 ?_)
        rw [Prod.dist_eq]
        refine max_lt ?_ ((mem_closedBall.1 hv).trans_lt hrε)
        rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero]
        rw [abs_of_nonneg (NNReal.coe_nonneg s)]
        exact (NNReal.coe_le_coe.2 hs).trans_lt hrε
      have hA0 (v : Fin (m + 1) → ℝ) (hv : v ∈ closedBall p r) : ψ.symm (0, v) ∈ A :=
        (hsymm a.1 _ (htar 0 v zero_le hv)).2 rfl
      set K : Set A := {y | y.1 ∈ ψ.source ∧ (ψ y.1).2 ∈ closedBall p r} with hK
      set U : Set A := {y | y.1 ∈ ψ.source ∧ (ψ y.1).2 ∈ ball p r} with hU
      have hback (y : A) (hy : y.1 ∈ ψ.source) : ψ.symm (0, (ψ y.1).2) = y.1 := by
        rw [show ((0 : ℝ≥0), (ψ y.1).2) = ψ y.1 from
          Prod.ext ((hzero a.1 y.1 hy).1 y.2).symm rfl, ψ.left_inv hy]
      have hKc : IsCompact K := by
        let f : closedBall p (r : ℝ) → A := fun v => ⟨ψ.symm (0, v.1), hA0 v.1 v.2⟩
        have hf : Continuous f := by
          refine Continuous.subtype_mk ?_ _
          exact ψ.continuousOn_symm.comp_continuous
            (continuous_const.prodMk continuous_subtype_val) fun v => htar 0 v.1 zero_le v.2
        have : CompactSpace (closedBall p (r : ℝ)) :=
          isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
        have e : K = range f := by
          ext y
          constructor
          · rintro ⟨hy, hv⟩
            exact ⟨⟨_, hv⟩, Subtype.ext (hback y hy)⟩
          · rintro ⟨v, rfl⟩
            have ht := htar 0 v.1 zero_le v.2
            refine ⟨ψ.map_target ht, ?_⟩
            change (ψ (ψ.symm (0, v.1))).2 ∈ _
            rw [ψ.right_inv ht]
            exact v.2
        rw [e]
        exact isCompact_range hf
      have hUo : IsOpen U := by
        have : IsOpen (ψ.source ∩ ψ ⁻¹' {q | q.2 ∈ ball p (r : ℝ)}) :=
          ψ.isOpen_inter_preimage (isOpen_ball.preimage continuous_snd)
        exact this.preimage continuous_subtype_val
      have hscale (t : I) : (t : ℝ).toNNReal * r ≤ r :=
        mul_le_of_le_one_left zero_le (Real.toNNReal_le_one.2 t.2.2)
      have htar' (z : K × I) : ((z.2 : ℝ).toNNReal * r, (ψ z.1.1.1).2) ∈ ψ.target :=
        htar _ _ (hscale z.2) z.1.2.2
      have hcont : Continuous fun z : K × I =>
          ψ.symm ((z.2 : ℝ).toNNReal * r, (ψ z.1.1.1).2) := by
        refine ψ.continuousOn_symm.comp_continuous ?_ htar'
        refine Continuous.prodMk ((continuous_real_toNNReal.comp
          (continuous_subtype_val.comp continuous_snd)).mul continuous_const) ?_
        refine continuous_snd.comp (ψ.continuousOn.comp_continuous
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))
          fun z => z.1.2.1)
      refine ⟨U, K, hUo, ⟨hsrc, mem_ball_self (NNReal.coe_pos.2 hr0)⟩,
        fun y hy => ⟨hy.1, ball_subset_closedBall hy.2⟩, hKc, ⟨_, hcont⟩, ?_, ?_, ?_, ?_,
        subset_univ _⟩
      · rintro ⟨z, t⟩ ⟨w, s⟩ h
        have h' := congrArg ψ h
        change ψ (ψ.symm _) = ψ (ψ.symm _) at h'
        rw [ψ.right_inv (htar' (z, t)), ψ.right_inv (htar' (w, s))] at h'
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
        have hts : t = s := by
          have := congrArg NNReal.toReal (mul_right_cancel₀ hr0.ne' h1)
          rw [Real.coe_toNNReal _ t.2.1, Real.coe_toNNReal _ s.2.1] at this
          exact Subtype.ext this
        have hzw : z = w := by
          refine Subtype.ext (Subtype.ext ?_)
          rw [← hback z.1 z.2.1, ← hback w.1 w.2.1]
          exact congrArg (fun v => ψ.symm (0, v)) h2
        exact Prod.ext hzw hts
      · intro z
        change ψ.symm ((((0 : I) : ℝ)).toNNReal * r, (ψ z.1.1).2) = z.1.1
        rw [Set.Icc.coe_zero, Real.toNNReal_zero, zero_mul]
        exact hback z.1 z.2.1
      · intro z
        change ψ.symm _ ∈ A ↔ _
        rw [hsymm a.1 _ (htar' z), mul_eq_zero, or_iff_left hr0.ne', Real.toNNReal_eq_zero]
        exact ⟨fun h => Subtype.ext (le_antisymm h z.2.2.1), fun h => by rw [h]; exact le_rfl⟩
      · have e : (⟨_, hcont⟩ : C(K × I, T)) '' {z | z.1.1 ∈ U ∧ (z.2 : ℝ) < 1} =
            ψ.source ∩ ψ ⁻¹' {q | q.1 < r ∧ q.2 ∈ ball p (r : ℝ)} := by
          ext y
          constructor
          · rintro ⟨z, ⟨hz, h1⟩, rfl⟩
            refine ⟨ψ.map_target (htar' z), ?_⟩
            change ψ (ψ.symm ((z.2 : ℝ).toNNReal * r, (ψ z.1.1.1).2)) ∈
              {q : ℝ≥0 × (Fin (m + 1) → ℝ) | q.1 < r ∧ q.2 ∈ ball p (r : ℝ)}
            rw [ψ.right_inv (htar' z)]
            refine ⟨?_, hz.2⟩
            exact mul_lt_of_lt_one_left hr0 (Real.toNNReal_lt_one.2 h1)
          · rintro ⟨hy, h1, h2⟩
            have h2' := ball_subset_closedBall h2
            have h0 := htar 0 _ zero_le h2'
            have hyK : ψ.symm (0, (ψ y).2) ∈ ψ.source ∧
                (ψ (ψ.symm (0, (ψ y).2))).2 ∈ closedBall p (r : ℝ) := by
              refine ⟨ψ.map_target h0, ?_⟩
              rw [ψ.right_inv h0]
              exact h2'
            have h3 : (((ψ y).1 : ℝ) / r) < 1 :=
              (div_lt_one (NNReal.coe_pos.2 hr0)).2 (NNReal.coe_lt_coe.2 h1)
            refine ⟨(⟨⟨_, hA0 _ h2'⟩, hyK⟩, ⟨((ψ y).1 : ℝ) / r, by positivity, h3.le⟩),
              ⟨⟨ψ.map_target h0, ?_⟩, h3⟩, ?_⟩
            · change (ψ (ψ.symm (0, (ψ y).2))).2 ∈ _
              rw [ψ.right_inv h0]
              exact h2
            · change ψ.symm ((((ψ y).1 : ℝ) / r).toNNReal * r,
                (ψ (ψ.symm (0, (ψ y).2))).2) = y
              rw [ψ.right_inv h0, ← NNReal.coe_div, Real.toNNReal_coe,
                div_mul_cancel₀ _ hr0.ne']
              exact ψ.left_inv hy
        rw [e]
        exact ψ.isOpen_inter_preimage
          ((isOpen_lt continuous_fst continuous_const).inter
            (isOpen_ball.preimage continuous_snd))
    exact ⟨C.map, C.closedEmbedding, C.zero, C.open_initial⟩
  · let U : Opens T := ⟨Aᶜ, hA.isOpen_compl⟩
    let ch (y : U) : OpenPartialHomeomorph U (Fin (m + 2) → ℝ) :=
      ((U.openPartialHomeomorphSubtypeCoe ⟨y⟩).trans (cornerChart T y.1)).trans (consChart m)
    have hmem (y : U) : y ∈ (ch y).source := by
      refine ⟨⟨mem_univ _, mem_cornerChart_source T y.1⟩, ?_⟩
      change 0 < ((cornerChart T y.1 y.1).1 : ℝ)
      refine NNReal.coe_pos.2 (pos_iff_ne_zero.2 fun h => y.2 ?_)
      exact (hzero y.1 y.1 (mem_cornerChart_source T y.1)).2 h
    exact ⟨{ atlas := range ch, chartAt := ch, mem_chart_source := hmem,
             chart_mem_atlas := fun y => mem_range_self y }⟩
  · have htar (a : A) (v : Fin (m + 1) → ℝ) (hv : (0, v) ∈ (cornerChart T a.1).target) :
        (cornerChart T a.1).symm (0, v) ∈ A := (hsymm a.1 _ hv).2 rfl
    have hback (a y : A) (hy : y.1 ∈ (cornerChart T a.1).source) :
        ((0 : ℝ≥0), (cornerChart T a.1 y.1).2) = cornerChart T a.1 y.1 :=
      Prod.ext ((hzero a.1 y.1 hy).1 y.2).symm rfl
    classical
    let ch (a : A) : OpenPartialHomeomorph A (Fin (m + 1) → ℝ) :=
      { toFun := fun y => (cornerChart T a.1 y.1).2
        invFun := fun v => if h : (0, v) ∈ (cornerChart T a.1).target then
          ⟨(cornerChart T a.1).symm (0, v), htar a v h⟩ else a
        source := {y | y.1 ∈ (cornerChart T a.1).source}
        target := {v | (0, v) ∈ (cornerChart T a.1).target}
        map_source' := fun y hy => by
          change (0, (cornerChart T a.1 y.1).2) ∈ (cornerChart T a.1).target
          rw [hback a y hy]
          exact (cornerChart T a.1).map_source hy
        map_target' := fun v hv => by
          change _ ∈ (cornerChart T a.1).source
          rw [dite_eq_left (show (0, v) ∈ (cornerChart T a.1).target from hv)]
          exact (cornerChart T a.1).map_target hv
        left_inv' := fun y hy => by
          have h : (0, (cornerChart T a.1 y.1).2) ∈ (cornerChart T a.1).target := by
            rw [hback a y hy]
            exact (cornerChart T a.1).map_source hy
          rw [dite_eq_left h]
          refine Subtype.ext ?_
          change (cornerChart T a.1).symm (0, (cornerChart T a.1 y.1).2) = y.1
          rw [hback a y hy]
          exact (cornerChart T a.1).left_inv hy
        right_inv' := fun v hv => by
          rw [dite_eq_left (show (0, v) ∈ (cornerChart T a.1).target from hv)]
          change (cornerChart T a.1 ((cornerChart T a.1).symm (0, v))).2 = v
          rw [(cornerChart T a.1).right_inv hv]
        open_source := (cornerChart T a.1).open_source.preimage continuous_subtype_val
        open_target := (cornerChart T a.1).open_target.preimage
          (continuous_const.prodMk continuous_id)
        continuousOn_toFun := continuous_snd.comp_continuousOn
          ((cornerChart T a.1).continuousOn.comp continuous_subtype_val.continuousOn
            fun _ h => h)
        continuousOn_invFun := by
          rw [continuousOn_iff_continuous_domRestrict]
          have h : Continuous fun v : {v | (0, v) ∈ (cornerChart T a.1).target} =>
              (⟨(cornerChart T a.1).symm (0, v.1), htar a v.1 v.2⟩ : A) :=
            ((cornerChart T a.1).continuousOn_symm.comp_continuous
              (continuous_const.prodMk continuous_subtype_val) fun v => v.2).subtype_mk _
          refine h.congr fun v => ?_
          change _ = (if h : (0, v.1) ∈ (cornerChart T a.1).target then
            (⟨(cornerChart T a.1).symm (0, v.1), htar a v.1 h⟩ : A) else a)
          rw [dite_eq_left (show (0, v.1) ∈ (cornerChart T a.1).target from v.2)] }
    exact ⟨{ atlas := range ch, chartAt := ch,
             mem_chart_source := fun a => mem_cornerChart_source T a.1,
             chart_mem_atlas := fun a => mem_range_self a }⟩

end Corner

end Novikov.HomotopySphere.OddSurgery.Parity
