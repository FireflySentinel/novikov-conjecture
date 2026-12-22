module

public import Novikov.SmoothCobordism.Basic
public import Novikov.LefschetzDuality.Connelly
public import Novikov.LefschetzDuality.Statements
public import Novikov.CollaredFundamentalClass
public import Novikov.HomotopySphere.EvenSurgery.Closing.Orientation
public import Novikov.HomotopySphere.EvenSurgery.Closing.Compare
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Module
open scoped Manifold ContDiff unitInterval

namespace Novikov.HomotopySphere.EvenSurgery.Closing

open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open SmoothCobordism (closedModel cobordismModel CompactManifold)
open SmoothCobordism.Slide (ManifoldInterior)
open LefschetzDuality (Cochain coboundary capAt intCast compactCocycles compactClass
  IsFundamentalChain IsCollaredManifold IsLocalGenerator intCast_boundary)
open WallSurgery.Normal (ProjectionBundle StableFraming)

variable {n : ℕ}

abbrev Quadrant (n : ℕ) := {p : (Fin n → ℝ) × ℝ × ℝ // 0 ≤ p.2.1 ∧ 0 ≤ p.2.2}

def cornerCoordinates (n : ℕ) :
    ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1) ≃ₜ Quadrant n where
  toFun p := ⟨(Fin.tail p.1.1, p.1.1 0, p.2.1 0), p.1.2 0 rfl, p.2.2⟩
  invFun q := (⟨Fin.cons q.1.2.1 q.1.1, fun i hi => by
      obtain rfl : i = 0 := Fin.ext hi
      rw [Fin.cons_zero]
      exact q.2.1⟩,
    ⟨WithLp.toLp 2 fun _ => q.1.2.2, q.2.2⟩)
  left_inv p := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact Fin.cons_self_tail _
    · refine PiLp.ext fun i => ?_
      rw [Subsingleton.elim i 0]
  right_inv q := by
    refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ rfl))
    · exact Fin.tail_cons (α := fun _ => ℝ) q.1.2.1 q.1.1
    · exact Fin.cons_zero (α := fun _ => ℝ) q.1.2.1 q.1.1
  continuous_toFun := by
    have h₁ : Continuous fun p : ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1) =>
        p.1.1 := continuous_subtype_val.comp continuous_fst
    have h₂ : Continuous fun p : ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1) =>
        p.2.1 0 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp
        (continuous_subtype_val.comp continuous_snd)
    exact ((continuous_pi fun i : Fin n => (continuous_apply i.succ).comp h₁).prodMk
      (((continuous_apply 0).comp h₁).prodMk h₂)).subtype_mk _
  continuous_invFun := by
    have v : Continuous fun q : Quadrant n => q.1 := continuous_subtype_val
    refine (Continuous.subtype_mk ?_ _).prodMk (Continuous.subtype_mk ?_ _)
    · exact (continuous_fst.comp (continuous_snd.comp v)).finCons (continuous_fst.comp v)
    · exact (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun _ => continuous_snd.comp (continuous_snd.comp v))

section

variable {W : Type*} [TopologicalSpace W]
  [ChartedSpace (ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1)) W]
  [IsManifold (cobordismModel (n + 1)) ∞ W]

def cornerChart (p : W) : OpenPartialHomeomorph W (Quadrant n) :=
  (chartAt (ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1)) p).transHomeomorph
    (cornerCoordinates n)

omit [IsManifold (cobordismModel (n + 1)) ∞ W] in
theorem mem_cornerChart_source (p : W) : p ∈ (cornerChart (n := n) p).source :=
  mem_chart_source (ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1)) p

omit [IsManifold (cobordismModel (n + 1)) ∞ W] in
theorem cornerChart_apply (p q : W) :
    (cornerChart (n := n) p q).1 =
      (Fin.tail (chartAt (ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1)) p q).1.1,
        (chartAt (ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1)) p q).1.1 0,
        (chartAt (ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1)) p q).2.1 0) :=
  rfl

theorem interior_range_cobordismModel :
    interior (range (cobordismModel (n + 1))) =
      {z : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) | 0 < z.1 0 ∧ 0 < z.2 0} := by
  have h : range (cobordismModel (n + 1)) =
      {v : Fin (n + 1) → ℝ | 0 ≤ v 0} ×ˢ {w : EuclideanSpace ℝ (Fin 1) | 0 ≤ w 0} := by
    have a : range (manifoldModel (n + 1)) = {v : Fin (n + 1) → ℝ | 0 ≤ v 0} := by
      ext v
      constructor
      · rintro ⟨x, rfl⟩
        exact x.2 0 rfl
      · intro hv
        refine ⟨⟨v, fun i hi => ?_⟩, rfl⟩
        obtain rfl : i = 0 := Fin.ext hi
        exact hv
    have b : range (𝓡∂ 1) = {w : EuclideanSpace ℝ (Fin 1) | 0 ≤ w 0} :=
      range_modelWithCornersEuclideanHalfSpace 1
    rw [← a, ← b]
    change range (Prod.map (manifoldModel (n + 1)) (𝓡∂ 1)) = _
    exact range_prodMap
  rw [h, interior_prod_eq]
  have c : interior {v : Fin (n + 1) → ℝ | 0 ≤ v 0} = {v | 0 < v 0} := by
    have e := (isOpenMap_eval (X := fun _ : Fin (n + 1) => ℝ) 0).preimage_interior_eq_interior_preimage
      (continuous_apply 0) (Ici (0 : ℝ))
    rw [interior_Ici] at e
    exact e.symm
  have d : interior {w : EuclideanSpace ℝ (Fin 1) | 0 ≤ w 0} = {w | 0 < w 0} :=
    interior_halfSpace 2 0 0
  rw [c, d]
  rfl

theorem mem_boundary_iff_min {p q : W} (h : q ∈ (cornerChart (n := n) p).source) :
    q ∈ (cobordismModel (n + 1)).boundary W ↔
      min (cornerChart (n := n) p q).1.2.1 (cornerChart (n := n) p q).1.2.2 = 0 := by
  set e := chartAt (ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1)) p with he
  have hq : q ∈ e.source := h
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have key : q ∈ (cobordismModel (n + 1)).interior W ↔
      0 < (e q).1.1 0 ∧ 0 < (e q).2.1 0 := by
    refine (((cobordismModel (n + 1)).isInteriorPoint_iff_of_mem_atlas h1
      (chart_mem_atlas _ p) hq).trans ?_)
    have : interior (e.extend (cobordismModel (n + 1))).target =
        (e.extend (cobordismModel (n + 1))).target ∩
          interior (range (cobordismModel (n + 1))) := by
      rw [OpenPartialHomeomorph.extend_target]
      have o : IsOpen ((cobordismModel (n + 1)).symm ⁻¹' e.target) :=
        e.open_target.preimage (cobordismModel (n + 1)).continuous_symm
      rw [interior_inter, o.interior_eq, inter_assoc,
        inter_eq_right.2 (interior_subset (s := range (cobordismModel (n + 1))))]
    rw [this]
    have mem : e.extend (cobordismModel (n + 1)) q ∈
        (e.extend (cobordismModel (n + 1))).target :=
      (e.extend (cobordismModel (n + 1))).map_source (by rwa [e.extend_source])
    rw [mem_inter_iff, and_iff_right mem, interior_range_cobordismModel]
    rfl
  have a : 0 ≤ (e q).1.1 0 := (e q).1.2 0 rfl
  have b : 0 ≤ (e q).2.1 0 := (e q).2.2
  rw [← (cobordismModel (n + 1)).compl_interior, mem_compl_iff, key]
  change _ ↔ min ((e q).1.1 0) ((e q).2.1 0) = 0
  constructor
  · intro hn
    rcases lt_or_eq_of_le a with ha | ha
    · rcases lt_or_eq_of_le b with hb | hb
      · exact absurd ⟨ha, hb⟩ hn
      · rw [← hb]
        exact min_eq_right a
    · rw [← ha]
      exact min_eq_left b
  · rintro hm ⟨ha, hb⟩
    exact (lt_min ha hb).ne' hm

theorem isClosed_cobordismBoundary : IsClosed ((cobordismModel (n + 1)).boundary W) :=
  (cobordismModel (n + 1)).isClosed_boundary (M := W) (n := ∞) (by simp)

def quadrantShift (q : Quadrant n) (s : ℝ) (hs : 0 ≤ s) : Quadrant n :=
  ⟨(q.1.1, q.1.2.1 + s, q.1.2.2 + s), add_nonneg q.2.1 hs, add_nonneg q.2.2 hs⟩

def quadrantBase (q : Quadrant n) : Quadrant n :=
  ⟨(q.1.1, q.1.2.1 - min q.1.2.1 q.1.2.2, q.1.2.2 - min q.1.2.1 q.1.2.2),
    sub_nonneg.2 (min_le_left _ _), sub_nonneg.2 (min_le_right _ _)⟩

theorem continuous_quadrantBase : Continuous (quadrantBase (n := n)) := by
  have v : Continuous fun q : Quadrant n => q.1 := continuous_subtype_val
  have a := continuous_fst.comp (continuous_snd.comp v)
  have b := continuous_snd.comp (continuous_snd.comp v)
  exact ((continuous_fst.comp v).prodMk ((a.sub (a.min b)).prodMk
    (b.sub (a.min b)))).subtype_mk _

theorem exists_boundaryCollar [T2Space W] [CompactSpace W] :
    Nonempty (LefschetzDuality.Collar ((cobordismModel (n + 1)).boundary W)) := by
  set A := (cobordismModel (n + 1)).boundary W with hA
  have hAc : IsClosed A := isClosed_cobordismBoundary
  suffices h : ∃ C : LefschetzDuality.Collar A, range C.map ⊆ univ by
    obtain ⟨C, -⟩ := h
    exact ⟨C⟩
  refine LefschetzDuality.exists_collar_of_locally hAc univ fun a => ?_
  set ψ := cornerChart (n := n) a.1 with hψ
  have ha : a.1 ∈ ψ.source := mem_cornerChart_source _
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 ψ.open_target (ψ a.1) (ψ.map_source ha)
  set c := ψ a.1 with hc
  have hmin : min c.1.2.1 c.1.2.2 = 0 := (mem_boundary_iff_min ha).1 a.2
  set ε := δ / 4 with hε
  have ε0 : 0 < ε := by positivity
  have shift_dist (q : Quadrant n) (s : ℝ) (hs : 0 ≤ s) : dist (quadrantShift q s hs) q ≤ s := by
    change dist (q.1.1, q.1.2.1 + s, q.1.2.2 + s) (q.1.1, q.1.2.1, q.1.2.2) ≤ s
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, Real.dist_eq, Real.dist_eq, add_sub_cancel_left,
      add_sub_cancel_left, abs_of_nonneg hs, max_self, max_eq_right hs]
  set K : Set A := {b | b.1 ∈ ψ.symm '' (closedBall c ε ∩ {q | min q.1.2.1 q.1.2.2 = 0})} with hK
  set U : Set A := {b | b.1 ∈ ψ.source ∧ dist (ψ b.1) c < ε} with hU
  have hball' : closedBall c (2 * ε) ⊆ ψ.target :=
    (closedBall_subset_ball (by rw [hε]; linarith)).trans hball
  have compactBall (r : ℝ) : IsCompact (closedBall c r) := by
    have cl : IsClosed {p : (Fin n → ℝ) × ℝ × ℝ | 0 ≤ p.2.1 ∧ 0 ≤ p.2.2} :=
      (isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter
        (isClosed_le continuous_const (continuous_snd.comp continuous_snd))
    rw [Subtype.isCompact_iff]
    have e : Subtype.val '' closedBall c r =
        closedBall c.1 r ∩ {p : (Fin n → ℝ) × ℝ × ℝ | 0 ≤ p.2.1 ∧ 0 ≤ p.2.2} := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨hq, q.2⟩
      · rintro ⟨hp, h⟩
        exact ⟨⟨p, h⟩, hp, rfl⟩
    rw [e]
    exact (isCompact_closedBall _ _).inter_right cl
  have Kc : IsCompact K := by
    have h₀ : IsClosed {q : Quadrant n | min q.1.2.1 q.1.2.2 = 0} :=
      isClosed_eq ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).min
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))) continuous_const
    have sub : closedBall c ε ∩ {q | min q.1.2.1 q.1.2.2 = 0} ⊆ ψ.target :=
      inter_subset_left.trans ((closedBall_subset_closedBall (by linarith)).trans hball')
    have img : IsCompact (ψ.symm '' (closedBall c ε ∩ {q | min q.1.2.1 q.1.2.2 = 0})) :=
      ((compactBall ε).inter_right h₀).image_of_continuousOn
        (ψ.continuousOn_symm.mono sub)
    exact hAc.isClosedEmbedding_subtypeVal.isCompact_preimage img
  have Uo : IsOpen U := by
    have h : IsOpen (ψ.source ∩ ψ ⁻¹' ball c ε) :=
      ψ.continuousOn.isOpen_inter_preimage ψ.open_source isOpen_ball
    exact h.preimage continuous_subtype_val
  have aU : a ∈ U := ⟨ha, by rw [← hc, dist_self]; exact ε0⟩
  have UK : U ⊆ K := fun b hb => by
    refine ⟨ψ b.1, ⟨mem_closedBall.2 hb.2.le, (mem_boundary_iff_min hb.1).1 b.2⟩, ?_⟩
    exact ψ.left_inv hb.1
  have data (z : K) : z.1.1 ∈ ψ.source ∧ dist (ψ z.1.1) c ≤ ε ∧
      min (ψ z.1.1).1.2.1 (ψ z.1.1).1.2.2 = 0 := by
    obtain ⟨q, ⟨hq, hm⟩, e⟩ := z.2
    have qt : q ∈ ψ.target := hball' (closedBall_subset_closedBall (by linarith) hq)
    rw [← e, ψ.right_inv qt]
    exact ⟨ψ.map_target qt, mem_closedBall.1 hq, hm⟩
  have s0 (t : I) : 0 ≤ ε * t := mul_nonneg ε0.le t.2.1
  have target (z : K × I) : quadrantShift (ψ z.1.1.1) (ε * z.2) (s0 z.2) ∈ ψ.target := by
    refine hball' (mem_closedBall.2 ((dist_triangle _ (ψ z.1.1.1) _).trans ?_))
    have h₁ := shift_dist (ψ z.1.1.1) (ε * z.2) (s0 z.2)
    have h₂ := (data z.1).2.1
    have h₃ : ε * (z.2 : ℝ) ≤ ε := mul_le_of_le_one_right ε0.le z.2.2.2
    linarith
  have cont : Continuous fun z : K × I =>
      ψ.symm (quadrantShift (ψ z.1.1.1) (ε * z.2) (s0 z.2)) := by
    have base : Continuous fun z : K × I => ψ z.1.1.1 :=
      ψ.continuousOn.comp_continuous (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_fst)) fun z => (data z.1).1
    have time : Continuous fun z : K × I => ε * (z.2 : ℝ) :=
      continuous_const.mul (continuous_subtype_val.comp continuous_snd)
    have v : Continuous fun z : K × I => (ψ z.1.1.1).1 := continuous_subtype_val.comp base
    have shifted : Continuous fun z : K × I =>
        quadrantShift (ψ z.1.1.1) (ε * z.2) (s0 z.2) :=
      ((continuous_fst.comp v).prodMk (((continuous_fst.comp (continuous_snd.comp v)).add
        time).prodMk ((continuous_snd.comp (continuous_snd.comp v)).add time))).subtype_mk _
    exact ψ.continuousOn_symm.comp_continuous shifted target
  let κ : C(K × I, W) := ⟨_, cont⟩
  have κψ (z : K × I) : ψ (κ z) = quadrantShift (ψ z.1.1.1) (ε * z.2) (s0 z.2) :=
    ψ.right_inv (target z)
  have κsrc (z : K × I) : κ z ∈ ψ.source := ψ.map_target (target z)
  have κmin (z : K × I) : min (ψ (κ z)).1.2.1 (ψ (κ z)).1.2.2 = ε * z.2 := by
    rw [κψ]
    change min ((ψ z.1.1.1).1.2.1 + ε * z.2) ((ψ z.1.1.1).1.2.2 + ε * z.2) = _
    rw [min_add_add_right, (data z.1).2.2, zero_add]
  have κbase (z : K × I) : quadrantBase (ψ (κ z)) = ψ z.1.1.1 := by
    have m := κmin z
    refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
    · change (ψ (κ z)).1.1 = _
      rw [κψ]
      rfl
    · change (ψ (κ z)).1.2.1 - min (ψ (κ z)).1.2.1 (ψ (κ z)).1.2.2 = _
      rw [m, κψ]
      exact add_sub_cancel_right _ _
    · change (ψ (κ z)).1.2.2 - min (ψ (κ z)).1.2.1 (ψ (κ z)).1.2.2 = _
      rw [m, κψ]
      exact add_sub_cancel_right _ _
  refine ⟨U, K, Uo, aU, UK, Kc, κ, ?_, fun z => ?_, fun z => ?_, ?_, subset_univ _⟩
  · intro z z' h
    have m := κmin z
    rw [h, κmin z'] at m
    have t : z'.2 = z.2 := Subtype.ext (mul_left_cancel₀ ε0.ne' m)
    have b := κbase z
    rw [h, κbase z'] at b
    have p : z'.1.1.1 = z.1.1.1 := ψ.injOn (data z'.1).1 (data z.1).1 b
    exact Prod.ext (Subtype.ext (Subtype.ext p.symm)) t.symm
  · have e : quadrantShift (ψ z.1.1) (ε * ((0 : I) : ℝ)) (s0 0) = ψ z.1.1 := by
      refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
      · change (ψ z.1.1).1.2.1 + ε * ((0 : I) : ℝ) = _
        rw [Set.Icc.coe_zero, mul_zero, add_zero]
      · change (ψ z.1.1).1.2.2 + ε * ((0 : I) : ℝ) = _
        rw [Set.Icc.coe_zero, mul_zero, add_zero]
    change ψ.symm (quadrantShift (ψ z.1.1) (ε * ((0 : I) : ℝ)) (s0 0)) = _
    rw [e, ψ.left_inv (data z).1]
  · change κ z ∈ (cobordismModel (n + 1)).boundary W ↔ z.2 = 0
    rw [mem_boundary_iff_min (κsrc z), κmin]
    constructor
    · intro h
      exact Subtype.ext ((mul_eq_zero.1 h).resolve_left ε0.ne')
    · intro h
      rw [h, Set.Icc.coe_zero, mul_zero]
  · have img : κ '' {z | z.1.1 ∈ U ∧ (z.2 : ℝ) < 1} =
        ψ.source ∩ ψ ⁻¹' {q | min q.1.2.1 q.1.2.2 < ε ∧ dist (quadrantBase q) c < ε} := by
      ext x
      constructor
      · rintro ⟨z, ⟨hz, ht⟩, rfl⟩
        refine ⟨κsrc z, ?_, ?_⟩
        · rw [κmin]
          exact mul_lt_of_lt_one_right ε0 ht
        · rw [κbase]
          exact hz.2
      · rintro ⟨hx, hm, hd⟩
        set q := ψ x with hq
        have bt : quadrantBase q ∈ ψ.target :=
          hball' (mem_closedBall.2 (hd.le.trans (by linarith)))
        set b := ψ.symm (quadrantBase q) with hb
        have bs : b ∈ ψ.source := ψ.map_target bt
        have bψ : ψ b = quadrantBase q := ψ.right_inv bt
        have bm : min (ψ b).1.2.1 (ψ b).1.2.2 = 0 := by
          rw [bψ]
          change min (q.1.2.1 - min q.1.2.1 q.1.2.2) (q.1.2.2 - min q.1.2.1 q.1.2.2) = 0
          rw [min_sub_sub_right, sub_self]
        have bA : b ∈ A := (mem_boundary_iff_min bs).2 bm
        have bU : (⟨b, bA⟩ : A) ∈ U := ⟨bs, by change dist (ψ b) c < ε; rw [bψ]; exact hd⟩
        have m0 : 0 ≤ min q.1.2.1 q.1.2.2 := le_min q.2.1 q.2.2
        set t : I := ⟨min q.1.2.1 q.1.2.2 / ε, div_nonneg m0 ε0.le,
          (div_le_one ε0).2 hm.le⟩ with ht
        refine ⟨(⟨⟨b, bA⟩, UK bU⟩, t), ⟨bU, (div_lt_one ε0).2 hm⟩, ?_⟩
        have s : ε * (t : ℝ) = min q.1.2.1 q.1.2.2 := mul_div_cancel₀ _ ε0.ne'
        have e : quadrantShift (ψ b) (ε * t) (s0 t) = q := by
          refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
          · change (ψ b).1.1 = q.1.1
            rw [bψ]
            rfl
          · change (ψ b).1.2.1 + ε * t = q.1.2.1
            rw [bψ, s]
            exact sub_add_cancel _ _
          · change (ψ b).1.2.2 + ε * t = q.1.2.2
            rw [bψ, s]
            exact sub_add_cancel _ _
        change ψ.symm (quadrantShift (ψ b) (ε * t) (s0 t)) = x
        rw [e, hq, ψ.left_inv hx]
    rw [img]
    refine ψ.continuousOn.isOpen_inter_preimage ψ.open_source (IsOpen.inter ?_ ?_)
    · exact isOpen_lt ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).min
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))) continuous_const
    · exact isOpen_lt (continuous_quadrantBase.dist continuous_const) continuous_const

def quadrantFold (u : Fin (n + 1) → ℝ) : Quadrant n :=
  ⟨(Fin.tail u, max (u 0) 0, max (-u 0) 0), le_max_right _ _, le_max_right _ _⟩

def quadrantUnfold (q : Quadrant n) : Fin (n + 1) → ℝ :=
  Fin.cons (q.1.2.1 - q.1.2.2) q.1.1

theorem continuous_quadrantFold : Continuous (quadrantFold (n := n)) :=
  ((continuous_pi fun i => continuous_apply i.succ).prodMk
    (((continuous_apply 0).max continuous_const).prodMk
      ((continuous_apply 0).neg.max continuous_const))).subtype_mk _

theorem continuous_quadrantUnfold : Continuous (quadrantUnfold (n := n)) := by
  have v : Continuous fun q : Quadrant n => q.1 := continuous_subtype_val
  exact ((continuous_fst.comp (continuous_snd.comp v)).sub
    (continuous_snd.comp (continuous_snd.comp v))).finCons (continuous_fst.comp v)

theorem quadrantUnfold_fold (u : Fin (n + 1) → ℝ) : quadrantUnfold (quadrantFold u) = u := by
  have h : max (u 0) 0 - max (-u 0) 0 = u 0 := by
    rcases le_total (u 0) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_sub, neg_neg]
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]
  change Fin.cons (max (u 0) 0 - max (-u 0) 0) (Fin.tail u) = u
  rw [h]
  exact Fin.cons_self_tail u

theorem quadrantFold_unfold (q : Quadrant n) (h : min q.1.2.1 q.1.2.2 = 0) :
    quadrantFold (quadrantUnfold q) = q := by
  have key : max (q.1.2.1 - q.1.2.2) 0 = q.1.2.1 ∧ max (-(q.1.2.1 - q.1.2.2)) 0 = q.1.2.2 := by
    have a := q.2.1
    have b := q.2.2
    rcases min_eq_iff.1 h with ⟨e, -⟩ | ⟨e, -⟩
    · rw [e, zero_sub, neg_neg]
      exact ⟨max_eq_right (neg_nonpos.2 b), max_eq_left b⟩
    · rw [e, sub_zero]
      exact ⟨max_eq_left a, max_eq_right (neg_nonpos.2 a)⟩
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact Fin.tail_cons (α := fun _ => ℝ) (q.1.2.1 - q.1.2.2) q.1.1
  · change max ((Fin.cons (q.1.2.1 - q.1.2.2) q.1.1 : Fin (n + 1) → ℝ) 0) 0 = _
    rw [Fin.cons_zero]
    exact key.1
  · change max (-(Fin.cons (q.1.2.1 - q.1.2.2) q.1.1 : Fin (n + 1) → ℝ) 0) 0 = _
    rw [Fin.cons_zero]
    exact key.2

theorem min_quadrantFold (u : Fin (n + 1) → ℝ) :
    min (quadrantFold u).1.2.1 (quadrantFold u).1.2.2 = 0 := by
  change min (max (u 0) 0) (max (-u 0) 0) = 0
  rcases le_total (u 0) 0 with h | h
  · rw [max_eq_right h, min_eq_left (le_max_right _ _)]
  · rw [max_eq_right (neg_nonpos.2 h), min_eq_right (le_max_right _ _)]

def boundaryChartAt (a : (cobordismModel (n + 1)).boundary W) :
    OpenPartialHomeomorph ((cobordismModel (n + 1)).boundary W) (Fin (n + 1) → ℝ) := by
  classical
  let ψ := cornerChart (n := n) a.1
  have back (u : Fin (n + 1) → ℝ) (hu : quadrantFold u ∈ ψ.target) :
      ψ.symm (quadrantFold u) ∈ (cobordismModel (n + 1)).boundary W := by
    refine (mem_boundary_iff_min (p := a.1) (ψ.map_target hu)).2 ?_
    change min (ψ (ψ.symm (quadrantFold u))).1.2.1 (ψ (ψ.symm (quadrantFold u))).1.2.2 = 0
    rw [ψ.right_inv hu]
    exact min_quadrantFold u
  exact
    { toFun := fun b => quadrantUnfold (ψ b.1)
      invFun := fun u => if h : quadrantFold u ∈ ψ.target then ⟨_, back u h⟩ else a
      source := Subtype.val ⁻¹' ψ.source
      target := quadrantFold ⁻¹' ψ.target
      map_source' := fun b hb => by
        change quadrantFold (quadrantUnfold (ψ b.1)) ∈ ψ.target
        rw [quadrantFold_unfold _ ((mem_boundary_iff_min hb).1 b.2)]
        exact ψ.map_source hb
      map_target' := fun u hu => by
        have hu' : quadrantFold u ∈ ψ.target := hu
        rw [dite_eq_left hu']
        exact ψ.map_target hu'
      left_inv' := fun b hb => by
        have e : quadrantFold (quadrantUnfold (ψ b.1)) = ψ b.1 :=
          quadrantFold_unfold _ ((mem_boundary_iff_min hb).1 b.2)
        have m : quadrantFold (quadrantUnfold (ψ b.1)) ∈ ψ.target := e.symm ▸ ψ.map_source hb
        rw [dite_eq_left m]
        exact Subtype.ext ((congrArg ψ.symm e).trans (ψ.left_inv hb))
      right_inv' := fun u hu => by
        have hu' : quadrantFold u ∈ ψ.target := hu
        rw [dite_eq_left hu']
        change quadrantUnfold (ψ (ψ.symm (quadrantFold u))) = u
        rw [ψ.right_inv hu', quadrantUnfold_fold]
      open_source := ψ.open_source.preimage continuous_subtype_val
      open_target := ψ.open_target.preimage continuous_quadrantFold
      continuousOn_toFun := continuous_quadrantUnfold.comp_continuousOn
        (ψ.continuousOn.comp continuous_subtype_val.continuousOn fun _ hb => hb)
      continuousOn_invFun := by
        refine IsEmbedding.subtypeVal.continuousOn_iff.2 ?_
        refine (ψ.continuousOn_symm.comp continuous_quadrantFold.continuousOn
          fun _ hu => hu).congr fun u hu => ?_
        have hu' : quadrantFold u ∈ ψ.target := hu
        rw [comp_apply, dite_eq_left hu']
        rfl }

theorem nonempty_boundaryCharts :
    Nonempty (ChartedSpace (Fin (n + 1) → ℝ) ((cobordismModel (n + 1)).boundary W)) :=
  ⟨{ atlas := range boundaryChartAt
     chartAt := boundaryChartAt
     mem_chart_source := fun a => mem_cornerChart_source (n := n) a.1
     chart_mem_atlas := fun a => mem_range_self a }⟩

end

variable {W : Type} [TopologicalSpace W]
  [ChartedSpace (ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1)) W]
  [IsManifold (cobordismModel (n + 1)) ∞ W]

theorem exists_orientedInteriorCharts {η : ProjectionBundle W} {s : ℕ} (ha : η.amb = 0)
    (hr : η.rank = 0) (G : StableFraming (cobordismModel (n + 1)) η s) :
    ∃ cs : ChartedSpace (Fin (n + 1 + 1) → ℝ) (((cobordismModel (n + 1)).boundary W)ᶜ : Set W),
      letI := cs
      PositivelyOriented (n + 1 + 1) (((cobordismModel (n + 1)).boundary W)ᶜ : Set W) := by
  obtain ⟨T⟩ : Nonempty (((Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ]
      (Fin (n + 1 + 1) → ℝ)) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by
      rw [finrank_prod, finrank_fin_fun, finrank_fin_fun, finrank_euclideanSpace_fin])
  obtain ⟨cs, hpos⟩ := exists_positivelyOriented_interior_charts G ha hr T (by omega)
  let e : (((cobordismModel (n + 1)).boundary W)ᶜ : Set W) ≃ₜ
      ManifoldInterior (cobordismModel (n + 1)) W :=
    Homeomorph.setCongr (cobordismModel (n + 1)).compl_boundary
  let := cs
  let χ (x : (((cobordismModel (n + 1)).boundary W)ᶜ : Set W)) :
      OpenPartialHomeomorph (((cobordismModel (n + 1)).boundary W)ᶜ : Set W)
        (Fin (n + 1 + 1) → ℝ) :=
    e.toOpenPartialHomeomorph.trans (chartAt (Fin (n + 1 + 1) → ℝ) (e x))
  refine ⟨{ atlas := range χ
            chartAt := χ
            mem_chart_source := fun x => ⟨mem_univ _, mem_chart_source _ (e x)⟩
            chart_mem_atlas := fun x => mem_range_self x }, ?_⟩
  rintro c ⟨x, rfl⟩ c' ⟨y, rfl⟩ z hz
  have same : EqOn ((χ x).symm.trans (χ y))
      ((chartAt (Fin (n + 1 + 1) → ℝ) (e x)).symm.trans (chartAt (Fin (n + 1 + 1) → ℝ) (e y)))
      univ := fun w _ => by
    change chartAt (Fin (n + 1 + 1) → ℝ) (e y) (e (e.symm _)) = _
    rw [e.apply_symm_apply]
    rfl
  have fe : ((χ x).symm.trans (χ y) : (Fin (n + 1 + 1) → ℝ) → (Fin (n + 1 + 1) → ℝ)) =
      (chartAt (Fin (n + 1 + 1) → ℝ) (e x)).symm.trans
        (chartAt (Fin (n + 1 + 1) → ℝ) (e y)) := funext fun w => same (mem_univ w)
  rw [fe]
  refine hpos _ (chart_mem_atlas _ _) _ (chart_mem_atlas _ _) z ?_
  obtain ⟨h₁, h₂⟩ := hz
  have a : z ∈ (chartAt (Fin (n + 1 + 1) → ℝ) (e x)).target := h₁.1
  refine ⟨a, ?_⟩
  have b : e (e.symm ((chartAt (Fin (n + 1 + 1) → ℝ) (e x)).symm z)) ∈
      (chartAt (Fin (n + 1 + 1) → ℝ) (e y)).source := h₂.2
  rwa [e.apply_symm_apply] at b

end Novikov.HomotopySphere.EvenSurgery.Closing
