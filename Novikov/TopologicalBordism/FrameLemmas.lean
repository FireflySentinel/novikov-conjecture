module

public import Novikov.TopologicalBordism.TwistedTrivial
public import Novikov.TopologicalBordism.Classifying.Oriented

@[expose] public section

noncomputable section

open CategoryTheory Set Topology Function

namespace Novikov

theorem isEuclideanNeighborhoodRetract_prod_line {X : Type*} [TopologicalSpace X]
    (h : IsEuclideanNeighborhoodRetract X) : IsEuclideanNeighborhoodRetract (X × ℝ) := by
  obtain ⟨N, V, hV, i, r, hr⟩ := h
  have hinit : Continuous fun w : Fin (N + 1) → ℝ => (Fin.init w : Fin N → ℝ) :=
    continuous_pi fun j => continuous_apply j.castSucc
  let a : X × ℝ → Fin (N + 1) → ℝ := fun p => Fin.snoc (α := fun _ => ℝ) (i p.1).1 p.2
  have ha : Continuous a :=
    Continuous.finSnoc (continuous_subtype_val.comp (i.continuous.comp continuous_fst))
      continuous_snd
  have hai (p : X × ℝ) : Fin.init (α := fun _ => ℝ) (a p) = (i p.1).1 :=
    Fin.init_snoc (α := fun _ => ℝ) p.2 (i p.1).1
  have hmem (p : X × ℝ) : Fin.init (α := fun _ => ℝ) (a p) ∈ V := (hai p).symm ▸ (i p.1).2
  let V' : Set (Fin (N + 1) → ℝ) := (fun w => Fin.init (α := fun _ => ℝ) w) ⁻¹' V
  let i' : C(X × ℝ, V') := ⟨fun p => ⟨a p, hmem p⟩, ha.subtype_mk hmem⟩
  let r' : C(V', X × ℝ) := ⟨fun w => (r ⟨Fin.init (α := fun _ => ℝ) w.1, w.2⟩, w.1 (Fin.last N)),
    (r.continuous.comp ((hinit.comp continuous_subtype_val).subtype_mk _)).prodMk
      ((continuous_apply _).comp continuous_subtype_val)⟩
  refine ⟨N + 1, V', hV.preimage hinit, i', r', fun p => Prod.ext ?_ ?_⟩
  · change r ⟨Fin.init (α := fun _ => ℝ) (a p), hmem p⟩ = p.1
    exact (congrArg r (Subtype.ext (hai p))).trans (hr p.1)
  · exact Fin.snoc_last (α := fun _ => ℝ) p.2 (i p.1).1

namespace MicrobundleOrientation

variable {X Y E : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E] {k : ℕ}
  {ξ : TopologicalMicrobundle X E (RealFiber k)} (O : MicrobundleOrientation ξ) (g : C(Y, X))

theorem comap_base_eq (i : O.Index) (y : Y × RealFiber k) (hy : (g y.1, y.2) ∈ (O.chart i).target) :
    g y.1 = ξ.projection ((O.chart i).symm (g y.1, y.2)) := by
  rw [← O.projection i _ ((O.chart i).map_target hy), (O.chart i).right_inv hy]

theorem comap_chart_eq (i : O.Index) (z : {z : Y × E // g z.1 = ξ.projection z.2})
    (hz : z.1.2 ∈ (O.chart i).source) : (g z.1.1, (O.chart i z.1.2).2) = O.chart i z.1.2 :=
  Prod.ext (z.2.trans (O.projection i _ hz).symm) rfl

open Classical in
def comapForward (i : O.Index) (z : {z : Y × E // g z.1 = ξ.projection z.2}) : Y × RealFiber k :=
  (z.1.1, (O.chart i z.1.2).2)

open Classical in
def comapBackward (i : O.Index) (y : Y × RealFiber k) :
    {z : Y × E // g z.1 = ξ.projection z.2} :=
  if h : g y.1 = ξ.projection ((O.chart i).symm (g y.1, y.2)) then
    ⟨(y.1, (O.chart i).symm (g y.1, y.2)), h⟩ else (ξ.comap g).sectionMap y.1

theorem comapBackward_eq (i : O.Index) (y : Y × RealFiber k)
    (hy : (g y.1, y.2) ∈ (O.chart i).target) :
    O.comapBackward g i y =
      ⟨(y.1, (O.chart i).symm (g y.1, y.2)), O.comap_base_eq g i y hy⟩ :=
  dite_eq_left (O.comap_base_eq g i y hy)

theorem continuousOn_comapForward (i : O.Index) :
    ContinuousOn (O.comapForward g i) ((fun z => z.1.2) ⁻¹' (O.chart i).source) := by
  have h1 : Continuous fun z : {z : Y × E // g z.1 = ξ.projection z.2} => z.1.1 :=
    continuous_fst.comp continuous_subtype_val
  have h2 : Continuous fun z : {z : Y × E // g z.1 = ξ.projection z.2} => z.1.2 :=
    continuous_snd.comp continuous_subtype_val
  exact h1.continuousOn.prodMk (continuous_snd.comp_continuousOn
    ((O.chart i).continuousOn.comp h2.continuousOn fun _ h => h))

theorem continuousOn_comapBackward (i : O.Index) :
    ContinuousOn (O.comapBackward g i) ((fun y => (g y.1, y.2)) ⁻¹' (O.chart i).target) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous fun y : (fun y : Y × RealFiber k => (g y.1, y.2)) ⁻¹' (O.chart i).target =>
      (g y.1.1, y.1.2) :=
    ((g.continuous.comp continuous_fst).prodMk continuous_snd).comp continuous_subtype_val
  have hs : Continuous fun y : (fun y : Y × RealFiber k => (g y.1, y.2)) ⁻¹' (O.chart i).target =>
      (O.chart i).symm (g y.1.1, y.1.2) :=
    (O.chart i).continuousOn_symm.comp_continuous hc fun y => y.2
  have h : Continuous fun y : (fun y : Y × RealFiber k => (g y.1, y.2)) ⁻¹' (O.chart i).target =>
      (⟨(y.1.1, (O.chart i).symm (g y.1.1, y.1.2)), O.comap_base_eq g i y.1 y.2⟩ :
        {z : Y × E // g z.1 = ξ.projection z.2}) :=
    ((continuous_fst.comp continuous_subtype_val).prodMk hs).subtype_mk _
  exact h.congr fun y => (O.comapBackward_eq g i y.1 y.2).symm

def comapChart (i : O.Index) :
    OpenPartialHomeomorph {z : Y × E // g z.1 = ξ.projection z.2} (Y × RealFiber k) where
  toFun := O.comapForward g i
  invFun := O.comapBackward g i
  source := (fun z => z.1.2) ⁻¹' (O.chart i).source
  target := (fun y => (g y.1, y.2)) ⁻¹' (O.chart i).target
  map_source' z hz := by
    change (g z.1.1, (O.chart i z.1.2).2) ∈ (O.chart i).target
    rw [O.comap_chart_eq g i z hz]
    exact (O.chart i).map_source hz
  map_target' y hy := by
    rw [O.comapBackward_eq g i y hy]
    exact (O.chart i).map_target hy
  left_inv' z hz := by
    have h1 : (g z.1.1, (O.chart i z.1.2).2) ∈ (O.chart i).target := by
      rw [O.comap_chart_eq g i z hz]
      exact (O.chart i).map_source hz
    refine (O.comapBackward_eq g i (O.comapForward g i z) h1).trans
      (Subtype.ext (Prod.ext rfl ?_))
    change (O.chart i).symm (g z.1.1, (O.chart i z.1.2).2) = z.1.2
    rw [O.comap_chart_eq g i z hz, (O.chart i).left_inv hz]
  right_inv' y hy := by
    rw [O.comapBackward_eq g i y hy]
    refine Prod.ext rfl ?_
    change (O.chart i ((O.chart i).symm (g y.1, y.2))).2 = y.2
    rw [(O.chart i).right_inv hy]
  open_source := (O.chart i).open_source.preimage (continuous_snd.comp continuous_subtype_val)
  open_target := (O.chart i).open_target.preimage
    ((g.continuous.comp continuous_fst).prodMk continuous_snd)
  continuousOn_toFun := O.continuousOn_comapForward g i
  continuousOn_invFun := O.continuousOn_comapBackward g i

theorem comapChart_compatible (i j : O.Index) (y : Y)
    (hi : ξ.sectionMap (g y) ∈ (O.chart i).source)
    (hj : ξ.sectionMap (g y) ∈ (O.chart j).source) :
    germDegree (fun v => (O.comapChart g j ((O.comapChart g i).symm (y, v))).2) = 1 := by
  have h : (g y, (0 : RealFiber k)) ∈ (O.chart i).target := by
    have h := (O.chart i).map_source hi
    rwa [O.zero i (g y) hi] at h
  have hc : Continuous fun v : RealFiber k => (g y, v) := continuous_const.prodMk continuous_id
  have hev : ∀ᶠ v in 𝓝 (0 : RealFiber k), (g y, v) ∈ (O.chart i).target :=
    hc.continuousAt.preimage_mem_nhds ((O.chart i).open_target.mem_nhds h)
  have h0 := O.compatible i j (g y) hi hj
  have e : (fun v => (O.comapChart g j ((O.comapChart g i).symm (y, v))).2) =ᶠ[𝓝 0]
      fun v => (O.chart j ((O.chart i).symm (g y, v))).2 := by
    filter_upwards [hev] with v hv
    change (O.chart j (O.comapBackward g i (y, v)).1.2).2 = _
    rw [O.comapBackward_eq g i (y, v) hv]
  have hg : IsPunctureGerm (fun v => (O.chart j ((O.chart i).symm (g y, v))).2) := by
    by_contra hn
    rw [germDegree, dite_eq_right hn] at h0
    exact zero_ne_one h0
  exact (germDegree_congr (hg.congr e.symm) e).trans h0

def comap : MicrobundleOrientation (ξ.comap g) where
  Index := O.Index
  chart := O.comapChart g
  projection _ _ _ := rfl
  zero i y hy := by
    have h := O.zero i (g y) hy
    change (y, (O.chart i (ξ.sectionMap (g y))).2) = (y, 0)
    rw [h]
  cover y := O.cover (g y)
  compatible i j y hi hj := O.comapChart_compatible g i j y hi hj

theorem positive_of_comap (y : Y)
    (s : RealFiber k → {z : Y × E // g z.1 = ξ.projection z.2})
    (h : (O.comap g).Positive y s) : O.Positive (g y) (fun v => (s v).1.2) :=
  fun i hi => h i hi

end MicrobundleOrientation

def SimplicialTwist.pointHomeomorph {S : SSet.{0}} {k : ℕ} (τ : SimplicialTwist S k)
    (n : SimplexCategory) (x : S.obj (Opposite.op n)) (t : Delta n) :
    RealFiber k ≃ₜ {z : τ.Total // τ.projection z = realizationModelMk S n x t} := by
  have hc := τ.exists_chart (realizationModelMk S n x t)
  let c := Classical.choose hc
  have hb : c.W n x t := Classical.choose_spec hc
  have hmem (z : {z : τ.Total // τ.projection z = realizationModelMk S n x t}) :
      z.1 ∈ c.totalSet := by
    change τ.projection z.1 ∈ c.baseSet
    rw [z.2]
    exact Classical.choose_spec hc
  have hinv (w : RealFiber k) : c.coord (τ.point n x t ((c.F n x t).symm w)) =
      (realizationModelMk S n x t, w) := by
    rw [c.coord_point n x t _ hb, (c.F n x t).apply_symm_apply]
  have hright (z : {z : τ.Total // τ.projection z = realizationModelMk S n x t}) :
      τ.point n x t ((c.F n x t).symm (c.coord z.1).2) = z.1 := by
    have h1 : τ.point n x t ((c.F n x t).symm (c.coord z.1).2) ∈ c.totalSet := hmem ⟨_, rfl⟩
    have h2 : c.coord (τ.point n x t ((c.F n x t).symm (c.coord z.1).2)) = c.coord z.1 := by
      refine (hinv _).trans (Prod.ext ?_ rfl)
      rw [c.coord_fst]
      exact z.2.symm
    rw [← c.inverse_coord _ h1, h2, c.inverse_coord _ (hmem z)]
  exact
    { toFun := fun v => ⟨τ.point n x t v, rfl⟩
      invFun := fun z => (c.F n x t).symm (c.coord z.1).2
      left_inv := fun v => by
        change (c.F n x t).symm (c.coord (τ.point n x t v)).2 = v
        rw [c.coord_point n x t v hb]
        exact (c.F n x t).symm_apply_apply v
      right_inv := fun z => Subtype.ext (hright z)
      continuous_toFun := ((τ.continuous_point n x).comp
        (continuous_const.prodMk continuous_id)).subtype_mk _
      continuous_invFun := (c.F n x t).symm.continuous.comp (continuous_snd.comp
        (c.continuousOn_coord.comp_continuous continuous_subtype_val hmem)) }

end Novikov
