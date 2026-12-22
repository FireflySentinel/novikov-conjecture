module

public import Novikov.WallSurgery.Tori.Signature.SurgeryCobordism
public import Novikov.WallSurgery.Tori.StandardBijective
public import Novikov.HomotopySphere.Rotation

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (CompactManifold HandleSphere closedModel openUnitBall)
open HomotopySphere (IsParallelizable)
open _root_.Novikov.WallSurgery.Normal (appendStab StableFraming)

def valChart {m : ℕ} (h : 0 < m) : OpenPartialHomeomorph (ManifoldHalfSpace m) (Fin m → ℝ) where
  toFun := Subtype.val
  invFun := (manifoldModel m).symm
  source := {x | 0 < x.1 ⟨0, h⟩}
  target := {v | 0 < v ⟨0, h⟩}
  map_source' _ hx := hx
  map_target' v hv := by
    change 0 < ((manifoldModel m).symm v).1 ⟨0, h⟩
    rw [show ((manifoldModel m).symm v).1 = v from (manifoldModel m).right_inv
      ⟨⟨v, fun i hi => by rw [show i = ⟨0, h⟩ from Fin.ext hi]; exact le_of_lt hv⟩, rfl⟩]
    exact hv
  left_inv' x _ := (manifoldModel m).left_inv x
  right_inv' v hv := (manifoldModel m).right_inv
    ⟨⟨v, fun i hi => by rw [show i = ⟨0, h⟩ from Fin.ext hi]; exact le_of_lt hv⟩, rfl⟩
  open_source := isOpen_lt continuous_const
    ((continuous_apply _).comp continuous_subtype_val)
  open_target := isOpen_lt continuous_const (continuous_apply _)
  continuousOn_toFun := continuous_subtype_val.continuousOn
  continuousOn_invFun := (manifoldModel m).continuous_symm.continuousOn

theorem exists_productEnds {m d : ℕ} (hd : d = m + 1) (h0 : 0 < m)
    (V : CompactManifold.{0} (manifoldModel m)) (hV : (manifoldModel m).boundary V = ∅) :
    ∃ (W : CompactManifold.{0} (manifoldModel d)) (Φ : V × I ≃ₜ W),
      (∀ p, Φ p ∈ (manifoldModel d).boundary W ↔ p.2 = ⊥ ∨ p.2 = ⊤) ∧
      (∀ t : I, t = ⊥ ∨ t = ⊤ →
        Manifold.IsSmoothEmbedding (manifoldModel m) (manifoldModel d) ∞ fun v => Φ (v, t)) ∧
      ContMDiff ((manifoldModel m).prod (𝓡∂ 1)) (manifoldModel d) ∞ Φ ∧
      ContMDiff (manifoldModel d) ((manifoldModel m).prod (𝓡∂ 1)) ∞ Φ.symm := by
  subst hd
  have inside (x : V) : x ∈ (chartAt (ManifoldHalfSpace m) x).source ∧
      ∀ u ∈ (chartAt (ManifoldHalfSpace m) x).source,
        0 < (chartAt (ManifoldHalfSpace m) x u).1 ⟨0, h0⟩ := by
    refine ⟨mem_chart_source _ x, fun u hu =>
      lt_of_le_of_ne ((chartAt (ManifoldHalfSpace m) x u).2 _ rfl) ?_⟩
    intro e
    have : u ∈ (manifoldModel m).boundary V :=
      (mem_boundary_iff_atlas h0 (chart_mem_atlas _ x) hu).2 e.symm
    rw [hV] at this
    exact this
  have interior (c : OpenPartialHomeomorph V (ManifoldHalfSpace m))
      (hc : c ∈ atlas (ManifoldHalfSpace m) V) (u : V) (hu : u ∈ c.source) :
      0 < (c u).1 ⟨0, h0⟩ := by
    refine lt_of_le_of_ne ((c u).2 _ rfl) fun e => ?_
    have : u ∈ (manifoldModel m).boundary V := (mem_boundary_iff_atlas h0 hc hu).2 e.symm
    rw [hV] at this
    exact this
  let flat : ChartedSpace (Fin m → ℝ) V :=
    { atlas := (fun c => c.trans (valChart h0)) '' atlas (ManifoldHalfSpace m) V
      chartAt := fun x => (chartAt (ManifoldHalfSpace m) x).trans (valChart h0)
      mem_chart_source := fun x => ⟨(inside x).1, (inside x).2 x (inside x).1⟩
      chart_mem_atlas := fun x => mem_image_of_mem _ (chart_mem_atlas _ x) }
  have smooth : IsManifold (closedModel m) ∞ V := by
    refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
    obtain ⟨a, ha, rfl⟩ := he
    obtain ⟨b, hb, rfl⟩ := he'
    have h := (HasGroupoid.compatible (G := contDiffGroupoid ∞ (manifoldModel m)) ha hb).1
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, preimage_id_eq, id_eq,
      range_id, inter_univ, Function.comp_id, Function.id_comp]
    refine (h.mono fun v hv => ?_).congr fun v _ => rfl
    obtain ⟨⟨hv1, hvA⟩, hvB, -⟩ := hv
    have pos : 0 < v ⟨0, h0⟩ := hv1
    exact ⟨⟨hvA, hvB⟩, ⟨⟨v, fun i hi => by
      rw [show i = ⟨0, h0⟩ from Fin.ext hi]; exact le_of_lt pos⟩, rfl⟩⟩
  have up : ContMDiff (closedModel m) (manifoldModel m) ∞ (id : V → V) := by
    intro x
    set c := chartAt (ManifoldHalfSpace m) x with hc
    set F := c.trans (valChart h0) with hF
    have xF : x ∈ F.source := ⟨(inside x).1, (inside x).2 x (inside x).1⟩
    have h1 : ContMDiffAt (closedModel m) (closedModel m) ∞ F x :=
      (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
        (mem_image_of_mem _ (chart_mem_atlas _ x)))).contMDiffAt (F.open_source.mem_nhds xF)
    have h2 : ContMDiffAt 𝓘(ℝ, Fin m → ℝ) (manifoldModel m) ∞ (manifoldModel m).symm (F x) := by
      refine (manifoldModel m).contMDiffOn_symm.contMDiffAt
        (mem_of_superset (F.open_target.mem_nhds (F.map_source xF)) fun v hv => ?_)
      exact ⟨⟨v, fun i hi => by
        rw [show i = ⟨0, h0⟩ from Fin.ext hi]; exact le_of_lt hv.1⟩, rfl⟩
    have e : (manifoldModel m).symm (F x) = c x := (manifoldModel m).left_inv _
    have h3 : ContMDiffAt (manifoldModel m) (manifoldModel m) ∞ c.symm
        ((manifoldModel m).symm (F x)) := by
      rw [e]
      exact (contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas x)).contMDiffAt
        (c.open_target.mem_nhds (c.map_source (inside x).1))
    refine ((h3.comp (F x) h2).comp x h1).congr_of_eventuallyEq ?_
    filter_upwards [c.open_source.mem_nhds (inside x).1] with u hu
    change u = c.symm ((manifoldModel m).symm ((manifoldModel m) (c u)))
    rw [(manifoldModel m).left_inv, c.left_inv hu]
  have down : ContMDiff (manifoldModel m) (closedModel m) ∞ (id : V → V) := by
    intro x
    set c := chartAt (ManifoldHalfSpace m) x with hc
    set F := c.trans (valChart h0) with hF
    have xF : x ∈ F.source := ⟨(inside x).1, (inside x).2 x (inside x).1⟩
    have h1 : ContMDiffAt (manifoldModel m) 𝓘(ℝ, Fin m → ℝ) ∞
        (fun u => (manifoldModel m) (c u)) x :=
      (manifoldModel m).contMDiff.contMDiffAt.comp x ((contMDiffOn_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas x)).contMDiffAt (c.open_source.mem_nhds (inside x).1))
    have h2 : ContMDiffAt (closedModel m) (closedModel m) ∞ F.symm ((manifoldModel m) (c x)) :=
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
        (mem_image_of_mem _ (chart_mem_atlas _ x)))).contMDiffAt
        (F.open_target.mem_nhds (F.map_source xF))
    refine (h2.comp x h1).congr_of_eventuallyEq ?_
    filter_upwards [c.open_source.mem_nhds (inside x).1] with u hu
    change u = c.symm ((manifoldModel m).symm ((manifoldModel m) (c u)))
    rw [(manifoldModel m).left_inv, c.left_inv hu]
  have product := HomotopySphere.contMDiff_halfProduct (n := m) (M := V)
  let := HomotopySphere.productChartedSpaceHalfSpace (n := m) V
  have := HomotopySphere.isManifold_productHalfSpace (n := m) V
  refine ⟨HomotopySphere.productCompactManifold (n := m) V, Homeomorph.refl (V × I), fun p => ?_,
    fun t ht => ?_, ?_, ?_⟩
  · exact HomotopySphere.isBoundaryPoint_halfProduct_iff p
  · change Manifold.IsSmoothEmbedding (manifoldModel m) (manifoldModel (m + 1)) ∞
      fun x : V => ((x, t) : V × I)
    refine ⟨?_, isEmbedding_prodMkLeft t⟩
    refine Manifold.IsImmersionOfComplement.isImmersion (F := ℝ) fun x => ?_
    have time : (chartAt (EuclideanHalfSpace 1) t t).1 0 = 0 := by
      rcases ht with rfl | rfl
      · rw [Icc_chartedSpaceChartAt, ite_eq_left (show ((⊥ : I) : ℝ) < 1 by norm_num)]
        simp [IccLeftChart]
      · rw [Icc_chartedSpaceChartAt, ite_eq_right (show ¬ ((⊤ : I) : ℝ) < 1 by norm_num)]
        simp [IccRightChart]
    refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt (by fun_prop)
      ((ContinuousLinearEquiv.prodComm ℝ (Fin m → ℝ) ℝ).trans
        (LinearEquiv.toContinuousLinearEquiv (Fin.consLinearEquiv ℝ fun _ : Fin (m + 1) => ℝ)))
      (chartAt (ManifoldHalfSpace m) x) (chartAt (ManifoldHalfSpace (m + 1)) ((x, t) : V × I))
      (mem_chart_source _ x) (mem_chart_source (ManifoldHalfSpace (m + 1)) _)
      (IsManifold.chart_mem_maximalAtlas x) (IsManifold.chart_mem_maximalAtlas _) fun w hw => ?_
    set c := chartAt (ManifoldHalfSpace m) x with hc
    rw [OpenPartialHomeomorph.extend_target] at hw
    change (manifoldModel m).symm w ∈ c.target ∧ w ∈ range (manifoldModel m) at hw
    change Fin.cons ((chartAt (EuclideanHalfSpace 1) t t).1 0)
      (c (c.symm ((manifoldModel m).symm w))).1 = (Fin.cons 0 w : Fin (m + 1) → ℝ)
    rw [c.right_inv hw.1, time]
    exact congrArg _ ((manifoldModel m).right_inv hw.2)
  · exact product.1.comp (down.prodMap contMDiff_id)
  · exact (up.prodMap contMDiff_id).comp product.2

variable {n : ℕ} {y : StructureRep 0 n}

theorem boundary_zeroStructure (y : StructureRep 0 n) :
    (manifoldModel (0 + n)).boundary y.manifold = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  have h := y.norm_map x hx
  rw [Subsingleton.elim ((y.map x).1 : EuclideanSpace ℝ (Fin 0)) 0, norm_zero] at h
  exact zero_ne_one h

def zeroTorus (y : StructureRep 0 n) : C(y.manifold, Torus n) :=
  ⟨fun v => (y.map v).2, continuous_snd.comp y.map.continuous⟩

theorem bijective_zeroTorus (hy : IsStandard y) : Bijective (zeroTorus y) := by
  have h := (bijective_map_of_isStandard hy).1
  have first (z z' : Disc 0) : z = z' := Subtype.ext (Subsingleton.elim _ _)
  refine ⟨fun a b e => h.1 (Prod.ext (first _ _) e), fun t => ?_⟩
  obtain ⟨v, hv⟩ := h.2 (⟨0, mem_closedBall_self zero_le_one⟩, t)
  exact ⟨v, congrArg Prod.snd hv⟩

def zeroTorusHomeo (hy : IsStandard y) : y.manifold ≃ₜ Torus n :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (zeroTorus y) (bijective_zeroTorus hy)) (zeroTorus y).continuous

theorem zeroTorusHomeo_symm (hy : IsStandard y) (v : y.manifold) (t : Torus n)
    (h : (y.map v).2 = t) : (zeroTorusHomeo hy).symm t = v :=
  (zeroTorusHomeo hy).symm_apply_eq.2 h.symm

theorem exists_standardLift (hy : IsStandard y) (v₀ : y.manifold) :
    ∃ (lam : y.manifold → Fin n → ℝ) (mu : (Fin n → ℝ) → y.manifold) (U : Set y.manifold)
      (O : Set (Fin n → ℝ)), IsOpen U ∧ IsOpen O ∧ v₀ ∈ U ∧
      ContMDiffOn (manifoldModel (0 + n)) 𝓘(ℝ, Fin n → ℝ) ∞ lam U ∧
      ContMDiffOn 𝓘(ℝ, Fin n → ℝ) (manifoldModel (0 + n)) ∞ mu O ∧
      (∀ u ∈ U, lam u ∈ O ∧ mu (lam u) = u ∧ (y.map u).2 = torusMk (lam u)) ∧
      ∀ w ∈ O, mu w ∈ U ∧ lam (mu w) = w := by
  obtain ⟨z, Φ, hz, hzv, hΦ⟩ := (bijective_map_of_isStandard hy).2 v₀
  set pt : openUnitBall 0 := ⟨0, mem_ball_self one_pos⟩ with hpt
  have only (a : openUnitBall 0) : a = pt := Subtype.ext (Subsingleton.elim _ _)
  have pair (w : openUnitBall 0 × (Fin n → ℝ)) : (pt, w.2) = w :=
    Prod.ext (only _).symm rfl
  refine ⟨fun u => (Φ.symm u).2, fun w => Φ (pt, w), Φ.target, {w | (pt, w) ∈ Φ.source},
    Φ.open_target, Φ.open_source.preimage (continuous_const.prodMk continuous_id), ?_,
    contMDiff_snd.comp_contMDiffOn Φ.contMDiffOn_invFun,
    Φ.contMDiffOn_toFun.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun _ h => h,
    fun u hu => ?_, fun w hw => ?_⟩
  · rw [← hzv]
    exact Φ.map_source' hz
  · have back : (pt, (Φ.symm u).2) = Φ.symm u := pair _
    have value : Φ (Φ.symm u) = u := Φ.right_inv' hu
    refine ⟨?_, ?_, ?_⟩
    · change (pt, (Φ.symm u).2) ∈ Φ.source
      rw [back]
      exact Φ.map_target' hu
    · change Φ (pt, (Φ.symm u).2) = u
      rw [back, value]
    · have h := congrArg Prod.snd (hΦ _ (Φ.map_target' hu))
      change (y.map (Φ (Φ.symm u))).2 = torusMk (Φ.symm u).2 at h
      rwa [value] at h
  · exact ⟨Φ.map_source' hw, congrArg Prod.snd (Φ.left_inv' hw)⟩

structure ZeroCylinder (y : StructureRep 0 n) where
  total : CompactManifold.{0} (manifoldModel (0 + 1 + n))
  product : y.manifold × I ≃ₜ total
  boundary_iff : ∀ p, product p ∈ (manifoldModel (0 + 1 + n)).boundary total ↔ p.2 = ⊥ ∨ p.2 = ⊤
  embedding : ∀ t : I, t = ⊥ ∨ t = ⊤ → Manifold.IsSmoothEmbedding (manifoldModel (0 + n))
    (manifoldModel (0 + 1 + n)) ∞ fun v => product (v, t)
  smooth : ContMDiff ((manifoldModel (0 + n)).prod (𝓡∂ 1)) (manifoldModel (0 + 1 + n)) ∞ product
  smooth_symm : ContMDiff (manifoldModel (0 + 1 + n)) ((manifoldModel (0 + n)).prod (𝓡∂ 1)) ∞
    product.symm

theorem nonempty_zeroCylinder (y : StructureRep 0 n) (hn : 0 < n) : Nonempty (ZeroCylinder y) := by
  obtain ⟨W, Φ, h1, h2, h3, h4⟩ := exists_productEnds (m := 0 + n) (d := 0 + 1 + n) (by omega)
    (by omega) y.manifold (boundary_zeroStructure y)
  exact ⟨⟨W, Φ, h1, h2, h3, h4⟩⟩

namespace ZeroCylinder

variable (Z : ZeroCylinder y)

def base (z : Z.total) : y.manifold := (Z.product.symm z).1

def time (z : Z.total) : ℝ := ((Z.product.symm z).2 : ℝ)

theorem time_mem (z : Z.total) : 0 ≤ Z.time z ∧ Z.time z ≤ 1 := (Z.product.symm z).2.2

theorem contMDiff_base : ContMDiff (manifoldModel (0 + 1 + n)) (manifoldModel (0 + n)) ∞ Z.base :=
  contMDiff_fst.comp Z.smooth_symm

theorem contMDiff_time : ContMDiff (manifoldModel (0 + 1 + n)) 𝓘(ℝ, ℝ) ∞ Z.time :=
  contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp Z.smooth_symm)

def timeDisc : C(I, Disc (0 + 1)) :=
  ⟨fun s => ⟨WithLp.toLp 2 fun _ => 2 * (s : ℝ) - 1, mem_closedBall_zero_iff.2 (by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_le_one, Real.norm_eq_abs, sq_abs]
      nlinarith [s.2.1, s.2.2])⟩,
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => by fun_prop)).subtype_mk _⟩

theorem norm_timeDisc (s : I) :
    ‖(timeDisc s : EuclideanSpace ℝ (Fin (0 + 1)))‖ = |2 * (s : ℝ) - 1| := by
  change ‖WithLp.toLp 2 fun _ : Fin (0 + 1) => 2 * (s : ℝ) - 1‖ = _
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

theorem bijective_timeDisc : Bijective timeDisc := by
  constructor
  · intro a b h
    have c := congrArg (fun z : Disc (0 + 1) => (z : EuclideanSpace ℝ (Fin (0 + 1))) 0) h
    change 2 * (a : ℝ) - 1 = 2 * (b : ℝ) - 1 at c
    exact Subtype.ext (by linarith)
  · intro z
    have h : ‖(z : EuclideanSpace ℝ (Fin (0 + 1)))‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    have c : |(z : EuclideanSpace ℝ (Fin (0 + 1))) 0| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le _ 0).trans h
    have d := abs_le.1 c
    refine ⟨⟨((z : EuclideanSpace ℝ (Fin (0 + 1))) 0 + 1) / 2,
      by linarith [d.1], by linarith [d.2]⟩, Subtype.ext (PiLp.ext fun i => ?_)⟩
    change 2 * (((z : EuclideanSpace ℝ (Fin (0 + 1))) 0 + 1) / 2) - 1 =
      (z : EuclideanSpace ℝ (Fin (0 + 1))) i
    rw [show i = 0 from Subsingleton.elim (α := Fin 1) i 0]
    ring

def timeHomeo : I ≃ₜ Disc (0 + 1) :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective timeDisc bijective_timeDisc)
    timeDisc.continuous

def targetHomeo (hy : IsStandard y) : Z.total ≃ₜ Target (0 + 1) n :=
  Z.product.symm.trans ((Homeomorph.prodComm _ _).trans
    (timeHomeo.prodCongr (zeroTorusHomeo hy)))

def targetMap (hy : IsStandard y) : C(Z.total, Target (0 + 1) n) :=
  ⟨Z.targetHomeo hy, (Z.targetHomeo hy).continuous⟩

theorem targetMap_product (hy : IsStandard y) (v : y.manifold) (s : I) :
    Z.targetMap hy (Z.product (v, s)) = (timeDisc s, (y.map v).2) := by
  change (timeDisc (Z.product.symm (Z.product (v, s))).2,
    (y.map (Z.product.symm (Z.product (v, s))).1).2) = _
  rw [Z.product.symm_apply_apply]

theorem mem_boundary_iff_norm (hy : IsStandard y) (z : Z.total) :
    z ∈ (manifoldModel (0 + 1 + n)).boundary Z.total ↔
      ‖((Z.targetMap hy z).1 : EuclideanSpace ℝ (Fin (0 + 1)))‖ = 1 := by
  obtain ⟨⟨v, s⟩, rfl⟩ := Z.product.surjective z
  rw [Z.boundary_iff, Z.targetMap_product, norm_timeDisc]
  constructor
  · rintro (h | h)
    · change s = ⊥ at h
      subst h
      norm_num
    · change s = ⊤ at h
      subst h
      norm_num
  · intro h
    rcases (abs_eq zero_le_one).1 h with c | c
    · exact Or.inr (Subtype.ext (show (s : ℝ) = 1 by linarith))
    · exact Or.inl (Subtype.ext (show (s : ℝ) = 0 by linarith))

end ZeroCylinder

namespace ZeroCylinder

variable (Z : ZeroCylinder y) (hy : IsStandard y)

def standardCoordinate (hy : IsStandard y) (v : y.manifold) : y.manifold → Fin n → ℝ :=
  (exists_standardLift hy v).choose

def standardParam (hy : IsStandard y) (v : y.manifold) : (Fin n → ℝ) → y.manifold :=
  (exists_standardLift hy v).choose_spec.choose

def chartDomain (hy : IsStandard y) (v : y.manifold) : Set y.manifold :=
  (exists_standardLift hy v).choose_spec.choose_spec.choose

def paramDomain (hy : IsStandard y) (v : y.manifold) : Set (Fin n → ℝ) :=
  (exists_standardLift hy v).choose_spec.choose_spec.choose_spec.choose

theorem standardLift_spec (hy : IsStandard y) (v : y.manifold) :
    IsOpen (chartDomain hy v) ∧ IsOpen (paramDomain hy v) ∧ v ∈ chartDomain hy v ∧
      ContMDiffOn (manifoldModel (0 + n)) 𝓘(ℝ, Fin n → ℝ) ∞ (standardCoordinate hy v)
        (chartDomain hy v) ∧
      ContMDiffOn 𝓘(ℝ, Fin n → ℝ) (manifoldModel (0 + n)) ∞ (standardParam hy v)
        (paramDomain hy v) ∧
      (∀ u ∈ chartDomain hy v, standardCoordinate hy v u ∈ paramDomain hy v ∧
        standardParam hy v (standardCoordinate hy v u) = u ∧
          (y.map u).2 = torusMk (standardCoordinate hy v u)) ∧
      ∀ w ∈ paramDomain hy v, standardParam hy v w ∈ chartDomain hy v ∧
        standardCoordinate hy v (standardParam hy v w) = w :=
  (exists_standardLift hy v).choose_spec.choose_spec.choose_spec.choose_spec

def lift (hy : IsStandard y) (v : y.manifold) (z : Z.total) :
    (Fin (0 + 1) → ℝ) × (Fin n → ℝ) :=
  (fun _ => 2 * Z.time z - 1, standardCoordinate hy v (Z.base z))

def liftDomain (hy : IsStandard y) (v : y.manifold) : Set Z.total :=
  Z.base ⁻¹' chartDomain hy v

theorem isOpen_liftDomain (v : y.manifold) : IsOpen (Z.liftDomain hy v) :=
  (standardLift_spec hy v).1.preimage Z.contMDiff_base.continuous

theorem contMDiffOn_lift (v : y.manifold) :
    ContMDiffOn (manifoldModel (0 + 1 + n)) 𝓘(ℝ, (Fin (0 + 1) → ℝ) × (Fin n → ℝ)) ∞
      (Z.lift hy v) (Z.liftDomain hy v) := by
  refine ContMDiffOn.prodMk_space ?_ ((standardLift_spec hy v).2.2.2.1.comp
    Z.contMDiff_base.contMDiffOn fun _ h => h)
  refine (contMDiff_pi_module_iff.2 fun _ => ?_).contMDiffOn
  exact (contMDiff_const.mul Z.contMDiff_time).sub contMDiff_const

def liftInverse (hy : IsStandard y) (v : y.manifold)
    (a : (Fin (0 + 1) → ℝ) × (Fin n → ℝ)) : Z.total :=
  Z.product (standardParam hy v a.2, projIcc 0 1 zero_le_one ((a.1 0 + 1) / 2))

def liftRange (hy : IsStandard y) (v : y.manifold) : Set ((Fin (0 + 1) → ℝ) × (Fin n → ℝ)) :=
  {a | (a.1 0 + 1) / 2 ∈ Icc (0 : ℝ) 1 ∧ a.2 ∈ paramDomain hy v}

theorem contMDiffOn_liftInverse (v : y.manifold) :
    ContMDiffOn 𝓘(ℝ, (Fin (0 + 1) → ℝ) × (Fin n → ℝ)) (manifoldModel (0 + 1 + n)) ∞
      (Z.liftInverse hy v) (liftRange hy v) := by
  have first : ContMDiff 𝓘(ℝ, (Fin (0 + 1) → ℝ) × (Fin n → ℝ)) 𝓘(ℝ, ℝ) ∞
      fun a : (Fin (0 + 1) → ℝ) × (Fin n → ℝ) => ((a.1 0 + 1) / 2 : ℝ) :=
    ((((ContinuousLinearMap.proj 0 : (Fin (0 + 1) → ℝ) →L[ℝ] ℝ).contDiff.comp contDiff_fst).add
      contDiff_const).div_const 2).contMDiff
  have second : ContMDiff 𝓘(ℝ, (Fin (0 + 1) → ℝ) × (Fin n → ℝ)) 𝓘(ℝ, Fin n → ℝ) ∞ Prod.snd :=
    contDiff_snd.contMDiff
  refine Z.smooth.comp_contMDiffOn (ContMDiffOn.prodMk ?_ ?_)
  · exact (standardLift_spec hy v).2.2.2.2.1.comp second.contMDiffOn fun a ha => ha.2
  · exact contMDiffOn_projIcc.comp first.contMDiffOn fun a ha => ha.1

theorem lift_mem_range (v : y.manifold) {z : Z.total} (hz : z ∈ Z.liftDomain hy v) :
    Z.lift hy v z ∈ liftRange hy v := by
  have t := Z.time_mem z
  refine ⟨?_, ((standardLift_spec hy v).2.2.2.2.2.1 _ hz).1⟩
  change (2 * Z.time z - 1 + 1) / 2 ∈ Icc (0 : ℝ) 1
  exact ⟨by linarith [t.1], by linarith [t.2]⟩

theorem liftInverse_lift (v : y.manifold) {z : Z.total} (hz : z ∈ Z.liftDomain hy v) :
    Z.liftInverse hy v (Z.lift hy v z) = z := by
  have e : (2 * Z.time z - 1 + 1) / 2 = Z.time z := by ring
  change Z.product (standardParam hy v (standardCoordinate hy v (Z.base z)),
    projIcc 0 1 zero_le_one ((2 * Z.time z - 1 + 1) / 2)) = z
  rw [((standardLift_spec hy v).2.2.2.2.2.1 _ hz).2.1, e]
  change Z.product (Z.base z, projIcc 0 1 zero_le_one ((Z.product.symm z).2 : ℝ)) = z
  rw [projIcc_val]
  exact Z.product.apply_symm_apply z

theorem bijective_mfderiv_lift (v : y.manifold) {z : Z.total} (hz : z ∈ Z.liftDomain hy v) :
    Bijective (mfderiv (manifoldModel (0 + 1 + n)) 𝓘(ℝ, (Fin (0 + 1) → ℝ) × (Fin n → ℝ))
      (Z.lift hy v) z) := by
  set J := manifoldModel (0 + 1 + n) with hJ
  set U := Z.liftDomain hy v with hU
  have Uo : IsOpen U := Z.isOpen_liftDomain hy v
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have dl : MDifferentiableAt J 𝓘(ℝ, (Fin (0 + 1) → ℝ) × (Fin n → ℝ)) (Z.lift hy v) z :=
    ((Z.contMDiffOn_lift hy v).contMDiffAt (Uo.mem_nhds hz)).mdifferentiableAt h1
  have dg : MDifferentiableWithinAt 𝓘(ℝ, (Fin (0 + 1) → ℝ) × (Fin n → ℝ)) J
      (Z.liftInverse hy v) (liftRange hy v) (Z.lift hy v z) :=
    (Z.contMDiffOn_liftInverse hy v _ (Z.lift_mem_range hy v hz)).mdifferentiableWithinAt h1
  have chain := mfderivWithin_comp z dg dl.mdifferentiableWithinAt
    (fun w hw => Z.lift_mem_range hy v hw) (Uo.uniqueMDiffWithinAt hz)
  have identity : HasMFDerivAt J J (Z.liftInverse hy v ∘ Z.lift hy v) z
      (ContinuousLinearMap.id ℝ (TangentSpace J z)) :=
    (hasMFDerivAt_id z).congr_of_eventuallyEq (by
      filter_upwards [Uo.mem_nhds hz] with w hw
      exact Z.liftInverse_lift hy v hw)
  have composite := dg.hasMFDerivWithinAt.comp z (s := U)
    dl.hasMFDerivAt.hasMFDerivWithinAt (fun w hw => Z.lift_mem_range hy v hw)
  have equal := (Uo.uniqueMDiffWithinAt hz).eq identity.hasMFDerivWithinAt composite
  have injective : Injective (mfderiv J 𝓘(ℝ, (Fin (0 + 1) → ℝ) × (Fin n → ℝ))
      (Z.lift hy v) z) := by
    intro a b h
    have c (x : TangentSpace J z) := DFunLike.congr_fun equal x
    exact (c a).trans ((congrArg _ h).trans (c b).symm)
  set D : (Fin (0 + 1 + n) → ℝ) →L[ℝ] (Fin (0 + 1) → ℝ) × (Fin n → ℝ) :=
    mfderiv J 𝓘(ℝ, (Fin (0 + 1) → ℝ) × (Fin n → ℝ)) (Z.lift hy v) z with hD
  have rank : Module.finrank ℝ (Fin (0 + 1 + n) → ℝ) =
      Module.finrank ℝ ((Fin (0 + 1) → ℝ) × (Fin n → ℝ)) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
      Module.finrank_fin_fun]
  exact ⟨injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap) rank).1
      injective⟩

def derivative (hy : IsStandard y) (z : Z.total) :
    (Fin (0 + 1 + n) → ℝ) →L[ℝ] (Fin (0 + 1 + n) → ℝ) :=
  (appendStab (0 + 1) n : ((Fin (0 + 1) → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin (0 + 1 + n) → ℝ)).comp
    (show (Fin (0 + 1 + n) → ℝ) →L[ℝ] (Fin (0 + 1) → ℝ) × (Fin n → ℝ) from
      mfderiv (manifoldModel (0 + 1 + n)) 𝓘(ℝ, (Fin (0 + 1) → ℝ) × (Fin n → ℝ))
        (Z.lift hy (Z.base z)) z)

theorem mem_liftDomain_base (z : Z.total) : z ∈ Z.liftDomain hy (Z.base z) :=
  (standardLift_spec hy (Z.base z)).2.2.1

theorem derivative_eq (v : y.manifold) {z : Z.total} (hz : z ∈ Z.liftDomain hy v) :
    Z.derivative hy z =
      (appendStab (0 + 1) n : ((Fin (0 + 1) → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin (0 + 1 + n) → ℝ)).comp
        (show (Fin (0 + 1 + n) → ℝ) →L[ℝ] (Fin (0 + 1) → ℝ) × (Fin n → ℝ) from
          mfderiv (manifoldModel (0 + 1 + n)) 𝓘(ℝ, (Fin (0 + 1) → ℝ) × (Fin n → ℝ))
            (Z.lift hy v) z) := by
  set w := Z.base z with hw
  have own : w ∈ chartDomain hy w := (standardLift_spec hy w).2.2.1
  have both : chartDomain hy w ∩ chartDomain hy v ∈ 𝓝 w :=
    inter_mem ((standardLift_spec hy w).1.mem_nhds own) ((standardLift_spec hy v).1.mem_nhds hz)
  set d : y.manifold → Fin n → ℝ := fun u => standardCoordinate hy w u - standardCoordinate hy v u
    with hd
  have integral (u : y.manifold) (hu : u ∈ chartDomain hy w ∩ chartDomain hy v) (i : Fin n) :
      ∃ a : ℤ, d u i = a := by
    have e : torusMk (standardCoordinate hy v u) = torusMk (standardCoordinate hy w u) :=
      ((standardLift_spec hy v).2.2.2.2.2.1 u hu.2).2.2.symm.trans
        ((standardLift_spec hy w).2.2.2.2.2.1 u hu.1).2.2
    obtain ⟨a, ha⟩ := (torusMk_eq_iff _ _).1 e i
    exact ⟨-a, by simp only [hd, Pi.sub_apply, ha]; push_cast; ring⟩
  have dc : ContinuousAt d w :=
    ((standardLift_spec hy w).2.2.2.1.continuousOn.continuousAt
      ((standardLift_spec hy w).1.mem_nhds own)).sub
      ((standardLift_spec hy v).2.2.2.1.continuousOn.continuousAt
        ((standardLift_spec hy v).1.mem_nhds hz))
  have constant : ∀ᶠ u in 𝓝 w, d u = d w := by
    filter_upwards [both, dc.preimage_mem_nhds (ball_mem_nhds _ (one_pos (α := ℝ)))] with u hu near
    funext i
    obtain ⟨a, ha⟩ := integral u hu i
    obtain ⟨b, hb⟩ := integral w ⟨own, hz⟩ i
    have close : |(a : ℝ) - b| < 1 := by
      have h := (dist_le_pi_dist (d u) (d w) i).trans_lt near
      rwa [Real.dist_eq, ha, hb] at h
    have : a - b = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast close)
    rw [ha, hb, sub_eq_zero.1 this]
  have shifted : Z.lift hy w =ᶠ[𝓝 z] fun x => Z.lift hy v x + (0, d w) := by
    filter_upwards [Z.contMDiff_base.continuous.continuousAt.preimage_mem_nhds constant] with x hx
    change standardCoordinate hy w (Z.base x) - standardCoordinate hy v (Z.base x) = d w at hx
    refine Prod.ext (add_zero _).symm ?_
    change standardCoordinate hy w (Z.base x) = standardCoordinate hy v (Z.base x) + d w
    rw [← hx, add_sub_cancel]
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have dv := (((Z.contMDiffOn_lift hy v).contMDiffAt
    ((Z.isOpen_liftDomain hy v).mem_nhds hz)).mdifferentiableAt h1).hasMFDerivAt
  have shift : HasMFDerivAt (manifoldModel (0 + 1 + n))
      𝓘(ℝ, (Fin (0 + 1) → ℝ) × (Fin n → ℝ))
      (fun _ : Z.total => ((0, d w) : (Fin (0 + 1) → ℝ) × (Fin n → ℝ))) z 0 :=
    hasMFDerivAt_const _ _
  have sum := (dv.add shift).congr_mfderiv (add_zero _)
  have e := (sum.congr_of_eventuallyEq shifted).mfderiv
  refine congrArg ((appendStab (0 + 1) n : ((Fin (0 + 1) → ℝ) × (Fin n → ℝ)) →L[ℝ]
    (Fin (0 + 1 + n) → ℝ)).comp) ?_
  exact e

theorem bijective_derivative (z : Z.total) : Bijective (Z.derivative hy z) :=
  (appendStab (0 + 1) n).bijective.comp
    (Z.bijective_mfderiv_lift hy _ (Z.mem_liftDomain_base hy z))

theorem continuous_derivative :
    Continuous fun p : TangentBundle (manifoldModel (0 + 1 + n)) Z.total =>
      Z.derivative hy p.proj p.2 := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  set v := Z.base p.proj with hv
  have Uo := Z.isOpen_liftDomain hy v
  have pU : p.proj ∈ Z.liftDomain hy v := Z.mem_liftDomain_base hy p.proj
  have c := (Z.contMDiffOn_lift hy v).continuousOn_tangentMapWithin (by simp) Uo.uniqueMDiffOn
  have proj := FiberBundle.continuous_proj (Fin (0 + 1 + n) → ℝ)
    (TangentSpace (manifoldModel (0 + 1 + n)) : Z.total → Type _)
  have near : Bundle.TotalSpace.proj ⁻¹' Z.liftDomain hy v ∈ 𝓝 p :=
    (Uo.preimage proj).mem_nhds pU
  have second := (continuous_snd.comp (tangentBundleModelSpaceHomeomorph
    𝓘(ℝ, (Fin (0 + 1) → ℝ) × (Fin n → ℝ))).continuous).continuousAt.comp (c.continuousAt near)
  refine ((appendStab (0 + 1) n).continuous.continuousAt.comp second).congr ?_
  filter_upwards [near] with q hq
  have e : mfderivWithin (manifoldModel (0 + 1 + n)) 𝓘(ℝ, (Fin (0 + 1) → ℝ) × (Fin n → ℝ))
      (Z.lift hy v) (Z.liftDomain hy v) q.proj =
      mfderiv (manifoldModel (0 + 1 + n)) 𝓘(ℝ, (Fin (0 + 1) → ℝ) × (Fin n → ℝ))
        (Z.lift hy v) q.proj := mfderivWithin_of_isOpen Uo hq
  rw [Z.derivative_eq hy v hq]
  change appendStab (0 + 1) n (mfderivWithin (manifoldModel (0 + 1 + n))
    𝓘(ℝ, (Fin (0 + 1) → ℝ) × (Fin n → ℝ)) (Z.lift hy v) (Z.liftDomain hy v) q.proj q.2) =
    appendStab (0 + 1) n (mfderiv (manifoldModel (0 + 1 + n))
      𝓘(ℝ, (Fin (0 + 1) → ℝ) × (Fin n → ℝ)) (Z.lift hy v) q.proj q.2)
  rw [e]

end ZeroCylinder

def pointCoefficient (n : ℕ) : Coefficient (0 + 1) n (equatorBand 0) where
  bundle :=
    { amb := 0
      rank := 0
      proj := ContinuousMap.const _ 0
      idem := fun _ => ContinuousLinearMap.comp_zero _
      finrank_range := fun _ => Module.finrank_zero_of_subsingleton }
  triv := ContinuousMap.const _ 0
  triv_proj _ _ := Subsingleton.elim (α := Fin 0 → ℝ) _ _
  bijOn_triv _ _ := ⟨fun _ _ => mem_univ _, fun _ _ _ _ _ => Subsingleton.elim (α := Fin 0 → ℝ) _ _,
    fun _ _ => ⟨0, Subsingleton.elim (α := Fin 0 → ℝ) _ _, Subsingleton.elim (α := Fin 0 → ℝ) _ _⟩⟩

theorem notMem_equatorBand_zero (u : HandleSphere (0 + 1)) : u ∉ equatorBand 0 := fun hu => by
  have h : |(u : EuclideanSpace ℝ (Fin (0 + 1))) 0| < Real.sin (Real.pi / 8) := hu
  have e : ‖(u : EuclideanSpace ℝ (Fin (0 + 1)))‖ = 1 := norm_coe_sphere _
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs] at e
  rw [e] at h
  have s := Real.sin_le (show 0 ≤ Real.pi / 8 by positivity)
  linarith [Real.pi_le_four]

instance isEmpty_zeroCollarDomain (n : ℕ) : IsEmpty (collarDomain (0 + 1) n (equatorBand 0)) :=
  ⟨fun a => notMem_equatorBand_zero _ a.2.1⟩

namespace ZeroCylinder

variable (Z : ZeroCylinder y) (hy : IsStandard y)

def framing (hy : IsStandard y) : StableFraming (manifoldModel (0 + 1 + n))
    ((pointCoefficient n).bundle.pullback (Z.targetMap hy)) 0 where
  toFun z := (Z.derivative hy z).prodMap (ContinuousLinearMap.id ℝ ((Fin 0 → ℝ) × (Fin 0 → ℝ)))
  continuous := ((Z.continuous_derivative hy).comp continuous_fst).prodMk continuous_snd
  apply_proj x v w u := by
    exact congrArg (fun a : Fin 0 → ℝ => ((Z.derivative hy x).prodMap
      (ContinuousLinearMap.id ℝ ((Fin 0 → ℝ) × (Fin 0 → ℝ)))) (v, a, u))
      (Subsingleton.elim (α := Fin 0 → ℝ) _ _)
  bijOn x := by
    have b : Bijective ((Z.derivative hy x).prodMap
        (ContinuousLinearMap.id ℝ ((Fin 0 → ℝ) × (Fin 0 → ℝ)))) :=
      (Z.bijective_derivative hy x).prodMap bijective_id
    refine ⟨fun _ _ => mem_univ _, b.1.injOn, fun q _ => ?_⟩
    obtain ⟨p, hp⟩ := b.2 q
    exact ⟨p, Subsingleton.elim (α := Fin 0 → ℝ) _ _, hp⟩

def emptyCollar (hy : IsStandard y) : Collar (Z.targetMap hy) (equatorBand 0) where
  toFun a := isEmptyElim a
  isLocalDiffeomorph a := isEmptyElim a
  eq_iff a _ := isEmptyElim a
  map_toFun a := isEmptyElim a
  range_toFun := by
    refine (range_eq_empty _).trans (eq_empty_of_forall_notMem fun z hz => ?_).symm
    obtain ⟨u, hu, -⟩ := hz
    exact notMem_equatorBand_zero u hu

def normalRep (hy : IsStandard y) : NormalRep (pointCoefficient n) where
  manifold := Z.total
  map := Z.targetMap hy
  norm_map x hx := (Z.mem_boundary_iff_norm hy x).1 hx
  collar := Z.emptyCollar hy
  stab := 0
  framing := Z.framing hy
  framing_collar a := isEmptyElim a

theorem range_end (hy : IsStandard y) (t : I) (ht : t = ⊥ ∨ t = ⊤)
    (T : Set (Target (0 + 1) n))
    (hT : ∀ (v : y.manifold) (s : I), s = ⊥ ∨ s = ⊤ → (Z.targetMap hy (Z.product (v, s)) ∈ T ↔
      s = t)) :
    range (fun v => Z.product (v, t)) =
      {p | p ∈ (manifoldModel (0 + 1 + n)).boundary Z.total ∧ Z.targetMap hy p ∈ T} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact ⟨(Z.boundary_iff _).2 ht, (hT v t ht).2 rfl⟩
  · rintro z ⟨hz, hzT⟩
    obtain ⟨⟨v, s⟩, rfl⟩ := Z.product.surjective z
    have hs := (Z.boundary_iff _).1 hz
    exact ⟨v, by rw [(hT v s hs).1 hzT]⟩

theorem reflected_point (w : EuclideanSpace ℝ (Fin 0)) :
    reflectedHemisphere w = WithLp.toLp 2 (fun _ => -1) ∧
      hemisphere w = WithLp.toLp 2 (fun _ => 1) := by
  have h : ‖w‖ = 0 := by rw [Subsingleton.elim w 0, norm_zero]
  constructor <;> refine PiLp.ext fun i => ?_ <;>
    rw [show i = Fin.last 0 from Subsingleton.elim (α := Fin 1) i _] <;>
    simp only [reflectedHemisphere, hemisphere, PiLp.toLp_apply, Fin.snoc_last, h, mul_zero,
      Real.cos_zero]

theorem map_end (hy : IsStandard y) (v : y.manifold) (s : I) (c : ℝ) (h : 2 * (s : ℝ) - 1 = c) :
    ((Z.targetMap hy (Z.product (v, s))).1 : EuclideanSpace ℝ (Fin (0 + 1))) =
        WithLp.toLp 2 (fun _ => c) ∧
      (Z.targetMap hy (Z.product (v, s))).2 = (y.map v).2 := by
  rw [Z.targetMap_product]
  exact ⟨congrArg (fun a : ℝ => WithLp.toLp 2 fun _ : Fin (0 + 1) => a) h, rfl⟩

theorem face_iff (hy : IsStandard y) (v : y.manifold) (s : I) (hs : s = ⊥ ∨ s = ⊤) :
    (Z.targetMap hy (Z.product (v, s)) ∈ lowerTarget 0 n ↔ s = ⊥) ∧
      (Z.targetMap hy (Z.product (v, s)) ∈ upperTarget 0 n ↔ s = ⊤) := by
  have n1 : ‖((Z.targetMap hy (Z.product (v, s))).1 : EuclideanSpace ℝ (Fin (0 + 1)))‖ = 1 :=
    (Z.mem_boundary_iff_norm hy _).1 ((Z.boundary_iff _).2 hs)
  have value : ((Z.targetMap hy (Z.product (v, s))).1 : EuclideanSpace ℝ (Fin (0 + 1)))
      (Fin.last 0) = 2 * (s : ℝ) - 1 := by
    rw [(Z.map_end hy v s _ rfl).1]
  have ne : (⊥ : I) ≠ ⊤ := bot_ne_top
  have low : Z.targetMap hy (Z.product (v, s)) ∈ lowerTarget 0 n ↔ 2 * (s : ℝ) - 1 ≤ 0 := by
    change (_ ∧ _) ↔ _
    rw [value]
    exact and_iff_right n1
  have up : Z.targetMap hy (Z.product (v, s)) ∈ upperTarget 0 n ↔ 0 ≤ 2 * (s : ℝ) - 1 := by
    change (_ ∧ _) ↔ _
    rw [value]
    exact and_iff_right n1
  rw [low, up]
  rcases hs with rfl | rfl
  · exact ⟨iff_of_true (by norm_num) rfl, iff_of_false (by norm_num) ne⟩
  · exact ⟨iff_of_false (by norm_num) ne.symm, iff_of_true (by norm_num) rfl⟩

theorem map_lower (hy : IsStandard y) (v : y.manifold) :
    ((Z.targetMap hy (Z.product (v, ⊥))).1 : EuclideanSpace ℝ (Fin (0 + 1))) =
        reflectedHemisphere ((y.map v).1 : EuclideanSpace ℝ (Fin 0)) ∧
      (Z.targetMap hy (Z.product (v, ⊥))).2 = (y.map v).2 := by
  rw [(reflected_point _).1]
  exact Z.map_end hy v ⊥ (-1) (by norm_num)

theorem map_upper (hy : IsStandard y) (v : y.manifold) :
    ((Z.targetMap hy (Z.product (v, ⊤))).1 : EuclideanSpace ℝ (Fin (0 + 1))) =
        hemisphere ((y.map v).1 : EuclideanSpace ℝ (Fin 0)) ∧
      (Z.targetMap hy (Z.product (v, ⊤))).2 = (y.map v).2 := by
  rw [(reflected_point _).2]
  exact Z.map_end hy v ⊤ 1 (by norm_num)

def cobordism (hy : IsStandard y) : Cobordism y y where
  data := ⟨pointCoefficient n, Z.normalRep hy⟩
  lower := ⟨fun v => Z.product (v, ⊥), Z.embedding ⊥ (Or.inl rfl),
    Z.range_end hy ⊥ (Or.inl rfl) _ fun v s hs => (Z.face_iff hy v s hs).1, Z.map_lower hy⟩
  upper := ⟨fun v => Z.product (v, ⊤), Z.embedding ⊤ (Or.inr rfl),
    Z.range_end hy ⊤ (Or.inr rfl) _ fun v s hs => (Z.face_iff hy v s hs).2, Z.map_upper hy⟩

def marking (hy : IsStandard y) : (Z.cobordism hy).Marking where
  lower v := Z.product (v, ⊥)
  upper v := Z.product (v, ⊤)
  isSmoothEmbedding_lower := Z.embedding ⊥ (Or.inl rfl)
  isSmoothEmbedding_upper := Z.embedding ⊤ (Or.inr rfl)
  range_lower := Z.range_end hy ⊥ (Or.inl rfl) _ fun v s hs => (Z.face_iff hy v s hs).1
  range_upper := Z.range_end hy ⊤ (Or.inr rfl) _ fun v s hs => (Z.face_iff hy v s hs).2
  map_lower := Z.map_lower hy
  map_upper := Z.map_upper hy

theorem exists_homotopyEquiv (hy : IsStandard y) :
    ∃ w : ContinuousMap.HomotopyEquiv (Z.cobordism hy).data.2.manifold (Target (0 + 1) n),
      ⇑w.toFun = (Z.cobordism hy).data.2.map :=
  ⟨(Z.targetHomeo hy).toHomotopyEquiv, rfl⟩

end ZeroCylinder

section Box

variable {r m s : ℕ} (C : CollarChart (q := m + 1) 0 n r s)

theorem zeroTorus_eq_iff (a b : (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1))) :
    torusMk (C.torusPoint a.1 a.2) = torusMk (C.torusPoint b.1 b.2) ∧
      CollarChart.heightBall (C.fiber a.2).2.1 = CollarChart.heightBall (C.fiber b.2).2.1 ↔
      torusMk a.1 = torusMk b.1 ∧ a.2 = b.2 := by
  constructor
  · rintro ⟨ht, hh⟩
    have height : (C.fiber a.2).2.1 = (C.fiber b.2).2.1 :=
      CollarChart.heightBall.injOn (by rw [CollarChart.heightBall_source]; exact mem_univ _)
        (by rw [CollarChart.heightBall_source]; exact mem_univ _) hh
    have circles : (C.fiber a.2).2.2 = (C.fiber b.2).2.2 := funext fun i => by
      have h := congrFun ht (C.torus (.inr i))
      change ((C.torusPoint a.1 a.2 (C.torus (.inr i)) : ℝ) : AddCircle (1 : ℝ)) =
        (C.torusPoint b.1 b.2 (C.torus (.inr i)) : AddCircle (1 : ℝ)) at h
      rw [CollarChart.torusPoint_inr, CollarChart.torusPoint_inr] at h
      exact CollarChart.circle_injective h
    refine ⟨funext fun i => ?_,
      C.fiber.injective (Prod.ext (Subsingleton.elim _ _) (Prod.ext height circles))⟩
    have h := congrFun ht (C.torus (.inl i))
    change ((C.torusPoint a.1 a.2 (C.torus (.inl i)) : ℝ) : AddCircle (1 : ℝ)) =
      (C.torusPoint b.1 b.2 (C.torus (.inl i)) : AddCircle (1 : ℝ)) at h
    rwa [CollarChart.torusPoint_inl, CollarChart.torusPoint_inl] at h
  · rintro ⟨ht, hx⟩
    refine ⟨funext fun i => ?_, by rw [hx]⟩
    change ((C.torusPoint a.1 a.2 i : ℝ) : AddCircle (1 : ℝ)) =
      (C.torusPoint b.1 b.2 i : AddCircle (1 : ℝ))
    obtain ⟨j, rfl⟩ := C.torus.surjective i
    rcases j with j | j
    · rw [CollarChart.torusPoint_inl, CollarChart.torusPoint_inl]
      exact congrFun ht j
    · rw [CollarChart.torusPoint_inr, CollarChart.torusPoint_inr, hx]

def shiftedPoint (c : Fin n → ℝ) (p : (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1))) :
    (Fin (0 + 1) → ℝ) × (Fin n → ℝ) :=
  (fun _ => 2 * CollarChart.heightBall (C.fiber p.2).2.1 - 1, C.torusPoint p.1 p.2 - c)

def unshiftedPoint (c : Fin n → ℝ) (a : (Fin (0 + 1) → ℝ) × (Fin n → ℝ)) :
    (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1)) :=
  (fun i => (a.2 + c) (C.torus (.inl i)), C.fiber.symm
    (0, CollarChart.heightBall.symm ((a.1 0 + 1) / 2),
      fun j => CollarChart.circleBall.symm ((a.2 + c) (C.torus (.inr j)))))

def shiftedRange (c : Fin n → ℝ) : Set ((Fin (0 + 1) → ℝ) × (Fin n → ℝ)) :=
  {a | (a.1 0 + 1) / 2 ∈ CollarChart.heightBall.target ∧
    ∀ j, (a.2 + c) (C.torus (.inr j)) ∈ CollarChart.circleBall.target}

theorem unshifted_shifted (c : Fin n → ℝ) (p : (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1))) :
    unshiftedPoint C c (shiftedPoint C c p) = p := by
  have h : (2 * CollarChart.heightBall (C.fiber p.2).2.1 - 1 + 1) / 2 =
      CollarChart.heightBall (C.fiber p.2).2.1 := by ring
  have e : C.torusPoint p.1 p.2 - c + c = C.torusPoint p.1 p.2 := sub_add_cancel _ _
  refine Prod.ext (funext fun i => ?_) (C.fiber.symm_apply_eq.2 ?_)
  · change (C.torusPoint p.1 p.2 - c + c) (C.torus (.inl i)) = p.1 i
    rw [e, CollarChart.torusPoint_inl]
  · refine Prod.ext (Subsingleton.elim _ _) (Prod.ext ?_ (funext fun j => ?_))
    · change CollarChart.heightBall.symm
        ((2 * CollarChart.heightBall (C.fiber p.2).2.1 - 1 + 1) / 2) = (C.fiber p.2).2.1
      rw [h]
      exact CollarChart.heightBall.left_inv
        (by rw [CollarChart.heightBall_source]; exact mem_univ _)
    · change CollarChart.circleBall.symm ((C.torusPoint p.1 p.2 - c + c) (C.torus (.inr j))) =
        (C.fiber p.2).2.2 j
      rw [e, CollarChart.torusPoint_inr]
      exact CollarChart.circleBall.left_inv
        (by rw [CollarChart.circleBall_source]; exact mem_univ _)

theorem shifted_unshifted (c : Fin n → ℝ) {a : (Fin (0 + 1) → ℝ) × (Fin n → ℝ)}
    (ha : a ∈ shiftedRange C c) : shiftedPoint C c (unshiftedPoint C c a) = a := by
  have f : C.fiber (unshiftedPoint C c a).2 = (0, CollarChart.heightBall.symm ((a.1 0 + 1) / 2),
      fun j => CollarChart.circleBall.symm ((a.2 + c) (C.torus (.inr j)))) :=
    C.fiber.apply_symm_apply _
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · change 2 * CollarChart.heightBall (C.fiber (unshiftedPoint C c a).2).2.1 - 1 = a.1 i
    rw [f, CollarChart.heightBall.right_inv ha.1,
      show i = 0 from Subsingleton.elim (α := Fin 1) i 0]
    ring
  · have t : C.torusPoint (unshiftedPoint C c a).1 (unshiftedPoint C c a).2 i = (a.2 + c) i := by
      obtain ⟨j, rfl⟩ := C.torus.surjective i
      rcases j with j | j
      · rw [CollarChart.torusPoint_inl]
        rfl
      · rw [CollarChart.torusPoint_inr, f]
        exact CollarChart.circleBall.right_inv (ha.2 j)
    change C.torusPoint (unshiftedPoint C c a).1 (unshiftedPoint C c a).2 i - c i = a.2 i
    rw [t, Pi.add_apply, add_sub_cancel_right]

theorem contDiff_shiftedPoint (c : Fin n → ℝ) : ContDiff ℝ ∞ (shiftedPoint C c) := by
  have fiber : ContDiff ℝ ∞ fun p : (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1)) =>
      C.fiber p.2 := C.fiber.contDiff.comp contDiff_snd
  have height : ContDiff ℝ ∞ CollarChart.heightBall := OpenPartialHomeomorph.contDiff_univBall
  have circle : ContDiff ℝ ∞ CollarChart.circleBall := OpenPartialHomeomorph.contDiff_univBall
  refine ContDiff.prodMk (contDiff_pi.2 fun _ => ?_) (contDiff_pi.2 fun i => ?_)
  · exact (contDiff_const.mul (height.comp fiber.snd.fst)).sub contDiff_const
  · obtain ⟨j, rfl⟩ := C.torus.surjective i
    rcases j with j | j
    · change ContDiff ℝ ∞ fun p : (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1)) =>
        C.torusPoint p.1 p.2 (C.torus (.inl j)) - c (C.torus (.inl j))
      simp only [CollarChart.torusPoint_inl]
      exact ((ContinuousLinearMap.proj j : (Fin r → ℝ) →L[ℝ] ℝ).contDiff.comp contDiff_fst).sub
        contDiff_const
    · change ContDiff ℝ ∞ fun p : (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1)) =>
        C.torusPoint p.1 p.2 (C.torus (.inr j)) - c (C.torus (.inr j))
      simp only [CollarChart.torusPoint_inr]
      exact (circle.comp ((ContinuousLinearMap.proj j : (Fin s → ℝ) →L[ℝ] ℝ).contDiff.comp
        fiber.snd.snd)).sub contDiff_const

theorem contDiffOn_unshiftedPoint (c : Fin n → ℝ) :
    ContDiffOn ℝ ∞ (unshiftedPoint C c) (shiftedRange C c) := by
  have coordinate (i : Fin n) : ContDiff ℝ ∞ fun a : (Fin (0 + 1) → ℝ) × (Fin n → ℝ) =>
      (a.2 + c) i :=
    ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).contDiff.comp contDiff_snd).add
      contDiff_const
  have time : ContDiff ℝ ∞ fun a : (Fin (0 + 1) → ℝ) × (Fin n → ℝ) => (a.1 0 + 1) / 2 :=
    (((ContinuousLinearMap.proj 0 : (Fin (0 + 1) → ℝ) →L[ℝ] ℝ).contDiff.comp contDiff_fst).add
      contDiff_const).div_const 2
  refine ContDiffOn.prodMk (contDiff_pi.2 fun i => coordinate _).contDiffOn ?_
  refine C.fiber.symm.contDiff.comp_contDiffOn
    (contDiffOn_const.prodMk (ContDiffOn.prodMk ?_ (contDiffOn_pi.2 fun j => ?_)))
  · refine OpenPartialHomeomorph.contDiffOn_univBall_symm.comp time.contDiffOn fun a ha => ?_
    have h := ha.1
    rwa [CollarChart.heightBall_target] at h
  · refine OpenPartialHomeomorph.contDiffOn_univBall_symm.comp
      (coordinate _).contDiffOn fun a ha => ?_
    have h := ha.2 j
    rwa [CollarChart.circleBall_target] at h

namespace ZeroCylinder

variable (Z : ZeroCylinder y) (hy : IsStandard y)

def box (p : (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1))) : Z.total :=
  Z.product ((zeroTorusHomeo hy).symm (torusMk (C.torusPoint p.1 p.2)),
    CollarChart.heightPoint (C.fiber p.2).2.1)

theorem targetMap_box (p : (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1))) :
    Z.targetMap hy (Z.box C hy p) = (timeDisc (CollarChart.heightPoint (C.fiber p.2).2.1),
      torusMk (C.torusPoint p.1 p.2)) := by
  rw [box, Z.targetMap_product]
  exact congrArg (Prod.mk _) ((zeroTorusHomeo hy).apply_symm_apply _)

theorem box_eq_iff (a b : (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1))) :
    Z.box C hy a = Z.box C hy b ↔ torusMk a.1 = torusMk b.1 ∧ a.2 = b.2 := by
  rw [← zeroTorus_eq_iff C]
  constructor
  · intro h
    have e := congrArg (Z.targetMap hy) h
    rw [Z.targetMap_box, Z.targetMap_box] at e
    have t := congrArg (fun s : I => (s : ℝ)) (bijective_timeDisc.1 (congrArg Prod.fst e))
    exact ⟨congrArg Prod.snd e, t⟩
  · rintro ⟨ht, hh⟩
    exact congrArg Z.product (Prod.ext (congrArg (zeroTorusHomeo hy).symm ht) (Subtype.ext hh))

theorem isLocalDiffeomorph_box : IsLocalDiffeomorph
    (𝓘(ℝ, Fin r → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))) (manifoldModel (0 + 1 + n)) ∞
    (Z.box C hy) := by
  intro p₀
  set v := (zeroTorusHomeo hy).symm (torusMk (C.torusPoint p₀.1 p₀.2)) with hv
  have spec := standardLift_spec hy v
  set c : Fin n → ℝ := C.torusPoint p₀.1 p₀.2 - standardCoordinate hy v v with hc
  have base₀ : torusMk (standardCoordinate hy v v) = torusMk (C.torusPoint p₀.1 p₀.2) :=
    ((spec.2.2.2.2.2.1 v spec.2.2.1).2.2).symm.trans
      ((zeroTorusHomeo hy).apply_symm_apply _)
  have shift (t : Fin n → ℝ) : torusMk (t - c) = torusMk t := by
    funext i
    have h := congrFun base₀ i
    change ((standardCoordinate hy v v i : ℝ) : AddCircle (1 : ℝ)) =
      (C.torusPoint p₀.1 p₀.2 i : AddCircle (1 : ℝ)) at h
    change ((t i - (C.torusPoint p₀.1 p₀.2 i - standardCoordinate hy v v i) : ℝ) :
      AddCircle (1 : ℝ)) = (t i : AddCircle (1 : ℝ))
    rw [AddCircle.coe_sub, AddCircle.coe_sub, h, sub_self, sub_zero]
  have value (p : (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1)))
      (hp : (shiftedPoint C c p).2 ∈ paramDomain hy v) :
      Z.box C hy p = Z.liftInverse hy v (shiftedPoint C c p) := by
    set w := (shiftedPoint C c p).2 with hw
    have mem := spec.2.2.2.2.2.2 w hp
    have first : (zeroTorusHomeo hy).symm (torusMk (C.torusPoint p.1 p.2)) =
        standardParam hy v w := by
      refine zeroTorusHomeo_symm hy _ _ ?_
      rw [(spec.2.2.2.2.2.1 _ mem.1).2.2, mem.2]
      exact shift _
    have m := CollarChart.heightBall_mem (C.fiber p.2).2.1
    have second : projIcc (0 : ℝ) 1 zero_le_one (((shiftedPoint C c p).1 0 + 1) / 2) =
        CollarChart.heightPoint (C.fiber p.2).2.1 := by
      change projIcc (0 : ℝ) 1 zero_le_one
        ((2 * CollarChart.heightBall (C.fiber p.2).2.1 - 1 + 1) / 2) = _
      rw [show (2 * CollarChart.heightBall (C.fiber p.2).2.1 - 1 + 1) / 2 =
        CollarChart.heightBall (C.fiber p.2).2.1 by ring,
        projIcc_of_mem zero_le_one ⟨by linarith [m.1], by linarith [m.2]⟩]
      rfl
    change Z.product _ = Z.product _
    rw [first, second]
  set S : Set ((Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1))) :=
    {p | (shiftedPoint C c p).2 ∈ paramDomain hy v} with hS
  set T : Set Z.total := Z.liftDomain hy v ∩ Z.lift hy v ⁻¹' shiftedRange C c with hT
  have So : IsOpen S :=
    spec.2.1.preimage (continuous_snd.comp (contDiff_shiftedPoint C c).continuous)
  have range : IsOpen (shiftedRange C c) := by
    have time : Continuous fun a : (Fin (0 + 1) → ℝ) × (Fin n → ℝ) => (a.1 0 + 1) / 2 :=
      (((continuous_apply 0).comp continuous_fst).add continuous_const).div_const 2
    rw [shiftedRange, ofPred_and, ofPred_forall]
    refine (CollarChart.heightBall.open_target.preimage time).inter (isOpen_iInter_of_finite
      fun j => CollarChart.circleBall.open_target.preimage ?_)
    exact ((continuous_apply _).comp continuous_snd).add continuous_const
  have To : IsOpen T :=
    (Z.contMDiffOn_lift hy v).continuousOn.isOpen_inter_preimage (Z.isOpen_liftDomain hy v) range
  have image (p) (hp : p ∈ S) : Z.base (Z.box C hy p) = standardParam hy v (shiftedPoint C c p).2 ∧
      Z.lift hy v (Z.box C hy p) = shiftedPoint C c p := by
    have m := CollarChart.heightBall_mem (C.fiber p.2).2.1
    have e : Z.product.symm (Z.box C hy p) = (standardParam hy v (shiftedPoint C c p).2,
        projIcc 0 1 zero_le_one (((shiftedPoint C c p).1 0 + 1) / 2)) := by
      rw [value p hp]
      exact Z.product.symm_apply_apply _
    have b : Z.base (Z.box C hy p) = standardParam hy v (shiftedPoint C c p).2 :=
      congrArg Prod.fst e
    refine ⟨b, Prod.ext (funext fun i => ?_) ?_⟩
    · have t : Z.time (Z.box C hy p) = CollarChart.heightBall (C.fiber p.2).2.1 := by
        change ((Z.product.symm (Z.product (_, CollarChart.heightPoint _))).2 : ℝ) = _
        rw [Z.product.symm_apply_apply]
        rfl
      change 2 * Z.time (Z.box C hy p) - 1 = 2 * CollarChart.heightBall (C.fiber p.2).2.1 - 1
      rw [t]
    · change standardCoordinate hy v (Z.base (Z.box C hy p)) = (shiftedPoint C c p).2
      rw [b]
      exact (spec.2.2.2.2.2.2 _ hp).2
  have inRange (p : (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1))) :
      shiftedPoint C c p ∈ shiftedRange C c := by
    refine ⟨?_, fun j => ?_⟩
    · have h : (2 * CollarChart.heightBall (C.fiber p.2).2.1 - 1 + 1) / 2 =
          CollarChart.heightBall (C.fiber p.2).2.1 := by ring
      change (2 * CollarChart.heightBall (C.fiber p.2).2.1 - 1 + 1) / 2 ∈ _
      rw [h]
      exact CollarChart.heightBall.map_source
        (by rw [CollarChart.heightBall_source]; exact mem_univ _)
    · change (C.torusPoint p.1 p.2 - c + c) (C.torus (.inr j)) ∈ _
      rw [sub_add_cancel, CollarChart.torusPoint_inr]
      exact CollarChart.circleBall.map_source
        (by rw [CollarChart.circleBall_source]; exact mem_univ _)
  have back (z) (hz : z ∈ T) : unshiftedPoint C c (Z.lift hy v z) ∈ S := by
    change (shiftedPoint C c (unshiftedPoint C c (Z.lift hy v z))).2 ∈ paramDomain hy v
    rw [shifted_unshifted C c hz.2]
    exact (spec.2.2.2.2.2.1 _ hz.1).1
  have forward : ContMDiffOn (𝓘(ℝ, Fin r → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))))
      (manifoldModel (0 + 1 + n)) ∞ (Z.box C hy) S := by
    have smooth : ContMDiff (𝓘(ℝ, Fin r → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))))
        𝓘(ℝ, (Fin (0 + 1) → ℝ) × (Fin n → ℝ)) ∞ (shiftedPoint C c) :=
      (contDiff_shiftedPoint C c).contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)
    refine ((Z.contMDiffOn_liftInverse hy v).comp smooth.contMDiffOn fun p hp => ?_).congr
      fun p hp => value p hp
    have m := CollarChart.heightBall_mem (C.fiber p.2).2.1
    refine ⟨?_, hp⟩
    change (2 * CollarChart.heightBall (C.fiber p.2).2.1 - 1 + 1) / 2 ∈ Icc (0 : ℝ) 1
    exact ⟨by linarith [m.1], by linarith [m.2]⟩
  have backward : ContMDiffOn (manifoldModel (0 + 1 + n))
      (𝓘(ℝ, Fin r → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))) ∞
      (fun z => unshiftedPoint C c (Z.lift hy v z)) T := by
    have h : ContMDiffOn (manifoldModel (0 + 1 + n))
        𝓘(ℝ, (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1))) ∞
        (unshiftedPoint C c ∘ Z.lift hy v) T :=
      (contDiffOn_unshiftedPoint C c).contMDiffOn.comp
        (s := T) ((Z.contMDiffOn_lift hy v).mono inter_subset_left) fun z hz => hz.2
    exact (contDiff_fst.contMDiff.comp_contMDiffOn h).prodMk
      (contDiff_snd.contMDiff.comp_contMDiffOn h)
  let Φ : PartialDiffeomorph (𝓘(ℝ, Fin r → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))))
      (manifoldModel (0 + 1 + n)) ((Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1))) Z.total ∞ :=
    { toFun := Z.box C hy
      invFun := fun z => unshiftedPoint C c (Z.lift hy v z)
      source := S
      target := T
      map_source' := fun p hp => by
        have h := image p hp
        refine ⟨?_, ?_⟩
        · change Z.base (Z.box C hy p) ∈ chartDomain hy v
          rw [h.1]
          exact (spec.2.2.2.2.2.2 _ hp).1
        · change Z.lift hy v (Z.box C hy p) ∈ shiftedRange C c
          rw [h.2]
          exact inRange p
      map_target' := back
      left_inv' := fun p hp => by
        rw [(image p hp).2, unshifted_shifted]
      right_inv' := fun z hz => by
        rw [value _ (back z hz), shifted_unshifted C c hz.2, Z.liftInverse_lift hy v hz.1]
      open_source := So
      open_target := To
      contMDiffOn_toFun := forward
      contMDiffOn_invFun := backward }
  refine Φ.isLocalDiffeomorphAt _ _ _ ?_
  change (shiftedPoint C c p₀).2 ∈ paramDomain hy v
  have e : (shiftedPoint C c p₀).2 = standardCoordinate hy v v := by
    change C.torusPoint p₀.1 p₀.2 - (C.torusPoint p₀.1 p₀.2 - standardCoordinate hy v v) = _
    exact sub_sub_cancel _ _
  rw [e]
  exact (spec.2.2.2.2.2.1 v spec.2.2.1).1

def normalBox (hd : r + (m + 1) = 0 + 1 + n) (M : CompactManifold.{0} (closedModel (m + 1)))
    (d : HomotopySphere.EvenSurgery.Closing.Disc M) (par : IsParallelizable d.exterior) :
    NormalBox (shrinkRep (Z.normalRep hy)) r m where
  dimension := hd
  manifold := M
  disc := d
  parallelizable := par
  box := Z.box C hy
  isLocalDiffeomorph_box := Z.isLocalDiffeomorph_box C hy
  box_eq_iff := Z.box_eq_iff C hy
  tube p := shrinkTarget (0 + 1) n (Z.targetMap hy (Z.box C hy p))
  continuous_tube := (shrinkTarget (0 + 1) n).continuous.comp
    ((Z.targetMap hy).continuous.comp
      (Z.isLocalDiffeomorph_box C hy).contMDiff.continuous)
  isOpenMap_tube := (shrinkTarget (0 + 1) n).isOpenMap.comp
    ((Z.targetHomeo hy).isOpenMap.comp
      (Z.isLocalDiffeomorph_box C hy).isLocalHomeomorph.isOpenMap)
  tube_eq_iff a b := ((shrinkTarget (0 + 1) n).injective.eq_iff.trans
    (Z.targetHomeo hy).injective.eq_iff).trans (Z.box_eq_iff C hy a b)
  map_box _ := rfl
  preimage _ _ h := (Z.targetHomeo hy).injective ((shrinkTarget (0 + 1) n).injective h)
  away _ := fun ⟨u, hu, _⟩ => notMem_equatorBand_zero u hu

theorem mem_outside_normalBox (hd : r + (m + 1) = 0 + 1 + n)
    (M : CompactManifold.{0} (closedModel (m + 1)))
    (d : HomotopySphere.EvenSurgery.Closing.Disc M) (par : IsParallelizable d.exterior)
    (q : Z.total) (hq : 15 / 16 ≤ ‖((Z.targetMap hy q).1 : EuclideanSpace ℝ (Fin (0 + 1)))‖) :
    q ∈ (Z.normalBox C hy hd M d par).outside := by
  rintro ⟨a, -, e⟩
  change Z.box C hy a = q at e
  rw [← e, Z.targetMap_box] at hq
  change 15 / 16 ≤ ‖(timeDisc (CollarChart.heightPoint (C.fiber a.2).2.1) :
    EuclideanSpace ℝ (Fin (0 + 1)))‖ at hq
  rw [norm_timeDisc] at hq
  change 15 / 16 ≤ |2 * CollarChart.heightBall (C.fiber a.2).2.1 - 1| at hq
  have m1 := CollarChart.heightBall_mem (C.fiber a.2).2.1
  have : |2 * CollarChart.heightBall (C.fiber a.2).2.1 - 1| < 15 / 16 :=
    abs_lt.2 ⟨by linarith [m1.1], by linarith [m1.2]⟩
  linarith

end ZeroCylinder

end Box

end Novikov.WallSurgery.Tori
