module

public import Novikov.Engulfing.Ends
public import Novikov.SmoothStructure.Basic
public import OAI.GeometricTopology.InvarianceOfDomain.Embeddings

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.Engulfing

section Domain

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X]

def interiorExtend (e : OpenPartialHomeomorph X H) : OpenPartialHomeomorph X E where
  toFun := e.extend I
  invFun := (e.extend I).symm
  source := e.source ∩ e.extend I ⁻¹' interior (range I)
  target := interior (range I) ∩ I.symm ⁻¹' e.target
  map_source' x hx := by
    refine ⟨hx.2, ?_⟩
    change I.symm (I (e x)) ∈ e.target
    rw [I.left_inv]
    exact e.map_source hx.1
  map_target' v hv := by
    refine ⟨e.map_target hv.2, ?_⟩
    change I (e (e.symm (I.symm v))) ∈ interior (range I)
    rw [e.right_inv hv.2, I.right_inv (interior_subset hv.1)]
    exact hv.1
  left_inv' x hx := by
    change e.symm (I.symm (I (e x))) = x
    rw [I.left_inv, e.left_inv hx.1]
  right_inv' v hv := by
    change I (e (e.symm (I.symm v))) = v
    rw [e.right_inv hv.2, I.right_inv (interior_subset hv.1)]
  open_source := (I.continuous.comp_continuousOn e.continuousOn).isOpen_inter_preimage
    e.open_source isOpen_interior
  open_target := isOpen_interior.inter (e.open_target.preimage I.continuous_symm)
  continuousOn_toFun := (I.continuous.comp_continuousOn e.continuousOn).mono inter_subset_left
  continuousOn_invFun := e.continuousOn_symm.comp I.continuous_symm.continuousOn fun _ hv => hv.2

variable [FiniteDimensional ℝ E] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

theorem extend_mem_interior (e : OpenPartialHomeomorph X H) (g : OpenPartialHomeomorph X V)
    (d : finrank ℝ V = finrank ℝ E) {z : X} (hz : z ∈ g.source) (he : z ∈ e.source) :
    e.extend I z ∈ interior (range I) := by
  set W := g.target ∩ g.symm ⁻¹' e.source with hW
  have Wo : IsOpen W := g.isOpen_inter_preimage_symm e.open_source
  have c : ContinuousOn (e.extend I) e.source := I.continuous.comp_continuousOn e.continuousOn
  have fc : ContinuousOn (e.extend I ∘ g.symm) W :=
    c.comp (g.continuousOn_symm.mono inter_subset_left) fun v hv => hv.2
  have fi : InjOn (e.extend I ∘ g.symm) W := by
    intro v hv v' hv' h
    have h1 : e (g.symm v) = e (g.symm v') := I.injective h
    exact g.symm.injOn hv.1 hv'.1 (e.injOn hv.2 hv'.2 h1)
  have o := OAI.GeometricTopology.InvarianceOfDomain.open_eqdim d fc fi Wo
  have sub : (e.extend I ∘ g.symm) '' W ⊆ range I := by
    rintro _ ⟨v, -, rfl⟩
    exact mem_range_self (e (g.symm v))
  refine interior_maximal sub o ⟨g z, ⟨g.map_source hz, ?_⟩, ?_⟩
  · change g.symm (g z) ∈ e.source
    rwa [g.left_inv hz]
  · change e.extend I (g.symm (g z)) = e.extend I z
    rw [g.left_inv hz]

theorem image_mem_nhds_of_interior (e : OpenPartialHomeomorph X H) {g : X → V} {U : Set X}
    (hU : IsOpen U) (hc : ContinuousOn g U) (hi : InjOn g U) (d : finrank ℝ E = finrank ℝ V)
    {z : X} (hz : z ∈ U) (he : z ∈ e.source) (h : e.extend I z ∈ interior (range I)) :
    g '' U ∈ 𝓝 (g z) := by
  set W := interior (range I) ∩ I.symm ⁻¹' (e.target ∩ e.symm ⁻¹' U) with hW
  have Wo : IsOpen W :=
    isOpen_interior.inter ((e.isOpen_inter_preimage_symm hU).preimage I.continuous_symm)
  have fc : ContinuousOn (fun v => g (e.symm (I.symm v))) W :=
    hc.comp (e.continuousOn_symm.comp I.continuous_symm.continuousOn fun v hv => hv.2.1)
      fun v hv => hv.2.2
  have fi : InjOn (fun v => g (e.symm (I.symm v))) W := by
    intro v hv v' hv' hh
    have h1 := hi hv.2.2 hv'.2.2 hh
    have h2 := e.symm.injOn hv.2.1 hv'.2.1 h1
    rw [← I.right_inv (interior_subset hv.1), ← I.right_inv (interior_subset hv'.1), h2]
  have o := OAI.GeometricTopology.InvarianceOfDomain.open_eqdim d fc fi Wo
  have back : e.symm (I.symm (e.extend I z)) = z := by
    change e.symm (I.symm (I (e z))) = z
    rw [I.left_inv, e.left_inv he]
  refine mem_of_superset (o.mem_nhds ⟨e.extend I z, ⟨h, ?_, ?_⟩, ?_⟩)
    (image_subset_iff.2 fun v hv => mem_image_of_mem g hv.2.2)
  · change I.symm (I (e z)) ∈ e.target
    rw [I.left_inv]
    exact e.map_source he
  · change e.symm (I.symm (e.extend I z)) ∈ U
    rwa [back]
  · exact congrArg g back

end Domain

abbrev TopSpace (q : ℕ) := (Fin q → ℝ) × ℝ

abbrev InSpace (q : ℕ) := TopSpace q × ℝ

abbrev totalModel (q : ℕ) := ((manifoldModel q).prod 𝓘(ℝ, ℝ)).prod (𝓡∂ 1)

abbrev TotalH (q : ℕ) := ModelProd (ModelProd (ManifoldHalfSpace q) ℝ) (EuclideanHalfSpace 1)

abbrev TotalE (q : ℕ) := ((Fin q → ℝ) × ℝ) × EuclideanSpace ℝ (Fin 1)

theorem finrank_topSpace (q : ℕ) : finrank ℝ (TopSpace q) = q + 1 := by
  rw [finrank_prod, finrank_fin_fun, finrank_self]

theorem finrank_inSpace (q : ℕ) : finrank ℝ (InSpace q) = q + 2 := by
  rw [finrank_prod, finrank_topSpace, finrank_self]

theorem finrank_totalE (q : ℕ) : finrank ℝ (TotalE q) = q + 2 := by
  rw [finrank_prod, finrank_prod, finrank_fin_fun, finrank_self, finrank_euclideanSpace_fin]

def zeroIndex {q : ℕ} (hq : 0 < q) : Fin q := ⟨0, hq⟩

theorem range_manifoldModel {q : ℕ} (hq : 0 < q) :
    range (manifoldModel q) = (fun v : Fin q → ℝ => v (zeroIndex hq)) ⁻¹' Ici 0 := by
  have h : range (manifoldModel q) = range (Subtype.val : ManifoldHalfSpace q → Fin q → ℝ) := rfl
  rw [h, Subtype.range_coe_subtype]
  ext v
  refine ⟨fun hv => hv (zeroIndex hq) rfl, fun hv i hi => ?_⟩
  have e : i = zeroIndex hq := Fin.ext hi
  exact e ▸ hv

theorem mem_interior_range_manifoldModel {q : ℕ} (hq : 0 < q) (v : Fin q → ℝ) :
    v ∈ interior (range (manifoldModel q)) ↔ 0 < v (zeroIndex hq) := by
  have o : IsOpenMap (fun v : Fin q → ℝ => v (zeroIndex hq)) :=
    isOpenMap_eval (zeroIndex hq)
  rw [range_manifoldModel hq, ← o.preimage_interior_eq_interior_preimage
    (continuous_apply _), interior_Ici]
  rfl

theorem range_totalModel (q : ℕ) :
    range (totalModel q) = (range (manifoldModel q) ×ˢ univ) ×ˢ range (𝓡∂ 1) := by
  have h : ⇑(totalModel q) = Prod.map (Prod.map (manifoldModel q) id) (𝓡∂ 1) := rfl
  rw [h, range_prodMap, range_prodMap, range_id]

theorem mem_interior_range_totalModel {q : ℕ} (hq : 0 < q) (v : TotalE q) :
    v ∈ interior (range (totalModel q)) ↔ 0 < v.1.1 (zeroIndex hq) ∧ 0 < v.2 0 := by
  rw [range_totalModel, interior_prod_eq, interior_prod_eq, interior_univ, mem_prod, mem_prod,
    mem_interior_range_manifoldModel hq, range_modelWithCornersEuclideanHalfSpace,
    interior_halfSpace]
  simp

theorem mem_range_totalModel {q : ℕ} (hq : 0 < q) (v : TotalE q) :
    v ∈ range (totalModel q) ↔ 0 ≤ v.1.1 (zeroIndex hq) ∧ 0 ≤ v.2 0 := by
  rw [range_totalModel, mem_prod, mem_prod, range_manifoldModel hq,
    range_modelWithCornersEuclideanHalfSpace]
  simp

section Interior

variable (q : ℕ) (M : Type*) [TopologicalSpace M]

def euclideanPart : Opens M :=
  ⟨{x | ∃ g : OpenPartialHomeomorph M (Fin q → ℝ), x ∈ g.source},
    isOpen_iff_forall_mem_open.2 fun _ ⟨g, hg⟩ =>
      ⟨g.source, fun _ hy => ⟨g, hy⟩, g.open_source, hg⟩⟩

variable {q M} [ChartedSpace (ManifoldHalfSpace q) M]

theorem mem_euclideanPart_iff (x : M) :
    x ∈ euclideanPart q M ↔ x ∉ (manifoldModel q).boundary M := by
  have mem : extChartAt (manifoldModel q) x x ∈ range (manifoldModel q) := mem_range_self _
  have closed : IsClosed (range (manifoldModel q)) := (manifoldModel q).isClosed_range
  change _ ↔ extChartAt (manifoldModel q) x x ∉ frontier (range (manifoldModel q))
  rw [closed.frontier_eq]
  constructor
  · rintro ⟨g, hg⟩ h
    exact h.2 (extend_mem_interior (manifoldModel q) (chartAt (ManifoldHalfSpace q) x) g rfl hg
      (mem_chart_source _ x))
  · intro h
    have hi : extChartAt (manifoldModel q) x x ∈ interior (range (manifoldModel q)) := by
      by_contra hn
      exact h ⟨mem, hn⟩
    exact ⟨interiorExtend (manifoldModel q) (chartAt _ x), mem_chart_source _ x, hi⟩

end Interior

variable {q : ℕ} {M : Type*} [TopologicalSpace M] {X : Type*} [TopologicalSpace X]
  [ChartedSpace (TotalH q) X] (hq : 0 < q) (p : X ≃ₜ (M × ℝ) × unitInterval)

def CornerFree (hq : 0 < q) (p : X ≃ₜ (M × ℝ) × unitInterval) : Prop :=
  ∀ z : X, (p z).1.1 ∈ euclideanPart q M → ∀ e ∈ atlas (TotalH q) X, z ∈ e.source →
    ¬ ((e.extend (totalModel q) z).1.1 (zeroIndex hq) = 0 ∧
      (e.extend (totalModel q) z).2 0 = 0)

def iooChart : OpenPartialHomeomorph unitInterval ℝ where
  toFun := (↑)
  invFun := projIcc 0 1 zero_le_one
  source := (↑) ⁻¹' Ioo (0 : ℝ) 1
  target := Ioo 0 1
  map_source' _ hx := by exact hx
  map_target' y hy := by
    change (projIcc (0 : ℝ) 1 zero_le_one y : ℝ) ∈ Ioo (0 : ℝ) 1
    rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hy)]
    exact hy
  left_inv' x _ := projIcc_val zero_le_one x
  right_inv' y hy := by
    change (projIcc (0 : ℝ) 1 zero_le_one y : ℝ) = y
    rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hy)]
  open_source := isOpen_Ioo.preimage continuous_subtype_val
  open_target := isOpen_Ioo
  continuousOn_toFun := continuous_subtype_val.continuousOn
  continuousOn_invFun := continuous_projIcc.continuousOn

include p in
omit [ChartedSpace (TotalH q) X] in
theorem interior_of_mem_Ioo (z : X) (hx : (p z).1.1 ∈ euclideanPart q M)
    (ht : ((p z).2 : ℝ) ∈ Ioo (0 : ℝ) 1) {e : OpenPartialHomeomorph X (TotalH q)}
    (he : z ∈ e.source) : e.extend (totalModel q) z ∈ interior (range (totalModel q)) := by
  obtain ⟨g, hg⟩ := hx
  refine extend_mem_interior (totalModel q) e
    (p.toOpenPartialHomeomorph.trans ((g.prod (OpenPartialHomeomorph.refl ℝ)).prod iooChart))
    ?_ ?_ he
  · rw [finrank_inSpace, finrank_totalE]
  · exact ⟨mem_univ _, ⟨hg, mem_univ _⟩, ht⟩

include p in
omit [ChartedSpace (TotalH q) X] in
theorem not_interior_of_eq_one (z : X) (hx : (p z).1.1 ∈ euclideanPart q M)
    (ht : ((p z).2 : ℝ) = 1) {e : OpenPartialHomeomorph X (TotalH q)} (he : z ∈ e.source) :
    e.extend (totalModel q) z ∉ interior (range (totalModel q)) := by
  intro h
  obtain ⟨g, hg⟩ := hx
  set f : X → InSpace q := fun z => ((g (p z).1.1, (p z).1.2), ((p z).2 : ℝ)) with hf
  set U : Set X := {z | (p z).1.1 ∈ g.source} with hU
  have Uo : IsOpen U := g.open_source.preimage
    (continuous_fst.comp (continuous_fst.comp p.continuous))
  have fc : ContinuousOn f U := by
    refine ((g.continuousOn.comp (continuous_fst.comp (continuous_fst.comp
      p.continuous)).continuousOn fun _ h => h).prodMk ?_).prodMk ?_
    · exact (continuous_snd.comp (continuous_fst.comp p.continuous)).continuousOn
    · exact (continuous_subtype_val.comp (continuous_snd.comp p.continuous)).continuousOn
  have fi : InjOn f U := by
    intro a ha b hb hab
    simp only [hf, Prod.mk.injEq] at hab
    refine p.injective (Prod.ext (Prod.ext (g.injOn ha hb hab.1.1) hab.1.2)
      (Subtype.ext hab.2))
  have n := image_mem_nhds_of_interior (totalModel q) e Uo fc fi
    (by rw [finrank_totalE, finrank_inSpace]) (show z ∈ U from hg) he h
  obtain ⟨r, r0, hr⟩ := Metric.mem_nhds_iff.1 n
  have near : ((f z).1, (f z).2 + r / 2) ∈ ball (f z) r := by
    rw [mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
    change max 0 |(f z).2 + r / 2 - (f z).2| < r
    rw [add_sub_cancel_left, abs_of_pos (half_pos r0)]
    exact max_lt r0 (half_lt_self r0)
  obtain ⟨w, -, hw⟩ := hr near
  have h2 := congrArg Prod.snd hw
  change ((p w).2 : ℝ) = ((p z).2 : ℝ) + r / 2 at h2
  have := (p w).2.2.2
  linarith

structure FaceChart (q : ℕ) [ChartedSpace (TotalH q) X] (p : X ≃ₜ (M × ℝ) × unitInterval) where
  base : Set (TopSpace q)
  height : ℝ
  inc : InSpace q → X
  proj : X → InSpace q
  dom : Set X
  isOpen_base : IsOpen base
  height_pos : 0 < height
  isOpen_dom : IsOpen dom
  mapsTo_proj : MapsTo proj dom (base ×ˢ Ico 0 height)
  mapsTo_inc : MapsTo inc (base ×ˢ Ico 0 height) dom
  inc_proj : ∀ z ∈ dom, inc (proj z) = z
  proj_inc : ∀ v ∈ base ×ˢ Ico 0 height, proj (inc v) = v
  smooth_inc : ContMDiffOn 𝓘(ℝ, InSpace q) (totalModel q) ∞ inc (base ×ˢ Ico 0 height)
  smooth_proj : ContMDiffOn (totalModel q) 𝓘(ℝ, InSpace q) ∞ proj dom
  face : ∀ z ∈ dom, (p z).1.1 ∈ euclideanPart q M ∧ 0 < ((p z).2 : ℝ) ∧
    (((p z).2 : ℝ) = 1 ↔ (proj z).2 = 0)

def lineEquiv : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] ℝ :=
  (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).trans (LinearEquiv.funUnique (Fin 1) ℝ ℝ)

def flatEquiv (q : ℕ) : TotalE q ≃ₗ[ℝ] InSpace q :=
  (LinearEquiv.refl ℝ (TopSpace q)).prodCongr lineEquiv

def swapEquiv (i : Fin q) : InSpace q ≃ₗ[ℝ] InSpace q :=
  LinearEquiv.ofInvolutive
    { toFun := fun v => ((update v.1.1 i v.2, v.1.2), v.1.1 i)
      map_add' := fun a b => by
        refine Prod.ext (Prod.ext (funext fun j => ?_) rfl) rfl
        by_cases h : j = i
        · subst h
          simp
        · simp [h]
      map_smul' := fun c a => by
        refine Prod.ext (Prod.ext (funext fun j => ?_) rfl) rfl
        by_cases h : j = i
        · subst h
          simp
        · simp [h] }
    fun v => by
      refine Prod.ext (Prod.ext (funext fun j => ?_) rfl) ?_
      · by_cases h : j = i
        · subst h
          simp
        · simp
      · simp

variable [IsManifold (totalModel q) ∞ X]

include hq in
theorem exists_faceChart (hc : CornerFree hq p) (z0 : X)
    (hx0 : (p z0).1.1 ∈ euclideanPart q M) (ht0 : ((p z0).2 : ℝ) = 1) :
    ∃ c : FaceChart q p, z0 ∈ c.dom := by
  set e := chartAt (TotalH q) z0 with he
  set K := totalModel q with hK
  have eat : e ∈ atlas (TotalH q) X := chart_mem_atlas _ z0
  have emax : e ∈ IsManifold.maximalAtlas K ∞ X := IsManifold.chart_mem_maximalAtlas z0
  have z0e : z0 ∈ e.source := mem_chart_source _ z0
  set i := zeroIndex hq with hi
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : TotalE q ≃L[ℝ] InSpace q, ∀ v : TotalE q,
      (0 ≤ (Λ v).2 ∧ 0 ≤ (Λ v).1.1 i ↔ 0 ≤ v.1.1 i ∧ 0 ≤ v.2 0) ∧
      (0 < (Λ v).2 ∧ 0 < (Λ v).1.1 i ↔ 0 < v.1.1 i ∧ 0 < v.2 0) ∧
      ((Λ v).2 = 0 ∧ (Λ v).1.1 i = 0 ↔ v.1.1 i = 0 ∧ v.2 0 = 0) ∧
      (v = e.extend K z0 → v.1.1 i = 0 → (Λ v).2 = 0) ∧
      (v = e.extend K z0 → v.1.1 i ≠ 0 → (Λ v).2 = v.2 0 ∧ (Λ v).1.1 i = v.1.1 i) := by
    by_cases a : (e.extend K z0).1.1 i = 0
    · refine ⟨((flatEquiv q).trans (swapEquiv i)).toContinuousLinearEquiv, fun v => ?_⟩
      have h1 : (((flatEquiv q).trans (swapEquiv i)).toContinuousLinearEquiv v).2 = v.1.1 i := rfl
      have h2 : (((flatEquiv q).trans (swapEquiv i)).toContinuousLinearEquiv v).1.1 i
          = v.2 0 := by
        change update v.1.1 i (v.2 0) i = v.2 0
        exact update_self _ _ _
      rw [h1, h2]
      exact ⟨Iff.rfl, Iff.rfl, Iff.rfl, fun _ h => h,
        fun hv h => absurd (hv ▸ a) h⟩
    · refine ⟨(flatEquiv q).toContinuousLinearEquiv, fun v => ?_⟩
      have h1 : ((flatEquiv q).toContinuousLinearEquiv v).2 = v.2 0 := rfl
      have h2 : ((flatEquiv q).toContinuousLinearEquiv v).1.1 i = v.1.1 i := rfl
      rw [h1, h2]
      exact ⟨and_comm, and_comm, and_comm, fun hv h => absurd (hv ▸ h) a,
        fun _ _ => ⟨rfl, rfl⟩⟩
  set G : X → InSpace q := fun z => Λ (e.extend K z) with hG
  have Gc : ContinuousOn G e.source :=
    Λ.continuous.comp_continuousOn (K.continuous.comp_continuousOn e.continuousOn)
  have nonneg : ∀ z, 0 ≤ (G z).2 ∧ 0 ≤ (G z).1.1 i := fun z =>
    ((hΛ _).1).2 ((mem_range_totalModel hq _).1 (mem_range_self _))
  have iooInt : ∀ z ∈ e.source, (p z).1.1 ∈ euclideanPart q M → ((p z).2 : ℝ) ∈ Ioo (0 : ℝ) 1 →
      0 < (G z).2 ∧ 0 < (G z).1.1 i := fun z hz hx ht =>
    ((hΛ _).2.1).2 ((mem_interior_range_totalModel hq _).1
      (interior_of_mem_Ioo p z hx ht hz))
  have oneInt : ∀ z ∈ e.source, (p z).1.1 ∈ euclideanPart q M → ((p z).2 : ℝ) = 1 →
      ¬ (0 < (G z).2 ∧ 0 < (G z).1.1 i) := fun z hz hx ht h =>
    not_interior_of_eq_one p z hx ht hz
      ((mem_interior_range_totalModel hq _).2 (((hΛ _).2.1).1 h))
  have notBoth : ∀ z ∈ e.source, (p z).1.1 ∈ euclideanPart q M →
      ¬ ((G z).2 = 0 ∧ (G z).1.1 i = 0) := fun z hz hx h =>
    hc z hx e eat hz (((hΛ _).2.2.1).1 h)
  have d0 : (G z0).2 = 0 := by
    by_cases a : (e.extend K z0).1.1 i = 0
    · exact (hΛ _).2.2.2.1 rfl a
    · obtain ⟨b1, b2⟩ := (hΛ _).2.2.2.2 rfl a
      have pos : 0 < (e.extend K z0).1.1 i :=
        lt_of_le_of_ne ((mem_range_totalModel hq _).1 (mem_range_self _)).1 (Ne.symm a)
      have oi := oneInt z0 z0e hx0 ht0
      by_contra hn
      exact oi ⟨lt_of_le_of_ne (nonneg z0).1 (Ne.symm hn), by
        change 0 < (Λ (e.extend K z0)).1.1 i
        rw [b2]
        exact pos⟩
  have o0 : 0 < (G z0).1.1 i :=
    lt_of_le_of_ne (nonneg z0).2 fun h => notBoth z0 z0e hx0 ⟨d0, h.symm⟩
  set W : Set X := (e.source ∩ G ⁻¹' {v | 0 < v.1.1 i}) ∩
    {z | (p z).1.1 ∈ euclideanPart q M ∧ 0 < ((p z).2 : ℝ)} with hW
  have coord : Continuous fun v : InSpace q => v.1.1 i :=
    (continuous_apply i).comp (continuous_fst.comp continuous_fst)
  have Wo : IsOpen W := by
    refine (Gc.isOpen_inter_preimage e.open_source (isOpen_lt continuous_const coord)).inter
      (IsOpen.inter ?_ ?_)
    · exact (euclideanPart q M).isOpen.preimage
        (continuous_fst.comp (continuous_fst.comp p.continuous))
    · exact isOpen_lt continuous_const
        (continuous_subtype_val.comp (continuous_snd.comp p.continuous))
  have z0W : z0 ∈ W := ⟨⟨z0e, o0⟩, hx0, by rw [ht0]; exact one_pos⟩
  set κ : InSpace q → X := fun v => e.symm (K.symm (Λ.symm v)) with hκ
  set T : Set (InSpace q) := ((fun v => K.symm (Λ.symm v)) ⁻¹' (e.target ∩ e.symm ⁻¹' W)) ∩
    {v | 0 < v.1.1 i} with hT
  have To : IsOpen T := ((e.isOpen_inter_preimage_symm Wo).preimage
    (K.continuous_symm.comp Λ.symm.continuous)).inter (isOpen_lt continuous_const coord)
  have back : ∀ z ∈ e.source, K.symm (Λ.symm (G z)) = e z := fun z hz => by
    change K.symm (Λ.symm (Λ (K (e z)))) = e z
    rw [Λ.symm_apply_apply, K.left_inv]
  have inT : G z0 ∈ T := by
    refine ⟨?_, o0⟩
    change K.symm (Λ.symm (G z0)) ∈ e.target ∩ e.symm ⁻¹' W
    rw [back z0 z0e]
    refine ⟨e.map_source z0e, ?_⟩
    change e.symm (e z0) ∈ W
    rwa [e.left_inv z0e]
  have eG0 : ((G z0).1, (0 : ℝ)) = G z0 := Prod.ext rfl d0.symm
  obtain ⟨B, J, Bo, Jo, hB, hJ, sub⟩ := isOpen_prod_iff.1 To (G z0).1 0 (eG0 ▸ inT)
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 Jo 0 hJ
  have key : ∀ v ∈ B ×ˢ Ico 0 ε, κ v ∈ W ∧ G (κ v) = v ∧ K (e (κ v)) = Λ.symm v ∧
      κ v ∈ e.source := by
    intro v hv
    have vT : v ∈ T := sub ⟨hv.1, hε (by
      rw [mem_ball, Real.dist_0_eq_abs, abs_of_nonneg hv.2.1]
      exact hv.2.2)⟩
    have rg : Λ.symm v ∈ range K := by
      refine (mem_range_totalModel hq _).2 (((hΛ _).1).1 ?_)
      rw [Λ.apply_symm_apply]
      exact ⟨hv.2.1, (show 0 < v.1.1 i from vT.2).le⟩
    have tg : K.symm (Λ.symm v) ∈ e.target := vT.1.1
    have src : κ v ∈ e.source := e.map_target tg
    have val : K (e (κ v)) = Λ.symm v := by
      change K (e (e.symm (K.symm (Λ.symm v)))) = Λ.symm v
      rw [e.right_inv tg, K.right_inv rg]
    refine ⟨vT.1.2, ?_, val, src⟩
    change Λ (K (e (κ v))) = v
    rw [val, Λ.apply_symm_apply]
  set D : Set X := W ∩ G ⁻¹' (B ×ˢ Ioo (-ε) ε) with hD
  have Do : IsOpen D :=
    (Gc.mono fun z hz => hz.1.1).isOpen_inter_preimage Wo (Bo.prod isOpen_Ioo)
  have mp : MapsTo G D (B ×ˢ Ico 0 ε) := fun z hz => ⟨hz.2.1, (nonneg z).1, hz.2.2.2⟩
  have mi : MapsTo κ (B ×ˢ Ico 0 ε) D := fun v hv => by
    refine ⟨(key v hv).1, ?_⟩
    rw [mem_preimage, (key v hv).2.1]
    exact ⟨hv.1, by linarith [hv.2.1], hv.2.2⟩
  have ip : ∀ z ∈ D, κ (G z) = z := fun z hz => by
    change e.symm (K.symm (Λ.symm (G z))) = z
    rw [back z hz.1.1.1, e.left_inv hz.1.1.1]
  have si : ContMDiffOn 𝓘(ℝ, InSpace q) K ∞ κ (B ×ˢ Ico 0 ε) := by
    have lin : ContMDiff 𝓘(ℝ, InSpace q) 𝓘(ℝ, TotalE q) ∞ Λ.symm :=
      Λ.symm.contDiff.contMDiff
    refine (contMDiffOn_extend_symm emax).comp lin.contMDiffOn fun v hv => ?_
    exact ⟨e (κ v), e.map_source (key v hv).2.2.2, (key v hv).2.2.1⟩
  have sp : ContMDiffOn K 𝓘(ℝ, InSpace q) ∞ G D := by
    have lin : ContMDiff 𝓘(ℝ, TotalE q) 𝓘(ℝ, InSpace q) ∞ Λ := Λ.contDiff.contMDiff
    exact lin.comp_contMDiffOn
      ((OpenPartialHomeomorph.contMDiffOn_extend emax).mono fun z hz => hz.1.1.1)
  have fc : ∀ z ∈ D, (p z).1.1 ∈ euclideanPart q M ∧ 0 < ((p z).2 : ℝ) ∧
      (((p z).2 : ℝ) = 1 ↔ (G z).2 = 0) := by
    intro z hz
    obtain ⟨⟨⟨hze, hzo⟩, hzx, hzt⟩, -⟩ := hz
    refine ⟨hzx, hzt, fun h => ?_, fun h => ?_⟩
    · by_contra hn
      exact oneInt z hze hzx h ⟨lt_of_le_of_ne (nonneg z).1 (Ne.symm hn), hzo⟩
    · by_contra hn
      have := iooInt z hze hzx ⟨hzt, lt_of_le_of_ne (p z).2.2.2 hn⟩
      rw [h] at this
      exact lt_irrefl _ this.1
  refine ⟨⟨B, ε, κ, G, D, Bo, ε0, Do, mp, mi, ip, fun v hv => (key v hv).2.1, si, sp, fc⟩,
    z0W, ?_⟩
  rw [mem_preimage]
  refine ⟨hB, ?_⟩
  rw [d0]
  exact ⟨by linarith, ε0⟩

omit [ChartedSpace (TotalH q) X] [IsManifold (totalModel q) ∞ X] in
def topPoint (p : X ≃ₜ (M × ℝ) × unitInterval) (u : euclideanPart q M × ℝ) : X :=
  p.symm (((u.1 : M), u.2), 1)

omit [ChartedSpace (TotalH q) X] [IsManifold (totalModel q) ∞ X] in
theorem isInducing_topPoint (p : X ≃ₜ (M × ℝ) × unitInterval) :
    IsInducing (topPoint (q := q) p) := by
  have h : IsEmbedding fun u : euclideanPart q M × ℝ => ((u.1 : M), u.2) :=
    IsEmbedding.subtypeVal.prodMap IsEmbedding.id
  exact (p.symm.isEmbedding.comp ((isEmbedding_prodMkLeft 1).comp h)).isInducing

omit [ChartedSpace (TotalH q) X] [IsManifold (totalModel q) ∞ X] in
theorem apply_topPoint (u : euclideanPart q M × ℝ) :
    p (topPoint p u) = (((u.1 : M), u.2), 1) := p.apply_symm_apply _

omit [ChartedSpace (TotalH q) X] [IsManifold (totalModel q) ∞ X] in
theorem eq_topPoint (z : X) (hx : (p z).1.1 ∈ euclideanPart q M) (ht : ((p z).2 : ℝ) = 1) :
    topPoint p (⟨(p z).1.1, hx⟩, (p z).1.2) = z := by
  have h1 : (p z).2 = 1 := Subtype.ext ht
  exact p.symm_apply_eq.2 (Prod.ext rfl h1.symm)

section Top

variable {p}

open Classical in
def FaceChart.chart (c : FaceChart q p) (w : euclideanPart q M × ℝ) :
    OpenPartialHomeomorph (euclideanPart q M × ℝ) (TopSpace q) where
  toFun u := (c.proj (topPoint p u)).1
  invFun y := if h : (p (c.inc (y, 0))).1.1 ∈ euclideanPart q M then
    (⟨(p (c.inc (y, 0))).1.1, h⟩, (p (c.inc (y, 0))).1.2) else w
  source := topPoint p ⁻¹' c.dom
  target := c.base
  map_source' u hu := (c.mapsTo_proj hu).1
  map_target' y hy := by
    have h0 : (y, (0 : ℝ)) ∈ c.base ×ˢ Ico 0 c.height := ⟨hy, le_rfl, c.height_pos⟩
    have hd := c.mapsTo_inc h0
    have hf := c.face _ hd
    have t1 : ((p (c.inc (y, 0))).2 : ℝ) = 1 := hf.2.2.2 (by rw [c.proj_inc _ h0])
    rw [dite_eq_left hf.1, mem_preimage, eq_topPoint p _ hf.1 t1]
    exact hd
  left_inv' u hu := by
    have z0 : (c.proj (topPoint p u)).2 = 0 :=
      (c.face _ hu).2.2.1 (by rw [apply_topPoint]; rfl)
    have e : (((c.proj (topPoint p u)).1, (0 : ℝ)) : InSpace q) = c.proj (topPoint p u) :=
      Prod.ext rfl z0.symm
    have back : c.inc ((c.proj (topPoint p u)).1, 0) = topPoint p u := by
      rw [e, c.inc_proj _ hu]
    have hx : (p (c.inc ((c.proj (topPoint p u)).1, 0))).1.1 ∈ euclideanPart q M := by
      rw [back, apply_topPoint]
      exact u.1.2
    rw [dite_eq_left hx]
    refine Prod.ext (Subtype.ext ?_) ?_
    · change (p (c.inc _)).1.1 = (u.1 : M)
      rw [back, apply_topPoint]
    · change (p (c.inc _)).1.2 = u.2
      rw [back, apply_topPoint]
  right_inv' y hy := by
    have h0 : (y, (0 : ℝ)) ∈ c.base ×ˢ Ico 0 c.height := ⟨hy, le_rfl, c.height_pos⟩
    have hf := c.face _ (c.mapsTo_inc h0)
    have t1 : ((p (c.inc (y, 0))).2 : ℝ) = 1 := hf.2.2.2 (by rw [c.proj_inc _ h0])
    rw [dite_eq_left hf.1, eq_topPoint p _ hf.1 t1, c.proj_inc _ h0]
  open_source := c.isOpen_dom.preimage (isInducing_topPoint p).continuous
  open_target := c.isOpen_base
  continuousOn_toFun := continuous_fst.comp_continuousOn
    (c.smooth_proj.continuousOn.comp (isInducing_topPoint p).continuous.continuousOn
      fun _ h => h)
  continuousOn_invFun := by
    have h0 : MapsTo (fun y : TopSpace q => (y, (0 : ℝ))) c.base (c.base ×ˢ Ico 0 c.height) :=
      fun y hy => ⟨hy, le_rfl, c.height_pos⟩
    refine (isInducing_topPoint p).continuousOn_iff.2 ?_
    refine (c.smooth_inc.continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn h0).congr fun y hy => ?_
    have hf := c.face _ (c.mapsTo_inc (h0 hy))
    have t1 : ((p (c.inc (y, 0))).2 : ℝ) = 1 := hf.2.2.2 (by rw [c.proj_inc _ (h0 hy)])
    change topPoint p (dite _ _ _) = c.inc (y, 0)
    rw [dite_eq_left hf.1, eq_topPoint p _ hf.1 t1]

open Classical in
omit [IsManifold (totalModel q) ∞ X] in
theorem FaceChart.topPoint_chart_symm (c : FaceChart q p) (w : euclideanPart q M × ℝ)
    {y : TopSpace q} (hy : y ∈ c.base) : topPoint p ((c.chart w).symm y) = c.inc (y, 0) := by
  have h0 : (y, (0 : ℝ)) ∈ c.base ×ˢ Ico 0 c.height := ⟨hy, le_rfl, c.height_pos⟩
  have hf := c.face _ (c.mapsTo_inc h0)
  have t1 : ((p (c.inc (y, 0))).2 : ℝ) = 1 := hf.2.2.2 (by rw [c.proj_inc _ h0])
  change topPoint p (dite _ _ _) = c.inc (y, 0)
  rw [dite_eq_left hf.1, eq_topPoint p _ hf.1 t1]

variable {c : euclideanPart q M × ℝ → FaceChart q p} (hc : ∀ w, topPoint p w ∈ (c w).dom)

@[implicit_reducible]
def topCharted : ChartedSpace (TopSpace q) (euclideanPart q M × ℝ) where
  atlas := range fun w => (c w).chart w
  chartAt w := (c w).chart w
  mem_chart_source := hc
  chart_mem_atlas w := mem_range_self w

omit [IsManifold (totalModel q) ∞ X] in
theorem topManifold :
    letI := topCharted hc
    IsManifold 𝓘(ℝ, TopSpace q) ∞ (euclideanPart q M × ℝ) := by
  let := topCharted hc
  refine isManifold_of_contDiffOn 𝓘(ℝ, TopSpace q) ∞ _ fun e e' he he' => ?_
  obtain ⟨a, rfl⟩ := he
  obtain ⟨b, rfl⟩ := he'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, CompTriple.comp_eq,
    preimage_id_eq, id_eq, range_id, inter_univ]
  set S := (((c a).chart a).symm.trans ((c b).chart b)).source with hS
  have Sb : S ⊆ (c a).base := fun y hy => hy.1
  have h0 : MapsTo (fun y : TopSpace q => (y, (0 : ℝ))) S ((c a).base ×ˢ Ico 0 (c a).height) :=
    fun y hy => ⟨Sb hy, le_rfl, (c a).height_pos⟩
  have pair : ContMDiff 𝓘(ℝ, TopSpace q) 𝓘(ℝ, InSpace q) ∞ fun y : TopSpace q => (y, (0 : ℝ)) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  have s1 : ContMDiffOn 𝓘(ℝ, TopSpace q) (totalModel q) ∞ (fun y => (c a).inc (y, 0)) S :=
    (c a).smooth_inc.comp pair.contMDiffOn h0
  have m : MapsTo (fun y => (c a).inc (y, 0)) S (c b).dom := by
    intro y hy
    have h : topPoint p (((c a).chart a).symm y) ∈ (c b).dom := hy.2
    rwa [(c a).topPoint_chart_symm a (Sb hy)] at h
  have s2 := (c b).smooth_proj.comp s1 m
  have s3 : ContMDiffOn 𝓘(ℝ, TopSpace q) 𝓘(ℝ, TopSpace q) ∞
      (fun y => ((c b).proj ((c a).inc (y, 0))).1) S :=
    (contDiff_fst (𝕜 := ℝ) (E := TopSpace q) (F := ℝ)).contMDiff.comp_contMDiffOn s2
  refine (contMDiffOn_iff_contDiffOn.1 s3).congr fun y hy => ?_
  change ((c b).proj (topPoint p (((c a).chart a).symm y))).1 = _
  rw [(c a).topPoint_chart_symm a (Sb hy)]

end Top

section Inner

variable {p}

omit [ChartedSpace (TotalH q) X] [IsManifold (totalModel q) ∞ X] in
def innerPart (q : ℕ) (p : X ≃ₜ (M × ℝ) × unitInterval) : Opens X :=
  ⟨{z | (p z).1.1 ∈ euclideanPart q M ∧ ((p z).2 : ℝ) ∈ Ioo (0 : ℝ) 1},
    ((euclideanPart q M).isOpen.preimage
      (continuous_fst.comp (continuous_fst.comp p.continuous))).inter
      (isOpen_Ioo.preimage
        (continuous_subtype_val.comp (continuous_snd.comp p.continuous)))⟩

def innerAmbient (z : X) : OpenPartialHomeomorph X (InSpace q) :=
  (interiorExtend (totalModel q) (chartAt (TotalH q) z)).transHomeomorph
    (flatEquiv q).toContinuousLinearEquiv.toHomeomorph

omit [IsManifold (totalModel q) ∞ X] in
theorem mem_innerAmbient (z : innerPart q p) :
    (z : X) ∈ (innerAmbient (q := q) (z : X)).source :=
  ⟨mem_chart_source _ _, interior_of_mem_Ioo p _ z.2.1 z.2.2 (mem_chart_source _ _)⟩

theorem smooth_innerAmbient (z : X) :
    ContMDiffOn (totalModel q) 𝓘(ℝ, InSpace q) ∞ (innerAmbient (q := q) z)
      (innerAmbient (q := q) z).source := by
  have lin : ContMDiff 𝓘(ℝ, TotalE q) 𝓘(ℝ, InSpace q) ∞
      (flatEquiv q).toContinuousLinearEquiv :=
    (flatEquiv q).toContinuousLinearEquiv.contDiff.contMDiff
  exact lin.comp_contMDiffOn ((OpenPartialHomeomorph.contMDiffOn_extend
    (IsManifold.chart_mem_maximalAtlas z)).mono fun _ h => h.1)

theorem smooth_innerAmbient_symm (z : X) :
    ContMDiffOn 𝓘(ℝ, InSpace q) (totalModel q) ∞ (innerAmbient (q := q) z).symm
      (innerAmbient (q := q) z).target := by
  have lin : ContMDiff 𝓘(ℝ, InSpace q) 𝓘(ℝ, TotalE q) ∞
      (flatEquiv q).toContinuousLinearEquiv.symm :=
    (flatEquiv q).toContinuousLinearEquiv.symm.contDiff.contMDiff
  refine (contMDiffOn_extend_symm (IsManifold.chart_mem_maximalAtlas z)).comp
    lin.contMDiffOn fun v hv => ?_
  exact ⟨(totalModel q).symm ((flatEquiv q).toContinuousLinearEquiv.symm v), hv.2,
    (totalModel q).right_inv (interior_subset hv.1)⟩

def innerChart (z : innerPart q p) :
    OpenPartialHomeomorph (innerPart q p) (InSpace q) :=
  ((innerPart q p).openPartialHomeomorphSubtypeCoe ⟨z⟩).trans (innerAmbient (z : X))

instance innerCharted : ChartedSpace (InSpace q) (innerPart q p) where
  atlas := range innerChart
  chartAt := innerChart
  mem_chart_source z := ⟨mem_univ _, mem_innerAmbient z⟩
  chart_mem_atlas z := mem_range_self z

omit [IsManifold (totalModel q) ∞ X] in
theorem innerChart_symm_val (z : innerPart q p) {y : InSpace q}
    (hy : y ∈ (innerChart z).target) :
    (((innerChart z).symm y : innerPart q p) : X) = (innerAmbient (z : X)).symm y :=
  ((innerPart q p).openPartialHomeomorphSubtypeCoe ⟨z⟩).right_inv hy.2

instance innerManifold : IsManifold 𝓘(ℝ, InSpace q) ∞ (innerPart q p) := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, InSpace q) ∞ _ fun e e' he he' => ?_
  obtain ⟨a, rfl⟩ := he
  obtain ⟨b, rfl⟩ := he'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, CompTriple.comp_eq,
    preimage_id_eq, id_eq, range_id, inter_univ]
  set S := ((innerChart a).symm.trans (innerChart b)).source with hS
  have s1 : ContMDiffOn 𝓘(ℝ, InSpace q) (totalModel q) ∞ (innerAmbient (a : X)).symm S :=
    (smooth_innerAmbient_symm _).mono fun y hy => hy.1.1
  have m : MapsTo (innerAmbient (a : X)).symm S (innerAmbient (q := q) (b : X)).source := by
    intro y hy
    have h := hy.2.2
    change (((innerChart a).symm y : innerPart q p) : X) ∈
      (innerAmbient (q := q) (b : X)).source at h
    rwa [innerChart_symm_val a hy.1] at h
  have s2 := (smooth_innerAmbient (q := q) (b : X)).comp s1 m
  refine (contMDiffOn_iff_contDiffOn.1 s2).congr fun y hy => ?_
  change innerAmbient (b : X) (((innerChart a).symm y : innerPart q p) : X) = _
  rw [innerChart_symm_val a hy.1]
  rfl

end Inner

end Novikov.Engulfing
