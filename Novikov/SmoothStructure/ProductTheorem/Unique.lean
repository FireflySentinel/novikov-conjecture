module

public import Novikov.SmoothStructure.ProductTheorem.Main

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff

namespace Novikov

open DiffStructure Windowblind

def swapHalf (k : ℕ) : ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)
    ≃ₜ ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1) :=
  let f : ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)
      → ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1) := fun p =>
    (⟨Function.update p.1.1 0 (p.2.1 0), fun i hi => by
      obtain rfl : i = 0 := Fin.ext hi
      rw [Function.update_self]
      exact p.2.2⟩,
    ⟨EuclideanSpace.single 0 (p.1.1 0), by
      rw [PiLp.single_apply, ite_eq_left rfl]
      exact p.1.2 0 rfl⟩)
  have c : Continuous f := by
    have a : Continuous fun p : ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1) =>
        p.1.1 := continuous_subtype_val.comp continuous_fst
    have b : Continuous fun p : ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1) =>
        p.2.1 0 := continuous_time.comp continuous_snd
    refine Continuous.prodMk (Continuous.subtype_mk (a.update 0 b) _)
      (Continuous.subtype_mk ?_ _)
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp
      ((continuous_single (A := fun _ : Fin 1 => ℝ) 0).comp ((continuous_apply 0).comp a))
  have inv : Function.Involutive f := by
    intro p
    refine Prod.ext (Subtype.ext ?_) (half_one_ext ?_)
    · change Function.update (Function.update p.1.1 0 (p.2.1 0)) 0
        (EuclideanSpace.single (0 : Fin 1) (p.1.1 0) 0) = p.1.1
      rw [PiLp.single_apply, ite_eq_left rfl, Function.update_idem, Function.update_eq_self]
    · change EuclideanSpace.single (0 : Fin 1) (Function.update p.1.1 0 (p.2.1 0) 0) 0 = p.2.1 0
      rw [PiLp.single_apply, ite_eq_left rfl, Function.update_self]
  ⟨⟨f, f, inv, inv⟩, c, c⟩

theorem swapHalf_time (k : ℕ)
    (p : ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) :
    (swapHalf k p).2.1 0 = p.1.1 0 := by
  change EuclideanSpace.single (0 : Fin 1) (p.1.1 0) 0 = _
  rw [PiLp.single_apply, ite_eq_left rfl]

def swapLinear (k : ℕ) : ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
    ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (Function.update w.1 0 (w.2 0), EuclideanSpace.single 0 (w.1 0))
      map_add' := fun a b => by
        refine Prod.ext (funext fun i => ?_) (PiLp.ext fun j => ?_)
        · change Function.update (a.1 + b.1) 0 (a.2 0 + b.2 0) i
            = Function.update a.1 0 (a.2 0) i + Function.update b.1 0 (b.2 0) i
          by_cases h : i = 0
          · subst h
            simp
          · simp [h]
        · rw [Subsingleton.elim j 0]
          simp
      map_smul' := fun c a => by
        refine Prod.ext (funext fun i => ?_) (PiLp.ext fun j => ?_)
        · change Function.update (c • a.1) 0 (c * a.2 0) i = c * Function.update a.1 0 (a.2 0) i
          by_cases h : i = 0
          · subst h
            simp
          · simp [h]
        · rw [Subsingleton.elim j 0]
          simp }

theorem swapHalf_mem (k : ℕ) : (swapHalf k).toOpenPartialHomeomorph
    ∈ contDiffGroupoid ∞ ((manifoldModel (k + 1)).prod (𝓡∂ 1)) := by
  set J := (manifoldModel (k + 1)).prod (𝓡∂ 1) with hJ
  have model : ∀ p, J (swapHalf k p) = swapLinear k (J p) := fun p => rfl
  have key : ContDiffOn ℝ ∞ (J ∘ swapHalf k ∘ J.symm) (range J) := by
    refine (swapLinear k).contDiff.contDiffOn.congr fun w hw => ?_
    change J (swapHalf k (J.symm w)) = swapLinear k w
    rw [model, J.right_inv hw]
  refine ⟨key.mono inter_subset_right, ?_⟩
  exact key.mono inter_subset_right

theorem exists_positive_time {k : ℕ} {X : Type*} [TopologicalSpace X]
    (Θ : DiffStructure ((manifoldModel (k + 1)).prod (𝓡∂ 1)) (X × unitInterval)) {A : Set X}
    (h : Θ.HasProductCorners A interval.boundary) (z : X × unitInterval) (h0 : 0 < (z.2 : ℝ))
    (h1 : (z.2 : ℝ) < 1) : ∃ e ∈ Θ.atlas, z ∈ e.source ∧ 0 < (e z).2.1 0 := by
  obtain ⟨c, hc, hz⟩ := Θ.cover z
  rcases (show 0 ≤ (c z).2.1 0 from (c z).2.2).lt_or_eq with k' | k'
  · exact ⟨c, hc, hz, k'⟩
  have nb : ¬ z.2 ∈ interval.boundary := by
    rw [mem_interval_boundary]
    rintro (t | t)
    · rw [t, Set.Icc.coe_zero] at h0
      exact lt_irrefl _ h0
    · rw [t, Set.Icc.coe_one] at h1
      exact lt_irrefl _ h1
  have pos : 0 < (c z).1.1 0 := by
    refine lt_of_le_of_ne ((c z).1.2 0 rfl) fun e => nb (((h c hc z hz).1 ⟨?_, ?_⟩).2)
    · have f := (isOpenMap_eval (X := fun _ : Fin (k + 1) => ℝ)
        0).preimage_frontier_eq_frontier_preimage
        (continuous_apply (A := fun _ : Fin (k + 1) => ℝ) 0) (Ici (0 : ℝ))
      rw [frontier_Ici] at f
      rw [SmoothCobordism.MorseExistence.range_manifoldModel]
      exact (Set.ext_iff.1 f (c z).1.1).1 e.symm
    · rw [frontier_range_modelWithCornersEuclideanHalfSpace]
      exact k'
  set c' := c.transHomeomorph (swapHalf k) with hc'
  have m : c' ∈ Θ.atlas := by
    refine Θ.maximal _ fun d hd => ?_
    have e : c'.symm.trans d
        = (swapHalf k).toOpenPartialHomeomorph.symm.trans (c.symm.trans d) := by
      rw [hc', OpenPartialHomeomorph.transHomeomorph_eq_trans,
        OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc]
    rw [e]
    exact (contDiffGroupoid ∞ _).trans ((contDiffGroupoid ∞ _).symm (swapHalf_mem k))
      (Θ.compatible c hc d hd)
  refine ⟨c', m, hz, ?_⟩
  change 0 < (swapHalf k (c z)).2.1 0
  rw [swapHalf_time]
  exact pos

theorem exists_lower {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {W : Type*} [TopologicalSpace W]
    (Θ : DiffStructure (I.prod (𝓡∂ 1)) W)
    (h : ∀ w, ∃ e ∈ Θ.atlas, w ∈ e.source ∧ 0 < (e w).2.1 0) :
    ∃ β : DiffStructure (I.prod 𝓘(ℝ, ℝ)) W, liftInterior I β = Θ := by
  let J := I.prod (𝓡∂ 1)
  let J' := I.prod 𝓘(ℝ, ℝ)
  have low : ∀ t : OpenPartialHomeomorph (ModelProd H (EuclideanHalfSpace 1))
      (ModelProd H (EuclideanHalfSpace 1)), ContDiffOn ℝ ∞ (J ∘ t ∘ J.symm)
        (J.symm ⁻¹' t.source ∩ range J) →
      ContDiffOn ℝ ∞ (J' ∘ (expChart.trans (t.trans expChart.symm)) ∘ J'.symm)
        (J'.symm ⁻¹' (expChart.trans (t.trans expChart.symm)).source ∩ range J') := by
    intro t ht
    set D := J'.symm ⁻¹' (expChart.trans (t.trans expChart.symm)).source ∩ range J' with hD
    let P : E × ℝ → E × EuclideanSpace ℝ (Fin 1) := fun w =>
      (w.1, EuclideanSpace.single 0 (Real.exp w.2))
    have Ps : ContDiff ℝ ∞ P := contDiff_fst.prodMk (contDiff_single_exp.comp contDiff_snd)
    have facts : ∀ w ∈ D, J.symm (P w) = expChart (J'.symm w) ∧ P w ∈ range J
        ∧ expChart (J'.symm w) ∈ t.source ∧ t (expChart (J'.symm w)) ∈ expChart.target := by
      rintro w ⟨hw, hr⟩
      have m : J'.symm w ∈ expChart.source ∩ expChart ⁻¹' (t.trans expChart.symm).source := by
        rw [← OpenPartialHomeomorph.trans_source]
        exact hw
      obtain ⟨y, rfl⟩ := hr
      have a : P (J' y) = J (expChart y) := rfl
      rw [J'.left_inv] at m
      have s := m.2
      rw [mem_preimage, OpenPartialHomeomorph.trans_source] at s
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [a, J.left_inv, J'.left_inv]
      · rw [a]
        exact mem_range_self _
      · rw [J'.left_inv]
        exact s.1
      · rw [J'.left_inv]
        exact s.2
    have maps : MapsTo P D (J.symm ⁻¹' t.source ∩ range J) := by
      intro w hw
      obtain ⟨a, b, c, -⟩ := facts w hw
      exact ⟨by
        rw [mem_preimage, a]
        exact c, b⟩
    have f := ht.comp Ps.contDiffOn maps
    have val : ∀ w ∈ D, (J ∘ t ∘ J.symm) (P w) = J (t (expChart (J'.symm w))) := fun w hw => by
      change J (t (J.symm (P w))) = _
      rw [(facts w hw).1]
    have pos : ∀ w ∈ D, 0 < ((J ∘ t ∘ J.symm) (P w)).2 0 := fun w hw => by
      rw [val w hw]
      exact (expChart_mem_target (facts w hw).2.2.2).1
    have g1 : ContDiffOn ℝ ∞ (fun w => ((J ∘ t ∘ J.symm) (P w)).1) D := f.fst
    have g2 : ContDiffOn ℝ ∞ (fun w => Real.log (((J ∘ t ∘ J.symm) (P w)).2 0)) D := by
      have c : ContDiffOn ℝ ∞ (fun w => ((J ∘ t ∘ J.symm) (P w)).2 0) D :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp_contDiffOn f.snd
      exact c.log fun w hw => (pos w hw).ne'
    refine (g1.prodMk g2).congr fun w hw => ?_
    change J' (expChart.symm (t (expChart (J'.symm w)))) = _
    rw [(expChart_mem_target (facts w hw).2.2.2).2, val w hw]
    rfl
  have groupoid : ∀ t ∈ contDiffGroupoid ∞ J,
      expChart.trans (t.trans expChart.symm) ∈ contDiffGroupoid ∞ J' := by
    intro t ht
    have e : (expChart.trans (t.trans expChart.symm)).symm
        = expChart.trans (t.symm.trans expChart.symm) := by
      rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm,
        OpenPartialHomeomorph.trans_assoc]
    have s : (expChart.trans (t.trans expChart.symm)).target
        = (expChart.trans (t.symm.trans expChart.symm)).source := by
      rw [← e]
      rfl
    refine ⟨low t ht.1, ?_⟩
    change ContDiffOn ℝ ∞ (J' ∘ (expChart.trans (t.trans expChart.symm)).symm ∘ J'.symm)
      (J'.symm ⁻¹' (expChart.trans (t.trans expChart.symm)).target ∩ range J')
    rw [s, e]
    exact low t.symm ht.2
  have src : ∀ (e : OpenPartialHomeomorph W (ModelProd H (EuclideanHalfSpace 1))) (w : W),
      w ∈ e.source → 0 < (e w).2.1 0 → w ∈ (e.trans expChart.symm).source := by
    intro e w hw p
    refine ⟨hw, ?_⟩
    have a : e w = expChart ((e w).1, Real.log ((e w).2.1 0)) := by
      rw [expChart_apply]
      refine Prod.ext rfl (half_one_ext ?_)
      change _ = (expTime _).1 0
      rw [expTime_apply, Real.exp_log p]
    change e w ∈ expChart.target
    rw [a]
    exact expChart.map_source (by
      rw [expChart_source]
      exact mem_univ _)
  let chart : W → OpenPartialHomeomorph W (ModelProd H ℝ) := fun w =>
    (h w).choose.trans expChart.symm
  let _ : ChartedSpace (ModelProd H ℝ) W :=
    { atlas := (fun e => e.trans expChart.symm) '' Θ.atlas
      chartAt := chart
      mem_chart_source := fun w => src _ _ (h w).choose_spec.2.1 (h w).choose_spec.2.2
      chart_mem_atlas := fun w => ⟨_, (h w).choose_spec.1, rfl⟩ }
  have : HasGroupoid W (contDiffGroupoid ∞ J') := by
    refine ⟨?_⟩
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    have m := groupoid _ (Θ.compatible a ha b hb)
    have e : (a.trans expChart.symm).symm.trans (b.trans expChart.symm)
        = expChart.trans ((a.symm.trans b).trans expChart.symm) := by
      rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
      simp only [OpenPartialHomeomorph.trans_assoc]
    rw [e]
    exact m
  have : IsManifold J' ∞ W := IsManifold.mk' _ _ _
  set β := ofChartedSpace J' W with hβ
  refine ⟨β, ?_⟩
  have mem : ∀ e ∈ Θ.atlas, e.trans expChart.symm ∈ β.atlas := fun e he =>
    IsManifold.subset_maximalAtlas (I := J') (n := ∞)
      (show e.trans expChart.symm ∈ ChartedSpace.atlas (H := ModelProd H ℝ) (M := W) from
        ⟨e, he, rfl⟩)
  refine eq_of_cover {c | ∃ e ∈ Θ.atlas, c = (e.trans expChart.symm).trans expChart} ?_ ?_ ?_
  · rintro _ ⟨e, he, rfl⟩
    exact mem_liftInterior I β (mem e he)
  · rintro _ ⟨e, he, rfl⟩
    have o : IsOpen (expChart (H := H)).target := expChart.open_target
    have q : (e.trans expChart.symm).trans expChart ≈ e.restr (e ⁻¹' expChart.target ∩ e.source) := by
      have so : IsOpen (e ⁻¹' expChart.target ∩ e.source) := by
        rw [inter_comm]
        exact e.isOpen_inter_preimage o
      refine ⟨?_, fun x hx => ?_⟩
      · rw [OpenPartialHomeomorph.restr_source' _ _ so]
        ext x
        change (x ∈ e.source ∧ e x ∈ expChart.target) ∧ expChart.symm (e x) ∈ expChart.source ↔
          x ∈ e.source ∧ e x ∈ expChart.target ∧ x ∈ e.source
        rw [expChart_source]
        simp only [mem_univ, and_true]
        exact ⟨fun k => ⟨k.1, k.2, k.1⟩, fun k => ⟨k.1, k.2.1⟩⟩
      · exact expChart.right_inv hx.1.2
    have r : e.restr (e ⁻¹' expChart.target ∩ e.source) ∈ Θ.atlas := by
      have so : IsOpen (e ⁻¹' expChart.target ∩ e.source) := by
        rw [inter_comm]
        exact e.isOpen_inter_preimage o
      refine Θ.maximal _ fun d hd => ?_
      have k : (e.restr (e ⁻¹' expChart.target ∩ e.source)).symm.trans d
          ≈ (e.symm.trans d).restr (e.target ∩ e.symm ⁻¹' (e ⁻¹' expChart.target ∩ e.source)) := by
        have tgo : IsOpen (e.target ∩ e.symm ⁻¹' (e ⁻¹' expChart.target ∩ e.source)) :=
          e.isOpen_inter_preimage_symm so
        refine ⟨?_, fun x _ => rfl⟩
        rw [OpenPartialHomeomorph.restr_source' _ _ tgo]
        ext x
        rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source,
          OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.symm_source]
        have t : (e.restr (e ⁻¹' expChart.target ∩ e.source)).target
            = e.target ∩ e.symm ⁻¹' (e ⁻¹' expChart.target ∩ e.source) := by
          change e.target ∩ e.symm ⁻¹' interior (e ⁻¹' expChart.target ∩ e.source) = _
          rw [so.interior_eq]
        rw [t]
        exact ⟨fun k => ⟨⟨k.1.1, k.2⟩, k.1⟩, fun k => ⟨k.2, k.1.2⟩⟩
      exact (contDiffGroupoid ∞ _).mem_of_eqOnSource (closedUnderRestriction'
        (Θ.compatible e he d hd) (e.isOpen_inter_preimage_symm so)) k
    exact mem_atlas_of_eqOnSource Θ r q
  · intro w
    obtain ⟨e, he, hw, p⟩ := h w
    refine ⟨_, ⟨e, he, rfl⟩, src e w hw p, ?_⟩
    rw [expChart_source]
    exact mem_univ _

def lastEquiv (n : ℕ) : ModelEquiv (lineModel (n + 1)) (manifoldModel (n + 2)) :=
  ⟨snocHalf n, snocModel n, snoc_model n⟩

def swapFactors (N : Type*) [TopologicalSpace N] (s : ℕ) :
    (N × ℝ) × (Fin s → ℝ) ≃ₜ (N × (Fin s → ℝ)) × ℝ :=
  { toFun := fun p => ((p.1.1, p.2), p.1.2)
    invFun := fun p => ((p.1.1, p.2), p.1.2)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
      (continuous_snd.comp continuous_fst)
    continuous_invFun := ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
      (continuous_snd.comp continuous_fst) }

def reorderEquiv (n s : ℕ) : ModelEquiv (lineModel (n + s + 1))
    ((manifoldModel (n + 2)).prod 𝓘(ℝ, Fin s → ℝ)) :=
  let κ := halfProdEquiv n s
  let ν := lastEquiv n
  { base :=
      { toFun := fun p => (ν.base ((κ.base.symm p.1).1, p.2), (κ.base.symm p.1).2)
        invFun := fun p => (κ.base ((ν.base.symm p.1).1, p.2), (ν.base.symm p.1).2)
        left_inv := fun p => by
          change (κ.base ((ν.base.symm (ν.base ((κ.base.symm p.1).1, p.2))).1,
            (κ.base.symm p.1).2), (ν.base.symm (ν.base ((κ.base.symm p.1).1, p.2))).2) = p
          rw [ν.base.symm_apply_apply]
          change (κ.base (κ.base.symm p.1), p.2) = p
          rw [κ.base.apply_symm_apply]
          rfl
        right_inv := fun p => by
          change (ν.base ((κ.base.symm (κ.base ((ν.base.symm p.1).1, p.2))).1,
            (ν.base.symm p.1).2), (κ.base.symm (κ.base ((ν.base.symm p.1).1, p.2))).2) = p
          rw [κ.base.symm_apply_apply]
          change (ν.base (ν.base.symm p.1), p.2) = p
          rw [ν.base.apply_symm_apply]
          rfl
        continuous_toFun := by
          have a : Continuous fun p : ModelProd (ManifoldHalfSpace (n + s + 1)) ℝ =>
              κ.base.symm p.1 := κ.base.symm.continuous.comp continuous_fst
          exact (ν.base.continuous.comp ((continuous_fst.comp a).prodMk continuous_snd)).prodMk
            (continuous_snd.comp a)
        continuous_invFun := by
          have a : Continuous fun p : ModelProd (ManifoldHalfSpace (n + 2)) (Fin s → ℝ) =>
              ν.base.symm p.1 := ν.base.symm.continuous.comp continuous_fst
          exact (κ.base.continuous.comp ((continuous_fst.comp a).prodMk continuous_snd)).prodMk
            (continuous_snd.comp a) }
    linear := (κ.linear.symm.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).trans
      ((ContinuousLinearEquiv.prodAssoc ℝ (Fin (n + 1) → ℝ) (Fin s → ℝ) ℝ).trans
        (((ContinuousLinearEquiv.refl ℝ (Fin (n + 1) → ℝ)).prodCongr
            (ContinuousLinearEquiv.prodComm ℝ (Fin s → ℝ) ℝ)).trans
          ((ContinuousLinearEquiv.prodAssoc ℝ (Fin (n + 1) → ℝ) ℝ (Fin s → ℝ)).symm.trans
            (ν.linear.prodCongr (ContinuousLinearEquiv.refl ℝ (Fin s → ℝ))))))
    comm := fun p => by
      obtain ⟨a, t⟩ := p
      obtain ⟨⟨b, y⟩, rfl⟩ := κ.base.surjective a
      change (manifoldModel (n + 2) (ν.base ((κ.base.symm (κ.base (b, y))).1, t)),
        (κ.base.symm (κ.base (b, y))).2) = _
      rw [κ.base.symm_apply_apply]
      have e : manifoldModel (n + s + 1) (κ.base (b, y))
          = κ.linear (manifoldModel (n + 1) b, y) := κ.comm (b, y)
      change _ = (ν.linear ((κ.linear.symm (manifoldModel (n + s + 1) (κ.base (b, y)))).1, t),
        (κ.linear.symm (manifoldModel (n + s + 1) (κ.base (b, y)))).2)
      rw [e, κ.linear.symm_apply_apply]
      exact Prod.ext (ν.comm (b, t)) rfl }

theorem reorder_transport {n s : ℕ} {N : Type*} [TopologicalSpace N]
    (σ : DiffStructure (manifoldModel (n + 1)) N) :
    ((((σ.prod (euclidean s)).changeModel (halfProdEquiv n s)).prod lineStructure).changeModel
        (reorderEquiv n s)).comap (swapFactors N s) (swapFactors N s).isOpenEmbedding
      = ((σ.prod lineStructure).changeModel (lastEquiv n)).prod (euclidean s) := by
  cases isEmpty_or_nonempty ((N × ℝ) × (Fin s → ℝ)) with
  | inl h => exact Subsingleton.elim _ _
  | inr h => ?_
  refine eq_of_cover {e | ∃ c ∈ σ.atlas,
    e = ((c.prod (OpenPartialHomeomorph.refl ℝ)).transHomeomorph (lastEquiv n).base).prod
      (OpenPartialHomeomorph.refl (Fin s → ℝ))} ?_ ?_ ?_
  · rintro _ ⟨c, hc, rfl⟩
    set d := (((c.prod (OpenPartialHomeomorph.refl (Fin s → ℝ))).transHomeomorph
      (halfProdEquiv n s).base).prod (OpenPartialHomeomorph.refl ℝ)).transHomeomorph
      (reorderEquiv n s).base with hd
    have m : d ∈ ((((σ.prod (euclidean s)).changeModel (halfProdEquiv n s)).prod
        lineStructure).changeModel (reorderEquiv n s)).atlas :=
      ⟨_, prod_mem_atlas _ _ ⟨_, prod_mem_atlas _ _ hc (refl_mem_euclidean _), rfl⟩
        refl_mem_line, rfl⟩
    refine mem_atlas_of_eqOnSource _ ((((((σ.prod (euclidean s)).changeModel
      (halfProdEquiv n s)).prod lineStructure).changeModel (reorderEquiv n s))).mem_atlas_comap
      (swapFactors N s).isOpenEmbedding m) ⟨?_, fun x _ => ?_⟩
    · ext x
      change (x.1.1 ∈ c.source ∧ x.1.2 ∈ univ) ∧ x.2 ∈ univ ↔
        x ∈ ((swapFactors N s).isOpenEmbedding.toOpenPartialHomeomorph _).source ∧
          ((x.1.1 ∈ c.source ∧ x.2 ∈ univ) ∧ x.1.2 ∈ univ)
      rw [(swapFactors N s).isOpenEmbedding.toOpenPartialHomeomorph_source]
      simp
    · change ((lastEquiv n).base (c x.1.1, x.1.2), x.2)
        = (reorderEquiv n s).base ((halfProdEquiv n s).base (c x.1.1, x.2), x.1.2)
      change _ = ((lastEquiv n).base (((halfProdEquiv n s).base.symm
        ((halfProdEquiv n s).base (c x.1.1, x.2))).1, x.1.2),
        ((halfProdEquiv n s).base.symm ((halfProdEquiv n s).base (c x.1.1, x.2))).2)
      rw [(halfProdEquiv n s).base.symm_apply_apply]
  · rintro _ ⟨c, hc, rfl⟩
    exact prod_mem_atlas _ _ ⟨_, prod_mem_atlas _ _ hc refl_mem_line, rfl⟩ (refl_mem_euclidean _)
  · intro x
    obtain ⟨c, hc, hx⟩ := σ.cover x.1.1
    exact ⟨_, ⟨c, hc, rfl⟩, ⟨hx, mem_univ _⟩, mem_univ _⟩

theorem lineStructure_comap_affine {a : ℝ → ℝ} (ha : IsOpenEmbedding a) {p q : ℝ} (hp : p ≠ 0)
    (h : ∀ r, a r = p * r + q) : lineStructure.comap a ha = lineStructure := by
  have s : lineStructure.Smooth lineStructure a := by
    have e : a = fun r => p * r + q := funext h
    rw [e]
    exact smooth_ofChartedSpace ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff
  have t : lineStructure.Smooth lineStructure fun r => p⁻¹ * (r - q) :=
    smooth_ofChartedSpace (contDiff_const.mul (contDiff_id.sub contDiff_const)).contMDiff
  refine comap_eq_of_smooth ha s (g := fun r => p⁻¹ * (r - q)) (fun r => ?_) (t.smoothOn _)
  change p⁻¹ * (a r - q) = r
  rw [h, add_sub_cancel_right, inv_mul_cancel_left₀ hp]

theorem product_structure_unique {m s : ℕ} (hs : 1 ≤ s) {M : Type*} [TopologicalSpace M]
    [MetrizableSpace M] [ChartedSpace (ManifoldHalfSpace m) M]
    (σs : DiffStructure ((manifoldModel m).prod 𝓘(ℝ, Fin s → ℝ)) (M × (Fin s → ℝ)))
    (U : Opens M) (σ σ' : DiffStructure (manifoldModel m) M)
    (Γ : σs.Concordance (σ.prod (euclidean s))) (cΓ : Γ.IsConditioned)
    (rΓ : Γ.IsRel (U ×ˢ univ))
    (Γ' : σs.Concordance (σ'.prod (euclidean s))) (cΓ' : Γ'.IsConditioned)
    (rΓ' : Γ'.IsRel (U ×ˢ univ))
    (hm : 6 ≤ m ∨ m = 5 ∧ (manifoldModel m).boundary M ⊆ U) :
    ∃ Δ : σ.Concordance σ', Δ.IsConditioned ∧ Δ.IsRel U := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hn : 4 ≤ n := by omega
  have Uo : IsOpen ((U : Set M) ×ˢ (univ : Set (Fin s → ℝ))) := U.isOpen.prod isOpen_univ
  set U₁ : Opens (M × (Fin s → ℝ)) := ⟨(U : Set M) ×ˢ univ, Uo⟩ with hU₁
  have ends : ∀ (τ : DiffStructure (manifoldModel (n + 1)) M)
      (Δ : σs.Concordance (τ.prod (euclidean s))), Δ.IsConditioned → Δ.IsRel (U ×ˢ univ) →
      σs.restrict U₁ = (τ.prod (euclidean s)).restrict U₁ := by
    intro τ Δ c r
    obtain ⟨O, hO, e⟩ := r
    obtain ⟨P, hP, f⟩ := agreeNear_of_isConditioned c (t₀ := 1) (mem_insert_of_mem _ rfl)
      Δ.slice_one
    have k : (σs.prod interval).restrict (O ⊓ P)
        = ((τ.prod (euclidean s)).prod interval).restrict (O ⊓ P) := by
      refine (restrict_eq_of_comap_eq O.isOpen.isOpenEmbedding_subtypeVal e (O := O ⊓ P)
        fun w hw => ⟨⟨w, hw.1⟩, rfl⟩).symm.trans ?_
      exact restrict_eq_of_comap_eq P.isOpen.isOpenEmbedding_subtypeVal f
        fun w hw => ⟨⟨w, hw.2⟩, rfl⟩
    exact restrict_eq_of_prod_interval_restrict_eq k (t := 1) fun x hx =>
      ⟨hO ⟨hx, mem_univ _⟩, hP ⟨mem_univ _, rfl⟩⟩
  have σUs : (σ.prod (euclidean s)).restrict U₁ = (σ'.prod (euclidean s)).restrict U₁ :=
    (ends σ Γ cΓ rΓ).symm.trans (ends σ' Γ' cΓ' rΓ')
  have σU : σ.restrict U = σ'.restrict U := by
    have vU : IsOpenEmbedding (Subtype.val : U → M) := U.isOpen.isOpenEmbedding_subtypeVal
    have i : IsOpenEmbedding (Prod.map (Subtype.val : U → M) (id : (Fin s → ℝ) → _)) :=
      vU.prodMap IsOpenEmbedding.id
    have a : (σ.prod (euclidean s)).comap _ i = (σ'.prod (euclidean s)).comap _ i :=
      comap_eq_of_eq_restrict σUs i fun w => ⟨w.1.2, mem_univ _⟩
    have b : (σ.restrict U).prod (euclidean s) = (σ'.restrict U).prod (euclidean s) := by
      have c : ∀ τ : DiffStructure (manifoldModel (n + 1)) M,
          (τ.restrict U).prod (euclidean s) = (τ.prod (euclidean s)).comap _ i := by
        intro τ
        rw [comap_prod τ (euclidean s) vU IsOpenEmbedding.id, DiffStructure.comap_id]
        rfl
      rw [c, c, a]
    exact prod_right_cancel b
  set κ := halfProdEquiv n s with hκ
  obtain ⟨Γr, cr, rr⟩ := Γ.exists_symm (k := n + s) (L := κ.linear) (φ := κ.base) κ.comm cΓ
  obtain ⟨Γt, ct, rt⟩ := Γr.exists_trans (k := n + s) (L := κ.linear) (φ := κ.base) κ.comm Γ' cr cΓ'
  have rel : Γt.IsRel (U ×ˢ univ) := rt _ Uo (rr _ rΓ Uo) rΓ'
  set σ₁ := (σ.prod (euclidean s)).changeModel κ with hσ₁
  set σ₂ := (σ'.prod (euclidean s)).changeModel κ with hσ₂
  obtain ⟨Γc, cc, rc⟩ : ∃ Γc : σ₁.Concordance σ₂, Γc.IsConditioned ∧ ∀ C, Γt.IsRel C → Γc.IsRel C :=
    exists_concordance_changeModel κ Γt ct
  have σ12 : σ₁.restrict U₁ = σ₂.restrict U₁ := by
    rw [DiffStructure.restrict, DiffStructure.restrict, hσ₁, hσ₂, ← changeModel_comap,
      ← changeModel_comap]
    exact congrArg (fun τ : DiffStructure _ U₁ => τ.changeModel κ) σUs
  have relc := rc _ rel
  obtain ⟨O₀, hO₀, e₀⟩ := agreeNear_of_isConditioned cc (t₀ := 0) (mem_insert _ _) Γc.slice_zero
  obtain ⟨O₁, hO₁, e₁⟩ := agreeNear_of_isConditioned cc (t₀ := 1) (mem_insert_of_mem _ rfl)
    Γc.slice_one
  obtain ⟨Orel, hOr, er⟩ := relc
  let X := M × (Fin s → ℝ)
  have tv : Continuous fun z : X × unitInterval => (z.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have rv : Continuous fun p : X × ℝ => p.2 := continuous_snd
  let W : Opens (X × unitInterval) := ⟨{z | 0 < (z.2 : ℝ) ∧ (z.2 : ℝ) < 1},
    (isOpen_Ioi.preimage tv).inter (isOpen_Iio.preimage tv)⟩
  let B : Opens (X × ℝ) := ⟨{p | 0 < p.2 ∧ p.2 < 1},
    (isOpen_Ioi.preimage rv).inter (isOpen_Iio.preimage rv)⟩
  let h : B ≃ₜ W :=
    { toFun := fun y => ⟨(y.1.1, ⟨y.1.2, y.2.1.le, y.2.2.le⟩), y.2⟩
      invFun := fun z => ⟨(z.1.1, (z.1.2 : ℝ)), z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_fst.comp continuous_subtype_val).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)) }
  have vW : IsOpenEmbedding (Subtype.val : W → X × unitInterval) :=
    W.isOpen.isOpenEmbedding_subtypeVal
  obtain ⟨β₀, hβ₀⟩ := exists_lower (manifoldModel (n + s + 1)) (Γc.total.restrict W) (fun w => by
    obtain ⟨e, he, hw, p⟩ := exists_positive_time Γc.total Γc.corners w.1 w.2.1 w.2.2
    have : Nonempty W := ⟨w⟩
    refine ⟨_, Γc.total.mem_atlas_comap vW he, ⟨by simp, hw⟩, p⟩)
  have lineQ : ∀ (τ : DiffStructure (manifoldModel (n + s + 1)) X)
      (O : Opens (X × unitInterval))
      (_ : Γc.total.restrict O = (τ.prod interval).restrict O) (Q : Opens (X × ℝ)) (hQ : Q ≤ B)
      (_ : ∀ y : Q, (h (Opens.inclusion hQ y)).1 ∈ O),
      (β₀.comap h h.isOpenEmbedding).comap (Opens.inclusion hQ) (Opens.isOpenEmbedding_of_le hQ)
        = (τ.prod lineStructure).restrict Q := by
    intro τ O e Q hQ hO
    have i : IsOpenEmbedding (Opens.inclusion hQ) := Opens.isOpenEmbedding_of_le hQ
    let Q' : Opens (X × unitInterval) := ⟨Subtype.val '' (h '' (Subtype.val ⁻¹' (Q : Set (X × ℝ)))),
      vW.isOpenMap _ (h.isOpenMap _ (Q.isOpen.preimage continuous_subtype_val))⟩
    have Q'W : ∀ z ∈ Q', 0 < (z.2 : ℝ) ∧ (z.2 : ℝ) < 1 := by
      rintro _ ⟨w, -, rfl⟩
      exact w.2
    have mQ : ∀ y : Q, (h (Opens.inclusion hQ y)).1 ∈ Q' := fun y =>
      ⟨_, ⟨Opens.inclusion hQ y, y.2, rfl⟩, rfl⟩
    have vQ' : IsOpenEmbedding (Subtype.val : Q' → X × unitInterval) :=
      Q'.isOpen.isOpenEmbedding_subtypeVal
    let g : Q → Q' := fun y => ⟨_, mQ y⟩
    have go : IsOpenEmbedding g :=
      IsOpenEmbedding.of_comp g vQ' (vW.comp (h.isOpenEmbedding.comp i))
    have j : IsOpenEmbedding fun z : Q' => (z.1.1, (z.1.2 : ℝ)) := by
      let l : Q' → B := fun z => h.symm ⟨z.1, Q'W z.1 z.2⟩
      have lo : IsOpenEmbedding l := by
        refine h.symm.isOpenEmbedding.comp ?_
        exact IsOpenEmbedding.of_comp (fun z : Q' => (⟨z.1, Q'W z.1 z.2⟩ : W)) vW vQ'
      exact B.isOpen.isOpenEmbedding_subtypeVal.comp lo
    obtain ⟨c, d⟩ := smooth_line_interval τ Q' Q'W j
    have vO : IsOpenEmbedding (Subtype.val ∘ h ∘ Opens.inclusion hQ) :=
      vW.comp (h.isOpenEmbedding.comp i)
    have mid : Γc.total.comap _ vO = ((τ.prod interval).restrict Q').comap g go := by
      rw [comap_eq_of_eq_restrict e vO hO, DiffStructure.restrict, comap_comp]
      rfl
    have low : (Γc.total.restrict W).comap (h ∘ Opens.inclusion hQ) (h.isOpenEmbedding.comp i)
        = Γc.total.comap _ vO := by
      rw [DiffStructure.restrict, comap_comp]
    have a₁ : ((β₀.comap h h.isOpenEmbedding).comap _ i).Smooth (Γc.total.comap _ vO) id := by
      rw [← low, ← hβ₀, comap_comp]
      exact smooth_into_comap _ ((smooth_to_lift _ β₀).comp (β₀.smooth_comap _))
    have a₂ : (Γc.total.comap _ vO).Smooth ((β₀.comap h h.isOpenEmbedding).comap _ i) id := by
      rw [← low, ← hβ₀, comap_comp]
      exact smooth_into_comap _ ((smooth_of_lift _ β₀).comp
        ((liftInterior _ β₀).smooth_comap _))
    have q : ((τ.prod lineStructure).comap _ j).comap g go = (τ.prod lineStructure).restrict Q := by
      rw [comap_comp]
      rfl
    have b₁ : ((τ.prod lineStructure).restrict Q).Smooth (Γc.total.comap _ vO) id := by
      rw [← q, mid]
      exact smooth_into_comap go (c.comp (((τ.prod lineStructure).comap _ j).smooth_comap go))
    have b₂ : (Γc.total.comap _ vO).Smooth ((τ.prod lineStructure).restrict Q) id := by
      rw [← q, mid]
      exact smooth_into_comap go (d.comp (((τ.prod interval).restrict Q').smooth_comap go))
    exact eq_of_smooth_id (b₂.comp a₁) (a₂.comp b₁)
  have pc : Continuous fun p : X × ℝ => (p.1, projIcc (0 : ℝ) 1 zero_le_one p.2) :=
    continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)
  let A : Opens (X × ℝ) :=
    ⟨{p | p.2 < 1 / 2 ∧ (p.1, projIcc (0 : ℝ) 1 zero_le_one p.2) ∈ O₀},
      (isOpen_Iio.preimage rv).inter (O₀.isOpen.preimage pc)⟩
  let C : Opens (X × ℝ) :=
    ⟨{p | 1 / 2 < p.2 ∧ (p.1, projIcc (0 : ℝ) 1 zero_le_one p.2) ∈ O₁},
      (isOpen_Ioi.preimage rv).inter (O₁.isOpen.preimage pc)⟩
  have inB : ∀ (Q : Opens (X × ℝ)) (hQ : Q ≤ B) (y : Q),
      (h (Opens.inclusion hQ y)).1 = (y.1.1, projIcc (0 : ℝ) 1 zero_le_one y.1.2) := by
    intro Q hQ y
    have k := hQ y.2
    refine Prod.ext rfl ?_
    exact (projIcc_of_mem zero_le_one ⟨le_of_lt k.1, le_of_lt k.2⟩).symm
  obtain ⟨Θ, ΘA, ΘB, ΘC⟩ : ∃ Θ : DiffStructure (lineModel (n + s + 1)) (X × ℝ),
      Θ.restrict A = (σ₁.prod lineStructure).restrict A ∧
      Θ.restrict B = β₀.comap h h.isOpenEmbedding ∧
      Θ.restrict C = (σ₂.prod lineStructure).restrict C := by
    let V : Fin 3 → Opens (X × ℝ) := ![A, B, C]
    let θ : ∀ i, DiffStructure (lineModel (n + s + 1)) (V i) :=
      Fin.cons ((σ₁.prod lineStructure).restrict A) (Fin.cons (β₀.comap h h.isOpenEmbedding)
        (Fin.cons ((σ₂.prod lineStructure).restrict C) finZeroElim))
    have c01 : ((σ₁.prod lineStructure).restrict A).comap
          (Opens.inclusion (inf_le_left : A ⊓ B ≤ A)) (Opens.isOpenEmbedding_of_le inf_le_left)
        = (β₀.comap h h.isOpenEmbedding).comap (Opens.inclusion (inf_le_right : A ⊓ B ≤ B))
          (Opens.isOpenEmbedding_of_le inf_le_right) := by
      rw [lineQ σ₁ O₀ e₀ (A ⊓ B) inf_le_right fun y => by rw [inB]; exact y.2.1.2]
      simp only [DiffStructure.restrict, comap_comp]
      rfl
    have c12 : (β₀.comap h h.isOpenEmbedding).comap (Opens.inclusion (inf_le_left : B ⊓ C ≤ B))
          (Opens.isOpenEmbedding_of_le inf_le_left)
        = ((σ₂.prod lineStructure).restrict C).comap (Opens.inclusion (inf_le_right : B ⊓ C ≤ C))
          (Opens.isOpenEmbedding_of_le inf_le_right) := by
      rw [lineQ σ₂ O₁ e₁ (B ⊓ C) inf_le_left fun y => by rw [inB]; exact y.2.2.2]
      simp only [DiffStructure.restrict, comap_comp]
      rfl
    have c02 : ((σ₁.prod lineStructure).restrict A).comap
          (Opens.inclusion (inf_le_left : A ⊓ C ≤ A)) (Opens.isOpenEmbedding_of_le inf_le_left)
        = ((σ₂.prod lineStructure).restrict C).comap (Opens.inclusion (inf_le_right : A ⊓ C ≤ C))
          (Opens.isOpenEmbedding_of_le inf_le_right) := by
      have : IsEmpty (A ⊓ C : Opens (X × ℝ)) := ⟨fun w => by
        have a : w.1.2 < 1 / 2 := w.2.1.1
        have b : 1 / 2 < w.1.2 := w.2.2.1
        linarith⟩
      exact Subsingleton.elim _ _
    have cmp : ∀ i j, i < j →
        (θ i).comap (Opens.inclusion (inf_le_left : V i ⊓ V j ≤ V i))
            (Opens.isOpenEmbedding_of_le inf_le_left)
          = (θ j).comap (Opens.inclusion (inf_le_right : V i ⊓ V j ≤ V j))
            (Opens.isOpenEmbedding_of_le inf_le_right) := by
      intro i j k
      fin_cases i <;> fin_cases j <;> first
        | exact absurd k (by decide)
        | exact c01
        | exact c02
        | exact c12
    have cv : ∀ p : X × ℝ, ∃ i, p ∈ V i := by
      intro p
      by_cases a : p.2 ≤ 0
      · refine ⟨0, show p.2 < 1 / 2 by linarith, ?_⟩
        rw [projIcc_of_le_left zero_le_one a]
        exact hO₀ ⟨mem_univ _, rfl⟩
      by_cases b : 1 ≤ p.2
      · refine ⟨2, show 1 / 2 < p.2 by linarith, ?_⟩
        rw [projIcc_of_right_le zero_le_one b]
        exact hO₁ ⟨mem_univ _, rfl⟩
      exact ⟨1, show 0 < p.2 ∧ p.2 < 1 from ⟨not_le.1 a, not_le.1 b⟩⟩
    obtain ⟨Θ, k⟩ := exists_glue_of_lt V cv θ cmp
    exact ⟨Θ, k 0, k 1, k 2⟩
  have low : ∀ (Q : Opens (X × ℝ)), (∀ p ∈ Q, p.2 < 0 ∨ p.1.1 ∈ U) →
      (∀ p ∈ Q, p.1.1 ∈ U ∨ p.2 < 0) → Θ.restrict Q = (σ₁.prod lineStructure).restrict Q := by
    intro Q hQ _
    refine restrict_eq_of_forall fun p hp => ?_
    rcases hQ p hp with k | k
    · let R : Opens (X × ℝ) := A ⊓ Q
      have m : p ∈ A := ⟨by linarith, by
        rw [projIcc_of_le_left zero_le_one k.le]
        exact hO₀ ⟨mem_univ _, rfl⟩⟩
      refine ⟨R, ⟨m, hp⟩, ?_⟩
      exact (restrict_eq_of_comap_eq A.isOpen.isOpenEmbedding_subtypeVal ΘA (O := R)
        fun w hw => ⟨⟨w, hw.1⟩, rfl⟩)
    · have p1 : (p.1, projIcc (0 : ℝ) 1 zero_le_one p.2) ∈ Orel :=
        hOr ⟨⟨k, mem_univ _⟩, mem_univ _⟩
      let R₀ : Opens (X × ℝ) := ⟨(fun q : X × ℝ => (q.1, projIcc (0 : ℝ) 1 zero_le_one q.2)) ⁻¹' Orel,
        Orel.isOpen.preimage pc⟩
      by_cases a : p.2 ≤ 0
      · have m : p ∈ A := ⟨by linarith, by
          rw [projIcc_of_le_left zero_le_one a]
          exact hO₀ ⟨mem_univ _, rfl⟩⟩
        refine ⟨A ⊓ Q, ⟨m, hp⟩, ?_⟩
        exact (restrict_eq_of_comap_eq A.isOpen.isOpenEmbedding_subtypeVal ΘA (O := A ⊓ Q)
          fun w hw => ⟨⟨w, hw.1⟩, rfl⟩)
      by_cases b : 1 ≤ p.2
      · have m : p ∈ C := ⟨by linarith, by
          rw [projIcc_of_right_le zero_le_one b]
          exact hO₁ ⟨mem_univ _, rfl⟩⟩
        let R : Opens (X × ℝ) := C ⊓ ⟨{q | q.1.1 ∈ U},
          U.isOpen.preimage (continuous_fst.comp continuous_fst)⟩
        refine ⟨R, ⟨m, k⟩, ?_⟩
        refine (restrict_eq_of_comap_eq C.isOpen.isOpenEmbedding_subtypeVal ΘC (O := R)
          fun w hw => ⟨⟨w, hw.1⟩, rfl⟩).trans ?_
        have vR : IsOpenEmbedding (Subtype.val : R → X × ℝ) := R.isOpen.isOpenEmbedding_subtypeVal
        have i : IsOpenEmbedding (Prod.map (Subtype.val : U₁ → X) (id : ℝ → ℝ)) :=
          U₁.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
        have e : (σ₂.prod lineStructure).comap _ i = (σ₁.prod lineStructure).comap _ i :=
          (comap_prod σ₂ lineStructure U₁.isOpen.isOpenEmbedding_subtypeVal
            IsOpenEmbedding.id).trans ((congrArg (fun τ : DiffStructure _ U₁ =>
              τ.prod (lineStructure.comap id IsOpenEmbedding.id)) σ12.symm).trans
            (comap_prod σ₁ lineStructure U₁.isOpen.isOpenEmbedding_subtypeVal
              IsOpenEmbedding.id).symm)
        exact restrict_eq_of_comap_eq i e fun w hw => ⟨(⟨w.1, hw.2, mem_univ _⟩, w.2), rfl⟩
      · have m : p ∈ B := ⟨not_le.1 a, not_le.1 b⟩
        let R : Opens (X × ℝ) := B ⊓ R₀
        refine ⟨R, ⟨m, p1⟩, ?_⟩
        have q := lineQ σ₁ Orel er R inf_le_left fun y => by rw [inB]; exact y.2.2
        rw [← ΘB] at q
        simp only [DiffStructure.restrict, comap_comp] at q ⊢
        exact q
  have high : ∀ (Q : Opens (X × ℝ)), (∀ p ∈ Q, 1 < p.2) →
      Θ.restrict Q = (σ₂.prod lineStructure).restrict Q := by
    intro Q hQ
    have QC : (Q : Set (X × ℝ)) ⊆ C := fun p hp => by
      have k := hQ p hp
      refine ⟨by linarith, ?_⟩
      rw [projIcc_of_right_le zero_le_one k.le]
      exact hO₁ ⟨mem_univ _, rfl⟩
    exact restrict_eq_of_comap_eq C.isOpen.isOpenEmbedding_subtypeVal ΘC (O := Q)
      fun w hw => ⟨⟨w, QC hw⟩, rfl⟩
  let chart : M × ℝ → OpenPartialHomeomorph (M × ℝ) (ManifoldHalfSpace (n + 2)) := fun x =>
    ((chartAt (ManifoldHalfSpace (n + 1)) x.1).prod
      (OpenPartialHomeomorph.refl ℝ)).transHomeomorph (lastEquiv n).base
  let _ : ChartedSpace (ManifoldHalfSpace (n + 2)) (M × ℝ) :=
    { atlas := range chart
      chartAt := chart
      mem_chart_source := fun x => ⟨mem_chart_source _ x.1, mem_univ _⟩
      chart_mem_atlas := fun x => mem_range_self x }
  set G₀ := (σ.prod lineStructure).changeModel (lastEquiv n) with hG₀
  set G₁ := (σ'.prod lineStructure).changeModel (lastEquiv n) with hG₁
  have m1c : Continuous fun p : M × ℝ => p.1 := continuous_fst
  have m2c : Continuous fun p : M × ℝ => p.2 := continuous_snd
  let V₀ : Opens (M × ℝ) := ⟨{p | p.2 < 0 ∨ p.1 ∈ U},
    (isOpen_Iio.preimage m2c).union (U.isOpen.preimage m1c)⟩
  let V₁ : Opens (M × ℝ) := ⟨{p | 1 < p.2 ∨ p.1 ∈ U},
    (isOpen_Ioi.preimage m2c).union (U.isOpen.preimage m1c)⟩
  set U' : Opens (M × ℝ) := V₀ ⊔ V₁ with hU'
  have G01 : ∀ {Y : Type _} [TopologicalSpace Y] (i : Y → M × ℝ) (io : IsOpenEmbedding i),
      (∀ y, (i y).1 ∈ U) → G₀.comap i io = G₁.comap i io := by
    intro Y _ i io k
    have vU : IsOpenEmbedding (Subtype.val : U → M) := U.isOpen.isOpenEmbedding_subtypeVal
    have j : IsOpenEmbedding (Prod.map (Subtype.val : U → M) (id : ℝ → ℝ)) :=
      vU.prodMap IsOpenEmbedding.id
    have a : (σ.prod lineStructure).comap _ j = (σ'.prod lineStructure).comap _ j := by
      rw [comap_prod σ lineStructure vU IsOpenEmbedding.id,
        comap_prod σ' lineStructure vU IsOpenEmbedding.id]
      exact congrArg (fun τ : DiffStructure _ U => τ.prod (lineStructure.comap id
        IsOpenEmbedding.id)) σU
    let l : Y → U × ℝ := fun y => (⟨(i y).1, k y⟩, (i y).2)
    have lo : IsOpenEmbedding l := IsOpenEmbedding.of_comp l j io
    have b : ∀ τ : DiffStructure (manifoldModel (n + 1)) M,
        ((τ.prod lineStructure).changeModel (lastEquiv n)).comap i io
          = (((τ.prod lineStructure).comap _ j).changeModel (lastEquiv n)).comap l lo := by
      intro τ
      rw [changeModel_comap, comap_comp]
      rfl
    rw [hG₀, hG₁, b, b, a]
  have vU' : IsOpenEmbedding (Subtype.val : U' → M × ℝ) := U'.isOpen.isOpenEmbedding_subtypeVal
  let P₀ : Opens U' := ⟨Subtype.val ⁻¹' (V₀ : Set (M × ℝ)), V₀.isOpen.preimage continuous_subtype_val⟩
  let P₁ : Opens U' := ⟨Subtype.val ⁻¹' (V₁ : Set (M × ℝ)), V₁.isOpen.preimage continuous_subtype_val⟩
  obtain ⟨ρ', ρ0, ρ1⟩ : ∃ ρ' : DiffStructure (manifoldModel (n + 2)) U',
      ρ'.restrict P₀ = G₀.comap (Subtype.val ∘ Subtype.val)
        (vU'.comp P₀.isOpen.isOpenEmbedding_subtypeVal) ∧
      ρ'.restrict P₁ = G₁.comap (Subtype.val ∘ Subtype.val)
        (vU'.comp P₁.isOpen.isOpenEmbedding_subtypeVal) := by
    let V : Fin 2 → Opens U' := ![P₀, P₁]
    let θ : ∀ i, DiffStructure (manifoldModel (n + 2)) (V i) :=
      Fin.cons (G₀.comap (Subtype.val ∘ Subtype.val)
        (vU'.comp P₀.isOpen.isOpenEmbedding_subtypeVal))
        (Fin.cons (G₁.comap (Subtype.val ∘ Subtype.val)
          (vU'.comp P₁.isOpen.isOpenEmbedding_subtypeVal)) finZeroElim)
    have c01 : (G₀.comap (Subtype.val ∘ Subtype.val)
            (vU'.comp P₀.isOpen.isOpenEmbedding_subtypeVal)).comap
          (Opens.inclusion (inf_le_left : P₀ ⊓ P₁ ≤ P₀)) (Opens.isOpenEmbedding_of_le inf_le_left)
        = (G₁.comap (Subtype.val ∘ Subtype.val)
            (vU'.comp P₁.isOpen.isOpenEmbedding_subtypeVal)).comap
          (Opens.inclusion (inf_le_right : P₀ ⊓ P₁ ≤ P₁))
          (Opens.isOpenEmbedding_of_le inf_le_right) := by
      rw [comap_comp, comap_comp]
      refine G01 _ _ fun y => ?_
      rcases y.2.1 with k | k
      · rcases y.2.2 with k' | k'
        · have a : y.1.1.2 < 0 := k
          have b : 1 < y.1.1.2 := k'
          linarith
        · exact k'
      · exact k
    have cmp : ∀ i j, i < j →
        (θ i).comap (Opens.inclusion (inf_le_left : V i ⊓ V j ≤ V i))
            (Opens.isOpenEmbedding_of_le inf_le_left)
          = (θ j).comap (Opens.inclusion (inf_le_right : V i ⊓ V j ≤ V j))
            (Opens.isOpenEmbedding_of_le inf_le_right) := by
      intro i j k
      fin_cases i <;> fin_cases j <;> first
        | exact absurd k (by decide)
        | exact c01
    have cv : ∀ w : U', ∃ i, w ∈ V i := by
      intro w
      rcases w.2 with k | k
      · exact ⟨0, k⟩
      · exact ⟨1, k⟩
    obtain ⟨ρ', k⟩ := exists_glue_of_lt V cv θ cmp
    exact ⟨ρ', k 0, k 1⟩
  set f := swapFactors M s with hf
  set Λ := (Θ.changeModel (reorderEquiv n s)).comap f f.isOpenEmbedding with hΛ
  have jo : IsOpenEmbedding (Prod.map (Subtype.val : U' → M × ℝ) (id : (Fin s → ℝ) → _)) :=
    vU'.prodMap IsOpenEmbedding.id
  have piece : ∀ (τ : DiffStructure (manifoldModel (n + 1)) M) (Q : Opens (X × ℝ))
      (_ : Θ.restrict Q = (((τ.prod (euclidean s)).changeModel κ).prod lineStructure).restrict Q)
      {Y : Type _} [TopologicalSpace Y] (i : Y → (M × ℝ) × (Fin s → ℝ)) (io : IsOpenEmbedding i),
      (∀ y, f (i y) ∈ Q) → Λ.comap i io
        = (((τ.prod lineStructure).changeModel (lastEquiv n)).prod (euclidean s)).comap i io := by
    intro τ Q e Y _ i io k
    have fi : IsOpenEmbedding (f ∘ i) := f.isOpenEmbedding.comp io
    have a : Λ.comap i io = (Θ.comap (f ∘ i) fi).changeModel (reorderEquiv n s) := by
      rw [hΛ, comap_comp, changeModel_comap]
    have b : (((τ.prod lineStructure).changeModel (lastEquiv n)).prod (euclidean s)).comap i io
        = ((((τ.prod (euclidean s)).changeModel κ).prod lineStructure).comap (f ∘ i)
          fi).changeModel (reorderEquiv n s) := by
      rw [← reorder_transport τ, comap_comp, changeModel_comap]
    rw [a, b, comap_eq_of_eq_restrict e fi k]
  have hρ' : Λ.comap (Prod.map Subtype.val id) jo = ρ'.prod (euclidean s) := by
    let R₀ : Opens (U' × (Fin s → ℝ)) := ⟨Prod.fst ⁻¹' (P₀ : Set U'), P₀.isOpen.preimage continuous_fst⟩
    have side : ∀ (τ : DiffStructure (manifoldModel (n + 1)) M) (Q : Opens (X × ℝ))
        (_ : Θ.restrict Q = (((τ.prod (euclidean s)).changeModel κ).prod lineStructure).restrict Q)
        (P : Opens U') (R : Opens (U' × (Fin s → ℝ)))
        (_ : ∀ z ∈ R, z.1 ∈ P)
        (_ : ∀ z ∈ R, f (Prod.map Subtype.val id z) ∈ Q)
        (_ : ρ'.restrict P = ((τ.prod lineStructure).changeModel (lastEquiv n)).comap
          (Subtype.val ∘ Subtype.val) (vU'.comp P.isOpen.isOpenEmbedding_subtypeVal)),
        (Λ.comap (Prod.map Subtype.val id) jo).restrict R
          = (ρ'.prod (euclidean s)).restrict R := by
      intro τ Q e P R RP RQ eρ
      have vR : IsOpenEmbedding (Subtype.val : R → U' × (Fin s → ℝ)) :=
        R.isOpen.isOpenEmbedding_subtypeVal
      have vP : IsOpenEmbedding (Subtype.val : P → U') := P.isOpen.isOpenEmbedding_subtypeVal
      change (Λ.comap _ jo).comap _ vR = (ρ'.prod (euclidean s)).comap _ vR
      rw [comap_comp, piece τ Q e _ (jo.comp vR) fun z => RQ z.1 z.2]
      let l : R → P × (Fin s → ℝ) := fun z => (⟨z.1.1, RP z.1 z.2⟩, z.1.2)
      have lm : IsOpenEmbedding (Prod.map (Subtype.val : P → U') (id : (Fin s → ℝ) → _)) :=
        vP.prodMap IsOpenEmbedding.id
      have lo : IsOpenEmbedding l := IsOpenEmbedding.of_comp l lm vR
      have vm : IsOpenEmbedding (Prod.map (Subtype.val ∘ Subtype.val : P → M × ℝ)
          (id : (Fin s → ℝ) → _)) := (vU'.comp vP).prodMap IsOpenEmbedding.id
      have a : (((τ.prod lineStructure).changeModel (lastEquiv n)).prod (euclidean s)).comap
            (Prod.map Subtype.val id ∘ Subtype.val) (jo.comp vR)
          = ((((τ.prod lineStructure).changeModel (lastEquiv n)).prod (euclidean s)).comap _
            vm).comap l lo := by
        rw [comap_comp]
        rfl
      have b : (ρ'.prod (euclidean s)).comap Subtype.val vR
          = ((ρ'.prod (euclidean s)).comap _ lm).comap l lo := by
        rw [comap_comp]
        rfl
      rw [a, b, comap_prod _ (euclidean s) (vU'.comp vP) IsOpenEmbedding.id,
        comap_prod ρ' (euclidean s) vP IsOpenEmbedding.id]
      exact congrArg (fun θ : DiffStructure _ P =>
        (θ.prod ((euclidean s).comap id IsOpenEmbedding.id)).comap l lo) eρ.symm
    let Q₀ : Opens (X × ℝ) := ⟨{p | p.2 < 0 ∨ p.1.1 ∈ U},
      (isOpen_Iio.preimage rv).union (U.isOpen.preimage (continuous_fst.comp continuous_fst))⟩
    let Q₁ : Opens (X × ℝ) := ⟨{p | 1 < p.2},
      isOpen_Ioi.preimage rv⟩
    let Q₂ : Opens (X × ℝ) := ⟨{p | p.1.1 ∈ U},
      U.isOpen.preimage (continuous_fst.comp continuous_fst)⟩
    have e0 := low Q₀ (fun p hp => hp) fun p hp => hp.symm
    have e1 := high Q₁ fun p hp => hp
    have e2 := low Q₂ (fun p hp => Or.inr hp) fun p hp => Or.inl hp
    have e2' : Θ.restrict Q₂ = (σ₂.prod lineStructure).restrict Q₂ := by
      rw [e2]
      have i : IsOpenEmbedding (Prod.map (Subtype.val : U₁ → X) (id : ℝ → ℝ)) :=
        U₁.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
      have e : (σ₁.prod lineStructure).comap _ i = (σ₂.prod lineStructure).comap _ i :=
        (comap_prod σ₁ lineStructure U₁.isOpen.isOpenEmbedding_subtypeVal
          IsOpenEmbedding.id).trans ((congrArg (fun τ : DiffStructure _ U₁ =>
            τ.prod (lineStructure.comap id IsOpenEmbedding.id)) σ12).trans
          (comap_prod σ₂ lineStructure U₁.isOpen.isOpenEmbedding_subtypeVal
            IsOpenEmbedding.id).symm)
      exact restrict_eq_of_comap_eq i e fun w hw => ⟨(⟨w.1, hw, mem_univ _⟩, w.2), rfl⟩
    have r0 := side σ Q₀ e0 P₀ R₀ (fun z hz => hz) (fun z hz => hz) ρ0
    let R₁' : Opens (U' × (Fin s → ℝ)) := ⟨{z | 1 < (z.1 : M × ℝ).2}, isOpen_Ioi.preimage
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))⟩
    let R₂ : Opens (U' × (Fin s → ℝ)) := ⟨{z | (z.1 : M × ℝ).1 ∈ U}, U.isOpen.preimage
      (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))⟩
    have r1 := side σ' Q₁ e1 P₁ R₁' (fun z hz => Or.inl hz) (fun z hz => hz) ρ1
    have r2 := side σ' Q₂ e2' P₁ R₂ (fun z hz => Or.inr hz) (fun z hz => hz) ρ1
    let V : Fin 3 → Opens (U' × (Fin s → ℝ)) := ![R₀, R₁', R₂]
    refine eq_of_restrict_cover V (fun z => ?_) fun i => ?_
    · rcases z.1.2 with k | k
      · exact ⟨0, k⟩
      · rcases k with k | k
        · exact ⟨1, k⟩
        · exact ⟨2, k⟩
    · fin_cases i
      exacts [r0, r1, r2]
  have : MetrizableSpace (M × ℝ) := inferInstance
  obtain ⟨σh, σhU, -⟩ := product_structure (m := n + 2) hs (M := M × ℝ) Λ U' ρ' hρ'
    (Or.inl (by omega))
  have aff : IsOpenEmbedding fun r : ℝ => 4 * r - 2 :=
    ((Homeomorph.mulLeft₀ (4 : ℝ) (by norm_num)).trans
      (Homeomorph.addRight (-2 : ℝ))).isOpenEmbedding
  have am : IsOpenEmbedding (Prod.map (id : M → M) fun r : ℝ => 4 * r - 2) :=
    IsOpenEmbedding.id.prodMap aff
  set β := (σh.changeModel (lastEquiv n).symm).comap _ am with hβ
  have restr : ∀ (τ : DiffStructure (manifoldModel (n + 1)) M) (V : Opens (M × ℝ)) (_ : V ≤ U')
      (P : Opens U') (_ : ∀ w : U', (w : M × ℝ) ∈ V → w ∈ P)
      (_ : ρ'.restrict P = ((τ.prod lineStructure).changeModel (lastEquiv n)).comap
        (Subtype.val ∘ Subtype.val) (vU'.comp P.isOpen.isOpenEmbedding_subtypeVal))
      (O : Opens (M × ℝ)) (_ : ∀ z ∈ O, Prod.map id (fun r : ℝ => 4 * r - 2) z ∈ V),
      β.restrict O = (τ.prod lineStructure).restrict O := by
    intro τ V VU P VP eρ O OV
    have vO : IsOpenEmbedding (Subtype.val : O → M × ℝ) := O.isOpen.isOpenEmbedding_subtypeVal
    have vP : IsOpenEmbedding (Subtype.val : P → U') := P.isOpen.isOpenEmbedding_subtypeVal
    set a : O → M × ℝ := Prod.map id (fun r : ℝ => 4 * r - 2) ∘ Subtype.val with ha
    have ao : IsOpenEmbedding a := am.comp vO
    let l : O → P := fun z => ⟨⟨a z, VU (OV z.1 z.2)⟩, VP _ (OV z.1 z.2)⟩
    have lo : IsOpenEmbedding l :=
      IsOpenEmbedding.of_comp l (g := Subtype.val ∘ Subtype.val) (vU'.comp vP) ao
    have b : σh.comap a ao = ((τ.prod lineStructure).changeModel (lastEquiv n)).comap a ao := by
      have c : σh.comap a ao = (ρ'.restrict P).comap l lo := by
        rw [← σhU]
        simp only [DiffStructure.restrict, comap_comp]
        rfl
      rw [c, eρ, comap_comp]
      rfl
    have d : (τ.prod lineStructure).comap _ am = τ.prod lineStructure := by
      rw [comap_prod τ lineStructure IsOpenEmbedding.id aff, DiffStructure.comap_id,
        lineStructure_comap_affine aff (p := 4) (q := -2) (by norm_num) fun r => by ring]
    change β.comap _ vO = (τ.prod lineStructure).comap _ vO
    have e : β.comap Subtype.val vO = (σh.comap a ao).changeModel (lastEquiv n).symm := by
      rw [hβ, comap_comp, changeModel_comap]
    rw [e, b, changeModel_comap, changeModel_symm]
    conv_rhs => rw [← d]
    rw [comap_comp]
  let N₀ : Opens (M × ℝ) := ⟨{p | p.2 < 1 / 2}, isOpen_Iio.preimage m2c⟩
  let N₁ : Opens (M × ℝ) := ⟨{p | 3 / 4 < p.2}, isOpen_Ioi.preimage m2c⟩
  have b0 : β.restrict N₀ = (σ.prod lineStructure).restrict N₀ := by
    refine restr σ V₀ le_sup_left P₀ (fun w hw => hw) ρ0 N₀ fun z hz => Or.inl ?_
    have k : z.2 < 1 / 2 := hz
    change 4 * z.2 - 2 < 0
    linarith
  have b1 : β.restrict N₁ = (σ'.prod lineStructure).restrict N₁ := by
    refine restr σ' V₁ le_sup_right P₁ (fun w hw => hw) ρ1 N₁ fun z hz => Or.inl ?_
    have k : 3 / 4 < z.2 := hz
    change 1 < 4 * z.2 - 2
    linarith
  let NU : Opens (M × ℝ) := ⟨{p | p.1 ∈ U}, U.isOpen.preimage m1c⟩
  have bU : β.restrict NU = (σ.prod lineStructure).restrict NU :=
    restr σ V₀ le_sup_left P₀ (fun w hw => hw) ρ0 NU fun z hz => Or.inr hz
  obtain ⟨Δ, ⟨A', A'low, eA⟩, ⟨C', C'1, eC⟩, B', jB, Bmem, g1, g2⟩ :=
    exists_concordance_of_product_ends σ σ' β N₀ N₁
      (fun u r hr => show r < 1 / 2 by linarith) (fun u => show (3 : ℝ) / 4 < 1 by norm_num) b0 b1
  have cond : Δ.IsConditioned := by
    refine isConditioned_of_agreeNear ⟨A', ?_, eA⟩ ⟨C', ?_, eC⟩
    · rintro ⟨x, t⟩ ⟨-, ht⟩
      rw [mem_singleton_iff] at ht
      refine A'low _ ?_
      change (t : ℝ) < 1 / 4
      have ht' : t = 0 := ht
      rw [ht', Set.Icc.coe_zero]
      norm_num
    · rintro ⟨x, t⟩ ⟨-, ht⟩
      rw [mem_singleton_iff] at ht
      change t = 1 at ht
      rw [ht]
      exact C'1 x
  refine ⟨Δ, cond, ?_⟩
  let T : Opens (M × unitInterval) := ⟨(U : Set M) ×ˢ univ, U.isOpen.prod isOpen_univ⟩
  refine ⟨T, subset_rfl, restrict_eq_of_forall fun z hz => ?_⟩
  by_cases a : (z.2 : ℝ) < 1 / 4
  · refine ⟨T ⊓ A', ⟨hz, A'low z a⟩, ?_⟩
    exact restrict_eq_of_comap_eq A'.isOpen.isOpenEmbedding_subtypeVal eA (O := T ⊓ A')
      fun w hw => ⟨⟨w, hw.2⟩, rfl⟩
  by_cases b : (z.2 : ℝ) < 1
  swap
  · have t1 : z.2 = 1 := Subtype.ext (le_antisymm z.2.2.2 (not_lt.1 b))
    have e : z = (z.1, 1) := Prod.ext rfl t1
    refine ⟨T ⊓ C', ⟨hz, e ▸ C'1 z.1⟩, ?_⟩
    refine (restrict_eq_of_comap_eq C'.isOpen.isOpenEmbedding_subtypeVal eC (O := T ⊓ C')
      fun w hw => ⟨⟨w, hw.2⟩, rfl⟩).trans ?_
    have vU : IsOpenEmbedding (Subtype.val : U → M) := U.isOpen.isOpenEmbedding_subtypeVal
    have i : IsOpenEmbedding (Prod.map (Subtype.val : U → M) (id : unitInterval → _)) :=
      vU.prodMap IsOpenEmbedding.id
    have k : (σ'.prod interval).comap _ i = (σ.prod interval).comap _ i := by
      rw [comap_prod σ' interval vU IsOpenEmbedding.id, comap_prod σ interval vU
        IsOpenEmbedding.id]
      exact congrArg (fun τ : DiffStructure _ U => τ.prod (interval.comap id
        IsOpenEmbedding.id)) σU.symm
    exact restrict_eq_of_comap_eq i k fun w hw => ⟨(⟨w.1, hw.1.1⟩, w.2), rfl⟩
  · let Q : Opens (M × unitInterval) := T ⊓ ⟨{w | 0 < (w.2 : ℝ) ∧ (w.2 : ℝ) < 1},
      (isOpen_Ioi.preimage (continuous_subtype_val.comp continuous_snd)).inter
        (isOpen_Iio.preimage (continuous_subtype_val.comp continuous_snd))⟩
    have zQ : z ∈ Q := ⟨hz, by linarith, b⟩
    refine ⟨Q, zQ, ?_⟩
    have QB : Q ≤ B' := fun w hw => Bmem w hw.2.1 hw.2.2
    have i : IsOpenEmbedding (Opens.inclusion QB) := Opens.isOpenEmbedding_of_le QB
    have jQ : IsOpenEmbedding fun w : Q => (w.1.1, (w.1.2 : ℝ)) := jB.comp i
    have e : β.restrict NU = (σ.prod lineStructure).restrict NU := bU
    refine eq_of_smooth_line σ β NU e Q (fun w hw => hw.2) (fun w hw => hw.1.1) jQ _ ?_ ?_
    · have c : β.comap _ jQ = (β.comap _ jB).comap (Opens.inclusion QB) i :=
        (comap_comp β i jB).symm
      have d : Δ.total.restrict Q = (Δ.total.restrict B').comap (Opens.inclusion QB) i := by
        rw [DiffStructure.restrict, DiffStructure.restrict, comap_comp]
        rfl
      rw [c, d]
      exact smooth_into_comap i (g1.comp ((Δ.total.restrict B').smooth_comap i))
    · have c : β.comap _ jQ = (β.comap _ jB).comap (Opens.inclusion QB) i :=
        (comap_comp β i jB).symm
      have d : Δ.total.restrict Q = (Δ.total.restrict B').comap (Opens.inclusion QB) i := by
        rw [DiffStructure.restrict, DiffStructure.restrict, comap_comp]
        rfl
      rw [c, d]
      exact smooth_into_comap i (g2.comp ((β.comap _ jB).smooth_comap i))

end Novikov
