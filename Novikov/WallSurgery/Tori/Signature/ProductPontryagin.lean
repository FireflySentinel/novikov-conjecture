module

public import Novikov.SmoothPontryagin
public import Novikov.CupNaturality
public import Novikov.HirzebruchClass
public import Novikov.ProjectiveProductPontryagin
public import Novikov.WallSurgery.Tori.Normal.TorusManifold

@[expose] public section

noncomputable section

open CategoryTheory Opposite Set Function Topology Filter Matrix Convexity
open scoped Manifold ContDiff Simplicial Matrix

namespace Novikov.WallSurgery.Tori

open PontryaginDef

attribute [local instance] ClosedOrientedManifold.charts

variable {d₁ r : ℕ}

def extendLinear (k : ℕ) {n : SimplexCategory} (g : LinearBarSimplex d₁ n) :
    LinearBarSimplex (d₁ + k) n := fun i j =>
  ⟨fun x => Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (g i j x) 0 0 (1 : Matrix (Fin k) (Fin k) ℝ)),
    (Continuous.matrix_fromBlocks (g i j).continuous continuous_const continuous_const
      continuous_const).matrix_reindex _ _⟩

theorem extendLinear_mulVec (k : ℕ) {n : SimplexCategory} (g : LinearBarSimplex d₁ n)
    (i j : Fin (n.len + 1)) (x : Weight n) (v : Fin (d₁ + k) → ℝ) :
    extendLinear k g i j x *ᵥ v =
      Fin.append (g i j x *ᵥ fun a => v (Fin.castAdd k a)) fun b => v (Fin.natAdd d₁ b) := by
  funext a
  change (Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (g i j x) 0 0 (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ v) a = _
  rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm]
  change (Matrix.fromBlocks (g i j x) 0 0 (1 : Matrix (Fin k) (Fin k) ℝ) *ᵥ
    (v ∘ finSumFinEquiv)) (finSumFinEquiv.symm a) = _
  rw [Matrix.fromBlocks_mulVec]
  refine Fin.addCases (fun a => ?_) (fun b => ?_) a
  · rw [finSumFinEquiv_symm_apply_castAdd, Fin.append_left, Sum.elim_inl, Matrix.zero_mulVec,
      add_zero]
    rfl
  · rw [finSumFinEquiv_symm_apply_natAdd, Fin.append_right, Sum.elim_inr, Matrix.zero_mulVec,
      zero_add, Matrix.one_mulVec]
    rfl

theorem isLinearBarSimplex_extendLinear (k : ℕ) {n : SimplexCategory} {g : LinearBarSimplex d₁ n}
    (hg : IsLinearBarSimplex g) : IsLinearBarSimplex (extendLinear k g) := by
  constructor
  · intro i x
    change Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (g i i x) 0 0 (1 : Matrix (Fin k) (Fin k) ℝ)) = 1
    rw [hg.1, Matrix.fromBlocks_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]
  · intro i j l x
    change Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (g i l x) 0 0 (1 : Matrix (Fin k) (Fin k) ℝ)) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (g j l x) 0 0 (1 : Matrix (Fin k) (Fin k) ℝ)) *
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (g i j x) 0 0 (1 : Matrix (Fin k) (Fin k) ℝ))
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply, ← hg.2]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one]

theorem stableCochain_extendLinear {q : ℕ} {c : LinearStableCochain q}
    (hc : IsLinearStableCocycle c) (k : ℕ) (g : LinearBarSimplex d₁ ⦋q⦌)
    (hg : IsLinearBarSimplex g) : c (d₁ + k) (extendLinear k g) = c d₁ g := by
  induction k with
  | zero =>
    refine congrArg (c d₁) (funext fun i => funext fun j => ContinuousMap.ext fun x => ?_)
    refine Matrix.ext_of_mulVec_single fun a => ?_
    change extendLinear 0 g i j x *ᵥ _ = _
    rw [extendLinear_mulVec]
    funext b
    exact Fin.append_left (m := d₁) (n := 0) _ _ b
  | succ k ih =>
    refine (hc.1 (d₁ + k) (extendLinear k g) (extendLinear (k + 1) g)
      (isLinearBarSimplex_extendLinear k hg) (isLinearBarSimplex_extendLinear (k + 1) hg)
      (fun i j x v => ?_)).symm.trans ih
    refine (extendLinear_mulVec (k + 1) g i j x v).trans ?_
    refine Eq.trans ?_ (congrArg (fun w => Fin.snoc (α := fun _ => ℝ) w (v (Fin.last (d₁ + k))))
      (extendLinear_mulVec k g i j x (Fin.init v))).symm
    funext a
    refine Fin.lastCases ?_ (fun a => ?_) a
    · exact (Fin.append_right (m := d₁) (n := k + 1) _ _ (Fin.last k)).trans
        (Fin.snoc_last (α := fun _ => ℝ) _ _).symm
    · rw [Fin.snoc_castSucc]
      refine Fin.addCases (fun a => ?_) (fun b => ?_) a
      · rw [show (Fin.castAdd k a).castSucc = Fin.castAdd (k + 1) a from rfl, Fin.append_left,
          Fin.append_left]
        rfl
      · rw [show (Fin.natAdd d₁ b).castSucc = Fin.natAdd d₁ b.castSucc from rfl, Fin.append_right,
          Fin.append_right]
        rfl

theorem torus_ball_subset_source (t t' : Torus r) (w : Torus r) (h : w ∈ Metric.ball t (1 / 8))
    (h' : t' ∈ Metric.ball t (1 / 8)) : w ∈ (torusBaseChart (torusBase t')).source := by
  intro i _
  change w i ∈ ({((torusBase t' i : ℝ) : AddCircle (1 : ℝ))}ᶜ : Set (AddCircle (1 : ℝ)))
  intro e
  have d : dist (w i) (t' i) < 1 / 4 := by
    refine lt_of_le_of_lt (dist_le_pi_dist w t' i) ?_
    have := dist_triangle_right w t' t
    have h₁ := Metric.mem_ball.mp h
    have h₂ := Metric.mem_ball.mp h'
    linarith
  have half : ((torusBase t' i : ℝ) : AddCircle (1 : ℝ)) - t' i =
      ((-(1 / 2) : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← torusMk_torusBase t' i, ← AddCircle.coe_sub]
    exact congrArg _ (by ring)
  rw [dist_eq_norm, Set.mem_singleton_iff.mp e, half] at d
  have n : ‖((-(1 / 2) : ℝ) : AddCircle (1 : ℝ))‖ = 1 / 2 := by
    rw [AddCircle.coe_neg, norm_neg, AddCircle.norm_half_period_eq]
    norm_num
  rw [n] at d
  norm_num at d

theorem isSmoothTangentPullback_productFst {d : ℕ} (h : d₁ + r = d)
    (N : ClosedOrientedManifold.{0} d₁) (P : ClosedOrientedManifold.{0} d)
    (Φ : P.space ≃ₜ N.space × Torus r)
    (hΦ : ∀ a : OpenPartialHomeomorph N.space (Fin d₁ → ℝ), IsSmoothChart N a → ∀ t : Torus r,
      IsSmoothChart P (Φ.transOpenPartialHomeomorph
        (productAtlasChart h a (torusBaseChart (torusBase t)))))
    {q : ℕ} {c : LinearStableCochain (q + 1)} (hc : IsLinearStableCocycle c)
    (a : rationalCohomology N.space (q + 1)) (ha : IsSmoothTangentPullback N q c a) :
    IsSmoothTangentPullback P q c (rationalCohomologyMap
      (TopCat.ofHom ⟨fun x => (Φ x).1, continuous_fst.comp Φ.continuous⟩) (q + 1) a) := by
  subst h
  let p : P.space ⟶ N.space :=
    TopCat.ofHom ⟨fun x => (Φ x).1, continuous_fst.comp Φ.continuous⟩
  obtain ⟨b, hb, C, hC, correction, hcor⟩ := ha
  have hz (x : N.space) : ∃ z, x ∈ C.U z := mem_iUnion.1 (C.covers (mem_univ x))
  choose z hz using hz
  let D : TangentChartCover P :=
    { U := fun x => Φ ⁻¹' (C.U (z (Φ x).1) ×ˢ Metric.ball (Φ x).2 (1 / 8))
      open_U := fun x => ((C.open_U _).prod Metric.isOpen_ball).preimage Φ.continuous
      covers := fun x _ => mem_iUnion.2 ⟨x, hz _, Metric.mem_ball_self (by norm_num)⟩
      charts := fun x => Φ.transOpenPartialHomeomorph
        (productAtlasChart rfl (C.charts (Φ x).1) (torusBaseChart (torusBase (Φ x).2)))
      chart_contains := fun x y hxy w hw =>
        ⟨C.chart_contains (Φ x).1 (z (Φ y).1) hxy.1 hw.1,
          torus_ball_subset_source (Φ y).2 (Φ x).2 (Φ w).2 hw.2 hxy.2⟩ }
  have hsmall (n : SimplexCategoryᵒᵖ) (s : (TopCat.toSSet.obj P.space).obj n)
      (hs : s ∈ D.small.obj n) : (TopCat.toSSet.map p).app n s ∈ C.small.obj n := by
    obtain ⟨i, hi⟩ := hs
    refine ⟨z (Φ i).1, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (hi ⟨t, rfl⟩).1
  refine ⟨rationalCocyclePullback p (q + 1) b, ?_, D, fun x => hΦ _ (hC _) _,
    fun s => correction ⟨(TopCat.toSSet.map p).app _ s.val, hsmall _ _ s.property⟩,
    fun s g hg ht => ?_⟩
  · rw [rationalCohomologyClass_pullback, hb]
  · let s' : C.small.obj (op ⦋q + 1⦌) :=
      ⟨(TopCat.toSSet.map p).app _ s.val, hsmall _ _ s.property⟩
    let pt (x : Weight ⦋q + 1⦌) : P.space := (P.space.toSSetObjEquiv (op ⦋q + 1⦌) s.val) x
    let vx (i : Fin (q + 2)) : P.space := pt (StdSimplex.single i)
    have mem (i : Fin (q + 2)) (x : Weight ⦋q + 1⦌) :
        (Φ (pt x)).1 ∈ (C.charts (Φ (vx i)).1).source ∧
          (Φ (pt x)).2 ∈ (torusBaseChart (torusBase (Φ (vx i)).2)).source :=
      (D.chartSimplex s).image_mem i x
    have smooth (e e' : OpenPartialHomeomorph N.space (Fin d₁ → ℝ)) (he : IsSmoothChart N e)
        (he' : IsSmoothChart N e') :
        ContDiffOn ℝ ∞ (e.symm.trans e') (e.symm.trans e').source :=
      contDiffOn_chartTransition he he'
    have diff (i j : Fin (q + 2)) (x : Weight ⦋q + 1⦌) :
        DifferentiableAt ℝ (fun w => C.charts (Φ (vx j)).1 ((C.charts (Φ (vx i)).1).symm w))
          (C.charts (Φ (vx i)).1 (Φ (pt x)).1) := by
      let e := C.charts (Φ (vx i)).1
      let e' := C.charts (Φ (vx j)).1
      have hm : e (Φ (pt x)).1 ∈ (e.symm.trans e').source := by
        refine ⟨e.map_source (mem i x).1, ?_⟩
        change e.symm (e (Φ (pt x)).1) ∈ e'.source
        rw [e.left_inv (mem i x).1]
        exact (mem j x).1
      exact ((smooth e e' (hC _) (hC _)).contDiffAt
        ((e.symm.trans e').open_source.mem_nhds hm)).differentiableAt (by simp)
    let gN : LinearBarSimplex d₁ ⦋q + 1⦌ := fun i j =>
      ⟨fun x => LinearMap.toMatrix' (fderiv ℝ
          (fun w => C.charts (Φ (vx j)).1 ((C.charts (Φ (vx i)).1).symm w))
          (C.charts (Φ (vx i)).1 (Φ (pt x)).1)).toLinearMap, by
        let e := C.charts (Φ (vx i)).1
        let e' := C.charts (Φ (vx j)).1
        have hpt : Continuous pt := (P.space.toSSetObjEquiv (op ⦋q + 1⦌) s.val).continuous
        have hco : Continuous fun x => e (Φ (pt x)).1 :=
          e.continuousOn.comp_continuous (continuous_fst.comp (Φ.continuous.comp hpt))
            fun x => (mem i x).1
        have hd : Continuous fun x => fderiv ℝ (e.symm.trans e') (e (Φ (pt x)).1) := by
          refine ((smooth e e' (hC _) (hC _)).continuousOn_fderiv_of_isOpen
            (e.symm.trans e').open_source (by simp)).comp_continuous hco fun x => ?_
          refine ⟨e.map_source (mem i x).1, ?_⟩
          change e.symm (e (Φ (pt x)).1) ∈ e'.source
          rw [e.left_inv (mem i x).1]
          exact (mem j x).1
        exact (LinearMap.continuous_of_finiteDimensional
          (LinearMap.toMatrix'.toLinearMap ∘ₗ ContinuousLinearMap.coeLM ℝ :
            ((Fin d₁ → ℝ) →L[ℝ] (Fin d₁ → ℝ)) →ₗ[ℝ] Matrix (Fin d₁) (Fin d₁) ℝ)).comp hd⟩
    have gN_mulVec (i j : Fin (q + 2)) (x : Weight ⦋q + 1⦌) (v : Fin d₁ → ℝ) :
        gN i j x *ᵥ v = fderiv ℝ
          (fun w => C.charts (Φ (vx j)).1 ((C.charts (Φ (vx i)).1).symm w))
          (C.charts (Φ (vx i)).1 (Φ (pt x)).1) v := by
      change LinearMap.toMatrix' _ *ᵥ v = _
      rw [LinearMap.toMatrix'_mulVec]
      rfl
    have htN : IsTangentDerivative (C.chartSimplex s') gN := fun i j x v => gN_mulVec i j x v
    have hgN : IsLinearBarSimplex gN := by
      constructor
      · intro i x
        refine Matrix.ext_of_mulVec_single fun k => ?_
        rw [gN_mulVec, Matrix.one_mulVec]
        let e := C.charts (Φ (vx i)).1
        have near : (fun w => e (e.symm w)) =ᶠ[𝓝 (e (Φ (pt x)).1)] id := by
          filter_upwards [e.open_target.mem_nhds (e.map_source (mem i x).1)] with w hw
          exact e.right_inv hw
        rw [near.fderiv_eq, fderiv_id]
        rfl
      · intro i j l x
        refine Matrix.ext_of_mulVec_single fun k => ?_
        rw [← Matrix.mulVec_mulVec, gN_mulVec, gN_mulVec, gN_mulVec]
        let e := C.charts (Φ (vx i)).1
        let e' := C.charts (Φ (vx j)).1
        let e'' := C.charts (Φ (vx l)).1
        have hm : e (Φ (pt x)).1 ∈ (e.symm.trans e').source := by
          refine ⟨e.map_source (mem i x).1, ?_⟩
          change e.symm (e (Φ (pt x)).1) ∈ e'.source
          rw [e.left_inv (mem i x).1]
          exact (mem j x).1
        have near : (fun w => e'' (e.symm w)) =ᶠ[𝓝 (e (Φ (pt x)).1)]
            (fun w => e'' (e'.symm w)) ∘ fun w => e' (e.symm w) := by
          filter_upwards [(e.symm.trans e').open_source.mem_nhds hm] with w hw
          change e'' (e.symm w) = e'' (e'.symm (e' (e.symm w)))
          rw [e'.left_inv (show e.symm w ∈ e'.source from hw.2)]
        have val : e' (e.symm (e (Φ (pt x)).1)) = e' (Φ (pt x)).1 := by
          rw [e.left_inv (mem i x).1]
        have d₂ : DifferentiableAt ℝ (fun w => e'' (e'.symm w)) (e' (e.symm (e (Φ (pt x)).1))) := by
          rw [val]
          exact diff j l x
        have k := fderiv_comp (𝕜 := ℝ) (g := fun w => e'' (e'.symm w))
          (f := fun w => e' (e.symm w)) (e (Φ (pt x)).1) d₂ (diff i j x)
        rw [near.fderiv_eq, k, val]
        rfl
    have hgg : g = extendLinear r gN := by
      funext i j
      refine ContinuousMap.ext fun x => ?_
      refine Matrix.ext_of_mulVec_single fun k => ?_
      generalize (Pi.single k (1 : ℝ) : Fin (d₁ + r) → ℝ) = v
      let e := C.charts (Φ (vx i)).1
      let e' := C.charts (Φ (vx j)).1
      let t := torusBaseChart (torusBase (Φ (vx i)).2)
      let t' := torusBaseChart (torusBase (Φ (vx j)).2)
      let L := productModelEquiv (rfl : d₁ + r = d₁ + r)
      have hm : t (Φ (pt x)).2 ∈ (t.symm.trans t').source := by
        refine ⟨t.map_source (mem i x).2, ?_⟩
        change t.symm (t (Φ (pt x)).2) ∈ t'.source
        rw [t.left_inv (mem i x).2]
        exact (mem j x).2
      obtain ⟨u, hu⟩ := torusTransition_eventually _ _ hm
      have ht' : HasFDerivAt (fun w => t' (t.symm w)) (ContinuousLinearMap.id ℝ (Fin r → ℝ))
          (t (Φ (pt x)).2) := ((hasFDerivAt_id _).add_const u).congr_of_eventuallyEq hu
      let F : (Fin d₁ → ℝ) × (Fin r → ℝ) → (Fin d₁ → ℝ) × (Fin r → ℝ) :=
        Prod.map (fun w => e' (e.symm w)) (fun w => t' (t.symm w))
      have hF : HasFDerivAt F ((fderiv ℝ (fun w => e' (e.symm w)) (e (Φ (pt x)).1)).prodMap
          (ContinuousLinearMap.id ℝ (Fin r → ℝ))) (e (Φ (pt x)).1, t (Φ (pt x)).2) :=
        HasFDerivAt.prodMap (e (Φ (pt x)).1, t (Φ (pt x)).2) (diff i j x).hasFDerivAt ht'
      have pointL : L.symm (L (e (Φ (pt x)).1, t (Φ (pt x)).2)) =
          (e (Φ (pt x)).1, t (Φ (pt x)).2) := L.symm_apply_apply _
      have htot : HasFDerivAt (L ∘ F ∘ L.symm)
          (L.toContinuousLinearMap.comp
            (((fderiv ℝ (fun w => e' (e.symm w)) (e (Φ (pt x)).1)).prodMap
              (ContinuousLinearMap.id ℝ (Fin r → ℝ))).comp L.symm.toContinuousLinearMap))
          (L (e (Φ (pt x)).1, t (Φ (pt x)).2)) :=
        L.hasFDerivAt.comp _ ((pointL.symm ▸ hF).comp _ L.symm.hasFDerivAt)
      refine (ht i j x v).trans ?_
      have fn : (fun w => (D.chartSimplex s).charts j (((D.chartSimplex s).charts i).symm w)) =
          L ∘ F ∘ L.symm := by
        funext w
        change productAtlasChart rfl e' t'
          (Φ (Φ.symm ((productAtlasChart rfl e t).symm w))) = _
        rw [Φ.apply_symm_apply]
        rfl
      change fderiv ℝ (fun w => (D.chartSimplex s).charts j (((D.chartSimplex s).charts i).symm w))
        (L (e (Φ (pt x)).1, t (Φ (pt x)).2)) v = _
      rw [fn, htot.fderiv, extendLinear_mulVec, gN_mulVec]
      change L (fderiv ℝ (fun w => e' (e.symm w)) (e (Φ (pt x)).1) (L.symm v).1, (L.symm v).2) = _
      rw [productModelEquiv_rfl_symm_apply, productModelEquiv_rfl_apply]
    have key := hcor s' gN hgN htN
    have hv : simplicialCochainValues (TopCat.toSSet.obj P.space) (q + 1)
          (rationalCocyclePullback p (q + 1) b).1 s.val =
        simplicialCochainValues (TopCat.toSSet.obj N.space) (q + 1) b.1 s'.val :=
      congrFun (simplicialCochainValues_pullback p (q + 1) b.1) s.val
    have hcg : c (d₁ + r) g = c d₁ gN := by
      rw [hgg]
      exact stableCochain_extendLinear hc r gN hgN
    rw [hv, hcg]
    refine key.trans (Finset.sum_congr rfl fun j _ => ?_)
    have e : (C.small : SSet.{0}).δ j s' =
        ⟨(TopCat.toSSet.map p).app _ ((D.small : SSet.{0}).δ j s).val,
          hsmall _ _ ((D.small : SSet.{0}).δ j s).property⟩ :=
      Subtype.ext rfl
    rw [e]

theorem isSmoothHirzebruchLClass_productFst {d : ℕ} (h : d₁ + r = d)
    (N : ClosedOrientedManifold.{0} d₁) (P : ClosedOrientedManifold.{0} d)
    (Φ : P.space ≃ₜ N.space × Torus r)
    (hΦ : ∀ a : OpenPartialHomeomorph N.space (Fin d₁ → ℝ), IsSmoothChart N a → ∀ t : Torus r,
      IsSmoothChart P (Φ.transOpenPartialHomeomorph
        (productAtlasChart h a (torusBaseChart (torusBase t)))))
    (i : ℕ) (L : rationalCohomology N.space (4 * i)) (hL : IsSmoothHirzebruchLClass N i L) :
    IsSmoothHirzebruchLClass P i (rationalCohomologyMap
      (TopCat.ofHom ⟨fun x => (Φ x).1, continuous_fst.comp Φ.continuous⟩) (4 * i) L) := by
  obtain ⟨p, hp, rfl⟩ := hL
  refine ⟨fun j => rationalCohomologyMap _ _ (p j), fun j => ?_,
    hirzebruchClassFromPontryagin_pullback _ i i p⟩
  obtain ⟨c, hc, hn, ht⟩ := hp j
  exact ⟨c, hc, hn, isSmoothTangentPullback_productFst h N P Φ hΦ hc (p j) ht⟩

end Novikov.WallSurgery.Tori
