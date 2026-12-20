module

public import Novikov.TorusFraming
public import Novikov.ProjectiveProductManifold

@[expose] public section

noncomputable section

open CategoryTheory Opposite Matrix Function HomologicalComplex
open scoped Simplicial Manifold ContDiff

namespace Novikov

open PontryaginDef

attribute [local instance] ClosedOrientedManifold.charts

theorem rationalEvenClass_map {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) (a : rationalCohomology Y (2*n)) :
    rationalEvenClass X n (rationalCohomologyMap f (2*n) a) =
      simplicialEvenPullback (TopCat.toSSet.map f) (rationalEvenClass Y n a) := by
  unfold rationalEvenClass
  rw [simplicialEvenPullback_of]
  refine congrArg _ (LinearMap.ext fun z => ?_)
  rw [PontryaginDef.simplicialClassPullback_apply_homology]
  obtain ⟨w,rfl⟩ := (freeSingularHomologyIso X (2*n)).toLinearEquiv.symm.surjective z
  change a (rationalHomologyMap f (2*n) ((freeSingularHomologyIso X (2*n)).toLinearEquiv
      ((freeSingularHomologyIso X (2*n)).toLinearEquiv.symm w))) =
    a ((freeSingularHomologyIso Y (2*n)).toLinearEquiv
      (homologyMap (freeSimplicialComplexMap (TopCat.toSSet.map f)) (2*n)
        (rationalSingularHomologyToFree X (2*n) w)))
  rw [rationalSingularHomologyToFree_natural,LinearEquiv.apply_symm_apply]
  exact congrArg a ((freeSingularHomologyIso Y (2*n)).toLinearEquiv.apply_symm_apply _).symm

theorem evenClass_map {X Y : TopCat.{0}} (f : X ⟶ Y) (a : rationalCohomology Y 2) :
    evenClass X (rationalCohomologyMap f 2 a) =
      simplicialEvenPullback (TopCat.toSSet.map f) (evenClass Y a) := by
  rw [evenClass_of X (n := 1) rfl,evenClass_of Y (n := 1) rfl]
  exact rationalEvenClass_map f 1 a

section Smoothness

variable {d : ℕ}

theorem mem_contDiffGroupoid_self (f : OpenPartialHomeomorph (Fin d → ℝ) (Fin d → ℝ))
    (h : ContDiffOn ℝ ∞ f f.source) (h' : ContDiffOn ℝ ∞ f.symm f.target) :
    f ∈ contDiffGroupoid ∞ (modelWithCornersSelf ℝ (Fin d → ℝ)) := by
  rw [contDiffGroupoid,mem_groupoid_of_pregroupoid]
  constructor
  · simpa [contDiffPregroupoid] using h
  · simpa [contDiffPregroupoid] using h'

theorem contDiffOn_of_mem_contDiffGroupoid_self {f : OpenPartialHomeomorph (Fin d → ℝ) (Fin d → ℝ)}
    (h : f ∈ contDiffGroupoid ∞ (modelWithCornersSelf ℝ (Fin d → ℝ))) : ContDiffOn ℝ ∞ f f.source := by
  rw [contDiffGroupoid,mem_groupoid_of_pregroupoid] at h
  simpa [contDiffPregroupoid] using h.1

theorem isSmoothChart_iff_contDiffOn (M : ClosedOrientedManifold.{0} d)
    (e : OpenPartialHomeomorph M.space (Fiber d)) :
    IsSmoothChart M e ↔ ∀ c ∈ atlas (Fin d → ℝ) M.space,
      ContDiffOn ℝ ∞ (c.symm.trans e) (c.symm.trans e).source ∧
        ContDiffOn ℝ ∞ (e.symm.trans c) (e.symm.trans c).source := by
  refine ⟨fun h c hc => ?_,fun h => ?_⟩
  · have h' := mem_maximalAtlas_iff.mp h c hc
    exact ⟨contDiffOn_of_mem_contDiffGroupoid_self h'.2,contDiffOn_of_mem_contDiffGroupoid_self h'.1⟩
  · refine mem_maximalAtlas_iff.mpr fun c hc => ?_
    exact ⟨mem_contDiffGroupoid_self _ (h c hc).2 (h c hc).1,
      mem_contDiffGroupoid_self _ (h c hc).1 (h c hc).2⟩

theorem contDiffOn_smoothChart_transition {M : ClosedOrientedManifold.{0} d}
    {e e' : OpenPartialHomeomorph M.space (Fiber d)} (he : IsSmoothChart M e) (he' : IsSmoothChart M e') :
    ContDiffOn ℝ ∞ (e.symm.trans e') (e.symm.trans e').source :=
  contDiffOn_of_mem_contDiffGroupoid_self
    (StructureGroupoid.compatible_of_mem_maximalAtlas he he')

theorem differentiableAt_smoothChart_transition {M : ClosedOrientedManifold.{0} d}
    {e e' : OpenPartialHomeomorph M.space (Fiber d)} (he : IsSmoothChart M e) (he' : IsSmoothChart M e')
    {y : M.space} (hy : y ∈ e.source) (hy' : y ∈ e'.source) :
    DifferentiableAt ℝ (fun w => e' (e.symm w)) (e y) := by
  have hm : e y ∈ (e.symm.trans e').source :=
    ⟨e.map_source hy,show e.symm (e y) ∈ e'.source by rwa [e.left_inv hy]⟩
  exact ((contDiffOn_smoothChart_transition he he').differentiableOn (by simp)).differentiableAt
    ((e.symm.trans e').open_source.mem_nhds hm)

end Smoothness

theorem productModelEquiv_rfl_apply {d e : ℕ} (p : (Fin d → ℝ) × (Fin e → ℝ)) :
    productModelEquiv (rfl : d+e = d+e) p = Fin.append p.1 p.2 := by
  funext k
  refine Fin.addCases (fun a => ?_) (fun a => ?_) k
  · rw [Fin.append_left]
    change Sum.elim p.1 p.2 (finSumFinEquiv.symm (Fin.castAdd e a)) = p.1 a
    rw [finSumFinEquiv_symm_apply_castAdd]
    rfl
  · rw [Fin.append_right]
    change Sum.elim p.1 p.2 (finSumFinEquiv.symm (Fin.natAdd d a)) = p.2 a
    rw [finSumFinEquiv_symm_apply_natAdd]
    rfl

theorem productModelEquiv_rfl_symm_apply {d e : ℕ} (v : Fin (d+e) → ℝ) :
    (productModelEquiv (rfl : d+e = d+e)).symm v =
      (fun a => v (Fin.castAdd e a),fun b => v (Fin.natAdd d b)) := by
  refine (productModelEquiv (rfl : d+e = d+e)).injective ?_
  rw [ContinuousLinearEquiv.apply_symm_apply,productModelEquiv_rfl_apply]
  exact (Fin.append_castAdd_natAdd (f := v)).symm

section ProductSmooth

variable {d e : ℕ} {M : ClosedOrientedManifold.{0} d} {N : ClosedOrientedManifold.{0} e}

theorem productAtlasChart_contDiffOn {n : ℕ} (h : d+e = n)
    (a a' : OpenPartialHomeomorph M.space (Fin d → ℝ)) (b b' : OpenPartialHomeomorph N.space (Fin e → ℝ))
    (h₁ : ContDiffOn ℝ ∞ (a.symm.trans a') (a.symm.trans a').source)
    (h₂ : ContDiffOn ℝ ∞ (b.symm.trans b') (b.symm.trans b').source) :
    ContDiffOn ℝ ∞ ((productAtlasChart h a b).symm.trans (productAtlasChart h a' b'))
      ((productAtlasChart h a b).symm.trans (productAtlasChart h a' b')).source := by
  let L := productModelEquiv h
  let T := (productAtlasChart h a b).symm.trans (productAtlasChart h a' b')
  have k₁ : ContDiffOn ℝ ∞ (fun u => (a.symm.trans a') (L.symm u).1) T.source :=
    h₁.comp (contDiff_fst.comp L.symm.contDiff).contDiffOn
      fun u hu => (productAtlasChart_transition_mem h a a' b b' u hu).1
  have k₂ : ContDiffOn ℝ ∞ (fun u => (b.symm.trans b') (L.symm u).2) T.source :=
    h₂.comp (contDiff_snd.comp L.symm.contDiff).contDiffOn
      fun u hu => (productAtlasChart_transition_mem h a a' b b' u hu).2
  exact L.contDiff.comp_contDiffOn (k₁.prodMk k₂)

theorem isSmoothChart_product {n : ℕ} (h : d+e = n)
    (z : integralHomology (topologicalProduct M.space N.space) n)
    (hz : ∀ x : topologicalProduct M.space N.space,
      ∃ u : localIntegralHomology (topologicalProduct M.space N.space) x n ≃ₗ[ℤ] ℤ,
        u (localIntegralHomologyMap (topologicalProduct M.space N.space) x n z) = 1)
    {a : OpenPartialHomeomorph M.space (Fiber d)} {b : OpenPartialHomeomorph N.space (Fiber e)}
    (ha : IsSmoothChart M a) (hb : IsSmoothChart N b) :
    IsSmoothChart (productOrientedManifold h M N z hz) (productAtlasChart h a b) := by
  refine (isSmoothChart_iff_contDiffOn (productOrientedManifold h M N z hz) _).mpr fun c hc => ?_
  obtain ⟨a',ha',b',hb',rfl⟩ := hc
  have k₁ := (isSmoothChart_iff_contDiffOn M a).mp ha a' ha'
  have k₂ := (isSmoothChart_iff_contDiffOn N b).mp hb b' hb'
  exact ⟨productAtlasChart_contDiffOn h a' a b' b k₁.1 k₂.1,
    productAtlasChart_contDiffOn h a a' b b' k₁.2 k₂.2⟩

end ProductSmooth

section ProjectiveCharts

def IsProjectiveAtlas (n : ℕ) {d : ℕ} (M : ClosedOrientedManifold.{0} d)
    (φ : M.space → ComplexProjectiveSpace (n+1)) : Prop :=
  ∀ c ∈ atlas (Fin d → ℝ) M.space, ∃ i : Fin (n+1), ∃ L : (Fin n → ℂ) ≃L[ℝ] (Fin d → ℝ),
    ∀ p ∈ c.source, φ p ∈ complexProjectiveChartDomain (n+1) i ∧ c p = L (complexProjectiveOpenChart i (φ p))

def complexAffineRealEquiv (n : ℕ) : (Fin n → ℂ) ≃L[ℝ] (Fin (n+n) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { (complexAffineRealHomeomorph n).toEquiv with
      map_add' := fun v w => by
        funext i
        change Sum.elim (fun k => (v k+w k).re) (fun k => (v k+w k).im) (finSumFinEquiv.symm i) =
          Sum.elim (fun k => (v k).re) (fun k => (v k).im) (finSumFinEquiv.symm i)+
            Sum.elim (fun k => (w k).re) (fun k => (w k).im) (finSumFinEquiv.symm i)
        cases finSumFinEquiv.symm i <;> simp only [Sum.elim_inl,Sum.elim_inr,Complex.add_re,Complex.add_im]
      map_smul' := fun r v => by
        funext i
        change Sum.elim (fun k => (r • v k).re) (fun k => (r • v k).im) (finSumFinEquiv.symm i) =
          r*Sum.elim (fun k => (v k).re) (fun k => (v k).im) (finSumFinEquiv.symm i)
        cases finSumFinEquiv.symm i <;>
          simp only [Sum.elim_inl,Sum.elim_inr,Complex.smul_re,Complex.smul_im,smul_eq_mul] }

theorem contDiffOn_projectiveTransition {n d : ℕ} (i j : Fin (n+1))
    (A B : (Fin n → ℂ) ≃L[ℝ] (Fin d → ℝ)) :
    ContDiffOn ℝ ∞ (fun u => B fun k => complexProjectiveAffineRawVector i (A.symm u) (j.succAbove k) *
        (complexProjectiveAffineRawVector i (A.symm u) j)⁻¹)
      {u | complexProjectiveAffineRawVector i (A.symm u) j ≠ 0} := by
  have hR (k : Fin (n+1)) : ContDiff ℝ ∞ (fun u => complexProjectiveAffineRawVector i (A.symm u) k) :=
    (contDiff_complexProjectiveAffineRawVector i k).comp A.symm.contDiff
  exact B.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun k =>
    (hR (j.succAbove k)).contDiffOn.mul ((hR j).contDiffOn.inv fun _ h => h))

theorem isSmoothChart_projective {n d : ℕ} {M : ClosedOrientedManifold.{0} d}
    (φ : M.space ≃ₜ ComplexProjectiveSpace (n+1)) (hM : IsProjectiveAtlas n M φ) (j : Fin (n+1))
    (T : (Fin n → ℂ) ≃L[ℝ] (Fin d → ℝ)) (e : OpenPartialHomeomorph M.space (Fiber d))
    (hs : e.source = φ ⁻¹' complexProjectiveChartDomain (n+1) j)
    (he : ∀ p, e p = T (complexProjectiveOpenChart j (φ p))) : IsSmoothChart M e := by
  refine (isSmoothChart_iff_contDiffOn M e).mpr fun c hc => ?_
  obtain ⟨i,L,hi⟩ := hM c hc
  constructor
  · have h (u : Fin d → ℝ) (hu : u ∈ (c.symm.trans e).source) :
        complexProjectiveAffineRawVector i (L.symm u) j ≠ 0 ∧ e (c.symm u) =
          T (fun k => complexProjectiveAffineRawVector i (L.symm u) (j.succAbove k) *
            (complexProjectiveAffineRawVector i (L.symm u) j)⁻¹) := by
      have hp : c.symm u ∈ c.source := c.map_target hu.1
      have hp' : φ (c.symm u) ∈ complexProjectiveChartDomain (n+1) j := by
        have h := hu.2
        rwa [Set.mem_preimage,hs] at h
      have hz : complexProjectiveOpenChart i (φ (c.symm u)) = L.symm u := by
        apply L.injective
        rw [L.apply_symm_apply,← (hi _ hp).2]
        exact c.right_inv hu.1
      have ht := complexProjectiveOpenChart_transition i j (φ (c.symm u)) (hi _ hp).1 hp'
      simp only [hz] at ht
      refine ⟨ht.1,(he _).trans (congrArg T ?_)⟩
      exact ht.2.trans (funext fun k => div_eq_mul_inv _ _)
    exact ((contDiffOn_projectiveTransition i j L T).mono fun u hu => (h u hu).1).congr
      fun u hu => (h u hu).2
  · have h (u : Fin d → ℝ) (hu : u ∈ (e.symm.trans c).source) :
        complexProjectiveAffineRawVector j (T.symm u) i ≠ 0 ∧ c (e.symm u) =
          L (fun k => complexProjectiveAffineRawVector j (T.symm u) (i.succAbove k) *
            (complexProjectiveAffineRawVector j (T.symm u) i)⁻¹) := by
      have hp : e.symm u ∈ e.source := e.map_target hu.1
      have hp' : φ (e.symm u) ∈ complexProjectiveChartDomain (n+1) j := by rwa [hs] at hp
      have hq : e.symm u ∈ c.source := hu.2
      have hz : complexProjectiveOpenChart j (φ (e.symm u)) = T.symm u := by
        apply T.injective
        rw [T.apply_symm_apply,← he]
        exact e.right_inv hu.1
      have ht := complexProjectiveOpenChart_transition j i (φ (e.symm u)) hp' (hi _ hq).1
      simp only [hz] at ht
      refine ⟨ht.1,(hi _ hq).2.trans (congrArg L ?_)⟩
      exact ht.2.trans (funext fun k => div_eq_mul_inv _ _)
    exact ((contDiffOn_projectiveTransition j i T L).mono fun u hu => (h u hu).1).congr
      fun u hu => (h u hu).2

theorem positivelyOrientedComplexProjective_isProjectiveAtlas (a : ℕ) :
    IsProjectiveAtlas (2*(a+1)) (positivelyOrientedComplexProjective a)
      (positivelyOrientedComplexProjectiveHomeomorph a) := by
  let P (q : ℕ) (N : ClosedOrientedManifold.{0} q) : Prop :=
    ∀ c ∈ atlas (Fin q → ℝ) N.space, ∃ i : Fin (2*(a+1)+1),
      ∃ L : (Fin (2*(a+1)) → ℂ) ≃L[ℝ] (Fin q → ℝ), ∀ p ∈ c.source,
        ∃ x : ComplexProjectiveSpace (2*(a+1)+1), HEq p x ∧
          x ∈ complexProjectiveChartDomain (2*(a+1)+1) i ∧ c p = L (complexProjectiveOpenChart i x)
  have h₀ : P (2*a+1+1+(2*a+1+1)) (orientedComplexProjectiveSpace (2*a+1)) := by
    intro c hc
    obtain ⟨i,hi,hie⟩ := orientedComplexProjectiveSpace_chart (2*a+1) c hc
    exact ⟨i,complexAffineRealEquiv (2*a+1+1),fun p hp => ⟨p,HEq.rfl,hi p hp,hie p hp⟩⟩
  have hcast (q q' : ℕ) (h : q = q') (N : ClosedOrientedManifold.{0} q) (hN : P q N) :
      P q' (h ▸ N) := by
    subst h
    exact hN
  have h₁ : P (4*(a+1)) (complexProjectiveForSignature a) := hcast _ _ _ _ h₀
  have h₂ : P (4*(a+1)) (positivelyOrientedComplexProjective a) := by
    unfold positivelyOrientedComplexProjective
    split_ifs
    · exact h₁
    · exact h₁
  have hφ (p : (positivelyOrientedComplexProjective a).space) :
      HEq (positivelyOrientedComplexProjectiveHomeomorph a p) p := by
    have key (X Y : TopCat.{0}) (h : X = Y) (p : X) :
        HEq ((show X ≃ₜ Y by rw [h]; exact Homeomorph.refl _) p) p := by
      subst h
      rfl
    exact key _ _ (positivelyOrientedComplexProjective_space a) p
  intro c hc
  obtain ⟨i,L,h⟩ := h₂ c hc
  refine ⟨i,L,fun p hp => ?_⟩
  obtain ⟨x,hx,hd,hv⟩ := h p hp
  have e : positivelyOrientedComplexProjectiveHomeomorph a p = x := eq_of_heq ((hφ p).trans hx)
  rw [e]
  exact ⟨hd,hv⟩

end ProjectiveCharts

namespace TorusFraming

variable {d r s N : ℕ} {M : ClosedOrientedManifold.{0} d}

theorem root_eq (F : TorusFraming M r s N) (t : Fin r) :
    F.root t = (F.cover.homologyIso 2).toLinearEquiv.symm.dualMap
      (simplicialClassPullback (F.torus ≫ torusBarProjection r t) 2
        (simplicialFreeCohomologyClass firstChernCochain)) := by
  have h : simplicialFreeCohomologyClass (torusChernRootCochain r t) =
      simplicialClassPullback (torusBarProjection r t) 2 (simplicialFreeCohomologyClass firstChernCochain) :=
    (simplicialClassPullback_classes (torusBarProjection r t) _ firstChernCochain_cocycle).symm
  unfold root
  rw [h,simplicialClassPullback_comp]

end TorusFraming

open ProjectiveFrame in
theorem exists_projectiveFraming {d n : ℕ} (hd : d = 2*n) (M : ClosedOrientedManifold.{0} d)
    (φ : M.space ≃ₜ ComplexProjectiveSpace (n+1)) (hM : IsProjectiveAtlas n M φ) :
    ∃ F : TorusFraming M (n+1) 2 (ambientDim n), ∀ t, F.root t =
      rationalCohomologyMap (TopCat.ofHom (φ : ContinuousMap M.space (complexProjectiveTop n))) 2
        (complexProjectiveFirstChernClass n) := by
  subst hd
  let : MetricSpace (ComplexProjectiveSpace (n+1)) := complexProjectiveMetric (n+1)
  let C := (complexProjectiveCircleAtlas (n+1)).metricCover
  have hf (j : Fin (n+1)) : IsSmoothChart M (φ.transOpenPartialHomeomorph (complexProjectiveRealChart n j)) := by
    refine isSmoothChart_projective φ hM j (ProjectiveFrame.realify n).toContinuousLinearEquiv _ ?_ fun p => ?_
    · change φ ⁻¹' (complexProjectiveRealChart n j).source = _
      rw [complexProjectiveRealChart_source]
    · exact (ProjectiveFrame.realify_apply n (complexProjectiveOpenChart j (φ p))).symm
  let D := projectiveTransferredTangentChartCover C M φ
  let j : (D.small : SSet.{0}) ⟶ C.small := projectiveTransferredSmallMap C M φ
  let u := j ≫ C.chartSection
  let G : TorusFraming M (n+1) 2 (ambientDim n) :=
    { dim := by omega
      cover := D
      smooth := fun x => hf (C.chart (φ x))
      torus := j ≫ C.classifying ≫ circleTorusDiagonal (n+1)
      line := u ≫ lineNerveMap n
      tangent := u ≫ tangentNerveMap n
      span := fun m z a a' x =>
        (frameMatrix_projector (chartRaw_self (u.app m z) a x)).trans
          (lineMatrix_span (u.app m z) a a' x)
      rotation := fun m z => lineFrames_isTorusRotation (u.app (op m) z)
      derivative := fun m z g hg a a' x => by
        refine ext_of_mulVec_single fun k => ?_
        let v : PontryaginDef.Fiber (2*(n+1)) := Pi.single k 1
        change (tangentFramesOfChart (u.app (op m) z)).cocycle a a' x *ᵥ v =
          (blockSum (g a a' x) (1 : Matrix (Fin 2) (Fin 2) ℝ)).submatrix
            (finCongr (show 2*(n+1) = 2*n+2 by omega)) (finCongr (show 2*(n+1) = 2*n+2 by omega)) *ᵥ v
        rw [submatrix_finCongr_mulVec,blockSum_mulVec,one_mulVec]
        refine (tangentFrames_cocycle (u.app (op m) z) a a' x v).trans ?_
        change Fin.append _ _ = Fin.append (g a a' x *ᵥ fun k => v (Fin.castAdd 2 k))
          fun k => v (Fin.natAdd (2*n) k)
        congr 1
        refine Eq.trans ?_ (hg a a' x (fun k => v (Fin.castAdd 2 k))).symm
        have hfun : (fun w => (D.chartSimplex z).charts a' (((D.chartSimplex z).charts a).symm w)) =
            transitionChart ((u.app (op m) z).charts a) ((u.app (op m) z).charts a') := by
          funext w
          change complexProjectiveRealChart n ((u.app (op m) z).charts a')
            (φ (φ.symm ((complexProjectiveRealChart n ((u.app (op m) z).charts a)).symm w))) = _
          rw [φ.apply_symm_apply]
          rfl
        rw [hfun]
        rfl }
  refine ⟨G,fun t => ?_⟩
  let g : M.space ⟶ TopCat.of (ComplexProjectiveSpace (n+1)) := TopCat.ofHom ⟨φ,φ.continuous⟩
  change G.root t = rationalCohomologyMap g 2 C.firstChern
  have hm : HomologicalComplex.homologyMap (freeSimplicialComplexMap j) 2 ≫ (C.homologyIso 2).hom =
      (D.homologyIso 2).hom ≫ ModuleCat.ofHom (rationalHomologyMap g 2) := by
    let : MetricSpace M.space := projectiveTransferredMetric M φ
    exact smallSingularSubcomplexHomologyIso_map g D.U (fun x => Metric.ball x C.radius)
      D.open_U D.covers (fun _ => Metric.isOpen_ball)
      (fun x _ => Set.mem_iUnion.mpr ⟨x,Metric.mem_ball_self C.radius_pos⟩)
      (fun x => ⟨φ x,projectiveTransferred_ball_map C M φ x⟩) 2
  have ht : G.torus ≫ torusBarProjection (n+1) t = j ≫ C.classifying := by
    change (j ≫ C.classifying ≫ circleTorusDiagonal (n+1)) ≫ torusBarProjection (n+1) t = _
    rw [Category.assoc,Category.assoc,circleTorusDiagonal_projection,Category.comp_id]
  rw [G.root_eq t,ht,← simplicialClassPullback_comp]
  apply LinearMap.ext
  intro z
  change simplicialClassPullback j 2 (simplicialClassPullback C.classifying 2
      (simplicialFreeCohomologyClass firstChernCochain)) ((D.homologyIso 2).toLinearEquiv.symm z) =
    C.firstChern (rationalHomologyMap g 2 z)
  rw [← projectiveMetricCover_firstChern_free C,simplicialClassPullback_apply_homology]
  change C.firstChern ((C.homologyIso 2).hom (HomologicalComplex.homologyMap (freeSimplicialComplexMap j) 2
    ((D.homologyIso 2).toLinearEquiv.symm z))) = _
  have e := ConcreteCategory.congr_hom hm ((D.homologyIso 2).toLinearEquiv.symm z)
  refine congrArg C.firstChern (e.trans ?_)
  exact congrArg (rationalHomologyMap g 2) ((D.homologyIso 2).toLinearEquiv.apply_symm_apply z)

theorem exists_pointFraming : ∃ F : TorusFraming pointClosedOrientedManifold 0 0 0, F.totalPolynomial = 1 := by
  let := pointClosedOrientedManifold.charts
  have : IsManifold (modelWithCornersSelf ℝ (Fin 0 → ℝ)) ∞ pointClosedOrientedManifold.space :=
    pointClosedOrientedManifold_smooth
  have : Subsingleton pointClosedOrientedManifold.space := inferInstanceAs (Subsingleton PUnit.{1})
  let D : TangentChartCover pointClosedOrientedManifold :=
    { U := fun _ => Set.univ
      open_U := fun _ => isOpen_univ
      covers := fun x _ => Set.mem_iUnion.mpr ⟨x,trivial⟩
      charts := fun x => chartAt (Fin 0 → ℝ) x
      chart_contains := fun x _ _ y _ => by
        rw [Subsingleton.elim y x]
        exact mem_chart_source (Fin 0 → ℝ) x }
  let c (m : SimplexCategory) : FrameSimplex 0 (2*0) m :=
    { frame := fun _ => ⟨fun _ => 0,continuous_const⟩
      independent := fun _ _ => by
        have : IsEmpty (Fin (2*0)) := inferInstanceAs (IsEmpty (Fin 0))
        rw [det_isEmpty]
        exact one_ne_zero
      spans := fun _ _ _ => rfl }
  let f : (D.small : SSet.{0}) ⟶ frameNerve 0 (2*0) :=
    { app := fun m => TypeCat.ofHom fun _ => c m.unop
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => FrameSimplex.extensionality rfl }
  let t : (D.small : SSet.{0}) ⟶ torusClassifyingSimplicialSet 0 :=
    { app := fun m => TypeCat.ofHom fun _ => ⟨fun _ => 0,rfl⟩
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ =>
        AdditiveBarSimplex.extensionality _ _ (funext fun _ => ContinuousMap.ext fun _ =>
          funext fun k => k.elim0) }
  have : IsEmpty (Fin (2*0)) := inferInstanceAs (IsEmpty (Fin 0))
  let F : TorusFraming pointClosedOrientedManifold 0 0 0 :=
    { dim := rfl
      cover := D
      smooth := fun x => IsManifold.chart_mem_maximalAtlas x
      torus := t
      line := f
      tangent := f
      span := fun _ _ _ _ _ => rfl
      rotation := fun _ _ _ _ _ _ => funext fun k => isEmptyElim k
      derivative := fun _ _ _ _ _ _ _ => by
        ext k
        exact isEmptyElim k }
  exact ⟨F,Fin.prod_univ_zero _⟩

theorem TorusFraming.root_map {d₀ d r₀ s₀ N₀ r s N : ℕ} {M₀ : ClosedOrientedManifold.{0} d₀}
    {P : ClosedOrientedManifold.{0} d} (H : TorusFraming P r s N) (K : TorusFraming M₀ r₀ s₀ N₀)
    (t : Fin r) (a : Fin r₀) (p : P.space ⟶ M₀.space)
    (π : (H.cover.small : SSet.{0}) ⟶ K.cover.small)
    (ht : H.torus ≫ torusBarProjection r t = π ≫ K.torus ≫ torusBarProjection r₀ a)
    (hπ : HomologicalComplex.homologyMap (freeSimplicialComplexMap π) 2 ≫ (K.cover.homologyIso 2).hom =
      (H.cover.homologyIso 2).hom ≫ ModuleCat.ofHom (rationalHomologyMap p 2)) :
    H.root t = rationalCohomologyMap p 2 (K.root a) := by
  rw [H.root_eq t,ht,← simplicialClassPullback_comp,K.root_eq a]
  apply LinearMap.ext
  intro u
  let y := simplicialClassPullback (K.torus ≫ torusBarProjection r₀ a) 2
    (simplicialFreeCohomologyClass firstChernCochain)
  change simplicialClassPullback π 2 y ((H.cover.homologyIso 2).toLinearEquiv.symm u) =
    y ((K.cover.homologyIso 2).toLinearEquiv.symm (rationalHomologyMap p 2 u))
  rw [simplicialClassPullback_apply_homology]
  congr 1
  apply (K.cover.homologyIso 2).toLinearEquiv.injective
  rw [LinearEquiv.apply_symm_apply]
  refine (ConcreteCategory.congr_hom hπ ((H.cover.homologyIso 2).toLinearEquiv.symm u)).trans ?_
  exact congrArg (rationalHomologyMap p 2) ((H.cover.homologyIso 2).toLinearEquiv.apply_symm_apply u)

section Pairing

variable {r₁ r₂ N₁ N₂ : ℕ} {n : SimplexCategory}

theorem projector_pair {w w₁ w₂ : ℕ} (σ τ : Fin w ≃ Fin (w₁+w₂)) (t₁ l₁ : FrameSimplex N₁ w₁ n)
    (t₂ l₂ : FrameSimplex N₂ w₂ n) (i j : Fin (n.len+1)) (x : Weight n)
    (h₁ : t₁.frame i x*leftInverse (t₁.frame i x) = l₁.frame j x*leftInverse (l₁.frame j x))
    (h₂ : t₂.frame i x*leftInverse (t₂.frame i x) = l₂.frame j x*leftInverse (l₂.frame j x)) :
    (FrameSimplex.permuteColumns σ (t₁.directSum t₂)).frame i x*
        leftInverse ((FrameSimplex.permuteColumns σ (t₁.directSum t₂)).frame i x) =
      (FrameSimplex.permuteColumns τ (l₁.directSum l₂)).frame j x*
        leftInverse ((FrameSimplex.permuteColumns τ (l₁.directSum l₂)).frame j x) := by
  rw [FrameSimplex.permuteColumns_projector,FrameSimplex.permuteColumns_projector]
  change blockSum (t₁.frame i x) (t₂.frame i x)*leftInverse (blockSum (t₁.frame i x) (t₂.frame i x)) =
    blockSum (l₁.frame j x) (l₂.frame j x)*leftInverse (blockSum (l₁.frame j x) (l₂.frame j x))
  rw [leftInverse_blockSum (t₁.independent i x) (t₂.independent i x),
    leftInverse_blockSum (l₁.independent j x) (l₂.independent j x),blockSum_mul,blockSum_mul,h₁,h₂]

theorem rotation_pair (e : 2*(r₁+r₂) = 2*r₁+2*r₂) (l₁ : FrameSimplex N₁ (2*r₁) n)
    (l₂ : FrameSimplex N₂ (2*r₂) n) (p₁ : AdditiveBarSimplex (Fin r₁ → RealCircle) n)
    (p₂ : AdditiveBarSimplex (Fin r₂ → RealCircle) n)
    (h₁ : IsLinearTorusRotation (TorusBarSimplex.ofAdditive p₁) l₁.cocycle)
    (h₂ : IsLinearTorusRotation (TorusBarSimplex.ofAdditive p₂) l₂.cocycle) :
    IsLinearTorusRotation (TorusBarSimplex.ofAdditive (torusAppend p₁ p₂))
      (FrameSimplex.permuteColumns (finCongr e) (l₁.directSum l₂)).cocycle := by
  intro i j x v
  rw [FrameSimplex.permuteColumns_cocycle,FrameSimplex.directSum_cocycle,submatrix_finCongr_mulVec,
    blockSum_mulVec]
  have k₁ := h₁ i j x fun a => v (finCongr e.symm (Fin.castAdd (2*r₂) a))
  have k₂ := h₂ i j x fun b => v (finCongr e.symm (Fin.natAdd (2*r₁) b))
  have ht : (TorusBarSimplex.ofAdditive (torusAppend p₁ p₂)).vertices j x -
      (TorusBarSimplex.ofAdditive (torusAppend p₁ p₂)).vertices i x =
      Fin.append ((TorusBarSimplex.ofAdditive p₁).vertices j x-(TorusBarSimplex.ofAdditive p₁).vertices i x)
        ((TorusBarSimplex.ofAdditive p₂).vertices j x-(TorusBarSimplex.ofAdditive p₂).vertices i x) := by
    funext k
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simp only [TorusBarSimplex.ofAdditive,torusAppend,ContinuousMap.coe_mk,Pi.sub_apply,Fin.append_left]
    · simp only [TorusBarSimplex.ofAdditive,torusAppend,ContinuousMap.coe_mk,Pi.sub_apply,Fin.append_right]
  rw [ht,torusRotation_append _ _ e]
  funext k
  exact congrArg₂ (fun f g => Fin.append f g (finCongr e k)) k₁ k₂

theorem cocycle_pair {d₁ d₂ s₁ s₂ w₁ w₂ w : ℕ} (h₁ : w₁ = d₁+s₁) (h₂ : w₂ = d₂+s₂)
    (e₁ : w = (d₁+d₂)+(s₁+s₂)) (e₂ : (d₁+s₁)+(d₂+s₂) = w₁+w₂)
    (t₁ : FrameSimplex N₁ w₁ n) (t₂ : FrameSimplex N₂ w₂ n) (i j : Fin (n.len+1)) (x : Weight n)
    (g₁ : Matrix (Fin d₁) (Fin d₁) ℝ) (g₂ : Matrix (Fin d₂) (Fin d₂) ℝ)
    (k₁ : t₁.cocycle i j x = (blockSum g₁ (1 : Matrix (Fin s₁) (Fin s₁) ℝ)).submatrix (finCongr h₁) (finCongr h₁))
    (k₂ : t₂.cocycle i j x = (blockSum g₂ (1 : Matrix (Fin s₂) (Fin s₂) ℝ)).submatrix (finCongr h₂) (finCongr h₂)) :
    (FrameSimplex.permuteColumns (((finCongr e₁).trans (middleSwap d₁ s₁ d₂ s₂).symm).trans (finCongr e₂))
        (t₁.directSum t₂)).cocycle i j x =
      (blockSum (blockSum g₁ g₂) (1 : Matrix (Fin (s₁+s₂)) (Fin (s₁+s₂)) ℝ)).submatrix
        (finCongr e₁) (finCongr e₁) := by
  rw [FrameSimplex.permuteColumns_cocycle,FrameSimplex.directSum_cocycle,k₁,k₂,
    blockSum_submatrix_finCongr,blockSum_middleSwap,blockSum_one,submatrix_submatrix,submatrix_submatrix]
  have hσ : ∀ k, middleSwap d₁ s₁ d₂ s₂ (finCongr (congrArg₂ (·+·) h₁ h₂)
      ((((finCongr e₁).trans (middleSwap d₁ s₁ d₂ s₂).symm).trans (finCongr e₂)) k)) = finCongr e₁ k :=
    fun k => (middleSwap d₁ s₁ d₂ s₂).apply_symm_apply _
  exact congrArg₂ (fun f g => (blockSum (blockSum g₁ g₂) 1).submatrix f g) (funext hσ) (funext hσ)

theorem split_product_derivative {d₁ d₂ : ℕ} {f₁ : (Fin d₁ → ℝ) → (Fin d₁ → ℝ)}
    {f₂ : (Fin d₂ → ℝ) → (Fin d₂ → ℝ)} {y₁ : Fin d₁ → ℝ} {y₂ : Fin d₂ → ℝ}
    (h₁ : DifferentiableAt ℝ f₁ y₁) (h₂ : DifferentiableAt ℝ f₂ y₂)
    (g : Matrix (Fin (d₁+d₂)) (Fin (d₁+d₂)) ℝ)
    (hg : ∀ v, g *ᵥ v = fderiv ℝ (fun w => productModelEquiv (rfl : d₁+d₂ = d₁+d₂)
        (Prod.map f₁ f₂ ((productModelEquiv (rfl : d₁+d₂ = d₁+d₂)).symm w)))
      (productModelEquiv (rfl : d₁+d₂ = d₁+d₂) (y₁,y₂)) v) :
    (∀ u, g.submatrix (Fin.castAdd d₂) (Fin.castAdd d₂) *ᵥ u = fderiv ℝ f₁ y₁ u) ∧
      (∀ u, g.submatrix (Fin.natAdd d₁) (Fin.natAdd d₁) *ᵥ u = fderiv ℝ f₂ y₂ u) ∧
      g = blockSum (g.submatrix (Fin.castAdd d₂) (Fin.castAdd d₂))
        (g.submatrix (Fin.natAdd d₁) (Fin.natAdd d₁)) := by
  let L := productModelEquiv (rfl : d₁+d₂ = d₁+d₂)
  let A := fderiv ℝ f₁ y₁
  let B := fderiv ℝ f₂ y₂
  have hL (v : Fin (d₁+d₂) → ℝ) : g *ᵥ v =
      Fin.append (A fun a => v (Fin.castAdd d₂ a)) (B fun b => v (Fin.natAdd d₁ b)) := by
    refine (hg v).trans ?_
    have hc : L.symm (L (y₁,y₂)) = (y₁,y₂) := L.symm_apply_apply _
    have hd : HasFDerivAt (𝕜 := ℝ) (fun w => L (Prod.map f₁ f₂ (L.symm w)))
        (L.toContinuousLinearMap.comp ((A.prodMap B).comp L.symm.toContinuousLinearMap)) (L (y₁,y₂)) := by
      have h : HasFDerivAt (𝕜 := ℝ) (Prod.map f₁ f₂) (A.prodMap B) (L.symm (L (y₁,y₂))) := by
        rw [hc]
        exact HasFDerivAt.prodMap (y₁,y₂) h₁.hasFDerivAt h₂.hasFDerivAt
      exact L.hasFDerivAt.comp (L (y₁,y₂)) (h.comp (L (y₁,y₂)) L.symm.hasFDerivAt)
    change fderiv ℝ (fun w => L (Prod.map f₁ f₂ (L.symm w))) (L (y₁,y₂)) v = _
    rw [hd.fderiv]
    change L ((A.prodMap B) (L.symm v)) = _
    rw [productModelEquiv_rfl_symm_apply,productModelEquiv_rfl_apply]
    rfl
  have k₁ (u : Fin d₁ → ℝ) : g.submatrix (Fin.castAdd d₂) (Fin.castAdd d₂) *ᵥ u = A u := by
    have e := hL (Fin.append u 0)
    funext k
    have ek := congrFun e (Fin.castAdd d₂ k)
    rw [Fin.append_left] at ek
    simp only [mulVec,dotProduct,Fin.sum_univ_add,Fin.append_left,Fin.append_right,Pi.zero_apply,
      mul_zero,Finset.sum_const_zero,add_zero] at ek
    exact ek
  have k₂ (u : Fin d₂ → ℝ) : g.submatrix (Fin.natAdd d₁) (Fin.natAdd d₁) *ᵥ u = B u := by
    have e := hL (Fin.append 0 u)
    funext k
    have ek := congrFun e (Fin.natAdd d₁ k)
    rw [Fin.append_right] at ek
    simp only [mulVec,dotProduct,Fin.sum_univ_add,Fin.append_left,Fin.append_right,Pi.zero_apply,
      mul_zero,Finset.sum_const_zero,zero_add] at ek
    exact ek
  refine ⟨k₁,k₂,ext_of_mulVec_single fun k => ?_⟩
  rw [blockSum_mulVec,k₁,k₂]
  exact hL _

end Pairing

theorem exists_productFraming {d₁ d₂ : ℕ} {M : ClosedOrientedManifold.{0} d₁}
    {M' : ClosedOrientedManifold.{0} d₂} {r₁ s₁ N₁ r₂ s₂ N₂ : ℕ} (F : TorusFraming M r₁ s₁ N₁)
    (G : TorusFraming M' r₂ s₂ N₂) (z : integralHomology (topologicalProduct M.space M'.space) (d₁+d₂))
    (hz : ∀ x : topologicalProduct M.space M'.space,
      ∃ u : localIntegralHomology (topologicalProduct M.space M'.space) x (d₁+d₂) ≃ₗ[ℤ] ℤ,
        u (localIntegralHomologyMap (topologicalProduct M.space M'.space) x (d₁+d₂) z) = 1) :
    ∃ H : TorusFraming (productOrientedManifold rfl M M' z hz) (r₁+r₂) (s₁+s₂) (N₁+N₂),
      (∀ a, H.root (Fin.castAdd r₂ a) =
        rationalCohomologyMap (topologicalProductFst M.space M'.space) 2 (F.root a)) ∧
      ∀ b, H.root (Fin.natAdd r₁ b) =
        rationalCohomologyMap (topologicalProductSnd M.space M'.space) 2 (G.root b) := by
  let P := productOrientedManifold rfl M M' z hz
  let D : TangentChartCover P :=
    { U := fun p => F.cover.U p.1 ×ˢ G.cover.U p.2
      open_U := fun p => (F.cover.open_U p.1).prod (G.cover.open_U p.2)
      covers := fun p _ => by
        obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (F.cover.covers (Set.mem_univ p.1))
        obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (G.cover.covers (Set.mem_univ p.2))
        exact Set.mem_iUnion.mpr ⟨(x,y),hx,hy⟩
      charts := fun p => productAtlasChart rfl (F.cover.charts p.1) (G.cover.charts p.2)
      chart_contains := fun x y hx w hw =>
        ⟨F.cover.chart_contains x.1 y.1 hx.1 hw.1,G.cover.chart_contains x.2 y.2 hx.2 hw.2⟩ }
  have h₁ : ∀ p, ∃ x, topologicalProductFst M.space M'.space '' D.U p ⊆ F.cover.U x := fun p =>
    ⟨p.1,by
      rintro _ ⟨w,hw,rfl⟩
      exact hw.1⟩
  have h₂ : ∀ p, ∃ y, topologicalProductSnd M.space M'.space '' D.U p ⊆ G.cover.U y := fun p =>
    ⟨p.2,by
      rintro _ ⟨w,hw,rfl⟩
      exact hw.2⟩
  let π₁ : (D.small : SSet.{0}) ⟶ F.cover.small :=
    smallSingularSubcomplex_map (topologicalProductFst M.space M'.space) D.U F.cover.U h₁
  let π₂ : (D.small : SSet.{0}) ⟶ G.cover.small :=
    smallSingularSubcomplex_map (topologicalProductSnd M.space M'.space) D.U G.cover.U h₂
  have e₁ : 2*(r₁+r₂) = (d₁+d₂)+(s₁+s₂) := by
    have := F.dim
    have := G.dim
    omega
  have e₂ : (d₁+s₁)+(d₂+s₂) = 2*r₁+2*r₂ := by rw [F.dim,G.dim]
  have e₃ : 2*(r₁+r₂) = 2*r₁+2*r₂ := by omega
  let σ : Fin (2*(r₁+r₂)) ≃ Fin (2*r₁+2*r₂) :=
    ((finCongr e₁).trans (middleSwap d₁ s₁ d₂ s₂).symm).trans (finCongr e₂)
  let H : TorusFraming P (r₁+r₂) (s₁+s₂) (N₁+N₂) :=
    { dim := e₁.symm
      cover := D
      smooth := fun x => isSmoothChart_product rfl z hz (F.smooth x.1) (G.smooth x.2)
      torus := torusPair (π₁ ≫ F.torus) (π₂ ≫ G.torus)
      line := frameNervePair (π₁ ≫ F.line) (π₂ ≫ G.line) (finCongr e₃)
      tangent := frameNervePair (π₁ ≫ F.tangent) (π₂ ≫ G.tangent) σ
      span := fun m w i j x =>
        projector_pair σ (finCongr e₃) _ _ _ _ i j x (F.span m (π₁.app m w) i j x)
          (G.span m (π₂.app m w) i j x)
      rotation := fun m w =>
        rotation_pair e₃ _ _ _ _ (F.rotation m (π₁.app (op m) w)) (G.rotation m (π₂.app (op m) w))
      derivative := fun m w g hg i j x => by
        let g₁ : LinearBarSimplex d₁ m := fun i j =>
          ⟨fun x => (g i j x).submatrix (Fin.castAdd d₂) (Fin.castAdd d₂),
            (g i j).continuous.matrix_submatrix _ _⟩
        let g₂ : LinearBarSimplex d₂ m := fun i j =>
          ⟨fun x => (g i j x).submatrix (Fin.natAdd d₁) (Fin.natAdd d₁),
            (g i j).continuous.matrix_submatrix _ _⟩
        let z₁ := π₁.app (op m) w
        let z₂ := π₂.app (op m) w
        have key (i j : Fin (m.len+1)) (x : Weight m) :=
          split_product_derivative
            (f₁ := fun v => (F.cover.chartSimplex z₁).charts j (((F.cover.chartSimplex z₁).charts i).symm v))
            (f₂ := fun v => (G.cover.chartSimplex z₂).charts j (((G.cover.chartSimplex z₂).charts i).symm v))
            (y₁ := (F.cover.chartSimplex z₁).charts i ((M.space.toSSetObjEquiv (op m) z₁.val) x))
            (y₂ := (G.cover.chartSimplex z₂).charts i ((M'.space.toSSetObjEquiv (op m) z₂.val) x))
            (differentiableAt_smoothChart_transition (F.smooth _) (F.smooth _)
              ((F.cover.chartSimplex z₁).image_mem i x) ((F.cover.chartSimplex z₁).image_mem j x))
            (differentiableAt_smoothChart_transition (G.smooth _) (G.smooth _)
              ((G.cover.chartSimplex z₂).image_mem i x) ((G.cover.chartSimplex z₂).image_mem j x))
            (g i j x) (hg i j x)
        have d₁' := F.derivative m z₁ g₁ (fun i j x u => (key i j x).1 u) i j x
        have d₂' := G.derivative m z₂ g₂ (fun i j x u => (key i j x).2.1 u) i j x
        refine (cocycle_pair F.dim.symm G.dim.symm e₁ e₂ _ _ i j x (g₁ i j x) (g₂ i j x) d₁' d₂').trans ?_
        exact congrArg (fun a => (blockSum a (1 : Matrix (Fin (s₁+s₂)) (Fin (s₁+s₂)) ℝ)).submatrix
          (finCongr e₁) (finCongr e₁)) (key i j x).2.2.symm }
  refine ⟨H,fun a => ?_,fun b => ?_⟩
  · exact H.root_map F _ a (topologicalProductFst M.space M'.space) π₁
      ((torusPair_castAdd _ _ a).trans (Category.assoc _ _ _))
      (smallSingularSubcomplexHomologyIso_map (topologicalProductFst M.space M'.space) D.U F.cover.U
        D.open_U D.covers F.cover.open_U F.cover.covers h₁ 2)
  · exact H.root_map G _ b (topologicalProductSnd M.space M'.space) π₂
      ((torusPair_natAdd _ _ b).trans (Category.assoc _ _ _))
      (smallSingularSubcomplexHomologyIso_map (topologicalProductSnd M.space M'.space) D.U G.cover.U
        D.open_U D.covers G.cover.open_U G.cover.covers h₂ 2)

def projectiveRootClass (l : List ℕ) (j : Fin l.length) :
    rationalCohomology (projectiveProductManifold l).space 2 :=
  match l, j with
  | [], j => j.elim0
  | a :: l, j =>
    let M := (positivelyOrientedComplexProjective a).space
    let N := (projectiveProductManifold l).space
    Fin.cases (motive := fun _ => rationalCohomology (topologicalProduct M N) 2)
      (rationalCohomologyMap (topologicalProductFst M N) 2
        (rationalCohomologyMap (TopCat.ofHom (positivelyOrientedComplexProjectiveHomeomorph a :
          ContinuousMap M (complexProjectiveTop (2*(a+1))))) 2
          (complexProjectiveFirstChernClass (2*(a+1)))))
      (fun j => rationalCohomologyMap (topologicalProductSnd M N) 2 (projectiveRootClass l j)) j

theorem exists_projectiveProductFraming (l : List ℕ) :
    ∃ (r s N : ℕ) (F : TorusFraming (projectiveProductManifold l) r s N),
      F.totalPolynomial = ∏ j : Fin l.length,
        (1+Polynomial.C (evenClass _ (projectiveRootClass l j)^2)*Polynomial.X)^(2*(l.get j+1)+1) := by
  induction l with
  | nil =>
    obtain ⟨F,hF⟩ := exists_pointFraming
    exact ⟨0,0,0,F,hF.trans (Fin.prod_univ_zero _).symm⟩
  | cons a l ih =>
    obtain ⟨r,s,N,G,hG⟩ := ih
    obtain ⟨F,hF⟩ := exists_projectiveFraming (d := 4*(a+1)) (n := 2*(a+1)) (by omega)
      (positivelyOrientedComplexProjective a) (positivelyOrientedComplexProjectiveHomeomorph a)
      (positivelyOrientedComplexProjective_isProjectiveAtlas a)
    let M := (positivelyOrientedComplexProjective a).space
    let M' := (projectiveProductManifold l).space
    have hn : 4*(a+1)+4*projectiveProductDegree l = 4*projectiveProductDegree (a :: l) :=
      (Nat.mul_add 4 (a+1) (projectiveProductDegree l)).symm
    have hprod : ∃ H : TorusFraming (projectiveProductManifold (a :: l)) (2*(a+1)+1+r) (2+s)
          (ProjectiveFrame.ambientDim (2*(a+1))+N),
        (∀ t, H.root (Fin.castAdd r t) =
          rationalCohomologyMap (topologicalProductFst M M') 2 (F.root t)) ∧
        ∀ b, H.root (Fin.natAdd (2*(a+1)+1) b) =
          rationalCohomologyMap (topologicalProductSnd M M') 2 (G.root b) := by
      have key : ∀ (n : ℕ) (hn : 4*(a+1)+4*projectiveProductDegree l = n)
          (P : ClosedOrientedManifold.{0} n) (z : integralHomology (topologicalProduct M M') n)
          (hz : ∀ x : topologicalProduct M M',
            ∃ u : localIntegralHomology (topologicalProduct M M') x n ≃ₗ[ℤ] ℤ,
              u (localIntegralHomologyMap (topologicalProduct M M') x n z) = 1)
          (hP : P = productOrientedManifold hn (positivelyOrientedComplexProjective a)
            (projectiveProductManifold l) z hz),
          ∃ (hs : P.space = topologicalProduct M M') (H : TorusFraming P (2*(a+1)+1+r) (2+s)
              (ProjectiveFrame.ambientDim (2*(a+1))+N)),
            (∀ t, H.root (Fin.castAdd r t) =
              rationalCohomologyMap (eqToHom hs ≫ topologicalProductFst M M') 2 (F.root t)) ∧
            ∀ b, H.root (Fin.natAdd (2*(a+1)+1) b) =
              rationalCohomologyMap (eqToHom hs ≫ topologicalProductSnd M M') 2 (G.root b) := by
        intro n hn P z hz hP
        subst hn hP
        obtain ⟨H,h₁,h₂⟩ := exists_productFraming F G z hz
        refine ⟨rfl,H,fun t => ?_,fun b => ?_⟩
        · exact (h₁ t).trans (congrArg (fun f => rationalCohomologyMap f 2 (F.root t))
            (Category.id_comp _).symm)
        · exact (h₂ b).trans (congrArg (fun f => rationalCohomologyMap f 2 (G.root b))
            (Category.id_comp _).symm)
      obtain ⟨hs,H,h₁,h₂⟩ := key _ hn (projectiveProductManifold (a :: l))
        (projectiveProductManifold (a :: l)).fundamentalClass
        (projectiveProductManifold (a :: l)).localOrientation rfl
      refine ⟨H,fun t => ?_,fun b => ?_⟩
      · exact (h₁ t).trans (congrArg (fun f => rationalCohomologyMap f 2 (F.root t)) (Category.id_comp _))
      · exact (h₂ b).trans (congrArg (fun f => rationalCohomologyMap f 2 (G.root b)) (Category.id_comp _))
    obtain ⟨H,h₁,h₂⟩ := hprod
    refine ⟨_,_,_,H,?_⟩
    change (∏ t : Fin (2*(a+1)+1+r), (1+Polynomial.C (evenClass _ (H.root t)^2)*Polynomial.X)) =
      ∏ j : Fin (l.length+1), (1+Polynomial.C (evenClass _ (projectiveRootClass (a :: l) j)^2)*
        Polynomial.X)^(2*((a :: l).get j+1)+1)
    rw [Fin.prod_univ_add]
    conv_rhs => rw [Fin.prod_univ_succ]
    congr 1
    · have h (t : Fin (2*(a+1)+1)) : H.root (Fin.castAdd r t) = projectiveRootClass (a :: l) 0 :=
        (h₁ t).trans (congrArg (rationalCohomologyMap (topologicalProductFst M M') 2) (hF t))
      simp only [h,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      rfl
    · let f₂ : (projectiveProductManifold (a :: l)).space ⟶ M' := topologicalProductSnd M M'
      let p := simplicialEvenPullback (TopCat.toSSet.map f₂)
      have h := congrArg (Polynomial.map p) hG
      unfold TorusFraming.totalPolynomial at h
      simp only [Polynomial.map_prod,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_one,
        Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,map_pow p] at h
      refine Eq.trans (Finset.prod_congr rfl fun b _ => ?_) (h.trans (Finset.prod_congr rfl fun j _ => ?_))
      · have e : H.root (Fin.natAdd (2*(a+1)+1) b) = rationalCohomologyMap f₂ 2 (G.root b) := h₂ b
        rw [e,evenClass_map f₂]
      · have e : projectiveRootClass (a :: l) j.succ = rationalCohomologyMap f₂ 2 (projectiveRootClass l j) := rfl
        rw [e,evenClass_map f₂]
        rfl

theorem projectiveProductManifold_pontryagin (l : List ℕ) (k : ℕ) :
    ∃ p : rationalCohomology (projectiveProductManifold l).space (4*(k+1)),
      IsSmoothRationalPontryagin (projectiveProductManifold l) k p ∧
        evenClass _ p = (∏ j : Fin l.length, (1+Polynomial.C (evenClass _ (projectiveRootClass l j)^2)*
          Polynomial.X)^(2*(l.get j+1)+1)).coeff (k+1) := by
  obtain ⟨r,s,N,F,hF⟩ := exists_projectiveProductFraming l
  exact ⟨F.pontryaginClass (k+1),F.isSmoothRationalPontryagin k,
    (F.coeff_totalPolynomial (k+1)).symm.trans (congrArg (fun P => P.coeff (k+1)) hF)⟩

end Novikov
