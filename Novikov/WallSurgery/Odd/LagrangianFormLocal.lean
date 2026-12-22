module

public import Novikov.WallSurgery.Odd.LagrangianFormGerm
public import Novikov.WallSurgery.Odd.LagrangianFormCollarExterior

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Manifold ContDiff RealInnerProductSpace NNReal

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.SmoothCobordism (HandleSphere IsSmoothOpenEmbedding)
open Novikov.WallSurgery.Even (UniversalCover Cover sphereSign Orientation)

universe u v

section Local

variable {d m : ℕ} {Y : Type u} [TopologicalSpace Y] [CWComplex (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * (m + 2) + 1)} {ξ : ProjectionBundle Y} {ι : Type}

variable (P : DegreeOneNormalMap.{u} (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U (A : Set Y) ξ
  (m + 2) z) (f : ι → FramedTube U P.map (m + 2))

def shrunkTube {N : Type} [TopologicalSpace N] (c : N ≃ₜ P.manifold) (i : ι) :
    C(HandleSphere (m + 2 + 1) × EuclideanSpace ℝ (Fin (m + 2 + 1)), N) :=
  (c.symm : C(P.manifold, N)).comp (tubeInBase P f i)

def shrunkRim {N : Type} [TopologicalSpace N] (c : N ≃ₜ P.manifold) :
    Set (tubeExterior (shrunkTube P f c)) :=
  exteriorBoundary (c ⁻¹' (manifoldModel (2 * (m + 2) + 1)).boundary P.manifold)
    (shrunkTube P f c)

variable {P f}

theorem isOpenEmbedding_shrunkTube (hf : P.IsTubeSystem f) {N : Type} [TopologicalSpace N]
    (c : N ≃ₜ P.manifold) (i : ι) : IsOpenEmbedding (shrunkTube P f c i) :=
  c.symm.isOpenEmbedding.comp (hf.framed i).isSmoothOpenEmbedding.isOpenEmbedding

theorem disjoint_range_shrunkTube (hf : P.IsTubeSystem f) {N : Type} [TopologicalSpace N]
    (c : N ≃ₜ P.manifold) :
    Pairwise (Disjoint on fun i => range (shrunkTube P f c i)) := fun i j hij => by
  change Disjoint (range (c.symm ∘ tubeInBase P f i)) (range (c.symm ∘ tubeInBase P f j))
  rw [range_comp, range_comp]
  exact (disjoint_image_iff c.symm.injective).2 (hf.disjoint hij)

theorem tubeInBase_notMem_boundary (hf : P.IsTubeSystem f) (i : ι)
    (p : HandleSphere (m + 2 + 1) × EuclideanSpace ℝ (Fin (m + 2 + 1))) :
    tubeInBase P f i p ∉ (manifoldModel (2 * (m + 2) + 1)).boundary P.manifold :=
  (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
    ((hf.framed i).isInteriorPoint p)

theorem disjoint_range_shrunkTube_boundary (hf : P.IsTubeSystem f) {N : Type}
    [TopologicalSpace N] (c : N ≃ₜ P.manifold) (i : ι) :
    Disjoint (range (shrunkTube P f c i))
      (c ⁻¹' (manifoldModel (2 * (m + 2) + 1)).boundary P.manifold) :=
  Set.disjoint_left.2 fun y hy hyD => by
    obtain ⟨p, rfl⟩ := hy
    have : c (c.symm (tubeInBase P f i p)) ∈
        (manifoldModel (2 * (m + 2) + 1)).boundary P.manifold := hyD
    rw [c.apply_symm_apply] at this
    exact tubeInBase_notMem_boundary hf i p this

theorem exists_torus_germ [Nonempty ι] (hf : P.IsTubeSystem f) {N : Type} [TopologicalSpace N]
    [T2Space N] (c : N ≃ₜ P.manifold)
    (z0 : Chains ℤ (tubeExterior (shrunkTube P f c)) (2 * m + 3 + 1 + 1))
    (hz0 : IsFundamentalChain (shrunkRim P f c) (2 * m + 3 + 1) z0)
    (hA'c : IsClosed (shrunkRim P f c))
    (hloc : ∀ x, x ∉ shrunkRim P f c →
      push ℤ (inclusion (tubeExterior (shrunkTube P f c))) (2 * m + 3 + 2) z0 -
          push ℤ (c.symm : C(P.manifold, N)) (2 * m + 3 + 2)
            (push ℤ (Novikov.WallSurgery.Even.Cover.base U P.map) (2 * m + 3 + 2)
              P.degreeOne.chain) ∈
        pointBoundaries x.1 (2 * m + 3 + 1))
    (edge : Chains ℤ (shrunkRim P f c) (2 * m + 3 + 1))
    (hedge : push ℤ (inclusion (shrunkRim P f c)) (2 * m + 3 + 1) edge =
      boundary ℤ (2 * m + 3 + 1) z0)
    (p : TubeTorus (m + 2)) :
    ∃ (κ : ℤ) (χ : C(Fin (2 * m + 3 + 1) → ℝ, TubeTorus (m + 2))),
      κ * κ = 1 ∧ IsOpenEmbedding χ ∧ χ 0 = p ∧
        ∀ (i : ι) (t : C(TubeTorus (m + 2), shrunkRim P f c)), IsOpenEmbedding t →
          (∀ q, (t q).1.1 = shrunkTube P f c i (torusIncl (m + 2) q)) →
          ∀ τ : Chains ℤ (TubeTorus (m + 2)) (2 * m + 3 + 1),
            edge - push ℤ t (2 * m + 3 + 1) τ ∈
              supportedIn ℤ (range t)ᶜ (2 * m + 3 + 1) →
            τ - κ • germChain χ ∈ pointBoundaries p (2 * m + 3) := by
  obtain ⟨a, b⟩ := p
  have hzM : IsFundamentalChain ((manifoldModel (2 * (m + 2) + 1)).boundary P.manifold)
      (2 * (m + 2)) (push ℤ (Novikov.WallSurgery.Even.Cover.base U P.map) (2 * (m + 2) + 1)
        P.degreeOne.chain) := isFundamentalChain_base_chain P (by omega)
  have hsph : ∀ s : HandleSphere (m + 2 + 1), ‖(s : EuclideanSpace ℝ (Fin (m + 2 + 1)))‖ = 1 :=
    fun s => mem_sphere_zero_iff_norm.1 s.2
  let ψ := tubeParam (m + 2) a
  let G : ι → C(Fin (2 * (m + 2) + 1) → ℝ, P.manifold) := fun i => (tubeInBase P f i).comp ψ
  have hemb : ∀ i, IsSmoothOpenEmbedding (tubeModel (m + 2 + 1) (m + 2))
      (manifoldModel (2 * (m + 2) + 1)) (tubeInBase P f i) := fun i =>
    (hf.framed i).isSmoothOpenEmbedding
  have hGo : ∀ i, IsOpenEmbedding (G i) := fun i =>
    (hemb i).isOpenEmbedding.comp (isOpenEmbedding_tubeParam a)
  have hGd : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, Fin (2 * (m + 2) + 1) → ℝ)
      (manifoldModel (2 * (m + 2) + 1)) ∞ (G i) := fun i =>
    isLocalDiffeomorph_comp_tubeParam (hemb i).isLocalDiffeomorph a
  let Q := splitTube (m + 2)
  let Qs : C(EuclideanSpace ℝ (Fin (m + 2)) × EuclideanSpace ℝ (Fin (m + 2 + 1)),
      Fin (2 * (m + 2) + 1) → ℝ) := ⟨Q.symm, Q.toContinuousLinearEquiv.symm.continuous⟩
  let Θ : C(Fin (2 * (m + 2) + 1) → ℝ,
      EuclideanSpace ℝ (Fin (m + 2)) × EuclideanSpace ℝ (Fin (m + 2 + 1))) :=
    ⟨collarCoordinates b, (isOpenEmbedding_collarCoordinates b).continuous⟩
  let y1 : Fin (2 * (m + 2) + 1) → ℝ := Q.symm (0, Real.exp (1 / 4) • b.1)
  have hψ1 : ψ y1 = (a, Real.exp (1 / 4) • b.1) := by
    change tubeParam (m + 2) a ((splitTube (m + 2)).symm _) = _
    rw [tubeParam_symm, shiftChart_zero]
  let g1 : ι → C(Fin (2 * (m + 2) + 1) → ℝ, N) := fun i => (c.symm : C(P.manifold, N)).comp
    ((G i).comp (Homeomorph.addLeft y1 :
      C(Fin (2 * (m + 2) + 1) → ℝ, Fin (2 * (m + 2) + 1) → ℝ)))
  let g2 : ι → C(Fin (2 * (m + 2) + 1) → ℝ, N) := fun i =>
    (c.symm : C(P.manifold, N)).comp ((G i).comp (Qs.comp Θ))
  have hQso : IsOpenEmbedding Qs := Q.toContinuousLinearEquiv.symm.toHomeomorph.isOpenEmbedding
  have hg1o : ∀ i, IsOpenEmbedding (g1 i) := fun i =>
    c.symm.isOpenEmbedding.comp ((hGo i).comp (Homeomorph.addLeft y1).isOpenEmbedding)
  have hg2o : ∀ i, IsOpenEmbedding (g2 i) := fun i =>
    c.symm.isOpenEmbedding.comp
      ((hGo i).comp (hQso.comp (isOpenEmbedding_collarCoordinates b)))
  obtain ⟨L, hL, hLd⟩ := exists_hasFDerivAt_collarShift (k := m + 2) b
  have hg12 : ∀ i y, g1 i (collarShift b y) = g2 i y := fun i y => by
    change c.symm (G i (y1 + (Q.symm (collarCoordinates b y) - y1))) =
      c.symm (G i (Q.symm (collarCoordinates b y)))
    rw [add_sub_cancel]
  let sL : ℤ := (SignType.sign L.det : ℤ)
  have hsL2 : sL * sL = 1 := signType_intCast_mul_self hLd
  let κc : ℤ := sphereSign (m + 2) a * shiftChartSign a
  have hsign : ∀ i, (P.degreeOne.orientation.sign (f i (ψ y1)) : ℤ) *
      (SignType.sign (LinearMap.det (chartDeriv (G i) y1).toLinearMap) : ℤ) = κc := fun i =>
    chartSign_tube P.degreeOne.orientation (f i) (hemb i).isLocalDiffeomorph a
      ((hf.framed i).tubeSign_eq a) (G i) (fun _ => rfl) y1
  have hκc2 : κc * κc = 1 := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have h1 := sphereSign_mul_self_of_tubeSign P.degreeOne.orientation (f i) a
      ((hf.framed i).tubeSign_eq a)
    have h2 := shiftChartSign_mul_self (k := m + 2) a
    change sphereSign (m + 2) a * shiftChartSign a * (sphereSign (m + 2) a * shiftChartSign a) = 1
    linear_combination (shiftChartSign a * shiftChartSign a) * h1 + h2
  let κs : ℤ := (simplexSign (2 * (m + 2)) : ℤ)
  have hκs2 : κs * κs = 1 := by
    change (simplexSign (2 * (m + 2)) : ℤ) * (simplexSign (2 * (m + 2)) : ℤ) = 1
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  let kk : ℤ := κc * κs * sL
  let χT := collarTorusChart a b
  have hχTo : IsOpenEmbedding χT := isOpenEmbedding_collarTorusChart a b
  have hχT0 : χT 0 = (a, b) := collarTorusChart_zero a b
  have hcs2 : collarSign (2 * m + 3 + 1) * collarSign (2 * m + 3 + 1) = 1 := by
    rcases Int.isUnit_iff.1 (isUnit_collarSign (2 * m + 3 + 1)) with h | h <;> rw [h] <;> rfl
  have hkk2 : kk * collarSign (2 * m + 3 + 1) * (kk * collarSign (2 * m + 3 + 1)) = 1 := by
    change κc * κs * sL * collarSign (2 * m + 3 + 1) *
      (κc * κs * sL * collarSign (2 * m + 3 + 1)) = 1
    linear_combination (κs * κs * sL * sL * collarSign (2 * m + 3 + 1) *
        collarSign (2 * m + 3 + 1)) * hκc2 +
      (sL * sL * collarSign (2 * m + 3 + 1) * collarSign (2 * m + 3 + 1)) * hκs2 +
      (collarSign (2 * m + 3 + 1) * collarSign (2 * m + 3 + 1)) * hsL2 + hcs2
  refine ⟨kk * collarSign (2 * m + 3 + 1), χT, hkk2, hχTo, hχT0,
    fun i t ht htv τ hrest => ?_⟩
  have hgo' := isOpenEmbedding_shrunkTube hf c
  have hdisj := disjoint_range_shrunkTube hf c
  have hgD := disjoint_range_shrunkTube_boundary hf c
  let g' := shrunkTube P f c
  let x1 : N := c.symm (tubeInBase P f i (a, Real.exp (1 / 4) • b.1))
  have hg10 : g1 i 0 = x1 := by
    change c.symm (tubeInBase P f i (ψ (y1 + 0))) = x1
    rw [add_zero, hψ1]
  have hg20 : g2 i 0 = x1 := by
    rw [← hg12, collarShift_zero]
    exact hg10
  have hexp : (1 : ℝ) < Real.exp (1 / 4) := Real.one_lt_exp_iff.2 (by norm_num)
  have hnb : ‖Real.exp (1 / 4) • b.1‖ = Real.exp (1 / 4) := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hsph, mul_one]
  have hx1E : x1 ∈ interior (tubeExterior g') := by
    refine mem_interior.2 ⟨g' i '' (univ ×ˢ (closedBall 0 1)ᶜ), ?_,
      (hgo' i).isOpenMap _ (isOpen_univ.prod isClosed_closedBall.isOpen_compl), ?_⟩
    · rintro _ ⟨q, ⟨-, hq⟩, rfl⟩ h
      have h' := (mem_tubeRegion_apply g' (fun j => (hgo' j).injective) hdisj i q).1 h
      exact hq (ball_subset_closedBall h')
    · refine ⟨(a, Real.exp (1 / 4) • b.1), ⟨mem_univ _, fun h => ?_⟩, rfl⟩
      rw [mem_closedBall_zero_iff, hnb] at h
      exact hexp.not_ge h
  obtain ⟨fc, hfco, hfc⟩ := exists_exterior_collar a b g' hgo' hdisj i
  have hf0 : ∀ u, fc (0, u) = (t (χT u)).1 := fun u => by
    refine Subtype.ext ?_
    refine (hfc (0, u)).trans (Eq.trans ?_ (htv (χT u)).symm)
    change g' i ((χT u).1, Real.exp ((0 : ℝ≥0) : ℝ) • (χT u).2.1) =
      g' i ((χT u).1, (χT u).2.1)
    rw [NNReal.coe_zero, Real.exp_zero, one_smul]
  have hfA : ∀ s u, fc (s, u) ∈ shrunkRim P f c → s = 0 := fun s u h => by
    rcases h with h | h
    · rw [hfc] at h
      exact (Set.disjoint_left.1 (hgD i) ⟨_, rfl⟩ h).elim
    · rw [hfc] at h
      have h' := (mem_tubeRegion_apply g' (fun j => (hgo' j).injective) hdisj i _).1 h
      rw [mem_sphere_zero_iff_norm, norm_snd_tubeCollarMap, Real.exp_eq_one_iff] at h'
      exact NNReal.coe_eq_zero.1 h'
  have hx2v : (fc (1 / 4, 0)).1 = x1 := by
    rw [hfc]
    change g' i ((χT 0).1, Real.exp (((1 / 4 : ℝ≥0)) : ℝ) • (χT 0).2.1) = x1
    rw [hχT0, show (((1 / 4 : ℝ≥0)) : ℝ) = 1 / 4 by norm_num]
    rfl
  have hx2A : fc (1 / 4, 0) ∉ shrunkRim P f c := fun h => by
    have := hfA _ _ h
    norm_num at this
  have hx2b : boundary ℤ (2 * m + 3 + 1) z0 ∈
      supportedIn ℤ ({fc (1 / 4, 0)}ᶜ : Set (tubeExterior g')) (2 * m + 3 + 1) :=
    supportedComplex_mono (subset_compl_singleton_iff.2 hx2A) _ hz0.boundary_mem
  have hφg2 : (inclusion (tubeExterior g')).comp
        ((halfCoordinates fc).comp (cubeMap (2 * m + 3 + 2) (1 / 4))) =
      (g2 i).comp (cubeMap (2 * m + 3 + 2) (1 / 4)) := by
    refine ContinuousMap.ext fun y => ?_
    have key : ∀ v : Fin (2 * m + 3 + 2) → ℝ, ‖v‖ < 1 / 4 →
        (halfCoordinates fc v).1 = g2 i v := by
      intro v hv
      have hv0 : |v 0| < 1 / 4 := lt_of_le_of_lt (norm_le_pi_norm v 0) hv
      have hpos : 0 ≤ v 0 + 1 / 4 := by
        have := (abs_lt.1 hv0).1
        linarith
      change (fc (Real.toNNReal (v 0 + 1 / 4), Fin.tail v)).1 = g2 i v
      rw [hfc]
      change g' i ((χT (Fin.tail v)).1,
        Real.exp ((Real.toNNReal (v 0 + 1 / 4) : ℝ)) • (χT (Fin.tail v)).2.1) = g2 i v
      rw [Real.coe_toNNReal _ hpos]
      change c.symm (tubeInBase P f i _) =
        c.symm (tubeInBase P f i (tubeParam (m + 2) a
          ((splitTube (m + 2)).symm (collarCoordinates b v))))
      rw [tubeParam_symm]
      rfl
    exact key _ (norm_cubeMap_lt (by norm_num) y)
  have hcq : MapsTo (cubeMap (2 * (m + 2) + 1) (1 / 4))
      ({0}ᶜ : Set (Fin (2 * (m + 2) + 1) → ℝ)) ({0}ᶜ : Set _) :=
    mapsTo_compl_of_injective (isOpenEmbedding_cubeMap (by norm_num)).injective cubeMap_zero
  have hm1 : MapsTo (g1 i) ({0}ᶜ : Set (Fin (2 * (m + 2) + 1) → ℝ)) ({x1}ᶜ : Set N) :=
    fun y hy e => hy ((hg1o i).injective (e.trans hg10.symm))
  have hm2 : MapsTo (g2 i) ({0}ᶜ : Set (Fin (2 * (m + 2) + 1) → ℝ)) ({x1}ᶜ : Set N) :=
    fun y hy e => hy ((hg2o i).injective (e.trans hg20.symm))
  have hchart : chartClass (g2 i) x1 hm2 = sL • chartClass (g1 i) x1 hm1 :=
    chartClass_eq_sign_zsmul (g2 i) (g1 i) (hg2o i) (hg1o i) x1 hm2 hm1 (collarShift b) L
      (collarShift_zero b) hL hLd (Eventually.of_forall (hg12 i))
  have hgl := push_sub_germChain_mem_of_isOrientationChain P.degreeOne.orientation
    P.degreeOne.chain P.degreeOne.isOrientationChain hzM.boundary_mem c (G i) (hGo i) (hGd i)
    (f i (ψ y1)) y1 rfl
  have hsg : (P.degreeOne.orientation.sign (f i (ψ y1)) : ℤ) *
      (SignType.sign (LinearMap.det (mfderiv 𝓘(ℝ, Fin (2 * (m + 2) + 1) → ℝ)
        (manifoldModel (2 * (m + 2) + 1)) (G i) y1 :
          (Fin (2 * (m + 2) + 1) → ℝ) →L[ℝ] (Fin (2 * (m + 2) + 1) → ℝ)).toLinearMap) : ℤ) =
      κc := hsign i
  rw [hsg] at hgl
  have hGy : c.symm (G i y1) = x1 := by
    change c.symm (tubeInBase P f i (ψ y1)) = x1
    rw [hψ1]
  rw [hGy] at hgl
  have hz' : push ℤ (c.symm : C(P.manifold, N)) (2 * m + 3 + 2)
        (push ℤ (Novikov.WallSurgery.Even.Cover.base U P.map) (2 * m + 3 + 2)
          P.degreeOne.chain) - (κc * κs) • germChain (g1 i) ∈
      pointBoundaries x1 (2 * m + 3 + 1) := hgl
  have hinc : push ℤ (inclusion (tubeExterior g')) (2 * m + 3 + 2) z0 -
        push ℤ (c.symm : C(P.manifold, N)) (2 * m + 3 + 2)
          (push ℤ (Novikov.WallSurgery.Even.Cover.base U P.map) (2 * m + 3 + 2)
            P.degreeOne.chain) ∈ pointBoundaries x1 (2 * m + 3 + 1) := by
    have h := hloc (fc (1 / 4, 0)) hx2A
    rwa [hx2v] at h
  have hcls := relativeClass_eq_smul_chartClass_collar (S := tubeExterior g') z0 _ fc hfco x1
    hx2v hx1E (g1 i) (g2 i) hm1 hm2 hφg2 (κc * κs) sL hsL2 hchart hinc hz' hx2b
  exact sub_germChain_mem_of_collar (Z := tubeExterior g') hA'c hz0 hedge t ht τ hrest χT (a, b)
    hχT0 fc hfco hf0 hfA kk hx2b hcls

end Local

end Novikov.WallSurgery.Odd
