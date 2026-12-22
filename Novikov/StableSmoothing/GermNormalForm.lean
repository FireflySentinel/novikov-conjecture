module

public import Novikov.StableSmoothing.GermHomotopy
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Geometry.Manifold.SmoothApprox

@[expose] public section

noncomputable section

open CategoryTheory Set Filter Topology Convexity Matrix Metric
open scoped Simplicial unitInterval ContDiff RealInnerProductSpace Manifold

namespace Novikov.StableSmoothing

variable {d : ℕ}

abbrev SquareMatrix (d : ℕ) := Fin d → Fin d → ℝ

def columns (M : SquareMatrix d) (j : Fin d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => M i j

theorem contDiff_columns (j : Fin d) : ContDiff ℝ ∞ fun M : SquareMatrix d => columns M j :=
  contDiff_euclidean.mpr fun i => by
    change ContDiff ℝ ∞ (fun M : SquareMatrix d => M i j)
    exact contDiff_pi.mp (contDiff_pi.mp contDiff_id i) j

def gramSchmidtMatrix (M : SquareMatrix d) : SquareMatrix d :=
  fun i j => InnerProductSpace.gramSchmidtNormed ℝ (columns M) j i

theorem linearIndependent_columns {M : SquareMatrix d} (h : (Matrix.of M).det ≠ 0) :
    LinearIndependent ℝ (columns M) := by
  have h1 := Matrix.linearIndependent_cols_of_det_ne_zero h
  exact h1.map' (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap
    (LinearEquiv.ker _)

theorem contDiffAt_gramSchmidt {M : SquareMatrix d} (h : (Matrix.of M).det ≠ 0) (j : Fin d) :
    ContDiffAt ℝ ∞ (fun N : SquareMatrix d => InnerProductSpace.gramSchmidt ℝ (columns N) j) M := by
  induction j using WellFoundedLT.induction with
  | _ j ih =>
    have e : (fun N : SquareMatrix d => InnerProductSpace.gramSchmidt ℝ (columns N) j) =
        fun N => columns N j - ∑ i ∈ Finset.Iio j,
          (⟪InnerProductSpace.gramSchmidt ℝ (columns N) i,columns N j⟫ /
            ⟪InnerProductSpace.gramSchmidt ℝ (columns N) i,
              InnerProductSpace.gramSchmidt ℝ (columns N) i⟫) •
            InnerProductSpace.gramSchmidt ℝ (columns N) i := by
      funext N
      refine eq_sub_of_add_eq ?_
      have h := InnerProductSpace.gramSchmidt_def'' ℝ (columns N) j
      simp only [RCLike.ofReal_real_eq_id,id_eq] at h
      simp only [real_inner_self_eq_norm_sq]
      exact h.symm
    rw [e]
    refine (contDiff_columns j).contDiffAt.sub (ContDiffAt.sum fun i hi => ?_)
    have h1 := ih i (Finset.mem_Iio.mp hi)
    refine ((h1.inner ℝ (contDiff_columns j).contDiffAt).div (h1.inner ℝ h1) ?_).smul h1
    rw [ne_eq,inner_self_eq_zero]
    exact InnerProductSpace.gramSchmidt_ne_zero i (linearIndependent_columns h)

theorem contDiffAt_gramSchmidtMatrix {M : SquareMatrix d} (h : (Matrix.of M).det ≠ 0) :
    ContDiffAt ℝ ∞ (gramSchmidtMatrix (d := d)) M := by
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  have h1 := contDiffAt_gramSchmidt h j
  have h0 := InnerProductSpace.gramSchmidt_ne_zero j (linearIndependent_columns h)
  have h2 : ContDiffAt ℝ ∞ (fun N : SquareMatrix d =>
      InnerProductSpace.gramSchmidtNormed ℝ (columns N) j) M :=
    ((h1.norm ℝ h0).inv (norm_ne_zero_iff.mpr h0)).smul h1
  exact contDiffAt_euclidean.mp h2 i

theorem gramSchmidtMatrix_mem {M : SquareMatrix d} (h : (Matrix.of M).det ≠ 0) :
    Matrix.of (gramSchmidtMatrix M) ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  refine (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mpr (Matrix.ext fun i j => ?_)
  have h1 := InnerProductSpace.gramSchmidtNormed_orthonormal (𝕜 := ℝ) (linearIndependent_columns h)
  have h2 := orthonormal_iff_ite.mp h1 i j
  rw [PiLp.inner_apply] at h2
  rw [Matrix.mul_apply,Matrix.one_apply,←h2]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [RCLike.inner_apply,conj_trivial,mul_comm]
  rfl

theorem gramSchmidtMatrix_of_mem {M : SquareMatrix d}
    (h : Matrix.of M ∈ Matrix.orthogonalGroup (Fin d) ℝ) : gramSchmidtMatrix M = M := by
  have h1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp h
  have h2 (i j : Fin d) : ⟪columns M i,columns M j⟫ = if i = j then 1 else 0 := by
    have h3 := congrFun (congrFun h1 i) j
    rw [Matrix.mul_apply,Matrix.one_apply] at h3
    rw [PiLp.inner_apply,←h3]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [RCLike.inner_apply,conj_trivial,mul_comm]
    rfl
  have h4 : InnerProductSpace.gramSchmidt ℝ (columns M) = columns M :=
    InnerProductSpace.gramSchmidt_of_orthogonal ℝ fun i j hij => by
      change ⟪columns M i,columns M j⟫ = 0
      rw [h2,ite_eq_right hij]
  funext i j
  have h5 : ‖columns M j‖ = 1 := by
    rw [norm_eq_sqrt_real_inner,h2,ite_eq_left rfl,Real.sqrt_one]
  change InnerProductSpace.gramSchmidtNormed ℝ (columns M) j i = M i j
  rw [InnerProductSpace.gramSchmidtNormed,h4,h5,RCLike.ofReal_one,inv_one,one_smul]
  rfl

theorem sphere_boundary_mem_orthGerms {k : ℕ} (x : TopModOSphere d k) :
    FiberGerm.changeBase (⟨Subtype.val,continuous_subtype_val⟩ :
      C(prismBoundary k,SimplexWeight ⦋k⦌)) x.val ∈ orthGerms (prismBoundary k) d := by
  refine germ_injective_of_points
    (fun i : Fin (k+1) => Set.ofPred fun z : prismBoundary k => z.1 ∈ faceSet k i)
    (fun i => (isClosed_faceSet k i).preimage continuous_subtype_val)
    (fun z => by
      obtain ⟨i,hi⟩ := mem_iUnion.mp (show z.1 ∈ ⋃ i, faceSet k i from z.2)
      exact ⟨i,hi⟩) fun i => ?_
  let f : C(Set.ofPred fun z : prismBoundary k => z.1 ∈ faceSet k i,faceSet k i) :=
    ⟨fun z => ⟨z.1.1,z.2⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  rw [changeBase_changeBase]
  change FiberGerm.changeBase
    ((⟨Subtype.val,continuous_subtype_val⟩ : C(faceSet k i,SimplexWeight ⦋k⦌)).comp f) x.val ∈ _
  rw [←changeBase_changeBase]
  exact changeBase_mem_orthGerms f (sphere_face_mem_orthGerms x i)

def simplexBody (k : ℕ) : Set (EuclideanSpace ℝ (Fin k)) := {t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1}

theorem exists_simplexBody_homeomorph (k : ℕ) :
    ∃ c : SimplexWeight ⦋k⦌ ≃ₜ simplexBody k,
      (∀ p (i : Fin k), (c p).1 i = p.weights (Fin.succ i)) ∧
      ∀ p i, p ∈ faceSet k i → (c p).1 ∈ frontier (simplexBody k) := by
  have hw1 (p : SimplexWeight ⦋k⦌) : ∑ i : Fin (k+1), p.weights i = 1 := by
    have h := p.total
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at h
  let f (p : SimplexWeight ⦋k⦌) : EuclideanSpace ℝ (Fin k) :=
    WithLp.toLp 2 fun i => p.weights i.succ
  have hf (p) : f p ∈ simplexBody k := by
    refine ⟨fun i => p.nonneg _,?_⟩
    have h := hw1 p
    rw [Fin.sum_univ_succ] at h
    change ∑ i : Fin k, p.weights i.succ ≤ 1
    have h0 : 0 ≤ p.weights (0 : Fin (k+1)) := p.nonneg _
    linarith
  let w (t : EuclideanSpace ℝ (Fin k)) : Fin (k+1) → ℝ := Fin.cons (1 - ∑ i, t i) fun i => t i
  have hw0 (t : simplexBody k) (i : Fin (k+1)) : 0 ≤ w t.1 i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact sub_nonneg.mpr t.2.2
    · exact t.2.1 j
  have hws (t : simplexBody k) : ∑ i, w t.1 i = 1 := by
    simp only [w,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    ring
  let g (t : simplexBody k) : SimplexWeight ⦋k⦌ :=
    ⟨Finsupp.equivFunOnFinite.symm (w t.1),fun i => hw0 t i,by
      rw [Finsupp.sum_fintype _ _ fun _ => rfl]
      exact hws t⟩
  have hfc : Continuous f :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => continuous_simplexWeight k i.succ)
  have hgc : Continuous g := by
    refine (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (k+1))).continuous_iff.mpr ?_
    have h (i : Fin k) : Continuous fun t : simplexBody k => t.1 i :=
      (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_const.sub (continuous_finsetSum _ fun i _ => h i)
    · exact h j
  let c : SimplexWeight ⦋k⦌ ≃ₜ simplexBody k :=
    { toFun := fun p => ⟨f p,hf p⟩
      invFun := g
      left_inv := fun p => by
        refine StdSimplex.ext (Finsupp.ext fun i => ?_)
        change w (f p) i = p.weights i
        refine Fin.cases ?_ (fun j => ?_) i
        · have h := hw1 p
          rw [Fin.sum_univ_succ] at h
          change 1 - ∑ i : Fin k, p.weights i.succ = p.weights (0 : Fin (k+1))
          linarith
        · rfl
      right_inv := fun t => by
        apply Subtype.ext
        refine PiLp.ext fun i => ?_
        rfl
      continuous_toFun := hfc.subtype_mk _
      continuous_invFun := hgc }
  refine ⟨c,fun _ _ => rfl,fun p i hp => ?_⟩
  refine ⟨subset_closure (hf p),fun hint => ?_⟩
  change f p ∈ interior (simplexBody k) at hint
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp isOpen_interior (f p) hint
  have hp0 : p.weights i = 0 := hp
  revert hp0
  refine Fin.cases (motive := fun i => p.weights i = 0 → False) (fun h0 => ?_) (fun j h0 => ?_) i
  · rcases k with _ | m
    · have h := hw1 p
      rw [Fin.sum_univ_one] at h
      rw [h0] at h
      exact zero_ne_one h
    · let v : EuclideanSpace ℝ (Fin (m+1)) := f p + EuclideanSpace.single 0 (ε/2)
      have hv : v ∈ ball (f p) ε := by
        rw [mem_ball,dist_eq_norm,add_sub_cancel_left,PiLp.norm_single,
          Real.norm_of_nonneg (by positivity)]
        linarith
      have h1 := (interior_subset (hball hv)).2
      have h2 : ∑ i, v i = (∑ i, f p i) + ε/2 := by
        have h3 (i : Fin (m+1)) : v i = f p i + if i = 0 then ε/2 else 0 := by
          change f p i + (EuclideanSpace.single (0 : Fin (m+1)) (ε/2)) i = _
          rw [PiLp.ofLp_single,Pi.single_apply]
        rw [Finset.sum_congr rfl fun i _ => h3 i,Finset.sum_add_distrib,Finset.sum_ite_eq']
        simp
      have h4 : ∑ i, f p i = 1 := by
        have h := hw1 p
        rw [Fin.sum_univ_succ,h0,zero_add] at h
        exact h
      linarith
  · let v : EuclideanSpace ℝ (Fin k) := f p - EuclideanSpace.single j (ε/2)
    have hv : v ∈ ball (f p) ε := by
      rw [mem_ball,dist_eq_norm,sub_sub_cancel_left,norm_neg,
        PiLp.norm_single,Real.norm_of_nonneg (by positivity)]
      linarith
    have h1 := (interior_subset (hball hv)).1 j
    have h2 : v j = -(ε/2) := by
      change p.weights j.succ - (EuclideanSpace.single j (ε/2)) j = _
      rw [h0,PiLp.ofLp_single,Pi.single_eq_same,zero_sub]
    linarith

theorem exists_simplex_ball (k : ℕ) (hk : k ≠ 0) :
    ∃ (c : C(SimplexWeight ⦋k⦌,EuclideanSpace ℝ (Fin k)))
      (b : C(closedBall (0 : EuclideanSpace ℝ (Fin k)) 1,SimplexWeight ⦋k⦌)),
      (∀ p, ‖c p‖ ≤ 1) ∧ (∀ p i, p ∈ faceSet k i → ‖c p‖ = 1) ∧ (∀ p (hp : ‖c p‖ ≤ 1),
        b ⟨c p,mem_closedBall_zero_iff.mpr hp⟩ = p) ∧
      (∀ q : closedBall (0 : EuclideanSpace ℝ (Fin k)) 1, ‖q.1‖ = 1 → b q ∈ prismBoundary k) := by
  obtain ⟨c,hcw,hc⟩ := exists_simplexBody_homeomorph k
  have hconv : Convex ℝ (simplexBody k) := by
    intro s hs t ht a b ha hb hab
    refine ⟨fun i => ?_,?_⟩
    · change 0 ≤ a * s i + b * t i
      exact add_nonneg (mul_nonneg ha (hs.1 i)) (mul_nonneg hb (ht.1 i))
    · change ∑ i, (a * s i + b * t i) ≤ 1
      rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
      have h1 := mul_le_mul_of_nonneg_left hs.2 ha
      have h2 := mul_le_mul_of_nonneg_left ht.2 hb
      linarith
  have hclosed : IsClosed (simplexBody k) := by
    have h (i : Fin k) : Continuous fun t : EuclideanSpace ℝ (Fin k) => t i :=
      PiLp.continuous_apply 2 _ i
    have e : simplexBody k = (⋂ i, {t | 0 ≤ t i}) ∩ {t | ∑ i, t i ≤ 1} := by
      ext t
      simp [simplexBody]
    rw [e]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (h i)).inter
      (isClosed_le (continuous_finsetSum _ fun i _ => h i) continuous_const)
  have hbdd : Bornology.IsBounded (simplexBody k) := by
    have : CompactSpace (simplexBody k) := c.compactSpace
    exact (isCompact_iff_compactSpace.mpr this).isBounded
  have hne : (interior (simplexBody k)).Nonempty := by
    let U : Set (EuclideanSpace ℝ (Fin k)) := (⋂ i, {t | 0 < t i}) ∩ {t | ∑ i, t i < 1}
    have h (i : Fin k) : Continuous fun t : EuclideanSpace ℝ (Fin k) => t i :=
      PiLp.continuous_apply 2 _ i
    have hU : IsOpen U := (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (h i)).inter
      (isOpen_lt (continuous_finsetSum _ fun i _ => h i) continuous_const)
    have hUs : U ⊆ simplexBody k := fun t ht =>
      ⟨fun i => (mem_iInter.mp ht.1 i : 0 < t i).le,(show ∑ i, t i < 1 from ht.2).le⟩
    refine ⟨WithLp.toLp 2 fun _ => ((k:ℝ)+1)⁻¹,interior_maximal hUs hU
      ⟨mem_iInter.mpr fun i => ?_,?_⟩⟩
    · change (0:ℝ) < ((k:ℝ)+1)⁻¹
      positivity
    · change ∑ _i : Fin k, ((k:ℝ)+1)⁻¹ < 1
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        mul_inv_lt_iff₀ (by positivity),one_mul]
      linarith
  obtain ⟨h,_,hcl,hfr⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hne
    hbdd
  rw [hclosed.closure_eq] at hcl
  have hmem (p : SimplexWeight ⦋k⦌) : ‖h (c p).1‖ ≤ 1 := by
    refine mem_closedBall_zero_iff.mp ?_
    rw [←hcl]
    exact mem_image_of_mem _ (c p).2
  have hinv (q : closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) : h.symm q.1 ∈ simplexBody k := by
    have hq : q.1 ∈ h '' simplexBody k := (Set.ext_iff.mp hcl q.1).mpr q.2
    obtain ⟨t,ht,e⟩ := hq
    rw [←e,h.symm_apply_apply]
    exact ht
  let cm : C(SimplexWeight ⦋k⦌,EuclideanSpace ℝ (Fin k)) :=
    ⟨fun p => h (c p).1,h.continuous.comp (continuous_subtype_val.comp c.continuous)⟩
  let bm : C(closedBall (0 : EuclideanSpace ℝ (Fin k)) 1,SimplexWeight ⦋k⦌) :=
    ⟨fun q => c.symm ⟨h.symm q.1,hinv q⟩,
      c.symm.continuous.comp ((h.symm.continuous.comp continuous_subtype_val).subtype_mk _)⟩
  refine ⟨cm,bm,hmem,fun p i hp => ?_,fun p hp => ?_,fun q hq => ?_⟩
  · refine mem_sphere_zero_iff_norm.mp ?_
    rw [←hfr]
    exact mem_image_of_mem _ (hc p i hp)
  · change c.symm ⟨h.symm (h (c p).1),_⟩ = p
    have e : (⟨h.symm (h (c p).1),hinv ⟨h (c p).1,mem_closedBall_zero_iff.mpr hp⟩⟩ :
        simplexBody k) = c p := Subtype.ext (h.symm_apply_apply _)
    rw [e,c.symm_apply_apply]
  · have hfq : h.symm q.1 ∈ frontier (simplexBody k) := by
      have hq' : q.1 ∈ sphere (0 : EuclideanSpace ℝ (Fin k)) 1 := mem_sphere_zero_iff_norm.mpr hq
      rw [←hfr] at hq'
      obtain ⟨t,ht,e⟩ := hq'
      rw [←e,h.symm_apply_apply]
      exact ht
    by_contra hb
    set p := c.symm ⟨h.symm q.1,hinv q⟩ with hp
    have hpos (i : Fin (k+1)) : 0 < p.weights i :=
      lt_of_le_of_ne (p.nonneg _) fun e => hb (mem_iUnion.mpr ⟨i,e.symm⟩)
    have hcp : (c p).1 = h.symm q.1 := by
      rw [hp,c.apply_symm_apply]
    refine hfq.2 ?_
    let U : Set (EuclideanSpace ℝ (Fin k)) := (⋂ i, {t | 0 < t i}) ∩ {t | ∑ i, t i < 1}
    have hc' (i : Fin k) : Continuous fun t : EuclideanSpace ℝ (Fin k) => t i :=
      PiLp.continuous_apply 2 _ i
    have hU : IsOpen U := (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hc' i)).inter
      (isOpen_lt (continuous_finsetSum _ fun i _ => hc' i) continuous_const)
    have hUs : U ⊆ simplexBody k := fun t ht =>
      ⟨fun i => (mem_iInter.mp ht.1 i : 0 < t i).le,(show ∑ i, t i < 1 from ht.2).le⟩
    refine interior_maximal hUs hU ?_
    have hcoord (i : Fin k) : h.symm q.1 i = p.weights i.succ := by
      rw [←hcp]
      exact hcw p i
    refine ⟨mem_iInter.mpr fun i => ?_,?_⟩
    · change 0 < h.symm q.1 i
      rw [hcoord]
      exact hpos _
    · change ∑ i, h.symm q.1 i < 1
      rw [Finset.sum_congr rfl fun i _ => hcoord i]
      have h1 := p.total
      rw [Finsupp.sum_fintype _ _ fun _ => rfl] at h1
      change ∑ i : Fin (k+1), p.weights i = 1 at h1
      rw [Fin.sum_univ_succ] at h1
      have h0 := hpos 0
      linarith

abbrev DiskSpace (k : ℕ) := EuclideanSpace ℝ (Fin k)

def matrixGerm {B : Type} [TopologicalSpace B] (A : C(B,SquareMatrix d))
    (hA : ∀ p, Matrix.of (A p) ∈ Matrix.orthogonalGroup (Fin d) ℝ) : FiberGerm B (Fin d → ℝ) :=
  FiberGerm.fromFiberHomeomorphism B (Fin d → ℝ) (matrixFiberHomeomorphism
    ⟨fun p => Matrix.of (A p),A.continuous⟩ hA).val

theorem matrixGerm_mem {B : Type} [TopologicalSpace B] (A : C(B,SquareMatrix d))
    (hA : ∀ p, Matrix.of (A p) ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    matrixGerm A hA ∈ orthGerms B d :=
  ⟨matrixFiberHomeomorphism ⟨fun p => Matrix.of (A p),A.continuous⟩ hA,rfl⟩

theorem exists_matrix_of_mem_orthGerms {B : Type} [TopologicalSpace B]
    {g : FiberGerm B (Fin d → ℝ)} (hg : g ∈ orthGerms B d) :
    ∃ (A : C(B,SquareMatrix d))
      (hA : ∀ p, Matrix.of (A p) ∈ Matrix.orthogonalGroup (Fin d) ℝ), g = matrixGerm A hA := by
  obtain ⟨f,rfl⟩ := hg
  refine ⟨⟨fun p => OrthogonalFiberHomeomorphism.fiberMatrix f p,
    OrthogonalFiberHomeomorphism.fiberMatrix_continuous f⟩,
    OrthogonalFiberHomeomorphism.fiberMatrix_mem_orthogonalGroup f,?_⟩
  refine congrArg (FiberGerm.fromFiberHomeomorphism B (Fin d → ℝ)) (show f.val = _ from ?_)
  refine Subtype.ext (Homeomorph.ext fun z => Prod.ext ?_ ?_)
  · exact FiberHomeomorphism.fst_apply f.val z
  · change FiberHomeomorphism.fiberMap f.val z.1 z.2 =
      OrthogonalFiberHomeomorphism.fiberMatrix f z.1 *ᵥ z.2
    exact (LinearMap.toMatrix'_mulVec
      (OrthogonalFiberHomeomorphism.fiberLinearEquiv f z.1).toLinearMap z.2).symm

theorem exists_smooth_orthogonal_approx {k : ℕ} (A₀ : C(sphere (0 : DiskSpace k) 1,SquareMatrix d))
    (hA : ∀ u, Matrix.of (A₀ u) ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    ∃ g : DiskSpace k → SquareMatrix d, ContDiff ℝ ∞ g ∧
      ∀ (u : sphere (0 : DiskSpace k) 1) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
        (Matrix.of ((1-t) • A₀ u + t • g u.1)).det ≠ 0 := by
  let U : Set (SquareMatrix d) := {M | (Matrix.of M).det ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun (Continuous.matrix_det continuous_id) continuous_const
  have hAU : range A₀ ⊆ U := by
    rintro _ ⟨u,rfl⟩
    exact ((Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp (hA u) |> fun h => by
      intro h0
      have := congrArg Matrix.det h
      rw [Matrix.det_mul,h0,mul_zero,Matrix.det_one] at this
      exact zero_ne_one this)
  have : CompactSpace (sphere (0 : DiskSpace k) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨δ,hδ,hsub⟩ := (isCompact_range A₀.continuous).exists_thickening_subset_open hU hAU
  let n (p : DiskSpace k) (hp : p ≠ 0) : sphere (0 : DiskSpace k) 1 :=
    ⟨‖p‖⁻¹ • p,mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hp)⟩
  classical
  let f : DiskSpace k → SquareMatrix d := fun p =>
    if hp : p = 0 then 0 else (min (2 * ‖p‖) 1) • A₀ (n p hp)
  obtain ⟨M,hM⟩ := (isCompact_range A₀.continuous).isBounded.exists_norm_le
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  have hfb (p) : ‖f p‖ ≤ (2 * max M 0) * ‖p‖ := by
    by_cases hp : p = 0
    · simp [f,hp]
    · simp only [f,dite_eq_right hp,norm_smul,Real.norm_of_nonneg
        (le_min (mul_nonneg zero_le_two (norm_nonneg p)) zero_le_one)]
      have h1 : ‖A₀ (n p hp)‖ ≤ max M 0 := (hM _ (mem_range_self _)).trans (le_max_left _ _)
      have h2 := mul_le_mul (min_le_left (2 * ‖p‖) 1) h1 (norm_nonneg _)
        (mul_nonneg zero_le_two (norm_nonneg p))
      linarith
  have hf : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p = 0
    · subst hp
      have h0 : f 0 = 0 := dite_eq_left rfl
      change Tendsto f (𝓝 0) (𝓝 (f 0))
      rw [h0]
      refine squeeze_zero_norm hfb ?_
      have h := (continuous_norm.tendsto (0 : DiskSpace k)).const_mul (2 * max M 0)
      rwa [norm_zero,mul_zero] at h
    · have hopen : IsOpen ({0}ᶜ : Set (DiskSpace k)) := isOpen_compl_singleton
      have hc : ContinuousOn f {0}ᶜ := by
        rw [continuousOn_iff_continuous_domRestrict]
        have e : ({0}ᶜ : Set (DiskSpace k)).domRestrict f =
            fun q => (min (2 * ‖q.1‖) 1) • A₀ (n q.1 q.2) := funext fun q => dite_eq_right q.2
        rw [e]
        have h1 : Continuous fun q : ({0}ᶜ : Set (DiskSpace k)) => ‖q.1‖ :=
          continuous_norm.comp continuous_subtype_val
        refine ((continuous_const.mul h1).min continuous_const).smul (A₀.continuous.comp ?_)
        exact ((h1.inv₀ fun q => norm_ne_zero_iff.mpr q.2).smul continuous_subtype_val).subtype_mk _
      exact hc.continuousAt (hopen.mem_nhds hp)
  obtain ⟨g,hg,-⟩ := hf.exists_contMDiff_approx (ε := fun _ => δ) 𝓘(ℝ,DiskSpace k) (⊤ : ℕ∞)
    continuous_const fun _ => hδ
  refine ⟨g,g.contMDiff.contDiff,fun u t ht => ?_⟩
  refine hsub (mem_thickening_iff.mpr ⟨A₀ u,mem_range_self u,?_⟩)
  have hu : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hu0 : u.1 ≠ 0 := fun h => by
    rw [h,norm_zero] at hu
    exact zero_ne_one hu
  have hfu : f u.1 = A₀ u := by
    have e : n u.1 hu0 = u := Subtype.ext (by
      change ‖u.1‖⁻¹ • u.1 = u.1
      rw [hu,inv_one,one_smul])
    simp only [f,dite_eq_right hu0,e,hu]
    rw [min_eq_right (by norm_num),one_smul]
  have h1 := hg u.1
  rw [hfu,dist_eq_norm] at h1
  rw [dist_eq_norm,show (1-t) • A₀ u + t • g u.1 - A₀ u = t • (g u.1 - A₀ u) by module,norm_smul,
    Real.norm_of_nonneg ht.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) h1

theorem changeBase_matrixGerm {B C : Type} [TopologicalSpace B] [TopologicalSpace C]
    (f : C(C,B)) (A : C(B,SquareMatrix d))
    (hA : ∀ p, Matrix.of (A p) ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    FiberGerm.changeBase f (matrixGerm A hA) = matrixGerm (A.comp f) fun p => hA (f p) :=
  (FiberGerm.mk_eq_iff _ _).mpr (Eventually.of_forall fun _ => rfl)

theorem matrixGerm_mul {B : Type} [TopologicalSpace B] (A A' A'' : C(B,SquareMatrix d))
    (hA : ∀ p, Matrix.of (A p) ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hA' : ∀ p, Matrix.of (A' p) ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hA'' : ∀ p, Matrix.of (A'' p) ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (h : ∀ p, Matrix.of (A p) * Matrix.of (A' p) = Matrix.of (A'' p)) :
    matrixGerm A hA * matrixGerm A' hA' = matrixGerm A'' hA'' := by
  refine (FiberGerm.mk_eq_iff _ _).mpr (Eventually.of_forall fun z => Prod.ext rfl ?_)
  change Matrix.of (A z.1) *ᵥ (Matrix.of (A' z.1) *ᵥ z.2) = Matrix.of (A'' z.1) *ᵥ z.2
  rw [mulVec_mulVec,h]

abbrev exteriorDisk (k : ℕ) : Set (DiskSpace k) := Set.ofPred fun p => 1 ≤ ‖p‖

structure GermNormalForm (k d : ℕ) where
  germ : FiberGerm (DiskSpace k) (Fin d → ℝ)
  matrix : DiskSpace k → SquareMatrix d
  orthogonal : ∀ p, 1 ≤ ‖p‖ → Matrix.of (matrix p) ∈ Matrix.orthogonalGroup (Fin d) ℝ
  smooth : ContDiffOn ℝ ∞ matrix {p | 1/2 < ‖p‖}
  germ_eq : FiberGerm.changeBase (⟨Subtype.val,continuous_subtype_val⟩ :
      C(exteriorDisk k,DiskSpace k)) germ =
    matrixGerm (⟨fun p : exteriorDisk k => matrix p.1,
      (smooth.continuousOn).comp_continuous
        (continuous_subtype_val : Continuous (Subtype.val : exteriorDisk k → DiskSpace k))
        fun p => show 1/2 < ‖p.1‖ from lt_of_lt_of_le one_half_lt_one p.2⟩ :
          C(exteriorDisk k,SquareMatrix d))
      fun p => orthogonal p.1 p.2

def GermNormalForm.Represents {k d : ℕ} (N : GermNormalForm k d)
    (c : C(SimplexWeight ⦋k⦌,DiskSpace k)) (x : TopModOSphere d k) : Prop :=
  ∃ (a : FiberGerm (SimplexWeight ⦋k⦌) (Fin d → ℝ)) (x' : TopModOSphere d k),
    a ∈ orthGerms _ d ∧ TopModOHomotopic x x' ∧ FiberGerm.changeBase c N.germ = x'.val * a

theorem range_face_subset_boundary {m k : ℕ} (f : (⦋m⦌ : SimplexCategory) ⟶ ⦋k⦌) (h : m < k)
    (t : SimplexWeight ⦋m⦌) : simplexWeightsMap f t ∈ prismBoundary k := by
  have hn : ¬Function.Surjective f.toOrderHom := fun hs => by
    have := Fintype.card_le_of_surjective _ hs
    simp only [SimplexCategory.len_mk,Fintype.card_fin] at this
    omega
  obtain ⟨i,hi⟩ := not_forall.mp hn
  refine mem_iUnion.mpr ⟨i,?_⟩
  change Finsupp.mapDomain f.toOrderHom t.weights i = 0
  exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨j,hj⟩ => hi ⟨j,hj⟩

theorem exists_normalForm (d : ℕ) {k : ℕ} (hk : k ≠ 0) :
    ∃ c : C(SimplexWeight ⦋k⦌,DiskSpace k), (∀ p i, p ∈ faceSet k i → ‖c p‖ = 1) ∧
      ∀ x : TopModOSphere d k, ∃ N : GermNormalForm k d, N.Represents c x := by
  obtain ⟨c,b,hc1,hcf,hbc,hbf⟩ := exists_simplex_ball k hk
  refine ⟨c,hcf,fun x => ?_⟩
  let lam (p : DiskSpace k) : ℝ := 2 / max 1 (2 * ‖p‖)
  have hlam0 (p) : 0 ≤ lam p := by
    have : (0:ℝ) < max 1 (2 * ‖p‖) := lt_of_lt_of_le one_pos (le_max_left _ _)
    exact div_nonneg zero_le_two this.le
  have hlamc : Continuous lam := continuous_const.div
    (continuous_const.max (continuous_const.mul continuous_norm))
    fun p => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
  have hlamn (p) : lam p * ‖p‖ ≤ 1 := by
    change 2 / max 1 (2 * ‖p‖) * ‖p‖ ≤ 1
    rw [div_mul_eq_mul_div,div_le_one (lt_of_lt_of_le one_pos (le_max_left _ _))]
    exact le_max_right _ _
  have hlam1 (p : DiskSpace k) (hp : ‖p‖ ≤ 1) : 1 ≤ lam p := by
    change 1 ≤ 2 / max 1 (2 * ‖p‖)
    rw [le_div_iff₀ (lt_of_lt_of_le one_pos (le_max_left _ _)),one_mul]
    exact max_le one_le_two (by linarith)
  have hlamS (p : DiskSpace k) (hp : 1/2 ≤ ‖p‖) : lam p = ‖p‖⁻¹ := by
    have h : max 1 (2 * ‖p‖) = 2 * ‖p‖ := max_eq_right (by linarith)
    change 2 / max 1 (2 * ‖p‖) = ‖p‖⁻¹
    rw [h]
    field_simp
  have hπm (p : DiskSpace k) : lam p • p ∈ closedBall (0 : DiskSpace k) 1 := by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (hlam0 p)]
    exact hlamn p
  let π : C(DiskSpace k,closedBall (0 : DiskSpace k) 1) :=
    ⟨fun p => ⟨lam p • p,hπm p⟩,
      Continuous.subtype_mk (show Continuous fun p => lam p • p from hlamc.smul continuous_id) hπm⟩
  have hπS (p : DiskSpace k) (hp : 1/2 ≤ ‖p‖) : ‖(π p).1‖ = 1 := by
    change ‖lam p • p‖ = 1
    have h0 : p ≠ 0 := fun h => by
      rw [h,norm_zero] at hp
      norm_num at hp
    rw [hlamS p hp]
    exact norm_smul_inv_norm (𝕜 := ℝ) h0
  obtain ⟨Ab,hAb,hxb⟩ := exists_matrix_of_mem_orthGerms (sphere_boundary_mem_orthGerms x)
  have hball (u : sphere (0 : DiskSpace k) 1) : u.1 ∈ closedBall (0 : DiskSpace k) 1 :=
    sphere_subset_closedBall u.2
  let bS : C(sphere (0 : DiskSpace k) 1,prismBoundary k) :=
    ⟨fun u => ⟨b ⟨u.1,hball u⟩,hbf _ (mem_sphere_zero_iff_norm.mp u.2)⟩,
      (b.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩
  let A₀ : C(sphere (0 : DiskSpace k) 1,SquareMatrix d) := Ab.comp bS
  have hA₀ (u) : Matrix.of (A₀ u) ∈ Matrix.orthogonalGroup (Fin d) ℝ := hAb _
  obtain ⟨g,hg,hdet⟩ := exists_smooth_orthogonal_approx A₀ hA₀
  let S : Set (DiskSpace k) := Set.ofPred fun p => 1/2 ≤ ‖p‖
  have hS0 (p : S) : p.1 ≠ 0 := fun h => by
    have h1 : 1/2 ≤ ‖p.1‖ := p.2
    rw [h,norm_zero] at h1
    norm_num at h1
  let n : C(S,sphere (0 : DiskSpace k) 1) :=
    ⟨fun p => ⟨‖p.1‖⁻¹ • p.1,mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) (hS0 p))⟩,
      ((((continuous_norm.comp continuous_subtype_val).inv₀ fun p =>
        norm_ne_zero_iff.mpr (hS0 p))).smul continuous_subtype_val).subtype_mk _⟩
  let β (p : DiskSpace k) : ℝ := max 0 (min 1 (4 * ‖p‖ - 2))
  have hβc : Continuous β := continuous_const.max
    (continuous_const.min ((continuous_const.mul continuous_norm).sub continuous_const))
  have hβI (p) : β p ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  let M (p : S) : SquareMatrix d := (1 - β p.1) • A₀ (n p) + β p.1 • g (n p).1
  have hMc : Continuous M :=
    ((continuous_const.sub (hβc.comp continuous_subtype_val)).smul
      (A₀.continuous.comp n.continuous)).add
      ((hβc.comp continuous_subtype_val).smul
        (hg.continuous.comp (continuous_subtype_val.comp n.continuous)))
  have hMd (p : S) : (Matrix.of (M p)).det ≠ 0 := hdet (n p) (β p.1) (hβI _)
  have hGSc : Continuous fun p : S => gramSchmidtMatrix (M p) :=
    continuous_iff_continuousAt.mpr fun p =>
      (contDiffAt_gramSchmidtMatrix (hMd p)).continuousAt.comp (f := M) (x := p) hMc.continuousAt
  let T (p : S) : SquareMatrix d :=
    Matrix.of.symm ((Matrix.of (A₀ (n p)))ᵀ * Matrix.of (gramSchmidtMatrix (M p)))
  have hTc : Continuous T :=
    ((A₀.continuous.comp n.continuous).matrix_transpose).matrix_mul hGSc
  have hT1 (p : S) (hp : ‖p.1‖ = 1/2) : T p = Matrix.of.symm 1 := by
    have h0 : β p.1 = 0 := by
      change max 0 (min 1 (4 * ‖p.1‖ - 2)) = 0
      rw [hp]
      norm_num
    have hM : M p = A₀ (n p) := by
      change (1 - β p.1) • A₀ (n p) + β p.1 • g (n p).1 = _
      rw [h0,sub_zero,one_smul,zero_smul,add_zero]
    change Matrix.of.symm (_ * _) = _
    rw [hM,gramSchmidtMatrix_of_mem (hA₀ _),
      (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp (hA₀ _)]
  have hTO (p : S) : Matrix.of (T p) ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    change (Matrix.of (A₀ (n p)))ᵀ * Matrix.of (gramSchmidtMatrix (M p)) ∈ _
    refine mul_mem ?_ (gramSchmidtMatrix_mem (hMd p))
    have h := Unitary.star_mem (hA₀ (n p))
    rwa [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] at h
  classical
  let E (p : DiskSpace k) : SquareMatrix d :=
    if h : 1/2 ≤ ‖p‖ then T ⟨p,h⟩ else Matrix.of.symm 1
  have hEc : Continuous E := by
    have h1 : ContinuousOn E S := by
      rw [continuousOn_iff_continuous_domRestrict]
      have e : S.domRestrict E = T := funext fun p => dite_eq_left p.2
      rw [e]
      exact hTc
    have h2 : ContinuousOn E {p | ‖p‖ ≤ 1/2} := by
      refine (continuousOn_const (c := Matrix.of.symm (1 : Matrix (Fin d) (Fin d) ℝ))).congr
        fun p hp => ?_
      by_cases h : 1/2 ≤ ‖p‖
      · change (if h : 1/2 ≤ ‖p‖ then T ⟨p,h⟩ else Matrix.of.symm 1) = _
        rw [dite_eq_left h]
        exact hT1 ⟨p,h⟩ (le_antisymm hp h)
      · exact dite_eq_right h
    have h := h1.union_of_isClosed h2 (isClosed_le continuous_const continuous_norm)
      (isClosed_le continuous_norm continuous_const)
    have hu : S ∪ {p | ‖p‖ ≤ 1/2} = univ :=
      eq_univ_of_forall fun p => (le_total (1/2) ‖p‖).imp id id
    rw [hu] at h
    exact continuousOn_univ.mp h
  have hEO (p) : Matrix.of (E p) ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    by_cases h : 1/2 ≤ ‖p‖
    · rw [show E p = T ⟨p,h⟩ from dite_eq_left h]
      exact hTO _
    · rw [show E p = Matrix.of.symm 1 from dite_eq_right h]
      exact one_mem _
  let eg := matrixGerm ⟨E,hEc⟩ hEO
  let X := FiberGerm.changeBase (b.comp π) x.val * eg
  let y (p : DiskSpace k) : DiskSpace k := ‖p‖⁻¹ • p
  let A (p : DiskSpace k) : SquareMatrix d := gramSchmidtMatrix (g (y p))
  have hAdet (p : DiskSpace k) (hp : p ≠ 0) : (Matrix.of (g (y p))).det ≠ 0 := by
    have h := hdet ⟨y p,mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hp)⟩ 1
      (right_mem_Icc.mpr zero_le_one)
    rwa [sub_self,zero_smul,zero_add,one_smul] at h
  have hne (p : DiskSpace k) (hp : 1/2 < ‖p‖) : p ≠ 0 := fun h => by
    rw [h,norm_zero] at hp
    norm_num at hp
  have hAs : ContDiffOn ℝ ∞ A {p | 1/2 < ‖p‖} := by
    intro p hp
    have hp0 := hne p hp
    have hy : ContDiffAt ℝ ∞ y p :=
      ((contDiffAt_norm ℝ hp0).inv (norm_ne_zero_iff.mpr hp0)).smul contDiffAt_id
    exact ((contDiffAt_gramSchmidtMatrix (hAdet p hp0)).comp p
      (hg.contDiffAt.comp p hy)).contDiffWithinAt
  have hAO (p : DiskSpace k) (hp : 1 ≤ ‖p‖) :
      Matrix.of (A p) ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
    gramSchmidtMatrix_mem (hAdet p (hne p (lt_of_lt_of_le one_half_lt_one hp)))
  let jS : C(S,DiskSpace k) := ⟨Subtype.val,continuous_subtype_val⟩
  have hX₀S : FiberGerm.changeBase jS (FiberGerm.changeBase (b.comp π) x.val) =
      matrixGerm (A₀.comp n) fun p => hA₀ _ := by
    let q : C(S,prismBoundary k) := bS.comp n
    have e : (b.comp π).comp jS =
        (⟨Subtype.val,continuous_subtype_val⟩ : C(prismBoundary k,SimplexWeight ⦋k⦌)).comp q := by
      refine ContinuousMap.ext fun p => ?_
      change b (π p.1) = b ⟨(n p).1,hball (n p)⟩
      refine congrArg b (Subtype.ext ?_)
      change lam p.1 • p.1 = ‖p.1‖⁻¹ • p.1
      rw [hlamS p.1 p.2]
    rw [changeBase_changeBase,e,←changeBase_changeBase,hxb,changeBase_matrixGerm]
    rfl
  let ι : C(exteriorDisk k,S) := ⟨fun p => ⟨p.1,(one_half_lt_one.le.trans p.2 : (1:ℝ)/2 ≤ ‖p.1‖)⟩,
    continuous_subtype_val.subtype_mk _⟩
  refine ⟨⟨X,A,hAO,hAs,?_⟩,FiberGerm.changeBase c eg,?_⟩
  · have e : (⟨Subtype.val,continuous_subtype_val⟩ : C(exteriorDisk k,DiskSpace k)) =
        jS.comp ι := rfl
    change FiberGerm.changeBase
      (⟨Subtype.val,continuous_subtype_val⟩ : C(exteriorDisk k,DiskSpace k)) X = _
    rw [e,←changeBase_changeBase]
    change FiberGerm.changeBase ι (FiberGerm.changeBase jS
      (FiberGerm.changeBase (b.comp π) x.val * eg)) = _
    have hE : FiberGerm.changeBase jS eg = matrixGerm ⟨T,hTc⟩ hTO := by
      change FiberGerm.changeBase jS (matrixGerm ⟨E,hEc⟩ hEO) = _
      rw [changeBase_matrixGerm]
      have h : (⟨E,hEc⟩ : C(DiskSpace k,SquareMatrix d)).comp jS = ⟨T,hTc⟩ :=
        ContinuousMap.ext fun p => dite_eq_left p.2
      congr
    have hG : ∀ p : S, Matrix.of (gramSchmidtMatrix (M p)) ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
      fun p => gramSchmidtMatrix_mem (hMd p)
    rw [map_mul,hX₀S,hE,matrixGerm_mul (A₀.comp n) ⟨T,hTc⟩
      ⟨fun p => gramSchmidtMatrix (M p),hGSc⟩ _ hTO hG (fun p => by
        change Matrix.of (A₀ (n p)) * ((Matrix.of (A₀ (n p)))ᵀ *
          Matrix.of (gramSchmidtMatrix (M p))) = _
        rw [←Matrix.mul_assoc,(Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp (hA₀ _),
          Matrix.one_mul]
        rfl),changeBase_matrixGerm]
    have h : (⟨fun p => gramSchmidtMatrix (M p),hGSc⟩ : C(S,SquareMatrix d)).comp ι =
        ⟨fun p : exteriorDisk k => A p.1,hAs.continuousOn.comp_continuous continuous_subtype_val
          fun p => show 1/2 < ‖p.1‖ from lt_of_lt_of_le one_half_lt_one p.2⟩ := by
      refine ContinuousMap.ext fun p => ?_
      have hp : 1 ≤ ‖p.1‖ := p.2
      have h1 : β p.1 = 1 := by
        change max 0 (min 1 (4 * ‖p.1‖ - 2)) = 1
        rw [min_eq_left (by linarith),max_eq_right zero_le_one]
      change gramSchmidtMatrix ((1 - β p.1) • A₀ (n (ι p)) + β p.1 • g (n (ι p)).1) =
        gramSchmidtMatrix (g (y p.1))
      rw [h1,sub_self,zero_smul,zero_add,one_smul]
      rfl
    congr
  have hbface (p : SimplexWeight ⦋k⦌) (hp : p ∈ prismBoundary k) :
      ‖c p‖ = 1 := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    exact hcf p i hi
  have hκm (s : I) (p : SimplexWeight ⦋k⦌) :
      ((1 - (s:ℝ)) + s * lam (c p)) • c p ∈ closedBall (0 : DiskSpace k) 1 := by
    have h1 := hlam1 (c p) (hc1 _)
    have h0 : 0 ≤ (1 - (s:ℝ)) + s * lam (c p) :=
      add_nonneg (sub_nonneg.mpr s.2.2) (mul_nonneg s.2.1 (hlam0 _))
    have h2 : (1 - (s:ℝ)) + s * lam (c p) ≤ lam (c p) := by
      have h3 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr s.2.2)
      nlinarith
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg h0]
    exact (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans (hlamn _)
  let κ : C(I × SimplexWeight ⦋k⦌,SimplexWeight ⦋k⦌) :=
    b.comp ⟨fun z => ⟨((1 - (z.1:ℝ)) + z.1 * lam (c z.2)) • c z.2,hκm z.1 z.2⟩,
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
        ((continuous_subtype_val.comp continuous_fst).mul
          (hlamc.comp (c.continuous.comp continuous_snd)))).smul
        (c.continuous.comp continuous_snd)).subtype_mk _⟩
  have hκv (s : I) (p : SimplexWeight ⦋k⦌) (h : ((1 - (s:ℝ)) + s * lam (c p)) • c p = c p) :
      κ (s,p) = p := by
    have e : (⟨_,hκm s p⟩ : closedBall (0 : DiskSpace k) 1) =
        ⟨c p,mem_closedBall_zero_iff.mpr (hc1 p)⟩ := Subtype.ext h
    exact (congrArg b e).trans (hbc p (hc1 p))
  have hκf (s : I) (p : SimplexWeight ⦋k⦌) (hp : p ∈ prismBoundary k) : κ (s,p) = p := by
    have h1 := hbface p hp
    have hl : lam (c p) = 1 := by
      rw [hlamS _ (by rw [h1]; norm_num),h1,inv_one]
    refine hκv s p ?_
    rw [hl,mul_one,sub_add_cancel,one_smul]
  have hκ0 (p : SimplexWeight ⦋k⦌) : κ (0,p) = p := by
    refine hκv 0 p ?_
    change ((1 - (0:ℝ)) + 0 * lam (c p)) • c p = c p
    rw [sub_zero,zero_mul,add_zero,one_smul]
  have hκ1 (p : SimplexWeight ⦋k⦌) : κ (1,p) = b (π (c p)) := by
    have e : (⟨_,hκm 1 p⟩ : closedBall (0 : DiskSpace k) 1) = π (c p) := by
      apply Subtype.ext
      change ((1 - (1:ℝ)) + 1 * lam (c p)) • c p = lam (c p) • c p
      rw [sub_self,zero_add,one_mul]
    exact congrArg b e
  let x' : TopModOSphere d k := ⟨FiberGerm.changeBase ((b.comp π).comp c) x.val,fun m f hm => by
    have e : ((b.comp π).comp c).comp (simplexWeightsMap f) = simplexWeightsMap f := by
      refine ContinuousMap.ext fun t => ?_
      have h := hκf 1 _ (range_face_subset_boundary f hm t)
      rw [hκ1] at h
      exact h
    change FiberGerm.changeBase (simplexWeightsMap f)
      (FiberGerm.changeBase ((b.comp π).comp c) x.val) ∈ _
    rw [changeBase_changeBase,e]
    exact x.2 m f hm⟩
  refine ⟨x',changeBase_mem_orthGerms c (matrixGerm_mem _ _),?_,?_⟩
  · refine topModOHomotopic_of_family x x' (FiberGerm.changeBase κ x.val) 1 1 (one_mem _)
      (one_mem _) ?_ ?_ fun i => ?_
    · rw [changeBase_changeBase,mul_one]
      have e : κ.comp ⟨fun p => (0,p),continuous_const.prodMk continuous_id⟩ =
          ContinuousMap.id _ := ContinuousMap.ext hκ0
      rw [e,FiberGerm.changeBase_id]
      rfl
    · rw [changeBase_changeBase,mul_one]
      have e : κ.comp ⟨fun p => (1,p),continuous_const.prodMk continuous_id⟩ =
          (b.comp π).comp c := ContinuousMap.ext hκ1
      rw [e]
    · rw [changeBase_changeBase]
      let q : C(I × faceSet k i,faceSet k i) := ContinuousMap.snd
      have e : κ.comp ⟨fun z => (z.1,z.2.1),
            continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩ =
          (⟨Subtype.val,continuous_subtype_val⟩ : C(faceSet k i,SimplexWeight ⦋k⦌)).comp q :=
        ContinuousMap.ext fun z => hκf z.1 _ (mem_iUnion.mpr ⟨i,z.2.2⟩)
      rw [e,←changeBase_changeBase]
      exact changeBase_mem_orthGerms q (sphere_face_mem_orthGerms x i)
  · change FiberGerm.changeBase c (FiberGerm.changeBase (b.comp π) x.val * eg) = _
    rw [map_mul,changeBase_changeBase]

theorem topModOHomotopyGroup_eq_of_normalForm {k d : ℕ} (c : C(SimplexWeight ⦋k⦌,DiskSpace k))
    (hc : ∀ p i, p ∈ faceSet k i → ‖c p‖ = 1) (x y : TopModOSphere d k)
    (N N' : GermNormalForm k d) (hx : N.Represents c x) (hy : N'.Represents c y)
    (H : FiberGerm (I × DiskSpace k) (Fin d → ℝ)) (a b : FiberGerm (DiskSpace k) (Fin d → ℝ))
    (ha : a ∈ orthGerms _ d) (hb : b ∈ orthGerms _ d)
    (h0 : FiberGerm.changeBase (⟨fun p => (0,p),continuous_const.prodMk continuous_id⟩ :
      C(DiskSpace k,I × DiskSpace k)) H = N.germ * a)
    (h1 : FiberGerm.changeBase (⟨fun p => (1,p),continuous_const.prodMk continuous_id⟩ :
      C(DiskSpace k,I × DiskSpace k)) H = N'.germ * b)
    (hrel : FiberGerm.changeBase (⟨fun z => (z.1,z.2.1),
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩ :
      C(I × exteriorDisk k,I × DiskSpace k)) H ∈ orthGerms (I × exteriorDisk k) d) :
    (Quot.mk (TopModORel k) ⟨d,x⟩ : TopModOHomotopyGroup k) = Quot.mk (TopModORel k) ⟨d,y⟩ := by
  obtain ⟨ax,x',hax,hxx,ex⟩ := hx
  obtain ⟨ay,y',hay,hyy,ey⟩ := hy
  let ic : C(I × SimplexWeight ⦋k⦌,I × DiskSpace k) :=
    ⟨fun z => (z.1,c z.2),continuous_fst.prodMk (c.continuous.comp continuous_snd)⟩
  have hxy : TopModOHomotopic x' y' := by
    refine topModOHomotopic_of_family x' y' (FiberGerm.changeBase ic H)
      (ax * FiberGerm.changeBase c a) (ay * FiberGerm.changeBase c b)
      (mul_mem hax (changeBase_mem_orthGerms c ha)) (mul_mem hay (changeBase_mem_orthGerms c hb))
      ?_ ?_ fun i => ?_
    · rw [changeBase_changeBase]
      have e : ic.comp ⟨fun p => (0,p),continuous_const.prodMk continuous_id⟩ =
          (⟨fun p => (0,p),continuous_const.prodMk continuous_id⟩ :
            C(DiskSpace k,I × DiskSpace k)).comp c := rfl
      rw [e,←changeBase_changeBase,h0,map_mul,ex,mul_assoc]
    · rw [changeBase_changeBase]
      have e : ic.comp ⟨fun p => (1,p),continuous_const.prodMk continuous_id⟩ =
          (⟨fun p => (1,p),continuous_const.prodMk continuous_id⟩ :
            C(DiskSpace k,I × DiskSpace k)).comp c := rfl
      rw [e,←changeBase_changeBase,h1,map_mul,ey,mul_assoc]
    · rw [changeBase_changeBase]
      let q : C(I × faceSet k i,I × exteriorDisk k) :=
        ⟨fun z => (z.1,⟨c z.2.1,(hc _ _ z.2.2).ge⟩),
          continuous_fst.prodMk
            ((c.continuous.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)⟩
      have e : ic.comp ⟨fun z => (z.1,z.2.1),
            continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩ =
          (⟨fun z => (z.1,z.2.1),
            continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩ :
            C(I × exteriorDisk k,I × DiskSpace k)).comp q := rfl
      rw [e,←changeBase_changeBase]
      exact changeBase_mem_orthGerms q hrel
  have rel {u v : TopModOSphere d k} (h : TopModOHomotopic u v) :
      (Quot.mk (TopModORel k) ⟨d,u⟩ : TopModOHomotopyGroup k) = Quot.mk (TopModORel k) ⟨d,v⟩ :=
    Quot.sound (Or.inl ⟨rfl,h⟩)
  exact (rel hxx).trans ((rel hxy).trans (rel hyy).symm)

end Novikov.StableSmoothing
