module

public import Novikov.ThomSpace
public import Novikov.PairDeformation
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.Subpath
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

@[expose] public section

noncomputable section

open Set Function Matrix Module Metric
open OAI.Topology.SingularHomology OAI.Topology.HomotopyGroup
open scoped unitInterval

namespace Novikov

def simplexRetraction (n : ℕ) (x : Fin n → ℝ) : Fin (n+1) → ℝ :=
  fun j => (Fin.cons (max 0 (1 - ∑ i, max (x i) 0)) fun i => max (x i) 0 : Fin (n+1) → ℝ) j /
    (max 0 (1 - ∑ i, max (x i) 0) + ∑ i, max (x i) 0)

theorem simplexRetraction_total (n : ℕ) (x : Fin n → ℝ) :
    1 ≤ max 0 (1 - ∑ i, max (x i) 0) + ∑ i, max (x i) 0 := by
  have h := le_max_right (0:ℝ) (1 - ∑ i, max (x i) 0)
  linarith

def simplexRetract (n : ℕ) : C(Fin n → ℝ, Simplex n) where
  toFun x := ⟨simplexRetraction n x,fun j => by
      refine div_nonneg ?_ (zero_le_one.trans (simplexRetraction_total n x))
      cases j using Fin.cases with
      | zero => exact le_max_left _ _
      | succ i => exact le_max_right _ _,
    by
      unfold simplexRetraction
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul,Fin.sum_cons]
      exact mul_inv_cancel₀ (ne_of_gt (lt_of_lt_of_le zero_lt_one (simplexRetraction_total n x)))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    have h (i : Fin n) : Continuous fun x : Fin n → ℝ => max (x i) 0 :=
      (continuous_apply i).max continuous_const
    have hs : Continuous fun x : Fin n → ℝ => ∑ i, max (x i) 0 := continuous_finsetSum _ fun i _ => h i
    have h0 : Continuous fun x : Fin n → ℝ => max 0 (1 - ∑ i, max (x i) 0) :=
      continuous_const.max (continuous_const.sub hs)
    refine Continuous.div ?_ (h0.add hs)
      (fun x => ne_of_gt (lt_of_lt_of_le zero_lt_one (simplexRetraction_total n x)))
    cases j using Fin.cases with
    | zero => exact h0
    | succ i => exact h i

theorem simplexRetract_tail (n : ℕ) (s : Simplex n) :
    simplexRetract n (fun i => s i.succ) = s := by
  refine DFunLike.ext _ _ fun j => ?_
  have h0 (i : Fin n) : max (s i.succ) 0 = s i.succ :=
    max_eq_left (OAI.Analysis.FunctionSimplex.stdSimplex.zero_le s _)
  have hs : ∑ i : Fin n, s i.succ = 1 - s 0 := by
    rw [← OAI.Analysis.FunctionSimplex.stdSimplex.sum_eq_one s,Fin.sum_univ_succ]
    ring
  change simplexRetraction n (fun i => s i.succ) j = s j
  unfold simplexRetraction
  simp only [h0,hs,sub_sub_cancel,max_eq_right (OAI.Analysis.FunctionSimplex.stdSimplex.zero_le s 0)]
  rw [add_sub_cancel,div_one]
  cases j using Fin.cases with
  | zero => rfl
  | succ i => rfl

theorem exists_nonvanishing {n k : ℕ} (hn : n < k) (c : C(Simplex n, EuclideanSpace ℝ (Fin k)))
    (hc : ∀ s ∈ SimplexBoundary.boundary n, c s ≠ 0) :
    ∃ c' : C(Simplex n, EuclideanSpace ℝ (Fin k)),
      (∀ s ∈ SimplexBoundary.boundary n, c' s = c s) ∧ ∀ s, c' s ≠ 0 := by
  obtain ⟨ε,hε,hb⟩ : ∃ ε > (0:ℝ), ∀ s ∈ SimplexBoundary.boundary n, 4*ε ≤ ‖c s‖ := by
    have hcl : IsClosed (SimplexBoundary.boundary n) := by
      have h : SimplexBoundary.boundary n = ⋃ i : Fin (n+1), {s : Simplex n | s i = 0} := by
        ext s
        simp [SimplexBoundary.boundary]
      rw [h]
      exact isClosed_iUnion_of_finite fun i =>
        isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const
    rcases (SimplexBoundary.boundary n).eq_empty_or_nonempty with h | h
    · exact ⟨1,one_pos,fun s hs => by simp [h] at hs⟩
    obtain ⟨s,hs,hm⟩ := hcl.isCompact.exists_isMinOn h (c.continuous.norm.continuousOn)
    refine ⟨‖c s‖/4,by have := norm_pos_iff.mpr (hc s hs); positivity,fun t ht => ?_⟩
    have := hm ht
    simp only [mem_ofPred_eq] at this
    linarith
  obtain ⟨g,hg,hga,-⟩ := (c.continuous.comp (simplexRetract n).continuous).exists_contDiff_approx 1
    (ε := fun _ => ε) continuous_const (fun _ => hε)
  have hd : Dense (range g)ᶜ :=
    Differentiable.dense_compl_range_of_finrank_lt_finrank (hg.differentiable one_ne_zero)
      (by rw [finrank_fin_fun,finrank_euclideanSpace_fin]; exact hn)
  obtain ⟨p,hp,hp'⟩ := hd.exists_mem_open isOpen_ball
    (show (ball (0 : EuclideanSpace ℝ (Fin k)) ε).Nonempty from ⟨0,mem_ball_self hε⟩)
  rw [mem_ball_zero_iff] at hp'
  have htail : Continuous fun s : Simplex n => fun i : Fin n => s i.succ :=
    continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val
  let G : C(Simplex n, EuclideanSpace ℝ (Fin k)) :=
    ⟨fun s => g (fun i => s i.succ) - p,(hg.continuous.comp htail).sub continuous_const⟩
  have hG (s : Simplex n) : ‖G s - c s‖ < 2*ε := by
    have h := hga (fun i => s i.succ)
    rw [dist_eq_norm,Function.comp_apply,simplexRetract_tail] at h
    calc ‖g (fun i => s i.succ) - p - c s‖ = ‖(g (fun i => s i.succ) - c s) - p‖ := by
          congr 1
          abel
      _ ≤ ‖g (fun i => s i.succ) - c s‖ + ‖p‖ := norm_sub_le _ _
      _ < 2*ε := by linarith
  have hG0 (s : Simplex n) : G s ≠ 0 := fun h =>
    hp (show p ∈ range g from ⟨_,sub_eq_zero.mp h⟩)
  let β : C(Simplex n, ℝ) := ⟨fun s => min 1 (max 0 ((‖c s‖ - 2*ε)/ε)),
    continuous_const.min (continuous_const.max
      ((c.continuous.norm.sub continuous_const).div_const ε))⟩
  refine ⟨⟨fun s => c s + (1 - β s) • (G s - c s),
    c.continuous.add ((continuous_const.sub β.continuous).smul (G.continuous.sub c.continuous))⟩,
    fun s hs => ?_,fun s => ?_⟩
  · have h : β s = 1 := by
      refine min_eq_left (le_trans ?_ (le_max_right _ _))
      rw [le_div_iff₀ hε]
      linarith [hb s hs]
    change c s + (1 - β s) • (G s - c s) = c s
    rw [h,sub_self,zero_smul,add_zero]
  · change c s + (1 - β s) • (G s - c s) ≠ 0
    have h0 : 0 ≤ β s := le_min zero_le_one (le_max_left _ _)
    have h1 : β s ≤ 1 := min_le_left _ _
    rcases h0.eq_or_lt with h | h
    · rw [← h,sub_zero,one_smul,add_sub_cancel]
      exact hG0 s
    have hlarge : 2*ε < ‖c s‖ := by
      by_contra hle
      have : max 0 ((‖c s‖ - 2*ε)/ε) = 0 :=
        max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.mp hle]) hε.le)
      change 0 < min 1 (max 0 ((‖c s‖ - 2*ε)/ε)) at h
      rw [this,min_eq_right zero_le_one] at h
      exact lt_irrefl _ h
    intro hz
    have e : c s = -((1 - β s) • (G s - c s)) := eq_neg_of_add_eq_zero_left hz
    have hle : ‖c s‖ ≤ ‖G s - c s‖ := by
      conv_lhs => rw [e]
      rw [norm_neg,norm_smul,Real.norm_of_nonneg (by linarith)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    linarith [hG s]

def radialSimplexSegment {n : ℕ} (s₀ : Simplex n) : C(I × Simplex n, Simplex n) where
  toFun p := ⟨(1-(p.1:ℝ)) • (s₀ : Fin (n+1) → ℝ) + (p.1:ℝ) • (p.2 : Fin (n+1) → ℝ),
    OAI.Analysis.FunctionSimplex.convex_stdSimplex ℝ _ s₀.2 p.2.2 (sub_nonneg.mpr p.1.2.2) p.1.2.1
      (sub_add_cancel _ _)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      continuous_const).add ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp continuous_snd))

theorem radialSimplexSegment_zero {n : ℕ} (s₀ s : Simplex n) : radialSimplexSegment s₀ (0,s) = s₀ :=
  Subtype.ext (by
    change (1-(0:ℝ)) • (s₀ : Fin (n+1) → ℝ) + (0:ℝ) • (s : Fin (n+1) → ℝ) = s₀
    rw [sub_zero,one_smul,zero_smul,add_zero])

theorem radialSimplexSegment_one {n : ℕ} (s₀ s : Simplex n) : radialSimplexSegment s₀ (1,s) = s :=
  Subtype.ext (by
    change (1-(1:ℝ)) • (s₀ : Fin (n+1) → ℝ) + (1:ℝ) • (s : Fin (n+1) → ℝ) = s
    rw [sub_self,zero_smul,one_smul,zero_add])

theorem isUnit_adjoint_comp_self {q k : ℕ}
    (M : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin q)) (hi : Injective M) :
    IsUnit ((ContinuousLinearMap.adjoint M).comp M) := by
  have hinj : Injective ((ContinuousLinearMap.adjoint M).comp M) := by
    refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
    have h : inner ℝ (M a) (M a) = (0:ℝ) := by
      rw [← ContinuousLinearMap.adjoint_inner_right]
      change inner ℝ a (((ContinuousLinearMap.adjoint M).comp M) a) = (0:ℝ)
      rw [ha,inner_zero_right]
    exact hi ((inner_self_eq_zero.mp h).trans (map_zero _).symm)
  let E := LinearEquiv.ofInjectiveEndo ((ContinuousLinearMap.adjoint M).comp M).toLinearMap hinj
  exact (ContinuousLinearEquiv.unitsEquiv ℝ _).symm E.toContinuousLinearEquiv |>.isUnit

theorem continuous_inverse_gram {X : Type*} [TopologicalSpace X] {q k : ℕ}
    {M : X → EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin q)} (hM : Continuous M)
    (hi : ∀ x, Injective (M x)) :
    Continuous fun x => Ring.inverse ((ContinuousLinearMap.adjoint (M x)).comp (M x)) := by
  have hT : Continuous fun x => (ContinuousLinearMap.adjoint (M x)).comp (M x) :=
    (ContinuousLinearMap.adjoint.continuous.comp hM).clm_comp hM
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨u,hu⟩ := isUnit_adjoint_comp_self (M x) (hi x)
  exact ContinuousAt.comp (g := Ring.inverse)
    (f := fun x => (ContinuousLinearMap.adjoint (M x)).comp (M x))
    (hu ▸ NormedRing.inverse_continuousAt u) hT.continuousAt

theorem exists_coordinates {n k q : ℕ}
    (P : C(Simplex n, EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q)))
    (v : C(Simplex n, EuclideanSpace ℝ (Fin q))) (hP : ∀ s, P s * P s = P s)
    (hr : ∀ s, finrank ℝ (LinearMap.range (P s).toLinearMap) = k) (hv : ∀ s, P s (v s) = v s) :
    ∃ (M : C(Simplex n, EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin q)))
      (c : C(Simplex n, EuclideanSpace ℝ (Fin k))),
      (∀ s, Injective (M s)) ∧ (∀ s a, P s (M s a) = M s a) ∧ ∀ s, M s (c s) = v s := by
  have hPP (s : Simplex n) (w : EuclideanSpace ℝ (Fin q)) : P s (P s w) = P s w :=
    DFunLike.congr_fun (hP s) w
  let s₀ : Simplex n := vertex 0
  let F : C(I × Simplex n, EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q)) :=
    P.comp (radialSimplexSegment s₀)
  obtain ⟨δ,hδ,hF⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous F.continuous) 1 one_pos
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt hδ
  let τ (j : ℕ) : I := projIcc 0 1 zero_le_one ((j:ℝ)/(N+1))
  have hτ0 : τ 0 = 0 := by
    change projIcc (0:ℝ) 1 zero_le_one (((0:ℕ):ℝ)/(N+1)) = 0
    rw [Nat.cast_zero,zero_div,projIcc_left]
    rfl
  have hτ1 : τ (N+1) = 1 := by
    change projIcc (0:ℝ) 1 zero_le_one (((N+1:ℕ):ℝ)/(N+1)) = 1
    rw [Nat.cast_succ,div_self (by positivity),projIcc_right]
    rfl
  have hstep (j : ℕ) (s : Simplex n) : ‖F (τ j,s) - F (τ (j+1),s)‖ < 1 := by
    rw [← dist_eq_norm]
    refine hF ?_
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
    refine lt_of_le_of_lt ((LipschitzWith.projIcc zero_le_one).dist_le_mul _ _) ?_
    rw [NNReal.coe_one,one_mul,Real.dist_eq,← sub_div,Nat.cast_succ,
      show (j:ℝ) - (j+1) = -1 by ring,neg_div,abs_neg,abs_of_pos (by positivity)]
    exact hN
  have hrank : finrank ℝ (EuclideanSpace ℝ (Fin k)) =
      finrank ℝ (LinearMap.range (P s₀).toLinearMap) := by
    rw [finrank_euclideanSpace_fin,hr]
  let e := LinearEquiv.ofFinrankEq _ _ hrank
  let M₀ : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
    ((LinearMap.range (P s₀).toLinearMap).subtype ∘ₗ e.toLinearMap).toContinuousLinearMap
  have hM₀ (a : EuclideanSpace ℝ (Fin k)) : M₀ a = (e a).1 := rfl
  have build (j : ℕ) : ∃ M : C(Simplex n, EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin q)),
      (∀ s, Injective (M s)) ∧ ∀ s a, F (τ j,s) (M s a) = M s a := by
    induction j with
    | zero =>
      refine ⟨.const _ M₀,fun s a b h => ?_,fun s a => ?_⟩
      · exact e.injective (Subtype.ext h)
      · have h : F (τ 0,s) = P s₀ := by
          rw [hτ0]
          exact congrArg P (radialSimplexSegment_zero s₀ s)
        obtain ⟨w,hw⟩ := (e a).2
        change F (τ 0,s) (M₀ a) = M₀ a
        rw [h,hM₀,← hw]
        exact hPP s₀ w
    | succ j ih =>
      obtain ⟨M,hi,hm⟩ := ih
      let Q : C(Simplex n, EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q)) :=
        F.comp (ContinuousMap.prodMk (.const _ (τ (j+1))) (.id _))
      refine ⟨⟨fun s => (Q s).comp (M s),Q.continuous.clm_comp M.continuous⟩,fun s => ?_,
        fun s a => hPP _ _⟩
      change Injective ((Q s).comp (M s))
      refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
      have h0 : M s a = 0 := by
        by_contra h
        have h1 : ‖M s a‖ = ‖(F (τ j,s) - F (τ (j+1),s)) (M s a)‖ := by
          rw [_root_.sub_apply,hm,show F (τ (j+1),s) (M s a) = 0 from ha,sub_zero]
        have h2 := (F (τ j,s) - F (τ (j+1),s)).le_opNorm (M s a)
        rw [← h1] at h2
        have h3 := mul_lt_mul_of_pos_right (hstep j s) (norm_pos_iff.mpr h)
        rw [one_mul] at h3
        exact lt_irrefl _ (lt_of_le_of_lt h2 h3)
      exact hi s (h0.trans (map_zero _).symm)
  obtain ⟨M,hi,hm⟩ := build (N+1)
  have hmP (s : Simplex n) (a : EuclideanSpace ℝ (Fin k)) : P s (M s a) = M s a := by
    have h : F (τ (N+1),s) = P s := by
      rw [hτ1]
      exact congrArg P (radialSimplexSegment_one s₀ s)
    rw [← h]
    exact hm s a
  have hrange (s : Simplex n) : ∃ a, M s a = v s := by
    have hle : LinearMap.range (M s).toLinearMap ≤ LinearMap.range (P s).toLinearMap := by
      rintro _ ⟨a,rfl⟩
      exact ⟨M s a,hmP s a⟩
    have he : LinearMap.range (M s).toLinearMap = LinearMap.range (P s).toLinearMap :=
      Submodule.eq_of_le_of_finrank_eq hle (by
        rw [LinearMap.finrank_range_of_inj (f := (M s).toLinearMap) (hi s),
          finrank_euclideanSpace_fin,hr])
    have h : v s ∈ LinearMap.range (P s).toLinearMap := ⟨v s,hv s⟩
    rw [← he] at h
    exact h
  let T (s : Simplex n) : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    (ContinuousLinearMap.adjoint (M s)).comp (M s)
  have hu (s : Simplex n) : IsUnit (T s) := isUnit_adjoint_comp_self (M s) (hi s)
  have hinv : Continuous fun s => Ring.inverse (T s) := continuous_inverse_gram M.continuous hi
  refine ⟨M,⟨fun s => Ring.inverse (T s) (ContinuousLinearMap.adjoint (M s) (v s)),
    hinv.clm_apply ((ContinuousLinearMap.adjoint.continuous.comp M.continuous).clm_apply
      v.continuous)⟩,hi,hmP,fun s => ?_⟩
  obtain ⟨a,ha⟩ := hrange s
  have h : Ring.inverse (T s) (ContinuousLinearMap.adjoint (M s) (v s)) = a := by
    rw [← ha]
    exact DFunLike.congr_fun (Ring.inverse_mul_cancel (T s) (hu s)) a
  change M s (Ring.inverse (T s) (ContinuousLinearMap.adjoint (M s) (v s))) = v s
  rw [h,ha]

theorem boundary_square {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] {n : ℕ}
    (x : Chains R X (n+2)) : Chains.boundary R n (Chains.boundary R (n+1) x) = 0 :=
  (singularComplex R X).d_sq n x

namespace ThomSpace

variable {q k : ℕ} {Y : Type} [TopologicalSpace Y]

abbrev OpenFrame (q k : ℕ) (Y : Type) := {p : ThomFrame q k × Y // ‖p.1.1.2‖ < 1}

abbrev OpenPart (q k : ℕ) (Y : Type) := {t : ThomSpace q k Y // height t < 1}

def openMk (p : OpenFrame q k Y) : OpenPart q k Y := ⟨mk (.inl p.1),p.2⟩

omit [TopologicalSpace Y] in
theorem not_isBase_open (p : OpenFrame q k Y) : ¬ ThomRep.IsBase (.inl p.1 : ThomRep q k Y) :=
  fun h => lt_irrefl (1:ℝ) (lt_of_eq_of_lt (Eq.symm h) p.2)

omit [TopologicalSpace Y] in
theorem openMk_surjective : Surjective (openMk : OpenFrame q k Y → OpenPart q k Y) := by
  rintro ⟨t,ht⟩
  obtain ⟨a,rfl⟩ := Quotient.exists_rep t
  rcases a with p | u
  · exact ⟨⟨p,ht⟩,rfl⟩
  · exact (lt_irrefl (1:ℝ) ht).elim

theorem transpose_mul_of_orthogonal {g : Matrix (Fin k) (Fin k) ℝ}
    (hg : g ∈ specialOrthogonalGroup (Fin k) ℝ) : g.transpose * g = 1 ∧ g * g.transpose = 1 :=
  ⟨(mem_orthogonalGroup_iff' (Fin k) ℝ).mp (mem_specialOrthogonalGroup_iff.mp hg).1,
    (mem_orthogonalGroup_iff (Fin k) ℝ).mp (mem_specialOrthogonalGroup_iff.mp hg).1⟩

theorem norm_frameMap_transpose {g : Matrix (Fin k) (Fin k) ℝ}
    (hg : g ∈ specialOrthogonalGroup (Fin k) ℝ) (c : EuclideanSpace ℝ (Fin k)) :
    ‖frameMap g.transpose c‖ = ‖c‖ :=
  norm_frameMap (by rw [transpose_transpose]; exact (transpose_mul_of_orthogonal hg).2) c

def rotate (g : specialOrthogonalGroup (Fin k) ℝ) (p : OpenFrame q k Y) : OpenFrame q k Y :=
  ⟨(⟨(p.1.1.1.1 * g.1,frameMap g.1.transpose p.1.1.1.2),by
      refine ⟨?_,(norm_frameMap_transpose g.2 _).trans_le p.1.1.2.2⟩
      rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc p.1.1.1.1.transpose,p.1.1.2.1,
        Matrix.one_mul]
      exact (transpose_mul_of_orthogonal g.2).1⟩,p.1.2),
    (norm_frameMap_transpose g.2 _).trans_lt p.2⟩

theorem continuous_rotate (g : specialOrthogonalGroup (Fin k) ℝ) :
    Continuous (rotate g : OpenFrame q k Y → OpenFrame q k Y) := by
  refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _)
    (continuous_snd.comp continuous_subtype_val)) _
  · exact ((continuous_fst.comp (continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val))).matrix_mul continuous_const)
  · exact (frameMap g.1.transpose).continuous.comp (continuous_snd.comp
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)))

omit [TopologicalSpace Y] in
theorem openMk_rotate (g : specialOrthogonalGroup (Fin k) ℝ) (p : OpenFrame q k Y) :
    openMk (rotate g p) = openMk p := by
  refine Subtype.ext (Quotient.sound (Or.inr (ThomRep.SameFrame.symm ?_)))
  refine ⟨⟨g.1,g.2,rfl⟩,?_,rfl⟩
  change frameMap (p.1.1.1.1 * g.1) (frameMap g.1.transpose p.1.1.1.2) =
    frameMap p.1.1.1.1 p.1.1.1.2
  rw [frameMap_mul,ContinuousLinearMap.comp_apply,← ContinuousLinearMap.comp_apply (frameMap g.1),
    ← frameMap_mul,(transpose_mul_of_orthogonal g.2).2,frameMap_one]
  rfl

omit [TopologicalSpace Y] in
theorem exists_rotate {p p' : OpenFrame q k Y} (h : openMk p = openMk p') :
    ∃ g, p' = rotate g p := by
  have h' : (.inl p.1 : ThomRep q k Y) ≈ .inl p'.1 := Quotient.exact (congrArg Subtype.val h)
  rcases h' with h' | ⟨⟨g,hg,hA⟩,hv,hy⟩
  · exact (not_isBase_open p h'.1).elim
  refine ⟨⟨g,hg⟩,Subtype.ext (Prod.ext (Subtype.ext (Prod.ext hA ?_)) hy)⟩
  change p'.1.1.1.2 = frameMap g.transpose p.1.1.1.2
  rw [hA,frameMap_mul,ContinuousLinearMap.comp_apply] at hv
  have hi : Injective (frameMap p.1.1.1.1) := fun c d hcd => by
    have h₀ : ‖frameMap p.1.1.1.1 (c - d)‖ = 0 := by rw [map_sub,hcd,sub_self,norm_zero]
    rw [norm_frameMap p.1.1.2.1,norm_eq_zero,sub_eq_zero] at h₀
    exact h₀
  have e := congrArg (frameMap g.transpose) (hi hv)
  rwa [← ContinuousLinearMap.comp_apply,← frameMap_mul,(transpose_mul_of_orthogonal hg).1,
    frameMap_one] at e

theorem continuous_openMk : Continuous (openMk : OpenFrame q k Y → OpenPart q k Y) :=
  Continuous.subtype_mk (continuous_quot_mk.comp (continuous_inl.comp continuous_subtype_val)) _

theorem isOpenQuotientMap_openMk :
    IsOpenQuotientMap (openMk : OpenFrame q k Y → OpenPart q k Y) := by
  refine ⟨openMk_surjective,continuous_openMk,fun O hO => ?_⟩
  have hq : Topology.IsQuotientMap (mk : ThomRep q k Y → ThomSpace q k Y) := isQuotientMap_quot_mk
  have h : IsOpen (Subtype.val '' (openMk '' O) : Set (ThomSpace q k Y)) := by
    refine hq.isOpen_preimage.mp ?_
    have e : mk ⁻¹' (Subtype.val '' (openMk '' O) : Set (ThomSpace q k Y)) =
        (fun p : OpenFrame q k Y => (.inl p.1 : ThomRep q k Y)) ''
          ⋃ g : specialOrthogonalGroup (Fin k) ℝ, rotate g ⁻¹' O := by
      ext a
      constructor
      · rintro ⟨_,⟨p,hp,rfl⟩,he⟩
        have hh : height (mk a) < 1 := he ▸ p.2
        rcases a with a | u
        · let a' : OpenFrame q k Y := ⟨a,hh⟩
          have ha : openMk a' = openMk p := Subtype.ext he.symm
          obtain ⟨g,hg⟩ := exists_rotate ha
          exact ⟨a',mem_iUnion.mpr ⟨g,show rotate g a' ∈ O from hg ▸ hp⟩,rfl⟩
        · exact (lt_irrefl (1:ℝ) hh).elim
      · rintro ⟨p,hp,rfl⟩
        obtain ⟨g,hg⟩ := mem_iUnion.mp hp
        exact ⟨_,⟨_,hg,rfl⟩,congrArg Subtype.val (openMk_rotate g p)⟩
    rw [e]
    have hi : Topology.IsOpenEmbedding
        (fun p : OpenFrame q k Y => (.inl p.1 : ThomRep q k Y)) :=
      Topology.IsOpenEmbedding.inl.comp (IsOpen.isOpenEmbedding_subtypeVal
        (isOpen_lt ((continuous_snd.comp continuous_subtype_val).comp continuous_fst).norm
          continuous_const))
    exact hi.isOpenMap _ (isOpen_iUnion fun g => hO.preimage (continuous_rotate g))
  have e : openMk '' O = Subtype.val ⁻¹' (Subtype.val '' (openMk '' O) : Set (ThomSpace q k Y)) :=
    (preimage_image_eq _ Subtype.val_injective).symm
  rw [e]
  exact h.preimage continuous_subtype_val

theorem norm_frameMap_transpose_le {A : Matrix (Fin q) (Fin k) ℝ} (hA : A.transpose * A = 1)
    (u : EuclideanSpace ℝ (Fin q)) : ‖frameMap A.transpose u‖ ≤ ‖u‖ := by
  have h₁ : ‖frameMap A‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c => by rw [norm_frameMap hA,one_mul]
  have h₂ : ‖frameMap A.transpose‖ ≤ 1 := by
    rw [← adjoint_frameMap,ContinuousLinearMap.adjoint.norm_map]
    exact h₁
  exact ((frameMap A.transpose).le_opNorm u).trans
    ((mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)).trans_eq (one_mul _))

abbrev OpenVector (q : ℕ) := {u : EuclideanSpace ℝ (Fin q) // ‖u‖ < 1}

def lower (p : OpenFrame q k Y) (u : OpenVector q) : OpenFrame q k Y :=
  ⟨(⟨(p.1.1.1.1,frameMap p.1.1.1.1.transpose u.1),p.1.1.2.1,
      (norm_frameMap_transpose_le p.1.1.2.1 _).trans u.2.le⟩,p.1.2),
    (norm_frameMap_transpose_le p.1.1.2.1 _).trans_lt u.2⟩

omit [TopologicalSpace Y] in
theorem lower_rotate (g : specialOrthogonalGroup (Fin k) ℝ) (p : OpenFrame q k Y)
    (u : OpenVector q) : lower (rotate g p) u = rotate g (lower p u) := by
  refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl ?_)) rfl)
  change frameMap (p.1.1.1.1 * g.1).transpose u.1 =
    frameMap g.1.transpose (frameMap p.1.1.1.1.transpose u.1)
  rw [transpose_mul,frameMap_mul]
  rfl

def replace (t : OpenPart q k Y) (u : OpenVector q) : OpenPart q k Y :=
  openMk (lower (openMk_surjective t).choose u)

omit [TopologicalSpace Y] in
theorem replace_openMk (p : OpenFrame q k Y) (u : OpenVector q) :
    replace (openMk p) u = openMk (lower p u) := by
  obtain ⟨g,hg⟩ := exists_rotate (openMk_surjective (openMk p)).choose_spec.symm
  unfold replace
  rw [hg,lower_rotate,openMk_rotate]

theorem continuous_replace :
    Continuous fun a : OpenPart q k Y × OpenVector q => replace a.1 a.2 := by
  have h : Topology.IsQuotientMap
      (Prod.map (openMk : OpenFrame q k Y → OpenPart q k Y) (id : OpenVector q → OpenVector q)) :=
    (isOpenQuotientMap_openMk.prodMap IsOpenQuotientMap.id).isQuotientMap
  refine h.continuous_iff.mpr ?_
  have e : (fun a : OpenPart q k Y × OpenVector q => replace a.1 a.2) ∘ Prod.map openMk id =
      fun a => openMk (lower a.1 a.2) := funext fun a => replace_openMk a.1 a.2
  rw [e]
  have hA : Continuous fun a : OpenFrame q k Y × OpenVector q => a.1.1.1.1.1 :=
    (continuous_fst.comp (continuous_subtype_val.comp (continuous_fst.comp
      continuous_subtype_val))).comp continuous_fst
  refine continuous_openMk.comp (Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk
    (Continuous.prodMk hA ?_) _) ((continuous_snd.comp continuous_subtype_val).comp
      continuous_fst)) _)
  exact (continuous_frameMap.comp hA.matrix_transpose).clm_apply
    (continuous_subtype_val.comp continuous_snd)

omit [TopologicalSpace Y] in
theorem projection_openMk (p : OpenFrame q k Y) :
    projection (openMk p).1 = frameProjection p.1.1.1.1 := by
  classical
  exact ite_eq_right (not_isBase_open p)

omit [TopologicalSpace Y] in
theorem vector_openMk (p : OpenFrame q k Y) :
    vector (openMk p).1 = frameMap p.1.1.1.1 p.1.1.1.2 := by
  classical
  exact ite_eq_right (not_isBase_open p)

omit [TopologicalSpace Y] in
theorem vector_replace (t : OpenPart q k Y) (u : OpenVector q) :
    vector (replace t u).1 = projection t.1 u.1 := by
  obtain ⟨p,rfl⟩ := openMk_surjective t
  rw [replace_openMk,vector_openMk,projection_openMk]
  rfl

omit [TopologicalSpace Y] in
theorem height_replace (t : OpenPart q k Y) (u : OpenVector q) :
    height (replace t u).1 = ‖projection t.1 u.1‖ := by
  rw [← vector_replace]
  exact (data_of_height_lt (replace t u).2).2.2.2.2.symm

omit [TopologicalSpace Y] in
theorem replace_vector (t : OpenPart q k Y) (u : OpenVector q) (hu : u.1 = vector t.1) :
    replace t u = t := by
  obtain ⟨p,rfl⟩ := openMk_surjective t
  rw [replace_openMk]
  refine congrArg openMk (Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl ?_)) rfl))
  change frameMap p.1.1.1.1.transpose u.1 = p.1.1.1.2
  rw [hu,vector_openMk,← ContinuousLinearMap.comp_apply,← frameMap_mul,p.1.1.2.1,frameMap_one]
  rfl

def punctured (q k : ℕ) (Y : Type) : Set (OpenPart q k Y) := {t | 0 < height t.1}

theorem compressible_punctured {n : ℕ} (hn : n < k) : Compressible (punctured q k Y) n := by
  intro f hf
  have hP : Continuous fun s => projection (f s).1 :=
    continuousOn_projection.comp_continuous (continuous_subtype_val.comp f.continuous)
      fun s => (f s).2
  have hv : Continuous fun s => vector (f s).1 :=
    continuousOn_vector.comp_continuous (continuous_subtype_val.comp f.continuous)
      fun s => (f s).2
  have hd (s : Simplex n) := data_of_height_lt (f s).2
  obtain ⟨M,c,hi,hM,hc⟩ := exists_coordinates (k := k) ⟨_,hP⟩ ⟨_,hv⟩ (fun s => (hd s).1)
    (fun s => (hd s).2.2.1) (fun s => (hd s).2.2.2.1)
  change ∀ s a, projection (f s).1 (M s a) = M s a at hM
  change ∀ s, M s (c s) = vector (f s).1 at hc
  have hnorm (s : Simplex n) : ‖vector (f s).1‖ = height (f s).1 := (hd s).2.2.2.2
  obtain ⟨c',hc',h0⟩ := exists_nonvanishing hn c (fun s hs h => by
    have h1 : vector (f s).1 = 0 := by rw [← hc,h,map_zero]
    have h2 := hnorm s
    rw [h1,norm_zero] at h2
    exact absurd h2 (show (0:ℝ) < height (f s).1 from hf s hs).ne)
  let w (s : Simplex n) := M s (c' s)
  have hw : Continuous w := M.continuous.clm_apply c'.continuous
  have hw0 (s : Simplex n) : w s ≠ 0 := fun h => h0 s (hi s (h.trans (map_zero _).symm))
  let r (s : Simplex n) := (1 + ‖vector (f s).1‖)/2
  have hr : Continuous r := (continuous_const.add hv.norm).div_const 2
  have hr0 (s : Simplex n) : 0 < r s := by
    have := norm_nonneg (vector (f s).1)
    change 0 < (1 + ‖vector (f s).1‖)/2
    linarith
  have hr1 (s : Simplex n) : r s < 1 := by
    have h : ‖vector (f s).1‖ < 1 := (hnorm s).trans_lt (f s).2
    change (1 + ‖vector (f s).1‖)/2 < 1
    linarith
  let w' (s : Simplex n) := (max 1 (‖w s‖ / r s))⁻¹ • w s
  have hm (s : Simplex n) : 0 < max 1 (‖w s‖ / r s) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hw' : Continuous w' :=
    ((continuous_const.max (hw.norm.div hr fun s => (hr0 s).ne')).inv₀ fun s => (hm s).ne').smul hw
  have hle (s : Simplex n) : ‖w' s‖ ≤ r s := by
    change ‖(max 1 (‖w s‖ / r s))⁻¹ • w s‖ ≤ r s
    rw [norm_smul,norm_inv,Real.norm_of_nonneg (hm s).le,inv_mul_le_iff₀ (hm s)]
    have h := le_max_right 1 (‖w s‖ / r s)
    rwa [div_le_iff₀ (hr0 s)] at h
  have hb (s : Simplex n) (hs : s ∈ SimplexBoundary.boundary n) : w' s = vector (f s).1 := by
    have h : w s = vector (f s).1 := by
      change M s (c' s) = _
      rw [hc' s hs,hc]
    have h1 : ‖w s‖ / r s ≤ 1 := by
      rw [div_le_one (hr0 s),h]
      have h2 : ‖vector (f s).1‖ < 1 := (hnorm s).trans_lt (f s).2
      change ‖vector (f s).1‖ ≤ (1 + ‖vector (f s).1‖)/2
      linarith
    change (max 1 (‖w s‖ / r s))⁻¹ • w s = _
    rw [max_eq_left h1,inv_one,one_smul,h]
  have hseg (τ : I) (s : Simplex n) :
      ‖(1-(τ:ℝ)) • vector (f s).1 + (τ:ℝ) • w' s‖ < 1 := by
    have h := convex_ball (0 : EuclideanSpace ℝ (Fin q)) 1
      (mem_ball_zero_iff.mpr ((hnorm s).trans_lt (f s).2))
      (mem_ball_zero_iff.mpr ((hle s).trans_lt (hr1 s)))
      (sub_nonneg.mpr τ.2.2) τ.2.1 (sub_add_cancel _ _)
    exact mem_ball_zero_iff.mp h
  have hH : Continuous fun p : I × Simplex n => replace (f p.2)
      ⟨(1-(p.1:ℝ)) • vector (f p.2).1 + (p.1:ℝ) • w' p.2,hseg p.1 p.2⟩ := by
    refine continuous_replace.comp ((f.continuous.comp continuous_snd).prodMk
      (Continuous.subtype_mk ?_ _))
    have ht : Continuous fun p : I × Simplex n => (p.1:ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub ht).smul (hv.comp continuous_snd)).add
      (ht.smul (hw'.comp continuous_snd))
  let g : C(Simplex n, OpenPart q k Y) :=
    (⟨_,hH⟩ : C(I × Simplex n, OpenPart q k Y)).comp (ContinuousMap.prodMk (.const _ 1) (.id _))
  refine ⟨g,fun s => ?_,⟨⟨⟨⟨_,hH⟩,fun s => ?_,fun _ => rfl⟩,fun τ s hs => ?_⟩⟩⟩
  · change 0 < height (replace (f s)
      ⟨(1-((1:I):ℝ)) • vector (f s).1 + ((1:I):ℝ) • w' s,hseg 1 s⟩).1
    rw [height_replace]
    have e : (1-((1:I):ℝ)) • vector (f s).1 + ((1:I):ℝ) • w' s = w' s := by
      rw [Icc.coe_one,sub_self,zero_smul,one_smul,zero_add]
    have hp : projection (f s).1 (w' s) = w' s := by
      change projection (f s).1 ((max 1 (‖w s‖ / r s))⁻¹ • M s (c' s)) =
        (max 1 (‖w s‖ / r s))⁻¹ • M s (c' s)
      rw [map_smul,hM]
    change 0 < ‖projection (f s).1 ((1-((1:I):ℝ)) • vector (f s).1 + ((1:I):ℝ) • w' s)‖
    rw [e,hp,norm_pos_iff]
    exact smul_ne_zero (inv_ne_zero (hm s).ne') (hw0 s)
  · refine replace_vector _ _ ?_
    change (1-((0:I):ℝ)) • vector (f s).1 + ((0:I):ℝ) • w' s = vector (f s).1
    rw [Icc.coe_zero,sub_zero,one_smul,zero_smul,add_zero]
  · refine replace_vector _ _ ?_
    change (1-(τ:ℝ)) • vector (f s).1 + (τ:ℝ) • w' s = vector (f s).1
    rw [hb s hs,← add_smul,sub_add_cancel,one_smul]

abbrev Nonzero (q k : ℕ) (Y : Type) [TopologicalSpace Y] := {t : ThomSpace q k Y // 0 < height t}

def nonzeroBase : Nonzero q k Y := ⟨base,show (0:ℝ) < 1 from one_pos⟩

def scaleFiber (τ : ℝ) (v : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  (max ‖v‖ (1-τ))⁻¹ • v

theorem norm_scaleFiber_le (τ : ℝ) (v : EuclideanSpace ℝ (Fin k)) : ‖scaleFiber τ v‖ ≤ 1 := by
  have h : 0 ≤ max ‖v‖ (1-τ) := (norm_nonneg v).trans (le_max_left _ _)
  rw [scaleFiber,norm_smul,norm_inv,Real.norm_of_nonneg h,inv_mul_eq_div]
  exact div_le_one_of_le₀ (le_max_left _ _) h

theorem norm_scaleFiber_pos (τ : ℝ) {v : EuclideanSpace ℝ (Fin k)} (hv : 0 < ‖v‖) :
    0 < ‖scaleFiber τ v‖ := by
  rw [norm_pos_iff]
  exact smul_ne_zero (inv_ne_zero (lt_of_lt_of_le hv (le_max_left _ _)).ne') (norm_pos_iff.mp hv)

def scaleFrame (τ : I) (A : ThomFrame q k) : ThomFrame q k :=
  ⟨(A.1.1,scaleFiber τ A.1.2),A.2.1,norm_scaleFiber_le _ _⟩

theorem continuousAt_scaleFrame (τ : I) (A : ThomFrame q k) (hA : 0 < ‖A.1.2‖) :
    ContinuousAt (fun r : I × ThomFrame q k => scaleFrame r.1 r.2) (τ,A) := by
  have hv : Continuous fun r : I × ThomFrame q k => r.2.1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  have hm : Continuous fun r : I × ThomFrame q k => max ‖r.2.1.2‖ (1-(r.1:ℝ)) :=
    hv.norm.max (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
  have hne : max ‖A.1.2‖ (1-(τ:ℝ)) ≠ 0 := (lt_of_lt_of_le hA (le_max_left _ _)).ne'
  have hi : ContinuousAt (fun r : I × ThomFrame q k => (max ‖r.2.1.2‖ (1-(r.1:ℝ)))⁻¹) (τ,A) :=
    ContinuousAt.inv₀ (f := fun r : I × ThomFrame q k => max ‖r.2.1.2‖ (1-(r.1:ℝ)))
      hm.continuousAt hne
  have h : ContinuousAt (fun r : I × ThomFrame q k => scaleFiber (r.1:ℝ) r.2.1.2) (τ,A) :=
    ContinuousAt.smul (f := fun r : I × ThomFrame q k => (max ‖r.2.1.2‖ (1-(r.1:ℝ)))⁻¹)
      (g := fun r : I × ThomFrame q k => r.2.1.2) hi hv.continuousAt
  have h1 : Continuous fun r : I × ThomFrame q k => r.2.1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (h1.continuousAt.prodMk h)

def repScale (τ : I) : ThomRep q k Y → ThomRep q k Y
  | .inl p => .inl (scaleFrame τ p.1,p.2)
  | .inr u => .inr u

omit [TopologicalSpace Y] in
theorem isBase_repScale (τ : I) {a : ThomRep q k Y} (h : a.IsBase) : (repScale τ a).IsBase := by
  rcases a with p | u
  · change ‖scaleFiber τ p.1.1.2‖ = 1
    have h1 : ‖p.1.1.2‖ = 1 := h
    rw [scaleFiber,h1,max_eq_left (by have := τ.2.1; linarith),inv_one,one_smul,h1]
  · exact True.intro

omit [TopologicalSpace Y] in
theorem repScale_equiv (τ : I) {a b : ThomRep q k Y} (h : a ≈ b) : repScale τ a ≈ repScale τ b := by
  rcases h with h | h
  · exact Or.inl ⟨isBase_repScale τ h.1,isBase_repScale τ h.2⟩
  refine Or.inr ?_
  rcases a with p | u <;> rcases b with p' | u'
  · obtain ⟨hg,hv,hy⟩ := h
    have hn : ‖p'.1.1.2‖ = ‖p.1.1.2‖ := by
      rw [← norm_frameMap p'.1.2.1 p'.1.1.2,hv,norm_frameMap p.1.2.1]
    refine ⟨hg,?_,hy⟩
    change frameMap p'.1.1.1 ((max ‖p'.1.1.2‖ (1-(τ:ℝ)))⁻¹ • p'.1.1.2) =
      frameMap p.1.1.1 ((max ‖p.1.1.2‖ (1-(τ:ℝ)))⁻¹ • p.1.1.2)
    rw [map_smul,map_smul,hv,hn]
  · exact h.elim
  · exact h.elim
  · exact True.intro

def scale (τ : I) : ThomSpace q k Y → ThomSpace q k Y :=
  Quotient.map (repScale τ) fun _ _ h => repScale_equiv τ h

omit [TopologicalSpace Y] in
theorem height_scale_pos (τ : I) {t : ThomSpace q k Y} (ht : 0 < height t) :
    0 < height (scale τ t) := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep t
  change 0 < repHeight (repScale τ a)
  change 0 < repHeight a at ht
  rcases a with p | u
  · exact norm_scaleFiber_pos _ ht
  · exact one_pos

omit [TopologicalSpace Y] in
theorem scale_zero (t : ThomSpace q k Y) : scale 0 t = t := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep t
  change mk (repScale 0 a) = mk a
  refine congrArg mk ?_
  rcases a with p | u
  · refine congrArg Sum.inl (Prod.ext (Subtype.ext (Prod.ext rfl ?_)) rfl)
    change (max ‖p.1.1.2‖ (1-((0:I):ℝ)))⁻¹ • p.1.1.2 = p.1.1.2
    rw [Icc.coe_zero,sub_zero,max_eq_right p.1.2.2,inv_one,one_smul]
  · rfl

omit [TopologicalSpace Y] in
theorem scale_one {t : ThomSpace q k Y} (ht : 0 < height t) : scale 1 t = base := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep t
  change mk (repScale 1 a) = mk (.inr ())
  change 0 < repHeight a at ht
  refine Quotient.sound (Or.inl ⟨?_,True.intro⟩)
  rcases a with p | u
  · change ‖(max ‖p.1.1.2‖ (1-((1:I):ℝ)))⁻¹ • p.1.1.2‖ = 1
    have h : 0 < ‖p.1.1.2‖ := ht
    rw [Icc.coe_one,sub_self,max_eq_left h.le,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ h.ne']
  · exact True.intro

theorem continuousAt_scale (τ : I) (a : ThomRep q k Y) (ha : 0 < repHeight a) :
    ContinuousAt (fun p : I × ThomRep q k Y => mk (repScale p.1 p.2)) (τ,a) := by
  rcases a with p | u
  · have he : Topology.IsOpenEmbedding (Prod.map (id : I → I)
        (Sum.inl : ThomFrame q k × Y → ThomRep q k Y)) :=
      Topology.IsOpenEmbedding.id.prodMap Topology.IsOpenEmbedding.inl
    refine (he.continuousAt_iff (x := (τ,p))).mp ?_
    change ContinuousAt (fun r : I × (ThomFrame q k × Y) =>
      mk (Sum.inl (scaleFrame r.1 r.2.1,r.2.2) : ThomRep q k Y)) (τ,p)
    have hframe : ContinuousAt (fun r : I × (ThomFrame q k × Y) => scaleFrame r.1 r.2.1) (τ,p) := by
      have hg : Continuous fun r : I × (ThomFrame q k × Y) => (r.1,r.2.1) :=
        continuous_fst.prodMk (continuous_fst.comp continuous_snd)
      exact ContinuousAt.comp (g := fun r : I × ThomFrame q k => scaleFrame r.1 r.2)
        (f := fun r : I × (ThomFrame q k × Y) => (r.1,r.2.1)) (x := (τ,p))
        (continuousAt_scaleFrame τ p.1 ha) hg.continuousAt
    have hm : Continuous fun a : ThomFrame q k × Y => mk (Sum.inl a : ThomRep q k Y) :=
      continuous_quot_mk.comp continuous_inl
    exact ContinuousAt.comp (g := fun a : ThomFrame q k × Y => mk (Sum.inl a : ThomRep q k Y))
      hm.continuousAt (hframe.prodMk (continuous_snd.comp continuous_snd).continuousAt)
  · have he : Topology.IsOpenEmbedding (Prod.map (id : I → I)
        (Sum.inr : Unit → ThomRep q k Y)) :=
      Topology.IsOpenEmbedding.id.prodMap Topology.IsOpenEmbedding.inr
    exact (he.continuousAt_iff (x := (τ,u))).mp continuousAt_const

def retraction : C(I × Nonzero q k Y, Nonzero q k Y) where
  toFun p := ⟨scale p.1 p.2.1,height_scale_pos _ p.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hq : Topology.IsQuotientMap (mk : ThomRep q k Y → ThomSpace q k Y) := isQuotientMap_quot_mk
    have h := hq.restrictPreimage_isOpen
      (isOpen_lt continuous_const continuous_height :
        IsOpen {t : ThomSpace q k Y | 0 < height t})
    refine h.continuous_lift_prod_right (g := fun p : I × Nonzero q k Y => scale p.1 p.2.1) ?_
    refine continuous_iff_continuousAt.mpr fun r => ?_
    exact ContinuousAt.comp (g := fun p : I × ThomRep q k Y => mk (repScale p.1 p.2))
      (f := fun r : I × (mk ⁻¹' {t : ThomSpace q k Y | 0 < height t}) => (r.1,r.2.1))
      (continuousAt_scale r.1 r.2.1 r.2.2)
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousAt

theorem retraction_zero (w : Nonzero q k Y) : retraction (0,w) = w := Subtype.ext (scale_zero _)

theorem retraction_one (w : Nonzero q k Y) : retraction (1,w) = nonzeroBase :=
  Subtype.ext (scale_one w.2)

theorem contractible_nonzero : ContractibleSpace (Nonzero q k Y) := by
  refine (contractible_iff_id_nullhomotopic _).mpr ⟨nonzeroBase,⟨?_⟩⟩
  exact ⟨retraction,retraction_zero,retraction_one⟩

def retractionHomotopies (m : ℕ) :
    PairHomotopies ({nonzeroBase} : Set (Nonzero q k Y)) m where
  homotopy n f := retraction.comp (ContinuousMap.prodMk .fst (f.comp .snd))
  at_zero _ _ f s := retraction_zero (f s)
  at_one _ _ f s := retraction_one (f s)
  fixes n _ f h τ s := by
    change retraction (τ,f s) = f s
    rw [show f s = nonzeroBase from h s]
    rfl
  on_facet _ _ _ _ _ _ := rfl

theorem exists_bound_nonzero {n : ℕ} (z : Chains ℤ (Nonzero q k Y) (n+1))
    (hz : Chains.boundary ℤ n z = 0) : ∃ w, z = Chains.boundary ℤ (n+1) w := by
  obtain ⟨u,b,hb,e⟩ := (retractionHomotopies (q := q) (k := k) (Y := Y) (n+1)).exists_deform
    le_rfl z (hz ▸ zero_mem _)
  let c (j : ℕ) : SingularSimplex (Nonzero q k Y) j := ContinuousMap.const _ nonzeroBase
  have hbc (j : ℕ) : Chains.boundary ℤ j (Chains.generator (c (j+1))) =
      (if Even j then 0 else 1 : ℤ) • Chains.generator (c j) := by
    rw [Chains.boundary_generator]
    have h (i : Fin (j+2)) : (c (j+1)).comp (facet i) = c j := rfl
    simp only [h]
    rw [← Finset.sum_smul,Fin.sum_neg_one_pow]
    simp only [Nat.even_add,even_two,iff_true]
  have hs : Chains.simplicesIn ({nonzeroBase} : Set (Nonzero q k Y)) (n+1) = {c (n+1)} := by
    ext f
    exact ⟨fun h => ContinuousMap.ext h,fun h s => by rw [h]; rfl⟩
  have hb' : b ∈ Finsupp.supported ℤ ℤ {c (n+1)} := hs ▸ hb
  rw [Finsupp.supported_eq_span_single,image_singleton,Submodule.mem_span_singleton] at hb'
  obtain ⟨r,hr⟩ := hb'
  replace hr : r • Chains.generator (c (n+1)) = b := hr
  have h0 : Chains.boundary ℤ n b = 0 := by
    have h := congrArg (Chains.boundary ℤ n) e
    rw [hz,map_add,boundary_square,zero_add] at h
    exact h.symm
  by_cases hn : Even n
  · have h : Chains.boundary ℤ (n+1) (Chains.generator (c (n+2))) = Chains.generator (c (n+1)) := by
      rw [hbc,ite_eq_right (Nat.not_even_iff_odd.mpr hn.add_one),one_smul]
    refine ⟨u + r • Chains.generator (c (n+2)),?_⟩
    rw [map_add,map_smul,h,hr,e]
  · rw [← hr,map_smul,hbc,ite_eq_right hn,one_smul] at h0
    have hr0 : r = 0 := by
      have h := DFunLike.congr_fun h0 (c n)
      change (r • Finsupp.single (c n) (1:ℤ)) (c n) = 0 at h
      rwa [Finsupp.smul_single,smul_eq_mul,mul_one,Finsupp.single_eq_same] at h
    refine ⟨u,?_⟩
    rw [e,← hr,hr0,zero_smul,add_zero]

theorem exists_bound {n : ℕ} (hn : n+1 < k) (z : Chains ℤ (ThomSpace q k Y) (n+1))
    (hz : Chains.boundary ℤ n z = 0) : ∃ w, z = Chains.boundary ℤ (n+1) w := by
  let U : Set (ThomSpace q k Y) := {t | height t < 1}
  let V : Set (ThomSpace q k Y) := {t | 0 < height t}
  have hU : IsOpen U := isOpen_height_lt
  have hV : IsOpen V := isOpen_lt continuous_const continuous_height
  have hUV : U ∪ V = univ := eq_univ_of_forall fun t => by
    rcases lt_or_ge (height t) 1 with h | h
    · exact Or.inl h
    · exact Or.inr (show (0:ℝ) < height t by linarith)
  obtain ⟨y,-,hy⟩ := Excision.exists_small_representative (R := ℤ) hU hV z
    (show z ∈ Chains.supportedIn ℤ (U ∪ V) (n+1) by
      rw [hUV]
      exact Chains.mem_supportedIn_univ z)
    ((Subcomplex.projection_mem_cycles _).2 (by
      change Chains.boundary ℤ n z ∈ _
      rw [hz]
      exact zero_mem _))
  obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp ((Excision.smallChains_eq_sup ℤ U V (n+1)) ▸ hy)
  let ι : C(OpenPart q k Y, ThomSpace q k Y) := ⟨Subtype.val,continuous_subtype_val⟩
  let κ : C(Nonzero q k Y, ThomSpace q k Y) := ⟨Subtype.val,continuous_subtype_val⟩
  have hια : ι '' univ = U := by
    rw [image_univ]
    exact Subtype.range_val
  have hκ : κ '' univ = V := by
    rw [image_univ]
    exact Subtype.range_val
  have lift {X : Type} [TopologicalSpace X] (j : C(X, ThomSpace q k Y)) (hj : Topology.IsInducing j)
      {S : Set (ThomSpace q k Y)} (h : j '' univ = S) {d : ℕ} (c : Chains ℤ (ThomSpace q k Y) d)
      (hc : c ∈ Chains.supportedIn ℤ S d) : ∃ c', Chains.push ℤ j d c' = c := by
    rw [← h,← Chains.map_supportedIn ℤ j hj] at hc
    obtain ⟨c',-,h'⟩ := hc
    exact ⟨c',h'⟩
  obtain ⟨a',ha'⟩ := lift ι Topology.IsInducing.subtypeVal hια a ha
  have hab : Chains.boundary ℤ n a + Chains.boundary ℤ n b = 0 := by
    rw [← map_add,e,map_sub,boundary_square,hz,sub_zero]
  have haV : Chains.boundary ℤ n a ∈ Chains.supportedIn ℤ V n := by
    rw [eq_neg_of_add_eq_zero_left hab]
    exact neg_mem ((Chains.supportedComplex ℤ V).d_mem hb)
  have ha'V : Chains.boundary ℤ n a' ∈ Chains.supportedIn ℤ (punctured q k Y) n := by
    refine Chains.supportedIn_preimage (R := ℤ) ι Topology.IsEmbedding.subtypeVal _ (B := V) ?_
    rw [Chains.push_boundary,ha']
    exact haV
  obtain ⟨m,rfl⟩ : ∃ m, k = m+1 := ⟨k-1,by omega⟩
  obtain ⟨t⟩ := PairHomotopies.exists_of_compressible (A := punctured q (m+1) Y) m
    fun j hj => compressible_punctured (by omega)
  obtain ⟨u,b₀,hb₀,e₀⟩ := t.exists_deform (by omega : n+1 ≤ m) a' ha'V
  have hc : Chains.push ℤ ι (n+1) b₀ + b ∈ Chains.supportedIn ℤ V (n+1) :=
    add_mem (Chains.push_supportedIn ℤ ι (A := punctured q (m+1) Y) (U := V) (fun _ h => h) _ hb₀) hb
  obtain ⟨c',hc'⟩ := lift κ Topology.IsInducing.subtypeVal hκ _ hc
  have he : Chains.boundary ℤ (n+1) (y + Chains.push ℤ ι (n+2) u) +
      (Chains.push ℤ ι (n+1) b₀ + b) = z := by
    have h : a = Chains.boundary ℤ (n+1) (Chains.push ℤ ι (n+2) u) + Chains.push ℤ ι (n+1) b₀ := by
      rw [← ha',e₀,map_add,Chains.push_boundary]
    rw [map_add,add_assoc,← add_assoc (Chains.boundary ℤ (n+1) (Chains.push ℤ ι (n+2) u)),← h,e]
    abel
  have hcz : Chains.boundary ℤ n c' = 0 := by
    refine Chains.injective_push ℤ κ Subtype.val_injective n ?_
    rw [map_zero,Chains.push_boundary,hc',eq_sub_of_add_eq' he,map_sub,hz,
      boundary_square,sub_zero]
  obtain ⟨w,hw⟩ := exists_bound_nonzero c' hcz
  refine ⟨y + Chains.push ℤ ι (n+2) u + Chains.push ℤ κ (n+2) w,?_⟩
  rw [map_add _ (y + _),← Chains.push_boundary ℤ κ,← hw,hc',he]

theorem subsingleton_homology {n : ℕ} (hn : n+1 < k) :
    Subsingleton (Homology ℤ (ThomSpace q k Y) (n+1)) := by
  refine (Complex.subsingleton_homology_iff ..).mpr fun z hz => ?_
  rw [Complex.mem_cycles_succ] at hz
  obtain ⟨w,hw⟩ := exists_bound hn z hz
  exact ⟨w,hw.symm⟩

theorem joined_base (hk : 0 < k) (t : ThomSpace q k Y) : Joined t base := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep t
  rcases a with p | u
  swap
  · exact Joined.refl _
  let e : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single ⟨0,hk⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  have hle (τ : I) : ‖(1-(τ:ℝ)) • p.1.1.2 + (τ:ℝ) • e‖ ≤ 1 := by
    have h := convex_closedBall (0 : EuclideanSpace ℝ (Fin k)) 1
      (mem_closedBall_zero_iff.mpr p.1.2.2) (mem_closedBall_zero_iff.mpr he.le)
      (sub_nonneg.mpr τ.2.2) τ.2.1 (sub_add_cancel _ _)
    exact mem_closedBall_zero_iff.mp h
  let r (τ : I) : ThomRep q k Y :=
    .inl (⟨(p.1.1.1,(1-(τ:ℝ)) • p.1.1.2 + (τ:ℝ) • e),p.1.2.1,hle τ⟩,p.2)
  have hr : Continuous fun τ => mk (r τ) := by
    refine continuous_quot_mk.comp (continuous_inl.comp (Continuous.prodMk
      (Continuous.subtype_mk (Continuous.prodMk continuous_const ?_) _) continuous_const))
    exact ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  refine ⟨⟨⟨_,hr⟩,?_,?_⟩⟩
  · refine congrArg mk (congrArg Sum.inl (Prod.ext (Subtype.ext (Prod.ext rfl ?_)) rfl))
    change (1-((0:I):ℝ)) • p.1.1.2 + ((0:I):ℝ) • e = p.1.1.2
    rw [Icc.coe_zero,sub_zero,one_smul,zero_smul,add_zero]
  · refine Quotient.sound (Or.inl ⟨?_,True.intro⟩)
    change ‖(1-((1:I):ℝ)) • p.1.1.2 + ((1:I):ℝ) • e‖ = 1
    rw [Icc.coe_one,sub_self,zero_smul,one_smul,zero_add,he]

theorem exists_path_nonzero {t : ThomSpace q k Y} (hk : 0 < k) (ht : height t < 1) :
    ∃ (w : Nonzero q k Y) (δ : Path t w.1), ∀ τ, height (δ τ) < 1 ∨ 0 < height t := by
  by_cases h0 : 0 < height t
  · exact ⟨⟨t,h0⟩,Path.refl t,fun _ => Or.inr h0⟩
  have hc := compressible_punctured (q := q) (k := k) (Y := Y) hk
  let f : SingularSimplex (OpenPart q k Y) 0 := ContinuousMap.const _ ⟨t,ht⟩
  obtain ⟨g,hg,⟨H⟩⟩ := hc f fun s hs => (Hurewicz.boundary_zero ▸ hs : s ∈ (∅:Set (Simplex 0))).elim
  refine ⟨⟨(g (vertex 0)).1,hg _⟩,⟨⟨fun τ => (H (τ,vertex 0)).1,
    continuous_subtype_val.comp (H.continuous.comp (continuous_id.prodMk continuous_const))⟩,
    ?_,?_⟩,fun τ => Or.inl (H (τ,vertex 0)).2⟩
  · exact congrArg Subtype.val (H.map_zero_left _)
  · exact congrArg Subtype.val (H.map_one_left _)

def Deformable {a b : Nonzero q k Y} (γ : Path a.1 b.1) : Prop :=
  ∃ γ' : Path a b, (γ'.map continuous_subtype_val).Homotopic γ

theorem deformable_of_subset_openPart (hk : 1 < k) {a b : Nonzero q k Y} (γ : Path a.1 b.1)
    (h : ∀ s, height (γ s) < 1) : Deformable γ := by
  have hc := compressible_punctured (q := q) (k := k) (Y := Y) hk
  let e := Endpoints.intervalHomeomorph
  let f : SingularSimplex (OpenPart q k Y) 1 :=
    ⟨fun s => ⟨γ (e s),h _⟩,(γ.continuous.comp e.continuous).subtype_mk _⟩
  have h0 : e.symm 0 = vertex 0 := e.symm_apply_eq.mpr rfl
  have h1 : e.symm 1 = vertex 1 := e.symm_apply_eq.mpr rfl
  have hf0 : (f (e.symm 0)).1 = a.1 := (congrArg γ (e.apply_symm_apply 0)).trans γ.source
  have hf1 : (f (e.symm 1)).1 = b.1 := (congrArg γ (e.apply_symm_apply 1)).trans γ.target
  have hb0 : e.symm 0 ∈ SimplexBoundary.boundary 1 :=
    (Hurewicz.LowDegree.mem_boundary_one _).mpr (Or.inl h0)
  have hb1 : e.symm 1 ∈ SimplexBoundary.boundary 1 :=
    (Hurewicz.LowDegree.mem_boundary_one _).mpr (Or.inr h1)
  obtain ⟨g,hg,⟨H⟩⟩ := hc f fun s hs => by
    rcases (Hurewicz.LowDegree.mem_boundary_one s).mp hs with rfl | rfl
    · change 0 < height (f (vertex 0)).1
      rw [← h0,hf0]
      exact a.2
    · change 0 < height (f (vertex 1)).1
      rw [← h1,hf1]
      exact b.2
  have hga : (g (e.symm 0)).1 = a.1 :=
    (congrArg Subtype.val (H.fst_eq_snd hb0)).symm.trans hf0
  have hgb : (g (e.symm 1)).1 = b.1 :=
    (congrArg Subtype.val (H.fst_eq_snd hb1)).symm.trans hf1
  let γ' : Path a b := ⟨⟨fun τ => ⟨(g (e.symm τ)).1,hg _⟩,
    (continuous_subtype_val.comp (g.continuous.comp e.symm.continuous)).subtype_mk _⟩,
    Subtype.ext hga,Subtype.ext hgb⟩
  refine ⟨γ',Path.Homotopic.symm ⟨⟨⟨⟨fun p => (H (p.1,e.symm p.2)).1,
    continuous_subtype_val.comp (H.continuous.comp
      (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))⟩,
    fun s => ?_,fun s => congrArg Subtype.val (H.apply_one (e.symm s))⟩,fun τ s hs => ?_⟩⟩⟩
  · change (H (0,e.symm s)).1 = γ s
    rw [H.apply_zero]
    exact congrArg γ (e.apply_symm_apply s)
  · change (H (τ,e.symm s)).1 = γ s
    have hm : e.symm s ∈ SimplexBoundary.boundary 1 := by
      rcases hs with rfl | hs
      · exact hb0
      · rw [mem_singleton_iff] at hs
        subst hs
        exact hb1
    rw [H.eq_fst τ hm]
    exact congrArg γ (e.apply_symm_apply s)

theorem deformable_of_subset_nonzero {a b : Nonzero q k Y} (γ : Path a.1 b.1)
    (h : ∀ s, 0 < height (γ s)) : Deformable γ :=
  ⟨⟨⟨fun s => ⟨γ s,h s⟩,γ.continuous.subtype_mk _⟩,Subtype.ext γ.source,Subtype.ext γ.target⟩,
    ⟨Path.Homotopy.refl _⟩⟩

omit [TopologicalSpace Y] in
theorem homotopic_cast {X : Type*} [TopologicalSpace X] {a b a' b' : X} {p q : Path a b}
    (h : p.Homotopic q) (ha : a' = a) (hb : b' = b) : (p.cast ha hb).Homotopic (q.cast ha hb) := by
  subst ha hb
  exact h

theorem loop_nullhomotopic (hk : 1 < k) (γ : Path (base : ThomSpace q k Y) base) :
    γ.Homotopic (Path.refl base) := by
  let c (j : Bool) : Set I := γ ⁻¹' cond j {t | height t < 1} {t | 0 < height t}
  have hc (j : Bool) : IsOpen (c j) := by
    cases j
    · exact (isOpen_lt continuous_const continuous_height).preimage γ.continuous
    · exact isOpen_height_lt.preimage γ.continuous
  obtain ⟨δ,hδ,hL⟩ := lebesgue_number_lemma_of_metric (c := c) isCompact_univ hc fun s _ => by
    rcases lt_or_ge (height (γ s)) 1 with h | h
    · exact mem_iUnion.mpr ⟨true,h⟩
    · exact mem_iUnion.mpr ⟨false,show (0:ℝ) < height (γ s) by linarith⟩
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt hδ
  let τ (j : ℕ) : I := projIcc 0 1 zero_le_one ((j:ℝ)/(N+1))
  have hτ0 : τ 0 = 0 := by
    change projIcc (0:ℝ) 1 zero_le_one (((0:ℕ):ℝ)/(N+1)) = 0
    rw [Nat.cast_zero,zero_div,projIcc_left]
    rfl
  have hτ1 : τ (N+1) = 1 := by
    change projIcc (0:ℝ) 1 zero_le_one (((N+1:ℕ):ℝ)/(N+1)) = 1
    rw [Nat.cast_succ,div_self (by positivity),projIcc_right]
    rfl
  have hmono (j : ℕ) : τ j ≤ τ (j+1) := monotone_projIcc _
    (div_le_div_of_nonneg_right (by exact_mod_cast j.le_succ) (by positivity))
  have hsmall (j : ℕ) : (∀ s ∈ Icc (τ j) (τ (j+1)), height (γ s) < 1) ∨
      (∀ s ∈ Icc (τ j) (τ (j+1)), 0 < height (γ s)) := by
    obtain ⟨i,hi⟩ := hL (τ j) (mem_univ _)
    have h (s : I) (hs : s ∈ Icc (τ j) (τ (j+1))) : s ∈ c i := by
      refine hi (mem_ball.mpr ?_)
      have h1 : dist (τ (j+1)) (τ j) < δ := by
        refine lt_of_le_of_lt ((LipschitzWith.projIcc zero_le_one).dist_le_mul _ _) ?_
        rw [NNReal.coe_one,one_mul,Real.dist_eq,← sub_div,Nat.cast_succ,
          show (j:ℝ) + 1 - j = 1 by ring,abs_of_pos (by positivity)]
        exact hN
      refine lt_of_le_of_lt ?_ h1
      rw [Subtype.dist_eq,Subtype.dist_eq,Real.dist_eq,Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (show (τ j:ℝ) ≤ s from hs.1)),
        abs_of_nonneg (sub_nonneg.mpr (show (τ j:ℝ) ≤ τ (j+1) from hmono j))]
      exact sub_le_sub_right (show (s:ℝ) ≤ τ (j+1) from hs.2) _
    cases i
    · exact Or.inr h
    · exact Or.inl h
  have junction (s : I) : ∃ (w : Nonzero q k Y) (d : Path (γ s) w.1),
      (∀ t, height (d t) < 1 ∨ 0 < height (γ s)) ∧ (0 < height (γ s) → w.1 = γ s ∧ ∀ t, d t = γ s) ∧
      (γ s = base → w = nonzeroBase ∧ ∀ t, d t = base) := by
    by_cases h0 : 0 < height (γ s)
    · refine ⟨⟨γ s,h0⟩,Path.refl _,fun _ => Or.inr h0,fun _ => ⟨rfl,fun _ => rfl⟩,
        fun h => ⟨Subtype.ext h,fun _ => h⟩⟩
    have h1 : height (γ s) < 1 := lt_of_le_of_lt (not_lt.mp h0) one_pos
    obtain ⟨w,d,hd⟩ := exists_path_nonzero (by omega : 0 < k) h1
    refine ⟨w,d,hd,fun h => (h0 h).elim,fun h => (h0 ?_).elim⟩
    rw [h]
    exact one_pos
  choose w d hd hfix hbase using junction
  have step (j : ℕ) : Deformable (a := w (τ j)) (b := w (τ (j+1)))
      ((d (τ j)).symm.trans ((γ.subpath (τ j) (τ (j+1))).trans (d (τ (j+1))))) := by
    have hsub (s : I) : ∃ t ∈ Icc (τ j) (τ (j+1)), γ.subpath (τ j) (τ (j+1)) s = γ t := by
      have h : γ.subpath (τ j) (τ (j+1)) s ∈ range (γ.subpath (τ j) (τ (j+1))) := mem_range_self s
      rw [Path.range_subpath_of_le γ _ _ (hmono j)] at h
      obtain ⟨t,ht,he⟩ := h
      exact ⟨t,ht,he.symm⟩
    have mem (P : ThomSpace q k Y → Prop) (h1 : ∀ t, P ((d (τ j)) t)) (h2 : ∀ t, P ((d (τ (j+1))) t))
        (h3 : ∀ s ∈ Icc (τ j) (τ (j+1)), P (γ s)) (s : I) :
        P (((d (τ j)).symm.trans ((γ.subpath (τ j) (τ (j+1))).trans (d (τ (j+1))))) s) := by
      rw [Path.trans_apply]
      split
      · exact h1 _
      rw [Path.trans_apply]
      split
      · obtain ⟨t,ht,he⟩ := hsub ⟨2 * ((2 * (s:ℝ)) - 1),by
          constructor
          · linarith
          · linarith⟩
        exact he ▸ h3 t ht
      · exact h2 _
    rcases hsmall j with h | h
    · refine deformable_of_subset_openPart hk _ (mem (fun x => height x < 1) (fun t => ?_)
        (fun t => ?_) h)
      · rcases hd (τ j) t with h' | h'
        · exact h'
        · rw [(hfix _ h').2]
          exact h _ ⟨le_rfl,hmono j⟩
      · rcases hd (τ (j+1)) t with h' | h'
        · exact h'
        · rw [(hfix _ h').2]
          exact h _ ⟨hmono j,le_rfl⟩
    · have h0 := h (τ j) ⟨le_rfl,hmono j⟩
      have h1 := h (τ (j+1)) ⟨hmono j,le_rfl⟩
      refine deformable_of_subset_nonzero _ (mem (fun x => 0 < height x) (fun t => ?_)
        (fun t => ?_) h)
      · rw [(hfix _ h0).2]
        exact h0
      · rw [(hfix _ h1).2]
        exact h1
  have build (j : ℕ) : ∃ p : Path (w (τ 0)) (w (τ j)),
      (p.map continuous_subtype_val).Homotopic
        ((d (τ 0)).symm.trans ((γ.subpath (τ 0) (τ j)).trans (d (τ j)))) := by
    induction j with
    | zero =>
      refine ⟨Path.refl _,Path.Homotopic.Quotient.eq.mp ?_⟩
      rw [Path.subpath_self]
      simp only [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.mk_refl,Path.Homotopic.Quotient.refl_trans,
        Path.Homotopic.Quotient.symm_trans]
      rfl
    | succ j ih =>
      obtain ⟨p,hp⟩ := ih
      obtain ⟨p',hp'⟩ := step j
      refine ⟨p.trans p',Path.Homotopic.Quotient.eq.mp ?_⟩
      have h1 := Path.Homotopic.Quotient.eq.mpr hp
      have h2 := Path.Homotopic.Quotient.eq.mpr hp'
      have h3 := Path.Homotopic.Quotient.eq.mpr
        (Path.Homotopic.subpath_trans_subpath γ (τ 0) (τ j) (τ (j+1)))
      rw [Path.map_trans,Path.Homotopic.Quotient.mk_trans,h1,h2]
      simp only [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm] at h3 ⊢
      rw [← h3]
      simp only [Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (d (τ j))),
        Path.Homotopic.Quotient.trans_symm,Path.Homotopic.Quotient.refl_trans]
  have finish (a b : I) (ha : a = 0) (hb : b = 1) (p : Path (w a) (w b))
      (hp : (p.map continuous_subtype_val).Homotopic
        ((d a).symm.trans ((γ.subpath a b).trans (d b)))) : γ.Homotopic (Path.refl base) := by
    subst ha hb
    have hw0 := hbase 0 γ.source
    have hw1 := hbase 1 γ.target
    have ha : (base : ThomSpace q k Y) = (w 0).1 := (congrArg Subtype.val hw0.1).symm
    have hb : (base : ThomSpace q k Y) = (w 1).1 := (congrArg Subtype.val hw1.1).symm
    have := contractible_nonzero (q := q) (k := k) (Y := Y)
    have hnull : (p.cast hw0.1.symm hw1.1.symm).Homotopic (Path.refl nonzeroBase) :=
      SimplyConnectedSpace.paths_homotopic _ _
    have h1 : ((p.cast hw0.1.symm hw1.1.symm).map continuous_subtype_val).Homotopic
        (Path.refl (base : ThomSpace q k Y)) := hnull.map ⟨Subtype.val,continuous_subtype_val⟩
    have h2 := homotopic_cast hp ha hb
    have e : ((d 0).symm.trans ((γ.subpath 0 1).trans (d 1))).cast ha hb =
        (Path.refl base).trans (γ.trans (Path.refl base)) := by
      refine Path.ext (funext fun t => ?_)
      change ((d 0).symm.trans ((γ.subpath 0 1).trans (d 1))) t =
        ((Path.refl base).trans (γ.trans (Path.refl base))) t
      rw [Path.subpath_zero_one]
      simp only [Path.trans_apply,Path.symm_apply,Path.cast_coe,Path.refl_apply,hw0.2,hw1.2,
        Function.comp_apply]
    have h3 : ((p.cast hw0.1.symm hw1.1.symm).map continuous_subtype_val).Homotopic
        ((Path.refl base).trans (γ.trans (Path.refl base))) := e ▸ h2
    exact ((Path.Homotopic.refl_trans _).trans (Path.Homotopic.trans_refl γ)).symm.trans
      (h3.symm.trans h1)
  obtain ⟨p,hp⟩ := build (N+1)
  exact finish _ _ hτ0 hτ1 p hp

theorem simplyConnected (hk : 1 < k) : SimplyConnectedSpace (ThomSpace q k Y) := by
  have hp : PathConnectedSpace (ThomSpace q k Y) :=
    ⟨⟨base⟩,fun a b => (joined_base (by omega) a).trans (joined_base (by omega) b).symm⟩
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨hp,fun x γ => ?_⟩
  let δ : Path x base := (joined_base (by omega) x).somePath
  have h := Path.Homotopic.Quotient.eq.mpr (loop_nullhomotopic hk (δ.symm.trans (γ.trans δ)))
  refine Path.Homotopic.Quotient.eq.mp ?_
  simp only [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_refl] at h ⊢
  have h' := congrArg (fun r => Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk δ)
    (Path.Homotopic.Quotient.trans r
      (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk δ)))) h
  simp only [Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl,Path.Homotopic.Quotient.refl_trans] at h'
  rw [← Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans] at h'
  exact h'

theorem vanishes (hk : 1 < k) : ∀ i < k, Hurewicz.Vanishes (base : ThomSpace q k Y) i := by
  have := simplyConnected (q := q) (Y := Y) hk
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    match i, ih, hi with
    | 0, _, _ => exact Hurewicz.LowDegree.vanishes_zero
    | 1, _, _ => exact Hurewicz.LowDegree.vanishes_one
    | n+2, ih, hi =>
      have t : Nonempty (Hurewicz.SimplexHomotopies (base : ThomSpace q k Y) (fun i => i ≤ n+1)
          (n+3)) :=
        Hurewicz.SimplexHomotopies.exists_of_vanishes (fun j _ h => ih j (by omega) (by omega))
          (fun _ _ h => Nat.le_trans (Nat.le_succ _) h)
      exact Hurewicz.SimplexHomotopies.vanishes_of_homology t.some le_rfl (by omega) le_rfl
        (subsingleton_homology hi)

end ThomSpace

end Novikov
