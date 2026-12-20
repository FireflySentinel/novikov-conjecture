module

public import Novikov.SmoothBoundaryLClass
public import Novikov.NormalOrientation
public import Novikov.PontryaginTangentComparison

@[expose] public section

noncomputable section

open CategoryTheory Opposite Matrix Function Set MonoidalCategory HomologicalComplex
open Convexity
open scoped Simplicial Manifold ContDiff

namespace Novikov

open PontryaginDef

attribute [local instance] ClosedOrientedManifold.charts

variable {q k d : ℕ}

def complementMatrix : OrientedPlane q k → Matrix (Fin q) (Fin q) ℝ :=
  Quotient.lift (fun A => 1 - A.1 * A.1.transpose) fun A B h => by
    obtain ⟨g, hg, h⟩ := h
    have hg' := (mem_orthogonalGroup_iff (Fin k) ℝ).mp (mem_specialOrthogonalGroup_iff.mp hg).1
    change g * g.transpose = 1 at hg'
    rw [h, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc g, hg', Matrix.one_mul]

theorem continuous_complementMatrix : Continuous (complementMatrix : OrientedPlane q k → _) :=
  (continuous_const.sub (continuous_subtype_val.matrix_mul
    continuous_subtype_val.matrix_transpose)).quotient_lift _

theorem continuous_planeProjection : Continuous (OrientedPlane.projection (q := q) (k := k)) :=
  (continuous_frameProjection.comp continuous_subtype_val).quotient_lift _

theorem complementMatrix_mulVec (P : OrientedPlane q k) (w : Fin q → ℝ) :
    complementMatrix P *ᵥ w = w - (P.projection (WithLp.toLp 2 w)).ofLp := by
  induction P using Quotient.inductionOn with
  | h A =>
    change (1 - A.1 * A.1.transpose) *ᵥ w =
      w - (frameMap A.1 (frameMap A.1.transpose (WithLp.toLp 2 w))).ofLp
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec]
    rfl

theorem exists_complementFrame (hq : q = k + d) (P : OrientedPlane q k) :
    ∃ B : Matrix (Fin q) (Fin d) ℝ, B.transpose * B = 1 ∧ B * B.transpose = complementMatrix P := by
  induction P using Quotient.inductionOn with
  | h A =>
    let T : EuclideanSpace ℝ (Fin q) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
      Matrix.toEuclideanLin A.1.transpose
    have hT : Surjective T := fun c => ⟨Matrix.toEuclideanLin A.1 c, by
      apply PiLp.ext
      intro i
      change (A.1.transpose *ᵥ (A.1 *ᵥ c.ofLp)) i = c.ofLp i
      rw [mulVec_mulVec, A.2, one_mulVec]⟩
    have hd : Module.finrank ℝ (LinearMap.ker T) = d := by
      have h := LinearMap.finrank_range_add_finrank_ker T
      rw [LinearMap.range_eq_top.mpr hT, finrank_top, finrank_euclideanSpace_fin,
        finrank_euclideanSpace_fin] at h
      omega
    let b := (stdOrthonormalBasis ℝ (LinearMap.ker T)).reindex (finCongr hd)
    let B : Matrix (Fin q) (Fin d) ℝ := fun i j => (b j).1.ofLp i
    have hAB : A.1.transpose * B = 0 := by
      ext i j
      have h : T (b j).1 = 0 := (b j).2
      exact congrArg (fun v : EuclideanSpace ℝ (Fin k) => v.ofLp i) h
    have hBB : B.transpose * B = 1 := by
      ext j l
      have h := orthonormal_iff_ite.mp b.orthonormal j l
      change inner ℝ (b j).1 (b l).1 = _ at h
      rw [PiLp.inner_apply] at h
      simp only [RCLike.inner_apply, conj_trivial] at h
      rw [Matrix.mul_apply, Matrix.one_apply, ← h]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    refine ⟨B, hBB, ?_⟩
    have hBA : B.transpose * A.1 = 0 := by
      have h := congrArg Matrix.transpose hAB
      rwa [transpose_mul, transpose_transpose, transpose_zero] at h
    let F := fromCols A.1 B
    have h1 : F.transpose * F = 1 := by
      rw [transpose_fromCols, fromRows_mul_fromCols, A.2, hAB, hBA, hBB, fromBlocks_one]
    have h2 := (mul_eq_one_comm_of_equiv (finSumFinEquiv.trans (finCongr hq.symm))).mp h1
    rw [transpose_fromCols, fromCols_mul_fromRows] at h2
    change B * B.transpose = 1 - A.1 * A.1.transpose
    rw [← h2, add_sub_cancel_left]

def leftInverse (F : Matrix (Fin q) (Fin d) ℝ) : Matrix (Fin d) (Fin q) ℝ :=
  (F.transpose * F)⁻¹ * F.transpose

theorem leftInverse_mul {F : Matrix (Fin q) (Fin d) ℝ} (h : (F.transpose * F).det ≠ 0) :
    leftInverse F * F = 1 := by
  rw [leftInverse, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h)]

theorem det_gram_ne_zero (F : Matrix (Fin q) (Fin d) ℝ) (h : ∀ v, F *ᵥ v = 0 → v = 0) :
    (F.transpose * F).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_zero_iff.mpr h0
  apply hv
  apply h
  have e : (F *ᵥ v) ⬝ᵥ (F *ᵥ v) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hv0, zero_dotProduct]
  exact dotProduct_self_eq_zero.mp e

theorem mul_leftInverse_eq_complement (hq : q = k + d) (P : OrientedPlane q k)
    {F : Matrix (Fin q) (Fin d) ℝ} (hF : complementMatrix P * F = F)
    (h : (F.transpose * F).det ≠ 0) : F * leftInverse F = complementMatrix P := by
  obtain ⟨B, hB, hB'⟩ := exists_complementFrame hq P
  let M := B.transpose * F
  have hFM : F = B * M := by
    conv_lhs => rw [← hF, ← hB']
    rw [Matrix.mul_assoc]
  have hG : F.transpose * F = M.transpose * M := by
    conv_lhs => rw [hFM]
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B.transpose, hB, Matrix.one_mul]
  have hM : IsUnit M.det := by
    refine isUnit_iff_ne_zero.mpr fun h0 => h ?_
    rw [hG, det_mul, h0, mul_zero]
  have hM' : IsUnit M.transpose.det := by rwa [det_transpose]
  have e : M * ((M.transpose * M)⁻¹ * M.transpose) = 1 := by
    rw [Matrix.mul_inv_rev, Matrix.mul_assoc M⁻¹, nonsing_inv_mul _ hM', Matrix.mul_one,
      mul_nonsing_inv _ hM]
  calc F * leftInverse F = B * (M * ((M.transpose * M)⁻¹ * M.transpose)) * B.transpose := by
        rw [leftInverse, hG]
        conv_lhs => rw [hFM]
        rw [show (B * M).transpose = M.transpose * B.transpose from transpose_mul _ _,
          show (M.transpose * M)⁻¹ * (M.transpose * B.transpose) =
            (M.transpose * M)⁻¹ * M.transpose * B.transpose from (Matrix.mul_assoc _ _ _).symm]
        simp only [Matrix.mul_assoc]
    _ = complementMatrix P := by rw [e, Matrix.mul_one, hB']

structure FrameSimplex (q d : ℕ) (n : SimplexCategory) where
  frame : Fin (n.len+1) → C(Weight n, Matrix (Fin q) (Fin d) ℝ)
  independent : ∀ i x, ((frame i x).transpose * frame i x).det ≠ 0
  spans : ∀ i j x, frame i x * leftInverse (frame i x) = frame j x * leftInverse (frame j x)

namespace FrameSimplex

variable {m n : SimplexCategory}

theorem extensionality {s s' : FrameSimplex q d n} (h : s.frame = s'.frame) : s = s' := by
  cases s
  cases s'
  cases h
  rfl

theorem continuous_leftInverse (s : FrameSimplex q d n) (i : Fin (n.len+1)) :
    Continuous fun x => leftInverse (s.frame i x) := by
  have hG : Continuous fun x => (s.frame i x).transpose * s.frame i x :=
    (s.frame i).continuous.matrix_transpose.matrix_mul (s.frame i).continuous
  have h : Continuous fun x => ((s.frame i x).transpose * s.frame i x)⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (hG.matrix_det.inv₀ (s.independent i)).smul hG.matrix_adjugate
  exact h.matrix_mul (s.frame i).continuous.matrix_transpose

def cocycle (s : FrameSimplex q d n) : LinearBarSimplex d n := fun i j =>
  ⟨fun x => leftInverse (s.frame j x) * s.frame i x,
    (s.continuous_leftInverse j).matrix_mul (s.frame i).continuous⟩

theorem isLinearBarSimplex_cocycle (s : FrameSimplex q d n) : IsLinearBarSimplex s.cocycle := by
  refine ⟨fun i x => leftInverse_mul (s.independent i x), fun i j l x => ?_⟩
  change leftInverse (s.frame l x) * s.frame i x =
    (leftInverse (s.frame l x) * s.frame j x) * (leftInverse (s.frame j x) * s.frame i x)
  symm
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (s.frame j x), s.spans j l x,
    Matrix.mul_assoc (s.frame l x), ← Matrix.mul_assoc, leftInverse_mul (s.independent l x),
    Matrix.one_mul]

def restrict (f : m ⟶ n) (s : FrameSimplex q d n) : FrameSimplex q d m where
  frame i := (s.frame (f i)).comp (weightMap f)
  independent i x := s.independent (f i) (weightMap f x)
  spans i j x := s.spans (f i) (f j) (weightMap f x)

theorem linearRestricts_cocycle (f : m ⟶ n) (s : FrameSimplex q d n) :
    LinearRestricts f s.cocycle (s.restrict f).cocycle :=
  fun _ _ _ => rfl

def mix (s s' : FrameSimplex q d n)
    (h : ∀ i j x, s.frame i x * leftInverse (s.frame i x) =
      s'.frame j x * leftInverse (s'.frame j x))
    (t : Fin (n.len+1) → Fin 2) : FrameSimplex q d n where
  frame i := if t i = 0 then s.frame i else s'.frame i
  independent i x := by
    split_ifs
    · exact s.independent i x
    · exact s'.independent i x
  spans i j x := by
    split_ifs
    · exact s.spans i j x
    · exact h i j x
    · exact (h j i x).symm
    · exact s'.spans i j x

end FrameSimplex

def frameNerve (q d : ℕ) : SSet.{0} where
  obj n := FrameSimplex q d n.unop
  map f := TypeCat.ofHom fun s => s.restrict f.unop
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro s
    apply FrameSimplex.extensionality
    funext i
    ext1 x
    change s.frame i (StdSimplex.map id x) = s.frame i x
    rw [StdSimplex.map_id]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro s
    apply FrameSimplex.extensionality
    funext i
    ext1 x
    change s.frame (f.unop (g.unop i)) (StdSimplex.map (f.unop ∘ g.unop) x) =
      s.frame (f.unop (g.unop i)) (StdSimplex.map f.unop (StdSimplex.map g.unop x))
    rw [StdSimplex.map_comp]

def frameCochain {j : ℕ} (c : LinearStableCochain j) : simplicialCochains (frameNerve q d) j :=
  fun s => c d (FrameSimplex.cocycle (n := ⦋j⦌) s)

theorem frameCochain_closed {j : ℕ} {c : LinearStableCochain j} (hc : IsLinearStableCocycle c) :
    simplicialCoboundary (frameCochain (q := q) (d := d) c) = 0 := by
  funext s
  let p : FrameSimplex q d ⦋j+1⦌ := s
  exact hc.2 d p.cocycle (fun i => (p.restrict (SimplexCategory.δ i)).cocycle)
    p.isLinearBarSimplex_cocycle
    (fun i => (p.restrict (SimplexCategory.δ i)).isLinearBarSimplex_cocycle)
    (fun i => p.linearRestricts_cocycle (SimplexCategory.δ i))

def frameHomotopy {S : SSet.{0}} (f g : S ⟶ frameNerve q d)
    (h : ∀ (n : SimplexCategoryᵒᵖ) (z : S.obj n) (i j : Fin (n.unop.len+1)) (x : Weight n.unop),
      (show FrameSimplex q d n.unop from f.app n z).frame i x *
          leftInverse ((show FrameSimplex q d n.unop from f.app n z).frame i x) =
        (show FrameSimplex q d n.unop from g.app n z).frame j x *
          leftInverse ((show FrameSimplex q d n.unop from g.app n z).frame j x)) :
    SSet.Homotopy f g where
  h :=
    { app := fun n => TypeCat.ofHom fun z =>
        FrameSimplex.mix (f.app n z.1) (g.app n z.1) (h n z.1) (SSet.stdSimplex.asOrderHom z.2)
      naturality := fun n l a => by
        apply ConcreteCategory.hom_ext
        intro z
        have hf : f.app l (S.map a z.1) = (frameNerve q d).map a (f.app n z.1) :=
          ConcreteCategory.congr_hom (f.naturality a) z.1
        have hg : g.app l (S.map a z.1) = (frameNerve q d).map a (g.app n z.1) :=
          ConcreteCategory.congr_hom (g.naturality a) z.1
        apply FrameSimplex.extensionality
        funext i
        change (if SSet.stdSimplex.asOrderHom z.2 (a.unop i) = 0 then
              (show FrameSimplex q d l.unop from f.app l (S.map a z.1)).frame i
            else (show FrameSimplex q d l.unop from g.app l (S.map a z.1)).frame i) =
          (if SSet.stdSimplex.asOrderHom z.2 (a.unop i) = 0 then
              (show FrameSimplex q d n.unop from f.app n z.1).frame (a.unop i)
            else (show FrameSimplex q d n.unop from g.app n z.1).frame (a.unop i)).comp
              (weightMap a.unop)
        rw [hf, hg]
        split_ifs <;> rfl }
  h₀ := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro z
    apply FrameSimplex.extensionality
    funext i
    change (if (0 : Fin 2) = 0 then (show FrameSimplex q d n.unop from f.app n z).frame i
      else (show FrameSimplex q d n.unop from g.app n z).frame i) = _
    rw [ite_eq_left rfl]
    rfl
  h₁ := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro z
    apply FrameSimplex.extensionality
    funext i
    change (if (1 : Fin 2) = 0 then (show FrameSimplex q d n.unop from f.app n z).frame i
      else (show FrameSimplex q d n.unop from g.app n z).frame i) = _
    rw [ite_eq_right (by decide)]
    rfl
  rel := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    exact x.1.property.elim

def planeCover (w : OrientedPlane q k) : Set (OrientedPlane q k) :=
  {P | ‖P.projection - w.projection‖ < 1 / 2}

theorem isOpen_planeCover (w : OrientedPlane q k) : IsOpen (planeCover w) :=
  isOpen_lt (continuous_planeProjection.sub continuous_const).norm continuous_const

theorem mem_planeCover (w : OrientedPlane q k) : w ∈ planeCover w := by
  change ‖w.projection - w.projection‖ < 1 / 2
  rw [sub_self, norm_zero]
  exact one_half_pos

theorem univ_subset_iUnion_planeCover :
    (univ : Set (OrientedPlane q k)) ⊆ ⋃ w, planeCover w :=
  fun w _ => mem_iUnion.mpr ⟨w, mem_planeCover w⟩

abbrev planeSmall (q k : ℕ) : (TopCat.toSSet.obj (TopCat.of (OrientedPlane q k))).Subcomplex :=
  smallSingularSubcomplex (TopCat.of (OrientedPlane q k)) planeCover

def complementFrame (hq : q = k + d) (w : OrientedPlane q k) : Matrix (Fin q) (Fin d) ℝ :=
  (exists_complementFrame hq w).choose

theorem complementFrame_independent (hq : q = k + d) (P z w : OrientedPlane q k)
    (hP : P ∈ planeCover w) (hz : z ∈ planeCover w) :
    ((complementMatrix P * complementFrame hq z).transpose *
      (complementMatrix P * complementFrame hq z)).det ≠ 0 := by
  obtain ⟨hB, hB'⟩ := (exists_complementFrame hq z).choose_spec
  change (complementFrame hq z).transpose * complementFrame hq z = 1 at hB
  change complementFrame hq z * (complementFrame hq z).transpose = complementMatrix z at hB'
  refine det_gram_ne_zero _ fun v hv => ?_
  let B := complementFrame hq z
  let x : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 (B *ᵥ v)
  rw [← mulVec_mulVec, complementMatrix_mulVec, sub_eq_zero] at hv
  have hPx : P.projection x = x := PiLp.ext fun i => (congrFun hv i).symm
  have hzB : complementMatrix z *ᵥ (B *ᵥ v) = B *ᵥ v := by
    rw [← hB', ← mulVec_mulVec, mulVec_mulVec (v := v), hB, one_mulVec]
  rw [complementMatrix_mulVec, sub_eq_self] at hzB
  have hzx : z.projection x = 0 := PiLp.ext fun i => congrFun hzB i
  have hn : ‖P.projection - z.projection‖ < 1 := by
    have h := norm_sub_le_norm_sub_add_norm_sub P.projection w.projection z.projection
    rw [norm_sub_rev w.projection] at h
    change ‖P.projection - w.projection‖ < 1 / 2 at hP
    change ‖z.projection - w.projection‖ < 1 / 2 at hz
    linarith
  have hx : x = 0 := by
    by_contra hx
    have h := (P.projection - z.projection).le_opNorm x
    rw [_root_.sub_apply, hPx, hzx, sub_zero] at h
    have h' := mul_lt_mul_of_pos_right hn (norm_pos_iff.mpr hx)
    rw [one_mul] at h'
    exact (h.trans_lt h').false
  have hBv : B *ᵥ v = 0 := congrArg WithLp.ofLp hx
  have h := congrArg (B.transpose *ᵥ ·) hBv
  change B.transpose *ᵥ (B *ᵥ v) = B.transpose *ᵥ 0 at h
  rwa [mulVec_mulVec, hB, one_mulVec, mulVec_zero] at h

def planeFrameSimplex (hq : q = k + d) {n : SimplexCategory}
    (s : (planeSmall q k).obj (op n)) : FrameSimplex q d n :=
  let p : C(Weight n, OrientedPlane q k) :=
    (TopCat.of (OrientedPlane q k)).toSSetObjEquiv (op n) s.val
  have hp : ∃ w, range p ⊆ planeCover w := s.property
  have hind : ∀ (i : Fin (n.len+1)) (x : Weight n),
      ((complementMatrix (p x) * complementFrame hq (p (StdSimplex.single i))).transpose *
        (complementMatrix (p x) * complementFrame hq (p (StdSimplex.single i)))).det ≠ 0 :=
    fun _ x => hp.elim fun w hw => complementFrame_independent hq _ _ w
      (hw (mem_range_self x)) (hw (mem_range_self _))
  have hspan : ∀ (i : Fin (n.len+1)) (x : Weight n),
      (complementMatrix (p x) * complementFrame hq (p (StdSimplex.single i))) *
        leftInverse (complementMatrix (p x) * complementFrame hq (p (StdSimplex.single i))) =
        complementMatrix (p x) := fun i x => by
    refine mul_leftInverse_eq_complement hq _ ?_ (hind i x)
    obtain ⟨B, _, hB'⟩ := exists_complementFrame hq (p x)
    rw [← Matrix.mul_assoc]
    congr 1
    induction p x using Quotient.inductionOn with
    | h A =>
      change (1 - A.1 * A.1.transpose) * (1 - A.1 * A.1.transpose) = 1 - A.1 * A.1.transpose
      have e : A.1 * A.1.transpose * (A.1 * A.1.transpose) = A.1 * A.1.transpose := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc A.1.transpose, A.2, Matrix.one_mul]
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, e, sub_self, sub_zero]
  { frame := fun i => ⟨fun x => complementMatrix (p x) * complementFrame hq (p (StdSimplex.single i)),
      (continuous_complementMatrix.comp p.continuous).matrix_mul continuous_const⟩
    independent := hind
    spans := fun i j x => (hspan i x).trans (hspan j x).symm }

theorem planeFrameSimplex_projector (hq : q = k + d) {n : SimplexCategory}
    (s : (planeSmall q k).obj (op n)) (i : Fin (n.len+1)) (x : Weight n) :
    (planeFrameSimplex hq s).frame i x * leftInverse ((planeFrameSimplex hq s).frame i x) =
      complementMatrix ((TopCat.of (OrientedPlane q k)).toSSetObjEquiv (op n) s.val x) := by
  refine mul_leftInverse_eq_complement hq _ ?_ ((planeFrameSimplex hq s).independent i x)
  obtain ⟨B, hB, hB'⟩ := exists_complementFrame hq
    ((TopCat.of (OrientedPlane q k)).toSSetObjEquiv (op n) s.val x)
  have e : complementMatrix ((TopCat.of (OrientedPlane q k)).toSSetObjEquiv (op n) s.val x) *
      complementMatrix ((TopCat.of (OrientedPlane q k)).toSSetObjEquiv (op n) s.val x) =
      complementMatrix ((TopCat.of (OrientedPlane q k)).toSSetObjEquiv (op n) s.val x) := by
    rw [← hB', Matrix.mul_assoc B, ← Matrix.mul_assoc B.transpose, hB, Matrix.one_mul]
  exact (Matrix.mul_assoc _ _ _).symm.trans (congrArg (· * complementFrame hq
    ((TopCat.of (OrientedPlane q k)).toSSetObjEquiv (op n) s.val (StdSimplex.single i))) e)

def planeFrames (hq : q = k + d) : (planeSmall q k : SSet.{0}) ⟶ frameNerve q d where
  app n := TypeCat.ofHom fun s => planeFrameSimplex hq (n := n.unop) s
  naturality n l a := by
    apply ConcreteCategory.hom_ext
    intro s
    apply FrameSimplex.extensionality
    funext i
    ext1 x
    let p : C(Weight n.unop, OrientedPlane q k) :=
      (TopCat.of (OrientedPlane q k)).toSSetObjEquiv n s.val
    have e (y : Weight l.unop) :
        (TopCat.of (OrientedPlane q k)).toSSetObjEquiv l
          ((TopCat.toSSet.obj (TopCat.of (OrientedPlane q k))).map a s.val) y =
          p (weightMap a.unop y) :=
      TopCat.toSSetObjEquiv_naturality_apply a.unop s.val y
    change complementMatrix ((TopCat.of (OrientedPlane q k)).toSSetObjEquiv l
          ((TopCat.toSSet.obj (TopCat.of (OrientedPlane q k))).map a s.val) x) *
        complementFrame hq ((TopCat.of (OrientedPlane q k)).toSSetObjEquiv l
          ((TopCat.toSSet.obj (TopCat.of (OrientedPlane q k))).map a s.val) (StdSimplex.single i)) =
      complementMatrix (p (weightMap a.unop x)) *
        complementFrame hq (p (StdSimplex.single (a.unop i)))
    rw [e, e]
    rw [show weightMap a.unop (StdSimplex.single i) = StdSimplex.single (a.unop i) from
      StdSimplex.map_single _ _]

def planeTangentClass (hq : q = k + d) {j : ℕ} (c : LinearStableCochain j) :
    rationalCohomology (TopCat.of (OrientedPlane q k)) j :=
  (smallSingularSubcomplexHomologyIso (T := TopCat.of (OrientedPlane q k)) planeCover
    isOpen_planeCover univ_subset_iUnion_planeCover j).toLinearEquiv.symm.dualMap
      (simplicialClassPullback (planeFrames hq) j
        (simplicialFreeCohomologyClass (frameCochain c)))

section Tangent

variable {m : ℕ} {M : ClosedOrientedManifold.{0} (m+1)}
  (T : TubularEmbedding M.space (m+1) q)

theorem complement_mul_chartDerivative (γ : OrientedPlane q k) (z : M.space)
    (hγ : γ.projection = T.normalProjection (T.embed z))
    {e : OpenPartialHomeomorph M.space (Fin (m+1) → ℝ)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin (m+1) → ℝ) ∞ M.space) (hz : z ∈ e.source) :
    complementMatrix γ * LinearMap.toMatrix' (T.chartDerivative e z).toLinearMap =
      LinearMap.toMatrix' (T.chartDerivative e z).toLinearMap := by
  refine ext_of_mulVec_single fun l => ?_
  rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, complementMatrix_mulVec, sub_eq_self, hγ]
  have h : (T.chartDerivative e z) (Pi.single l 1) ∈
      LinearMap.range (fderiv ℝ T.retraction (T.embed z)).toLinearMap := by
    rw [← T.range_chartDerivative he hz]
    exact ⟨_, rfl⟩
  obtain ⟨u, hu⟩ := h
  have e' : WithLp.toLp 2 ((T.chartDerivative e z) (Pi.single l 1)) =
      T.derivative (T.embed z) (WithLp.toLp 2 u) :=
    congrArg (WithLp.toLp 2) hu.symm
  change (T.normalProjection (T.embed z)
    (WithLp.toLp 2 ((T.chartDerivative e z) (Pi.single l 1)))).ofLp = 0
  rw [e', T.normalProjection_derivative]
  rfl

theorem exists_tangentCover [IsManifold 𝓘(ℝ, Fin (m+1) → ℝ) ∞ M.space]
    (γ : C(M.space, OrientedPlane q k)) (T : TubularEmbedding M.space (m+1) q) :
    ∃ C : TangentChartCover M, (∀ x, IsSmoothChart M (C.charts x)) ∧
      ∀ y, ∃ w, γ '' C.U y ⊆ planeCover w := by
  have : TopologicalSpace.MetrizableSpace M.space := T.isEmbedding.metrizableSpace
  obtain ⟨D⟩ := exists_smoothChartCover M.space (m+1)
  have h (y : M.space) : ∃ z, y ∈ D.U z := mem_iUnion.mp (D.covers (mem_univ y))
  choose p hp using h
  refine ⟨⟨fun y => D.U (p y) ∩ γ ⁻¹' planeCover (γ y),
    fun y => (D.open_U _).inter ((isOpen_planeCover _).preimage γ.continuous),
    fun y _ => mem_iUnion.mpr ⟨y, hp y, mem_planeCover _⟩, D.charts,
    fun x y hx => inter_subset_left.trans (D.chart_contains x (p y) hx.1)⟩,
    D.smooth, fun y => ⟨γ y, image_subset_iff.mpr inter_subset_right⟩⟩

variable (C : TangentChartCover M) (hC : ∀ x, IsSmoothChart M (C.charts x))

def tangentChartSimplex {n : SimplexCategory} (s : C.small.obj (op n)) :
    SmoothChartSimplex M.space (m+1) n where
  simplex := s.val
  charts := (C.chartSimplex s).charts
  smooth _ := hC _
  image_mem := (C.chartSimplex s).image_mem

theorem continuous_toMatrix_chartDerivative {n : SimplexCategory}
    (p : SmoothChartSimplex M.space (m+1) n) (i : Fin (n.len+1)) :
    Continuous fun x => LinearMap.toMatrix' (T.chartDerivative (p.charts i) (p.point x)).toLinearMap := by
  have hc : Continuous fun x => p.charts i (p.point x) :=
    (p.charts i).continuousOn.comp_continuous p.continuous_point (p.image_mem i)
  have h : Continuous fun x => T.chartDerivative (p.charts i) (p.point x) :=
    ((T.contDiffOn_embed_symm (p.smooth i)).continuousOn_fderiv_of_isOpen
      (p.charts i).open_target (by simp)).comp_continuous hc
        fun x => (p.charts i).map_source (p.image_mem i x)
  exact (LinearMap.toMatrix'.toLinearMap ∘ₗ ContinuousLinearMap.coeLM
    ℝ).continuous_of_finiteDimensional.comp h

theorem independent_chartDerivative {n : SimplexCategory}
    (p : SmoothChartSimplex M.space (m+1) n) (i : Fin (n.len+1)) (x : Weight n) :
    ((LinearMap.toMatrix' (T.chartDerivative (p.charts i) (p.point x)).toLinearMap).transpose *
      LinearMap.toMatrix' (T.chartDerivative (p.charts i) (p.point x)).toLinearMap).det ≠ 0 := by
  refine det_gram_ne_zero _ fun v hv => ?_
  rw [LinearMap.toMatrix'_mulVec] at hv
  exact T.injective_chartDerivative (p.smooth i) (p.image_mem i x) (hv.trans (map_zero _).symm)

variable (γ : C(M.space, OrientedPlane q k))
  (hγ : ∀ x, (γ x).projection = T.normalProjection (T.embed x)) (hq : q = k + (m+1))

def tangentFrameSimplex {n : SimplexCategory} (s : C.small.obj (op n)) :
    FrameSimplex q (m+1) n :=
  let p := tangentChartSimplex C hC s
  have hspan : ∀ (i : Fin (n.len+1)) (x : Weight n),
      LinearMap.toMatrix' (T.chartDerivative (p.charts i) (p.point x)).toLinearMap *
        leftInverse (LinearMap.toMatrix' (T.chartDerivative (p.charts i) (p.point x)).toLinearMap) =
        complementMatrix (γ (p.point x)) := fun i x =>
    mul_leftInverse_eq_complement hq _
      (complement_mul_chartDerivative T _ _ (hγ _) (p.smooth i) (p.image_mem i x))
      (independent_chartDerivative T p i x)
  { frame := fun i => ⟨fun x => LinearMap.toMatrix' (T.chartDerivative (p.charts i) (p.point x)).toLinearMap,
      continuous_toMatrix_chartDerivative T p i⟩
    independent := independent_chartDerivative T p
    spans := fun i j x => (hspan i x).trans (hspan j x).symm }

theorem tangentFrameSimplex_projector {n : SimplexCategory} (s : C.small.obj (op n))
    (i : Fin (n.len+1)) (x : Weight n) :
    (tangentFrameSimplex T C hC γ hγ hq s).frame i x *
        leftInverse ((tangentFrameSimplex T C hC γ hγ hq s).frame i x) =
      complementMatrix (γ ((tangentChartSimplex C hC s).point x)) :=
  mul_leftInverse_eq_complement hq _
    (complement_mul_chartDerivative T _ _ (hγ _) ((tangentChartSimplex C hC s).smooth i)
      ((tangentChartSimplex C hC s).image_mem i x))
    ((tangentFrameSimplex T C hC γ hγ hq s).independent i x)

theorem cocycle_tangentFrameSimplex {n : SimplexCategory} (s : C.small.obj (op n)) :
    (tangentFrameSimplex T C hC γ hγ hq s).cocycle = (tangentChartSimplex C hC s).derivative := by
  let p := tangentChartSimplex C hC s
  funext i j
  ext1 x
  have h : T.chartDerivative (p.charts i) (p.point x) =
      (T.chartDerivative (p.charts j) (p.point x)).comp (p.derivativeMap i j x) := by
    have he : (T.embed ∘ (p.charts i).symm) =ᶠ[nhds (p.coordinate i x)]
        (T.embed ∘ (p.charts j).symm) ∘ (p.charts j ∘ (p.charts i).symm) := by
      filter_upwards [((p.charts i).symm.trans (p.charts j)).open_source.mem_nhds
        (p.coordinate_mem i j x)] with z hz
      rw [OpenPartialHomeomorph.trans_source] at hz
      change T.embed ((p.charts i).symm z) =
        T.embed ((p.charts j).symm (p.charts j ((p.charts i).symm z)))
      rw [(p.charts j).left_inv hz.2]
    have hv : (p.charts j ∘ (p.charts i).symm) (p.coordinate i x) = p.charts j (p.point x) := by
      change p.charts j ((p.charts i).symm (p.charts i (p.point x))) = _
      rw [(p.charts i).left_inv (p.point_mem i x)]
    change fderiv ℝ (T.embed ∘ (p.charts i).symm) (p.coordinate i x) = _
    rw [he.fderiv_eq, fderiv_comp _
      (hv ▸ T.differentiableAt_embed_symm (p.smooth j) (p.point_mem j x))
      (p.differentiableAt_transition i j x), hv]
    rfl
  have hm : LinearMap.toMatrix' (T.chartDerivative (p.charts i) (p.point x)).toLinearMap =
      LinearMap.toMatrix' (T.chartDerivative (p.charts j) (p.point x)).toLinearMap *
        LinearMap.toMatrix' (p.derivativeMap i j x).toLinearMap := by
    rw [h, ← LinearMap.toMatrix'_comp]
    rfl
  change leftInverse (LinearMap.toMatrix' (T.chartDerivative (p.charts j) (p.point x)).toLinearMap) *
      LinearMap.toMatrix' (T.chartDerivative (p.charts i) (p.point x)).toLinearMap =
    LinearMap.toMatrix' (p.derivativeMap i j x).toLinearMap
  rw [hm, ← Matrix.mul_assoc, leftInverse_mul (independent_chartDerivative T p j x), Matrix.one_mul]

def tangentFrames : (C.small : SSet.{0}) ⟶ frameNerve q (m+1) where
  app n := TypeCat.ofHom fun s => tangentFrameSimplex T C hC γ hγ hq (n := n.unop) s
  naturality n l a := by
    apply ConcreteCategory.hom_ext
    intro s
    apply FrameSimplex.extensionality
    funext i
    ext1 x
    have hs : tangentChartSimplex C hC (n := l.unop) ((C.small : SSet.{0}).map a s) =
        (tangentChartSimplex C hC (n := n.unop) s).restrict a.unop :=
      SmoothChartSimplex.extensionality _ _ rfl
        (congrArg TangentChartSimplex.charts (C.chartSimplex_natural a.unop s))
    change LinearMap.toMatrix' (T.chartDerivative
        ((tangentChartSimplex C hC (n := l.unop) ((C.small : SSet.{0}).map a s)).charts i)
        ((tangentChartSimplex C hC (n := l.unop) ((C.small : SSet.{0}).map a s)).point x)).toLinearMap =
      LinearMap.toMatrix' (T.chartDerivative
        ((tangentChartSimplex C hC (n := n.unop) s).charts (a.unop i))
        ((tangentChartSimplex C hC (n := n.unop) s).point (weightMap a.unop x))).toLinearMap
    rw [hs, SmoothChartSimplex.point_restrict]
    rfl

end Tangent

theorem isSmoothTangentPullback_gaussMap {m : ℕ} (M : ClosedOrientedManifold.{0} (m+1))
    [IsManifold 𝓘(ℝ, Fin (m+1) → ℝ) ∞ M.space]
    (T : TubularEmbedding M.space (m+1) q) (γ : C(M.space, OrientedPlane q k))
    (hγ : ∀ x, (γ x).projection = T.normalProjection (T.embed x)) (hq : q = k + (m+1))
    (j : ℕ) {c : LinearStableCochain (j+1)} (hc : IsLinearStableCocycle c) :
    IsSmoothTangentPullback M j c
      (rationalCohomologyMap (TopCat.ofHom γ : M.space ⟶ TopCat.of (OrientedPlane q k)) (j+1)
        (planeTangentClass hq c)) := by
  obtain ⟨b, hb⟩ := rationalCohomologyClass_surjective M.space (j+1)
    (rationalCohomologyMap (TopCat.ofHom γ : M.space ⟶ TopCat.of (OrientedPlane q k)) (j+1)
      (planeTangentClass hq c))
  obtain ⟨C, hC, hγC⟩ := exists_tangentCover γ T
  refine ⟨b, hb, C, hC, ?_⟩
  let γS : (C.small : SSet.{0}) ⟶ planeSmall q k :=
    smallSingularSubcomplex_map (TopCat.ofHom γ : M.space ⟶ TopCat.of (OrientedPlane q k))
      C.U planeCover hγC
  let f := tangentFrames T C hC γ hγ hq
  let g := γS ≫ planeFrames hq
  let θ := simplicialFreeCohomologyClass (frameCochain (q := q) (d := m+1) c)
  have hfg : SSet.Homotopy f g := frameHomotopy f g fun n s i l x =>
    (tangentFrameSimplex_projector T C hC γ hγ hq s i x).trans
      (planeFrameSimplex_projector hq (γS.app n s) l x).symm
  have h1 : (C.homologyIso (j+1)).toLinearEquiv.dualMap
      (rationalCohomologyMap (TopCat.ofHom γ : M.space ⟶ TopCat.of (OrientedPlane q k)) (j+1)
        (planeTangentClass hq c)) = simplicialClassPullback f (j+1) θ := by
    apply LinearMap.ext
    intro z
    have hmap := ConcreteCategory.congr_hom (smallSingularSubcomplexHomologyIso_map
      (TopCat.ofHom γ : M.space ⟶ TopCat.of (OrientedPlane q k)) C.U planeCover C.open_U C.covers
      isOpen_planeCover univ_subset_iUnion_planeCover hγC (j+1)) z
    change planeTangentClass hq c (rationalHomologyMap
        (TopCat.ofHom γ : M.space ⟶ TopCat.of (OrientedPlane q k)) (j+1)
        ((C.homologyIso (j+1)).hom z)) = _
    have e : rationalHomologyMap (TopCat.ofHom γ : M.space ⟶ TopCat.of (OrientedPlane q k)) (j+1)
        ((C.homologyIso (j+1)).hom z) =
        (smallSingularSubcomplexHomologyIso (T := TopCat.of (OrientedPlane q k)) planeCover
          isOpen_planeCover univ_subset_iUnion_planeCover (j+1)).toLinearEquiv
            (homologyMap (freeSimplicialComplexMap γS) (j+1) z) := hmap.symm
    rw [e]
    change simplicialClassPullback (planeFrames hq) (j+1) θ
      ((smallSingularSubcomplexHomologyIso (T := TopCat.of (OrientedPlane q k)) planeCover
          isOpen_planeCover univ_subset_iUnion_planeCover (j+1)).toLinearEquiv.symm
        ((smallSingularSubcomplexHomologyIso (T := TopCat.of (OrientedPlane q k)) planeCover
          isOpen_planeCover univ_subset_iUnion_planeCover (j+1)).toLinearEquiv
            (homologyMap (freeSimplicialComplexMap γS) (j+1) z))) = _
    rw [LinearEquiv.symm_apply_apply, simplicialClassPullback_apply_homology,
      simplicialClassPullback_apply_homology, freeSimplicialHomologyMap_homotopy hfg]
    have hcomp : homologyMap (freeSimplicialComplexMap g) (j+1) =
        homologyMap (freeSimplicialComplexMap γS) (j+1) ≫
          homologyMap (freeSimplicialComplexMap (planeFrames hq)) (j+1) := by
      rw [show g = γS ≫ planeFrames hq from rfl, freeSimplicialComplexMap_comp_exact,
        homologyMap_comp]
    exact congrArg θ (ConcreteCategory.congr_hom hcomp z).symm
  have h2 : simplicialFreeCohomologyClass (cochainPullback C.small.ι
      (simplicialCochainValues (TopCat.toSSet.obj M.space) (j+1) b.1)) =
      simplicialFreeCohomologyClass (cochainPullback f (frameCochain c)) := by
    rw [C.cocycleClass_pullback, hb, h1]
    exact simplicialClassPullback_classes f _ (frameCochain_closed hc)
  obtain ⟨corr, hcorr⟩ := exists_coboundary_of_equal_simplicialClass _ _
    (cochainPullback_cocycle C.small.ι _ (rationalCocycle_values_closed M.space (j+1) b))
    (cochainPullback_cocycle f _ (frameCochain_closed hc)) h2
  refine ⟨corr, fun s g' _ htan => ?_⟩
  have e : g' = (tangentChartSimplex C hC s).derivative := by
    funext i l
    ext1 x
    refine ext_of_mulVec_single fun a => ?_
    rw [(tangentChartSimplex C hC s).derivative_mulVec]
    exact htan i l x _
  have h3 := congrFun hcorr s
  change simplicialCochainValues (TopCat.toSSet.obj M.space) (j+1) b.1 s.val -
    c (m+1) (tangentFrameSimplex T C hC γ hγ hq s).cocycle = _ at h3
  rw [e, ← cocycle_tangentFrameSimplex T C hC γ hγ hq]
  exact h3

end Novikov
