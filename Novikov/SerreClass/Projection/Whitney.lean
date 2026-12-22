module

public import Novikov.GaussMapClasses
public import Novikov.SerreClass.PlaneStable
public import Novikov.SingularProductKunneth
public import Novikov.ProjectiveProductPontryagin
public import Novikov.FiberLinear
public import Novikov.SerreClass.Projection.WhitneyUniversal

@[expose] public section

noncomputable section

open Set Function CategoryTheory Opposite Matrix InnerProductSpace TensorProduct
open Novikov.PontryaginDef
open scoped Topology Simplicial

open Convexity

namespace Novikov.Serre

variable {q k d : ℕ}

theorem mul_eq_of_columns {a m : ℕ} {P : Matrix (Fin a) (Fin a) ℝ} {M : Matrix (Fin a) (Fin m) ℝ}
    {v : Fin m → EuclideanSpace ℝ (Fin a)}
    (h : Submodule.span ℝ (range v) = Submodule.span ℝ (range (matrixColumns M)))
    (hM : P * M = M) (j : Fin m) : P *ᵥ (v j).ofLp = (v j).ofLp := by
  have m : v j ∈ Submodule.span ℝ (range (matrixColumns M)) :=
    h ▸ Submodule.subset_span (mem_range_self j)
  refine Submodule.span_induction (p := fun w _ => P *ᵥ w.ofLp = w.ofLp) ?_ ?_ ?_ ?_ m
  · rintro _ ⟨l,rfl⟩
    refine funext fun i => ?_
    exact congrFun₂ hM i l
  · exact mulVec_zero P
  · intro x y _ _ hx hy
    rw [WithLp.ofLp_add,mulVec_add,hx,hy]
  · intro r x _ hx
    rw [WithLp.ofLp_smul,mulVec_smul,hx]

theorem gram_eq_of_fixed {a m : ℕ} {P : Matrix (Fin a) (Fin a) ℝ} {B : Matrix (Fin a) (Fin m) ℝ}
    (idem : P * P = P) (sym : Pᵀ = P) (orth : Bᵀ * B = 1) (fixed : P * B = B)
    (rank : P.trace = m) : B * Bᵀ = P := by
  have bp : Bᵀ * P = Bᵀ := by
    have h := congrArg transpose fixed
    rwa [transpose_mul,sym] at h
  set Q := P - B * Bᵀ with hQ
  have qt : Qᵀ = Q := by rw [hQ,transpose_sub,transpose_mul,transpose_transpose,sym]
  have qq : Q * Q = Q := by
    have e1 : P * (B * Bᵀ) = B * Bᵀ := by rw [← Matrix.mul_assoc,fixed]
    have e2 : B * Bᵀ * P = B * Bᵀ := by rw [Matrix.mul_assoc,bp]
    have e3 : B * Bᵀ * (B * Bᵀ) = B * Bᵀ := by
      rw [Matrix.mul_assoc,← Matrix.mul_assoc Bᵀ,orth,Matrix.one_mul]
    rw [hQ,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,idem,e1,e2,e3,sub_self,sub_zero]
  have tr : Q.trace = 0 := by
    rw [hQ,trace_sub,trace_mul_comm,orth,trace_one,Fintype.card_fin,rank,sub_self]
  have q0 : Q = 0 := by
    refine trace_conjTranspose_mul_self_eq_zero_iff.mp ?_
    rw [conjTranspose_eq_transpose_of_trivial,qt,qq,tr]
  exact (sub_eq_zero.mp q0).symm

theorem complementMatrix_facts (hq : q = k+d) (w : OrientedPlane q k) :
    complementMatrix w * complementMatrix w = complementMatrix w ∧
      (complementMatrix w)ᵀ = complementMatrix w ∧ (complementMatrix w).trace = d := by
  obtain ⟨A,rfl⟩ := Quotient.mk_surjective w
  have i : A.1 * A.1ᵀ * (A.1 * A.1ᵀ) = A.1 * A.1ᵀ := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc A.1ᵀ,A.2,Matrix.one_mul]
  refine ⟨?_,?_,?_⟩
  · exact (IsIdempotentElem.one_sub i : IsIdempotentElem _)
  · change (1 - A.1 * A.1ᵀ)ᵀ = 1 - A.1 * A.1ᵀ
    rw [transpose_sub,transpose_one,transpose_mul,transpose_transpose]
  · change (1 - A.1 * A.1ᵀ).trace = (d:ℝ)
    rw [trace_sub,trace_one,trace_mul_comm,A.2,trace_one,Fintype.card_fin,Fintype.card_fin,hq]
    push_cast
    ring

def planeSide (hq : q = k+d) : C(OrientedPlane q k × Matrix (Fin q) (Fin d) ℝ, ℝ) where
  toFun p := Quotient.lift (fun A : Frame q k => (frameJoin hq A.1 p.2).det)
    (fun A B h => by
      obtain ⟨g,hg,e⟩ := h
      have m := frameJoin_mul_right hq A.1 p.2 g 1
      rw [Matrix.mul_one] at m
      rw [e,m,(mem_specialOrthogonalGroup_iff.mp hg).2,det_one,one_mul,mul_one]) p.1
  continuous_toFun := by
    have open2 := (isOpenQuotientMap_orientedPlane (q := q) (k := k)).prodMap
      (IsOpenQuotientMap.id (X := Matrix (Fin q) (Fin d) ℝ))
    refine open2.isQuotientMap.continuous_iff.mpr ?_
    change Continuous fun p : Frame q k × Matrix (Fin q) (Fin d) ℝ => (frameJoin hq p.1.1 p.2).det
    refine Continuous.matrix_det (Continuous.matrix_submatrix (continuous_matrix fun i j => ?_) _ _)
    cases j with
    | inl j => exact (continuous_subtype_val.comp continuous_fst).matrix_elem i j
    | inr j => exact continuous_snd.matrix_elem i j

theorem frame_transpose_complement (A : Frame q k) {F : Matrix (Fin q) (Fin d) ℝ}
    (h : complementMatrix (Quotient.mk (frameSetoid q k) A) * F = F) : A.1ᵀ * F = 0 := by
  rw [← h,← Matrix.mul_assoc]
  have z : A.1ᵀ * complementMatrix (Quotient.mk (frameSetoid q k) A) = 0 := by
    change A.1ᵀ * (1 - A.1 * A.1ᵀ) = 0
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,A.2,Matrix.one_mul,sub_self]
  rw [z,Matrix.zero_mul]

theorem planeSide_square (hq : q = k+d) (w : OrientedPlane q k) (F : Matrix (Fin q) (Fin d) ℝ)
    (orth : Fᵀ * F = 1) (fixed : complementMatrix w * F = F) :
    planeSide hq (w,F) * planeSide hq (w,F) = 1 := by
  obtain ⟨A,rfl⟩ := Quotient.mk_surjective w
  have o := frameJoin_orthogonal hq A ⟨F,orth⟩ (frame_transpose_complement A fixed)
  have e := congrArg det o
  rw [det_mul,det_transpose,det_one] at e
  exact e

def columnSign (d : ℕ) (ε : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  diagonal fun j => if (j:ℕ) = 0 then ε else 1

theorem columnSign_square {ε : ℝ} (h : ε * ε = 1) : columnSign d ε * columnSign d ε = 1 := by
  rw [columnSign,diagonal_mul_diagonal,← diagonal_one]
  refine congrArg _ (funext fun j => ?_)
  split_ifs
  · exact h
  · exact one_mul 1

def orientedFrame (hq : q = k+d) (w : OrientedPlane q k) : Matrix (Fin q) (Fin d) ℝ :=
  complementFrame hq w * columnSign d (planeSide hq (w,complementFrame hq w))

theorem complementFrame_facts (hq : q = k+d) (w : OrientedPlane q k) :
    (complementFrame hq w)ᵀ * complementFrame hq w = 1 ∧
      complementFrame hq w * (complementFrame hq w)ᵀ = complementMatrix w ∧
      complementMatrix w * complementFrame hq w = complementFrame hq w := by
  obtain ⟨o,p⟩ := (exists_complementFrame hq w).choose_spec
  change (complementFrame hq w)ᵀ * complementFrame hq w = 1 at o
  change complementFrame hq w * (complementFrame hq w)ᵀ = complementMatrix w at p
  refine ⟨o,p,?_⟩
  rw [← p,Matrix.mul_assoc,o,Matrix.mul_one]

theorem orientedFrame_facts (hq : q = k+d) (w : OrientedPlane q k) :
    (orientedFrame hq w)ᵀ * orientedFrame hq w = 1 ∧
      complementMatrix w * orientedFrame hq w = orientedFrame hq w ∧
      (0 < d → planeSide hq (w,orientedFrame hq w) = 1) := by
  obtain ⟨o,-,f⟩ := complementFrame_facts hq w
  have ε := planeSide_square hq w _ o f
  set s := planeSide hq (w,complementFrame hq w) with hs
  have dt : (columnSign d s)ᵀ = columnSign d s := diagonal_transpose _
  refine ⟨?_,?_,fun d0 => ?_⟩
  · change (complementFrame hq w * columnSign d s)ᵀ * (complementFrame hq w * columnSign d s) = 1
    rw [transpose_mul,dt,Matrix.mul_assoc,← Matrix.mul_assoc (complementFrame hq w)ᵀ,o,
      Matrix.one_mul,columnSign_square ε]
  · change complementMatrix w * (complementFrame hq w * columnSign d s) = _
    rw [← Matrix.mul_assoc,f]
    rfl
  · have det : (columnSign d s).det = s := by
      obtain ⟨m,rfl⟩ : ∃ m, d = m+1 := ⟨d-1,by omega⟩
      rw [columnSign,det_diagonal,Fin.prod_univ_succ]
      simp
    have side : planeSide hq (w,complementFrame hq w * columnSign d s) = s * s := by
      obtain ⟨A,hA⟩ := Quotient.mk_surjective w
      have v : ∀ F, planeSide hq (w,F) = (frameJoin hq A.1 F).det := fun F => by
        rw [← hA]
        rfl
      have m := frameJoin_mul_right hq A.1 (complementFrame hq w) 1 (columnSign d s)
      rw [Matrix.mul_one,det_one,one_mul,det] at m
      rw [v,m,← v,← hs]
    exact side.trans ε

section Simplex

variable (hq : q = k+d) {n : SimplexCategory} (s : (planeSmall q k).obj (op n))

def simplexPlane : C(Weight n, OrientedPlane q k) :=
  (TopCat.of (OrientedPlane q k)).toSSetObjEquiv (op n) s.val

def vertexPlane (i : Fin (n.len+1)) : OrientedPlane q k :=
  simplexPlane s (StdSimplex.single i)

def movedFrame (i : Fin (n.len+1)) (x : Weight n) : Matrix (Fin q) (Fin d) ℝ :=
  complementMatrix (simplexPlane s x) * orientedFrame hq (vertexPlane s i)

theorem movedFrame_eq (i : Fin (n.len+1)) (x : Weight n) :
    movedFrame hq s i x = (planeFrameSimplex hq s).frame i x *
      columnSign d (planeSide hq (vertexPlane s i,complementFrame hq (vertexPlane s i))) := by
  change complementMatrix (simplexPlane s x) *
      (complementFrame hq (vertexPlane s i) *
        columnSign d (planeSide hq (vertexPlane s i,complementFrame hq (vertexPlane s i)))) =
    complementMatrix (simplexPlane s x) * complementFrame hq (vertexPlane s i) *
      columnSign d (planeSide hq (vertexPlane s i,complementFrame hq (vertexPlane s i)))
  exact (Matrix.mul_assoc _ _ _).symm

theorem movedFrame_independent (i : Fin (n.len+1)) (x : Weight n) :
    LinearIndependent ℝ (matrixColumns (movedFrame hq s i x)) := by
  have ε : planeSide hq (vertexPlane s i,complementFrame hq (vertexPlane s i)) *
      planeSide hq (vertexPlane s i,complementFrame hq (vertexPlane s i)) = 1 := by
    obtain ⟨o,-,f⟩ := complementFrame_facts hq (vertexPlane s i)
    exact planeSide_square hq _ _ o f
  have ind := (planeFrameSimplex hq s).independent i x
  have det0 : ((movedFrame hq s i x)ᵀ * movedFrame hq s i x).det ≠ 0 := by
    rw [movedFrame_eq,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc
      ((planeFrameSimplex hq s).frame i x)ᵀ,det_mul,det_mul,det_transpose]
    have s0 : (columnSign d (planeSide hq (vertexPlane s i,
        complementFrame hq (vertexPlane s i)))).det ≠ 0 := by
      intro h
      have e := congrArg det (columnSign_square (d := d) ε)
      rw [det_mul,h,det_one,zero_mul] at e
      exact zero_ne_one e
    exact mul_ne_zero s0 (mul_ne_zero ind s0)
  refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
  have z : movedFrame hq s i x *ᵥ c = 0 := by
    refine funext fun a => ?_
    change ∑ j, movedFrame hq s i x a j * c j = 0
    have e := congrArg (fun v : EuclideanSpace ℝ (Fin q) => v a) hc
    simp only [WithLp.ofLp_sum,WithLp.ofLp_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      WithLp.ofLp_zero,Pi.zero_apply] at e
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) e
    exact mul_comm _ _
  have z' : ((movedFrame hq s i x)ᵀ * movedFrame hq s i x) *ᵥ c = 0 := by
    rw [← mulVec_mulVec,z,mulVec_zero]
  exact congrFun (eq_zero_of_mulVec_eq_zero det0 z')

def simplexFrame (i : Fin (n.len+1)) (x : Weight n) : Frame q d :=
  orthonormalize (movedFrame hq s i x) (movedFrame_independent hq s i x)

theorem continuous_simplexFrame (i : Fin (n.len+1)) :
    Continuous fun x => simplexFrame hq s i x :=
  continuous_orthonormalize _ ((continuous_complementMatrix.comp
    (simplexPlane s).continuous).matrix_mul continuous_const) _

theorem simplexFrame_facts (i : Fin (n.len+1)) (x : Weight n) :
    (simplexFrame hq s i x).1 * (simplexFrame hq s i x).1ᵀ =
        complementMatrix (simplexPlane s x) ∧
      complementMatrix (simplexPlane s x) * (simplexFrame hq s i x).1 =
        (simplexFrame hq s i x).1 := by
  obtain ⟨idem,sym,tr⟩ := complementMatrix_facts hq (simplexPlane s x)
  have span : Submodule.span ℝ (range (gramSchmidtNormed ℝ
      (matrixColumns (movedFrame hq s i x)))) =
      Submodule.span ℝ (range (matrixColumns (movedFrame hq s i x))) := by
    rw [span_gramSchmidtNormed_range,span_gramSchmidt]
  have fix : complementMatrix (simplexPlane s x) * movedFrame hq s i x = movedFrame hq s i x := by
    change complementMatrix _ * (complementMatrix _ * _) = complementMatrix _ * _
    rw [← Matrix.mul_assoc,idem]
  have fixed : complementMatrix (simplexPlane s x) * (simplexFrame hq s i x).1 =
      (simplexFrame hq s i x).1 := by
    refine Matrix.ext fun a j => ?_
    exact congrFun (mul_eq_of_columns span fix j) a
  exact ⟨gram_eq_of_fixed idem sym (simplexFrame hq s i x).2 fixed tr,fixed⟩

theorem simplexFrame_vertex (i : Fin (n.len+1)) :
    (simplexFrame hq s i (StdSimplex.single i)).1 = orientedFrame hq (vertexPlane s i) := by
  obtain ⟨o,f,-⟩ := orientedFrame_facts hq (vertexPlane s i)
  have e : movedFrame hq s i (StdSimplex.single i) = orientedFrame hq (vertexPlane s i) := f
  have ind : LinearIndependent ℝ (matrixColumns (orientedFrame hq (vertexPlane s i))) :=
    e ▸ movedFrame_independent hq s i (StdSimplex.single i)
  have key : ∀ (M : Matrix (Fin q) (Fin d) ℝ) (h : LinearIndependent ℝ (matrixColumns M)),
      M = orientedFrame hq (vertexPlane s i) → (orthonormalize M h).1 =
        orientedFrame hq (vertexPlane s i) := by
    intro M h hM
    subst hM
    exact congrArg Subtype.val (orthonormalize_frame ⟨_,o⟩ h)
  exact key _ _ e

theorem simplexFrame_side (d0 : 0 < d) (i : Fin (n.len+1)) (x : Weight n) :
    planeSide hq (simplexPlane s x,(simplexFrame hq s i x).1) = 1 := by
  let f : Weight n → ℝ := fun y => planeSide hq (simplexPlane s y,(simplexFrame hq s i y).1)
  have fc : Continuous f := (planeSide hq).continuous.comp ((simplexPlane s).continuous.prodMk
    (continuous_subtype_val.comp (continuous_simplexFrame hq s i)))
  have pm : ∀ y, f y = 1 ∨ f y = -1 := fun y => mul_self_eq_one_iff.mp
    (planeSide_square hq _ _ (simplexFrame hq s i y).2 (simplexFrame_facts hq s i y).2)
  have one : f (StdSimplex.single i) = 1 := by
    change planeSide hq (vertexPlane s i,(simplexFrame hq s i (StdSimplex.single i)).1) = 1
    rw [simplexFrame_vertex]
    exact (orientedFrame_facts hq _).2.2 d0
  have clopen : IsClopen {y | f y = 1} := by
    refine ⟨isClosed_eq fc continuous_const,?_⟩
    have e : {y | f y = 1} = {y | 0 < f y} := by
      ext y
      refine ⟨fun h => ?_,fun h => ?_⟩
      · change 0 < f y
        rw [show f y = 1 from h]
        exact one_pos
      · rcases pm y with c | c
        · exact c
        · change 0 < f y at h
          rw [c] at h
          linarith
    rw [e]
    exact isOpen_lt continuous_const fc
  have all : {y | f y = 1} = univ := clopen.eq_univ ⟨_,one⟩
  have m : x ∈ {y | f y = 1} := all ▸ mem_univ x
  exact m

def transition (i j : Fin (n.len+1)) (x : Weight n) : Matrix (Fin d) (Fin d) ℝ :=
  (simplexFrame hq s j x).1ᵀ * (simplexFrame hq s i x).1

theorem transition_mul (i j l : Fin (n.len+1)) (x : Weight n) :
    transition hq s j l x * transition hq s i j x = transition hq s i l x := by
  change (simplexFrame hq s l x).1ᵀ * (simplexFrame hq s j x).1 *
    ((simplexFrame hq s j x).1ᵀ * (simplexFrame hq s i x).1) = _
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (simplexFrame hq s j x).1,
    (simplexFrame_facts hq s j x).1,(simplexFrame_facts hq s i x).2]
  rfl

theorem transition_self (i : Fin (n.len+1)) (x : Weight n) : transition hq s i i x = 1 :=
  (simplexFrame hq s i x).2

theorem frame_transition (i j : Fin (n.len+1)) (x : Weight n) :
    (simplexFrame hq s j x).1 * transition hq s i j x = (simplexFrame hq s i x).1 := by
  change (simplexFrame hq s j x).1 *
    ((simplexFrame hq s j x).1ᵀ * (simplexFrame hq s i x).1) = _
  rw [← Matrix.mul_assoc,(simplexFrame_facts hq s j x).1,(simplexFrame_facts hq s i x).2]

theorem transition_orthogonal (i j : Fin (n.len+1)) (x : Weight n) :
    transition hq s i j x ∈ orthogonalGroup (Fin d) ℝ := by
  refine (mem_orthogonalGroup_iff' (Fin d) ℝ).mpr ?_
  change (transition hq s i j x)ᵀ * transition hq s i j x = 1
  have t : (transition hq s i j x)ᵀ = transition hq s j i x := by
    rw [transition,transpose_mul,transpose_transpose]
    rfl
  rw [t,transition_mul,transition_self]

theorem transition_det (i j : Fin (n.len+1)) (x : Weight n) : (transition hq s i j x).det = 1 := by
  rcases Nat.eq_zero_or_pos d with d0 | d0
  · have : IsEmpty (Fin d) := d0 ▸ Fin.isEmpty
    exact det_isEmpty
  obtain ⟨A,hA⟩ := Quotient.mk_surjective (simplexPlane s x)
  have v : ∀ F, planeSide hq (simplexPlane s x,F) = (frameJoin hq A.1 F).det := fun F => by
    rw [← hA]
    rfl
  have m := frameJoin_mul_right hq A.1 (simplexFrame hq s j x).1 1 (transition hq s i j x)
  rw [Matrix.mul_one,det_one,one_mul,frame_transition,← v,← v,simplexFrame_side hq s d0,
    simplexFrame_side hq s d0,one_mul] at m
  exact m.symm

def transitionSpecial (i j : Fin (n.len+1)) : C(SimplexWeight n, specialMatrices d) :=
  ⟨fun x => ⟨⟨transition hq s i j x,transition_orthogonal hq s i j x⟩,
      (mem_specialMatrices _).mpr (transition_det hq s i j x)⟩,
    (((continuous_subtype_val.comp (continuous_simplexFrame hq s j)).matrix_transpose.matrix_mul
      (continuous_subtype_val.comp (continuous_simplexFrame hq s i))).subtype_mk _).subtype_mk _⟩

def orientedSimplex : PontryaginDef.classifyingSimplex (specialMatrices d) n where
  obj _ := SingleObj.star _
  map {i j} _ := show C(SimplexWeight n, specialMatrices d) from transitionSpecial hq s i j
  map_id i := by
    change transitionSpecial hq s i i = (1 : C(SimplexWeight n, specialMatrices d))
    exact ContinuousMap.ext fun x => Subtype.ext (Subtype.ext (transition_self hq s i x))
  map_comp {i j l} _ _ := by
    change transitionSpecial hq s i l = transitionSpecial hq s j l * transitionSpecial hq s i j
    exact ContinuousMap.ext fun x =>
      Subtype.ext (Subtype.ext (transition_mul hq s i j l x).symm)

def orientedSimplexFrames : FrameSimplex q d n where
  frame i := ⟨fun x => (simplexFrame hq s i x).1,
    continuous_subtype_val.comp (continuous_simplexFrame hq s i)⟩
  independent i x := by
    change ((simplexFrame hq s i x).1ᵀ * (simplexFrame hq s i x).1).det ≠ 0
    rw [(simplexFrame hq s i x).2,det_one]
    exact one_ne_zero
  spans i j x := by
    have l : ∀ i, leftInverse (simplexFrame hq s i x).1 = (simplexFrame hq s i x).1ᵀ := fun i => by
      rw [leftInverse,(simplexFrame hq s i x).2,inv_one,Matrix.one_mul]
    change (simplexFrame hq s i x).1 * leftInverse (simplexFrame hq s i x).1 =
      (simplexFrame hq s j x).1 * leftInverse (simplexFrame hq s j x).1
    rw [l,l,(simplexFrame_facts hq s i x).1,(simplexFrame_facts hq s j x).1]

theorem orientedSimplexFrames_projector (i : Fin (n.len+1)) (x : Weight n) :
    (orientedSimplexFrames hq s).frame i x * leftInverse ((orientedSimplexFrames hq s).frame i x) =
      complementMatrix (simplexPlane s x) := by
  have l : leftInverse (simplexFrame hq s i x).1 = (simplexFrame hq s i x).1ᵀ := by
    rw [leftInverse,(simplexFrame hq s i x).2,inv_one,Matrix.one_mul]
  change (simplexFrame hq s i x).1 * leftInverse (simplexFrame hq s i x).1 = _
  rw [l,(simplexFrame_facts hq s i x).1]

theorem orientedSimplexFrames_cocycle :
    (orientedSimplexFrames hq s).cocycle =
      linearMatrices (n := n) ((monoidClassifyingMap (specialToLinear d)).app (op n)
        (orientedSimplex hq s)) := by
  funext i j
  apply ContinuousMap.ext
  intro x
  have l : leftInverse (simplexFrame hq s j x).1 = (simplexFrame hq s j x).1ᵀ := by
    rw [leftInverse,(simplexFrame hq s j x).2,inv_one,Matrix.one_mul]
  change leftInverse (simplexFrame hq s j x).1 * (simplexFrame hq s i x).1 = _
  rw [l]
  change transition hq s i j x = _
  set a := linearArrow ((monoidClassifyingMap (specialToLinear d)).app (op n)
    (orientedSimplex hq s)) i x with ha
  set b := linearArrow ((monoidClassifyingMap (specialToLinear d)).app (op n)
    (orientedSimplex hq s)) j x with hb
  have va : a.val = transition hq s 0 i x := rfl
  have vb : b.val = transition hq s 0 j x := rfl
  change transition hq s i j x = (b * a⁻¹).val
  rw [Units.val_mul]
  have e : b.val = transition hq s i j x * a.val := by
    rw [va,vb]
    exact (transition_mul hq s 0 i j x).symm
  rw [e,Matrix.mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.mul_one]

end Simplex

theorem simplexPlane_map {m n : SimplexCategory} (a : m ⟶ n)
    (s : (planeSmall q k).obj (op n)) (x : Weight m) :
    simplexPlane ((planeSmall q k : SSet.{0}).map a.op s) x =
      simplexPlane s (weightMap a x) :=
  TopCat.toSSetObjEquiv_naturality_apply a s.val x

theorem simplexFrame_map (hq : q = k+d) {m n : SimplexCategory} (a : m ⟶ n)
    (s : (planeSmall q k).obj (op n)) (i : Fin (m.len+1)) (x : Weight m) :
    simplexFrame hq ((planeSmall q k : SSet.{0}).map a.op s) i x =
      simplexFrame hq s (a i) (weightMap a x) := by
  have v : vertexPlane ((planeSmall q k : SSet.{0}).map a.op s) i = vertexPlane s (a i) := by
    unfold vertexPlane
    rw [simplexPlane_map]
    exact congrArg (simplexPlane s) (StdSimplex.map_single _ _)
  have e : movedFrame hq ((planeSmall q k : SSet.{0}).map a.op s) i x =
      movedFrame hq s (a i) (weightMap a x) := by
    unfold movedFrame
    rw [simplexPlane_map,v]
  have key : ∀ (M N : Matrix (Fin q) (Fin d) ℝ) (hM : LinearIndependent ℝ (matrixColumns M))
      (hN : LinearIndependent ℝ (matrixColumns N)), M = N →
        orthonormalize M hM = orthonormalize N hN := by
    intro M N hM hN h
    subst h
    rfl
  exact key _ _ _ _ e

def orientedClassifying (hq : q = k+d) :
    (planeSmall q k : SSet.{0}) ⟶ monoidClassifying (specialMatrices d) where
  app n := TypeCat.ofHom fun s => orientedSimplex hq (n := n.unop) s
  naturality n m a := by
    apply ConcreteCategory.hom_ext
    intro s
    refine singleObj_functor_ext (fun i j u => ?_)
    refine ContinuousMap.ext fun x => Subtype.ext (Subtype.ext ?_)
    change (simplexFrame hq ((planeSmall q k : SSet.{0}).map a s) j x).1ᵀ *
        (simplexFrame hq ((planeSmall q k : SSet.{0}).map a s) i x).1 =
      (simplexFrame hq s (a.unop j) (weightMap a.unop x)).1ᵀ *
        (simplexFrame hq s (a.unop i) (weightMap a.unop x)).1
    rw [← simplexFrame_map hq a.unop,← simplexFrame_map hq a.unop]
    rfl

def orientedFrames (hq : q = k+d) : (planeSmall q k : SSet.{0}) ⟶ frameNerve q d where
  app n := TypeCat.ofHom fun s => orientedSimplexFrames hq (n := n.unop) s
  naturality n m a := by
    apply ConcreteCategory.hom_ext
    intro s
    apply FrameSimplex.extensionality
    funext i
    ext1 x
    change (simplexFrame hq ((planeSmall q k : SSet.{0}).map a s) i x).1 =
      (simplexFrame hq s (a.unop i) (weightMap a.unop x)).1
    rw [← simplexFrame_map hq a.unop]
    rfl

def orientedHomotopy (hq : q = k+d) : SSet.Homotopy (orientedFrames hq) (planeFrames hq) :=
  frameHomotopy _ _ fun n z i j x =>
    (orientedSimplexFrames_projector hq (n := n.unop) z i x).trans
      (planeFrameSimplex_projector hq z j x).symm

def restrictedClass (hq : q = k+d) {j : ℕ} (c : LinearStableCochain j) :
    simplicialFreeCohomology (planeSmall q k : SSet.{0}) j :=
  simplicialClassPullback (planeSmall q k).ι j
    ((freeSingularHomologyIso (TopCat.of (OrientedPlane q k)) j).toLinearEquiv.dualMap
      (planeTangentClass hq c))

theorem restrictedClass_frames (hq : q = k+d) {j : ℕ} {c : LinearStableCochain j} :
    restrictedClass hq c = simplicialClassPullback (planeFrames hq) j
      (simplicialFreeCohomologyClass (frameCochain c)) := by
  refine LinearMap.ext fun z => ?_
  unfold restrictedClass
  rw [simplicialClassPullback_apply_homology,LinearEquiv.dualMap_apply]
  let E := (smallSingularSubcomplexHomologyIso (T := TopCat.of (OrientedPlane q k)) planeCover
    isOpen_planeCover univ_subset_iUnion_planeCover j).toLinearEquiv
  have h : (freeSingularHomologyIso (TopCat.of (OrientedPlane q k)) j).toLinearEquiv
      (freeHomologyMap (planeSmall q k).ι j z) = E z := rfl
  refine (congrArg (planeTangentClass hq c) h).trans ?_
  change simplicialClassPullback (planeFrames hq) j
    (simplicialFreeCohomologyClass (frameCochain c)) (E.symm (E z)) = _
  rw [E.symm_apply_apply]

theorem restrictedClass_universal (hq : q = k+d) {j : ℕ} {c : LinearStableCochain j}
    (hc : IsLinearStableCocycle c) :
    restrictedClass hq c =
      simplicialClassPullback (orientedClassifying hq) j (universalClass c d) := by
  rw [restrictedClass_frames hq]
  have homotopic : simplicialClassPullback (planeFrames hq) j
        (simplicialFreeCohomologyClass (frameCochain c)) =
      simplicialClassPullback (orientedFrames hq) j
        (simplicialFreeCohomologyClass (frameCochain c)) := by
    refine LinearMap.ext fun z => ?_
    rw [simplicialClassPullback_apply_homology,simplicialClassPullback_apply_homology,
      freeSimplicialHomologyMap_homotopy (orientedHomotopy hq)]
  rw [homotopic]
  unfold universalClass
  rw [simplicialClassPullback_comp]
  have e : simplicialClassPullback (orientedFrames hq) j
        (simplicialFreeCohomologyClass (frameCochain c)) =
      simplicialClassPullback (orientedClassifying hq ≫
          monoidClassifyingMap (specialToLinear d)) j
        (simplicialFreeCohomologyClass (linearCocycle c d)) := by
    rw [simplicialClassPullback_classes _ _ (frameCochain_closed hc),
      simplicialClassPullback_classes _ _ (linearCocycle_closed hc _)]
    refine congrArg simplicialFreeCohomologyClass (funext fun z => ?_)
    exact congrArg (c d) (orientedSimplexFrames_cocycle hq (n := ⦋j⦌) z)
  exact e

theorem norm_blockSum_clm_lt {a b : ℕ} (X : Matrix (Fin a) (Fin a) ℝ)
    (Y : Matrix (Fin b) (Fin b) ℝ) {r : ℝ} (hX : ‖toEuclideanCLM (𝕜 := ℝ) X‖ < r)
    (hY : ‖toEuclideanCLM (𝕜 := ℝ) Y‖ < r) :
    ‖toEuclideanCLM (𝕜 := ℝ) (blockSum X Y)‖ < r := by
  set M := max ‖toEuclideanCLM (𝕜 := ℝ) X‖ ‖toEuclideanCLM (𝕜 := ℝ) Y‖ with hM
  have M0 : 0 ≤ M := le_trans (norm_nonneg _) (le_max_left _ _)
  refine lt_of_le_of_lt ?_ (max_lt hX hY)
  refine ContinuousLinearMap.opNorm_le_bound _ M0 fun v => ?_
  let v1 : EuclideanSpace ℝ (Fin a) := WithLp.toLp 2 fun i => v (Fin.castAdd b i)
  let v2 : EuclideanSpace ℝ (Fin b) := WithLp.toLp 2 fun i => v (Fin.natAdd a i)
  have split : ∀ w : EuclideanSpace ℝ (Fin (a+b)),‖w‖^2 =
      (∑ i, (w (Fin.castAdd b i))^2) + ∑ i, (w (Fin.natAdd a i))^2 := fun w => by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_add]
  have image : ∀ i, (toEuclideanCLM (𝕜 := ℝ) (blockSum X Y) v) i =
      Fin.append (X *ᵥ v1.ofLp) (Y *ᵥ v2.ofLp) i := fun i => by
    change (blockSum X Y *ᵥ v.ofLp) i = _
    rw [blockSum_mulVec]
  have left : ‖toEuclideanCLM (𝕜 := ℝ) (blockSum X Y) v‖^2 =
      ‖toEuclideanCLM (𝕜 := ℝ) X v1‖^2 + ‖toEuclideanCLM (𝕜 := ℝ) Y v2‖^2 := by
    rw [split,EuclideanSpace.real_norm_sq_eq (toEuclideanCLM (𝕜 := ℝ) X v1),
      EuclideanSpace.real_norm_sq_eq (toEuclideanCLM (𝕜 := ℝ) Y v2)]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
      (Finset.sum_congr rfl fun i _ => ?_)
    · rw [image,Fin.append_left]
      rfl
    · rw [image,Fin.append_right]
      rfl
  have right : ‖v‖^2 = ‖v1‖^2 + ‖v2‖^2 := by
    rw [split,EuclideanSpace.real_norm_sq_eq v1,EuclideanSpace.real_norm_sq_eq v2]
  have b1 : ‖toEuclideanCLM (𝕜 := ℝ) X v1‖ ≤ M * ‖v1‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have b2 : ‖toEuclideanCLM (𝕜 := ℝ) Y v2‖ ≤ M * ‖v2‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg M0 (norm_nonneg _))).mp ?_
  rw [left,mul_pow,right,mul_add,← mul_pow,← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) b1 2)
    (pow_le_pow_left₀ (norm_nonneg _) b2 2)

variable {q' k' d' : ℕ}

theorem complementMatrix_planeSum (v : OrientedPlane q k) (w : OrientedPlane q' k') :
    complementMatrix (planeSum q k q' k' (v,w)) =
      blockSum (complementMatrix v) (complementMatrix w) := by
  obtain ⟨A,rfl⟩ := Quotient.mk_surjective v
  obtain ⟨B,rfl⟩ := Quotient.mk_surjective w
  change 1 - realBlock A.1 B.1 * (realBlock A.1 B.1)ᵀ =
    blockSum (1 - A.1 * A.1ᵀ) (1 - B.1 * B.1ᵀ)
  have e : ∀ {a b c e : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (N : Matrix (Fin c) (Fin e) ℝ),
      realBlock M N = blockSum M N := fun _ _ => rfl
  rw [realBlock_transpose,realBlock_mul,e,← realBlock_one,e]
  unfold blockSum
  rw [reindex_apply,reindex_apply,reindex_apply,sub_eq_iff_eq_add]
  refine Matrix.ext fun i j => ?_
  rw [Matrix.add_apply,submatrix_apply,submatrix_apply,submatrix_apply]
  generalize finSumFinEquiv.symm i = a
  generalize finSumFinEquiv.symm j = b
  cases a <;> cases b <;> simp

theorem planeCover_sum {w v : OrientedPlane q k} {w' v' : OrientedPlane q' k'}
    (h : v ∈ planeCover w) (h' : v' ∈ planeCover w') :
    planeSum q k q' k' (v,v') ∈ planeCover (planeSum q k q' k' (w,w')) := by
  have matrix : ∀ {q k : ℕ} (P : OrientedPlane q k),
      P.projection = toEuclideanCLM (𝕜 := ℝ) (1 - complementMatrix P) := by
    intro q k P
    refine ContinuousLinearMap.ext fun x => ?_
    have e := complementMatrix_mulVec P x.ofLp
    change P.projection x = WithLp.toLp 2 ((1 - complementMatrix P) *ᵥ x.ofLp)
    rw [sub_mulVec,one_mulVec,e,sub_sub_cancel]
  have diff : ∀ {q k : ℕ} (P Q : OrientedPlane q k),P.projection - Q.projection =
      toEuclideanCLM (𝕜 := ℝ) (complementMatrix Q - complementMatrix P) := by
    intro q k P Q
    rw [matrix,matrix,← map_sub,sub_sub_sub_cancel_left]
  change ‖_ - _‖ < 1/2
  change ‖v.projection - w.projection‖ < 1/2 at h
  change ‖v'.projection - w'.projection‖ < 1/2 at h'
  rw [diff] at h h' ⊢
  have e : complementMatrix (planeSum q k q' k' (w,w')) -
      complementMatrix (planeSum q k q' k' (v,v')) =
      blockSum (complementMatrix w - complementMatrix v)
        (complementMatrix w' - complementMatrix v') := by
    rw [complementMatrix_planeSum,complementMatrix_planeSum]
    unfold blockSum
    refine Matrix.ext fun i j => ?_
    rw [Matrix.sub_apply,reindex_apply,reindex_apply,reindex_apply,submatrix_apply,
      submatrix_apply,submatrix_apply]
    generalize finSumFinEquiv.symm i = a
    generalize finSumFinEquiv.symm j = b
    cases a <;> cases b <;> simp
  rw [e]
  exact norm_blockSum_clm_lt _ _ h h'

def smallSum : simplicialProduct (planeSmall q k : SSet.{0}) (planeSmall q' k' : SSet.{0}) ⟶
    (planeSmall (q+q') (k+k') : SSet.{0}) where
  app n := TypeCat.ofHom fun p =>
    ⟨((TopCat.of (OrientedPlane (q+q') (k+k'))).toSSetObjEquiv n).symm
        ((planeSum q k q' k').comp ((simplexPlane p.1).prodMk (simplexPlane p.2))),by
      obtain ⟨w,hw⟩ := p.1.property
      obtain ⟨w',hw'⟩ := p.2.property
      refine ⟨planeSum q k q' k' (w,w'),?_⟩
      rw [Equiv.apply_symm_apply]
      rintro y ⟨t,rfl⟩
      exact planeCover_sum (hw (mem_range_self t)) (hw' (mem_range_self t))⟩
  naturality n m a := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    apply ((TopCat.of (OrientedPlane (q+q') (k+k'))).toSSetObjEquiv m).injective
    apply ContinuousMap.ext
    intro t
    refine Eq.trans ?_ (TopCat.toSSetObjEquiv_naturality_apply a.unop _ t).symm
    change (TopCat.of (OrientedPlane (q+q') (k+k'))).toSSetObjEquiv m
        (((TopCat.of (OrientedPlane (q+q') (k+k'))).toSSetObjEquiv m).symm _) t =
      (TopCat.of (OrientedPlane (q+q') (k+k'))).toSSetObjEquiv n
        (((TopCat.of (OrientedPlane (q+q') (k+k'))).toSSetObjEquiv n).symm _) (weightMap a.unop t)
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    change planeSum q k q' k'
        ((TopCat.of (OrientedPlane q k)).toSSetObjEquiv m
          (((planeSmall q k : SSet.{0}).map a p.1).val) t,
        (TopCat.of (OrientedPlane q' k')).toSSetObjEquiv m
          (((planeSmall q' k' : SSet.{0}).map a p.2).val) t) =
      planeSum q k q' k' (simplexPlane p.1 (weightMap a.unop t),
        simplexPlane p.2 (weightMap a.unop t))
    exact congrArg (planeSum q k q' k') (Prod.ext
      (TopCat.toSSetObjEquiv_naturality_apply a.unop p.1.val t)
      (TopCat.toSSetObjEquiv_naturality_apply a.unop p.2.val t))

theorem simplexPlane_smallSum {n : SimplexCategory}
    (p : (simplicialProduct (planeSmall q k : SSet.{0}) (planeSmall q' k' : SSet.{0})).obj (op n)) :
    simplexPlane (smallSum.app (op n) p) =
      (planeSum q k q' k').comp ((simplexPlane p.1).prodMk (simplexPlane p.2)) :=
  Equiv.apply_symm_apply _ _

def sumFrames (hq : q = k+d) (hq' : q' = k'+d') :
    simplicialProduct (planeSmall q k : SSet.{0}) (planeSmall q' k' : SSet.{0}) ⟶
      frameNerve (q+q') (d+d') :=
  frameNervePair (simplicialProductFst _ _ ≫ orientedFrames hq)
    (simplicialProductSnd _ _ ≫ orientedFrames hq') (Equiv.refl _)

def sumHomotopy (hq : q = k+d) (hq' : q' = k'+d') (hs : q+q' = (k+k')+(d+d')) :
    SSet.Homotopy (sumFrames hq hq') (smallSum ≫ planeFrames hs) :=
  frameHomotopy _ _ fun n z i j x => by
    refine (FrameSimplex.permuteColumns_projector _ _ i x).trans ?_
    refine Eq.trans ?_ (planeFrameSimplex_projector hs (smallSum.app n z) j x).symm
    have first := orientedSimplexFrames_projector hq (n := n.unop) z.1 i x
    have second := orientedSimplexFrames_projector hq' (n := n.unop) z.2 i x
    have e : (TopCat.of (OrientedPlane (q+q') (k+k'))).toSSetObjEquiv n (smallSum.app n z).val x =
        planeSum q k q' k' (simplexPlane z.1 x,simplexPlane z.2 x) :=
      DFunLike.congr_fun (simplexPlane_smallSum (n := n.unop) z) x
    rw [e,complementMatrix_planeSum]
    change blockSum ((orientedSimplexFrames hq z.1).frame i x)
        ((orientedSimplexFrames hq' z.2).frame i x) *
      leftInverse (blockSum ((orientedSimplexFrames hq z.1).frame i x)
        ((orientedSimplexFrames hq' z.2).frame i x)) = _
    rw [leftInverse_blockSum ((orientedSimplexFrames hq z.1).independent i x)
      ((orientedSimplexFrames hq' z.2).independent i x),blockSum_mul,first,second]

theorem restrictedClass_sum (hq : q = k+d) (hq' : q' = k'+d') (hs : q+q' = (k+k')+(d+d'))
    {j : ℕ} {c : LinearStableCochain j} (hc : IsLinearStableCocycle c) :
    simplicialClassPullback smallSum j (restrictedClass hs c) =
      simplicialClassPullback (simplicialProductMap (orientedClassifying hq)
          (orientedClassifying hq') ≫ blockClassifying d d') j (universalClass c (d+d')) := by
  rw [restrictedClass_frames hs,simplicialClassPullback_comp]
  have homotopic : simplicialClassPullback (smallSum ≫ planeFrames hs) j
        (simplicialFreeCohomologyClass (frameCochain c)) =
      simplicialClassPullback (sumFrames hq hq') j
        (simplicialFreeCohomologyClass (frameCochain c)) := by
    refine LinearMap.ext fun z => ?_
    rw [simplicialClassPullback_apply_homology,simplicialClassPullback_apply_homology,
      freeSimplicialHomologyMap_homotopy (sumHomotopy hq hq' hs)]
  rw [homotopic]
  unfold universalClass
  rw [simplicialClassPullback_comp]
  have e : simplicialClassPullback (sumFrames hq hq') j
        (simplicialFreeCohomologyClass (frameCochain c)) =
      simplicialClassPullback ((simplicialProductMap (orientedClassifying hq)
          (orientedClassifying hq') ≫ blockClassifying d d') ≫
            monoidClassifyingMap (specialToLinear (d+d'))) j
        (simplicialFreeCohomologyClass (linearCocycle c (d+d'))) := by
    rw [simplicialClassPullback_classes _ _ (frameCochain_closed hc),
      simplicialClassPullback_classes _ _ (linearCocycle_closed hc _)]
    refine congrArg simplicialFreeCohomologyClass (funext fun z => ?_)
    refine congrArg (c (d+d')) (funext fun a => funext fun b => ContinuousMap.ext fun x => ?_)
    let s := orientedSimplexFrames hq (n := ⦋j⦌) z.1
    let t := orientedSimplexFrames hq' (n := ⦋j⦌) z.2
    have left : (FrameSimplex.permuteColumns (Equiv.refl _) (s.directSum t)).cocycle a b x =
        blockSum (s.cocycle a b x) (t.cocycle a b x) := by
      rw [FrameSimplex.permuteColumns_cocycle,FrameSimplex.directSum_cocycle]
      rfl
    refine left.trans ?_
    rw [orientedSimplexFrames_cocycle,orientedSimplexFrames_cocycle]
    set u := (blockClassifying d d').app (op ⦋j⦌)
      (orientedSimplex hq (n := ⦋j⦌) z.1,orientedSimplex hq' (n := ⦋j⦌) z.2) with hu
    have value : ∀ (m : ℕ) (w : (monoidClassifying (specialMatrices m)).obj (op ⦋j⦌)),
        linearMatrices (n := ⦋j⦌) ((monoidClassifyingMap (specialToLinear m)).app (op ⦋j⦌) w) a b x =
          ((barArrow (A := specialMatrices m) w 0 b (Fin.zero_le _) x).val.val) *
            ((barArrow (A := specialMatrices m) w 0 a (Fin.zero_le _) x).val.val)ᵀ := by
      intro m w
      set α := barArrow (A := specialMatrices m) w 0 a (Fin.zero_le _) x with hα
      set β := barArrow (A := specialMatrices m) w 0 b (Fin.zero_le _) x with hβ
      change (specialToLinear m β * (specialToLinear m α)⁻¹).val = β.val.val * (α.val.val)ᵀ
      have inv : (specialToLinear m α)⁻¹ = specialToLinear m α⁻¹ := (map_inv _ _).symm
      rw [inv,Units.val_mul]
      rfl
    change blockSum
        (linearMatrices (n := ⦋j⦌) ((monoidClassifyingMap (specialToLinear d)).app (op ⦋j⦌)
          (orientedSimplex hq (n := ⦋j⦌) z.1)) a b x)
        (linearMatrices (n := ⦋j⦌) ((monoidClassifyingMap (specialToLinear d')).app (op ⦋j⦌)
          (orientedSimplex hq' (n := ⦋j⦌) z.2)) a b x) =
      linearMatrices (n := ⦋j⦌) ((monoidClassifyingMap (specialToLinear (d+d'))).app
        (op ⦋j⦌) u) a b x
    have v1 := value d (show (monoidClassifying (specialMatrices d)).obj (op ⦋j⦌) from
      orientedSimplex hq (n := ⦋j⦌) z.1)
    have v2 := value d' (show (monoidClassifying (specialMatrices d')).obj (op ⦋j⦌) from
      orientedSimplex hq' (n := ⦋j⦌) z.2)
    have v3 := value (d+d') u
    refine (congrArg₂ (fun A B => blockSum A B) v1 v2).trans (Eq.trans ?_ v3.symm)
    have arrow : ∀ i : Fin (j+1),
        (barArrow (A := specialMatrices (d+d')) u 0 i (Fin.zero_le _) x).val.val =
          blockSum (barArrow (A := specialMatrices d)
              (orientedSimplex hq (n := ⦋j⦌) z.1) 0 i (Fin.zero_le _) x).val.val
            (barArrow (A := specialMatrices d')
              (orientedSimplex hq' (n := ⦋j⦌) z.2) 0 i (Fin.zero_le _) x).val.val := fun _ => rfl
    rw [arrow,arrow,blockSum_transpose,blockSum_mul]
  exact e

theorem surjective_smallProduct (n : ℕ)
    (z : (freeSimplicialComplex (simplicialProduct
      (TopCat.toSSet.obj (TopCat.of (OrientedPlane q k)))
      (TopCat.toSSet.obj (TopCat.of (OrientedPlane q' k'))))).homology n) :
    ∃ w, freeHomologyMap (simplicialProductMap (planeSmall q k).ι (planeSmall q' k').ι) n w = z := by
  have onto : ∀ (q k p : ℕ) (a : (freeSimplicialComplex
        (TopCat.toSSet.obj (TopCat.of (OrientedPlane q k)))).homology p),
      ∃ b, freeHomologyMap (planeSmall q k).ι p b = a := by
    intro q k p a
    let E := (smallSingularSubcomplexHomologyIso (T := TopCat.of (OrientedPlane q k)) planeCover
      isOpen_planeCover univ_subset_iUnion_planeCover p).toLinearEquiv
    let F := (freeSingularHomologyIso (TopCat.of (OrientedPlane q k)) p).toLinearEquiv
    refine ⟨E.symm (F a),F.injective ?_⟩
    have h : F (freeHomologyMap (planeSmall q k).ι p (E.symm (F a))) = E (E.symm (F a)) := rfl
    rw [h,E.apply_symm_apply]
  refine simplicialPureCrossClass_induction n (fun z => ∃ w,
    freeHomologyMap (simplicialProductMap (planeSmall q k).ι (planeSmall q' k').ι) n w = z)
    ⟨0,map_zero _⟩ (fun a b ha hb => ?_) (fun p r h a b => ?_) z
  · obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    exact ⟨x+y,by rw [map_add,hx,hy]⟩
  obtain ⟨x,hx⟩ := onto q k p (chainClass _ p a)
  obtain ⟨y,hy⟩ := onto q' k' r (chainClass _ r b)
  obtain ⟨u,rfl⟩ := chainClass_surjective (freeSimplicialComplex (planeSmall q k : SSet.{0})) p x
  obtain ⟨v,rfl⟩ := chainClass_surjective (freeSimplicialComplex (planeSmall q' k' : SSet.{0})) r y
  refine ⟨simplicialPureCrossClass n p r h u v,?_⟩
  refine (simplicialPureCrossClass_natural _ _ n p r h u v).trans ?_
  refine (simplicialKunnethEquiv _ _ n).injective ?_
  rw [simplicialKunneth_pure,simplicialKunneth_pure,simplicialCycleMap_class,
    simplicialCycleMap_class,hx,hy]

theorem exists_smallProduct_cycle (n : ℕ)
    (z : (freeSimplicialComplex (TopCat.toSSet.obj
      (topologicalProduct (TopCat.of (OrientedPlane q k))
        (TopCat.of (OrientedPlane q' k'))))).homology n) :
    ∃ w, freeHomologyMap (simplicialProductMap (planeSmall q k).ι (planeSmall q' k').ι ≫
      (singularProductIso (TopCat.of (OrientedPlane q k))
        (TopCat.of (OrientedPlane q' k'))).inv) n w = z := by
  let E := singularProductIso (TopCat.of (OrientedPlane q k)) (TopCat.of (OrientedPlane q' k'))
  obtain ⟨w,hw⟩ := surjective_smallProduct (q := q) (k := k) (q' := q') (k' := k') n
    (freeHomologyMap E.hom n z)
  refine ⟨w,?_⟩
  rw [freeHomologyMap_comp_apply,hw,← freeHomologyMap_comp_apply,Iso.hom_inv_id,
    freeHomologyMap_id_apply]

theorem evenClass_add {X : TopCat.{0}} {n m : ℕ} (h : n = 2*m) (a b : rationalCohomology X n) :
    evenClass X (a+b) = evenClass X a + evenClass X b := by
  subst h
  rw [evenClass_of X (n := m) rfl,evenClass_of X (n := m) rfl,evenClass_of X (n := m) rfl]
  exact (congrArg (DirectSum.of (simplicialEvenCohomology (TopCat.toSSet.obj X)) m)
      (map_add (freeSingularHomologyIso X (2*m)).toLinearEquiv.dualMap a b)).trans
    (map_add (DirectSum.of (simplicialEvenCohomology (TopCat.toSSet.obj X)) m) _ _)

theorem evenClass_sum {X : TopCat.{0}} {n m : ℕ} (h : n = 2*m) {ι : Type*} (s : Finset ι)
    (a : ι → rationalCohomology X n) :
    evenClass X (∑ i ∈ s,a i) = ∑ i ∈ s,evenClass X (a i) := by
  have zero : evenClass X (0 : rationalCohomology X n) = 0 := by
    have e := evenClass_add h (0 : rationalCohomology X n) 0
    rw [add_zero] at e
    exact (left_eq_add.mp e)
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty,zero]
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,evenClass_add h,ih]

theorem evenClass_pullback {X Y : TopCat.{0}} (f : X ⟶ Y) {n m : ℕ} (h : n = 2*m)
    (a : rationalCohomology Y n) :
    evenClass X (rationalCohomologyMap f n a) =
      simplicialEvenPullback (TopCat.toSSet.map f) (evenClass Y a) := by
  subst h
  rw [evenClass_of X (n := m) rfl,evenClass_of Y (n := m) rfl]
  exact rationalEvenClass_map f m a

theorem evenClass_plane (hq : q = k+d)
    (c : ∀ j : ℕ, LinearStableCochain (4*(j+1))) (hc : ∀ j, IsLinearStableCocycle (c j)) (j : ℕ) :
    simplicialEvenPullback (planeSmall q k).ι
        (evenClass (TopCat.of (OrientedPlane q k)) (planeTangentClass hq (c j))) =
      simplicialEvenPullback (orientedClassifying hq) (pontryaginTotal c d (j+1)) := by
  have deg : 4*(j+1) = 2*(2*(j+1)) := by omega
  change _ = simplicialEvenPullback (orientedClassifying hq)
    (DirectSum.of _ (2*(j+1)) (universalEvenClass j (c j) d))
  rw [evenClass_of _ deg,rationalEvenClass,simplicialEvenPullback_of,simplicialEvenPullback_of]
  have key : ∀ (a b : ℕ) (e : a = b)
      (x : rationalCohomology (TopCat.of (OrientedPlane q k)) a)
      (y : simplicialFreeCohomology (monoidClassifying (specialMatrices d)) a),
      simplicialClassPullback (planeSmall q k).ι a
          ((freeSingularHomologyIso (TopCat.of (OrientedPlane q k)) a).toLinearEquiv.dualMap x) =
        simplicialClassPullback (orientedClassifying hq) a y →
      simplicialClassPullback (planeSmall q k).ι b
          ((freeSingularHomologyIso (TopCat.of (OrientedPlane q k)) b).toLinearEquiv.dualMap
            (e ▸ x)) =
        simplicialClassPullback (orientedClassifying hq) b (e ▸ y) := by
    intro a b e x y h
    subst e
    exact h
  exact congrArg _ (key _ _ deg _ _ (restrictedClass_universal hq (hc j)))

theorem planeTangentClass_planeSum {q k d q' k' d' i : ℕ} (hq : q = k+d) (hq' : q' = k'+d')
    (hs : q+q' = (k+k')+(d+d'))
    (c : ∀ j : ℕ, LinearStableCochain (4*(j+1))) (hc : ∀ j, IsLinearStableCocycle (c j))
    (hn : ∀ j, LinearNormalizedPontryagin j (c j)) :
    let X := TopCat.of (OrientedPlane q k × OrientedPlane q' k')
    let P := TopCat.of (OrientedPlane (q+q') (k+k'))
    let fst : X ⟶ TopCat.of (OrientedPlane q k) := TopCat.ofHom ContinuousMap.fst
    let snd : X ⟶ TopCat.of (OrientedPlane q' k') := TopCat.ofHom ContinuousMap.snd
    let sum : X ⟶ P := TopCat.ofHom (planeSum q k q' k')
    rationalCohomologyMap sum (4*(i+1)) (planeTangentClass hs (c i)) =
      rationalCohomologyMap fst (4*(i+1)) (planeTangentClass hq (c i)) +
      rationalCohomologyMap snd (4*(i+1)) (planeTangentClass hq' (c i)) +
      ∑ a : Fin i, rationalCupProduct X (4*(a.val+1)) (4*(i-a.val)) (4*(i+1))
        (by have := a.isLt; omega)
        (rationalCohomologyMap fst (4*(a.val+1)) (planeTangentClass hq (c a.val)))
        (show rationalCohomology X (4*(i-a.val)) from
          (show 4*(i-a.val-1+1) = 4*(i-a.val) by have := a.isLt; omega) ▸
            rationalCohomologyMap snd (4*(i-a.val-1+1))
              (planeTangentClass hq' (c (i-a.val-1)))) := by
  intro X P fst snd sum
  have deg : 4*(i+1) = 2*(2*(i+1)) := by omega
  set m : simplicialProduct (planeSmall q k : SSet.{0}) (planeSmall q' k' : SSet.{0}) ⟶
      TopCat.toSSet.obj X :=
    simplicialProductMap (planeSmall q k).ι (planeSmall q' k').ι ≫
      (singularProductIso (TopCat.of (OrientedPlane q k))
        (TopCat.of (OrientedPlane q' k'))).inv with hm
  have injective : ∀ a b : rationalCohomology X (4*(i+1)),
      simplicialEvenPullback m (evenClass X a) = simplicialEvenPullback m (evenClass X b) →
        a = b := by
    have key : ∀ (n r : ℕ) (e : n = 2*r) (a b : rationalCohomology X n),
        simplicialEvenPullback m (evenClass X a) = simplicialEvenPullback m (evenClass X b) →
          a = b := by
      intro n r e a b h
      subst e
      rw [evenClass_of X (n := r) rfl,evenClass_of X (n := r) rfl] at h
      unfold rationalEvenClass at h
      rw [simplicialEvenPullback_of,simplicialEvenPullback_of] at h
      have h' := DirectSum.of_injective (β := simplicialEvenCohomology
        (simplicialProduct (planeSmall q k : SSet.{0}) (planeSmall q' k' : SSet.{0}))) r h
      refine (freeSingularHomologyIso X (2*r)).toLinearEquiv.dualMap.injective
        (LinearMap.ext fun z => ?_)
      obtain ⟨w,hw⟩ := exists_smallProduct_cycle (q := q) (k := k) (q' := q') (k' := k') (2*r) z
      have mw : freeHomologyMap m (2*r) w = z := hw
      have ev := LinearMap.congr_fun h' w
      rw [simplicialClassPullback_apply_homology,simplicialClassPullback_apply_homology] at ev
      exact mw ▸ ev
    exact key _ _ deg
  refine injective _ _ ?_
  set κ := orientedClassifying (q := q) (k := k) (d := d) hq with hκ
  set κ' := orientedClassifying (q := q') (k := k') (d := d') hq' with hκ'
  set p1 := simplicialProductFst (planeSmall q k : SSet.{0}) (planeSmall q' k' : SSet.{0}) with hp1
  set p2 := simplicialProductSnd (planeSmall q k : SSet.{0}) (planeSmall q' k' : SSet.{0}) with hp2
  let F : ℕ → simplicialEvenCohomologyRing (simplicialProduct (planeSmall q k : SSet.{0})
      (planeSmall q' k' : SSet.{0})) := fun a =>
    simplicialEvenPullback p1 (simplicialEvenPullback κ (pontryaginTotal c d a))
  let G : ℕ → simplicialEvenCohomologyRing (simplicialProduct (planeSmall q k : SSet.{0})
      (planeSmall q' k' : SSet.{0})) := fun a =>
    simplicialEvenPullback p2 (simplicialEvenPullback κ' (pontryaginTotal c d' a))
  have through : ∀ {Y : TopCat.{0}} {T : SSet.{0}} (f : X ⟶ Y)
      (g : simplicialProduct (planeSmall q k : SSet.{0}) (planeSmall q' k' : SSet.{0}) ⟶ T)
      (h : T ⟶ TopCat.toSSet.obj Y), m ≫ TopCat.toSSet.map f = g ≫ h →
      ∀ (n r : ℕ) (e : n = 2*r) (a : rationalCohomology Y n),
        simplicialEvenPullback m (evenClass X (rationalCohomologyMap f n a)) =
          simplicialEvenPullback g (simplicialEvenPullback h (evenClass Y a)) := by
    intro Y T f g h square n r e a
    rw [evenClass_pullback f e,← RingHom.comp_apply,simplicialEvenPullback_comp,square,
      ← simplicialEvenPullback_comp,RingHom.comp_apply]
  have first : ∀ j : ℕ, simplicialEvenPullback m
      (evenClass X (rationalCohomologyMap fst (4*(j+1)) (planeTangentClass hq (c j)))) =
        F (j+1) := by
    intro j
    rw [through fst p1 (planeSmall q k).ι rfl _ (2*(j+1)) (by omega),evenClass_plane hq c hc]
  have second : ∀ j : ℕ, simplicialEvenPullback m
      (evenClass X (rationalCohomologyMap snd (4*(j+1)) (planeTangentClass hq' (c j)))) =
        G (j+1) := by
    intro j
    rw [through snd p2 (planeSmall q' k').ι rfl _ (2*(j+1)) (by omega),evenClass_plane hq' c hc]
  have total : simplicialEvenPullback m
      (evenClass X (rationalCohomologyMap sum (4*(i+1)) (planeTangentClass hs (c i)))) =
        ∑ a ∈ Finset.range (i+1+1),F a * G (i+1-a) := by
    rw [through sum smallSum (planeSmall (q+q') (k+k')).ι rfl _ (2*(i+1)) deg]
    have side : simplicialEvenPullback smallSum (simplicialEvenPullback
          (planeSmall (q+q') (k+k')).ι (evenClass P (planeTangentClass hs (c i)))) =
        simplicialEvenPullback (simplicialProductMap κ κ')
          (simplicialEvenPullback (blockClassifying d d')
            (pontryaginTotal c (d+d') (i+1))) := by
      change _ = simplicialEvenPullback (simplicialProductMap κ κ')
        (simplicialEvenPullback (blockClassifying d d')
          (DirectSum.of _ (2*(i+1)) (universalEvenClass i (c i) (d+d'))))
      rw [evenClass_of P deg,rationalEvenClass,simplicialEvenPullback_of,
        simplicialEvenPullback_of,simplicialEvenPullback_of,simplicialEvenPullback_of,
        simplicialClassPullback_comp (simplicialProductMap κ κ') (blockClassifying d d')]
      have key : ∀ (a b : ℕ) (e : a = b)
          (x : rationalCohomology P a)
          (y : simplicialFreeCohomology (monoidClassifying (specialMatrices (d+d'))) a),
          simplicialClassPullback smallSum a (simplicialClassPullback
              (planeSmall (q+q') (k+k')).ι a
              ((freeSingularHomologyIso P a).toLinearEquiv.dualMap x)) =
            simplicialClassPullback (simplicialProductMap κ κ' ≫ blockClassifying d d') a y →
          simplicialClassPullback smallSum b (simplicialClassPullback
              (planeSmall (q+q') (k+k')).ι b
              ((freeSingularHomologyIso P b).toLinearEquiv.dualMap (e ▸ x))) =
            simplicialClassPullback (simplicialProductMap κ κ' ≫ blockClassifying d d') b
              (e ▸ y) := by
        intro a b e x y h
        subst e
        exact h
      exact congrArg _ (key _ _ deg _ _ (restrictedClass_sum hq hq' hs (hc i)))
    rw [side,pontryaginTotal_block c hc hn,map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul]
    have f : simplicialProductMap κ κ' ≫ simplicialProductFst _ _ = p1 ≫ κ := rfl
    have s : simplicialProductMap κ κ' ≫ simplicialProductSnd _ _ = p2 ≫ κ' := rfl
    refine congrArg₂ (· * ·) ?_ ?_
    · change (simplicialEvenPullback (simplicialProductMap κ κ')).comp
          (simplicialEvenPullback (simplicialProductFst _ _)) _ =
        (simplicialEvenPullback p1).comp (simplicialEvenPullback κ) _
      rw [simplicialEvenPullback_comp,simplicialEvenPullback_comp,f]
    · change (simplicialEvenPullback (simplicialProductMap κ κ')).comp
          (simplicialEvenPullback (simplicialProductSnd _ _)) _ =
        (simplicialEvenPullback p2).comp (simplicialEvenPullback κ') _
      rw [simplicialEvenPullback_comp,simplicialEvenPullback_comp,s]
  have cup : ∀ a : Fin i, simplicialEvenPullback m (evenClass X
      (rationalCupProduct X (4*(a.val+1)) (4*(i-a.val)) (4*(i+1))
        (by have := a.isLt; omega)
        (rationalCohomologyMap fst (4*(a.val+1)) (planeTangentClass hq (c a.val)))
        (show rationalCohomology X (4*(i-a.val)) from
          (show 4*(i-a.val-1+1) = 4*(i-a.val) by have := a.isLt; omega) ▸
            rationalCohomologyMap snd (4*(i-a.val-1+1))
              (planeTangentClass hq' (c (i-a.val-1)))))) = F (a.val+1) * G (i-a.val) := by
    intro a
    rw [evenClass_cup X _ (show Even (4*(a.val+1)) from ⟨2*(a.val+1),by omega⟩)
      (show Even (4*(i-a.val)) from ⟨2*(i-a.val),by omega⟩),map_mul,first,evenClass_cast,second,
      show i-a.val-1+1 = i-a.val by have := a.isLt; omega]
  have F0 : F 0 = 1 := by
    change simplicialEvenPullback p1 (simplicialEvenPullback κ 1) = 1
    rw [map_one,map_one]
  have G0 : G 0 = 1 := by
    change simplicialEvenPullback p2 (simplicialEvenPullback κ' 1) = 1
    rw [map_one,map_one]
  rw [total,evenClass_add deg,evenClass_add deg,evenClass_sum deg,map_add,map_add,map_sum,first,
    second,Finset.sum_congr rfl fun a _ => cup a,Finset.sum_range_succ,Finset.sum_range_succ',
    Fin.sum_univ_eq_sum_range (fun a => F (a+1) * G (i-a)),Nat.sub_self,Nat.sub_zero,F0,G0,
    one_mul,mul_one]
  have shift : ∑ a ∈ Finset.range i,F (a+1) * G (i+1-(a+1)) =
      ∑ a ∈ Finset.range i,F (a+1) * G (i-a) :=
    Finset.sum_congr rfl fun a _ => by rw [show i+1-(a+1) = i-a by omega]
  rw [shift]
  abel

end Novikov.Serre
