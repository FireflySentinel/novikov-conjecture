module

public import Novikov.SerreClass.Element.PlaneClass
public import Novikov.SerreClass.Projection.Finite
public import Novikov.SerreClass.KBase

@[expose] public section

noncomputable section

open Matrix Set Function Topology Novikov.PontryaginDef
open scoped unitInterval ComplexConjugate ComplexOrder

namespace Novikov.Serre

open VectorK

variable (c : ∀ j : ℕ, LinearStableCochain (4*(j+1)))

def isometryPlane {X : Type} [TopologicalSpace X] {q k M : ℕ} (f : C(X, OrientedPlane q k))
    (T : C(X, Matrix (Fin M) (Fin q) ℝ)) (t : ∀ x, (T x)ᵀ * T x = planeOperator true (f x)) :
    C(X, OrientedPlane M k) :=
  (imagePlane q k M).comp ⟨fun x => ⟨(T x,f x),t x⟩,
    (T.continuous.prodMk f.continuous).subtype_mk _⟩

theorem operator_isometryPlane {X : Type} [TopologicalSpace X] {q k M : ℕ}
    (f : C(X, OrientedPlane q k)) (T : C(X, Matrix (Fin M) (Fin q) ℝ))
    (t : ∀ x, (T x)ᵀ * T x = planeOperator true (f x)) (x : X) :
    planeOperator true (isometryPlane f T t x) = T x * (T x)ᵀ := by
  obtain ⟨A,hA⟩ := Quotient.mk_surjective (f x)
  have t' : (T x,(Quotient.mk (frameSetoid q k) A : OrientedPlane q k)) ∈
      IsometricPairs q k M := by
    change (T x)ᵀ * T x = planeOperator true (Quotient.mk (frameSetoid q k) A)
    rw [hA]
    exact t x
  have e : (⟨(T x,f x),t x⟩ : IsometricPairs q k M) = ⟨(T x,Quotient.mk _ A),t'⟩ :=
    Subtype.ext (Prod.ext rfl hA.symm)
  change planeOperator true (imagePlane q k M ⟨(T x,f x),t x⟩) = _
  rw [e,imagePlane_mk,planeOperator_true]
  change T x * A.1 * (T x * A.1)ᵀ = _
  have op : A.1 * A.1ᵀ = (T x)ᵀ * T x := by
    rw [t x,← hA,planeOperator_true]
  have idem : (A.1 * A.1ᵀ) * (A.1 * A.1ᵀ) = A.1 * A.1ᵀ := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc A.1ᵀ,A.2,Matrix.one_mul]
  have iso : T x * (A.1 * A.1ᵀ) = T x := by
    have z : (T x * (A.1 * A.1ᵀ) - T x)ᵀ * (T x * (A.1 * A.1ᵀ) - T x) = 0 := by
      have sym : (A.1 * A.1ᵀ)ᵀ = A.1 * A.1ᵀ := by rw [transpose_mul,transpose_transpose]
      have h1 : A.1 * A.1ᵀ * (T x)ᵀ * (T x * (A.1 * A.1ᵀ)) = A.1 * A.1ᵀ := by
        rw [Matrix.mul_assoc,← Matrix.mul_assoc (T x)ᵀ,← op,idem,idem]
      have h2 : A.1 * A.1ᵀ * (T x)ᵀ * T x = A.1 * A.1ᵀ := by
        rw [Matrix.mul_assoc,← op,idem]
      have h3 : (T x)ᵀ * (T x * (A.1 * A.1ᵀ)) = A.1 * A.1ᵀ := by
        rw [← Matrix.mul_assoc,← op,idem]
      rw [transpose_sub,transpose_mul,sym,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,h1,h2,h3,
        ← op,sub_self]
    have z' := conjTranspose_mul_self_eq_zero.mp
      ((conjTranspose_eq_transpose_of_trivial (T x * (A.1 * A.1ᵀ) - T x)).symm ▸ z)
    exact sub_eq_zero.mp z'
  rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc A.1,← Matrix.mul_assoc,iso]

theorem total_isometry (hc : ∀ j, IsLinearStableCocycle (c j))
    (hn : ∀ j, LinearNormalizedPontryagin j (c j)) {X : Type} [TopologicalSpace X]
    {q q' k : ℕ} (h : k ≤ q) (h' : k ≤ q') (f : C(X, OrientedPlane q k))
    (f' : C(X, OrientedPlane q' k)) (V : C(X, Matrix (Fin q') (Fin q) ℝ))
    (a : ∀ x, (V x)ᵀ * V x = planeOperator true (f x))
    (b : ∀ x, V x * (V x)ᵀ = planeOperator true (f' x)) : total c h f = total c h' f' := by
  have image : ∀ {M : ℕ} (T : C(X, Matrix (Fin M) (Fin q) ℝ))
      (t : ∀ x, (T x)ᵀ * T x = planeOperator true (f x)),
      ∃ g : C(X, OrientedPlane M k), ∀ x, planeOperator true (g x) = T x * (T x)ᵀ :=
    fun T t => ⟨isometryPlane f T t,operator_isometryPlane f T t⟩
  have zero : ∀ M : ℕ, Nonempty (OrientedPlane M 0) := fun M =>
    ⟨Quotient.mk _ ⟨0,Matrix.ext fun i => i.elim0⟩⟩
  have zeroOp : ∀ {M : ℕ} (z : OrientedPlane M 0), planeOperator true z = 0 := by
    intro M z
    obtain ⟨A,rfl⟩ := Quotient.mk_surjective z
    rw [planeOperator_true]
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply,Finset.univ_eq_empty,Finset.sum_empty,Matrix.zero_apply]
  have sumOp : ∀ {a a' b b' : ℕ} (u : OrientedPlane a a') (w : OrientedPlane b b'),
      planeOperator true (planeSum a a' b b' (u,w)) =
        realBlock (planeOperator true u) (planeOperator true w) := by
    intro a a' b b' u w
    obtain ⟨A,rfl⟩ := Quotient.mk_surjective u
    obtain ⟨B,rfl⟩ := Quotient.mk_surjective w
    change planeOperator true (Quotient.mk _ (frameSum A B)) = _
    rw [planeOperator_true,planeOperator_true,planeOperator_true]
    change realBlock A.1 B.1 * (realBlock A.1 B.1)ᵀ = _
    rw [realBlock_transpose,realBlock_mul]
  have complement : ∀ {M m : ℕ} (P : OrientedPlane M m),
      complementMatrix P = 1 - planeOperator true P := by
    intro M m P
    obtain ⟨A,rfl⟩ := Quotient.mk_surjective P
    rw [planeOperator_true]
    rfl
  have same : ∀ {M m m' : ℕ} (e : m = m') (hm : m ≤ M) (hm' : m' ≤ M)
      (g : C(X, OrientedPlane M m)) (g' : C(X, OrientedPlane M m')),
      (∀ x, planeOperator true (g x) = planeOperator true (g' x)) →
        total c hm g = total c hm' g' := by
    intro M m m' e hm hm' g g' P
    refine total_projector c e hm hm' g g' fun x => ?_
    rw [complement,complement,P]
  have right : ∀ {a m : ℕ} (hm : k ≤ m) (g : C(X, OrientedPlane m k)) (z : OrientedPlane a 0)
      (l : 0+k ≤ a+m),
      total c l ((planeSum a 0 m k).comp ((ContinuousMap.const X z).prodMk g)) =
        total c hm g := by
    intro a m hm g z l
    rw [total_planeSum c hc hn (Nat.zero_le a) hm l,total_const,one_mul]
  have left : ∀ {a m : ℕ} (hm : k ≤ m) (g : C(X, OrientedPlane m k)) (z : OrientedPlane a 0)
      (l : k+0 ≤ m+a),
      total c l ((planeSum m k a 0).comp (g.prodMk (ContinuousMap.const X z))) =
        total c hm g := by
    intro a m hm g z l
    rw [total_planeSum c hc hn hm (Nat.zero_le a) l,total_const,mul_one]
  have rotate : ∀ {M : ℕ} (T1 T2 : C(X, Matrix (Fin M) (Fin q) ℝ))
      (t1 : ∀ x, (T1 x)ᵀ * T1 x = planeOperator true (f x))
      (t2 : ∀ x, (T2 x)ᵀ * T2 x = planeOperator true (f x))
      (g1 g2 : C(X, OrientedPlane M k)) (hm : k ≤ M),
      (∀ x, planeOperator true (g1 x) = T1 x * (T1 x)ᵀ) →
      (∀ x, planeOperator true (g2 x) = T2 x * (T2 x)ᵀ) → total c hm g1 = total c hm g2 := by
    intro M T1 T2 t1 t2 g1 g2 hm p1 p2
    let θ : I → ℝ := fun s => (s : ℝ) * (Real.pi/2)
    have θc : Continuous θ := continuous_subtype_val.mul continuous_const
    let T : I × X → Matrix (Fin (M+M)) (Fin q) ℝ := fun z =>
      (fromRows (Real.cos (θ z.1) • T1 z.2) (Real.sin (θ z.1) • T2 z.2)).submatrix
        finSumFinEquiv.symm id
    have Tc : Continuous T := by
      refine Continuous.matrix_submatrix (continuous_matrix fun i j => ?_) _ _
      rcases i with i | i
      · exact ((Real.continuous_cos.comp (θc.comp continuous_fst)).mul
          ((T1.continuous.comp continuous_snd).matrix_elem i j))
      · exact ((Real.continuous_sin.comp (θc.comp continuous_fst)).mul
          ((T2.continuous.comp continuous_snd).matrix_elem i j))
    have Tiso : ∀ z : I × X, (T z)ᵀ * T z = planeOperator true (f z.2) := by
      intro z
      have eT : T z = (fromRows (Real.cos (θ z.1) • T1 z.2)
          (Real.sin (θ z.1) • T2 z.2)).submatrix finSumFinEquiv.symm id := rfl
      rw [eT,transpose_submatrix,submatrix_mul_equiv,submatrix_id_id,transpose_fromRows,
        fromCols_mul_fromRows,transpose_smul,transpose_smul,Matrix.smul_mul,Matrix.smul_mul,
        Matrix.mul_smul,Matrix.mul_smul,smul_smul,smul_smul,t1,t2,← add_smul,← sq,← sq,
        Real.cos_sq_add_sin_sq,one_smul]
    let H : C(I × X, OrientedPlane (M+M) k) :=
      isometryPlane (f.comp ContinuousMap.snd) ⟨T,Tc⟩ Tiso
    let end_ : I → C(X, OrientedPlane (M+M) k) := fun s =>
      H.comp ⟨fun x => (s,x),Continuous.prodMk_right s⟩
    have homotopic : (end_ 0).Homotopic (end_ 1) :=
      ⟨{ toContinuousMap := H, map_zero_left := fun _ => rfl, map_one_left := fun _ => rfl }⟩
    have value : ∀ (s : I) x, planeOperator true (end_ s x) = T (s,x) * (T (s,x))ᵀ :=
      fun s x => operator_isometryPlane (f.comp ContinuousMap.snd) ⟨T,Tc⟩ Tiso (s,x)
    have z : Nonempty (OrientedPlane M 0) := zero M
    obtain ⟨z⟩ := z
    have block : ∀ (A B : Matrix (Fin M) (Fin q) ℝ),
        (fromRows A B).submatrix finSumFinEquiv.symm id *
          ((fromRows A B).submatrix finSumFinEquiv.symm id)ᵀ =
          reindex finSumFinEquiv finSumFinEquiv
            (fromBlocks (A * Aᵀ) (A * Bᵀ) (B * Aᵀ) (B * Bᵀ)) := by
      intro A B
      rw [transpose_submatrix,
        ← submatrix_mul _ _ _ _ _ bijective_id,transpose_fromRows,fromRows_mul_fromCols]
      rfl
    have l0 : k+0 ≤ M+M := by omega
    have l1 : 0+k ≤ M+M := by omega
    have start : total c (show k ≤ M+M by omega) (end_ 0) = total c hm g1 := by
      rw [← left hm g1 z l0]
      refine same (Nat.add_zero k).symm _ _ _ _ fun x => ?_
      rw [value]
      change _ = planeOperator true (planeSum M k M 0 (g1 x,z))
      rw [sumOp,zeroOp,p1]
      have e : θ 0 = 0 := zero_mul _
      have eT : T (0,x) = (fromRows (Real.cos (θ 0) • T1 x)
          (Real.sin (θ 0) • T2 x)).submatrix finSumFinEquiv.symm id := rfl
      rw [eT,block,e,Real.cos_zero,Real.sin_zero,one_smul,zero_smul]
      simp only [transpose_zero,Matrix.mul_zero,Matrix.zero_mul]
      rfl
    have finish : total c (show k ≤ M+M by omega) (end_ 1) = total c hm g2 := by
      rw [← right hm g2 z l1]
      refine same (Nat.zero_add k).symm _ _ _ _ fun x => ?_
      rw [value]
      change _ = planeOperator true (planeSum M 0 M k (z,g2 x))
      rw [sumOp,zeroOp,p2]
      have e : θ 1 = Real.pi/2 := one_mul _
      have eT : T (1,x) = (fromRows (Real.cos (θ 1) • T1 x)
          (Real.sin (θ 1) • T2 x)).submatrix finSumFinEquiv.symm id := rfl
      rw [eT,block,e,Real.cos_pi_div_two,Real.sin_pi_div_two,one_smul,zero_smul]
      simp only [transpose_zero,Matrix.mul_zero,Matrix.zero_mul]
      rfl
    rw [← start,← finish]
    exact total_homotopic c _ homotopic
  obtain ⟨z⟩ := zero q'
  obtain ⟨w⟩ := zero q
  let T1 : C(X, Matrix (Fin (q+q')) (Fin q) ℝ) :=
    ⟨fun x => (fromRows (planeOperator true (f x)) (0 : Matrix (Fin q') (Fin q) ℝ)).submatrix
      finSumFinEquiv.symm id,by
      refine Continuous.matrix_submatrix (continuous_matrix fun i j => ?_) _ _
      rcases i with i | i
      · exact ((continuous_planeOperator true).comp f.continuous).matrix_elem i j
      · exact continuous_const⟩
  let T2 : C(X, Matrix (Fin (q+q')) (Fin q) ℝ) :=
    ⟨fun x => (fromRows (0 : Matrix (Fin q) (Fin q) ℝ) (V x)).submatrix finSumFinEquiv.symm id,by
      refine Continuous.matrix_submatrix (continuous_matrix fun i j => ?_) _ _
      rcases i with i | i
      · exact continuous_const
      · exact V.continuous.matrix_elem i j⟩
  have t1 : ∀ x, (T1 x)ᵀ * T1 x = planeOperator true (f x) := by
    intro x
    have eT : T1 x = (fromRows (planeOperator true (f x))
        (0 : Matrix (Fin q') (Fin q) ℝ)).submatrix finSumFinEquiv.symm id := rfl
    rw [eT,transpose_submatrix,submatrix_mul_equiv,submatrix_id_id,transpose_fromRows,
      fromCols_mul_fromRows,transpose_zero,Matrix.zero_mul,add_zero,planeOperator_transpose,
      planeOperator_idem]
  have t2 : ∀ x, (T2 x)ᵀ * T2 x = planeOperator true (f x) := by
    intro x
    have eT : T2 x = (fromRows (0 : Matrix (Fin q) (Fin q) ℝ) (V x)).submatrix
        finSumFinEquiv.symm id := rfl
    rw [eT,transpose_submatrix,submatrix_mul_equiv,submatrix_id_id,transpose_fromRows,
      fromCols_mul_fromRows,transpose_zero,Matrix.zero_mul,zero_add,a]
  obtain ⟨g1,p1⟩ := image T1 t1
  obtain ⟨g2,p2⟩ := image T2 t2
  have block : ∀ {a b m : ℕ} (A : Matrix (Fin a) (Fin m) ℝ) (B : Matrix (Fin b) (Fin m) ℝ),
      (fromRows A B).submatrix finSumFinEquiv.symm id *
        ((fromRows A B).submatrix finSumFinEquiv.symm id)ᵀ =
        reindex finSumFinEquiv finSumFinEquiv
          (fromBlocks (A * Aᵀ) (A * Bᵀ) (B * Aᵀ) (B * Bᵀ)) := by
    intro a b m A B
    rw [transpose_submatrix,← submatrix_mul _ _ _ _ _ bijective_id,transpose_fromRows,
      fromRows_mul_fromCols]
    rfl
  have m : k ≤ q+q' := by omega
  have l0 : k+0 ≤ q+q' := by omega
  have l1 : 0+k ≤ q+q' := by omega
  have first : total c m g1 = total c h f := by
    rw [← left h f z l0]
    refine same (Nat.add_zero k).symm _ _ _ _ fun x => ?_
    rw [p1]
    change _ = planeOperator true (planeSum q k q' 0 (f x,z))
    rw [sumOp,zeroOp]
    have eT : T1 x = (fromRows (planeOperator true (f x))
        (0 : Matrix (Fin q') (Fin q) ℝ)).submatrix finSumFinEquiv.symm id := rfl
    rw [eT,block,transpose_zero,Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_mul,
      planeOperator_transpose,planeOperator_idem]
    rfl
  have second : total c m g2 = total c h' f' := by
    rw [← right h' f' w l1]
    refine same (Nat.zero_add k).symm _ _ _ _ fun x => ?_
    rw [p2]
    change _ = planeOperator true (planeSum q 0 q' k (w,f' x))
    rw [sumOp,zeroOp]
    have eT : T2 x = (fromRows (0 : Matrix (Fin q) (Fin q) ℝ) (V x)).submatrix
        finSumFinEquiv.symm id := rfl
    rw [eT,block]
    simp only [transpose_zero,Matrix.mul_zero,Matrix.zero_mul,b]
    rfl
  rw [← first,← second]
  exact rotate T1 T2 t1 t2 g1 g2 m p1 p2

theorem total_reindex (hc : ∀ j, IsLinearStableCocycle (c j))
    (hn : ∀ j, LinearNormalizedPontryagin j (c j)) {X : Type} [TopologicalSpace X]
    {q q' k : ℕ} (h : k ≤ q) (h' : k ≤ q') (e : Fin q' ≃ Fin q)
    (f : C(X, OrientedPlane q k)) (f' : C(X, OrientedPlane q' k))
    (P : ∀ x, planeOperator true (f' x) = (planeOperator true (f x)).submatrix e e) :
    total c h' f' = total c h f := by
  obtain rfl : q' = q := by simpa using Fintype.card_congr e
  have key : ∀ V : C(X, Matrix (Fin q') (Fin q') ℝ),
      (∀ x, (V x)ᵀ * V x = planeOperator true (f x)) →
      (∀ x, V x * (V x)ᵀ = planeOperator true (f' x)) → total c h f = total c h' f' := by
    intro V a b
    exact total_isometry c hc hn h h' f f' V a b
  refine (key ⟨fun x => (planeOperator true (f x)).submatrix e id,
    ((continuous_planeOperator true).comp f.continuous).matrix_submatrix _ _⟩ (fun x => ?_)
    fun x => ?_).symm
  · change ((planeOperator true (f x)).submatrix e id)ᵀ *
        (planeOperator true (f x)).submatrix e id = _
    rw [transpose_submatrix,submatrix_mul_equiv,planeOperator_transpose,planeOperator_idem,
      submatrix_id_id]
  · change (planeOperator true (f x)).submatrix e id *
        ((planeOperator true (f x)).submatrix e id)ᵀ = _
    rw [transpose_submatrix,planeOperator_transpose,
      show (planeOperator true (f x)).submatrix e id * (planeOperator true (f x)).submatrix id e =
        (planeOperator true (f x) * planeOperator true (f x)).submatrix e e from
        (submatrix_mul _ _ _ _ _ bijective_id).symm,planeOperator_idem,P]

def Columns {X : Type} [TopologicalSpace X] (p : Bundle X) (r : ℕ) : Prop :=
  ∀ x, ∃ B : Matrix (Fin p.n) (Fin r) ℂ, Bᴴ * B = 1 ∧ B * Bᴴ = p.proj x

def realFrame {n r : ℕ} (B : Matrix (Fin n) (Fin r) ℂ) : Matrix (Fin (n+n)) (Fin (r+r)) ℝ :=
  reindex finSumFinEquiv finSumFinEquiv (realify B)

theorem realify_one {n : ℕ} : realify (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  have e : (1 : Matrix (Fin n) (Fin n) ℂ) = (1 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofRealHom :=
    (Matrix.map_one _ (map_zero _) (map_one _)).symm
  rw [e,realify_ofReal,fromBlocks_one]

theorem realFrame_mul {n r s : ℕ} (A : Matrix (Fin n) (Fin r) ℂ) (B : Matrix (Fin r) (Fin s) ℂ) :
    realFrame (A * B) = realFrame A * realFrame B := by
  unfold realFrame
  rw [realify_mul,reindex_apply,reindex_apply,reindex_apply,submatrix_mul_equiv]

theorem realFrame_transpose {n r : ℕ} (B : Matrix (Fin n) (Fin r) ℂ) :
    (realFrame B)ᵀ = realFrame Bᴴ := by
  unfold realFrame
  rw [realify_conjTranspose]
  rfl

theorem realFrame_one {r : ℕ} : realFrame (1 : Matrix (Fin r) (Fin r) ℂ) = 1 := by
  unfold realFrame
  rw [realify_one,reindex_apply,submatrix_one_equiv]

theorem realFrame_orthonormal {n r : ℕ} {B : Matrix (Fin n) (Fin r) ℂ} (h : Bᴴ * B = 1) :
    (realFrame B)ᵀ * realFrame B = 1 := by
  rw [realFrame_transpose,← realFrame_mul,h,realFrame_one]

theorem continuous_realFrame {Z : Type*} [TopologicalSpace Z] {n r : ℕ}
    {B : Z → Matrix (Fin n) (Fin r) ℂ} (h : Continuous B) :
    Continuous fun z => realFrame (B z) :=
  (continuous_realify h).matrix_reindex _ _

theorem det_realFrame {r : ℕ} {u : Matrix (Fin r) (Fin r) ℂ} (h : uᴴ * u = 1) :
    (realFrame u).det = 1 := by
  set A : Matrix (Fin r) (Fin r) ℂ := (u.map Complex.re).map Complex.ofRealHom with hA
  set C : Matrix (Fin r) (Fin r) ℂ := (u.map Complex.im).map Complex.ofRealHom with hC
  have plus : A + Complex.I • C = u := by
    refine Matrix.ext fun i j => ?_
    change ((u i j).re : ℂ) + Complex.I * ((u i j).im : ℂ) = u i j
    rw [mul_comm]
    exact Complex.re_add_im (u i j)
  have minus : A - Complex.I • C = u.map (starRingEnd ℂ) := by
    refine Matrix.ext fun i j => ?_
    change ((u i j).re : ℂ) - Complex.I * ((u i j).im : ℂ) = conj (u i j)
    refine Complex.ext ?_ ?_ <;> simp
  set P : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ :=
    fromBlocks 1 1 ((-Complex.I) • 1) (Complex.I • 1) with hP
  have ii : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have negA : (-(u.map Complex.im)).map Complex.ofRealHom = -C := by
    refine Matrix.ext fun i j => ?_
    exact map_neg Complex.ofRealHom _
  have conj_eq : (realify u).map Complex.ofRealHom * P =
      P * fromBlocks (A + Complex.I • C) 0 0 (A - Complex.I • C) := by
    unfold realify
    rw [fromBlocks_map,negA,← hA,← hC,hP,fromBlocks_multiply,fromBlocks_multiply]
    congr 1
    all_goals simp only [Matrix.mul_one,Matrix.one_mul,Matrix.mul_zero,add_zero,zero_add,
      Matrix.mul_smul,Matrix.smul_mul]
    all_goals refine Matrix.ext fun i j => ?_
    all_goals simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,Matrix.neg_apply,
      smul_eq_mul]
    all_goals ring_nf
    all_goals simp only [Complex.I_sq]
    all_goals ring
  have Pdet : P.det ≠ 0 := by
    set Q : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ :=
      fromBlocks 1 (Complex.I • 1) 1 ((-Complex.I) • 1) with hQ
    have PQ : P * Q = (2 : ℂ) • 1 := by
      rw [hP,hQ,fromBlocks_multiply,← fromBlocks_one,fromBlocks_smul]
      congr 1
      all_goals simp only [Matrix.mul_one,Matrix.mul_smul,smul_smul,smul_zero]
      all_goals refine Matrix.ext fun i j => ?_
      all_goals simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.zero_apply,smul_eq_mul]
      · ring
      · ring
      · ring
      · linear_combination (-2 * (1 : Matrix (Fin r) (Fin r) ℂ) i j) * ii
    intro z
    have e := congrArg det PQ
    rw [det_mul,z,zero_mul,det_smul,det_one,mul_one] at e
    exact pow_ne_zero _ (two_ne_zero) e.symm
  have d := congrArg det conj_eq
  rw [det_mul,det_mul,plus,minus,det_fromBlocks_zero₂₁,mul_comm P.det] at d
  have e := mul_right_cancel₀ Pdet d
  have cj : (u.map (starRingEnd ℂ)).det = conj u.det := (RingHom.map_det (starRingEnd ℂ) u).symm
  have one : u.det * conj u.det = 1 := by
    have h' := congrArg det h
    rw [det_mul,det_conjTranspose,det_one,mul_comm] at h'
    exact h'
  rw [cj,one] at e
  unfold realFrame
  rw [det_reindex_self]
  have f : ((realify u).map Complex.ofRealHom).det = ((realify u).det : ℂ) :=
    (RingHom.map_det Complex.ofRealHom (realify u)).symm
  rw [f] at e
  exact_mod_cast e

theorem plane_frames_equivalent {n r : ℕ} {P : Matrix (Fin n) (Fin n) ℂ}
    {B B' : Matrix (Fin n) (Fin r) ℂ} (b : Bᴴ * B = 1) (bp : B * Bᴴ = P) (b' : B'ᴴ * B' = 1)
    (bp' : B' * B'ᴴ = P) :
    Quotient.mk (frameSetoid (n+n) (r+r)) ⟨realFrame B,realFrame_orthonormal b⟩ =
      Quotient.mk (frameSetoid (n+n) (r+r)) ⟨realFrame B',realFrame_orthonormal b'⟩ := by
  set u := Bᴴ * B' with hu
  have carry : B * u = B' := by
    rw [hu,← Matrix.mul_assoc,bp,← bp',Matrix.mul_assoc,b',Matrix.mul_one]
  have unit : uᴴ * u = 1 := by
    rw [hu,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc B,
      bp,← bp',Matrix.mul_assoc B',b',Matrix.mul_one,b']
  refine Quotient.sound ⟨realFrame u,?_,?_⟩
  · refine mem_specialOrthogonalGroup_iff.mpr ⟨?_,det_realFrame unit⟩
    exact (mem_orthogonalGroup_iff' (Fin (r+r)) ℝ).mpr (realFrame_orthonormal unit)
  · change realFrame B' = realFrame B * realFrame u
    rw [← realFrame_mul,carry]

def bundlePlaneFun {X : Type} [TopologicalSpace X] (p : Bundle X) {r : ℕ} (hp : Columns p r)
    (x : X) : OrientedPlane (p.n+p.n) (r+r) :=
  Quotient.mk _ ⟨realFrame (hp x).choose,realFrame_orthonormal (hp x).choose_spec.1⟩

theorem bundlePlaneFun_eq {X : Type} [TopologicalSpace X] (p : Bundle X) {r : ℕ}
    (hp : Columns p r) (x : X) (B : Matrix (Fin p.n) (Fin r) ℂ) (b : Bᴴ * B = 1)
    (bp : B * Bᴴ = p.proj x) :
    bundlePlaneFun p hp x =
      Quotient.mk _ ⟨realFrame B,realFrame_orthonormal b⟩ :=
  plane_frames_equivalent (hp x).choose_spec.1 (hp x).choose_spec.2 b bp

theorem continuous_bundlePlaneFun {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (p : Bundle X) {r : ℕ} (hp : Columns p r) : Continuous (bundlePlaneFun p hp) := by
  set E : Set (X × Matrix (Fin p.n) (Fin r) ℂ) :=
    {z | z.2ᴴ * z.2 = 1 ∧ z.2 * z.2ᴴ = p.proj z.1} with hE
  have closed_ : IsClosed E :=
    (isClosed_eq (continuous_snd.matrix_conjTranspose.matrix_mul continuous_snd)
      continuous_const).inter (isClosed_eq
        (continuous_snd.matrix_mul continuous_snd.matrix_conjTranspose)
        (p.proj.continuous.comp continuous_fst))
  have compact_ : IsCompact E := by
    have box : IsCompact ((univ : Set X) ×ˢ
        (univ.pi fun _ : Fin p.n => univ.pi fun _ : Fin r => Metric.closedBall (0 : ℂ) 1)) :=
      isCompact_univ.prod (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
        isCompact_closedBall _ _)
    refine box.of_isClosed_subset closed_ fun z hz => ⟨mem_univ _,fun i _ k _ => ?_⟩
    have h := congrFun (congrFun hz.1 k) k
    rw [one_apply_eq,mul_apply] at h
    have sum : ∑ a, Complex.normSq (z.2 a k) = 1 := by
      have e : ∑ a, ((Complex.normSq (z.2 a k) : ℝ) : ℂ) = 1 := by
        rw [← h]
        refine Finset.sum_congr rfl fun a _ => ?_
        exact Complex.normSq_eq_conj_mul_self
      exact_mod_cast e
    have le : Complex.normSq (z.2 i k) ≤ 1 :=
      sum ▸ Finset.single_le_sum (fun a _ => Complex.normSq_nonneg (z.2 a k)) (Finset.mem_univ i)
    rw [Complex.normSq_eq_norm_sq] at le
    rw [mem_closedBall_zero_iff]
    exact (sq_le_one_iff₀ (norm_nonneg _)).mp le
  have : CompactSpace E := isCompact_iff_compactSpace.mp compact_
  let π : C(E, X) := ⟨fun z => z.1.1,continuous_fst.comp continuous_subtype_val⟩
  have onto : Surjective π := fun x =>
    ⟨⟨(x,(hp x).choose),(hp x).choose_spec⟩,rfl⟩
  have quot : IsQuotientMap π := π.continuous.isClosedMap.isQuotientMap π.continuous onto
  refine quot.continuous_iff.mpr ?_
  have e : bundlePlaneFun p hp ∘ π = fun z : E =>
      (Quotient.mk _ ⟨realFrame z.1.2,realFrame_orthonormal z.2.1⟩ :
        OrientedPlane (p.n+p.n) (r+r)) :=
    funext fun z => bundlePlaneFun_eq p hp z.1.1 z.1.2 z.2.1 z.2.2
  rw [e]
  refine continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)
  exact continuous_realFrame (continuous_snd.comp continuous_subtype_val)

def bundlePlane {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (p : Bundle X)
    {r : ℕ} (hp : Columns p r) : C(X, OrientedPlane (p.n+p.n) (r+r)) :=
  ⟨bundlePlaneFun p hp,continuous_bundlePlaneFun p hp⟩

theorem operator_bundlePlane {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (p : Bundle X) {r : ℕ} (hp : Columns p r) (x : X) :
    planeOperator true (bundlePlane p hp x) = realFrame (p.proj x) := by
  change planeOperator true (bundlePlaneFun p hp x) = _
  unfold bundlePlaneFun
  rw [planeOperator_true]
  change realFrame (hp x).choose * (realFrame (hp x).choose)ᵀ = _
  rw [realFrame_transpose,← realFrame_mul,(hp x).choose_spec.2]

theorem Columns.le {X : Type} [TopologicalSpace X] [Nonempty X] {p : Bundle X} {r : ℕ}
    (hp : Columns p r) : r ≤ p.n := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨B,b,-⟩ := hp x
  have h : (Bᴴ * B).rank = r := by
    rw [b,rank_one,Fintype.card_fin]
  calc r = (Bᴴ * B).rank := h.symm
    _ ≤ B.rank := rank_mul_le_right _ _
    _ ≤ p.n := B.rank_le_card_height.trans_eq (Fintype.card_fin _)

theorem Columns.unique {X : Type} [TopologicalSpace X] [Nonempty X] {p : Bundle X} {r s : ℕ}
    (hp : Columns p r) (hs : Columns p s) : r = s := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨B,b,bp⟩ := hp x
  obtain ⟨C,c,cp⟩ := hs x
  have t : ∀ {m : ℕ} (D : Matrix (Fin p.n) (Fin m) ℂ), Dᴴ * D = 1 → D * Dᴴ = p.proj x →
      (p.proj x).trace = m := by
    intro m D d dp
    rw [← dp,trace_mul_comm,d,trace_one,Fintype.card_fin]
  exact_mod_cast (t B b bp).symm.trans (t C c cp)

theorem exists_columns_connected {X : Type} [TopologicalSpace X] [ConnectedSpace X]
    (p : Bundle X) : ∃ r, Columns p r := by
  obtain ⟨x0⟩ := ConnectedSpace.toNonempty (α := X)
  refine ⟨Module.finrank ℂ (LinearMap.range (toLin' (p.proj x0))),fun x => ?_⟩
  have t : ∀ y, (p.proj y).trace = Module.finrank ℂ (LinearMap.range (toLin' (p.proj y))) := by
    intro y
    obtain ⟨U,u,up⟩ := exists_columns (p.proj y) (p.idem y) (p.herm y)
    have h : (p.proj y).trace = (U * Uᴴ).trace := by rw [up]
    rw [h,trace_mul_comm,u,trace_one,Fintype.card_fin]
  have constant : ∀ y, Module.finrank ℂ (LinearMap.range (toLin' (p.proj y))) =
      Module.finrank ℂ (LinearMap.range (toLin' (p.proj x0))) := by
    intro y
    have cont : Continuous fun z => (p.proj z).trace := p.proj.continuous.matrix_trace
    have loc : IsLocallyConstant fun z => Module.finrank ℂ (LinearMap.range (toLin' (p.proj z))) := by
      rw [IsLocallyConstant.iff_continuous]
      have emb : Topology.IsEmbedding (fun m : ℕ => (m : ℂ)) :=
        Complex.isometry_ofReal.isEmbedding.comp Nat.isClosedEmbedding_coe_real.isEmbedding
      refine emb.continuous_iff.mpr ?_
      have e : ((fun m : ℕ => (m : ℂ)) ∘
          fun z => Module.finrank ℂ (LinearMap.range (toLin' (p.proj z)))) =
            fun z => (p.proj z).trace := funext fun z => (t z).symm
      rw [e]
      exact cont
    exact loc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ y) (mem_univ x0)
  obtain ⟨U,u,up⟩ := exists_columns (p.proj x) (p.idem x) (p.herm x)
  refine ⟨U.submatrix id (finCongr (constant x).symm),?_,?_⟩
  · rw [conjTranspose_submatrix,← submatrix_mul _ _ _ _ _ bijective_id,u,
      submatrix_one_equiv]
  · rw [conjTranspose_submatrix,submatrix_mul_equiv,submatrix_id_id,up]

def bundleClass {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [ConnectedSpace X]
    (p : Bundle X) : PowerSeries (Even' X) :=
  have : Nonempty X := ConnectedSpace.toNonempty
  total c (Nat.add_le_add (exists_columns_connected p).choose_spec.le
      (exists_columns_connected p).choose_spec.le)
    (bundlePlane p (exists_columns_connected p).choose_spec)

theorem bundleClass_eq {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [ConnectedSpace X] (p : Bundle X) {r : ℕ} (hp : Columns p r) (h : r+r ≤ p.n+p.n) :
    bundleClass c p = total c h (bundlePlane p hp) := by
  have : Nonempty X := ConnectedSpace.toNonempty
  have key : ∀ s (hs : Columns p s) (h' : s+s ≤ p.n+p.n),
      total c h' (bundlePlane p hs) = total c h (bundlePlane p hp) := by
    intro s hs h'
    obtain rfl := hs.unique hp
    rfl
  exact key _ _ _

theorem bundleClass_equivalent (hc : ∀ j, IsLinearStableCocycle (c j))
    (hn : ∀ j, LinearNormalizedPontryagin j (c j)) {X : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [ConnectedSpace X] {p q : Bundle X}
    (e : Equivalent p q) : bundleClass c p = bundleClass c q := by
  have : Nonempty X := ConnectedSpace.toNonempty
  obtain ⟨v,hv⟩ := e
  obtain ⟨r,hp⟩ := exists_columns_connected p
  have hq : Columns q r := by
    intro x
    obtain ⟨B,b,bp⟩ := hp x
    refine ⟨v x * B,?_,?_⟩
    · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (v x)ᴴ,(hv x).1,← bp,
        Matrix.mul_assoc,b,Matrix.mul_one,b]
    · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc B,bp,← (hv x).1,
        show v x * ((v x)ᴴ * v x * (v x)ᴴ) = (v x * (v x)ᴴ) * (v x * (v x)ᴴ) by
          simp only [Matrix.mul_assoc],(hv x).2,q.idem]
  have lp : r+r ≤ p.n+p.n := Nat.add_le_add hp.le hp.le
  have lq : r+r ≤ q.n+q.n := Nat.add_le_add hq.le hq.le
  rw [bundleClass_eq c p hp lp,bundleClass_eq c q hq lq]
  refine total_isometry c hc hn lp lq _ _
    ⟨fun x => realFrame (v x),continuous_realFrame v.continuous⟩ (fun x => ?_) fun x => ?_
  · change (realFrame (v x))ᵀ * realFrame (v x) = _
    rw [realFrame_transpose,← realFrame_mul,(hv x).1,operator_bundlePlane]
  · change realFrame (v x) * (realFrame (v x))ᵀ = _
    rw [realFrame_transpose,← realFrame_mul,(hv x).2,operator_bundlePlane]

theorem bundleClass_pull {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [ConnectedSpace X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
    (p : Bundle X) (f : C(Y,X)) :
    bundleClass c (p.pull f) =
      PowerSeries.map (simplicialEvenPullback (TopCat.toSSet.map (TopCat.ofHom f)))
        (bundleClass c p) := by
  have : Nonempty X := ConnectedSpace.toNonempty
  have : Nonempty Y := ConnectedSpace.toNonempty
  obtain ⟨r,hp⟩ := exists_columns_connected p
  have hq : Columns (p.pull f) r := fun y => hp (f y)
  have lp : r+r ≤ p.n+p.n := Nat.add_le_add hp.le hp.le
  rw [bundleClass_eq c p hp lp,bundleClass_eq c (p.pull f) hq lp,← total_pull]
  refine congrArg _ ?_
  refine ContinuousMap.ext fun y => ?_
  obtain ⟨B,b,bp⟩ := hp (f y)
  exact (bundlePlaneFun_eq (p.pull f) hq y B b bp).trans
    (bundlePlaneFun_eq p hp (f y) B b bp).symm

theorem bundleClass_const {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [ConnectedSpace X] (p : Bundle X) (P : Matrix (Fin p.n) (Fin p.n) ℂ)
    (h : ∀ x, p.proj x = P) : bundleClass c p = 1 := by
  obtain ⟨x0⟩ := ConnectedSpace.toNonempty (α := X)
  have : Nonempty X := ⟨x0⟩
  obtain ⟨r,hp⟩ := exists_columns_connected p
  have lp : r+r ≤ p.n+p.n := Nat.add_le_add hp.le hp.le
  rw [bundleClass_eq c p hp lp]
  have e : bundlePlane p hp = ContinuousMap.const X (bundlePlane p hp x0) := by
    refine ContinuousMap.ext fun x => ?_
    obtain ⟨B,b,bp⟩ := hp x
    have bp0 : B * Bᴴ = p.proj x0 := by rw [bp,h,h]
    exact (bundlePlaneFun_eq p hp x B b bp).trans (bundlePlaneFun_eq p hp x0 B b bp0).symm
  rw [e,total_const]

theorem realFrame_blockMat (a b : ℕ) :
    ∃ e : Fin ((a+a)+(b+b)) ≃ Fin ((a+b)+(a+b)), ∀ (P : Matrix (Fin a) (Fin a) ℂ)
      (Q : Matrix (Fin b) (Fin b) ℂ),
      realBlock (realFrame P) (realFrame Q) = (realFrame (blockMat P Q)).submatrix e e := by
  let τ : (Fin a ⊕ Fin a) ⊕ (Fin b ⊕ Fin b) ≃ (Fin a ⊕ Fin b) ⊕ (Fin a ⊕ Fin b) :=
    Equiv.sumSumSumComm _ _ _ _
  refine ⟨finSumFinEquiv.symm.trans ((Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
    (τ.trans ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv))),
    fun P Q => ?_⟩
  have inner : ∀ u v : (Fin a ⊕ Fin b) ⊕ (Fin a ⊕ Fin b),
      realify (blockMat P Q) (Sum.map finSumFinEquiv finSumFinEquiv u)
        (Sum.map finSumFinEquiv finSumFinEquiv v) = realify (fromBlocks P 0 0 Q) u v := by
    intro u v
    rcases u with u | u <;> rcases v with v | v <;>
      simp [realify,blockMat,reindex_apply]
  have blocks : ∀ u v : (Fin a ⊕ Fin a) ⊕ (Fin b ⊕ Fin b),
      realify (fromBlocks P 0 0 Q) (τ u) (τ v) =
        fromBlocks (realify P) 0 0 (realify Q) u v := by
    intro u v
    rcases u with (u | u) | (u | u) <;> rcases v with (v | v) | (v | v) <;>
      first
        | rfl
        | simp [realify,τ,Equiv.sumSumSumComm]
  refine Matrix.ext fun i j => ?_
  change fromBlocks (realFrame P) 0 0 (realFrame Q) (finSumFinEquiv.symm i)
      (finSumFinEquiv.symm j) =
    realify (blockMat P Q)
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.map finSumFinEquiv finSumFinEquiv
        (τ (Sum.map finSumFinEquiv.symm finSumFinEquiv.symm (finSumFinEquiv.symm i))))))
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.map finSumFinEquiv finSumFinEquiv
        (τ (Sum.map finSumFinEquiv.symm finSumFinEquiv.symm (finSumFinEquiv.symm j))))))
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,inner,blocks]
  rcases finSumFinEquiv.symm i with u | u <;> rcases finSumFinEquiv.symm j with v | v <;> rfl

theorem bundleClass_add (hc : ∀ j, IsLinearStableCocycle (c j))
    (hn : ∀ j, LinearNormalizedPontryagin j (c j)) {X : Type} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [ConnectedSpace X] (p q : Bundle X) :
    bundleClass c (p.add q) = bundleClass c p * bundleClass c q := by
  have : Nonempty X := ConnectedSpace.toNonempty
  obtain ⟨r,hp⟩ := exists_columns_connected p
  obtain ⟨s,hq⟩ := exists_columns_connected q
  have hs : Columns (p.add q) (r+s) := by
    intro x
    obtain ⟨B,b,bp⟩ := hp x
    obtain ⟨C,d,cp⟩ := hq x
    refine ⟨blockMat B C,?_,?_⟩
    · change (blockMat B C)ᴴ * blockMat B C = 1
      rw [blockMat_conjTranspose,blockMat_mul,b,d]
      unfold blockMat
      rw [fromBlocks_one,reindex_apply,submatrix_one_equiv]
    · change blockMat B C * (blockMat B C)ᴴ = blockMat (p.proj x) (q.proj x)
      rw [blockMat_conjTranspose,blockMat_mul,bp,cp]
  have lp : r+r ≤ p.n+p.n := Nat.add_le_add hp.le hp.le
  have lq : s+s ≤ q.n+q.n := Nat.add_le_add hq.le hq.le
  have ls : (r+s)+(r+s) ≤ (p.n+q.n)+(p.n+q.n) :=
    Nat.add_le_add (Nat.add_le_add hp.le hq.le) (Nat.add_le_add hp.le hq.le)
  rw [bundleClass_eq c (p.add q) hs ls,bundleClass_eq c p hp lp,bundleClass_eq c q hq lq,
    ← total_planeSum c hc hn lp lq (Nat.add_le_add lp lq)]
  obtain ⟨π,hπ⟩ := realFrame_blockMat p.n q.n
  have e : (r+r)+(s+s) = (r+s)+(r+s) := by omega
  have key : ∀ (m : ℕ) (e : (r+r)+(s+s) = m) (hm : m ≤ (p.n+q.n)+(p.n+q.n))
      (F : C(X, OrientedPlane ((p.n+q.n)+(p.n+q.n)) m))
      (P : ∀ x, planeOperator true (F x) = realFrame ((p.add q).proj x)),
      total c hm F = total c (Nat.add_le_add lp lq)
        ((planeSum (p.n+p.n) (r+r) (q.n+q.n) (s+s)).comp
          ((bundlePlane p hp).prodMk (bundlePlane q hq))) := by
    rintro m rfl hm F P
    refine (total_reindex c hc hn hm (Nat.add_le_add lp lq) π F _ fun x => ?_).symm
    have sum : planeOperator true (planeSum (p.n+p.n) (r+r) (q.n+q.n) (s+s)
        (bundlePlane p hp x,bundlePlane q hq x)) =
          realBlock (planeOperator true (bundlePlane p hp x))
            (planeOperator true (bundlePlane q hq x)) := by
      obtain ⟨A,hA⟩ := Quotient.mk_surjective (bundlePlane p hp x)
      obtain ⟨B,hB⟩ := Quotient.mk_surjective (bundlePlane q hq x)
      rw [← hA,← hB]
      change planeOperator true (Quotient.mk _ (frameSum A B)) = _
      rw [planeOperator_true,planeOperator_true,planeOperator_true]
      change realBlock A.1 B.1 * (realBlock A.1 B.1)ᵀ = _
      rw [realBlock_transpose,realBlock_mul]
    change planeOperator true (planeSum (p.n+p.n) (r+r) (q.n+q.n) (s+s)
      (bundlePlane p hp x,bundlePlane q hq x)) = (planeOperator true (F x)).submatrix π π
    rw [sum,operator_bundlePlane,operator_bundlePlane,P,hπ]
    rfl
  exact key _ e ls _ fun x => operator_bundlePlane (p.add q) hs x

end Novikov.Serre
