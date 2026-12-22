module

public import Novikov.SerreClass.Projection.Plane
public import Novikov.SerreClass.Projection.Sum

@[expose] public section

noncomputable section

open Matrix Set Function Module Novikov.PontryaginDef
open scoped ComplexOrder Matrix.Norms.L2Operator Topology unitInterval Topology.Homotopy

namespace Novikov.Serre

open VectorK

section Trivial

variable {X : Type} [TopologicalSpace X]

def complement (p : Bundle X) : Bundle X where
  n := p.n
  proj := ⟨fun x => 1 - p.proj x,continuous_const.sub p.proj.continuous⟩
  idem x := IsIdempotentElem.one_sub (p.idem x)
  herm x := by
    change (1 - p.proj x)ᴴ = 1 - p.proj x
    rw [conjTranspose_sub,conjTranspose_one,p.herm]

theorem equivalent_add_complement (p : Bundle X) :
    Equivalent (p.add (complement p)) (trivialBundle X p.n) := by
  let w : X → Matrix (Fin p.n) (Fin (p.n+p.n)) ℂ := fun x =>
    (fromCols (p.proj x) (1 - p.proj x)).submatrix id finSumFinEquiv.symm
  have wc : Continuous w := by
    refine Continuous.matrix_submatrix (continuous_matrix fun i j => ?_) _ _
    cases j with
    | inl j => exact p.proj.continuous.matrix_elem i j
    | inr j => exact (complement p).proj.continuous.matrix_elem i j
  refine ⟨⟨w,wc⟩,fun x => ?_⟩
  have h : (1 - p.proj x)ᴴ = 1 - p.proj x := (complement p).herm x
  have i1 : p.proj x * (1 - p.proj x) = 0 := by
    rw [Matrix.mul_sub,Matrix.mul_one,p.idem,sub_self]
  have i2 : (1 - p.proj x) * p.proj x = 0 := by
    rw [Matrix.sub_mul,Matrix.one_mul,p.idem,sub_self]
  have i3 : (1 - p.proj x) * (1 - p.proj x) = 1 - p.proj x := (complement p).idem x
  change (w x)ᴴ * w x = blockMat (p.proj x) (1 - p.proj x) ∧
    w x * (w x)ᴴ = (1 : Matrix (Fin p.n) (Fin p.n) ℂ)
  have adj : (w x)ᴴ =
      (fromRows (p.proj x) (1 - p.proj x)).submatrix finSumFinEquiv.symm id := by
    change ((fromCols (p.proj x) (1 - p.proj x)).submatrix id finSumFinEquiv.symm)ᴴ = _
    rw [conjTranspose_submatrix,conjTranspose_fromCols_eq_fromRows_conjTranspose,p.herm,h]
  rw [adj]
  constructor
  · change (fromRows (p.proj x) (1 - p.proj x)).submatrix finSumFinEquiv.symm (Equiv.refl _) *
        (fromCols (p.proj x) (1 - p.proj x)).submatrix (Equiv.refl _) finSumFinEquiv.symm = _
    rw [submatrix_mul_equiv,fromRows_mul_fromCols,p.idem,i1,i2,i3]
    rfl
  · change (fromCols (p.proj x) (1 - p.proj x)).submatrix id finSumFinEquiv.symm *
        (fromRows (p.proj x) (1 - p.proj x)).submatrix finSumFinEquiv.symm id = _
    rw [submatrix_mul_equiv,fromCols_mul_fromRows,p.idem,i3,add_sub_cancel,submatrix_id_id]

theorem exists_trivial_of_cls_eq {a b : Bundle X} (h : cls a = cls b) :
    ∃ m, Equivalent (a.add (trivialBundle X m)) (b.add (trivialBundle X m)) := by
  obtain ⟨c,hc⟩ := (AddLocalization.addMonoidOf
    (⊤ : AddSubmonoid (Classes X))).eq_iff_exists.mp h
  obtain ⟨p,hp⟩ := Quotient.mk_surjective (c : Classes X)
  refine ⟨p.n,Quotient.exact (s := bundleSetoid X) ?_⟩
  have t : (Quotient.mk _ (trivialBundle X p.n) : Classes X) =
      Quotient.mk _ (complement p) + Quotient.mk _ p := by
    rw [add_comm]
    exact (Quotient.sound (equivalent_add_complement p)).symm
  change (Quotient.mk _ a : Classes X) + Quotient.mk _ (trivialBundle X p.n) =
    Quotient.mk _ b + Quotient.mk _ (trivialBundle X p.n)
  rw [t,add_comm,add_comm (Quotient.mk _ b : Classes X),add_assoc,add_assoc,hp,hc]

end Trivial

section Realify

variable {l m n : Type*} [Fintype m]

def realify (M : Matrix l n ℂ) : Matrix (l ⊕ l) (n ⊕ n) ℝ :=
  fromBlocks (M.map Complex.re) (-(M.map Complex.im)) (M.map Complex.im) (M.map Complex.re)

theorem realify_mul (M : Matrix l m ℂ) (N : Matrix m n ℂ) :
    realify (M * N) = realify M * realify N := by
  have r : (M * N).map Complex.re = M.map Complex.re * N.map Complex.re +
      -(M.map Complex.im) * N.map Complex.im := by
    refine Matrix.ext fun i j => ?_
    simp only [map_apply,Matrix.add_apply,mul_apply,Matrix.neg_apply,Complex.re_sum,
      Complex.mul_re,neg_mul,Finset.sum_neg_distrib,Finset.sum_sub_distrib,← sub_eq_add_neg]
  have s : (M * N).map Complex.im = M.map Complex.im * N.map Complex.re +
      M.map Complex.re * N.map Complex.im := by
    refine Matrix.ext fun i j => ?_
    simp only [map_apply,Matrix.add_apply,mul_apply,Complex.im_sum,Complex.mul_im,
      Finset.sum_add_distrib,add_comm]
  unfold realify
  rw [fromBlocks_multiply,r,s]
  congr 1
  all_goals simp only [Matrix.neg_mul,Matrix.mul_neg,neg_add_rev,add_comm]

theorem realify_conjTranspose (M : Matrix l n ℂ) : realify Mᴴ = (realify M)ᵀ := by
  unfold realify
  rw [fromBlocks_transpose]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp

theorem realify_ofReal (P : Matrix l n ℝ) :
    realify (P.map Complex.ofRealHom) = fromBlocks P 0 0 P := by
  unfold realify
  congr 1
  refine Matrix.ext fun i j => ?_
  simp

theorem continuous_realify {Z : Type*} [TopologicalSpace Z] {M : Z → Matrix l n ℂ}
    (h : Continuous M) : Continuous fun z => realify (M z) :=
  Continuous.matrix_fromBlocks (h.matrix_map Complex.continuous_re)
    (h.matrix_map Complex.continuous_im).neg (h.matrix_map Complex.continuous_im)
    (h.matrix_map Complex.continuous_re)

end Realify

section Rotate

variable {N R : ℕ}

theorem planeOperator_transpose (P : OrientedPlane N R) :
    (planeOperator true P)ᵀ = planeOperator true P := by
  obtain ⟨A,rfl⟩ := Quotient.mk_surjective P
  rw [planeOperator_true,transpose_mul,transpose_transpose]

theorem planeOperator_mul_frame (A : Frame N R) :
    planeOperator true (Quotient.mk (frameSetoid N R) A) * A.1 = A.1 := by
  rw [planeOperator_true,Matrix.mul_assoc,A.2,Matrix.mul_one]

def IsometricPairs (N R M : ℕ) : Set (Matrix (Fin M) (Fin N) ℝ × OrientedPlane N R) :=
  {z | z.1ᵀ * z.1 = planeOperator true z.2}

theorem image_frame {M : ℕ} {T : Matrix (Fin M) (Fin N) ℝ} {A : Frame N R}
    (h : Tᵀ * T = planeOperator true (Quotient.mk (frameSetoid N R) A)) :
    (T * A.1)ᵀ * (T * A.1) = 1 := by
  rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Tᵀ,h,planeOperator_mul_frame,A.2]

def imagePlane (N R M : ℕ) : C(IsometricPairs N R M, OrientedPlane M R) where
  toFun z := Quotient.mk _ ⟨z.1.1 * z.1.2.out.1,image_frame (by
    rw [Quotient.out_eq]
    exact z.2)⟩
  continuous_toFun := by
    let π : Matrix (Fin M) (Fin N) ℝ × Frame N R →
        Matrix (Fin M) (Fin N) ℝ × OrientedPlane N R :=
      Prod.map id (Quotient.mk (frameSetoid N R))
    have open_ : IsOpenQuotientMap π :=
      IsOpenQuotientMap.id.prodMap isOpenQuotientMap_orientedPlane
    have quot : Topology.IsQuotientMap ((IsometricPairs N R M).restrictPreimage π) :=
      (open_.isOpenMap.restrictPreimage _).isQuotientMap
        (open_.continuous.restrictPreimage)
        ((IsometricPairs N R M).restrictPreimage_surjective open_.surjective)
    refine quot.continuous_iff.mpr ?_
    have val : ∀ w : π ⁻¹' IsometricPairs N R M,
        (Quotient.mk (frameSetoid M R) ⟨w.1.1 * (Quotient.mk (frameSetoid N R) w.1.2).out.1,
          image_frame (by rw [Quotient.out_eq]; exact w.2)⟩ : OrientedPlane M R) =
        Quotient.mk _ ⟨w.1.1 * w.1.2.1,image_frame w.2⟩ := by
      intro w
      refine Quotient.sound ?_
      obtain ⟨g,hg,e⟩ := Quotient.mk_out (s := frameSetoid N R) w.1.2
      refine ⟨g,hg,?_⟩
      change w.1.1 * w.1.2.1 = w.1.1 * (Quotient.mk (frameSetoid N R) w.1.2).out.1 * g
      rw [e,Matrix.mul_assoc]
    refine Continuous.congr ?_ fun w => (val w).symm
    refine continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)
    exact (continuous_fst.comp continuous_subtype_val).matrix_mul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))

theorem imagePlane_mk {M : ℕ} (T : Matrix (Fin M) (Fin N) ℝ) (A : Frame N R)
    (h : (T,(Quotient.mk (frameSetoid N R) A : OrientedPlane N R)) ∈ IsometricPairs N R M) :
    imagePlane N R M ⟨(T,Quotient.mk _ A),h⟩ = Quotient.mk _ ⟨T * A.1,image_frame h⟩ := by
  refine Quotient.sound ?_
  obtain ⟨g,hg,e⟩ := Quotient.mk_out (s := frameSetoid N R) A
  refine ⟨g,hg,?_⟩
  change T * A.1 = T * (Quotient.mk (frameSetoid N R) A).out.1 * g
  rw [e,Matrix.mul_assoc]

theorem constant_of_planeOperator {S : Type*} [TopologicalSpace S] [PreconnectedSpace S]
    (E : C(S, OrientedPlane N R)) (M : Matrix (Fin N) (Fin N) ℝ)
    (h : ∀ x, planeOperator true (E x) = M) (x y : S) : E x = E y := by
  obtain ⟨A0,hA0⟩ := Quotient.mk_surjective (E x)
  have M0 : A0.1 * A0.1ᵀ = M := by
    rw [← planeOperator_true,hA0,h]
  let s : OrientedPlane N R → ℝ := Quotient.lift (fun B : Frame N R => (A0.1ᵀ * B.1).det)
    fun B C hBC => by
      obtain ⟨g,hg,e⟩ := hBC
      rw [e,← Matrix.mul_assoc,det_mul (A0.1ᵀ * B.1),(mem_specialOrthogonalGroup_iff.mp hg).2,
        mul_one]
  have sc : Continuous s :=
    Continuous.quotient_lift
      (continuous_const.matrix_mul continuous_subtype_val).matrix_det _
  have key : ∀ z, ∀ B : Frame N R, (Quotient.mk (frameSetoid N R) B : OrientedPlane N R) = E z →
      (A0.1ᵀ * B.1)ᵀ * (A0.1ᵀ * B.1) = 1 ∧ A0.1 * (A0.1ᵀ * B.1) = B.1 := by
    intro z B hB
    have MB : B.1 * B.1ᵀ = M := by
      rw [← planeOperator_true,hB,h]
    have fix : A0.1 * (A0.1ᵀ * B.1) = B.1 := by
      rw [← Matrix.mul_assoc,M0,← MB,Matrix.mul_assoc,B.2,Matrix.mul_one]
    refine ⟨?_,fix⟩
    rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,fix,B.2]
  have pm : ∀ z, s (E z) = 1 ∨ s (E z) = -1 := by
    intro z
    obtain ⟨B,hB⟩ := Quotient.mk_surjective (E z)
    have o := congrArg det (key z B hB).1
    rw [det_mul,det_transpose,det_one] at o
    rw [← hB]
    exact mul_self_eq_one_iff.mp o
  have one : s (E x) = 1 := by
    rw [← hA0]
    change (A0.1ᵀ * A0.1).det = 1
    rw [A0.2,det_one]
  have clopen : IsClopen {z | s (E z) = 1} := by
    refine ⟨isClosed_eq (sc.comp E.continuous) continuous_const,?_⟩
    have e : {z | s (E z) = 1} = {z | 0 < s (E z)} := by
      ext z
      refine ⟨fun c => ?_,fun c => ?_⟩
      · change 0 < s (E z)
        rw [show s (E z) = 1 from c]
        exact one_pos
      · rcases pm z with d | d
        · exact d
        · change 0 < s (E z) at c
          rw [d] at c
          linarith
    rw [e]
    exact isOpen_lt continuous_const (sc.comp E.continuous)
  have all : {z | s (E z) = 1} = univ := clopen.eq_univ ⟨x,one⟩
  have sy : s (E y) = 1 := by
    have m : y ∈ {z | s (E z) = 1} := all ▸ mem_univ y
    exact m
  obtain ⟨B,hB⟩ := Quotient.mk_surjective (E y)
  rw [← hA0,← hB]
  refine Quotient.sound ⟨A0.1ᵀ * B.1,mem_specialOrthogonalGroup_iff.mpr
    ⟨(mem_orthogonalGroup_iff' (Fin R) ℝ).mpr (key y B hB).1,?_⟩,(key y B hB).2.symm⟩
  rw [← hB] at sy
  exact sy

theorem nullhomotopic_of_isometry {S : Type*} [TopologicalSpace S] [PreconnectedSpace S]
    [Nonempty S] (G : C(S, OrientedPlane N R)) (U : OrientedPlane N R)
    (W : C(S, Matrix (Fin N) (Fin N) ℝ)) (h1 : ∀ x, (W x)ᵀ * W x = planeOperator true (G x))
    (h2 : ∀ x, W x * (W x)ᵀ = planeOperator true U) :
    ((sumRight N R (padFrame N)).comp G).Nullhomotopic := by
  let P : S → Matrix (Fin N) (Fin N) ℝ := fun x => planeOperator true (G x)
  let T : ℝ → S → Matrix (Fin (N+N)) (Fin N) ℝ := fun θ x =>
    (fromRows (Real.cos θ • P x) (Real.sin θ • W x)).submatrix finSumFinEquiv.symm id
  have Pi_ : ∀ x, P x * P x = P x := fun x => planeOperator_idem true (G x)
  have Pt : ∀ x, (P x)ᵀ = P x := fun x => planeOperator_transpose (G x)
  have gram : ∀ θ x, (T θ x)ᵀ * T θ x = P x := by
    intro θ x
    change ((fromRows (Real.cos θ • P x) (Real.sin θ • W x)).submatrix finSumFinEquiv.symm id)ᵀ *
      (fromRows (Real.cos θ • P x) (Real.sin θ • W x)).submatrix finSumFinEquiv.symm id = _
    rw [transpose_submatrix,transpose_fromRows]
    change (fromCols (Real.cos θ • P x)ᵀ (Real.sin θ • W x)ᵀ).submatrix (Equiv.refl _)
        finSumFinEquiv.symm *
      (fromRows (Real.cos θ • P x) (Real.sin θ • W x)).submatrix finSumFinEquiv.symm
        (Equiv.refl _) = _
    rw [submatrix_mul_equiv,fromCols_mul_fromRows,transpose_smul,transpose_smul,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,Pt,Pi_,h1,smul_smul,smul_smul]
    change (Real.cos θ * Real.cos θ) • P x + (Real.sin θ * Real.sin θ) • P x = P x
    rw [← add_smul,← sq,← sq,Real.cos_sq_add_sin_sq,one_smul]
  have Tc : Continuous fun p : I × S => T (Real.pi/2 * p.1) p.2 := by
    have θc : Continuous fun p : I × S => Real.pi/2 * (p.1:ℝ) :=
      continuous_const.mul (continuous_subtype_val.comp continuous_fst)
    have Pc : Continuous fun p : I × S => P p.2 :=
      (continuous_planeOperator true).comp (G.continuous.comp continuous_snd)
    have Wc : Continuous fun p : I × S => W p.2 := W.continuous.comp continuous_snd
    refine Continuous.matrix_submatrix (continuous_matrix fun i j => ?_) _ _
    cases i with
    | inl i => exact ((Real.continuous_cos.comp θc).smul Pc).matrix_elem i j
    | inr i => exact ((Real.continuous_sin.comp θc).smul Wc).matrix_elem i j
  let H : C(I × S, OrientedPlane (N+N) R) := (imagePlane N R (N+N)).comp
    ⟨fun p => ⟨(T (Real.pi/2 * p.1) p.2,G p.2),gram _ _⟩,
      (Tc.prodMk (G.continuous.comp continuous_snd)).subtype_mk _⟩
  have value : ∀ (t : I) (x : S) (A : Frame N R) (hA : Quotient.mk (frameSetoid N R) A = G x),
      H (t,x) = Quotient.mk _ ⟨T (Real.pi/2 * t) x * A.1,image_frame (by rw [gram,hA])⟩ := by
    intro t x A hA
    have m : (T (Real.pi/2 * t) x,
        (Quotient.mk (frameSetoid N R) A : OrientedPlane N R)) ∈ IsometricPairs N R (N+N) := by
      change _ = planeOperator true (Quotient.mk _ A)
      rw [hA,gram]
    refine Eq.trans ?_ (imagePlane_mk _ A m)
    exact congrArg (imagePlane N R (N+N)) (Subtype.ext (Prod.ext rfl hA.symm))
  have stack : ∀ θ x (A : Frame N R), T θ x * A.1 =
      (fromRows (Real.cos θ • P x * A.1) (Real.sin θ • W x * A.1)).submatrix
        finSumFinEquiv.symm id := by
    intro θ x A
    rw [← fromRows_mul]
    rfl
  have start : ∀ x, H (0,x) = sumRight N R (padFrame N) (G x) := by
    intro x
    obtain ⟨A,hA⟩ := Quotient.mk_surjective (G x)
    refine (value 0 x A hA).trans (Eq.trans ?_ (congrArg (sumRight N R (padFrame N)) hA))
    rw [sumRight_mk]
    refine congrArg (Quotient.mk _) (Subtype.ext (Matrix.ext fun i j => ?_))
    have PA : P x * A.1 = A.1 := by
      change planeOperator true (G x) * A.1 = A.1
      rw [← hA,planeOperator_mul_frame]
    have z : Real.pi/2 * ((0:I):ℝ) = 0 := by
      change Real.pi/2 * 0 = 0
      rw [mul_zero]
    change (T (Real.pi/2 * ((0:I):ℝ)) x * A.1 : Matrix (Fin (N+N)) (Fin R) ℝ) i j =
      realBlock A.1 (padFrame N).1 i j
    rw [z,stack,Real.cos_zero,Real.sin_zero,one_smul,zero_smul,Matrix.zero_mul,PA]
    induction i using Fin.addCases with
    | left i =>
      refine Eq.trans ?_ (realBlock_ll A.1 (padFrame N).1 i j).symm
      rw [submatrix_apply,finSumFinEquiv_symm_apply_castAdd]
      rfl
    | right i =>
      refine Eq.trans ?_ (realBlock_rl A.1 (padFrame N).1 i j).symm
      rw [submatrix_apply,finSumFinEquiv_symm_apply_natAdd]
      rfl
  have finish : ∀ x, planeOperator true (H (1,x)) =
      (fromBlocks 0 0 0 (planeOperator true U)).submatrix finSumFinEquiv.symm
        finSumFinEquiv.symm := by
    intro x
    obtain ⟨A,hA⟩ := Quotient.mk_surjective (G x)
    rw [value 1 x A hA,planeOperator_true]
    have AA : A.1 * A.1ᵀ = P x := by
      change _ = planeOperator true (G x)
      rw [← hA,planeOperator_true]
    have q : Real.pi/2 * ((1:I):ℝ) = Real.pi/2 := by
      change Real.pi/2 * 1 = Real.pi/2
      rw [mul_one]
    have e : T (Real.pi/2) x = (fromRows 0 (W x)).submatrix finSumFinEquiv.symm id := by
      change (fromRows (Real.cos (Real.pi/2) • P x) (Real.sin (Real.pi/2) • W x)).submatrix
        finSumFinEquiv.symm id = _
      rw [Real.cos_pi_div_two,Real.sin_pi_div_two,zero_smul,one_smul]
    change (T (Real.pi/2 * ((1:I):ℝ)) x * A.1) * (T (Real.pi/2 * ((1:I):ℝ)) x * A.1)ᵀ = _
    rw [q,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc A.1,AA,e,transpose_submatrix,
      transpose_fromRows,transpose_zero]
    change (fromRows 0 (W x)).submatrix finSumFinEquiv.symm (Equiv.refl _) *
      ((P x).submatrix (Equiv.refl _) (Equiv.refl _) *
        (fromCols 0 (W x)ᵀ).submatrix (Equiv.refl _) finSumFinEquiv.symm) = _
    rw [submatrix_mul_equiv,submatrix_mul_equiv,mul_fromCols,Matrix.mul_zero,fromRows_mul_fromCols]
    have c : W x * (P x * (W x)ᵀ) = planeOperator true U := by
      change W x * (planeOperator true (G x) * (W x)ᵀ) = _
      rw [← h1,Matrix.mul_assoc,← Matrix.mul_assoc (W x),h2,planeOperator_idem]
    rw [c]
    simp only [Matrix.zero_mul,Matrix.mul_zero]
  obtain ⟨x0⟩ := ‹Nonempty S›
  let E : C(S, OrientedPlane (N+N) R) :=
    H.comp ((ContinuousMap.const S 1).prodMk (ContinuousMap.id S))
  have const : ∀ x, E x = E x0 := fun x => constant_of_planeOperator E _ finish x x0
  exact ⟨E x0,⟨{ toContinuousMap := H
                 map_zero_left := start
                 map_one_left := const }⟩⟩

end Rotate

theorem isOfFinOrder_of_cls_planeBundle_eq {S : Type} [TopologicalSpace S] [CompactSpace S]
    [T2Space S] {n k d : ℕ} (c : SphereModel n S) (hk : n+1 < k) (hd : n+1 < d)
    (V : OrientedPlane (k+d) k) (a : Ω^ (Fin (n+1)) (OrientedPlane (k+d) k) V)
    (h : cls (planeBundle (c.descLoop a)) =
      cls (planeBundle (ContinuousMap.const S V))) :
    IsOfFinOrder (show π_ (n+1) (OrientedPlane (k+d) k) V from ⟦a⟧) := by
  have := c.connectedSpace
  set F := c.descLoop a with hF
  obtain ⟨m,e⟩ := exists_trivial_of_cls_eq h
  obtain ⟨B,hB⟩ := Quotient.mk_surjective V
  let s1 := sumRight (k+d) k (identityFrame m)
  let G0 := s1.comp F
  let V0 := s1 V
  have split : ∀ f : C(S, OrientedPlane (k+d) k),
      Equivalent (planeBundle (s1.comp f)) ((planeBundle f).add (trivialBundle S m)) := by
    intro f
    have h1 := planeBundle_sum f (ContinuousMap.const S
      (Quotient.mk (frameSetoid m m) (identityFrame m)))
    exact h1.symm.trans (Equivalent.add (Equivalent.refl _)
      (planeBundle_const (identityFrame m)).symm)
  have e0 : Equivalent (planeBundle G0) (planeBundle (ContinuousMap.const S V0)) :=
    (split F).trans (e.trans (split (ContinuousMap.const S V)).symm)
  obtain ⟨v,hv⟩ := e0
  change C(S, Matrix (Fin (k+d+m)) (Fin (k+d+m)) ℂ) at v
  let G : C(S, OrientedPlane ((k+d+m)+(k+d+m)) ((k+m)+(k+m))) :=
    (planeSum (k+d+m) (k+m) (k+d+m) (k+m)).comp (G0.prodMk G0)
  let U : OrientedPlane ((k+d+m)+(k+d+m)) ((k+m)+(k+m)) :=
    planeSum (k+d+m) (k+m) (k+d+m) (k+m) (V0,V0)
  let W : C(S, Matrix (Fin ((k+d+m)+(k+d+m))) (Fin ((k+d+m)+(k+d+m))) ℝ) :=
    ⟨fun x => (realify (v x)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm,
      (continuous_realify v.continuous).matrix_submatrix _ _⟩
  have block : ∀ P Q : OrientedPlane (k+d+m) (k+m),
      planeOperator true (planeSum (k+d+m) (k+m) (k+d+m) (k+m) (P,Q)) =
        (fromBlocks (planeOperator true P) 0 0 (planeOperator true Q)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm := by
    intro P Q
    refine Matrix.map_injective Complex.ofReal_injective ?_
    change planeProj _ _ (planeSum (k+d+m) (k+m) (k+d+m) (k+m) (P,Q)) =
      ((fromBlocks (planeOperator true P) 0 0 (planeOperator true Q)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm).map Complex.ofRealHom
    rw [planeProj_sum,← submatrix_map,fromBlocks_map,Matrix.map_zero _ (map_zero _)]
    rfl
  have adj : ∀ x, (W x)ᵀ =
      (realify (v x)ᴴ).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
    intro x
    rw [realify_conjTranspose]
    rfl
  have h1 : ∀ x, (W x)ᵀ * W x = planeOperator true (G x) := by
    intro x
    have p : (v x)ᴴ * v x = (planeOperator true (G0 x)).map Complex.ofRealHom := (hv x).1
    rw [adj]
    change (realify (v x)ᴴ).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
      (realify (v x)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm = _
    rw [submatrix_mul_equiv,← realify_mul,p,realify_ofReal]
    exact (block (G0 x) (G0 x)).symm
  have h2 : ∀ x, W x * (W x)ᵀ = planeOperator true U := by
    intro x
    have p : v x * (v x)ᴴ = (planeOperator true V0).map Complex.ofRealHom := (hv x).2
    rw [adj]
    change (realify (v x)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
      (realify (v x)ᴴ).submatrix finSumFinEquiv.symm finSumFinEquiv.symm = _
    rw [submatrix_mul_equiv,← realify_mul,p,realify_ofReal]
    exact (block V0 V0).symm
  have : Nonempty S := ⟨c.base⟩
  have null := nullhomotopic_of_isometry G U W h1 h2
  have G' : G.Nullhomotopic :=
    detects_sumRight_pad (n := n) (q := (k+d+m)+(k+d+m)) (k := (k+m)+(k+m)) (by omega) (by omega)
      c ((k+d+m)+(k+d+m)) G null
  set z : π_ (n+1) (OrientedPlane (k+d) k) V := ⟦a⟧ with hz
  obtain ⟨b,hb⟩ := Quotient.mk_surjective (z * z)
  have V0e : V0 = Quotient.mk _ (frameSum B (identityFrame m)) := by
    change s1 V = _
    rw [← hB]
    rfl
  let H := c.descLoop b
  have prod : (show π_ (n+1) (OrientedPlane (k+d+m) (k+m)) V0 from ⟦genLoopMap s1 V b⟧) =
      (show π_ (n+1) (OrientedPlane (k+d+m) (k+m)) V0 from ⟦genLoopMap s1 V a⟧) *
        (show π_ (n+1) (OrientedPlane (k+d+m) (k+m)) V0 from ⟦genLoopMap s1 V a⟧) := by
    change homotopyGroupMap s1 V n ⟦b⟧ =
      homotopyGroupMap s1 V n z * homotopyGroupMap s1 V n z
    rw [← map_mul]
    exact congrArg _ hb
  have he := homotopic_planeSum_mul c V0 (genLoopMap s1 V a) (genLoopMap s1 V a)
    (genLoopMap s1 V b) prod G0 G0 (s1.comp H)
    (fun y => congrArg s1 (c.descLoop_map a y)) (fun y => congrArg s1 (c.descLoop_map a y))
    (fun y => congrArg s1 (c.descLoop_map b y))
  have st : stabilizeRight (k+d+m) (k+m) V0 =
      sumRight (k+d+m) (k+m) (frameSum B (identityFrame m)) := by
    rw [V0e]
    rfl
  rw [st] at he
  have n2 : ((sumRight (k+d+m) (k+m) (frameSum B (identityFrame m))).comp
      (s1.comp H)).Nullhomotopic := by
    obtain ⟨w,hw⟩ := G'
    exact ⟨w,he.symm.trans hw⟩
  have n3 : (s1.comp H).Nullhomotopic :=
    detects_sumRight_frame (n := n) (q := k+d+m) (k := k+m) (by omega) (by omega) (by omega) c
      (frameSum B (identityFrame m)) (by omega) _ n2
  have n4 : H.Nullhomotopic :=
    detects_sumRight_identity (n := n) (q := k+d) (k := k) (by omega) (by omega) c m H n3
  have triv : (show π_ (n+1) (OrientedPlane (k+d) k) V from ⟦b⟧) = 1 :=
    Quotient.sound (c.genLoop_homotopic_const b H (c.descLoop_map b) n4)
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨2,two_pos,?_⟩
  change z^2 = 1
  rw [sq,← hb]
  exact triv

end Novikov.Serre
