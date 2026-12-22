module

public import Novikov.SpecialClassifying
public import Novikov.SerreClass.HomotopyMap

@[expose] public section

noncomputable section

open Set Function Matrix
open scoped Topology Topology.Homotopy unitInterval

namespace Novikov.Serre

open Novikov.PontryaginDef

def realBlock {a b c d : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin c) (Fin d) ℝ) :
    Matrix (Fin (a+c)) (Fin (b+d)) ℝ :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B)

theorem realBlock_mul {a b c d e f : ℕ} (A : Matrix (Fin a) (Fin b) ℝ)
    (B : Matrix (Fin c) (Fin d) ℝ) (C : Matrix (Fin b) (Fin e) ℝ) (D : Matrix (Fin d) (Fin f) ℝ) :
    realBlock A B * realBlock C D = realBlock (A * C) (B * D) := by
  unfold realBlock
  simp only [reindex_apply]
  rw [submatrix_mul_equiv,fromBlocks_multiply]
  simp

theorem realBlock_transpose {a b c d : ℕ} (A : Matrix (Fin a) (Fin b) ℝ)
    (B : Matrix (Fin c) (Fin d) ℝ) : (realBlock A B)ᵀ = realBlock Aᵀ Bᵀ := by
  unfold realBlock
  rw [transpose_reindex,fromBlocks_transpose]
  simp

theorem realBlock_one (a c : ℕ) :
    realBlock (1 : Matrix (Fin a) (Fin a) ℝ) (1 : Matrix (Fin c) (Fin c) ℝ) = 1 := by
  unfold realBlock
  rw [fromBlocks_one,reindex_apply,submatrix_one_equiv]

theorem det_realBlock {a c : ℕ} (A : Matrix (Fin a) (Fin a) ℝ) (B : Matrix (Fin c) (Fin c) ℝ) :
    (realBlock A B).det = A.det * B.det := by
  unfold realBlock
  rw [det_reindex_self,det_fromBlocks_zero₂₁]

theorem continuous_realBlock {Z : Type*} [TopologicalSpace Z] {a b c d : ℕ}
    {A : Z → Matrix (Fin a) (Fin b) ℝ} {B : Z → Matrix (Fin c) (Fin d) ℝ} (hA : Continuous A)
    (hB : Continuous B) : Continuous fun z => realBlock (A z) (B z) :=
  Continuous.matrix_submatrix (Continuous.matrix_fromBlocks hA
    (continuous_const : Continuous fun _ : Z => (0 : Matrix (Fin a) (Fin d) ℝ))
    (continuous_const : Continuous fun _ : Z => (0 : Matrix (Fin c) (Fin b) ℝ)) hB) _ _

def frameSum {q k q' k' : ℕ} (A : Frame q k) (B : Frame q' k') : Frame (q+q') (k+k') :=
  ⟨realBlock A.1 B.1,by rw [realBlock_transpose,realBlock_mul,A.2,B.2,realBlock_one]⟩

theorem realBlock_special {k k' : ℕ} {g : Matrix (Fin k) (Fin k) ℝ}
    {h : Matrix (Fin k') (Fin k') ℝ} (hg : g ∈ specialOrthogonalGroup (Fin k) ℝ)
    (hh : h ∈ specialOrthogonalGroup (Fin k') ℝ) :
    realBlock g h ∈ specialOrthogonalGroup (Fin (k+k')) ℝ := by
  have a := mem_specialOrthogonalGroup_iff.mp hg
  have b := mem_specialOrthogonalGroup_iff.mp hh
  refine mem_specialOrthogonalGroup_iff.mpr ⟨?_,by rw [det_realBlock,a.2,b.2,mul_one]⟩
  rw [mem_orthogonalGroup_iff',realBlock_transpose,realBlock_mul,show gᵀ * g = 1 from
      (mem_orthogonalGroup_iff' (Fin k) ℝ).mp a.1,
    show hᵀ * h = 1 from (mem_orthogonalGroup_iff' (Fin k') ℝ).mp b.1,realBlock_one]

theorem frameSum_equiv {q k q' k' : ℕ} {A A' : Frame q k} {B B' : Frame q' k'} (h : A ≈ A')
    (h' : B ≈ B') : frameSum A B ≈ frameSum A' B' := by
  obtain ⟨g,hg,e⟩ := h
  obtain ⟨g',hg',e'⟩ := h'
  refine ⟨realBlock g g',realBlock_special hg hg',?_⟩
  change realBlock A'.1 B'.1 = realBlock A.1 B.1 * realBlock g g'
  rw [e,e',realBlock_mul]

def planeSum (q k q' k' : ℕ) :
    C(OrientedPlane q k × OrientedPlane q' k', OrientedPlane (q+q') (k+k')) where
  toFun p := Quotient.map₂ frameSum (fun _ _ h _ _ h' => frameSum_equiv h h') p.1 p.2
  continuous_toFun := by
    have open2 := (isOpenQuotientMap_orientedPlane (q := q) (k := k)).prodMap
      (isOpenQuotientMap_orientedPlane (q := q') (k := k'))
    refine open2.isQuotientMap.continuous_iff.mpr ?_
    change Continuous fun p : Frame q k × Frame q' k' =>
      (Quotient.mk (frameSetoid (q+q') (k+k')) (frameSum p.1 p.2))
    refine continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)
    exact continuous_realBlock (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd)

theorem planeSum_mk {q k q' k' : ℕ} (A : Frame q k) (B : Frame q' k') :
    planeSum q k q' k' (Quotient.mk _ A,Quotient.mk _ B) = Quotient.mk _ (frameSum A B) :=
  rfl

section Product

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y} {n : ℕ}

theorem genLoop_prod_split (p : Ω^ (Fin (n+1)) (X × Y) (x,y)) :
    (⟦p⟧ : π_ (n+1) (X × Y) (x,y)) =
      (show π_ (n+1) (X × Y) (x,y) from
        ⟦genLoopMap (ContinuousMap.prodMk (ContinuousMap.id X) (ContinuousMap.const X y)) x
          (⟨ContinuousMap.fst.comp p.1,fun t ht => congrArg Prod.fst (p.2 t ht)⟩ :
            Ω^ (Fin (n+1)) X x)⟧) *
      (show π_ (n+1) (X × Y) (x,y) from
        ⟦genLoopMap (ContinuousMap.prodMk (ContinuousMap.const Y x) (ContinuousMap.id Y)) y
          (⟨ContinuousMap.snd.comp p.1,fun t ht => congrArg Prod.snd (p.2 t ht)⟩ :
            Ω^ (Fin (n+1)) Y y)⟧) := by
  set a : Ω^ (Fin (n+1)) X x :=
    ⟨ContinuousMap.fst.comp p.1,fun t ht => congrArg Prod.fst (p.2 t ht)⟩ with ha
  set b : Ω^ (Fin (n+1)) Y y :=
    ⟨ContinuousMap.snd.comp p.1,fun t ht => congrArg Prod.snd (p.2 t ht)⟩ with hb
  have left : GenLoop.Homotopic (GenLoop.transAt 0 GenLoop.const a) a := by
    let A : π_ (n+1) X x := Quotient.mk _ a
    exact Quotient.exact ((HomotopyGroup.mul_spec (i := (0 : Fin (n+1))) (p := a)
      (q := GenLoop.const)).symm.trans (mul_one A))
  have right : GenLoop.Homotopic (GenLoop.transAt 0 b GenLoop.const) b := by
    let B : π_ (n+1) Y y := Quotient.mk _ b
    exact Quotient.exact ((HomotopyGroup.mul_spec (i := (0 : Fin (n+1))) (p := GenLoop.const)
      (q := b)).symm.trans (one_mul B))
  refine Eq.trans ?_ (HomotopyGroup.mul_spec (i := (0 : Fin (n+1)))
    (p := genLoopMap (ContinuousMap.prodMk (ContinuousMap.id X) (ContinuousMap.const X y)) x a)
    (q := genLoopMap (ContinuousMap.prodMk (ContinuousMap.const Y x) (ContinuousMap.id Y)) y b)).symm
  refine Quotient.sound ?_
  obtain ⟨H⟩ := left
  obtain ⟨K⟩ := right
  symm
  refine ⟨{
    toContinuousMap := ContinuousMap.prodMk H.toContinuousMap K.toContinuousMap
    map_zero_left := fun t => ?_
    map_one_left := fun t => ?_
    prop' := fun s t ht => ?_ }⟩
  · refine Prod.ext ((H.apply_zero t).trans ?_) ((K.apply_zero t).trans ?_)
    · change (if (t 0 : ℝ) ≤ 1/2 then _ else _) =
        (if (t 0 : ℝ) ≤ 1/2 then _ else (_ : X × Y)).1
      split_ifs <;> rfl
    · change (if (t 0 : ℝ) ≤ 1/2 then _ else _) =
        (if (t 0 : ℝ) ≤ 1/2 then _ else (_ : X × Y)).2
      split_ifs <;> rfl
  · exact Prod.ext (H.apply_one t) (K.apply_one t)
  · refine Prod.ext ((H.eq_fst s ht).trans ?_) ((K.eq_fst s ht).trans ?_)
    · change (if (t 0 : ℝ) ≤ 1/2 then _ else _) =
        (if (t 0 : ℝ) ≤ 1/2 then _ else (_ : X × Y)).1
      split_ifs <;> rfl
    · change (if (t 0 : ℝ) ≤ 1/2 then _ else _) =
        (if (t 0 : ℝ) ≤ 1/2 then _ else (_ : X × Y)).2
      split_ifs <;> rfl

end Product

def rotation (m : ℕ) (θ : ℝ) : Matrix (Fin (m+m)) (Fin (m+m)) ℝ :=
  reindex finSumFinEquiv finSumFinEquiv
    (fromBlocks (Real.cos θ • 1) (-(Real.sin θ • 1)) (Real.sin θ • 1) (Real.cos θ • 1))

theorem continuous_rotation (m : ℕ) : Continuous (rotation m) :=
  Continuous.matrix_submatrix (Continuous.matrix_fromBlocks
    (Real.continuous_cos.smul continuous_const)
    (Real.continuous_sin.smul continuous_const).neg
    (Real.continuous_sin.smul continuous_const)
    (Real.continuous_cos.smul continuous_const)) _ _

theorem rotation_transpose_mul (m : ℕ) (θ : ℝ) : (rotation m θ)ᵀ * rotation m θ = 1 := by
  have key := Real.cos_sq_add_sin_sq θ
  unfold rotation
  rw [transpose_reindex,reindex_apply,reindex_apply,submatrix_mul_equiv,fromBlocks_transpose,
    fromBlocks_multiply]
  have e : fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 0 (1 : Matrix (Fin m) (Fin m) ℝ) = 1 :=
    fromBlocks_one
  convert submatrix_one_equiv (α := ℝ) finSumFinEquiv.symm using 2
  rw [← e]
  congr 1 <;> simp only [transpose_smul,transpose_neg,transpose_one,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.neg_mul,Matrix.mul_neg,Matrix.one_mul,smul_smul,
    ← add_smul]
  all_goals match_scalars
  all_goals first
    | ring1
    | linear_combination key

theorem rotation_zero (m : ℕ) : rotation m 0 = 1 := by
  unfold rotation
  rw [Real.cos_zero,Real.sin_zero,one_smul,zero_smul,neg_zero,fromBlocks_one,reindex_apply,
    submatrix_one_equiv]

theorem det_rotation (m : ℕ) (θ : ℝ) : (rotation m θ).det = 1 := by
  have sq : ∀ t, (rotation m t).det * (rotation m t).det = 1 := by
    intro t
    have h := congrArg det (rotation_transpose_mul m t)
    rwa [det_mul,det_transpose,det_one] at h
  have c : Continuous fun t => (rotation m t).det := (continuous_rotation m).matrix_det
  by_contra h
  have neg : (rotation m θ).det = -1 := (mul_self_eq_one_iff.mp (sq θ)).resolve_left h
  have zero : (rotation m 0).det = 1 := by rw [rotation_zero,det_one]
  obtain ⟨t,ht⟩ : (0:ℝ) ∈ Set.range fun t => (rotation m t).det := by
    refine mem_range_of_exists_le_of_exists_ge c ⟨θ,?_⟩ ⟨0,?_⟩
    · rw [neg]
      norm_num
    · rw [zero]
      norm_num
  have := sq t
  simp only at ht
  rw [ht,mul_zero] at this
  exact zero_ne_one this

theorem rotation_special (m : ℕ) (θ : ℝ) :
    rotation m θ ∈ specialOrthogonalGroup (Fin (m+m)) ℝ :=
  mem_specialOrthogonalGroup_iff.mpr
    ⟨(mem_orthogonalGroup_iff' (Fin (m+m)) ℝ).mpr (rotation_transpose_mul m θ),det_rotation m θ⟩

theorem rotation_mul_transpose (m : ℕ) (θ : ℝ) : rotation m θ * (rotation m θ)ᵀ = 1 :=
  (mem_orthogonalGroup_iff (Fin (m+m)) ℝ).mp
    (mem_specialOrthogonalGroup_iff.mp (rotation_special m θ)).1

def rotateBlocks {q k : ℕ} (θ : ℝ) (A : Frame (q+q) (k+k)) : Frame (q+q) (k+k) :=
  ⟨rotation q θ * A.1 * (rotation k θ)ᵀ,by
    rw [transpose_mul,transpose_mul,transpose_transpose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (rotation q θ)ᵀ,rotation_transpose_mul,Matrix.one_mul,
      ← Matrix.mul_assoc A.1ᵀ,A.2,Matrix.one_mul,rotation_mul_transpose]⟩

theorem rotateBlocks_equiv {q k : ℕ} (θ : ℝ) {A B : Frame (q+q) (k+k)} (h : A ≈ B) :
    rotateBlocks θ A ≈ rotateBlocks θ B := by
  obtain ⟨g,hg,e⟩ := h
  have hr := rotation_special k θ
  have ht : (rotation k θ)ᵀ ∈ specialOrthogonalGroup (Fin (k+k)) ℝ := by
    refine mem_specialOrthogonalGroup_iff.mpr ⟨?_,by rw [det_transpose,det_rotation]⟩
    rw [mem_orthogonalGroup_iff',transpose_transpose,rotation_mul_transpose]
  refine ⟨rotation k θ * g * (rotation k θ)ᵀ,mul_mem (mul_mem hr hg) ht,?_⟩
  change rotation q θ * B.1 * (rotation k θ)ᵀ =
    rotation q θ * A.1 * (rotation k θ)ᵀ * (rotation k θ * g * (rotation k θ)ᵀ)
  rw [e]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (rotation k θ)ᵀ (rotation k θ),rotation_transpose_mul,Matrix.one_mul]

def planeRotate (q k : ℕ) : C(ℝ × OrientedPlane (q+q) (k+k), OrientedPlane (q+q) (k+k)) where
  toFun p := Quotient.map (rotateBlocks p.1) (fun _ _ h => rotateBlocks_equiv p.1 h) p.2
  continuous_toFun := by
    have open2 := (IsOpenQuotientMap.id (X := ℝ)).prodMap
      (isOpenQuotientMap_orientedPlane (q := q+q) (k := k+k))
    refine open2.isQuotientMap.continuous_iff.mpr ?_
    change Continuous fun p : ℝ × Frame (q+q) (k+k) =>
      Quotient.mk (frameSetoid (q+q) (k+k)) (rotateBlocks p.1 p.2)
    refine continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)
    exact (((continuous_rotation q).comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp continuous_snd)).matrix_mul
        ((continuous_rotation k).comp continuous_fst).matrix_transpose

theorem rotation_quarter_conj {q k : ℕ} (A B : Matrix (Fin q) (Fin k) ℝ) :
    rotation q (Real.pi/2) * realBlock A B * (rotation k (Real.pi/2))ᵀ = realBlock B A := by
  unfold rotation realBlock
  rw [Real.cos_pi_div_two,Real.sin_pi_div_two,transpose_reindex,reindex_apply,reindex_apply,
    reindex_apply,reindex_apply,submatrix_mul_equiv,submatrix_mul_equiv,fromBlocks_transpose,
    fromBlocks_multiply,fromBlocks_multiply]
  simp

theorem rotation_same {q k : ℕ} (θ : ℝ) (A : Matrix (Fin q) (Fin k) ℝ) :
    rotation q θ * realBlock A A * (rotation k θ)ᵀ = realBlock A A := by
  have key := Real.cos_sq_add_sin_sq θ
  unfold rotation realBlock
  simp only [reindex_apply,transpose_submatrix,fromBlocks_transpose,submatrix_mul_equiv,
    fromBlocks_multiply]
  congr 2 <;> simp only [transpose_smul,transpose_neg,transpose_one,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.neg_mul,Matrix.mul_neg,Matrix.one_mul,Matrix.mul_one,Matrix.mul_zero,
    add_zero,zero_add,smul_smul,neg_neg,smul_neg,← add_smul]
  all_goals match_scalars
  all_goals first
    | ring1
    | linear_combination key

def stabilizeRight (q k : ℕ) (V : OrientedPlane q k) :
    C(OrientedPlane q k, OrientedPlane (q+q) (k+k)) :=
  (planeSum q k q k).comp (ContinuousMap.prodMk (ContinuousMap.id _) (ContinuousMap.const _ V))

def stabilizeLeft (q k : ℕ) (V : OrientedPlane q k) :
    C(OrientedPlane q k, OrientedPlane (q+q) (k+k)) :=
  (planeSum q k q k).comp (ContinuousMap.prodMk (ContinuousMap.const _ V) (ContinuousMap.id _))

theorem stabilize_homotopicRel {Z : Type*} [TopologicalSpace Z] {q k : ℕ} (V : OrientedPlane q k)
    (f : C(Z, OrientedPlane q k)) (S : Set Z) (hS : ∀ z ∈ S, f z = V) :
    ((stabilizeRight q k V).comp f).HomotopicRel ((stabilizeLeft q k V).comp f) S := by
  obtain ⟨B,rfl⟩ := Quotient.mk_surjective V
  have quarter : ∀ W : OrientedPlane q k,
      planeRotate q k (Real.pi/2,planeSum q k q k (W,Quotient.mk _ B)) =
        planeSum q k q k (Quotient.mk _ B,W) := by
    intro W
    obtain ⟨A,rfl⟩ := Quotient.mk_surjective W
    exact congrArg (Quotient.mk _) (Subtype.ext (rotation_quarter_conj A.1 B.1))
  have zero : ∀ W, planeRotate q k (0,W) = W := by
    intro W
    obtain ⟨A,rfl⟩ := Quotient.mk_surjective W
    refine congrArg (Quotient.mk _) (Subtype.ext ?_)
    change rotation q 0 * A.1 * (rotation k 0)ᵀ = A.1
    rw [rotation_zero,rotation_zero,Matrix.one_mul,transpose_one,Matrix.mul_one]
  have fixed : ∀ θ, planeRotate q k (θ,planeSum q k q k (Quotient.mk _ B,Quotient.mk _ B)) =
      planeSum q k q k (Quotient.mk _ B,Quotient.mk _ B) := fun θ =>
    congrArg (Quotient.mk _) (Subtype.ext (rotation_same θ B.1))
  refine ⟨{
    toContinuousMap := (planeRotate q k).comp (ContinuousMap.prodMk
      ⟨fun p : I × Z => Real.pi/2 * (p.1 : ℝ),
        continuous_const.mul (continuous_subtype_val.comp continuous_fst)⟩
      (((stabilizeRight q k (Quotient.mk _ B)).comp f).comp ContinuousMap.snd))
    map_zero_left := fun z => ?_
    map_one_left := fun z => ?_
    prop' := fun s z hz => ?_ }⟩
  · change planeRotate q k (Real.pi/2 * 0,_) = _
    rw [mul_zero,zero]
    rfl
  · change planeRotate q k (Real.pi/2 * 1,planeSum q k q k (f z,Quotient.mk _ B)) = _
    rw [mul_one,quarter]
    rfl
  · change planeRotate q k (_,planeSum q k q k (f z,Quotient.mk _ B)) =
      planeSum q k q k (f z,Quotient.mk _ B)
    rw [hS z hz,fixed]

theorem stabilizeLeft_right (q k : ℕ) (V : OrientedPlane q k) :
    stabilizeRight q k V V = stabilizeLeft q k V V :=
  rfl

theorem class_planeSum {q k n : ℕ} (V : OrientedPlane q k)
    (f g : Ω^ (Fin (n+1)) (OrientedPlane q k) V) :
    (show π_ (n+1) (OrientedPlane (q+q) (k+k)) (planeSum q k q k (V,V)) from
        Quotient.mk _ (genLoopMap (planeSum q k q k) (V,V)
          (⟨ContinuousMap.prodMk f.1 g.1,fun t ht => Prod.ext (f.2 t ht) (g.2 t ht)⟩ :
            Ω^ (Fin (n+1)) (OrientedPlane q k × OrientedPlane q k) (V,V)))) =
      (show π_ (n+1) (OrientedPlane (q+q) (k+k)) (planeSum q k q k (V,V)) from
          Quotient.mk _ (genLoopMap (stabilizeRight q k V) V f)) *
        (show π_ (n+1) (OrientedPlane (q+q) (k+k)) (planeSum q k q k (V,V)) from
          Quotient.mk _ (genLoopMap (stabilizeRight q k V) V g)) := by
  have split := genLoop_prod_split (n := n) (x := V) (y := V)
    (⟨ContinuousMap.prodMk f.1 g.1,fun t ht => Prod.ext (f.2 t ht) (g.2 t ht)⟩ :
      Ω^ (Fin (n+1)) (OrientedPlane q k × OrientedPlane q k) (V,V))
  have image := congrArg (homotopyGroupMap (planeSum q k q k) (V,V) n) split
  rw [map_mul] at image
  refine image.trans (congrArg₂ (· * ·) rfl ?_)
  refine Quotient.sound ?_
  exact (stabilize_homotopicRel V g.1 (Cube.boundary (Fin (n+1))) fun t ht => g.2 t ht).symm

end Novikov.Serre
