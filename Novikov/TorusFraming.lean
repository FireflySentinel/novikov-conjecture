module

public import Novikov.ProjectiveSmoothPontryagin
public import Novikov.ProjectivePontryaginNumbers

@[expose] public section

noncomputable section

open CategoryTheory Opposite Matrix Function
open scoped Simplicial Manifold ContDiff

namespace Novikov

open PontryaginDef

attribute [local instance] ClosedOrientedManifold.charts

section Blocks

variable {a b c e f g : ℕ}

def blockSum (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin c) (Fin e) ℝ) :
    Matrix (Fin (a+c)) (Fin (b+e)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B)

theorem blockSum_left_left (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin c) (Fin e) ℝ)
    (i : Fin a) (j : Fin b) : blockSum A B (Fin.castAdd c i) (Fin.castAdd e j) = A i j := by
  simp only [blockSum,reindex_apply,submatrix_apply,finSumFinEquiv_symm_apply_castAdd,fromBlocks_apply₁₁]

theorem blockSum_left_right (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin c) (Fin e) ℝ)
    (i : Fin a) (j : Fin e) : blockSum A B (Fin.castAdd c i) (Fin.natAdd b j) = 0 := by
  simp only [blockSum,reindex_apply,submatrix_apply,finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd,fromBlocks_apply₁₂,Matrix.zero_apply]

theorem blockSum_right_left (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin c) (Fin e) ℝ)
    (i : Fin c) (j : Fin b) : blockSum A B (Fin.natAdd a i) (Fin.castAdd e j) = 0 := by
  simp only [blockSum,reindex_apply,submatrix_apply,finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd,fromBlocks_apply₂₁,Matrix.zero_apply]

theorem blockSum_right_right (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin c) (Fin e) ℝ)
    (i : Fin c) (j : Fin e) : blockSum A B (Fin.natAdd a i) (Fin.natAdd b j) = B i j := by
  simp only [blockSum,reindex_apply,submatrix_apply,finSumFinEquiv_symm_apply_natAdd,fromBlocks_apply₂₂]

theorem blockSum_mul (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin c) (Fin e) ℝ)
    (C : Matrix (Fin b) (Fin f) ℝ) (D : Matrix (Fin e) (Fin g) ℝ) :
    blockSum A B * blockSum C D = blockSum (A*C) (B*D) := by
  simp only [blockSum,reindex_apply]
  rw [submatrix_mul_equiv,fromBlocks_multiply]
  simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add]

theorem blockSum_transpose (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin c) (Fin e) ℝ) :
    (blockSum A B).transpose = blockSum A.transpose B.transpose := by
  simp only [blockSum,transpose_reindex,fromBlocks_transpose,transpose_zero]

theorem blockSum_one (a c : ℕ) :
    blockSum (1 : Matrix (Fin a) (Fin a) ℝ) (1 : Matrix (Fin c) (Fin c) ℝ) = 1 := by
  simp only [blockSum,fromBlocks_one,reindex_apply,submatrix_one_equiv]

theorem det_blockSum (A : Matrix (Fin a) (Fin a) ℝ) (B : Matrix (Fin c) (Fin c) ℝ) :
    (blockSum A B).det = A.det*B.det := by
  rw [blockSum,det_reindex_self,det_fromBlocks_zero₂₁]

theorem blockSum_zero (A : Matrix (Fin a) (Fin a) ℝ) (B : Matrix (Fin 0) (Fin 0) ℝ) :
    blockSum A B = A := by
  ext i j
  exact blockSum_left_left A B i j

theorem blockSum_mulVec (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin c) (Fin e) ℝ)
    (v : Fin (b+e) → ℝ) : blockSum A B *ᵥ v =
      Fin.append (A *ᵥ fun j => v (Fin.castAdd e j)) (B *ᵥ fun j => v (Fin.natAdd b j)) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left]
    simp only [mulVec,dotProduct,Fin.sum_univ_add,blockSum_left_left,blockSum_left_right,zero_mul,
      Finset.sum_const_zero,add_zero]
  · rw [Fin.append_right]
    simp only [mulVec,dotProduct,Fin.sum_univ_add,blockSum_right_left,blockSum_right_right,zero_mul,
      Finset.sum_const_zero,zero_add]

theorem continuous_blockSum {Z : Type*} [TopologicalSpace Z] {A : Z → Matrix (Fin a) (Fin b) ℝ}
    {B : Z → Matrix (Fin c) (Fin e) ℝ} (hA : Continuous A) (hB : Continuous B) :
    Continuous fun z => blockSum (A z) (B z) :=
  (hA.matrix_fromBlocks continuous_const continuous_const hB).matrix_reindex _ _

theorem leftInverse_blockSum {A : Matrix (Fin a) (Fin b) ℝ} {B : Matrix (Fin c) (Fin e) ℝ}
    (hA : (A.transpose*A).det ≠ 0) (hB : (B.transpose*B).det ≠ 0) :
    leftInverse (blockSum A B) = blockSum (leftInverse A) (leftInverse B) := by
  have h : (blockSum (A.transpose*A) (B.transpose*B))⁻¹ =
      blockSum (A.transpose*A)⁻¹ (B.transpose*B)⁻¹ :=
    inv_eq_right_inv (by
      rw [blockSum_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA),
        mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB),blockSum_one])
  rw [leftInverse,blockSum_transpose,blockSum_mul,h,blockSum_mul]
  rfl

def middleSwap (a b c e : ℕ) : Fin ((a+b)+(c+e)) ≃ Fin ((a+c)+(b+e)) :=
  finSumFinEquiv.symm.trans
    (((Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
      ((Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr finSumFinEquiv finSumFinEquiv))).trans
    finSumFinEquiv)

theorem middleSwap_first (a b c e : ℕ) (i : Fin a) :
    middleSwap a b c e (Fin.castAdd (c+e) (Fin.castAdd b i)) = Fin.castAdd (b+e) (Fin.castAdd c i) := by
  simp [middleSwap]

theorem middleSwap_second (a b c e : ℕ) (i : Fin b) :
    middleSwap a b c e (Fin.castAdd (c+e) (Fin.natAdd a i)) = Fin.natAdd (a+c) (Fin.castAdd e i) := by
  simp [middleSwap]

theorem middleSwap_third (a b c e : ℕ) (i : Fin c) :
    middleSwap a b c e (Fin.natAdd (a+b) (Fin.castAdd e i)) = Fin.castAdd (b+e) (Fin.natAdd a i) := by
  simp [middleSwap]

theorem middleSwap_fourth (a b c e : ℕ) (i : Fin e) :
    middleSwap a b c e (Fin.natAdd (a+b) (Fin.natAdd c i)) = Fin.natAdd (a+c) (Fin.natAdd b i) := by
  simp [middleSwap]

theorem blockSum_middleSwap (A : Matrix (Fin a) (Fin a) ℝ) (B : Matrix (Fin b) (Fin b) ℝ)
    (C : Matrix (Fin c) (Fin c) ℝ) (D : Matrix (Fin e) (Fin e) ℝ) :
    blockSum (blockSum A B) (blockSum C D) =
      (blockSum (blockSum A C) (blockSum B D)).submatrix (middleSwap a b c e) (middleSwap a b c e) := by
  ext i j
  rw [submatrix_apply]
  refine Fin.addCases (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i)
    (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) i
  all_goals
    refine Fin.addCases (fun j => Fin.addCases (fun j => ?_) (fun j => ?_) j)
      (fun j => Fin.addCases (fun j => ?_) (fun j => ?_) j) j
  all_goals
    simp only [middleSwap_first,middleSwap_second,middleSwap_third,middleSwap_fourth,
      blockSum_left_left,blockSum_left_right,blockSum_right_left,blockSum_right_right]

theorem submatrix_finCongr_mulVec {m n : ℕ} (h : m = n) (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin m → ℝ) :
    A.submatrix (finCongr h) (finCongr h) *ᵥ v =
      fun i => (A *ᵥ fun j => v (finCongr h.symm j)) (finCongr h i) := by
  subst h
  rfl

theorem blockSum_submatrix_finCongr {m n m' n' : ℕ} (h : m = n) (k : m' = n')
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n') (Fin n') ℝ) :
    blockSum (A.submatrix (finCongr h) (finCongr h)) (B.submatrix (finCongr k) (finCongr k)) =
      (blockSum A B).submatrix (finCongr (congrArg₂ (·+·) h k)) (finCongr (congrArg₂ (·+·) h k)) := by
  subst h k
  rfl

end Blocks

section Stabilization

variable {d : ℕ} {n : SimplexCategory}

def stabilizeSimplex (s : ℕ) (g : LinearBarSimplex d n) : LinearBarSimplex (d+s) n := fun i j =>
  ⟨fun x => blockSum (g i j x) (1 : Matrix (Fin s) (Fin s) ℝ),
    continuous_blockSum (g i j).continuous continuous_const⟩

theorem isLinearBarSimplex_stabilizeSimplex (s : ℕ) {g : LinearBarSimplex d n}
    (hg : IsLinearBarSimplex g) : IsLinearBarSimplex (stabilizeSimplex s g) := by
  refine ⟨fun i x => ?_,fun i j k x => ?_⟩
  · change blockSum (g i i x) 1 = 1
    rw [hg.1,blockSum_one]
  · change blockSum (g i k x) 1 = blockSum (g j k x) 1*blockSum (g i j x) 1
    rw [blockSum_mul,← hg.2,mul_one]

theorem linearStableCochain_stabilizeSimplex {q : ℕ} {c : LinearStableCochain q}
    (hc : IsLinearStableCocycle c) {g : LinearBarSimplex d ⦋q⦌} (hg : IsLinearBarSimplex g) (s : ℕ) :
    c d g = c (d+s) (stabilizeSimplex s g) := by
  induction s with
  | zero =>
    exact congrArg (c d) (funext fun i => funext fun j => ContinuousMap.ext fun x =>
      (blockSum_zero (g i j x) 1).symm)
  | succ s ih =>
    refine ih.trans (hc.1 (d+s) _ _ (isLinearBarSimplex_stabilizeSimplex s hg)
      (isLinearBarSimplex_stabilizeSimplex (s+1) hg) fun i j x v => ?_)
    change blockSum (g i j x) (1 : Matrix (Fin (s+1)) (Fin (s+1)) ℝ) *ᵥ v =
      Fin.snoc (α := fun _ => ℝ) (blockSum (g i j x) (1 : Matrix (Fin s) (Fin s) ℝ) *ᵥ
        Fin.init (α := fun _ => ℝ) v) (v (Fin.last (d+s)))
    rw [blockSum_mulVec,blockSum_mulVec,one_mulVec,one_mulVec]
    funext k
    refine Fin.lastCases (n := d+s) ?_ (fun k => ?_) k
    · rw [Fin.snoc_last]
      exact Fin.append_right (m := d) (n := s+1) _ (fun j => v (Fin.natAdd d j)) (Fin.last s)
    · rw [Fin.snoc_castSucc]
      refine Fin.addCases (m := d) (n := s) (fun a => ?_) (fun b => ?_) k
      · rw [Fin.append_left]
        exact Fin.append_left (m := d) (n := s+1) _ (fun j => v (Fin.natAdd d j)) a
      · rw [Fin.append_right]
        exact Fin.append_right (m := d) (n := s+1) _ (fun j => v (Fin.natAdd d j)) b.castSucc

theorem linearStableCochain_reindex {q a b : ℕ} (c : LinearStableCochain q) (h : a = b)
    (g : LinearBarSimplex a ⦋q⦌) (K : LinearBarSimplex b ⦋q⦌)
    (hK : ∀ i j x, K i j x = (g i j x).submatrix (finCongr h.symm) (finCongr h.symm)) :
    c a g = c b K := by
  subst h
  exact congrArg (c a) (funext fun i => funext fun j => ContinuousMap.ext fun x => (hK i j x).symm)

end Stabilization

namespace FrameSimplex

variable {q w q' w' v : ℕ} {n : SimplexCategory}

def directSum (s : FrameSimplex q w n) (t : FrameSimplex q' w' n) :
    FrameSimplex (q+q') (w+w') n where
  frame i := ⟨fun x => blockSum (s.frame i x) (t.frame i x),
    continuous_blockSum (s.frame i).continuous (t.frame i).continuous⟩
  independent i x := by
    change ((blockSum (s.frame i x) (t.frame i x)).transpose*blockSum (s.frame i x) (t.frame i x)).det ≠ 0
    rw [blockSum_transpose,blockSum_mul,det_blockSum]
    exact mul_ne_zero (s.independent i x) (t.independent i x)
  spans i j x := by
    change blockSum (s.frame i x) (t.frame i x)*leftInverse (blockSum (s.frame i x) (t.frame i x)) =
      blockSum (s.frame j x) (t.frame j x)*leftInverse (blockSum (s.frame j x) (t.frame j x))
    rw [leftInverse_blockSum (s.independent i x) (t.independent i x),
      leftInverse_blockSum (s.independent j x) (t.independent j x),blockSum_mul,blockSum_mul,
      s.spans i j x,t.spans i j x]

theorem directSum_cocycle (s : FrameSimplex q w n) (t : FrameSimplex q' w' n) (i j : Fin (n.len+1))
    (x : Weight n) : (s.directSum t).cocycle i j x = blockSum (s.cocycle i j x) (t.cocycle i j x) := by
  change leftInverse (blockSum (s.frame j x) (t.frame j x))*blockSum (s.frame i x) (t.frame i x) = _
  rw [leftInverse_blockSum (s.independent j x) (t.independent j x),blockSum_mul]
  rfl

theorem gram_submatrix (A : Matrix (Fin q) (Fin w) ℝ) (σ : Fin v ≃ Fin w) :
    (A.submatrix id σ).transpose*A.submatrix id σ = (A.transpose*A).submatrix σ σ := by
  rw [transpose_submatrix]
  exact (submatrix_mul _ _ σ id σ bijective_id).symm

theorem leftInverse_submatrix (A : Matrix (Fin q) (Fin w) ℝ) (σ : Fin v ≃ Fin w) :
    leftInverse (A.submatrix id σ) = (leftInverse A).submatrix σ id := by
  rw [leftInverse,gram_submatrix,inv_submatrix_equiv,transpose_submatrix]
  exact submatrix_mul_equiv _ _ _ _ _

def permuteColumns (σ : Fin v ≃ Fin w) (s : FrameSimplex q w n) : FrameSimplex q v n where
  frame i := ⟨fun x => (s.frame i x).submatrix id σ,(s.frame i).continuous.matrix_submatrix _ _⟩
  independent i x := by
    change (((s.frame i x).submatrix id σ).transpose*(s.frame i x).submatrix id σ).det ≠ 0
    rw [gram_submatrix,det_submatrix_equiv_self]
    exact s.independent i x
  spans i j x := by
    change (s.frame i x).submatrix id σ*leftInverse ((s.frame i x).submatrix id σ) =
      (s.frame j x).submatrix id σ*leftInverse ((s.frame j x).submatrix id σ)
    rw [leftInverse_submatrix,leftInverse_submatrix,submatrix_mul_equiv,submatrix_mul_equiv,
      s.spans i j x]

theorem permuteColumns_projector (σ : Fin v ≃ Fin w) (s : FrameSimplex q w n) (i : Fin (n.len+1))
    (x : Weight n) : (s.permuteColumns σ).frame i x*leftInverse ((s.permuteColumns σ).frame i x) =
      s.frame i x*leftInverse (s.frame i x) := by
  change (s.frame i x).submatrix id σ*leftInverse ((s.frame i x).submatrix id σ) = _
  rw [leftInverse_submatrix,submatrix_mul_equiv,submatrix_id_id]

theorem permuteColumns_cocycle (σ : Fin v ≃ Fin w) (s : FrameSimplex q w n) (i j : Fin (n.len+1))
    (x : Weight n) : (s.permuteColumns σ).cocycle i j x = (s.cocycle i j x).submatrix σ σ := by
  change leftInverse ((s.frame j x).submatrix id σ)*(s.frame i x).submatrix id σ = _
  rw [leftInverse_submatrix]
  exact (submatrix_mul _ _ σ id σ bijective_id).symm

end FrameSimplex

def frameNervePair {S : SSet.{0}} {q w q' w' v : ℕ} (f : S ⟶ frameNerve q w) (g : S ⟶ frameNerve q' w')
    (σ : Fin v ≃ Fin (w+w')) : S ⟶ frameNerve (q+q') v where
  app n := TypeCat.ofHom fun s => FrameSimplex.permuteColumns σ
    (FrameSimplex.directSum (f.app n s) (g.app n s))
  naturality n m h := ConcreteCategory.hom_ext _ _ fun s => by
    change FrameSimplex.permuteColumns σ (FrameSimplex.directSum (f.app m (S.map h s)) (g.app m (S.map h s))) =
      FrameSimplex.restrict h.unop (FrameSimplex.permuteColumns σ
        (FrameSimplex.directSum (f.app n s) (g.app n s)))
    have hf : f.app m (S.map h s) = FrameSimplex.restrict h.unop (f.app n s) :=
      ConcreteCategory.congr_hom (f.naturality h) s
    have hg : g.app m (S.map h s) = FrameSimplex.restrict h.unop (g.app n s) :=
      ConcreteCategory.congr_hom (g.naturality h) s
    rw [hf,hg]
    exact FrameSimplex.extensionality rfl

def torusAppend {r r' : ℕ} {n : SimplexCategory} (p : AdditiveBarSimplex (Fin r → RealCircle) n)
    (p' : AdditiveBarSimplex (Fin r' → RealCircle) n) :
    AdditiveBarSimplex (Fin (r+r') → RealCircle) n where
  vertices i := ⟨fun x => Fin.append (p.vertices i x) (p'.vertices i x),by
    refine continuous_pi fun k => ?_
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simp only [Fin.append_left]
      exact (continuous_apply k).comp (p.vertices i).continuous
    · simp only [Fin.append_right]
      exact (continuous_apply k).comp (p'.vertices i).continuous⟩
  zero_vertex := by
    ext x k
    change Fin.append (p.vertices 0 x) (p'.vertices 0 x) k = 0
    rw [p.zero_vertex,p'.zero_vertex]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · rw [Fin.append_left]
      rfl
    · rw [Fin.append_right]
      rfl

def torusPair {S : SSet.{0}} {r r' : ℕ} (f : S ⟶ torusClassifyingSimplicialSet r)
    (g : S ⟶ torusClassifyingSimplicialSet r') : S ⟶ torusClassifyingSimplicialSet (r+r') where
  app n := TypeCat.ofHom fun s => torusAppend (f.app n s) (g.app n s)
  naturality n m h := ConcreteCategory.hom_ext _ _ fun s => by
    change torusAppend (f.app m (S.map h s)) (g.app m (S.map h s)) =
      AdditiveBarSimplex.restrict h.unop (torusAppend (f.app n s) (g.app n s))
    have hf : f.app m (S.map h s) = AdditiveBarSimplex.restrict h.unop (f.app n s) :=
      ConcreteCategory.congr_hom (f.naturality h) s
    have hg : g.app m (S.map h s) = AdditiveBarSimplex.restrict h.unop (g.app n s) :=
      ConcreteCategory.congr_hom (g.naturality h) s
    rw [hf,hg]
    refine AdditiveBarSimplex.extensionality _ _ (funext fun i => ContinuousMap.ext fun x => funext fun k => ?_)
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simp only [torusAppend,AdditiveBarSimplex.restrict,ContinuousMap.coe_mk,ContinuousMap.sub_apply,
        ContinuousMap.comp_apply,Pi.sub_apply,Fin.append_left]
    · simp only [torusAppend,AdditiveBarSimplex.restrict,ContinuousMap.coe_mk,ContinuousMap.sub_apply,
        ContinuousMap.comp_apply,Pi.sub_apply,Fin.append_right]

theorem torusPair_castAdd {S : SSet.{0}} {r r' : ℕ} (f : S ⟶ torusClassifyingSimplicialSet r)
    (g : S ⟶ torusClassifyingSimplicialSet r') (a : Fin r) :
    torusPair f g ≫ torusBarProjection (r+r') (Fin.castAdd r' a) = f ≫ torusBarProjection r a := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun s => ?_)
  refine AdditiveBarSimplex.extensionality _ _ (funext fun i => ContinuousMap.ext fun x => ?_)
  exact Fin.append_left _ _ a

theorem torusPair_natAdd {S : SSet.{0}} {r r' : ℕ} (f : S ⟶ torusClassifyingSimplicialSet r)
    (g : S ⟶ torusClassifyingSimplicialSet r') (a : Fin r') :
    torusPair f g ≫ torusBarProjection (r+r') (Fin.natAdd r a) = g ≫ torusBarProjection r' a := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun s => ?_)
  refine AdditiveBarSimplex.extensionality _ _ (funext fun i => ContinuousMap.ext fun x => ?_)
  exact Fin.append_right _ _ a

theorem torusRotation_realCoordinate {r : ℕ} (t : Fin r → CircleAdd) (v : PontryaginDef.Fiber (2*r)) (i : Fin r)
    (a : Fin 2) : torusRotation t v (realCoordinate i a) =
      if a = 0 then (((AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 by norm_num) (t i) : Circle) : ℂ) *
          planeComplexVector v i).re
      else (((AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 by norm_num) (t i) : Circle) : ℂ) *
          planeComplexVector v i).im := by
  have h : (finProdFinEquiv (m:=r) (n:=2)).symm (Fin.cast (Nat.mul_comm 2 r) (realCoordinate i a)) = (i,a) :=
    (finProdFinEquiv (m:=r) (n:=2)).symm_apply_apply (i,a)
  unfold torusRotation
  simp only [h]

theorem realCoordinate_castAdd {r r' : ℕ} (h : 2*(r+r') = 2*r+2*r') (i : Fin r) (a : Fin 2) :
    realCoordinate (Fin.castAdd r' i) a =
      finCongr h.symm (Fin.castAdd (2*r') (realCoordinate i a)) :=
  Fin.ext rfl

theorem realCoordinate_natAdd {r r' : ℕ} (h : 2*(r+r') = 2*r+2*r') (i : Fin r') (a : Fin 2) :
    realCoordinate (Fin.natAdd r i) a =
      finCongr h.symm (Fin.natAdd (2*r) (realCoordinate i a)) := by
  refine Fin.ext ?_
  change a.val+2*(r+i.val) = 2*r+(a.val+2*i.val)
  omega

theorem torusRotation_append {r r' : ℕ} (t : Fin r → CircleAdd) (t' : Fin r' → CircleAdd)
    (h : 2*(r+r') = 2*r+2*r') (v : PontryaginDef.Fiber (2*(r+r'))) :
    torusRotation (Fin.append t t') v = fun k =>
      Fin.append (torusRotation t fun a => v (finCongr h.symm (Fin.castAdd (2*r') a)))
        (torusRotation t' fun b => v (finCongr h.symm (Fin.natAdd (2*r) b))) (finCongr h k) := by
  funext k
  obtain ⟨⟨j,a⟩,rfl⟩ := (complexPlaneCoordinates (r+r')).surjective k
  change torusRotation (Fin.append t t') v (realCoordinate j a) =
    Fin.append _ _ (finCongr h (realCoordinate j a))
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · have e : finCongr h (realCoordinate (Fin.castAdd r' i) a) = Fin.castAdd (2*r') (realCoordinate i a) := by
      rw [realCoordinate_castAdd h]
      rfl
    have hv : planeComplexVector v (Fin.castAdd r' i) =
        planeComplexVector (fun b => v (finCongr h.symm (Fin.castAdd (2*r') b))) i := by
      unfold planeComplexVector
      rw [realCoordinate_castAdd h,realCoordinate_castAdd h]
    rw [e,Fin.append_left,torusRotation_realCoordinate,torusRotation_realCoordinate,Fin.append_left,hv]
  · have e : finCongr h (realCoordinate (Fin.natAdd r i) a) = Fin.natAdd (2*r) (realCoordinate i a) := by
      rw [realCoordinate_natAdd h]
      rfl
    have hv : planeComplexVector v (Fin.natAdd r i) =
        planeComplexVector (fun b => v (finCongr h.symm (Fin.natAdd (2*r) b))) i := by
      unfold planeComplexVector
      rw [realCoordinate_natAdd h,realCoordinate_natAdd h]
    rw [e,Fin.append_right,torusRotation_realCoordinate,torusRotation_realCoordinate,Fin.append_right,hv]

structure TorusFraming {d : ℕ} (M : ClosedOrientedManifold.{0} d) (r s N : ℕ) where
  dim : d+s = 2*r
  cover : TangentChartCover M
  smooth : ∀ x, IsSmoothChart M (cover.charts x)
  torus : (cover.small : SSet.{0}) ⟶ torusClassifyingSimplicialSet r
  line : (cover.small : SSet.{0}) ⟶ frameNerve N (2*r)
  tangent : (cover.small : SSet.{0}) ⟶ frameNerve N (2*r)
  span : ∀ (n : SimplexCategoryᵒᵖ) (z : (cover.small : SSet.{0}).obj n)
      (i j : Fin (n.unop.len+1)) (x : Weight n.unop),
    (show FrameSimplex N (2*r) n.unop from tangent.app n z).frame i x *
        leftInverse ((show FrameSimplex N (2*r) n.unop from tangent.app n z).frame i x) =
      (show FrameSimplex N (2*r) n.unop from line.app n z).frame j x *
        leftInverse ((show FrameSimplex N (2*r) n.unop from line.app n z).frame j x)
  rotation : ∀ (n : SimplexCategory) (z : (cover.small : SSet.{0}).obj (op n)),
    IsLinearTorusRotation (TorusBarSimplex.ofAdditive (torus.app (op n) z))
      (show FrameSimplex N (2*r) n from line.app (op n) z).cocycle
  derivative : ∀ (n : SimplexCategory) (z : (cover.small : SSet.{0}).obj (op n))
      (g : LinearBarSimplex d n), IsTangentDerivative (cover.chartSimplex z) g →
    ∀ i j x, (show FrameSimplex N (2*r) n from tangent.app (op n) z).cocycle i j x =
      (stabilizeSimplex s g i j x).submatrix (finCongr dim.symm) (finCongr dim.symm)

namespace TorusFraming

variable {d r s N : ℕ} {M : ClosedOrientedManifold.{0} d}

theorem smoothPullback (F : TorusFraming M r s N) {q : ℕ} (c : LinearStableCochain (q+1))
    (hc : IsLinearStableCocycle c)
    (τ : simplicialCochains (torusClassifyingSimplicialSet r) (q+1))
    (hτ : simplicialCoboundary τ = 0)
    (hn : ∃ correction : TorusBarSimplex r ⦋q⦌ → ℚ,
      ∀ (p : (torusClassifyingSimplicialSet r) _⦋q+1⦌) (g : LinearBarSimplex (2*r) ⦋q+1⦌),
        IsLinearBarSimplex g → IsLinearTorusRotation (TorusBarSimplex.ofAdditive p) g →
          c (2*r) g - τ p = ∑ l : Fin (q+2), (-1 : ℚ)^l.val *
            correction ((TorusBarSimplex.ofAdditive p).restrict (SimplexCategory.δ l))) :
    IsSmoothTangentPullback M q c ((F.cover.homologyIso (q+1)).toLinearEquiv.symm.dualMap
      (simplicialClassPullback F.torus (q+1) (simplicialFreeCohomologyClass τ))) := by
  let P := (F.cover.homologyIso (q+1)).toLinearEquiv.symm.dualMap
    (simplicialClassPullback F.torus (q+1) (simplicialFreeCohomologyClass τ))
  change IsSmoothTangentPullback M q c P
  obtain ⟨b,hb⟩ := rationalCohomologyClass_surjective M.space (q+1) P
  refine ⟨b,hb,F.cover,F.smooth,?_⟩
  have hFG : SSet.Homotopy F.tangent F.line := frameHomotopy F.tangent F.line F.span
  let θ : simplicialCochains (frameNerve N (2*r)) (q+1) := frameCochain c
  have hθ : simplicialCoboundary θ = 0 := frameCochain_closed hc
  obtain ⟨correction,hcorrection⟩ := hn
  let corr' : simplicialCochains (F.cover.small : SSet.{0}) q := fun y =>
    correction (TorusBarSimplex.ofAdditive (F.torus.app _ y))
  have hG : simplicialFreeCohomologyClass (cochainPullback F.line θ) =
      simplicialFreeCohomologyClass (cochainPullback F.torus τ) := by
    refine simplicialClass_eq_of_sub_coboundary corr' (funext fun y => ?_)
    have e := hcorrection (F.torus.app _ y)
      (show FrameSimplex N (2*r) ⦋q+1⦌ from F.line.app _ y).cocycle
      (show FrameSimplex N (2*r) ⦋q+1⦌ from F.line.app _ y).isLinearBarSimplex_cocycle
      (F.rotation _ y)
    refine e.trans (Finset.sum_congr rfl fun l _ => ?_)
    congr 1
    have hnat := ConcreteCategory.congr_hom (F.torus.naturality (SimplexCategory.δ (n := q) l).op) y
    change correction _ = correction (TorusBarSimplex.ofAdditive
      (F.torus.app _ ((F.cover.small : SSet.{0}).δ l y)))
    congr 1
    refine Eq.trans ?_ (congrArg TorusBarSimplex.ofAdditive hnat.symm)
    rfl
  have h1 : (F.cover.homologyIso (q+1)).toLinearEquiv.dualMap P =
      simplicialClassPullback F.tangent (q+1) (simplicialFreeCohomologyClass θ) := by
    have e1 : simplicialClassPullback F.tangent (q+1) (simplicialFreeCohomologyClass θ) =
        simplicialClassPullback F.line (q+1) (simplicialFreeCohomologyClass θ) := by
      apply LinearMap.ext
      intro z
      rw [simplicialClassPullback_apply_homology,simplicialClassPullback_apply_homology,
        freeSimplicialHomologyMap_homotopy hFG]
    rw [e1,simplicialClassPullback_classes F.line _ hθ,hG,
      ← simplicialClassPullback_classes F.torus _ hτ]
    apply LinearMap.ext
    intro z
    change simplicialClassPullback F.torus (q+1) (simplicialFreeCohomologyClass τ)
      ((F.cover.homologyIso (q+1)).toLinearEquiv.symm ((F.cover.homologyIso (q+1)).toLinearEquiv z)) = _
    rw [LinearEquiv.symm_apply_apply]
  have h2 : simplicialFreeCohomologyClass (cochainPullback F.cover.small.ι
      (simplicialCochainValues (TopCat.toSSet.obj M.space) (q+1) b.1)) =
      simplicialFreeCohomologyClass (cochainPullback F.tangent θ) := by
    rw [F.cover.cocycleClass_pullback,hb,h1]
    exact simplicialClassPullback_classes F.tangent _ hθ
  obtain ⟨corr,hcorr⟩ := exists_coboundary_of_equal_simplicialClass _ _
    (cochainPullback_cocycle F.cover.small.ι _ (rationalCocycle_values_closed M.space (q+1) b))
    (cochainPullback_cocycle F.tangent _ hθ) h2
  refine ⟨corr,fun y g hg htan => ?_⟩
  have e : c d g = θ (F.tangent.app _ y) := by
    refine (linearStableCochain_stabilizeSimplex hc hg s).trans ?_
    exact linearStableCochain_reindex c F.dim _ _ (F.derivative _ y g htan)
  have h3 := congrFun hcorr y
  change simplicialCochainValues (TopCat.toSSet.obj M.space) (q+1) b.1 y.val - θ (F.tangent.app _ y) =
    _ at h3
  rw [← e] at h3
  exact h3

def pontryaginClass (F : TorusFraming M r s N) (k : ℕ) : rationalCohomology M.space (4*k) :=
  (F.cover.homologyIso (4*k)).toLinearEquiv.symm.dualMap
    (simplicialClassPullback F.torus (4*k)
      (simplicialFreeCohomologyClass (torusElementaryPontryaginCochain r k)))

theorem isSmoothRationalPontryagin (F : TorusFraming M r s N) (i : ℕ) :
    IsSmoothRationalPontryagin M i (F.pontryaginClass (i+1)) := by
  obtain ⟨c,hc,hn⟩ := exists_linearNormalizedPontryagin i
  refine ⟨c,hc,hn,?_⟩
  obtain ⟨correction,hcorrection⟩ := hn r
  exact F.smoothPullback (q := 4*i+3) c hc (torusElementaryPontryaginCochain r (i+1))
    (torusElementaryPontryaginCochain_closed r (i+1))
    ⟨correction,fun p g hg hr => hcorrection (TorusBarSimplex.ofAdditive p) g hg hr⟩

def root (F : TorusFraming M r s N) (t : Fin r) : rationalCohomology M.space 2 :=
  (F.cover.homologyIso 2).toLinearEquiv.symm.dualMap
    (simplicialClassPullback F.torus 2 (simplicialFreeCohomologyClass (torusChernRootCochain r t)))

theorem chartCover_restrict_evenClass (C : TangentChartCover M) {m n : ℕ} (h : m = 2*n)
    (x : simplicialFreeCohomology (C.small : SSet.{0}) m) :
    simplicialEvenPullback C.small.ι (evenClass M.space
        ((C.homologyIso m).toLinearEquiv.symm.dualMap x)) =
      DirectSum.of (simplicialEvenCohomology (C.small : SSet.{0})) n
        (h ▸ x : simplicialFreeCohomology (C.small : SSet.{0}) (2*n)) := by
  subst h
  rw [evenClass_of M.space (n := n) rfl]
  unfold rationalEvenClass
  rw [simplicialEvenPullback_of]
  congr 1
  apply LinearMap.ext
  intro z
  rw [simplicialClassPullback_apply_homology]
  change x ((C.homologyIso (2*n)).toLinearEquiv.symm ((C.homologyIso (2*n)).toLinearEquiv z)) = x z
  rw [LinearEquiv.symm_apply_apply]

theorem simplicialEvenPullback_component {S T : SSet.{0}} (f : S ⟶ T)
    (y : simplicialEvenCohomologyRing T) (n : ℕ) :
    simplicialEvenPullback f y n = simplicialClassPullback f (2*n) (y n) := by
  induction y using DirectSum.induction_on with
  | zero =>
    rw [map_zero]
    exact (simplicialClassPullback_zero f (2*n)).symm
  | of m a =>
    rw [simplicialEvenPullback_of]
    by_cases h : m = n
    · subst h
      rw [DirectSum.of_eq_same,DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h),DirectSum.of_eq_of_ne _ _ _ (Ne.symm h),
        simplicialClassPullback_zero]
  | add a b ha hb =>
    rw [map_add,DirectSum.add_apply,DirectSum.add_apply,ha,hb,simplicialClassPullback_add]

theorem chartCover_restrict_injective (C : TangentChartCover M) :
    Injective (simplicialEvenPullback (C.small.ι)) := by
  intro a b hab
  refine DirectSum.ext fun n => ?_
  have h := congrArg (fun y => y n) hab
  rw [simplicialEvenPullback_component,simplicialEvenPullback_component] at h
  have key (u : simplicialFreeCohomology (TopCat.toSSet.obj M.space) (2*n)) :
      simplicialClassPullback C.small.ι (2*n) u = (C.homologyIso (2*n)).toLinearEquiv.dualMap
        ((freeSingularHomologyIso M.space (2*n)).toLinearEquiv.symm.dualMap u) := by
    apply LinearMap.ext
    intro z
    rw [simplicialClassPullback_apply_homology]
    change _ = u ((freeSingularHomologyIso M.space (2*n)).toLinearEquiv.symm
      ((C.homologyIso (2*n)).toLinearEquiv z))
    congr 1
    exact ((freeSingularHomologyIso M.space (2*n)).toLinearEquiv.symm_apply_apply _).symm
  rw [key,key] at h
  exact (freeSingularHomologyIso M.space (2*n)).toLinearEquiv.symm.dualMap.injective
    ((C.homologyIso (2*n)).toLinearEquiv.dualMap.injective h)

theorem evenClass_pontryaginClass (F : TorusFraming M r s N) (k : ℕ) :
    evenClass M.space (F.pontryaginClass k) =
      ∑ u ∈ (Finset.univ : Finset (Fin r)).powersetCard k, ∏ t ∈ u, evenClass M.space (F.root t)^2 := by
  apply chartCover_restrict_injective F.cover
  have hroot (t : Fin r) : simplicialEvenPullback F.cover.small.ι (evenClass M.space (F.root t)) =
      simplicialEvenPullback F.torus (torusChernRingRoot r t) := by
    rw [show F.root t = (F.cover.homologyIso 2).toLinearEquiv.symm.dualMap
        (simplicialClassPullback F.torus 2 (simplicialFreeCohomologyClass (torusChernRootCochain r t)))
      from rfl,chartCover_restrict_evenClass F.cover (n := 1) rfl]
    unfold torusChernRingRoot circleChernRingClass
    rw [simplicialEvenPullback_of,simplicialEvenPullback_of]
    exact congrArg (fun a => DirectSum.of (simplicialEvenCohomology (F.cover.small : SSet.{0})) 1
        (simplicialClassPullback F.torus 2 a))
      (simplicialClassPullback_classes (torusBarProjection r t) _ firstChernCochain_cocycle).symm
  have h : 4*k = 2*(2*k) := by omega
  have hcast : h ▸ simplicialClassPullback F.torus (4*k)
        (simplicialFreeCohomologyClass (torusElementaryPontryaginCochain r k)) =
      simplicialClassPullback F.torus (2*(2*k)) (simplicialFreeCohomologyClass
        (h ▸ torusElementaryPontryaginCochain r k :
          simplicialCochains (torusClassifyingSimplicialSet r) (2*(2*k)))) := by
    have key : ∀ m (e : 4*k = m), e ▸ simplicialClassPullback F.torus (4*k)
          (simplicialFreeCohomologyClass (torusElementaryPontryaginCochain r k)) =
        simplicialClassPullback F.torus m (simplicialFreeCohomologyClass
          (e ▸ torusElementaryPontryaginCochain r k :
            simplicialCochains (torusClassifyingSimplicialSet r) m)) := by
      intro m e
      subst e
      rfl
    exact key _ h
  rw [show F.pontryaginClass k = (F.cover.homologyIso (4*k)).toLinearEquiv.symm.dualMap
      (simplicialClassPullback F.torus (4*k)
        (simplicialFreeCohomologyClass (torusElementaryPontryaginCochain r k))) from rfl,
    chartCover_restrict_evenClass F.cover h,hcast,← simplicialEvenPullback_of,
    torusElementaryPontryagin_ring_eq r k h]
  simp only [map_sum,map_prod,map_pow,hroot]

def totalPolynomial (F : TorusFraming M r s N) :
    Polynomial (simplicialEvenCohomologyRing (TopCat.toSSet.obj M.space)) :=
  ∏ t : Fin r, (1+Polynomial.C (evenClass M.space (F.root t)^2)*Polynomial.X)

theorem coeff_totalPolynomial (F : TorusFraming M r s N) (k : ℕ) :
    F.totalPolynomial.coeff k = evenClass M.space (F.pontryaginClass k) := by
  rw [evenClass_pontryaginClass,totalPolynomial,Finset.prod_one_add,Polynomial.finsetSum_coeff,
    Finset.powersetCard_eq_filter,Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const,← map_prod,Polynomial.coeff_C_mul_X_pow]
  exact if_congr eq_comm rfl rfl

end TorusFraming

end Novikov
