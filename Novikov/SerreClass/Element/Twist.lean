module

public import Novikov.SerreClass.Element.LineFormula
public import Novikov.SerreClass.KReal

@[expose] public section

noncomputable section

open Matrix Set Function Topology
open scoped Kronecker ComplexConjugate

namespace Novikov.Serre

open VectorK

variable {X : Type} [TopologicalSpace X]

def kron (p q : Bundle X) : Bundle X where
  n := p.n * q.n
  proj := ⟨fun x => reindex finProdFinEquiv finProdFinEquiv (p.proj x ⊗ₖ q.proj x),
    Continuous.matrix_reindex (A := fun x => p.proj x ⊗ₖ q.proj x)
      (continuous_matrix fun (a b : Fin p.n × Fin q.n) =>
        (p.proj.continuous.matrix_elem a.1 b.1).mul (q.proj.continuous.matrix_elem a.2 b.2)) _ _⟩
  idem x := by
    change reindex finProdFinEquiv finProdFinEquiv (p.proj x ⊗ₖ q.proj x) *
      reindex finProdFinEquiv finProdFinEquiv (p.proj x ⊗ₖ q.proj x) = _
    rw [reindex_apply,submatrix_mul_equiv,← mul_kronecker_mul,p.idem,q.idem]
    rfl
  herm x := by
    change (reindex finProdFinEquiv finProdFinEquiv (p.proj x ⊗ₖ q.proj x))ᴴ = _
    rw [conjTranspose_reindex,conjTranspose_kronecker,p.herm,q.herm]
    rfl

theorem lineTensor_bundle (L M : LineData X) : (L.tensor M).bundle = kron L.bundle M.bundle := rfl

theorem equivalent_of_isometry {p q : Bundle X} {m m' : Type*} [Fintype m] [Fintype m']
    [DecidableEq m] [DecidableEq m'] (e : m ≃ Fin p.n) (e' : m' ≃ Fin q.n)
    (v : X → Matrix m' m ℂ) (hv : Continuous v)
    (a : ∀ x, (v x)ᴴ * v x = (p.proj x).submatrix e e)
    (b : ∀ x, v x * (v x)ᴴ = (q.proj x).submatrix e' e') : Equivalent p q := by
  refine ⟨⟨fun x => (v x).submatrix e'.symm e.symm,hv.matrix_submatrix _ _⟩,fun x => ?_⟩
  change ((v x).submatrix e'.symm e.symm)ᴴ * (v x).submatrix e'.symm e.symm = p.proj x ∧
    (v x).submatrix e'.symm e.symm * ((v x).submatrix e'.symm e.symm)ᴴ = q.proj x
  rw [conjTranspose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv,a,b,
    submatrix_submatrix,submatrix_submatrix,e.self_comp_symm,e'.self_comp_symm,submatrix_id_id,
    submatrix_id_id]
  exact ⟨rfl,rfl⟩

theorem Equivalent.kron (h : Bundle X) {q q' : Bundle X} (e : Equivalent q q') :
    Equivalent (kron h q) (kron h q') := by
  obtain ⟨v,hv⟩ := e
  refine equivalent_of_isometry (p := Novikov.Serre.kron h q) (q := Novikov.Serre.kron h q')
    finProdFinEquiv finProdFinEquiv (fun x => h.proj x ⊗ₖ v x)
    (continuous_matrix fun a b =>
      (h.proj.continuous.matrix_elem a.1 b.1).mul (v.continuous.matrix_elem a.2 b.2))
    (fun x => ?_) fun x => ?_
  · change (h.proj x ⊗ₖ v x)ᴴ * (h.proj x ⊗ₖ v x) =
      (reindex finProdFinEquiv finProdFinEquiv (h.proj x ⊗ₖ q.proj x)).submatrix
        finProdFinEquiv finProdFinEquiv
    rw [conjTranspose_kronecker,← mul_kronecker_mul,h.herm,h.idem,(hv x).1,reindex_apply,
      submatrix_submatrix,finProdFinEquiv.symm_comp_self,submatrix_id_id]
  · change (h.proj x ⊗ₖ v x) * (h.proj x ⊗ₖ v x)ᴴ =
      (reindex finProdFinEquiv finProdFinEquiv (h.proj x ⊗ₖ q'.proj x)).submatrix
        finProdFinEquiv finProdFinEquiv
    rw [conjTranspose_kronecker,← mul_kronecker_mul,h.herm,h.idem,(hv x).2,reindex_apply,
      submatrix_submatrix,finProdFinEquiv.symm_comp_self,submatrix_id_id]

def orthSum (p q : Bundle X) (e : p.n = q.n)
    (z : ∀ x, p.proj x * (q.proj x).submatrix (finCongr e) (finCongr e) = 0) : Bundle X where
  n := p.n
  proj := ⟨fun x => p.proj x + (q.proj x).submatrix (finCongr e) (finCongr e),
    p.proj.continuous.add (q.proj.continuous.matrix_submatrix _ _)⟩
  idem x := by
    set A := p.proj x with hA
    set B := (q.proj x).submatrix (finCongr e) (finCongr e) with hB
    have bb : B * B = B := by rw [hB,submatrix_mul_equiv,q.idem]
    have bh : Bᴴ = B := by rw [hB,conjTranspose_submatrix,q.herm]
    have ba : B * A = 0 := by
      have h := congrArg conjTranspose (z x)
      rwa [← hB,← hA,conjTranspose_mul,bh,conjTranspose_zero,
        show Aᴴ = A from p.herm x] at h
    change (A+B) * (A+B) = A+B
    rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,show A * A = A from p.idem x,bb,
      show A * B = 0 from z x,ba,add_zero,zero_add]
  herm x := by
    change (p.proj x + (q.proj x).submatrix (finCongr e) (finCongr e))ᴴ = _
    rw [conjTranspose_add,conjTranspose_submatrix,p.herm,q.herm]
    rfl

theorem cls_orthSum (p q : Bundle X) (e : p.n = q.n)
    (z : ∀ x, p.proj x * (q.proj x).submatrix (finCongr e) (finCongr e) = 0) :
    cls (orthSum p q e z) = cls p + cls q := by
  rw [← cls_add]
  refine (cls_eq_of_equivalent ?_).symm
  obtain ⟨m,P,Pi,Ph⟩ := p
  obtain ⟨m',Q,Qi,Qh⟩ := q
  obtain rfl : m = m' := e
  set v : X → Matrix (Fin m ⊕ Fin m) (Fin m) ℂ := fun x => fromRows (P x) (Q x) with hv
  have z' : ∀ x, P x * Q x = 0 := fun x => by
    have h := z x
    change P x * (Q x).submatrix (finCongr rfl) (finCongr rfl) = 0 at h
    rwa [finCongr_refl] at h
  have z'' : ∀ x, Q x * P x = 0 := fun x => by
    have h := congrArg conjTranspose (z' x)
    rwa [conjTranspose_mul,Qh,Ph,conjTranspose_zero] at h
  have vc : Continuous v := by
    refine continuous_matrix fun i j => ?_
    rcases i with i | i
    · exact P.continuous.matrix_elem i j
    · exact Q.continuous.matrix_elem i j
  refine Equivalent.symm (equivalent_of_isometry (Equiv.refl (Fin m)) finSumFinEquiv v vc
    (fun x => ?_) fun x => ?_)
  · change (fromRows (P x) (Q x))ᴴ * fromRows (P x) (Q x) =
      (P x + (Q x).submatrix (finCongr rfl) (finCongr rfl)).submatrix id id
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows,Ph,Qh,Pi,Qi,
      finCongr_refl]
    rfl
  · change fromRows (P x) (Q x) * (fromRows (P x) (Q x))ᴴ =
      (blockMat (P x) (Q x)).submatrix finSumFinEquiv finSumFinEquiv
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose,fromRows_mul_fromCols,Ph,Qh,Pi,Qi,
      z',z'']
    unfold blockMat
    rw [reindex_apply,submatrix_submatrix,finSumFinEquiv.symm_comp_self,submatrix_id_id]

theorem cls_zero_proj (p : Bundle X) (h : ∀ x, p.proj x = 0) : cls p = 0 := by
  have e : Equivalent (p.add p) p := by
    refine equivalent_of_isometry (p := p.add p) (q := p) (Equiv.refl _) (Equiv.refl _)
      (fun _ => 0) continuous_const (fun x => ?_) fun x => ?_
    · rw [conjTranspose_zero,Matrix.zero_mul]
      change 0 = blockMat (p.proj x) (p.proj x)
      rw [h]
      unfold blockMat
      rw [fromBlocks_zero]
      rfl
    · rw [Matrix.zero_mul,h]
      rfl
  have t := cls_eq_of_equivalent e
  rw [cls_add] at t
  exact add_left_cancel (t.trans (add_zero _).symm)

theorem equivalent_kron_add (h p q : Bundle X) :
    Equivalent (kron h (p.add q)) ((kron h p).add (kron h q)) := by
  let π : Fin (h.n * (p.n+q.n)) ≃ Fin (h.n*p.n + h.n*q.n) :=
    finProdFinEquiv.symm.trans ((Equiv.prodCongr (Equiv.refl _) finSumFinEquiv.symm).trans
      ((Equiv.prodSumDistrib _ _ _).trans
        ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)))
  refine equivalent_of_reindex π fun x => ?_
  change blockMat (reindex finProdFinEquiv finProdFinEquiv (h.proj x ⊗ₖ p.proj x))
      (reindex finProdFinEquiv finProdFinEquiv (h.proj x ⊗ₖ q.proj x)) =
    reindex π π (reindex finProdFinEquiv finProdFinEquiv
      (h.proj x ⊗ₖ blockMat (p.proj x) (q.proj x)))
  refine Matrix.ext fun i j => ?_
  obtain ⟨i,rfl⟩ := π.surjective i
  obtain ⟨j,rfl⟩ := π.surjective j
  rw [show ∀ M : Matrix (Fin (h.n * (p.n+q.n))) (Fin (h.n * (p.n+q.n))) ℂ,
      reindex π π M (π i) (π j) = M i j from fun M => by
    rw [reindex_apply,submatrix_apply,π.symm_apply_apply,π.symm_apply_apply]]
  obtain ⟨⟨i1,i2⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j1,j2⟩,rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨i2,rfl⟩ := finSumFinEquiv.surjective i2
  obtain ⟨j2,rfl⟩ := finSumFinEquiv.surjective j2
  unfold blockMat
  simp only [π,Equiv.trans_apply,reindex_apply,submatrix_apply,Equiv.symm_apply_apply,
    Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_apply,kroneckerMap_apply]
  rcases i2 with i2 | i2 <;> rcases j2 with j2 | j2 <;>
    simp [Equiv.prodSumDistrib_apply_left,Equiv.prodSumDistrib_apply_right]

theorem cls_kron_add (h p q : Bundle X) :
    cls (kron h (p.add q)) = cls (kron h p) + cls (kron h q) := by
  rw [← cls_add]
  exact cls_eq_of_equivalent (equivalent_kron_add h p q)

def classTwist (h : Bundle X) : Classes X →+ Classes X where
  toFun := Quotient.map (kron h) fun _ _ e => Equivalent.kron h e
  map_zero' := by
    refine Quotient.sound (equivalent_of_reindex (finCongr (Nat.mul_zero h.n)) fun x => ?_)
    exact Matrix.ext fun i => i.elim0
  map_add' a b := by
    induction a, b using Quotient.inductionOn₂ with
    | h p q => exact Quotient.sound (equivalent_kron_add h p q)

def twist (h : Bundle X) : K X →+ K X :=
  Algebra.GrothendieckAddGroup.lift
    ((Algebra.GrothendieckAddGroup.of (M := Classes X)).comp (classTwist h))

theorem twist_cls (h p : Bundle X) : twist h (cls p) = cls (kron h p) :=
  DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply
    ((Algebra.GrothendieckAddGroup.of (M := Classes X)).comp (classTwist h))) (Quotient.mk _ p)

end Novikov.Serre
