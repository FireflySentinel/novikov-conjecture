module

public import Novikov.TorusChernRing
public import Novikov.ComplexProjectiveChern

@[expose] public section

noncomputable section

namespace Novikov

open CategoryTheory Opposite
open scoped Simplicial Matrix

def torusUnitaryDiagonalMatrix (n : ℕ) (z : Fin n→RealCircle) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun i => (realCircleHomeomorph (z i):ℂ))

theorem torusUnitaryDiagonalMatrix_mem (n : ℕ) (z : Fin n→RealCircle) :
    torusUnitaryDiagonalMatrix n z∈Matrix.unitaryGroup (Fin n) ℂ := by
  apply Matrix.diagonal_mem_unitary.mpr
  apply Pi.mem_unitary_iff.mpr
  intro i
  exact circle_mem_unitary _

def torusUnitaryDiagonal (n : ℕ) (z : Fin n→RealCircle) : Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨torusUnitaryDiagonalMatrix n z,torusUnitaryDiagonalMatrix_mem n z⟩

theorem torusUnitaryDiagonal_zero (n : ℕ) : torusUnitaryDiagonal n 0=1 := by
  apply Subtype.ext
  change Matrix.diagonal (fun _ : Fin n => (realCircleHomeomorph (0:RealCircle):ℂ))=1
  simp [realCircleHomeomorph_zero,Matrix.diagonal_one]

theorem torusUnitaryDiagonal_add (n : ℕ) (z w : Fin n→RealCircle) :
    torusUnitaryDiagonal n (z+w)=torusUnitaryDiagonal n z*torusUnitaryDiagonal n w := by
  apply Subtype.ext
  change torusUnitaryDiagonalMatrix n (z+w)=torusUnitaryDiagonalMatrix n z*torusUnitaryDiagonalMatrix n w
  unfold torusUnitaryDiagonalMatrix
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact congrArg (fun c : Circle => (c:ℂ)) (realCircleHomeomorph_add (z i) (w i))

theorem torusUnitaryDiagonal_continuous (n : ℕ) : Continuous (torusUnitaryDiagonal n) := by
  apply Continuous.subtype_mk
  unfold torusUnitaryDiagonalMatrix
  apply Continuous.matrix_diagonal
  apply continuous_pi
  intro i
  exact continuous_subtype_val.comp (realCircleHomeomorph.continuous.comp (continuous_apply i))

def torusSumHom (n : ℕ) : (Fin n→RealCircle) →+ RealCircle where
  toFun z := ∑ i,z i
  map_zero' := by simp
  map_add' z w := by simp [Finset.sum_add_distrib]

theorem torusSumHom_continuous (n : ℕ) : Continuous (torusSumHom n) := by
  change Continuous (fun z : Fin n→RealCircle => ∑ i,z i)
  exact continuous_finsetSum Finset.univ fun i _ => continuous_apply i

theorem realCircleHomeomorph_finset_sum {ι : Type} (s : Finset ι) (a : ι→RealCircle) :
    realCircleHomeomorph (∑ i∈s,a i)=∏ i∈s,realCircleHomeomorph (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [realCircleHomeomorph_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,realCircleHomeomorph_add,ih]

theorem torusUnitaryDiagonal_det (n : ℕ) (z : Fin n→RealCircle) :
    unitaryDeterminant n (torusUnitaryDiagonal n z)=realCircleHomeomorph (torusSumHom n z) := by
  apply Circle.ext
  change (torusUnitaryDiagonalMatrix n z).det=(realCircleHomeomorph (∑ i,z i):ℂ)
  rw [torusUnitaryDiagonalMatrix,Matrix.det_diagonal,realCircleHomeomorph_finset_sum]
  exact (map_prod Circle.coeHom (fun i => realCircleHomeomorph (z i)) Finset.univ).symm

def torusDiagonalSingular (n : ℕ) : additiveSingularMonoid (Fin n→RealCircle) ⟶
    singularTopologicalMonoid (Matrix.unitaryGroup (Fin n) ℂ) where
  app j := MonCat.ofHom
    { toFun := fun p => (⟨torusUnitaryDiagonal n,torusUnitaryDiagonal_continuous n⟩ : C(Fin n→RealCircle,Matrix.unitaryGroup (Fin n) ℂ)).comp p.toAdd
      map_one' := by
        apply ContinuousMap.ext
        intro x
        exact torusUnitaryDiagonal_zero n
      map_mul' p q := by
        apply ContinuousMap.ext
        intro x
        exact torusUnitaryDiagonal_add n (p.toAdd x) (q.toAdd x) }
  naturality _ _ _ := by
    apply MonCat.ext
    intro p
    apply ContinuousMap.ext
    intro x
    rfl

def torusDiagonalClassifying (n : ℕ) : torusClassifyingSimplicialSet n ⟶ unitaryBundleClassifyingSimplicialSet n :=
  additiveBarComparison (Fin n→RealCircle)≫simplicialMonoidClassifyingSpace_map (torusDiagonalSingular n)

def torusBarSum (n : ℕ) : torusClassifyingSimplicialSet n ⟶ circleBarSet :=
  additiveBarMap (torusSumHom n) (torusSumHom_continuous n)

theorem torusDiagonalClassifying_det (n : ℕ) :
    torusDiagonalClassifying n≫unitaryDeterminantClassifying n=torusBarSum n≫circleBarComparison.hom := by
  apply NatTrans.ext
  funext q
  apply ConcreteCategory.hom_ext
  intro p
  let A : ComposableArrows (SingleObj (C(SimplexWeight q.unop,Circle))) q.unop.len :=
    (unitaryDeterminantClassifying n).app q ((torusDiagonalClassifying n).app q p)
  let B : ComposableArrows (SingleObj (C(SimplexWeight q.unop,Circle))) q.unop.len :=
    circleBarComparison.hom.app q ((torusBarSum n).app q p)
  change A=B
  refine ComposableArrows.ext (F:=A) (G:=B) (fun _ => rfl) ?_
  intro i hi
  let k : Fin (q.unop.len+1) := ⟨i,by omega⟩
  let l : Fin (q.unop.len+1) := ⟨i+1,by omega⟩
  let u : k ⟶ l := homOfLE (Fin.mk_le_mk.mpr (Nat.le_add_right i 1))
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
  change A.map u=B.map u
  apply ContinuousMap.ext
  intro x
  let p' : AdditiveBarSimplex (Fin n→RealCircle) q.unop := p
  change unitaryDeterminant n (torusUnitaryDiagonal n ((p'.vertices l-p'.vertices k) x))=
    realCircleHomeomorph (((torusSumHom n) (p'.vertices l x))-((torusSumHom n) (p'.vertices k x)))
  exact (torusUnitaryDiagonal_det _ _).trans (congrArg realCircleHomeomorph ((torusSumHom n).map_sub _ _))

def unitaryFirstChernCochain (n : ℕ) : simplicialCochains (unitaryBundleClassifyingSimplicialSet n) 2 :=
  cochainPullback (unitaryDeterminantClassifying n≫circleBarComparison.inv) firstChernCochain

theorem unitaryFirstChernCochain_closed (n : ℕ) : simplicialCoboundary (unitaryFirstChernCochain n)=0 :=
  cochainPullback_cocycle _ _ firstChernCochain_cocycle

theorem torusDiagonal_firstChernCochain (n : ℕ) :
    cochainPullback (torusDiagonalClassifying n) (unitaryFirstChernCochain n)=cochainPullback (torusBarSum n) firstChernCochain := by
  unfold unitaryFirstChernCochain
  rw [cochainPullback_comp,←Category.assoc,torusDiagonalClassifying_det,Category.assoc,circleBarComparison.hom_inv_id,Category.comp_id]

end Novikov
