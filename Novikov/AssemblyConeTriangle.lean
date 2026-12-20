module

public import Novikov.AssemblyConePair
public import Novikov.ProjectiveCobordismExplicitZero
public import Novikov.ProjectiveVertexComparison
public import Novikov.ProjectiveAdHornFilling
public import Novikov.ProjectiveGeneralCylinder
public import Novikov.ScalarProjectiveLCoefficients
public import Novikov.WittLComparison
public import Novikov.ProjectiveAdEdgeComparison
public import Novikov.RationalWittLComparison
public import Novikov.CoefficientSignature

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex Matrix
open scoped Classical TensorProduct

namespace Novikov.ConePair

open AdditiveAdjoint

section Push

variable {R : Type} [CommRing R] [StarRing R]

def linePairing {m n : ℕ} (D : Matrix (Fin m) (Fin n) R) (M00 : Matrix (Fin m) (Fin m) R)
    (M01 : Matrix (Fin m) (Fin n) R) (M10 : Matrix (Fin n) (Fin m) R) (M11 : Matrix (Fin n) (Fin n) R)
    (r : ℤ) : GradedPairing (formData R) (lineChain D) r := fun p =>
  linePair M00 M01 M10 M11 p.val.1 p.val.2

theorem push_dkh {m n m' n' : ℕ} (F : Matrix (Fin m) (Fin m') R) (M : Matrix (Fin m) (Fin n) R)
    (G : Matrix (Fin n) (Fin n') R) :
    (formData R).projectiveAdjoint (kh F) ≫ dkh M ≫ kh G=dkh (Fᴴ*M*G) := by
  apply Karoubi.hom_ext
  change mat (Fᴴ) ≫ mat M ≫ mat G=mat (Fᴴ*M*G)
  rw [mat_comp,mat_comp,Matrix.mul_assoc]

theorem push_lineMap {m n m' n' : ℕ} {D : Matrix (Fin m) (Fin n) R} {D' : Matrix (Fin m') (Fin n') R}
    (F0 : Matrix (Fin m) (Fin m') R) (F1 : Matrix (Fin n) (Fin n') R) (h : F0*D'=D*F1)
    (M00 : Matrix (Fin m) (Fin m) R) (M01 : Matrix (Fin m) (Fin n) R)
    (M10 : Matrix (Fin n) (Fin m) R) (M11 : Matrix (Fin n) (Fin n) R) (r : ℤ) :
    pushPairing (formData R) (lineMap F0 F1 h) r (linePairing D M00 M01 M10 M11 r)=
      linePairing D' (F0ᴴ*M00*F0) (F0ᴴ*M01*F1) (F1ᴴ*M10*F0) (F1ᴴ*M11*F1) r := by
  funext q
  obtain ⟨⟨i,j⟩,hq⟩ := q
  change (formData R).projectiveAdjoint ((lineMap F0 F1 h).f i) ≫ linePair M00 M01 M10 M11 i j ≫
    (lineMap F0 F1 h).f j=linePair _ _ _ _ i j
  by_cases hi : i=0 ∨ i = -1
  swap
  · refine IsZero.eq_of_src (dual_lineObj_isZero ?_ ?_) _ _ <;> omega
  by_cases hj : j=0 ∨ j = -1
  swap
  · refine IsZero.eq_of_tgt (lineObj_isZero ?_ ?_) _ _ <;> omega
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  all_goals exact push_dkh _ _ _

end Push

def topColumn : Matrix (Fin 2) (Fin 1) ℂ := !![2; 1]

def sumColumn : Matrix (Fin 3) (Fin 1) ℂ := !![2; 1; 1]

def baseColumn : Matrix (Fin 1) (Fin 1) ℂ := !![2]

def inclusionRow : Matrix (Fin 1) (Fin 2) ℂ := !![1,0]

def leftRows : Matrix (Fin 2) (Fin 3) ℂ := !![1,0,0; 0,1,0]

def rightRows : Matrix (Fin 2) (Fin 3) ℂ := !![1,0,0; 0,0,1]

def rowUnit : Matrix (Fin 2) (Fin 1) ℂ := !![1; 0]

theorem inclusionCompatible : inclusionRow*topColumn=baseColumn*(1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j
  fin_cases i
  fin_cases j
  simp [inclusionRow,topColumn,baseColumn,Matrix.mul_apply,Fin.sum_univ_two]

def inclusionMap : lineChain (R:=ℂ) baseColumn ⟶ lineChain topColumn :=
  lineMap inclusionRow 1 inclusionCompatible

theorem leftCompatible : leftRows*sumColumn=topColumn*(1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [leftRows,topColumn,sumColumn,Matrix.mul_apply,Fin.sum_univ_three]

theorem rightCompatible : rightRows*sumColumn=topColumn*(1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rightRows,topColumn,sumColumn,Matrix.mul_apply,Fin.sum_univ_three]

def leftMap : lineChain (R:=ℂ) topColumn ⟶ lineChain sumColumn := lineMap leftRows 1 leftCompatible

def rightMap : lineChain (R:=ℂ) topColumn ⟶ lineChain sumColumn := lineMap rightRows 1 rightCompatible

theorem kh_comp {m n l : ℕ} (F : Matrix (Fin m) (Fin n) ℂ) (G : Matrix (Fin n) (Fin l) ℂ) :
    kh F ≫ kh G=kh (F*G) := by
  apply Karoubi.hom_ext
  change mat F ≫ mat G=mat (F*G)
  rw [mat_comp]

theorem kh_one (m : ℕ) : kh (1 : Matrix (Fin m) (Fin m) ℂ)=𝟙 (kar ℂ m) := by
  apply Karoubi.hom_ext
  change mat (1 : Matrix (Fin m) (Fin m) ℂ)=𝟙 (mobj ℂ m)
  rw [mat_one]

theorem kh_add {m n : ℕ} (F G : Matrix (Fin m) (Fin n) ℂ) : kh F+kh G=kh (F+G) := rfl

theorem kh_sub {m n : ℕ} (F G : Matrix (Fin m) (Fin n) ℂ) : kh F-kh G=kh (F-G) := by
  rw [sub_eq_iff_eq_add,kh_add,sub_add_cancel]

def firstSplit : Matrix (Fin 3) (Fin 2) ℂ := !![1,0; 0,1; 0,0]

def secondSplit : Matrix (Fin 3) (Fin 2) ℂ := !![1,0; 0,0; 0,1]

def baseSplit : Matrix (Fin 3) (Fin 1) ℂ := !![1; 0; 0]

section Split

variable {X : Karoubi (Mat_ (SingleObj ℂ))}

theorem pushout_chain (g : kar ℂ 1 ⟶ X) :
    kh firstSplit ≫ (kh topColumn ≫ g)+kh secondSplit ≫ (kh topColumn ≫ g)-
      kh baseSplit ≫ (kh baseColumn ≫ g)=kh sumColumn ≫ g := by
  have h : firstSplit*topColumn+secondSplit*topColumn-baseSplit*baseColumn=sumColumn := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [firstSplit,secondSplit,baseSplit,topColumn,baseColumn,sumColumn]
  rw [← Category.assoc,← Category.assoc,← Category.assoc,← add_comp,← sub_comp,
    kh_comp,kh_comp,kh_comp,kh_add,kh_sub,h]

theorem pushout_left (g0 g1 : kar ℂ 2 ⟶ X) (gb : kar ℂ 1 ⟶ X) (h1 : kh inclusionRow ≫ g1=gb) :
    kh leftRows ≫ (kh firstSplit ≫ g0+kh secondSplit ≫ g1-kh baseSplit ≫ gb)=g0 := by
  have a0 : leftRows*firstSplit=1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [leftRows,firstSplit,Matrix.mul_apply,Fin.sum_univ_three]
  have a1 : leftRows*secondSplit=rowUnit*inclusionRow := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [leftRows,rowUnit,inclusionRow,secondSplit,Matrix.mul_apply,Fin.sum_univ_three]
  have ab : leftRows*baseSplit=rowUnit := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [leftRows,rowUnit,baseSplit,Matrix.mul_apply,Fin.sum_univ_three]
  rw [comp_sub,comp_add,← Category.assoc,← Category.assoc,← Category.assoc,kh_comp,kh_comp,kh_comp,
    a0,a1,ab,kh_one,Category.id_comp,← kh_comp,Category.assoc,h1,add_sub_cancel_right]

theorem pushout_right (g0 g1 : kar ℂ 2 ⟶ X) (gb : kar ℂ 1 ⟶ X) (h0 : kh inclusionRow ≫ g0=gb) :
    kh rightRows ≫ (kh firstSplit ≫ g0+kh secondSplit ≫ g1-kh baseSplit ≫ gb)=g1 := by
  have a0 : rightRows*firstSplit=rowUnit*inclusionRow := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [rightRows,rowUnit,inclusionRow,firstSplit,Matrix.mul_apply,Fin.sum_univ_three]
  have a1 : rightRows*secondSplit=1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [rightRows,secondSplit,Matrix.mul_apply,Fin.sum_univ_three]
  have ab : rightRows*baseSplit=rowUnit := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [rightRows,rowUnit,baseSplit,Matrix.mul_apply,Fin.sum_univ_three]
  rw [comp_sub,comp_add,← Category.assoc,← Category.assoc,← Category.assoc,kh_comp,kh_comp,kh_comp,
    a0,a1,ab,kh_one,Category.id_comp,← kh_comp,Category.assoc,h0,add_sub_cancel_left]

theorem pushout_total (g : kar ℂ 3 ⟶ X) :
    kh firstSplit ≫ (kh leftRows ≫ g)+kh secondSplit ≫ (kh rightRows ≫ g)-
      kh baseSplit ≫ (kh inclusionRow ≫ (kh leftRows ≫ g))=g := by
  have total : firstSplit*leftRows+secondSplit*rightRows-baseSplit*(inclusionRow*leftRows)=1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [firstSplit,secondSplit,baseSplit,leftRows,rightRows,inclusionRow]
  rw [← Category.assoc (kh inclusionRow),← Category.assoc,← Category.assoc,← Category.assoc,
    ← add_comp,← sub_comp,kh_comp,kh_comp,kh_comp,kh_comp,kh_add,kh_sub,total,kh_one,Category.id_comp]

end Split

section Pushout

variable {T : ProjectiveChain (C:=Mat_ (SingleObj ℂ))} (t0 t1 : lineChain topColumn ⟶ T)
    (tb : lineChain baseColumn ⟶ T) (h0 : inclusionMap ≫ t0=tb) (h1 : inclusionMap ≫ t1=tb)

def sumDescComponent (t0 t1 : lineChain topColumn ⟶ T) (tb : lineChain baseColumn ⟶ T) :
    (i : ℤ) → ((lineChain (R:=ℂ) sumColumn).X i ⟶ T.X i)
  | .ofNat 0 => kh firstSplit ≫ t0.f 0+kh secondSplit ≫ t1.f 0-kh baseSplit ≫ tb.f 0
  | .negSucc 0 => t0.f (Int.negSucc 0)
  | .ofNat (_+1) => 0
  | .negSucc (_+1) => 0

include h0 h1 in
theorem degreeOne_eq : t0.f (-1)=tb.f (-1) ∧ t1.f (-1)=tb.f (-1) := by
  have h (t : lineChain topColumn ⟶ T) (ht : inclusionMap ≫ t=tb) : t.f (-1)=tb.f (-1) := by
    have hh := congrArg (fun a => a.f (-1)) ht
    change kh (1 : Matrix (Fin 1) (Fin 1) ℂ) ≫ t.f (-1)=tb.f (-1) at hh
    rw [kh_one] at hh
    exact (Category.id_comp _).symm.trans hh
  exact ⟨h t0 h0,h t1 h1⟩

include h0 h1 in
def sumDesc : lineChain sumColumn ⟶ T where
  f := sumDescComponent t0 t1 tb
  comm' i j hij := by
    have hj : j+1=i := hij
    by_cases hi : i=0 ∨ i = -1
    swap
    · exact IsZero.eq_of_src (lineObj_isZero (by omega) (by omega)) _ _
    obtain ⟨e0,e1⟩ := degreeOne_eq t0 t1 tb h0 h1
    rcases hi with rfl|rfl
    · obtain rfl : j = -1 := by omega
      change (kh firstSplit ≫ t0.f 0+kh secondSplit ≫ t1.f 0-kh baseSplit ≫ tb.f 0) ≫ T.d 0 (-1)=
        kh sumColumn ≫ t0.f (-1)
      have c0 : t0.f 0 ≫ T.d 0 (-1)=kh topColumn ≫ t0.f (-1) := t0.comm 0 (-1)
      have c1 : t1.f 0 ≫ T.d 0 (-1)=kh topColumn ≫ t0.f (-1) := by
        rw [e0,← e1]
        exact t1.comm 0 (-1)
      have cb : tb.f 0 ≫ T.d 0 (-1)=kh baseColumn ≫ t0.f (-1) := by
        rw [e0]
        exact tb.comm 0 (-1)
      refine (sub_comp _ _ _).trans ?_
      refine (congrArg (· - _) (add_comp _ _ _ _ _ _)).trans ?_
      refine (congrArg₂ (· - ·) (congrArg₂ (· + ·)
        ((Category.assoc _ _ _).trans (congrArg (fun a => kh firstSplit ≫ a) c0))
        ((Category.assoc _ _ _).trans (congrArg (fun a => kh secondSplit ≫ a) c1)))
        ((Category.assoc _ _ _).trans (congrArg (fun a => kh baseSplit ≫ a) cb))).trans ?_
      exact pushout_chain _
    · obtain rfl : j = -2 := by omega
      change t0.f (-1) ≫ T.d (-1) (-2)=0 ≫ _
      rw [zero_comp]
      exact (t0.comm (-1) (-2)).trans zero_comp

include h0 h1 in
theorem leftMap_sumDesc : leftMap ≫ sumDesc t0 t1 tb h0 h1=t0 := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : i=0 ∨ i = -1
  swap
  · exact IsZero.eq_of_src (lineObj_isZero (by omega) (by omega)) _ _
  rcases hi with rfl|rfl
  · exact pushout_left _ _ _ (congrArg (fun a => a.f 0) h1)
  · change kh (1 : Matrix (Fin 1) (Fin 1) ℂ) ≫ t0.f (Int.negSucc 0)=t0.f (Int.negSucc 0)
    rw [kh_one]
    exact Category.id_comp _

include h0 h1 in
theorem rightMap_sumDesc : rightMap ≫ sumDesc t0 t1 tb h0 h1=t1 := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : i=0 ∨ i = -1
  swap
  · exact IsZero.eq_of_src (lineObj_isZero (by omega) (by omega)) _ _
  rcases hi with rfl|rfl
  · exact pushout_right _ _ _ (congrArg (fun a => a.f 0) h0)
  · change kh (1 : Matrix (Fin 1) (Fin 1) ℂ) ≫ t0.f (Int.negSucc 0)=t1.f (Int.negSucc 0)
    obtain ⟨e0,e1⟩ := degreeOne_eq t0 t1 tb h0 h1
    rw [kh_one]
    exact (Category.id_comp _).trans (e0.trans e1.symm)

include h0 h1 in
theorem sumDesc_unique (m : lineChain sumColumn ⟶ T) (m0 : leftMap ≫ m=t0) (m1 : rightMap ≫ m=t1) :
    m=sumDesc t0 t1 tb h0 h1 := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : i=0 ∨ i = -1
  swap
  · exact IsZero.eq_of_src (lineObj_isZero (by omega) (by omega)) _ _
  rcases hi with rfl|rfl
  · have c0 : kh leftRows ≫ m.f 0=t0.f 0 := congrArg (fun a => a.f 0) m0
    have c1 : kh rightRows ≫ m.f 0=t1.f 0 := congrArg (fun a => a.f 0) m1
    have cb : kh inclusionRow ≫ t0.f 0=tb.f 0 := congrArg (fun a => a.f 0) h0
    refine (pushout_total (m.f 0)).symm.trans ?_
    exact congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg (fun a => kh firstSplit ≫ a) c0)
      (congrArg (fun a => kh secondSplit ≫ a) c1)) (congrArg (fun a => kh baseSplit ≫ a)
        ((congrArg (fun a => kh inclusionRow ≫ a) c0).trans cb))
  · change m.f (Int.negSucc 0)=t0.f (Int.negSucc 0)
    have c0 : kh (1 : Matrix (Fin 1) (Fin 1) ℂ) ≫ m.f (-1)=t0.f (-1) := congrArg (fun a => a.f (-1)) m0
    rw [kh_one] at c0
    exact (Category.id_comp _).symm.trans c0

end Pushout

section Form

def formPhi : Matrix (Fin 3) (Fin 2) ℂ := !![0,0; -(1/2),0; 0,-(1/2)]

def formPsi : Matrix (Fin 2) (Fin 3) ℂ := !![1,-2,0; 1,0,-2]

def zeroColumn : Matrix (Fin 2) (Fin 0) ℂ := 0

def formHom : Matrix (Fin 1) (Fin 3) ℂ := !![-(1/2),0,0]

def halfForm : Matrix (Fin 2) (Fin 2) ℂ := !![1/2,0; 0,1/2]

theorem phiCompatible : formPhi*zeroColumn=sumColumn*(0 : Matrix (Fin 1) (Fin 0) ℂ) := by
  ext i j
  exact j.elim0

theorem psiCompatible : formPsi*sumColumn=zeroColumn*(0 : Matrix (Fin 0) (Fin 1) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [formPsi,sumColumn,zeroColumn,Matrix.mul_apply,Fin.sum_univ_three]

def phiMap : lineChain (R:=ℂ) sumColumn ⟶ lineChain zeroColumn := lineMap formPhi 0 phiCompatible

def psiMap : lineChain (R:=ℂ) zeroColumn ⟶ lineChain sumColumn := lineMap formPsi 0 psiCompatible

theorem psi_phi : psiMap ≫ phiMap=𝟙 (lineChain zeroColumn) := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : i=0
  · subst i
    change kh formPsi ≫ kh formPhi=𝟙 (kar ℂ 2)
    have h : formPsi*formPhi=1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [formPsi,formPhi,Matrix.mul_apply,Fin.sum_univ_three]
    rw [kh_comp,h,kh_one]
  · by_cases h1 : i = -1
    · subst i
      exact IsZero.eq_of_src (kar_isZero (R:=ℂ)) _ _
    · exact IsZero.eq_of_src (lineObj_isZero hi h1) _ _

def formHomotopyMap : (i j : ℤ) → ((lineChain (R:=ℂ) sumColumn).X i ⟶ (lineChain (R:=ℂ) sumColumn).X j)
  | .negSucc 0, .ofNat 0 => kh formHom
  | _, _ => 0

theorem homotopyZero (z : kar ℂ 3 ⟶ kar ℂ 3) (hz : z=0) :
    kh formPhi ≫ kh formPsi=kh sumColumn ≫ kh formHom+z+𝟙 (kar ℂ 3) := by
  have h : formPhi*formPsi=sumColumn*formHom+1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [formPsi,formPhi,formHom,sumColumn,Matrix.mul_apply,Fin.sum_univ_two,Matrix.add_apply]
  rw [hz,add_zero,← kh_one,kh_comp,kh_comp,kh_add,h]

theorem homotopyOne (z : kar ℂ 1 ⟶ kar ℂ 1) (hz : z=0) :
    kh (0 : Matrix (Fin 1) (Fin 0) ℂ) ≫ kh (0 : Matrix (Fin 0) (Fin 1) ℂ)=
      z+kh formHom ≫ kh sumColumn+𝟙 (kar ℂ 1) := by
  have h : (0 : Matrix (Fin 1) (Fin 0) ℂ)*(0 : Matrix (Fin 0) (Fin 1) ℂ)=formHom*sumColumn+1 := by
    ext a b
    fin_cases a
    fin_cases b
    simp [formHom,sumColumn,Matrix.mul_apply]
  rw [hz,zero_add,← kh_one,kh_comp,kh_comp,kh_add,h]

def formHomotopy : Homotopy (phiMap ≫ psiMap) (𝟙 (lineChain sumColumn)) where
  hom := formHomotopyMap
  zero i j hij := by
    rcases i with (_|b)|(_|b) <;> rcases j with (_|_|e)|(_|e) <;>
      first | rfl | exact absurd rfl hij
  comm i := by
    rw [dNext_eq formHomotopyMap (show (ComplexShape.down ℤ).Rel i (i-1) by change i-1+1=i; omega),
      prevD_eq formHomotopyMap (show (ComplexShape.down ℤ).Rel (i+1) i from rfl)]
    by_cases hi : i=0 ∨ i = -1
    swap
    · exact IsZero.eq_of_src (lineObj_isZero (by omega) (by omega)) _ _
    rcases hi with rfl|rfl
    · exact homotopyZero _ zero_comp
    · exact homotopyOne _ zero_comp

theorem reducedForm (M0 M1 : Matrix (Fin 2) (Fin 2) ℂ) (h0 : M0 1 1=2) (h1 : M1 1 1 = -2) :
    pushPairing (formData ℂ) (leftMap ≫ phiMap) 0 (linePairing topColumn M0 0 0 0 0)-
      pushPairing (formData ℂ) (rightMap ≫ phiMap) 0 (linePairing topColumn M1 0 0 0 0)=
        linePairing zeroColumn halfForm 0 0 0 0 := by
  rw [pushPairing_comp,pushPairing_comp]
  unfold leftMap rightMap phiMap
  rw [push_lineMap,push_lineMap,push_lineMap,push_lineMap]
  have key : formPhiᴴ*(leftRowsᴴ*M0*leftRows)*formPhi-formPhiᴴ*(rightRowsᴴ*M1*rightRows)*formPhi=halfForm := by
    have l : leftRows*formPhi=!![0,0; -(1/2),0] := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [leftRows,formPhi,Matrix.mul_apply,Fin.sum_univ_three]
    have r : rightRows*formPhi=!![0,0; 0,-(1/2)] := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [rightRows,formPhi,Matrix.mul_apply,Fin.sum_univ_three]
    have e (F : Matrix (Fin 2) (Fin 3) ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
        formPhiᴴ*(Fᴴ*M*F)*formPhi=(F*formPhi)ᴴ*M*(F*formPhi) := by
      rw [conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [e,e,l,r]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [halfForm,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,h0,h1,map_ofNat]
  funext q
  obtain ⟨⟨i,j⟩,hq⟩ := q
  change linePair _ _ _ _ i j-linePair _ _ _ _ i j=linePair halfForm 0 0 0 i j
  change i+j=0 at hq
  by_cases hi : i=0
  swap
  · by_cases hi1 : i = -1
    · obtain rfl : j=1 := by omega
      exact IsZero.eq_of_tgt (lineObj_isZero (by omega) (by omega)) _ _
    · exact IsZero.eq_of_src (dual_lineObj_isZero hi hi1) _ _
  obtain rfl : j=0 := by omega
  subst i
  change dkh _-dkh _=dkh halfForm
  rw [← key]
  apply Karoubi.hom_ext
  rfl

variable {P : Karoubi (Mat_ (SingleObj ℂ))}

def gammaComponent (h : P=kar ℂ 2) (i : ℤ) :
    (lineChain (R:=ℂ) zeroColumn).X i ≅ (zeroDegreeChain P).X i :=
  if hi : i=0 then
    eqToIso (by subst i; exact h.symm)
  else
    IsZero.iso (show IsZero ((lineChain (R:=ℂ) zeroColumn).X i) by
      by_cases h1 : i = -1
      · subst i
        exact kar_isZero
      · exact lineObj_isZero hi h1) (zeroDegreeChain_isZero P hi)

def gamma (h : P=kar ℂ 2) : lineChain (R:=ℂ) zeroColumn ≅ zeroDegreeChain P :=
  HomologicalComplex.Hom.isoOfComponents (gammaComponent h) (fun i j hij => by
    have hj : j+1=i := hij
    by_cases h0 : j=0
    · have hi : (lineChain (R:=ℂ) zeroColumn).X i=kar ℂ 0 := by
        obtain rfl : i=1 := by omega
        rfl
      refine IsZero.eq_of_src ?_ _ _
      rw [hi]
      exact kar_isZero
    · exact IsZero.eq_of_tgt (zeroDegreeChain_isZero P h0) _ _)

theorem gamma_push (h : P=kar ℂ 2) (β : projectiveDualObj (formData ℂ) P ⟶ P)
    (hβ : HEq β (dkh halfForm : projectiveDualObj (formData ℂ) (kar ℂ 2) ⟶ kar ℂ 2)) :
    pushPairing (formData ℂ) (gamma h).hom 0 (linePairing zeroColumn halfForm 0 0 0 0)=
      degreeZeroPairing (formData ℂ) P β := by
  subst P
  obtain rfl := eq_of_heq hβ
  funext q
  obtain ⟨⟨i,j⟩,hq⟩ := q
  change i+j=0 at hq
  by_cases hi : i=0
  swap
  · refine IsZero.eq_of_src ?_ _ _
    have h0 := zeroDegreeDual_isZero (formData ℂ) (kar ℂ 2) (show -i ≠ 0 by omega)
    change IsZero (projectiveDualObj (formData ℂ) ((zeroDegreeChain (kar ℂ 2)).X (0 - -i))) at h0
    rwa [show (0:ℤ) - -i=i by omega] at h0
  obtain rfl : j=0 := by omega
  subst i
  change (formData ℂ).projectiveAdjoint (𝟙 (kar ℂ 2)) ≫ dkh halfForm ≫ 𝟙 (kar ℂ 2)=
    𝟙 _ ≫ dkh halfForm ≫ 𝟙 _
  rw [projectiveAdjoint_id]

end Form

section Triangle

def faceObj (i : Fin 3) : Over (⟨2⟩ : SemiSimplexCategory) := Over.mk (semiSimplexFace i)

def apexObj : Over (⟨2⟩ : SemiSimplexCategory) :=
  Over.mk (semiSimplexFace (0 : Fin 2) ≫ semiSimplexFace (0 : Fin 3))

theorem face_apply {n : ℕ} (i : Fin (n+2)) (y : Fin (n+1)) :
    SemiSimplexCategory.homEquiv (semiSimplexFace i) y=i.succAbove y := by
  have h : SemiSimplexCategory.homEquiv (semiSimplexFace i)=Fin.succAboveOrderEmb i :=
    Equiv.apply_symm_apply _ _
  rw [h]
  rfl

theorem face_avoid {E : Over (⟨2⟩ : SemiSimplexCategory)} {i : Fin 3} (a : E ⟶ faceObj i)
    (x : Fin (E.left.len+1)) : SemiSimplexCategory.homEquiv E.hom x ≠ i := by
  have h := congrArg (fun t => SemiSimplexCategory.homEquiv t x) (Over.w a)
  change SemiSimplexCategory.homEquiv (a.left ≫ semiSimplexFace i) x=SemiSimplexCategory.homEquiv E.hom x at h
  erw [SemiSimplexCategory.homEquiv_comp] at h
  rw [← h]
  change SemiSimplexCategory.homEquiv (semiSimplexFace i) (SemiSimplexCategory.homEquiv a.left x) ≠ i
  exact fun h => Fin.succAbove_ne i _ ((face_apply i _).symm.trans h)

theorem face_exists (E : Over (⟨2⟩ : SemiSimplexCategory)) (hE : E.left.len < 2) :
    ∃ i : Fin 3, Nonempty (E ⟶ faceObj i) := by
  let e := SemiSimplexCategory.homEquiv E.hom
  obtain ⟨i,hi0,hi1⟩ := Fin.exists_ne_and_ne_of_two_lt (e 0) (e (Fin.last _)) (by decide : 2 < 3)
  have hx (x : Fin (E.left.len+1)) : e x ≠ i := by
    have h : x=0 ∨ x=Fin.last _ := by
      rcases x with ⟨v,hv⟩
      by_cases h0 : v=0
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext (show v=E.left.len by omega))
    rcases h with rfl|rfl
    · exact hi0.symm
    · exact hi1.symm
  choose y hy using fun x => Fin.exists_succAbove_eq (hx x)
  have mono : StrictMono y := by
    intro a b hab
    have h := e.strictMono hab
    rw [← hy a,← hy b] at h
    exact (Fin.succAbove_lt_succAbove_iff).mp h
  let b : E.left ⟶ (⟨1⟩ : SemiSimplexCategory) :=
    SemiSimplexCategory.homEquiv.symm (OrderEmbedding.ofStrictMono y mono)
  refine ⟨i,⟨Over.homMk b ?_⟩⟩
  change b ≫ semiSimplexFace i=E.hom
  apply SemiSimplexCategory.hom_ext
  rw [SemiSimplexCategory.homEquiv_comp]
  apply DFunLike.ext
  intro x
  simp only [b,semiSimplexFace,Equiv.apply_symm_apply]
  exact hy x

theorem face_unique_of_edge {E : Over (⟨2⟩ : SemiSimplexCategory)} (hE : E.left.len=1) {i j : Fin 3}
    (a : E ⟶ faceObj i) (b : E ⟶ faceObj j) : i=j := by
  by_contra hij
  obtain ⟨⟨m⟩,r,h⟩ := E
  change m=1 at hE
  subst m
  have ha : SemiSimplexCategory.homEquiv a.left =
      SemiSimplexCategory.homEquiv (𝟙 (⟨1⟩ : SemiSimplexCategory)) := by
    rw [SemiSimplexCategory.homEquiv_id]
    apply DFunLike.ext
    intro x
    exact (SemiSimplexCategory.homEquiv a.left).strictMono.apply_eq
  have ha' : a.left=𝟙 (⟨1⟩ : SemiSimplexCategory) := SemiSimplexCategory.homEquiv.injective ha
  have hw : a.left ≫ semiSimplexFace i=h := Over.w a
  rw [ha'] at hw
  replace hw : semiSimplexFace i=h := (Category.id_comp (semiSimplexFace i)).symm.trans hw
  obtain ⟨y,hy⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
  refine face_avoid b y ?_
  change SemiSimplexCategory.homEquiv h y=j
  rw [← hw]
  exact (face_apply i y).trans hy

theorem apex_of_point {E : Over (⟨2⟩ : SemiSimplexCategory)} (hE : E.left.len=0)
    (x : Fin (E.left.len+1)) (hx : SemiSimplexCategory.homEquiv E.hom x=2) : E=apexObj := by
  obtain ⟨⟨m⟩,⟨⟨⟩⟩,h⟩ := E
  change m=0 at hE
  subst m
  change Over.mk (h : (⟨0⟩ : SemiSimplexCategory) ⟶ ⟨2⟩)=apexObj
  refine congrArg (fun f : (⟨0⟩ : SemiSimplexCategory) ⟶ ⟨2⟩ => Over.mk f) ?_
  apply SemiSimplexCategory.hom_ext
  apply DFunLike.ext
  intro y
  have hy : y=x := (Fin.fin_one_eq_zero y).trans (Fin.fin_one_eq_zero x).symm
  subst y
  refine hx.trans ?_
  rw [SemiSimplexCategory.homEquiv_comp]
  unfold semiSimplexFace
  obtain rfl : x=0 := Fin.fin_one_eq_zero x
  change (2 : Fin 3)=(SemiSimplexCategory.homEquiv (SemiSimplexCategory.homEquiv.symm
    (Fin.succAboveOrderEmb (0 : Fin 3))))
      ((SemiSimplexCategory.homEquiv (SemiSimplexCategory.homEquiv.symm
        (Fin.succAboveOrderEmb (0 : Fin 2)))) 0)
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rfl

variable {C : Type*} [Category C] [Preadditive C] {e : AdditiveAdjoint C} {k : ℤ}
    (A : e.ProjectiveAdData k (⟨2⟩ : SemiSimplexCategory))
    {Y : ProjectiveChain (C:=C)} (leg : ∀ i : Fin 3, A.chain.obj (faceObj i) ⟶ Y)
    (z : ∀ E : Over (⟨2⟩ : SemiSimplexCategory), E.left.len=0 →
      (∀ x, SemiSimplexCategory.homEquiv E.hom x ≠ 2) → IsZero (A.chain.obj E))
    (compat : ∀ (a : apexObj ⟶ faceObj 0) (b : apexObj ⟶ faceObj 1),
      A.chain.map a ≫ leg 0=A.chain.map b ≫ leg 1)

include z compat in
theorem leg_compat (E : Over (⟨2⟩ : SemiSimplexCategory)) (hE : E.left.len < 2) (i j : Fin 3)
    (a : E ⟶ faceObj i) (b : E ⟶ faceObj j) : A.chain.map a ≫ leg i=A.chain.map b ≫ leg j := by
  by_cases hij : i=j
  · subst j
    rw [semiOver_hom_eq a b]
  have h0 : E.left.len=0 := by
    by_contra h
    exact hij (face_unique_of_edge (by omega) a b)
  by_cases hp : ∃ x, SemiSimplexCategory.homEquiv E.hom x=2
  swap
  · exact IsZero.eq_of_src (z E h0 (fun x hx => hp ⟨x,hx⟩)) _ _
  obtain ⟨x,hx⟩ := hp
  have hi : i ≠ 2 := fun h => face_avoid a x (hx.trans h.symm)
  have hj : j ≠ 2 := fun h => face_avoid b x (hx.trans h.symm)
  obtain rfl := apex_of_point h0 x hx
  have h : (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) := by omega
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact compat a b
  · exact (compat b a).symm

def legIndex (E : (properSimplexFaces (⟨2⟩ : SemiSimplexCategory)).FullSubcategory) : Fin 3 :=
  (face_exists E.obj E.property).choose

def legHom (E : (properSimplexFaces (⟨2⟩ : SemiSimplexCategory)).FullSubcategory) :
    E.obj ⟶ faceObj (legIndex E) :=
  Classical.choice (face_exists E.obj E.property).choose_spec

def triangleCocone : Cocone (projectiveAdBoundaryDiagram e A) where
  pt := Y
  ι :=
    { app := fun E => A.chain.map (legHom E) ≫ leg (legIndex E)
      naturality := fun E F f => by
        change A.chain.map f.hom ≫ A.chain.map (legHom F) ≫ leg (legIndex F)=
          (A.chain.map (legHom E) ≫ leg (legIndex E)) ≫ 𝟙 Y
        rw [Category.comp_id,← Category.assoc,← Functor.map_comp]
        exact leg_compat A leg z compat E.obj E.property _ _ _ _ }

theorem triangleCocone_app (E : (properSimplexFaces (⟨2⟩ : SemiSimplexCategory)).FullSubcategory)
    (i : Fin 3) (a : E.obj ⟶ faceObj i) :
    (triangleCocone A leg z compat).ι.app E=A.chain.map a ≫ leg i :=
  leg_compat A leg z compat E.obj E.property _ _ _ _

def faceProper (i : Fin 3) : (properSimplexFaces (⟨2⟩ : SemiSimplexCategory)).FullSubcategory :=
  ⟨faceObj i,show 1 < 2 by decide⟩

theorem triangleCocone_face (i : Fin 3) :
    (triangleCocone A leg z compat).ι.app (faceProper i)=leg i := by
  refine (triangleCocone_app A leg z compat (faceProper i) i (𝟙 _)).trans ?_
  change A.chain.map (𝟙 (faceObj i)) ≫ leg i=leg i
  rw [A.chain.map_id]
  exact Category.id_comp _

end Triangle

section Transport

variable {C : Type*} [Category C]

theorem transport_inclusion {V F L LV T : C} (a : V ⟶ F) (h : F=L) (hV : V=LV) (j : LV ⟶ L)
    (m : a ≫ eqToHom h=eqToHom hV ≫ j) (s : F ⟶ T) (t : V ⟶ T) (n : a ≫ s=t) :
    j ≫ eqToHom h.symm ≫ s=eqToHom hV.symm ≫ t := by
  subst L LV
  rw [eqToHom_refl,eqToHom_refl,Category.comp_id,Category.id_comp] at m
  subst j
  rw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.id_comp]
  exact n

theorem transport_fac {F L Y T : C} (h : F=L) (r : L ⟶ Y) (m : Y ⟶ T) (s : F ⟶ T)
    (e : r ≫ m=eqToHom h.symm ≫ s) : (eqToHom h ≫ r) ≫ m=s := by
  subst L
  rw [eqToHom_refl,Category.id_comp] at e ⊢
  exact e

theorem transport_unfac {F L Y T : C} (h : F=L) (r : L ⟶ Y) (m : Y ⟶ T) (s : F ⟶ T)
    (e : (eqToHom h ≫ r) ≫ m=s) : r ≫ m=eqToHom h.symm ≫ s := by
  subst L
  rw [eqToHom_refl,Category.id_comp] at e ⊢
  exact e

theorem push_two {C : Type*} [Category C] [Preadditive C] {e : AdditiveAdjoint C} {n : ℤ}
    {X0 X1 X2 : ProjectiveChain (C:=C)} (a : X0 ⟶ X1) (b : X1 ⟶ X2)
    (p : QuasiSymmetricStructure e X0 n) (q : QuasiSymmetricStructure e X1 n)
    (h : quasiSymmetricPush e a n p=q) :
    quasiSymmetricPush e (a ≫ b) n p=quasiSymmetricPush e b n q := by
  subst q
  exact quasiSymmetricPush_comp e a b n p

theorem push_path {C : Type*} [Category C] [Preadditive C] {e : AdditiveAdjoint C} {n : ℤ}
    {X0 X1 X2 X3 X4 : ProjectiveChain (C:=C)} (a : X0 ⟶ X1) (b : X1 ⟶ X2)
    (c : X2 ⟶ X3) (f : X3 ⟶ X4) (p : QuasiSymmetricStructure e X0 n)
    (q : QuasiSymmetricStructure e X1 n) (h : quasiSymmetricPush e a n p=q) :
    quasiSymmetricPush e (a ≫ b ≫ c ≫ f) n p=quasiSymmetricPush e f n
      (quasiSymmetricPush e c n (quasiSymmetricPush e b n q)) :=
  (push_two a _ p q h).trans ((push_two b _ q _ rfl).trans (push_two c f _ _ rfl))

end Transport

section Final

def halfData : HermitianFormData ℂ (Fin 2) := complexDiagonalForm (fun _ => (2:ℝ))

theorem halfData_projection : halfData.projection=1 := by
  change diagonal (fun _ : Fin 2 => if ((2:ℝ):ℂ)=0 then (0:ℂ) else 1)=1
  rw [ite_eq_right (by norm_num : ((2:ℝ):ℂ) ≠ 0)]
  exact diagonal_one

theorem halfData_inverse : halfData.inverse=halfForm := by
  change diagonal (fun _ : Fin 2 => ((2:ℝ):ℂ)⁻¹)=halfForm
  ext i j
  fin_cases i <;> fin_cases j <;> simp [halfForm]

theorem halfData_matrix : matrixAsMorphism halfData.inverse =
    (mat halfForm : mobj ℂ 2 ⟶ mobj ℂ 2) := by
  rw [halfData_inverse]
  funext i j
  change halfForm j i=halfForm i j
  fin_cases i <;> fin_cases j <;> simp [halfForm]

theorem halfData_object : hermitianProjective halfData=kar ℂ 2 := by
  have h : (hermitianProjective halfData).p=𝟙 (mobj ℂ 2) := by
    change matrixAsMorphism halfData.projection=𝟙 (mobj ℂ 2)
    rw [halfData_projection,← mat_one]
    have h (i j : Fin 2) : (1 : Matrix (Fin 2) (Fin 2) ℂ) j i=(1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
      fin_cases i <;> fin_cases j <;> simp
    funext i j
    exact h i j
  refine Karoubi.ext rfl ?_
  exact (congrArg (· ≫ _) h).trans ((Category.id_comp _).trans (Category.comp_id _).symm)

theorem halfData_pairing : HEq (hermitianDegreeZeroIso halfData).hom
    (dkh halfForm : projectiveDualObj (formData ℂ) (kar ℂ 2) ⟶ kar ℂ 2) := by
  have h (P : Karoubi (Mat_ (SingleObj ℂ))) (hP : P=kar ℂ 2)
      (β : projectiveDualObj (formData ℂ) P ⟶ P)
      (hβ : HEq β.f (mat halfForm : mobj ℂ 2 ⟶ mobj ℂ 2)) :
      HEq β (dkh halfForm : projectiveDualObj (formData ℂ) (kar ℂ 2) ⟶ kar ℂ 2) := by
    subst P
    exact heq_of_eq (Karoubi.hom_ext _ _ (eq_of_heq hβ))
  exact h _ halfData_object _ (heq_of_eq halfData_matrix)

theorem halfData_class :
    integerScalarProjectiveLZeroEquiv
      (symmetricLClass (formData ℂ) (hermitianPoincareComplex halfData))=2 := by
  have h : wittSymmetricLEquiv ℂ (Witt.ofData halfData)=
      symmetricLClass (formData ℂ) (hermitianPoincareComplex halfData) := by
    change wittToSymmetricL (Witt.of halfData.toFin)=_
    rw [wittToSymmetricL_of]
    exact (symmetricLClass_equivalent _ _ _
      (hermitianPoincareComplex_isometry (halfData.reindexIsometry (Fintype.equivFin (Fin 2))))).symm
  rw [← h]
  change complexWittEquivInt ((wittSymmetricLEquiv ℂ).symm (wittSymmetricLEquiv ℂ (Witt.ofData halfData)))=2
  rw [AddEquiv.symm_apply_apply]
  change complexWittSignature (Witt.ofData halfData)=2
  rw [complexWittSignature_ofData]
  unfold halfData
  rw [complexFormSignature_diagonal]
  have p : Fintype.card {i : Fin 2 // (0:ℝ) < (fun _ => (2:ℝ)) i}=2 :=
     (Fintype.card_congr (Equiv.subtypeUnivEquiv (fun _ => by norm_num))).trans (Fintype.card_fin 2)
  have n : Fintype.card {i : Fin 2 // (fun _ => (2:ℝ)) i < (0:ℝ)}=0 :=
    Fintype.card_eq_zero_iff.mpr ⟨fun x => absurd x.property (by norm_num)⟩
  rw [p,n]
  rfl

open scoped Simplicial in
theorem triangle_false (A : (formData ℂ).ProjectiveAdData 1 ⦋2⦌ₛ)
    (top : projectiveAdTopPoincare (formData ℂ) A)
    (bounded : boundedProjectiveChain (A.chain.obj (projectiveAdTop ⦋2⦌ₛ)))
    (z : ∀ E : Over ⦋2⦌ₛ, E.left.len=0 →
      (∀ x, SemiSimplexCategory.homEquiv E.hom x ≠ 2) → IsZero (A.chain.obj E))
    (M0 M1 : Matrix (Fin 2) (Fin 2) ℂ) (hM0 : M0 1 1=2) (hM1 : M1 1 1 = -2)
    (h0 : A.chain.obj (faceObj 0)=lineChain topColumn)
    (h1 : A.chain.obj (faceObj 1)=lineChain topColumn)
    (hV : A.chain.obj apexObj=lineChain baseColumn)
    (m0 : ∀ a : apexObj ⟶ faceObj 0, A.chain.map a ≫ eqToHom h0=eqToHom hV ≫ inclusionMap)
    (m1 : ∀ a : apexObj ⟶ faceObj 1, A.chain.map a ≫ eqToHom h1=eqToHom hV ≫ inclusionMap)
    (p0 : quasiSymmetricPush (formData ℂ) (eqToHom h0) 0 (A.pairing (faceObj 0))=
      (linePairing topColumn M0 0 0 0 0,fun _ => 0))
    (p1 : quasiSymmetricPush (formData ℂ) (eqToHom h1) 0 (A.pairing (faceObj 1))=
      (linePairing topColumn M1 0 0 0 0,fun _ => 0))
    (B : SymmetricPoincareComplex (formData ℂ) 0)
    (hB : A.chain.obj (faceObj 2)=B.chain)
    (pB : HEq (A.pairing (faceObj 2)) (quasiOfSymmetric (formData ℂ) B.structureData))
    (torsion : integerScalarProjectiveLZeroEquiv (symmetricLClass (formData ℂ) B)=0) : False := by
  obtain ⟨c,hc,hcB,_,p,hBoundary,_,hND⟩ := top
  have compat (a : apexObj ⟶ faceObj 0) (b : apexObj ⟶ faceObj 1) :
      A.chain.map a ≫ (eqToHom h0 ≫ leftMap ≫ binaryChainInl (lineChain sumColumn) B.chain)=
        A.chain.map b ≫ (eqToHom h1 ≫ rightMap ≫ binaryChainInl (lineChain sumColumn) B.chain) := by
    have hl : inclusionMap ≫ leftMap=inclusionMap ≫ rightMap := by
      apply HomologicalComplex.Hom.ext
      funext i
      by_cases hi : i=0 ∨ i = -1
      swap
      · exact IsZero.eq_of_src (lineObj_isZero (by omega) (by omega)) _ _
      rcases hi with rfl|rfl
      · change kh inclusionRow ≫ kh leftRows=kh inclusionRow ≫ kh rightRows
        have h : inclusionRow*leftRows=inclusionRow*rightRows := by
          ext x y
          fin_cases x
          fin_cases y <;> simp [inclusionRow,leftRows,rightRows,Matrix.mul_apply,Fin.sum_univ_two]
        rw [kh_comp,kh_comp,h]
      · rfl
    rw [← Category.assoc,← Category.assoc (A.chain.map b),m0,m1,Category.assoc,Category.assoc,
      ← Category.assoc inclusionMap,← Category.assoc inclusionMap,hl]
  let leg (i : Fin 3) : A.chain.obj (faceObj i) ⟶ binaryChain (lineChain sumColumn) B.chain :=
    match i with
    | 0 => eqToHom h0 ≫ leftMap ≫ binaryChainInl _ _
    | 1 => eqToHom h1 ≫ rightMap ≫ binaryChainInl _ _
    | 2 => eqToHom hB ≫ binaryChainInr _ _
  let K := triangleCocone A leg z compat
  have face (i : Fin 3) : K.ι.app (faceProper i)=leg i := triangleCocone_face A leg z compat i
  have vertex (a : apexObj ⟶ faceObj 0) (s : Cocone (projectiveAdBoundaryDiagram (formData ℂ) A))
      (V : (properSimplexFaces ⦋2⦌ₛ).FullSubcategory) (hv : V.obj=apexObj)
      (b : V ⟶ faceProper 0) : A.chain.map b.hom ≫ s.ι.app (faceProper 0)=s.ι.app V :=
    (s.ι.naturality b).trans (Category.comp_id _)
  let V : (properSimplexFaces ⦋2⦌ₛ).FullSubcategory := ⟨apexObj,show 0 < 2 by decide⟩
  let a0 : apexObj ⟶ faceObj 0 := Over.homMk (semiSimplexFace (0 : Fin 2)) rfl
  have square : semiSimplexFace (0 : Fin 2) ≫ semiSimplexFace (1 : Fin 3)=
      semiSimplexFace (0 : Fin 2) ≫ semiSimplexFace (0 : Fin 3) := by
    apply SemiSimplexCategory.hom_ext
    rw [SemiSimplexCategory.homEquiv_comp,SemiSimplexCategory.homEquiv_comp]
    apply DFunLike.ext
    intro x
    change SemiSimplexCategory.homEquiv (semiSimplexFace (1 : Fin 3))
        (SemiSimplexCategory.homEquiv (semiSimplexFace (0 : Fin 2)) x)=
      SemiSimplexCategory.homEquiv (semiSimplexFace (0 : Fin 3))
        (SemiSimplexCategory.homEquiv (semiSimplexFace (0 : Fin 2)) x)
    rw [face_apply,face_apply,face_apply]
    obtain rfl : x=0 := Fin.fin_one_eq_zero x
    rfl
  let a1 : apexObj ⟶ faceObj 1 := Over.homMk (semiSimplexFace (0 : Fin 2)) square
  let b0 : V ⟶ faceProper 0 := ObjectProperty.homMk a0
  let b1 : V ⟶ faceProper 1 := ObjectProperty.homMk a1
  have hK : IsColimit K := by
    have mk (s : Cocone (projectiveAdBoundaryDiagram (formData ℂ) A)) :
        ∃ m : binaryChain (lineChain sumColumn) B.chain ⟶ s.pt,
          (∀ i, leg i ≫ m=s.ι.app (faceProper i)) ∧
          ∀ m' : binaryChain (lineChain sumColumn) B.chain ⟶ s.pt,
            (∀ i, leg i ≫ m'=s.ι.app (faceProper i)) → m'=m := by
      have n0 : A.chain.map a0 ≫ s.ι.app (faceProper 0)=s.ι.app V :=
        (s.ι.naturality b0).trans (Category.comp_id _)
      have n1 : A.chain.map a1 ≫ s.ι.app (faceProper 1)=s.ι.app V :=
        (s.ι.naturality b1).trans (Category.comp_id _)
      let t0 : lineChain topColumn ⟶ s.pt := eqToHom h0.symm ≫ s.ι.app (faceProper 0)
      let t1 : lineChain topColumn ⟶ s.pt := eqToHom h1.symm ≫ s.ι.app (faceProper 1)
      let tb : lineChain baseColumn ⟶ s.pt := eqToHom hV.symm ≫ s.ι.app V
      have c0 : inclusionMap ≫ t0=tb := transport_inclusion _ h0 hV _ (m0 a0) _ _ n0
      have c1 : inclusionMap ≫ t1=tb := transport_inclusion _ h1 hV _ (m1 a1) _ _ n1
      let tB : B.chain ⟶ s.pt := eqToHom hB.symm ≫ s.ι.app (faceProper 2)
      refine ⟨binaryChainDesc (sumDesc t0 t1 tb c0 c1) tB,fun i => ?_,fun m' hm => ?_⟩
      · fin_cases i
        · refine transport_fac h0 _ _ _ ?_
          rw [Category.assoc,binaryChainInl_desc,leftMap_sumDesc]
          rfl
        · refine transport_fac h1 _ _ _ ?_
          rw [Category.assoc,binaryChainInl_desc,rightMap_sumDesc]
          rfl
        · refine transport_fac hB _ _ _ ?_
          exact binaryChainInr_desc _ _
      · have e0 : leftMap ≫ binaryChainInl _ _ ≫ m'=t0 :=
          (Category.assoc _ _ _).symm.trans (transport_unfac h0 _ _ _ (hm 0))
        have e1 : rightMap ≫ binaryChainInl _ _ ≫ m'=t1 :=
          (Category.assoc _ _ _).symm.trans (transport_unfac h1 _ _ _ (hm 1))
        have eB : binaryChainInr _ _ ≫ m'=tB := transport_unfac hB _ _ _ (hm 2)
        have es := sumDesc_unique t0 t1 tb c0 c1 _ e0 e1
        calc m'=(binaryChainFst _ _ ≫ binaryChainInl _ _+binaryChainSnd _ _ ≫ binaryChainInr _ _) ≫ m' := by
              rw [binaryChain_total,Category.id_comp]
          _=binaryChainDesc (sumDesc t0 t1 tb c0 c1) tB := by
              rw [add_comp,Category.assoc,Category.assoc,es,eB]
              rfl
    have every (s : Cocone (projectiveAdBoundaryDiagram (formData ℂ) A))
        (m : binaryChain (lineChain sumColumn) B.chain ⟶ s.pt)
        (hm : ∀ i, leg i ≫ m=s.ι.app (faceProper i))
        (E : (properSimplexFaces ⦋2⦌ₛ).FullSubcategory) : K.ι.app E ≫ m=s.ι.app E := by
      let b : E ⟶ faceProper (legIndex E) := ObjectProperty.homMk (legHom E)
      have hn := (s.ι.naturality b).trans (Category.comp_id _)
      change (A.chain.map (legHom E) ≫ leg (legIndex E)) ≫ m=s.ι.app E
      rw [Category.assoc,hm]
      exact hn
    refine IsColimit.mk (fun s => (mk s).choose) (fun s E => ?_) (fun s m hm => ?_)
    · exact every s _ (mk s).choose_spec.1 E
    · refine (mk s).choose_spec.2 m (fun i => ?_)
      rw [← face i]
      exact hm (faceProper i)
  let u := hK.coconePointUniqueUpToIso hc
  let G := hermitianPoincareComplex halfData
  let g : lineChain zeroColumn ≅ G.chain := gamma (P:=hermitianProjective halfData) halfData_object
  let fwd : binaryChain (lineChain sumColumn) B.chain ⟶ binaryChain G.chain B.chain :=
    binaryChainDesc ((phiMap ≫ g.hom) ≫ binaryChainInl G.chain B.chain) (binaryChainInr G.chain B.chain)
  let bwd : binaryChain G.chain B.chain ⟶ binaryChain (lineChain sumColumn) B.chain :=
    binaryChainDesc ((g.inv ≫ psiMap) ≫ binaryChainInl (lineChain sumColumn) B.chain)
      (binaryChainInr (lineChain sumColumn) B.chain)
  have fb : fwd ≫ bwd=binaryChainFst _ _ ≫ (phiMap ≫ psiMap) ≫ binaryChainInl _ _+
      binaryChainSnd _ _ ≫ binaryChainInr _ _ := by
    change (binaryChainFst _ _ ≫ (phiMap ≫ g.hom) ≫ binaryChainInl _ _+
      binaryChainSnd _ _ ≫ binaryChainInr _ _) ≫ bwd=_
    rw [add_comp,Category.assoc,Category.assoc,Category.assoc,Category.assoc]
    unfold bwd
    rw [binaryChainInl_desc,binaryChainInr_desc]
    simp only [Category.assoc,Iso.hom_inv_id_assoc]
  have bf : bwd ≫ fwd=𝟙 _ := by
    change (binaryChainFst _ _ ≫ (g.inv ≫ psiMap) ≫ binaryChainInl _ _+
      binaryChainSnd _ _ ≫ binaryChainInr _ _) ≫ fwd=_
    rw [add_comp,Category.assoc,Category.assoc,Category.assoc,Category.assoc]
    unfold fwd
    rw [binaryChainInl_desc,binaryChainInr_desc]
    simp only [Category.assoc,reassoc_of% psi_phi,Iso.inv_hom_id_assoc]
    exact binaryChain_total _ _
  let Φ : HomotopyEquiv (binaryChain (lineChain sumColumn) B.chain) (binaryChain G.chain B.chain) :=
    { hom := fwd
      inv := bwd
      homotopyHomInvId := (Homotopy.ofEq fb).trans
        ((((formHomotopy.compRight (binaryChainInl _ _)).compLeft (binaryChainFst _ _)).add
          (Homotopy.refl (binaryChainSnd _ _ ≫ binaryChainInr _ _))).trans
            (Homotopy.ofEq (by rw [Category.id_comp]; exact binaryChain_total _ _)))
      homotopyInvHomId := Homotopy.ofEq bf }
  let e : HomotopyEquiv c.pt (binaryChain G.chain B.chain) := (HomotopyEquiv.ofIso u.symm).trans Φ
  let κ (i : Fin 3) : A.chain.obj (faceObj i) ⟶ c.pt := c.ι.app (faceProper i)
  have legs (i : Fin 3) : κ i ≫ e.hom=leg i ≫ fwd := by
    have h : κ i ≫ u.inv=leg i :=
      (hK.comp_coconePointUniqueUpToIso_inv hc (faceProper i)).trans (face i)
    exact (Category.assoc _ _ _).symm.trans (congrArg (fun f => f ≫ fwd) h)
  have term (i : Fin 3) : quasiSymmetricPush (formData ℂ) e.hom 0
      (quasiSymmetricPush (formData ℂ) (κ i) 0 (A.pairing (faceObj i)))=
        quasiSymmetricPush (formData ℂ) (leg i ≫ fwd) 0 (A.pairing (faceObj i)) := by
    refine (quasiSymmetricPush_comp (formData ℂ) _ _ 0 _).symm.trans ?_
    exact congrArg (fun f => quasiSymmetricPush (formData ℂ) f 0 (A.pairing (faceObj i))) (legs i)
  have l0 : leg 0 ≫ fwd=eqToHom h0 ≫ (leftMap ≫ phiMap) ≫ g.hom ≫ binaryChainInl _ _ := by
    change (eqToHom h0 ≫ leftMap ≫ binaryChainInl _ _) ≫ fwd=_
    unfold fwd
    simp only [Category.assoc,binaryChainInl_desc]
  have l1 : leg 1 ≫ fwd=eqToHom h1 ≫ (rightMap ≫ phiMap) ≫ g.hom ≫ binaryChainInl _ _ := by
    change (eqToHom h1 ≫ rightMap ≫ binaryChainInl _ _) ≫ fwd=_
    unfold fwd
    simp only [Category.assoc,binaryChainInl_desc]
  have l2 : leg 2 ≫ fwd=eqToHom hB ≫ binaryChainInr _ _ := by
    change (eqToHom hB ≫ binaryChainInr _ _) ≫ fwd=_
    unfold fwd
    rw [Category.assoc,binaryChainInr_desc]
  have mid : quasiSymmetricPush (formData ℂ) (leftMap ≫ phiMap) 0
        (linePairing topColumn M0 0 0 0 0,fun _ => 0)-
      quasiSymmetricPush (formData ℂ) (rightMap ≫ phiMap) 0 (linePairing topColumn M1 0 0 0 0,fun _ => 0)=
        (linePairing zeroColumn halfForm 0 0 0 0,fun _ => 0) := by
    refine Prod.ext (reducedForm M0 M1 hM0 hM1) (funext fun s => ?_)
    change pushPairing (formData ℂ) (leftMap ≫ phiMap) _ 0-pushPairing (formData ℂ) (rightMap ≫ phiMap) _ 0=0
    rw [map_zero,map_zero,sub_zero]
  have form : quasiSymmetricPush (formData ℂ) g.hom 0 (linePairing zeroColumn halfForm 0 0 0 0,fun _ => 0)=
      quasiOfSymmetric (formData ℂ) G.structureData := by
    refine Prod.ext (gamma_push (P:=hermitianProjective halfData) halfData_object _ halfData_pairing)
      (funext fun s => ?_)
    change pushPairing (formData ℂ) g.hom _ 0=0
    exact map_zero _
  have faceB : quasiSymmetricPush (formData ℂ) (eqToHom hB) 0 (A.pairing (faceObj 2))=
      quasiOfSymmetric (formData ℂ) B.structureData := by
    have h (X Y : ProjectiveChain (C:=Mat_ (SingleObj ℂ))) (hXY : X=Y)
        (a : QuasiSymmetricStructure (formData ℂ) X 0) (b : QuasiSymmetricStructure (formData ℂ) Y 0)
        (hab : HEq a b) : quasiSymmetricPush (formData ℂ) (eqToHom hXY) 0 a=b := by
      subst Y
      obtain rfl := eq_of_heq hab
      rw [eqToHom_refl]
      exact quasiSymmetricPush_id (formData ℂ) X 0 a
    exact h _ _ hB _ _ pB
  have total : pushSymmetricStructure (formData ℂ) e.hom p.boundaryStructure=
      orthogonalSymmetricStructure (formData ℂ) G.structureData B.structureData := by
    apply quasiOfSymmetric_injective (formData ℂ)
    have sum : quasiOfSymmetric (formData ℂ) p.boundaryStructure=
        quasiSymmetricPush (formData ℂ) (κ 0) 0 (A.pairing (faceObj 0))-
        quasiSymmetricPush (formData ℂ) (κ 1) 0 (A.pairing (faceObj 1))+
        quasiSymmetricPush (formData ℂ) (κ 2) 0 (A.pairing (faceObj 2)) := by
      refine hBoundary.trans ?_
      unfold projectiveAdBoundaryPairing
      rw [dite_eq_left (show 0 < ⦋2⦌ₛ.len by decide)]
      change (∑ i : Fin 3, orientationSign (i.val : ℤ) •
        quasiSymmetricPush (formData ℂ) (κ i) 0 (A.pairing (faceObj i)))=_
      rw [Fin.sum_univ_three]
      have s0 : orientationSign ((0 : Fin 3).val : ℤ)=1 := by decide
      have s1 : orientationSign ((1 : Fin 3).val : ℤ)= -1 := by decide
      have s2 : orientationSign ((2 : Fin 3).val : ℤ)=1 := by decide
      rw [s0,s1,s2,one_smul,neg_one_zsmul,one_smul,← sub_eq_add_neg]
    change quasiSymmetricPush (formData ℂ) e.hom 0 (quasiOfSymmetric (formData ℂ) p.boundaryStructure)=_
    rw [sum,map_add,map_sub,term,term,term,l0,l1,l2]
    have t0 : quasiSymmetricPush (formData ℂ) (eqToHom h0 ≫ (leftMap ≫ phiMap) ≫ g.hom ≫ binaryChainInl _ _) 0
        (A.pairing (faceObj 0))=quasiSymmetricPush (formData ℂ) (binaryChainInl G.chain B.chain) 0
          (quasiSymmetricPush (formData ℂ) g.hom 0 (quasiSymmetricPush (formData ℂ) (leftMap ≫ phiMap) 0
            (linePairing topColumn M0 0 0 0 0,fun _ => 0))) :=
      push_path _ _ _ _ _ _ p0
    have t1 : quasiSymmetricPush (formData ℂ) (eqToHom h1 ≫ (rightMap ≫ phiMap) ≫ g.hom ≫ binaryChainInl _ _) 0
        (A.pairing (faceObj 1))=quasiSymmetricPush (formData ℂ) (binaryChainInl G.chain B.chain) 0
          (quasiSymmetricPush (formData ℂ) g.hom 0 (quasiSymmetricPush (formData ℂ) (rightMap ≫ phiMap) 0
            (linePairing topColumn M1 0 0 0 0,fun _ => 0))) :=
      push_path _ _ _ _ _ _ p1
    have t2 : quasiSymmetricPush (formData ℂ) (eqToHom hB ≫ binaryChainInr G.chain B.chain) 0
        (A.pairing (faceObj 2))=quasiSymmetricPush (formData ℂ) (binaryChainInr G.chain B.chain) 0
          (quasiOfSymmetric (formData ℂ) B.structureData) :=
      push_two _ _ _ _ faceB
    rw [t0,t1,t2,← map_sub,← map_sub,mid,form]
    rfl
  let Q := relativePoincarePairOfNondegenerate (formData ℂ) p hcB bounded hND
  let S := orthogonalPoincareComplex (formData ℂ) G B
  have equivalent : (Q.boundary (formData ℂ)).equivalent (formData ℂ) S := by
    refine ⟨e,?_⟩
    change structureHomotopic (formData ℂ) (pushSymmetricStructure (formData ℂ) e.hom p.boundaryStructure)
      (orthogonalSymmetricStructure (formData ℂ) G.structureData B.structureData)
    rw [total]
    exact structureHomotopic_refl _ _
  have zero := symmetricLClass_boundary_zero (formData ℂ) Q
  have hsum : symmetricLClass (formData ℂ) G+symmetricLClass (formData ℂ) B=0 :=
    (orthogonalPoincareComplex_class (formData ℂ) G B).symm.trans
      ((symmetricLClass_equivalent (formData ℂ) _ _ equivalent).symm.trans zero)
  have h := congrArg integerScalarProjectiveLZeroEquiv hsum
  rw [map_add,map_zero,torsion,add_zero] at h
  exact two_ne_zero (halfData_class.symm.trans h)

end Final

end Novikov.ConePair
