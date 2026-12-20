module

public import Novikov.ProjectiveLSpectrum
public import Novikov.ProjectiveLPeriodicity

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

variable {C : Type*} [Category C] [Preadditive C] (d : AdditiveAdjoint C)

theorem orientationSign_add_two_mul (x y : ℤ) : orientationSign (x+2*y) = orientationSign x := by
  unfold orientationSign
  simp [Int.even_add]

theorem orientationSign_difference (x y : ℤ) : orientationSign (x-y) = orientationSign x*orientationSign y := by
  unfold orientationSign
  by_cases hx : Even x <;> by_cases hy : Even y <;> simp [Int.even_sub,hx,hy]

theorem pairingTranspose_finset_sum {P Q : Karoubi C} {κ : Type*} (s : Finset κ)
    (f : κ → (projectiveDualObj d P ⟶ Q)) :
    pairingTranspose d (∑ k ∈ s, f k) = ∑ k ∈ s, pairingTranspose d (f k) :=
  map_sum (AddMonoidHom.mk' (pairingTranspose d (P:=P) (Q:=Q)) (fun x y => by
    apply Karoubi.hom_ext
    exact map_add _ _ _)) f s

theorem pairingTranspose_zero_hom (P Q : Karoubi C) :
    pairingTranspose d (0 : projectiveDualObj d P ⟶ Q) = 0 := by
  apply Karoubi.hom_ext
  exact map_zero _

structure FormFrame (X T : ProjectiveChain (C:=C)) (ι : Type) [Fintype ι] where
  degree : ι → ℤ
  inclusion : ∀ i, evenShiftChain X (degree i) ⟶ T
  projection : ∀ i, T ⟶ evenShiftChain X (degree i)
  inclusion_projection : ∀ i, inclusion i ≫ projection i = 𝟙 _
  orthogonal : ∀ i j, i ≠ j → inclusion i ≫ projection j = 0
  total : ∑ i, projection i ≫ inclusion i = 𝟙 T

def FormFrame.incl {X T : ProjectiveChain (C:=C)} {ι : Type} [Fintype ι] (F : FormFrame X T ι)
    (i : ι) (m : ℤ) : X.X (m-F.degree i) ⟶ T.X m := (F.inclusion i).f m

theorem FormFrame.incl_d {X T : ProjectiveChain (C:=C)} {ι : Type} [Fintype ι] (F : FormFrame X T ι)
    (i : ι) (m m' : ℤ) : F.incl i m ≫ T.d m m' = X.d (m-F.degree i) (m'-F.degree i) ≫ F.incl i m' :=
  (F.inclusion i).comm m m'

variable {𝕜 : Type*} [Field 𝕜] [CategoryTheory.Linear 𝕜 (Karoubi C)] {X T : ProjectiveChain (C:=C)} {ι : Type} [Fintype ι]
  (F : FormFrame X T ι) (N : ℤ) (B : ι → ι → 𝕜)

def formCoefficient (i j : ι) (b : ℤ) : 𝕜 := B i j*(orientationSign (F.degree i*(b-F.degree j)) : 𝕜)

def formTerm (r r' : ℤ) (h : r'=r+N) (p : GradedPairing d X r) (q : GradingIndex r') (i j : ι) :
    projectiveDualObj d (T.X q.val.1) ⟶ T.X q.val.2 :=
  if e : F.degree i+F.degree j = N then
    formCoefficient F B i j q.val.2 • (projectiveAdjoint d (F.incl i q.val.1) ≫
      p ⟨(q.val.1-F.degree i,q.val.2-F.degree j),by have hq := q.property; dsimp; omega⟩ ≫
        F.incl j q.val.2)
  else 0

def formPairing (r r' : ℤ) (h : r'=r+N) : GradedPairing d X r →+ GradedPairing d T r' where
  toFun p q := ∑ i, ∑ j, formTerm d F N B r r' h p q i j
  map_zero' := by
    funext q
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    unfold formTerm
    split
    · rw [Pi.zero_apply,zero_comp,comp_zero,smul_zero]
    · rfl
  map_add' p p' := by
    funext q
    change (∑ i, ∑ j, formTerm d F N B r r' h (p+p') q i j) =
      (∑ i, ∑ j, formTerm d F N B r r' h p q i j) + ∑ i, ∑ j, formTerm d F N B r r' h p' q i j
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold formTerm
    split
    · rw [Pi.add_apply,add_comp,comp_add,smul_add]
    · rw [add_zero]

theorem formPairing_apply (r r' : ℤ) (h : r'=r+N) (p : GradedPairing d X r) (q : GradingIndex r') :
    formPairing d F N B r r' h p q = ∑ i, ∑ j, formTerm d F N B r r' h p q i j := rfl

theorem formPairing_congr (s s' r r' : ℤ) (h₁ : s'=s+N) (h₂ : r'=r+N) (hs : s=r)
    (φ : GradedPairing d X s) (ψ : GradedPairing d X r)
    (hv : ∀ t : GradingIndex r, φ ⟨t.val,by have _ht := t.property; omega⟩ = ψ t)
    (q : GradingIndex r') (q' : GradingIndex s') (hq : q'.val=q.val) :
    HEq (formPairing d F N B s s' h₁ φ q') (formPairing d F N B r r' h₂ ψ q) := by
  subst hs
  have h : s'=r' := by omega
  subst h
  have hφ : φ=ψ := funext hv
  subst hφ
  have hq' : q'=q := Subtype.ext hq
  subst hq'
  rfl

omit [CategoryTheory.Linear 𝕜 (Karoubi C)] in
theorem formCoefficient_succ (i j : ι) (b : ℤ) :
    formCoefficient F B i j (b+1) = formCoefficient F B i j b*(orientationSign (F.degree i) : 𝕜) := by
  unfold formCoefficient
  rw [show F.degree i*(b+1-F.degree j) = F.degree i*(b-F.degree j)+F.degree i by ring,orientationSign_add]
  push_cast
  ring

theorem formPairing_boundary (r r' : ℤ) (h : r'=r+N) (p : GradedPairing d X r) :
    pairingBoundary d T r' (formPairing d F N B r r' h p) =
      formPairing d F N B (r-1) (r'-1) (by omega) (pairingBoundary d X r p) := by
  funext q
  have hq := q.property
  change projectiveAdjoint d (T.d (q.val.1+1) q.val.1) ≫
      (∑ i, ∑ j, formTerm d F N B r r' h p ⟨(q.val.1+1,q.val.2),by dsimp; omega⟩ i j) +
    orientationSign q.val.1 •
      ((∑ i, ∑ j, formTerm d F N B r r' h p ⟨(q.val.1,q.val.2+1),by dsimp; omega⟩ i j) ≫
        T.d (q.val.2+1) q.val.2) =
    ∑ i, ∑ j, formTerm d F N B (r-1) (r'-1) (by omega) (pairingBoundary d X r p) q i j
  simp only [comp_sum,sum_comp,Finset.smul_sum]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : F.degree i+F.degree j = N
  swap
  · simp only [formTerm,dite_eq_right e,comp_zero,zero_comp,smul_zero,add_zero]
  simp only [formTerm,dite_eq_left e]
  let a := q.val.1
  let b := q.val.2
  let u := a-F.degree i
  let w := b-F.degree j
  have h₁ (x : ℤ) (hx : x=u+1) (hp : x+w=r) :
      projectiveAdjoint d (X.d x u) ≫ p ⟨(x,w),hp⟩ =
        projectiveAdjoint d (X.d (u+1) u) ≫ p ⟨(u+1,w),by dsimp [u,w,a,b]; omega⟩ := by
    subst hx
    rfl
  have h₂ (y : ℤ) (hy : y=w+1) (hp : u+y=r) :
      p ⟨(u,y),hp⟩ ≫ X.d y w = p ⟨(u,w+1),by dsimp [u,w,a,b]; omega⟩ ≫ X.d (w+1) w := by
    subst hy
    rfl
  have first : projectiveAdjoint d (T.d (a+1) a) ≫ (formCoefficient F B i j b •
        (projectiveAdjoint d (F.incl i (a+1)) ≫
          p ⟨(a+1-F.degree i,w),by dsimp [w,a,b]; omega⟩ ≫ F.incl j b)) =
      formCoefficient F B i j b • (projectiveAdjoint d (F.incl i a) ≫
        (projectiveAdjoint d (X.d (u+1) u) ≫ p ⟨(u+1,w),by dsimp [u,w,a,b]; omega⟩) ≫ F.incl j b) := by
    rw [←h₁ (a+1-F.degree i) (by dsimp [u]; omega) (by dsimp [w,a,b]; omega),
      CategoryTheory.Linear.comp_smul,←Category.assoc (projectiveAdjoint d (T.d (a+1) a)),
      ←projectiveAdjoint_comp,F.incl_d,projectiveAdjoint_comp]
    simp only [Category.assoc]
    rfl
  have second : (formCoefficient F B i j (b+1) •
        (projectiveAdjoint d (F.incl i a) ≫
          p ⟨(u,b+1-F.degree j),by dsimp [u,a,b]; omega⟩ ≫ F.incl j (b+1))) ≫ T.d (b+1) b =
      formCoefficient F B i j (b+1) • (projectiveAdjoint d (F.incl i a) ≫
        (p ⟨(u,w+1),by dsimp [u,w,a,b]; omega⟩ ≫ X.d (w+1) w) ≫ F.incl j b) := by
    rw [←h₂ (b+1-F.degree j) (by dsimp [w]; omega) (by dsimp [u,a,b]; omega),
      CategoryTheory.Linear.smul_comp]
    simp only [Category.assoc,F.incl_d]
    rfl
  have hb : pairingBoundary d X r p ⟨(u,w),by dsimp [u,w,a,b]; omega⟩ =
      projectiveAdjoint d (X.d (u+1) u) ≫ p ⟨(u+1,w),by dsimp [u,w,a,b]; omega⟩ +
        orientationSign u • (p ⟨(u,w+1),by dsimp [u,w,a,b]; omega⟩ ≫ X.d (w+1) w) := rfl
  refine (congrArg₂ (fun x y => x+orientationSign a • y) first second).trans ?_
  change _ = formCoefficient F B i j b • (projectiveAdjoint d (F.incl i a) ≫
    pairingBoundary d X r p ⟨(u,w),by dsimp [u,w,a,b]; omega⟩ ≫ F.incl j b)
  rw [hb,add_comp,comp_add,smul_add,zsmul_comp,comp_zsmul,formCoefficient_succ,
    ←Int.cast_smul_eq_zsmul 𝕜 (orientationSign a),←Int.cast_smul_eq_zsmul 𝕜 (orientationSign u),
    smul_smul,smul_smul]
  congr 2
  rw [show orientationSign u = orientationSign a*orientationSign (F.degree i) from
    orientationSign_difference a (F.degree i)]
  push_cast
  ring

variable (htr : ∀ (P Q : Karoubi C) (c : 𝕜) (f : projectiveDualObj d P ⟶ Q),
  pairingTranspose d (c • f) = c • pairingTranspose d f)
  (hB : ∀ i j, B i j = (orientationSign (F.degree i*F.degree j) : 𝕜)*B j i)

include htr hB in
theorem formPairing_transpose (r r' : ℤ) (h : r'=r+N) (p : GradedPairing d X r) :
    gradedTranspose d T r' (formPairing d F N B r r' h p) =
      formPairing d F N B r r' h (gradedTranspose d X r p) := by
  funext q
  have hq := q.property
  change orientationSign (q.val.1*q.val.2) • pairingTranspose d
      (∑ i, ∑ j, formTerm d F N B r r' h p ⟨(q.val.2,q.val.1),by dsimp; omega⟩ i j) =
    ∑ i, ∑ j, formTerm d F N B r r' h (gradedTranspose d X r p) q i j
  simp only [pairingTranspose_finset_sum,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : F.degree i+F.degree j = N
  swap
  · have e' : ¬F.degree j+F.degree i = N := by omega
    simp only [formTerm,dite_eq_right e,dite_eq_right e',pairingTranspose_zero_hom,smul_zero]
  have e' : F.degree j+F.degree i = N := by omega
  simp only [formTerm,dite_eq_left e,dite_eq_left e']
  let a := q.val.1
  let b := q.val.2
  let u := a-F.degree i
  let w := b-F.degree j
  let x : projectiveDualObj d (X.X w) ⟶ X.X u := p ⟨(w,u),by dsimp [u,w,a,b]; omega⟩
  have hx : gradedTranspose d X r p ⟨(u,w),by dsimp [u,w,a,b]; omega⟩ =
      orientationSign (u*w) • pairingTranspose d x := rfl
  change orientationSign (a*b) • pairingTranspose d (formCoefficient F B j i a •
      (projectiveAdjoint d (F.incl j b) ≫ x ≫ F.incl i a)) =
    formCoefficient F B i j b • (projectiveAdjoint d (F.incl i a) ≫
      gradedTranspose d X r p ⟨(u,w),by dsimp [u,w,a,b]; omega⟩ ≫ F.incl j b)
  rw [htr,←Category.assoc (projectiveAdjoint d (F.incl j b)),pairingTranspose_comp,
    pairingTranspose_adjoint_comp,hx,zsmul_comp,comp_zsmul,
    ←Int.cast_smul_eq_zsmul 𝕜 (orientationSign (a*b)),←Int.cast_smul_eq_zsmul 𝕜 (orientationSign (u*w)),
    smul_smul,smul_smul]
  congr 1
  have hs : orientationSign (a*b)*orientationSign (F.degree j*u) =
      orientationSign (F.degree i*F.degree j)*orientationSign (F.degree i*w)*orientationSign (u*w) := by
    rw [←orientationSign_add,←orientationSign_add,←orientationSign_add,
      show a*b+F.degree j*u = F.degree i*F.degree j+F.degree i*w+u*w+2*(u*F.degree j) by
        dsimp [u,w]; ring,
      orientationSign_add_two_mul]
  have hs' : (orientationSign (a*b) : 𝕜)*(orientationSign (F.degree j*u) : 𝕜) =
      (orientationSign (F.degree i*F.degree j) : 𝕜)*(orientationSign (F.degree i*w) : 𝕜)*
        (orientationSign (u*w) : 𝕜) := by
    simpa only [Int.cast_mul] using congrArg (fun z : ℤ => (z:𝕜)) hs
  change (orientationSign (a*b) : 𝕜)*(B j i*(orientationSign (F.degree j*u) : 𝕜)) =
    B i j*(orientationSign (F.degree i*w) : 𝕜)*(orientationSign (u*w) : 𝕜)
  rw [hB i j]
  linear_combination (B j i)*hs'

def formStructure {n n' : ℤ} (h : n'=n+N) (p : SymmetricStructure d X n) : SymmetricStructure d T n' where
  leading := formPairing d F N B n n' h p.leading
  higher s := formPairing d F N B (n+(s+1:ℕ)) (n'+(s+1:ℕ)) (by omega) (p.higher s)
  leadingCycle := by rw [formPairing_boundary,p.leadingCycle,map_zero]
  firstBoundary q := by
    have hq := q.property
    have hb := congrFun (formPairing_boundary d F N B (n+1) (n'+1) (by omega) (p.higher 0))
      ⟨q.val,by omega⟩
    rw [formPairing_transpose d F N B htr hB]
    refine hb.trans ((eq_of_heq (formPairing_congr d F N B (n+1-1) (n'+1-1) n n' (by omega) h (by omega)
      (pairingBoundary d X (n+1) (p.higher 0)) (p.leading-gradedTranspose d X n p.leading)
      (fun t => p.firstBoundary t) q ⟨q.val,by omega⟩ rfl)).trans ?_)
    rw [map_sub]
    rfl
  higherBoundary s q := by
    have hq := q.property
    have hb := congrFun (formPairing_boundary d F N B (n+(s+2:ℕ)) (n'+(s+2:ℕ)) (by omega) (p.higher (s+1)))
      ⟨q.val,by omega⟩
    rw [formPairing_transpose d F N B htr hB]
    refine hb.trans ((eq_of_heq (formPairing_congr d F N B (n+(s+2:ℕ)-1) (n'+(s+2:ℕ)-1) (n+(s+1:ℕ)) (n'+(s+1:ℕ))
      (by omega) (by omega) (by omega) (pairingBoundary d X (n+(s+2:ℕ)) (p.higher (s+1)))
      (p.higher s+orientationSign ((s+2:ℕ):ℤ) • gradedTranspose d X (n+(s+1:ℕ)) (p.higher s))
      (fun t => p.higherBoundary s t) q ⟨q.val,by omega⟩ rfl)).trans ?_)
    rw [map_add,map_zsmul]
    rfl

end Novikov.AdditiveAdjoint
