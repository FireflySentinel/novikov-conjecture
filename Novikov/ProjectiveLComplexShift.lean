module

public import Novikov.ProjectiveLPeriodicity
public import Novikov.SymmetricStrictification

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

variable {C : Type*} [Category C] [Preadditive C] (d : AdditiveAdjoint C)

structure ProjectiveImaginary where
  mulI : ∀ P Q : Karoubi C, (P ⟶ Q) →+ (P ⟶ Q)
  left {P Q R : Karoubi C} (f : P ⟶ Q) (g : Q ⟶ R) : mulI P R (f ≫ g) = mulI P Q f ≫ g
  right {P Q R : Karoubi C} (f : P ⟶ Q) (g : Q ⟶ R) : mulI P R (f ≫ g) = f ≫ mulI Q R g
  square {P Q : Karoubi C} (f : P ⟶ Q) : mulI P Q (mulI P Q f) = -f
  transpose {P Q : Karoubi C} (f : projectiveDualObj d P ⟶ Q) :
    pairingTranspose d (mulI _ _ f) = -mulI _ _ (pairingTranspose d f)

def projectiveImaginaryOfLinear [CategoryTheory.Linear ℂ C]
    (h : ∀ (P Q : C) (f : P ⟶ Q), d.adj P Q (Complex.I • f) = -(Complex.I • d.adj P Q f)) :
    ProjectiveImaginary d where
  mulI P Q := {
    toFun f := ⟨Complex.I • f.f,by
      rw [CategoryTheory.Linear.smul_comp,CategoryTheory.Linear.comp_smul,f.comm]⟩
    map_zero' := by apply Karoubi.hom_ext; exact smul_zero _
    map_add' _ _ := by apply Karoubi.hom_ext; exact smul_add _ _ _ }
  left f g := by apply Karoubi.hom_ext; exact (CategoryTheory.Linear.smul_comp _ _ _ _ _ _).symm
  right f g := by apply Karoubi.hom_ext; exact (CategoryTheory.Linear.comp_smul _ _ _ _ _ _).symm
  square f := by
    apply Karoubi.hom_ext
    change Complex.I • (Complex.I • f.f) = -f.f
    rw [smul_smul,Complex.I_mul_I,neg_one_smul]
  transpose f := by
    apply Karoubi.hom_ext
    exact h _ _ f.f

variable (J : ProjectiveImaginary d)

def imaginarySignIso (P : Karoubi C) (i : ℤ) : P ≅ P where
  hom := orientationSign i • J.mulI P P (𝟙 P)
  inv := -(orientationSign i • J.mulI P P (𝟙 P))
  hom_inv_id := by
    rw [comp_neg,zsmul_comp,comp_zsmul,smul_smul,orientationSign_sq,one_smul,← J.left,
      Category.id_comp,J.square,neg_neg]
  inv_hom_id := by
    rw [neg_comp,zsmul_comp,comp_zsmul,smul_smul,orientationSign_sq,one_smul,← J.left,
      Category.id_comp,J.square,neg_neg]

theorem orientationSign_odd (k : ℤ) (hk : Odd k) : orientationSign k=-1 := by
  unfold orientationSign
  exact ite_eq_right (Int.not_even_iff_odd.mpr hk)

theorem orientationSign_sub_odd (i k : ℤ) (hk : Odd k) : orientationSign (i-k)=-orientationSign i := by
  rw [sub_eq_add_neg,orientationSign_add,orientationSign_odd _ (Odd.neg hk),mul_neg,mul_one]

theorem orientationSign_odd_shift_product (i j k : ℤ) (hk : Odd k) :
    orientationSign (i*j)*orientationSign (i-k) = -(orientationSign (j-k)*orientationSign ((i-k)*(j-k))) := by
  obtain ⟨l,rfl⟩ := hk
  let a := i*j + (i-(2*l+1))
  let b := (j-(2*l+1)) + (i-(2*l+1))*(j-(2*l+1))
  have h : a = b + 1 + 2*(l*i+l*j-2*l*l-2*l+i-1) := by dsimp [a,b]; ring
  have h₀ : orientationSign (2*(l*i+l*j-2*l*l-2*l+i-1))=1 :=
    orientationSign_even _ ⟨l*i+l*j-2*l*l-2*l+i-1,by ring⟩
  change orientationSign (i*j)*orientationSign (i-(2*l+1)) =
    -(orientationSign (j-(2*l+1))*orientationSign ((i-(2*l+1))*(j-(2*l+1))))
  rw [← orientationSign_add,← orientationSign_add]
  change orientationSign a = -orientationSign b
  rw [h,orientationSign_add,h₀,mul_one,orientationSign_succ]

def oddShiftPairingTo (X : ProjectiveChain (C := C)) (r r' k : ℤ) (h : r'=r+2*k) :
    GradedPairing d X r →+ GradedPairing d (evenShiftChain X k) r' where
  toFun p q := orientationSign (q.val.2-k) • J.mulI _ _
    (p ⟨(q.val.1-k,q.val.2-k),by have hq:=q.property; dsimp at hq ⊢; omega⟩)
  map_zero' := by
    funext q
    change orientationSign (q.val.2-k) • J.mulI _ _
      (0 : projectiveDualObj d (X.X (q.val.1-k)) ⟶ X.X (q.val.2-k)) = 0
    rw [map_zero,smul_zero]
  map_add' p q := by
    funext t
    let a : GradingIndex r := ⟨(t.val.1-k,t.val.2-k),by have ht:=t.property; dsimp at ht ⊢; omega⟩
    change orientationSign (t.val.2-k) • J.mulI _ _ (p a+q a) =
      orientationSign (t.val.2-k) • J.mulI _ _ (p a) + orientationSign (t.val.2-k) • J.mulI _ _ (q a)
    rw [map_add,smul_add]

theorem oddShiftPairingTo_apply (X : ProjectiveChain (C := C)) (r r' k : ℤ) (h : r'=r+2*k)
    (p : GradedPairing d X r) (t : GradingIndex r') :
    oddShiftPairingTo d J X r r' k h p t =
      orientationSign (t.val.2-k) • J.mulI _ _
        (p ⟨(t.val.1-k,t.val.2-k),by have ht:=t.property; dsimp at ht ⊢; omega⟩) := rfl

theorem oddShiftPairingTo_boundary (X : ProjectiveChain (C := C)) (r r' k : ℤ)
    (h : r'=r+2*k) (hk : Odd k) (p : GradedPairing d X r) (q : GradingIndex (r'-1)) :
    pairingBoundary d (evenShiftChain X k) r' (oddShiftPairingTo d J X r r' k h p) q =
      orientationSign (q.val.2-k) • J.mulI _ _ (pairingBoundary d X r p
        ⟨(q.val.1-k,q.val.2-k),by have hq:=q.property; dsimp at hq ⊢; omega⟩) := by
  obtain ⟨⟨i,j⟩,hij⟩ := q
  dsimp at hij
  change projectiveAdjoint d (X.d (i+1-k) (i-k)) ≫
    (orientationSign (j-k) • J.mulI _ _ (p ⟨(i+1-k,j-k),by dsimp; omega⟩)) +
    orientationSign i • ((orientationSign (j+1-k) • J.mulI _ _
      (p ⟨(i-k,j+1-k),by dsimp; omega⟩)) ≫ X.d (j+1-k) (j-k)) =
    orientationSign (j-k) • J.mulI _ _ (projectiveAdjoint d (X.d (i-k+1) (i-k)) ≫
        p ⟨(i-k+1,j-k),by dsimp; omega⟩ +
      orientationSign (i-k) • (p ⟨(i-k,j-k+1),by dsimp; omega⟩ ≫ X.d (j-k+1) (j-k)))
  have hi : i+1-k=i-k+1 := by omega
  have hj : j+1-k=j-k+1 := by omega
  have hl : (⟨i+1-k,by omega⟩ : {l : ℤ // l+(j-k)=r})=⟨i-k+1,by omega⟩ := Subtype.ext hi
  have hr : (⟨j+1-k,by omega⟩ : {l : ℤ // (i-k)+l=r})=⟨j-k+1,by omega⟩ := Subtype.ext hj
  let left (l : {l : ℤ // l+(j-k)=r}) : projectiveDualObj d (X.X (i-k)) ⟶ X.X (j-k) :=
    projectiveAdjoint d (X.d l.val (i-k)) ≫ p ⟨(l.val,j-k),l.property⟩
  let right (l : {l : ℤ // (i-k)+l=r}) : projectiveDualObj d (X.X (i-k)) ⟶ X.X (j-k) :=
    p ⟨(i-k,l.val),l.property⟩ ≫ X.d l.val (j-k)
  rw [comp_zsmul,zsmul_comp,← J.right,← J.left,map_add,map_zsmul,smul_add,smul_smul,smul_smul]
  rw [show orientationSign (j+1-k)= -orientationSign (j-k) by rw [hj,orientationSign_succ],
    orientationSign_sub_odd i k hk,Int.mul_neg,Int.mul_neg,mul_comm (orientationSign i)]
  exact congrArg₂ (fun x y => orientationSign (j-k) • J.mulI _ _ x +
    (-(orientationSign (j-k)*orientationSign i)) • J.mulI _ _ y) (congrArg left hl) (congrArg right hr)

theorem oddShiftPairingTo_transpose (X : ProjectiveChain (C := C)) (r r' k : ℤ)
    (h : r'=r+2*k) (hk : Odd k) (p : GradedPairing d X r) :
    gradedTranspose d (evenShiftChain X k) r' (oddShiftPairingTo d J X r r' k h p) =
      oddShiftPairingTo d J X r r' k h (gradedTranspose d X r p) := by
  funext q
  obtain ⟨⟨i,j⟩,hij⟩ := q
  dsimp at hij
  change orientationSign (i*j) • pairingTranspose d (orientationSign (i-k) •
    J.mulI _ _ (p ⟨(j-k,i-k),by dsimp; omega⟩)) = orientationSign (j-k) •
      J.mulI _ _ (orientationSign ((i-k)*(j-k)) • pairingTranspose d (p ⟨(j-k,i-k),by dsimp; omega⟩))
  rw [pairingTranspose_zsmul,J.transpose,smul_smul,map_zsmul,smul_smul,smul_neg,
    orientationSign_odd_shift_product _ _ _ hk,neg_smul,neg_neg]

theorem oddShiftPairingTo_push {X Y : ProjectiveChain (C := C)} (f : X ⟶ Y) (r r' k : ℤ)
    (h : r'=r+2*k) (p : GradedPairing d X r) :
    oddShiftPairingTo d J Y r r' k h (pushPairing d f r p) =
      pushPairing d (evenShiftMap f k) r' (oddShiftPairingTo d J X r r' k h p) := by
  funext q
  let i := q.val.1-k
  let j := q.val.2-k
  have hij : i+j=r := by have hq:=q.property; dsimp [i,j] at hq ⊢; omega
  let pᵢ : projectiveDualObj d (X.X i) ⟶ X.X j := p ⟨(i,j),hij⟩
  change orientationSign j • J.mulI _ _ (projectiveAdjoint d (f.f i) ≫ pᵢ ≫ f.f j) =
    projectiveAdjoint d (f.f i) ≫ (orientationSign j • J.mulI _ _ pᵢ) ≫ f.f j
  rw [J.right,J.left,zsmul_comp,comp_zsmul]

theorem oddShiftPairingTo_boundary_comm (X : ProjectiveChain (C := C)) (r r' k : ℤ)
    (h : r'=r+2*k) (hk : Odd k) (p : GradedPairing d X r) :
    pairingBoundary d (evenShiftChain X k) r' (oddShiftPairingTo d J X r r' k h p) =
      oddShiftPairingTo d J X (r-1) (r'-1) k (by omega) (pairingBoundary d X r p) := by
  funext q
  exact oddShiftPairingTo_boundary d J X r r' k h hk p q

def oddShiftStructureTo {X : ProjectiveChain (C := C)} {n n' : ℤ}
    (p : SymmetricStructure d X n) (k : ℤ) (hk : Odd k) (hn : n'=n+2*k) :
    SymmetricStructure d (evenShiftChain X k) n' where
  leading := oddShiftPairingTo d J X n n' k hn p.leading
  higher s := oddShiftPairingTo d J X (n+(s+1:ℕ)) (n'+(s+1:ℕ)) k (by omega) (p.higher s)
  leadingCycle := by rw [oddShiftPairingTo_boundary_comm d J X n n' k hn hk,p.leadingCycle,map_zero]
  firstBoundary q := by
    let t : GradingIndex n := ⟨(q.val.1-k,q.val.2-k),by have hq:=q.property; dsimp at hq ⊢; omega⟩
    have hb := oddShiftPairingTo_boundary d J X (n+1) (n'+1) k (by omega) hk
      (p.higher 0) ⟨q.val,by have hq:=q.property; omega⟩
    rw [oddShiftPairingTo_transpose d J X n n' k hn hk]
    refine hb.trans ?_
    change orientationSign (q.val.2-k) • J.mulI _ _ (pairingBoundary d X (n+1) (p.higher 0)
        ⟨t.val,by have h:=t.property; omega⟩) =
      orientationSign (q.val.2-k) • J.mulI _ _ (p.leading t) -
        orientationSign (q.val.2-k) • J.mulI _ _ (gradedTranspose d X n p.leading t)
    rw [p.firstBoundary t,map_sub,smul_sub]
  higherBoundary s q := by
    let t : GradingIndex (n+(s+1:ℕ)) := ⟨(q.val.1-k,q.val.2-k),by have hq:=q.property; dsimp at hq ⊢; omega⟩
    rw [oddShiftPairingTo_boundary d J X (n+(s+2:ℕ)) (n'+(s+2:ℕ)) k (by omega) hk,
      oddShiftPairingTo_transpose d J X _ _ k _ hk]
    change orientationSign (q.val.2-k) • J.mulI _ _ (pairingBoundary d X (n+(s+2:ℕ))
        (p.higher (s+1)) ⟨t.val,by have h:=t.property; omega⟩) =
      orientationSign (q.val.2-k) • J.mulI _ _ (p.higher s t) +
        orientationSign ((s+2:ℕ):ℤ) • (orientationSign (q.val.2-k) •
          J.mulI _ _ (gradedTranspose d X _ (p.higher s) t))
    rw [p.higherBoundary s t,map_add,map_zsmul,smul_add,smul_comm (orientationSign (q.val.2-k))]

abbrev oddShiftStructure {X : ProjectiveChain (C := C)} {n : ℤ}
    (p : SymmetricStructure d X n) (k : ℤ) (hk : Odd k) :
    SymmetricStructure d (evenShiftChain X k) (n+2*k) := oddShiftStructureTo d J p k hk rfl

def oddShiftDualTransport (X : ProjectiveChain (C := C)) (n n' k : ℤ) (hn : n'=n+2*k) (i : ℤ) :
    (projectiveDualChain d n' (evenShiftChain X k)).X i ≅
      (evenShiftChain (projectiveDualChain d n X) k).X i :=
  imaginarySignIso d J _ (i-k) ≪≫
    eqToIso (congrArg (fun j => projectiveDualObj d (X.X j)) (show n'-i-k=n-(i-k) by omega))

set_option backward.isDefEq.respectTransparency false in
theorem oddShiftDualTransport_comm (X : ProjectiveChain (C := C)) (n n' k : ℤ)
    (hn : n'=n+2*k) (hk : Odd k) (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel i j) :
    (oddShiftDualTransport d J X n n' k hn i).hom ≫ (evenShiftChain (projectiveDualChain d n X) k).d i j =
      (projectiveDualChain d n' (evenShiftChain X k)).d i j ≫ (oddShiftDualTransport d J X n n' k hn j).hom := by
  let a := n'-i-k
  let b := n'-j-k
  let a' := n-(i-k)
  let b' := n-(j-k)
  let D := fun t => projectiveDualObj d (X.X t)
  have ha : a=a' := by dsimp [a,a']; omega
  have hb : b=b' := by dsimp [b,b']; omega
  have hd : j+1=i := hij
  have hi : orientationSign (n'-i+1) = -orientationSign (n-(i-k)+1) := by
    rw [show n'-i+1=(n-(i-k)+1)+k by omega,orientationSign_add,orientationSign_odd k hk,mul_neg,mul_one]
  have hj : orientationSign (j-k) = -orientationSign (i-k) := by
    rw [show i-k=j-k+1 by omega,orientationSign_succ,neg_neg]
  change ((orientationSign (i-k) • J.mulI _ _ (𝟙 (D a))) ≫ eqToHom (congrArg D ha)) ≫
      (orientationSign (n-(i-k)+1) • projectiveAdjoint d (X.d b' a')) =
    (orientationSign (n'-i+1) • projectiveAdjoint d (X.d b a)) ≫
      ((orientationSign (j-k) • J.mulI _ _ (𝟙 (D b))) ≫ eqToHom (congrArg D hb))
  simp only [Category.assoc,comp_zsmul,zsmul_comp,smul_smul,hi,hj,neg_mul,mul_neg,neg_neg]
  simp only [← J.left,Category.id_comp]
  rw [← Category.assoc (projectiveAdjoint d (X.d b a)),← J.right,Category.comp_id,← J.left]
  rw [mul_comm (orientationSign (i-k))]
  exact congrArg (fun f => (orientationSign (n-(i-k)+1)*orientationSign (i-k)) • J.mulI _ _ f)
    (eqToHom_adjoint_d d X ha hb).symm

def oddShiftDualIso (X : ProjectiveChain (C := C)) (n n' k : ℤ) (hn : n'=n+2*k) (hk : Odd k) :
    projectiveDualChain d n' (evenShiftChain X k) ≅ evenShiftChain (projectiveDualChain d n X) k :=
  HomologicalComplex.Hom.isoOfComponents (oddShiftDualTransport d J X n n' k hn)
    (oddShiftDualTransport_comm d J X n n' k hn hk)

set_option backward.isDefEq.respectTransparency false in
theorem oddShiftStructureTo_chainMap {X : ProjectiveChain (C := C)} {n n' : ℤ}
    (p : SymmetricStructure d X n) (k : ℤ) (hk : Odd k) (hn : n'=n+2*k) :
    (oddShiftStructureTo d J p k hk hn).chainMap d =
      (oddShiftDualIso d J X n n' k hn hk).hom ≫ evenShiftMap (p.chainMap d) k := by
  apply HomologicalComplex.Hom.ext
  funext i
  let a := n'-i-k
  let a' := n-(i-k)
  let b := i-k
  have h : a=a' := by dsimp [a,a']; omega
  let D := fun j => projectiveDualObj d (X.X j)
  change orientationSign b • J.mulI _ _ (p.leading ⟨(a,b),by dsimp [a,b]; omega⟩) =
    ((orientationSign b • J.mulI _ _ (𝟙 (D a))) ≫ eqToHom (congrArg D h)) ≫
      p.leading ⟨(a',b),by dsimp [a',b]; omega⟩
  rw [Category.assoc,zsmul_comp,← J.left,Category.id_comp]
  exact congrArg (fun f => orientationSign b • J.mulI _ _ f) (pairing_eqToHom d p.leading h (by dsimp [a,b]; omega))

set_option backward.isDefEq.respectTransparency false in
def oddShiftPoincareTo {n n' : ℤ} (p : SymmetricPoincareComplex d n) (k : ℤ) (hk : Odd k) (hn : n'=n+2*k) :
    SymmetricPoincareComplex d n' where
  chain := evenShiftChain p.chain k
  bounded := evenShiftChain_bounded p.bounded k
  structureData := oddShiftStructureTo d J p.structureData k hk hn
  homotopyInverse := evenShiftMap p.homotopyInverse k ≫ (oddShiftDualIso d J p.chain n n' k hn hk).inv
  formInv := by
    let e := oddShiftDualIso d J p.chain n n' k hn hk
    have h := ((evenShiftHomotopy p.formInv k).compLeft e.hom).compRight e.inv
    simpa only [oddShiftStructureTo_chainMap,evenShiftMap_comp,evenShiftMap_id,Category.assoc,
      Category.comp_id,Category.id_comp,Iso.hom_inv_id] using h
  invForm := by
    have h := evenShiftHomotopy p.invForm k
    simpa only [oddShiftStructureTo_chainMap,evenShiftMap_comp,evenShiftMap_id,Category.assoc,
      Iso.inv_hom_id_assoc] using h

def oddShiftRelative {X Y : ProjectiveChain (C := C)} {f : X ⟶ Y} {n : ℤ}
    (p : RelativeSymmetricStructure d f n) (k : ℤ) (hk : Odd k) :
    RelativeSymmetricStructure d (evenShiftMap f k) (n+2*k) where
  boundaryStructure := oddShiftStructureTo d J p.boundaryStructure k hk (by omega)
  leading := oddShiftPairingTo d J Y n (n+2*k) k rfl p.leading
  higher s := oddShiftPairingTo d J Y (n+(s+1:ℕ)) (n+2*k+(s+1:ℕ)) k (by omega) (p.higher s)
  leadingBoundary := by
    rw [oddShiftPairingTo_boundary_comm d J Y n (n+2*k) k rfl hk,p.leadingBoundary,oddShiftPairingTo_push]
    rfl
  firstBoundary q := by
    let t : GradingIndex n := ⟨(q.val.1-k,q.val.2-k),by have hq:=q.property; dsimp at hq ⊢; omega⟩
    have hb := oddShiftPairingTo_boundary d J Y (n+1) (n+2*k+1) k (by omega) hk
      (p.higher 0) ⟨q.val,by have hq:=q.property; omega⟩
    rw [oddShiftPairingTo_transpose d J Y n (n+2*k) k rfl hk]
    refine hb.trans ?_
    change _ = pushPairing d (evenShiftMap f k) ((n+2*k-1)+1)
      (oddShiftPairingTo d J X ((n-1)+1) ((n+2*k-1)+1) k (by omega) (p.boundaryStructure.higher 0))
        ⟨q.val,by have h:=q.property; omega⟩ + _
    rw [← oddShiftPairingTo_push]
    change orientationSign (q.val.2-k) • J.mulI _ _ (pairingBoundary d Y (n+1) (p.higher 0)
        ⟨t.val,by have h:=t.property; omega⟩) =
      orientationSign (q.val.2-k) • J.mulI _ _
        (pushPairing d f ((n-1)+1) (p.boundaryStructure.higher 0) ⟨t.val,by have h:=t.property; omega⟩) +
        -(orientationSign (q.val.2-k) • J.mulI _ _ (p.leading t) -
          orientationSign (q.val.2-k) • J.mulI _ _ (gradedTranspose d Y n p.leading t))
    rw [p.firstBoundary t,map_add,map_neg,map_sub,smul_add,smul_neg,smul_sub]
  higherBoundary s q := by
    let t : GradingIndex (n+(s+1:ℕ)) := ⟨(q.val.1-k,q.val.2-k),by have hq:=q.property; dsimp at hq ⊢; omega⟩
    rw [oddShiftPairingTo_boundary d J Y (n+(s+2:ℕ)) (n+2*k+(s+2:ℕ)) k (by omega) hk,
      oddShiftPairingTo_transpose d J Y _ _ k _ hk]
    change _ = pushPairing d (evenShiftMap f k) ((n+2*k-1)+(s+2:ℕ))
      (oddShiftPairingTo d J X ((n-1)+(s+2:ℕ)) ((n+2*k-1)+(s+2:ℕ)) k (by omega)
        (p.boundaryStructure.higher (s+1))) ⟨q.val,by have h:=q.property; omega⟩ + _
    rw [← oddShiftPairingTo_push]
    change orientationSign (q.val.2-k) • J.mulI _ _ (pairingBoundary d Y (n+(s+2:ℕ))
        (p.higher (s+1)) ⟨t.val,by have h:=t.property; omega⟩) =
      orientationSign (q.val.2-k) • J.mulI _ _
        (pushPairing d f ((n-1)+(s+2:ℕ)) (p.boundaryStructure.higher (s+1))
          ⟨t.val,by have h:=t.property; omega⟩) +
        -(orientationSign (q.val.2-k) • J.mulI _ _ (p.higher s t) +
          orientationSign ((s+2:ℕ):ℤ) • (orientationSign (q.val.2-k) •
            J.mulI _ _ (gradedTranspose d Y _ (p.higher s) t)))
    rw [p.higherBoundary s t,map_add,map_neg,map_add,map_zsmul,smul_add,smul_neg,smul_add,
      smul_comm (orientationSign (q.val.2-k))]

section Pair

open HomologicalComplex.homotopyCofiber

variable [HasFiniteBiproducts C]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

set_option backward.isDefEq.respectTransparency false in
theorem oddShiftRelative_component {X Y : ProjectiveChain (C := C)} {f : X ⟶ Y} {n : ℤ}
    (p : RelativeSymmetricStructure d f n) (k : ℤ) (hk : Odd k) (i : ℤ) :
    (oddShiftRelative d J p k hk).relativeComponent d i ≫ (evenShiftCofiberIso f k).hom.f i =
      (oddShiftDualTransport d J Y n (n+2*k) k rfl i).hom ≫ p.relativeComponent d (i-k) := by
  have ha : (n+2*k-i)-k=n-(i-k) := by omega
  have hb : (i-1)-k=i-k-1 := by omega
  have hsign : orientationSign (n+2*k-i+1)= -orientationSign (n-(i-k)+1) := by
    rw [show n+2*k-i+1=(n-(i-k)+1)+k by omega,orientationSign_add,orientationSign_odd _ hk,mul_neg,mul_one]
  have hsign' : orientationSign (i-1-k)= -orientationSign (i-k) := by
    rw [show i-k=(i-1-k)+1 by omega,orientationSign_succ,neg_neg]
  have hj : (ComplexShape.down ℤ).Rel i (i-1) := by change i-1+1=i; omega
  have hj' : (ComplexShape.down ℤ).Rel (i-k) (i-1-k) := by change i-1-k+1=i-k; omega
  have hj'' : (ComplexShape.down ℤ).Rel (i-k) (i-k-1) := by change i-k-1+1=i-k; omega
  let a := (n+2*k-i)-k
  let a' := n-(i-k)
  let b := i-k
  let e := eqToHom (congrArg (fun t=>projectiveDualObj d (Y.X t)) ha)
  rw [evenShiftCofiberIso_hom]
  change ((orientationSign (n+2*k-i+1) • (projectiveAdjoint d (f.f a) ≫
    (orientationSign (i-1-k) • J.mulI _ _ (p.boundaryStructure.leading ⟨(a,i-1-k),by dsimp [a]; omega⟩)))) ≫
      inlX (evenShiftMap f k) (i-1) i hj +
    (orientationSign b • J.mulI _ _ (p.leading ⟨(a,b),by dsimp [a,b]; omega⟩)) ≫ inrX (evenShiftMap f k) i) ≫
    (evenShiftCofiberHom f k).f i =
    ((orientationSign b • J.mulI _ _ (𝟙 (projectiveDualObj d (Y.X a)))) ≫ e) ≫
      ((orientationSign (a'+1) • (projectiveAdjoint d (f.f a') ≫
        p.boundaryStructure.leading ⟨(a',b-1),by dsimp [a',b]; omega⟩)) ≫ inlX f (b-1) b hj'' +
        p.leading ⟨(a',b),by dsimp [a',b]; omega⟩ ≫ inrX f b)
  rw [add_comp,Category.assoc,evenShiftCofiberHom_inl f k (i-1) i hj hj',Category.assoc,
    evenShiftCofiberHom_inr]
  simp only [Category.assoc,zsmul_comp,comp_zsmul,comp_add,smul_smul,hsign,hsign',neg_mul,
    mul_neg,neg_neg,← J.left,← J.right,Category.id_comp]
  apply congrArg₂ (·+·)
  · have hh := relativeBoundary_shift_entry d f p.boundaryStructure.leading ha hb (by omega) hj' hj''
    simp only [Category.assoc] at hh
    rw [mul_comm (orientationSign (n-(i-k)+1))]
    exact congrArg (fun m => (orientationSign b*orientationSign (a'+1)) • J.mulI _ _ m) hh
  · have hh := pairing_eqToHom d p.leading ha (show a+b=n by dsimp [a,b]; omega)
    exact congrArg (fun m => orientationSign b • J.mulI _ _ m)
      ((congrArg (fun w => w ≫ inrX f b) hh).trans (Category.assoc _ _ _))

set_option backward.isDefEq.respectTransparency false in
def oddShiftPair {n : ℤ} (p : SymmetricPoincarePair d n) (k : ℤ) (hk : Odd k) :
    SymmetricPoincarePair d (n+2*k) where
  boundaryChain := evenShiftChain p.boundaryChain k
  chain := evenShiftChain p.chain k
  boundaryBounded := evenShiftChain_bounded p.boundaryBounded k
  bounded := evenShiftChain_bounded p.bounded k
  inclusion := evenShiftMap p.inclusion k
  relativeStructure := oddShiftRelative d J p.relativeStructure k hk
  boundaryInverse := evenShiftMap p.boundaryInverse k ≫
    (oddShiftDualIso d J p.boundaryChain (n-1) (n+2*k-1) k (by omega) hk).inv
  boundaryFormInv := by
    let e := oddShiftDualIso d J p.boundaryChain (n-1) (n+2*k-1) k (by omega) hk
    have h := ((evenShiftHomotopy p.boundaryFormInv k).compLeft e.hom).compRight e.inv
    simpa only [oddShiftRelative,oddShiftStructureTo_chainMap,evenShiftMap_comp,evenShiftMap_id,
      Category.assoc,Category.comp_id,Category.id_comp,Iso.hom_inv_id] using h
  boundaryInvForm := by
    have h := evenShiftHomotopy p.boundaryInvForm k
    simpa only [oddShiftRelative,oddShiftStructureTo_chainMap,evenShiftMap_comp,evenShiftMap_id,
      Category.assoc,Iso.inv_hom_id_assoc] using h
  relativeForm := (oddShiftDualIso d J p.chain n (n+2*k) k rfl hk).hom ≫
    evenShiftMap p.relativeForm k ≫ (evenShiftCofiberIso p.inclusion k).inv
  relativeFormula i := by
    have he := congrArg (fun f : HomologicalComplex.homotopyCofiber (evenShiftMap p.inclusion k) ⟶
      HomologicalComplex.homotopyCofiber (evenShiftMap p.inclusion k) => f.f i)
      (evenShiftCofiberIso p.inclusion k).hom_inv_id
    have h := congrArg (fun a => a ≫ (evenShiftCofiberIso p.inclusion k).inv.f i)
      (oddShiftRelative_component d J p.relativeStructure k hk i)
    change (evenShiftCofiberIso p.inclusion k).hom.f i ≫
      (evenShiftCofiberIso p.inclusion k).inv.f i = 𝟙 _ at he
    rw [Category.assoc,he,Category.comp_id] at h
    change (oddShiftDualTransport d J p.chain n (n+2*k) k rfl i).hom ≫
      p.relativeForm.f (i-k) ≫ (evenShiftCofiberIso p.inclusion k).inv.f i = _
    rw [p.relativeFormula]
    exact (by simpa only [Category.assoc] using h.symm)
  relativeInverse := (evenShiftCofiberIso p.inclusion k).hom ≫ evenShiftMap p.relativeInverse k ≫
    (oddShiftDualIso d J p.chain n (n+2*k) k rfl hk).inv
  relativeFormInv := by
    let e := oddShiftDualIso d J p.chain n (n+2*k) k rfl hk
    have h := ((evenShiftHomotopy p.relativeFormInv k).compLeft e.hom).compRight e.inv
    simpa only [evenShiftMap_comp,evenShiftMap_id,Category.assoc,Iso.inv_hom_id_assoc,
      Iso.hom_inv_id,Category.comp_id,Category.id_comp] using h
  relativeInvForm := by
    let e := evenShiftCofiberIso p.inclusion k
    have h := ((evenShiftHomotopy p.relativeInvForm k).compLeft e.hom).compRight e.inv
    simpa only [evenShiftMap_comp,evenShiftMap_id,Category.assoc,Iso.inv_hom_id_assoc,
      Iso.hom_inv_id,Category.comp_id,Category.id_comp] using h

theorem oddShiftPair_boundary {n : ℤ} (p : SymmetricPoincarePair d n) (k : ℤ) (hk : Odd k) :
    (oddShiftPair d J p k hk).boundary d = oddShiftPoincareTo d J (p.boundary d) k hk (by omega) := rfl

end Pair

end Novikov.AdditiveAdjoint
