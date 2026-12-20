module

public import NovikovDefinitions.ProjectiveAdjoint

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open scoped Classical

namespace Novikov

universe u v

namespace AdditiveAdjoint

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)

def projectiveAdjointHom (P Q : Karoubi C) :
    (P ⟶ Q) →+ (projectiveDualObj d Q ⟶ projectiveDualObj d P) where
  toFun := projectiveAdjoint d
  map_zero' := by
    apply Karoubi.hom_ext
    exact map_zero _
  map_add' f g := by
    apply Karoubi.hom_ext
    exact map_add _ _ _

abbrev ProjectiveChain := ChainComplex (Karoubi C) ℤ

def boundedProjectiveChain (X : ProjectiveChain (C := C)) : Prop :=
  ∃ a b : ℤ, ∀ i, i < a ∨ b < i → IsZero (X.X i)

def orientationSign (i : ℤ) : ℤ := if Even i then 1 else -1

def projectiveDualChain (n : ℤ) (X : ProjectiveChain (C := C)) : ProjectiveChain (C := C) := by
  have projectiveAdjoint_comp {P Q R : Karoubi C} (f : P ⟶ Q) (g : Q ⟶ R) :
      projectiveAdjoint d (f ≫ g) = projectiveAdjoint d g ≫ projectiveAdjoint d f := by
    apply Karoubi.hom_ext
    exact d.adj_comp f.f g.f

  have projectiveAdjoint_zero (P Q : Karoubi C) : projectiveAdjoint d (0 : P ⟶ Q) = 0 :=
    map_zero (projectiveAdjointHom d P Q)
  exact {
    X i := projectiveDualObj d (X.X (n-i))
    d i j := orientationSign (n-i+1) • projectiveAdjoint d (X.d (n-j) (n-i))
    shape i j hij := by
      have h : ¬ (ComplexShape.down ℤ).Rel (n-j) (n-i) := by
        intro hh
        apply hij
        change (n-i)+1 = n-j at hh
        change j+1=i
        omega
      rw [X.shape _ _ h, projectiveAdjoint_zero, smul_zero]
    d_comp_d' i j k _ _ := by
      rw [zsmul_comp, comp_zsmul, ← projectiveAdjoint_comp, X.d_comp_d, projectiveAdjoint_zero,
        smul_zero, smul_zero] }

def pairingTranspose {P Q : Karoubi C} (f : projectiveDualObj d P ⟶ Q) :
    projectiveDualObj d Q ⟶ P where
  f := d.adj P.X Q.X f.f
  comm := by
    let F : P.X ⟶ Q.X := f.f
    have hF : d.adj P.X P.X P.p ≫ F ≫ Q.p = F := f.comm
    have h := congrArg (d.adj P.X Q.X) hF
    rw [d.adj_comp, d.adj_comp F Q.p, d.adj_adj] at h
    change d.adj Q.X Q.X Q.p ≫ d.adj P.X Q.X F ≫ P.p = d.adj P.X Q.X F
    simpa only [Category.assoc] using h

abbrev GradingIndex (r : ℤ) := {p : ℤ × ℤ // p.1 + p.2 = r}

abbrev GradedPairing (X : ProjectiveChain (C := C)) (r : ℤ) :=
  ∀ p : GradingIndex r, (projectiveDualObj d (X.X p.val.1) ⟶ X.X p.val.2)

def pairingBoundary (X : ProjectiveChain (C := C)) (r : ℤ) :
    GradedPairing d X r →+ GradedPairing d X (r-1) where
  toFun p q :=
    projectiveAdjoint d (X.d (q.val.1+1) q.val.1) ≫
      p ⟨(q.val.1+1, q.val.2), by have h := q.property; dsimp at h ⊢; omega⟩ +
      orientationSign q.val.1 • (p ⟨(q.val.1, q.val.2+1), by
        have h := q.property; dsimp at h ⊢; omega⟩ ≫ X.d (q.val.2+1) q.val.2)
  map_zero' := by
    funext q
    change projectiveAdjoint d (X.d (q.val.1+1) q.val.1) ≫ (0 : _ ⟶ X.X q.val.2) +
      orientationSign q.val.1 • ((0 : projectiveDualObj d (X.X q.val.1) ⟶ _) ≫
        X.d (q.val.2+1) q.val.2) = 0
    rw [comp_zero, zero_comp, smul_zero, add_zero]
  map_add' p q := by
    funext t
    let a : GradingIndex r := ⟨(t.val.1+1,t.val.2), by have h := t.property; dsimp at h ⊢; omega⟩
    let b : GradingIndex r := ⟨(t.val.1,t.val.2+1), by have h := t.property; dsimp at h ⊢; omega⟩
    let f := projectiveAdjoint d (X.d (t.val.1+1) t.val.1)
    let g := X.d (t.val.2+1) t.val.2
    change f ≫ (p a + q a) + orientationSign t.val.1 • ((p b + q b) ≫ g) =
      (f ≫ p a + orientationSign t.val.1 • (p b ≫ g)) +
      (f ≫ q a + orientationSign t.val.1 • (q b ≫ g))
    rw [comp_add, add_comp, smul_add]
    abel

def gradedTranspose (X : ProjectiveChain (C := C)) (r : ℤ) :
    GradedPairing d X r →+ GradedPairing d X r := by
  have pairingTranspose_zero (P Q : Karoubi C) :
      pairingTranspose d (0 : projectiveDualObj d P ⟶ Q) = 0 := by
    apply Karoubi.hom_ext
    exact map_zero _

  have pairingTranspose_add {P Q : Karoubi C} (f g : projectiveDualObj d P ⟶ Q) :
      pairingTranspose d (f+g) = pairingTranspose d f + pairingTranspose d g := by
    apply Karoubi.hom_ext
    exact map_add _ _ _
  exact {
    toFun p q := orientationSign (q.val.1*q.val.2) •
      pairingTranspose d (p ⟨(q.val.2,q.val.1), by have h := q.property; dsimp at h ⊢; omega⟩)
    map_zero' := by
      funext q
      change orientationSign (q.val.1*q.val.2) •
        pairingTranspose d (0 : projectiveDualObj d (X.X q.val.2) ⟶ X.X q.val.1) = 0
      rw [pairingTranspose_zero, smul_zero]
    map_add' p q := by
      funext t
      let a : GradingIndex r := ⟨(t.val.2,t.val.1), by have h := t.property; dsimp at h ⊢; omega⟩
      change orientationSign (t.val.1*t.val.2) • pairingTranspose d (p a + q a) =
        orientationSign (t.val.1*t.val.2) • pairingTranspose d (p a) +
        orientationSign (t.val.1*t.val.2) • pairingTranspose d (q a)
      rw [pairingTranspose_add, smul_add] }

def pairingChainMap (X : ProjectiveChain (C := C)) (n : ℤ) (p : GradedPairing d X n)
    (hp : pairingBoundary d X n p = 0) : projectiveDualChain d n X ⟶ X where
  f i := p ⟨(n-i,i), by dsimp; omega⟩
  comm' i j hij := by
    have orientationSign_sq (i : ℤ) : orientationSign i * orientationSign i = 1 := by
      unfold orientationSign
      split <;> norm_num
    have orientationSign_succ (i : ℤ) : orientationSign (i+1) = -orientationSign i := by
      by_cases h : Even i <;> simp [orientationSign, h]
    change j+1 = i at hij
    subst i
    have hb := congrFun hp (⟨(n-(j+1),j), by dsimp; omega⟩ : GradingIndex (n-1))
    change projectiveAdjoint d (X.d (n-(j+1)+1) (n-(j+1))) ≫
      p ⟨(n-(j+1)+1,j), by dsimp; omega⟩ +
        orientationSign (n-(j+1)) •
          (p ⟨(n-(j+1),j+1), by dsimp; omega⟩ ≫ X.d (j+1) j) = 0 at hb
    have hs := congrArg (fun z => orientationSign (n-(j+1)) • z) hb
    rw [smul_add, smul_smul, orientationSign_sq, one_smul, smul_zero] at hs
    have h := eq_neg_of_add_eq_zero_right hs
    change p ⟨(n-(j+1),j+1), by dsimp; omega⟩ ≫ X.d (j+1) j =
      (orientationSign (n-(j+1)+1) • projectiveAdjoint d (X.d (n-j) (n-(j+1)))) ≫
        p ⟨(n-j,j), by dsimp; omega⟩
    rw [zsmul_comp, orientationSign_succ, neg_smul]
    let goal (k : {k : ℤ // k+j=n}) : Prop :=
      p ⟨(n-(j+1),j+1), by dsimp; omega⟩ ≫ X.d (j+1) j =
        -(orientationSign (n-(j+1)) • (projectiveAdjoint d (X.d k.val (n-(j+1))) ≫
          p ⟨(k.val,j), k.property⟩))
    have hv : (⟨n-(j+1)+1, by omega⟩ : {k : ℤ // k+j=n}) = ⟨n-j, by omega⟩ := by
      apply Subtype.ext
      dsimp
      omega
    exact (congrArg goal hv).mp h

structure SymmetricStructure (X : ProjectiveChain (C := C)) (n : ℤ) where
  leading : GradedPairing d X n
  higher : (s : ℕ) → GradedPairing d X (n + (s+1 : ℕ))
  leadingCycle : pairingBoundary d X n leading = 0
  firstBoundary : ∀ q : GradingIndex n,
    pairingBoundary d X (n+1) (higher 0) ⟨q.val, by have _h:=q.property; omega⟩ =
      leading q - gradedTranspose d X n leading q
  higherBoundary : ∀ (s : ℕ) (q : GradingIndex (n+(s+1 : ℕ))),
    pairingBoundary d X (n+(s+2 : ℕ)) (higher (s+1))
      ⟨q.val, by have _h:=q.property; omega⟩ =
        higher s q + orientationSign ((s+2 : ℕ) : ℤ) • gradedTranspose d X (n+(s+1 : ℕ)) (higher s) q

def SymmetricStructure.chainMap {X : ProjectiveChain (C := C)} {n : ℤ}
    (p : SymmetricStructure d X n) : projectiveDualChain d n X ⟶ X :=
  pairingChainMap d X n p.leading p.leadingCycle

structure SymmetricPoincareComplex (n : ℤ) where
  chain : ProjectiveChain (C := C)
  bounded : boundedProjectiveChain chain
  structureData : SymmetricStructure d chain n
  homotopyInverse : chain ⟶ projectiveDualChain d n chain
  formInv : Homotopy (structureData.chainMap d ≫ homotopyInverse) (𝟙 (projectiveDualChain d n chain))
  invForm : Homotopy (homotopyInverse ≫ structureData.chainMap d) (𝟙 chain)

def pushPairing {X Y : ProjectiveChain (C := C)} (f : X ⟶ Y) (r : ℤ) :
    GradedPairing d X r →+ GradedPairing d Y r where
  toFun p q := projectiveAdjoint d (f.f q.val.1) ≫ p q ≫ f.f q.val.2
  map_zero' := by
    funext q
    change projectiveAdjoint d (f.f q.val.1) ≫
      (0 : projectiveDualObj d (X.X q.val.1) ⟶ X.X q.val.2) ≫ f.f q.val.2 = 0
    simp only [zero_comp, comp_zero]
  map_add' p q := by
    funext t
    change projectiveAdjoint d (f.f t.val.1) ≫ (p t + q t) ≫ f.f t.val.2 =
      projectiveAdjoint d (f.f t.val.1) ≫ p t ≫ f.f t.val.2 +
      projectiveAdjoint d (f.f t.val.1) ≫ q t ≫ f.f t.val.2
    rw [add_comp, comp_add]

structure RelativeSymmetricStructure {X Y : ProjectiveChain (C := C)}
    (f : X ⟶ Y) (n : ℤ) where
  boundaryStructure : SymmetricStructure d X (n-1)
  leading : GradedPairing d Y n
  higher : (s : ℕ) → GradedPairing d Y (n+(s+1 : ℕ))
  leadingBoundary : pairingBoundary d Y n leading = pushPairing d f (n-1) boundaryStructure.leading
  firstBoundary : ∀ q : GradingIndex n,
    pairingBoundary d Y (n+1) (higher 0) ⟨q.val, by have _h := q.property; omega⟩ =
      pushPairing d f ((n-1)+1) (boundaryStructure.higher 0) ⟨q.val, by have _h:=q.property; omega⟩ +
        - (leading q - gradedTranspose d Y n leading q)
  higherBoundary : ∀ (s : ℕ) (q : GradingIndex (n+(s+1 : ℕ))),
    pairingBoundary d Y (n+(s+2 : ℕ)) (higher (s+1)) ⟨q.val, by have _h:=q.property; omega⟩ =
      pushPairing d f ((n-1)+(s+2 : ℕ)) (boundaryStructure.higher (s+1))
        ⟨q.val, by have _h:=q.property; omega⟩ +
      - (higher s q + orientationSign ((s+2 : ℕ) : ℤ) • gradedTranspose d Y (n+(s+1 : ℕ)) (higher s) q)

def RelativeSymmetricStructure.relativeComponent [HasFiniteBiproducts C]
    {X Y : ProjectiveChain (C := C)} {f : X ⟶ Y} {n : ℤ}
    (s : RelativeSymmetricStructure d f n) (i : ℤ) :
    (projectiveDualChain d n Y).X i ⟶ (HomologicalComplex.homotopyCofiber f).X i :=
  (orientationSign (n-i+1) • (projectiveAdjoint d (f.f (n-i)) ≫
    s.boundaryStructure.leading ⟨(n-i,i-1), by dsimp; omega⟩)) ≫
      HomologicalComplex.homotopyCofiber.inlX f (i-1) i (by change i-1+1=i; omega) +
    s.leading ⟨(n-i,i), by dsimp; omega⟩ ≫ HomologicalComplex.homotopyCofiber.inrX f i

structure SymmetricPoincarePair [HasFiniteBiproducts C] (n : ℤ) where
  boundaryChain : ProjectiveChain (C := C)
  chain : ProjectiveChain (C := C)
  boundaryBounded : boundedProjectiveChain boundaryChain
  bounded : boundedProjectiveChain chain
  inclusion : boundaryChain ⟶ chain
  relativeStructure : RelativeSymmetricStructure d inclusion n
  boundaryInverse : boundaryChain ⟶ projectiveDualChain d (n-1) boundaryChain
  boundaryFormInv : Homotopy (relativeStructure.boundaryStructure.chainMap d ≫ boundaryInverse)
    (𝟙 (projectiveDualChain d (n-1) boundaryChain))
  boundaryInvForm : Homotopy (boundaryInverse ≫ relativeStructure.boundaryStructure.chainMap d) (𝟙 boundaryChain)
  relativeForm : projectiveDualChain d n chain ⟶ HomologicalComplex.homotopyCofiber inclusion
  relativeFormula : ∀ i, relativeForm.f i = relativeStructure.relativeComponent d i
  relativeInverse : HomologicalComplex.homotopyCofiber inclusion ⟶ projectiveDualChain d n chain
  relativeFormInv : Homotopy (relativeForm ≫ relativeInverse) (𝟙 (projectiveDualChain d n chain))
  relativeInvForm : Homotopy (relativeInverse ≫ relativeForm) (𝟙 (HomologicalComplex.homotopyCofiber inclusion))

def SymmetricPoincarePair.boundary [HasFiniteBiproducts C] {n : ℤ}
    (p : SymmetricPoincarePair d n) : SymmetricPoincareComplex d (n-1) where
  chain := p.boundaryChain
  bounded := p.boundaryBounded
  structureData := p.relativeStructure.boundaryStructure
  homotopyInverse := p.boundaryInverse
  formInv := p.boundaryFormInv
  invForm := p.boundaryInvForm

def nullCobordant [HasFiniteBiproducts C] {n : ℤ} (p : SymmetricPoincareComplex d (n-1)) : Prop :=
  ∃ q : SymmetricPoincarePair d n, q.boundary d = p

def structureHomotopic {X : ProjectiveChain (C := C)} {n : ℤ}
    (p q : SymmetricStructure d X n) : Prop :=
  ∃ (leading : GradedPairing d X (n+1))
    (higher : (s : ℕ) → GradedPairing d X (n+(s+2 : ℕ))),
    (∀ t : GradingIndex n,
      pairingBoundary d X (n+1) leading ⟨t.val, by have _h:=t.property; omega⟩ = q.leading t - p.leading t) ∧
    (∀ t : GradingIndex (n+1),
      pairingBoundary d X (n+2) (higher 0) ⟨t.val, by have _h:=t.property; omega⟩ =
        q.higher 0 t - p.higher 0 t - (leading t - gradedTranspose d X (n+1) leading t)) ∧
    (∀ (s : ℕ) (t : GradingIndex (n+(s+2 : ℕ))),
      pairingBoundary d X (n+(s+3 : ℕ)) (higher (s+1)) ⟨t.val, by have _h:=t.property; omega⟩ =
        q.higher (s+1) t - p.higher (s+1) t -
        (higher s t + orientationSign ((s+2 : ℕ) : ℤ) •
          gradedTranspose d X (n+(s+2 : ℕ)) (higher s) t))

def pushSymmetricStructure {X Y : ProjectiveChain (C := C)} (f : X ⟶ Y) {n : ℤ}
    (p : SymmetricStructure d X n) : SymmetricStructure d Y n := by
  have projectiveAdjoint_comp {P Q R : Karoubi C} (f : P ⟶ Q) (g : Q ⟶ R) :
      projectiveAdjoint d (f ≫ g) = projectiveAdjoint d g ≫ projectiveAdjoint d f := by
    apply Karoubi.hom_ext
    exact d.adj_comp f.f g.f

  have pairingTranspose_comp {P Q R : Karoubi C} (f : projectiveDualObj d P ⟶ Q) (g : Q ⟶ R) :
      pairingTranspose d (f ≫ g) = projectiveAdjoint d g ≫ pairingTranspose d f := by
    apply Karoubi.hom_ext
    exact d.adj_comp _ _

  have pairingTranspose_adjoint_comp {P Q R : Karoubi C} (f : P ⟶ Q)
      (g : projectiveDualObj d P ⟶ R) :
      pairingTranspose d (projectiveAdjoint d f ≫ g) = pairingTranspose d g ≫ f := by
    apply Karoubi.hom_ext
    let F : P.X ⟶ Q.X := f.f
    let G : P.X ⟶ R.X := g.f
    change d.adj Q.X R.X (d.adj P.X Q.X F ≫ G) = d.adj P.X R.X G ≫ F
    rw [d.adj_comp (d.adj P.X Q.X F) G, d.adj_adj F]

  have pushPairing_boundary {X Y : ProjectiveChain (C := C)} (f : X ⟶ Y) (r : ℤ)
      (p : GradedPairing d X r) :
      pairingBoundary d Y r (pushPairing d f r p) =
        pushPairing d f (r-1) (pairingBoundary d X r p) := by
    funext q
    obtain ⟨⟨i,j⟩,h⟩ := q
    dsimp at h
    let a : GradingIndex r := ⟨(i+1,j),by dsimp; omega⟩
    let b : GradingIndex r := ⟨(i,j+1),by dsimp; omega⟩
    change projectiveAdjoint d (Y.d (i+1) i) ≫
      (projectiveAdjoint d (f.f (i+1)) ≫ p a ≫ f.f j) +
      orientationSign i • ((projectiveAdjoint d (f.f i) ≫ p b ≫ f.f (j+1)) ≫ Y.d (j+1) j) =
      projectiveAdjoint d (f.f i) ≫
        (projectiveAdjoint d (X.d (i+1) i) ≫ p a +
          orientationSign i • (p b ≫ X.d (j+1) j)) ≫ f.f j
    rw [← Category.assoc, ← projectiveAdjoint_comp, f.comm, projectiveAdjoint_comp]
    simp only [Category.assoc, f.comm, add_comp, comp_add, zsmul_comp, comp_zsmul]

  have pushPairing_transpose {X Y : ProjectiveChain (C := C)} (f : X ⟶ Y) (r : ℤ)
      (p : GradedPairing d X r) :
      gradedTranspose d Y r (pushPairing d f r p) =
        pushPairing d f r (gradedTranspose d X r p) := by
    funext q
    obtain ⟨⟨i,j⟩,h⟩ := q
    dsimp at h
    let a : GradingIndex r := ⟨(j,i),by dsimp; omega⟩
    change orientationSign (i*j) •
      pairingTranspose d (projectiveAdjoint d (f.f j) ≫ p a ≫ f.f i) =
      projectiveAdjoint d (f.f i) ≫ (orientationSign (i*j) • pairingTranspose d (p a)) ≫ f.f j
    rw [pairingTranspose_adjoint_comp, pairingTranspose_comp, zsmul_comp, comp_zsmul, Category.assoc]
  exact {
    leading := pushPairing d f n p.leading
    higher s := pushPairing d f (n+(s+1 : ℕ)) (p.higher s)
    leadingCycle := by rw [pushPairing_boundary, p.leadingCycle, map_zero]
    firstBoundary q := by
      change pairingBoundary d Y (n+1) (pushPairing d f (n+1) (p.higher 0))
        ⟨q.val, by have _h:=q.property; omega⟩ = _
      rw [pushPairing_boundary, pushPairing_transpose]
      change projectiveAdjoint d (f.f q.val.1) ≫
        (pairingBoundary d X (n+1) (p.higher 0) ⟨q.val, by have _h:=q.property; omega⟩) ≫ f.f q.val.2 =
        (projectiveAdjoint d (f.f q.val.1) ≫ p.leading q ≫ f.f q.val.2) -
        (projectiveAdjoint d (f.f q.val.1) ≫ gradedTranspose d X n p.leading q ≫ f.f q.val.2)
      rw [p.firstBoundary, sub_comp, comp_sub]
    higherBoundary s q := by
      rw [pushPairing_boundary, pushPairing_transpose]
      change projectiveAdjoint d (f.f q.val.1) ≫
        (pairingBoundary d X (n+(s+2 : ℕ)) (p.higher (s+1))
          ⟨q.val, by have _h:=q.property; omega⟩) ≫ f.f q.val.2 =
        (projectiveAdjoint d (f.f q.val.1) ≫ p.higher s q ≫ f.f q.val.2) +
        orientationSign ((s+2 : ℕ) : ℤ) •
          (projectiveAdjoint d (f.f q.val.1) ≫ gradedTranspose d X (n+(s+1 : ℕ)) (p.higher s) q ≫ f.f q.val.2)
      rw [p.higherBoundary, add_comp, zsmul_comp, comp_add, comp_zsmul] }

def addSymmetricStructures {X : ProjectiveChain (C := C)} {n : ℤ}
    (p q : SymmetricStructure d X n) : SymmetricStructure d X n where
  leading := p.leading + q.leading
  higher s := p.higher s + q.higher s
  leadingCycle := by rw [map_add, p.leadingCycle, q.leadingCycle, add_zero]
  firstBoundary t := by
    rw [map_add, map_add]
    let a : GradingIndex (n+1-1) := ⟨t.val, by have _h:=t.property; omega⟩
    change pairingBoundary d X (n+1) (p.higher 0) a +
      pairingBoundary d X (n+1) (q.higher 0) a =
      p.leading t + q.leading t - (gradedTranspose d X n p.leading t + gradedTranspose d X n q.leading t)
    rw [p.firstBoundary, q.firstBoundary]
    abel
  higherBoundary s t := by
    rw [map_add, map_add]
    let a : GradingIndex (n+(s+2 : ℕ)-1) := ⟨t.val, by have _h:=t.property; omega⟩
    change pairingBoundary d X (n+(s+2 : ℕ)) (p.higher (s+1)) a +
      pairingBoundary d X (n+(s+2 : ℕ)) (q.higher (s+1)) a =
      p.higher s t + q.higher s t + orientationSign ((s+2 : ℕ) : ℤ) •
        (gradedTranspose d X (n+(s+1 : ℕ)) (p.higher s) t + gradedTranspose d X (n+(s+1 : ℕ)) (q.higher s) t)
    rw [p.higherBoundary, q.higherBoundary, smul_add]
    abel

def SymmetricPoincareComplex.equivalent {n : ℤ} (p q : SymmetricPoincareComplex d n) : Prop :=
  ∃ (e : HomotopyEquiv p.chain q.chain),
    structureHomotopic d (pushSymmetricStructure d e.hom p.structureData) q.structureData

def SymmetricPoincareComplex.orthogonalSum {n : ℤ} (p q r : SymmetricPoincareComplex d n) : Prop :=
  ∃ (i : p.chain ⟶ r.chain) (j : q.chain ⟶ r.chain)
    (π : r.chain ⟶ p.chain) (ρ : r.chain ⟶ q.chain),
    i ≫ π = 𝟙 p.chain ∧ j ≫ ρ = 𝟙 q.chain ∧ i ≫ ρ = 0 ∧ j ≫ π = 0 ∧
    π ≫ i + ρ ≫ j = 𝟙 r.chain ∧
      structureHomotopic d
        (addSymmetricStructures d (pushSymmetricStructure d i p.structureData)
          (pushSymmetricStructure d j q.structureData)) r.structureData

inductive SymmetricLRelation [HasFiniteBiproducts C] (n : ℤ) :
    FreeAbelianGroup (SymmetricPoincareComplex d n) → Prop
  | equivalence (p q : SymmetricPoincareComplex d n) (e : p.equivalent d q) :
      SymmetricLRelation n (FreeAbelianGroup.of p - FreeAbelianGroup.of q)
  | sum (p q r : SymmetricPoincareComplex d n) (hs : p.orthogonalSum d q r) :
      SymmetricLRelation n (FreeAbelianGroup.of r - FreeAbelianGroup.of p - FreeAbelianGroup.of q)
  | boundary (p : SymmetricPoincareComplex d n)
      (hp : nullCobordant d (show SymmetricPoincareComplex d (n+1-1) from
        cast (congrArg (SymmetricPoincareComplex d) (by omega : n=n+1-1)) p)) :
      SymmetricLRelation n (FreeAbelianGroup.of p)

def symmetricLRelations [HasFiniteBiproducts C] (n : ℤ) :
    AddSubgroup (FreeAbelianGroup (SymmetricPoincareComplex d n)) :=
  AddSubgroup.closure {x | SymmetricLRelation d n x}

abbrev ProjectiveSymmetricL [HasFiniteBiproducts C] (n : ℤ) :=
  FreeAbelianGroup (SymmetricPoincareComplex d n) ⧸ symmetricLRelations d n

def symmetricLClass [HasFiniteBiproducts C] {n : ℤ} (p : SymmetricPoincareComplex d n) :
    ProjectiveSymmetricL d n := QuotientAddGroup.mk' _ (FreeAbelianGroup.of p)

end AdditiveAdjoint

end Novikov
