module

public import Novikov.InducedSpectrum
public import Mathlib.Algebra.Category.Grp.Preadditive

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents
open scoped Classical

namespace Novikov

universe u v

namespace AdditiveAdjoint

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)

def pairingDifferential (X : ProjectiveChain (C := C)) (n : ℤ) :
    GradedPairing d X (n+1) →+ GradedPairing d X n where
  toFun p q := pairingBoundary d X (n+1) p ⟨q.val, by have _h:=q.property; omega⟩
  map_zero' := by
    funext q
    rw [map_zero]
    rfl
  map_add' p q := by
    funext t
    rw [map_add]
    rfl

theorem pairingDifferential_sq (X : ProjectiveChain (C := C)) (n : ℤ)
    (p : GradedPairing d X (n+1+1)) :
    pairingDifferential d X n (pairingDifferential d X (n+1) p) = 0 := by
  funext t
  exact congrFun (pairingBoundary_sq d X (n+1+1) p) ⟨t.val, by have _h:=t.property; omega⟩

def pairingChainComplex (X : ProjectiveChain (C := C)) :
    ChainComplex AddCommGrpCat ℤ :=
  ChainComplex.of (fun n => AddCommGrpCat.of (GradedPairing d X n))
    (fun n => AddCommGrpCat.ofHom (pairingDifferential d X n)) (by
      intro n
      refine ConcreteCategory.hom_ext _ _ (fun p => ?_)
      exact pairingDifferential_sq d X n p)

theorem pairingDifferential_transpose (X : ProjectiveChain (C := C)) (n : ℤ)
    (p : GradedPairing d X (n+1)) :
    pairingDifferential d X n (gradedTranspose d X (n+1) p) =
      gradedTranspose d X n (pairingDifferential d X n p) := by
  funext t
  exact congrFun (pairingBoundary_transpose d X (n+1) p)
    ⟨t.val, by have _h:=t.property; omega⟩

def pairingTransposeChainMap (X : ProjectiveChain (C := C)) :
    pairingChainComplex d X ⟶ pairingChainComplex d X :=
  ChainComplex.ofHom (fun n => AddCommGrpCat.ofHom (gradedTranspose d X n)) (by
    intro n
    simp only [pairingChainComplex, ChainComplex.of_d]
    refine ConcreteCategory.hom_ext _ _ (fun p => ?_)
    exact pairingDifferential_transpose d X n p)

theorem pairingTransposeChainMap_sq (X : ProjectiveChain (C := C)) :
    pairingTransposeChainMap d X ≫ pairingTransposeChainMap d X = 𝟙 (pairingChainComplex d X) := by
  apply HomologicalComplex.Hom.ext
  funext n
  refine ConcreteCategory.hom_ext _ _ (fun p => ?_)
  exact gradedTranspose_sq d X n p

end AdditiveAdjoint

namespace SymmetricResolution

open AdditiveAdjoint

def cyclicSwap : (ℤ × ℤ) →+ (ℤ × ℤ) where
  toFun p := (p.2,p.1)
  map_zero' := rfl
  map_add' _ _ := rfl

def differential (n : ℕ) : (ℤ × ℤ) →+ (ℤ × ℤ) :=
  AddMonoidHom.id _ + orientationSign ((n+1 : ℕ) : ℤ) • cyclicSwap

theorem differential_apply (n : ℕ) (p : ℤ × ℤ) :
    differential n p =
      (p.1 + orientationSign ((n+1 : ℕ) : ℤ) * p.2,
       p.2 + orientationSign ((n+1 : ℕ) : ℤ) * p.1) := by
  rcases p with ⟨a,b⟩
  rfl

theorem differential_sq (n : ℕ) (p : ℤ × ℤ) : differential n (differential (n+1) p) = 0 := by
  rw [differential_apply, differential_apply]
  have he : orientationSign ((n+1+1 : ℕ) : ℤ) = -orientationSign ((n+1 : ℕ) : ℤ) := by
    rw [show ((n+1+1 : ℕ) : ℤ) = ((n+1 : ℕ) : ℤ)+1 by push_cast; omega, orientationSign_succ]
  rw [he]
  have hm (a : ℤ) : orientationSign ((n+1 : ℕ) : ℤ) * (-orientationSign ((n+1 : ℕ) : ℤ) * a) = -a := by
    rw [← mul_assoc, mul_neg, orientationSign_sq, neg_mul, one_mul]
  apply Prod.ext
  · change p.1 + -orientationSign ((n+1 : ℕ) : ℤ) * p.2 +
      orientationSign ((n+1 : ℕ) : ℤ) * (p.2 + -orientationSign ((n+1 : ℕ) : ℤ) * p.1) = 0
    rw [mul_add, hm]
    ring
  · change p.2 + -orientationSign ((n+1 : ℕ) : ℤ) * p.1 +
      orientationSign ((n+1 : ℕ) : ℤ) * (p.1 + -orientationSign ((n+1 : ℕ) : ℤ) * p.2) = 0
    rw [mul_add, hm]
    ring

def chainComplex : ChainComplex AddCommGrpCat ℕ :=
  ChainComplex.of (fun _ => AddCommGrpCat.of (ℤ × ℤ))
    (fun n => AddCommGrpCat.ofHom (differential n)) (by
      intro n
      refine ConcreteCategory.hom_ext _ _ (fun p => ?_)
      exact differential_sq n p)

def augmentation : (ℤ × ℤ) →+ ℤ where
  toFun p := p.1+p.2
  map_zero' := rfl
  map_add' p q := by dsimp; abel

theorem augmentation_differential (p : ℤ × ℤ) : augmentation (differential 0 p) = 0 := by
  rw [differential_apply]
  have hs : orientationSign (1 : ℤ) = -1 := by norm_num [orientationSign]
  change p.1 + orientationSign 1 * p.2 + (p.2+orientationSign 1 * p.1) = 0
  rw [hs]
  ring

theorem augmentation_exact {p : ℤ × ℤ} (hp : augmentation p = 0) :
    ∃ q : ℤ × ℤ, differential 0 q = p := by
  refine ⟨(p.1,0),?_⟩
  rw [differential_apply]
  have hs : orientationSign (1 : ℤ) = -1 := by norm_num [orientationSign]
  rw [show ((0+1 : ℕ) : ℤ)=1 by norm_num, hs]
  change p.1+p.2=0 at hp
  apply Prod.ext
  · simp
  · change 0 + -1 * p.1 = p.2
    linarith

theorem differential_exact (n : ℕ) {p : ℤ × ℤ} (hp : differential n p = 0) :
    ∃ q : ℤ × ℤ, differential (n+1) q = p := by
  refine ⟨(p.1,0),?_⟩
  rw [differential_apply] at hp ⊢
  have hh := congrArg Prod.snd hp
  change p.2 + orientationSign ((n+1 : ℕ) : ℤ) * p.1 = 0 at hh
  have he : orientationSign ((n+1+1 : ℕ) : ℤ) = -orientationSign ((n+1 : ℕ) : ℤ) := by
    rw [show ((n+1+1 : ℕ) : ℤ)=((n+1 : ℕ) : ℤ)+1 by push_cast; omega, orientationSign_succ]
  rw [he]
  apply Prod.ext
  · simp
  · change 0 + (-orientationSign ((n+1 : ℕ) : ℤ))*p.1 = p.2
    linarith

theorem augmentation_surjective : Function.Surjective augmentation := fun n => ⟨(n,0),add_zero n⟩

theorem differential_swap (n : ℕ) (p : ℤ × ℤ) :
    differential n (cyclicSwap p) = cyclicSwap (differential n p) := by
  rw [differential_apply,differential_apply]
  rfl

def liftedDifferential (n : ℕ) : ULift.{v} (ℤ × ℤ) →+ ULift.{v} (ℤ × ℤ) where
  toFun p := ⟨differential n p.down⟩
  map_zero' := by apply ULift.ext; exact map_zero _
  map_add' p q := by apply ULift.ext; exact map_add _ _ _

def liftedChainComplex : ChainComplex AddCommGrpCat.{v} ℕ :=
  ChainComplex.of (fun _ => AddCommGrpCat.of (ULift.{v} (ℤ × ℤ)))
    (fun n => AddCommGrpCat.ofHom (liftedDifferential n)) (by
      intro n
      refine ConcreteCategory.hom_ext _ _ (fun p => ?_)
      apply ULift.ext
      exact differential_sq n p.down)

def liftedSwap : ULift.{v} (ℤ × ℤ) →+ ULift.{v} (ℤ × ℤ) where
  toFun p := ⟨cyclicSwap p.down⟩
  map_zero' := rfl
  map_add' _ _ := rfl

end SymmetricResolution

namespace AdditiveAdjoint

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)

def equivariantPairingMap {X : ProjectiveChain (C := C)} {r : ℤ} (p : GradedPairing d X r) :
    (ℤ × ℤ) →+ GradedPairing d X r where
  toFun a := a.1 • p + a.2 • gradedTranspose d X r p
  map_zero' := by change (0 : ℤ) • p + (0 : ℤ) • gradedTranspose d X r p = 0; rw [zero_smul, zero_smul, add_zero]
  map_add' a b := by
    change (a.1+b.1) • p + (a.2+b.2) • gradedTranspose d X r p =
      (a.1 • p + a.2 • gradedTranspose d X r p) + (b.1 • p + b.2 • gradedTranspose d X r p)
    rw [add_smul, add_smul]
    abel

theorem equivariantPairingMap_unit {X : ProjectiveChain (C := C)} {r : ℤ}
    (p : GradedPairing d X r) : equivariantPairingMap d p (1,0) = p := by
  change (1 : ℤ) • p + (0 : ℤ) • gradedTranspose d X r p = p
  rw [one_smul,zero_smul,add_zero]

theorem equivariantPairingMap_swap {X : ProjectiveChain (C := C)} {r : ℤ}
    (p : GradedPairing d X r) (a : ℤ × ℤ) :
    gradedTranspose d X r (equivariantPairingMap d p a) =
      equivariantPairingMap d p (SymmetricResolution.cyclicSwap a) := by
  change gradedTranspose d X r (a.1 • p + a.2 • gradedTranspose d X r p) =
    a.2 • p + a.1 • gradedTranspose d X r p
  rw [map_add, map_zsmul, map_zsmul, gradedTranspose_sq, add_comm]

theorem equivariantPairingMap_character {X : ProjectiveChain (C := C)} {r : ℤ}
    (f : (ℤ × ℤ) →+ GradedPairing d X r)
    (h : ∀ a, gradedTranspose d X r (f a) = f (SymmetricResolution.cyclicSwap a)) :
    equivariantPairingMap d (f (1,0)) = f := by
  apply AddMonoidHom.ext
  intro a
  have ha : a.1 • ((1,0) : ℤ × ℤ) + a.2 • ((0,1) : ℤ × ℤ) = a := by
    apply Prod.ext <;> simp
  have hb := congrArg f ha
  rw [map_add,map_zsmul,map_zsmul] at hb
  change a.1 • f (1,0) + a.2 • gradedTranspose d X r (f (1,0)) = f a
  rw [h]
  exact hb

theorem equivariantPairingMap_boundary {X : ProjectiveChain (C := C)} {r : ℤ}
    (p : GradedPairing d X r) (a : ℤ × ℤ) :
    pairingBoundary d X r (equivariantPairingMap d p a) =
      equivariantPairingMap d (pairingBoundary d X r p) a := by
  change pairingBoundary d X r (a.1 • p + a.2 • gradedTranspose d X r p) =
    a.1 • pairingBoundary d X r p + a.2 • gradedTranspose d X (r-1) (pairingBoundary d X r p)
  rw [map_add,map_zsmul,map_zsmul,pairingBoundary_transpose]

theorem equivariantPairingMap_alternating {X : ProjectiveChain (C := C)} {r : ℤ}
    (p : GradedPairing d X r) (n : ℕ) (a : ℤ × ℤ) :
    equivariantPairingMap d (p + orientationSign ((n+1 : ℕ) : ℤ) • gradedTranspose d X r p) a =
      equivariantPairingMap d p (SymmetricResolution.differential n a) := by
  rw [SymmetricResolution.differential_apply]
  change a.1 • (p + orientationSign ((n+1 : ℕ) : ℤ) • gradedTranspose d X r p) +
    a.2 • gradedTranspose d X r (p + orientationSign ((n+1 : ℕ) : ℤ) • gradedTranspose d X r p) =
    (a.1 + orientationSign ((n+1 : ℕ) : ℤ)*a.2) • p +
    (a.2 + orientationSign ((n+1 : ℕ) : ℤ)*a.1) • gradedTranspose d X r p
  rw [map_add,map_zsmul,gradedTranspose_sq,smul_add,smul_add,smul_smul,smul_smul,add_smul,add_smul]
  rw [mul_comm a.1 (orientationSign ((n+1 : ℕ) : ℤ)), mul_comm a.2 (orientationSign ((n+1 : ℕ) : ℤ))]
  abel

def pairingGradeMap (X : ProjectiveChain (C := C)) {r s : ℤ} (h : r=s) :
    GradedPairing d X r →+ GradedPairing d X s where
  toFun p q := p ⟨q.val, h.symm ▸ q.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem pairingGradeMap_equivariant {X : ProjectiveChain (C := C)} {r s : ℤ} (h : r=s)
    (p : GradedPairing d X r) (a : ℤ × ℤ) :
    pairingGradeMap d X h (equivariantPairingMap d p a) =
      equivariantPairingMap d (pairingGradeMap d X h p) a := by
  subst s
  rfl

structure ResolutionSymmetricStructure (X : ProjectiveChain (C := C)) (n : ℤ) where
  leading : (ℤ × ℤ) →+ GradedPairing d X n
  higher : ∀ s : ℕ, (ℤ × ℤ) →+ GradedPairing d X (n+(s+1 : ℕ))
  leadingEquivariant : ∀ a, gradedTranspose d X n (leading a) = leading (SymmetricResolution.cyclicSwap a)
  higherEquivariant : ∀ s a, gradedTranspose d X (n+(s+1 : ℕ)) (higher s a) = higher s (SymmetricResolution.cyclicSwap a)
  leadingCycle : ∀ a, pairingBoundary d X n (leading a) = 0
  firstBoundary : ∀ (a : ℤ × ℤ) (t : GradingIndex n),
    pairingBoundary d X (n+1) (higher 0 a) ⟨t.val, by have _h:=t.property; omega⟩ =
      leading (SymmetricResolution.differential 0 a) t
  higherBoundary : ∀ (s : ℕ) (a : ℤ × ℤ) (t : GradingIndex (n+(s+1 : ℕ))),
    pairingBoundary d X (n+(s+2 : ℕ)) (higher (s+1) a) ⟨t.val, by have _h:=t.property; omega⟩ =
      higher s (SymmetricResolution.differential (s+1) a) t

def symmetricStructureToResolution {X : ProjectiveChain (C := C)} {n : ℤ} (p : SymmetricStructure d X n) :
    ResolutionSymmetricStructure d X n where
  leading := equivariantPairingMap d p.leading
  higher s := equivariantPairingMap d (p.higher s)
  leadingEquivariant := equivariantPairingMap_swap d p.leading
  higherEquivariant s := equivariantPairingMap_swap d (p.higher s)
  leadingCycle a := by
    rw [equivariantPairingMap_boundary, p.leadingCycle]
    change a.1 • (0 : GradedPairing d X (n-1)) + a.2 • gradedTranspose d X (n-1) 0 = 0
    rw [map_zero,smul_zero,smul_zero,add_zero]
  firstBoundary a t := by
    let e : n+1-1=n := by omega
    have hb : pairingGradeMap d X e (pairingBoundary d X (n+1) (p.higher 0)) =
        p.leading + orientationSign (1 : ℤ) • gradedTranspose d X n p.leading := by
      funext t
      change pairingBoundary d X (n+1) (p.higher 0) ⟨t.val, e.symm ▸ t.property⟩ =
        p.leading t + orientationSign (1 : ℤ) • gradedTranspose d X n p.leading t
      rw [p.firstBoundary]
      have hs : orientationSign (1 : ℤ) = -1 := by norm_num [orientationSign]
      rw [hs, neg_one_smul]
      exact sub_eq_add_neg _ _
    have hh := equivariantPairingMap_alternating d p.leading 0 a
    change pairingGradeMap d X e (pairingBoundary d X (n+1) (equivariantPairingMap d (p.higher 0) a)) t = _
    rw [equivariantPairingMap_boundary, pairingGradeMap_equivariant, hb]
    exact congrFun hh t
  higherBoundary s a t := by
    let e : n+(s+2 : ℕ)-1=n+(s+1 : ℕ) := by omega
    have hb : pairingGradeMap d X e (pairingBoundary d X (n+(s+2 : ℕ)) (p.higher (s+1))) =
        p.higher s + orientationSign ((s+2 : ℕ) : ℤ) •
          gradedTranspose d X (n+(s+1 : ℕ)) (p.higher s) := by
      funext t
      exact p.higherBoundary s t
    have hh := equivariantPairingMap_alternating d (p.higher s) (s+1) a
    change pairingGradeMap d X e (pairingBoundary d X (n+(s+2 : ℕ))
      (equivariantPairingMap d (p.higher (s+1)) a)) t = _
    rw [equivariantPairingMap_boundary, pairingGradeMap_equivariant, hb]
    exact congrFun hh t

theorem resolutionDifferential_unit (n : ℕ) :
    SymmetricResolution.differential n (1,0) = (1, orientationSign ((n+1 : ℕ) : ℤ)) := by
  rw [SymmetricResolution.differential_apply]
  simp

theorem equivariantPairingMap_unit_scalar {X : ProjectiveChain (C := C)} {r : ℤ}
    (p : GradedPairing d X r) (c : ℤ) :
    equivariantPairingMap d p (1,c) = p + c • gradedTranspose d X r p := by
  change (1 : ℤ) • p + c • gradedTranspose d X r p = _
  rw [one_smul]

def resolutionToSymmetricStructure {X : ProjectiveChain (C := C)} {n : ℤ}
    (p : ResolutionSymmetricStructure d X n) : SymmetricStructure d X n where
  leading := p.leading (1,0)
  higher s := p.higher s (1,0)
  leadingCycle := p.leadingCycle (1,0)
  firstBoundary t := by
    rw [p.firstBoundary]
    have h := congrFun
      (DFunLike.congr_fun (equivariantPairingMap_character d p.leading p.leadingEquivariant).symm
        (SymmetricResolution.differential 0 (1,0))) t
    rw [h, resolutionDifferential_unit, equivariantPairingMap_unit_scalar]
    change p.leading (1,0) t + orientationSign (1 : ℤ) • gradedTranspose d X n (p.leading (1,0)) t = _
    have hs : orientationSign (1 : ℤ) = -1 := by norm_num [orientationSign]
    rw [hs, neg_one_smul]
    exact (sub_eq_add_neg _ _).symm
  higherBoundary s t := by
    rw [p.higherBoundary]
    have h := congrFun
      (DFunLike.congr_fun (equivariantPairingMap_character d (p.higher s) (p.higherEquivariant s)).symm
        (SymmetricResolution.differential (s+1) (1,0))) t
    rw [h, resolutionDifferential_unit, equivariantPairingMap_unit_scalar]
    rfl

theorem symmetricStructure_resolution_left {X : ProjectiveChain (C := C)} {n : ℤ}
    (p : SymmetricStructure d X n) :
    resolutionToSymmetricStructure d (symmetricStructureToResolution d p) = p := by
  apply Novikov.symmetricStructure_eq
  · exact equivariantPairingMap_unit d p.leading
  · funext s
    exact equivariantPairingMap_unit d (p.higher s)

theorem resolutionSymmetricStructure_ext {X : ProjectiveChain (C := C)} {n : ℤ}
    {p q : ResolutionSymmetricStructure d X n} (h₀ : p.leading=q.leading) (h₁ : p.higher=q.higher) :
    p=q := by
  cases p
  cases q
  dsimp at h₀ h₁
  subst_vars
  rfl

theorem symmetricStructure_resolution_right {X : ProjectiveChain (C := C)} {n : ℤ}
    (p : ResolutionSymmetricStructure d X n) :
    symmetricStructureToResolution d (resolutionToSymmetricStructure d p) = p := by
  apply resolutionSymmetricStructure_ext
  · exact equivariantPairingMap_character d p.leading p.leadingEquivariant
  · funext s
    exact equivariantPairingMap_character d (p.higher s) (p.higherEquivariant s)

def symmetricStructureResolutionEquiv (X : ProjectiveChain (C := C)) (n : ℤ) :
    SymmetricStructure d X n ≃ ResolutionSymmetricStructure d X n where
  toFun := symmetricStructureToResolution d
  invFun := resolutionToSymmetricStructure d
  left_inv := symmetricStructure_resolution_left d
  right_inv := symmetricStructure_resolution_right d

def shiftedPairingDifferential (X : ProjectiveChain (C := C)) (n : ℤ) (s : ℕ) :
    GradedPairing d X (n+(s+1 : ℕ)) →+ GradedPairing d X (n+s) :=
  (pairingGradeMap d X (show n+(s+1 : ℕ)-1=n+s by omega)).comp
    (pairingBoundary d X (n+(s+1 : ℕ)))

theorem shiftedPairingDifferential_sq (X : ProjectiveChain (C := C)) (n : ℤ) (s : ℕ)
    (p : GradedPairing d X (n+((s+1)+1 : ℕ))) :
    shiftedPairingDifferential d X n s (shiftedPairingDifferential d X n (s+1) p) = 0 := by
  funext t
  exact congrFun (pairingBoundary_sq d X (n+(s+2 : ℕ)) p)
    ⟨t.val, by have _h:=t.property; omega⟩

def shiftedPairingComplex (X : ProjectiveChain (C := C)) (n : ℤ) : ChainComplex AddCommGrpCat ℕ :=
  ChainComplex.of (fun s => AddCommGrpCat.of (GradedPairing d X (n+s)))
    (fun s => AddCommGrpCat.ofHom (shiftedPairingDifferential d X n s))
    (by intro s
        refine ConcreteCategory.hom_ext _ _ (fun p => ?_)
        exact shiftedPairingDifferential_sq d X n s p)

def shiftedPairingTransposeMap (X : ProjectiveChain (C := C)) (n : ℤ) :
    shiftedPairingComplex d X n ⟶ shiftedPairingComplex d X n :=
  ChainComplex.ofHom (fun s => AddCommGrpCat.ofHom (gradedTranspose d X (n+s))) (by
    intro s
    simp only [shiftedPairingComplex, ChainComplex.of_d]
    refine ConcreteCategory.hom_ext _ _ (fun p => ?_)
    funext t
    exact congrFun (pairingBoundary_transpose d X (n+(s+1 : ℕ)) p)
      ⟨t.val, by have _h:=t.property; omega⟩)

def resolutionComponentMap {X : ProjectiveChain (C := C)} {n : ℤ}
    (p : ResolutionSymmetricStructure d X n) (s : ℕ) : (ℤ × ℤ) →+ GradedPairing d X (n+s) :=
  match s with
  | 0 => (pairingGradeMap d X (show n=n+(0:ℕ) by omega)).comp p.leading
  | s+1 => p.higher s

def resolutionChainMap {X : ProjectiveChain (C := C)} {n : ℤ}
    (p : ResolutionSymmetricStructure d X n) : SymmetricResolution.liftedChainComplex.{v} ⟶ shiftedPairingComplex d X n :=
  ChainComplex.ofHom (fun s => AddCommGrpCat.ofHom ((resolutionComponentMap d p s).comp
    ({ toFun := ULift.down, map_zero' := rfl, map_add' := fun _ _ => rfl } : ULift.{v} (ℤ × ℤ) →+ ℤ × ℤ))) (by
    intro s
    simp only [SymmetricResolution.liftedChainComplex, shiftedPairingComplex, ChainComplex.of_d]
    refine ConcreteCategory.hom_ext _ _ (fun a => ?_)
    funext t
    cases s with
    | zero =>
      exact p.firstBoundary a.down ⟨t.val,by have _h:=t.property; omega⟩
    | succ s =>
      exact p.higherBoundary s a.down t)

def resolutionSwapChainMap : SymmetricResolution.liftedChainComplex.{v} ⟶ SymmetricResolution.liftedChainComplex.{v} :=
  ChainComplex.ofHom (fun _ => AddCommGrpCat.ofHom SymmetricResolution.liftedSwap) (by
    intro s
    simp only [SymmetricResolution.liftedChainComplex, ChainComplex.of_d]
    refine ConcreteCategory.hom_ext _ _ (fun a => ?_)
    apply ULift.ext
    exact SymmetricResolution.differential_swap s a.down)

theorem resolutionChainMap_equivariant {X : ProjectiveChain (C := C)} {n : ℤ}
    (p : ResolutionSymmetricStructure d X n) :
    resolutionChainMap d p ≫ shiftedPairingTransposeMap d X n =
      resolutionSwapChainMap ≫ resolutionChainMap d p := by
  apply HomologicalComplex.Hom.ext
  funext s
  refine ConcreteCategory.hom_ext _ _ (fun a => ?_)
  funext t
  cases s with
  | zero =>
    exact congrFun (p.leadingEquivariant a.down) ⟨t.val,by have _h:=t.property; omega⟩
  | succ s =>
    exact congrFun (p.higherEquivariant s a.down) t

end AdditiveAdjoint

end Novikov
