module

public import Novikov.InducedSpectrum

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits

namespace Novikov

universe u v

section Half

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

def doubleAddHom (A : Type*) [AddCommGroup A] : A →+ A where
  toFun x := x+x
  map_zero' := by simp
  map_add' x y := by abel

def halfAddEquiv (h : Function.Bijective (fun x : A => x+x)) : A ≃+ A :=
  (AddEquiv.ofBijective (doubleAddHom A) h).symm

theorem halfAddEquiv_double (h : Function.Bijective (fun x : A => x+x)) (x : A) :
    halfAddEquiv h x + halfAddEquiv h x = x :=
  (AddEquiv.ofBijective (doubleAddHom A) h).apply_symm_apply x

theorem halfAddEquiv_natural (f : A →+ B) (hA : Function.Bijective (fun x : A => x+x))
    (hB : Function.Bijective (fun x : B => x+x)) (x : A) :
    f (halfAddEquiv hA x) = halfAddEquiv hB (f x) := by
  apply hB.injective
  change f (halfAddEquiv hA x) + f (halfAddEquiv hA x) = halfAddEquiv hB (f x) + halfAddEquiv hB (f x)
  rw [← map_add, halfAddEquiv_double, halfAddEquiv_double]

end Half

namespace AdditiveAdjoint

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)

def ProjectiveHomUniqueHalf : Prop :=
  ∀ P Q : Karoubi C, Function.Bijective (fun f : P ⟶ Q => f+f)

variable (H : ProjectiveHomUniqueHalf (C := C))

include H in
theorem gradedPairingUniqueHalf (X : ProjectiveChain (C := C)) (r : ℤ) :
    Function.Bijective (fun p : GradedPairing d X r => p+p) := by
  constructor
  · intro p q he
    funext t
    exact (H _ _).injective (congrFun he t)
  · intro p
    let q (t : GradingIndex r) := Classical.choose ((H _ _).surjective (p t))
    refine ⟨q,?_⟩
    funext t
    exact Classical.choose_spec ((H _ _).surjective (p t))

def halfPairing (X : ProjectiveChain (C := C)) (r : ℤ) : GradedPairing d X r ≃+ GradedPairing d X r :=
  halfAddEquiv (gradedPairingUniqueHalf d H X r)

theorem halfPairing_double (X : ProjectiveChain (C := C)) (r : ℤ) (p : GradedPairing d X r) :
    halfPairing d H X r p + halfPairing d H X r p = p :=
  halfAddEquiv_double (gradedPairingUniqueHalf d H X r) p

theorem pairingBoundary_half (X : ProjectiveChain (C := C)) (r : ℤ) (p : GradedPairing d X r) :
    pairingBoundary d X r (halfPairing d H X r p) =
      halfPairing d H X (r-1) (pairingBoundary d X r p) :=
  halfAddEquiv_natural (pairingBoundary d X r) _ _ p

theorem gradedTranspose_half (X : ProjectiveChain (C := C)) (r : ℤ) (p : GradedPairing d X r) :
    gradedTranspose d X r (halfPairing d H X r p) =
      halfPairing d H X r (gradedTranspose d X r p) :=
  halfAddEquiv_natural (gradedTranspose d X r) _ _ p

theorem halfPairing_apply (X : ProjectiveChain (C := C)) (r : ℤ) (p : GradedPairing d X r)
    (t : GradingIndex r) :
    halfPairing d H X r p t = halfAddEquiv (H _ _) (p t) := by
  apply (H _ _).injective
  change halfPairing d H X r p t + halfPairing d H X r p t =
    halfAddEquiv (H _ _) (p t) + halfAddEquiv (H _ _) (p t)
  rw [halfAddEquiv_double]
  exact congrFun (halfPairing_double d H X r p) t

def averagedLeading {X : ProjectiveChain (C := C)} {n : ℤ} (p : SymmetricStructure d X n) :
    GradedPairing d X n := halfPairing d H X n (p.leading + gradedTranspose d X n p.leading)

theorem averagedLeading_cycle {X : ProjectiveChain (C := C)} {n : ℤ} (p : SymmetricStructure d X n) :
    pairingBoundary d X n (averagedLeading d H p) = 0 := by
  unfold averagedLeading
  rw [pairingBoundary_half, map_add, pairingBoundary_transpose, p.leadingCycle, map_zero, add_zero, map_zero]

theorem averagedLeading_transpose {X : ProjectiveChain (C := C)} {n : ℤ} (p : SymmetricStructure d X n) :
    gradedTranspose d X n (averagedLeading d H p) = averagedLeading d H p := by
  unfold averagedLeading
  rw [gradedTranspose_half, map_add, gradedTranspose_sq, add_comm]

def strictSymmetricStructure {X : ProjectiveChain (C := C)} {n : ℤ}
    (p : SymmetricStructure d X n) : SymmetricStructure d X n where
  leading := averagedLeading d H p
  higher _ := 0
  leadingCycle := averagedLeading_cycle d H p
  firstBoundary t := by
    rw [map_zero, averagedLeading_transpose]
    change (0 : _ ⟶ _) = averagedLeading d H p t - averagedLeading d H p t
    exact (sub_self _).symm
  higherBoundary s t := by
    rw [map_zero, map_zero]
    change (0 : projectiveDualObj d (X.X t.val.1) ⟶ X.X t.val.2) = 0 + orientationSign ((s+2 : ℕ) : ℤ) • 0
    rw [smul_zero, add_zero]

theorem half_sub_average {A : Type*} [AddCommGroup A] (h : Function.Bijective (fun x : A => x+x)) (a b : A) :
    -(halfAddEquiv h (a-b)) = halfAddEquiv h (a+b) - a := by
  rw [map_sub, map_add]
  calc
    _ = halfAddEquiv h a + halfAddEquiv h b - (halfAddEquiv h a + halfAddEquiv h a) := by abel
    _ = _ := by rw [halfAddEquiv_double]


theorem strictSymmetricStructure_homotopic {X : ProjectiveChain (C := C)} {n : ℤ}
    (p : SymmetricStructure d X n) : structureHomotopic d p (strictSymmetricStructure d H p) := by
  refine ⟨-(halfPairing d H X (n+1) (p.higher 0)), fun s =>
    -(halfPairing d H X (n+(s+2 : ℕ)) (p.higher (s+1))), ?_, ?_, ?_⟩
  · intro t
    rw [map_neg, pairingBoundary_half]
    change -(halfPairing d H X (n+1-1) (pairingBoundary d X (n+1) (p.higher 0))
      ⟨t.val,by have _h:=t.property; omega⟩) = averagedLeading d H p t - p.leading t
    rw [halfPairing_apply, p.firstBoundary]
    unfold averagedLeading
    rw [halfPairing_apply]
    exact half_sub_average (H _ _) (p.leading t) (gradedTranspose d X n p.leading t)
  · intro t
    change pairingBoundary d X (n+2) (-(halfPairing d H X (n+2) (p.higher 1)))
      ⟨t.val,by have _h:=t.property; omega⟩ = _
    rw [map_neg, pairingBoundary_half, map_neg, gradedTranspose_half]
    change -(halfPairing d H X (n+2-1) (pairingBoundary d X (n+2) (p.higher 1))
      ⟨t.val,by have _h:=t.property; omega⟩) =
      0 - p.higher 0 t - (-(halfPairing d H X (n+1) (p.higher 0) t) -
        -(halfPairing d H X (n+1) (gradedTranspose d X (n+1) (p.higher 0)) t))
    have hb := p.higherBoundary 0 t
    change pairingBoundary d X (n+2) (p.higher 1) ⟨t.val,by have _h:=t.property; omega⟩ =
      p.higher 0 t + orientationSign (2 : ℤ) • gradedTranspose d X (n+1) (p.higher 0) t at hb
    rw [halfPairing_apply, hb, halfPairing_apply, halfPairing_apply]
    have hs : orientationSign (2 : ℤ) = 1 := by norm_num [orientationSign]
    rw [hs, one_smul, zero_sub, map_add]
    calc
      _ = -(halfAddEquiv (H _ _) (p.higher 0 t) + halfAddEquiv (H _ _) (p.higher 0 t)) -
        (-(halfAddEquiv (H _ _) (p.higher 0 t)) - -(halfAddEquiv (H _ _)
          (gradedTranspose d X (n+1) (p.higher 0) t))) := by abel
      _ = _ := by rw [halfAddEquiv_double]
  · intro s t
    rw [map_neg, pairingBoundary_half, map_neg, gradedTranspose_half]
    change -(halfPairing d H X (n+(s+3 : ℕ)-1) (pairingBoundary d X (n+(s+3 : ℕ)) (p.higher (s+2)))
      ⟨t.val,by have _h:=t.property; omega⟩) =
      0 - p.higher (s+1) t -
        (-(halfPairing d H X (n+(s+2 : ℕ)) (p.higher (s+1)) t) +
          orientationSign ((s+2 : ℕ) : ℤ) •
            -(halfPairing d H X (n+(s+2 : ℕ)) (gradedTranspose d X (n+(s+2 : ℕ)) (p.higher (s+1))) t))
    rw [halfPairing_apply, p.higherBoundary (s+1), halfPairing_apply, halfPairing_apply, zero_sub]
    have hs : orientationSign ((s+3 : ℕ) : ℤ) = -orientationSign ((s+2 : ℕ) : ℤ) := by
      rw [show ((s+3 : ℕ) : ℤ) = ((s+2 : ℕ) : ℤ)+1 by push_cast; omega, orientationSign_succ]
    rw [hs, neg_smul, map_add, map_neg, map_zsmul]
    calc
      _ = -(halfAddEquiv (H _ _) (p.higher (s+1) t) + halfAddEquiv (H _ _) (p.higher (s+1) t)) -
        (-(halfAddEquiv (H _ _) (p.higher (s+1) t)) +
          orientationSign ((s+2 : ℕ) : ℤ) • -(halfAddEquiv (H _ _)
            (gradedTranspose d X (n+(s+2 : ℕ)) (p.higher (s+1)) t))) := by
        rw [smul_neg]
        abel
      _ = _ := by rw [halfAddEquiv_double]

def strictifyPoincareComplex {n : ℤ} (p : SymmetricPoincareComplex d n) :
    SymmetricPoincareComplex d n := by
  let q := strictSymmetricStructure d H p.structureData
  let h := strictSymmetricStructure_homotopic d H p.structureData
  let l := Classical.choose h
  have hl := (Classical.choose_spec (Classical.choose_spec h)).1
  let ht := pairingChainMapHomotopy d p.chain n p.structureData.leading q.leading
    p.structureData.leadingCycle q.leadingCycle l hl
  let e : HomotopyEquiv (projectiveDualChain d n p.chain) p.chain :=
    { hom := p.structureData.chainMap d
      inv := p.homotopyInverse
      homotopyHomInvId := p.formInv
      homotopyInvHomId := p.invForm }
  let e' := e.copy ht.symm
  exact {
    chain := p.chain
    bounded := p.bounded
    structureData := q
    homotopyInverse := e'.inv
    formInv := e'.homotopyHomInvId
    invForm := e'.homotopyInvHomId }

theorem strictifyPoincareComplex_higher {n : ℤ} (p : SymmetricPoincareComplex d n) (s : ℕ) :
    (strictifyPoincareComplex d H p).structureData.higher s = 0 := rfl

theorem strictifyPoincareComplex_transpose {n : ℤ} (p : SymmetricPoincareComplex d n) :
    gradedTranspose d p.chain n (strictifyPoincareComplex d H p).structureData.leading =
      (strictifyPoincareComplex d H p).structureData.leading :=
  averagedLeading_transpose d H p.structureData

theorem strictifyPoincareComplex_equivalent {n : ℤ} (p : SymmetricPoincareComplex d n) :
    p.equivalent d (strictifyPoincareComplex d H p) := by
  refine ⟨HomotopyEquiv.refl _, ?_⟩
  change structureHomotopic d (pushSymmetricStructure d (𝟙 p.chain) p.structureData)
    (strictSymmetricStructure d H p.structureData)
  rw [Novikov.pushSymmetricStructure_id]
  exact strictSymmetricStructure_homotopic d H p.structureData

theorem strictifyPoincareComplex_class [HasFiniteBiproducts C] {n : ℤ} (p : SymmetricPoincareComplex d n) :
    symmetricLClass d p = symmetricLClass d (strictifyPoincareComplex d H p) :=
  symmetricLClass_equivalent d _ _ (strictifyPoincareComplex_equivalent d H p)

section Complex

variable [CategoryTheory.Linear ℂ C]

theorem karoubiComplexUniqueHalf : ProjectiveHomUniqueHalf (C := C) := by
  intro P Q
  constructor
  · intro f g he
    have hh : f.f+f.f = g.f+g.f := congrArg Karoubi.Hom.f he
    have hhalf (a : P.X ⟶ Q.X) : (1/2 : ℂ) • (a+a) = a := by
      rw [← two_smul ℂ, smul_smul]
      norm_num
    apply Karoubi.hom_ext
    exact (hhalf f.f).symm.trans ((congrArg (fun a => (1/2 : ℂ) • a) hh).trans (hhalf g.f))
  · intro f
    let h : P.X ⟶ Q.X := (1/2 : ℂ) • f.f
    have hh : P.p ≫ h ≫ Q.p = h := by
      change P.p ≫ ((1/2 : ℂ) • f.f) ≫ Q.p = (1/2 : ℂ) • f.f
      rw [CategoryTheory.Linear.smul_comp, CategoryTheory.Linear.comp_smul, f.comm]
    refine ⟨⟨h,hh⟩,?_⟩
    apply Karoubi.hom_ext
    change (1/2 : ℂ) • f.f + (1/2 : ℂ) • f.f = f.f
    rw [← add_smul]
    norm_num

instance complexMatrixCategoryLinear : CategoryTheory.Linear ℂ (Mat_ C) where
  homModule X Y := inferInstanceAs (Module ℂ (∀ i : X.ι, ∀ j : Y.ι, X.X i ⟶ Y.X j))
  smul_comp X Y Z c f g := by
    apply Mat_.hom_ext
    intro i j
    change (∑ k : Y.ι, (c • f i k) ≫ g k j) = c • ∑ k : Y.ι, f i k ≫ g k j
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact CategoryTheory.Linear.smul_comp _ _ _ _ _ _
  comp_smul X Y Z f c g := by
    apply Mat_.hom_ext
    intro i j
    change (∑ k : Y.ι, f i k ≫ (c • g k j)) = c • ∑ k : Y.ι, f i k ≫ g k j
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact CategoryTheory.Linear.comp_smul _ _ _ _ _ _

theorem complexProjectiveStrictification {n : ℤ} (p : d.matrixAdjointData.SymmetricPoincareComplex n) :
    ∃ q : d.matrixAdjointData.SymmetricPoincareComplex n,
      (∀ s, q.structureData.higher s = 0) ∧
      d.matrixAdjointData.gradedTranspose q.chain n q.structureData.leading = q.structureData.leading ∧
      d.matrixAdjointData.symmetricLClass p = d.matrixAdjointData.symmetricLClass q := by
  let H := karoubiComplexUniqueHalf (C := Mat_ C)
  refine ⟨strictifyPoincareComplex (d.matrixAdjointData) H p,?_,?_,?_⟩
  · exact strictifyPoincareComplex_higher _ H p
  · exact strictifyPoincareComplex_transpose _ H p
  · exact strictifyPoincareComplex_class _ H p

end Complex

end AdditiveAdjoint

end Novikov
