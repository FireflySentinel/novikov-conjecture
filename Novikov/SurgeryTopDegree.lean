module

public import Novikov.SurgeryForm
public import Novikov.SurgeryTopPairing

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex.homotopyCofiber
open scoped ZeroObject

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject (Karoubi C)]
  (d : AdditiveAdjoint C)

theorem projectiveTopDualDegree_isZero (X : ProjectiveChain (C := C)) (n t : ℤ)
    {i : ℤ} (hi : i ≠ n-t) :
    IsZero ((projectiveDualChain d n (chainConcentrated (X.X t) t)).X i) :=
  projectiveDualObj_isZero d (chainConcentrated_isZero (X.X t) (show n-i ≠ t by omega))

def projectiveTopDegreeArrow (X : ProjectiveChain (C := C)) {n t : ℤ} (ht : n+1 < 2*t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (φ : projectiveDualChain d n X ⟶ X) :
    projectiveDualChain d n (chainConcentrated (X.X t) t) ⟶ complexTruncation X t :=
  complexTruncationLift t (projectiveDualChainMap d n (chainTopProjection X t hb) ≫ φ)
    (fun i hi => (projectiveTopDualDegree_isZero d X n t (show i ≠ n-t by omega)).eq_of_src _ _)

theorem projectiveTopDegreeArrow_inclusion (X : ProjectiveChain (C := C)) {n t : ℤ} (ht : n+1 < 2*t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (φ : projectiveDualChain d n X ⟶ X) :
    projectiveTopDegreeArrow d X ht hb φ ≫ complexTruncationInclusion X t =
      projectiveDualChainMap d n (chainTopProjection X t hb) ≫ φ :=
  complexTruncationLift_inclusion _ _ _

variable [HasFiniteBiproducts C]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

abbrev surgeryTruncatedCone (X : ProjectiveChain (C := C)) {n t : ℤ} (ht : n+1 < 2*t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (φ : projectiveDualChain d n X ⟶ X) :
    ProjectiveChain (C := C) :=
  HomologicalComplex.homotopyCofiber (projectiveTopDegreeArrow d X ht hb φ)

abbrev surgeryFullCone (X : ProjectiveChain (C := C)) {n t : ℤ}
    (hb : ∀ i, t < i → IsZero (X.X i)) (φ : projectiveDualChain d n X ⟶ X) :
    ProjectiveChain (C := C) :=
  HomologicalComplex.homotopyCofiber (projectiveDualChainMap d n (chainTopProjection X t hb) ≫ φ)

def surgeryConeInclusion (X : ProjectiveChain (C := C)) {n t : ℤ} (ht : n+1 < 2*t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (φ : projectiveDualChain d n X ⟶ X) :
    surgeryTruncatedCone d X ht hb φ ⟶ surgeryFullCone d X hb φ :=
  chainConeMap (𝟙 _) (complexTruncationInclusion X t)
    ((projectiveTopDegreeArrow_inclusion d X ht hb φ).trans (Category.id_comp _).symm)

theorem surgeryTruncatedCone_isZero (X : ProjectiveChain (C := C)) {n t : ℤ} (ht : n+1 < 2*t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (φ : projectiveDualChain d n X ⟶ X)
    {i : ℤ} (hi : t ≤ i) : IsZero ((surgeryTruncatedCone d X ht hb φ).X i) := by
  apply isZero_X (projectiveTopDegreeArrow d X ht hb φ) i
  · exact complexTruncationObj_isZero X hi
  · intro j h
    have hj : j+1=i := h
    exact projectiveTopDualDegree_isZero d X n t (show j ≠ n-t by omega)

theorem surgeryTruncatedCone_bounded (X : ProjectiveChain (C := C)) {n t : ℤ} (ht : n+1 < 2*t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (φ : projectiveDualChain d n X ⟶ X)
    (hX : boundedProjectiveChain X) : boundedProjectiveChain (surgeryTruncatedCone d X ht hb φ) := by
  obtain ⟨l,r,h⟩ := hX
  refine ⟨min l (n+1-t),t-1,?_⟩
  intro i hi
  rcases hi with hi | hi
  · have hil := lt_of_lt_of_le hi (min_le_left l (n+1-t))
    have him := lt_of_lt_of_le hi (min_le_right l (n+1-t))
    apply isZero_X (projectiveTopDegreeArrow d X ht hb φ) i
    · change IsZero (if i<t then X.X i else 0)
      rw [ite_eq_left (show i<t by omega)]
      exact h i (.inl hil)
    · intro j hj
      have hj' : j+1=i := hj
      exact projectiveTopDualDegree_isZero d X n t (show j ≠ n-t by omega)
  · exact surgeryTruncatedCone_isZero d X ht hb φ (by omega)

def surgeryConePairingSeed {X Z : ProjectiveChain (C := C)} (f : X ⟶ Z) {n : ℤ}
    (p : SymmetricStructure d X n) (j : ℤ) (g : Z.X (n-j) ⟶ X.X (n-j)) :
    let a := projectiveDualChainMap d n f ≫ p.chainMap d
    projectiveDualObj d ((HomologicalComplex.homotopyCofiber a).X (n-j)) ⟶
      (HomologicalComplex.homotopyCofiber a).X (j+1) :=
  let a := projectiveDualChainMap d n f ≫ p.chainMap d
  orientationSign (n-j) • (projectiveAdjoint d (inrX a (n-j)) ≫
    projectiveAdjoint d g ≫ inlX a j (j+1) rfl)

set_option backward.isDefEq.respectTransparency false in
omit [HasZeroObject (Karoubi C)] in
theorem surgeryConePairingSeed_d {X Z : ProjectiveChain (C := C)} (f : X ⟶ Z) {n : ℤ}
    (p : SymmetricStructure d X n) (hz : ∀ i j, Z.d i j=0) (j : ℤ)
    (g : Z.X (n-j) ⟶ X.X (n-j)) (hg : f.f (n-j) ≫ g = 𝟙 _) :
    let a := projectiveDualChainMap d n f ≫ p.chainMap d
    orientationSign (n-j) • (surgeryConePairingSeed d f p j g ≫
        (HomologicalComplex.homotopyCofiber a).d (j+1) j) =
      pushPairing d (inr a) n p.leading ⟨(n-j,j),by dsimp; omega⟩ := by
  let a := projectiveDualChainMap d n f ≫ p.chainMap d
  let l : (projectiveDualChain d n Z).X j ⟶ (HomologicalComplex.homotopyCofiber a).X (j+1) :=
    inlX a j (j+1) rfl
  let k := j-1
  have hjk : (ComplexShape.down ℤ).Rel j k := by change j-1+1=j; omega
  have hr : l ≫ (HomologicalComplex.homotopyCofiber a).d (j+1) j = a.f j ≫ inrX a j := by
    change inlX a j (j+1) rfl ≫ HomologicalComplex.homotopyCofiber.d a (j+1) j = _
    rw [inlX_d a (j+1) j k rfl hjk, dualAllDifferentialsZero d hz, zero_comp, neg_zero, zero_add]
  change orientationSign (n-j) • ((orientationSign (n-j) •
    (projectiveAdjoint d (inrX a (n-j)) ≫ projectiveAdjoint d g ≫ l)) ≫
      (HomologicalComplex.homotopyCofiber a).d (j+1) j) =
      projectiveAdjoint d (inrX a (n-j)) ≫ p.leading ⟨(n-j,j),by dsimp; omega⟩ ≫ inrX a j
  rw [zsmul_comp, smul_smul, orientationSign_sq, one_smul, Category.assoc, Category.assoc, hr]
  change projectiveAdjoint d (inrX a (n-j)) ≫ projectiveAdjoint d g ≫
    ((projectiveAdjoint d (f.f (n-j)) ≫ p.leading ⟨(n-j,j),by dsimp; omega⟩) ≫ inrX a j) = _
  rw [Category.assoc, ← Category.assoc (projectiveAdjoint d g), ← projectiveAdjoint_comp,
    hg, projectiveAdjoint_id, Category.id_comp]

def surgeryLeadingCorrection (X : ProjectiveChain (C := C)) {n t : ℤ}
    (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X n) :
    GradedPairing d (surgeryFullCone d X hb (p.chainMap d)) (n+1) :=
  symmetrizePairing d (sparsePairing d _ (show n-(n-t)+(n-t+1)=n+1 by omega)
    (surgeryConePairingSeed d (chainTopProjection X t hb) p (n-t)
      (chainTopSection X (show n-(n-t)=t by omega))))

def surgeryCorrectedPairing (X : ProjectiveChain (C := C)) {n t : ℤ}
    (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X n) :
    GradedPairing d (surgeryFullCone d X hb (p.chainMap d)) n :=
  pushPairing d (inr (projectiveDualChainMap d n (chainTopProjection X t hb) ≫ p.chainMap d)) n p.leading -
    (fun (q : GradingIndex n) => pairingBoundary d _ (n+1) (surgeryLeadingCorrection d X hb p)
      ⟨q.val,by have h := q.property; omega⟩)

set_option backward.isDefEq.respectTransparency false in
theorem surgeryCorrectedPairing_degreeOne_support (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 1 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 1)
    (hs : gradedTranspose d X 1 p.leading = p.leading) (q : GradingIndex 1) (hq : q.val.1=t ∨ q.val.2=t) :
    surgeryCorrectedPairing d X hb p q = 0 := by
  let f := chainTopProjection X t hb
  let a := projectiveDualChainMap d 1 f ≫ p.chainMap d
  let j := 1-t
  let g := chainTopSection X (show 1-j=t by dsimp [j]; omega)
  let b := pushPairing d (inr a) 1 p.leading
  have hg : f.f (1-j) ≫ g = 𝟙 _ := chainTopProjection_section X hb _
  have hf := (surgeryConePairingSeed_d d f p (fun _ _ => rfl) j g hg).symm
  have ht' : (2 : ℤ) < 2*(1-j) := by dsimp [j]; omega
  have hq₀ : gradedTranspose d (HomologicalComplex.homotopyCofiber a) 1 b = b :=
    (pushPairing_transpose d (inr a) 1 p.leading).trans (congrArg (pushPairing d (inr a) 1) hs)
  have h := topPairingCorrection_support d (n := 2) (t := 1-j) (j := j) (k := j+1)
    (by omega) rfl ht' b hq₀ (surgeryConePairingSeed d f p j g) hf
  have hj : 1-j=t := by dsimp [j]; omega
  exact h q (hj.symm ▸ hq)

end Novikov.AdditiveAdjoint
