module

public import NovikovDefinitions.ProjectiveSymmetricL

public import Novikov.TransportProjectives
public import Mathlib.CategoryTheory.Idempotents.Biproducts
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Homology.HomotopyCofiber
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open scoped Classical

namespace Novikov

universe u v

namespace AdditiveAdjoint

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)

@[simp] theorem projectiveAdjoint_id (P : Karoubi C) :
    projectiveAdjoint d (𝟙 P) = 𝟙 (projectiveDualObj d P) := rfl

theorem projectiveAdjoint_comp {P Q R : Karoubi C} (f : P ⟶ Q) (g : Q ⟶ R) :
    projectiveAdjoint d (f ≫ g) = projectiveAdjoint d g ≫ projectiveAdjoint d f := by
  apply Karoubi.hom_ext
  exact d.adj_comp f.f g.f

@[simp] theorem projectiveAdjoint_zero (P Q : Karoubi C) : projectiveAdjoint d (0 : P ⟶ Q) = 0 :=
  map_zero (projectiveAdjointHom d P Q)

theorem projectiveAdjoint_add {P Q : Karoubi C} (f g : P ⟶ Q) :
    projectiveAdjoint d (f+g) = projectiveAdjoint d f + projectiveAdjoint d g :=
  map_add (projectiveAdjointHom d P Q) f g

theorem projectiveAdjoint_zsmul {P Q : Karoubi C} (n : ℤ) (f : P ⟶ Q) :
    projectiveAdjoint d (n • f) = n • projectiveAdjoint d f :=
  map_zsmul (projectiveAdjointHom d P Q) n f

@[simp] theorem orientationSign_sq (i : ℤ) : orientationSign i * orientationSign i = 1 := by
  unfold orientationSign
  split <;> norm_num

theorem orientationSign_add (i j : ℤ) : orientationSign (i+j) = orientationSign i * orientationSign j := by
  unfold orientationSign
  by_cases hi : Even i <;> by_cases hj : Even j
  · have h : Even (i+j) := Int.even_add.mpr (iff_of_true hi hj)
    simp [h, hi, hj]
  · have h : ¬ Even (i+j) := fun h => hj (Int.even_add.mp h |>.mp hi)
    simp only [ite_eq_right h, ite_eq_left hi, ite_eq_right hj, one_mul]
  · have h : ¬ Even (i+j) := fun h => hi (Int.even_add.mp h |>.mpr hj)
    simp only [ite_eq_right h, ite_eq_left hj, ite_eq_right hi, mul_one]
  · have h : Even (i+j) := Int.even_add.mpr (iff_of_false hi hj)
    norm_num [ite_eq_left h, ite_eq_right hi, ite_eq_right hj]

theorem orientationSign_succ (i : ℤ) : orientationSign (i+1) = -orientationSign i := by
  rw [orientationSign_add]
  have h : orientationSign (1 : ℤ) = -1 := by norm_num [orientationSign]
  rw [h, mul_neg_one]

def projectiveDualChainMap (n : ℤ) {X Y : ProjectiveChain (C := C)} (f : X ⟶ Y) :
    projectiveDualChain d n Y ⟶ projectiveDualChain d n X where
  f i := projectiveAdjoint d (f.f (n-i))
  comm' i j _ := by
    change projectiveAdjoint d (f.f (n-i)) ≫
      (orientationSign (n-i+1) • projectiveAdjoint d (X.d (n-j) (n-i))) =
      (orientationSign (n-i+1) • projectiveAdjoint d (Y.d (n-j) (n-i))) ≫
        projectiveAdjoint d (f.f (n-j))
    rw [comp_zsmul, zsmul_comp, ← projectiveAdjoint_comp, ← projectiveAdjoint_comp, f.comm]

@[simp] theorem projectiveDualChainMap_id (n : ℤ) (X : ProjectiveChain (C := C)) :
    projectiveDualChainMap d n (𝟙 X) = 𝟙 (projectiveDualChain d n X) := by
  apply HomologicalComplex.Hom.ext
  funext i
  exact projectiveAdjoint_id d _

theorem projectiveDualChainMap_comp (n : ℤ) {X Y Z : ProjectiveChain (C := C)}
    (f : X ⟶ Y) (g : Y ⟶ Z) : projectiveDualChainMap d n (f≫g) =
      projectiveDualChainMap d n g ≫ projectiveDualChainMap d n f := by
  apply HomologicalComplex.Hom.ext
  funext i
  exact projectiveAdjoint_comp d _ _

def projectiveChainDuality (n : ℤ) : (ProjectiveChain (C := C))ᵒᵖ ⥤ ProjectiveChain (C := C) where
  obj X := projectiveDualChain d n X.unop
  map f := projectiveDualChainMap d n f.unop
  map_id _ := projectiveDualChainMap_id d n _
  map_comp f g := projectiveDualChainMap_comp d n g.unop f.unop

theorem doubleDualObjectEq (n i : ℤ) (X : ProjectiveChain (C := C)) :
    projectiveDualObj d (projectiveDualObj d (X.X (n-(n-i)))) = X.X i := by
  rw [projectiveDualObj_dual]
  congr 1
  omega

def symmetricTransposeComponent (n : ℤ) (X : ProjectiveChain (C := C))
    (f : projectiveDualChain d n X ⟶ X) (i : ℤ) : (projectiveDualChain d n X).X i ⟶ X.X i :=
  orientationSign (i*(n-i)) •
    (projectiveAdjoint d (f.f (n-i)) ≫ eqToHom (doubleDualObjectEq d n i X))

structure StrictSymmetricPoincareComplex (n : ℤ) where
  chain : ProjectiveChain (C := C)
  bounded : boundedProjectiveChain chain
  form : projectiveDualChain d n chain ⟶ chain
  homotopyInverse : chain ⟶ projectiveDualChain d n chain
  formInv : Homotopy (form ≫ homotopyInverse) (𝟙 (projectiveDualChain d n chain))
  invForm : Homotopy (homotopyInverse ≫ form) (𝟙 chain)
  symmetric : ∀ i, symmetricTransposeComponent d n chain form i = form.f i

@[simp] theorem pairingTranspose_transpose {P Q : Karoubi C} (f : projectiveDualObj d P ⟶ Q) :
    pairingTranspose d (pairingTranspose d f) = f := by
  apply Karoubi.hom_ext
  exact d.adj_adj f.f

@[simp] theorem pairingTranspose_zero (P Q : Karoubi C) :
    pairingTranspose d (0 : projectiveDualObj d P ⟶ Q) = 0 := by
  apply Karoubi.hom_ext
  exact map_zero _

theorem pairingTranspose_add {P Q : Karoubi C} (f g : projectiveDualObj d P ⟶ Q) :
    pairingTranspose d (f+g) = pairingTranspose d f + pairingTranspose d g := by
  apply Karoubi.hom_ext
  exact map_add _ _ _

theorem pairingTranspose_zsmul {P Q : Karoubi C} (a : ℤ) (f : projectiveDualObj d P ⟶ Q) :
    pairingTranspose d (a • f) = a • pairingTranspose d f := by
  let T : (projectiveDualObj d P ⟶ Q) →+ (projectiveDualObj d Q ⟶ P) :=
    { toFun := pairingTranspose d
      map_zero' := pairingTranspose_zero d P Q
      map_add' := pairingTranspose_add d }
  exact T.map_zsmul a f

theorem pairingTranspose_comp {P Q R : Karoubi C} (f : projectiveDualObj d P ⟶ Q) (g : Q ⟶ R) :
    pairingTranspose d (f ≫ g) = projectiveAdjoint d g ≫ pairingTranspose d f := by
  apply Karoubi.hom_ext
  exact d.adj_comp _ _

theorem pairingTranspose_adjoint_comp {P Q R : Karoubi C} (f : P ⟶ Q)
    (g : projectiveDualObj d P ⟶ R) :
    pairingTranspose d (projectiveAdjoint d f ≫ g) = pairingTranspose d g ≫ f := by
  apply Karoubi.hom_ext
  let F : P.X ⟶ Q.X := f.f
  let G : P.X ⟶ R.X := g.f
  change d.adj Q.X R.X (d.adj P.X Q.X F ≫ G) = d.adj P.X R.X G ≫ F
  rw [d.adj_comp (d.adj P.X Q.X F) G, d.adj_adj F]

theorem pairingBoundary_sq (X : ProjectiveChain (C := C)) (r : ℤ)
    (p : GradedPairing d X r) :
    pairingBoundary d X (r-1) (pairingBoundary d X r p) = 0 := by
  funext q
  obtain ⟨⟨i,j⟩,h⟩ := q
  dsimp at h
  change
    projectiveAdjoint d (X.d (i+1) i) ≫
      (projectiveAdjoint d (X.d (i+1+1) (i+1)) ≫ p ⟨(i+1+1,j), by dsimp; omega⟩ +
      orientationSign (i+1) • (p ⟨(i+1,j+1), by dsimp; omega⟩ ≫ X.d (j+1) j)) +
    orientationSign i •
      ((projectiveAdjoint d (X.d (i+1) i) ≫ p ⟨(i+1,j+1), by dsimp; omega⟩ +
      orientationSign i • (p ⟨(i,j+1+1), by dsimp; omega⟩ ≫ X.d (j+1+1) (j+1))) ≫ X.d (j+1) j) = 0
  rw [comp_add, comp_zsmul, add_comp, zsmul_comp, smul_add]
  rw [← Category.assoc, ← projectiveAdjoint_comp, X.d_comp_d, projectiveAdjoint_zero, zero_comp, zero_add]
  rw [Category.assoc (p ⟨(i,j+1+1), _⟩), X.d_comp_d, comp_zero, smul_zero, smul_zero, add_zero]
  rw [Category.assoc, orientationSign_succ, neg_smul, neg_add_cancel]

theorem gradedTranspose_sq (X : ProjectiveChain (C := C)) (r : ℤ) (p : GradedPairing d X r) :
    gradedTranspose d X r (gradedTranspose d X r p) = p := by
  funext q
  obtain ⟨⟨i,j⟩,h⟩ := q
  change orientationSign (i*j) • pairingTranspose d
    (orientationSign (j*i) • pairingTranspose d (p ⟨(i,j),h⟩)) = p ⟨(i,j),h⟩
  rw [pairingTranspose_zsmul, pairingTranspose_transpose, mul_comm j i, smul_smul, orientationSign_sq, one_smul]

theorem pairingBoundary_transpose (X : ProjectiveChain (C := C)) (r : ℤ)
    (p : GradedPairing d X r) :
    pairingBoundary d X r (gradedTranspose d X r p) =
      gradedTranspose d X (r-1) (pairingBoundary d X r p) := by
  funext q
  obtain ⟨⟨i,j⟩,h⟩ := q
  dsimp at h
  change projectiveAdjoint d (X.d (i+1) i) ≫
    (orientationSign ((i+1)*j) • pairingTranspose d (p ⟨(j,i+1), by dsimp; omega⟩)) +
    orientationSign i • ((orientationSign (i*(j+1)) • pairingTranspose d
      (p ⟨(j+1,i), by dsimp; omega⟩)) ≫ X.d (j+1) j) =
    orientationSign (i*j) • pairingTranspose d
      (projectiveAdjoint d (X.d (j+1) j) ≫ p ⟨(j+1,i), by dsimp; omega⟩ +
      orientationSign j • (p ⟨(j,i+1), by dsimp; omega⟩ ≫ X.d (i+1) i))
  rw [comp_zsmul, zsmul_comp, pairingTranspose_add, pairingTranspose_zsmul,
    pairingTranspose_adjoint_comp, pairingTranspose_comp, smul_add, smul_smul, smul_smul]
  rw [add_mul, one_mul, mul_add, mul_one, orientationSign_add, orientationSign_add]
  have hs : orientationSign i * (orientationSign (i*j) * orientationSign i) = orientationSign (i*j) := by
    rw [mul_left_comm, orientationSign_sq, mul_one]
  rw [hs]
  exact add_comm _ _

theorem pushPairing_comp {X Y Z : ProjectiveChain (C := C)} (f : X ⟶ Y) (g : Y ⟶ Z)
    (r : ℤ) (p : GradedPairing d X r) :
    pushPairing d (f≫g) r p = pushPairing d g r (pushPairing d f r p) := by
  funext q
  change projectiveAdjoint d (f.f q.val.1 ≫ g.f q.val.1) ≫ p q ≫
    (f.f q.val.2 ≫ g.f q.val.2) =
      projectiveAdjoint d (g.f q.val.1) ≫
        (projectiveAdjoint d (f.f q.val.1) ≫ p q ≫ f.f q.val.2) ≫ g.f q.val.2
  rw [projectiveAdjoint_comp]
  simp only [Category.assoc]

theorem pushPairing_id (X : ProjectiveChain (C := C)) (r : ℤ) (p : GradedPairing d X r) :
    pushPairing d (𝟙 X) r p = p := by
  funext q
  change projectiveAdjoint d (𝟙 (X.X q.val.1)) ≫ p q ≫ 𝟙 (X.X q.val.2) = p q
  rw [projectiveAdjoint_id, Category.id_comp, Category.comp_id]

theorem pushPairing_boundary {X Y : ProjectiveChain (C := C)} (f : X ⟶ Y) (r : ℤ)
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

theorem pushPairing_transpose {X Y : ProjectiveChain (C := C)} (f : X ⟶ Y) (r : ℤ)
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

theorem symmetricLClass_equivalent [HasFiniteBiproducts C] {n : ℤ}
    (p q : SymmetricPoincareComplex d n) (e : p.equivalent d q) :
    symmetricLClass d p = symmetricLClass d q := by
  apply sub_eq_zero.mp
  rw [symmetricLClass, symmetricLClass, ← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (.equivalence p q e))

theorem symmetricLClass_sum [HasFiniteBiproducts C] {n : ℤ}
    (p q r : SymmetricPoincareComplex d n) (h : p.orthogonalSum d q r) :
    symmetricLClass d r = symmetricLClass d p + symmetricLClass d q := by
  apply sub_eq_zero.mp
  rw [← sub_sub, symmetricLClass, symmetricLClass, symmetricLClass, ← map_sub, ← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (.sum p q r h))

theorem structureHomotopic_refl {X : ProjectiveChain (C := C)} {n : ℤ}
    (p : SymmetricStructure d X n) : structureHomotopic d p p := by
  refine ⟨0, fun _ => 0, ?_, ?_, ?_⟩
  · intro t
    rw [map_zero]
    change (0 : _ ⟶ _) = p.leading t - p.leading t
    exact (sub_self _).symm
  · intro t
    rw [map_zero, map_zero]
    change (0 : _ ⟶ _) = p.higher 0 t - p.higher 0 t - (0-0)
    rw [sub_self, sub_zero, sub_zero]
  · intro s t
    rw [map_zero, map_zero]
    change (0 : _ ⟶ _) = p.higher (s+1) t - p.higher (s+1) t -
      (0 + orientationSign ((s+2 : ℕ) : ℤ) • 0)
    rw [sub_self, smul_zero, add_zero, sub_zero]

theorem symmetricLClass_hom_ext [HasFiniteBiproducts C] {n : ℤ} {H : Type*} [AddCommGroup H]
    {f g : ProjectiveSymmetricL d n →+ H}
    (h : ∀ p, f (symmetricLClass d p) = g (symmetricLClass d p)) : f = g := by
  let q := QuotientAddGroup.mk' (symmetricLRelations d n)
  have heq : f.comp q = g.comp q := FreeAbelianGroup.lift_ext _ _ h
  apply AddMonoidHom.ext
  intro x
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective (symmetricLRelations d n) x
  exact DFunLike.congr_fun heq y

def pairingHomotopyComponent (X : ProjectiveChain (C := C)) (n : ℤ)
    (p : GradedPairing d X (n+1)) (i j : ℤ) :
    projectiveDualObj d (X.X (n-i)) ⟶ X.X j :=
  if h : j=i+1 then orientationSign (n-i) • p ⟨(n-i,j), by dsimp; omega⟩ else 0

set_option backward.isDefEq.respectTransparency false in
def pairingChainMapHomotopy (X : ProjectiveChain (C := C)) (n : ℤ)
    (p q : GradedPairing d X n) (hp : pairingBoundary d X n p = 0) (hq : pairingBoundary d X n q = 0)
    (η : GradedPairing d X (n+1))
    (hη : ∀ t : GradingIndex n,
      pairingBoundary d X (n+1) η ⟨t.val, by have _h := t.property; omega⟩ = q t - p t) :
    Homotopy (pairingChainMap d X n q hq) (pairingChainMap d X n p hp) where
  hom := pairingHomotopyComponent d X n η
  zero i j hij := by
    unfold pairingHomotopyComponent
    change ¬ i+1=j at hij
    exact dite_eq_right (fun h => hij h.symm)
  comm i := by
    have hd₁ : (ComplexShape.down ℤ).Rel i (i-1) := by change i-1+1=i; omega
    have hd₂ : (ComplexShape.down ℤ).Rel (i+1) i := rfl
    rw [dNext_eq (C := projectiveDualChain d n X) (D := X) _ hd₁,
      prevD_eq (C := projectiveDualChain d n X) (D := X) _ hd₂]
    change q ⟨(n-i,i),by dsimp; omega⟩ =
      (orientationSign (n-i+1) • projectiveAdjoint d (X.d (n-(i-1)) (n-i))) ≫
        pairingHomotopyComponent d X n η (i-1) i +
      pairingHomotopyComponent d X n η i (i+1) ≫ X.d (i+1) i +
      p ⟨(n-i,i),by dsimp; omega⟩
    unfold pairingHomotopyComponent
    rw [dite_eq_left (show i=i-1+1 by omega), dite_eq_left rfl]
    rw [zsmul_comp, comp_zsmul, smul_smul]
    have hs : orientationSign (n-i+1) * orientationSign (n-(i-1)) = 1 := by
      rw [show n-(i-1)=n-i+1 by omega, orientationSign_sq]
    rw [hs, one_smul, zsmul_comp]
    let t : GradingIndex n := ⟨(n-i,i),by dsimp; omega⟩
    have hd := hη t
    change projectiveAdjoint d (X.d (n-i+1) (n-i)) ≫
      η ⟨(n-i+1,i),by dsimp; omega⟩ + orientationSign (n-i) •
        (η ⟨(n-i,i+1),by dsimp; omega⟩ ≫ X.d (i+1) i) =
      q t - p t at hd
    let target (r : {r : ℤ // r+i=n+1}) : Prop := q t =
      projectiveAdjoint d (X.d r.val (n-i)) ≫ η ⟨(r.val,i),r.property⟩ +
        orientationSign (n-i) • (η ⟨(n-i,i+1),by dsimp; omega⟩ ≫ X.d (i+1) i) +
          p t
    have hh : target ⟨n-i+1,by omega⟩ := (eq_sub_iff_add_eq.mp hd).symm
    have hv : (⟨n-i+1,by omega⟩ : {r : ℤ // r+i=n+1}) = ⟨n-(i-1),by omega⟩ := by
      apply Subtype.ext
      dsimp
      omega
    exact (congrArg target hv).mp hh

end AdditiveAdjoint

end Novikov
