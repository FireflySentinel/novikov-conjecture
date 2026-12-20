module

public import Novikov.SurgeryRelativeStrict
public import Novikov.SurgeryConeHomotopyMap

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex.homotopyCofiber

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C] (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

def relativeBoundaryHomotopyComponent {X Y : ProjectiveChain (C := C)} (f : X ⟶ Y) (n : ℤ)
    (η : GradedPairing d X n) (i j : ℤ) :
    (projectiveDualChain d n Y).X i ⟶ (HomologicalComplex.homotopyCofiber f).X j :=
  if hij : (ComplexShape.down ℤ).Rel j i then
    projectiveAdjoint d (f.f (n-i)) ≫ η ⟨(n-i,i),by dsimp; omega⟩ ≫ inlX f i j hij
  else 0

theorem relativeBoundaryHomotopyComponent_rel {X Y : ProjectiveChain (C := C)} (f : X ⟶ Y) (n : ℤ)
    (η : GradedPairing d X n) (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel j i) :
    relativeBoundaryHomotopyComponent d f n η i j =
      projectiveAdjoint d (f.f (n-i)) ≫ η ⟨(n-i,i),by dsimp; omega⟩ ≫ inlX f i j hij :=
  dite_eq_left hij

set_option backward.isDefEq.respectTransparency false in
def relativeBoundaryHomotopy {X Y : ProjectiveChain (C := C)} {f : X ⟶ Y} {n : ℤ}
    (s t : RelativeSymmetricStructure d f n) (η : GradedPairing d X n)
    (hb : t.boundaryStructure.leading = s.boundaryStructure.leading + pairingBoundary d X n η)
    (hr : t.leading = s.leading + pushPairing d f n η) :
    Homotopy (relativeStructureChainMap d t) (relativeStructureChainMap d s) where
  hom := relativeBoundaryHomotopyComponent d f n η
  zero i j hij := dite_eq_right hij
  comm i := by
    let j := i-1
    let k := i+1
    let a := n-i
    let b := n-j
    let D := projectiveDualChain d n Y
    let A := fun l => projectiveAdjoint d (f.f (n-l))
    let ηi := η ⟨(a,i),by dsimp [a]; omega⟩
    let ηj := η ⟨(b,j),by dsimp [b]; omega⟩
    have hij : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
    have hki : (ComplexShape.down ℤ).Rel k i := rfl
    rw [dNext_eq _ hij,prevD_eq _ hki,relativeBoundaryHomotopyComponent_rel _ _ _ _ _ _ hij,
      relativeBoundaryHomotopyComponent_rel _ _ _ _ _ _ hki]
    let M := projectiveDualObj d (Y.X a) ⟶ HomologicalComplex.homotopyCofiber.X f i
    let x : M := D.d i j ≫ (A j ≫ ηj ≫ inlX f j i hij)
    let y : M := (A i ≫ ηi ≫ inlX f i k hki) ≫ HomologicalComplex.homotopyCofiber.d f k i
    let z : M := s.relativeComponent d i
    change t.relativeComponent d i = x+y+z
    apply ext_to_X f i j hij
    · let π := fstX f i j hij
      change t.relativeComponent d i ≫ π = (x+y+z) ≫ π
      rw [show (x+y+z) ≫ π = x≫π + y≫π + z≫π from by rw [add_comp,add_comp]]
      simp only [x,y,z,π,Category.assoc,relativeComponent_fst_rel _ _ _ _ hij,
        inlX_fstX,Category.comp_id]
      have hProj : inlX f i k hki ≫ HomologicalComplex.homotopyCofiber.d f k i ≫ fstX f i j hij = -X.d i j := by
        rw [d_fstX f k i j hki hij,comp_neg,inlX_fstX_assoc]
      rw [hProj]
      have hsg : orientationSign (a+1) * orientationSign a = -1 := by
        rw [orientationSign_succ,neg_mul,orientationSign_sq]
      have hComm : projectiveAdjoint d (Y.d b a) ≫ A j = A i ≫ projectiveAdjoint d (X.d b a) := by
        change projectiveAdjoint d (Y.d b a) ≫ projectiveAdjoint d (f.f b) =
          projectiveAdjoint d (f.f a) ≫ projectiveAdjoint d (X.d b a)
        rw [← projectiveAdjoint_comp,← projectiveAdjoint_comp,f.comm]
      have haj : a+j=n-1 := by dsimp [a,j]; omega
      have hB : pairingBoundary d X n η ⟨(a,j),haj⟩ =
          projectiveAdjoint d (X.d b a) ≫ ηj + orientationSign a • (ηi ≫ X.d i j) := by
        have h₀ : b=a+1 := by dsimp [a,b,j]; omega
        have h₁ : i=j+1 := by dsimp [j]; omega
        let u (q : {k : ℤ // k+j=n}) : projectiveDualObj d (X.X a) ⟶ X.X j :=
          projectiveAdjoint d (X.d q.val a) ≫ η ⟨(q.val,j),q.property⟩
        let v (q : {k : ℤ // a+k=n}) : projectiveDualObj d (X.X a) ⟶ X.X j :=
          η ⟨(a,q.val),q.property⟩ ≫ X.d q.val j
        have hP : (⟨a+1,by omega⟩ : {k : ℤ // k+j=n}) = ⟨b,by omega⟩ := Subtype.ext h₀.symm
        have hQ : (⟨j+1,by omega⟩ : {k : ℤ // a+k=n}) = ⟨i,by omega⟩ := Subtype.ext h₁.symm
        exact congrArg₂ (fun x y => x + orientationSign a • y) (congrArg u hP) (congrArg v hQ)
      have hd : D.d i j = orientationSign (a+1) • projectiveAdjoint d (Y.d b a) := rfl
      rw [hb]
      change orientationSign (a+1) • (A i ≫ (s.boundaryStructure.leading ⟨(a,j),haj⟩ +
        pairingBoundary d X n η ⟨(a,j),haj⟩)) = _
      rw [hB,hd,zsmul_comp,← Category.assoc (projectiveAdjoint d (Y.d b a)) (A j),hComm]
      simp only [Category.assoc,comp_add,comp_zsmul,smul_add,smul_smul,hsg,neg_one_zsmul,comp_neg]
      abel
    · let π := sndX f i
      change t.relativeComponent d i ≫ π = (x+y+z) ≫ π
      rw [show (x+y+z) ≫ π = x≫π + y≫π + z≫π from by rw [add_comp,add_comp]]
      simp only [x,y,z,π,Category.assoc,relativeComponent_snd,inlX_sndX,comp_zero,zero_add]
      have hProj : inlX f i k hki ≫ HomologicalComplex.homotopyCofiber.d f k i ≫ sndX f i = f.f i := by
        rw [d_sndX f k i hki,comp_add,inlX_fstX_assoc,inlX_sndX_assoc,zero_comp,add_zero]
      rw [hProj,hr]
      change s.leading ⟨(a,i),by dsimp [a]; omega⟩ + A i ≫ ηi ≫ f.f i = _
      exact add_comm _ _

omit [HasFiniteBiproducts C] in
theorem averageBoundaryChainHomotopy {X : ProjectiveChain (C := C)} {n : ℤ}
    (H : ProjectiveHomUniqueHalf (C := C)) (s t : SymmetricStructure d X (n-1))
    (hs : gradedTranspose d X (n-1) s.leading=s.leading)
    (ht : gradedTranspose d X (n-1) t.leading=t.leading) (η : GradedPairing d X n)
    (hη : pairingBoundary d X n η=t.leading-s.leading) :
    ∃ ξ : GradedPairing d X n, pairingBoundary d X n ξ=t.leading-s.leading ∧ gradedTranspose d X n ξ=ξ := by
  let ξ := halfPairing d H X n (η + gradedTranspose d X n η)
  refine ⟨ξ,?_,?_⟩
  · unfold ξ
    rw [pairingBoundary_half,map_add,pairingBoundary_transpose,hη,map_sub,hs,ht,map_add]
    exact halfPairing_double d H X (n-1) _
  · unfold ξ
    rw [gradedTranspose_half,map_add,gradedTranspose_sq,add_comm]

def relativeBoundaryReplace {X Y : ProjectiveChain (C := C)} {f : X ⟶ Y} {n : ℤ}
    (s : RelativeSymmetricStructure d f n) (t : SymmetricStructure d X (n-1))
    (η : GradedPairing d X n) (hb : pairingBoundary d X n η=t.leading-s.boundaryStructure.leading)
    (ht0 : ∀ j, t.higher j=0)
    (hs : gradedTranspose d Y n s.leading=s.leading) (hη : gradedTranspose d X n η=η) :
    RelativeSymmetricStructure d f n where
  boundaryStructure := t
  leading := s.leading + pushPairing d f n η
  higher _ := 0
  leadingBoundary := by
    rw [map_add,s.leadingBoundary,pushPairing_boundary,hb,map_sub]
    abel
  firstBoundary q := by
    rw [map_zero,ht0 0,map_zero,map_add,pushPairing_transpose,hs,hη]
    change (0 : _ ⟶ _) = 0+ -((s.leading + pushPairing d f n η) q - (s.leading + pushPairing d f n η) q)
    rw [sub_self,neg_zero,add_zero]
  higherBoundary j q := by
    rw [map_zero,ht0 (j+1),map_zero,map_zero]
    change (0 : projectiveDualObj d (Y.X q.val.1) ⟶ Y.X q.val.2) =
      0 + -(0 + orientationSign ((j+2:ℕ):ℤ) • (0 : projectiveDualObj d (Y.X q.val.1) ⟶ Y.X q.val.2))
    rw [smul_zero,add_zero,neg_zero,add_zero]

def relativeBoundaryReplaceHomotopy {X Y : ProjectiveChain (C := C)} {f : X ⟶ Y} {n : ℤ}
    (s : RelativeSymmetricStructure d f n) (t : SymmetricStructure d X (n-1))
    (η : GradedPairing d X n) (hb : pairingBoundary d X n η=t.leading-s.boundaryStructure.leading)
    (ht0 : ∀ j, t.higher j=0)
    (hs : gradedTranspose d Y n s.leading=s.leading) (hη : gradedTranspose d X n η=η) :
    Homotopy (relativeStructureChainMap d (relativeBoundaryReplace d s t η hb ht0 hs hη))
      (relativeStructureChainMap d s) :=
  relativeBoundaryHomotopy d s _ η (by
    change t.leading = s.boundaryStructure.leading + pairingBoundary d X n η
    rw [hb]
    abel) rfl

set_option backward.isDefEq.respectTransparency false in
theorem exists_relativeBoundaryReplace {X Y : ProjectiveChain (C := C)} {f : X ⟶ Y} {n : ℤ}
    (s : RelativeSymmetricStructure d f n) (t : SymmetricStructure d X (n-1))
    (h : structureHomotopic d s.boundaryStructure t) :
    ∃ r : RelativeSymmetricStructure d f n, r.boundaryStructure=t ∧
      Nonempty (Homotopy (relativeStructureChainMap d r) (relativeStructureChainMap d s)) := by
  obtain ⟨η',ξ',h₀,h₁,h₂⟩ := h
  let v (k : ℤ) (h : k=(n-1)+1) : GradedPairing d X k := fun q =>
    η' ⟨q.val,by have hq:=q.property; omega⟩
  let w (j : ℕ) (k : ℤ) (h : k=(n-1)+(j+2:ℕ)) : GradedPairing d X k := fun q =>
    ξ' j ⟨q.val,by have hq:=q.property; omega⟩
  let η : GradedPairing d X n := v n (by omega)
  let ξ (j : ℕ) : GradedPairing d X (n+(j+1:ℕ)) := w j _ (by omega)
  have hη : pairingBoundary d X n η=t.leading-s.boundaryStructure.leading := by
    have aux : ∀ (k : ℤ) (hk : k=(n-1)+1), ∀ z : GradingIndex (k-1),
        let q : GradingIndex (n-1) := ⟨z.val,by have hz:=z.property; omega⟩
        pairingBoundary d X k (v k hk) z = t.leading q - s.boundaryStructure.leading q := by
      intro k hk z
      subst k
      exact h₀ ⟨z.val,by have hz:=z.property; omega⟩
    funext z
    exact aux n (by omega) z
  let r : RelativeSymmetricStructure d f n := {
    boundaryStructure := t
    leading := s.leading + pushPairing d f n η
    higher j := s.higher j + pushPairing d f (n+(j+1:ℕ)) (ξ j)
    leadingBoundary := by
      rw [map_add,s.leadingBoundary,pushPairing_boundary,hη,map_sub]
      abel
    firstBoundary q := by
      let z : GradingIndex (n+1-1) := ⟨q.val,by have hq:=q.property; omega⟩
      change pairingBoundary d Y (n+1) (s.higher 0 + pushPairing d f (n+1) (ξ 0)) z = _
      rw [map_add,pushPairing_boundary,map_add,pushPairing_transpose]
      let j : GradingIndex ((n-1)+1) := ⟨q.val,by have hq:=q.property; omega⟩
      change pairingBoundary d Y (n+1) (s.higher 0) z +
        (projectiveAdjoint d (f.f q.val.1) ≫ pairingBoundary d X (n+1) (ξ 0) z ≫ f.f q.val.2) =
        pushPairing d f ((n-1)+1) (t.higher 0) j +
          -(s.leading q + pushPairing d f n η q -
            (gradedTranspose d Y n s.leading q + pushPairing d f n (gradedTranspose d X n η) q))
      have hξ : pairingBoundary d X (n+1) (ξ 0) z = t.higher 0 j-s.boundaryStructure.higher 0 j -
          (η q-gradedTranspose d X n η q) := by
        have aux : ∀ k l : ℤ, (hk : k=(n-1)+1) → (hl : l=(n-1)+2) → ∀ z : GradingIndex (l-1),
            let jj : GradingIndex ((n-1)+1) := ⟨z.val,by have hz:=z.property; omega⟩
            let qq : GradingIndex k := ⟨z.val,by have hz:=z.property; omega⟩
            pairingBoundary d X l (w 0 l (by omega)) z =
              t.higher 0 jj - s.boundaryStructure.higher 0 jj - (v k hk qq - gradedTranspose d X k (v k hk) qq) := by
          intro k l hk hl z
          subst k
          subst l
          exact h₁ ⟨z.val,by have hz:=z.property; omega⟩
        exact aux n (n+1) (by omega) (by omega) z
      simp only [hξ,sub_comp,comp_sub]
      let F (m : projectiveDualObj d (X.X q.val.1) ⟶ X.X q.val.2) :=
        projectiveAdjoint d (f.f q.val.1) ≫ m ≫ f.f q.val.2
      let S := s.leading q
      let T := gradedTranspose d Y n s.leading q
      let U := F (s.boundaryStructure.higher 0 j)
      let V := F (t.higher 0 j)
      let A := F (η q)
      let B := F (gradedTranspose d X n η q)
      have hS : pairingBoundary d Y (n+1) (s.higher 0) z=U+ -(S-T) := s.firstBoundary q
      rw [hS]
      change U+ -(S-T)+(V-U-(A-B)) = V+ -(S+A-(T+B))
      abel
    higherBoundary j q := by
      rw [map_add,pushPairing_boundary,map_add,pushPairing_transpose]
      let z : GradingIndex (n+(j+2:ℕ)-1) := ⟨q.val,by have hq:=q.property; omega⟩
      let k : GradingIndex ((n-1)+(j+2:ℕ)) := ⟨q.val,by have hq:=q.property; omega⟩
      change pairingBoundary d Y (n+(j+2:ℕ)) (s.higher (j+1)) z +
        (projectiveAdjoint d (f.f q.val.1) ≫ pairingBoundary d X (n+(j+2:ℕ)) (ξ (j+1)) z ≫ f.f q.val.2) =
        pushPairing d f ((n-1)+(j+2:ℕ)) (t.higher (j+1)) k +
          -(s.higher j q + pushPairing d f (n+(j+1:ℕ)) (ξ j) q +
            orientationSign ((j+2:ℕ):ℤ) • (gradedTranspose d Y _ (s.higher j) q +
              pushPairing d f _ (gradedTranspose d X _ (ξ j)) q))
      have hξ : pairingBoundary d X (n+(j+2:ℕ)) (ξ (j+1)) z =
          t.higher (j+1) k-s.boundaryStructure.higher (j+1) k -
          (ξ j q+orientationSign ((j+2:ℕ):ℤ) • gradedTranspose d X _ (ξ j) q) := by
        have aux : ∀ k l : ℤ, (hk : k=(n-1)+(j+2:ℕ)) → (hl : l=(n-1)+(j+3:ℕ)) →
            ∀ z : GradingIndex (l-1),
            let jj : GradingIndex ((n-1)+(j+2:ℕ)) := ⟨z.val,by have hz:=z.property; omega⟩
            let qq : GradingIndex k := ⟨z.val,by have hz:=z.property; omega⟩
            pairingBoundary d X l (w (j+1) l (by omega)) z =
              t.higher (j+1) jj - s.boundaryStructure.higher (j+1) jj -
                (w j k hk qq + orientationSign ((j+2:ℕ):ℤ) • gradedTranspose d X k (w j k hk) qq) := by
          intro k l hk hl z
          subst k
          subst l
          exact h₂ j ⟨z.val,by have hz:=z.property; omega⟩
        exact aux (n+(j+1:ℕ)) (n+(j+2:ℕ)) (by omega) (by omega) z
      rw [s.higherBoundary j q,hξ,sub_comp,sub_comp,add_comp,zsmul_comp,comp_sub,comp_sub,comp_add,comp_zsmul,
        smul_add]
      let F (m : projectiveDualObj d (X.X q.val.1) ⟶ X.X q.val.2) :=
        projectiveAdjoint d (f.f q.val.1) ≫ m ≫ f.f q.val.2
      let S := s.higher j q
      let T := gradedTranspose d Y _ (s.higher j) q
      let U := F (s.boundaryStructure.higher (j+1) k)
      let V := F (t.higher (j+1) k)
      let A := F (ξ j q)
      let B := F (gradedTranspose d X _ (ξ j) q)
      let ε := orientationSign ((j+2:ℕ):ℤ)
      change U+ -(S+ε•T)+(V-U-(A+ε•B)) = V+ -(S+A+(ε•T+ε•B))
      abel }
  refine ⟨r,rfl,⟨relativeBoundaryHomotopy d s r η ?_ rfl⟩⟩
  change t.leading=s.boundaryStructure.leading+pairingBoundary d X n η
  rw [hη]
  abel

end Novikov.AdditiveAdjoint
