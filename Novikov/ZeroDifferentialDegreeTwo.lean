module

public import Novikov.RationalSkewLagrangian
public import Novikov.ZeroDifferentialSplitPair

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open scoped Classical ZeroObject

namespace Novikov

open AdditiveAdjoint

abbrev RationalMatrixChain := ProjectiveChain (C:=Mat_ (SingleObj ℚ))

variable {X : RationalMatrixChain} (Q : RationalMatrixProjective)

abbrev degreeTwoLower (X : RationalMatrixChain) (Q : RationalMatrixProjective) : RationalMatrixChain where
  X j := if j=1 then Q else if j<1 then X.X j else 0
  d _ _ := 0

abbrev degreeTwoUpper (X : RationalMatrixChain) (Q : RationalMatrixProjective) : RationalMatrixChain where
  X j := if j=1 then projectiveDualObj rationalMatrixAdjoint Q else if 1<j then X.X j else 0
  d _ _ := 0

def degreeTwoLowerProjAt (q : X.X 1 ⟶ Q) (j : ℤ) : X.X j ⟶ (degreeTwoLower X Q).X j :=
  if h : j=1 then eqToHom (congrArg X.X h) ≫ q ≫ eqToHom (by simp [h])
  else if h' : j<1 then eqToHom (by simp [h,h'])
  else 0

def degreeTwoUpperInclAt (k : projectiveDualObj rationalMatrixAdjoint Q ⟶ X.X 1) (j : ℤ) :
    (degreeTwoUpper X Q).X j ⟶ X.X j :=
  if h : j=1 then eqToHom (by simp [h]) ≫ k ≫ eqToHom (congrArg X.X h.symm)
  else if h' : 1<j then eqToHom (by simp [h,h'])
  else 0

def degreeTwoUpperRetractAt (r : X.X 1 ⟶ projectiveDualObj rationalMatrixAdjoint Q) (j : ℤ) :
    X.X j ⟶ (degreeTwoUpper X Q).X j :=
  if h : j=1 then eqToHom (congrArg X.X h) ≫ r ≫ eqToHom (by simp [h])
  else if h' : 1<j then eqToHom (by simp [h,h'])
  else 0

def degreeTwoLowerSectionAt (s : Q ⟶ X.X 1) (j : ℤ) :
    (degreeTwoLower X Q).X j ⟶ X.X j :=
  if h : j=1 then eqToHom (by simp [h]) ≫ s ≫ eqToHom (congrArg X.X h.symm)
  else if h' : j<1 then eqToHom (by simp [h,h'])
  else 0

def degreeTwoLowerProj (q : X.X 1 ⟶ Q) (hX : ∀ i j, X.d i j=0) : X ⟶ degreeTwoLower X Q where
  f := degreeTwoLowerProjAt Q q
  comm' i j _ := by rw [hX]; simp

def degreeTwoUpperIncl (k : projectiveDualObj rationalMatrixAdjoint Q ⟶ X.X 1) (hX : ∀ i j, X.d i j=0) :
    degreeTwoUpper X Q ⟶ X where
  f := degreeTwoUpperInclAt Q k
  comm' i j _ := by rw [hX]; simp

theorem degreeTwoLower_isZero (j : ℤ) (hj : 1<j) : IsZero ((degreeTwoLower X Q).X j) := by
  change IsZero (if j=1 then Q else if j<1 then X.X j else 0)
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  exact isZero_zero _

theorem degreeTwoUpper_isZero (j : ℤ) (hj : j<1) : IsZero ((degreeTwoUpper X Q).X j) := by
  change IsZero (if j=1 then projectiveDualObj rationalMatrixAdjoint Q else if 1<j then X.X j else 0)
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  exact isZero_zero _

def degreeTwoDecomposition (q : X.X 1 ⟶ Q) (k : projectiveDualObj rationalMatrixAdjoint Q ⟶ X.X 1)
    (r : X.X 1 ⟶ projectiveDualObj rationalMatrixAdjoint Q) (s : Q ⟶ X.X 1)
    (hX : ∀ i j, X.d i j=0)
    (hkr : k≫r=𝟙 _) (hsq : s≫q=𝟙 _) (hkq : k≫q=0) (hsr : s≫r=0)
    (hI : r≫k+q≫s=𝟙 _) :
    DegreewiseSplit (degreeTwoUpperIncl Q k hX) (degreeTwoLowerProj Q q hX) where
  retract := degreeTwoUpperRetractAt Q r
  sectionHom := degreeTwoLowerSectionAt Q s
  inclusion_retract := by
    intro j
    rcases lt_trichotomy j 1 with hj|rfl|hj
    · exact (degreeTwoUpper_isZero Q j hj).eq_of_src _ _
    · simpa [degreeTwoUpperIncl,degreeTwoUpperInclAt,degreeTwoUpperRetractAt] using hkr
    · simp [degreeTwoUpperIncl,degreeTwoUpperInclAt,degreeTwoUpperRetractAt,ne_of_gt hj,hj]
  section_projection := by
    intro j
    rcases lt_trichotomy j 1 with hj|rfl|hj
    · simp [degreeTwoLowerProj,degreeTwoLowerProjAt,degreeTwoLowerSectionAt,ne_of_lt hj,hj]
    · simpa [degreeTwoLowerProj,degreeTwoLowerProjAt,degreeTwoLowerSectionAt] using hsq
    · exact (degreeTwoLower_isZero Q j hj).eq_of_src _ _
  inclusion_projection := by
    intro j
    rcases lt_trichotomy j 1 with hj|rfl|hj
    · exact (degreeTwoUpper_isZero Q j hj).eq_of_src _ _
    · simpa [degreeTwoUpperIncl,degreeTwoUpperInclAt,degreeTwoLowerProj,degreeTwoLowerProjAt] using hkq
    · exact (degreeTwoLower_isZero Q j hj).eq_of_tgt _ _
  section_retract := by
    intro j
    rcases lt_trichotomy j 1 with hj|rfl|hj
    · exact (degreeTwoUpper_isZero Q j hj).eq_of_tgt _ _
    · simpa [degreeTwoLowerSectionAt,degreeTwoUpperRetractAt] using hsr
    · exact (degreeTwoLower_isZero Q j hj).eq_of_src _ _
  split_identity := by
    intro j
    rcases lt_trichotomy j 1 with hj|rfl|hj
    · simp [degreeTwoUpperIncl,degreeTwoUpperInclAt,degreeTwoUpperRetractAt,
        degreeTwoLowerProj,degreeTwoLowerProjAt,degreeTwoLowerSectionAt,ne_of_lt hj,hj,not_lt_of_ge hj.le]
    · simpa [degreeTwoUpperIncl,degreeTwoUpperInclAt,degreeTwoUpperRetractAt,
        degreeTwoLowerProj,degreeTwoLowerProjAt,degreeTwoLowerSectionAt] using hI
    · simp [degreeTwoUpperIncl,degreeTwoUpperInclAt,degreeTwoUpperRetractAt,
        degreeTwoLowerProj,degreeTwoLowerProjAt,degreeTwoLowerSectionAt,ne_of_gt hj,hj,not_lt_of_ge hj.le]

set_option backward.isDefEq.respectTransparency false in
theorem zeroDifferentialRationalDegreeTwo_class_zero
    (p : SymmetricPoincareComplex rationalMatrixAdjoint 2)
    (hX : ∀ i j, p.chain.d i j=0)
    (hT : gradedTranspose rationalMatrixAdjoint p.chain 2 p.structureData.leading=p.structureData.leading)
    (hh : ∀ j, p.structureData.higher j=0) :
    symmetricLClass rationalMatrixAdjoint p=0 := by
  let d := rationalMatrixAdjoint
  let X := p.chain
  let b := p.structureData.leading ⟨(1,1),by decide⟩
  have hbIso : IsIso b := by
    let : IsIso (p.structureData.chainMap d) := zeroDifferentialPoincare_chainMap_isIso d p hX
    let F := HomologicalComplex.eval (Karoubi (Mat_ (SingleObj ℚ))) (ComplexShape.down ℤ) 1
    exact (inferInstance : IsIso (F.map (p.structureData.chainMap d)))
  let : IsIso b := hbIso
  have hb : pairingTranspose d b=-b := by
    have he := congrFun hT (⟨(1,1),by decide⟩ : GradingIndex 2)
    change orientationSign (1*1) • pairingTranspose d b=b at he
    rw [show orientationSign (1*1)= -1 by decide,neg_one_zsmul] at he
    exact neg_eq_iff_eq_neg.mp he
  obtain ⟨Q,q,r,s,hkr,hsq,hkq,hsr,hId⟩ := rationalSkewLagrangian_split (X.X 1) (asIso b) hb
  let k := projectiveAdjoint d q≫b
  let A := degreeTwoLower X Q
  let B := degreeTwoUpper X Q
  let g := degreeTwoUpperIncl Q k hX
  let f := degreeTwoLowerProj Q q hX
  let S := degreeTwoDecomposition Q q k r s hX hkr hsq hkq hsr hId
  have hA : ∀ i j, A.d i j=0 := fun _ _ => rfl
  have hB : ∀ i j, B.d i j=0 := fun _ _ => rfl
  let l₁ : Q ≅ A.X 1 := eqToIso (by simp [A])
  let u₁ : projectiveDualObj rationalMatrixAdjoint Q ≅ B.X 1 := eqToIso (by simp [B])
  have hl₁ : f.f 1 = q ≫ l₁.hom := by simp [f,degreeTwoLowerProj,degreeTwoLowerProjAt,l₁]
  have hu₁ : S.retract 1 = r ≫ u₁.hom := by simp [S,degreeTwoDecomposition,degreeTwoUpperRetractAt,u₁]
  have hI : pushPairing d f 2 p.structureData.leading=0 := by
    funext t
    obtain ⟨⟨i,j⟩,hij⟩ := t
    dsimp at hij
    change projectiveAdjoint d (f.f i) ≫ p.structureData.leading ⟨(i,j),hij⟩ ≫ f.f j=0
    by_cases hi : (1 : ℤ) < i
    · rw [(degreeTwoLower_isZero Q i hi).eq_of_tgt (f.f i) 0,projectiveAdjoint_zero,zero_comp]
    · by_cases hj : (1 : ℤ) < j
      · exact (degreeTwoLower_isZero Q j hj).eq_of_tgt _ _
      · have ei : i=1 := by omega
        have ej : j=1 := by omega
        subst i; subst j
        change projectiveAdjoint d (f.f 1) ≫ b ≫ f.f 1 = 0
        rw [hl₁,projectiveAdjoint_comp]
        have hz : projectiveAdjoint d q ≫ b ≫ q = 0 := by
          rw [←Category.assoc]
          exact hkq
        simpa only [Category.assoc,zero_comp,comp_zero] using
          congrArg (fun t => projectiveAdjoint d l₁.hom ≫ t ≫ l₁.hom) hz
  have hbA : boundedProjectiveChain A := by
    obtain ⟨l,u,hu⟩ := p.bounded
    refine ⟨min l 1,max u 1,?_⟩
    intro i hi
    by_cases h : (1 : ℤ) < i
    · exact degreeTwoLower_isZero Q i h
    · have h' : i < 1 := by omega
      let e : A.X i ≅ X.X i := eqToIso (by simp [A,ne_of_lt h',h'])
      have hi' : i < l ∨ u < i := by omega
      exact (hu i hi').of_iso e
  have ht : IsIso (zeroDifferentialSplitRelativeTop d p S hA hB) := by
    have hc : ∀ i, IsIso ((zeroDifferentialSplitRelativeTop d p S hA hB).f i) := by
      intro i
      let j := i-1
      let a := 3-i
      have ha : a=2-j := by dsimp [a,j]; omega
      rcases lt_trichotomy j 1 with hj|hj|hj
      · have h'a : 1 < a := by omega
        have h₀ : IsZero ((projectiveDualChain d 3 A).X i) :=
          projectiveDualObj_isZero d (degreeTwoLower_isZero Q a h'a)
        have h₁ : IsZero ((degreeShiftUp B).X i) := degreeTwoUpper_isZero Q j hj
        exact h₀.isIso h₁ _
      · have hi : i=2 := by dsimp [j] at hj; omega
        subst i
        change IsIso (orientationSign (3-2+1) • (projectiveAdjoint d (f.f 1) ≫ b ≫ S.retract 1))
        rw [show orientationSign (3-2+1)=1 by decide,one_zsmul,hl₁,hu₁,projectiveAdjoint_comp]
        have he : projectiveAdjoint d l₁.hom ≫ projectiveAdjoint d q ≫ b ≫ r ≫ u₁.hom =
            projectiveAdjoint d l₁.hom ≫ u₁.hom := by
          have hk : (projectiveAdjoint d q ≫ b) ≫ r=𝟙 (projectiveDualObj d Q) := hkr
          simpa only [Category.assoc,Category.id_comp] using
            congrArg (fun t : projectiveDualObj d Q ⟶ projectiveDualObj d Q => projectiveAdjoint d l₁.hom ≫ t ≫ u₁.hom) hk
        rw [Category.assoc,he]
        let : IsIso (projectiveAdjoint d l₁.hom) := isIso_projectiveAdjoint d l₁.hom
        infer_instance
      · have h'a : a < 1 := by omega
        let v : X.X a ≅ A.X a := eqToIso (by simp [A,ne_of_lt h'a,h'a])
        let w : X.X j ≅ B.X j := eqToIso (by simp [B,ne_of_gt hj,hj])
        let ψ := p.structureData.leading ⟨(a,j),by dsimp [a,j]; omega⟩
        have hψ : IsIso ψ := by
          let H : ∀ a' : ℤ, a'=2-j → Prop := fun a' _ => IsIso (p.structureData.leading ⟨(a',j),by dsimp; omega⟩)
          have hr : H (2-j) rfl := by
            let : IsIso (p.structureData.chainMap d) := zeroDifferentialPoincare_chainMap_isIso d p hX
            let F := HomologicalComplex.eval (Karoubi (Mat_ (SingleObj ℚ))) (ComplexShape.down ℤ) j
            exact (inferInstance : IsIso (F.map (p.structureData.chainMap d)))
          have hs : ∀ (a' : ℤ) (ha' : a'=2-j), H a' ha' := by
            intro a' ha'
            subst a'
            exact hr
          exact hs a ha
        let : IsIso (projectiveAdjoint d v.hom) := isIso_projectiveAdjoint d v.hom
        let : IsIso ψ := hψ
        have hV : f.f a=v.hom := by
          simp [f,degreeTwoLowerProj,degreeTwoLowerProjAt,ne_of_lt h'a,h'a,v]
        have hW : S.retract j=w.hom := by
          simp [S,degreeTwoDecomposition,degreeTwoUpperRetractAt,ne_of_gt hj,hj,w]
        let U := signedIdentityIso (projectiveDualObj d (A.X a)) (3-i+1)
        change IsIso ((orientationSign (3-i+1) • (projectiveAdjoint d (f.f a) ≫ ψ ≫ S.retract j)) :
          (projectiveDualChain d 3 A).X i ⟶ (degreeShiftUp B).X i)
        rw [hV,hW]
        have he : U.hom≫projectiveAdjoint d v.hom≫ψ≫w.hom =
            orientationSign (3-i+1) • (projectiveAdjoint d v.hom≫ψ≫w.hom) := by
          change (orientationSign (3-i+1) • 𝟙 _) ≫ _ = _
          rw [zsmul_comp,Category.id_comp]
        rw [←he]
        infer_instance
    exact HomologicalComplex.Hom.isIso_of_components _
  exact zeroDifferentialSplitLClass_zero d p S hA hB hT hI hbA ht hh

end Novikov
