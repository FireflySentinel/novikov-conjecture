module

public import Novikov.SemisimpleProjectiveComplex
public import Novikov.ZeroDifferentialSplitting
public import Novikov.ComplexRingLPeriodicity

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex.homotopyCofiber

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
variable [HasZeroObject (Karoubi C)] (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

section OddPair

variable (p : SymmetricPoincareComplex d 1) (hX : ∀ i j, p.chain.d i j=0)
variable (hT : gradedTranspose d p.chain 1 p.structureData.leading=p.structureData.leading)

abbrev upperOddPart := zeroDifferentialPart p.chain (fun i => 0 < i)
abbrev lowerOddPart := zeroDifferentialPart p.chain (fun i => ¬ (0 < i))

abbrev oddPairInclusion := zeroDifferentialPartProj p.chain (fun i => ¬ (0 < i)) hX

abbrev oddPairKernelInclusion := zeroDifferentialPartIncl p.chain (fun i => 0 < i) hX

omit [HasFiniteBiproducts C] in
theorem oddPair_boundary_zero : pushPairing d (oddPairInclusion d p hX) 1 p.structureData.leading = 0 := by
  funext t
  obtain ⟨⟨i,j⟩,hij⟩ := t
  dsimp at hij
  change projectiveAdjoint d ((oddPairInclusion d p hX).f i) ≫ p.structureData.leading ⟨(i,j),hij⟩ ≫
    (oddPairInclusion d p hX).f j = 0
  by_cases hi : 0 < i
  · rw [(zeroDifferentialPart_isZero p.chain (fun i => ¬ (0 < i)) (not_not_intro hi)).eq_of_tgt
      ((oddPairInclusion d p hX).f i) 0,projectiveAdjoint_zero,zero_comp]
  · have hj : 0 < j := by omega
    exact (zeroDifferentialPart_isZero p.chain (fun i => ¬ (0 < i)) (not_not_intro hj)).eq_of_tgt _ _

def zeroDifferentialOddRelativeStructure : RelativeSymmetricStructure d (oddPairInclusion d p hX) 2 :=
  relativeSymmetricPairingStructure d p.structureData.leading p.structureData.leadingCycle hT 0
    (by rw [map_zero]; exact (oddPair_boundary_zero d p hX).symm) (map_zero _)

set_option backward.isDefEq.respectTransparency false in
def zeroDifferentialOddRelativeTop : projectiveDualChain d 2 (lowerOddPart d p) ⟶ degreeShiftUp (upperOddPart d p) where
  f i := orientationSign (2-i+1) • (projectiveAdjoint d ((oddPairInclusion d p hX).f (2-i)) ≫
    p.structureData.leading ⟨(2-i,i-1),by dsimp; omega⟩ ≫
    (zeroDifferentialPartProj p.chain (fun i => 0 < i) hX).f (i-1))
  comm' i j _ := by
    change _ ≫ (-(0 : (upperOddPart d p).X (i-1) ⟶ (upperOddPart d p).X (j-1))) =
      (orientationSign (2-i+1) • projectiveAdjoint d (0 : (lowerOddPart d p).X (2-j) ⟶
        (lowerOddPart d p).X (2-i))) ≫ _
    rw [neg_zero,projectiveAdjoint_zero,smul_zero,comp_zero,zero_comp]

omit [HasZeroObject (Karoubi C)] [HasFiniteBiproducts C] in
theorem isIso_projectiveAdjoint {P Q : Karoubi C} (f : P ⟶ Q) [IsIso f] : IsIso (projectiveAdjoint d f) := by
  constructor
  refine ⟨projectiveAdjoint d (inv f),?_,?_⟩
  · rw [← projectiveAdjoint_comp,IsIso.inv_hom_id,projectiveAdjoint_id]
  · rw [← projectiveAdjoint_comp,IsIso.hom_inv_id,projectiveAdjoint_id]

set_option backward.isDefEq.respectTransparency false in
omit [HasFiniteBiproducts C] in
theorem zeroDifferentialOddRelativeTop_isIso : IsIso (zeroDifferentialOddRelativeTop d p hX) := by
  have hi : ∀ i, IsIso ((zeroDifferentialOddRelativeTop d p hX).f i) := by
    intro i
    let A := lowerOddPart d p
    let B := upperOddPart d p
    let k := i-1
    let a := 2-i
    have h₀ : a=1-k := by dsimp [a,k]; omega
    by_cases hk : 0 < k
    · have ha : ¬(0 < a) := by dsimp [a,k] at hk ⊢; omega
      let v : p.chain.X a ≅ A.X a := (zeroDifferentialPartIso p.chain (fun j => ¬ (0 < j)) ha).symm
      let w : p.chain.X k ≅ B.X k := (zeroDifferentialPartIso p.chain (fun j => 0 < j) hk).symm
      have hψ : IsIso (p.structureData.leading ⟨(a,k),by dsimp [a,k]; omega⟩) := by
        let H : ∀ a' : ℤ, a'=1-k → Prop := fun a' ha' =>
          IsIso (p.structureData.leading ⟨(a',k),by dsimp; omega⟩)
        have hr : H (1-k) rfl := by
          let : IsIso (p.structureData.chainMap d) := zeroDifferentialPoincare_chainMap_isIso d p hX
          let F := HomologicalComplex.eval (Karoubi C) (ComplexShape.down ℤ) k
          exact (inferInstance : IsIso (F.map (p.structureData.chainMap d)))
        have hs : ∀ (a' : ℤ) (ha' : a'=1-k), H a' ha' := by
          intro a' ha'
          subst a'
          exact hr
        exact hs a h₀
      have hv : IsIso (projectiveAdjoint d v.hom) := isIso_projectiveAdjoint d v.hom
      let φ := p.structureData.leading ⟨(a,k),by dsimp [a,k]; omega⟩
      let E := signedIdentityIso (projectiveDualObj d (A.X a)) (2-i+1)
      change IsIso ((orientationSign (2-i+1) • (projectiveAdjoint d ((oddPairInclusion d p hX).f a) ≫
        φ ≫ (zeroDifferentialPartProj p.chain (fun i => 0 < i) hX).f k)) :
        (projectiveDualChain d 2 A).X i ⟶ (degreeShiftUp B).X i)
      have hV : (oddPairInclusion d p hX).f a=v.hom := dite_eq_left ha
      have hW : (zeroDifferentialPartProj p.chain (fun i => 0 < i) hX).f k=w.hom := dite_eq_left hk
      rw [hV,hW]
      have hiso : IsIso φ := hψ
      have he : E.hom ≫ projectiveAdjoint d v.hom ≫ φ ≫ w.hom =
          orientationSign (2-i+1) • (projectiveAdjoint d v.hom ≫ φ ≫ w.hom) := by
        change (orientationSign (2-i+1) • 𝟙 (projectiveDualObj d (A.X a))) ≫ _ = _
        rw [zsmul_comp,Category.id_comp]
      rw [← he]
      infer_instance
    · have ha : 0 < a := by dsimp [a,k] at hk ⊢; omega
      have hza : IsZero ((projectiveDualChain d 2 A).X i) :=
        projectiveDualObj_isZero d (zeroDifferentialPart_isZero p.chain (fun i => ¬ (0 < i)) (not_not_intro ha))
      have hzb : IsZero ((degreeShiftUp B).X i) := zeroDifferentialPart_isZero p.chain (fun i => 0 < i) hk
      exact hza.isIso hzb _
  exact HomologicalComplex.Hom.isIso_of_components _

set_option backward.isDefEq.respectTransparency false in
theorem zeroDifferentialOddRelative_factor :
    relativeStructureChainMap d (zeroDifferentialOddRelativeStructure d p hX hT) =
      zeroDifferentialOddRelativeTop d p hX ≫
        (coneSplitEpiKernelEquiv (zeroDifferentialDecomposition p.chain (fun i => 0 < i) hX)).hom := by
  apply HomologicalComplex.Hom.ext
  funext i
  let j := i-1
  let a := 2-i
  let f := oddPairInclusion d p hX
  let g := oddPairKernelInclusion d p hX
  let r := zeroDifferentialPartProj p.chain (fun i => 0 < i) hX
  have hij : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
  let B := upperOddPart d p
  let e := coneSplitEpiKernelEquiv (zeroDifferentialDecomposition p.chain (fun i => 0 < i) hX)
  by_cases hj : 0 < j
  · have he : e.hom.f i = g.f j ≫ inlX f j i hij := by
      have hh := coneSplitEpiKernelEquiv_component (zeroDifferentialDecomposition p.chain (fun i => 0 < i) hX) i j hij
      change e.hom.f i = eqToHom (rfl : B.X j=B.X j) ≫ g.f j ≫ inlX f j i hij at hh
      simpa only [eqToHom_refl,Category.id_comp] using hh
    change (orientationSign (2-i+1) • (projectiveAdjoint d (f.f a) ≫
        p.structureData.leading ⟨(a,j),by dsimp [a,j]; omega⟩)) ≫ inlX f j i hij +
          (0 : projectiveDualObj d ((lowerOddPart d p).X a) ⟶ (lowerOddPart d p).X i) ≫ inrX f i =
      (orientationSign (2-i+1) • (projectiveAdjoint d (f.f a) ≫
        p.structureData.leading ⟨(a,j),by dsimp [a,j]; omega⟩ ≫ r.f j)) ≫ e.hom.f i
    have hg : r.f j ≫ g.f j = 𝟙 _ := by
      change (if h : 0 < j then (zeroDifferentialPartIso p.chain (fun i => 0 < i) h).inv else 0) ≫
        (if h : 0 < j then (zeroDifferentialPartIso p.chain (fun i => 0 < i) h).hom else 0) = _
      rw [dite_eq_left hj,dite_eq_left hj,Iso.inv_hom_id]
    rw [he,zero_comp,add_zero,zsmul_comp,zsmul_comp]
    simp only [Category.assoc]
    rw [← Category.assoc (r.f j) (g.f j),hg,Category.id_comp]
  · have ha : 0 < a := by dsimp [a,j] at hj ⊢; omega
    have hz : IsZero ((projectiveDualChain d 2 (lowerOddPart d p)).X i) :=
      projectiveDualObj_isZero d (zeroDifferentialPart_isZero p.chain (fun i => ¬ (0 < i)) (not_not_intro ha))
    exact hz.eq_of_src _ _

set_option backward.isDefEq.respectTransparency false in
def zeroDifferentialOddPoincarePair : SymmetricPoincarePair d 2 := by
  let A := lowerOddPart d p
  let B := upperOddPart d p
  let f := oddPairInclusion d p hX
  let s := zeroDifferentialOddRelativeStructure d p hX hT
  let t := zeroDifferentialOddRelativeTop d p hX
  letI : IsIso t := zeroDifferentialOddRelativeTop_isIso d p hX
  let e := (HomotopyEquiv.ofIso (asIso t)).trans
    (coneSplitEpiKernelEquiv (zeroDifferentialDecomposition p.chain (fun i => 0 < i) hX))
  have he : e.hom = relativeStructureChainMap d s := (zeroDifferentialOddRelative_factor d p hX hT).symm
  let e' := e.copy (Homotopy.ofEq he)
  have hA : boundedProjectiveChain A := by
    obtain ⟨l,r,h⟩ := p.bounded
    refine ⟨l,r,?_⟩
    intro i hi
    by_cases hh : ¬ (0 < i)
    · exact (h i hi).of_iso (zeroDifferentialPartIso p.chain _ hh)
    · exact zeroDifferentialPart_isZero p.chain _ hh
  exact {
    boundaryChain := p.chain
    chain := A
    boundaryBounded := p.bounded
    bounded := hA
    inclusion := f
    relativeStructure := s
    boundaryInverse := p.homotopyInverse
    boundaryFormInv := p.formInv
    boundaryInvForm := p.invForm
    relativeForm := e'.hom
    relativeFormula _ := rfl
    relativeInverse := e'.inv
    relativeFormInv := e'.homotopyHomInvId
    relativeInvForm := e'.homotopyInvHomId }

theorem zeroDifferentialOddPoincarePair_boundary (hh : ∀ j, p.structureData.higher j=0) :
    (zeroDifferentialOddPoincarePair d p hX hT).boundary d = p := by
  obtain ⟨X,hB,ψ,g,hl,hr⟩ := p
  obtain ⟨φ,γ,hc,h₁,hn⟩ := ψ
  have hγ : γ=fun _ => 0 := funext hh
  subst γ
  rfl

include hX hT in
theorem zeroDifferentialOddLClass_zero (hh : ∀ j, p.structureData.higher j=0) :
    symmetricLClass d p = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure
    (.boundary p ⟨zeroDifferentialOddPoincarePair d p hX hT,zeroDifferentialOddPoincarePair_boundary d p hX hT hh⟩))

end OddPair

end Novikov.AdditiveAdjoint

namespace Novikov

open AdditiveAdjoint

universe u

variable {R : Type u} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R] [IsSemisimpleRing R]

local instance semisimpleComplexSingleObjLinear : CategoryTheory.Linear ℂ (SingleObj R) where
  homModule _ _ := inferInstanceAs (Module ℂ R)
  smul_comp _ _ _ c f g := mul_smul_comm c (g : R) (f : R)
  comp_smul _ _ _ f c g := smul_mul_assoc c (g : R) (f : R)

set_option backward.isDefEq.respectTransparency false in
omit [StarModule ℂ R] in
theorem semisimpleProjectiveL_one_class_zero (p : (singleObjAdjointData R).matrixAdjointData.SymmetricPoincareComplex 1) :
    (singleObjAdjointData R).matrixAdjointData.symmetricLClass p=0 := by
  let d := (singleObjAdjointData R).matrixAdjointData
  obtain ⟨q,hh,hT,he⟩ := (singleObjAdjointData R).complexProjectiveStrictification p
  let H := semisimpleProjectiveDifferentialSplittings q.chain
  have hB : boundedProjectiveChain H.homologyChain := by
    obtain ⟨l,r,h⟩ := q.bounded
    exact ⟨l,r,fun i hi => H.homologyChain_component_isZero i (h i hi)⟩
  let e := H.homologyChainEquiv
  let r := pushPoincareComplex d q e hB
  have hr : (∀ i j, r.chain.d i j=0) := fun _ _ => rfl
  have hT' : gradedTranspose d r.chain 1 r.structureData.leading=r.structureData.leading := by
    change gradedTranspose d H.homologyChain 1 (pushPairing d e.hom 1 q.structureData.leading) = _
    rw [pushPairing_transpose,hT]
    rfl
  have hh' : ∀ j, r.structureData.higher j=0 := by
    intro j
    change pushPairing d e.hom _ (q.structureData.higher j) = 0
    rw [hh,map_zero]
  exact he.trans ((symmetricLClass_equivalent d q r (pushPoincareComplex_equivalent d q e hB)).trans
    (zeroDifferentialOddLClass_zero d r hr hT' hh'))

omit [StarModule ℂ R] in
theorem semisimpleProjectiveL_one_subsingleton : Subsingleton (RingProjectiveL R 1) := by
  let d := (singleObjAdjointData R).matrixAdjointData
  have h : AddMonoidHom.id (RingProjectiveL R 1) = 0 :=
    symmetricLClass_hom_ext d (fun p => semisimpleProjectiveL_one_class_zero p)
  exact ⟨fun x y => (DFunLike.congr_fun h x).trans (DFunLike.congr_fun h y).symm⟩

theorem semisimpleProjectiveL_odd_subsingleton (n : ℤ) (hn : Odd n) : Subsingleton (RingProjectiveL R n) := by
  obtain ⟨k,hk⟩ := hn
  have hn' : 1+2*k=n := by omega
  let W (j : ℤ) := RingProjectiveL R j
  let e := (linearPeriodicityIterate W (fun j => (complexRingLPeriodicity R j).toIntLinearEquiv) 1 k).trans
    (linearPeriodicityTransport W hn')
  let : Subsingleton (RingProjectiveL R 1) := semisimpleProjectiveL_one_subsingleton
  exact e.symm.injective.subsingleton

theorem finiteGroupProjectiveL_odd_subsingleton (G : Type u) [Group G] [Finite G] (n : ℤ) (hn : Odd n) :
    Subsingleton (RingProjectiveL (MonoidAlgebra ℂ G) n) := by
  let : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast (Nat.card_pos (α := G)).ne'⟩
  let : StarModule ℂ (MonoidAlgebra ℂ G) := ⟨fun c a => by
    apply MonoidAlgebra.coeffEquiv.injective
    apply Finsupp.ext
    intro g
    change (groupRingInvolution G (c • a)).coeff g = (star c • groupRingInvolution G a).coeff g
    rw [groupRingInvolution_apply,MonoidAlgebra.coeff_smul_apply,MonoidAlgebra.coeff_smul_apply,
      groupRingInvolution_apply,star_smul]⟩
  exact semisimpleProjectiveL_odd_subsingleton n hn

end Novikov
