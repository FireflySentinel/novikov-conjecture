module

public import Novikov.SemisimpleOddL
public import Novikov.ProjectiveLPeriodicity

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex.homotopyCofiber

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
variable [HasZeroObject (Karoubi C)] (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

section DegreeThree

variable (p : SymmetricPoincareComplex d 3) (hX : ∀ i j, p.chain.d i j=0)
variable (hT : gradedTranspose d p.chain 3 p.structureData.leading=p.structureData.leading)

abbrev upperDegreeThreePart := zeroDifferentialPart p.chain (fun i => 1 < i)
abbrev lowerDegreeThreePart := zeroDifferentialPart p.chain (fun i => ¬ (1 < i))

abbrev degreeThreePairInclusion := zeroDifferentialPartProj p.chain (fun i => ¬ (1 < i)) hX

abbrev degreeThreePairKernelInclusion := zeroDifferentialPartIncl p.chain (fun i => 1 < i) hX

omit [HasFiniteBiproducts C] in
theorem degreeThreePair_boundary_zero : pushPairing d (degreeThreePairInclusion d p hX) 3 p.structureData.leading = 0 := by
  funext t
  obtain ⟨⟨i,j⟩,hij⟩ := t
  dsimp at hij
  change projectiveAdjoint d ((degreeThreePairInclusion d p hX).f i) ≫ p.structureData.leading ⟨(i,j),hij⟩ ≫
    (degreeThreePairInclusion d p hX).f j = 0
  by_cases hi : 1 < i
  · rw [(zeroDifferentialPart_isZero p.chain (fun i => ¬ (1 < i)) (not_not_intro hi)).eq_of_tgt
      ((degreeThreePairInclusion d p hX).f i) 0,projectiveAdjoint_zero,zero_comp]
  · have hj : 1 < j := by omega
    exact (zeroDifferentialPart_isZero p.chain (fun i => ¬ (1 < i)) (not_not_intro hj)).eq_of_tgt _ _

def zeroDifferentialDegreeThreeRelativeStructure : RelativeSymmetricStructure d (degreeThreePairInclusion d p hX) 4 :=
  relativeSymmetricPairingStructure d p.structureData.leading p.structureData.leadingCycle hT 0
    (by rw [map_zero]; exact (degreeThreePair_boundary_zero d p hX).symm) (map_zero _)

set_option backward.isDefEq.respectTransparency false in
def zeroDifferentialDegreeThreeRelativeTop : projectiveDualChain d 4 (lowerDegreeThreePart d p) ⟶ degreeShiftUp (upperDegreeThreePart d p) where
  f i := orientationSign (4-i+1) • (projectiveAdjoint d ((degreeThreePairInclusion d p hX).f (4-i)) ≫
    p.structureData.leading ⟨(4-i,i-1),by dsimp; omega⟩ ≫
    (zeroDifferentialPartProj p.chain (fun i => 1 < i) hX).f (i-1))
  comm' i j _ := by
    change _ ≫ (-(0 : (upperDegreeThreePart d p).X (i-1) ⟶ (upperDegreeThreePart d p).X (j-1))) =
      (orientationSign (4-i+1) • projectiveAdjoint d (0 : (lowerDegreeThreePart d p).X (4-j) ⟶
        (lowerDegreeThreePart d p).X (4-i))) ≫ _
    rw [neg_zero,projectiveAdjoint_zero,smul_zero,comp_zero,zero_comp]

set_option backward.isDefEq.respectTransparency false in
omit [HasFiniteBiproducts C] in
theorem zeroDifferentialDegreeThreeRelativeTop_isIso : IsIso (zeroDifferentialDegreeThreeRelativeTop d p hX) := by
  have hi : ∀ i, IsIso ((zeroDifferentialDegreeThreeRelativeTop d p hX).f i) := by
    intro i
    let A := lowerDegreeThreePart d p
    let B := upperDegreeThreePart d p
    let k := i-1
    let a := 4-i
    have h₀ : a=3-k := by dsimp [a,k]; omega
    by_cases hk : 1 < k
    · have ha : ¬(1 < a) := by dsimp [a,k] at hk ⊢; omega
      let v : p.chain.X a ≅ A.X a := (zeroDifferentialPartIso p.chain (fun j => ¬ (1 < j)) ha).symm
      let w : p.chain.X k ≅ B.X k := (zeroDifferentialPartIso p.chain (fun j => 1 < j) hk).symm
      have hψ : IsIso (p.structureData.leading ⟨(a,k),by dsimp [a,k]; omega⟩) := by
        let H : ∀ a' : ℤ, a'=3-k → Prop := fun a' ha' =>
          IsIso (p.structureData.leading ⟨(a',k),by dsimp; omega⟩)
        have hr : H (3-k) rfl := by
          let : IsIso (p.structureData.chainMap d) := zeroDifferentialPoincare_chainMap_isIso d p hX
          let F := HomologicalComplex.eval (Karoubi C) (ComplexShape.down ℤ) k
          exact (inferInstance : IsIso (F.map (p.structureData.chainMap d)))
        have hs : ∀ (a' : ℤ) (ha' : a'=3-k), H a' ha' := by
          intro a' ha'
          subst a'
          exact hr
        exact hs a h₀
      have hv : IsIso (projectiveAdjoint d v.hom) := isIso_projectiveAdjoint d v.hom
      let φ := p.structureData.leading ⟨(a,k),by dsimp [a,k]; omega⟩
      let E := signedIdentityIso (projectiveDualObj d (A.X a)) (4-i+1)
      change IsIso ((orientationSign (4-i+1) • (projectiveAdjoint d ((degreeThreePairInclusion d p hX).f a) ≫
        φ ≫ (zeroDifferentialPartProj p.chain (fun i => 1 < i) hX).f k)) :
        (projectiveDualChain d 4 A).X i ⟶ (degreeShiftUp B).X i)
      have hV : (degreeThreePairInclusion d p hX).f a=v.hom := dite_eq_left ha
      have hW : (zeroDifferentialPartProj p.chain (fun i => 1 < i) hX).f k=w.hom := dite_eq_left hk
      rw [hV,hW]
      have hiso : IsIso φ := hψ
      have he : E.hom ≫ projectiveAdjoint d v.hom ≫ φ ≫ w.hom =
          orientationSign (4-i+1) • (projectiveAdjoint d v.hom ≫ φ ≫ w.hom) := by
        change (orientationSign (4-i+1) • 𝟙 (projectiveDualObj d (A.X a))) ≫ _ = _
        rw [zsmul_comp,Category.id_comp]
      rw [← he]
      infer_instance
    · have ha : 1 < a := by dsimp [a,k] at hk ⊢; omega
      have hza : IsZero ((projectiveDualChain d 4 A).X i) :=
        projectiveDualObj_isZero d (zeroDifferentialPart_isZero p.chain (fun i => ¬ (1 < i)) (not_not_intro ha))
      have hzb : IsZero ((degreeShiftUp B).X i) := zeroDifferentialPart_isZero p.chain (fun i => 1 < i) hk
      exact hza.isIso hzb _
  exact HomologicalComplex.Hom.isIso_of_components _

set_option backward.isDefEq.respectTransparency false in
theorem zeroDifferentialDegreeThreeRelative_factor :
    relativeStructureChainMap d (zeroDifferentialDegreeThreeRelativeStructure d p hX hT) =
      zeroDifferentialDegreeThreeRelativeTop d p hX ≫
        (coneSplitEpiKernelEquiv (zeroDifferentialDecomposition p.chain (fun i => 1 < i) hX)).hom := by
  apply HomologicalComplex.Hom.ext
  funext i
  let j := i-1
  let a := 4-i
  let f := degreeThreePairInclusion d p hX
  let g := degreeThreePairKernelInclusion d p hX
  let r := zeroDifferentialPartProj p.chain (fun i => 1 < i) hX
  have hij : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
  let B := upperDegreeThreePart d p
  let e := coneSplitEpiKernelEquiv (zeroDifferentialDecomposition p.chain (fun i => 1 < i) hX)
  by_cases hj : 1 < j
  · have he : e.hom.f i = g.f j ≫ inlX f j i hij := by
      have hh := coneSplitEpiKernelEquiv_component (zeroDifferentialDecomposition p.chain (fun i => 1 < i) hX) i j hij
      change e.hom.f i = eqToHom (rfl : B.X j=B.X j) ≫ g.f j ≫ inlX f j i hij at hh
      simpa only [eqToHom_refl,Category.id_comp] using hh
    change (orientationSign (4-i+1) • (projectiveAdjoint d (f.f a) ≫
        p.structureData.leading ⟨(a,j),by dsimp [a,j]; omega⟩)) ≫ inlX f j i hij +
          (0 : projectiveDualObj d ((lowerDegreeThreePart d p).X a) ⟶ (lowerDegreeThreePart d p).X i) ≫ inrX f i =
      (orientationSign (4-i+1) • (projectiveAdjoint d (f.f a) ≫
        p.structureData.leading ⟨(a,j),by dsimp [a,j]; omega⟩ ≫ r.f j)) ≫ e.hom.f i
    have hg : r.f j ≫ g.f j = 𝟙 _ := by
      change (if h : 1 < j then (zeroDifferentialPartIso p.chain (fun i => 1 < i) h).inv else 0) ≫
        (if h : 1 < j then (zeroDifferentialPartIso p.chain (fun i => 1 < i) h).hom else 0) = _
      rw [dite_eq_left hj,dite_eq_left hj,Iso.inv_hom_id]
    rw [he,zero_comp,add_zero,zsmul_comp,zsmul_comp]
    simp only [Category.assoc]
    rw [← Category.assoc (r.f j) (g.f j),hg,Category.id_comp]
  · have ha : 1 < a := by dsimp [a,j] at hj ⊢; omega
    have hz : IsZero ((projectiveDualChain d 4 (lowerDegreeThreePart d p)).X i) :=
      projectiveDualObj_isZero d (zeroDifferentialPart_isZero p.chain (fun i => ¬ (1 < i)) (not_not_intro ha))
    exact hz.eq_of_src _ _

set_option backward.isDefEq.respectTransparency false in
def zeroDifferentialDegreeThreePoincarePair : SymmetricPoincarePair d 4 := by
  let A := lowerDegreeThreePart d p
  let B := upperDegreeThreePart d p
  let f := degreeThreePairInclusion d p hX
  let s := zeroDifferentialDegreeThreeRelativeStructure d p hX hT
  let t := zeroDifferentialDegreeThreeRelativeTop d p hX
  letI : IsIso t := zeroDifferentialDegreeThreeRelativeTop_isIso d p hX
  let e := (HomotopyEquiv.ofIso (asIso t)).trans
    (coneSplitEpiKernelEquiv (zeroDifferentialDecomposition p.chain (fun i => 1 < i) hX))
  have he : e.hom = relativeStructureChainMap d s := (zeroDifferentialDegreeThreeRelative_factor d p hX hT).symm
  let e' := e.copy (Homotopy.ofEq he)
  have hA : boundedProjectiveChain A := by
    obtain ⟨l,r,h⟩ := p.bounded
    refine ⟨l,r,?_⟩
    intro i hi
    by_cases hh : ¬ (1 < i)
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

theorem zeroDifferentialDegreeThreePoincarePair_boundary (hh : ∀ j, p.structureData.higher j=0) :
    (zeroDifferentialDegreeThreePoincarePair d p hX hT).boundary d = p := by
  obtain ⟨X,hB,ψ,g,hl,hr⟩ := p
  obtain ⟨φ,γ,hc,h₁,hn⟩ := ψ
  have hγ : γ=fun _ => 0 := funext hh
  subst γ
  rfl

include hX hT in
theorem zeroDifferentialDegreeThreeLClass_zero (hh : ∀ j, p.structureData.higher j=0) :
    symmetricLClass d p = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure
    (.boundary p ⟨zeroDifferentialDegreeThreePoincarePair d p hX hT,zeroDifferentialDegreeThreePoincarePair_boundary d p hX hT hh⟩))

end DegreeThree

end Novikov.AdditiveAdjoint
