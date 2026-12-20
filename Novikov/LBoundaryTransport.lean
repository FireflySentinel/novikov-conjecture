module

public import Novikov.LBoundaryHomotopy

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex.homotopyCofiber

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C] (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

def relativeBoundaryChainPull {X X' Y : ProjectiveChain (C := C)} {f : X ⟶ Y} {n : ℤ}
    (s : RelativeSymmetricStructure d f n) (g : X' ⟶ X) (t : SymmetricStructure d X' (n-1))
    (ht : pushSymmetricStructure d g t=s.boundaryStructure) : RelativeSymmetricStructure d (g≫f) n where
  boundaryStructure := t
  leading := s.leading
  higher := s.higher
  leadingBoundary := by
    rw [s.leadingBoundary,← ht,pushPairing_comp]
    rfl
  firstBoundary q := by
    have h := s.firstBoundary q
    rw [← ht] at h
    rw [pushPairing_comp]
    exact h
  higherBoundary j q := by
    have h := s.higherBoundary j q
    rw [← ht] at h
    rw [pushPairing_comp]
    exact h

set_option backward.isDefEq.respectTransparency false in
theorem relativeBoundaryChainPull_chainMap {X X' Y : ProjectiveChain (C := C)} {f : X ⟶ Y} {n : ℤ}
    (s : RelativeSymmetricStructure d f n) (g : X' ⟶ X) (t : SymmetricStructure d X' (n-1))
    (ht : pushSymmetricStructure d g t=s.boundaryStructure) :
    relativeStructureChainMap d (relativeBoundaryChainPull d s g t ht) ≫
      chainConeMap g (𝟙 Y) (Category.comp_id _) = relativeStructureChainMap d s := by
  apply HomologicalComplex.Hom.ext
  funext i
  let j := i-1
  let a := n-i
  have h : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
  let π := chainConeMap g (𝟙 Y) (Category.comp_id (g≫f))
  change (relativeBoundaryChainPull d s g t ht).relativeComponent d i ≫ π.f i = s.relativeComponent d i
  have hlead : s.boundaryStructure.leading ⟨(a,j),by dsimp [a,j]; omega⟩ =
      projectiveAdjoint d (g.f a) ≫ t.leading ⟨(a,j),by dsimp [a,j]; omega⟩ ≫ g.f j := by
    have h' := congrArg (fun p : SymmetricStructure d X (n-1) => p.leading ⟨(a,j),by dsimp [a,j]; omega⟩) ht
    exact h'.symm
  unfold RelativeSymmetricStructure.relativeComponent
  rw [add_comp,Category.assoc,Category.assoc,chainConeMap_inl g (𝟙 Y) (Category.comp_id (g≫f)) h,
    chainConeMap_inr g (𝟙 Y) (Category.comp_id (g≫f)) i,HomologicalComplex.id_f,Category.id_comp,hlead]
  change (orientationSign (a+1) • (projectiveAdjoint d (g.f a ≫ f.f a) ≫
      t.leading ⟨(a,j),by dsimp [a,j]; omega⟩)) ≫ g.f j ≫ inlX f j i h +
      s.leading ⟨(a,i),by dsimp [a]; omega⟩ ≫ inrX f i =
    (orientationSign (a+1) • (projectiveAdjoint d (f.f a) ≫
      projectiveAdjoint d (g.f a) ≫ t.leading ⟨(a,j),by dsimp [a,j]; omega⟩ ≫ g.f j)) ≫ inlX f j i h +
      s.leading ⟨(a,i),by dsimp [a]; omega⟩ ≫ inrX f i
  simp only [projectiveAdjoint_comp,zsmul_comp,Category.assoc]

set_option backward.isDefEq.respectTransparency false in
def relativeBoundaryTransport {n : ℤ} (H : ProjectiveHomUniqueHalf (C := C))
    (p : SymmetricPoincarePair d n) (B : SymmetricPoincareComplex d (n-1))
    (e : HomotopyEquiv B.chain p.boundaryChain)
    (hp : gradedTranspose d p.boundaryChain (n-1) p.relativeStructure.boundaryStructure.leading =
      p.relativeStructure.boundaryStructure.leading)
    (hp0 : ∀ j, p.relativeStructure.boundaryStructure.higher j=0)
    (hB : gradedTranspose d B.chain (n-1) B.structureData.leading=B.structureData.leading)
    (hB0 : ∀ j, B.structureData.higher j=0)
    (η : GradedPairing d p.boundaryChain n)
    (hη : pairingBoundary d p.boundaryChain n η =
      pushPairing d e.hom (n-1) B.structureData.leading - p.relativeStructure.boundaryStructure.leading) :
    SymmetricPoincarePair d n := by
  let p' := strictRelativePoincarePair d H p hp hp0
  let s := p'.relativeStructure
  let a := pushSymmetricStructure d e.hom B.structureData
  have ha : gradedTranspose d p.boundaryChain (n-1) a.leading=a.leading := by
    change gradedTranspose d p.boundaryChain (n-1) (pushPairing d e.hom (n-1) B.structureData.leading) = _
    rw [pushPairing_transpose,hB]
    rfl
  have ha0 : ∀ j, a.higher j=0 := by
    intro j
    change pushPairing d e.hom _ (B.structureData.higher j) = 0
    rw [hB0,map_zero]
  let hξExists := averageBoundaryChainHomotopy d H s.boundaryStructure a hp ha η hη
  let ξ := Classical.choose hξExists
  have hξ := (Classical.choose_spec hξExists).1
  have hξ' := (Classical.choose_spec hξExists).2
  have hs := averagedRelativeLeading_transpose d H p.relativeStructure
  let s' := relativeBoundaryReplace d s a ξ hξ ha0 hs hξ'
  let t := relativeBoundaryChainPull d s' e.hom B.structureData rfl
  let E := chainConeMapHomotopyEquiv e (HomotopyEquiv.refl p.chain)
    (Category.comp_id (e.hom ≫ p.inclusion))
  let F := relativeStructureChainMap d t
  have hF : F ≫ E.hom = relativeStructureChainMap d s' := relativeBoundaryChainPull_chainMap d s' _ _ rfl
  let G : HomotopyEquiv (projectiveDualChain d n p.chain) (HomologicalComplex.homotopyCofiber p.inclusion) :=
    ⟨p'.relativeForm,p'.relativeInverse,p'.relativeFormInv,p'.relativeInvForm⟩
  let K := G.trans E.symm
  have hg : G.hom = relativeStructureChainMap d s := rfl
  have hG : Homotopy G.hom (relativeStructureChainMap d s') := by
    rw [hg]
    exact (relativeBoundaryReplaceHomotopy d s a ξ hξ ha0 hs hξ').symm
  have hK : Homotopy K.hom F := by
    have u := hG.compRight E.inv
    rw [← hF,Category.assoc] at u
    exact u.trans (E.homotopyHomInvId.compLeftId F)
  let K' := K.copy hK
  exact {
    boundaryChain := B.chain
    chain := p.chain
    boundaryBounded := B.bounded
    bounded := p.bounded
    inclusion := e.hom ≫ p.inclusion
    relativeStructure := t
    boundaryInverse := B.homotopyInverse
    boundaryFormInv := B.formInv
    boundaryInvForm := B.invForm
    relativeForm := K'.hom
    relativeFormula _ := rfl
    relativeInverse := K'.inv
    relativeFormInv := K'.homotopyHomInvId
    relativeInvForm := K'.homotopyInvHomId }

theorem relativeBoundaryTransport_boundary {n : ℤ} (H : ProjectiveHomUniqueHalf (C := C))
    (p : SymmetricPoincarePair d n) (B : SymmetricPoincareComplex d (n-1))
    (e : HomotopyEquiv B.chain p.boundaryChain)
    (hp : gradedTranspose d p.boundaryChain (n-1) p.relativeStructure.boundaryStructure.leading =
      p.relativeStructure.boundaryStructure.leading) (hp0 : ∀ j, p.relativeStructure.boundaryStructure.higher j=0)
    (hB : gradedTranspose d B.chain (n-1) B.structureData.leading=B.structureData.leading)
    (hB0 : ∀ j, B.structureData.higher j=0) (η : GradedPairing d p.boundaryChain n)
    (hη : pairingBoundary d p.boundaryChain n η =
      pushPairing d e.hom (n-1) B.structureData.leading - p.relativeStructure.boundaryStructure.leading) :
    (relativeBoundaryTransport d H p B e hp hp0 hB hB0 η hη).boundary d=B := rfl

set_option backward.isDefEq.respectTransparency false in
theorem strictBoundary_pair {n : ℤ} (H : ProjectiveHomUniqueHalf (C := C)) (p : SymmetricPoincarePair d n) :
    ∃ q : SymmetricPoincarePair d n,
      q.boundary d = strictifyPoincareComplex d H (p.boundary d) ∧
      gradedTranspose d q.chain n q.relativeStructure.leading=q.relativeStructure.leading ∧
      (∀ j, q.relativeStructure.higher j=0) := by
  let B := strictifyPoincareComplex d H (p.boundary d)
  let φ := B.structureData
  have hφ : structureHomotopic d p.relativeStructure.boundaryStructure φ :=
    strictSymmetricStructure_homotopic d H p.relativeStructure.boundaryStructure
  obtain ⟨r,hr,⟨h⟩⟩ := exists_relativeBoundaryReplace d p.relativeStructure φ hφ
  have hP : relativeStructureChainMap d p.relativeStructure=p.relativeForm := by
    apply HomologicalComplex.Hom.ext
    funext i
    exact (p.relativeFormula i).symm
  let E : HomotopyEquiv (projectiveDualChain d n p.chain) (HomologicalComplex.homotopyCofiber p.inclusion) :=
    ⟨p.relativeForm,p.relativeInverse,p.relativeFormInv,p.relativeInvForm⟩
  let E' := E.copy ((Homotopy.ofEq hP.symm).trans h.symm)
  let mk (γ : SymmetricStructure d p.boundaryChain (n-1)) (hγ : γ=φ) : SymmetricPoincareComplex d (n-1) := {
    chain := p.boundaryChain
    bounded := p.boundaryBounded
    structureData := γ
    homotopyInverse := B.homotopyInverse
    formInv := by rw [hγ]; exact B.formInv
    invForm := by rw [hγ]; exact B.invForm }
  let A := mk r.boundaryStructure hr
  let S : SymmetricPoincarePair d n := {
    boundaryChain := p.boundaryChain
    chain := p.chain
    boundaryBounded := p.boundaryBounded
    bounded := p.bounded
    inclusion := p.inclusion
    relativeStructure := r
    boundaryInverse := A.homotopyInverse
    boundaryFormInv := A.formInv
    boundaryInvForm := A.invForm
    relativeForm := E'.hom
    relativeFormula _ := rfl
    relativeInverse := E'.inv
    relativeFormInv := E'.homotopyHomInvId
    relativeInvForm := E'.homotopyInvHomId }
  have hB : S.boundary d=B := by
    change mk r.boundaryStructure hr=B
    have hmk (γ : SymmetricStructure d p.boundaryChain (n-1)) (h : γ=φ) : mk γ h=B := by
      subst γ
      rfl
    exact hmk r.boundaryStructure hr
  have hs : gradedTranspose d S.boundaryChain (n-1) S.relativeStructure.boundaryStructure.leading =
      S.relativeStructure.boundaryStructure.leading := by
    change gradedTranspose d p.boundaryChain (n-1) r.boundaryStructure.leading=r.boundaryStructure.leading
    rw [hr]
    exact strictifyPoincareComplex_transpose d H (p.boundary d)
  have hh : ∀ j, S.relativeStructure.boundaryStructure.higher j=0 := by
    intro j
    change r.boundaryStructure.higher j=0
    rw [hr]
    exact strictifyPoincareComplex_higher d H (p.boundary d) j
  exact ⟨strictRelativePoincarePair d H S hs hh,
    (strictRelativePoincarePair_boundary d H S hs hh).trans hB,averagedRelativeLeading_transpose d H r,fun _ => rfl⟩

end Novikov.AdditiveAdjoint
