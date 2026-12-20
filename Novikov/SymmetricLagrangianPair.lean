module

public import Novikov.SemisimpleOddL
public import Novikov.FinitePairSupport

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex.homotopyCofiber
open scoped Classical

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
variable [HasZeroObject (Karoubi C)] (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

def lagrangianRelativeStructure {X Y : ProjectiveChain (C := C)} {f : X ⟶ Y} {n : ℤ}
    (p : SymmetricStructure d X (n-1)) (hl : pushPairing d f (n-1) p.leading = 0)
    (hh : ∀ s : ℕ, pushPairing d f ((n-1)+(s+1 : ℕ)) (p.higher s) = 0) :
    RelativeSymmetricStructure d f n where
  boundaryStructure := p
  leading := 0
  higher _ := 0
  leadingBoundary := by rw [map_zero,hl]
  firstBoundary q := by
    have h := congrFun (hh 0) ⟨q.val,by have _h := q.property; omega⟩
    have e (z x y w : projectiveDualObj d (Y.X q.val.1) ⟶ Y.X q.val.2) (hz : z=0) (hx : x=0) (hy : y=0)
        (hw : w=0) : z = x + -(y-w) := by
      subst hz hx hy hw
      rw [sub_zero,neg_zero,add_zero]
    refine e _ _ _ _ (congrFun (map_zero (pairingBoundary d Y (n+1))) _) h rfl ?_
    exact congrFun (map_zero (gradedTranspose d Y n)) q
  higherBoundary s q := by
    have h := congrFun (hh (s+1)) ⟨q.val,by have _h := q.property; omega⟩
    have e (z x y w : projectiveDualObj d (Y.X q.val.1) ⟶ Y.X q.val.2) (hz : z=0) (hx : x=0) (hy : y=0)
        (hw : w=0) : z = x + -(y+orientationSign ((s+2 : ℕ) : ℤ) • w) := by
      subst hz hx hy hw
      rw [smul_zero,add_zero,neg_zero,add_zero]
    refine e _ _ _ _ (congrFun (map_zero (pairingBoundary d Y (n+(s+2 : ℕ)))) _) h rfl ?_
    exact congrFun (map_zero (gradedTranspose d Y (n+(s+1 : ℕ)))) q

set_option backward.isDefEq.respectTransparency false in
theorem symmetricLClass_lagrangian {m : ℤ} (p : SymmetricPoincareComplex d m) {n : ℤ} (hm : m = n-1)
    {A B : ProjectiveChain (C := C)} {q : p.chain ⟶ A} {g : B ⟶ p.chain} (S : DegreewiseSplit g q)
    (hA : boundedProjectiveChain A)
    (hl : pushPairing d q m p.structureData.leading = 0)
    (hh : ∀ s : ℕ, pushPairing d q (m+(s+1 : ℕ)) (p.structureData.higher s) = 0)
    (t : HomotopyEquiv (projectiveDualChain d n A) (degreeShiftUp B))
    (ht : ∀ i (k : GradingIndex m) (hk : k.val = (n-i,i-1)), t.hom.f i = orientationSign (n-i+1) •
      (projectiveAdjoint d (q.f (n-i)) ≫
        (eqToHom (by rw [hk]) ≫ p.structureData.leading k ≫ eqToHom (by rw [hk])) ≫ S.retract (i-1))) :
    symmetricLClass d p = 0 := by
  subst hm
  let s := lagrangianRelativeStructure d p.structureData hl hh
  have hfactor : t.hom ≫ (coneSplitEpiKernelEquiv S).hom = relativeStructureChainMap d s := by
    apply HomologicalComplex.Hom.ext
    funext i
    let j := i-1
    let a := n-i
    have hij : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
    let e := coneSplitEpiKernelEquiv S
    let ψ := projectiveAdjoint d (q.f a) ≫ p.structureData.leading ⟨(a,j),by dsimp [a,j]; omega⟩
    have hi : ψ ≫ q.f j=0 := by
      have h := congrFun hl (⟨(a,j),by dsimp [a,j]; omega⟩ : GradingIndex (n-1))
      change projectiveAdjoint d (q.f a) ≫ p.structureData.leading ⟨(a,j),by dsimp [a,j]; omega⟩ ≫ q.f j=0 at h
      exact (Category.assoc _ _ _).trans h
    have hψ : ψ ≫ S.retract j ≫ g.f j=ψ := by
      have he := congrArg (ψ ≫ ·) (S.split_identity j)
      rw [comp_add,Category.comp_id,←Category.assoc ψ (q.f j),hi,zero_comp,add_zero] at he
      simpa only [Category.assoc] using he
    have he : e.hom.f i = g.f j ≫ inlX q j i hij := by
      have hh := coneSplitEpiKernelEquiv_component S i j hij
      change e.hom.f i = eqToHom (rfl : B.X j=B.X j) ≫ g.f j ≫ inlX q j i hij at hh
      simpa only [eqToHom_refl,Category.id_comp] using hh
    have htv : t.hom.f i = orientationSign (n-i+1) • (ψ ≫ S.retract j) := by
      have h := ht i ⟨(a,j),by dsimp [a,j]; omega⟩ rfl
      simp only [eqToHom_refl,Category.id_comp,Category.comp_id] at h
      exact h.trans (congrArg (orientationSign (n-i+1) • ·) (Category.assoc _ _ _).symm)
    change t.hom.f i ≫ e.hom.f i = s.relativeComponent d i
    change t.hom.f i ≫ e.hom.f i = (orientationSign (n-i+1) • ψ) ≫ inlX q j i hij +
      (0 : projectiveDualObj d (A.X a) ⟶ A.X i) ≫ inrX q i
    rw [htv,he,zero_comp,add_zero,zsmul_comp,zsmul_comp]
    have heψ : (ψ ≫ S.retract j) ≫ g.f j ≫ inlX q j i hij=ψ ≫ inlX q j i hij := by
      simpa only [Category.assoc] using congrArg (fun u => u ≫ inlX q j i hij) hψ
    exact congrArg (orientationSign (n-i+1) • ·) heψ
  let e := t.trans (coneSplitEpiKernelEquiv S)
  let e' := e.copy (Homotopy.ofEq hfactor)
  let P : SymmetricPoincarePair d n := {
    boundaryChain := p.chain
    chain := A
    boundaryBounded := p.bounded
    bounded := hA
    inclusion := q
    relativeStructure := s
    boundaryInverse := p.homotopyInverse
    boundaryFormInv := p.formInv
    boundaryInvForm := p.invForm
    relativeForm := e'.hom
    relativeFormula _ := rfl
    relativeInverse := e'.inv
    relativeFormInv := e'.homotopyHomInvId
    relativeInvForm := e'.homotopyInvHomId }
  have hP : P.boundary d = p := by
    obtain ⟨X,hX,ψ,g',hl',hr'⟩ := p
    rfl
  exact (congrArg (symmetricLClass d) hP).symm.trans (symmetricLClass_boundary d P)

end Novikov.AdditiveAdjoint
