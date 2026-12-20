module

public import Novikov.SymmetricStrictification
public import Novikov.OrbitAlexanderWhitney
public import Novikov.ClassifyingPullback
public import Novikov.RationalGroupRing
public import Novikov.ProjectiveDiagonalPairing
public import Novikov.FundamentalCycle

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits
open scoped Classical

namespace Novikov

universe u v w

namespace AdditiveAdjoint

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)
    (H : ProjectiveHomUniqueHalf (C := C))

def averageGradedPairing (X : ProjectiveChain (C := C)) (n : ℤ) :
    GradedPairing d X n →+ GradedPairing d X n :=
  (halfPairing d H X n).toAddMonoidHom.comp (AddMonoidHom.id _ + gradedTranspose d X n)

theorem averageGradedPairing_apply (X : ProjectiveChain (C := C)) (n : ℤ) (p : GradedPairing d X n) :
    averageGradedPairing d H X n p=halfPairing d H X n (p+gradedTranspose d X n p) := rfl

theorem averageGradedPairing_boundary (X : ProjectiveChain (C := C)) (n : ℤ) (p : GradedPairing d X n) :
    pairingBoundary d X n (averageGradedPairing d H X n p) =
      averageGradedPairing d H X (n-1) (pairingBoundary d X n p) := by
  simp only [averageGradedPairing_apply,pairingBoundary_half,map_add,pairingBoundary_transpose]

theorem averageGradedPairing_transpose (X : ProjectiveChain (C := C)) (n : ℤ) (p : GradedPairing d X n) :
    gradedTranspose d X n (averageGradedPairing d H X n p) = averageGradedPairing d H X n p := by
  rw [averageGradedPairing_apply, gradedTranspose_half, map_add, gradedTranspose_sq, add_comm]

theorem averageGradedPairing_push {X Y : ProjectiveChain (C := C)} (f : X ⟶ Y) (n : ℤ) (p : GradedPairing d X n) :
    pushPairing d f n (averageGradedPairing d H X n p) = averageGradedPairing d H Y n (pushPairing d f n p) := by
  have hn := halfAddEquiv_natural (pushPairing d f n) (gradedPairingUniqueHalf d H X n)
    (gradedPairingUniqueHalf d H Y n) (p + gradedTranspose d X n p)
  change pushPairing d f n (halfPairing d H X n (p + gradedTranspose d X n p)) =
    halfPairing d H Y n (pushPairing d f n (p + gradedTranspose d X n p)) at hn
  rw [averageGradedPairing_apply,averageGradedPairing_apply,hn,map_add,pushPairing_transpose]

def symmetricStructureOfDiagonal {X : ProjectiveChain (C := C)} {n : ℤ}
    (p : GradedPairing d X n) (hp : pairingBoundary d X n p = 0) : SymmetricStructure d X n where
  leading := averageGradedPairing d H X n p
  higher _ := 0
  leadingCycle := by rw [averageGradedPairing_boundary,hp,map_zero]
  firstBoundary q := by
    rw [map_zero,averageGradedPairing_transpose]
    exact (sub_self _).symm
  higherBoundary _ _ := by
    simp

theorem symmetricStructureOfDiagonal_push {X Y : ProjectiveChain (C := C)} {n : ℤ}
    (f : X ⟶ Y) (p : GradedPairing d X n) (hp : pairingBoundary d X n p = 0) :
    pushSymmetricStructure d f (symmetricStructureOfDiagonal d H p hp) =
      symmetricStructureOfDiagonal d H (pushPairing d f n p) (by rw [pushPairing_boundary,hp,map_zero]) := by
  have he : ∀ (p q : SymmetricStructure d Y n), p.leading=q.leading → p.higher=q.higher → p=q := by
    rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩ h₁ h₂
    cases h₁
    cases h₂
    rfl
  apply he
  · exact averageGradedPairing_push d H f n p
  · funext s
    exact map_zero _

theorem symmetricStructureOfDiagonal_homotopic {X : ProjectiveChain (C := C)} {n : ℤ}
    {p q : GradedPairing d X n} (hp : pairingBoundary d X n p=0) (hq : pairingBoundary d X n q=0)
    (b : GradedPairing d X (n+1))
    (hb : ∀ t : GradingIndex n, pairingBoundary d X (n+1) b
      ⟨t.val, by have _ht := t.property; omega⟩ = q t-p t) :
    structureHomotopic d (symmetricStructureOfDiagonal d H p hp) (symmetricStructureOfDiagonal d H q hq) := by
  refine ⟨averageGradedPairing d H X (n+1) b,fun _=>0, ?_, ?_, ?_⟩
  · intro t
    rw [averageGradedPairing_boundary]
    have lift (m : ℤ) (e : m=n) (a : GradedPairing d X m)
        (ha : ∀ s : GradingIndex m, a s = (q-p) ⟨s.val,s.property.trans e⟩) :
        averageGradedPairing d H X m a ⟨t.val,t.property.trans e.symm⟩ = averageGradedPairing d H X n (q-p) t := by
      subst m
      have h : a=q-p := funext ha
      rw [h]
    have he := lift (n+1-1) (by omega) (pairingBoundary d X (n+1) b)
      (fun s => hb ⟨s.val,by have hs:=s.property; omega⟩)
    rw [he,map_sub]
    rfl
  · intro t
    simp [symmetricStructureOfDiagonal,averageGradedPairing_transpose]
  · intro s t
    simp [symmetricStructureOfDiagonal]

def symmetricPoincareOfDiagonal {X : ProjectiveChain (C := C)} {n : ℤ}
    (p : GradedPairing d X n) (hp : pairingBoundary d X n p = 0) (hb : boundedProjectiveChain X)
    (g : X ⟶ projectiveDualChain d n X)
    (h₁ : Homotopy ((symmetricStructureOfDiagonal d H p hp).chainMap d ≫ g) (𝟙 _))
    (h₂ : Homotopy (g ≫ (symmetricStructureOfDiagonal d H p hp).chainMap d) (𝟙 _)) :
    SymmetricPoincareComplex d n := ⟨X,hb,symmetricStructureOfDiagonal d H p hp,g,h₁,h₂⟩

end AdditiveAdjoint

section CoverDiagonal

open AdditiveAdjoint

variable {C : Type w} [Category.{v} C] [Preadditive C] [CategoryTheory.Linear ℚ C]
    (d : AdditiveAdjoint C) (H : ProjectiveHomUniqueHalf (C:=C))
    {G : Type u} [Group G] {X : TopCat.{u}} (f : X ⟶ classifyingSpace G)
    {K : ProjectiveChain (C:=C)} (P : EquivariantProjectiveChainMap (classifyingCoverSingularAction f) d K)

def coverDiagonal (n : ℕ) (c : freeSimplicialChain (TopCat.toSSet.obj X) n) : GradedPairing d K n :=
  projectiveDiagonal (classifyingCoverSingularAction f) d P (classifyingCoverSingularFreeOrbit f) n c

theorem coverDiagonal_cycle (n : ℕ) (c : freeSimplicialChain (TopCat.toSSet.obj X) n)
    (hc : ∀ k, ∀ h : n=k+1, freeSimplicialBoundary _ k (h ▸ c)=0) :
    pairingBoundary d K n (coverDiagonal d f P n c)=0 :=
  projectiveDiagonal_cycle _ d P (classifyingCoverSingularFreeOrbit f) n c hc

def symmetricStructureOfCoverCycle (n : ℕ) (c : freeSimplicialChain (TopCat.toSSet.obj X) n)
    (hc : ∀ k, ∀ h : n=k+1, freeSimplicialBoundary _ k (h ▸ c)=0) : SymmetricStructure d K n :=
  symmetricStructureOfDiagonal d H (coverDiagonal d f P n c) (coverDiagonal_cycle d f P n c hc)

theorem symmetricStructureOfCoverCycle_homotopic (n : ℕ)
    {a b : freeSimplicialChain (TopCat.toSSet.obj X) n}
    (ha : ∀ k, ∀ h : n=k+1, freeSimplicialBoundary _ k (h ▸ a)=0)
    (hb : ∀ k, ∀ h : n=k+1, freeSimplicialBoundary _ k (h ▸ b)=0)
    (w : freeSimplicialChain (TopCat.toSSet.obj X) (n+1)) (hw : freeSimplicialBoundary _ n w=b-a) :
    structureHomotopic d (symmetricStructureOfCoverCycle d H f P n a ha)
      (symmetricStructureOfCoverCycle d H f P n b hb) := by
  apply symmetricStructureOfDiagonal_homotopic d H _ _ (coverDiagonal d f P (n+1) w)
  intro t
  have e := projectiveDiagonal_boundary (classifyingCoverSingularAction f) d P
    (classifyingCoverSingularFreeOrbit f) n w t
  rw [hw] at e
  refine e.trans ?_
  exact congrFun ((projectiveDiagonalAddHom (classifyingCoverSingularAction f) d P
    (classifyingCoverSingularFreeOrbit f) n).map_sub b a) t

end CoverDiagonal

section ManifoldSignature

open AdditiveAdjoint

variable {C : Type w} [Category.{v} C] [Preadditive C] [CategoryTheory.Linear ℚ C]
    (d : AdditiveAdjoint C) (H : ProjectiveHomUniqueHalf (C:=C))
    {G : Type u} [Group G] {n : ℕ} (M : ClosedOrientedManifold.{u} n) (f : M.space ⟶ classifyingSpace G)
    {K : ProjectiveChain (C:=C)} (P : EquivariantProjectiveChainMap (classifyingCoverSingularAction f) d K)

def fundamentalSymmetricStructure : SymmetricStructure d K n :=
  symmetricStructureOfCoverCycle d H f P n M.fundamentalFreeCycle
    (fun k h=>by subst n; exact M.fundamentalFreeCycle_cycle k rfl)

def fundamentalSymmetricComplex (hK : boundedProjectiveChain K) (g : K ⟶ projectiveDualChain d n K)
    (h₁ : Homotopy ((fundamentalSymmetricStructure d H M f P).chainMap d ≫ g) (𝟙 _))
    (h₂ : Homotopy (g ≫ (fundamentalSymmetricStructure d H M f P).chainMap d) (𝟙 _)) :
    SymmetricPoincareComplex d n := ⟨K,hK,fundamentalSymmetricStructure d H M f P,g,h₁,h₂⟩

def symmetricSignatureOfProjectiveCover [HasFiniteBiproducts C] (hK : boundedProjectiveChain K)
    (g : K ⟶ projectiveDualChain d n K)
    (h₁ : Homotopy ((fundamentalSymmetricStructure d H M f P).chainMap d ≫ g) (𝟙 _))
    (h₂ : Homotopy (g ≫ (fundamentalSymmetricStructure d H M f P).chainMap d) (𝟙 _)) :
    ProjectiveSymmetricL d n := symmetricLClass d (fundamentalSymmetricComplex d H M f P hK g h₁ h₂)

end ManifoldSignature

section OrientationNaturality

open AdditiveAdjoint Opposite
open scoped Simplicial

variable {C : Type w} [Category.{v} C] [Preadditive C] [CategoryTheory.Linear ℚ C]
    [HasFiniteBiproducts C] (d : AdditiveAdjoint C) (H : ProjectiveHomUniqueHalf (C:=C))
    {G : Type u} [Group G] {n : ℕ} (M M' : ClosedOrientedManifold.{u} n)
    (ψ : ContinuousMap.HomotopyEquiv M'.space M.space)
    (f : M.space ⟶ classifyingSpace G)
    {K K' : ProjectiveChain (C:=C)}
    (P : EquivariantProjectiveChainMap (classifyingCoverSingularAction f) d K)
    (P' : EquivariantProjectiveChainMap (classifyingCoverSingularAction ((TopCat.ofHom ψ.toFun) ≫ f)) d K')

theorem classifyingCoverMap_simplicialEquivariant {X Y : TopCat.{u}} (f : X ⟶ classifyingSpace G)
    (a : Y ⟶ X) (p : ℕ) (g : G) (x : classifyingCoverSingular (a ≫ f) _⦋p⦌) :
    (TopCat.toSSet.map (classifyingCoverMap f a)).app _
      (@SMul.smul G _ ((classifyingCoverSingularAction (a ≫ f)).action p).toSMul g x) =
      @SMul.smul G _ ((classifyingCoverSingularAction f).action p).toSMul g
        ((TopCat.toSSet.map (classifyingCoverMap f a)).app _ x) := by
  have he := congrArg TopCat.toSSet.map (classifyingCoverMap_translate f a g)
  simp only [Functor.map_comp] at he
  exact ConcreteCategory.congr_hom (NatTrans.congr_app he (op ⦋p⦌)) x

theorem classifyingCoverMap_simplicialSquare {X Y : TopCat.{u}} (f : X ⟶ classifyingSpace G) (a : Y ⟶ X) :
    TopCat.toSSet.map (classifyingCoverMap f a) ≫ classifyingCoverSingularProjection f =
      classifyingCoverSingularProjection (a ≫ f) ≫ TopCat.toSSet.map a := by
  rw [← Functor.map_comp,← Functor.map_comp,classifyingCoverMap_first]

omit [HasFiniteBiproducts C] in
theorem fundamentalSymmetricStructure_natural (hψ : OrientationPreserving M M' ψ)
    (e : HomotopyEquiv K' K)
    (he : P'.push _ d e.hom = P.pull _ d (TopCat.toSSet.map (classifyingCoverMap f (TopCat.ofHom ψ.toFun)))
      (classifyingCoverMap_simplicialEquivariant f (TopCat.ofHom ψ.toFun))) :
    structureHomotopic d (pushSymmetricStructure d e.hom
      (fundamentalSymmetricStructure d H M' ((TopCat.ofHom ψ.toFun) ≫ f) P'))
      (fundamentalSymmetricStructure d H M f P) := by
  let a : M'.space ⟶ M.space := TopCat.ofHom ψ.toFun
  let z := freeSimplicialMap (TopCat.toSSet.map a) n M'.fundamentalFreeCycle
  have hz : ∀ (k : ℕ), ∀ (h : n=k+1), freeSimplicialBoundary _ k
      (cast (congrArg (freeSimplicialChain (TopCat.toSSet.obj M.space)) h) z)=0 := by
    intro k h
    subst n
    change freeSimplicialBoundary _ k (freeSimplicialMap (TopCat.toSSet.map a) (k+1) M'.fundamentalFreeCycle)=0
    have hh : freeSimplicialBoundary _ k M'.fundamentalFreeCycle=0 := M'.fundamentalFreeCycle_cycle k rfl
    rw [freeSimplicialMap_boundary,hh,map_zero]
  have hpair : pushPairing d e.hom n (coverDiagonal d (a ≫ f) P' n M'.fundamentalFreeCycle)=
      coverDiagonal d f P n z := by
    unfold coverDiagonal
    rw [← projectiveDiagonal_push,he]
    exact projectiveDiagonal_pull _ d P (classifyingCoverSingularFreeOrbit f)
      (TopCat.toSSet.map (classifyingCoverMap f a)) (classifyingCoverMap_simplicialEquivariant f a)
      (classifyingCoverSingularFreeOrbit (a ≫ f)) (TopCat.toSSet.map a)
      (classifyingCoverMap_simplicialSquare f a) n M'.fundamentalFreeCycle
  have hstruct : pushSymmetricStructure d e.hom
      (fundamentalSymmetricStructure d H M' (a ≫ f) P') =
      symmetricStructureOfCoverCycle d H f P n z (fun k h=>by subst n; exact hz k rfl) := by
    unfold fundamentalSymmetricStructure symmetricStructureOfCoverCycle
    rw [symmetricStructureOfDiagonal_push]
    congr 1
  obtain ⟨w,hw⟩ := M.fundamentalFreeCycle_natural M' ψ hψ
  rw [hstruct]
  exact symmetricStructureOfCoverCycle_homotopic d H f P n (fun k h=>by subst n; exact hz k rfl)
    (fun k h=>by subst n; exact M.fundamentalFreeCycle_cycle k rfl) w hw

theorem symmetricSignatureOfProjectiveCover_natural (hψ : OrientationPreserving M M' ψ)
    (e : HomotopyEquiv K' K)
    (he : P'.push _ d e.hom = P.pull _ d (TopCat.toSSet.map (classifyingCoverMap f (TopCat.ofHom ψ.toFun)))
      (classifyingCoverMap_simplicialEquivariant f (TopCat.ofHom ψ.toFun)))
    (hK : boundedProjectiveChain K) (hK' : boundedProjectiveChain K')
    (g : K ⟶ projectiveDualChain d n K) (g' : K' ⟶ projectiveDualChain d n K')
    (h₁ : Homotopy ((fundamentalSymmetricStructure d H M f P).chainMap d ≫ g) (𝟙 _))
    (h₂ : Homotopy (g ≫ (fundamentalSymmetricStructure d H M f P).chainMap d) (𝟙 _))
    (h₁' : Homotopy ((fundamentalSymmetricStructure d H M' ((TopCat.ofHom ψ.toFun) ≫ f) P').chainMap d ≫ g') (𝟙 _))
    (h₂' : Homotopy (g' ≫ (fundamentalSymmetricStructure d H M' ((TopCat.ofHom ψ.toFun) ≫ f) P').chainMap d) (𝟙 _)) :
    symmetricSignatureOfProjectiveCover d H M' ((TopCat.ofHom ψ.toFun) ≫ f) P' hK' g' h₁' h₂' =
      symmetricSignatureOfProjectiveCover d H M f P hK g h₁ h₂ := by
  apply symmetricLClass_equivalent
  exact ⟨e,fundamentalSymmetricStructure_natural d H M M' ψ f P P' hψ e he⟩

end OrientationNaturality

end Novikov
