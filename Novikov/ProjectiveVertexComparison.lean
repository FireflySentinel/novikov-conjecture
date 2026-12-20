module

public import Novikov.ProjectiveAdHornFilling

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive Opposite
open scoped Classical Simplicial BigOperators ZeroObject

namespace Novikov.AdditiveAdjoint

universe u v

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)

theorem quasiOfSymmetric_injective {X : ProjectiveChain (C:=C)} {n : ℤ} :
    Function.Injective (quasiOfSymmetric d (X:=X) (n:=n)) := by
  intro p q h
  exact (quasiSymmetricCyclesEquiv d X n).symm.injective (Subtype.ext h)

theorem pushSymmetricStructure_id_of_quasi {X : ProjectiveChain (C:=C)} {n : ℤ} (p : SymmetricStructure d X n) :
    pushSymmetricStructure d (𝟙 X) p = p :=
  quasiOfSymmetric_injective d (quasiSymmetricPush_id d X n (quasiOfSymmetric d p))

def closedRelativeStructure {X Y : ProjectiveChain (C:=C)} {n : ℤ}
    (f : X ⟶ Y) (p : SymmetricStructure d Y n) : RelativeSymmetricStructure d f n :=
  relativeOfQuasi d X f n (zeroSymmetricStructure d X (n-1)) (quasiOfSymmetric d p) (by
    rw [quasiSymmetricBoundary_ofSymmetric]
    change (0 : QuasiSymmetricStructure d Y (n-1)) = quasiSymmetricPush d f (n-1) 0
    rw [map_zero])

theorem quasiOfSymmetric_closedRelativeBoundary {X Y : ProjectiveChain (C:=C)} {n : ℤ}
    (f : X ⟶ Y) (p : SymmetricStructure d Y n) :
    quasiOfSymmetric d (closedRelativeStructure d f p).boundaryStructure = 0 := rfl

theorem quasiOfRelative_closedRelative {X Y : ProjectiveChain (C:=C)} {n : ℤ}
    (f : X ⟶ Y) (p : SymmetricStructure d Y n) :
    quasiOfRelative d (closedRelativeStructure d f p) = quasiOfSymmetric d p :=
  quasiOfRelative_relativeOfQuasi d X f n _ _ _

section VertexComparison

variable [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)]

omit [HasZeroObject (Karoubi C)] in
theorem closedRelativeStructure_nondegenerate {X : ProjectiveChain (C:=C)} {n : ℤ}
    (P : SymmetricPoincareComplex d n) (f : X ⟶ P.chain) (hX : IsZero X) :
    relativeSymmetricNondegenerate d (closedRelativeStructure d f P.structureData) := by
  have hDX := projectiveDualChain_isZero_of_components d X (n-1)
    (fun i => (HomologicalComplex.eval _ _ i).map_isZero hX)
  refine ⟨⟨HomotopyEquiv.ofIso (hDX.iso hX),hDX.eq_of_src _ _⟩,?_⟩
  let e : HomotopyEquiv (projectiveDualChain d n P.chain) P.chain :=
    ⟨P.structureData.chainMap d,P.homotopyInverse,P.formInv,P.invForm⟩
  let := zeroBoundaryCofiberInr_isIso f hX
  let I := asIso (HomologicalComplex.homotopyCofiber.inr f)
  refine ⟨e.trans (HomotopyEquiv.ofIso I),?_⟩
  intro i
  change P.structureData.leading ⟨(n-i,i),by omega⟩ ≫ HomologicalComplex.homotopyCofiber.inrX f i =
    (closedRelativeStructure d f P.structureData).relativeComponent d i
  unfold RelativeSymmetricStructure.relativeComponent
  change _ = (orientationSign (n-i+1) • (projectiveAdjoint d (f.f (n-i)) ≫ (0 : _ ⟶ _))) ≫ _ + _
  rw [comp_zero,smul_zero,zero_comp,zero_add]
  rfl

theorem semiSimplex_len_le {S T : SemiSimplexCategory} (f : S ⟶ T) : S.len ≤ T.len := by
  have h := Fintype.card_le_of_injective (SemiSimplexCategory.homEquiv f) (SemiSimplexCategory.homEquiv f).injective
  simp only [Fintype.card_fin] at h
  omega

def vertexAdData {k : ℤ} {S : SemiSimplexCategory} (hS : S.len = 0)
    (P : SymmetricPoincareComplex d ((S.len : ℤ)-k)) : ProjectiveAdData d k S where
  chain := (Functor.const (Over S)).obj P.chain
  pairing E := cast (congrArg (QuasiSymmetricStructure d P.chain) (by
    have he := semiSimplex_len_le E.hom
    omega : (S.len : ℤ)-k = (E.left.len : ℤ)-k)) (quasiOfSymmetric d P.structureData)

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem semiSimplex_zero_hom_ext {S : SemiSimplexCategory} (hS : S.len = 0) (f g : S ⟶ S) : f = g := by
  apply SemiSimplexCategory.hom_ext
  ext i
  have hf := (SemiSimplexCategory.homEquiv f i).isLt
  have hg := (SemiSimplexCategory.homEquiv g i).isLt
  omega

def vertexBoundaryCocone {k : ℤ} {S : SemiSimplexCategory} (hS : S.len = 0)
    (P : SymmetricPoincareComplex d ((S.len : ℤ)-k)) :
    Cocone (projectiveAdBoundaryDiagram d (vertexAdData d hS P)) where
  pt := 0
  ι := {app _ := 0, naturality _ _ _ := by simp}

def vertexBoundaryIsColimit {k : ℤ} {S : SemiSimplexCategory} (hS : S.len = 0)
    (P : SymmetricPoincareComplex d ((S.len : ℤ)-k)) : IsColimit (vertexBoundaryCocone d hS P) where
  desc _ := 0
  fac _ E := by
    have he := E.property
    change E.obj.left.len < S.len at he
    omega
  uniq _ _ _ := (isZero_zero _).eq_of_src _ _

theorem vertexAdTopPoincare {k : ℤ} {S : SemiSimplexCategory} (hS : S.len = 0)
    (P : SymmetricPoincareComplex d ((S.len : ℤ)-k)) :
    projectiveAdTopPoincare d (vertexAdData d hS P) := by
  let c := vertexBoundaryCocone d hS P
  let hc := vertexBoundaryIsColimit d hS P
  let f : c.pt ⟶ P.chain := hc.desc (projectiveAdBoundaryCocone d (vertexAdData d hS P))
  let q := closedRelativeStructure d f P.structureData
  refine ⟨c,hc,projectiveZeroChain_bounded (C:=C),?_,q,?_,?_,?_⟩
  · intro i
    exact ⟨⟨0,(projectiveZeroChain_component (C:=C) i).eq_of_src _ _⟩⟩
  · rw [quasiOfSymmetric_closedRelativeBoundary,projectiveAdBoundaryPairing,dite_eq_right (by rw [hS]; exact Nat.not_lt_zero 0)]
  · exact quasiOfRelative_closedRelative d f P.structureData
  · exact closedRelativeStructure_nondegenerate d P f (isZero_zero _)

theorem vertexAdData_isAd {k : ℤ} {S : SemiSimplexCategory} (hS : S.len = 0)
    (P : SymmetricPoincareComplex d ((S.len : ℤ)-k)) : (vertexAdData d hS P).IsAd d := by
  refine ⟨fun _ => P.bounded,?_,?_⟩
  · intro E F f i
    change IsSplitMono (𝟙 (P.chain.X i))
    infer_instance
  · intro T f
    have hT : T.len = 0 := Nat.eq_zero_of_le_zero (hS ▸ semiSimplex_len_le f)
    have h : T = S := by
      rcases T with ⟨m⟩
      rcases S with ⟨n⟩
      cases hT
      cases hS
      rfl
    subst T
    rw [semiSimplex_zero_hom_ext hS f (𝟙 S),ProjectiveAdData.restrict_id]
    exact vertexAdTopPoincare d hS P

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem castPoincareComplex_chain {n m : ℤ} (h : n=m) (P : SymmetricPoincareComplex d n) :
    (cast (congrArg (SymmetricPoincareComplex d) h) P).chain = P.chain := by
  subst m
  rfl

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem castPoincareComplex_pairing {n m : ℤ} (h : n=m) (P : SymmetricPoincareComplex d n) :
    HEq (quasiOfSymmetric d (cast (congrArg (SymmetricPoincareComplex d) h) P).structureData)
      (quasiOfSymmetric d P.structureData) := by
  subst m
  rfl

def projectiveAdOfVertexComplex (k : ℤ) (P : SymmetricPoincareComplex d (-k)) : ProjectiveAd d k ⦋0⦌ₛ := by
  let Q : SymmetricPoincareComplex d ((⦋0⦌ₛ.len : ℤ)-k) :=
    cast (congrArg (SymmetricPoincareComplex d) (by change -k = (0:ℤ)-k; omega)) P
  exact ⟨vertexAdData d rfl Q,vertexAdData_isAd d rfl Q⟩

omit [HasZeroObject (Karoubi C)] in
theorem symmetricLClass_of_same_pairing {n : ℤ} (P Q : SymmetricPoincareComplex d n)
    (hX : P.chain=Q.chain) (hp : HEq (quasiOfSymmetric d P.structureData) (quasiOfSymmetric d Q.structureData)) :
    symmetricLClass d P = symmetricLClass d Q := by
  rcases P with ⟨X,hXb,p,u,hu,h'u⟩
  rcases Q with ⟨Y,hYb,q,v,hv,h'v⟩
  change X = Y at hX
  subst Y
  have h : p = q := quasiOfSymmetric_injective d (eq_of_heq hp)
  cases h
  apply symmetricLClass_equivalent
  refine ⟨HomotopyEquiv.ofIso (Iso.refl X),?_⟩
  change structureHomotopic d (pushSymmetricStructure d (𝟙 X) p) p
  rw [pushSymmetricStructure_id_of_quasi]
  exact structureHomotopic_refl d p

theorem projectiveAdOfVertexComplex_class (k : ℤ) (P : SymmetricPoincareComplex d (-k)) :
    projectiveAdVertexClass d k (projectiveAdOfVertexComplex d k P) = symmetricLClass d P := by
  let A := projectiveAdOfVertexComplex d k P
  have hZ (E : (properSimplexFaces ⦋0⦌ₛ).FullSubcategory) : IsZero (A.val.chain.obj E.obj) :=
    False.elim ((Nat.not_lt_zero _) E.property)
  let hdeg : ((⦋0⦌ₛ.len : ℤ)-k) = -k := by change (0:ℤ)-k = -k; omega
  let hdeg' : -k = ((⦋0⦌ₛ.len : ℤ)-k) := hdeg.symm
  apply symmetricLClass_of_same_pairing
  · exact (castPoincareComplex_chain d hdeg (projectiveAdClosedComplex d A hZ)).trans
      ((projectiveAdClosedComplex_chain d A hZ).trans (castPoincareComplex_chain d hdeg' P))
  · exact (castPoincareComplex_pairing d hdeg (projectiveAdClosedComplex d A hZ)).trans
      ((projectiveAdClosedComplex_pairing d A hZ).trans (castPoincareComplex_pairing d hdeg' P))

end VertexComparison

end Novikov.AdditiveAdjoint
