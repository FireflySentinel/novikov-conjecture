module

public import Novikov.ProjectiveVertexComparison

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open scoped Classical Simplicial ZeroObject

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)
variable [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)]

theorem vertexOver_eq_top (E : Over ⦋0⦌ₛ) : E = projectiveAdTop ⦋0⦌ₛ := by
  rcases E with ⟨⟨m⟩,r,f⟩
  have hm := semiSimplex_len_le f
  change m≤0 at hm
  have h : m=0 := by omega
  subst m
  have h := semiSimplex_zero_hom_ext rfl f (𝟙 ⦋0⦌ₛ)
  cases h
  cases r
  rfl

omit [HasZeroObject (Karoubi C)] in
theorem projectiveAdVertexComplex_chain (k : ℤ) (A : ProjectiveAd d k ⦋0⦌ₛ) :
    (projectiveAdVertexComplex d k A).chain = A.val.chain.obj (projectiveAdTop ⦋0⦌ₛ) := by
  let he : ((⦋0⦌ₛ.len:ℤ)-k) = -k := by change (0:ℤ)-k=-k; omega
  let hZ : ∀ E : (properSimplexFaces ⦋0⦌ₛ).FullSubcategory, IsZero (A.val.chain.obj E.obj) :=
    fun E => False.elim ((Nat.not_lt_zero _) E.property)
  exact (castPoincareComplex_chain d he (projectiveAdClosedComplex d A hZ)).trans (projectiveAdClosedComplex_chain d A hZ)

omit [HasZeroObject (Karoubi C)] in
theorem projectiveAdVertexComplex_pairing_heq (k : ℤ) (A : ProjectiveAd d k ⦋0⦌ₛ) :
    HEq (quasiOfSymmetric d (projectiveAdVertexComplex d k A).structureData)
      (A.val.pairing (projectiveAdTop ⦋0⦌ₛ)) := by
  let he : ((⦋0⦌ₛ.len:ℤ)-k) = -k := by change (0:ℤ)-k=-k; omega
  let hZ : ∀ E : (properSimplexFaces ⦋0⦌ₛ).FullSubcategory, IsZero (A.val.chain.obj E.obj) :=
    fun E => False.elim ((Nat.not_lt_zero _) E.property)
  exact (castPoincareComplex_pairing d he (projectiveAdClosedComplex d A hZ)).trans
    (projectiveAdClosedComplex_pairing d A hZ)

theorem projectiveAdOfVertexComplex_chain (k : ℤ) (P : SymmetricPoincareComplex d (-k)) (E : Over ⦋0⦌ₛ) :
    (projectiveAdOfVertexComplex d k P).val.chain.obj E = P.chain :=
  castPoincareComplex_chain d (show -k=((⦋0⦌ₛ.len:ℤ)-k) by change -k=(0:ℤ)-k; omega) P

theorem projectiveAdOfVertexComplex_pairing_heq (k : ℤ) (P : SymmetricPoincareComplex d (-k)) (E : Over ⦋0⦌ₛ) :
    HEq ((projectiveAdOfVertexComplex d k P).val.pairing E) (quasiOfSymmetric d P.structureData) := by
  let he : -k=((⦋0⦌ₛ.len:ℤ)-k) := by change -k=(0:ℤ)-k; omega
  let Q := cast (congrArg (SymmetricPoincareComplex d) he) P
  let hE : ((⦋0⦌ₛ.len:ℤ)-k) = (E.left.len:ℤ)-k := by
    have hh := semiSimplex_len_le E.hom
    change E.left.len≤0 at hh
    omega
  change HEq (cast (congrArg (QuasiSymmetricStructure d Q.chain) hE) (quasiOfSymmetric d Q.structureData)) _
  exact (cast_heq _ _).trans (castPoincareComplex_pairing d he P)

theorem projectiveAdOfVertexComplex_left_inv (k : ℤ) (A : ProjectiveAd d k ⦋0⦌ₛ) :
    projectiveAdOfVertexComplex d k (projectiveAdVertexComplex d k A) = A := by
  let P := projectiveAdVertexComplex d k A
  let B := projectiveAdOfVertexComplex d k P
  have hObj (E : Over ⦋0⦌ₛ) : B.val.chain.obj E = A.val.chain.obj E :=
    (projectiveAdOfVertexComplex_chain d k P E).trans
      ((projectiveAdVertexComplex_chain d k A).trans (congrArg A.val.chain.obj (vertexOver_eq_top E).symm))
  have hChain : B.val.chain = A.val.chain := by
    fapply CategoryTheory.Functor.ext
    · exact hObj
    · intro E F f
      have hEF : E=F := (vertexOver_eq_top E).trans (vertexOver_eq_top F).symm
      subst F
      have hf : f=𝟙 E := semiOver_hom_eq _ _
      subst f
      rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,Category.id_comp,eqToHom_trans,eqToHom_refl]
  apply Subtype.ext
  apply projectiveAdData_ext_heq d hChain
  intro E
  exact (projectiveAdOfVertexComplex_pairing_heq d k P E).trans
    ((projectiveAdVertexComplex_pairing_heq d k A).trans
      (dependentValue_heq A.val.pairing (vertexOver_eq_top E).symm))

end Novikov.AdditiveAdjoint
