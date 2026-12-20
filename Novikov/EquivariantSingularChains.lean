module

public import Novikov.SimplicialFreeChains
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Representation
open scoped Classical Simplicial BigOperators

namespace Novikov

universe u

variable {G : Type u} [Group G]

structure SimplicialGroupAction (G : Type u) [Group G] (S : SSet.{u}) where
  action (n : ℕ) : MulAction G (S _⦋n⦌)
  faceEquivariant (n : ℕ) (g : G) (i : Fin (n+2)) (x : S _⦋n+1⦌) :
    @SMul.smul G _ (action n).toSMul g (S.δ i x) =
      S.δ i (@SMul.smul G _ (action (n+1)).toSMul g x)

variable {S T : SSet.{u}}

def equivariantChainRep (A : SimplicialGroupAction G S) (n : ℕ) : Representation ℚ G (freeSimplicialChain S n) where
  toFun g := Finsupp.lmapDomain ℚ ℚ (@SMul.smul G _ (A.action n).toSMul g)
  map_one' := by
    apply Finsupp.lhom_ext
    intro x a
    simp only [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,Module.End.one_apply]
    exact congrArg (fun y => Finsupp.single y a) ((A.action n).one_smul x)
  map_mul' g h := by
    apply Finsupp.lhom_ext
    intro x a
    simp only [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,Module.End.mul_apply]
    exact congrArg (fun y => Finsupp.single y a) ((A.action n).mul_smul g h x)

abbrev equivariantChainDegree (A : SimplicialGroupAction G S) (n : ℕ) : Rep.{u} ℚ G :=
  Rep.of (equivariantChainRep A n)

lemma equivariantChainRep_single (A : SimplicialGroupAction G S) (n : ℕ) (g : G) (x : S _⦋n⦌) (a : ℚ) :
    (equivariantChainRep A n) g (Finsupp.single x a) =
      Finsupp.single (@SMul.smul G _ (A.action n).toSMul g x) a := by
  simp [equivariantChainRep]

def equivariantChainBoundary (A : SimplicialGroupAction G S) (n : ℕ) :
    equivariantChainDegree A (n+1) ⟶ equivariantChainDegree A n :=
  Rep.ofHom ⟨freeSimplicialBoundary S n, by
    intro g
    apply LinearMap.ext
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simpa [map_add] using congrArg₂ (·+·) hx hy
    | single x a =>
      simp only [LinearMap.comp_apply,freeSimplicialBoundary_single,equivariantChainRep_single,map_sum,map_smul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [A.faceEquivariant n g i x]⟩

def equivariantSimplicialComplex (A : SimplicialGroupAction G S) : ChainComplex (Rep.{u} ℚ G) ℕ :=
  ChainComplex.of (equivariantChainDegree A) (equivariantChainBoundary A) (by
    intro n
    apply Rep.hom_ext
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro c
    change freeSimplicialBoundary S n (freeSimplicialBoundary S (n+1) c) = 0
    exact freeSimplicialBoundary_sq_zero S n c)

@[simp] lemma equivariantSimplicialComplex_d (A : SimplicialGroupAction G S) (n : ℕ) :
    (equivariantSimplicialComplex A).d (n+1) n = equivariantChainBoundary A n := by
  simp [equivariantSimplicialComplex]

def equivariantChainDegreeFreeIso (A : SimplicialGroupAction G S) (n : ℕ) (B : Type u)
    (e : B × G ≃ S _⦋n⦌)
    (he : ∀ b g h, e (b,g*h) = @SMul.smul G _ (A.action n).toSMul g (e (b,h))) :
    Rep.free ℚ G B ≅ equivariantChainDegree A n :=
  Rep.mkIso (Representation.Equiv.mk
    (((Finsupp.mapRange.linearEquiv (MonoidAlgebra.coeffLinearEquiv ℚ)).trans (Finsupp.curryLinearEquiv ℚ).symm).trans
      (Finsupp.domLCongr (R := ℚ) e)) (by
    intro g
    apply Finsupp.lhom_ext
    intro b c
    induction c using MonoidAlgebra.induction_linear with
    | zero => simp only [Finsupp.single_zero,map_zero]
    | add x y hx hy =>
      rw [Finsupp.single_add,map_add,map_add,hx,hy]
    | single h a =>
        simp only [LinearMap.comp_apply,Representation.free_single_single]
        change (Finsupp.domLCongr (R := ℚ) e) ((Finsupp.curryLinearEquiv ℚ).symm ((Finsupp.mapRange.linearEquiv (MonoidAlgebra.coeffLinearEquiv ℚ)) (Finsupp.single b (MonoidAlgebra.single (g*h) a)))) =
          (equivariantChainRep A n) g ((Finsupp.domLCongr (R := ℚ) e) ((Finsupp.curryLinearEquiv ℚ).symm ((Finsupp.mapRange.linearEquiv (MonoidAlgebra.coeffLinearEquiv ℚ)) (Finsupp.single b (MonoidAlgebra.single h a)))))
        have hcoeff (k : G) : (Finsupp.mapRange.linearEquiv (MonoidAlgebra.coeffLinearEquiv ℚ))
            (Finsupp.single b (MonoidAlgebra.single k a)) = Finsupp.single b (Finsupp.single k a) := by
          rw [Finsupp.mapRange.linearEquiv_apply,Finsupp.mapRange_single]
          rfl
        rw [hcoeff,hcoeff]
        have hs (k : G) : (Finsupp.curryLinearEquiv ℚ).symm (Finsupp.single b (Finsupp.single k a)) =
            Finsupp.single (b,k) a := by
          ext q
          rcases q with ⟨b',k'⟩
          simp [Finsupp.single_apply]
        rw [hs,hs]
        simp only [Finsupp.domLCongr_single,equivariantChainRep_single]
        rw [he]))

theorem equivariantChainDegree_projective (A : SimplicialGroupAction G S) (n : ℕ) (B : Type u)
    (e : B × G ≃ S _⦋n⦌)
    (he : ∀ b g h, e (b,g*h) = @SMul.smul G _ (A.action n).toSMul g (e (b,h))) :
    Projective (equivariantChainDegree A n) :=
  Projective.of_iso (equivariantChainDegreeFreeIso A n B e he) inferInstance

def equivariantSimplicialMap (A : SimplicialGroupAction G S) (B : SimplicialGroupAction G T)
    (f : S ⟶ T) (hf : ∀ (n : ℕ) (g : G) (x : S _⦋n⦌),
      f.app _ (@SMul.smul G _ (A.action n).toSMul g x) =
        @SMul.smul G _ (B.action n).toSMul g (f.app _ x)) :
    equivariantSimplicialComplex A ⟶ equivariantSimplicialComplex B :=
  ChainComplex.ofHom (fun n => Rep.ofHom ⟨freeSimplicialMap f n, by
    intro g
    apply LinearMap.ext
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simpa [map_add] using congrArg₂ (·+·) hx hy
    | single x a =>
      simp only [LinearMap.comp_apply,equivariantChainRep_single,freeSimplicialMap_single,hf]⟩) (by
    intro n
    simp only [equivariantSimplicialComplex,ChainComplex.of_d]
    apply Rep.hom_ext
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro c
    exact freeSimplicialMap_boundary f n c)

def equivariantForgetIso (A : SimplicialGroupAction G S) :
    ((forget₂ (Rep.{u} ℚ G) (ModuleCat.{u} ℚ)).mapHomologicalComplex (.down ℕ)).obj
      (equivariantSimplicialComplex A) ≅ freeSimplicialComplex S :=
  HomologicalComplex.Hom.isoOfComponents (fun n => Iso.refl _) (by
    intro i j hij
    have hi : i=j+1 := hij.symm
    subst i
    simp [freeSimplicialComplex,equivariantSimplicialComplex,equivariantChainBoundary])

lemma equivariantForgetIso_natural (A : SimplicialGroupAction G S) (B : SimplicialGroupAction G T)
    (f : S ⟶ T) (hf : ∀ (n : ℕ) (g : G) (x : S _⦋n⦌),
      f.app _ (@SMul.smul G _ (A.action n).toSMul g x) =
        @SMul.smul G _ (B.action n).toSMul g (f.app _ x)) :
    ((forget₂ (Rep.{u} ℚ G) (ModuleCat.{u} ℚ)).mapHomologicalComplex (.down ℕ)).map
        (equivariantSimplicialMap A B f hf) ≫ (equivariantForgetIso B).hom =
      (equivariantForgetIso A).hom ≫ freeSimplicialComplexMap f := by
  apply HomologicalComplex.Hom.ext
  funext n
  change (ModuleCat.ofHom (freeSimplicialMap f n)) ≫ 𝟙 _ = 𝟙 _ ≫ ModuleCat.ofHom (freeSimplicialMap f n)
  simp

theorem equivariantSimplicialMap_quasiIso (A : SimplicialGroupAction G S) (B : SimplicialGroupAction G T)
    (f : S ⟶ T) (hf : ∀ (n : ℕ) (g : G) (x : S _⦋n⦌),
      f.app _ (@SMul.smul G _ (A.action n).toSMul g x) =
        @SMul.smul G _ (B.action n).toSMul g (f.app _ x))
    (h : QuasiIso (SSet.chainComplexMap f rationalCoefficient.{u})) :
    QuasiIso (equivariantSimplicialMap A B f hf) := by
  have h' : QuasiIso (freeSimplicialComplexMap f) := by
    rw [←quasiIso_iff_comp_left (simpChainFreeComplexIso S).hom,←simpChainFreeComplexIso_natural]
    infer_instance
  rw [←HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ (forget₂ (Rep.{u} ℚ G) (ModuleCat.{u} ℚ))]
  rw [←quasiIso_iff_comp_right _ (equivariantForgetIso B).hom,equivariantForgetIso_natural]
  infer_instance

end Novikov
