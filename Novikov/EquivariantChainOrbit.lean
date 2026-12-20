module

public import Novikov.EquivariantSingularChains

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Representation
open scoped Simplicial Classical

namespace Novikov

universe u

variable {G : Type u} [Group G]
variable {S T : SSet.{u}}

structure FreeSimplicialOrbit (A : SimplicialGroupAction G S) (p : S ⟶ T) : Prop where
  surjective (n : ℕ) : Function.Surjective (p.app (op ⦋n⦌))
  equivariant (n : ℕ) (g : G) (x : S _⦋n⦌) :
    p.app _ (@SMul.smul G _ (A.action n).toSMul g x) = p.app _ x
  orbit (n : ℕ) (x y : S _⦋n⦌) (h : p.app _ x = p.app _ y) :
    ∃ g : G, @SMul.smul G _ (A.action n).toSMul g y = x
  free (n : ℕ) (x : S _⦋n⦌) (g h : G) :
    @SMul.smul G _ (A.action n).toSMul g x = @SMul.smul G _ (A.action n).toSMul h x → g=h

variable {A : SimplicialGroupAction G S} {p : S ⟶ T} (P : FreeSimplicialOrbit A p)

def orbitSection (n : ℕ) (y : T _⦋n⦌) : S _⦋n⦌ := Classical.choose (P.surjective n y)

@[simp] lemma orbitSection_apply (n : ℕ) (y : T _⦋n⦌) :
    p.app _ (orbitSection P n y) = y := Classical.choose_spec (P.surjective n y)

def orbitEquiv (n : ℕ) : T _⦋n⦌ × G ≃ S _⦋n⦌ := by
  let := A.action n
  refine Equiv.ofBijective (fun bg => bg.2 • orbitSection P n bg.1) ⟨?_,?_⟩
  · rintro ⟨a,g⟩ ⟨b,h⟩ hab
    have he := congrArg (p.app (op ⦋n⦌)) hab
    change p.app _ (@SMul.smul G _ (A.action n).toSMul g (orbitSection P n a)) =
      p.app _ (@SMul.smul G _ (A.action n).toSMul h (orbitSection P n b)) at he
    rw [P.equivariant,P.equivariant,orbitSection_apply,orbitSection_apply] at he
    subst b
    exact Prod.ext rfl (P.free n _ g h hab)
  · intro x
    have he : p.app _ x = p.app _ (orbitSection P n (p.app _ x)) := (orbitSection_apply P n _).symm
    obtain ⟨g,hg⟩ := P.orbit n _ _ he
    exact ⟨⟨p.app _ x,g⟩,hg⟩

lemma orbitEquiv_equivariant (n : ℕ) (b : T _⦋n⦌) (g h : G) :
    orbitEquiv P n (b,g*h) = @SMul.smul G _ (A.action n).toSMul g (orbitEquiv P n (b,h)) := by
  let := A.action n
  exact mul_smul g h (orbitSection P n b)

theorem orbitChain_projective (P : FreeSimplicialOrbit A p) (n : ℕ) : Projective (equivariantChainDegree A n) :=
  equivariantChainDegree_projective A n _ (orbitEquiv P n) (orbitEquiv_equivariant P n)

def orbitChainDesc (n : ℕ) :
    (equivariantChainRep A n).Coinvariants →ₗ[ℚ] freeSimplicialChain T n :=
  Coinvariants.lift _ (freeSimplicialMap p n) (by
    intro g
    apply LinearMap.ext
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simpa [map_add] using congrArg₂ (·+·) hx hy
    | single x a =>
      change freeSimplicialMap p n ((equivariantChainDegree A n).ρ g (Finsupp.single x a)) =
        freeSimplicialMap p n (Finsupp.single x a)
      rw [equivariantChainRep_single,freeSimplicialMap_single,freeSimplicialMap_single,P.equivariant])

lemma orbitChainDesc_mk (n : ℕ) (c : freeSimplicialChain S n) :
    orbitChainDesc P n (Coinvariants.mk _ c) = freeSimplicialMap p n c :=
  Coinvariants.lift_mk _ _ _ _

def orbitChainAsc (n : ℕ) : freeSimplicialChain T n →ₗ[ℚ] (equivariantChainRep A n).Coinvariants :=
  Finsupp.lsum (R := ℚ) ℚ (fun y => (Coinvariants.mk _).comp (Finsupp.lsingle (orbitSection P n y)))

lemma orbitChainAsc_single (n : ℕ) (y : T _⦋n⦌) (a : ℚ) :
    orbitChainAsc P n (Finsupp.single y a) =
      Coinvariants.mk _ (Finsupp.single (orbitSection P n y) a) := by
  simp [orbitChainAsc,Finsupp.lsum_single]

lemma orbitChainAscDesc (n : ℕ) (c : (equivariantChainRep A n).Coinvariants) :
    orbitChainAsc P n (orbitChainDesc P n c) = c := by
  obtain ⟨c,rfl⟩ := Coinvariants.mk_surjective _ c
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simpa [map_add] using congrArg₂ (·+·) hx hy
  | single x a =>
    rw [orbitChainDesc_mk,freeSimplicialMap_single,orbitChainAsc_single]
    obtain ⟨g,hg⟩ := P.orbit n x (orbitSection P n (p.app _ x)) (orbitSection_apply P n _).symm
    have he : (equivariantChainRep A n) g (Finsupp.single (orbitSection P n (p.app _ x)) a) = Finsupp.single x a := by
      change (equivariantChainDegree A n).ρ g (Finsupp.single (orbitSection P n (p.app _ x)) a) = _
      rw [equivariantChainRep_single,hg]
    rw [←he]
    exact (Coinvariants.mk_self_apply _ _ _).symm

lemma orbitChainDescAsc (n : ℕ) (c : freeSimplicialChain T n) :
    orbitChainDesc P n (orbitChainAsc P n c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simpa [map_add] using congrArg₂ (·+·) hx hy
  | single y a => rw [orbitChainAsc_single,orbitChainDesc_mk,freeSimplicialMap_single,orbitSection_apply]

def orbitChainEquiv (n : ℕ) :
    (equivariantChainRep A n).Coinvariants ≃ₗ[ℚ] freeSimplicialChain T n :=
  LinearEquiv.ofLinearMap (orbitChainDesc P n) (orbitChainAsc P n)
    (LinearMap.ext (orbitChainDescAsc P n)) (LinearMap.ext (orbitChainAscDesc P n))

abbrev orbitCoinvariantComplex (A : SimplicialGroupAction G S) : ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  ((Rep.coinvariantsFunctor ℚ G).mapHomologicalComplex (.down ℕ)).obj (equivariantSimplicialComplex A)

set_option backward.isDefEq.respectTransparency false in
def orbitComplexIso : orbitCoinvariantComplex A ≅ freeSimplicialComplex T :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (orbitChainEquiv P n).toModuleIso) (by
    intro i j hij
    have hi : i = j+1 := hij.symm
    subst i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    obtain ⟨x,rfl⟩ := Coinvariants.mk_surjective (equivariantChainRep A (j+1)) c
    have hd : (orbitCoinvariantComplex A).d (j+1) j = (Rep.coinvariantsFunctor ℚ G).map (equivariantChainBoundary A j) := by
      change (Rep.coinvariantsFunctor ℚ G).map ((equivariantSimplicialComplex A).d (j+1) j) = _
      rw [equivariantSimplicialComplex_d]
    rw [hd]
    simp only [freeSimplicialComplex,ChainComplex.of_d]
    change freeSimplicialBoundary T j (orbitChainDesc P (j+1) (Coinvariants.mk _ x)) =
      orbitChainDesc P j (Coinvariants.mk _ (freeSimplicialBoundary S j x))
    rw [orbitChainDesc_mk,orbitChainDesc_mk,freeSimplicialMap_boundary])

section Naturality

variable {S' T' : SSet.{u}} {A' : SimplicialGroupAction G S'} {p' : S' ⟶ T'}

lemma orbitComplexIso_natural (P' : FreeSimplicialOrbit A' p') (f : S ⟶ S') (q : T ⟶ T')
    (hf : ∀ (n : ℕ) (g : G) (x : S _⦋n⦌),
      f.app _ (@SMul.smul G _ (A.action n).toSMul g x) =
        @SMul.smul G _ (A'.action n).toSMul g (f.app _ x))
    (h : f ≫ p' = p ≫ q) :
    ((Rep.coinvariantsFunctor ℚ G).mapHomologicalComplex (.down ℕ)).map (equivariantSimplicialMap A A' f hf) ≫
      (orbitComplexIso P').hom = (orbitComplexIso P).hom ≫ freeSimplicialComplexMap q := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  obtain ⟨x,rfl⟩ := Coinvariants.mk_surjective (equivariantChainRep A n) c
  change orbitChainDesc P' n (Coinvariants.mk _ (freeSimplicialMap f n x)) =
    freeSimplicialMap q n (orbitChainDesc P n (Coinvariants.mk _ x))
  rw [orbitChainDesc_mk,orbitChainDesc_mk]
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simpa [map_add] using congrArg₂ (·+·) ha hb
  | single x a =>
    simp only [freeSimplicialMap_single]
    exact congrArg (fun y => Finsupp.single y a) (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋n⦌)) x)

end Naturality

end Novikov
