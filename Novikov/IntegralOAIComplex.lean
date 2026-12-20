module

public import Novikov.IntegralChainClass
public import OAI.Topology.SingularHomology.ExactSequence

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical

namespace Novikov

open OAI.Topology.SingularHomology

variable {R : Type} [CommRing R]

def oaiIntegralChain (A : Complex R) : ChainComplex (ModuleCat R) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of R (A.M n)) (fun n => ModuleCat.ofHom (A.d n)) (by
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact A.d_sq n x)

def oaiIntegralChainMap {A B : Complex R} (f : ChainMap A B) : oaiIntegralChain A ⟶ oaiIntegralChain B :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (f.f n)) (by
    intro n
    simp only [oaiIntegralChain,ChainComplex.of_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (f.comm n x).symm)

lemma oaiIntegralChain_d (A : Complex R) (n : ℕ) :
    (oaiIntegralChain A).d (n+1) n = ModuleCat.ofHom (A.d n) := by
  simp [oaiIntegralChain]

lemma oaiIntegralCycles_eq (A : Complex R) (n : ℕ) :
    LinearMap.ker (integralChainDegreeShortComplex (oaiIntegralChain A) n).g.hom = A.cycles n := by
  cases n with
  | zero =>
    change LinearMap.ker ((oaiIntegralChain A).d 0 0).hom = ⊤
    rw [HomologicalComplex.shape _ 0 0 (by simp),ModuleCat.hom_zero,LinearMap.ker_zero]
  | succ n =>
    change LinearMap.ker ((oaiIntegralChain A).d (n+1) n).hom = LinearMap.ker (A.d n)
    rw [oaiIntegralChain_d]
    rfl

def oaiIntegralCyclesEquiv (A : Complex R) (n : ℕ) :
    LinearMap.ker (integralChainDegreeShortComplex (oaiIntegralChain A) n).g.hom ≃ₗ[R] A.cycles n :=
  LinearEquiv.ofEq _ _ (oaiIntegralCycles_eq A n)

lemma oaiIntegralCyclesEquiv_boundaries (A : Complex R) (n : ℕ) :
    (LinearMap.range (integralChainDegreeShortComplex (oaiIntegralChain A) n).moduleCatToCycles).map
      (oaiIntegralCyclesEquiv A n).toLinearMap = A.boundariesInCycles n := by
  ext z
  constructor
  · rintro ⟨x,⟨y,rfl⟩,rfl⟩
    change (oaiIntegralCyclesEquiv A n ((integralChainDegreeShortComplex (oaiIntegralChain A) n).moduleCatToCycles y)).val ∈ LinearMap.range (A.d n)
    refine ⟨y, ?_⟩
    simp only [oaiIntegralCyclesEquiv]
    change A.d n y = ((oaiIntegralChain A).d (n+1) n) y
    rw [oaiIntegralChain_d]
    rfl
  · intro hz
    change z.val ∈ LinearMap.range (A.d n) at hz
    obtain ⟨y, hy⟩ := hz
    refine ⟨(integralChainDegreeShortComplex (oaiIntegralChain A) n).moduleCatToCycles y, ⟨y,rfl⟩, ?_⟩
    apply Subtype.ext
    simp only [oaiIntegralCyclesEquiv]
    change ((oaiIntegralChain A).d (n+1) n) y = z.val
    rw [oaiIntegralChain_d]
    exact hy

def oaiIntegralHomologyEquiv (A : Complex R) (n : ℕ) :
    (oaiIntegralChain A).homology n ≃ₗ[R] A.Homology n :=
  (integralChainDegreeHomologyIso (oaiIntegralChain A) n).toLinearEquiv.trans
    (((integralChainDegreeShortComplex (oaiIntegralChain A) n).moduleCatHomologyIso.toLinearEquiv).trans
      (Submodule.Quotient.equiv _ _ (oaiIntegralCyclesEquiv A n) (oaiIntegralCyclesEquiv_boundaries A n)))

lemma oaiIntegralHomologyEquiv_class (A : Complex R) (n : ℕ)
    (z : LinearMap.ker (integralChainDegreeShortComplex (oaiIntegralChain A) n).g.hom) :
    oaiIntegralHomologyEquiv A n (integralChainClass (oaiIntegralChain A) n z) =
      A.cycleClass (oaiIntegralCyclesEquiv A n z).val (oaiIntegralCyclesEquiv A n z).property := by
  let C := oaiIntegralChain A
  let S := integralChainDegreeShortComplex C n
  let e := integralChainDegreeHomologyIso C n
  let e' := S.moduleCatHomologyIso
  let e'' := Submodule.Quotient.equiv _ _ (oaiIntegralCyclesEquiv A n) (oaiIntegralCyclesEquiv_boundaries A n)
  change e'' (e'.hom (e.hom (e.inv (e'.inv ((LinearMap.range S.moduleCatToCycles).mkQ z))))) = _
  rw [show e.hom (e.inv (e'.inv ((LinearMap.range S.moduleCatToCycles).mkQ z))) =
    e'.inv ((LinearMap.range S.moduleCatToCycles).mkQ z) from ConcreteCategory.congr_hom e.inv_hom_id _]
  rw [show e'.hom (e'.inv ((LinearMap.range S.moduleCatToCycles).mkQ z)) =
    ((LinearMap.range S.moduleCatToCycles).mkQ z) from ConcreteCategory.congr_hom e'.inv_hom_id _]
  rfl

lemma oaiIntegralHomologyEquiv_natural {A B : Complex R} (f : ChainMap A B) (n : ℕ)
    (z : (oaiIntegralChain A).homology n) :
    oaiIntegralHomologyEquiv B n (HomologicalComplex.homologyMap (oaiIntegralChainMap f) n z) =
      f.homologyMap n (oaiIntegralHomologyEquiv A n z) := by
  obtain ⟨z,rfl⟩ := integralChainClass_surjective (oaiIntegralChain A) n z
  rw [integralChainClass_natural,oaiIntegralHomologyEquiv_class,oaiIntegralHomologyEquiv_class,ChainMap.homologyMap_cycleClass]
  apply congrArg (B.quotientMap n)
  apply Subtype.ext
  simp only [oaiIntegralCyclesEquiv]
  rfl

end Novikov
