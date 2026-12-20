module

public import Novikov.EuclideanDuality
public import Novikov.CompactSupportCap

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex TopologicalSpace
open scoped Classical Simplicial Topology

namespace Novikov

universe u

set_option backward.isDefEq.respectTransparency false in
lemma relativeCapProduct_eq_on_class {X : TopCat.{u}} (A : Set X) (p q r : ℕ) (h : p+q=r) (z : relativeCycle A r) :
    relativeCapProduct A p q r h (relativeHomologyClass A r z) = relativeCapCohomologyClass A p q r h z := by
  apply LinearMap.ext
  intro a
  obtain ⟨φ,rfl⟩ := cochainClass_surjective (relativeCochainComplex A) q a
  rw [relativeCapProduct_on_classes,relativeCapCohomologyClass_on_class]

set_option backward.isDefEq.respectTransparency false in
theorem euclideanCompactSupportCap_bijective (d : ℕ) (z : CompactHomologyClasses (euclideanSpace d) d)
    (hz : z.value ({0} : Compacts (euclideanSpace d)) ≠ 0) (p q : ℕ) (h : p+q=d) :
    Function.Bijective (compactSupportCap z p q h) := by
  by_cases hq : q = d
  · subst q
    have hp : p = 0 := by omega
    subst p
    let K : Compacts (euclideanSpace d) := {0}
    let e := compactRelativeSingletonCohomologyEquiv (Fin d → ℝ) d
    have he (a : relativeCohomology (X := euclideanSpace d) ({0}ᶜ : Set (euclideanSpace d)) d) :
        compactSupportCap z 0 d (Nat.zero_add d) (e a) = relativeCapProduct ({0}ᶜ : Set (euclideanSpace d)) 0 d d (Nat.zero_add d) (z.value K) a :=
      compactSupportCap_on_relative z 0 d (Nat.zero_add d) K a
    obtain ⟨c,hc⟩ := relativeHomologyClass_surjective ({0}ᶜ : Set (euclideanSpace d)) d (z.value K)
    have hcap : Function.Bijective (relativeCapProduct ({0}ᶜ : Set (euclideanSpace d)) 0 d d (Nat.zero_add d) (z.value K)) := by
      rw [←hc,relativeCapProduct_eq_on_class]
      apply euclideanDegreeZeroCap_bijective
      rwa [hc]
    have hn : compactSupportCap z 0 d (Nat.zero_add d) =
        (relativeCapProduct ({0}ᶜ : Set (euclideanSpace d)) 0 d d (Nat.zero_add d) (z.value K)).comp e.symm.toLinearMap := by
      apply LinearMap.ext
      intro a
      change _ = relativeCapProduct ({0}ᶜ : Set (euclideanSpace d)) 0 d d (Nat.zero_add d) (z.value K) (e.symm a)
      rw [←he,e.apply_symm_apply]
    rw [hn]
    exact hcap.comp e.symm.bijective
  · obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
    let h₁ := ModuleCat.isZero_iff_subsingleton.mp (euclideanCompactCohomologyOffTop d q hq)
    let h₂ := ModuleCat.isZero_iff_subsingleton.mp (contractibleHomologySuccIsZero (euclideanSpace d) p)
    exact ⟨fun a b _ => @Subsingleton.elim _ h₁ a b,fun b => ⟨0,@Subsingleton.elim _ h₂ _ b⟩⟩

end Novikov
