module

public import Novikov.CapOnSmallSupport

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical Simplicial Topology

namespace Novikov

universe u

variable {X : TopCat.{u}}

set_option backward.isDefEq.respectTransparency false in
def capClosedOnSmallSupportCycle (U V K L : Set X) (p q : ℕ) (φ : rationalCocycle X (q+1))
    (hK : IsRelativeCochain Kᶜ (q+1) φ.1) (hL : IsRelativeCochain Lᶜ (q+1) φ.1)
    (z : smallSingularSubmodule (excisiveSupportCover U V K L) (p+q+1))
    (hz : freeSimplicialBoundary (TopCat.toSSet.obj X) (p+q) z.1 ∈ insideChainDegree (Kᶜ∩Lᶜ) (p+q)) :
    LinearMap.ker (chainDegreeShortComplex (insideChainComplex (U∩V)) p).g.hom := by
  let a := freeSingularCapAt X p (q+1) (p+q+1) (by omega) φ.1 z.1
  have ha : a ∈ insideChainDegree (U∩V) p := freeSingularCapAt_inside_inter U V K L p (q+1) (p+q+1) (by omega) φ.1 hK hL z
  refine ⟨⟨a,ha⟩,LinearMap.mem_ker.mpr ?_⟩
  cases p with
  | zero =>
    change (insideChainComplex (U∩V)).d 0 0 ⟨a,ha⟩ = 0
    rw [(insideChainComplex (U∩V)).shape _ _ (by simp)]
    rfl
  | succ p =>
    apply Subtype.ext
    change ((insideChainComplex (U∩V)).d (p+1) p ⟨a,ha⟩).1 = 0
    rw [insideChainComplex_d]
    change freeSimplicialBoundary (TopCat.toSSet.obj X) p
      (freeSingularCapAt X (p+1) (q+1) ((p+1)+q+1) (by omega) φ.1 z.1) = 0
    have hb := freeSingularCapAt_boundary X p (q+1) ((p+1)+q) (by omega) φ z.1
    rw [insideChainDegree_inter] at hz
    have hz' := freeSingularCapAt_zero_on_inside Kᶜ p (q+1) ((p+1)+q) (by omega) φ.1 hK _ hz.1
    exact hb.trans hz'

end Novikov
