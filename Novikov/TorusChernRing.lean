module

public import Novikov.TorusChernMonomials

@[expose] public section

noncomputable section

namespace Novikov

open CategoryTheory Opposite HomologicalComplex
open scoped Simplicial DirectSum

variable {S T U : SSet.{0}}

theorem simplicialClassPullback_comp (f : S⟶T) (g : T⟶U) (n : ℕ) (a : simplicialFreeCohomology U n) :
    simplicialClassPullback f n (simplicialClassPullback g n a)=simplicialClassPullback (f≫g) n a := by
  let c := simplicialCohomologyRepresentative a
  change simplicialClassPullback f n (simplicialFreeCohomologyClass (cochainPullback g c))=
    simplicialFreeCohomologyClass (cochainPullback (f≫g) c)
  rw [simplicialClassPullback_classes f _ (cochainPullback_cocycle g _ (simplicialCohomologyRepresentative_cocycle a)),cochainPullback_comp]

theorem simplicialEvenPullback_comp (f : S⟶T) (g : T⟶U) :
    (simplicialEvenPullback f).comp (simplicialEvenPullback g)=simplicialEvenPullback (f≫g) := by
  apply DirectSum.ringHom_ext
  intro n a
  rw [RingHom.comp_apply,simplicialEvenPullback_of,simplicialEvenPullback_of,simplicialEvenPullback_of,simplicialClassPullback_comp]

def torusChernRingRoot (n : ℕ) (i : Fin n) : simplicialEvenCohomologyRing (torusClassifyingSimplicialSet n) :=
  simplicialEvenPullback (torusBarProjection n i) circleChernRingClass

theorem torusChernRingRoot_pow (n k : ℕ) (i : Fin n) : torusChernRingRoot n i^k=
    DirectSum.of (simplicialEvenCohomology (torusClassifyingSimplicialSet n)) k
      (simplicialFreeCohomologyClass (torusRootPowerCochain n i k)) := by
  unfold torusChernRingRoot torusRootPowerCochain
  rw [←map_pow,circleChernRingClass_pow,simplicialEvenPullback_of,simplicialClassPullback_classes _ _ (circleChernPowerCochain_closed k)]

theorem torusChernRingRoot_reindex {m n : ℕ} (f : Fin n→Fin m) (i : Fin n) :
    simplicialEvenPullback (torusReindex f) (torusChernRingRoot n i)=torusChernRingRoot m (f i) := by
  unfold torusChernRingRoot
  rw [←RingHom.comp_apply,simplicialEvenPullback_comp,torusReindex_projection]

theorem torusMonomialClass_ringProduct (n d : ℕ) (e : Fin n→ℕ) (h : (∑ i,e i)=d) :
    (∏ i,torusChernRingRoot n i^(e i))=
      DirectSum.of (simplicialEvenCohomology (torusClassifyingSimplicialSet n)) d
        (simplicialFreeCohomologyClass (torusMonomialCochain n d e h)) := by
  induction n generalizing d with
  | zero =>
    have hd : d=0 := by simpa using h.symm
    cases hd
    rw [Fin.prod_univ_zero]
    rfl
  | succ n ih =>
    let f : Fin n→ℕ := fun i => e i.succ
    let k := ∑ i,f i
    have hsum : e 0+k=d := by rw [←h,Fin.sum_univ_succ]
    have ht : (∏ i : Fin n,torusChernRingRoot (n+1) i.succ^(e i.succ))=
        simplicialEvenPullback (torusReindex (Fin.succ : Fin n→Fin (n+1))) (∏ i,torusChernRingRoot n i^(f i)) := by
      rw [map_prod]
      apply Finset.prod_congr rfl
      intro i _
      rw [map_pow,torusChernRingRoot_reindex]
    rw [Fin.prod_univ_succ,ht,ih k f rfl,torusChernRingRoot_pow,simplicialEvenPullback_of,
      simplicialClassPullback_classes _ _ (torusMonomialCochain_closed _ _ _ _),DirectSum.of_mul_of]
    let a := simplicialFreeCohomologyClass (torusRootPowerCochain (n+1) 0 (e 0))
    let b := simplicialFreeCohomologyClass (cochainPullback (torusReindex (Fin.succ : Fin n→Fin (n+1)))
      (torusMonomialCochain n k f rfl))
    change DirectSum.of (simplicialEvenCohomology (torusClassifyingSimplicialSet (n+1))) (e 0+k)
      (simplicialClassCupAt (show 2*(e 0)+2*k=2*(e 0+k) from by omega) a b)=_
    rw [DirectSum.of_eq_of_gradedMonoid_eq (simplicialEvenCupAt_grade hsum a b)]
    rw [simplicialClassCupAt_classes _ _ _ (torusRootPowerCochain_closed _ _ _)
      (cochainPullback_cocycle _ _ (torusMonomialCochain_closed _ _ _ _)),torusMonomialCochain_succ]

end Novikov
