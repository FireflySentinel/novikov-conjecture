module

public import Novikov.PontryaginTorusRoots
public import Novikov.SimplicialEvenCohomology

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

namespace Novikov.PontryaginDef

def torusRootCochain {r : ℕ} (i : Fin r) : simplicialCochains (torusClassifyingSimplicialSet r) 2 :=
  fun p => firstChernRoot i (TorusBarSimplex.ofAdditive p)

def torusPontryaginRootProductCochain {r : ℕ} (l : List (Fin r)) :
    simplicialCochains (torusClassifyingSimplicialSet r) (4*l.length) :=
  fun p => torusRootProduct l (TorusBarSimplex.ofAdditive p)

def torusElementaryPontryaginCochain (r k : ℕ) :
    simplicialCochains (torusClassifyingSimplicialSet r) (4*k) :=
  fun p => elementaryPontryagin k (TorusBarSimplex.ofAdditive p)

theorem torusPontryaginRootProductCochain_cons {r : ℕ} (i : Fin r) (l : List (Fin r)) :
    torusPontryaginRootProductCochain (i::l) =
      simplicialCupAt (show 4+4*l.length = 4*(i::l).length from by simp only [List.length_cons]; omega)
        (simplicialCupAt rfl (torusRootCochain i) (torusRootCochain i))
        (torusPontryaginRootProductCochain l) := by
  funext p
  unfold torusPontryaginRootProductCochain
  rw [torusRootProduct]
  simp only [torusRootCochain,simplicialCupAt,
    simplexRestriction_comp_interval,zero_add,add_zero]
  rfl

theorem torusPontryaginRootProductCochain_closed {r : ℕ} (l : List (Fin r)) :
    simplicialCoboundary (torusPontryaginRootProductCochain l)=0 := by
  induction l with
  | nil => exact simplicialUnitCochain_closed _
  | cons i l ih =>
    rw [torusPontryaginRootProductCochain_cons]
    have hc : simplicialCoboundary (torusRootCochain i)=0 := firstChernRoot_cocycle r i
    exact simplicialCupAt_cocycle _ _ _ (simplicialCupAt_cocycle _ _ _ hc hc) ih

theorem torusRootCochain_class {r : ℕ} (i : Fin r) :
    simplicialFreeCohomologyClass (torusRootCochain i)=
      simplicialFreeCohomologyClass (torusChernRootCochain r i) := by
  obtain ⟨h,hh⟩ := firstChernRoot_difference r i
  exact simplicialClass_eq_of_sub_coboundary h hh

def torusSquaredChernRootProduct {r : ℕ} (l : List (Fin r)) :
    simplicialFreeCohomology (torusClassifyingSimplicialSet r) (4*l.length) :=
  match l with
  | [] => simplicialClassUnit _
  | i::l =>
    simplicialClassCupAt (show 4+4*l.length=4*(i::l).length from by simp only [List.length_cons]; omega)
      (simplicialClassCupAt rfl (simplicialFreeCohomologyClass (torusChernRootCochain r i))
        (simplicialFreeCohomologyClass (torusChernRootCochain r i)))
      (torusSquaredChernRootProduct l)

theorem torusPontryaginRootProductCochain_ring {r : ℕ} (l : List (Fin r)) :
    simplicialFreeCohomologyClass (torusPontryaginRootProductCochain l)=torusSquaredChernRootProduct l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have hc : simplicialCoboundary (torusRootCochain j)=0 := firstChernRoot_cocycle r j
    rw [torusPontryaginRootProductCochain_cons,
      ←simplicialClassCupAt_classes _ _ _
        (simplicialCupAt_cocycle _ _ _ hc hc)
        (torusPontryaginRootProductCochain_closed l),
      ←simplicialClassCupAt_classes _ _ _ hc hc,torusRootCochain_class,ih]
    rfl

theorem torusRootProductCochain_cast {r k : ℕ}
    (l : List (Fin r)) (h : l.length=k) :
    (fun p : (torusClassifyingSimplicialSet r) _⦋4*k⦌ => torusRootProduct l
      ((congrArg (4*·) h.symm) ▸ TorusBarSimplex.ofAdditive p))=
      (congrArg (4*·) h) ▸ torusPontryaginRootProductCochain l := by
  subst k
  rfl

theorem torusPontryaginSubset_length {r k : ℕ} (s : (Finset.univ : Finset (Fin r)).powersetCard k) :
    s.val.sort.length=k :=
  (Finset.length_sort (s:=s.val) (r:=((· ≤ ·) : Fin r → Fin r → Prop))).trans
    (Finset.mem_powersetCard.mp s.property).2

theorem torusElementaryPontryaginCochain_sum (r k : ℕ) :
    torusElementaryPontryaginCochain r k =
      ∑ s : (Finset.univ : Finset (Fin r)).powersetCard k,
        (congrArg (4*·) (torusPontryaginSubset_length s)) ▸
          torusPontryaginRootProductCochain s.val.sort := by
  funext p
  unfold torusElementaryPontryaginCochain elementaryPontryagin
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro s _
  exact congrFun (torusRootProductCochain_cast s.val.sort (torusPontryaginSubset_length s)) p

theorem torusElementaryPontryaginCochain_closed (r k : ℕ) :
    simplicialCoboundary (torusElementaryPontryaginCochain r k)=0 := by
  rw [torusElementaryPontryaginCochain_sum,simplicialCoboundary_sum]
  apply Finset.sum_eq_zero
  intro s _
  exact simplicialCoboundary_cast_zero _ _ (torusPontryaginRootProductCochain_closed s.val.sort)

def torusSquaredChernRootProductIn {r k : ℕ} (l : List (Fin r)) (h : l.length=k) :
    simplicialFreeCohomology (torusClassifyingSimplicialSet r) (4*k) := by
  subst k
  exact torusSquaredChernRootProduct l

theorem torusSquaredChernRootProduct_class_cast {r k : ℕ}
    (l : List (Fin r)) (h : l.length=k) :
    simplicialFreeCohomologyClass ((congrArg (4*·) h) ▸ torusPontryaginRootProductCochain l) =
      torusSquaredChernRootProductIn l h := by
  subst k
  exact torusPontryaginRootProductCochain_ring l

end Novikov.PontryaginDef
