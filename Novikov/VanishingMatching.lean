module

public import Novikov.VanishingOrbits
public import Novikov.VanishingCutLabels
public import Novikov.ReducedMoritaAlgebra
public import Novikov.ReducedProduct

@[expose] public section

noncomputable section

open scoped Classical Pointwise

namespace Novikov

variable {D d : Type*} [NonUnitalNormedRing D] [NormedSpace ℂ D] [CompleteSpace D]
  [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [StarRing D] [StarModule ℂ D] [ContinuousStar D]
  [Fintype d] [DecidableEq d]

theorem reducedWitt_matrix_vanishes (k : d) (h : Subsingleton (ReducedRationalWitt D)) :
    Subsingleton (ReducedRationalWitt (Matrix d d D)) := by
  let := h
  exact (reducedMatrixCornerEquiv (D := D) k).symm.injective.subsingleton

end Novikov

namespace Bost.CrossedProduct

open Novikov

variable {G A X ι : Type*} [Group G] [MulAction G X] [Fintype ι]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [CompleteSpace A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] [CStarRing A] [StarModule ℂ A]
  (α : IsometricAction ℂ G A) [α.PreservesStar]

set_option backward.isDefEq.respectTransparency false in
theorem reducedWitt_matching_vanishes (x : ι → X)
    (hFinite : ∀ i, Finite (MulAction.stabilizer G (x i)))
    (h : ∀ H : Subgroup G, Finite H → Subsingleton (ReducedRationalWitt (CrossedProduct (α.restrict H.subtype)))) :
    Subsingleton (ReducedRationalWitt (matchingAlgebra α x)) := by
  let F : RowOrbits (G := G) x → Type _ := fun c => matchingAlgebra α (componentLabels (G := G) x c)
  have hc (c : RowOrbits (G := G) x) : Subsingleton (ReducedRationalWitt (F c)) := by
    let i := componentRepresentative (G := G) x c
    let H := MulAction.stabilizer G (x i)
    let C := ComponentRows (G := G) x c
    let k : C := ⟨i, componentRepresentative_mem x c⟩
    let : Subsingleton (ReducedRationalWitt (Matrix C C (CrossedProduct (α.restrict H.subtype)))) :=
      reducedWitt_matrix_vanishes (D := CrossedProduct (α.restrict H.subtype)) k (h H (hFinite i))
    exact (reducedRationalWittEquiv (componentStabilizerEquiv α x c)).injective.subsingleton
  let := reducedWitt_pi_vanishes F hc
  exact (reducedRationalWittEquiv (orbitBlockEquiv α x)).symm.injective.subsingleton

variable {J : Type*}

theorem reducedWitt_matching_tuple_vanishes (x : ι → J → Set G)
    (j : J) (hn : ∀ i, (x i j).Nonempty) (hf : ∀ i, (x i j).Finite)
    (h : ∀ H : Subgroup G, Finite H → Subsingleton (ReducedRationalWitt (CrossedProduct (α.restrict H.subtype)))) :
    Subsingleton (ReducedRationalWitt (matchingAlgebra α x)) :=
  reducedWitt_matching_vanishes α x (fun i => finite_tupleStabilizer (x i) j (hn i) (hf i)) h

end Bost.CrossedProduct

namespace Novikov.Cut

open Bost Bost.CrossedProduct

variable {G A ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [CompleteSpace A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] [CStarRing A] [StarModule ℂ A]
  {α : IsometricAction ℂ G A} [α.PreservesStar] {m : ℕ}

omit [DecidableEq ι] in
theorem cutLabels_matrix_vanishes (z : ι→EFin G) {s : Fin m→Sphere}
    (h : s ∉ cutZeroSet m)
    (hv : ∀ H : Subgroup G, Finite H → Subsingleton (ReducedRationalWitt (CrossedProduct (α.restrict H.subtype)))) :
    Subsingleton (ReducedRationalWitt (matchingAlgebra α (cutLabels z s))) :=
  reducedWitt_matching_vanishes α (cutLabels z s) (cutLabels_stabilizer_finite z h) hv

end Novikov.Cut
