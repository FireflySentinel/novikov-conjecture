module

public import Novikov.VanishingSuspended
public import Novikov.HermitianTransfer

@[expose] public section

noncomputable section

open Bost

namespace Novikov

variable {G A : Type*} [Group G] [NonUnitalCStarAlgebra A]
  (α : IsometricAction ℂ G A) [α.PreservesStar]

theorem vanishing_euclidean_suspensions
    (hFinite : ∀ (n : ℕ) (H : Subgroup G), Finite H → Subsingleton (ReducedRationalWitt
      (Cut.onePointVanishing (Fin n→ℝ) (CrossedProduct (α.restrict H.subtype)))))
    (m : ℕ) :
    Subsingleton (ReducedRationalWitt (Cut.onePointVanishing (Fin m→ℝ) (CrossedProduct α))) :=
  Cut.vanishing_euclidean_suspensions_from_fg_transfer α
    (fun _ K hK b => by
      let : Group.FG K := (Group.fg_iff_subgroup_fg K).mpr hK
      exact transfer_of_finitely_generated b) hFinite m

theorem vanishing_degree_zero
    (hFinite : ∀ (n : ℕ) (H : Subgroup G), Finite H → Subsingleton (ReducedRationalWitt
      (Cut.onePointVanishing (Fin n→ℝ) (CrossedProduct (α.restrict H.subtype))))) :
    Subsingleton (ReducedRationalWitt (CrossedProduct α)) :=
  Cut.vanishing_degree_zero_from_fg_transfer (α := α)
    (fun K hK b => by
      let : Group.FG K := (Group.fg_iff_subgroup_fg K).mpr hK
      exact transfer_of_finitely_generated b) hFinite

end Novikov
