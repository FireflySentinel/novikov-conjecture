module

public import Novikov.LFormationDualSum
public import Mathlib.CategoryTheory.Preadditive.Biproducts

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open scoped Classical

namespace Novikov.AdditiveAdjoint

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C) {J : Type} [Fintype J] (P : J → Karoubi C)

abbrev finiteDualFamily := fun j => projectiveDualObj d (P j)

set_option backward.isDefEq.respectTransparency false in
def formationFiniteDualIso : projectiveDualObj d (⨁ P) ≅ ⨁ finiteDualFamily d P where
  hom := biproduct.lift fun j => projectiveAdjoint d (biproduct.ι P j)
  inv := biproduct.desc fun j => projectiveAdjoint d (biproduct.π P j)
  hom_inv_id := by
    rw [biproduct.lift_desc]
    calc
      _ = ∑ j : J, projectiveAdjoint d (biproduct.π P j≫biproduct.ι P j) :=
        Finset.sum_congr rfl fun j _ => (projectiveAdjoint_comp d _ _).symm
      _ = projectiveAdjoint d (∑ j : J, biproduct.π P j≫biproduct.ι P j) :=
        (map_sum (projectiveAdjointHom d _ _) _ _).symm
      _ = _ := by rw [biproduct.total,projectiveAdjoint_id]
  inv_hom_id := by
    apply biproduct.hom_ext'
    intro j
    apply biproduct.hom_ext
    intro k
    simp only [Category.assoc,biproduct.ι_desc_assoc,biproduct.lift_π,← projectiveAdjoint_comp,Category.id_comp]
    by_cases h : j=k
    · subst k
      rw [biproduct.ι_π_self,projectiveAdjoint_id,biproduct.ι_π_self]
    · rw [biproduct.ι_π_ne P (Ne.symm h),projectiveAdjoint_zero,biproduct.ι_π_ne _ h]

theorem formationFiniteDualIso_hom_π (j : J) :
    (formationFiniteDualIso d P).hom≫biproduct.π (finiteDualFamily d P) j=projectiveAdjoint d (biproduct.ι P j) :=
  biproduct.lift_π _ _

theorem formationFiniteDualIso_ι_inv (j : J) :
    biproduct.ι (finiteDualFamily d P) j≫(formationFiniteDualIso d P).inv=projectiveAdjoint d (biproduct.π P j) :=
  biproduct.ι_desc _ _

end Novikov.AdditiveAdjoint
