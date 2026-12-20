module

public import Novikov.BanachStableFibre

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive HomologicalComplex
open scoped unitInterval

namespace Novikov.Banach

universe u

variable {X Y X' Y' : ChainComplex (ModuleCat.{u} ℚ) ℤ}

def cofiberShiftMap (u : X ⟶ X') : cofiberShiftedSource X ⟶ cofiberShiftedSource X' where
  f n := u.f (n-1)
  comm' n m _ := by
    change u.f (n-1) ≫ (-X'.d (n-1) (m-1)) = (-X.d (n-1) (m-1)) ≫ u.f (m-1)
    rw [comp_neg,neg_comp,u.comm]

theorem cofiberShiftedProjection_natural (i : X ⟶ Y) (i' : X' ⟶ Y') (u : X ⟶ X') (v : Y ⟶ Y')
    (h : u ≫ i'=i ≫ v) :
    extensionChainCofiberSquareMap i i' u v h ≫ cofiberShiftedProjection i' =
      cofiberShiftedProjection i ≫ cofiberShiftMap u := by
  apply HomologicalComplex.hom_ext
  intro n
  apply homotopyCofiber.ext_from_X i (n-1) n (previousChainDegree n)
  · rw [HomologicalComplex.comp_f,HomologicalComplex.comp_f,← Category.assoc,
      extensionChainCofiberSquareMap_inlX,Category.assoc]
    simp [cofiberShiftMap]
  · simp only [HomologicalComplex.comp_f]
    have h' := congrArg (fun f => f.f n) (extensionChainCofiberSquareMap_inr i i' u v h)
    change homotopyCofiber.inrX i n ≫ (extensionChainCofiberSquareMap i i' u v h).f n =
      v.f n ≫ homotopyCofiber.inrX i' n at h'
    rw [← Category.assoc,h',Category.assoc]
    simp

theorem cofiberShiftedHomologyIso_natural (u : X ⟶ X') (n : ℤ) :
    homologyMap (cofiberShiftMap u) n ≫ (cofiberShiftedHomologyIso X' n).hom =
      (cofiberShiftedHomologyIso X n).hom ≫ homologyMap u (n-1) := by
  have hc : cyclesMap (cofiberShiftMap u) n ≫ (cofiberShiftedCyclesIso X' n).hom =
      (cofiberShiftedCyclesIso X n).hom ≫ cyclesMap u (n-1) := by
    apply (cancel_mono (X'.iCycles (n-1))).mp
    simp only [Category.assoc,cofiberShiftedCyclesIso_i,cyclesMap_i,cofiberShiftedCyclesIso_i_assoc]
    rfl
  apply (cancel_epi ((cofiberShiftedSource X).homologyπ n)).mp
  rw [homologyπ_naturality_assoc,cofiberShiftedHomologyIso_π,
    ← Category.assoc,hc,Category.assoc,cofiberShiftedHomologyIso_π_assoc,homologyπ_naturality]

theorem cofiberHomologyBoundary_natural (i : X ⟶ Y) (i' : X' ⟶ Y') (u : X ⟶ X') (v : Y ⟶ Y')
    (h : u ≫ i'=i ≫ v) (n : ℤ) (x : (homotopyCofiber i).homology n) :
    cofiberHomologyBoundary i' n (homologyMap (extensionChainCofiberSquareMap i i' u v h) n x) =
      homologyMap u (n-1) (cofiberHomologyBoundary i n x) := by
  change (homologyMap (extensionChainCofiberSquareMap i i' u v h) n ≫
    homologyMap (cofiberShiftedProjection i') n ≫ (cofiberShiftedHomologyIso X' n).hom) x =
    (homologyMap (cofiberShiftedProjection i) n ≫ (cofiberShiftedHomologyIso X n).hom ≫
      homologyMap u (n-1)) x
  rw [← Category.assoc,← homologyMap_comp,cofiberShiftedProjection_natural,homologyMap_comp,
    Category.assoc,cofiberShiftedHomologyIso_natural]

end Novikov.Banach
