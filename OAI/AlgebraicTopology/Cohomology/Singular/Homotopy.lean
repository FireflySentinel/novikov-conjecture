module

public import OAI.AlgebraicTopology.Cohomology.Singular.Functor
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
public import Mathlib.Topology.Homotopy.TopCat.ToSSet
public import Mathlib.Topology.Homotopy.Equiv

@[expose] public section

namespace OAI.AlgebraicTopology.Cohomology.Singular.Homotopy

noncomputable section

open _root_.CategoryTheory Opposite

variable {R : Type} [Ring R]

def simplicialPullbackHomotopy (M : ModuleCat.{0} R)
    {K L : SSet.{0}} {f g : K ⟶ L} (H : SSet.Homotopy f g) :
    _root_.Homotopy (Functor.simplicialPullback M f) (Functor.simplicialPullback M g) :=
  (H.chainComplexMap (op M)).unop

def singularPullbackHomotopy (M : ModuleCat.{0} R)
    {X Y : TopCat.{0}} {f g : X ⟶ Y} (H : TopCat.Homotopy f g) :
    _root_.Homotopy (Functor.singularPullback M f) (Functor.singularPullback M g) :=
  simplicialPullbackHomotopy M H.toSSet

theorem singularCohomologyPullback_eq (M : ModuleCat.{0} R)
    {X Y : TopCat.{0}} {f g : X ⟶ Y} (H : TopCat.Homotopy f g) (n : ℕ) :
    Functor.singularCohomologyPullback M f n = Functor.singularCohomologyPullback M g n :=
  (singularPullbackHomotopy M H).homologyMap_eq n

theorem singularCohomologyPullback_eq_of_homotopic (M : ModuleCat.{0} R)
    {X Y : TopCat.{0}} {f g : X ⟶ Y} (H : f.hom.Homotopic g.hom) (n : ℕ) :
    Functor.singularCohomologyPullback M f n = Functor.singularCohomologyPullback M g n := by
  obtain ⟨H⟩ := H
  exact singularCohomologyPullback_eq M H n

def singularCochainsHomotopyEquiv (M : ModuleCat.{0} R)
    {X Y : TopCat.{0}} (e : ContinuousMap.HomotopyEquiv X Y) :
    _root_.HomotopyEquiv (Basic.singularCochains M Y) (Basic.singularCochains M X) where
  hom := Functor.singularPullback M (TopCat.ofHom e.toFun)
  inv := Functor.singularPullback M (TopCat.ofHom e.invFun)
  homotopyHomInvId := by
    have H : TopCat.Homotopy
        (TopCat.ofHom e.invFun ≫ TopCat.ofHom e.toFun) (𝟙 Y) := e.right_inv.some
    simpa only [Functor.singularPullback_comp, Functor.singularPullback_id] using
      singularPullbackHomotopy M H
  homotopyInvHomId := by
    have H : TopCat.Homotopy
        (TopCat.ofHom e.toFun ≫ TopCat.ofHom e.invFun) (𝟙 X) := e.left_inv.some
    simpa only [Functor.singularPullback_comp, Functor.singularPullback_id] using
      singularPullbackHomotopy M H

def singularCohomologyIsoOfHomotopyEquiv (M : ModuleCat.{0} R)
    {X Y : TopCat.{0}} (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    Basic.singularCohomology M Y n ≅ Basic.singularCohomology M X n :=
  (singularCochainsHomotopyEquiv M e).toHomologyIso n

end

end OAI.AlgebraicTopology.Cohomology.Singular.Homotopy
