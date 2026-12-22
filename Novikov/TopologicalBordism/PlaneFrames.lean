module

public import Novikov.TopologicalBordism.SpecialOriented
public import Novikov.TopologicalBordism.FrameLemmas
public import Novikov.GrassmannSpanning

@[expose] public section

noncomputable section

open CategoryTheory Opposite Set Topology Matrix Function
open Novikov.StableSmoothing Novikov.PontryaginDef
open scoped Simplicial

namespace Novikov

def specialOrientedFiber (e : ℕ) :
    singularTopologicalMonoid (specialMatrices e) ⟶ singularOrientedFiberHomeomorphisms e where
  app n := MonCat.ofHom
    { toFun := fun g => ⟨(specialToOrientedValue (X := SimplexWeight n.unop) g).1,
        specialToOrientedValue_mem _⟩
      map_one' := by
        have h : specialToOrientedValue (1 : C(SimplexWeight n.unop, specialMatrices e)) = 1 :=
          map_one (OrthogonalFiberHomeomorphism.matrixFamilyMulEquiv
            (X := SimplexWeight n.unop) (d := e)).symm
        exact Subtype.ext (congrArg (fun z : OrthogonalFiberHomeomorphism (SimplexWeight n.unop) e =>
          z.1) h)
      map_mul' := fun a b => by
        have h : specialToOrientedValue (a * b : C(SimplexWeight n.unop, specialMatrices e)) =
            specialToOrientedValue a * specialToOrientedValue b :=
          map_mul (OrthogonalFiberHomeomorphism.matrixFamilyMulEquiv
            (X := SimplexWeight n.unop) (d := e)).symm
            ⟨fun x => (a x).val, continuous_subtype_val.comp a.continuous⟩
            ⟨fun x => (b x).val, continuous_subtype_val.comp b.continuous⟩
        exact Subtype.ext (congrArg (fun z : OrthogonalFiberHomeomorphism (SimplexWeight n.unop) e =>
          z.1) h) }
  naturality _ _ _ := rfl

theorem orientedTransition_eq (e : ℕ) {m n : SimplexCategory} (α : m ⟶ n)
    (x : (orientedBundleClassifyingSimplicialSet e).obj (op n)) (t : Delta m) (v : RealFiber e) :
    (orientedUniversalTwist e).transition α x t v =
      fiberAt ((show ComposableArrows (SingleObj
        (orientationPreservingGroup (SimplexWeight n) e)) n.len from x).map
          (homOfLE (Fin.zero_le (α 0)))).val (simplexWeightsMap α t) v := rfl

theorem classifyingMap_bar {M N : SimplexCategoryᵒᵖ ⥤ MonCat.{0}} (φ : M ⟶ N)
    (n : SimplexCategory) (x : (simplicialMonoidClassifyingSpace M).obj (op n))
    (i j : Fin (n.len + 1)) (h : i ≤ j) :
    (show ComposableArrows (SingleObj (N.obj (op n))) n.len from
        (simplicialMonoidClassifyingSpace_map φ).app (op n) x).map (homOfLE h) =
      φ.app (op n) ((show ComposableArrows (SingleObj (M.obj (op n))) n.len from x).map
        (homOfLE h)) := rfl

variable {q e p : ℕ} (hq : q = p + e) (hp : 0 < p) (A : (planeBorel hq hp).Subcomplex)

def frameClassifyingMap :
    (A : SSet.{0}) ⟶ orientedBundleClassifyingSimplicialSet e :=
  A.ι ≫ planeBorelBase hq hp ≫ simplicialMonoidClassifyingSpace_map (specialOrientedFiber e)

def frameAtSimplex (n : SimplexCategory) (a : (A : SSet.{0}).obj (op n)) :
    C(SimplexWeight n, Frame q e) := a.1.1.2

def frameBarSimplex (n : SimplexCategory) (a : (A : SSet.{0}).obj (op n)) :
    (monoidClassifying (specialMatrices e)).obj (op n) := a.1.1.1

def frameTwist {m n : SimplexCategory} (α : m ⟶ n) (a : (A : SSet.{0}).obj (op n)) :
    C(SimplexWeight m, specialMatrices e) := borelChartTwist (frameBarSimplex hq hp A n a) α

theorem frameAtSimplex_map {m n : SimplexCategory} (α : m ⟶ n) (a : (A : SSet.{0}).obj (op n))
    (t : Delta m) :
    frameAtSimplex hq hp A m ((A : SSet.{0}).map α.op a) t =
      frameTwist hq hp A α a t • frameAtSimplex hq hp A n a (deltaMap α t) := rfl

theorem frameClassifyingMap_app (n : SimplexCategory) (a : (A : SSet.{0}).obj (op n)) :
    (frameClassifyingMap hq hp A).app (op n) a =
      (simplicialMonoidClassifyingSpace_map (specialOrientedFiber e)).app (op n)
        (frameBarSimplex hq hp A n a) := rfl

theorem frameTransition {m n : SimplexCategory} (α : m ⟶ n) (a : (A : SSet.{0}).obj (op n))
    (t : Delta m) (v : RealFiber e) :
    (orientedUniversalTwist e).transition α ((frameClassifyingMap hq hp A).app (op n) a) t v =
      (frameTwist hq hp A α a t).val.val *ᵥ v := by
  rw [orientedTransition_eq, frameClassifyingMap_app]
  have h := classifyingMap_bar (specialOrientedFiber e) n (frameBarSimplex hq hp A n a) 0 (α 0)
    (Fin.zero_le _)
  refine (congrArg (fun f : orientationPreservingGroup (SimplexWeight n) e =>
    fiberAt f.val (simplexWeightsMap α t) v) h).trans ?_
  rfl

theorem tautologicalVector_smul (g : specialMatrices e) (B : Frame q e)
    (w : EuclideanSpace ℝ (Fin q)) :
    tautologicalVector (g • B : Frame q e) w = g.val.val *ᵥ tautologicalVector B w := by
  have h : frameMap (g • B : Frame q e).1ᵀ = (frameMap g.val.val).comp (frameMap B.1ᵀ) := by
    rw [specialFrame_smul_val, transpose_mul, transpose_transpose, frameMap_mul]
  have h2 := congrArg WithLp.ofLp (DFunLike.congr_fun h w)
  have e1 (C : Frame q e) : tautologicalVector C w = WithLp.ofLp (frameMap C.1ᵀ w) := by
    unfold tautologicalVector
    rfl
  rw [e1, e1]
  exact h2

end Novikov
