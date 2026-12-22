module

public import Novikov.HomotopySphere.Framed.GrassmannHomotopy
public import Novikov.SerreClass.KMain
public import Novikov.HomotopySphere.Framed.Obstruction.Pontryagin
public import Novikov.HomotopySphere.Framed.Cobordant.Charts
public import Novikov.HomotopySphere.Disc.Isotopy

@[expose] public section

noncomputable section

open Set Function Topology Novikov.ThomSpace Novikov.PontryaginDef
open scoped Manifold ContDiff Topology.Homotopy

namespace Novikov.HomotopySphere

open SmoothCobordism (closedModel)

universe u

attribute [local instance] ClosedOrientedManifold.charts

theorem exists_smoothModel {n : ℕ} (M : OrientedHomotopySphere.{u} n) :
    ∃ N : ClosedOrientedManifold.{0} n, IsSmoothAtlas N ∧
      Nonempty (M.space ≃ₘ⟮closedModel n, 𝓘(ℝ, Fin n → ℝ)⟯ N.space) := by
  have : SecondCountableTopology (Model M) :=
    (modelHomeomorph M).symm.isInducing.secondCountableTopology
  exact ⟨{ transported M (modelHomeomorph M) with charts := instChartedSpaceModel M },
    instIsManifoldModel M, ⟨modelDiffeomorph M⟩⟩

theorem isOfFinOrder_obstructionClass {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (M : OrientedHomotopySphere.{u} n)
    (a : ContinuousMap.HomotopyEquiv (OnePoint (Fin n → ℝ)) M.space) :
    IsOfFinOrder (obstructionClass M a.toFun) := by
  obtain ⟨N, hN, ⟨e⟩⟩ := exists_smoothModel M
  refine isOfFinOrder_freeClass _ _ ?_
  set D := Classical.choice (nonempty_sphereGaussDatum M) with hD
  have key : ∀ q, q = (3*n+9) + (n+3) → ∀ f : C(OnePoint (Fin n → ℝ), OrientedPlane q (3*n+9)),
      (∀ j : ℕ, 4*(j+1) = n → ∀ c : LinearStableCochain (4*(j+1)), IsLinearStableCocycle c →
        LinearNormalizedPontryagin j c → ∀ h : q = (3*n+9) + (n+3),
          rationalCohomologyMap (TopCat.ofHom f) (4*(j+1))
            (planeTangentClass (q := q) (k := 3*n+9) (d := n+3) h c) = 0) →
      IsOfFinOrder (sphereClass f) := by
    rintro q rfl f h
    exact isOfFinOrder_of_pontryagin_eq_zero hn (by omega) (by omega) f
      fun j hj c hc hcn => h j hj c hc hcn rfl
  refine key _ (by omega) ((stableGaussMap D).comp a.toFun) fun j hj c hc hcn h => ?_
  subst hj
  have h1n : 1 ≤ 4*(j+1) := by omega
  have h0 : 4*(j+1) + 3 + (4*(j+1)+3) = 2*(4*(j+1))+6 := by omega
  have h0' : 2*(4*(j+1))+6 = (4*(j+1)+3) + (4*(j+1)+3) := by omega
  have hk0 : 0 < 4*(j+1)+3 := by omega
  have h2 : 4*(j+1) + 3 + (3*(4*(j+1))+9) = 2*(4*(j+1))+6 + (2*(4*(j+1))+6) := by omega
  have hk2 : 0 < 3*(4*(j+1))+9 := by omega
  change gaussClass (D.stabilize (2*(4*(j+1))+6)) a.toFun h1n h2 hk2 h c = 0
  rw [gaussClass_stabilize D a.toFun h1n h0 hk0 h0' hc _ _ (by omega) h2 hk2 h]
  exact gaussClass_top_eq_zero j M a N hN e D h1n h0 hk0 h0' c hc hcn

theorem finite_isOfFinOrder_obstructionGroup (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    {x : HomotopyGroup (Fin n) (ObstructionPlane n) (gaussBase n) | IsOfFinOrder x}.Finite := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have key : ∀ q, q = (3*n+9) + (n+3) → ∀ x : OrientedPlane q (3*n+9),
      Group.FG (HomotopyGroup.Pi n (OrientedPlane q (3*n+9)) x) := by
    rintro q rfl x
    exact fg_homotopyGroup_orientedPlane hn (by omega) (by omega) x
  have : Group.FG (HomotopyGroup (Fin n) (ObstructionPlane n) (gaussBase n)) :=
    key _ (by omega) (gaussBase n)
  set A := Additive (HomotopyGroup (Fin n) (ObstructionPlane n) (gaussBase n)) with hA
  have : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.2 (inferInstance : AddGroup.FG A)
  have : Finite (Submodule.torsion ℤ A) :=
    Module.finite_of_fg_torsion _ (Submodule.torsion_isTorsion (R := ℤ) (M := A))
  refine (Set.finite_range fun t : Submodule.torsion ℤ A => Additive.toMul t.1).subset
    fun x hx => ?_
  obtain ⟨m, hm, h⟩ := isOfFinOrder_iff_pow_eq_one.1 hx
  refine ⟨⟨Additive.ofMul x, ?_⟩, rfl⟩
  refine (Submodule.mem_torsion_iff _).2 ⟨⟨(m : ℤ), mem_nonZeroDivisors_of_ne_zero
    (by exact_mod_cast hm.ne')⟩, ?_⟩
  change (m : ℤ) • Additive.ofMul x = 0
  rw [natCast_zsmul, ← ofMul_pow, h, ofMul_one]

end Novikov.HomotopySphere
