module

public import Novikov.SerreClass.Sphere.FiniteGeneration
public import Novikov.SerreClass.HomotopyTorsion
public import Novikov.HomotopySphere.EvenSurgery.Hurewicz

@[expose] public section

noncomputable section

open CategoryTheory Opposite Function Set HomologicalComplex Metric
open OAI.Topology.SingularHomology OAI.Topology.HomotopyGroup
open scoped Simplicial unitInterval Topology Topology.Homotopy

namespace Novikov.Serre

variable {X : Type} [TopologicalSpace X]

theorem toSingular_ofSingular {R : Type} [CommRing R] (n : ℕ) (w : ((singularFunctor R).obj (TopCat.of X)).X n) :
    toSingular n (ofSingular n w) = w := by
  have h : ModuleCat.ofHom (X := ((singularFunctor R).obj (TopCat.of X)).X n)
      (Y := ((singularFunctor R).obj (TopCat.of X)).X n)
      ((toSingular n).comp (ofSingular n)) = 𝟙 _ := by
    refine singular_ext fun s r => ?_
    have e : (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex s (R := coefficientModule R) r =
        r.down • chain s := by
      have er : r = r.down • (ULift.up (1 : R)) := by
        apply ULift.down_injective
        change r.down = r.down * 1
        rw [mul_one]
      conv_lhs => rw [er]
      exact map_smul _ _ _
    rw [e, map_smul, map_smul]
    refine congrArg (r.down • ·) ?_
    change toSingular n (ofSingular n (chain s)) = chain s
    rw [ofSingular_chain, toSingular, Chains.generator, Finsupp.linearCombination_single, one_smul]
    refine congrArg chain ?_
    apply ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).injective
    change simplexMap (singularSimplexOf ((simplexMap s).comp (coordsInv n))) = simplexMap s
    rw [simplexMap_singularSimplexOf, ContinuousMap.comp_assoc]
    have inv : (coordsInv n).comp (coords n) = ContinuousMap.id _ :=
      ContinuousMap.ext (coordsInv_coords n)
    rw [inv, ContinuousMap.comp_id]
  exact ConcreteCategory.congr_hom h w

theorem cubical_acyclic_of_homology (n : ℕ) [Subsingleton (Homology ℚ X (n + 1))]
    (z : NChains ℚ X (n + 1)) (hz : boundary ℚ X n z = 0) :
    ∃ w : NChains ℚ X (n + 2), boundary ℚ X (n + 1) w = z := by
  have chains : ∀ z : Chains ℚ X (n + 1), Chains.boundary ℚ n z = 0 →
      ∃ w : Chains ℚ X (n + 2), Chains.boundary ℚ (n + 1) w = z := by
    intro z hz
    have h : (singularComplex ℚ X).cycleClass (n := n + 1) z hz = 0 := Subsingleton.elim _ _
    exact (Submodule.Quotient.mk_eq_zero _).mp h
  have sing : ((singularFunctor ℚ).obj (TopCat.of X)).ExactAt (n + 1) := by
    rw [exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
    intro c hc
    change ((singularFunctor ℚ).obj (TopCat.of X)).d (n + 1) n c = 0 at hc
    obtain ⟨w, hw⟩ := chains (ofSingular (n + 1) c) (by rw [← ofSingular_boundary, hc, map_zero])
    refine ⟨toSingular (n + 2) w, ?_⟩
    change ((singularFunctor ℚ).obj (TopCat.of X)).d (n + 2) (n + 1) (toSingular (n + 2) w) = c
    rw [toSingular_boundary, hw, toSingular_ofSingular]
  have cube : ((cubeFunctor ℚ).obj (TopCat.of X)).ExactAt (n + 1) := by
    rw [exactAt_iff_isZero_homology] at sing ⊢
    exact sing.of_iso (cubeHomologyIso ℚ (TopCat.of X) (n + 1))
  rw [exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp), ShortComplex.moduleCat_exact_iff] at cube
  obtain ⟨w, hw⟩ := cube z ((cubeFunctor_d _ _ _).trans hz)
  exact ⟨w, (cubeFunctor_d _ _ _).symm.trans hw⟩

theorem finite_homotopyGroup_sphere {n k : ℕ} (hn : 0 < n) (hk : n + 1 < k)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    Finite (π_ (n + k) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) x) := by
  obtain ⟨m, hm⟩ : ∃ m, n + k = m + 2 := ⟨n + k - 2, by omega⟩
  rw [hm]
  have := pathConnectedSpace_sphere (show 1 ≤ k by omega)
  have : SimplyConnectedSpace (Sphere k) :=
    SmoothCobordism.Slide.simplyConnectedSpace_sphere (by rw [finrank_euclideanSpace_fin]; omega)
  have homology : ∀ (R : Type) [CommRing R], ∀ j, 0 < j → j ≠ k →
      Subsingleton (Homology R (Sphere k) j) := by
    intro R _ j j0 jk
    obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, j = b + 1 := ⟨j - 1, by omega⟩
    exact subsingleton_homology_sphere R a b jk
  have low : ∀ i, i + 1 < k → Subsingleton (π_ (i + 1) (Sphere k) x) := fun i hi =>
    HomotopySphere.EvenSurgery.subsingleton_homotopyGroup_of_homology k
      (fun j j0 jk => homology ℤ j j0 (by omega)) i hi x
  have : Subsingleton (Homology ℚ (Sphere k) (m + 2)) := homology ℚ (m + 2) (by omega) (by omega)
  have torsion : IsMulTorsion (π_ (m + 2) (Sphere k) x) := fun a =>
    isOfFinOrder_of_cubical_acyclic k low m (by omega)
      (fun z hz => cubical_acyclic_of_homology (m + 1) z hz) a
  have : Group.FG (π_ (m + 2) (Sphere k) x) := fg_homotopyGroup_sphere (by omega) x (m + 1)
  exact CommGroup.finite_of_fg_isMulTorsion _ torsion

end Novikov.Serre
