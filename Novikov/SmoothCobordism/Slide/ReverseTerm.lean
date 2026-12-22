module

public import Novikov.SmoothCobordism.Slide.ReverseBasic

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Matrix Novikov.Fibering
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide

open Whitney

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {q s : ℕ} {x : c.total}

theorem Marking.reverse_entry {α β q₀ : ℕ} {f : c.MorseFunction} {ξ : f.GradientLikeField}
    (m : Marking ξ (q₀ + 1) s α β x)
    (oB : Fin β → ManifoldOrientation (EuclideanSpace ℝ (Fin (s + 3))) (HandleSphere (s + 4)))
    (nA : ∀ i, NormalOrientation (EuclideanSpace ℝ (Fin (q₀ + 3))) (manifoldModel (k + 1))
      (m.sphere i)) (w : FundamentalGroup c.total x →* ℤˣ) (δ : Fin α → ℤˣ) (η : Fin β → ℤˣ)
    (hsign : ∀ i j a b (h : m.sphere i b = m.belt j a), (oB j).sign a * (nA i).sign b =
      η j * δ i * w (m.crossing i j b a h) * (m.orient i).sign b * (m.normal j).sign a)
    (σ : MonoidAlgebra ℤ (FundamentalGroup c.total x) ≃+
      MonoidAlgebra ℤ (FundamentalGroup c.total x))
    (hσ : ∀ g n, σ (MonoidAlgebra.single g n) = MonoidAlgebra.single g⁻¹ ((w g : ℤ) * n))
    (j : Fin β) (i : Fin α) :
    ((m.reverse oB nA).entry j i : MonoidAlgebra ℤ (FundamentalGroup c.total x)) =
      (η j * δ i) • σ (m.entry i j) := by
  have : ∀ r, SimplyConnectedSpace (HandleSphere (r + 3)) := simplyConnectedSpace_handleSphere
  let T : MonoidAlgebra ℤ (FundamentalGroup c.total x) ≃+
      MonoidAlgebra ℤ (FundamentalGroup c.total x) :=
    σ.trans (DistribMulAction.toAddEquiv _ (η j * δ i))
  have key : ∀ (b : HandleSphere (q₀ + 1 + 3)) (a : HandleSphere (s + 4))
      (h : m.sphere i b = m.belt j a),
      MonoidAlgebra.single ((m.reverse oB nA).crossing j i a b h.symm)⁻¹
          (intersectionSign (m.reverse oB nA).model (oB j) (nA i) (m.belt j) a b) =
        T (MonoidAlgebra.single (m.crossing i j b a h)⁻¹
          (intersectionSign m.model (m.orient i) (m.normal j) (m.sphere i) b a)) := by
    intro b a h
    have hcross : (m.reverse oB nA).crossing j i a b h.symm = (m.crossing i j b a h)⁻¹ :=
      crossingElement_swap (m.continuous_incl_sphere i) (m.continuous_incl_belt j) (m.arc i)
        (m.arc' j) b a (congrArg m.level.incl h)
    have hD : (crossingDerivative (EuclideanSpace ℝ (Fin (s + 3)))
          (EuclideanSpace ℝ (Fin (q₀ + 3))) (manifoldModel (k + 1)) (m.belt j) (m.sphere i) a b :
            _ →ₗ[ℝ] (Fin (k + 1) → ℝ)) ∘ₗ
              ((m.reverse oB nA).model.symm : (Fin (k + 1) → ℝ) →ₗ[ℝ]
                EuclideanSpace ℝ (Fin (s + 3)) × EuclideanSpace ℝ (Fin (q₀ + 3))) =
        (crossingDerivative (EuclideanSpace ℝ (Fin (q₀ + 1 + 2))) (EuclideanSpace ℝ (Fin (s + 3)))
          (manifoldModel (k + 1)) (m.sphere i) (m.belt j) b a : _ →ₗ[ℝ] (Fin (k + 1) → ℝ)) ∘ₗ
            (m.model.symm : (Fin (k + 1) → ℝ) →ₗ[ℝ]
              EuclideanSpace ℝ (Fin (q₀ + 1 + 2)) × EuclideanSpace ℝ (Fin (s + 3))) :=
      by
        refine LinearMap.ext fun v => ?_
        simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, crossingDerivative]
        exact add_comm _ _
    have hs := congrArg (fun u : ℤˣ => (u : ℤ)) (hsign i j a b h)
    simp only [Units.val_mul] at hs
    have hw2 : (w (m.crossing i j b a h) : ℤ) * (w (m.crossing i j b a h) : ℤ) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    have hn : intersectionSign (m.reverse oB nA).model (oB j) (nA i) (m.belt j) a b =
        ((η j * δ i : ℤˣ) : ℤ) * ((w (m.crossing i j b a h)⁻¹ : ℤ) *
          intersectionSign m.model (m.orient i) (m.normal j) (m.sphere i) b a) := by
      rw [map_inv, Int.units_inv_eq_self, Units.val_mul]
      unfold intersectionSign
      rw [hD, hs]
      ring
    change _ = (η j * δ i) • σ (MonoidAlgebra.single (m.crossing i j b a h)⁻¹ _)
    rw [hcross, inv_inv, hσ, inv_inv, Units.smul_def, MonoidAlgebra.smul_single, smul_eq_mul, hn]
  change _ = T (m.entry i j)
  unfold Marking.entry
  refine (finsum_comp_equiv (Equiv.prodComm _ _)).symm.trans (Eq.trans ?_ (AddEquiv.map_finsum T _).symm)
  refine finsum_congr fun p => ?_
  refine Eq.trans ?_ (AddEquiv.map_finsum T _).symm
  refine finsum_congr_Prop (propext eq_comm) fun h => ?_
  exact key p.1 p.2 h

end Novikov.SmoothCobordism.Slide
