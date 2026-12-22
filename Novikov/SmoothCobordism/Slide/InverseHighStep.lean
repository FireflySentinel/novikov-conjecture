module

public import Novikov.SmoothCobordism.Slide.InverseHighBoundary
public import Novikov.SmoothCobordism.Slide.InverseHighHomotopy
public import Novikov.SmoothCobordism.Slide.InverseHighCoreStep

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Matrix
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide.Inverse

open Whitney HandleHomology RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Novikov.Fibering

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}

theorem boundaryMap_core {q s α β : ℕ} {x : c.total} {f : c.MorseFunction}
    {ξ : f.GradientLikeField} (m : Marking ξ q s α β x) {g : c.MorseFunction}
    (η : g.GradientLikeField) (hgc : g.criticalPoints = f.criticalPoints)
    (hηξ : η.toFun = ξ.toFun)
    (hcritv : ∀ y ∈ g.criticalPoints, (y ∈ range m.low ∧ g y = 1 / 4) ∨
      (y ∈ range m.high ∧ g y = 3 / 4) ∨
      ∃ l, q + 4 ≤ l ∧ l ≤ k + 2 ∧ y ∈ η.criticalOfIndex l ∧ g y = 1 - 1 / ((l : ℝ) + 8))
    {E π : Type u} [TopologicalSpace E] [Group π] [MulAction π E] [ContinuousConstSMul π E]
    (p : C(E, c.total)) (hp : IsQuotientCoveringMap p π) (hπ : ∀ (a : π) y, p (a • y) = p y)
    (Φ : C(ℝ × E, E)) (hΦp : ∀ t e, p (Φ (t, e)) = flow η t (p e)) (hΦ0 : ∀ e, Φ (0, e) = e)
    (i : Fin α) {ε : ℝ} (hε : ε < 1 / 32) {χ : Model k (q + 3) → c.total}
    (hM : IsModel η χ (3 / 4) ε) (hχ0 : χ 0 = m.high i)
    (hχopen : ∀ N ⊆ modelBall k (q + 3) ε, IsOpen N → IsOpen (χ '' N))
    (hχinj : InjOn χ (modelBall k (q + 3) ε)) {A S : Set c.total}
    (hAU : A ⊆ {y | g y < 3 / 4 - ε}) (hUY : {y : c.total | g y < 3 / 4 - ε} ⊆ g ⁻¹' Iic 1)
    (hSY : S ⊆ g ⁻¹' Iic 1)
    (w : Relative.Homology ℤ (sublevelPair p {y | g y < 3 / 4 - ε} S) (q + 3))
    {r : ℝ} (hr0 : 0 < r) (hr2 : r ^ 2 = 3 * ε / 2) (v : ℤˣ)
    (bd : C(HandleSphere (q + 3), p ⁻¹' {y | g y < 3 / 4 - ε}))
    (hbd : ∀ θ, p (bd θ).1 = χ (r • (θ : EuclideanSpace ℝ (Fin (q + 3))), 0))
    (core : C(HandleHomology.ball (q + 3) ε, p ⁻¹' (g ⁻¹' Iic 1)))
    (sph : C(HandleSphere (q + 3), HandleHomology.ball (q + 3) ε))
    (hcb : ∀ θ, (core (sph θ)).1 = (bd θ).1)
    (zc : Chains ℤ (HandleSphere (q + 3)) (q + 2))
    (y : Chains ℤ (HandleHomology.ball (q + 3) ε) (q + 3))
    (hyz : boundary ℤ (q + 2) y = push ℤ sph (q + 2) zc)
    (hcore : MapsTo core (annulus (q + 3) ε)
      (sublevelPair p {y | g y < 3 / 4 - ε} (g ⁻¹' Iic 1)))
    (hy : (supportedComplex ℤ (annulus (q + 3) ε)).projection.f (q + 3) y ∈
      (Relative.complex ℤ (annulus (q + 3) ε)).cycles (q + 3))
    (hv : (tripleIn p (A := {y | g y < 3 / 4 - ε}) hSY).homologyMap (q + 3) w =
      (v : ℤ) • (Relative.inducedMap ℤ (annulus (q + 3) ε)
        (sublevelPair p {y | g y < 3 / 4 - ε} (g ⁻¹' Iic 1)) core hcore).homologyMap (q + 3)
          ((Relative.complex ℤ (annulus (q + 3) ε)).cycleClass _ hy))
    (z : Relative.Homology ℤ (∅ : Set (HandleSphere (q + 3))) (q + 2))
    (hzc : (supportedComplex ℤ (∅ : Set (HandleSphere (q + 3)))).projection.f (q + 2) zc ∈
      (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycles (q + 2))
    (hzcl : (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycleClass _ hzc = z)
    (hz : ∀ w, ∃ n : ℤ, w = n • z) (hzu : IsUnit (chartCoordinates q m.spherePoint z))
    (T₁ : ℝ) (Sl : C(HandleSphere (q + 3), E))
    (hSl : ∀ a, p (Sl a) = m.level.incl (m.sphere i a))
    (hT₁ : ∀ a, g (flow η (-T₁) (m.level.incl (m.sphere i a))) < 1 / 2)
    (F : C(HandleSphere (q + 3), p ⁻¹' {y | g y < 3 / 4 - ε}))
    (hF : ∀ a, (F a).1 = Φ (-T₁, Sl a))
    (hFA : MapsTo F (∅ : Set (HandleSphere (q + 3)))
      (sublevelPair p A {y | g y < 3 / 4 - ε})) :
    ∃ (a : π) (n : ℤˣ), boundaryMap p hAU hUY hSY q w =
      (n : ℤ) • translateHom p hπ A {y | g y < 3 / 4 - ε} (q + 2) a
        ((Relative.inducedMap ℤ _ _ F hFA).homologyMap (q + 2) z) := by
  have hbdA : MapsTo bd (∅ : Set (HandleSphere (q + 3)))
      (sublevelPair p A {y | g y < 3 / 4 - ε}) := mapsTo_empty _ _
  obtain ⟨a, n, hn⟩ := core_boundary_eq m η hηξ hgc hcritv p hp hπ Φ hΦp hΦ0 i hε hM hχ0
    hχopen hχinj hr0 hr2 bd hbd T₁ Sl hSl hT₁ F hF z hz hzu A hbdA hFA
  have hcomm : (stepMap p hUY).comp bd = core.comp sph :=
    ContinuousMap.ext fun θ => Subtype.ext (hcb θ).symm
  obtain ⟨x', hx'⟩ : ∃ x' : (Relative.complex ℤ (sublevelPair p A {y | g y < 3 / 4 - ε})).M (q + 2),
      x' = (supportedComplex ℤ (sublevelPair p A {y | g y < 3 / 4 - ε})).projection.f (q + 2)
        (push ℤ bd (q + 2) zc) := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y' : (Relative.complex ℤ (sublevelPair p A (g ⁻¹' Iic 1))).M (q + 2 + 1),
      y' = (supportedComplex ℤ (sublevelPair p A (g ⁻¹' Iic 1))).projection.f (q + 2 + 1)
        (push ℤ core (q + 2 + 1) y) := ⟨_, rfl⟩
  have hfd : (tripleIn p (A := A) hUY).f (q + 2) x' =
      (Relative.complex ℤ (sublevelPair p A (g ⁻¹' Iic 1))).d (q + 2) y' := by
    rw [hx', hy']
    change (supportedComplex ℤ (sublevelPair p A (g ⁻¹' Iic 1))).projection.f (q + 2)
        (push ℤ (stepMap p hUY) (q + 2) (push ℤ bd (q + 2) zc)) =
      (supportedComplex ℤ (sublevelPair p A (g ⁻¹' Iic 1))).projection.f (q + 2)
        (boundary ℤ (q + 2) (push ℤ core (q + 2 + 1) y))
    rw [← push_boundary, hyz, push_comp, push_comp, hcomm]
  have hδ := connecting_of_chains (shortExact_triple p hAU hUY) (q + 2) x' y' hfd
    (Relative.inducedMap ℤ (annulus (q + 3) ε) (sublevelPair p {y | g y < 3 / 4 - ε} (g ⁻¹' Iic 1))
      core hcore)
    (Relative.inducedMap ℤ (∅ : Set (HandleSphere (q + 3)))
      (sublevelPair p A {y | g y < 3 / 4 - ε}) bd hbdA)
    ((supportedComplex ℤ (annulus (q + 3) ε)).projection.f (q + 3) y) hy
    ((supportedComplex ℤ (∅ : Set (HandleSphere (q + 3)))).projection.f (q + 2) zc) hzc
    (by
      rw [hy']
      exact congrArg ((supportedComplex ℤ (sublevelPair p {y | g y < 3 / 4 - ε}
        (g ⁻¹' Iic 1))).projection.f (q + 3)) (push_id ℤ (q + 3) _).symm)
    (by
      rw [hx']
      rfl)
  have hres : boundaryMap p hAU hUY hSY q w =
      (v : ℤ) • (Relative.inducedMap ℤ (∅ : Set (HandleSphere (q + 3)))
        (sublevelPair p A {y | g y < 3 / 4 - ε}) bd hbdA).homologyMap (q + 2) z := by
    change (shortExact_triple p hAU hUY).connecting (q + 2)
      ((tripleIn p (A := {y | g y < 3 / 4 - ε}) hSY).homologyMap (q + 3) w) = _
    refine (congrArg ((shortExact_triple p hAU hUY).connecting (q + 2)) hv).trans ?_
    refine (LinearMap.map_smul _ (v : ℤ) _).trans ?_
    rw [← hzcl]
    exact congrArg ((v : ℤ) • ·) hδ
  refine ⟨a, v * n, ?_⟩
  rw [hres, hn, smul_smul, Units.val_mul]

end Novikov.SmoothCobordism.Slide.Inverse
