module

public import Novikov.WallSurgery.Tori.Signature.ClosureDef
public import Novikov.WallSurgery.Tori.Signature.FoldEquivalence
public import Novikov.WallSurgery.Tori.Signature.NullFillingTheorem
public import Novikov.WallSurgery.Tori.Signature.NullFillingPush
public import Novikov.WallSurgery.Tori.Signature.NullFillingHelpers
public import Novikov.WallSurgery.Tori.Signature.Uniqueness
public import Novikov.HomotopySphere.EvenSurgery.Closing.Collar

@[expose] public section

noncomputable section

open CategoryTheory Set Function Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.AlgebraicGeometry.CycleClass.Geometric Novikov.LefschetzDuality Novikov.CollarPinch
open scoped Manifold ContDiff unitInterval NNReal

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (CompactManifold closedModel cobordismModel RelativeCobordism)
open _root_.Novikov.WallSurgery.Normal (NormalMap NormalBordant NormalBordism)
open _root_.Novikov.WallSurgery.Even (Cover Orientation IsOrientationChain IsFramingOrientation)
open _root_.Novikov.WallSurgery.Odd (pointBoundaries germChain baseSign liftPoint collarFrame
  simplexSign)

variable {k n : ℕ} {y : StructureRep k n} {c : Cobordism y y} {m : c.Marking}

def Cobordism.Closure.Presentation (C : Cobordism.Closure m)
    (w : Chains ℤ C.manifold.space (k + n + 1)) (e : ℕ)
    (N : NormalMap.{0} c.data.1.bundle e) : Prop :=
  ∃ (glue : C(N.manifold, C.manifold.space))
    (o : Orientation (manifoldModel e) (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) N.map)
    (lift : Chains ℤ (Cover (targetCover (k + 1) n) N.map) (k + n + 1))
    (E : (Fin (k + n + 1) → ℝ) ≃L[ℝ] (Fin e → ℝ)),
    (∀ v (i : Fin e) (j : Fin (k + n + 1)), (j : ℕ) = i → E v i = v j) ∧ Surjective glue ∧
    (∀ p p', glue p = glue p' → p = p' ∨ p ∈ (manifoldModel e).boundary N.manifold ∧
      p' ∈ (manifoldModel e).boundary N.manifold) ∧
    (∀ p, C.torus (glue p) = (N.map p).2) ∧
    IsFramingOrientation (targetCover (k + 1) n) N.framing o ∧
    IsOrientationChain (manifoldModel e) o E lift ∧
    boundary ℤ (k + n) (push ℤ (Novikov.WallSurgery.Even.Cover.base (targetCover (k + 1) n) N.map)
      (k + n + 1) lift) ∈ supportedIn ℤ ((manifoldModel e).boundary N.manifold) (k + n) ∧
    w - push ℤ glue (k + n + 1)
        (push ℤ (Novikov.WallSurgery.Even.Cover.base (targetCover (k + 1) n) N.map) (k + n + 1)
          lift) ∈
      LinearMap.range (boundary ℤ (k + n + 1)) ⊔
        supportedIn ℤ (glue '' (manifoldModel e).boundary N.manifold) (k + n + 1) ∧
    ∀ (V' : CompactManifold.{0} (manifoldModel e)) (R : C(V', Target (k + 1) n)),
      (∃ h : ContinuousMap.HomotopyEquiv V' (Target (k + 1) n), ⇑h.toFun = R) →
      ∀ (β : (manifoldModel e).boundary N.manifold ≃ₜ (manifoldModel e).boundary V'),
        (∀ p, R (β p).1 = N.map p.1) →
        ∀ (Q : Type) [TopologicalSpace Q] [CompactSpace Q] [T2Space Q] (q : C(V', Q)),
          Surjective q →
          (∀ a b, q a = q b ↔ a = b ∨ ∃ p p' : (manifoldModel e).boundary N.manifold,
            a = (β p).1 ∧ b = (β p').1 ∧ glue p.1 = glue p'.1) →
          ∃ h : ContinuousMap.HomotopyEquiv Q (SphereModel k × Torus n),
            ∀ a, h.toFun (q a) = foldTarget k n (R a)

theorem Cobordism.Closure.exists_foldData (C : Cobordism.Closure m) :
    ∃ (w : Chains ℤ C.manifold.space (k + n + 1))
      (hw : w ∈ (singularComplex ℤ C.manifold.space).cycles (k + n + 1)),
      integralAbsoluteHomologyEquiv C.manifold.space (k + n + 1) C.manifold.fundamentalClass =
        (singularComplex ℤ C.manifold.space).cycleClass w hw ∧
      ∀ (e : ℕ) (h : k + 1 + n = e), C.Presentation w e (h ▸ c.normalMap) := by
  obtain ⟨z, w, hw, ⟨o, lift, hfo, hlift, hz, hbd, -⟩, hfund, hwz⟩ := C.fundamental
  refine ⟨w, hw, hfund, fun e h => ?_⟩
  subst h
  refine ⟨C.glue, o, lift, dimensionCongr k n, fun v i j hij => ?_, C.surjective, ?_, C.torus_glue,
    hfo, hlift, hz ▸ hbd, hz ▸ hwz, ?_⟩
  · have e : j = Fin.cast (Nat.add_right_comm k 1 n) i := Fin.ext hij
    rw [e]
    rfl
  · intro p p' h
    rcases (C.glue_eq_iff p p').1 h with h | ⟨q, h⟩
    · exact Or.inl h
    have low : m.lower q ∈ (manifoldModel (k + 1 + n)).boundary c.data.2.manifold := by
      have h : m.lower q ∈ lowerFace c.data.2 := m.range_lower ▸ mem_range_self q
      exact h.1
    have up : m.upper q ∈ (manifoldModel (k + 1 + n)).boundary c.data.2.manifold := by
      have h : m.upper q ∈ upperFace c.data.2 := m.range_upper ▸ mem_range_self q
      exact h.1
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inr ⟨low, up⟩, Or.inr ⟨up, low⟩]
  · intro V' R hR β hβ Q _ _ _ q hq hqq
    refine exists_homotopyEquiv_sphereTorus_of_fold m V' R hR β hβ Q q hq fun a b => ?_
    exact (hqq a b).trans (or_congr_right (exists_congr fun p => exists_congr fun p' =>
      and_congr_right' (and_congr_right' (C.glue_eq_iff p.1 p'.1))))

end Novikov.WallSurgery.Tori
