module

public import Novikov.WallSurgery.Tori.CobordismReverse
public import Novikov.WallSurgery.Tori.Signature.Marking

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)
open _root_.Novikov.WallSurgery.Normal (ProjectionBundle StableFraming appendStab)

variable {k n : ℕ} {y y' : StructureRep k n}

theorem norm_faceVector (u : HandleSphere k) (σ : ℝ) :
    ‖WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ)
      (fun i => Real.cos (Real.pi * σ / 4) * (u : EuclideanSpace ℝ (Fin k)) i)
      (Real.sin (Real.pi * σ / 4)))‖ = 1 := by
  have hu : ∑ i, (u : EuclideanSpace ℝ (Fin k)) i ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq (u : EuclideanSpace ℝ (Fin k))
    rw [mem_sphere_zero_iff_norm.1 u.2, one_pow] at h
    simpa only [Real.norm_eq_abs, sq_abs] using h.symm
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Real.norm_eq_abs, sq_abs, mul_pow,
    ← Finset.mul_sum, hu, mul_one]
  exact Real.cos_sq_add_sin_sq _

def faceSphere (u : HandleSphere k) (σ : ℝ) : HandleSphere (k + 1) :=
  ⟨WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ)
    (fun i => Real.cos (Real.pi * σ / 4) * (u : EuclideanSpace ℝ (Fin k)) i)
    (Real.sin (Real.pi * σ / 4))), mem_sphere_zero_iff_norm.2 (norm_faceVector u σ)⟩

def faceAnglePoint (a : collarDomain k n ⊤) (τ : unitInterval) :
    HandleSphere (k + 1) × (Fin n → ℝ) × unitInterval :=
  (faceSphere a.1.1 a.1.2.2, a.1.2.1, τ)

def Cobordism.Marking.reverse {c : Cobordism y y'} (m : c.Marking) : c.reverse.Marking where
  lower := m.upper
  upper := m.lower
  isSmoothEmbedding_lower := m.isSmoothEmbedding_upper
  isSmoothEmbedding_upper := m.isSmoothEmbedding_lower
  range_lower := m.range_upper.trans c.data.2.lowerFace_reflect.symm
  range_upper := m.range_lower.trans c.data.2.upperFace_reflect.symm
  map_lower q := ⟨(congrArg (Novikov.WallSurgery.Odd.lastReflection k) (m.map_upper q).1).trans
    (lastReflection_hemisphere _), (m.map_upper q).2⟩
  map_upper q := ⟨(congrArg (Novikov.WallSurgery.Odd.lastReflection k) (m.map_lower q).1).trans
    (lastReflection_reflectedHemisphere _), (m.map_lower q).2⟩

structure FramingIso {M : Type} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace (k + 1 + n)) M] [IsManifold (manifoldModel (k + 1 + n)) ∞ M]
    {X : Type} [TopologicalSpace X] {ξ ξ' : ProjectionBundle X} {f : C(M, X)} {s s' : ℕ}
    (F : StableFraming (manifoldModel (k + 1 + n)) (ξ.pullback f) s)
    (F' : StableFraming (manifoldModel (k + 1 + n)) (ξ'.pullback f) s') where
  extra : ℕ
  middle : StableFraming (manifoldModel (k + 1 + n)) (ξ.pullback f) (s + extra)
  homotopic : (F.stabilize extra).Homotopic middle
  rank_add : ξ.rank + (s + extra) = ξ'.rank + s'
  bundleMap : C(X, ((Fin ξ.amb → ℝ) × (Fin (s + extra) → ℝ)) →L[ℝ]
    ((Fin ξ'.amb → ℝ) × (Fin s' → ℝ)))
  bijOn_bundleMap : ∀ x, BijOn (bundleMap x) {p | ξ.proj x p.1 = p.1} {p | ξ'.proj x p.1 = p.1}
  framing_bundleMap : ∀ q v w u,
    let z := middle.toFun q (v, w, u)
    let p := bundleMap (f q) (w, u)
    let z' := F'.toFun q (v, p.1, p.2)
    z'.1 = z.1 ∧ Fin.append z'.2.1 z'.2.2 = Fin.append z.2.1 z.2.2 ∘ Fin.cast rank_add.symm

structure Cobordism.Marking.IsFaceCollar {c : Cobordism y y'} (m : c.Marking)
    (κ : y'.manifold × unitInterval → c.data.2.manifold) : Prop where
  continuous : Continuous κ
  zero : ∀ q, κ (q, 0) = m.upper q
  injOn : InjOn κ {p | (p.2 : ℝ) < 1}
  isLocalDiffeomorphAt : ∀ q ∉ (manifoldModel (k + n)).boundary y'.manifold, ∀ τ : unitInterval,
    (τ : ℝ) < 1 → IsLocalDiffeomorphAt ((manifoldModel (k + n)).prod (𝓡∂ 1))
      (manifoldModel (k + 1 + n)) ∞ κ (q, τ)
  collar : ∀ (a : collarDomain k n ⊤) (τ : unitInterval)
    (b : collarDomain (k + 1) n (equatorBand k)), (a.1.2.2 : ℝ) ≤ 1 / 4 → (τ : ℝ) ≤ 1 / 2 →
      b.1 = faceAnglePoint a τ →
      κ (y'.collar.toFun a, τ) = c.data.2.collar.toFun b

def Cobordism.Marking.faceNormal {c : Cobordism y y'} (_ : c.Marking)
    (κ : y'.manifold × unitInterval → c.data.2.manifold) (q : y'.manifold) :
    TangentSpace (manifoldModel (k + 1 + n)) (κ (q, 0)) :=
  mfderiv (𝓡∂ 1) (manifoldModel (k + 1 + n)) (fun τ => κ (q, τ)) 0
    (show EuclideanSpace ℝ (Fin 1) from EuclideanSpace.single 0 1)

def faceReflection (n : ℕ) (v : EuclideanSpace ℝ (Fin k)) :
    (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ) :=
  let p : Fin (k + 1) → ℝ := WithLp.ofLp (hemisphere v)
  let r : (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) :=
    ContinuousLinearMap.id ℝ _ -
      (2 : ℝ) • (∑ i, p i • ContinuousLinearMap.proj (R := ℝ) i).smulRight p
  (flipAmbient k n).toContinuousLinearMap.comp
    ((appendStab (k + 1) n).toContinuousLinearMap.comp
      ((r.prodMap (ContinuousLinearMap.id ℝ (Fin n → ℝ))).comp
        (appendStab (k + 1) n).symm.toContinuousLinearMap))

def StructureStandard {O : TopologicalSpace.Opens (HandleSphere (k + 1))} {M : Type}
    [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace (k + 1 + n)) M]
    [IsManifold (manifoldModel (k + 1 + n)) ∞ M] {f : C(M, Target (k + 1) n)}
    (collar : Collar f O) (η : Coefficient (k + 1) n O) {s : ℕ}
    (F : StableFraming (manifoldModel (k + 1 + n)) (η.bundle.pullback f) s) (ε : ℝ) : Prop :=
  ∀ a : collarDomain (k + 1) n O, (a.1.2.2 : ℝ) ≤ 1 / 2 →
      ε * (a.1.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) ≤ Real.sin (Real.pi / 16) →
      ∀ v w u,
    F.toFun (collar.toFun a)
        (mfderiv (collarModel (k + 1) n) (manifoldModel (k + 1 + n)) collar.toFun a v, w, u) =
      (appendStab (k + 1) n (mfderiv (collarModel (k + 1) n)
        𝓘(ℝ, (Fin (k + 1) → ℝ) × (Fin n → ℝ)) collarCoord a v), η.triv (f (collar.toFun a)) w, u)

end Novikov.WallSurgery.Tori
