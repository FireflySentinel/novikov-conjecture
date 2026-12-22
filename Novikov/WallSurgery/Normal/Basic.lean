module

public import Novikov.SmoothCobordism.Basic
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.CWComplex.Classical.Finite

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Module
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Normal

universe u v

open SmoothCobordism (closedModel cobordismModel CompactManifold BoundaryParametrization
  RelativeCobordism SurgeryTube Surgery AttachingTube HandleAttachment HandleSphere openUnitBall
  handleCollar)

structure ProjectionBundle (X : Type*) [TopologicalSpace X] where
  amb : ℕ
  rank : ℕ
  proj : C(X, (Fin amb → ℝ) →L[ℝ] (Fin amb → ℝ))
  idem : ∀ x, (proj x).comp (proj x) = proj x
  finrank_range : ∀ x, finrank ℝ (LinearMap.range (proj x).toLinearMap) = rank

def ProjectionBundle.pullback {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (η : ProjectionBundle X) (f : C(Y, X)) : ProjectionBundle Y where
  amb := η.amb
  rank := η.rank
  proj := η.proj.comp f
  idem y := η.idem (f y)
  finrank_range y := η.finrank_range (f y)

def appendStab (s j : ℕ) : ((Fin s → ℝ) × (Fin j → ℝ)) ≃L[ℝ] (Fin (s + j) → ℝ) :=
  ((LinearEquiv.sumArrowLequivProdArrow (Fin s) (Fin j) ℝ ℝ).symm.trans
    (LinearEquiv.funCongrLeft ℝ ℝ finSumFinEquiv.symm)).toContinuousLinearEquiv

def splitStab (A B : Type*) [AddCommGroup A] [Module ℝ A] [TopologicalSpace A] [AddCommGroup B]
    [Module ℝ B] [TopologicalSpace B] (s j : ℕ) :
    (A × B × (Fin (s + j) → ℝ)) ≃L[ℝ] ((A × B × (Fin s → ℝ)) × (Fin j → ℝ)) :=
  (((ContinuousLinearEquiv.refl ℝ A).prodCongr
    ((ContinuousLinearEquiv.refl ℝ B).prodCongr (appendStab s j).symm)).trans
      ((ContinuousLinearEquiv.refl ℝ A).prodCongr
        (ContinuousLinearEquiv.prodAssoc ℝ B (Fin s → ℝ) (Fin j → ℝ)).symm)).trans
    (ContinuousLinearEquiv.prodAssoc ℝ A (B × (Fin s → ℝ)) (Fin j → ℝ)).symm

section Framing

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

structure StableFraming (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (η : ProjectionBundle M) (s : ℕ) where
  toFun : (x : M) → (TangentSpace I x × (Fin η.amb → ℝ) × (Fin s → ℝ)) →L[ℝ]
    E × (Fin η.rank → ℝ) × (Fin s → ℝ)
  continuous : Continuous fun p : TangentBundle I M × (Fin η.amb → ℝ) × (Fin s → ℝ) =>
    toFun p.1.proj (p.1.2, p.2)
  apply_proj : ∀ x v w u, toFun x (v, η.proj x w, u) = toFun x (v, w, u)
  bijOn : ∀ x, BijOn (toFun x) {p | η.proj x p.2.1 = p.2.1} univ

namespace StableFraming

variable {η : ProjectionBundle M} {s t : ℕ} [FiniteDimensional ℝ E]

def stabilizeAt (F : StableFraming I η s) (j : ℕ) (x : M) :
    (TangentSpace I x × (Fin η.amb → ℝ) × (Fin (s + j) → ℝ)) →L[ℝ]
      E × (Fin η.rank → ℝ) × (Fin (s + j) → ℝ) :=
  ((splitStab E (Fin η.rank → ℝ) s j).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.prodMap (F.toFun x) (ContinuousLinearMap.id ℝ (Fin j → ℝ)))).comp
    (splitStab (TangentSpace I x) (Fin η.amb → ℝ) s j).toContinuousLinearMap

def stabilize (F : StableFraming I η s) (j : ℕ) : StableFraming I η (s + j) where
  toFun x := F.stabilizeAt j x
  continuous := by
    have h₁ : Continuous fun p : TangentBundle I M × (Fin η.amb → ℝ) × (Fin (s + j) → ℝ) =>
        (p.1, p.2.1, ((appendStab s j).symm p.2.2).1) := by fun_prop
    have h₂ : Continuous fun p : TangentBundle I M × (Fin η.amb → ℝ) × (Fin (s + j) → ℝ) =>
        ((appendStab s j).symm p.2.2).2 := by fun_prop
    exact (splitStab E (Fin η.rank → ℝ) s j).symm.continuous.comp
      ((F.continuous.comp h₁).prodMk h₂)
  apply_proj x v w u := by
    change (splitStab E (Fin η.rank → ℝ) s j).symm
        (F.toFun x (v, η.proj x w, ((appendStab s j).symm u).1), ((appendStab s j).symm u).2) =
      (splitStab E (Fin η.rank → ℝ) s j).symm
        (F.toFun x (v, w, ((appendStab s j).symm u).1), ((appendStab s j).symm u).2)
    rw [F.apply_proj]
  bijOn x := by
    set a := splitStab (TangentSpace I x) (Fin η.amb → ℝ) s j with ha
    set b := splitStab E (Fin η.rank → ℝ) s j with hb
    have hfix : ∀ p, (a p).1.2.1 = p.2.1 := fun _ => rfl
    have happ : ∀ p, F.stabilizeAt j x p = b.symm (F.toFun x (a p).1, (a p).2) := fun _ => rfl
    refine ⟨fun _ _ => mem_univ _, fun p hp q hq h => ?_, fun y _ => ?_⟩
    · change F.stabilizeAt j x p = F.stabilizeAt j x q at h
      rw [happ, happ] at h
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (b.symm.injective h)
      exact a.injective (Prod.ext ((F.bijOn x).injOn (by simpa only [mem_ofPred_eq, hfix] using hp)
        (by simpa only [mem_ofPred_eq, hfix] using hq) h₁) h₂)
    · obtain ⟨p, hp, hpy⟩ := (F.bijOn x).surjOn (mem_univ (b y).1)
      refine ⟨a.symm (p, (b y).2), ?_, ?_⟩
      · change η.proj x (a.symm (p, (b y).2)).2.1 = (a.symm (p, (b y).2)).2.1
        rw [← hfix, a.apply_symm_apply]
        exact hp
      · rw [happ, a.apply_symm_apply]
        change b.symm (F.toFun x p, (b y).2) = y
        rw [hpy, Prod.mk.eta, b.symm_apply_apply]

def Homotopic (F G : StableFraming I η s) : Prop :=
  ∃ Φ : unitInterval → StableFraming I η s, Φ 0 = F ∧ Φ 1 = G ∧
    Continuous fun p : unitInterval × TangentBundle I M × (Fin η.amb → ℝ) × (Fin s → ℝ) =>
      (Φ p.1).toFun p.2.1.proj (p.2.1.2, p.2.2)

def StablyHomotopic (F : StableFraming I η s) (G : StableFraming I η t) : Prop :=
  ∃ (j k : ℕ) (h : s + j = t + k), Homotopic (h ▸ F.stabilize j) (G.stabilize k)

end StableFraming

end Framing

section Boundary

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']

structure IsInwardNormal (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J ∞ N] (f : M → N) (ν : (x : M) → TangentSpace J (f x)) : Prop where
  continuous : Continuous fun x => (⟨f x, ν x⟩ : TangentBundle J N)
  mem_cone : ∀ x, (show E' from ν x) ∈
    posTangentConeAt (range J) (extChartAt J (f x) (f x))
  notMem_range : ∀ x, ν x ∉ range (mfderiv I J f x)

end Boundary

structure NormalMap {X : Type v} [TopologicalSpace X] (ξ : ProjectionBundle X) (n : ℕ) where
  manifold : CompactManifold.{u} (manifoldModel n)
  map : C(manifold, X)
  stab : ℕ
  framing : StableFraming (manifoldModel n) (ξ.pullback map) stab

def IsBoundaryRestriction {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {k t : ℕ}
    {M : CompactManifold.{u} (manifoldModel (k + 1))}
    {N : CompactManifold.{u} (cobordismModel (k + 1))} {φ : C(M, X)} {ψ : C(N, X)}
    (G : StableFraming (cobordismModel (k + 1)) (ξ.pullback ψ) t) (f : M → N)
    (ν : (x : M) → TangentSpace (cobordismModel (k + 1)) (f x))
    (F : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) (t + 1)) : Prop :=
  ∀ x (v : TangentSpace (manifoldModel (k + 1)) x) (w : Fin ξ.amb → ℝ) (c : Fin (t + 1) → ℝ),
    let y := G.toFun (f x) (mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) f x v +
      c (Fin.last t) • ν x, w, fun i => c i.castSucc)
    F.toFun x (v, w, c) = (y.1.1, y.2.1, Fin.snoc (α := fun _ => ℝ) y.2.2 (y.1.2 0))

structure NormalBordism {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {k : ℕ}
    (P P' : NormalMap.{u} ξ (k + 1)) {B : CompactManifold.{u} (closedModel k)}
    (c : RelativeCobordism P.manifold P'.manifold B) where
  map : C(c.total, X)
  map_lower : ∀ x, map (c.lower x) = P.map x
  map_upper : ∀ x, map (c.upper x) = P'.map x
  map_side : ∀ b t, map (c.side (b, t)) = P.map (c.boundary₀ b)
  stab : ℕ
  framing : StableFraming (cobordismModel (k + 1)) (ξ.pullback map) stab
  inward : (x : P.manifold) → TangentSpace (cobordismModel (k + 1)) (c.lower x)
  isInwardNormal_inward :
    IsInwardNormal (manifoldModel (k + 1)) (cobordismModel (k + 1)) c.lower inward
  restrict_lower : ∃ F : StableFraming (manifoldModel (k + 1)) (ξ.pullback P.map) (stab + 1),
    IsBoundaryRestriction framing c.lower inward F ∧ P.framing.StablyHomotopic F
  inward' : (x : P'.manifold) → TangentSpace (cobordismModel (k + 1)) (c.upper x)
  isInwardNormal_inward' :
    IsInwardNormal (manifoldModel (k + 1)) (cobordismModel (k + 1)) c.upper inward'
  restrict_upper : ∃ F : StableFraming (manifoldModel (k + 1)) (ξ.pullback P'.map) (stab + 1),
    IsBoundaryRestriction framing c.upper (fun x => -inward' x) F ∧ P'.framing.StablyHomotopic F

def NormalBordant {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {k : ℕ}
    (P P' : NormalMap.{u} ξ (k + 1)) : Prop :=
  ∃ (B : CompactManifold.{u} (closedModel k)) (c : RelativeCobordism P.manifold P'.manifold B),
    Nonempty (NormalBordism P P' c)

def cylinder {n : ℕ} (V : CompactManifold.{u} (manifoldModel n)) :
    CompactManifold.{u} (cobordismModel n) where
  carrier := V × unitInterval

def collarTime (r : ℝ) (hr : 0 ≤ r) : unitInterval :=
  ⟨1 - r / (2 * (1 + r)), by
    have h : (0 : ℝ) < 2 * (1 + r) := by linarith
    refine ⟨sub_nonneg.2 ((div_le_one h).2 (by linarith)), sub_le_self _ (div_nonneg hr h.le)⟩⟩

structure SurgeryTrace {k q m : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
    {B : CompactManifold.{u} (closedModel k)} (T : SurgeryTube V q m) (s : Surgery T V')
    (c : RelativeCobordism V V' B) where
  tube : AttachingTube (cylinder V) q (m + 1)
  tube_apply : ∀ a (z : ManifoldHalfSpace (m + 1 + 1)), tube.toFun (a, z) =
    (T.toFun (a, WithLp.toLp 2 (Fin.tail z.1)), collarTime (z.1 0) (z.2 0 rfl))
  handle : HandleAttachment tube c.total
  lower_eq : ∀ x (h : ((x, 0) : V × unitInterval) ∈ tube.complement),
    c.lower x = handle.old ⟨(x, 0), h⟩
  upper_old : ∀ (a : T.complement) (h : ((a.1, 1) : V × unitInterval) ∈ tube.complement),
    c.upper (s.old a) = handle.old ⟨(a.1, 1), h⟩
  upper_new : ∀ x y, c.upper (s.new (x, y)) =
    handle.rim (x, ⟨(y, 0), show (0 : ℝ) < 1 / 2 by norm_num⟩)
  side_eq : ∀ b t (h : ((c.boundary₀ b, t) : V × unitInterval) ∈ tube.complement),
    c.side (b, t) = handle.old ⟨(c.boundary₀ b, t), h⟩

namespace SurgeryTrace

variable {k q m : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {T : SurgeryTube V q m} {s : Surgery T V'}
  {c : RelativeCobordism V V' B}

theorem mem_complement (τ : SurgeryTrace T s c) (x : V) (t : unitInterval) (ht : (t : ℝ) < 1) :
    ((x, t) : V × unitInterval) ∈ τ.tube.complement := by
  rintro ⟨a, ha⟩
  change τ.tube.toFun (a, SmoothCobordism.halfSpaceOrigin (m + 1 + 1)) = ((x, t) : V × unitInterval)
    at ha
  rw [τ.tube_apply] at ha
  have h := congrArg (fun z : V × unitInterval => (z.2 : ℝ)) ha
  have h₁ : ((collarTime (0 : ℝ) le_rfl : unitInterval) : ℝ) = 1 := by simp [collarTime]
  change ((collarTime (0 : ℝ) le_rfl : unitInterval) : ℝ) = t at h
  exact ht.ne (h.symm.trans h₁)

def coreDisc (τ : SurgeryTrace T s c)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) : c.total :=
  if h : ‖x.1‖ ≤ 1 / 2 then
    τ.handle.disc (⟨x.1, mem_ball_zero_iff.2 (h.trans_lt (by norm_num))⟩,
      ⟨0, mem_ball_self one_pos⟩)
  else
    let z : HandleSphere q := ⟨‖x.1‖⁻¹ • x.1, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (by linarith [not_le.1 h])]⟩
    let t : unitInterval := ⟨5 / 6 * (2 - 2 * ‖x.1‖), by
      have h₁ : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
      have h₂ := not_le.1 h
      constructor <;> linarith⟩
    τ.handle.old ⟨(T.toFun (z, 0), t), τ.mem_complement _ _ (by
      change 5 / 6 * (2 - 2 * ‖x.1‖) < 1
      linarith [not_le.1 h])⟩

end SurgeryTrace

def sphereToBall {q : ℕ} (z : HandleSphere q) : closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 :=
  ⟨z.1, sphere_subset_closedBall z.2⟩

structure SphereDatum {M : Type u} {X : Type v} [TopologicalSpace M] [TopologicalSpace X]
    (φ : C(M, X)) (q : ℕ) where
  sphere : C(HandleSphere q, M)
  disc : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, X)
  disc_sphere : ∀ z, disc (sphereToBall z) = φ (sphere z)

namespace SphereDatum

variable {M : Type u} {X : Type v} [TopologicalSpace M] [TopologicalSpace X] {φ : C(M, X)} {q : ℕ}

def Homotopic (α β : SphereDatum φ q) : Prop :=
  ∃ (S : C(unitInterval × HandleSphere q, M))
    (D : C(unitInterval × closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, X)),
    (∀ z, S (0, z) = α.sphere z) ∧ (∀ z, S (1, z) = β.sphere z) ∧
      (∀ x, D (0, x) = α.disc x) ∧ (∀ x, D (1, x) = β.disc x) ∧
      ∀ t z, D (t, sphereToBall z) = φ (S (t, z))

def IsTrivial (α : SphereDatum φ q) : Prop :=
  ∃ h : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, M),
    (∀ z, h (sphereToBall z) = α.sphere z) ∧
      (φ.comp h).HomotopicRel α.disc (range sphereToBall)

end SphereDatum

def IsConnectedMap {M : Type u} {X : Type v} [TopologicalSpace M] [TopologicalSpace X] (k : ℕ)
    (φ : C(M, X)) : Prop :=
  ∀ q ≤ k, ∀ α : SphereDatum φ q, α.IsTrivial

abbrev tubeModel (q m : ℕ) :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1)))
      (ModelProd (EuclideanSpace ℝ (Fin (q - 1))) (EuclideanSpace ℝ (Fin (m + 1)))) :=
  (𝓡 (q - 1)).prod (𝓡 (m + 1))

section Immersion

variable {n q m : ℕ} {V : CompactManifold.{u} (manifoldModel n)}

def IsTubeImmersion (V : CompactManifold.{u} (manifoldModel n))
    (f : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → V) : Prop :=
  IsLocalDiffeomorph (tubeModel q m) (manifoldModel n) ∞ f

def RegularHomotopic (f g : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → V) : Prop :=
  ∃ Φ : unitInterval → HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → V,
    Φ 0 = f ∧ Φ 1 = g ∧ (∀ t, IsTubeImmersion V (Φ t)) ∧
      Continuous fun p : unitInterval ×
          TangentBundle (tubeModel q m) (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) =>
        tangentMap (tubeModel q m) (manifoldModel n) (Φ p.1) p.2

end Immersion

section Compatible

variable {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {n q m s : ℕ}
  {V : CompactManifold.{u} (manifoldModel n)} {φ : C(V, X)}

def FramingExtends (F : StableFraming (manifoldModel n) (ξ.pullback φ) s)
    (f : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → V)
    (g : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, X)) : Prop :=
  ∃ (j : ℕ) (Φ : closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 →
      (((EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) × (Fin ξ.amb → ℝ) ×
        (Fin (s + j) → ℝ)) →L[ℝ]
          (Fin n → ℝ) × (Fin ξ.rank → ℝ) × (Fin (s + 1 + j) → ℝ))),
    Continuous Φ ∧ (∀ x h w c, Φ x (h, ξ.proj (g x) w, c) = Φ x (h, w, c)) ∧
      (∀ x, BijOn (Φ x) {p | ξ.proj (g x) p.2.1 = p.2.1} univ) ∧
      ∀ (z : HandleSphere q) (v : EuclideanSpace ℝ (Fin (q - 1))) (r : ℝ)
        (e : EuclideanSpace ℝ (Fin (m + 1))) (w : Fin ξ.amb → ℝ) (c : Fin (s + j) → ℝ),
        let y := F.toFun (f (z, 0))
          (mfderiv (tubeModel q m) (manifoldModel n) f (z, 0) (v, e), w,
            fun i => c (Fin.castAdd j i))
        Φ (sphereToBall z)
            (((show EuclideanSpace ℝ (Fin q) from
                mfderiv (𝓡 (q - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin q))
                  ((↑) : HandleSphere q → EuclideanSpace ℝ (Fin q)) z v) + r • z.1, e), w, c) =
          (y.1, y.2.1, appendStab (s + 1) j
            (Fin.snoc (α := fun _ => ℝ) y.2.2 r, fun i => c (Fin.natAdd s i)))

def InImmersionClass (F : StableFraming (manifoldModel n) (ξ.pullback φ) s)
    (α : SphereDatum φ q) (f : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → V) : Prop :=
  IsTubeImmersion V f ∧ ∃ β : SphereDatum φ q, α.Homotopic β ∧ (∀ z, β.sphere z = f (z, 0)) ∧
    FramingExtends F f β.disc

end Compatible

section Surgery

variable {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {k q m : ℕ}

def CanSurger (P : NormalMap.{u} ξ (k + 1)) (α : SphereDatum P.map q)
    (T : SurgeryTube P.manifold q m) : Prop :=
  ∃ (P' : NormalMap.{u} ξ (k + 1)) (B : CompactManifold.{u} (closedModel k))
    (s : Surgery T P'.manifold) (c : RelativeCobordism P.manifold P'.manifold B)
    (τ : SurgeryTrace T s c) (G : NormalBordism P P' c) (β : SphereDatum P.map q),
    α.Homotopic β ∧ (∀ z, β.sphere z = T.toFun (z, 0)) ∧ ∀ x, β.disc x = G.map (τ.coreDisc x)

end Surgery

end Novikov.WallSurgery.Normal
