module

public import Novikov.WallSurgery.Realization.FramingHomotopy
public import Novikov.SmoothCobordism.Slide.Reverse

@[expose] public section

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Normal

open Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel RelativeCobordism)

universe u v

variable {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {k : ℕ}

def flipNormal (k : ℕ) :
    ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ]
      ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) :=
  (ContinuousLinearEquiv.refl ℝ (Fin (k + 1) → ℝ)).prodCongr
    (ContinuousLinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] EuclideanSpace ℝ (Fin 1))

def flipFraming {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) M]
    [IsManifold (cobordismModel (k + 1)) ∞ M] {η : ProjectionBundle M} {t : ℕ}
    (G : StableFraming (cobordismModel (k + 1)) η t) :
    StableFraming (cobordismModel (k + 1)) η t where
  toFun x := ((flipNormal k).prodCongr (ContinuousLinearEquiv.refl ℝ
    ((Fin η.rank → ℝ) × (Fin t → ℝ)))).toContinuousLinearMap.comp (G.toFun x)
  continuous := ((flipNormal k).prodCongr (ContinuousLinearEquiv.refl ℝ
    ((Fin η.rank → ℝ) × (Fin t → ℝ)))).continuous.comp G.continuous
  apply_proj x v w c := congrArg ((flipNormal k).prodCongr (ContinuousLinearEquiv.refl ℝ
    ((Fin η.rank → ℝ) × (Fin t → ℝ)))) (G.apply_proj x v w c)
  bijOn x := ((flipNormal k).prodCongr (ContinuousLinearEquiv.refl ℝ
    ((Fin η.rank → ℝ) × (Fin t → ℝ)))).bijective.bijOn_univ.comp (G.bijOn x)

theorem isBoundaryRestriction_flip
    {M : CompactManifold.{u} (manifoldModel (k + 1))}
    {N : CompactManifold.{u} (cobordismModel (k + 1))} {φ : C(M, X)} {ψ : C(N, X)} {t : ℕ}
    {G : StableFraming (cobordismModel (k + 1)) (ξ.pullback ψ) t} {f : M → N}
    {ν : (x : M) → TangentSpace (cobordismModel (k + 1)) (f x)}
    {F : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) (t + 1)}
    (h : IsBoundaryRestriction G f ν F) :
    IsBoundaryRestriction (flipFraming G) f (fun x => -ν x)
      (F.conj (StableFraming.negate (Fin.last t))) := by
  intro x v w c
  set d := (StableFraming.negate (Fin.last t)).symm c with hd
  have hlast : d (Fin.last t) = -c (Fin.last t) := by
    rw [hd, StableFraming.negate_symm_apply, StableFraming.negate_apply, ite_eq_left rfl]
  have hinit : (fun i : Fin t => d i.castSucc) = fun i => c i.castSucc := funext fun i => by
    rw [hd, StableFraming.negate_symm_apply, StableFraming.negate_apply,
      ite_eq_right (Fin.castSucc_lt_last i).ne]
  have hv : d (Fin.last t) • ν x = c (Fin.last t) • -ν x := by
    rw [hlast, neg_smul, smul_neg]
  have key := h x v w d
  dsimp only at key
  rw [hv, hinit] at key
  dsimp only
  refine (StableFraming.conj_apply _ _ _ _ _ _).trans ?_
  rw [← hd, key]
  refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
  refine Fin.lastCases ?_ (fun j => ?_) i
  · dsimp only
    rw [StableFraming.negate_apply, ite_eq_left rfl, Fin.snoc_last, Fin.snoc_last]
    rfl
  · dsimp only
    rw [StableFraming.negate_apply, ite_eq_right (Fin.castSucc_lt_last j).ne, Fin.snoc_castSucc,
      Fin.snoc_castSucc]
    rfl

def NormalBordism.reverse {P P' : NormalMap.{u} ξ (k + 1)}
    {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism P.manifold P'.manifold B}
    (G : NormalBordism P P' c) : NormalBordism P' P c.reverse where
  map := G.map
  map_lower := G.map_upper
  map_upper := G.map_lower
  map_side b t := by
    have h : ∀ s : unitInterval, G.map (c.side (b, s)) = P.map (c.boundary₀ b) := G.map_side b
    change G.map (c.side (b, unitInterval.symm t)) = P'.map (c.boundary₁ b)
    rw [h, ← G.map_upper, ← c.side_one, h]
  stab := G.stab
  framing := flipFraming G.framing
  inward := G.inward'
  isInwardNormal_inward := G.isInwardNormal_inward'
  restrict_lower := by
    obtain ⟨F, hF, hs⟩ := G.restrict_upper
    refine ⟨F.conj (StableFraming.negate (Fin.last G.stab)), ?_,
      hs.trans (F.stablyHomotopic_conj_negate _)⟩
    have h := isBoundaryRestriction_flip hF
    simp only [neg_neg] at h
    exact h
  inward' := G.inward
  isInwardNormal_inward' := G.isInwardNormal_inward
  restrict_upper := by
    obtain ⟨F, hF, hs⟩ := G.restrict_lower
    exact ⟨F.conj (StableFraming.negate (Fin.last G.stab)), isBoundaryRestriction_flip hF,
      hs.trans (F.stablyHomotopic_conj_negate _)⟩

theorem NormalBordant.symm {P P' : NormalMap.{u} ξ (k + 1)} (h : NormalBordant P P') :
    NormalBordant P' P := by
  obtain ⟨B, c, ⟨G⟩⟩ := h
  exact ⟨B, c.reverse, ⟨G.reverse⟩⟩

end Novikov.WallSurgery.Normal
