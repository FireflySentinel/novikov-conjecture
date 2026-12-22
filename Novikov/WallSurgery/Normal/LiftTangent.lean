module

public import Novikov.WallSurgery.Normal.LiftGerm

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module Bundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Normal

universe u v

open SmoothCobordism (closedModel cobordismModel CompactManifold RelativeCobordism SurgeryTube
  Surgery HandleSphere openUnitBall handlePoint norm_le_of_mem_openUnitBall
  contMDiffAt_of_comp_isLocalDiffeomorphAt)

section Pieces

variable {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {k q m s j t : ℕ}
  {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {T : SurgeryTube V q m} {S : Surgery T V'}
  {c : RelativeCobordism V V' B}

theorem isTubeImmersion_surgeryTube (T : SurgeryTube V q m) : IsTubeImmersion V T.toFun :=
  T.isSmoothOpenEmbedding.isLocalDiffeomorph

theorem continuous_surgeryNormal (T : SurgeryTube V q m) {Z : Type*} [TopologicalSpace Z]
    {y : Z → HandleSphere q} (hy : Continuous y)
    (h : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) :
    (Continuous fun z => (⟨T.toFun (y z, 0), (tubeNormal T.toFun (y z) h).1⟩ :
      TangentBundle (manifoldModel (k + 1)) V)) ∧
      Continuous fun z => (tubeNormal T.toFun (y z) h).2 := by
  have hTc : Continuous fun p : Unit × TangentBundle (tubeModel q m)
      (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) =>
      tangentMap (tubeModel q m) (manifoldModel (k + 1)) T.toFun p.2 :=
    ((isTubeImmersion_surgeryTube T).contMDiff.continuous_tangentMap (by simp)).comp
      continuous_snd
  exact continuous_tubeNormal (A := Unit) (G := fun _ => T.toFun) hTc (a := fun _ => ())
    continuous_const hy h

theorem continuous_collarNormal (τ : SurgeryTrace T S c) {e0 : V × unitInterval → c.total}
    (he0s : ∀ a : V × unitInterval, (show (cylinder V).carrier from a) ∈ τ.tube.complement →
      ContMDiffAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ e0 a)
    {Z : Type*} [TopologicalSpace Z] {y : Z → HandleSphere q} (hy : Continuous y)
    {t : Z → unitInterval} (ht : ∀ z, (t z : ℝ) < 1) (htc : Continuous t)
    (h : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) {σ : Z → ℝ}
    (hσ : Continuous σ) :
    Continuous fun z => (⟨e0 (T.toFun (y z, 0), t z),
      collarD e0 (T.toFun (y z, 0)) (t z) ((tubeNormal T.toFun (y z) h).1, σ z)⟩ :
        TangentBundle (cobordismModel (k + 1)) c.total) :=
  continuous_collarD τ he0s (x := fun z => T.toFun (y z, 0)) (t := t)
    (fun z => τ.mem_complement _ _ (ht z)) (u := fun z => (tubeNormal T.toFun (y z) h).1)
    (continuous_surgeryNormal T hy h).1 htc hσ

theorem exists_tangentLift {EY HY F : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
    [FiniteDimensional ℝ EY] [TopologicalSpace HY] {I : ModelWithCorners ℝ EY HY} {Y : Type*}
    [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold I ∞ Y] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ρ : Y → F} (hρ : ContMDiff I 𝓘(ℝ, F) ∞ ρ)
    {Z : Type*} [TopologicalSpace Z] {b : Z → Y} (hb : Continuous b) (A : Z → F →L[ℝ] F)
    (hA : Continuous A)
    (M : Z → EY →L[ℝ] F) (hM : ∀ z x, M z x = A z (mfderiv I 𝓘(ℝ, F) ρ (b z) x))
    (hMb : ∀ z, Bijective (M z)) :
    ∃ E : Z → F →L[ℝ] EY, (∀ z, Bijective (E z)) ∧ (∀ z x, M z (E z x) = x) ∧
      ∀ x, Continuous fun z => (⟨b z, E z x⟩ : TangentBundle I Y) := by
  let E : Z → EY ≃L[ℝ] F := fun z =>
    (LinearEquiv.ofBijective (M z).toLinearMap (hMb z)).toContinuousLinearEquiv
  have hME : ∀ z x, M z ((E z).symm x) = x := fun z x => (E z).apply_symm_apply x
  refine ⟨fun z => ((E z).symm : F →L[ℝ] EY), fun z => (E z).symm.bijective, hME, fun x => ?_⟩
  refine (continuous_solve_tangent (J := I) (C := Fin 0 → ℝ) (b := b) hb
    (fun z => (M z).comp (ContinuousLinearMap.fst ℝ _ _)) (fun z => ?_) ?_
    (y := id) continuous_id (w := fun _ => x) continuous_const (fun z => (E z).symm x)
    (fun _ => 0) (fun z => hME z x)).1
  · refine ⟨fun a a' e => Prod.ext ((hMb z).injective e) (Subsingleton.elim _ _), fun w => ?_⟩
    obtain ⟨a, ha⟩ := (hMb z).surjective w
    exact ⟨(a, 0), ha⟩
  · have h₁ : Continuous fun p : {p : Z × TangentBundle I Y × (Fin 0 → ℝ) // p.2.1.proj = b p.1} =>
        tangentMap I 𝓘(ℝ, F) ρ p.1.2.1 :=
      (hρ.continuous_tangentMap (by simp)).comp
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
    have h₂ : Continuous fun p : {p : Z × TangentBundle I Y × (Fin 0 → ℝ) // p.2.1.proj = b p.1} =>
        (show F from (tangentMap I 𝓘(ℝ, F) ρ p.1.2.1).2) :=
      continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).continuous.comp h₁)
    have h₃ : Continuous fun p : {p : Z × TangentBundle I Y × (Fin 0 → ℝ) // p.2.1.proj = b p.1} =>
        A p.1.1 := hA.comp (continuous_fst.comp continuous_subtype_val)
    refine (h₃.clm_apply h₂).congr fun p => ?_
    have hp : p.1.2.1.proj = b p.1.1 := p.2
    refine Eq.trans ?_ (hM p.1.1 _).symm
    have e : ∀ y : Y, y = p.1.2.1.proj → ∀ u : EY,
        (show F from mfderiv I 𝓘(ℝ, F) ρ p.1.2.1.proj u) = mfderiv I 𝓘(ℝ, F) ρ y u :=
      fun y hy u => by
        subst hy
        rfl
    exact congrArg (A p.1.1) (e _ hp.symm _)

end Pieces

end Novikov.WallSurgery.Normal
