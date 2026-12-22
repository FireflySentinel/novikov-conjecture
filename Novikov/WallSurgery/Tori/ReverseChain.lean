module

public import Novikov.WallSurgery.Tori.CobordismReverse
public import Novikov.WallSurgery.Tori.Signature.Chain
public import Novikov.WallSurgery.Odd.ReflectMatrix

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.WallSurgery.Even (Cover Orientation IsOrientationChain IsFramingOrientation
  BundleOrientation IsNormalFrame framingAt twistRelations)
open _root_.Novikov.WallSurgery.Odd (TargetReflection)
open _root_.Novikov (det_reflectionEquiv reflectionEquiv)
open _root_.Novikov.WallSurgery.Normal (StableFraming appendStab ProjectionBundle)

variable {k n : ℕ} {y y' : StructureRep k n}

theorem det_flipAmbient : LinearMap.det ((flipAmbient k n).toLinearEquiv :
    (Fin (k + 1 + n) → ℝ) →ₗ[ℝ] Fin (k + 1 + n) → ℝ) = -1 := by
  have h : ((flipAmbient k n).toLinearEquiv :
      (Fin (k + 1 + n) → ℝ) →ₗ[ℝ] Fin (k + 1 + n) → ℝ) =
      (appendStab (k + 1) n).toLinearEquiv.toLinearMap ∘ₗ
        (flipCoord k n).toLinearEquiv.toLinearMap ∘ₗ
          (appendStab (k + 1) n).toLinearEquiv.symm.toLinearMap := rfl
  have h' : ((flipCoord k n).toLinearEquiv.toLinearMap :
      (Fin (k + 1) → ℝ) × (Fin n → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ) × (Fin n → ℝ)) =
      (reflectionEquiv k).toLinearEquiv.toLinearMap.prodMap LinearMap.id := rfl
  rw [h, LinearMap.det_conj, h', LinearMap.det_prodMap, det_reflectionEquiv, LinearMap.det_id,
    mul_one]

theorem exists_reflected_orientation {π : Type} [Group π] {Y : Type} [TopologicalSpace Y]
    {U : _root_.Novikov.WallSurgery.Even.UniversalCover π Y} {A : Set Y} {m : ℕ}
    {T : Chains ℤ U.space (m + 1)} (R : TargetReflection π Y U A m T)
    {ξ : ProjectionBundle Y} (σ : C(Y, Y)) (hσ : ∀ x, σ x = R.target.symm x)
    {M : Type} [TopologicalSpace M] {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [ChartedSpace H M]
    [IsManifold J ∞ M] {φ ψ : C(M, Y)} {s d : ℕ}
    (F : StableFraming J (ξ.pullback φ) s) (L : E ≃L[ℝ] E)
    (hL : LinearMap.det (L.toLinearEquiv : E →ₗ[ℝ] E) < 0) (hψ : ψ = R.reflected φ)
    (F' : StableFraming J ((ξ.pullback σ).pullback ψ) s)
    (hF : ∀ x w, F'.toFun x w = (L.prodCongr (ContinuousLinearEquiv.refl ℝ
      ((Fin ξ.rank → ℝ) × (Fin s → ℝ)))) (F.toFun x w))
    (o : Orientation J 1 U φ) (ho : IsFramingOrientation U F o)
    {e : (Fin (d + 1) → ℝ) ≃L[ℝ] E} {l : Chains ℤ (Cover U φ) (d + 1)}
    (hl : IsOrientationChain J o e l) :
    ∃ (o' : Orientation J 1 U ψ) (l' : Chains ℤ (Cover U ψ) (d + 1)),
      IsFramingOrientation U F' o' ∧ IsOrientationChain J o' e l' ∧
      push ℤ (Cover.base U ψ) (d + 1) l' = -push ℤ (Cover.base U φ) (d + 1) l := by
  subst hψ
  obtain ⟨ε, hε⟩ := ho
  refine ⟨R.orientation φ o, -push ℤ (R.coverMapping φ) (d + 1) l, ?_,
    R.isOrientationChain φ hl, ?_⟩
  swap
  · rw [map_neg, push_comp]
    rfl
  have frame : ∀ (x : U.space) β, IsNormalFrame (ξ.pullback σ) (U.proj x) β →
      IsNormalFrame ξ (U.proj (R.lift.symm x)) β := by
    intro x β hβ
    rw [R.proj_lift_symm, ← hσ]
    exact hβ
  let Frames := {p : U.space × ((Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) //
    IsNormalFrame (ξ.pullback σ) (U.proj p.1) p.2}
  let shift : C(Frames, {p : U.space × ((Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) //
      IsNormalFrame ξ (U.proj p.1) p.2}) :=
    ⟨fun p => ⟨(R.lift.symm p.1.1, p.1.2), frame p.1.1 p.1.2 p.2⟩,
      ((R.lift.symm.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩
  have loc : IsLocallyConstant fun p : Frames => ε.sign (R.lift.symm p.1.1) p.1.2 :=
    ε.isLocallyConstant.comp_continuous shift.continuous
  let ε' : BundleOrientation (1 : π →* ℤˣ) U (ξ.pullback σ) :=
    { sign := fun x β => ε.sign (R.lift.symm x) β
      frame_change := fun x β g hβ => ε.frame_change _ β g (frame x β hβ)
      isLocallyConstant := loc
      equivariant := fun g x β hβ => by
        rw [R.lift_symm_smul]
        exact ε.equivariant g _ β (frame x β hβ) }
  refine ⟨ε', fun x β hβ => ?_⟩
  set x₀ := (R.coverHomeomorph φ).symm x with hx₀
  have hβ₀ : IsNormalFrame ξ (φ x₀.1.1) β := by
    refine ⟨hβ.1, fun v => ?_⟩
    have hv := hβ.2 v
    change ξ.proj (σ (R.target (φ x.1.1))) (β v) = β v at hv
    rw [hσ, R.target.symm_apply_apply] at hv
    exact hv
  have hdet : LinearMap.det (framingAt (ξ := ξ.pullback σ) F' x.1.1 β) =
      LinearMap.det (L.toLinearEquiv : E →ₗ[ℝ] E) *
        LinearMap.det (framingAt F x₀.1.1 β) := by
    have h : framingAt (ξ := ξ.pullback σ) F' x.1.1 β =
        (L.toLinearEquiv : E →ₗ[ℝ] E).prodMap LinearMap.id ∘ₗ framingAt F x₀.1.1 β :=
      LinearMap.ext fun w => hF _ _
    rw [h]
    change LinearMap.det ((L.toLinearEquiv : E →ₗ[ℝ] E).prodMap (LinearMap.id :
      ((Fin ξ.rank → ℝ) × (Fin s → ℝ)) →ₗ[ℝ] (Fin ξ.rank → ℝ) × (Fin s → ℝ)) ∘ₗ
        framingAt F x₀.1.1 β) = _
    rw [LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_id, mul_one]
  change ((-o.sign x₀ : ℤˣ) : ℤ) = (ε.sign (R.lift.symm x.1.2) β : ℤ) *
    (SignType.sign (LinearMap.det (framingAt (ξ := ξ.pullback σ) F' x.1.1 β)) : ℤ)
  rw [Units.val_neg, hε x₀ β hβ₀, hdet, sign_mul, sign_neg hL, SignType.coe_mul,
    SignType.coe_neg_one, neg_one_mul, mul_neg]
  rfl

theorem push_reflected_degree {π : Type} [Group π] {Y : Type} [TopologicalSpace Y]
    {U : _root_.Novikov.WallSurgery.Even.UniversalCover π Y} {A : Set Y} {m : ℕ}
    {T : Chains ℤ U.space (m + 1)} (R : TargetReflection π Y U A m T) (ρ : C(Y, Y))
    (hρ : ∀ x, R.target x = ρ x) {M : Type} [TopologicalSpace M] (f : C(M, Y))
    (a : Chains ℤ M (m + 1))
    (hp : push ℤ f (m + 1) a - push ℤ U.proj (m + 1) T ∈
      LinearMap.range (boundary ℤ (m + 1)) ⊔ supportedIn ℤ A (m + 1)) :
    push ℤ (ρ.comp f) (m + 1) (-a) - push ℤ U.proj (m + 1) T ∈
      LinearMap.range (boundary ℤ (m + 1)) ⊔ supportedIn ℤ A (m + 1) := by
  have hρA : MapsTo ρ A A := fun x hx => hρ x ▸ R.mapsTo hx
  have first : push ℤ ρ (m + 1) (push ℤ f (m + 1) a - push ℤ U.proj (m + 1) T) ∈
      LinearMap.range (boundary ℤ (m + 1)) ⊔ supportedIn ℤ A (m + 1) := by
    obtain ⟨_, ⟨b, rfl⟩, s, hs, e⟩ := Submodule.mem_sup.1 hp
    rw [← e, map_add, push_boundary]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _) (push_supportedIn ℤ ρ hρA _ hs)
  have second : push ℤ ρ (m + 1) (push ℤ U.proj (m + 1) T) + push ℤ U.proj (m + 1) T ∈
      LinearMap.range (boundary ℤ (m + 1)) ⊔ supportedIn ℤ A (m + 1) := by
    have hcomm : ρ.comp U.proj = U.proj.comp (R.lift : C(U.space, U.space)) :=
      ContinuousMap.ext fun x => ((R.proj_lift x).trans (hρ _)).symm
    rw [push_comp, hcomm, ← push_comp, ← map_add]
    obtain ⟨u, hu, t, ht, e⟩ := Submodule.mem_sup.1 R.push_add
    obtain ⟨_, ⟨b, rfl⟩, s, hs, rfl⟩ := Submodule.mem_sup.1 hu
    rw [← e, map_add, map_add, _root_.Novikov.WallSurgery.Odd.push_twistRelations_eq_zero
      (f := U.proj) (fun g x => U.proj_smul g x) (m + 1) ht, add_zero, push_boundary]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _)
      (push_supportedIn ℤ U.proj (fun _ hx => hx) _ hs)
  have split : push ℤ (ρ.comp f) (m + 1) (-a) - push ℤ U.proj (m + 1) T =
      -push ℤ ρ (m + 1) (push ℤ f (m + 1) a - push ℤ U.proj (m + 1) T) -
        (push ℤ ρ (m + 1) (push ℤ U.proj (m + 1) T) + push ℤ U.proj (m + 1) T) := by
    rw [map_neg, ← push_comp, map_sub]
    abel
  rw [split]
  exact sub_mem (neg_mem first) second

theorem Cobordism.exists_reverse_chain_of_reflection (h : 5 ≤ k + n) (he : Even (k + n))
    (c : Cobordism y y')
    (R : TargetReflection (FreeAbelian n) (Target (k + 1) n) (targetCover (k + 1) n)
      (targetBoundary (k + 1) n : Set (Target (k + 1) n)) (k + n)
      (targetChain (k + 1) n (k + n)))
    (hR : ∀ x, R.target x = targetReflection k n x) :
    ∃ (z zd : Chains ℤ c.data.2.manifold (k + n + 1)),
      c.IsFundamentalChain z ∧ c.reverse.IsFundamentalChain zd ∧
        zd + z ∈ LinearMap.range (boundary ℤ (k + n + 1)) ⊔
          supportedIn ℤ c.boundarySet (k + n + 1) := by
  obtain ⟨z, hz⟩ := c.exists_isFundamentalChain h he
  refine ⟨z, -z, hz, ?_, ?_⟩
  swap
  · rw [neg_add_cancel]
    exact zero_mem _
  obtain ⟨o, l, hfo, hl, rfl, hb, hp⟩ := hz
  have hsymm : ∀ x, targetReflection k n x = R.target.symm x := fun x => by
    refine R.target.injective ?_
    rw [R.target.apply_symm_apply, hR, targetReflection_targetReflection]
  have hψ : (targetReflection k n).comp c.data.2.map = R.reflected c.data.2.map :=
    ContinuousMap.ext fun x => (hR _).symm
  obtain ⟨o', l', hf', hl', hz'⟩ := exists_reflected_orientation R (targetReflection k n) hsymm
    c.data.2.framing (flipAmbient k n) (by rw [det_flipAmbient]; norm_num) hψ
    c.data.2.reflectFraming (fun _ _ => rfl) o hfo hl
  have hz'' : -push ℤ (Cover.base (targetCover (k + 1) n) c.data.2.map) (k + n + 1) l =
      push ℤ (Cover.base (targetCover (k + 1) n) ((targetReflection k n).comp c.data.2.map))
        (k + n + 1) l' := hz'.symm
  refine ⟨o', l', hf', hl', hz'', ?_, ?_⟩
  · change boundary ℤ (k + n)
        (-push ℤ (Cover.base (targetCover (k + 1) n) c.data.2.map) (k + n + 1) l) ∈
      supportedIn ℤ c.boundarySet (k + n)
    rw [map_neg]
    exact neg_mem hb
  exact push_reflected_degree R (targetReflection k n) hR c.data.2.map _ hp

end Novikov.WallSurgery.Tori
