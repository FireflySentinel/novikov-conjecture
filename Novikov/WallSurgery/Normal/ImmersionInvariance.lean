module

public import Novikov.WallSurgery.Normal.Germ
public import Novikov.WallSurgery.Normal.Extend

@[expose] public section

noncomputable section

open Set Function Metric Topology Module
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Normal

universe u v

open SmoothCobordism (CompactManifold HandleSphere)

variable {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {k q m : ℕ}

theorem InImmersionClass.of_regularHomotopic {P : NormalMap.{u} ξ (k + 1)}
    {α : SphereDatum P.map q} {f g : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → P.manifold}
    (hf : InImmersionClass P.framing α f) (hfg : RegularHomotopic f g) :
    InImmersionClass P.framing α g := by
  obtain ⟨Φ, h0, h1, hΦ, hc⟩ := hfg
  obtain ⟨-, β, hαβ, hsph, j, D₀, hD₀, hb⟩ := (inImmersionClass_iff_germ _ α f).1 hf
  have hg : IsTubeImmersion P.manifold g := h1 ▸ hΦ 1
  refine (inImmersionClass_iff_germ _ α g).2 ⟨hg, ?_⟩
  rcases isEmpty_or_nonempty (HandleSphere q) with hq | ⟨⟨s₀⟩⟩
  · obtain ⟨S, D, hS₀, -, hD0, hD1, hcomp⟩ := hαβ
    refine ⟨⟨⟨fun z => g (z, 0), continuous_of_const fun z => (hq.false z).elim⟩, β.disc,
      fun z => (hq.false z).elim⟩, ⟨S, D, hS₀, fun z => (hq.false z).elim, hD0, hD1, hcomp⟩,
      fun _ => rfl, j, D₀, hD₀, fun z => (hq.false z).elim⟩
  have hG : ∀ z : HandleSphere q, Continuous fun p : unitInterval × HandleSphere q =>
      Φ p.1 (p.2, 0) := fun _ =>
    (continuous_tubeGerm (P.framing.stabilize j) hc continuous_fst continuous_snd).1
  let S : C(unitInterval × HandleSphere q, P.manifold) := ⟨fun p => Φ p.1 (p.2, 0), hG s₀⟩
  have hS : ∀ z, S (0, z) = β.sphere z := fun z => by
    change Φ 0 (z, 0) = β.sphere z
    rw [h0, hsph]
  let H : C(unitInterval × HandleSphere q,
      Germ ξ (k + 1) q m P.stab j (P.map : P.manifold → X)) :=
    ⟨fun p => ⟨(Φ p.1 (p.2, 0), tubeGerm (P.framing.stabilize j) (Φ p.1) p.2),
        isGoodGerm_tubeGerm _ (hΦ p.1) p.2⟩,
      ((hG s₀).prodMk (continuous_tubeGerm (P.framing.stabilize j) hc continuous_fst
        continuous_snd).2).subtype_mk _⟩
  have hH : ∀ z, germPush (H (0, z)) = D₀ (sphereToBall z) := fun z => by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change P.map (Φ 0 (z, 0)) = (D₀ (sphereToBall z)).1.1
      rw [h0, hD₀, β.disc_sphere, hsph]
    · change tubeGerm (P.framing.stabilize j) (Φ 0) z = (D₀ (sphereToBall z)).1.2
      rw [h0, hb]
  obtain ⟨D, hD1, hD2⟩ := exists_germ_extension s₀ P.map.continuous D₀ H hH
  refine ⟨β.follow s₀ S hS, hαβ.trans (β.homotopic_follow s₀ S hS), fun z => ?_, j, D,
    fun x => ?_, fun z => ?_⟩
  · change Φ 1 (z, 0) = g (z, 0)
    rw [h1]
  · have e : (fun x => (D₀ x).1.1) = ⇑β.disc := funext hD₀
    rw [hD2, e]
    rfl
  · rw [hD1]
    change tubeGerm (P.framing.stabilize j) (Φ 1) z = _
    rw [h1]

theorem InImmersionClass.comp_fibreReflection {P : NormalMap.{u} ξ (k + 1)}
    {α : SphereDatum P.map q} {f : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → P.manifold}
    (hf : InImmersionClass P.framing α f) :
    InImmersionClass P.framing α (f ∘ Prod.map id (fibreReflection m)) := by
  obtain ⟨hf', β, hαβ, hsph, j, D₀, hD₀, hb⟩ := (inImmersionClass_iff_germ _ α f).1 hf
  set R := (fibreReflection m).toContinuousLinearEquiv with hR
  set Δ : (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) ≃ₘ⟮tubeModel q m, tubeModel q m⟯
      (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) :=
    (Diffeomorph.refl (𝓡 (q - 1)) (HandleSphere q) ∞).prodCongr R.toDiffeomorph with hΔ
  have hf'' : IsTubeImmersion P.manifold (f ∘ Prod.map id (fibreReflection m)) := fun p =>
    IsLocalDiffeomorphAt.comp (K := manifoldModel (k + 1)) (P := P.manifold)
      (Δ.isLocalDiffeomorph p) (hf' _)
  refine (inImmersionClass_iff_germ _ α _).2 ⟨hf'', β, hαβ, fun z => ?_, j, ?_⟩
  · rw [hsph]
    change f (z, 0) = f (z, fibreReflection m 0)
    rw [map_zero]
  set A := EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) with hA
  set ρ : A ≃L[ℝ] A := (ContinuousLinearEquiv.refl ℝ _).prodCongr R with hρ
  set τ := ρ.prodCongr (ContinuousLinearEquiv.refl ℝ
    ((Fin ξ.amb → ℝ) × (Fin (P.stab + j) → ℝ))) with hτ
  have good : ∀ (y : X) (L : GermMap ξ (k + 1) q m P.stab j), IsGoodGerm y L →
      IsGoodGerm y (L.comp τ.toContinuousLinearMap) := fun y L hL => by
    refine ⟨fun h w c => hL.apply_proj (ρ h) w c, fun _ _ => mem_univ _,
      fun a ha b hb' e => ?_, fun z _ => ?_⟩
    · exact τ.injective (hL.bijOn.injOn (x₁ := τ a) ha (x₂ := τ b) hb' e)
    · obtain ⟨a, ha, e⟩ := hL.bijOn.surjOn (mem_univ z)
      refine ⟨τ.symm a, ?_, ?_⟩
      · change ξ.proj y (τ (τ.symm a)).2.1 = (τ (τ.symm a)).2.1
        rw [τ.apply_symm_apply]
        exact ha
      · change L (τ (τ.symm a)) = z
        rw [τ.apply_symm_apply]
        exact e
  have hc : Continuous fun x => (D₀ x).1 := continuous_subtype_val.comp D₀.continuous
  let D : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1,
      Germ ξ (k + 1) q m P.stab j (id : X → X)) :=
    ⟨fun x => ⟨((D₀ x).1.1, (D₀ x).1.2.comp τ.toContinuousLinearMap), good _ _ (D₀ x).2⟩,
      (hc.fst.prodMk (hc.snd.clm_comp continuous_const)).subtype_mk _⟩
  refine ⟨D, hD₀, fun z => ?_⟩
  change (D₀ (sphereToBall z)).1.2.comp τ.toContinuousLinearMap = _
  rw [hb]
  have hn : ∀ h : A, tubeNormal (f ∘ Prod.map id (fibreReflection m)) z h =
      tubeNormal f z (ρ h) := fun h => by
    have hD : ∀ (a : EuclideanSpace ℝ (Fin (q - 1))) (e : EuclideanSpace ℝ (Fin (m + 1))),
        (show (EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ]
          (Fin (k + 1) → ℝ) from mfderiv (tubeModel q m) (manifoldModel (k + 1))
            (f ∘ Prod.map id (fibreReflection m)) (z, 0)) (a, e) =
        (show (EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ]
          (Fin (k + 1) → ℝ) from mfderiv (tubeModel q m) (manifoldModel (k + 1)) f (z, 0))
          (a, fibreReflection m e) := fun a e => by
      have h0 : Prod.map id (fibreReflection m) (z, (0 : EuclideanSpace ℝ (Fin (m + 1)))) =
          (z, 0) := Prod.ext rfl (map_zero _)
      have h2 : MDifferentiableAt (tubeModel q m) (manifoldModel (k + 1)) f
          (Prod.map id (fibreReflection m) (z, 0)) :=
        (hf' _).contMDiffAt.mdifferentiableAt (by simp)
      have h3 : MDifferentiableAt (tubeModel q m) (tubeModel q m)
          (Prod.map id (fibreReflection m) :
            HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → _) (z, 0) :=
        (Δ.isLocalDiffeomorph (z, 0)).contMDiffAt.mdifferentiableAt (by simp)
      have h4 := mfderiv_comp (z, (0 : EuclideanSpace ℝ (Fin (m + 1)))) h2 h3
      have h6 : MDifferentiableAt (𝓡 (m + 1)) (𝓡 (m + 1)) (fibreReflection m)
          (0 : EuclideanSpace ℝ (Fin (m + 1))) :=
        R.differentiableAt.mdifferentiableAt
      have h7 : mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (fibreReflection m)
          (0 : EuclideanSpace ℝ (Fin (m + 1))) = R.toContinuousLinearMap := by
        rw [mfderiv_eq_fderiv]
        exact R.fderiv
      have h5 := mfderiv_prodMap (I := 𝓡 (q - 1)) (I' := 𝓡 (m + 1)) (J := 𝓡 (q - 1))
        (J' := 𝓡 (m + 1)) (f := id) (g := fibreReflection m)
        (p := (z, (0 : EuclideanSpace ℝ (Fin (m + 1))))) mdifferentiableAt_id h6
      rw [h4, h5, mfderiv_id, h7, h0]
      rfl
    rw [tubeNormal_apply, tubeNormal_apply]
    exact Prod.ext (hD _ _) rfl
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨h, w, c⟩ := x
  change frameGerm (P.framing.stabilize j) (f (z, 0)) (tubeNormal f z) (ρ h, w, c) =
    frameGerm (P.framing.stabilize j) ((f ∘ Prod.map id (fibreReflection m)) (z, 0))
      (tubeNormal (f ∘ Prod.map id (fibreReflection m)) z) (h, w, c)
  have e0 : (f ∘ Prod.map id (fibreReflection m)) (z, 0) = f (z, 0) := by
    change f (z, fibreReflection m 0) = f (z, 0)
    rw [map_zero]
  have key : ∀ p, p = f (z, 0) →
      frameGerm (P.framing.stabilize j) p (tubeNormal (f ∘ Prod.map id (fibreReflection m)) z)
        (h, w, c) =
      frameGerm (P.framing.stabilize j) (f (z, 0)) (tubeNormal f z) (ρ h, w, c) := by
    rintro p rfl
    rw [frameGerm_apply, frameGerm_apply, hn]
  exact (key _ e0).symm

end Novikov.WallSurgery.Normal
