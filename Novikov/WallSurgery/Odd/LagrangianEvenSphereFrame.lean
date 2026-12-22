module

public import Novikov.HomotopySphere.EvenSurgery.SelfIntersection
public import Novikov.HomotopySphere.Framed.Bundle
public import Novikov.WallSurgery.Normal.Basic

@[expose] public section

noncomputable section

open Set Function Metric Topology Module unitInterval
open Novikov.WallSurgery.Normal
open Novikov.SmoothCobordism
open Novikov.HomotopySphere.Framed (HasFrame IsFrameOf)
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Odd

universe u v w

theorem hasFrame_bundle_of_nullhomotopic {Y : Type v} [TopologicalSpace Y] {S : Type w}
    [TopologicalSpace S] [CompactSpace S] (ξ : ProjectionBundle Y) (ρ : C(S, Y))
    (hρ : ρ.Nullhomotopic) :
    HasFrame (EuclideanSpace ℝ (Fin ξ.rank)) fun x => ξ.proj (ρ x) := by
  obtain ⟨y₀, hy⟩ := hρ
  obtain ⟨H⟩ := hy.symm
  have h0 : finrank ℝ (EuclideanSpace ℝ (Fin ξ.rank)) =
      finrank ℝ (LinearMap.range (ξ.proj y₀).toLinearMap) := by
    rw [finrank_euclideanSpace_fin, ξ.finrank_range]
  let e : EuclideanSpace ℝ (Fin ξ.rank) ≃L[ℝ] LinearMap.range (ξ.proj y₀).toLinearMap :=
    ContinuousLinearEquiv.ofFinrankEq h0
  let P : C(I × S, (Fin ξ.amb → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) := ξ.proj.comp H.toContinuousMap
  have hP0 : (fun x => P (0, x)) = fun _ => ξ.proj y₀ :=
    funext fun x => congrArg ξ.proj (H.apply_zero x)
  have hP1 : (fun x => P (1, x)) = fun x => ξ.proj (ρ x) :=
    funext fun x => congrArg ξ.proj (H.apply_one x)
  rw [← hP1]
  refine HasFrame.of_homotopy P (fun p => ξ.idem _) ?_
  rw [hP0]
  refine ⟨fun _ => (LinearMap.range (ξ.proj y₀).toLinearMap).subtypeL.comp e.toContinuousLinearMap,
    continuous_const, fun _ => Subtype.val_injective.comp e.injective, fun _ => ?_⟩
  ext z
  constructor
  · rintro ⟨a, rfl⟩
    exact (e a).2
  · intro hz
    exact ⟨e.symm ⟨z, hz⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩

theorem continuous_adjoint_inverse {X : Type*} [TopologicalSpace X] {a b : ℕ}
    (N : X → EuclideanSpace ℝ (Fin a) →L[ℝ] EuclideanSpace ℝ (Fin b)) (hN : Continuous N)
    (hinj : ∀ x, Injective (N x)) :
    ∃ L : X → EuclideanSpace ℝ (Fin b) →L[ℝ] EuclideanSpace ℝ (Fin a),
      Continuous L ∧ ∀ x z, L x (N x z) = z := by
  let M : X → EuclideanSpace ℝ (Fin a) →L[ℝ] EuclideanSpace ℝ (Fin a) := fun x =>
    (ContinuousLinearMap.adjoint (N x)).comp (N x)
  have hM : Continuous M := (ContinuousLinearMap.adjoint.continuous.comp hN).clm_comp hN
  have hu (x : X) : IsUnit (M x) := by
    have hMi : Injective (M x) := by
      refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
      have h : ⟪N x z, N x z⟫ = 0 := by
        rw [← ContinuousLinearMap.adjoint_inner_right]
        change ⟪z, M x z⟫ = 0
        rw [hz, inner_zero_right]
      exact hinj x ((inner_self_eq_zero.1 h).trans (map_zero _).symm)
    let e := (LinearEquiv.ofInjectiveEndo (M x).toLinearMap hMi).toContinuousLinearEquiv
    have he : (e : EuclideanSpace ℝ (Fin a) →L[ℝ] EuclideanSpace ℝ (Fin a)) = M x :=
      ContinuousLinearMap.ext fun _ => rfl
    exact ⟨ContinuousLinearEquiv.toUnit e, he⟩
  refine ⟨fun x => (Ring.inverse (M x)).comp (ContinuousLinearMap.adjoint (N x)), ?_,
    fun x z => ?_⟩
  · refine Continuous.clm_comp ?_ (ContinuousLinearMap.adjoint.continuous.comp hN)
    refine continuous_iff_continuousAt.2 fun x => ?_
    obtain ⟨m, hm⟩ := hu x
    have h := NormedRing.inverse_continuousAt m
    rw [hm] at h
    exact h.comp hM.continuousAt
  · change (Ring.inverse (M x) * M x) z = z
    rw [Ring.inverse_mul_cancel _ (hu x)]
    rfl

theorem hasFrame_prod_of_stableFraming {n s : ℕ} {Y : Type v} [TopologicalSpace Y]
    {W : Type u} [TopologicalSpace W]
    [ChartedSpace (ModelProd (ManifoldHalfSpace n) (EuclideanHalfSpace 1)) W]
    [IsManifold (cobordismModel n) ∞ W]
    {V : Type w} [TopologicalSpace V] [ChartedSpace (Fin (n + 1) → ℝ) V]
    [IsManifold 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ V]
    (A : SmoothCobordism.Whitney.Ambient (Fin (n + 1) → ℝ) V) (ξ : ProjectionBundle Y)
    (map : C(W, Y)) (G : StableFraming (cobordismModel n) (ξ.pullback map) s) (q : V → W)
    (hq : ContMDiff 𝓘(ℝ, Fin (n + 1) → ℝ) (cobordismModel n) ∞ q)
    (hqb : ∀ v, Bijective (mfderiv 𝓘(ℝ, Fin (n + 1) → ℝ) (cobordismModel n) q v))
    {S : Type*} [TopologicalSpace S] [CompactSpace S] (f : C(S, V)) (ρ : C(S, Y))
    (hρq : ∀ x, ρ x = map (q (f x))) (hρ : ρ.Nullhomotopic) :
    ∃ r, HasFrame (EuclideanSpace ℝ (Fin (n + 1 + r)))
      fun x => (A.proj (f x)).prodMap (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r))) := by
  refine ⟨ξ.rank + s, ?_⟩
  obtain ⟨β, hβ⟩ := hasFrame_bundle_of_nullhomotopic ξ ρ hρ
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set h : EuclideanSpace ℝ (Fin A.N) → W := q ∘ A.retract with hhd
  set O : Set (EuclideanSpace ℝ (Fin A.N)) := interior
    {y | ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ A.retract y} with hOd
  have hO : IsOpen O := isOpen_interior
  have hmem (v : V) : A.e v ∈ O := mem_interior_iff_mem_nhds.2 (A.contMDiffAt_retract v)
  have hh : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) (cobordismModel n) ∞ h O := fun y hy =>
    (hq.contMDiffAt.comp y (interior_subset (s := {y | ContMDiffAt
      𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ A.retract y}) hy)).contMDiffWithinAt
  have hbase (v : V) : h (A.e v) = q v := congrArg q (A.retract_e v)
  let E := (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)
  let P : S → EuclideanSpace ℝ (Fin A.N) →L[ℝ] EuclideanSpace ℝ (Fin A.N) := fun x => A.proj (f x)
  have hP : Continuous P := A.contMDiff_proj.continuous.comp f.continuous
  let K : S → EuclideanSpace ℝ (Fin A.N) →L[ℝ] E := fun x =>
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) (cobordismModel n) h (A.e (f x))
  let b : S → W := fun x => h (A.e (f x))
  let G' : S → (E × (Fin ξ.amb → ℝ) × (Fin s → ℝ)) →L[ℝ] E × (Fin ξ.rank → ℝ) × (Fin s → ℝ) :=
    fun x => G.toFun (b x)
  have hG (v : S → EuclideanSpace ℝ (Fin A.N)) (hv : Continuous v) (c : S → Fin ξ.amb → ℝ)
      (hc : Continuous c) (t : Fin s → ℝ) : Continuous fun x => G' x (K x (v x), c x, t) := by
    have hF := hh.continuousOn_tangentMapWithin (mod_cast le_top) hO.uniqueMDiffOn
    let τ : S → TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) (EuclideanSpace ℝ (Fin A.N)) :=
      fun x => (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))).symm
        (A.e (f x), v x)
    have hτ : Continuous τ :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))).symm.continuous.comp
        ((A.contMDiff.continuous.comp f.continuous).prodMk hv)
    have h1 := hF.comp_continuous hτ fun x => hmem (f x)
    have h2 := G.continuous.comp (h1.prodMk (hc.prodMk (continuous_const (y := t))))
    refine h2.congr fun x => ?_
    have e : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) (cobordismModel n) h O (A.e (f x)) =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) (cobordismModel n) h (A.e (f x)) :=
      mfderivWithin_of_isOpen hO (hmem (f x))
    change G.toFun (b x) ((mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) (cobordismModel n) h O
      (A.e (f x)) (v x) : E), c x, t) = G' x (K x (v x), c x, t)
    rw [e]
    rfl
  let Dom := EuclideanSpace ℝ (Fin A.N) × EuclideanSpace ℝ (Fin ξ.rank) × (Fin s → ℝ)
  let F := E × (Fin ξ.rank → ℝ) × (Fin s → ℝ)
  let N : S → Dom →L[ℝ] F × EuclideanSpace ℝ (Fin A.N) := fun x =>
    ((G' x).comp
      (((K x).comp ((P x).comp (ContinuousLinearMap.fst ℝ _ _))).prod
        (((β x).comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))).prod
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))).prod
      ((ContinuousLinearMap.id ℝ _ - P x).comp (ContinuousLinearMap.fst ℝ _ _))
  have hNv (x : S) (z : Dom) :
      N x z = (G' x (K x (P x z.1), β x z.2.1, z.2.2), z.1 - P x z.1) := rfl
  have hNc : Continuous N := by
    refine continuous_clm_apply.2 fun z => ?_
    refine Continuous.prodMk ?_ (continuous_const.sub (hP.clm_apply continuous_const))
    exact hG (fun x => P x z.1) (hP.clm_apply continuous_const) (fun x => β x z.2.1)
      (hβ.continuous.clm_apply continuous_const) z.2.2
  have hβp (x : S) (a : EuclideanSpace ℝ (Fin ξ.rank)) : ξ.proj (map (b x)) (β x a) = β x a := by
    have h1 : β x a ∈ range (ξ.proj (ρ x)) := hβ.range_eq x ▸ mem_range_self a
    obtain ⟨c, hc⟩ := h1
    have e : map (b x) = ρ x := by rw [hρq]; exact congrArg map (hbase (f x))
    rw [e, ← hc]
    exact DFunLike.congr_fun (ξ.idem (ρ x)) c
  let De : S → (Fin (n + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin A.N) := fun x =>
    mfderiv 𝓘(ℝ, Fin (n + 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e (f x)
  let Dq : S → (Fin (n + 1) → ℝ) →L[ℝ] E := fun x =>
    mfderiv 𝓘(ℝ, Fin (n + 1) → ℝ) (cobordismModel n) q (f x)
  have hDq (x : S) : Bijective (Dq x) := hqb (f x)
  have hKe (x : S) (u : Fin (n + 1) → ℝ) : K x (De x u) = Dq x u := by
    have h1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) (cobordismModel n) h (A.e (f x)) :=
      (hh.contMDiffAt (hO.mem_nhds (hmem (f x)))).mdifferentiableAt hne
    have h2 := mfderiv_comp (f x) h1 (A.contMDiff.contMDiffAt.mdifferentiableAt hne)
    have e : h ∘ A.e = q := funext hbase
    rw [e] at h2
    exact (DFunLike.congr_fun h2 u).symm
  have htan (x : S) (y : EuclideanSpace ℝ (Fin A.N)) (hy : P x y = y) : ∃ u, De x u = y := by
    have h1 : y ∈ A.tangent (f x) := hy ▸ Submodule.starProjection_apply_mem _ y
    exact h1
  have htanP (x : S) (u : Fin (n + 1) → ℝ) : P x (De x u) = De x u :=
    Submodule.starProjection_eq_self_iff.2 ⟨u, rfl⟩
  have hNinj (x : S) : Injective (N x) := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    rw [hNv] at hz
    obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 hz
    have hy : P x z.1 = z.1 := (sub_eq_zero.1 h2).symm
    have hinj := (G.bijOn (b x)).injOn
    have h3 := hinj (x₁ := (K x (P x z.1), β x z.2.1, z.2.2)) (hβp x z.2.1)
      (x₂ := 0) (map_zero (ξ.proj (map (b x))))
      (h1.trans (map_zero (G' x)).symm)
    obtain ⟨h4, h5⟩ := Prod.mk_eq_zero.1 h3
    obtain ⟨h6, h7⟩ := Prod.mk_eq_zero.1 h5
    obtain ⟨u, hu⟩ := htan x z.1 hy
    rw [hy, ← hu, hKe] at h4
    have hu0 : u = 0 := (hDq x).injective (h4.trans (map_zero (Dq x)).symm)
    have hz1 : z.1 = 0 := by
      rw [← hu, hu0]
      exact map_zero (De x)
    have hz2 : z.2.1 = 0 := hβ.injective x (h6.trans (map_zero (β x)).symm)
    exact Prod.ext hz1 (Prod.ext hz2 h7)
  have hsurj (x : S) (w : F) : ∃ z : Dom, N x z = (w, 0) := by
    obtain ⟨p, hp, hpw⟩ := (G.bijOn (b x)).surjOn (mem_univ w)
    have hc : p.2.1 ∈ range (β x) := by
      rw [hβ.range_eq x]
      refine ⟨p.2.1, ?_⟩
      have e : ρ x = map (b x) := by rw [hρq]; exact (congrArg map (hbase (f x))).symm
      rw [e]
      exact hp
    obtain ⟨a, ha⟩ := hc
    obtain ⟨u, hu⟩ := (hDq x).surjective p.1
    have hy : P x (De x u) = De x u := htanP x u
    refine ⟨(De x u, a, p.2.2), ?_⟩
    rw [hNv]
    refine Prod.ext ?_ (sub_eq_zero.2 hy.symm)
    change G' x (K x (P x (De x u)), β x a, p.2.2) = w
    rw [hy, hKe, hu, ha]
    exact hpw
  let e1 : EuclideanSpace ℝ (Fin (finrank ℝ Dom)) ≃L[ℝ] Dom :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin])
  let e2 : (F × EuclideanSpace ℝ (Fin A.N)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (finrank ℝ (F × EuclideanSpace ℝ (Fin A.N)))) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin])
  obtain ⟨L, hLc, hL⟩ := continuous_adjoint_inverse
    (fun x => e2.toContinuousLinearMap.comp ((N x).comp e1.toContinuousLinearMap))
    (continuous_const.clm_comp (hNc.clm_comp continuous_const))
    (fun x => e2.injective.comp ((hNinj x).comp e1.injective))
  let J : EuclideanSpace ℝ (Fin (n + 1 + (ξ.rank + s))) ≃L[ℝ] F :=
    ContinuousLinearEquiv.ofFinrankEq (by
      simp only [F, E, finrank_euclideanSpace_fin, Module.finrank_prod, Module.finrank_fin_fun,
        add_assoc])
  let R : (EuclideanSpace ℝ (Fin ξ.rank) × (Fin s → ℝ)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (ξ.rank + s)) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      simp only [finrank_euclideanSpace_fin, Module.finrank_prod, Module.finrank_fin_fun])
  let T : Dom ≃L[ℝ] EuclideanSpace ℝ (Fin A.N) × EuclideanSpace ℝ (Fin (ξ.rank + s)) :=
    (ContinuousLinearEquiv.refl ℝ _).prodCongr R
  let Af : S → F →L[ℝ] Dom := fun x => e1.toContinuousLinearMap.comp ((L x).comp
    (e2.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ F (EuclideanSpace ℝ (Fin A.N)))))
  have hAf (x : S) (z : Dom) (w : F) (h : N x z = (w, 0)) : Af x w = z := by
    have h1 := hL x (e1.symm z)
    change L x (e2 (N x (e1 (e1.symm z)))) = e1.symm z at h1
    rw [e1.apply_symm_apply, h] at h1
    change e1 (L x (e2 (w, 0))) = z
    rw [h1, e1.apply_symm_apply]
  have hAfN (x : S) (w : F) : N x (Af x w) = (w, 0) := by
    obtain ⟨z, hz⟩ := hsurj x w
    rw [hAf x z w hz, hz]
  refine ⟨fun x => T.toContinuousLinearMap.comp ((Af x).comp J.toContinuousLinearMap), ?_, ?_, ?_⟩
  · refine continuous_const.clm_comp (Continuous.clm_comp ?_ continuous_const)
    exact continuous_const.clm_comp (hLc.clm_comp continuous_const)
  · intro x a c hac
    have h1 : Af x (J a) = Af x (J c) := T.injective hac
    have h2 := congrArg (N x) h1
    rw [hAfN, hAfN] at h2
    exact J.injective (congrArg Prod.fst h2)
  · intro x
    ext y
    constructor
    · rintro ⟨a, rfl⟩
      have h1 := congrArg Prod.snd (hAfN x (J a))
      rw [hNv] at h1
      have h2 : P x (Af x (J a)).1 = (Af x (J a)).1 := (sub_eq_zero.1 h1).symm
      exact ⟨((Af x (J a)).1, R (Af x (J a)).2), Prod.ext h2 rfl⟩
    · rintro ⟨⟨y0, r0⟩, rfl⟩
      let z : Dom := (P x y0, R.symm r0)
      have hz : P x z.1 = z.1 :=
        Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ y0)
      have h1 : N x z = ((N x z).1, 0) := Prod.ext rfl (by
        rw [hNv]
        exact sub_eq_zero.2 hz.symm)
      refine ⟨J.symm (N x z).1, ?_⟩
      change T (Af x (J (J.symm (N x z).1))) = _
      rw [J.apply_symm_apply, hAf x z _ h1]
      exact Prod.ext rfl (R.apply_symm_apply r0)

end Novikov.WallSurgery.Odd
