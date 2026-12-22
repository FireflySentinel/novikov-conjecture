module

public import Novikov.HomotopySphere.EvenSurgery.NormalData
public import Novikov.HomotopySphere.OddSurgery.Representation.Embedding

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (HandleSphere)
open Framed (normalProjection)

universe u

def sphereGraphComplement {d : ℕ} (u : C(HandleSphere d, HandleSphere d)) :
    Set (HandleSphere d × HandleSphere d) :=
  {p | (p.2 : EuclideanSpace ℝ (Fin d)) ≠ -(u p.1 : EuclideanSpace ℝ (Fin d))}

theorem isOpen_sphereGraphComplement {d : ℕ} (u : C(HandleSphere d, HandleSphere d)) :
    IsOpen (sphereGraphComplement u) :=
  isOpen_ne_fun (continuous_subtype_val.comp continuous_snd)
    (continuous_subtype_val.comp (u.continuous.comp continuous_fst)).neg

theorem mem_sphereGraphComplement_self {d : ℕ} (u : C(HandleSphere d, HandleSphere d))
    (s : HandleSphere d) : (s, u s) ∈ sphereGraphComplement u := by
  change (u s : EuclideanSpace ℝ (Fin d)) ≠ -(u s : EuclideanSpace ℝ (Fin d))
  intro h
  have h0 : (u s : EuclideanSpace ℝ (Fin d)) = 0 := by
    have h2 : (2 : ℝ) • (u s : EuclideanSpace ℝ (Fin d)) = 0 := by
      rw [two_smul]
      nth_rw 2 [h]
      exact add_neg_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  exact ne_zero_of_mem_unit_sphere (u s) h0

theorem one_add_inner_pos {d : ℕ} {v t : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (ht : ‖t‖ = 1)
    (h : t ≠ -v) : 0 < 1 + ⟪v, t⟫ := by
  have h1 : ‖t + v‖ ^ 2 = 2 + 2 * ⟪v, t⟫ := by
    rw [norm_add_sq_real, ht, hv, real_inner_comm]
    ring
  have h2 : 0 < ‖t + v‖ ^ 2 := by
    refine pow_pos (norm_pos_iff.2 fun h3 => h ?_) 2
    exact eq_neg_of_add_eq_zero_left h3
  linarith

namespace NormalData

variable {n j : ℕ} {V : Type u} [TopologicalSpace V] [T2Space V] [SecondCountableTopology V]
  [ChartedSpace (Fin (n + 1) → ℝ) V] [IsManifold 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ V]
  (D : NormalData n j V)

theorem isLocalDiffeomorphAt_thicken (hn : j + 1 + (j + 1) = n + 1)
    {u : C(HandleSphere (j + 2), HandleSphere (j + 2))}
    (hu : ContMDiff (𝓡 (j + 1)) (𝓡 (j + 1)) ∞ u)
    {a : HandleSphere (j + 2) →
      EuclideanSpace ℝ (Fin (j + 2)) →L[ℝ] EuclideanSpace ℝ (Fin D.ambient.N)}
    (ha : ContMDiff (𝓡 (j + 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (j + 2)) →L[ℝ] EuclideanSpace ℝ (Fin D.ambient.N)) ∞ a)
    (hat : ∀ s w, a s w ∈ D.ambient.tangent (D.lift s))
    (htr : ∀ s w, ⟪(u s : EuclideanSpace ℝ (Fin (j + 2))), w⟫ = 0 →
      normalProjection (𝓡 (j + 1)) D.immersion s (a s w) = 0 → w = 0)
    (s : HandleSphere (j + 2)) :
    IsLocalDiffeomorphAt ((𝓡 (j + 1)).prod (𝓡 (j + 2))) (𝓘(ℝ, Fin (n + 1) → ℝ).prod 𝓘(ℝ)) ∞
      (fun p : HandleSphere (j + 2) × EuclideanSpace ℝ (Fin (j + 2)) =>
        (D.ambient.retract (D.immersion p.1 + a p.1
            (p.2 - ⟪(u p.1 : EuclideanSpace ℝ (Fin (j + 2))), p.2⟫ •
              (u p.1 : EuclideanSpace ℝ (Fin (j + 2))))),
          ⟪(u p.1 : EuclideanSpace ℝ (Fin (j + 2))), p.2⟫)) (s, 0) := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (j + 2))) = j + 1 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have huv : ContMDiff (𝓡 (j + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (j + 2))) ∞
      fun s => (u s : EuclideanSpace ℝ (Fin (j + 2))) :=
    contMDiff_coe_sphere.comp hu
  set h : HandleSphere (j + 2) × EuclideanSpace ℝ (Fin (j + 2)) → ℝ := fun p =>
    ⟪(u p.1 : EuclideanSpace ℝ (Fin (j + 2))), p.2⟫ with hh
  have hhs : ContMDiff ((𝓡 (j + 1)).prod (𝓡 (j + 2))) 𝓘(ℝ) ∞ h :=
    contDiff_inner.contMDiff.comp ((huv.comp contMDiff_fst).prodMk_space contMDiff_snd)
  set π : HandleSphere (j + 2) × EuclideanSpace ℝ (Fin (j + 2)) →
      EuclideanSpace ℝ (Fin (j + 2)) := fun p =>
    p.2 - h p • (u p.1 : EuclideanSpace ℝ (Fin (j + 2))) with hπ
  have hπs : ContMDiff ((𝓡 (j + 1)).prod (𝓡 (j + 2))) 𝓘(ℝ, EuclideanSpace ℝ (Fin (j + 2))) ∞ π :=
    contMDiff_snd.sub (hhs.smul (huv.comp contMDiff_fst))
  set Ψ : HandleSphere (j + 2) × EuclideanSpace ℝ (Fin (j + 2)) →
      EuclideanSpace ℝ (Fin D.ambient.N) := fun p => D.immersion p.1 + a p.1 (π p) with hΨ
  have hΨs : ContMDiff ((𝓡 (j + 1)).prod (𝓡 (j + 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin D.ambient.N)) ∞ Ψ :=
    (D.contMDiff_immersion.comp contMDiff_fst).add ((ha.comp contMDiff_fst).clm_apply hπs)
  set S : Set (EuclideanSpace ℝ (Fin D.ambient.N)) := {w | ∀ᶠ w' in 𝓝 w,
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin D.ambient.N)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞
      D.ambient.retract w'} with hS
  have hSo : IsOpen S := isOpen_setOfPred_eventually_nhds
  set G : HandleSphere (j + 2) × EuclideanSpace ℝ (Fin (j + 2)) → V := fun p =>
    D.ambient.retract (Ψ p) with hG
  set U := Ψ ⁻¹' S with hU
  have hUo : IsOpen U := hSo.preimage hΨs.continuous
  have hGs : ContMDiffOn ((𝓡 (j + 1)).prod (𝓡 (j + 2))) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ G U :=
    fun p hp => ((Filter.Eventually.self_of_nhds hp).comp p (hΨs p)).contMDiffWithinAt
  have hπ0 (s) : π (s, 0) = 0 := by
    change (0 : EuclideanSpace ℝ (Fin (j + 2))) - ⟪(u s : EuclideanSpace ℝ (Fin (j + 2))), 0⟫ •
      (u s : EuclideanSpace ℝ (Fin (j + 2))) = 0
    rw [inner_zero_right, zero_smul, sub_zero]
  have hΨ0 (s) : Ψ (s, 0) = D.ambient.e (D.lift s) := by
    change D.immersion s + a s (π (s, 0)) = _
    rw [hπ0, map_zero, add_zero]
    rfl
  have h0U (s) : (s, 0) ∈ U := by
    change Ψ (s, 0) ∈ S
    rw [hΨ0]
    exact D.ambient.contMDiffAt_retract _
  change IsLocalDiffeomorphAt _ _ ∞ (fun p => (G p, h p)) (s, 0)
  have hGd : MDifferentiableAt ((𝓡 (j + 1)).prod (𝓡 (j + 2))) 𝓘(ℝ, Fin (n + 1) → ℝ) G (s, 0) :=
    (hGs.contMDiffAt (hUo.mem_nhds (h0U s))).mdifferentiableAt hne
  have hhd : MDifferentiableAt ((𝓡 (j + 1)).prod (𝓡 (j + 2))) 𝓘(ℝ) h (s, 0) :=
    hhs.mdifferentiableAt hne
  set dG : EuclideanSpace ℝ (Fin (j + 1)) × EuclideanSpace ℝ (Fin (j + 2)) →L[ℝ]
      (Fin (n + 1) → ℝ) :=
    mfderiv ((𝓡 (j + 1)).prod (𝓡 (j + 2))) 𝓘(ℝ, Fin (n + 1) → ℝ) G (s, 0) with hdG
  set dh : EuclideanSpace ℝ (Fin (j + 1)) × EuclideanSpace ℝ (Fin (j + 2)) →L[ℝ] ℝ :=
    mfderiv ((𝓡 (j + 1)).prod (𝓡 (j + 2))) 𝓘(ℝ) h (s, 0) with hdh
  set dΨ : EuclideanSpace ℝ (Fin (j + 1)) × EuclideanSpace ℝ (Fin (j + 2)) →L[ℝ]
      EuclideanSpace ℝ (Fin D.ambient.N) :=
    mfderiv ((𝓡 (j + 1)).prod (𝓡 (j + 2))) 𝓘(ℝ, EuclideanSpace ℝ (Fin D.ambient.N)) Ψ (s, 0)
    with hdΨ
  set dj : EuclideanSpace ℝ (Fin (j + 1)) →L[ℝ] EuclideanSpace ℝ (Fin D.ambient.N) :=
    mfderiv (𝓡 (j + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin D.ambient.N)) D.immersion s with hdj
  have hΨd : MDifferentiableAt ((𝓡 (j + 1)).prod (𝓡 (j + 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin D.ambient.N)) Ψ (s, 0) := hΨs.mdifferentiableAt hne
  have hΨl : ∀ v, dΨ (v, 0) = dj v := by
    intro v
    have h2 := (hΨd.hasMFDerivAt.comp s ((hasMFDerivAt_id s).prodMk
      (hasMFDerivAt_const (I' := 𝓡 (j + 2)) (0 : EuclideanSpace ℝ (Fin (j + 2))) s))).mfderiv
    have e : Ψ ∘ (fun y : HandleSphere (j + 2) =>
        (id y, (0 : EuclideanSpace ℝ (Fin (j + 2))))) = D.immersion :=
      funext fun y => by
        change D.immersion y + a y (π (y, 0)) = D.immersion y
        rw [hπ0, map_zero, add_zero]
    rw [e] at h2
    exact (DFunLike.congr_fun h2 v).symm
  have hΨr : ∀ w, dΨ (0, w) = a s (w - ⟪(u s : EuclideanSpace ℝ (Fin (j + 2))), w⟫ •
      (u s : EuclideanSpace ℝ (Fin (j + 2)))) := by
    intro w
    have h2 := (hΨd.hasMFDerivAt.comp (0 : EuclideanSpace ℝ (Fin (j + 2)))
      ((hasMFDerivAt_const (I := 𝓡 (j + 2)) s (0 : EuclideanSpace ℝ (Fin (j + 2)))).prodMk
        (hasMFDerivAt_id _))).mfderiv
    set L : EuclideanSpace ℝ (Fin (j + 2)) →L[ℝ] EuclideanSpace ℝ (Fin D.ambient.N) :=
      (a s).comp (ContinuousLinearMap.id ℝ _ -
        (innerSL ℝ (u s : EuclideanSpace ℝ (Fin (j + 2)))).smulRight
          (u s : EuclideanSpace ℝ (Fin (j + 2)))) with hL
    have e : Ψ ∘ Prod.mk s = fun w => D.immersion s + L w := rfl
    rw [e, mfderiv_eq_fderiv, fderiv_const_add, L.fderiv] at h2
    exact (DFunLike.congr_fun h2 w).symm
  have hhl : ∀ v, dh (v, 0) = 0 := by
    intro v
    have h2 := (hhd.hasMFDerivAt.comp s ((hasMFDerivAt_id s).prodMk
      (hasMFDerivAt_const (I' := 𝓡 (j + 2)) (0 : EuclideanSpace ℝ (Fin (j + 2))) s))).mfderiv
    have e : h ∘ (fun y : HandleSphere (j + 2) =>
        (id y, (0 : EuclideanSpace ℝ (Fin (j + 2))))) = fun _ => (0 : ℝ) :=
      funext fun y => inner_zero_right _
    rw [e, mfderiv_const] at h2
    exact (DFunLike.congr_fun h2 v).symm
  have hhr : ∀ w, dh (0, w) = ⟪(u s : EuclideanSpace ℝ (Fin (j + 2))), w⟫ := by
    intro w
    have h2 := (hhd.hasMFDerivAt.comp (0 : EuclideanSpace ℝ (Fin (j + 2)))
      ((hasMFDerivAt_const (I := 𝓡 (j + 2)) s (0 : EuclideanSpace ℝ (Fin (j + 2)))).prodMk
        (hasMFDerivAt_id _))).mfderiv
    have e : h ∘ Prod.mk s = innerSL ℝ (u s : EuclideanSpace ℝ (Fin (j + 2))) := rfl
    rw [e, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h2
    exact (DFunLike.congr_fun h2 w).symm
  have hΨsum : ∀ v w, dΨ (v, w) = dj v + a s (w -
      ⟪(u s : EuclideanSpace ℝ (Fin (j + 2))), w⟫ • (u s : EuclideanSpace ℝ (Fin (j + 2)))) := by
    intro v w
    rw [← hΨl, ← hΨr, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hhsum : ∀ v w, dh (v, w) = ⟪(u s : EuclideanSpace ℝ (Fin (j + 2))), w⟫ := by
    intro v w
    have e : ((v, w) : EuclideanSpace ℝ (Fin (j + 1)) × EuclideanSpace ℝ (Fin (j + 2))) =
        (v, 0) + (0, w) := by
      rw [Prod.mk_add_mk, add_zero, zero_add]
    rw [e, map_add, hhl, hhr, zero_add]
  set de : (Fin (n + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin D.ambient.N) :=
    mfderiv 𝓘(ℝ, Fin (n + 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin D.ambient.N)) D.ambient.e
      (D.lift s) with hde
  set dr : EuclideanSpace ℝ (Fin D.ambient.N) →L[ℝ] (Fin (n + 1) → ℝ) :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin D.ambient.N)) 𝓘(ℝ, Fin (n + 1) → ℝ) D.ambient.retract
      (Ψ (s, 0)) with hdr
  have hr : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin D.ambient.N))
      𝓘(ℝ, Fin (n + 1) → ℝ) D.ambient.retract (Ψ (s, 0)) :=
    (Filter.Eventually.self_of_nhds (h0U s)).mdifferentiableAt hne
  have hGc : ∀ v, dG v = dr (dΨ v) := fun v =>
    DFunLike.congr_fun (mfderiv_comp (s, (0 : EuclideanSpace ℝ (Fin (j + 2)))) hr hΨd) v
  have hre : ∀ v, dr (de v) = v := by
    intro v
    have hr' : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin D.ambient.N))
        𝓘(ℝ, Fin (n + 1) → ℝ) D.ambient.retract (D.ambient.e (D.lift s)) :=
      hΨ0 s ▸ hr
    have h2 := mfderiv_comp (D.lift s) hr' (D.ambient.contMDiff.mdifferentiableAt hne)
    rw [show D.ambient.retract ∘ D.ambient.e = id from funext D.ambient.retract_e,
      mfderiv_id] at h2
    have h3 := (DFunLike.congr_fun h2 v).symm
    rw [hdr, hΨ0]
    exact h3
  have hinj : Injective (dG.prod dh) := by
    refine (injective_iff_map_eq_zero (dG.prod dh)).2 fun ⟨v, w⟩ hvw => ?_
    have h₁ : dG (v, w) = 0 := congrArg Prod.fst hvw
    have h₂ : dh (v, w) = 0 := congrArg Prod.snd hvw
    rw [hhsum] at h₂
    rw [hGc, hΨsum, h₂, zero_smul, sub_zero] at h₁
    obtain ⟨z, hz⟩ : a s w ∈ LinearMap.range de.toLinearMap := hat s w
    have h1 : dj v = de ((show EuclideanSpace ℝ (Fin (j + 1)) →L[ℝ] (Fin (n + 1) → ℝ) from
        mfderiv (𝓡 (j + 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) D.lift s) v) := D.mfderiv_immersion s v
    have h2 : dj v + a s w = de ((show EuclideanSpace ℝ (Fin (j + 1)) →L[ℝ] (Fin (n + 1) → ℝ)
        from mfderiv (𝓡 (j + 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) D.lift s) v + z) := by
      rw [map_add, ← h1]
      exact congrArg _ hz.symm
    have h3 : dj v + a s w = 0 := by
      rw [h2, hre] at h₁
      rw [h2, h₁, map_zero]
    have h4 := congrArg (normalProjection (𝓡 (j + 1)) D.immersion s) h3
    rw [map_add, show normalProjection (𝓡 (j + 1)) D.immersion s (dj v) = 0 from
      Framed.normalProjection_mfderiv (𝓡 (j + 1)) D.injective_immersion s v, zero_add,
      map_zero] at h4
    have hw := htr s w h₂ h4
    rw [hw, map_zero, add_zero] at h3
    exact Prod.ext (D.injective_immersion s v h3) hw
  let e := ((dG.prod dh).toLinearMap.linearEquivOfInjective hinj (by
    rw [finrank_prod, finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      finrank_fin_fun, finrank_self]
    omega)).toContinuousLinearEquiv
  have hGhs : ContMDiffOn ((𝓡 (j + 1)).prod (𝓡 (j + 2)))
      (𝓘(ℝ, Fin (n + 1) → ℝ).prod 𝓘(ℝ)) ∞ (fun p => (G p, h p)) U :=
    hGs.prodMk hhs.contMDiffOn
  refine EndCollar.isLocalDiffeomorphAt_of_hasMFDerivAt hUo hGhs (h0U s) e ?_
  exact hGd.hasMFDerivAt.prodMk hhd.hasMFDerivAt

theorem exists_sphereTube (hn : j + 1 + (j + 1) = n + 1)
    {u : C(HandleSphere (j + 2), HandleSphere (j + 2))}
    (hu : ContMDiff (𝓡 (j + 1)) (𝓡 (j + 1)) ∞ u)
    {a : HandleSphere (j + 2) →
      EuclideanSpace ℝ (Fin (j + 2)) →L[ℝ] EuclideanSpace ℝ (Fin D.ambient.N)}
    (ha : ContMDiff (𝓡 (j + 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (j + 2)) →L[ℝ] EuclideanSpace ℝ (Fin D.ambient.N)) ∞ a)
    (hat : ∀ s w, a s w ∈ D.ambient.tangent (D.lift s))
    (htr : ∀ s w, ⟪(u s : EuclideanSpace ℝ (Fin (j + 2))), w⟫ = 0 →
      normalProjection (𝓡 (j + 1)) D.immersion s (a s w) = 0 → w = 0) :
    ∃ E : C(sphereGraphComplement u, V), IsOpenEmbedding E ∧
      ∀ s, E ⟨(s, u s), mem_sphereGraphComplement_self u s⟩ = D.lift s := by
  set H : HandleSphere (j + 2) × EuclideanSpace ℝ (Fin (j + 2)) → V × ℝ := fun p =>
    (D.ambient.retract (D.immersion p.1 + a p.1
        (p.2 - ⟪(u p.1 : EuclideanSpace ℝ (Fin (j + 2))), p.2⟫ •
          (u p.1 : EuclideanSpace ℝ (Fin (j + 2))))),
      ⟪(u p.1 : EuclideanSpace ℝ (Fin (j + 2))), p.2⟫) with hH
  have hld0 (s) : IsLocalDiffeomorphAt ((𝓡 (j + 1)).prod (𝓡 (j + 2)))
      (𝓘(ℝ, Fin (n + 1) → ℝ).prod 𝓘(ℝ)) ∞ H (s, 0) :=
    D.isLocalDiffeomorphAt_thicken hn hu ha hat htr s
  have hH0 (s) : H (s, 0) = (D.lift s, 0) := by
    refine Prod.ext ?_ (inner_zero_right _)
    change D.ambient.retract (D.immersion s + a s (0 - ⟪(u s : EuclideanSpace ℝ (Fin (j + 2))),
      0⟫ • (u s : EuclideanSpace ℝ (Fin (j + 2))))) = D.lift s
    rw [inner_zero_right, zero_smul, sub_zero, map_zero, add_zero]
    exact D.ambient.retract_e _
  set W : Set (HandleSphere (j + 2) × EuclideanSpace ℝ (Fin (j + 2))) :=
    {p | ∃ Φ : PartialDiffeomorph ((𝓡 (j + 1)).prod (𝓡 (j + 2)))
      (𝓘(ℝ, Fin (n + 1) → ℝ).prod 𝓘(ℝ))
      (HandleSphere (j + 2) × EuclideanSpace ℝ (Fin (j + 2))) (V × ℝ) ∞,
        p ∈ Φ.source ∧ EqOn H Φ Φ.source} with hW
  have hWo : IsOpen W := by
    refine isOpen_iff_mem_nhds.2 fun p hp => ?_
    obtain ⟨Φ, hpΦ, heq⟩ := hp
    exact mem_of_superset (Φ.open_source.mem_nhds hpΦ) fun q hq => ⟨Φ, hq, heq⟩
  have h0W (s) : (s, 0) ∈ W := by
    refine ⟨(hld0 s).localInverse.symm, (hld0 s).localInverse_mem_target, fun q hq => ?_⟩
    have h₁ := (hld0 s).localInverse_right_inv
      ((hld0 s).localInverse.symm.toPartialEquiv.map_source hq)
    have h₂ : (hld0 s).localInverse ((hld0 s).localInverse.symm q) = q :=
      (hld0 s).localInverse.symm.toPartialEquiv.left_inv hq
    rwa [h₂] at h₁
  have hldW (p) (hp : p ∈ W) : IsLocalDiffeomorphAt ((𝓡 (j + 1)).prod (𝓡 (j + 2)))
      (𝓘(ℝ, Fin (n + 1) → ℝ).prod 𝓘(ℝ)) ∞ H p := by
    obtain ⟨Φ, hpΦ, heq⟩ := hp
    exact Framed.isLocalDiffeomorphAt_of_eqOn Φ hpΦ heq
  have hcore : InjOn H (range fun s : HandleSphere (j + 2) => (s, 0)) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    rw [hH0, hH0] at hxy
    rw [D.injective_lift (Prod.ext_iff.1 hxy).1]
  obtain ⟨N', hN', hNinj⟩ := hcore.exists_mem_nhdsSet
    (isCompact_range (continuous_id.prodMk continuous_const))
    (by
      rintro _ ⟨s, rfl⟩
      exact (hld0 s).contMDiffAt.continuousAt) (by
      rintro _ ⟨s, rfl⟩
      have h := hld0 s
      refine ⟨h.localInverse.target,
        h.localInverse.open_target.mem_nhds h.localInverse_mem_target, fun a ha b hb e => ?_⟩
      exact (h.localInverse_left_inv ha).symm.trans
        ((congrArg h.localInverse e).trans (h.localInverse_left_inv hb)))
  obtain ⟨N'', hN''o, hZN, hN''N⟩ := mem_nhdsSet_iff_exists.1 hN'
  obtain ⟨A, B, -, hBo, hA, hB, hAB⟩ := generalized_tube_lemma
    (isCompact_univ : IsCompact (univ : Set (HandleSphere (j + 2))))
    (isCompact_singleton (x := (0 : EuclideanSpace ℝ (Fin (j + 2))))) (hN''o.inter hWo)
    (by
      rintro ⟨x, v⟩ ⟨-, hv⟩
      rw [mem_singleton_iff] at hv
      subst hv
      exact ⟨hZN ⟨x, rfl⟩, h0W x⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hBo 0 (hB rfl)
  have hgood (s) (z : EuclideanSpace ℝ (Fin (j + 2))) (hz : ‖z‖ < ε) : (s, z) ∈ N'' ∩ W :=
    hAB ⟨hA (mem_univ _), hball (mem_ball_zero_iff.2 hz)⟩
  have hu1 (s) : ‖(u s : EuclideanSpace ℝ (Fin (j + 2)))‖ = 1 := mem_sphere_zero_iff_norm.1 (u s).2
  set ρ := ballDiffeomorph (j + 2) hε with hρ
  have hρ0 : ρ 0 = 0 := by
    change ε • OpenPartialHomeomorph.univUnitBall (0 : EuclideanSpace ℝ (Fin (j + 2))) = 0
    rw [OpenPartialHomeomorph.univUnitBall_apply_zero, smul_zero]
  have hρn (z) : ‖ρ z‖ < ε := mem_ball_zero_iff.1 (ρ.map_source (mem_univ z))
  have hρu (v z : EuclideanSpace ℝ (Fin (j + 2))) (h : ⟪v, z⟫ = 0) : ⟪v, ρ z⟫ = 0 := by
    change ⟪v, ε • (Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ • z⟫ = 0
    rw [real_inner_smul_right, real_inner_smul_right, h, mul_zero, mul_zero]
  have hρsu (v z : EuclideanSpace ℝ (Fin (j + 2))) (hz : ‖z‖ < ε) (h : ⟪v, z⟫ = 0) :
      ⟪v, ρ.symm z⟫ = 0 := by
    change ⟪v, (Real.sqrt (1 - ‖ε⁻¹ • z‖ ^ 2))⁻¹ • ε⁻¹ • z⟫ = 0
    rw [real_inner_smul_right, real_inner_smul_right, h, mul_zero, mul_zero]
  set zc : HandleSphere (j + 2) × HandleSphere (j + 2) → EuclideanSpace ℝ (Fin (j + 2)) := fun p =>
    (1 + ⟪(u p.1 : EuclideanSpace ℝ (Fin (j + 2))), (p.2 : EuclideanSpace ℝ (Fin (j + 2)))⟫)⁻¹ •
      ((p.2 : EuclideanSpace ℝ (Fin (j + 2))) -
        ⟪(u p.1 : EuclideanSpace ℝ (Fin (j + 2))), (p.2 : EuclideanSpace ℝ (Fin (j + 2)))⟫ •
          (u p.1 : EuclideanSpace ℝ (Fin (j + 2)))) with hzc
  have hzcu (p) : ⟪(u p.1 : EuclideanSpace ℝ (Fin (j + 2))), zc p⟫ = 0 := by
    change ⟪(u p.1 : EuclideanSpace ℝ (Fin (j + 2))), (_ : ℝ) • (_ - _)⟫ = 0
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu1, one_pow, mul_one, sub_self, mul_zero]
  have hpos (p : sphereGraphComplement u) : 0 < 1 + ⟪(u p.1.1 : EuclideanSpace ℝ (Fin (j + 2))),
      (p.1.2 : EuclideanSpace ℝ (Fin (j + 2)))⟫ :=
    one_add_inner_pos (hu1 _) (mem_sphere_zero_iff_norm.1 p.1.2.2) p.2
  set q : sphereGraphComplement u → HandleSphere (j + 2) × EuclideanSpace ℝ (Fin (j + 2)) :=
    fun p => (p.1.1, ρ (zc p.1)) with hq
  have hcu : Continuous fun s => (u s : EuclideanSpace ℝ (Fin (j + 2))) :=
    continuous_subtype_val.comp u.continuous
  have hzcc : Continuous fun p : sphereGraphComplement u => zc p.1 := by
    have h1 : Continuous fun p : sphereGraphComplement u =>
        (u p.1.1 : EuclideanSpace ℝ (Fin (j + 2))) :=
      hcu.comp (continuous_fst.comp continuous_subtype_val)
    have h2 : Continuous fun p : sphereGraphComplement u =>
        (p.1.2 : EuclideanSpace ℝ (Fin (j + 2))) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    exact ((continuous_const.add (h1.inner h2)).inv₀ fun p => (hpos p).ne').smul
      (h2.sub ((h1.inner h2).fun_smul h1))
  have hρc : Continuous ρ := ρ.contMDiffOn_toFun.continuousOn.comp_continuous continuous_id
    fun _ => mem_univ _
  have hqc : Continuous q :=
    (continuous_fst.comp continuous_subtype_val).prodMk (hρc.comp hzcc)
  have hqN (p) : q p ∈ N'' ∩ W := hgood _ _ (hρn _)
  set E : sphereGraphComplement u → V := fun p => (H (q p)).1 with hE
  have hHq (p) : H (q p) = (E p, 0) :=
    Prod.ext rfl (hρu _ _ (hzcu p.1))
  have hEc : Continuous E := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    exact continuous_fst.continuousAt.comp
      (ContinuousAt.comp (g := H) (hldW _ (hqN p).2).contMDiffAt.continuousAt hqc.continuousAt)
  set τ : HandleSphere (j + 2) × EuclideanSpace ℝ (Fin (j + 2)) → EuclideanSpace ℝ (Fin (j + 2)) :=
    fun p => (1 + ‖p.2‖ ^ 2)⁻¹ •
      ((1 - ‖p.2‖ ^ 2) • (u p.1 : EuclideanSpace ℝ (Fin (j + 2))) + (2 : ℝ) • p.2) with hτ
  have hτn (s) (w : EuclideanSpace ℝ (Fin (j + 2)))
      (hw : ⟪(u s : EuclideanSpace ℝ (Fin (j + 2))), w⟫ = 0) : ‖τ (s, w)‖ = 1 := by
    have h1 : (0 : ℝ) < 1 + ‖w‖ ^ 2 := by positivity
    have h2 : ‖(1 - ‖w‖ ^ 2) • (u s : EuclideanSpace ℝ (Fin (j + 2))) + (2 : ℝ) • w‖ =
        1 + ‖w‖ ^ 2 := by
      refine (sq_eq_sq₀ (norm_nonneg _) h1.le).1 ?_
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        hw, hu1, mul_one, Real.norm_eq_abs, sq_abs, Real.norm_two]
      ring
    change ‖(1 + ‖w‖ ^ 2)⁻¹ • ((1 - ‖w‖ ^ 2) • (u s : EuclideanSpace ℝ (Fin (j + 2))) +
      (2 : ℝ) • w)‖ = 1
    rw [norm_smul, norm_inv, Real.norm_of_nonneg h1.le, h2, inv_mul_cancel₀ h1.ne']
  have hτz (p : sphereGraphComplement u) :
      τ (p.1.1, zc p.1) = (p.1.2 : EuclideanSpace ℝ (Fin (j + 2))) := by
    set v : EuclideanSpace ℝ (Fin (j + 2)) := (u p.1.1 : EuclideanSpace ℝ (Fin (j + 2))) with hv
    set t : EuclideanSpace ℝ (Fin (j + 2)) := (p.1.2 : EuclideanSpace ℝ (Fin (j + 2))) with ht
    set c := ⟪v, t⟫ with hc
    have h1 : 0 < 1 + c := hpos p
    have ht1 : ‖t‖ = 1 := mem_sphere_zero_iff_norm.1 p.1.2.2
    have h2 : ‖t - c • v‖ ^ 2 = 1 - c ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, ← hc, norm_smul,
        Real.norm_eq_abs, hv, hu1, mul_one, sq_abs, ht1]
      ring
    have h3 : ‖zc p.1‖ ^ 2 = (1 - c) / (1 + c) := by
      change ‖(1 + c)⁻¹ • (t - c • v)‖ ^ 2 = _
      rw [norm_smul, mul_pow, h2, Real.norm_eq_abs, sq_abs]
      field_simp
      ring
    change (1 + ‖zc p.1‖ ^ 2)⁻¹ • ((1 - ‖zc p.1‖ ^ 2) • v + (2 : ℝ) • ((1 + c)⁻¹ • (t - c • v))) = t
    have h4 : 1 - (1 - c) / (1 + c) = 2 * c / (1 + c) := by
      field_simp
      ring
    have h5 : 1 + (1 - c) / (1 + c) = 2 / (1 + c) := by
      field_simp
      ring
    have h6 : (2 * c / (1 + c)) • v + (2 : ℝ) • ((1 + c)⁻¹ • (t - c • v)) = (2 / (1 + c)) • t := by
      rw [smul_smul, show 2 * (1 + c)⁻¹ = 2 / (1 + c) from (div_eq_mul_inv _ _).symm,
        show 2 * c / (1 + c) = (2 / (1 + c)) * c by ring, mul_smul, smul_sub]
      abel
    rw [h3, h4, h5, h6, smul_smul, inv_mul_cancel₀ (div_ne_zero two_ne_zero h1.ne'), one_smul]
  have hzτ (s) (w : EuclideanSpace ℝ (Fin (j + 2)))
      (hw : ⟪(u s : EuclideanSpace ℝ (Fin (j + 2))), w⟫ = 0) (t : HandleSphere (j + 2))
      (ht : (t : EuclideanSpace ℝ (Fin (j + 2))) = τ (s, w)) : zc (s, t) = w := by
    set v : EuclideanSpace ℝ (Fin (j + 2)) := (u s : EuclideanSpace ℝ (Fin (j + 2))) with hv
    have h1 : (0 : ℝ) < 1 + ‖w‖ ^ 2 := by positivity
    have h2 : ⟪v, τ (s, w)⟫ = (1 + ‖w‖ ^ 2)⁻¹ * (1 - ‖w‖ ^ 2) := by
      change ⟪v, (1 + ‖w‖ ^ 2)⁻¹ • ((1 - ‖w‖ ^ 2) • v + (2 : ℝ) • w)⟫ = _
      rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        hw, real_inner_self_eq_norm_sq, hv, hu1, one_pow, mul_one, mul_zero, add_zero]
    have h3 : 1 + ⟪v, τ (s, w)⟫ = 2 * (1 + ‖w‖ ^ 2)⁻¹ := by
      rw [h2]
      field_simp
      ring
    have h4 : τ (s, w) - ⟪v, τ (s, w)⟫ • v = (2 * (1 + ‖w‖ ^ 2)⁻¹) • w := by
      rw [h2]
      change (1 + ‖w‖ ^ 2)⁻¹ • ((1 - ‖w‖ ^ 2) • v + (2 : ℝ) • w) -
        ((1 + ‖w‖ ^ 2)⁻¹ * (1 - ‖w‖ ^ 2)) • v = _
      rw [smul_add, smul_smul, smul_smul, add_sub_cancel_left, mul_comm]
    change (1 + ⟪v, (t : EuclideanSpace ℝ (Fin (j + 2)))⟫)⁻¹ •
      ((t : EuclideanSpace ℝ (Fin (j + 2))) - ⟪v, (t : EuclideanSpace ℝ (Fin (j + 2)))⟫ • v) = w
    rw [ht, h3, h4, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero (inv_ne_zero h1.ne')),
      one_smul]
  have hEinj : Injective E := by
    intro p p' h
    have h1 : H (q p) = H (q p') := by rw [hHq, hHq, h]
    have h2 := hNinj (hN''N (hqN p).1) (hN''N (hqN p').1) h1
    have hs : p.1.1 = p'.1.1 := (Prod.ext_iff.1 h2).1
    have hz : zc p.1 = zc p'.1 := by
      have h3 := congrArg ρ.symm (Prod.ext_iff.1 h2).2
      rwa [show ρ.symm (ρ (zc p.1)) = zc p.1 from ρ.left_inv (mem_univ _),
        show ρ.symm (ρ (zc p'.1)) = zc p'.1 from ρ.left_inv (mem_univ _)] at h3
    refine Subtype.ext (Prod.ext hs (Subtype.ext ?_))
    rw [← hτz p, ← hτz p', hs, hz]
  have hEo : IsOpenMap E := by
    intro O hO
    set Ñ : Set (HandleSphere (j + 2) × EuclideanSpace ℝ (Fin (j + 2))) :=
      {x | ‖x.2‖ < ε} with hÑ
    have hÑo : IsOpen Ñ := isOpen_lt (continuous_snd.norm) continuous_const
    set πw : HandleSphere (j + 2) × EuclideanSpace ℝ (Fin (j + 2)) →
        EuclideanSpace ℝ (Fin (j + 2)) := fun x =>
      x.2 - ⟪(u x.1 : EuclideanSpace ℝ (Fin (j + 2))), x.2⟫ •
        (u x.1 : EuclideanSpace ℝ (Fin (j + 2))) with hπw
    have hπu (x) : ⟪(u x.1 : EuclideanSpace ℝ (Fin (j + 2))), πw x⟫ = 0 := by
      change ⟪(u x.1 : EuclideanSpace ℝ (Fin (j + 2))), x.2 - _⟫ = 0
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu1, one_pow,
        mul_one, sub_self]
    have hπn (x) : ‖πw x‖ ≤ ‖x.2‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      have h1 : ‖x.2‖ ^ 2 = ‖πw x‖ ^ 2 +
          ⟪(u x.1 : EuclideanSpace ℝ (Fin (j + 2))), x.2⟫ ^ 2 := by
        have h2 : x.2 = πw x + ⟪(u x.1 : EuclideanSpace ℝ (Fin (j + 2))), x.2⟫ •
            (u x.1 : EuclideanSpace ℝ (Fin (j + 2))) := (sub_add_cancel _ _).symm
        conv_lhs => rw [h2]
        have hp : ⟪πw x, (u x.1 : EuclideanSpace ℝ (Fin (j + 2)))⟫ = 0 := by
          rw [real_inner_comm]
          exact hπu x
        rw [norm_add_sq_real, real_inner_smul_right, hp, mul_zero, mul_zero,
          add_zero, norm_smul, hu1, mul_one, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg ⟪(u x.1 : EuclideanSpace ℝ (Fin (j + 2))), x.2⟫]
    set τ' : HandleSphere (j + 2) × EuclideanSpace ℝ (Fin (j + 2)) →
        EuclideanSpace ℝ (Fin (j + 2)) := fun x => τ (x.1, ρ.symm (πw x)) with hτ'
    have hτ'n (x) (hx : x ∈ Ñ) : ‖τ' x‖ = 1 :=
      hτn _ _ (hρsu _ _ (lt_of_le_of_lt (hπn x) hx) (hπu x))
    have hπc : Continuous πw := by
      have h1 : Continuous fun x : HandleSphere (j + 2) × EuclideanSpace ℝ (Fin (j + 2)) =>
          (u x.1 : EuclideanSpace ℝ (Fin (j + 2))) := hcu.comp continuous_fst
      exact continuous_snd.sub ((h1.inner continuous_snd).fun_smul h1)
    have hτ'c : ContinuousOn τ' Ñ := by
      have h1 : ContinuousOn (fun x => ρ.symm (πw x)) Ñ :=
        ρ.contMDiffOn_invFun.continuousOn.comp hπc.continuousOn fun x hx =>
          mem_ball_zero_iff.2 (lt_of_le_of_lt (hπn x) hx)
      have h2 : ContinuousOn (fun x : HandleSphere (j + 2) × EuclideanSpace ℝ (Fin (j + 2)) =>
          (u x.1 : EuclideanSpace ℝ (Fin (j + 2)))) Ñ := (hcu.comp continuous_fst).continuousOn
      have h3 := h1.norm.pow 2
      exact ((continuousOn_const.add h3).inv₀ fun x _ =>
        (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne').smul
          (((continuousOn_const.sub h3).smul h2).add (h1.const_smul (2 : ℝ)))
    obtain ⟨O', hO', hO'O⟩ := isOpen_induced_iff.1 hO
    set Õ : Set (HandleSphere (j + 2) × EuclideanSpace ℝ (Fin (j + 2))) :=
      Ñ ∩ {x | ∃ t : HandleSphere (j + 2), (t : EuclideanSpace ℝ (Fin (j + 2))) = τ' x ∧
        (x.1, t) ∈ O'} with hÕ
    have hÕo : IsOpen Õ := by
      refine isOpen_iff_mem_nhds.2 fun x hx => ?_
      obtain ⟨hxÑ, t, ht, htO⟩ := hx
      obtain ⟨A₁, B₁, hA₁, hB₁, hxA, htB, hAB₁⟩ := isOpen_prod_iff.1 hO' x.1 t htO
      obtain ⟨B₂, hB₂, hB₂B⟩ := isOpen_induced_iff.1 hB₁
      have h1 : ∀ᶠ y in 𝓝 x, y ∈ Ñ := hÑo.mem_nhds hxÑ
      have h2 : ∀ᶠ y in 𝓝 x, τ' y ∈ B₂ := by
        refine (hτ'c.continuousAt (hÑo.mem_nhds hxÑ)).preimage_mem_nhds (hB₂.mem_nhds ?_)
        rw [← ht]
        rw [← hB₂B] at htB
        exact htB
      have h3 : ∀ᶠ y in 𝓝 x, y.1 ∈ A₁ :=
        continuous_fst.continuousAt.preimage_mem_nhds (hA₁.mem_nhds hxA)
      filter_upwards [h1, h2, h3] with y hy₁ hy₂ hy₃
      have hy1 := hτ'n y hy₁
      refine ⟨hy₁, ⟨τ' y, mem_sphere_zero_iff_norm.2 hy1⟩, rfl, hAB₁ ⟨hy₃, ?_⟩⟩
      rw [← hB₂B]
      exact hy₂
    have hHo : IsOpen (H '' Õ) := by
      refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      have hx' : x ∈ W := (hgood x.1 x.2 hx.1).2
      obtain ⟨Φ, hxΦ, heq⟩ := hx'
      have h1 : IsOpen (Φ '' (Φ.source ∩ Õ)) :=
        Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source (Φ.open_source.inter hÕo)
          inter_subset_left
      refine mem_of_superset (h1.mem_nhds ⟨x, ⟨hxΦ, hx⟩, (heq hxΦ).symm⟩) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨y, hy.2, heq hy.1⟩
    have himg : E '' O = (fun x => (x, (0 : ℝ))) ⁻¹' (H '' Õ) := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨q p, ⟨hρn _, p.1.2, ?_, ?_⟩, hHq p⟩
        · have hπq : πw (q p) = ρ (zc p.1) := by
            change ρ (zc p.1) - ⟪(u p.1.1 : EuclideanSpace ℝ (Fin (j + 2))), ρ (zc p.1)⟫ •
              (u p.1.1 : EuclideanSpace ℝ (Fin (j + 2))) = ρ (zc p.1)
            rw [hρu _ _ (hzcu p.1), zero_smul, sub_zero]
          change _ = τ (p.1.1, ρ.symm (πw (q p)))
          rw [hπq, show ρ.symm (ρ (zc p.1)) = zc p.1 from ρ.left_inv (mem_univ _), hτz]
        · rw [← hO'O] at hp
          exact hp
      · rintro ⟨y, ⟨hyÑ, t, ht, htO⟩, hy⟩
        have h0 : ⟪(u y.1 : EuclideanSpace ℝ (Fin (j + 2))), y.2⟫ = 0 := (Prod.ext_iff.1 hy).2
        have hπy : πw y = y.2 := by
          change y.2 - ⟪(u y.1 : EuclideanSpace ℝ (Fin (j + 2))), y.2⟫ •
            (u y.1 : EuclideanSpace ℝ (Fin (j + 2))) = y.2
          rw [h0, zero_smul, sub_zero]
        have hw0 : ⟪(u y.1 : EuclideanSpace ℝ (Fin (j + 2))), ρ.symm y.2⟫ = 0 :=
          hρsu _ _ hyÑ h0
        have ht' : (t : EuclideanSpace ℝ (Fin (j + 2))) = τ (y.1, ρ.symm y.2) := by
          rw [ht]
          change τ (y.1, ρ.symm (πw y)) = _
          rw [hπy]
        have hmem : (y.1, t) ∈ sphereGraphComplement u := by
          intro h
          change (t : EuclideanSpace ℝ (Fin (j + 2))) =
            -(u y.1 : EuclideanSpace ℝ (Fin (j + 2))) at h
          have h1 : ⟪(u y.1 : EuclideanSpace ℝ (Fin (j + 2))), τ (y.1, ρ.symm y.2)⟫ = -1 := by
            rw [← ht', h, inner_neg_right, real_inner_self_eq_norm_sq, hu1, one_pow]
          change ⟪(u y.1 : EuclideanSpace ℝ (Fin (j + 2))), (1 + ‖ρ.symm y.2‖ ^ 2)⁻¹ •
            ((1 - ‖ρ.symm y.2‖ ^ 2) • (u y.1 : EuclideanSpace ℝ (Fin (j + 2))) +
              (2 : ℝ) • ρ.symm y.2)⟫ = -1 at h1
          rw [real_inner_smul_right, inner_add_right, real_inner_smul_right,
            real_inner_smul_right, hw0, real_inner_self_eq_norm_sq, hu1, one_pow, mul_one,
            mul_zero, add_zero] at h1
          have h2 : (0 : ℝ) < 1 + ‖ρ.symm y.2‖ ^ 2 := by positivity
          rw [inv_mul_eq_iff_eq_mul₀ h2.ne'] at h1
          linarith
        refine ⟨⟨(y.1, t), hmem⟩, hO'O ▸ htO, ?_⟩
        have hq' : q ⟨(y.1, t), hmem⟩ = y := by
          refine Prod.ext rfl ?_
          change ρ (zc (y.1, t)) = y.2
          rw [hzτ y.1 (ρ.symm y.2) hw0 t ht']
          exact ρ.right_inv (mem_ball_zero_iff.2 hyÑ)
        change (H (q ⟨(y.1, t), hmem⟩)).1 = x
        rw [hq', hy]
    rw [himg]
    exact hHo.preimage (continuous_id.prodMk continuous_const)
  refine ⟨⟨E, hEc⟩, IsOpenEmbedding.of_continuous_injective_isOpenMap hEc hEinj hEo, fun s => ?_⟩
  change (H (s, ρ (zc (s, u s)))).1 = D.lift s
  have h0 : zc (s, u s) = 0 := by
    change (_ : ℝ) • ((u s : EuclideanSpace ℝ (Fin (j + 2))) -
      ⟪(u s : EuclideanSpace ℝ (Fin (j + 2))), (u s : EuclideanSpace ℝ (Fin (j + 2)))⟫ •
        (u s : EuclideanSpace ℝ (Fin (j + 2)))) = 0
    rw [real_inner_self_eq_norm_sq, hu1, one_pow, one_smul, sub_self, smul_zero]
  rw [h0, hρ0, hH0]

end NormalData

end Novikov.HomotopySphere.EvenSurgery
