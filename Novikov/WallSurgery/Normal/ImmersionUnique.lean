module

public import Novikov.WallSurgery.Normal.ImmersionFrame
public import Novikov.WallSurgery.Normal.ImmersionInvariance
public import Novikov.WallSurgery.Immersion.Classification
public import Novikov.PositiveDeterminantPath
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section

noncomputable section

open Set Function Metric Topology Module unitInterval
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Normal

universe u v

open SmoothCobordism (closedModel CompactManifold HandleSphere)

variable {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {k q m n r s j j' J : ℕ}

abbrev CoreDomain (q m r s j : ℕ) :=
  (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) × (Fin r → ℝ) × (Fin s → ℝ) ×
    (Fin j → ℝ)

def padCore (θ : (Fin J → ℝ) ≃L[ℝ] (Fin j → ℝ) × (Fin j' → ℝ)) (M : CoreMap n q m r s j) :
    CoreMap n q m r s J :=
  let π₁ : CoreDomain q m r s J →L[ℝ] CoreDomain q m r s j :=
    (ContinuousLinearMap.id ℝ _).prodMap ((ContinuousLinearMap.id ℝ _).prodMap
      ((ContinuousLinearMap.id ℝ _).prodMap
        (ContinuousLinearMap.fst ℝ _ _ ∘L θ.toContinuousLinearMap)))
  let π₂ : CoreDomain q m r s J →L[ℝ] (Fin j' → ℝ) :=
    ContinuousLinearMap.snd ℝ _ _ ∘L θ.toContinuousLinearMap ∘L ContinuousLinearMap.snd ℝ _ _ ∘L
      ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _
  let N : CoreDomain q m r s J →L[ℝ] (Fin n → ℝ) × (Fin r → ℝ) × (Fin s → ℝ) × ℝ × (Fin j → ℝ) :=
    M ∘L π₁
  let t := ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin s → ℝ) × ℝ × (Fin j → ℝ)) ∘L
    ContinuousLinearMap.snd ℝ (Fin n → ℝ) _ ∘L N
  (ContinuousLinearMap.fst ℝ _ _ ∘L N).prod
    ((ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _ ∘L N).prod
      ((ContinuousLinearMap.fst ℝ _ _ ∘L t).prod
        ((ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _ ∘L t).prod
          (θ.symm.toContinuousLinearMap ∘L
            (ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _ ∘L t).prod π₂))))

theorem padCore_apply (θ : (Fin J → ℝ) ≃L[ℝ] (Fin j → ℝ) × (Fin j' → ℝ))
    (M : CoreMap n q m r s j) (h : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)))
    (η : Fin r → ℝ) (c : Fin s → ℝ) (d : Fin J → ℝ) :
    padCore θ M (h, η, c, d) =
      let a := M (h, η, c, (θ d).1)
      (a.1, a.2.1, a.2.2.1, a.2.2.2.1, θ.symm (a.2.2.2.2, (θ d).2)) := rfl

theorem bijective_padCore (θ : (Fin J → ℝ) ≃L[ℝ] (Fin j → ℝ) × (Fin j' → ℝ))
    {M : CoreMap n q m r s j} (hM : Bijective M) : Bijective (padCore θ M) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨h, η, c, d⟩ ⟨h', η', c', d'⟩ e
    rw [padCore_apply, padCore_apply] at e
    simp only [Prod.mk.injEq] at e
    obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := e
    have e₆ := θ.symm.injective e₅
    simp only [Prod.mk.injEq] at e₆
    have e₇ := hM.injective (show M (h, η, c, (θ d).1) = M (h', η', c', (θ d').1) from
      Prod.ext e₁ (Prod.ext e₂ (Prod.ext e₃ (Prod.ext e₄ e₆.1))))
    simp only [Prod.mk.injEq] at e₇
    obtain ⟨f₁, f₂, f₃, f₄⟩ := e₇
    rw [f₁, f₂, f₃, θ.injective (Prod.ext f₄ e₆.2)]
  · rintro ⟨u, v, c, ρ, d⟩
    obtain ⟨⟨h, η, c₁, a⟩, ha⟩ := hM.surjective (u, v, c, ρ, (θ d).1)
    refine ⟨(h, η, c₁, θ.symm (a, (θ d).2)), ?_⟩
    rw [padCore_apply]
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    rw [ha]
    simp only [Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply]

theorem continuous_padCore {Z : Type*} [TopologicalSpace Z]
    (θ : (Fin J → ℝ) ≃L[ℝ] (Fin j → ℝ) × (Fin j' → ℝ)) {M : Z → CoreMap n q m r s j}
    (hM : Continuous M) : Continuous fun z => padCore θ (M z) := by
  refine continuous_clm_apply.2 fun x => ?_
  obtain ⟨h, η, c, d⟩ := x
  have h1 : Continuous fun z => M z (h, η, c, (θ d).1) := hM.clm_apply continuous_const
  exact h1.fst.prodMk (h1.snd.fst.prodMk (h1.snd.snd.fst.prodMk (h1.snd.snd.snd.fst.prodMk
    (θ.symm.continuous.comp (h1.snd.snd.snd.snd.prodMk continuous_const)))))

theorem joined_of_det_pos {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (M N : E →L[ℝ] F) (hM : Bijective M) (hN : Bijective N)
    (hd : 0 < LinearMap.det
      (((LinearEquiv.ofBijective M.toLinearMap hM).symm.toLinearMap) ∘ₗ N.toLinearMap)) :
    Joined (⟨M, hM⟩ : {f : E →L[ℝ] F // Bijective f}) ⟨N, hN⟩ := by
  set e := LinearEquiv.ofBijective M.toLinearMap hM with he
  set b := Module.finBasis ℝ E with hb
  set T : E →ₗ[ℝ] E := e.symm.toLinearMap ∘ₗ N.toLinearMap with hT
  set A := LinearMap.toMatrix b b T with hA
  have hAd : 0 < A.det := by
    rw [hA, LinearMap.det_toMatrix]
    exact hd
  obtain ⟨γ, hγ⟩ := Novikov.joinedIn_one_of_det_pos A hAd
  set L : unitInterval → (E →ₗ[ℝ] E) := fun t => Matrix.toLin b b (γ t) with hL
  have hLb : ∀ t, Bijective (L t) := fun t => by
    have h1 : LinearMap.det (L t) ≠ 0 := by
      rw [hL, LinearMap.det_toLin]
      exact hγ t
    have h2 := ((LinearMap.equivOfDetNeZero (L t) h1)).bijective
    exact h2
  set Γ : unitInterval → (E →L[ℝ] F) := fun t =>
    M ∘L LinearMap.toContinuousLinearMap (L t) with hΓ
  have hΓc : Continuous Γ := by
    refine continuous_clm_apply.2 fun x => ?_
    have h1 : Continuous fun t => L t x := by
      have e1 : (fun t => L t x) = fun t => ∑ i, (Matrix.mulVec (γ t) (b.repr x)) i • b i := by
        funext t
        rw [hL, Matrix.toLin_apply]
      rw [e1]
      refine continuous_finsetSum _ fun i _ => Continuous.smul ?_ continuous_const
      exact (continuous_apply i).comp (γ.continuous.matrix_mulVec continuous_const)
    exact M.continuous.comp h1
  refine ⟨{ toFun := fun t => ⟨Γ t, hM.comp (hLb t)⟩
            continuous_toFun := hΓc.subtype_mk _
            source' := Subtype.ext ?_
            target' := Subtype.ext ?_ }⟩
  · refine ContinuousLinearMap.ext fun x => ?_
    change M (Matrix.toLin b b (γ 0) x) = M x
    rw [γ.source, Matrix.toLin_one]
    rfl
  · refine ContinuousLinearMap.ext fun x => ?_
    change M (Matrix.toLin b b (γ 1) x) = N x
    rw [γ.target, hA, Matrix.toLin_toMatrix]
    change e (e.symm (N x)) = N x
    rw [e.apply_symm_apply]

theorem joined_curry {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : unitInterval → Y → Z) (hf : Continuous fun p : unitInterval × Y => f p.1 p.2)
    (g₀ g₁ : C(Y, Z)) (h0 : ∀ y, f 0 y = g₀ y) (h1 : ∀ y, f 1 y = g₁ y) : Joined g₀ g₁ := by
  let K : C(unitInterval, C(Y, Z)) := ContinuousMap.curry ⟨_, hf⟩
  exact ⟨{ toContinuousMap := K
           source' := ContinuousMap.ext h0
           target' := ContinuousMap.ext h1 }⟩

theorem coreOfGerm_comp
    (e : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) (L : GermMap ξ n q m s j)
    (ρ : (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)))) :
    coreOfGerm e (L ∘L (ρ.prodCongr (ContinuousLinearEquiv.refl ℝ
        ((Fin ξ.amb → ℝ) × (Fin (s + j) → ℝ)))).toContinuousLinearMap) =
      coreOfGerm e L ∘L (ρ.prodCongr (ContinuousLinearEquiv.refl ℝ
        ((Fin ξ.rank → ℝ) × (Fin s → ℝ) × (Fin j → ℝ)))).toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨h, η, c, d⟩ := x
  rfl

section Main

variable {P : NormalMap.{u} ξ (k + 1)}

theorem regularHomotopic_of_det_pos (h : q + m = k + 1) (hm : 1 ≤ m)
    {f g : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → P.manifold}
    (hf : IsTubeImmersion P.manifold f) (hg : IsTubeImmersion P.manifold g)
    (S : C(unitInterval × HandleSphere q, P.manifold))
    (D : C(unitInterval × closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, X))
    (hS0 : ∀ z, S (0, z) = f (z, 0)) (hS1 : ∀ z, S (1, z) = g (z, 0))
    (hD : ∀ t z, D (t, sphereToBall z) = P.map (S (t, z))) {j₁ j₂ : ℕ}
    (L₁ : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1,
      Germ ξ (k + 1) q m P.stab j₁ (id : X → X)))
    (L₂ : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1,
      Germ ξ (k + 1) q m P.stab j₂ (id : X → X)))
    (hL₁ : ∀ x, (L₁ x).1.1 = D (0, x)) (hL₂ : ∀ x, (L₂ x).1.1 = D (1, x))
    (hb₁ : ∀ z, (L₁ (sphereToBall z)).1.2 = tubeGerm (P.framing.stabilize j₁) f z)
    (hb₂ : ∀ z, (L₂ (sphereToBall z)).1.2 = tubeGerm (P.framing.stabilize j₂) g z)
    (e : C(unitInterval × closedBall (0 : EuclideanSpace ℝ (Fin q)) 1,
      (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)))
    (p : C(unitInterval × closedBall (0 : EuclideanSpace ℝ (Fin q)) 1,
      (Fin ξ.amb → ℝ) →L[ℝ] (Fin ξ.rank → ℝ)))
    (hep : ∀ w, IsFibreFrame (ξ.proj (D w)) (e w) (p w))
    (N₁ N₂ : CoreMap (k + 1) q m ξ.rank P.stab (j₁ + j₂))
    (hN₁ : N₁ = padCore (appendStab j₁ j₂).symm (coreOfGerm
      (e (0, ⟨0, mem_closedBall_self zero_le_one⟩))
      (L₁ ⟨0, mem_closedBall_self zero_le_one⟩).1.2))
    (hN₂ : N₂ = padCore ((appendStab j₁ j₂).symm.trans
        (ContinuousLinearEquiv.prodComm ℝ (Fin j₁ → ℝ) (Fin j₂ → ℝ))) (coreOfGerm
      (e (1, ⟨0, mem_closedBall_self zero_le_one⟩))
      (L₂ ⟨0, mem_closedBall_self zero_le_one⟩).1.2))
    (hN₁b : Bijective N₁) (hN₂b : Bijective N₂)
    (hdet : 0 < LinearMap.det
      ((LinearEquiv.ofBijective N₁.toLinearMap hN₁b).symm.toLinearMap ∘ₗ N₂.toLinearMap)) :
    RegularHomotopic f g := by
  set F := P.framing with hF
  set c₀ : closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
    with hc₀
  set σ₁ := (appendStab j₁ j₂).symm with hσ₁
  set σ₂ := (appendStab j₁ j₂).symm.trans
    (ContinuousLinearEquiv.prodComm ℝ (Fin j₁ → ℝ) (Fin j₂ → ℝ)) with hσ₂
  obtain ⟨H, hH0, hHi⟩ := exists_inward_push P.manifold
  have hint : ∀ {g₀ : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → P.manifold},
      IsTubeImmersion P.manifold g₀ → ∀ x, g₀ x ∈ (manifoldModel (k + 1)).interior P.manifold := by
    intro g₀ h₀ x
    obtain ⟨g', hg', -⟩ := exists_interiorLift (V := P.manifold) h₀
    rw [← hg']
    exact (g' x).2
  set χ : unitInterval → unitInterval := fun t => min t (unitInterval.symm t) with hχ
  have hχc : Continuous χ := continuous_id.min unitInterval.continuous_symm
  have hχ0 : χ 0 = 0 := min_eq_left (unitInterval.nonneg _)
  have hχ1 : χ 1 = 0 := by
    change min (1 : unitInterval) (unitInterval.symm 1) = 0
    rw [unitInterval.symm_one]
    exact min_eq_right (unitInterval.nonneg _)
  set B : unitInterval × unitInterval × HandleSphere q → P.manifold := fun w =>
    H (w.1 * χ w.2.1, S w.2) with hB
  have hBc : Continuous B := H.continuous.comp ((continuous_fst.mul
    (hχc.comp (continuous_fst.comp continuous_snd))).prodMk (S.continuous.comp continuous_snd))
  have hBint : ∀ (t : unitInterval) (z : HandleSphere q),
      B (1, t, z) ∈ (manifoldModel (k + 1)).interior P.manifold := by
    intro t z
    refine hHi _ _ ?_
    rw [one_mul]
    by_cases h0 : χ t = 0
    · right
      have h1 : t = 0 ∨ t = 1 := by
        have h2 : min t (unitInterval.symm t) = 0 := h0
        rcases min_choice t (unitInterval.symm t) with h3 | h3
        · exact Or.inl (h3.symm.trans h2)
        · have h4 : unitInterval.symm t = 0 := h3.symm.trans h2
          exact Or.inr (unitInterval.symm_eq_zero.1 h4)
      rcases h1 with h1 | h1
      · rw [h1, hS0]
        exact hint hf _
      · rw [h1, hS1]
        exact hint hg _
    · exact Or.inl h0
  set Pr : C(unitInterval × (unitInterval × HandleSphere q), (Fin ξ.amb → ℝ) →L[ℝ]
      (Fin ξ.amb → ℝ)) := ⟨fun w => ξ.proj (P.map (B w)),
    ξ.proj.continuous.comp (P.map.continuous.comp hBc)⟩ with hPr
  set sph : C(unitInterval × HandleSphere q,
      unitInterval × closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) :=
    ⟨fun w => (w.1, sphereToBall w.2), continuous_fst.prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _)⟩ with hsph
  have hfr0 : ∀ w : unitInterval × HandleSphere q,
      IsFibreFrame (Pr (0, w)) (e.comp sph w) (p.comp sph w) := by
    intro w
    have h1 : Pr (0, w) = ξ.proj (D (sph w)) := by
      change ξ.proj (P.map (H (0 * χ w.1, S w))) = ξ.proj (D (w.1, sphereToBall w.2))
      rw [zero_mul, hH0, hD]
    rw [h1]
    exact hep (sph w)
  obtain ⟨E, Ep, hE, hE0, -⟩ := exists_fibreFrame_extension Pr (fun w => ξ.idem _)
    (e.comp sph) (p.comp sph) hfr0
  have hpad₁ : ∀ (e₀ : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) (z : HandleSphere q),
      padCore σ₁ (coreOfGerm e₀ (tubeGerm (F.stabilize j₁) f z)) =
        tubeCore F e₀ f z (j₁ + j₂) := by
    intro e₀ z
    refine ContinuousLinearMap.ext fun x => ?_
    obtain ⟨h', η, c, d⟩ := x
    have h1 := tubeCore_apply F e₀ f z j₁ h' η c (σ₁ d).1
    change coreOfGerm e₀ (tubeGerm (F.stabilize j₁) f z) (h', η, c, (σ₁ d).1) = _ at h1
    rw [padCore_apply, h1, tubeCore_apply]
    dsimp only
    rw [Prod.mk.eta, σ₁.symm_apply_apply]
    rfl
  have hpad₂ : ∀ (e₀ : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) (z : HandleSphere q),
      padCore σ₂ (coreOfGerm e₀ (tubeGerm (F.stabilize j₂) g z)) =
        tubeCore F e₀ g z (j₁ + j₂) := by
    intro e₀ z
    refine ContinuousLinearMap.ext fun x => ?_
    obtain ⟨h', η, c, d⟩ := x
    have h1 := tubeCore_apply F e₀ g z j₂ h' η c (σ₂ d).1
    change coreOfGerm e₀ (tubeGerm (F.stabilize j₂) g z) (h', η, c, (σ₂ d).1) = _ at h1
    rw [padCore_apply, h1, tubeCore_apply]
    dsimp only
    rw [Prod.mk.eta, σ₂.symm_apply_apply]
    rfl
  have htc : ∀ {g₀ : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → P.manifold},
      IsTubeImmersion P.manifold g₀ → ∀ {Z : Type} [TopologicalSpace Z]
        (e₀ : Z → (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) (y : Z → HandleSphere q),
        Continuous e₀ → Continuous y →
          Continuous fun z => tubeCore F (e₀ z) g₀ (y z) (j₁ + j₂) := by
    intro g₀ h₀ Z _ e₀ y he hy
    have h1 : ContMDiff (tubeModel q m) (manifoldModel (k + 1)) ∞ g₀ := h₀.contMDiff
    have h2 : Continuous fun w : Unit × TangentBundle (tubeModel q m)
        (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) =>
        tangentMap (tubeModel q m) (manifoldModel (k + 1)) g₀ w.2 :=
      (h1.continuous_tangentMap (by simp)).comp continuous_snd
    have h3 := (continuous_tubeGerm (F.stabilize (j₁ + j₂)) (A := Unit) (G := fun _ => g₀) h2
      (a := fun _ : Z => ()) continuous_const hy).2
    exact continuous_coreOfGerm he h3
  set Core := {M : CoreMap (k + 1) q m ξ.rank P.stab (j₁ + j₂) // Bijective M}
  have htb : ∀ {g₀ : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → P.manifold}
      (h₀ : IsTubeImmersion P.manifold g₀) (z : HandleSphere q) (y : X)
      (e₀ : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ))
      (p₀ : (Fin ξ.amb → ℝ) →L[ℝ] (Fin ξ.rank → ℝ)), IsFibreFrame (ξ.proj y) e₀ p₀ →
      y = P.map (g₀ (z, 0)) → Bijective (tubeCore F e₀ g₀ z (j₁ + j₂)) := by
    intro g₀ h₀ z y e₀ p₀ hfr hy
    subst hy
    exact bijective_coreOfGerm (isGoodGerm_tubeGerm (F.stabilize (j₁ + j₂)) h₀ z) hfr
  have hEfr : ∀ (θ t : unitInterval) (z : HandleSphere q),
      IsFibreFrame (ξ.proj (P.map (B (θ, t, z)))) (E (θ, t, z)) (Ep (θ, t, z)) :=
    fun θ t z => hE (θ, t, z)
  have hB0 : ∀ (θ : unitInterval) (z : HandleSphere q), B (θ, 0, z) = f (z, 0) := by
    intro θ z
    change H (θ * χ 0, S (0, z)) = _
    rw [hχ0, mul_zero, hH0, hS0]
  have hB1 : ∀ (θ : unitInterval) (z : HandleSphere q), B (θ, 1, z) = g (z, 0) := by
    intro θ z
    change H (θ * χ 1, S (1, z)) = _
    rw [hχ1, mul_zero, hH0, hS1]
  have scale : ∀ (l : unitInterval) (x : closedBall (0 : EuclideanSpace ℝ (Fin q)) 1),
      (1 - (l : ℝ)) • x.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 := by
    intro l x
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 l.2.2)]
    have h1 := mem_closedBall_zero_iff.1 x.2
    have h2 := l.2.1
    nlinarith [norm_nonneg x.1]
  set sc : unitInterval × HandleSphere q → closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 :=
    fun w => ⟨(1 - (w.1 : ℝ)) • (sphereToBall w.2).1, scale w.1 _⟩ with hsc
  have hscc : Continuous sc := ((continuous_const.sub
    (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp (continuous_snd : Continuous fun w : unitInterval ×
        HandleSphere q => w.2))).subtype_mk _
  have hsc0 : ∀ z, sc (0, z) = sphereToBall z := fun z => by
    refine Subtype.ext ?_
    change (1 - ((0 : unitInterval) : ℝ)) • (sphereToBall z).1 = _
    rw [Set.Icc.coe_zero, sub_zero, one_smul]
  have hsc1 : ∀ z, sc (1, z) = c₀ := fun z => by
    refine Subtype.ext ?_
    change (1 - ((1 : unitInterval) : ℝ)) • (sphereToBall z).1 = 0
    rw [Set.Icc.coe_one, sub_self, zero_smul]
  have hgc : ∀ {j : ℕ} (L : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1,
      Germ ξ (k + 1) q m P.stab j (id : X → X))), Continuous fun x => (L x).1.2 := fun L =>
    continuous_snd.comp (continuous_subtype_val.comp L.continuous)
  have hdisc₁ : ∀ x, Bijective (padCore σ₁ (coreOfGerm (e (0, x)) (L₁ x).1.2)) := fun x => by
    have h1 := hep (0, x)
    rw [← hL₁] at h1
    exact bijective_padCore _ (bijective_coreOfGerm (L₁ x).2 h1)
  have hdisc₂ : ∀ x, Bijective (padCore σ₂ (coreOfGerm (e (1, x)) (L₂ x).1.2)) := fun x => by
    have h1 := hep (1, x)
    rw [← hL₂] at h1
    exact bijective_padCore _ (bijective_coreOfGerm (L₂ x).2 h1)
  have hcontE : ∀ (t : unitInterval), Continuous fun w : unitInterval × HandleSphere q =>
      E (w.1, t, w.2) := fun t =>
    E.continuous.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  let A₀ : C(HandleSphere q, Core) := ⟨fun z => ⟨tubeCore F (E (1, 0, z)) f z (j₁ + j₂),
      htb hf z _ _ _ (hEfr 1 0 z) (by rw [hB0])⟩,
    (htc hf (fun z => E (1, 0, z)) id (E.continuous.comp (continuous_const.prodMk
      (continuous_const.prodMk continuous_id))) continuous_id).subtype_mk _⟩
  let A₁ : C(HandleSphere q, Core) := ⟨fun z => ⟨tubeCore F (E (0, 0, z)) f z (j₁ + j₂),
      htb hf z _ _ _ (hEfr 0 0 z) (by rw [hB0])⟩,
    (htc hf (fun z => E (0, 0, z)) id (E.continuous.comp (continuous_const.prodMk
      (continuous_const.prodMk continuous_id))) continuous_id).subtype_mk _⟩
  let K₁ : C(HandleSphere q, Core) := ContinuousMap.const _ ⟨N₁, hN₁b⟩
  let K₂ : C(HandleSphere q, Core) := ContinuousMap.const _ ⟨N₂, hN₂b⟩
  let A₂ : C(HandleSphere q, Core) := ⟨fun z => ⟨tubeCore F (E (0, 1, z)) g z (j₁ + j₂),
      htb hg z _ _ _ (hEfr 0 1 z) (by rw [hB1])⟩,
    (htc hg (fun z => E (0, 1, z)) id (E.continuous.comp (continuous_const.prodMk
      (continuous_const.prodMk continuous_id))) continuous_id).subtype_mk _⟩
  let A₃ : C(HandleSphere q, Core) := ⟨fun z => ⟨tubeCore F (E (1, 1, z)) g z (j₁ + j₂),
      htb hg z _ _ _ (hEfr 1 1 z) (by rw [hB1])⟩,
    (htc hg (fun z => E (1, 1, z)) id (E.continuous.comp (continuous_const.prodMk
      (continuous_const.prodMk continuous_id))) continuous_id).subtype_mk _⟩
  have e00 : ∀ z, E (0, 0, z) = e (0, sphereToBall z) := fun z => hE0 (0, z)
  have e01 : ∀ z, E (0, 1, z) = e (1, sphereToBall z) := fun z => hE0 (1, z)
  have J₁ : Joined A₀ A₁ := by
    refine joined_curry (fun l z => ⟨tubeCore F (E (unitInterval.symm l, 0, z)) f z (j₁ + j₂),
      htb hf z _ _ _ (hEfr _ 0 z) (by rw [hB0])⟩) ?_ A₀ A₁ (fun z => ?_) fun z => ?_
    · exact (htc hf (fun w : unitInterval × HandleSphere q => E (unitInterval.symm w.1, 0, w.2))
        Prod.snd (E.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
          (continuous_const.prodMk continuous_snd))) continuous_snd).subtype_mk _
    · refine Subtype.ext ?_
      change tubeCore F (E (unitInterval.symm 0, 0, z)) f z (j₁ + j₂) = _
      rw [unitInterval.symm_zero]
      rfl
    · refine Subtype.ext ?_
      change tubeCore F (E (unitInterval.symm 1, 0, z)) f z (j₁ + j₂) = _
      rw [unitInterval.symm_one]
      rfl
  have J₂ : Joined A₁ K₁ := by
    refine joined_curry (fun l z => ⟨padCore σ₁ (coreOfGerm (e (0, sc (l, z)))
      (L₁ (sc (l, z))).1.2), hdisc₁ _⟩) ?_ A₁ K₁ (fun z => ?_) fun z => ?_
    · refine (continuous_padCore _ (continuous_coreOfGerm ?_ ((hgc L₁).comp hscc))).subtype_mk _
      exact e.continuous.comp (continuous_const.prodMk hscc)
    · refine Subtype.ext ?_
      change padCore σ₁ (coreOfGerm (e (0, sc (0, z))) (L₁ (sc (0, z))).1.2) =
        tubeCore F (E (0, 0, z)) f z (j₁ + j₂)
      rw [hsc0, hb₁, e00]
      exact hpad₁ _ z
    · refine Subtype.ext ?_
      change padCore σ₁ (coreOfGerm (e (0, sc (1, z))) (L₁ (sc (1, z))).1.2) = N₁
      rw [hsc1, hN₁]
  have J₃ : Joined K₁ K₂ := by
    obtain ⟨γ⟩ := joined_of_det_pos N₁ N₂ hN₁b hN₂b hdet
    refine joined_curry (fun l _ => γ l) (γ.continuous.comp continuous_fst) K₁ K₂
      (fun _ => ?_) fun _ => ?_
    · exact γ.source
    · exact γ.target
  have J₄ : Joined K₂ A₂ := by
    refine joined_curry (fun l z => ⟨padCore σ₂ (coreOfGerm (e (1, sc (unitInterval.symm l, z)))
      (L₂ (sc (unitInterval.symm l, z))).1.2), hdisc₂ _⟩) ?_ K₂ A₂ (fun z => ?_) fun z => ?_
    · have hs : Continuous fun w : unitInterval × HandleSphere q =>
          sc (unitInterval.symm w.1, w.2) :=
        hscc.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
      refine (continuous_padCore _ (continuous_coreOfGerm ?_ ((hgc L₂).comp hs))).subtype_mk _
      exact e.continuous.comp (continuous_const.prodMk hs)
    · refine Subtype.ext ?_
      change padCore σ₂ (coreOfGerm (e (1, sc (unitInterval.symm 0, z)))
        (L₂ (sc (unitInterval.symm 0, z))).1.2) = N₂
      rw [unitInterval.symm_zero, hsc1, hN₂]
    · refine Subtype.ext ?_
      change padCore σ₂ (coreOfGerm (e (1, sc (unitInterval.symm 1, z)))
        (L₂ (sc (unitInterval.symm 1, z))).1.2) = tubeCore F (E (0, 1, z)) g z (j₁ + j₂)
      rw [unitInterval.symm_one, hsc0, hb₂, e01]
      exact hpad₂ _ z
  have J₅ : Joined A₂ A₃ := by
    refine joined_curry (fun l z => ⟨tubeCore F (E (l, 1, z)) g z (j₁ + j₂),
      htb hg z _ _ _ (hEfr _ 1 z) (by rw [hB1])⟩) ?_ A₂ A₃ (fun _ => rfl) fun _ => rfl
    exact (htc hg (fun w : unitInterval × HandleSphere q => E (w.1, 1, w.2)) Prod.snd
      (hcontE 1) continuous_snd).subtype_mk _
  obtain ⟨Γ⟩ := J₁.trans (J₂.trans (J₃.trans (J₄.trans J₅)))
  have hΓc : Continuous fun w : unitInterval × HandleSphere q => Γ w.1 w.2 :=
    ContinuousMap.continuous_uncurry_of_continuous ⟨fun t => Γ t, Γ.continuous⟩
  set M : C(unitInterval × HandleSphere q, CoreMap (k + 1) q m ξ.rank P.stab (j₁ + j₂)) :=
    ⟨fun w => (Γ w.1 w.2).1, continuous_subtype_val.comp hΓc⟩ with hM
  have hMb : ∀ w, Bijective (M w) := fun w => (Γ w.1 w.2).2
  obtain ⟨f', hf', hfi⟩ := exists_interiorLift (V := P.manifold) hf
  obtain ⟨g', hg', hgi⟩ := exists_interiorLift (V := P.manifold) hg
  let b : C(unitInterval × HandleSphere q, InteriorPart P.manifold) :=
    ⟨fun w => (⟨B (1, w), hBint w.1 w.2⟩ : interiorOpens P.manifold),
      (hBc.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let ee : C(unitInterval × HandleSphere q, (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) :=
    E.comp ⟨fun w => (1, w), continuous_const.prodMk continuous_id⟩
  let pp : C(unitInterval × HandleSphere q, (Fin ξ.amb → ℝ) →L[ℝ] (Fin ξ.rank → ℝ)) :=
    Ep.comp ⟨fun w => (1, w), continuous_const.prodMk continuous_id⟩
  have hbf : ∀ w, IsFibreFrame (ξ.proj (P.map (interiorVal (b w)))) (ee w) (pp w) :=
    fun w => hEfr 1 w.1 w.2
  let at_ (t : unitInterval) : C(HandleSphere q, unitInterval × HandleSphere q) :=
    ⟨fun z => (t, z), continuous_const.prodMk continuous_id⟩
  have hmono := homotopic_monoOfCore F (j₁ + j₂) b ee pp hbf M hMb
    (b.comp (at_ 0)) (b.comp (at_ 1)) (ee.comp (at_ 0)) (ee.comp (at_ 1))
    (pp.comp (at_ 0)) (pp.comp (at_ 1)) (fun z => hbf (0, z)) (fun z => hbf (1, z))
    (M.comp (at_ 0)) (M.comp (at_ 1)) (fun z => hMb (0, z)) (fun z => hMb (1, z))
    (fun _ => ⟨rfl, rfl, rfl⟩) fun _ => ⟨rfl, rfl, rfl⟩
  have hbf' : ∀ z, b (0, z) = f' (z, 0) := fun z => by
    have h1 : interiorVal (b (0, z)) = interiorVal (f' (z, 0)) :=
      (hB0 1 z).trans (congrFun hf' (z, 0)).symm
    exact Subtype.ext h1
  have hbg' : ∀ z, b (1, z) = g' (z, 0) := fun z => by
    have h1 : interiorVal (b (1, z)) = interiorVal (g' (z, 0)) :=
      (hB1 1 z).trans (congrFun hg' (z, 0)).symm
    exact Subtype.ext h1
  have hMf : ∀ z, M (0, z) = tubeCore F (ee (0, z)) (interiorVal ∘ f') z (j₁ + j₂) := fun z => by
    rw [hf']
    change (Γ 0 z).1 = _
    rw [Γ.source]
    rfl
  have hMg : ∀ z, M (1, z) = tubeCore F (ee (1, z)) (interiorVal ∘ g') z (j₁ + j₂) := fun z => by
    rw [hg']
    change (Γ 1 z).1 = _
    rw [Γ.target]
    rfl
  have h₀ := homotopic_stabilize_differential_monoOfCore F (j₁ + j₂) hfi (b.comp (at_ 0)) hbf'
    (ee.comp (at_ 0)) (pp.comp (at_ 0)) (fun z => hbf (0, z)) (M.comp (at_ 0))
    (fun z => hMb (0, z)) hMf
  have h₁ := homotopic_stabilize_differential_monoOfCore F (j₁ + j₂) hgi (b.comp (at_ 1)) hbg'
    (ee.comp (at_ 1)) (pp.comp (at_ 1)) (fun z => hbf (1, z)) (M.comp (at_ 1))
    (fun z => hMb (1, z)) hMg
  have hst : hfi.differential.StablyHomotopic hgi.differential :=
    ⟨⟨_, Nat.zero_le _, Nat.zero_le _, BundleMonomorphism.homotopic_trans h₀
      (BundleMonomorphism.homotopic_trans hmono (BundleMonomorphism.homotopic_symm h₁))⟩⟩
  have hreg := regularlyHomotopic_tube h (by omega) hfi hgi hst
  have := regularHomotopic_interiorVal_comp (V := P.manifold) h hreg
  rwa [hf', hg'] at this

end Main

theorem regularHomotopic_of_inImmersionClass (P : NormalMap.{u} ξ (k + 1)) (h : q + m = k + 1)
    (hm : 1 ≤ m) (α : SphereDatum P.map q)
    {f g : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → P.manifold}
    (hf : InImmersionClass P.framing α f) (hg : InImmersionClass P.framing α g) :
    RegularHomotopic f g ∨ RegularHomotopic (f ∘ Prod.map id (fibreReflection m)) g := by
  obtain ⟨hfi, β, hαβ, hsph, j₁, L₁, hL₁, hb₁⟩ := (inImmersionClass_iff_germ _ α f).1 hf
  obtain ⟨hgi, β', hαβ', hsph', j₂, L₂, hL₂, hb₂⟩ := (inImmersionClass_iff_germ _ α g).1 hg
  rcases isEmpty_or_nonempty (HandleSphere q) with hq | ⟨⟨s₀⟩⟩
  · left
    have e : g = f := funext fun x => (hq.false x.1).elim
    refine ⟨fun _ => f, rfl, e.symm, fun _ => hfi, ?_⟩
    exact continuous_of_const fun x => (hq.false x.2.proj.1).elim
  have hfr := (inImmersionClass_iff_germ _ α _).1 hf.comp_fibreReflection
  have hfri := hfr.1
  obtain ⟨S, D, hS0, hS1, hD0, hD1, hD⟩ := hαβ.symm.trans hαβ'
  have hSf : ∀ z, S (0, z) = f (z, 0) := fun z => (hS0 z).trans (hsph z)
  have hSg : ∀ z, S (1, z) = g (z, 0) := fun z => (hS1 z).trans (hsph' z)
  have hL₁' : ∀ x, (L₁ x).1.1 = D (0, x) := fun x => (hL₁ x).trans (hD0 x).symm
  have hL₂' : ∀ x, (L₂ x).1.1 = D (1, x) := fun x => (hL₂ x).trans (hD1 x).symm
  set c₀ : closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
    with hc₀
  have hsc : ∀ (w : unitInterval × (unitInterval × closedBall (0 : EuclideanSpace ℝ (Fin q)) 1)),
      (w.1 : ℝ) • w.2.2.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 := by
    intro w
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg w.1.2.1]
    have h1 := mem_closedBall_zero_iff.1 w.2.2.2
    have h2 := w.1.2.2
    nlinarith [norm_nonneg w.2.2.1, w.1.2.1]
  set K : C(unitInterval × (unitInterval × closedBall (0 : EuclideanSpace ℝ (Fin q)) 1),
      unitInterval × closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) :=
    ⟨fun w => (w.1 * w.2.1, ⟨(w.1 : ℝ) • w.2.2.1, hsc w⟩), (continuous_fst.mul
      (continuous_fst.comp continuous_snd)).prodMk
        (((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp
          (continuous_snd.comp continuous_snd))).subtype_mk _)⟩ with hK
  obtain ⟨e, p, hep⟩ := exists_fibreFrame_contractible (r := ξ.rank) K (0, c₀)
    (fun w => by
      refine Prod.ext (zero_mul _) (Subtype.ext ?_)
      change ((0 : unitInterval) : ℝ) • w.2.1 = 0
      rw [Set.Icc.coe_zero, zero_smul])
    (fun w => by
      refine Prod.ext (one_mul _) (Subtype.ext ?_)
      change ((1 : unitInterval) : ℝ) • w.2.1 = w.2.1
      rw [Set.Icc.coe_one, one_smul])
    (ξ.proj.comp D) (fun _ => ξ.idem _) (fun _ => ξ.finrank_range _)
  set N₁ := padCore (appendStab j₁ j₂).symm (coreOfGerm (e (0, c₀)) (L₁ c₀).1.2) with hN₁
  set N₂ := padCore ((appendStab j₁ j₂).symm.trans
    (ContinuousLinearEquiv.prodComm ℝ (Fin j₁ → ℝ) (Fin j₂ → ℝ)))
    (coreOfGerm (e (1, c₀)) (L₂ c₀).1.2) with hN₂
  have hfr₁ : IsFibreFrame (ξ.proj (L₁ c₀).1.1) (e (0, c₀)) (p (0, c₀)) := by
    rw [hL₁']
    exact hep (0, c₀)
  have hfr₂ : IsFibreFrame (ξ.proj (L₂ c₀).1.1) (e (1, c₀)) (p (1, c₀)) := by
    rw [hL₂']
    exact hep (1, c₀)
  have hN₁b : Bijective N₁ := bijective_padCore _ (bijective_coreOfGerm (L₁ c₀).2 hfr₁)
  have hN₂b : Bijective N₂ := bijective_padCore _ (bijective_coreOfGerm (L₂ c₀).2 hfr₂)
  set T := (LinearEquiv.ofBijective N₁.toLinearMap hN₁b).symm.toLinearMap ∘ₗ N₂.toLinearMap
    with hT
  have hTne : LinearMap.det T ≠ 0 := by
    have h2 : Bijective T := (LinearEquiv.ofBijective N₁.toLinearMap hN₁b).symm.bijective.comp hN₂b
    exact (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective T h2)).ne_zero
  rcases lt_or_gt_of_ne hTne with hneg | hpos
  swap
  · exact Or.inl (regularHomotopic_of_det_pos h hm hfi hgi S D hSf hSg hD L₁ L₂ hL₁' hL₂'
      hb₁ hb₂ e p hep N₁ N₂ rfl rfl hN₁b hN₂b hpos)
  right
  set R := (fibreReflection m).toContinuousLinearEquiv with hR
  set ρ : (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) :=
    (ContinuousLinearEquiv.refl ℝ _).prodCongr R with hρ
  set τ := ρ.prodCongr (ContinuousLinearEquiv.refl ℝ
    ((Fin ξ.amb → ℝ) × (Fin (P.stab + j₁) → ℝ))) with hτ
  have good : ∀ (y : X) (L : GermMap ξ (k + 1) q m P.stab j₁), IsGoodGerm y L →
      IsGoodGerm y (L.comp τ.toContinuousLinearMap) := fun y L hL => by
    refine ⟨fun h' w c => hL.apply_proj (ρ h') w c, fun _ _ => mem_univ _,
      fun a ha b hb e' => ?_, fun z _ => ?_⟩
    · exact τ.injective (hL.bijOn.injOn (x₁ := τ a) ha (x₂ := τ b) hb e')
    · obtain ⟨a, ha, e'⟩ := hL.bijOn.surjOn (mem_univ z)
      refine ⟨τ.symm a, ?_, ?_⟩
      · change ξ.proj y (τ (τ.symm a)).2.1 = (τ (τ.symm a)).2.1
        rw [τ.apply_symm_apply]
        exact ha
      · change L (τ (τ.symm a)) = z
        rw [τ.apply_symm_apply]
        exact e'
  have hc : Continuous fun x => (L₁ x).1 := continuous_subtype_val.comp L₁.continuous
  let L₁' : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1,
      Germ ξ (k + 1) q m P.stab j₁ (id : X → X)) :=
    ⟨fun x => ⟨((L₁ x).1.1, (L₁ x).1.2.comp τ.toContinuousLinearMap), good _ _ (L₁ x).2⟩,
      (hc.fst.prodMk (hc.snd.clm_comp continuous_const)).subtype_mk _⟩
  have htube : ∀ z, (L₁' (sphereToBall z)).1.2 =
      tubeGerm (P.framing.stabilize j₁) (f ∘ Prod.map id (fibreReflection m)) z := by
    intro z
    change (L₁ (sphereToBall z)).1.2.comp τ.toContinuousLinearMap = _
    rw [hb₁]
    set Δ : (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) ≃ₘ⟮tubeModel q m, tubeModel q m⟯
        (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) :=
      (Diffeomorph.refl (𝓡 (q - 1)) (HandleSphere q) ∞).prodCongr R.toDiffeomorph with hΔ
    have hn : ∀ h' : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)),
        tubeNormal (f ∘ Prod.map id (fibreReflection m)) z h' = tubeNormal f z (ρ h') :=
      fun h' => by
      have hDf : ∀ (a : EuclideanSpace ℝ (Fin (q - 1))) (b : EuclideanSpace ℝ (Fin (m + 1))),
          (show (EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ]
            (Fin (k + 1) → ℝ) from mfderiv (tubeModel q m) (manifoldModel (k + 1))
              (f ∘ Prod.map id (fibreReflection m)) (z, 0)) (a, b) =
          (show (EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ]
            (Fin (k + 1) → ℝ) from mfderiv (tubeModel q m) (manifoldModel (k + 1)) f (z, 0))
            (a, fibreReflection m b) := fun a b => by
        have h0 : Prod.map id (fibreReflection m) (z, (0 : EuclideanSpace ℝ (Fin (m + 1)))) =
            (z, 0) := Prod.ext rfl (map_zero _)
        have h2 : MDifferentiableAt (tubeModel q m) (manifoldModel (k + 1)) f
            (Prod.map id (fibreReflection m) (z, 0)) :=
          (hfi _).contMDiffAt.mdifferentiableAt (by simp)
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
        have h8 : MDifferentiableAt (𝓡 (q - 1)) (𝓡 (q - 1))
            (id : HandleSphere q → HandleSphere q) z := mdifferentiableAt_id
        have h5 := mfderiv_prodMap (p := (z, (0 : EuclideanSpace ℝ (Fin (m + 1))))) h8 h6
        rw [h4, h5, mfderiv_id, h7, h0]
        rfl
      rw [tubeNormal_apply, tubeNormal_apply]
      exact Prod.ext (hDf _ _) rfl
    refine ContinuousLinearMap.ext fun x => ?_
    obtain ⟨h', w, c⟩ := x
    change frameGerm (P.framing.stabilize j₁) (f (z, 0)) (tubeNormal f z) (ρ h', w, c) =
      frameGerm (P.framing.stabilize j₁) ((f ∘ Prod.map id (fibreReflection m)) (z, 0))
        (tubeNormal (f ∘ Prod.map id (fibreReflection m)) z) (h', w, c)
    have e0 : (f ∘ Prod.map id (fibreReflection m)) (z, 0) = f (z, 0) := by
      change f (z, fibreReflection m 0) = f (z, 0)
      rw [map_zero]
    have key : ∀ y, y = f (z, 0) →
        frameGerm (P.framing.stabilize j₁) y (tubeNormal (f ∘ Prod.map id (fibreReflection m)) z)
          (h', w, c) =
        frameGerm (P.framing.stabilize j₁) (f (z, 0)) (tubeNormal f z) (ρ h', w, c) := by
      rintro y rfl
      rw [frameGerm_apply, frameGerm_apply, hn]
    exact (key _ e0).symm
  set τC := ρ.prodCongr (ContinuousLinearEquiv.refl ℝ
    ((Fin ξ.rank → ℝ) × (Fin P.stab → ℝ) × (Fin (j₁ + j₂) → ℝ))) with hτC
  have hN₁' : padCore (appendStab j₁ j₂).symm (coreOfGerm (e (0, c₀)) (L₁' c₀).1.2) =
      N₁ ∘L τC.toContinuousLinearMap := by
    change padCore (appendStab j₁ j₂).symm (coreOfGerm (e (0, c₀))
      ((L₁ c₀).1.2.comp τ.toContinuousLinearMap)) = _
    rw [hτ, coreOfGerm_comp]
    refine ContinuousLinearMap.ext fun x => ?_
    obtain ⟨h', η, c, d⟩ := x
    rfl
  set N₁' := N₁ ∘L τC.toContinuousLinearMap with hN₁'d
  have hN₁'b : Bijective N₁' := hN₁b.comp τC.bijective
  have hdet' : 0 < LinearMap.det
      ((LinearEquiv.ofBijective N₁'.toLinearMap hN₁'b).symm.toLinearMap ∘ₗ N₂.toLinearMap) := by
    have e1 : (LinearEquiv.ofBijective N₁'.toLinearMap hN₁'b).symm.toLinearMap ∘ₗ N₂.toLinearMap =
        τC.symm.toLinearEquiv.toLinearMap ∘ₗ T := by
      refine LinearMap.ext fun x => ?_
      refine (LinearEquiv.ofBijective N₁'.toLinearMap hN₁'b).injective ?_
      change (LinearEquiv.ofBijective N₁'.toLinearMap hN₁'b)
          ((LinearEquiv.ofBijective N₁'.toLinearMap hN₁'b).symm (N₂ x)) =
        N₁ (τC (τC.symm (T x)))
      rw [LinearEquiv.apply_symm_apply, τC.apply_symm_apply]
      exact ((LinearEquiv.ofBijective N₁.toLinearMap hN₁b).apply_symm_apply (N₂ x)).symm
    have hR1 : LinearMap.det (R.toLinearEquiv : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (m + 1))) = -1 := by
      have h2 := Submodule.det_reflection
        (ℝ ∙ EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ))ᗮ
      rw [Submodule.orthogonal_orthogonal, finrank_span_singleton (by simp), pow_one] at h2
      exact h2
    have hτd : LinearMap.det (τC.toLinearEquiv.toLinearMap) = -1 := by
      have h3 : τC.toLinearEquiv.toLinearMap = ((LinearMap.id : EuclideanSpace ℝ (Fin q) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin q)).prodMap (R.toLinearEquiv : _ →ₗ[ℝ] _)).prodMap
          LinearMap.id := rfl
      rw [h3, LinearMap.det_prodMap, LinearMap.det_prodMap, LinearMap.det_id, LinearMap.det_id,
        hR1]
      ring
    have hτs : LinearMap.det (τC.symm.toLinearEquiv.toLinearMap) = -1 := by
      have h4 : τC.symm.toLinearEquiv.toLinearMap ∘ₗ τC.toLinearEquiv.toLinearMap =
          LinearMap.id := LinearMap.ext fun x => τC.symm_apply_apply x
      have h5 := congrArg LinearMap.det h4
      rw [LinearMap.det_comp, hτd, LinearMap.det_id] at h5
      linarith
    rw [e1, LinearMap.det_comp, hτs]
    linarith
  exact regularHomotopic_of_det_pos h hm hfri hgi S D
    (fun z => by
      change S (0, z) = f (z, fibreReflection m 0)
      rw [map_zero]
      exact hSf z) hSg hD L₁' L₂ hL₁' hL₂' htube hb₂ e p hep N₁' N₂ hN₁'.symm rfl hN₁'b hN₂b
    hdet'

end Novikov.WallSurgery.Normal
