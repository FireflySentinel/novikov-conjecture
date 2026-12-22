module

public import Novikov.WallSurgery.Normal.Framed
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module Bundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Normal

universe u v

open SmoothCobordism (closedModel CompactManifold HandleSphere)

def fibreReflection (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  (ℝ ∙ EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ))ᗮ.reflection

section Germ

variable {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {n q m s j : ℕ}

abbrev GermMap (ξ : ProjectionBundle X) (n q m s j : ℕ) :=
  ((EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) × (Fin ξ.amb → ℝ) ×
      (Fin (s + j) → ℝ)) →L[ℝ]
    (Fin n → ℝ) × (Fin ξ.rank → ℝ) × (Fin (s + 1 + j) → ℝ)

structure IsGoodGerm (y : X) (L : GermMap ξ n q m s j) : Prop where
  apply_proj : ∀ h w c, L (h, ξ.proj y w, c) = L (h, w, c)
  bijOn : BijOn L {p | ξ.proj y p.2.1 = p.2.1} univ

abbrev Germ (ξ : ProjectionBundle X) (n q m s j : ℕ) {Y : Type*} (ψ : Y → X) :=
  {p : Y × GermMap ξ n q m s j // IsGoodGerm (ψ p.1) p.2}

theorem exists_extension_of_homotopy (s₀ : HandleSphere q) {Z : Type*} [TopologicalSpace Z]
    (D₀ : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, Z))
    (H : C(unitInterval × HandleSphere q, Z)) (h0 : ∀ z, H (0, z) = D₀ (sphereToBall z)) :
    ∃ D : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, Z),
      (∀ z, D (sphereToBall z) = H (1, z)) ∧
      ∀ x, D x = radialExt s₀ 1 D₀ (fun a z => H (projIcc 0 1 zero_le_one a, z)) x := by
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ → HandleSphere q → Z,
      σ = fun a z => H (projIcc 0 1 zero_le_one a, z) := ⟨_, rfl⟩
  have hσ0 : ∀ z, σ 0 z = D₀ (sphereToBall z) := fun z => by
    rw [hσ]
    dsimp only
    rw [projIcc_left]
    exact h0 z
  have hr : Continuous fun x : closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 => (1 + 1) * ‖x.1‖ :=
    continuous_const.mul (continuous_norm.comp continuous_subtype_val)
  have hne : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, 1 ≤ (1 + 1) * ‖x.1‖ → x.1 ≠ 0 :=
    fun x hx h => by
      rw [h, norm_zero, mul_zero] at hx
      exact absurd hx (not_le.2 one_pos)
  have hc : Continuous fun x : closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 =>
      if (1 + 1) * ‖x.1‖ ≤ 1 then D₀ (ballRetract ((1 + 1 : ℝ) • x.1))
      else σ ((1 + 1) * ‖x.1‖ - 1) (normalizeTo s₀ x.1) := by
    refine continuous_if_le hr continuous_const (Continuous.continuousOn ?_) ?_ fun x hx => ?_
    · exact D₀.continuous.comp (continuous_ballRetract.comp
        (continuous_subtype_val.const_smul (1 + 1 : ℝ)))
    · rw [hσ]
      refine H.continuous.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
      · exact (continuous_projIcc.comp (hr.sub continuous_const)).continuousOn
      · exact (continuousOn_normalizeTo s₀).comp continuous_subtype_val.continuousOn
          fun x hx => hne x hx
    · have hx0 : x.1 ≠ 0 := hne x (le_of_eq hx.symm)
      have hnorm : ‖(1 + 1 : ℝ) • x.1‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 + 1)]
        exact hx
      have hz : ballRetract ((1 + 1 : ℝ) • x.1) = sphereToBall (normalizeTo s₀ x.1) := by
        refine Subtype.ext ?_
        rw [ballRetract_of_norm_le hnorm.le]
        change _ = (normalizeTo s₀ x.1 : EuclideanSpace ℝ (Fin q))
        rw [coe_normalizeTo s₀ hx0]
        congr 1
        exact eq_inv_of_mul_eq_one_left hx
      rw [hz, hx, sub_self, hσ0]
  refine ⟨⟨_, hc⟩, fun z => ?_, fun x => ?_⟩
  · have h₁ := radialExt_sphere s₀ (zero_le_one : (0 : ℝ) ≤ 1) (δ := fun y => D₀ y) hσ0 z
    refine h₁.trans ?_
    rw [hσ]
    dsimp only
    rw [projIcc_right]
    rfl
  · rw [← hσ]
    rfl

def germPush {Y : Type*} {ψ : Y → X} (g : Germ ξ n q m s j ψ) :
    Germ ξ n q m s j (id : X → X) :=
  ⟨(ψ g.1.1, g.1.2), g.2⟩

theorem continuous_germPush {Y : Type*} [TopologicalSpace Y] {ψ : Y → X} (hψ : Continuous ψ) :
    Continuous (germPush : Germ ξ n q m s j ψ → Germ ξ n q m s j (id : X → X)) := by
  have h : Continuous fun g : Germ ξ n q m s j ψ => (ψ g.1.1, g.1.2) :=
    (hψ.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)
  exact h.subtype_mk fun g => g.2

theorem exists_germ_extension (s₀ : HandleSphere q) {Y : Type*} [TopologicalSpace Y] {ψ : Y → X}
    (hψ : Continuous ψ)
    (D₀ : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, Germ ξ n q m s j (id : X → X)))
    (H : C(unitInterval × HandleSphere q, Germ ξ n q m s j ψ))
    (h0 : ∀ z, germPush (H (0, z)) = D₀ (sphereToBall z)) :
    ∃ D : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, Germ ξ n q m s j (id : X → X)),
      (∀ z, D (sphereToBall z) = germPush (H (1, z))) ∧
      ∀ x, (D x).1.1 = radialExt s₀ 1 (fun x => (D₀ x).1.1)
        (fun a z => ψ (H (projIcc 0 1 zero_le_one a, z)).1.1) x := by
  obtain ⟨D, h₁, h₂⟩ := exists_extension_of_homotopy s₀ D₀
    ⟨fun p => germPush (H p), (continuous_germPush hψ).comp H.continuous⟩ h0
  refine ⟨D, h₁, fun x => ?_⟩
  rw [h₂]
  unfold radialExt
  split_ifs <;> rfl

def GermSection {S : Type*} [TopologicalSpace S] (ψ : S → X) (q m n s j : ℕ)
    (ξ : ProjectionBundle X) :=
  {L : C(S, GermMap ξ n q m s j) // ∀ z, IsGoodGerm (ψ z) (L z)}

instance {S : Type*} [TopologicalSpace S] (ψ : S → X) :
    TopologicalSpace (GermSection ψ q m n s j ξ) :=
  inferInstanceAs (TopologicalSpace
    {L : C(S, GermMap ξ n q m s j) // ∀ z, IsGoodGerm (ψ z) (L z)})

theorem joined_germSection {S : Type*} [TopologicalSpace S] {ψ : S → X}
    {L₀ L₁ : GermSection ψ q m n s j ξ} (H : unitInterval → S → GermMap ξ n q m s j)
    (hc : Continuous fun p : unitInterval × S => H p.1 p.2)
    (hg : ∀ a z, IsGoodGerm (ψ z) (H a z)) (h₀ : ∀ z, H 0 z = L₀.1 z) (h₁ : ∀ z, H 1 z = L₁.1 z) :
    Joined L₀ L₁ := by
  let K : C(unitInterval, C(S, GermMap ξ n q m s j)) := ContinuousMap.curry ⟨_, hc⟩
  refine ⟨{ toFun := fun a => ⟨K a, hg a⟩
            continuous_toFun := K.continuous.subtype_mk _
            source' := Subtype.ext (ContinuousMap.ext h₀)
            target' := Subtype.ext (ContinuousMap.ext h₁) }⟩

theorem exists_germ_extension_of_joined (s₀ : HandleSphere q) {ψ : C(HandleSphere q, X)}
    (D₀ : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, Germ ξ n q m s j (id : X → X)))
    {L₀ L₁ : GermSection ψ q m n s j ξ} (h : Joined L₀ L₁)
    (h0 : ∀ z, (D₀ (sphereToBall z)).1 = (ψ z, L₀.1 z)) :
    ∃ D : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, Germ ξ n q m s j (id : X → X)),
      (∀ z, (D (sphereToBall z)).1 = (ψ z, L₁.1 z)) ∧
      ∀ x, (D x).1.1 = radialExt s₀ 1 (fun x => (D₀ x).1.1) (fun _ z => ψ z) x := by
  obtain ⟨γ⟩ := h
  have hc : Continuous fun p : unitInterval × HandleSphere q => (γ p.1).1 p.2 :=
    ContinuousMap.continuous_uncurry_of_continuous
      ⟨fun a => (γ a).1, continuous_subtype_val.comp γ.continuous⟩
  let H : C(unitInterval × HandleSphere q, Germ ξ n q m s j (ψ : HandleSphere q → X)) :=
    ⟨fun p => ⟨(p.2, (γ p.1).1 p.2), (γ p.1).2 p.2⟩,
      (continuous_snd.prodMk hc).subtype_mk _⟩
  obtain ⟨D, h₁, h₂⟩ := exists_germ_extension s₀ ψ.continuous D₀ H fun z => by
    refine Subtype.ext ?_
    change (ψ z, (γ 0).1 z) = (D₀ (sphereToBall z)).1
    rw [γ.source, h0]
  refine ⟨D, fun z => ?_, h₂⟩
  rw [h₁]
  change (ψ z, (γ 1).1 z) = (ψ z, L₁.1 z)
  rw [γ.target]

def insertStab (n r s j : ℕ) :
    (((Fin n → ℝ) × (Fin r → ℝ) × (Fin (s + j) → ℝ)) × ℝ) ≃L[ℝ]
      (Fin n → ℝ) × (Fin r → ℝ) × (Fin (s + 1 + j) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (p.1.1, p.1.2.1, appendStab (s + 1) j
        (Fin.snoc (α := fun _ => ℝ) ((appendStab s j).symm p.1.2.2).1 p.2,
          ((appendStab s j).symm p.1.2.2).2))
      invFun := fun y => ((y.1, y.2.1, appendStab s j
          (Fin.init (α := fun _ => ℝ) ((appendStab (s + 1) j).symm y.2.2).1,
            ((appendStab (s + 1) j).symm y.2.2).2)),
        ((appendStab (s + 1) j).symm y.2.2).1 (Fin.last s))
      map_add' := fun a b => by
        refine Prod.ext rfl (Prod.ext rfl ?_)
        change appendStab (s + 1) j _ = appendStab (s + 1) j _ + appendStab (s + 1) j _
        rw [← map_add]
        refine congrArg _ (Prod.ext ?_ ?_)
        · change Fin.snoc (α := fun _ => ℝ) ((appendStab s j).symm (a.1.2.2 + b.1.2.2)).1
            (a.2 + b.2) = _
          rw [map_add]
          funext i
          induction i using Fin.lastCases with
          | last => simp
          | cast i => simp
        · change ((appendStab s j).symm (a.1.2.2 + b.1.2.2)).2 = _
          rw [map_add]
          rfl
      map_smul' := fun c a => by
        refine Prod.ext rfl (Prod.ext rfl ?_)
        change appendStab (s + 1) j _ = c • appendStab (s + 1) j _
        rw [← map_smul]
        refine congrArg _ (Prod.ext ?_ ?_)
        · change Fin.snoc (α := fun _ => ℝ) ((appendStab s j).symm (c • a.1.2.2)).1
            (c * a.2) = _
          rw [map_smul]
          funext i
          induction i using Fin.lastCases with
          | last => simp
          | cast i => simp
        · change ((appendStab s j).symm (c • a.1.2.2)).2 = _
          rw [map_smul]
          rfl
      left_inv := fun p => by
        dsimp only
        rw [ContinuousLinearEquiv.symm_apply_apply]
        dsimp only
        rw [Fin.init_snoc, Fin.snoc_last, Prod.mk.eta, ContinuousLinearEquiv.apply_symm_apply]
      right_inv := fun y => by
        dsimp only
        rw [ContinuousLinearEquiv.symm_apply_apply]
        dsimp only
        rw [Fin.snoc_init_self, Prod.mk.eta, ContinuousLinearEquiv.apply_symm_apply] }

theorem insertStab_apply (n r s j : ℕ) (a : Fin n → ℝ) (b : Fin r → ℝ) (c : Fin s → ℝ)
    (d : Fin j → ℝ) (t : ℝ) :
    insertStab n r s j ((a, b, appendStab s j (c, d)), t) =
      (a, b, appendStab (s + 1) j (Fin.snoc (α := fun _ => ℝ) c t, d)) := by
  change (a, b, appendStab (s + 1) j
    (Fin.snoc (α := fun _ => ℝ) ((appendStab s j).symm (appendStab s j (c, d))).1 t,
      ((appendStab s j).symm (appendStab s j (c, d))).2)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

variable {V : CompactManifold.{u} (manifoldModel n)} {φ : C(V, X)}

def frameGerm (F : StableFraming (manifoldModel n) (ξ.pullback φ) (s + j)) (p : V)
    (N : (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ] (Fin n → ℝ) × ℝ) :
    GermMap ξ n q m s j :=
  let A := EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))
  let B := (Fin ξ.amb → ℝ) × (Fin (s + j) → ℝ)
  let Fp : ((Fin n → ℝ) × B) →L[ℝ] (Fin n → ℝ) × (Fin ξ.rank → ℝ) × (Fin (s + j) → ℝ) :=
    F.toFun p
  (insertStab n ξ.rank s j).toContinuousLinearMap.comp
    ((Fp.comp (((ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).comp
      (N.comp (ContinuousLinearMap.fst ℝ A B))).prod (ContinuousLinearMap.snd ℝ A B))).prod
      ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).comp (N.comp (ContinuousLinearMap.fst ℝ A B))))

theorem frameGerm_apply (F : StableFraming (manifoldModel n) (ξ.pullback φ) (s + j)) (p : V)
    (N : (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ] (Fin n → ℝ) × ℝ)
    (h : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) (w : Fin ξ.amb → ℝ)
    (c : Fin (s + j) → ℝ) :
    frameGerm F p N (h, w, c) = insertStab n ξ.rank s j (F.toFun p ((N h).1, w, c), (N h).2) :=
  rfl

theorem isGoodGerm_frameGerm (F : StableFraming (manifoldModel n) (ξ.pullback φ) (s + j)) (p : V)
    {N : (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ] (Fin n → ℝ) × ℝ}
    (hN : Bijective N) : IsGoodGerm (φ p) (frameGerm F p N) := by
  refine ⟨fun h w c => ?_, fun _ _ => mem_univ _, fun a ha b hb e => ?_, fun y _ => ?_⟩
  · rw [frameGerm_apply, frameGerm_apply]
    exact congrArg (fun z => insertStab n ξ.rank s j (z, (N h).2))
      (F.apply_proj p (N h).1 w c)
  · obtain ⟨h, w, c⟩ := a
    obtain ⟨h', w', c'⟩ := b
    rw [frameGerm_apply, frameGerm_apply] at e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 ((insertStab n ξ.rank s j).injective e)
    have e₃ := (F.bijOn p).injOn (x₁ := ((N h).1, w, c)) ha (x₂ := ((N h').1, w', c')) hb e₁
    obtain ⟨e₄, e₅⟩ := Prod.ext_iff.1 e₃
    have e₆ : h = h' := hN.injective (Prod.ext e₄ e₂)
    exact Prod.ext e₆ e₅
  · obtain ⟨z, hz⟩ := (insertStab n ξ.rank s j).surjective y
    obtain ⟨⟨u, w, c⟩, ha, hb⟩ := (F.bijOn p).surjOn (mem_univ z.1)
    obtain ⟨h, hh⟩ := hN.surjective (u, z.2)
    refine ⟨(h, (show Fin ξ.amb → ℝ from w), c), ha, ?_⟩
    rw [frameGerm_apply, hh]
    exact (congrArg (fun a => insertStab n ξ.rank s j (a, z.2)) hb).trans hz

theorem continuous_frameGerm {Z : Type*} [TopologicalSpace Z]
    (F : StableFraming (manifoldModel n) (ξ.pullback φ) (s + j)) {p : Z → V}
    {N : Z → (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ] (Fin n → ℝ) × ℝ}
    (h₁ : ∀ h, Continuous fun z => (⟨p z, (N z h).1⟩ : TangentBundle (manifoldModel n) V))
    (h₂ : ∀ h, Continuous fun z => (N z h).2) :
    Continuous fun z => frameGerm F (p z) (N z) := by
  refine continuous_clm_apply.2 fun x => ?_
  have h₃ : Continuous fun z => F.toFun (p z) ((N z x.1).1, x.2.1, x.2.2) :=
    F.continuous.comp ((h₁ x.1).prodMk continuous_const)
  exact (insertStab n ξ.rank s j).continuous.comp (h₃.prodMk (h₂ x.1))

end Germ

section Tube

variable {n q m : ℕ} {V : CompactManifold.{u} (manifoldModel n)}

def tubeNormal (g : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → V) (z : HandleSphere q) :
    (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ] (Fin n → ℝ) × ℝ :=
  let A := EuclideanSpace ℝ (Fin (q - 1))
  let B := EuclideanSpace ℝ (Fin (m + 1))
  let S : (EuclideanSpace ℝ (Fin q) × B) →L[ℝ] A × ℝ :=
    (sphereEquiv z).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin q)) B)
  let D : (A × B) →L[ℝ] (Fin n → ℝ) := mfderiv (tubeModel q m) (manifoldModel n) g (z, 0)
  (D.comp (((ContinuousLinearMap.fst ℝ A ℝ).comp S).prod
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin q)) B))).prod
    ((ContinuousLinearMap.snd ℝ A ℝ).comp S)

theorem tubeNormal_apply (g : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → V)
    (z : HandleSphere q) (h : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) :
    tubeNormal g z h =
      ((show (EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ]
          (Fin n → ℝ) from mfderiv (tubeModel q m) (manifoldModel n) g (z, 0))
        (((sphereEquiv z).symm h.1).1, h.2), ((sphereEquiv z).symm h.1).2) := rfl

theorem bijective_tubeNormal {g : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → V}
    (hg : IsTubeImmersion V g) (z : HandleSphere q) : Bijective (tubeNormal g z) := by
  have hD : Bijective (show (EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ]
      (Fin n → ℝ) from mfderiv (tubeModel q m) (manifoldModel n) g (z, 0)) :=
    ((hg (z, 0)).mfderivToContinuousLinearEquiv (show (∞ : WithTop ℕ∞) ≠ 0 by simp)).bijective
  refine ⟨fun a b e => ?_, fun y => ?_⟩
  · rw [tubeNormal_apply, tubeNormal_apply] at e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    obtain ⟨e₃, e₄⟩ := Prod.ext_iff.1 (hD.injective e₁)
    exact Prod.ext ((sphereEquiv z).symm.injective (Prod.ext e₃ e₂)) e₄
  · obtain ⟨⟨v, e⟩, hv⟩ := hD.surjective y.1
    refine ⟨(sphereEquiv z (v, y.2), e), ?_⟩
    rw [tubeNormal_apply]
    dsimp only
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact Prod.ext hv rfl

theorem continuous_tubeTangent {Z : Type*} [TopologicalSpace Z] {y : Z → HandleSphere q}
    {v : Z → EuclideanSpace ℝ (Fin (q - 1))} {x e : Z → EuclideanSpace ℝ (Fin (m + 1))}
    (hv : Continuous fun a => (⟨y a, v a⟩ : TangentBundle (𝓡 (q - 1)) (HandleSphere q)))
    (hx : Continuous x) (he : Continuous e) :
    Continuous fun a => (⟨(y a, x a), (v a, e a)⟩ :
      TangentBundle (tubeModel q m) (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)))) := by
  have h : Continuous fun a => (equivTangentBundleProd (𝓡 (q - 1)) (HandleSphere q) (𝓡 (m + 1))
      (EuclideanSpace ℝ (Fin (m + 1)))).symm
      (⟨y a, v a⟩, (tangentBundleModelSpaceHomeomorph (𝓡 (m + 1))).symm (x a, e a)) :=
    (contMDiff_equivTangentBundleProd_symm (n := ∞)).continuous.comp
      (hv.prodMk ((tangentBundleModelSpaceHomeomorph (𝓡 (m + 1))).symm.continuous.comp
        (hx.prodMk he)))
  exact h

theorem continuous_sphereSplit {Z : Type*} [TopologicalSpace Z] {y : Z → HandleSphere q}
    (hy : Continuous y) (h : EuclideanSpace ℝ (Fin q)) :
    Continuous (fun a => (⟨y a, ((sphereEquiv (y a)).symm h).1⟩ :
        TangentBundle (𝓡 (q - 1)) (HandleSphere q))) ∧
      Continuous fun a => ((sphereEquiv (y a)).symm h).2 := by
  refine continuous_solve_tangent (J := 𝓡 (q - 1)) (b := id) continuous_id
    (fun z => sphereFrame z) bijective_sphereFrame ?_ hy (continuous_const (y := h))
    (fun a => ((sphereEquiv (y a)).symm h).1) (fun a => ((sphereEquiv (y a)).symm h).2)
    fun a => (sphereEquiv (y a)).apply_symm_apply h
  have h₁ : Continuous fun p : {p : HandleSphere q ×
      TangentBundle (𝓡 (q - 1)) (HandleSphere q) × ℝ // p.2.1.proj = id p.1} => p.1.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  have h₂ : Continuous fun p : {p : HandleSphere q ×
      TangentBundle (𝓡 (q - 1)) (HandleSphere q) × ℝ // p.2.1.proj = id p.1} => p.1.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  refine (continuous_sphereEquiv h₁ h₂).congr fun p => ?_
  have e : p.1.2.1.proj = p.1.1 := p.2
  change sphereEquiv p.1.2.1.proj _ = sphereEquiv p.1.1 _
  rw [e]

variable {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {s j : ℕ} {φ : C(V, X)}

def tubeGerm (F : StableFraming (manifoldModel n) (ξ.pullback φ) (s + j))
    (g : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → V) (z : HandleSphere q) :
    GermMap ξ n q m s j :=
  frameGerm F (g (z, 0)) (tubeNormal g z)

theorem isGoodGerm_tubeGerm (F : StableFraming (manifoldModel n) (ξ.pullback φ) (s + j))
    {g : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → V} (hg : IsTubeImmersion V g)
    (z : HandleSphere q) : IsGoodGerm (φ (g (z, 0))) (tubeGerm F g z) :=
  isGoodGerm_frameGerm F _ (bijective_tubeNormal hg z)

theorem continuous_tubeNormal {A Z : Type*} [TopologicalSpace A] [TopologicalSpace Z]
    {G : A → HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → V}
    (hG : Continuous fun p : A × TangentBundle (tubeModel q m)
      (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) =>
        tangentMap (tubeModel q m) (manifoldModel n) (G p.1) p.2)
    {a : Z → A} (ha : Continuous a) {y : Z → HandleSphere q} (hy : Continuous y)
    (h : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) :
    (Continuous fun z => (⟨G (a z) (y z, 0), (tubeNormal (G (a z)) (y z) h).1⟩ :
      TangentBundle (manifoldModel n) V)) ∧
      Continuous fun z => (tubeNormal (G (a z)) (y z) h).2 := by
  refine ⟨?_, (continuous_sphereSplit hy h.1).2⟩
  exact hG.comp (ha.prodMk (continuous_tubeTangent (x := fun _ => 0) (e := fun _ => h.2)
    (continuous_sphereSplit hy h.1).1 continuous_const continuous_const))

theorem continuous_tubeGerm (F : StableFraming (manifoldModel n) (ξ.pullback φ) (s + j))
    {A Z : Type*} [TopologicalSpace A] [TopologicalSpace Z]
    {G : A → HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → V}
    (hG : Continuous fun p : A × TangentBundle (tubeModel q m)
      (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) =>
        tangentMap (tubeModel q m) (manifoldModel n) (G p.1) p.2)
    {a : Z → A} (ha : Continuous a) {y : Z → HandleSphere q} (hy : Continuous y) :
    Continuous (fun z => G (a z) (y z, 0)) ∧ Continuous fun z => tubeGerm F (G (a z)) (y z) := by
  have h₁ := fun h => (continuous_tubeNormal hG ha hy h).1
  refine ⟨(FiberBundle.continuous_proj _ _).comp (h₁ 0), ?_⟩
  exact continuous_frameGerm F h₁ fun h => (continuous_tubeNormal hG ha hy h).2

theorem tubeGerm_stabilize_apply (F : StableFraming (manifoldModel n) (ξ.pullback φ) s)
    (g : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → V) (z : HandleSphere q)
    (v : EuclideanSpace ℝ (Fin (q - 1))) (r : ℝ) (e : EuclideanSpace ℝ (Fin (m + 1)))
    (w : Fin ξ.amb → ℝ) (c : Fin (s + j) → ℝ) :
    tubeGerm (F.stabilize j) g z ((coreDerivative z v + r • z.1, e), w, c) =
      let y := F.toFun (g (z, 0))
        (mfderiv (tubeModel q m) (manifoldModel n) g (z, 0) (v, e), w,
          fun i => c (Fin.castAdd j i))
      (y.1, y.2.1, appendStab (s + 1) j
        (Fin.snoc (α := fun _ => ℝ) y.2.2 r, fun i => c (Fin.natAdd s i))) := by
  have h : (sphereEquiv z).symm (coreDerivative z v + r • z.1) = (v, r) := by
    rw [← sphereEquiv_apply z (v, r), ContinuousLinearEquiv.symm_apply_apply]
  have h₁ : tubeNormal g z (coreDerivative z v + r • z.1, e) =
      ((show Fin n → ℝ from mfderiv (tubeModel q m) (manifoldModel n) g (z, 0) (v, e)), r) := by
    rw [tubeNormal_apply]
    dsimp only
    rw [h]
    rfl
  dsimp only
  rw [tubeGerm, frameGerm_apply, h₁]
  dsimp only
  refine (congrArg (fun a => insertStab n ξ.rank s j (a, r))
    ((stabilize_apply F j (g (z, 0)) _ w c).trans ?_)).trans
      (insertStab_apply n ξ.rank s j _ _ _ _ r)
  rw [← appendStab_apply]
  rfl

theorem inImmersionClass_iff_germ (F : StableFraming (manifoldModel n) (ξ.pullback φ) s)
    (α : SphereDatum φ q) (f : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → V) :
    InImmersionClass F α f ↔ IsTubeImmersion V f ∧ ∃ β : SphereDatum φ q, α.Homotopic β ∧
      (∀ z, β.sphere z = f (z, 0)) ∧ ∃ (j : ℕ)
        (D : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, Germ ξ n q m s j (id : X → X))),
        (∀ x, (D x).1.1 = β.disc x) ∧
          ∀ z, (D (sphereToBall z)).1.2 = tubeGerm (F.stabilize j) f z := by
  refine and_congr_right fun _ => exists_congr fun β => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  constructor
  · rintro ⟨j, Φ, hc, hp, hb, hf⟩
    refine ⟨j, ⟨fun x => ⟨(β.disc x, Φ x), ⟨hp x, hb x⟩⟩,
      (β.disc.continuous.prodMk hc).subtype_mk _⟩, fun _ => rfl, fun z => ?_⟩
    change Φ (sphereToBall z) = _
    refine ContinuousLinearMap.ext fun x => ?_
    obtain ⟨⟨h, e⟩, w, c⟩ := x
    obtain ⟨⟨v, r⟩, rfl⟩ := (sphereEquiv z).surjective h
    rw [sphereEquiv_apply]
    exact (hf z v r e w c).trans (tubeGerm_stabilize_apply F f z v r e w c).symm
  · rintro ⟨j, D, hD, hf⟩
    refine ⟨j, fun x => (D x).1.2, continuous_snd.comp (continuous_subtype_val.comp D.continuous),
      fun x h w c => ?_, fun x => ?_, fun z v r e w c => ?_⟩
    · rw [← hD]
      exact (D x).2.apply_proj h w c
    · rw [← hD]
      exact (D x).2.bijOn
    · change (D (sphereToBall z)).1.2 _ = _
      rw [hf]
      exact tubeGerm_stabilize_apply F f z v r e w c

end Tube

end Novikov.WallSurgery.Normal
