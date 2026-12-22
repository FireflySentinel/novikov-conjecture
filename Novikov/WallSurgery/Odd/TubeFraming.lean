module

public import Novikov.WallSurgery.Odd.TubeChart

@[expose] public section

noncomputable section

open Set Function Metric Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Odd

open Novikov.Wall
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel deckAction sphereClass
  sphereSign sphereSplit Orientation op_single_smul_coverHomology)
open Novikov.SmoothCobordism (HandleSphere)

universe u v

section Framing

variable {k s : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (ManifoldHalfSpace (2 * k + 1)) M] [IsManifold (manifoldModel (2 * k + 1)) ∞ M]
  {Y : Type v} [TopologicalSpace Y] {φ : C(M, Y)} {ξ : ProjectionBundle Y}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "V" => Fin (2 * k + 1) → ℝ

local notation "R₀" => Fin (ξ.rank) → ℝ

def discMap (x : F₁) : (F₁ × F₁) →L[ℝ] (F₁ × F₂) :=
  (ContinuousLinearMap.fst ℝ F₁ F₁ - ((innerSL ℝ x).comp (ContinuousLinearMap.fst ℝ F₁ F₁)
      + (2 : ℝ)⁻¹ • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (k + 1))).comp
        (ContinuousLinearMap.snd ℝ F₁ F₁)).smulRight x).prod
    ((2 : ℝ)⁻¹ • (ContinuousLinearMap.snd ℝ ℝ F₂).comp
      ((splitHead k : F₁ →L[ℝ] ℝ × F₂).comp (ContinuousLinearMap.snd ℝ F₁ F₁)))

def discNormal (x : F₁) : (F₁ × F₁) →L[ℝ] ℝ :=
  (innerSL ℝ x).comp (ContinuousLinearMap.fst ℝ F₁ F₁) +
    (1 - ‖x‖ ^ 2) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (k + 1))).comp
      (ContinuousLinearMap.snd ℝ F₁ F₁)

theorem discMap_apply (x h e : F₁) :
    discMap x (h, e) =
      (h - (⟪x, h⟫ + (2 : ℝ)⁻¹ * e 0) • x, (2 : ℝ)⁻¹ • (splitHead k e).2) := rfl

theorem discNormal_apply (x h e : F₁) :
    discNormal x (h, e) = ⟪x, h⟫ + (1 - ‖x‖ ^ 2) * e 0 := rfl

theorem injective_discMap_prod (x : F₁) : Injective ((discMap x).prod (discNormal x)) := by
  refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
  obtain ⟨h, e⟩ := q
  have h₁ : h - (⟪x, h⟫ + (2 : ℝ)⁻¹ * e 0) • x = 0 := congrArg (fun r => r.1.1) hq
  have h₂ : (2 : ℝ)⁻¹ • (splitHead k e).2 = 0 := congrArg (fun r => r.1.2) hq
  have h₃ : ⟪x, h⟫ + (1 - ‖x‖ ^ 2) * e 0 = 0 := congrArg Prod.snd hq
  set t := ⟪x, h⟫ + (2 : ℝ)⁻¹ * e 0 with ht
  have hh : h = t • x := sub_eq_zero.1 h₁
  have hi : ⟪x, h⟫ = t * ‖x‖ ^ 2 := by
    rw [hh, inner_smul_right, real_inner_self_eq_norm_sq]
  have he : e 0 = 2 * t * (1 - ‖x‖ ^ 2) := by
    rw [hi] at ht
    linear_combination -2 * ht
  have htz : t * (‖x‖ ^ 2 + 2 * (1 - ‖x‖ ^ 2) ^ 2) = 0 := by
    rw [hi, he] at h₃
    linear_combination h₃
  have hpos : 0 < ‖x‖ ^ 2 + 2 * (1 - ‖x‖ ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (‖x‖ ^ 2 - 3 / 4), sq_nonneg ‖x‖]
  have ht0 : t = 0 := (mul_eq_zero.1 htz).resolve_right hpos.ne'
  have h0 : h = 0 := by rw [hh, ht0, zero_smul]
  have e0 : e 0 = 0 := by rw [he, ht0, mul_zero, zero_mul]
  have e1 : e = 0 := by
    refine splitHead_injective_of (k := k) e0 ?_
    rw [map_zero]
    exact (smul_eq_zero.1 h₂).resolve_left (by norm_num)
  rw [h0, e1]
  rfl

theorem bijective_discMap (x : F₁) :
    Bijective fun q : F₁ × F₁ => (modelSplit k (discMap x q), discNormal x q) := by
  let L : (F₁ × F₁) →ₗ[ℝ] V × ℝ :=
    ((modelSplit k).toLinearEquiv.toLinearMap ∘ₗ (discMap x).toLinearMap).prod
      (discNormal x).toLinearMap
  have hi : Injective L := by
    intro a b hab
    have h₁ : modelSplit k (discMap x a) = modelSplit k (discMap x b) := congrArg Prod.fst hab
    have h₂ : discNormal x a = discNormal x b := congrArg Prod.snd hab
    exact injective_discMap_prod x (Prod.ext ((modelSplit k).injective h₁) h₂)
  refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hi⟩
  rw [Module.finrank_prod, Module.finrank_prod, finrank_euclideanSpace_fin,
    Module.finrank_fin_fun, Module.finrank_self]
  omega

def normalOutput (s : ℕ) :
    (((V × R₀ × (Fin s → ℝ)) × ℝ × (Fin 0 → ℝ))) →ₗ[ℝ]
      V × R₀ × (Fin (s + 1 + 0) → ℝ) where
  toFun q := (q.1.1, q.1.2.1,
    appendStab (s + 1) 0 (Fin.snoc (α := fun _ => ℝ) q.1.2.2 q.2.1, q.2.2))
  map_add' p q := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change appendStab (s + 1) 0 (Fin.snoc (α := fun _ => ℝ) (p.1.2.2 + q.1.2.2) (p.2.1 + q.2.1),
      p.2.2 + q.2.2) = appendStab (s + 1) 0 (_, p.2.2) + appendStab (s + 1) 0 (_, q.2.2)
    rw [← map_add]
    refine congrArg _ (Prod.ext (funext fun i => ?_) rfl)
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  map_smul' c p := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change appendStab (s + 1) 0 (Fin.snoc (α := fun _ => ℝ) (c • p.1.2.2) (c • p.2.1),
      c • p.2.2) = c • appendStab (s + 1) 0 (_, p.2.2)
    rw [← map_smul]
    refine congrArg _ (Prod.ext (funext fun i => ?_) rfl)
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

theorem framingExtendsIn_modelTube (F : StableFraming (manifoldModel (2 * k + 1)) (ξ.pullback φ) s)
    {G : C(V, M)} (hG : IsLocalDiffeomorph 𝓘(ℝ, V) (manifoldModel (2 * k + 1)) ∞ G) (j : ℕ)
    (f : HandleSphere (k + 1) × F₁ → M) (hf : ∀ p, f p = G (modelTube k j p))
    (g : C(closedBall (0 : F₁) 1, Y))
    (hg : ∀ x, g x = φ (G (modelSplit k (tubeCenter k j + x.1, 0)))) :
    Even.FramingExtendsIn F f g := by
  have : Fact (Module.finrank ℝ F₁ = k + 1) := ⟨finrank_euclideanSpace_fin⟩
  set p : closedBall (0 : F₁) 1 → V := fun x => modelSplit k (tubeCenter k j + x.1, 0) with hp
  set A : closedBall (0 : F₁) 1 → (F₁ × F₁) →L[ℝ] V := fun x =>
    (modelSplit k : (F₁ × F₂) →L[ℝ] V).comp (discMap x.1) with hA
  set DG : (v : V) → V →L[ℝ] V := fun v => chartDeriv G v with hDG
  set FM : (v : V) → (V × (Fin ξ.amb → ℝ) × (Fin s → ℝ)) →L[ℝ] V × R₀ × (Fin s → ℝ) :=
    fun v => F.toFun (G v) with hFM
  set castC : (Fin (s + 0) → ℝ) →L[ℝ] (Fin s → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd 0 i) with hcastC
  set lastC : (Fin (s + 0) → ℝ) →L[ℝ] (Fin 0 → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.natAdd s i) with hlastC
  set D := (F₁ × F₁) × (Fin ξ.amb → ℝ) × (Fin (s + 0) → ℝ) with hD
  set inner : closedBall (0 : F₁) 1 → D →L[ℝ] V × (Fin ξ.amb → ℝ) × (Fin s → ℝ) := fun x =>
    (((DG (p x)).comp (A x)).comp (ContinuousLinearMap.fst ℝ (F₁ × F₁) _)).prod
      (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ (F₁ × F₁) _)).prod
        (castC.comp ((ContinuousLinearMap.snd ℝ _ _).comp
          (ContinuousLinearMap.snd ℝ (F₁ × F₁) _)))) with hinner
  set side : closedBall (0 : F₁) 1 → D →L[ℝ] ℝ × (Fin 0 → ℝ) := fun x =>
    ((discNormal x.1).comp (ContinuousLinearMap.fst ℝ (F₁ × F₁) _)).prod
      (lastC.comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ (F₁ × F₁) _)))
    with hside
  set Φ : closedBall (0 : F₁) 1 → D →L[ℝ] V × R₀ × (Fin (s + 1 + 0) → ℝ) := fun x =>
    (normalOutput (k := k) (ξ := ξ) s).toContinuousLinearMap.comp
      (((FM (p x)).comp (inner x)).prod (side x)) with hΦ
  have hΦa : ∀ x (q : D), Φ x q =
      normalOutput (k := k) (ξ := ξ) s (FM (p x) (inner x q), side x q) := fun x q => rfl
  refine ⟨0, Φ, ?_, fun x h w c => ?_, fun x => ?_, fun z v r e w c => ?_⟩
  · refine continuous_clm_apply.2 fun q => ?_
    have hpc : Continuous p := (modelSplit k).continuous.comp
      ((continuous_const.add continuous_subtype_val).prodMk continuous_const)
    have hAc : Continuous fun x => A x q.1 := by
      have h₁ : Continuous fun x : closedBall (0 : F₁) 1 => (x : F₁) := continuous_subtype_val
      refine (modelSplit k).continuous.comp ?_
      change Continuous fun x : closedBall (0 : F₁) 1 =>
        (q.1.1 - (⟪(x : F₁), q.1.1⟫ + (2 : ℝ)⁻¹ * q.1.2 0) • (x : F₁),
          (2 : ℝ)⁻¹ • (splitHead k q.1.2).2)
      exact (continuous_const.sub (((h₁.inner (𝕜 := ℝ) (continuous_const (y := q.1.1))).add continuous_const).smul
        h₁)).prodMk continuous_const
    have htb : Continuous fun x => tangentMap 𝓘(ℝ, V) (manifoldModel (2 * k + 1)) G
        ⟨p x, A x q.1⟩ := by
      refine (hG.contMDiff.continuous_tangentMap (by simp)).comp ?_
      exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).symm.continuous.comp (hpc.prodMk hAc)
    have hF : Continuous fun x => FM (p x) (inner x q) :=
      F.continuous.comp (htb.prodMk (continuous_const (y := (q.2.1, castC q.2.2))))
    have hs : Continuous fun x => side x q := by
      refine Continuous.prodMk ?_ continuous_const
      change Continuous fun x : closedBall (0 : F₁) 1 =>
        ⟪(x : F₁), q.1.1⟫ + (1 - ‖(x : F₁)‖ ^ 2) * q.1.2 0
      have h₁ : Continuous fun x : closedBall (0 : F₁) 1 => (x : F₁) := continuous_subtype_val
      exact (h₁.inner (𝕜 := ℝ) (continuous_const (y := q.1.1))).add
        ((continuous_const.sub (h₁.norm.pow 2)).mul continuous_const)
    exact (normalOutput (k := k) (ξ := ξ) s).continuous_of_finiteDimensional.comp
      (hF.prodMk hs)
  · have h₁ : g x = (φ (G (p x))) := hg x
    change normalOutput s (F.toFun (G (p x)) (DG (p x) (A x h), ξ.proj (g x) w, castC c), _) =
      normalOutput s (F.toFun (G (p x)) (DG (p x) (A x h), w, castC c), _)
    rw [h₁]
    exact congrArg (fun y => normalOutput s (y, side x (h, w, c)))
      (F.apply_proj (G (p x)) (DG (p x) (A x h)) w (castC c))
  · have hgx : g x = φ (G (p x)) := hg x
    have hDGb : Bijective (DG (p x)) :=
      ((hG (p x)).mfderivToContinuousLinearEquiv (by simp)).bijective
    have hFb := F.bijOn (G (p x))
    have hcast : Injective castC := by
      intro a b hab
      funext i
      exact congrFun hab (Fin.cast (add_zero s) i)
    have hfix : ∀ q : D, ξ.proj (g x) q.2.1 = q.2.1 →
        inner x q ∈ {y | (ξ.pullback φ).proj (G (p x)) y.2.1 = y.2.1} := by
      intro q hq
      change ξ.proj (φ (G (p x))) q.2.1 = q.2.1
      rw [← hgx]
      exact hq
    refine ⟨fun _ _ => mem_univ _, fun a ha b hb hab => ?_, fun t _ => ?_⟩
    · rw [hΦa, hΦa] at hab
      have h₀ : ∀ q : D, (Φ x q).1 = (FM (p x) (inner x q)).1 ∧
          (Φ x q).2.1 = (FM (p x) (inner x q)).2.1 ∧ (Φ x q).2.2 = appendStab (s + 1) 0
            (Fin.snoc (α := fun _ => ℝ) (FM (p x) (inner x q)).2.2 (side x q).1,
              (side x q).2) := fun q => ⟨rfl, rfl, rfl⟩
      rw [← hΦa, ← hΦa] at hab
      have h₁ : (FM (p x) (inner x a)).1 = (FM (p x) (inner x b)).1 :=
        (h₀ a).1.symm.trans ((congrArg Prod.fst hab).trans (h₀ b).1)
      have h₂ : (FM (p x) (inner x a)).2.1 = (FM (p x) (inner x b)).2.1 :=
        (h₀ a).2.1.symm.trans ((congrArg (fun y => y.2.1) hab).trans (h₀ b).2.1)
      have h₃ := (appendStab (s + 1) 0).injective
        ((h₀ a).2.2.symm.trans ((congrArg (fun y => y.2.2) hab).trans (h₀ b).2.2))
      obtain ⟨h₄, h₅⟩ := Prod.ext_iff.1 h₃
      have h₄' : Fin.snoc (α := fun _ => ℝ) (FM (p x) (inner x a)).2.2 (side x a).1 =
          Fin.snoc (α := fun _ => ℝ) (FM (p x) (inner x b)).2.2 (side x b).1 := h₄
      obtain ⟨h₆, h₇⟩ := Fin.snoc_inj.1 h₄'
      have h₈ := hFb.injOn (hfix a ha) (hfix b hb) (Prod.ext h₁ (Prod.ext h₂ h₆))
      have h₉ : DG (p x) (A x a.1) = DG (p x) (A x b.1) := congrArg Prod.fst h₈
      have ha1 : a.1 = b.1 := (bijective_discMap x.1).1 (Prod.ext (hDGb.1 h₉) h₇)
      have ha2 : a.2.1 = b.2.1 := congrArg (fun y => y.2.1) h₈
      have ha3 : a.2.2 = b.2.2 := hcast (congrArg (fun y => y.2.2) h₈)
      exact Prod.ext ha1 (Prod.ext ha2 ha3)
    · set t' := (appendStab (s + 1) 0).symm t.2.2 with ht'
      obtain ⟨y, hy, hyt⟩ := hFb.surjOn (mem_univ
        (t.1, t.2.1, Fin.init (α := fun _ => ℝ) t'.1))
      obtain ⟨v, hv⟩ := hDGb.2 y.1
      obtain ⟨q₁, hq₁⟩ := (bijective_discMap x.1).2 (v, t'.1 (Fin.last s))
      set c : Fin (s + 0) → ℝ := fun i => y.2.2 (Fin.cast (add_zero s) i) with hc
      have hcc : castC c = y.2.2 := rfl
      have hA1 : A x q₁ = v := congrArg Prod.fst hq₁
      have hN : discNormal x.1 q₁ = t'.1 (Fin.last s) := congrArg Prod.snd hq₁
      have hin : inner x (q₁, y.2.1, c) = y := by
        change (DG (p x) (A x q₁), y.2.1, castC c) = y
        rw [hA1, hv, hcc]
        rfl
      refine ⟨(q₁, y.2.1, c), ?_, ?_⟩
      · change ξ.proj (g x) y.2.1 = y.2.1
        rw [hgx]
        exact hy
      rw [hΦa, hin]
      change normalOutput s (F.toFun (G (p x)) y, discNormal x.1 q₁, lastC c) = t
      rw [hyt, hN]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      change appendStab (s + 1) 0 (Fin.snoc (α := fun _ => ℝ) (Fin.init (α := fun _ => ℝ) t'.1)
        (t'.1 (Fin.last s)), lastC c) = t.2.2
      rw [Fin.snoc_init_self, Subsingleton.elim (lastC c) t'.2, Prod.mk.eta, ht',
        ContinuousLinearEquiv.apply_symm_apply]
  · have hz : ‖(z : F₁)‖ = 1 := mem_sphere_zero_iff_norm.1 z.2
    set C : F₂ →L[ℝ] F₁ := mvfderiv (𝓡 k) ((↑) : HandleSphere (k + 1) → F₁) z with hC
    have horth : ⟪(z : F₁), C v⟫ = 0 := by
      have h : C v ∈ (ℝ ∙ (z : F₁))ᗮ := by
        have hr := range_mvfderiv_subtypeVal (n := k) z
        have hm : C v ∈ LinearMap.range C.toLinearMap := ⟨v, rfl⟩
        exact (SetLike.ext_iff.1 hr (C v)).1 hm
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 h
    have hin : ⟪(z : F₁), C v + r • (z : F₁)⟫ = r := by
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, horth, hz, one_pow,
        mul_one, zero_add]
    have hbase : p (sphereToBall z) = modelTube k j (z, 0) := (modelTube_zero j z).symm
    have hfm : HasMFDerivAt (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) f (z, 0)
        ((chartDeriv G (modelTube k j (z, 0))).comp (modelDeriv z 0)) := by
      have hfun : f = G ∘ modelTube k j := funext hf
      rw [hfun]
      have hGd : HasMFDerivAt 𝓘(ℝ, V) (manifoldModel (2 * k + 1)) G (modelTube k j (z, 0))
          (chartDeriv G (modelTube k j (z, 0))) :=
        (hG.contMDiff.mdifferentiable (by simp) _).hasMFDerivAt
      exact hGd.comp (z, 0) (hasMFDerivAt_modelTube j z 0)
    have hAz : A (sphereToBall z) (C v + r • (z : F₁), e) = modelDeriv z 0 (v, e) := by
      have hDh : ∀ y : F₁, fderiv ℝ (fibreHalf k) 0 y = (2 : ℝ)⁻¹ • y := fun y => by
        rw [hasFDerivAt_fibreHalf_zero.fderiv]
        rfl
      rw [modelDeriv_apply]
      change modelSplit k (C v + r • (z : F₁) -
        (⟪(z : F₁), C v + r • (z : F₁)⟫ + (2 : ℝ)⁻¹ * e 0) • (z : F₁),
          (2 : ℝ)⁻¹ • (splitHead k e).2) = _
      refine congrArg (modelSplit k) (Prod.ext ?_ ?_)
      · simp only [hin, fibreHalf_zero, PiLp.zero_apply, sub_zero, one_smul, hDh, PiLp.smul_apply,
          smul_eq_mul]
        change C v + r • (z : F₁) - (r + (2 : ℝ)⁻¹ * e 0) • (z : F₁) =
          C v + (-((2 : ℝ)⁻¹ * e 0)) • (z : F₁)
        rw [add_smul, neg_smul]
        abel
      · change (2 : ℝ)⁻¹ • (splitHead k e).2 = (splitHead k (fderiv ℝ (fibreHalf k) 0 e)).2
        rw [hDh, map_smul]
        rfl
    have hNz : discNormal (z : F₁) (C v + r • (z : F₁), e) = r := by
      rw [discNormal_apply, hin, hz, one_pow, sub_self, zero_mul, add_zero]
    have hpt : f (z, 0) = G (p (sphereToBall z)) := by rw [hf, hbase]
    have hder : mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) f (z, 0) (v, e) =
        DG (p (sphereToBall z)) (A (sphereToBall z) (C v + r • (z : F₁), e)) := by
      rw [hfm.mfderiv, hAz]
      change chartDeriv G (modelTube k j (z, 0)) (modelDeriv z 0 (v, e)) =
        chartDeriv G (p (sphereToBall z)) (modelDeriv z 0 (v, e))
      rw [hbase]
    have key : ∀ (m m' : M), m = m' → ∀ (a : V) (b : Fin ξ.amb → ℝ) (d : Fin s → ℝ),
        F.toFun m (a, b, d) = F.toFun m' (a, b, d) := by
      rintro m m' rfl a b d
      rfl
    have hy : F.toFun (f (z, 0))
        (mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) f (z, 0) (v, e), w,
          fun i => c (Fin.castAdd 0 i)) =
        FM (p (sphereToBall z)) (inner (sphereToBall z) ((C v + r • (z : F₁), e), w, c)) :=
      (key _ _ hpt _ _ _).trans (congrArg (fun a => F.toFun (G (p (sphereToBall z)))
        (a, w, castC c)) hder)
    intro y
    have hy' : y = FM (p (sphereToBall z))
        (inner (sphereToBall z) ((C v + r • (z : F₁), e), w, c)) := hy
    rw [hy']
    change normalOutput s (_, discNormal (z : F₁) (C v + r • (z : F₁), e), lastC c) = _
    rw [hNz]
    rfl

end Framing

end Novikov.WallSurgery.Odd
