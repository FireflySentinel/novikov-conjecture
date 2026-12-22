module

public import Novikov.WallSurgery.Tori.Normal.Smoothing
public import Novikov.WallSurgery.Tori.Normal.LevelManifold

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Real
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open Novikov.HomotopySphere.Framed (RegularLevel)

variable {K k n : ℕ} {γ : Twist k K} {y y' : StructureRep k n} {e : TwistedEmbedding K γ y}
  {e' : TwistedEmbedding K γ y'} {H : ContinuousMap.Homotopy e.collapse e'.collapse}

structure LevelFunction (H : ContinuousMap.Homotopy e.collapse e'.collapse) where
  toFun : LevelAmbient K k n → Fibre K
  contDiffOn : ContDiffOn ℝ ∞ toFun (levelDom H)
  eq_of_le : ∀ p ∈ levelDom H, 1 / 2 ≤ ‖p.2.1‖ → toFun p = levelFun H p
  normCircle_eq : ∀ p ∈ levelDom H, toFun (normCircle p) = toFun p
  surjective : ∀ p ∈ levelDom H, toFun p = 0 → Surjective (fderiv ℝ toFun p)
  isCompact : IsCompact
    {p | p ∈ levelDom H ∧ (∀ i, ‖p.1 i‖ = 1) ∧ ‖p.2.1‖ ≤ 1 ∧ toFun p = 0}

theorem nonempty_levelFunction (H : ContinuousMap.Homotopy e.collapse e'.collapse) :
    Nonempty (LevelFunction H) := by
  obtain ⟨Φ, h₁, h₂, h₃, h₄, h₅⟩ := exists_level_function H
  exact ⟨⟨Φ, h₁, h₂, h₃, h₄, h₅⟩⟩

variable (K k n) in
abbrev levelRank : ℕ := 2 * n + (k + 1) + K

variable (K k n) in
def levelCoords : (Fin (levelRank K k n) → ℝ) ≃L[ℝ] LevelAmbient K k n :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_fin_fun, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_pi_fintype, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, levelRank]
    omega)

variable (K n) in
def levelEquations : ((Fin n → ℝ) × Fibre K) ≃L[ℝ] (Fin (n + K) → ℝ) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    simp only [Module.finrank_fin_fun, Module.finrank_prod, finrank_euclideanSpace_fin])

namespace LevelFunction

variable (Φ : LevelFunction H)

theorem differentiableAt {p : LevelAmbient K k n} (hp : p ∈ levelDom H) :
    DifferentiableAt ℝ Φ.toFun p :=
  (Φ.contDiffOn.contDiffAt ((isOpen_levelDom H).mem_nhds hp)).differentiableAt (by simp)

theorem fderiv_eq_zero_of_eventually {p v : LevelAmbient K k n} (hp : p ∈ levelDom H)
    (h : ∀ᶠ t : ℝ in 𝓝 0, Φ.toFun (p + t • v) = Φ.toFun p) : fderiv ℝ Φ.toFun p v = 0 := by
  have hl : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
    rwa [one_smul] at h
  have h0 : p + (0 : ℝ) • v = p := by rw [zero_smul, add_zero]
  have h₁ : HasDerivAt (fun t : ℝ => Φ.toFun (p + t • v)) (fderiv ℝ Φ.toFun p v) 0 := by
    have hF : HasFDerivAt Φ.toFun (fderiv ℝ Φ.toFun p) (p + (0 : ℝ) • v) := by
      rw [h0]
      exact (Φ.differentiableAt hp).hasFDerivAt
    exact hF.comp_hasDerivAt (0 : ℝ) hl
  exact h₁.unique ((hasDerivAt_const (0 : ℝ) (Φ.toFun p)).congr_of_eventuallyEq h)

theorem fderiv_radial_circle {p : LevelAmbient K k n} (hp : p ∈ levelDom H) (c : Fin n → ℝ) :
    fderiv ℝ Φ.toFun p (fun i => c i • p.1 i, 0, 0) = 0 := by
  set v : LevelAmbient K k n := (fun i => c i • p.1 i, 0, 0) with hv
  have hc : ContinuousAt (fun t : ℝ => p + t • v) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have h0 : p + (0 : ℝ) • v = p := by rw [zero_smul, add_zero]
  have hmem : ∀ᶠ t : ℝ in 𝓝 0, p + t • v ∈ levelDom H :=
    hc.preimage_mem_nhds ((isOpen_levelDom H).mem_nhds (h0.symm ▸ hp))
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < 1 + t * c i := eventually_all.2 fun i =>
    (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.eventually_const_lt
      (by simp)
  refine Φ.fderiv_eq_zero_of_eventually hp ?_
  filter_upwards [hmem, hpos] with t ht ht'
  have e₁ : normCircle (p + t • v) = normCircle p := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext ?_ ?_)
    · have e₂ : (p + t • v).1 i = ((1 + t * c i : ℝ) : ℂ) * p.1 i := by
        change p.1 i + t • c i • p.1 i = _
        rw [smul_smul, Complex.real_smul]
        push_cast
        ring
      change (‖(p + t • v).1 i‖⁻¹ : ℂ) * (p + t • v).1 i = (‖p.1 i‖⁻¹ : ℂ) * p.1 i
      rw [e₂, norm_mul, Complex.norm_real, Real.norm_of_nonneg (ht' i).le]
      have h₁ : ((1 + t * c i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ht' i).ne'
      push_cast at h₁ ⊢
      field_simp
    · change p.2.1 + t • (0 : EuclideanSpace ℝ (Fin (k + 1))) = p.2.1
      rw [smul_zero, add_zero]
    · change p.2.2 + t • (0 : Fibre K) = p.2.2
      rw [smul_zero, add_zero]
  rw [← Φ.normCircle_eq _ ht, e₁, Φ.normCircle_eq _ hp]

theorem fderiv_radial_ball {p : LevelAmbient K k n} (hp : p ∈ levelDom H) (hb : ‖p.2.1‖ = 1) :
    fderiv ℝ Φ.toFun p (0, p.2.1, 0) = 0 := by
  set v : LevelAmbient K k n := (0, p.2.1, 0) with hv
  have hc : ContinuousAt (fun t : ℝ => p + t • v) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have h0 : p + (0 : ℝ) • v = p := by rw [zero_smul, add_zero]
  have hmem : ∀ᶠ t : ℝ in 𝓝 0, p + t • v ∈ levelDom H :=
    hc.preimage_mem_nhds ((isOpen_levelDom H).mem_nhds (h0.symm ▸ hp))
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, 1 / 2 < 1 + t :=
    (continuous_const.add continuous_id).continuousAt.eventually_const_lt
      (show (1 / 2 : ℝ) < 1 + 0 by norm_num)
  refine Φ.fderiv_eq_zero_of_eventually hp ?_
  filter_upwards [hmem, hpos] with t ht ht'
  have e₁ : p + t • v = (p.1, (1 + t) • p.2.1, p.2.2) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change p.1 + t • (0 : Fin n → ℂ) = p.1
      rw [smul_zero, add_zero]
    · change p.2.1 + t • p.2.1 = (1 + t) • p.2.1
      rw [add_smul, one_smul]
    · change p.2.2 + t • (0 : Fibre K) = p.2.2
      rw [smul_zero, add_zero]
  have h₁ : ‖(p + t • v).2.1‖ = 1 + t := by
    rw [e₁]
    change ‖(1 + t) • p.2.1‖ = _
    rw [norm_smul, hb, mul_one, Real.norm_of_nonneg (by linarith)]
  rw [Φ.eq_of_le _ ht (by rw [h₁]; exact ht'.le), Φ.eq_of_le _ hp (by rw [hb]; norm_num), e₁]
  exact levelFun_radial H (by rw [hb]; norm_num) (by rw [hb, mul_one]; linarith)

def equations (x : Fin (levelRank K k n) → ℝ) : Fin (n + K) → ℝ :=
  levelEquations K n (fun i => ‖(levelCoords K k n x).1 i‖ ^ 2 - 1,
    Φ.toFun (levelCoords K k n x))

def height (_ : LevelFunction H) (x : Fin (levelRank K k n) → ℝ) : ℝ :=
  1 - ‖(levelCoords K k n x).2.1‖ ^ 2

def circleDeriv (p : LevelAmbient K k n) : LevelAmbient K k n →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => (2 • innerSL ℝ (p.1 i)).comp
    ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _))

def ballDeriv (p : LevelAmbient K k n) : LevelAmbient K k n →L[ℝ] ℝ :=
  -((2 • innerSL ℝ p.2.1).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

theorem hasFDerivAt_equations {x : Fin (levelRank K k n) → ℝ}
    (hx : levelCoords K k n x ∈ levelDom H) :
    HasFDerivAt Φ.equations
      ((levelEquations K n : (Fin n → ℝ) × Fibre K →L[ℝ] Fin (n + K) → ℝ).comp
        (((circleDeriv (levelCoords K k n x)).prod
          (fderiv ℝ Φ.toFun (levelCoords K k n x))).comp
            (levelCoords K k n : (Fin (levelRank K k n) → ℝ) →L[ℝ] LevelAmbient K k n))) x := by
  have h₁ : HasFDerivAt (fun p : LevelAmbient K k n => fun i => ‖p.1 i‖ ^ 2 - 1)
      (circleDeriv (levelCoords K k n x)) (levelCoords K k n x) := by
    refine hasFDerivAt_pi.2 fun i => ?_
    exact (((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _) :
      LevelAmbient K k n →L[ℝ] ℂ).hasFDerivAt.norm_sq).sub_const 1
  exact (levelEquations K n).hasFDerivAt.comp x
    ((h₁.prodMk (Φ.differentiableAt hx).hasFDerivAt).comp x (levelCoords K k n).hasFDerivAt)

theorem hasFDerivAt_height (x : Fin (levelRank K k n) → ℝ) :
    HasFDerivAt Φ.height ((ballDeriv (levelCoords K k n x)).comp
      (levelCoords K k n : (Fin (levelRank K k n) → ℝ) →L[ℝ] LevelAmbient K k n)) x := by
  have h₁ : HasFDerivAt (fun p : LevelAmbient K k n => 1 - ‖p.2.1‖ ^ 2)
      (ballDeriv (levelCoords K k n x)) (levelCoords K k n x) :=
    (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _) :
      LevelAmbient K k n →L[ℝ] EuclideanSpace ℝ (Fin (k + 1))).hasFDerivAt.norm_sq).const_sub 1
  exact h₁.comp x (levelCoords K k n).hasFDerivAt

theorem equations_eq_zero_iff (x : Fin (levelRank K k n) → ℝ) :
    Φ.equations x = 0 ↔ (∀ i, ‖(levelCoords K k n x).1 i‖ = 1) ∧
      Φ.toFun (levelCoords K k n x) = 0 := by
  rw [equations, map_eq_zero_iff _ (levelEquations K n).injective, Prod.mk_eq_zero, funext_iff]
  refine and_congr_left' (forall_congr' fun i => ?_)
  rw [Pi.zero_apply, sub_eq_zero, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]

theorem height_nonneg_iff (x : Fin (levelRank K k n) → ℝ) :
    0 ≤ Φ.height x ↔ ‖(levelCoords K k n x).2.1‖ ≤ 1 := by
  rw [height, sub_nonneg, pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]

theorem height_eq_zero_iff (x : Fin (levelRank K k n) → ℝ) :
    Φ.height x = 0 ↔ ‖(levelCoords K k n x).2.1‖ = 1 := by
  rw [height, sub_eq_zero, eq_comm, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]

theorem exists_direction {p : LevelAmbient K k n} (hp : p ∈ levelDom H)
    (ha : ∀ i, ‖p.1 i‖ = 1) (h0 : Φ.toFun p = 0) (c : Fin n → ℝ) (d : Fibre K) :
    ∃ v, circleDeriv p v = c ∧ fderiv ℝ Φ.toFun p v = d := by
  obtain ⟨v, hv⟩ := Φ.surjective p hp h0 d
  set l : Fin n → ℝ := fun i => (c i - circleDeriv p v i) / 2 with hl
  set r : LevelAmbient K k n := (fun i => l i • p.1 i, 0, 0) with hr
  refine ⟨v + r, ?_, ?_⟩
  · funext i
    have h₁ : circleDeriv p r i = 2 * l i := by
      change 2 • inner ℝ (p.1 i) (l i • p.1 i) = 2 * l i
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, ha, one_pow, mul_one, two_nsmul,
        two_mul]
    rw [map_add, Pi.add_apply, h₁, hl]
    ring
  · rw [map_add, hv, hr, Φ.fderiv_radial_circle hp, add_zero]

def levelSet : RegularLevel (levelRank K k n) (k + n) (n + K) where
  dom := levelCoords K k n ⁻¹' levelDom H
  isOpen_dom := (isOpen_levelDom H).preimage (levelCoords K k n).continuous
  map := Φ.equations
  height := Φ.height
  contDiffOn_map := by
    have h₁ : ContDiff ℝ ∞ fun p : LevelAmbient K k n => fun i => ‖p.1 i‖ ^ 2 - 1 :=
      contDiff_pi.2 fun i => ((contDiff_pi.1 contDiff_fst i).norm_sq ℝ).sub contDiff_const
    exact (levelEquations K n).contDiff.comp_contDiffOn
      ((h₁.contDiffOn.prodMk Φ.contDiffOn).comp (levelCoords K k n).contDiff.contDiffOn
        fun x hx => hx)
  contDiffOn_height := by
    have h₁ : ContDiff ℝ ∞ fun p : LevelAmbient K k n => 1 - ‖p.2.1‖ ^ 2 :=
      contDiff_const.sub ((contDiff_fst.comp contDiff_snd).norm_sq ℝ)
    exact (h₁.comp (levelCoords K k n).contDiff).contDiffOn
  dim_eq := by
    unfold levelRank
    omega
  isCompact := by
    have h : {x | x ∈ levelCoords K k n ⁻¹' levelDom H ∧ Φ.equations x = 0 ∧ 0 ≤ Φ.height x} =
        (levelCoords K k n).symm ''
          {p | p ∈ levelDom H ∧ (∀ i, ‖p.1 i‖ = 1) ∧ ‖p.2.1‖ ≤ 1 ∧ Φ.toFun p = 0} := by
      ext x
      constructor
      · rintro ⟨hx, h₁, h₂⟩
        rw [equations_eq_zero_iff] at h₁
        rw [height_nonneg_iff] at h₂
        exact ⟨_, ⟨hx, h₁.1, h₂, h₁.2⟩, (levelCoords K k n).symm_apply_apply x⟩
      · rintro ⟨p, ⟨hp, ha, hb, h0⟩, rfl⟩
        rw [mem_ofPred_eq, mem_preimage, equations_eq_zero_iff, height_nonneg_iff,
          (levelCoords K k n).apply_symm_apply]
        exact ⟨hp, ⟨ha, h0⟩, hb⟩
    rw [h]
    exact Φ.isCompact.image (levelCoords K k n).symm.continuous
  surjective_fderiv x hx h₁ _ := by
    rw [equations_eq_zero_iff] at h₁
    rw [(Φ.hasFDerivAt_equations hx).fderiv]
    intro c
    obtain ⟨v, hv₁, hv₂⟩ := Φ.exists_direction hx h₁.1 h₁.2 ((levelEquations K n).symm c).1
      ((levelEquations K n).symm c).2
    refine ⟨(levelCoords K k n).symm v, ?_⟩
    change levelEquations K n (circleDeriv _ (levelCoords K k n ((levelCoords K k n).symm v)),
      fderiv ℝ Φ.toFun _ (levelCoords K k n ((levelCoords K k n).symm v))) = c
    rw [(levelCoords K k n).apply_symm_apply, hv₁, hv₂, Prod.mk.eta,
      (levelEquations K n).apply_symm_apply]
  surjective_boundary x hx h₁ h₂ := by
    rw [equations_eq_zero_iff] at h₁
    rw [height_eq_zero_iff] at h₂
    rw [(Φ.hasFDerivAt_equations hx).fderiv, (Φ.hasFDerivAt_height x).fderiv]
    rintro ⟨c, t⟩
    set p := levelCoords K k n x with hp
    obtain ⟨v, hv₁, hv₂⟩ := Φ.exists_direction hx h₁.1 h₁.2 ((levelEquations K n).symm c).1
      ((levelEquations K n).symm c).2
    set μ := (ballDeriv p v - t) / 2 with hμ
    set r : LevelAmbient K k n := (0, p.2.1, 0) with hr
    have hr₁ : circleDeriv p r = 0 := funext fun i => by
      change 2 • inner ℝ (p.1 i) (0 : ℂ) = 0
      rw [inner_zero_right, smul_zero]
    have hr₂ : fderiv ℝ Φ.toFun p r = 0 := Φ.fderiv_radial_ball hx h₂
    have hr₃ : ballDeriv p r = -2 := by
      change -(2 • inner ℝ p.2.1 p.2.1) = -2
      rw [real_inner_self_eq_norm_sq, h₂, one_pow, two_nsmul]
      norm_num
    refine ⟨(levelCoords K k n).symm (v + μ • r), Prod.ext ?_ ?_⟩
    · change levelEquations K n
        (circleDeriv p (levelCoords K k n ((levelCoords K k n).symm (v + μ • r))),
          fderiv ℝ Φ.toFun p (levelCoords K k n ((levelCoords K k n).symm (v + μ • r)))) = c
      rw [(levelCoords K k n).apply_symm_apply, map_add, map_add, map_smul, map_smul, hr₁, hr₂,
        smul_zero, smul_zero, add_zero, add_zero, hv₁, hv₂, Prod.mk.eta,
        (levelEquations K n).apply_symm_apply]
    · change ballDeriv p (levelCoords K k n ((levelCoords K k n).symm (v + μ • r))) = t
      rw [(levelCoords K k n).apply_symm_apply, map_add, map_smul, hr₃, hμ, smul_eq_mul]
      ring

abbrev Total : Type := Φ.levelSet.Carrier

def point (x : Φ.Total) : LevelAmbient K k n := levelCoords K k n x.1

theorem point_mem (x : Φ.Total) : Φ.point x ∈ levelDom H := x.2.1

theorem norm_circle (x : Φ.Total) (i : Fin n) : ‖(Φ.point x).1 i‖ = 1 :=
  ((Φ.equations_eq_zero_iff x.1).1 x.2.2.1).1 i

theorem toFun_point (x : Φ.Total) : Φ.toFun (Φ.point x) = 0 :=
  ((Φ.equations_eq_zero_iff x.1).1 x.2.2.1).2

theorem norm_ball_le (x : Φ.Total) : ‖(Φ.point x).2.1‖ ≤ 1 :=
  (Φ.height_nonneg_iff x.1).1 x.2.2.2

def levelPoint (p : LevelAmbient K k n) (hp : p ∈ levelDom H) (ha : ∀ i, ‖p.1 i‖ = 1)
    (hb : ‖p.2.1‖ ≤ 1) (h0 : Φ.toFun p = 0) : Φ.Total :=
  ⟨(levelCoords K k n).symm p, by
    change (levelCoords K k n) ((levelCoords K k n).symm p) ∈ levelDom H
    rwa [(levelCoords K k n).apply_symm_apply], (Φ.equations_eq_zero_iff _).2 (by
      rw [(levelCoords K k n).apply_symm_apply]
      exact ⟨ha, h0⟩), (Φ.height_nonneg_iff _).2 (by
      rw [(levelCoords K k n).apply_symm_apply]
      exact hb)⟩

theorem point_levelPoint (p : LevelAmbient K k n) (hp : p ∈ levelDom H) (ha : ∀ i, ‖p.1 i‖ = 1)
    (hb : ‖p.2.1‖ ≤ 1) (h0 : Φ.toFun p = 0) : Φ.point (Φ.levelPoint p hp ha hb h0) = p :=
  (levelCoords K k n).apply_symm_apply p

theorem point_injective : Injective Φ.point := fun _ _ h =>
  Subtype.ext ((levelCoords K k n).injective h)

theorem continuous_point : Continuous Φ.point :=
  (levelCoords K k n).continuous.comp continuous_subtype_val

theorem mem_boundary_iff (x : Φ.Total) :
    x ∈ (manifoldModel (k + n + 1)).boundary Φ.Total ↔ ‖(Φ.point x).2.1‖ = 1 :=
  (Φ.levelSet.isBoundaryPoint_iff x).trans (Φ.height_eq_zero_iff x.1)

theorem levelFun_point {x : Φ.Total} (h : 1 / 2 ≤ ‖(Φ.point x).2.1‖) :
    levelValue H (Φ.point x) = ((0 : Fibre K) : FibreSphere K) := by
  rw [← coe_levelFun H (Φ.point_mem x), ← Φ.eq_of_le _ (Φ.point_mem x) h, Φ.toFun_point]

end LevelFunction

end Novikov.WallSurgery.Tori
