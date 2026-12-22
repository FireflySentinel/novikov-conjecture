module

public import Novikov.WallSurgery.Tori.CoverDegree
public import Novikov.WallSurgery.Tori.TargetDegree
public import Novikov.WallSurgery.Tori.PoincareDuality
public import Novikov.WallSurgery.Even.Fundamental

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.LefschetzDuality (IsLocalGenerator translate IsCollaredManifold)
open _root_.Novikov.WallSurgery.Even (UniversalCover IsPoincarePair twistRelations
  simplexCoord continuous_simplexCoord isLocalGenerator_simplexCoord sub_mem_of_homotopy
  sliceSimplex simplexCoord_injective simplexCoord_ne_zero_of_mem_boundary)

theorem exists_unit_sub_of_isLocalGenerator {Y : Type} [TopologicalSpace Y] {n : ℕ} {x : Y}
    {z z' : Chains ℤ Y n} (h : IsLocalGenerator n x z) (h' : IsLocalGenerator n x z') :
    ∃ s : ℤ, s * s = 1 ∧ z - s • z' ∈ LinearMap.range (boundary ℤ n) ⊔
      supportedIn ℤ ({x}ᶜ : Set Y) n := by
  obtain ⟨hc, e, he⟩ := h
  obtain ⟨hc', e', he'⟩ := h'
  set C := Relative.complex ℤ ({x}ᶜ : Set Y) with hC
  set a := C.cycleClass _ hc with ha
  set b := C.cycleClass _ hc' with hb
  have hab : a = e' a • b := by
    refine e'.injective ?_
    rw [map_zsmul,he',smul_eq_mul,mul_one]
  have m : (supportedComplex ℤ ({x}ᶜ : Set Y)).projection.f n (z - e' a • z') ∈
      C.boundaries n := by
    have c : C.cycleClass _ hc = C.cycleClass _ (Submodule.smul_mem _ (e' a) hc') := by
      rw [Complex.cycleClass_smul]
      exact hab
    have d := (C.cycleClass_eq_iff _ _).1 c
    refine (congrArg (fun u => u ∈ C.boundaries n) ?_).mpr d
    exact (map_sub _ _ _).trans (congrArg _ (map_zsmul _ _ _))
  obtain ⟨y, hy⟩ := (supportedComplex ℤ ({x}ᶜ : Set Y)).projection_mem_boundaries.1 m
  have u : e' a * e b = 1 := by
    have c := congrArg e hab
    rw [he,map_zsmul,smul_eq_mul] at c
    exact c.symm
  refine ⟨e' a, ?_, Submodule.mem_sup.2 ⟨_, ⟨y, rfl⟩, _, hy, add_sub_cancel _ _⟩⟩
  rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ u) with h | h <;> rw [h] <;> norm_num


theorem zsmul_eq_zero_of_isLocalGenerator {Y : Type} [TopologicalSpace Y] {n : ℕ} {x : Y}
    {z : Chains ℤ Y n} (h : IsLocalGenerator n x z) {m : ℤ}
    (hm : m • z ∈ LinearMap.range (boundary ℤ n) ⊔ supportedIn ℤ ({x}ᶜ : Set Y) n) :
    m = 0 := by
  obtain ⟨hc, e, he⟩ := h
  set C := Relative.complex ℤ ({x}ᶜ : Set Y) with hC
  have c : C.cycleClass _ (Submodule.smul_mem _ m hc) = 0 := by
    refine (C.cycleClass_eq_zero_iff _).2 ?_
    obtain ⟨_, ⟨a, rfl⟩, s, hs, hsm⟩ := Submodule.mem_sup.1 hm
    have b : (supportedComplex ℤ ({x}ᶜ : Set Y)).projection.f n (m • z) ∈ C.boundaries n := by
      refine (supportedComplex ℤ ({x}ᶜ : Set Y)).projection_mem_boundaries.2 ⟨a, ?_⟩
      change m • z - boundary ℤ n a ∈ supportedIn ℤ ({x}ᶜ : Set Y) n
      rwa [← hsm,add_sub_cancel_left]
    exact (congrArg (fun u => u ∈ C.boundaries n) (map_zsmul _ _ _)).mp b
  rw [C.cycleClass_smul m hc] at c
  have d := congrArg e c
  rw [map_smul,map_zero,he,smul_eq_mul,mul_one] at d
  exact d

theorem push_sub_mem_of_sum' {π : Type} [Group π] {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (U : UniversalCover π Y) {m : ℕ} (w : Chains ℤ U.space (m + 1))
    (μ : C(Simplex (m + 1), U.space)) (x : U.space) (s : ℤ) (hs : s * s = 1)
    (hz : (supportedComplex ℤ ({U.proj x}ᶜ : Set Y)).projection.f (m + 1)
        (push ℤ U.proj (m + 1) w) ∈ (Relative.complex ℤ ({U.proj x}ᶜ : Set Y)).cycles (m + 1))
    (hfibre : ∀ a, U.proj (μ a) = U.proj x → μ a = x)
    (hμ : (supportedComplex ℤ ({U.proj x}ᶜ : Set Y)).projection.f (m + 1)
        (generator (U.proj.comp μ)) ∈ (Relative.complex ℤ ({U.proj x}ᶜ : Set Y)).cycles (m + 1))
    (hsum : ∀ᶠ S : Finset π in atTop,
      ∑ g ∈ S, push ℤ (translate π g) (m + 1) w - s • generator μ ∈
        LinearMap.range (boundary ℤ (m + 1)) ⊔
          supportedIn ℤ ({x}ᶜ : Set U.space) (m + 1)) :
    push ℤ U.proj (m + 1) w - s • generator (U.proj.comp μ) ∈
      LinearMap.range (boundary ℤ (m + 1)) ⊔
        supportedIn ℤ ({U.proj x}ᶜ : Set Y) (m + 1) :=
  Even.push_sub_mem_of_sum U.isQuotientCoveringMap w μ x (Units.mkOfMulEqOne s s hs) hz hfibre hμ
    hsum

section Sum

variable {π : Type} [Group π] {Y : Type} [TopologicalSpace Y] [T2Space Y]
  (U : UniversalCover π Y)

omit [T2Space Y] in
theorem free_of_universalCover (g : π) (x : U.space) (h : g • x = x) : g = 1 := by
  obtain ⟨V, hV, hd⟩ := U.isQuotientCoveringMap.disjoint x
  have hx : x ∈ V := mem_of_mem_nhds hV
  exact hd g ⟨x, ⟨x, hx, h⟩, hx⟩

theorem finite_translates (x : U.space) {m : ℕ} (τ : C(Simplex m, U.space)) :
    Set.Finite {g : π | ∃ a, g • τ a = x} := by
  classical
  have hcov := U.isQuotientCoveringMap.isCoveringMap
  have : DiscreteTopology (U.proj ⁻¹' {U.proj x}) := (hcov (U.proj x)).1
  set K : Set U.space := range τ ∩ U.proj ⁻¹' {U.proj x} with hK
  have hKc : IsCompact K :=
    (isCompact_range τ.continuous).inter_right (isClosed_singleton.preimage U.proj.continuous)
  have hKf : K.Finite := by
    refine hKc.finite ?_
    exact (isDiscrete_iff_discreteTopology.2 this).mono inter_subset_right
  have hsub : {g : π | ∃ a, g • τ a = x} ⊆ (fun g : π => g⁻¹ • x) ⁻¹' K := by
    rintro g ⟨a, ha⟩
    have e : g⁻¹ • x = τ a := by rw [← ha,inv_smul_smul]
    refine ⟨⟨a, e.symm⟩, ?_⟩
    change U.proj (g⁻¹ • x) = U.proj x
    exact U.proj_smul _ _
  refine (hKf.preimage fun g _ g' _ h => ?_).subset hsub
  have c : (g' * g⁻¹) • x = x := by
    change g⁻¹ • x = g'⁻¹ • x at h
    rw [mul_smul,h,smul_inv_smul]
  have := free_of_universalCover U _ x c
  exact (mul_inv_eq_one.1 this).symm

theorem sum_twistRelations_mem (x : U.space) (m : ℕ) (c : Chains ℤ U.space m)
    (hc : c ∈ twistRelations (E := U.space) (1 : π →* ℤˣ) m) :
    ∀ᶠ S : Finset π in atTop, ∑ g ∈ S, push ℤ (translate π g) m c ∈
      supportedIn ℤ ({x}ᶜ : Set U.space) m := by
  classical
  have base : ∀ d : Chains ℤ U.space m, ∃ F : Finset π, ∀ g ∉ F,
      push ℤ (translate π g) m d ∈ supportedIn ℤ ({x}ᶜ : Set U.space) m := by
    intro d
    induction d using Chains.induction with
    | z => exact ⟨∅, fun g _ => by rw [map_zero]; exact zero_mem _⟩
    | add a b ha hb =>
      obtain ⟨F, hF⟩ := ha
      obtain ⟨G, hG⟩ := hb
      refine ⟨F ∪ G, fun g hg => ?_⟩
      rw [Finset.notMem_union] at hg
      rw [map_add]
      exact add_mem (hF g hg.1) (hG g hg.2)
    | unit τ r =>
      refine ⟨(finite_translates U x τ).toFinset, fun g hg => ?_⟩
      rw [map_smul,push_generator]
      refine Submodule.smul_mem _ _ (generator_mem_supported fun a h => hg ?_)
      exact (finite_translates U x τ).mem_toFinset.2 ⟨a, h⟩
  refine Submodule.span_induction
    (p := fun c _ => ∀ᶠ S : Finset π in atTop, ∑ g ∈ S, push ℤ (translate π g) m c ∈
      supportedIn ℤ ({x}ᶜ : Set U.space) m) ?_ ?_ ?_ ?_ hc
  · rintro _ ⟨⟨g₀, d⟩, rfl⟩
    obtain ⟨F, hF⟩ := base d
    filter_upwards [eventually_ge_atTop (F ∪ F.image (fun h => h * g₀⁻¹))] with S hS
    have hS₁ : F ⊆ S := Finset.union_subset_left hS
    have hS₂ : F ⊆ S.image (fun g => g * g₀) := fun h hh => by
      refine Finset.mem_image.2 ⟨h * g₀⁻¹, Finset.union_subset_right hS
        (Finset.mem_image_of_mem _ hh), inv_mul_cancel_right _ _⟩
    have part : ∀ T : Finset π, F ⊆ T →
        ∑ g ∈ T, push ℤ (translate π g) m d - ∑ g ∈ F, push ℤ (translate π g) m d ∈
          supportedIn ℤ ({x}ᶜ : Set U.space) m := fun T hT => by
      rw [← Finset.sum_sdiff_eq_sub hT]
      exact Submodule.sum_mem _ fun g hg => hF g (Finset.mem_sdiff.1 hg).2
    have e : ∑ g ∈ S, push ℤ (translate π g) m
          (push ℤ (translate π g₀) m d - ((1 : π →* ℤˣ) g₀ : ℤ) • d) =
        ∑ g ∈ S.image (fun g => g * g₀), push ℤ (translate π g) m d -
          ∑ g ∈ S, push ℤ (translate π g) m d := by
      rw [Finset.sum_image fun a _ b _ h => mul_right_cancel h,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [MonoidHom.one_apply,Units.val_one,one_smul,map_sub,push_comp]
      have e : (translate π g : C(U.space, U.space)).comp (translate π g₀) =
          translate π (g * g₀) := ContinuousMap.ext fun y => (mul_smul g g₀ y).symm
      rw [e]
    change ∑ g ∈ S, push ℤ (translate π g) m (_ - _) ∈ _
    rw [e]
    have r := sub_mem (part _ hS₂) (part _ hS₁)
    rwa [sub_sub_sub_cancel_right] at r
  · exact Eventually.of_forall fun S => by
      simp only [map_zero,Finset.sum_const_zero]
      exact zero_mem _
  · intro a b _ _ ha hb
    filter_upwards [ha, hb] with S h₁ h₂
    simp only [map_add,Finset.sum_add_distrib]
    exact add_mem h₁ h₂
  · intro r a _ ha
    filter_upwards [ha] with S h
    simp only [map_smul,← Finset.smul_sum]
    exact Submodule.smul_mem _ _ h

theorem sum_translate_mem {m : ℕ} (z : Chains ℤ U.space (m + 1)) (σ : C(Simplex (m + 1), U.space))
    (x : U.space) (s : ℤ) (hσ : ∀ a, U.proj (σ a) = U.proj x → σ a = x)
    (h : push ℤ U.proj (m + 1) z - s • generator (U.proj.comp σ) ∈
      LinearMap.range (boundary ℤ (m + 1)) ⊔
        supportedIn ℤ ({U.proj x}ᶜ : Set Y) (m + 1)) :
    ∀ᶠ S : Finset π in atTop,
      ∑ g ∈ S, push ℤ (translate π g) (m + 1) z - s • generator σ ∈
        LinearMap.range (boundary ℤ (m + 1)) ⊔
          supportedIn ℤ ({x}ᶜ : Set U.space) (m + 1) := by
  classical
  obtain ⟨_, ⟨a, rfl⟩, r, hr, he⟩ := Submodule.mem_sup.1 h
  set a' := simplexLift U (m + 1 + 1) a with ha'
  set r' := simplexLift U (m + 1) r with hr'
  have hr'' := simplexLift_supported U (m + 1) hr
  set c := z - s • generator σ - boundary ℤ (m + 1) a' - r' with hc
  have pc : push ℤ U.proj (m + 1) c = 0 := by
    rw [hc,map_sub,map_sub,map_sub,map_smul,push_generator,push_boundary,ha',hr',
      push_simplexLift,push_simplexLift,← he]
    abel
  have tw := mem_twistRelations_of_push_eq_zero U (m + 1) c pc
  have one : ∀ᶠ S : Finset π in atTop, (1 : π) ∈ S := by
    filter_upwards [eventually_ge_atTop ({1} : Finset π)] with S hS
    exact hS (Finset.mem_singleton_self _)
  filter_upwards [sum_twistRelations_mem U x (m + 1) c tw, one] with S hS h1
  have hz : z = s • generator σ + boundary ℤ (m + 1) a' + r' + c := by
    rw [hc]
    abel
  have others : ∑ g ∈ S.erase 1, push ℤ (translate π g) (m + 1) (generator σ) ∈
      supportedIn ℤ ({x}ᶜ : Set U.space) (m + 1) := by
    refine Submodule.sum_mem _ fun g hg => ?_
    rw [push_generator]
    refine generator_mem_supported fun t ht => (Finset.mem_erase.1 hg).1 ?_
    change g • σ t = x at ht
    have e₁ : U.proj (σ t) = U.proj x := by rw [← ht,U.proj_smul]
    have e₂ := hσ t e₁
    rw [e₂] at ht
    exact free_of_universalCover U g x ht
  have sσ : ∑ g ∈ S, push ℤ (translate π g) (m + 1) (generator σ) - generator σ ∈
      supportedIn ℤ ({x}ᶜ : Set U.space) (m + 1) := by
    rw [← Finset.add_sum_erase _ _ h1]
    have e : (translate π (1 : π) : C(U.space, U.space)) = ContinuousMap.id _ :=
      ContinuousMap.ext fun y => one_smul π y
    rw [e,push_id,add_sub_cancel_left]
    exact others
  have sa : ∑ g ∈ S, push ℤ (translate π g) (m + 1) (boundary ℤ (m + 1) a') =
      boundary ℤ (m + 1) (∑ g ∈ S, push ℤ (translate π g) (m + 1 + 1) a') := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun g _ => push_boundary ℤ _ _ _
  have sr : ∑ g ∈ S, push ℤ (translate π g) (m + 1) r' ∈
      supportedIn ℤ ({x}ᶜ : Set U.space) (m + 1) := by
    refine Submodule.sum_mem _ fun g _ => push_supportedIn ℤ (translate π g)
      (A := U.proj ⁻¹' ({U.proj x}ᶜ : Set Y)) (U := ({x}ᶜ : Set U.space))
      (fun y (hy : U.proj y ≠ U.proj x) (hyx : g • y = x) => hy (by rw [← hyx,U.proj_smul]))
      _ hr''
  have total : ∑ g ∈ S, push ℤ (translate π g) (m + 1) z - s • generator σ =
      boundary ℤ (m + 1) (∑ g ∈ S, push ℤ (translate π g) (m + 1 + 1) a') +
        (s • (∑ g ∈ S, push ℤ (translate π g) (m + 1) (generator σ) - generator σ) +
          ∑ g ∈ S, push ℤ (translate π g) (m + 1) r' +
            ∑ g ∈ S, push ℤ (translate π g) (m + 1) c) := by
    conv_lhs => rw [hz]
    simp only [map_add,map_smul,Finset.sum_add_distrib,← Finset.smul_sum,sa]
    rw [smul_sub]
    abel
  rw [total]
  exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _)
    (add_mem (add_mem (Submodule.smul_mem _ _ sσ) sr) hS)

end Sum

theorem coverShift_symm_apply {j n : ℕ} {l : Fin n → ℕ} (hl : ∀ i, l i ≠ 0)
    (u : (targetCover j n).space) :
    (coverShift j hl).symm u = (u.1, fun i => u.2 i / (l i : ℝ)) := by
  refine (coverShift j hl).injective ?_
  rw [Homeomorph.apply_symm_apply]
  refine Prod.ext rfl (funext fun i => ?_)
  change u.2 i = (l i : ℝ) * (u.2 i / (l i : ℝ))
  have : (l i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hl i)
  field_simp

theorem exists_small_chart {k n N : ℕ} (h : k + 1 + n = N + 1) :
    ∃ ρ : (Fin (N + 1) → ℝ) → EuclideanSpace ℝ (Fin (k + 1)) × (Fin n → ℝ),
      Continuous ρ ∧ Injective ρ ∧ IsOpenMap ρ ∧ ρ 0 = 0 ∧ ∀ v, ‖ρ v‖ < 1 / 4 := by
  let L : (Fin (N + 1) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) × (Fin n → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
        finrank_euclideanSpace_fin, h])
  set F := EuclideanSpace ℝ (Fin (k + 1)) × (Fin n → ℝ) with hF
  let q : F ≃ₜ F := Homeomorph.smulOfNeZero (1 / 4 : ℝ) (by norm_num)
  let B : F → F := fun w => (Homeomorph.unitBall w : F)
  have hB : IsOpenMap B := isOpen_ball.isOpenMap_subtype_val.comp Homeomorph.unitBall.isOpenMap
  refine ⟨fun v => q (B (L v)), q.continuous.comp ((continuous_subtype_val.comp
    Homeomorph.unitBall.continuous).comp L.continuous), ?_, q.isOpenMap.comp (hB.comp
      L.toHomeomorph.isOpenMap), ?_, fun v => ?_⟩
  · exact q.injective.comp ((Subtype.val_injective.comp Homeomorph.unitBall.injective).comp
      L.injective)
  · change (1 / 4 : ℝ) • (Homeomorph.unitBall (L 0) : F) = 0
    rw [map_zero,Homeomorph.coe_unitBall_apply_zero,smul_zero]
  · change ‖(1 / 4 : ℝ) • (Homeomorph.unitBall (L v) : F)‖ < 1 / 4
    have b := mem_ball_zero_iff.1 (Homeomorph.unitBall (L v)).2
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    linarith

def chartPoint {k n : ℕ} (w : EuclideanSpace ℝ (Fin (k + 1)) × (Fin n → ℝ)) :
    (targetCover (k + 1) n).space :=
  (discPoint w.1, w.2)

theorem continuous_chartPoint {k n : ℕ} : Continuous (chartPoint (k := k) (n := n)) :=
  (continuous_discPoint.comp continuous_fst).prodMk continuous_snd

theorem chartPoint_injective {k n : ℕ} {w w' : EuclideanSpace ℝ (Fin (k + 1)) × (Fin n → ℝ)}
    (hw : ‖w‖ < 1 / 4) (hw' : ‖w'‖ < 1 / 4)
    (e : (targetCover (k + 1) n).proj (chartPoint w) =
      (targetCover (k + 1) n).proj (chartPoint w')) : w = w' := by
  have small : ∀ v : EuclideanSpace ℝ (Fin (k + 1)) × (Fin n → ℝ), ‖v‖ < 1 / 4 →
      ‖v.1‖ ≤ 1 ∧ ∀ i, |v.2 i| < 1 / 4 := fun v hv =>
    ⟨(norm_fst_le v).trans (by linarith), fun i =>
      lt_of_le_of_lt ((norm_le_pi_norm v.2 i).trans (norm_snd_le v)) hv⟩
  have e₁ : discPoint w.1 = discPoint w'.1 := congrArg Prod.fst e
  have e₂ : torusMk w.2 = torusMk w'.2 := congrArg Prod.snd e
  refine Prod.ext ?_ (funext fun i => ?_)
  · have c := congrArg Subtype.val e₁
    rwa [discPoint_of_le (small w hw).1,discPoint_of_le (small w' hw').1] at c
  · obtain ⟨m, hm⟩ := (torusMk_eq_iff _ _).1 e₂ i
    have a := abs_lt.1 ((small w hw).2 i)
    have b := abs_lt.1 ((small w' hw').2 i)
    have m0 : m = 0 := by
      have h₁ : (-1 : ℝ) < m := by linarith
      have h₂ : (m : ℝ) < 1 := by linarith
      have h₃ : (-1 : ℤ) < m := by exact_mod_cast h₁
      have h₄ : m < 1 := by exact_mod_cast h₂
      omega
    rw [hm,m0,Int.cast_zero,add_zero]

def ballToDisc (k : ℕ) (x : ball (0 : EuclideanSpace ℝ (Fin (k + 1))) (1 / 4)) : Disc (k + 1) :=
  discPoint x.1

theorem isOpenMap_ballToDisc (k : ℕ) : IsOpenMap (ballToDisc k) := by
  intro O hO
  have le : ∀ x : ball (0 : EuclideanSpace ℝ (Fin (k + 1))) (1 / 4), ‖x.1‖ ≤ 1 := fun x =>
    (mem_ball_zero_iff.1 x.2).le.trans (by norm_num)
  have e : ballToDisc k '' O = Subtype.val ⁻¹' (Subtype.val '' O) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (discPoint_of_le (le x)).symm⟩
    · rintro ⟨x, hx, e⟩
      exact ⟨x, hx, Subtype.ext ((discPoint_of_le (le x)).trans e)⟩
  rw [e]
  exact (isOpen_ball.isOpenMap_subtype_val O hO).preimage continuous_subtype_val

theorem isOpenMap_ballTorus (k n : ℕ) :
    IsOpenMap (Prod.map (ballToDisc k) (torusMk (n := n))) :=
  (isOpenMap_ballToDisc k).prodMap (IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
    (Filter.Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective))

theorem isOpenMap_codBall {k n N : ℕ}
    {ρ : (Fin (N + 1) → ℝ) → EuclideanSpace ℝ (Fin (k + 1)) × (Fin n → ℝ)}
    (ho : IsOpenMap ρ) (small : ∀ v, (ρ v).1 ∈ ball (0 : EuclideanSpace ℝ (Fin (k + 1))) (1 / 4)) :
    IsOpenMap fun v => ((⟨(ρ v).1, small v⟩ : ball (0 : EuclideanSpace ℝ (Fin (k + 1))) (1 / 4)),
      (ρ v).2) := by
  intro V hV
  have e : (fun v => ((⟨(ρ v).1, small v⟩ :
        ball (0 : EuclideanSpace ℝ (Fin (k + 1))) (1 / 4)), (ρ v).2)) '' V =
      Prod.map Subtype.val id ⁻¹' (ρ '' V) := by
    ext p
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, e⟩
      have e₁ := congrArg Prod.fst e
      have e₂ := congrArg Prod.snd e
      exact ⟨v, hv, Prod.ext (Subtype.ext e₁) e₂⟩
  rw [e]
  exact (ho V hV).preimage (continuous_subtype_val.prodMap continuous_id)

theorem isOpenMap_proj_chart {k n N : ℕ}
    {ρ : (Fin (N + 1) → ℝ) → EuclideanSpace ℝ (Fin (k + 1)) × (Fin n → ℝ)}
    (ho : IsOpenMap ρ) (hρ : ∀ v, ‖ρ v‖ < 1 / 4) :
    IsOpenMap fun v => (targetCover (k + 1) n).proj (chartPoint (ρ v)) := by
  have small : ∀ v, (ρ v).1 ∈ ball (0 : EuclideanSpace ℝ (Fin (k + 1))) (1 / 4) := fun v =>
    mem_ball_zero_iff.2 ((norm_fst_le _).trans_lt (hρ v))
  have e : (fun v => (targetCover (k + 1) n).proj (chartPoint (ρ v))) =
      Prod.map (ballToDisc k) (torusMk (n := n)) ∘
        fun v => ((⟨(ρ v).1, small v⟩ : ball (0 : EuclideanSpace ℝ (Fin (k + 1))) (1 / 4)),
          (ρ v).2) := funext fun _ => rfl
  rw [e]
  exact (isOpenMap_ballTorus k n).comp (isOpenMap_codBall ho small)

theorem target_transfer {k n N : ℕ} (h : k + 1 + n = N + 1) (hN : 1 ≤ N) {l : Fin n → ℕ}
    (hl : ∀ i, l i ≠ 0) {z : Chains ℤ (targetCover (k + 1) n).space (N + 1)}
    (hz : IsPoincarePair (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n)
      (targetBoundary (k + 1) n : Set (Target (k + 1) n)) N z) :
    cosetSum (l := l) (N + 1) z -
        push ℤ (coverShift (k + 1) hl : C((targetCover (k + 1) n).space,
          (targetCover (k + 1) n).space)) (N + 1) z ∈
      LinearMap.range (boundary ℤ (N + 1)) ⊔
        supportedIn ℤ ((targetCover (k + 1) n).proj ⁻¹'
          (targetBoundary (k + 1) n : Set (Target (k + 1) n))) (N + 1) ⊔
          latticeRelations (E := (targetCover (k + 1) n).space) l (N + 1) := by
  set A : Set (Target (k + 1) n) := (targetBoundary (k + 1) n : Set (Target (k + 1) n)) with hA
  set L : C((targetCover (k + 1) n).space, (targetCover (k + 1) n).space) := (coverShift (k + 1) hl : C((targetCover (k + 1) n).space, (targetCover (k + 1) n).space)) with hL
  set L' : C((targetCover (k + 1) n).space, (targetCover (k + 1) n).space) := ((coverShift (k + 1) hl).symm : C((targetCover (k + 1) n).space, (targetCover (k + 1) n).space)) with hL'
  have : PathConnectedSpace (Target (k + 1) n) :=
    (targetCover (k + 1) n).isQuotientCoveringMap.surjective.pathConnectedSpace (targetCover (k + 1) n).proj.continuous
  have hcol : IsCollaredManifold N A := isCollaredManifold_targetBoundary h
  obtain ⟨ρ, ρc, ρi, ρo, ρ0, ρs⟩ := exists_small_chart (k := k) (n := n) h
  set σ : C(Simplex (N + 1), (targetCover (k + 1) n).space) :=
    ⟨fun a => chartPoint (ρ (simplexCoord (N + 1) a)),
      continuous_chartPoint.comp (ρc.comp continuous_simplexCoord)⟩ with hσ
  set ι : C(Fin (N + 1) → ℝ, Target (k + 1) n) :=
    ⟨fun v => (targetCover (k + 1) n).proj (chartPoint (ρ v)), (targetCover (k + 1) n).proj.continuous.comp
      (continuous_chartPoint.comp ρc)⟩ with hι
  have ιinj : Injective ι := fun v v' e => ρi (chartPoint_injective (ρs v) (ρs v') e)
  have ιo : IsOpenEmbedding ι := IsOpenEmbedding.of_continuous_injective_isOpenMap ι.continuous ιinj
    (isOpenMap_proj_chart ρo ρs)
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Simplex (N + 1), simplexCoord (N + 1) a₀ = 0 := by
    obtain ⟨a, ha⟩ := Even.exists_simplexCoord_eq_smul (n := N + 1)
      (OAI.Analysis.FunctionSimplex.stdSimplex.vertex 0) le_rfl
      (by rw [zero_mul]; exact zero_le_one)
    exact ⟨a, by rw [ha,zero_smul]⟩
  set x₀ : (targetCover (k + 1) n).space := chartPoint 0 with hx₀
  have σ₀ : σ a₀ = x₀ := by
    change chartPoint (ρ (simplexCoord (N + 1) a₀)) = chartPoint 0
    rw [ha₀,ρ0]
  set p₀ : Target (k + 1) n := (targetCover (k + 1) n).proj x₀ with hp₀
  have ι0 : ι 0 = p₀ := by
    change (targetCover (k + 1) n).proj (chartPoint (ρ 0)) = (targetCover (k + 1) n).proj (chartPoint 0)
    rw [ρ0]
  have p₀A : p₀ ∉ A := by
    intro hp
    change ‖((discPoint (0 : EuclideanSpace ℝ (Fin (k + 1)))) :
      EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 at hp
    rw [discPoint_of_le (by rw [norm_zero]; exact zero_le_one),norm_zero] at hp
    exact zero_ne_one hp
  have gen₀ : IsLocalGenerator (N + 1) p₀ (generator ((targetCover (k + 1) n).proj.comp σ)) := by
    have τ := isLocalGenerator_simplexCoord hN
      (⟨simplexCoord (N + 1), continuous_simplexCoord⟩ : C(Simplex (N + 1), Fin (N + 1) → ℝ))
      fun _ => rfl
    have c := (LefschetzDuality.localGenerator_push ιo τ.1).1 τ
    rw [ι0,push_generator] at c
    exact c
  obtain ⟨z₀, hz₀⟩ := exists_isFundamentalChain_target (k := k) (n := n) h hN
  have : Nonempty A := by
    refine ⟨⟨(⟨EuclideanSpace.single 0 1, by simp⟩, 0), ?_⟩⟩
    change ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1
    simp
  obtain ⟨e, -, hez⟩ := exists_sign_sub_push_target h hN hz (M := Target (k + 1) n)
    (B := A) hcol hz₀ (ContinuousMap.id _) (ContinuousMap.HomotopyEquiv.refl _) (fun _ => rfl)
  rw [push_id] at hez
  obtain ⟨s, -, hs⟩ := exists_unit_sub_of_isLocalGenerator (hz₀.isLocalGenerator p₀ p₀A) gen₀
  have supp : A ⊆ {p₀}ᶜ := fun y hy (e : y = p₀) => p₀A (e ▸ hy)
  have suppB : LinearMap.range (boundary ℤ (N + 1)) ⊔ supportedIn ℤ A (N + 1) ≤
      LinearMap.range (boundary ℤ (N + 1)) ⊔ supportedIn ℤ ({p₀}ᶜ : Set _) (N + 1) :=
    sup_le_sup_left (supportedComplex_mono supp (N + 1)) _
  have down : push ℤ (targetCover (k + 1) n).proj (N + 1) z - (e * s) • generator ((targetCover (k + 1) n).proj.comp σ) ∈
      LinearMap.range (boundary ℤ (N + 1)) ⊔ supportedIn ℤ ({p₀}ᶜ : Set _) (N + 1) := by
    have m := sub_mem (Submodule.smul_mem _ e hs) (suppB hez)
    rw [smul_sub,smul_smul] at m
    have c : e • z₀ - (e * s) • generator ((targetCover (k + 1) n).proj.comp σ) -
        (e • z₀ - push ℤ (targetCover (k + 1) n).proj (N + 1) z) =
        push ℤ (targetCover (k + 1) n).proj (N + 1) z - (e * s) • generator ((targetCover (k + 1) n).proj.comp σ) := by abel
    rwa [c] at m
  have unit : (e * s) * (e * s) = 1 := by
    obtain ⟨e', he', hez'⟩ := exists_sign_sub_push_target h hN hz (M := Target (k + 1) n)
      (B := A) hcol hz₀ (ContinuousMap.id _) (ContinuousMap.HomotopyEquiv.refl _) (fun _ => rfl)
    rw [push_id] at hez'
    have g : IsLocalGenerator (N + 1) p₀ (push ℤ (targetCover (k + 1) n).proj (N + 1) z) := by
      have c : push ℤ (targetCover (k + 1) n).proj (N + 1) z - e' • z₀ ∈ LinearMap.range (boundary ℤ (N + 1)) ⊔
          supportedIn ℤ ({p₀}ᶜ : Set _) (N + 1) := by
        have m := neg_mem (suppB hez')
        rwa [neg_sub] at m
      refine LefschetzDuality.localGenerator_congr c ?_
      rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ he') with q | q
      · rw [q,one_smul]
        exact hz₀.isLocalGenerator p₀ p₀A
      · rw [q]
        exact Even.isLocalGenerator_units_smul (-1) (hz₀.isLocalGenerator p₀ p₀A)
    obtain ⟨s', hs', m⟩ := exists_unit_sub_of_isLocalGenerator g gen₀
    have d := sub_mem m down
    have c : push ℤ (targetCover (k + 1) n).proj (N + 1) z - s' • generator ((targetCover (k + 1) n).proj.comp σ) -
        (push ℤ (targetCover (k + 1) n).proj (N + 1) z - (e * s) • generator ((targetCover (k + 1) n).proj.comp σ)) =
        (e * s - s') • generator ((targetCover (k + 1) n).proj.comp σ) := by
      rw [sub_smul]
      abel
    rw [c] at d
    have z0 := zsmul_eq_zero_of_isLocalGenerator gen₀ d
    have : e * s = s' := by omega
    rw [this,hs']
  have up := sum_translate_mem (targetCover (k + 1) n) z σ x₀ (e * s) (fun a ha => by
    change (targetCover (k + 1) n).proj (chartPoint (ρ (simplexCoord (N + 1) a))) = (targetCover (k + 1) n).proj (chartPoint 0) at ha
    rw [← ρ0] at ha
    have c := ρi (chartPoint_injective (ρs _) (ρs _) ha)
    change chartPoint (ρ (simplexCoord (N + 1) a)) = chartPoint 0
    rw [c,ρ0]) down
  set W : Chains ℤ (targetCover (k + 1) n).space (N + 1) := push ℤ L' (N + 1) (cosetSum (l := l) (N + 1) z) with hW
  have L'x : L' x₀ = x₀ := by
    refine (coverShift_symm_apply hl x₀).trans (Prod.ext rfl (funext fun i => ?_))
    change (0 : ℝ) / (l i : ℝ) = 0
    rw [zero_div]
  have L'smul : ∀ (g : FreeAbelian n) (d : ℕ) (c : Chains ℤ (targetCover (k + 1) n).space d),
      push ℤ L' d (push ℤ (translate (FreeAbelian n) (latticeScale l g)) d c) =
        push ℤ (translate (FreeAbelian n) g) d (push ℤ L' d c) := by
    intro g d c
    have e : L'.comp (translate (FreeAbelian n) (latticeScale l g)) =
        (translate (FreeAbelian n) g).comp L' :=
      ContinuousMap.ext fun y => coverShift_symm_smul hl g y
    rw [push_comp,push_comp,e]
  have upW : ∀ᶠ S : Finset (FreeAbelian n) in atTop,
      ∑ g ∈ S, push ℤ (translate (FreeAbelian n) g) (N + 1) W - (e * s) • generator (L'.comp σ) ∈
        LinearMap.range (boundary ℤ (N + 1)) ⊔ supportedIn ℤ ({x₀}ᶜ : Set (targetCover (k + 1) n).space) (N + 1) := by
    classical
    let F : Finset (FreeAbelian n) → Finset (FreeAbelian n) := fun S =>
      (S ×ˢ (Finset.univ : Finset (∀ i, Fin (l i)))).image
        fun q => latticeScale l q.1 * cosetElement q.2
    have hF : Tendsto F atTop atTop := by
      refine tendsto_atTop_finset_of_monotone (fun S S' hS => ?_) fun g => ?_
      · exact Finset.image_subset_image (Finset.product_subset_product_left hS)
      · obtain ⟨q, hq⟩ := cosetDecomposition_surjective (n := n) hl g
        exact ⟨{q.1}, Finset.mem_image.2 ⟨q, Finset.mem_product.2
          ⟨Finset.mem_singleton_self _, Finset.mem_univ _⟩, hq⟩⟩
    filter_upwards [hF.eventually up] with S hS
    have total : ∑ g ∈ S, push ℤ (translate (FreeAbelian n) g) (N + 1) W =
        push ℤ L' (N + 1) (∑ h ∈ F S, push ℤ (translate (FreeAbelian n) h) (N + 1) z) := by
      rw [Finset.sum_image fun q _ r _ h => cosetDecomposition_injective hl h,
        Finset.sum_product,map_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [hW,← L'smul,cosetSum_apply,map_sum]
      exact congrArg _ (Finset.sum_congr rfl fun u _ => push_translate_mul _ _ _ _)
    obtain ⟨_, ⟨a, rfl⟩, r, hr, he⟩ := Submodule.mem_sup.1 hS
    have m : push ℤ L' (N + 1) (boundary ℤ (N + 1) a + r) ∈
        LinearMap.range (boundary ℤ (N + 1)) ⊔
          supportedIn ℤ ({x₀}ᶜ : Set (targetCover (k + 1) n).space) (N + 1) := by
      rw [map_add,push_boundary]
      refine Submodule.add_mem_sup (LinearMap.mem_range_self _ _)
        (push_supportedIn ℤ L' (A := ({x₀}ᶜ : Set (targetCover (k + 1) n).space)) (U := ({x₀}ᶜ : Set (targetCover (k + 1) n).space))
          (fun y (hy : y ≠ x₀) (c : L' y = x₀) => hy ?_) _ hr)
      exact (coverShift (k + 1) hl).symm.injective (c.trans L'x.symm)
    rw [he,map_sub,map_zsmul,push_generator,← total] at m
    exact m
  let M : unitInterval → C((targetCover (k + 1) n).space, (targetCover (k + 1) n).space) := fun τ =>
    ⟨fun u => (u.1, fun i => ((1 - (τ : ℝ)) + (τ : ℝ) / (l i : ℝ)) * u.2 i),
      continuous_fst.prodMk (continuous_pi fun i => continuous_const.mul
        ((continuous_apply i).comp continuous_snd))⟩
  set H : C(unitInterval × Simplex (N + 1), Target (k + 1) n) :=
    ⟨fun q => (targetCover (k + 1) n).proj (M q.1 (σ q.2)), (targetCover (k + 1) n).proj.continuous.comp
      ((continuous_fst.comp (continuous_snd.comp (continuous_id.prodMap σ.continuous)) |>.prodMk
        (continuous_pi fun i => (((continuous_const.sub (continuous_subtype_val.comp
          continuous_fst)).add ((continuous_subtype_val.comp continuous_fst).div_const _)).mul
            ((continuous_apply i).comp (continuous_snd.comp
              (σ.continuous.comp continuous_snd)))))))⟩ with hH
  have homo : generator ((targetCover (k + 1) n).proj.comp σ) - generator ((targetCover (k + 1) n).proj.comp (L'.comp σ)) ∈
      LinearMap.range (boundary ℤ (N + 1)) ⊔ supportedIn ℤ ({p₀}ᶜ : Set _) (N + 1) := by
    have c := sub_mem_of_homotopy H (A := ({p₀}ᶜ : Set (Target (k + 1) n))) (fun τ a ha hp => ?_)
    · have e₀ : H.comp (sliceSimplex 0 (N + 1)) = (targetCover (k + 1) n).proj.comp σ :=
        ContinuousMap.ext fun a => by
          change (targetCover (k + 1) n).proj (M 0 (σ a)) = (targetCover (k + 1) n).proj (σ a)
          refine congrArg (targetCover (k + 1) n).proj (Prod.ext rfl (funext fun i => ?_))
          change ((1 - ((0 : unitInterval) : ℝ)) + ((0 : unitInterval) : ℝ) / (l i : ℝ)) *
            (σ a).2 i = (σ a).2 i
          rw [Set.Icc.coe_zero,sub_zero,zero_div,add_zero,one_mul]
      have e₁ : H.comp (sliceSimplex 1 (N + 1)) = (targetCover (k + 1) n).proj.comp (L'.comp σ) :=
        ContinuousMap.ext fun a => by
          change (targetCover (k + 1) n).proj (M 1 (σ a)) = (targetCover (k + 1) n).proj (L' (σ a))
          refine congrArg (targetCover (k + 1) n).proj (Eq.symm ((coverShift_symm_apply hl (σ a)).trans
            (Prod.ext rfl (funext fun i => ?_))))
          change (σ a).2 i / (l i : ℝ) =
            ((1 - ((1 : unitInterval) : ℝ)) + ((1 : unitInterval) : ℝ) / (l i : ℝ)) * (σ a).2 i
          rw [Set.Icc.coe_one,sub_self,zero_add,one_div_mul_eq_div]
      rwa [e₀,e₁] at c
    · set v := ρ (simplexCoord (N + 1) a) with hv
      set c : Fin n → ℝ := fun i => (1 - (τ : ℝ)) + (τ : ℝ) / (l i : ℝ) with hc
      have cpos : ∀ i, 0 < c i ∧ c i ≤ 1 := by
        intro i
        have h₀ := τ.2.1
        have h₁ := τ.2.2
        have li : (1 : ℝ) ≤ l i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (hl i)
        have q : (τ : ℝ) / (l i : ℝ) ≤ τ := div_le_self h₀ li
        refine ⟨?_, by simp only [hc]; linarith⟩
        rcases eq_or_lt_of_le h₀ with t0 | t0
        · simp only [hc,← t0]
          norm_num
        · have : 0 < (τ : ℝ) / (l i : ℝ) := div_pos t0 (lt_of_lt_of_le one_pos li)
          simp only [hc]
          linarith
      set v' : EuclideanSpace ℝ (Fin (k + 1)) × (Fin n → ℝ) := (v.1, fun i => c i * v.2 i)
        with hv'
      have small : ‖v'‖ < 1 / 4 := by
        refine lt_of_le_of_lt ?_ (ρs (simplexCoord (N + 1) a))
        rw [Prod.norm_def,Prod.norm_def]
        refine max_le_max le_rfl ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)
        change ‖c i * v.2 i‖ ≤ ‖v.2‖
        rw [norm_mul,Real.norm_of_nonneg (cpos i).1.le]
        exact (mul_le_of_le_one_left (norm_nonneg _) (cpos i).2).trans (norm_le_pi_norm v.2 i)
      have e : (targetCover (k + 1) n).proj (chartPoint v') = (targetCover (k + 1) n).proj (chartPoint 0) := hp
      rw [← ρ0] at e
      have z := chartPoint_injective small (ρs 0) e
      rw [ρ0] at z
      have vz : v = 0 := by
        refine Prod.ext (congrArg Prod.fst z :) (funext fun i => ?_)
        have q : c i * v.2 i = 0 := congrFun (congrArg Prod.snd z) i
        exact (mul_eq_zero.1 q).resolve_left (cpos i).1.ne'
      rw [hv,← ρ0] at vz
      exact Even.simplexCoord_ne_zero_of_mem_boundary ha (ρi vz)
  have genL : IsLocalGenerator (N + 1) p₀ (generator ((targetCover (k + 1) n).proj.comp (L'.comp σ))) := by
    refine LefschetzDuality.localGenerator_congr ?_ gen₀
    have m := neg_mem homo
    rwa [neg_sub] at m
  set c' := push ℤ (targetCover (k + 1) n).proj (N + 1) W with hc'
  have cyc : boundary ℤ N c' ∈ supportedIn ℤ A N := by
    set Q : C((targetCover (k + 1) n).space, Target (k + 1) n) := (targetCover (k + 1) n).proj.comp L' with hQ
    have c₁ : c' = push ℤ Q (N + 1) (cosetSum (l := l) (N + 1) z) := by
      rw [hc',hW,push_comp]
    have inv : ∀ g : FreeAbelian n, Q.comp (translate (FreeAbelian n) (latticeScale l g)) = Q :=
      fun g => ContinuousMap.ext fun y => by
        change (targetCover (k + 1) n).proj ((coverShift (k + 1) hl).symm (latticeScale l g • y)) =
          (targetCover (k + 1) n).proj ((coverShift (k + 1) hl).symm y)
        rw [coverShift_symm_smul,(targetCover (k + 1) n).proj_smul]
    have kill : ∀ b ∈ latticeRelations (E := (targetCover (k + 1) n).space) l N, push ℤ Q N b = 0 := by
      intro b hb
      have le : latticeRelations (E := (targetCover (k + 1) n).space) l N ≤ LinearMap.ker (push ℤ Q N) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨⟨g, d⟩, rfl⟩
        change push ℤ Q N (_ - d) = 0
        rw [map_sub,push_comp,inv,sub_self]
      exact le hb
    have mapsQ : MapsTo Q ((targetCover (k + 1) n).proj ⁻¹' A) A := fun y hy => by
      have m := shift_symm_boundary (j := k + 1) hl hy
      exact m
    have bsum : boundary ℤ N (cosetSum (l := l) (N + 1) z) =
        cosetSum (l := l) N (boundary ℤ N z) := by
      rw [cosetSum_apply,cosetSum_apply,map_sum]
      exact Finset.sum_congr rfl fun u _ => (push_boundary ℤ _ _ _).symm
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hz.isTwistedCycle
    rw [c₁,← push_boundary,bsum,← hab,map_add,map_add,
      kill _ (cosetSum_mem_latticeRelations hl N b hb),add_zero,cosetSum_apply,map_sum]
    refine Submodule.sum_mem _ fun u _ => push_supportedIn ℤ Q mapsQ _ ?_
    exact push_supportedIn ℤ (translate (FreeAbelian n) (cosetElement u))
      (A := (targetCover (k + 1) n).proj ⁻¹' A) (U := (targetCover (k + 1) n).proj ⁻¹' A) (fun y hy => deck_boundary _ y hy) _ ha
  have sum := push_sub_mem_of_sum' (targetCover (k + 1) n) W (L'.comp σ) x₀ (e * s) unit (by
      refine (Subcomplex.projection_mem_cycles _).2 ?_
      exact supportedComplex_mono supp N cyc)
    (fun a ha => by
      have c : L' x₀ = x₀ := L'x
      change (targetCover (k + 1) n).proj (L' (σ a)) = (targetCover (k + 1) n).proj x₀ at ha
      change L' (σ a) = x₀
      have e₁ := coverShift_symm_apply hl (σ a)
      change L' (σ a) = _ at e₁
      set v := ρ (simplexCoord (N + 1) a) with hv
      set v' : EuclideanSpace ℝ (Fin (k + 1)) × (Fin n → ℝ) := (v.1, fun i => v.2 i / (l i : ℝ))
        with hv'
      have small : ‖v'‖ < 1 / 4 := by
        refine lt_of_le_of_lt ?_ (ρs (simplexCoord (N + 1) a))
        rw [Prod.norm_def,Prod.norm_def]
        refine max_le_max le_rfl ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)
        change ‖v.2 i / (l i : ℝ)‖ ≤ ‖v.2‖
        have li : (1 : ℝ) ≤ l i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (hl i)
        rw [norm_div,Real.norm_of_nonneg (show (0 : ℝ) ≤ l i by positivity)]
        exact (div_le_self (norm_nonneg _) li).trans (norm_le_pi_norm v.2 i)
      have e₂ : L' (σ a) = chartPoint v' := e₁
      have e₃ : (targetCover (k + 1) n).proj (chartPoint v') = (targetCover (k + 1) n).proj (chartPoint (ρ 0)) := by
        rw [ρ0,← e₂]
        exact ha
      rw [e₂,chartPoint_injective small (ρs 0) e₃,ρ0]) genL.1 upW
  have total : c' - push ℤ (targetCover (k + 1) n).proj (N + 1) z ∈
      LinearMap.range (boundary ℤ (N + 1)) ⊔ supportedIn ℤ ({p₀}ᶜ : Set _) (N + 1) := by
    have m := sub_mem (add_mem sum (Submodule.smul_mem _ (e * s) (neg_mem homo))) down
    have c : push ℤ (targetCover (k + 1) n).proj (N + 1) W - (e * s) • generator ((targetCover (k + 1) n).proj.comp (L'.comp σ)) +
        (e * s) • -(generator ((targetCover (k + 1) n).proj.comp σ) - generator ((targetCover (k + 1) n).proj.comp (L'.comp σ))) -
        (push ℤ (targetCover (k + 1) n).proj (N + 1) z - (e * s) • generator ((targetCover (k + 1) n).proj.comp σ)) =
        push ℤ (targetCover (k + 1) n).proj (N + 1) W - push ℤ (targetCover (k + 1) n).proj (N + 1) z := by
      rw [neg_sub,smul_sub]
      abel
    rwa [c] at m
  have zc : boundary ℤ N (push ℤ (targetCover (k + 1) n).proj (N + 1) z) ∈ supportedIn ℤ A N := by
    rw [← push_boundary]
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hz.isTwistedCycle
    have htw : push ℤ (targetCover (k + 1) n).proj N b = 0 := by
      have le : twistRelations (E := (targetCover (k + 1) n).space) (1 : FreeAbelian n →* ℤˣ) N ≤
          LinearMap.ker (push ℤ (targetCover (k + 1) n).proj N) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨⟨g, d⟩, rfl⟩
        have e : (targetCover (k + 1) n).proj.comp (translate (FreeAbelian n) g) = (targetCover (k + 1) n).proj :=
          ContinuousMap.ext fun y => (targetCover (k + 1) n).proj_smul g y
        change push ℤ (targetCover (k + 1) n).proj N (_ - ((1 : FreeAbelian n →* ℤˣ) g : ℤ) • d) = 0
        rw [MonoidHom.one_apply,Units.val_one,one_smul,map_sub,push_comp,e,sub_self]
      exact le hb
    rw [← hab,map_add,htw,add_zero]
    exact push_supportedIn ℤ (targetCover (k + 1) n).proj (mapsTo_preimage _ _) _ ha
  have rel : c' - push ℤ (targetCover (k + 1) n).proj (N + 1) z ∈
      LinearMap.range (boundary ℤ (N + 1)) ⊔ supportedIn ℤ A (N + 1) := by
    obtain ⟨μ, hμ⟩ := exists_sub_zsmul_mem hcol hz₀ (c' - push ℤ (targetCover (k + 1) n).proj (N + 1) z) (by
      rw [map_sub]
      exact sub_mem cyc zc)
    have m := sub_mem total (suppB hμ)
    rw [sub_sub_cancel] at m
    have μ0 := zsmul_eq_zero_of_isLocalGenerator (hz₀.isLocalGenerator p₀ p₀A) m
    rwa [μ0,zero_smul,sub_zero] at hμ
  have lifted : W - z ∈ LinearMap.range (boundary ℤ (N + 1)) ⊔
      supportedIn ℤ ((targetCover (k + 1) n).proj ⁻¹' A) (N + 1) ⊔
        twistRelations (E := (targetCover (k + 1) n).space) (1 : FreeAbelian n →* ℤˣ) (N + 1) := by
    obtain ⟨_, ⟨a, rfl⟩, r, hr, he⟩ := Submodule.mem_sup.1 rel
    set a' := simplexLift (targetCover (k + 1) n) (N + 1 + 1) a with ha'
    set r' := simplexLift (targetCover (k + 1) n) (N + 1) r with hr'
    have tw := mem_twistRelations_of_push_eq_zero (targetCover (k + 1) n) (N + 1)
      (W - z - (boundary ℤ (N + 1) a' + r')) (by
        rw [map_sub,map_sub,map_add,push_boundary,ha',hr',push_simplexLift,push_simplexLift,he,
          sub_self])
    have d : W - z = boundary ℤ (N + 1) a' + r' + (W - z - (boundary ℤ (N + 1) a' + r')) :=
      (add_sub_cancel _ _).symm
    rw [d]
    exact add_mem (Submodule.mem_sup_left (Submodule.add_mem_sup (LinearMap.mem_range_self _ _)
      (simplexLift_supported (targetCover (k + 1) n) (N + 1) hr))) (Submodule.mem_sup_right tw)
  have back : ∀ c : Chains ℤ (targetCover (k + 1) n).space (N + 1),
      push ℤ L (N + 1) (push ℤ L' (N + 1) c) = c := fun c => by
    have e : L.comp L' = ContinuousMap.id _ :=
      ContinuousMap.ext (coverShift (k + 1) hl).apply_symm_apply
    rw [push_comp,e,push_id]
  have goal : cosetSum (l := l) (N + 1) z - push ℤ L (N + 1) z =
      push ℤ L (N + 1) (W - z) := by
    rw [map_sub,hW,back]
  rw [goal]
  have mapsL : MapsTo L ((targetCover (k + 1) n).proj ⁻¹' A) ((targetCover (k + 1) n).proj ⁻¹' A) := fun y hy => by
    change (targetCover (k + 1) n).proj (coverShift (k + 1) hl y) ∈ A
    rw [proj_coverShift]
    exact hy
  have trel : ∀ c ∈ twistRelations (E := (targetCover (k + 1) n).space) (1 : FreeAbelian n →* ℤˣ) (N + 1),
      push ℤ L (N + 1) c ∈ latticeRelations (E := (targetCover (k + 1) n).space) l (N + 1) := by
    intro c hc
    have le : twistRelations (E := (targetCover (k + 1) n).space) (1 : FreeAbelian n →* ℤˣ) (N + 1) ≤
        (latticeRelations (E := (targetCover (k + 1) n).space) l (N + 1)).comap (push ℤ L (N + 1)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨g, d⟩, rfl⟩
      refine Submodule.subset_span ⟨(g, push ℤ L (N + 1) d), ?_⟩
      have e : L.comp (translate (FreeAbelian n) g) =
          (translate (FreeAbelian n) (latticeScale l g)).comp L :=
        ContinuousMap.ext fun y => coverShift_smul hl g y
      change _ - _ = push ℤ L (N + 1) (_ - ((1 : FreeAbelian n →* ℤˣ) g : ℤ) • d)
      rw [MonoidHom.one_apply,Units.val_one,one_smul,map_sub,push_comp,push_comp,e]
    exact le hc
  obtain ⟨b, hb, t, ht, hbt⟩ := Submodule.mem_sup.1 lifted
  obtain ⟨_, ⟨a, rfl⟩, r, hr, he⟩ := Submodule.mem_sup.1 hb
  rw [← hbt,← he,map_add,map_add,push_boundary]
  exact Submodule.add_mem_sup (Submodule.add_mem_sup (LinearMap.mem_range_self _ _)
    (push_supportedIn ℤ L mapsL _ hr)) (trel t ht)

end Novikov.WallSurgery.Tori
