module

public import Novikov.WallSurgery.Tori.Signature.PinchFilling
public import Novikov.WallSurgery.Tori.Signature.TorusBordism

@[expose] public section

noncomputable section

open CategoryTheory Set Function Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped unitInterval Manifold ContDiff

namespace Novikov.CollarPinch

open Novikov.WallSurgery.Tori (Torus)

variable {A : Type} [TopologicalSpace A] [CompactSpace A]

namespace Sheet

variable (T : Sheet A) {f f' : C(I × I, I)} {hf : ∀ t, f (t, 1) = 1} {hf' : ∀ t, f' (t, 1) = 1}

theorem reparam_congr {t t' : I} (e : ∀ s, f (t, s) = f' (t', s)) (x : T.N) :
    T.reparam f hf (t, x) = T.reparam f' hf' (t', x) := by
  by_cases h : x ∈ T.collar '' {z | z.2 < 1}
  · obtain ⟨⟨a, s⟩, -, rfl⟩ := h
    rw [reparam_collar, reparam_collar, e]
  · rw [T.reparam_of_notMem f hf t h, T.reparam_of_notMem f' hf' t' h]

theorem reparam_reparam {t t' : I} (e : ∀ s, f (t, f' (t', s)) = s) (x : T.N) :
    T.reparam f hf (t, T.reparam f' hf' (t', x)) = x := by
  by_cases h : x ∈ T.collar '' {z | z.2 < 1}
  · obtain ⟨⟨a, s⟩, -, rfl⟩ := h
    rw [reparam_collar, reparam_collar, e]
  · rw [T.reparam_of_notMem f' hf' t' h, T.reparam_of_notMem f hf t h]

theorem reparam_id {t : I} (e : ∀ s, f (t, s) = s) (x : T.N) : T.reparam f hf (t, x) = x := by
  by_cases h : x ∈ T.collar '' {z | z.2 < 1}
  · obtain ⟨⟨a, s⟩, -, rfl⟩ := h
    rw [reparam_collar, e]
  · exact T.reparam_of_notMem f hf t h

end Sheet

def shrinkG : C(I × I, I) :=
  ⟨fun p => ⟨(1 - (p.1 : ℝ)) * (1 / 2 + (p.2 : ℝ) / 2) + p.1 * p.2, by
    have h1 := p.1.2.1
    have h2 := p.1.2.2
    have h3 := p.2.2.1
    have h4 := p.2.2.2
    constructor
    · exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg h1 h3)
    · nlinarith⟩, by
    have h1 : Continuous fun p : I × I => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun p : I × I => (p.2 : ℝ) := continuous_subtype_val.comp continuous_snd
    exact Continuous.subtype_mk (((continuous_const.sub h1).mul
      (continuous_const.add (h2.div_const _))).add (h1.mul h2)) _⟩

def squeezeG : C(I × I, I) :=
  ⟨fun p => ⟨(1 - (p.1 : ℝ)) * (p.2 : ℝ) + (p.1 : ℝ) * max 0 (2 * (p.2 : ℝ) - 1), by
    have h1 := p.1.2.1
    have h2 := p.1.2.2
    have h3 := p.2.2.1
    have h4 := p.2.2.2
    have h5 : max 0 (2 * (p.2 : ℝ) - 1) ≤ p.2 := max_le h3 (by linarith)
    constructor
    · exact add_nonneg (mul_nonneg (by linarith) h3) (mul_nonneg h1 (le_max_left _ _))
    · nlinarith [mul_le_mul_of_nonneg_left h5 h1]⟩, by
    have h1 : Continuous fun p : I × I => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun p : I × I => (p.2 : ℝ) := continuous_subtype_val.comp continuous_snd
    exact Continuous.subtype_mk (((continuous_const.sub h1).mul h2).add
      (h1.mul (continuous_const.max ((continuous_const.mul h2).sub continuous_const)))) _⟩

theorem shrinkG_one (t : I) : shrinkG (t, 1) = 1 := Subtype.ext (by
  change (1 - (t : ℝ)) * (1 / 2 + 1 / 2) + t * 1 = 1
  ring)

theorem squeezeG_one (t : I) : squeezeG (t, 1) = 1 := Subtype.ext (by
  change (1 - (t : ℝ)) * 1 + t * max 0 (2 * 1 - 1) = 1
  rw [max_eq_right (by norm_num)]
  ring)

theorem shrinkG_start (s : I) : shrinkG (0, s) = seamG (0, s) := Subtype.ext (by
  rw [seamG_start]
  change (1 - (0 : ℝ)) * (1 / 2 + (s : ℝ) / 2) + 0 * s = 1 / 2 + (s : ℝ) / 2
  ring)

theorem shrinkG_end (s : I) : shrinkG (1, s) = s := Subtype.ext (by
  change (1 - (1 : ℝ)) * (1 / 2 + (s : ℝ) / 2) + 1 * s = s
  ring)

theorem squeezeG_start (s : I) : squeezeG (0, s) = s := Subtype.ext (by
  change (1 - (0 : ℝ)) * s + 0 * max 0 (2 * (s : ℝ) - 1) = s
  ring)

theorem squeezeG_low (s : I) (hs : (s : ℝ) ≤ 1 / 2) : squeezeG (1, s) = 0 := Subtype.ext (by
  change (1 - (1 : ℝ)) * s + 1 * max 0 (2 * (s : ℝ) - 1) = 0
  rw [max_eq_left (by linarith)]
  ring)

theorem squeezeG_zero (t : I) : squeezeG (t, 0) = 0 := Subtype.ext (by
  change (1 - (t : ℝ)) * 0 + t * max 0 (2 * 0 - 1) = 0
  rw [max_eq_left (by norm_num)]
  ring)

theorem squeezeG_seam (s : I) : squeezeG (1, seamG (0, s)) = s := Subtype.ext (by
  change (1 - (1 : ℝ)) * (seamG (0, s) : ℝ) + 1 * max 0 (2 * (seamG (0, s) : ℝ) - 1) = s
  rw [seamG_start, max_eq_right (by linarith [s.2.1])]
  ring)

def timeGlue (T : Sheet A) : C(I × T.N, I × T.M) := (ContinuousMap.id I).prodMap T.glue

omit [CompactSpace A] in
theorem isQuotientMap_timeGlue (T : Sheet A) : IsQuotientMap (timeGlue T) :=
  (timeGlue T).continuous.isClosedMap.isQuotientMap (timeGlue T).continuous
    (surjective_id.prodMap T.surjective_glue)

theorem factors_sheetSqueeze (T : Sheet A) :
    FactorsThrough (T.glue.comp (T.reparam squeezeG squeezeG_one)) (timeGlue T) := by
  rintro ⟨t, p⟩ ⟨t', q⟩ e
  obtain ⟨rfl, e⟩ := Prod.ext_iff.mp e
  rcases T.of_glue_eq p q e with rfl | ⟨⟨a, rfl⟩, b, rfl⟩
  · rfl
  · change T.glue (T.reparam squeezeG squeezeG_one (t, T.collar (a, 0))) =
      T.glue (T.reparam squeezeG squeezeG_one (t, T.collar (b, 0)))
    rw [T.reparam_collar, T.reparam_collar, squeezeG_zero]
    exact e

def sheetSqueeze (T : Sheet A) : C(I × T.M, T.M) :=
  (isQuotientMap_timeGlue T).lift (T.glue.comp (T.reparam squeezeG squeezeG_one))
    (factors_sheetSqueeze T)

theorem sheetSqueeze_glue (T : Sheet A) (t : I) (p : T.N) :
    sheetSqueeze T (t, T.glue p) = T.glue (T.reparam squeezeG squeezeG_one (t, p)) :=
  DFunLike.congr_fun ((isQuotientMap_timeGlue T).lift_comp
    (T.glue.comp (T.reparam squeezeG squeezeG_one)) (factors_sheetSqueeze T)) (t, p)

variable {S S' : Sheet A} (h : Matched S S') (Q : Seam S S')

def shrinkRaw : C((I × S.N) ⊕ (I × S'.N), Space h) :=
  ⟨Sum.elim
    (fun z => in0 h (S.glue (S.reparam shrinkG shrinkG_one z), 1))
    (fun z => in1 h (S'.glue (S'.reparam shrinkG shrinkG_one z), 1)),
    ((in0 h).continuous.comp ((S.glue.continuous.comp
      (S.reparam shrinkG shrinkG_one).continuous).prodMk continuous_const)).sumElim
    ((in1 h).continuous.comp ((S'.glue.continuous.comp
      (S'.reparam shrinkG shrinkG_one).continuous).prodMk continuous_const))⟩

theorem factors_shrink : FactorsThrough (shrinkRaw h) (seamCover Q) := by
  have cross (t t' : I) (p : S.N) (q : S'.N) (e : (t, Q.i p) = (t', Q.i' q)) :
      in0 h (S.glue (S.reparam shrinkG shrinkG_one (t, p)), 1) =
        in1 h (S'.glue (S'.reparam shrinkG shrinkG_one (t', q)), 1) := by
    obtain ⟨rfl, e⟩ := Prod.ext_iff.mp e
    obtain ⟨a, rfl, rfl⟩ := (Q.eq_iff p q).mp e
    refine (in0_eq_in1 h _ _).mpr ⟨(a, shrinkG (t, 0)), ?_,
      Prod.ext (congrArg S.glue (S.reparam_collar _ _ t a 0)) rfl,
      Prod.ext (congrArg S'.glue (S'.reparam_collar _ _ t a 0)) rfl⟩
    change (1 - (t : ℝ)) * (1 / 2 + 0 / 2) + t * 0 ≤ 1 / 2
    linarith [t.2.1]
  rintro (⟨t, p⟩ | ⟨t, p⟩) (⟨t', q⟩ | ⟨t', q⟩) e
  · obtain ⟨rfl, e⟩ := Prod.ext_iff.mp (show (t, Q.i p) = (t', Q.i q) from e)
    rw [Q.injective_i e]
  · exact cross t t' p q e
  · exact (cross t' t q p e.symm).symm
  · obtain ⟨rfl, e⟩ := Prod.ext_iff.mp (show (t, Q.i' p) = (t', Q.i' q) from e)
    rw [Q.injective_i' e]

def shrink : C(I × Q.P, Space h) :=
  (isQuotientMap_seamCover Q).lift _ (factors_shrink h Q)

theorem shrink_i (t : I) (p : S.N) :
    shrink h Q (t, Q.i p) = in0 h (S.glue (S.reparam shrinkG shrinkG_one (t, p)), 1) :=
  DFunLike.congr_fun ((isQuotientMap_seamCover Q).lift_comp _ (factors_shrink h Q))
    (Sum.inl (t, p))

theorem shrink_i' (t : I) (p : S'.N) :
    shrink h Q (t, Q.i' p) = in1 h (S'.glue (S'.reparam shrinkG shrinkG_one (t, p)), 1) :=
  DFunLike.congr_fun ((isQuotientMap_seamCover Q).lift_comp _ (factors_shrink h Q))
    (Sum.inr (t, p))

theorem shrink_start (z : Q.P) : shrink h Q (0, z) = seamCollar h Q (0, z) := by
  have key (T : Sheet A) (p : T.N) :
      (T.glue (T.reparam shrinkG shrinkG_one (0, p)), (1 : I)) = halfSeam T (0, p) := by
    refine Prod.ext (congrArg T.glue (T.reparam_congr shrinkG_start p)) ?_
    exact (seamU_start _).symm
  rcases Q.cover z with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · rw [shrink_i, seamCollar_i, key]
  · rw [shrink_i', seamCollar_i', key]

theorem sum_chain_mem {m : ℕ} [ChartedSpace (Fin (m + 1) → ℝ) S.M] {P M M' : Type}
    [TopologicalSpace P] [TopologicalSpace M] [TopologicalSpace M'] (eP : C(P, Q.P))
    (eM : C(M, S.M)) (eM' : C(M', S'.M)) (wP : Chains ℤ P (m + 1)) (w : Chains ℤ M (m + 1))
    (w' : Chains ℤ M' (m + 1)) (hwP : boundary ℤ m wP = 0) (hw : boundary ℤ m w = 0)
    (hw' : boundary ℤ m w' = 0) (z : Chains ℤ S.N (m + 1)) (z' : Chains ℤ S'.N (m + 1))
    (hz : push ℤ eM (m + 1) w - push ℤ S.glue (m + 1) z ∈
      LinearMap.range (boundary ℤ (m + 1)) ⊔
        supportedIn ℤ (range fun a => S.lam (a, 0)) (m + 1))
    (hz' : push ℤ eM' (m + 1) w' - push ℤ S'.glue (m + 1) z' ∈
      LinearMap.range (boundary ℤ (m + 1)) ⊔
        supportedIn ℤ (range fun a => S'.lam (a, 0)) (m + 1))
    (hzP : push ℤ eP (m + 1) wP - (push ℤ Q.i (m + 1) z + push ℤ Q.i' (m + 1) z') ∈
      LinearMap.range (boundary ℤ (m + 1)) ⊔
        supportedIn ℤ (range fun a => Q.i (S.collar (a, 0))) (m + 1)) :
    push ℤ (((seamCollar h Q).comp ⟨fun x => (0, x), continuous_const.prodMk continuous_id⟩).comp
        eP) (m + 1) wP -
      push ℤ (((in0 h).comp ⟨fun x => (x, 0), continuous_id.prodMk continuous_const⟩).comp eM)
        (m + 1) w -
      push ℤ (((in1 h).comp ⟨fun x => (x, 0), continuous_id.prodMk continuous_const⟩).comp eM')
        (m + 1) w' ∈ LinearMap.range (boundary ℤ (m + 1)) := by
  let j : C(Q.P, Space h) :=
    (shrink h Q).comp ⟨fun x => (1, x), continuous_const.prodMk continuous_id⟩
  let m0 : C(S.M, Space h) :=
    (in0 h).comp ⟨fun x => (x, 1), continuous_id.prodMk continuous_const⟩
  let m1 : C(S'.M, Space h) :=
    (in1 h).comp ⟨fun x => (x, 1), continuous_id.prodMk continuous_const⟩
  have hji : j.comp Q.i = m0.comp S.glue := ContinuousMap.ext fun p => by
    change shrink h Q (1, Q.i p) = in0 h (S.glue p, 1)
    rw [shrink_i, S.reparam_id shrinkG_end]
  have hji' : j.comp Q.i' = m1.comp S'.glue := ContinuousMap.ext fun p => by
    change shrink h Q (1, Q.i' p) = in1 h (S'.glue p, 1)
    rw [shrink_i', S'.reparam_id shrinkG_end]
  have hm (a : A) : m1 (S'.lam (a, 0)) = m0 (S.lam (a, 0)) :=
    ((in0_eq_in1 h _ _).mpr ⟨(a, 0), by
      change (0 : ℝ) ≤ 1 / 2
      norm_num, rfl, rfl⟩).symm
  have hcyc {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (g : C(X, Y))
      (u : Chains ℤ X (m + 1)) (hu : boundary ℤ m u = 0) :
      boundary ℤ m (push ℤ g (m + 1) u) = 0 := by
    rw [← push_boundary, hu, map_zero]
  obtain ⟨_, ⟨a₁, rfl⟩, e₁, he₁, h₁⟩ := Submodule.mem_sup.mp hz
  obtain ⟨_, ⟨a₂, rfl⟩, e₂, he₂, h₂⟩ := Submodule.mem_sup.mp hz'
  obtain ⟨_, ⟨a₀, rfl⟩, e₀, he₀, h₀⟩ := Submodule.mem_sup.mp hzP
  have r₁ : push ℤ eM (m + 1) w = push ℤ S.glue (m + 1) z + (boundary ℤ (m + 1) a₁ + e₁) := by
    rw [h₁, add_sub_cancel]
  have r₂ : push ℤ eM' (m + 1) w' =
      push ℤ S'.glue (m + 1) z' + (boundary ℤ (m + 1) a₂ + e₂) := by
    rw [h₂, add_sub_cancel]
  have r₀ : push ℤ eP (m + 1) wP = (push ℤ Q.i (m + 1) z + push ℤ Q.i' (m + 1) z') +
      (boundary ℤ (m + 1) a₀ + e₀) := by
    rw [h₀, add_sub_cancel]
  let η : Chains ℤ (Space h) (m + 1) :=
    push ℤ j (m + 1) e₀ - push ℤ m0 (m + 1) e₁ - push ℤ m1 (m + 1) e₂
  let δ := push ℤ j (m + 1) (push ℤ eP (m + 1) wP) - push ℤ m0 (m + 1) (push ℤ eM (m + 1) w) -
    push ℤ m1 (m + 1) (push ℤ eM' (m + 1) w')
  have hδ : δ = boundary ℤ (m + 1)
      (push ℤ j (m + 2) a₀ - push ℤ m0 (m + 2) a₁ - push ℤ m1 (m + 2) a₂) + η := by
    have c1 : push ℤ j (m + 1) (push ℤ Q.i (m + 1) z) =
        push ℤ m0 (m + 1) (push ℤ S.glue (m + 1) z) := by
      rw [push_comp, push_comp, hji]
    have c2 : push ℤ j (m + 1) (push ℤ Q.i' (m + 1) z') =
        push ℤ m1 (m + 1) (push ℤ S'.glue (m + 1) z') := by
      rw [push_comp, push_comp, hji']
    simp only [δ, η, r₀, r₁, r₂, map_add, map_sub, c1, c2, push_boundary]
    abel
  have hηc : boundary ℤ m η = 0 := by
    have h0 : boundary ℤ m δ = 0 := by
      simp only [δ, map_sub, hcyc _ _ (hcyc _ _ hwP), hcyc _ _ (hcyc _ _ hw),
        hcyc _ _ (hcyc _ _ hw'), sub_self]
    have h1 := (singularComplex ℤ (Space h)).d_sq m
      (push ℤ j (m + 2) a₀ - push ℤ m0 (m + 2) a₁ - push ℤ m1 (m + 2) a₂)
    change boundary ℤ m (boundary ℤ (m + 1) _) = 0 at h1
    rwa [hδ, map_add, h1, zero_add] at h0
  have hm0 : IsInducing m0 := by
    have : Injective m0 := fun a b e => (Prod.ext_iff.mp (in0_injective h e)).1
    exact (m0.continuous.isClosedEmbedding this).isInducing
  let B : Set S.M := range fun a => S.lam (a, 0)
  have hηs : η ∈ supportedIn ℤ (m0 '' B) (m + 1) := by
    refine Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_
    · refine push_supportedIn ℤ j (fun x hx => ?_) (m + 1) he₀
      obtain ⟨a, rfl⟩ := hx
      refine ⟨S.lam (a, 0), ⟨a, rfl⟩, ?_⟩
      exact (DFunLike.congr_fun hji (S.collar (a, 0))).symm
    · exact push_supportedIn ℤ m0 (mapsTo_image _ _) (m + 1) he₁
    · refine push_supportedIn ℤ m1 (fun x hx => ?_) (m + 1) he₂
      obtain ⟨a, rfl⟩ := hx
      exact ⟨S.lam (a, 0), ⟨a, rfl⟩, (hm a).symm⟩
  rw [← map_supportedIn ℤ m0 hm0] at hηs
  obtain ⟨η₀, hη₀, e₀'⟩ := hηs
  have hη₀c : boundary ℤ m η₀ = 0 := by
    have hinj : Injective m0 := fun a b e => (Prod.ext_iff.mp (in0_injective h e)).1
    apply injective_push ℤ m0 hinj m
    rw [map_zero, push_boundary, e₀', hηc]
  have hdense : Dense Bᶜ := S.dense_compl_range_lam
  obtain ⟨ξ, hξ⟩ := mem_range_boundary_of_mem_sup B hdense η₀ hη₀c (Submodule.mem_sup_right hη₀)
  have hηb : η ∈ LinearMap.range (boundary ℤ (m + 1) : Chains ℤ (Space h) (m + 2) →ₗ[ℤ] _) :=
    ⟨push ℤ m0 (m + 2) ξ, by rw [← push_boundary, hξ, e₀']⟩
  have hδb : δ ∈ LinearMap.range (boundary ℤ (m + 1)) := by
    rw [hδ]
    exact Submodule.add_mem _ (LinearMap.mem_range_self _ _) hηb
  have homot {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f g : C(X, Y))
      (hfg : f.Homotopic g) (u : Chains ℤ X (m + 1)) (hu : boundary ℤ m u = 0) :
      push ℤ f (m + 1) u - push ℤ g (m + 1) u ∈ LinearMap.range (boundary ℤ (m + 1)) :=
    push_sub_push_mem_range hfg (m + 1) u
      (((singularComplex ℤ X).mem_cycles_succ m u).mpr hu)
  have s₀ := homot
    ((seamCollar h Q).comp ⟨fun x => (0, x), continuous_const.prodMk continuous_id⟩) j
    ⟨{ toContinuousMap := shrink h Q
       map_zero_left := fun x => shrink_start h Q x
       map_one_left := fun _ => rfl }⟩ (push ℤ eP (m + 1) wP) (hcyc _ _ hwP)
  have s₁ := homot
    ((in0 h).comp ⟨fun x => (x, 0), continuous_id.prodMk continuous_const⟩) m0
    ⟨{ toContinuousMap := (in0 h).comp ⟨fun p => (p.2, p.1), continuous_snd.prodMk continuous_fst⟩
       map_zero_left := fun _ => rfl
       map_one_left := fun _ => rfl }⟩ (push ℤ eM (m + 1) w) (hcyc _ _ hw)
  have s₂ := homot
    ((in1 h).comp ⟨fun x => (x, 0), continuous_id.prodMk continuous_const⟩) m1
    ⟨{ toContinuousMap := (in1 h).comp ⟨fun p => (p.2, p.1), continuous_snd.prodMk continuous_fst⟩
       map_zero_left := fun _ => rfl
       map_one_left := fun _ => rfl }⟩ (push ℤ eM' (m + 1) w') (hcyc _ _ hw')
  have total := Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ s₀ hδb) s₁) s₂
  have split {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (g : C(Y, Space h))
      (f : C(X, Y)) (u : Chains ℤ X (m + 1)) :
      push ℤ (g.comp f) (m + 1) u = push ℤ g (m + 1) (push ℤ f (m + 1) u) := by
    rw [push_comp]
  rw [split _ eP wP, split _ eM w, split _ eM' w']
  convert total using 1
  simp only [δ]
  abel

include h in
theorem torus_sum_eq {m n : ℕ} (P M M' : ClosedOrientedManifold.{0} (m + 1))
    [ChartedSpace (Fin (m + 1) → ℝ) S.M] [ChartedSpace (Fin (m + 1) → ℝ) S'.M]
    [SecondCountableTopology S.M] [SecondCountableTopology S'.M] (eP : P.space ≃ₜ Q.P)
    (eM : M.space ≃ₜ S.M) (eM' : M'.space ≃ₜ S'.M)
    (wP : Chains ℤ P.space (m + 1)) (w : Chains ℤ M.space (m + 1))
    (w' : Chains ℤ M'.space (m + 1)) (hwP : boundary ℤ m wP = 0) (hw : boundary ℤ m w = 0)
    (hw' : boundary ℤ m w' = 0)
    (fP : integralAbsoluteHomologyEquiv P.space (m + 1) P.fundamentalClass =
      (singularComplex ℤ P.space).cycleClass wP
        (((singularComplex ℤ P.space).mem_cycles_succ m wP).mpr hwP))
    (fM : integralAbsoluteHomologyEquiv M.space (m + 1) M.fundamentalClass =
      (singularComplex ℤ M.space).cycleClass w
        (((singularComplex ℤ M.space).mem_cycles_succ m w).mpr hw))
    (fM' : integralAbsoluteHomologyEquiv M'.space (m + 1) M'.fundamentalClass =
      (singularComplex ℤ M'.space).cycleClass w'
        (((singularComplex ℤ M'.space).mem_cycles_succ m w').mpr hw'))
    (z : Chains ℤ S.N (m + 1)) (z' : Chains ℤ S'.N (m + 1))
    (hz : push ℤ (eM : C(M.space, S.M)) (m + 1) w - push ℤ S.glue (m + 1) z ∈
      LinearMap.range (boundary ℤ (m + 1)) ⊔
        supportedIn ℤ (range fun a => S.lam (a, 0)) (m + 1))
    (hz' : push ℤ (eM' : C(M'.space, S'.M)) (m + 1) w' - push ℤ S'.glue (m + 1) z' ∈
      LinearMap.range (boundary ℤ (m + 1)) ⊔
        supportedIn ℤ (range fun a => S'.lam (a, 0)) (m + 1))
    (hzP : push ℤ (eP : C(P.space, Q.P)) (m + 1) wP -
        (push ℤ Q.i (m + 1) z + push ℤ Q.i' (m + 1) z') ∈
      LinearMap.range (boundary ℤ (m + 1)) ⊔
        supportedIn ℤ (range fun a => Q.i (S.collar (a, 0))) (m + 1))
    (tP : C(Q.P, Torus n)) (tM : C(S.M, Torus n)) (tM' : C(S'.M, Torus n))
    (ht : ∀ a, tM (S.lam (a, 0)) = tM' (S'.lam (a, 0)))
    (hti : ∀ p, tP (Q.i p) = tM (S.glue p)) (hti' : ∀ p, tP (Q.i' p) = tM' (S'.glue p))
    (hP : PontryaginDef.IsSmoothAtlas P) (hM : PontryaginDef.IsSmoothAtlas M)
    (hM' : PontryaginDef.IsSmoothAtlas M') [Nonempty P.space] [Nonempty M.space]
    [Nonempty M'.space] (p j : ℕ) (hj : 0 < j) (hp : p + 4 * j = m + 1)
    (x : rationalCohomology (TopCat.of (Torus n)) p)
    (LP : rationalCohomology P.space (4 * j)) (LM : rationalCohomology M.space (4 * j))
    (LM' : rationalCohomology M'.space (4 * j))
    (hLP : PontryaginDef.IsSmoothHirzebruchLClass P j LP)
    (hLM : PontryaginDef.IsSmoothHirzebruchLClass M j LM)
    (hLM' : PontryaginDef.IsSmoothHirzebruchLClass M' j LM') :
    rationalCupProduct P.space p (4 * j) (m + 1) hp (rationalCohomologyMap
        (TopCat.ofHom (tP.comp (eP : C(P.space, Q.P)))) p x) LP P.rationalFundamentalClass =
      rationalCupProduct M.space p (4 * j) (m + 1) hp (rationalCohomologyMap
          (TopCat.ofHom (tM.comp (eM : C(M.space, S.M)))) p x) LM M.rationalFundamentalClass +
        rationalCupProduct M'.space p (4 * j) (m + 1) hp (rationalCohomologyMap
          (TopCat.ofHom (tM'.comp (eM' : C(M'.space, S'.M)))) p x) LM'
            M'.rationalFundamentalClass := by
  let F : Fin 3 → ClosedOrientedManifold.{0} (m + 1) := fun i =>
    match i with
    | 0 => P
    | 1 => M
    | 2 => M'
  let β : ∀ i, C((F i).space, Space h) := fun i =>
    match i with
    | 0 => ((seamCollar h Q).comp ⟨fun x => (0, x), continuous_const.prodMk continuous_id⟩).comp
        (eP : C(P.space, Q.P))
    | 1 => ((in0 h).comp ⟨fun x => (x, 0), continuous_id.prodMk continuous_const⟩).comp
        (eM : C(M.space, S.M))
    | 2 => ((in1 h).comp ⟨fun x => (x, 0), continuous_id.prodMk continuous_const⟩).comp
        (eM' : C(M'.space, S'.M))
  let ε : Fin 3 → ℤ := fun i =>
    match i with
    | 0 => 1
    | 1 => -1
    | 2 => -1
  have hε : ∀ i, IsUnit (ε i) := fun i =>
    match i with
    | 0 => isUnit_one
    | 1 => isUnit_one.neg
    | 2 => isUnit_one.neg
  let cyc : ∀ i, Chains ℤ (F i).space (m + 1) := fun i =>
    match i with
    | 0 => wP
    | 1 => w
    | 2 => w'
  have hcyc : ∀ i, boundary ℤ m (cyc i) = 0 := fun i =>
    match i with
    | 0 => hwP
    | 1 => hw
    | 2 => hw'
  have hfund : ∀ i, integralAbsoluteHomologyEquiv (F i).space (m + 1) (F i).fundamentalClass =
      (singularComplex ℤ (F i).space).cycleClass (cyc i)
        (((singularComplex ℤ (F i).space).mem_cycles_succ m (cyc i)).mpr (hcyc i)) := fun i =>
    match i with
    | 0 => fP
    | 1 => fM
    | 2 => fM'
  let f : ∀ i, (F i).space ⟶ TopCat.of (Torus n) := fun i =>
    match i with
    | 0 => TopCat.ofHom (tP.comp (eP : C(P.space, Q.P)))
    | 1 => TopCat.ofHom (tM.comp (eM : C(M.space, S.M)))
    | 2 => TopCat.ofHom (tM'.comp (eM' : C(M'.space, S'.M)))
  let L : ∀ i, rationalCohomology (F i).space (4 * j) := fun i =>
    match i with
    | 0 => LP
    | 1 => LM
    | 2 => LM'
  have hL : ∀ i, PontryaginDef.IsSmoothHirzebruchLClass (F i) j (L i) := fun i =>
    match i with
    | 0 => hLP
    | 1 => hLM
    | 2 => hLM'
  have hsm : ∀ i, PontryaginDef.IsSmoothAtlas (F i) := fun i =>
    match i with
    | 0 => hP
    | 1 => hM
    | 2 => hM'
  have hne : ∀ i, Nonempty (F i).space := fun i =>
    match i with
    | 0 => inferInstanceAs (Nonempty P.space)
    | 1 => inferInstanceAs (Nonempty M.space)
    | 2 => inferInstanceAs (Nonempty M'.space)
  have l0 (z : P.space) : lev h (β 0 z) = 0 := by
    change lev h (seamCollar h Q (0, eP z)) = 0
    rw [lev_seamCollar]
    change (0 : ℝ) / 4 = 0
    rw [zero_div]
  have l1 (z : M.space) : lev h (β 1 z) = 1 := by
    change max (1 - (0 : ℝ)) (1 / 2 - (S.level (eM z) : ℝ)) = 1
    rw [sub_zero]
    exact max_eq_left (by linarith [(S.level (eM z)).2.1])
  have l2 (z : M'.space) : lev h (β 2 z) = 1 := by
    change max (1 - (0 : ℝ)) (1 / 2 - (S'.level (eM' z) : ℝ)) = 1
    rw [sub_zero]
    exact max_eq_left (by linarith [(S'.level (eM' z)).2.1])
  have n01 (a : P.space) (b : M.space) : β 0 a ≠ β 1 b := fun e => by
    have := congrArg (lev h) e
    rw [l0, l1] at this
    exact zero_ne_one this
  have n02 (a : P.space) (b : M'.space) : β 0 a ≠ β 2 b := fun e => by
    have := congrArg (lev h) e
    rw [l0, l2] at this
    exact zero_ne_one this
  have n12 (a : M.space) (b : M'.space) : β 1 a ≠ β 2 b := fun e => by
    obtain ⟨c, -, d, -⟩ := (in0_eq_in1 h (eM a, 0) (eM' b, 0)).mp e
    exact zero_ne_one (Prod.mk.inj d).2
  have i0 : Injective (β 0) := fun a b e =>
    eP.injective (Prod.mk.inj (seamCollar_injective h Q (a₁ := (0, eP a)) (a₂ := (0, eP b)) e)).2
  have i1 : Injective (β 1) := fun a b e =>
    eM.injective (Prod.mk.inj (in0_injective h (a₁ := (eM a, 0)) (a₂ := (eM b, 0)) e)).1
  have i2 : Injective (β 2) := fun a b e =>
    eM'.injective (Prod.mk.inj (in1_injective h (a₁ := (eM' a, 0)) (a₂ := (eM' b, 0)) e)).1
  have hβ : Injective fun x : Σ i, (F i).space => β x.1 x.2 := by
    rintro ⟨i, a⟩ ⟨k, b⟩ e
    match i, k, a, b, e with
    | 0, 0, a, b, e => exact congrArg (Sigma.mk 0) (i0 e)
    | 0, 1, a, b, e => exact (n01 a b e).elim
    | 0, 2, a, b, e => exact (n02 a b e).elim
    | 1, 0, a, b, e => exact (n01 b a e.symm).elim
    | 1, 1, a, b, e => exact congrArg (Sigma.mk 1) (i1 e)
    | 1, 2, a, b, e => exact (n12 a b e).elim
    | 2, 0, a, b, e => exact (n02 b a e.symm).elim
    | 2, 1, a, b, e => exact (n12 b a e.symm).elim
    | 2, 2, a, b, e => exact congrArg (Sigma.mk 2) (i2 e)
  have hβr : range (fun x : Σ i, (F i).space => β x.1 x.2) = rim h := by
    rw [← range_rimMap_zero h Q]
    ext y
    constructor
    · rintro ⟨⟨i, a⟩, rfl⟩
      match i, a with
      | 0, a => exact ⟨Sum.inr (Sum.inl (eP a)), rfl⟩
      | 1, a => exact ⟨Sum.inl (eM a),
          congrArg (fun t => in0 h (eM a, t)) (Subtype.ext (zero_div (4 : ℝ)))⟩
      | 2, a => exact ⟨Sum.inr (Sum.inr (eM' a)),
          congrArg (fun t => in1 h (eM' a, t)) (Subtype.ext (zero_div (4 : ℝ)))⟩
    · rintro ⟨u | u | u, rfl⟩
      · refine ⟨⟨1, eM.symm u⟩, ?_⟩
        change in0 h (eM (eM.symm u), 0) = in0 h (u, quarter 0)
        rw [eM.apply_symm_apply]
        exact congrArg (fun t => in0 h (u, t)) (Subtype.ext (zero_div (4 : ℝ)).symm)
      · refine ⟨⟨0, eP.symm u⟩, ?_⟩
        change seamCollar h Q (0, eP (eP.symm u)) = seamCollar h Q (0, u)
        rw [eP.apply_symm_apply]
      · refine ⟨⟨2, eM'.symm u⟩, ?_⟩
        change in1 h (eM' (eM'.symm u), 0) = in1 h (u, quarter 0)
        rw [eM'.apply_symm_apply]
        exact congrArg (fun t => in1 h (u, t)) (Subtype.ext (zero_div (4 : ℝ)).symm)
  have hsum : ∑ i, ε i • push ℤ (β i) (m + 1) (cyc i) ∈ LinearMap.range (boundary ℤ (m + 1)) := by
    have key := sum_chain_mem h Q (eP : C(P.space, Q.P)) (eM : C(M.space, S.M))
      (eM' : C(M'.space, S'.M)) wP w w' hwP hw hw' z z' hz hz' hzP
    rw [Fin.sum_univ_three]
    change (1 : ℤ) • push ℤ (β 0) (m + 1) wP + (-1 : ℤ) • push ℤ (β 1) (m + 1) w +
      (-1 : ℤ) • push ℤ (β 2) (m + 1) w' ∈ _
    rw [one_smul, neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg]
    exact key
  have : Nonempty (ChartedSpace (Fin (m + 2) → ℝ) ((rim h)ᶜ : Set (Space h))) :=
    nonempty_chartedSpace_of_isOpen _ (isClosed_rim h).isOpen_compl
      fun y hy => exists_chart_rimless h y hy
  obtain ⟨charts⟩ := this
  let K := manifoldCollarOfEmbedding (rim h) (rimMap h Q) (rimMap_injective h Q)
    (range_rimMap_zero h Q) (isOpen_rimMap h Q)
  let tM₀ : C(I × S.M, Torus n) := tM.comp (sheetSqueeze S)
  let tM₁ : C(I × S'.M, Torus n) := tM'.comp (sheetSqueeze S')
  let raw : (S.M × I) ⊕ (S'.M × I) → Torus n :=
    Sum.elim (fun z => tM₀ (z.2, z.1)) fun z => tM₁ (z.2, z.1)
  have hraw : Continuous raw :=
    (tM₀.continuous.comp (continuous_snd.prodMk continuous_fst)).sumElim
      (tM₁.continuous.comp (continuous_snd.prodMk continuous_fst))
  have hlink (u v : (S.M × I) ⊕ (S'.M × I)) (e : Link S S' u v) : raw u = raw v := by
    obtain ⟨⟨a, s⟩, hs, rfl, rfl⟩ := e
    have k (T : Sheet A) : sheetSqueeze T (1, T.lam (a, s)) = T.lam (a, 0) := by
      refine (sheetSqueeze_glue T 1 (T.collar (a, s))).trans (congrArg T.glue ?_)
      rw [T.reparam_collar, squeezeG_low s hs]
    change tM (sheetSqueeze S (1, S.lam (a, s))) = tM' (sheetSqueeze S' (1, S'.lam (a, s)))
    rw [k, k]
    exact ht a
  let T : C(Space h, Torus n) := ⟨Quotient.lift raw fun u v e => by
      rcases e with rfl | e | e
      exacts [rfl, hlink _ _ e, (hlink _ _ e).symm], Continuous.quotient_lift hraw _⟩
  have hT : ∀ i (a : (F i).space), T (β i a) = f i a := fun i a => by
    have k0 (V : Sheet A) (u : V.M) : sheetSqueeze V (0, u) = u := by
      obtain ⟨q, rfl⟩ := V.surjective_glue u
      rw [sheetSqueeze_glue, V.reparam_id squeezeG_start]
    have k1 (V : Sheet A) (q : V.N) :
        sheetSqueeze V (1, V.glue (V.reparam shrinkG shrinkG_one (0, q))) = V.glue q := by
      rw [sheetSqueeze_glue]
      refine congrArg V.glue (V.reparam_reparam (fun s => ?_) q)
      rw [shrinkG_start, squeezeG_seam]
    have k2 (z : Q.P) : T (shrink h Q (0, z)) = tP z := by
      rcases Q.cover z with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · rw [shrink_i, hti]
        exact congrArg tM (k1 S q)
      · rw [shrink_i', hti']
        exact congrArg tM' (k1 S' q)
    match i, a with
    | 0, a =>
      change T (seamCollar h Q (0, eP a)) = tP (eP a)
      rw [← shrink_start]
      exact k2 _
    | 1, a =>
      change tM (sheetSqueeze S (0, eM a)) = tM (eM a)
      rw [k0]
    | 2, a =>
      change tM' (sheetSqueeze S' (0, eM' a)) = tM' (eM' a)
      rw [k0]
  have hfill : Nonempty (TopologicalFilling (Y := TopCat.of (Torus n)) F ε f) := by
    refine nonempty_topologicalFilling_of_halfSpaces (W := Space h) (rim h) K F ε hε β hβ hβr
      cyc hcyc hfund hsum _ (fun y _ => dense_interiorLevels h y) (fun y hy => ?_) T f hT
    obtain ⟨u, hu0, hu1, ⟨v, rfl⟩ | ⟨v, rfl⟩⟩ := hy
    · let := M.charts
      have := M.hausdorff
      obtain ⟨χ, hχ, hχ0⟩ := exists_openEmbedding_centered
        (E := Fin (m + 1) → ℝ) (Z := M.space) (eM.symm v)
      obtain ⟨g, hg, hg0, hgr, hgq⟩ := exists_halfSpace_piece h S (in0 h) (in0_injective h)
        (fun O => isOpen_image_in0 h) (fun _ _ => rfl) ((eM : C(M.space, S.M)).comp χ)
        (eM.isOpenEmbedding.comp hχ) u hu0 hu1
      refine ⟨1, χ, g, hχ, hg, hg0, hgr, hgq.trans ?_⟩
      change in0 h (eM (χ 0), u) = in0 h (v, u)
      rw [hχ0, eM.apply_symm_apply]
    · let := M'.charts
      have := M'.hausdorff
      obtain ⟨χ, hχ, hχ0⟩ := exists_openEmbedding_centered
        (E := Fin (m + 1) → ℝ) (Z := M'.space) (eM'.symm v)
      obtain ⟨g, hg, hg0, hgr, hgq⟩ := exists_halfSpace_piece h S' (in1 h) (in1_injective h)
        (fun O => isOpen_image_in1 h) (fun _ _ => rfl) ((eM' : C(M'.space, S'.M)).comp χ)
        (eM'.isOpenEmbedding.comp hχ) u hu0 hu1
      refine ⟨2, χ, g, hχ, hg, hg0, hgr, hgq.trans ?_⟩
      change in1 h (eM' (χ 0), u) = in1 h (v, u)
      rw [hχ0, eM'.apply_symm_apply]
  obtain ⟨W⟩ := hfill
  have key := Novikov.WallSurgery.Tori.torusFilling_sum_cup_eq_zero W hε hsm hne p j hj hp x L hL
  rw [Fin.sum_univ_three] at key
  change ((1 : ℤ) : ℚ) * rationalCupProduct P.space p (4 * j) (m + 1) hp
        (rationalCohomologyMap (f 0) p x) LP P.rationalFundamentalClass +
      ((-1 : ℤ) : ℚ) * rationalCupProduct M.space p (4 * j) (m + 1) hp
        (rationalCohomologyMap (f 1) p x) LM M.rationalFundamentalClass +
      ((-1 : ℤ) : ℚ) * rationalCupProduct M'.space p (4 * j) (m + 1) hp
        (rationalCohomologyMap (f 2) p x) LM' M'.rationalFundamentalClass = 0 at key
  rw [Int.cast_one, Int.cast_neg, Int.cast_one] at key
  change rationalCupProduct P.space p (4 * j) (m + 1) hp (rationalCohomologyMap (f 0) p x) LP
      P.rationalFundamentalClass =
    rationalCupProduct M.space p (4 * j) (m + 1) hp (rationalCohomologyMap (f 1) p x) LM
        M.rationalFundamentalClass +
      rationalCupProduct M'.space p (4 * j) (m + 1) hp (rationalCohomologyMap (f 2) p x) LM'
        M'.rationalFundamentalClass
  linear_combination key

end Novikov.CollarPinch
