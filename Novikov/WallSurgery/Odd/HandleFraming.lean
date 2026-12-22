module

public import Novikov.WallSurgery.Odd.HandleModel

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Odd

open Novikov.Wall
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover IsPoincarePair sphereSign FramingExtendsIn)
open Novikov.SmoothCobordism (HandleSphere IsSmoothOpenEmbedding)

universe u v

section Glue

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

theorem continuous_glue_three {u v : X → ℝ} (hu : Continuous u) (hv : Continuous v)
    {a b c : X → Z} (ha : Continuous a) (hb : Continuous b)
    (hc : ContinuousOn c {x | 1 ≤ u x ∧ 1 ≤ v x}) (huv : ∀ x, u x ≤ 1 → 1 < v x)
    (hac : ∀ x, u x = 1 → a x = c x) (hbc : ∀ x, v x = 1 → b x = c x) :
    Continuous fun x => if u x ≤ 1 then a x else if v x ≤ 1 then b x else c x := by
  set h : X → Z := fun x => if u x ≤ 1 then a x else if v x ≤ 1 then b x else c x with hh
  have h₁ : ContinuousOn h {x | u x ≤ 1} :=
    ha.continuousOn.congr fun x hx => ite_eq_left hx
  have h₂ : ContinuousOn h {x | v x ≤ 1} := by
    refine hb.continuousOn.congr fun x hx => ?_
    have hux : ¬u x ≤ 1 := fun hux => (huv x hux).not_ge hx
    exact (ite_eq_right hux).trans (ite_eq_left hx)
  have h₃ : ContinuousOn h {x | 1 ≤ u x ∧ 1 ≤ v x} := by
    refine hc.congr fun x hx => ?_
    change (if u x ≤ 1 then a x else if v x ≤ 1 then b x else c x) = c x
    split_ifs with hux hvx
    · exact hac x (le_antisymm hux hx.1)
    · exact hbc x (le_antisymm hvx hx.2)
    · rfl
  have c₁ : IsClosed {x | u x ≤ 1} := isClosed_le hu continuous_const
  have c₂ : IsClosed {x | v x ≤ 1} := isClosed_le hv continuous_const
  have c₃ : IsClosed {x | 1 ≤ u x ∧ 1 ≤ v x} :=
    (isClosed_le continuous_const hu).inter (isClosed_le continuous_const hv)
  have hcover : {x | u x ≤ 1} ∪ {x | v x ≤ 1} ∪ {x | 1 ≤ u x ∧ 1 ≤ v x} = univ := by
    refine eq_univ_of_forall fun x => ?_
    rcases le_or_gt (u x) 1 with h | h
    · exact Or.inl (Or.inl h)
    rcases le_or_gt (v x) 1 with h' | h'
    · exact Or.inl (Or.inr h')
    exact Or.inr ⟨h.le, h'.le⟩
  rw [← continuousOn_univ, ← hcover]
  exact (h₁.union_of_isClosed h₂ c₁ c₂).union_of_isClosed h₃ (c₁.union c₂) c₃

end Glue

section Field

variable (k : ℕ)

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

def handleNormal (y : F₁) : F₁ :=
  max 0 (2 - ‖y - handleCenter k‖) • (y - handleCenter k) +
    max 0 (2 - ‖y + handleCenter k‖) • (y + handleCenter k) +
      max 0 (‖y‖ - 5) • (6 : ℝ)⁻¹ • y

def handleStretch (y : F₁) : ℝ := 1 + 5 * max 0 (‖y‖ - 5)

theorem continuous_handleNormal : Continuous (handleNormal k) := by
  unfold handleNormal
  fun_prop

theorem continuous_handleStretch : Continuous (handleStretch k) := by
  unfold handleStretch
  fun_prop

theorem handleStretch_pos (y : F₁) : 0 < handleStretch k y := by
  unfold handleStretch
  positivity

theorem handle_left_field (a : HandleSphere (k + 1)) :
    handleNormal k (handleCenter k + (a : F₁)) = a ∧
      handleStretch k (handleCenter k + (a : F₁)) = 1 := by
  have ha : ‖(a : F₁)‖ = 1 := mem_sphere_zero_iff_norm.1 a.2
  have hc := norm_handleCenter k
  have h₁ : ‖handleCenter k + (a : F₁)‖ ≤ 4 := (norm_add_le _ _).trans (by rw [hc, ha]; norm_num)
  have h₂ : 2 ≤ ‖handleCenter k + (a : F₁) + handleCenter k‖ := by
    have h := norm_sub_norm_le (handleCenter k + handleCenter k) (-(a : F₁))
    rw [norm_neg, ha, sub_neg_eq_add, ← two_smul ℝ, norm_smul, hc, Real.norm_of_nonneg
      (by norm_num : (0 : ℝ) ≤ 2), two_smul] at h
    rw [add_right_comm]
    linarith
  constructor
  · rw [handleNormal, add_sub_cancel_left, ha, max_eq_right (by norm_num : (0 : ℝ) ≤ 2 - 1),
      max_eq_left (by linarith : 2 - ‖handleCenter k + (a : F₁) + handleCenter k‖ ≤ 0),
      max_eq_left (by linarith : ‖handleCenter k + (a : F₁)‖ - 5 ≤ 0), zero_smul, zero_smul,
      add_zero, add_zero]
    norm_num
  · rw [handleStretch, max_eq_left (by linarith : ‖handleCenter k + (a : F₁)‖ - 5 ≤ 0), mul_zero,
      add_zero]

theorem handle_right_field (a : HandleSphere (k + 1)) :
    handleNormal k (-handleCenter k + (a : F₁)) = a ∧
      handleStretch k (-handleCenter k + (a : F₁)) = 1 := by
  have ha : ‖(a : F₁)‖ = 1 := mem_sphere_zero_iff_norm.1 a.2
  have hc := norm_handleCenter k
  have h₁ : ‖-handleCenter k + (a : F₁)‖ ≤ 4 :=
    (norm_add_le _ _).trans (by rw [norm_neg, hc, ha]; norm_num)
  have h₂ : 2 ≤ ‖-handleCenter k + (a : F₁) - handleCenter k‖ := by
    have h := norm_sub_norm_le (handleCenter k + handleCenter k) (a : F₁)
    rw [ha, ← two_smul ℝ, norm_smul, hc, Real.norm_of_nonneg
      (by norm_num : (0 : ℝ) ≤ 2), two_smul] at h
    have e : -handleCenter k + (a : F₁) - handleCenter k =
        -(handleCenter k + handleCenter k - a) := by abel
    rw [e, norm_neg]
    linarith
  have e : -handleCenter k + (a : F₁) + handleCenter k = a := by abel
  constructor
  · rw [handleNormal, e, ha, max_eq_right (by norm_num : (0 : ℝ) ≤ 2 - 1),
      max_eq_left (by linarith : 2 - ‖-handleCenter k + (a : F₁) - handleCenter k‖ ≤ 0),
      max_eq_left (by linarith : ‖-handleCenter k + (a : F₁)‖ - 5 ≤ 0), zero_smul, zero_smul,
      zero_add, add_zero]
    norm_num
  · rw [handleStretch, max_eq_left (by linarith : ‖-handleCenter k + (a : F₁)‖ - 5 ≤ 0), mul_zero,
      add_zero]

theorem handle_outer_field (a : HandleSphere (k + 1)) :
    handleNormal k ((6 : ℝ) • (a : F₁)) = a ∧ handleStretch k ((6 : ℝ) • (a : F₁)) = 6 := by
  have ha : ‖(a : F₁)‖ = 1 := mem_sphere_zero_iff_norm.1 a.2
  have hc := norm_handleCenter k
  have h₆ : ‖(6 : ℝ) • (a : F₁)‖ = 6 := by
    rw [norm_smul, ha, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), mul_one]
  have h₁ : 2 ≤ ‖(6 : ℝ) • (a : F₁) - handleCenter k‖ := by
    have h := norm_sub_norm_le ((6 : ℝ) • (a : F₁)) (handleCenter k)
    rw [h₆, hc] at h
    linarith
  have h₂ : 2 ≤ ‖(6 : ℝ) • (a : F₁) + handleCenter k‖ := by
    have h := norm_sub_norm_le ((6 : ℝ) • (a : F₁)) (-handleCenter k)
    rw [h₆, norm_neg, hc, sub_neg_eq_add] at h
    linarith
  have h₅ : max 0 (‖(6 : ℝ) • (a : F₁)‖ - 5) = 1 := by
    rw [h₆, max_eq_right (by norm_num)]
    norm_num
  constructor
  · rw [handleNormal, h₅, max_eq_left (by linarith : 2 - ‖(6 : ℝ) • (a : F₁) - handleCenter k‖ ≤ 0),
      max_eq_left (by linarith : 2 - ‖(6 : ℝ) • (a : F₁) + handleCenter k‖ ≤ 0), zero_smul,
      zero_smul, zero_add, zero_add, one_smul, inv_smul_smul₀ (by norm_num : (6 : ℝ) ≠ 0)]
  · rw [handleStretch, h₅]
    norm_num

def reflectRate (n : F₁) (s : ℝ) : (F₁ × ℝ) →L[ℝ] ℝ :=
  (2 / (‖n‖ ^ 2 + 1)) • (s • (innerSL ℝ n).comp (ContinuousLinearMap.fst ℝ F₁ ℝ) -
    ContinuousLinearMap.snd ℝ F₁ ℝ)

def reflectPair (n : F₁) (s : ℝ) : (F₁ × ℝ) →L[ℝ] (F₁ × ℝ) :=
  (s • ContinuousLinearMap.fst ℝ F₁ ℝ - (reflectRate k n s).smulRight n).prod
    (s⁻¹ • (ContinuousLinearMap.snd ℝ F₁ ℝ + reflectRate k n s))

theorem reflectRate_apply (n : F₁) (s : ℝ) (h : F₁) (a : ℝ) :
    reflectRate k n s (h, a) = 2 / (‖n‖ ^ 2 + 1) * (s * ⟪n, h⟫ - a) := rfl

theorem reflectPair_apply (n : F₁) (s : ℝ) (q : F₁ × ℝ) :
    reflectPair k n s q =
      (s • q.1 - reflectRate k n s q • n, s⁻¹ * (q.2 + reflectRate k n s q)) := rfl

theorem injective_reflectPair (n : F₁) {s : ℝ} (hs : s ≠ 0) : Injective (reflectPair k n s) := by
  refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
  obtain ⟨h, a⟩ := q
  rw [reflectPair_apply] at hq
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hq
  set β := reflectRate k n s (h, a) with hβ
  have e₁ : s • h = β • n := sub_eq_zero.1 h₁
  have e₂ : a = -β := eq_neg_of_add_eq_zero_left
    ((mul_eq_zero.1 h₂).resolve_left (inv_ne_zero hs))
  have hn : (0 : ℝ) < ‖n‖ ^ 2 + 1 := by positivity
  have h₃ : s * ⟪n, h⟫ = β * ‖n‖ ^ 2 := by
    rw [← inner_smul_right, e₁, inner_smul_right, real_inner_self_eq_norm_sq]
  have h₄ : β = 2 * β := by
    conv_lhs => rw [hβ, reflectRate_apply, h₃, e₂]
    field_simp
    ring
  have h0 : β = 0 := by linarith
  rw [h0, zero_smul] at e₁
  rw [h0, neg_zero] at e₂
  exact Prod.ext ((smul_eq_zero.1 e₁).resolve_left hs) e₂

theorem reflectPair_boundary (a : HandleSphere (k + 1)) {s : ℝ} (hs : s ≠ 0) (u : F₂) (r e : ℝ) :
    reflectPair k a s (sphereTangent k a u + r • (a : F₁), e) =
      (s • sphereTangent k a u + e • (a : F₁), r) := by
  have hn : ‖(a : F₁)‖ = 1 := mem_sphere_zero_iff_norm.1 a.2
  have hβ : reflectRate k a s (sphereTangent k a u + r • (a : F₁), e) = s * r - e := by
    rw [reflectRate_apply, inner_add_right, inner_smul_right, inner_sphereTangent,
      inner_self_sphere, hn]
    ring
  rw [reflectPair_apply, hβ]
  refine Prod.ext ?_ ?_
  · change s • (sphereTangent k a u + r • (a : F₁)) - (s * r - e) • (a : F₁) = _
    module
  · change s⁻¹ * (e + (s * r - e)) = r
    rw [add_sub_cancel, inv_mul_cancel_left₀ hs]

theorem sphere_decomposition (a : HandleSphere (k + 1)) (h : F₁) :
    ∃ u : F₂, h = sphereTangent k a u + ⟪(a : F₁), h⟫ • (a : F₁) := by
  have : Fact (Module.finrank ℝ F₁ = k + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hm : h - ⟪(a : F₁), h⟫ • (a : F₁) ∈ (ℝ ∙ (a : F₁))ᗮ := by
    refine Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_
    rw [inner_sub_right, inner_smul_right, inner_self_sphere, mul_one, sub_self]
  obtain ⟨u, hu⟩ := (SetLike.ext_iff.1 (range_mvfderiv_subtypeVal (n := k) a) _).2 hm
  exact ⟨u, eq_add_of_sub_eq hu.symm⟩

end Field

section Framing

variable {Y : Type v} [TopologicalSpace Y] {M : Type u} [TopologicalSpace M] {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [IsManifold J ∞ M] {ξ : ProjectionBundle Y} {s n m : ℕ} {φ : C(M, Y)}
  {D : Type*} [AddCommGroup D] [Module ℝ D]

def frameOut (F : StableFraming J (ξ.pullback φ) s) (x : M) (T : D →ₗ[ℝ] E × ℝ) :
    (D × (Fin ξ.amb → ℝ) × (Fin (s + n) → ℝ)) →ₗ[ℝ]
      E × (Fin ξ.rank → ℝ) × (Fin (s + 1 + n) → ℝ) :=
  let G : (E × (Fin ξ.amb → ℝ) × (Fin s → ℝ)) →L[ℝ] E × (Fin ξ.rank → ℝ) × (Fin s → ℝ) := F.toFun x
  let I : (D × (Fin ξ.amb → ℝ) × (Fin (s + n) → ℝ)) →ₗ[ℝ] E × (Fin ξ.amb → ℝ) × (Fin s → ℝ) :=
    ((LinearMap.fst ℝ E ℝ ∘ₗ T) ∘ₗ LinearMap.fst ℝ _ _).prod
      ((LinearMap.fst ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _).prod
        (LinearMap.funLeft ℝ ℝ (Fin.castAdd n) ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _))
  { toFun := fun q => ((G (I q)).1, (G (I q)).2.1,
      Fin.append (Fin.snoc (α := fun _ => ℝ) (G (I q)).2.2 (T q.1).2)
        fun l => q.2.2 (Fin.natAdd s l))
    map_add' := fun a b => by
      refine Prod.ext ?_ (Prod.ext ?_ (funext fun l => ?_))
      · simp only [map_add, Prod.fst_add]
      · simp only [map_add, Prod.snd_add, Prod.fst_add]
      · refine Fin.addCases (fun l => ?_) (fun l => ?_) l
        · simp only [Pi.add_apply, Fin.append_left, map_add, Prod.snd_add, Prod.fst_add]
          refine Fin.lastCases ?_ (fun l => ?_) l
          · simp only [Fin.snoc_last]
          · simp only [Fin.snoc_castSucc, Pi.add_apply]
        · simp only [Pi.add_apply, Fin.append_right, Prod.snd_add]
    map_smul' := fun r a => by
      refine Prod.ext ?_ (Prod.ext ?_ (funext fun l => ?_))
      · simp only [map_smul, Prod.smul_fst, RingHom.id_apply]
      · simp only [map_smul, Prod.smul_snd, Prod.smul_fst, RingHom.id_apply]
      · refine Fin.addCases (fun l => ?_) (fun l => ?_) l
        · simp only [Pi.smul_apply, Fin.append_left, map_smul, Prod.smul_snd, Prod.smul_fst,
            RingHom.id_apply]
          refine Fin.lastCases ?_ (fun l => ?_) l
          · simp only [Fin.snoc_last]
          · simp only [Fin.snoc_castSucc, Pi.smul_apply]
        · simp only [Pi.smul_apply, Fin.append_right, Prod.smul_snd, RingHom.id_apply] }

theorem frameOut_apply (F : StableFraming J (ξ.pullback φ) s) (x : M) (T : D →ₗ[ℝ] E × ℝ)
    (h : D) (w : Fin ξ.amb → ℝ) (c : Fin (s + n) → ℝ) :
    frameOut F x T (h, w, c) =
      (let y := F.toFun x ((T h).1, w, fun l => c (Fin.castAdd n l));
        (y.1, y.2.1, Fin.append (Fin.snoc (α := fun _ => ℝ) y.2.2 (T h).2)
          fun l => c (Fin.natAdd s l))) := rfl

theorem frameOut_proj (F : StableFraming J (ξ.pullback φ) s) (x : M) (T : D →ₗ[ℝ] E × ℝ)
    (h : D) (w : Fin ξ.amb → ℝ) (c : Fin (s + n) → ℝ) :
    frameOut F x T (h, ξ.proj (φ x) w, c) = frameOut F x T (h, w, c) := by
  exact congrArg (fun y : E × (Fin ξ.rank → ℝ) × (Fin s → ℝ) =>
    (y.1, y.2.1, Fin.append (Fin.snoc (α := fun _ => ℝ) y.2.2 (T h).2)
      fun l => c (Fin.natAdd s l))) (F.apply_proj x (T h).1 w fun l => c (Fin.castAdd n l))

theorem bijOn_frameOut (F : StableFraming J (ξ.pullback φ) s) (x : M) (T : D →ₗ[ℝ] E × ℝ)
    (hT : Bijective T) :
    BijOn (frameOut (n := n) F x T) {p | ξ.proj (φ x) p.2.1 = p.2.1} univ := by
  let G : (E × (Fin ξ.amb → ℝ) × (Fin s → ℝ)) → E × (Fin ξ.rank → ℝ) × (Fin s → ℝ) := F.toFun x
  have hG : BijOn G {p | ξ.proj (φ x) p.2.1 = p.2.1} univ := F.bijOn x
  refine ⟨mapsTo_univ _ _, ?_, ?_⟩
  · rintro ⟨h, w, c⟩ hp ⟨h', w', c'⟩ hq he
    rw [frameOut_apply, frameOut_apply] at he
    dsimp only at he
    obtain ⟨e₁, he'⟩ := Prod.ext_iff.1 he
    obtain ⟨e₂, e₃⟩ := Prod.ext_iff.1 he'
    dsimp only at e₁ e₂ e₃
    have e₄ : ∀ l, Fin.snoc (α := fun _ => ℝ)
        (G ((T h).1, w, fun l => c (Fin.castAdd n l))).2.2 (T h).2 l =
          Fin.snoc (α := fun _ => ℝ)
            (G ((T h').1, w', fun l => c' (Fin.castAdd n l))).2.2 (T h').2 l := fun l => by
      have h := congrFun e₃ (Fin.castAdd n l)
      rwa [Fin.append_left, Fin.append_left] at h
    have e₅ : ∀ l, c (Fin.natAdd s l) = c' (Fin.natAdd s l) := fun l => by
      have h := congrFun e₃ (Fin.natAdd (s + 1) l)
      rwa [Fin.append_right, Fin.append_right] at h
    have er : (T h).2 = (T h').2 := by
      have h := e₄ (Fin.last s)
      rwa [Fin.snoc_last, Fin.snoc_last] at h
    have es : (G ((T h).1, w, fun l => c (Fin.castAdd n l))).2.2 =
        (G ((T h').1, w', fun l => c' (Fin.castAdd n l))).2.2 := funext fun l => by
      have h := e₄ l.castSucc
      rwa [Fin.snoc_castSucc, Fin.snoc_castSucc] at h
    have hin := hG.injOn (x₁ := ((T h).1, w, fun l => c (Fin.castAdd n l)))
      (x₂ := ((T h').1, w', fun l => c' (Fin.castAdd n l))) hp hq
      (Prod.ext e₁ (Prod.ext e₂ es))
    obtain ⟨i₁, hin'⟩ := Prod.ext_iff.1 hin
    obtain ⟨i₂, i₃⟩ := Prod.ext_iff.1 hin'
    have hh : h = h' := hT.injective (Prod.ext i₁ er)
    have hc : c = c' := funext fun l => by
      refine Fin.addCases (fun l => ?_) (fun l => ?_) l
      · exact congrFun i₃ l
      · exact e₅ l
    exact Prod.ext hh (Prod.ext i₂ hc)
  · rintro ⟨a, b, d⟩ -
    obtain ⟨⟨v, w, u⟩, hp, hv⟩ := hG.surjOn (mem_univ
      (a, b, fun l : Fin s => d (Fin.castAdd n l.castSucc)))
    obtain ⟨h, hh⟩ := hT.surjective (v, d (Fin.castAdd n (Fin.last s)))
    refine ⟨(h, w, Fin.append u fun l => d (Fin.natAdd (s + 1) l)), hp, ?_⟩
    have hu : (fun l => Fin.append u (fun l => d (Fin.natAdd (s + 1) l)) (Fin.castAdd n l)) = u :=
      funext fun l => Fin.append_left _ _ _
    rw [frameOut_apply, hh]
    dsimp only
    rw [hu]
    change ((G (v, w, u)).1, (G (v, w, u)).2.1, Fin.append (Fin.snoc (α := fun _ => ℝ)
      (G (v, w, u)).2.2 _) _) = _
    rw [hv]
    refine Prod.ext rfl (Prod.ext rfl (funext fun l => ?_))
    dsimp only
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · rw [Fin.append_left]
      refine Fin.lastCases ?_ (fun l => ?_) l
      · rw [Fin.snoc_last]
      · rw [Fin.snoc_castSucc]
    · rw [Fin.append_right, Fin.append_right]

def padOut {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    (hm : m ≤ n)
    (Φ : (D × A × (Fin (s + m) → ℝ)) →ₗ[ℝ] E × B × (Fin (s + 1 + m) → ℝ)) :
    (D × A × (Fin (s + n) → ℝ)) →ₗ[ℝ] E × B × (Fin (s + 1 + n) → ℝ) :=
  let I : (D × A × (Fin (s + n) → ℝ)) →ₗ[ℝ] D × A × (Fin (s + m) → ℝ) :=
    (LinearMap.fst ℝ _ _).prod ((LinearMap.fst ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _).prod
      (LinearMap.funLeft ℝ ℝ (Fin.castLE (by omega : s + m ≤ s + n)) ∘ₗ
        LinearMap.snd ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _))
  { toFun := fun q => ((Φ (I q)).1, (Φ (I q)).2.1, fun l =>
      if h : (l : ℕ) < s + 1 + m then (Φ (I q)).2.2 ⟨l, h⟩
      else q.2.2 ⟨(l : ℕ) - 1, by omega⟩)
    map_add' := fun a b => by
      refine Prod.ext ?_ (Prod.ext ?_ (funext fun l => ?_))
      · simp only [map_add, Prod.fst_add]
      · simp only [map_add, Prod.snd_add, Prod.fst_add]
      · simp only [Pi.add_apply, map_add, Prod.snd_add]
        split_ifs <;> rfl
    map_smul' := fun r a => by
      refine Prod.ext ?_ (Prod.ext ?_ (funext fun l => ?_))
      · simp only [map_smul, Prod.smul_fst, RingHom.id_apply]
      · simp only [map_smul, Prod.smul_snd, Prod.smul_fst, RingHom.id_apply]
      · simp only [Pi.smul_apply, map_smul, Prod.smul_snd, RingHom.id_apply]
        split_ifs <;> rfl }

theorem padOut_apply {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    (hm : m ≤ n)
    (Φ : (D × A × (Fin (s + m) → ℝ)) →ₗ[ℝ] E × B × (Fin (s + 1 + m) → ℝ)) (h : D) (w : A)
    (c : Fin (s + n) → ℝ) :
    padOut hm Φ (h, w, c) =
      (let y := Φ (h, w, fun l => c (Fin.castLE (by omega : s + m ≤ s + n) l));
        (y.1, y.2.1, fun l : Fin (s + 1 + n) => if hl : (l : ℕ) < s + 1 + m then y.2.2 ⟨l, hl⟩
          else c ⟨(l : ℕ) - 1, by omega⟩)) := rfl

theorem bijOn_padOut {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    (hm : m ≤ n)
    (Φ : (D × A × (Fin (s + m) → ℝ)) →ₗ[ℝ] E × B × (Fin (s + 1 + m) → ℝ)) (p : A → Prop)
    (hΦ : BijOn Φ {q | p q.2.1} univ) : BijOn (padOut (n := n) hm Φ) {q | p q.2.1} univ := by
  refine ⟨mapsTo_univ _ _, ?_, ?_⟩
  · rintro ⟨h, w, c⟩ hp ⟨h', w', c'⟩ hq he
    rw [padOut_apply, padOut_apply] at he
    dsimp only at he
    obtain ⟨e₁, he'⟩ := Prod.ext_iff.1 he
    obtain ⟨e₂, e₃⟩ := Prod.ext_iff.1 he'
    have es : (Φ (h, w, fun l => c (Fin.castLE (by omega : s + m ≤ s + n) l))).2.2 =
        (Φ (h', w', fun l => c' (Fin.castLE (by omega : s + m ≤ s + n) l))).2.2 := by
      funext l
      have h := congrFun e₃ (Fin.castLE (by omega : s + 1 + m ≤ s + 1 + n) l)
      simp only [Fin.val_castLE, l.isLt, dite_true, Fin.eta] at h
      exact h
    have hin := hΦ.injOn (x₁ := (h, w, fun l => c (Fin.castLE (by omega : s + m ≤ s + n) l)))
      (x₂ := (h', w', fun l => c' (Fin.castLE (by omega : s + m ≤ s + n) l))) hp hq
      (Prod.ext e₁ (Prod.ext e₂ es))
    obtain ⟨i₁, hin'⟩ := Prod.ext_iff.1 hin
    obtain ⟨i₂, i₃⟩ := Prod.ext_iff.1 hin'
    have hc : c = c' := by
      funext l
      by_cases hl : (l : ℕ) < s + m
      · exact congrFun i₃ ⟨l, hl⟩
      · have h := congrFun e₃ ⟨(l : ℕ) + 1, by omega⟩
        have hn : ¬(l : ℕ) + 1 < s + 1 + m := by omega
        simp only [hn, dite_false, Nat.add_sub_cancel, Fin.eta] at h
        exact h
    exact Prod.ext i₁ (Prod.ext i₂ hc)
  · rintro ⟨a, b, d⟩ -
    obtain ⟨⟨h, w, u⟩, hp, hv⟩ := hΦ.surjOn (mem_univ
      (a, b, fun l : Fin (s + 1 + m) => d (Fin.castLE (by omega : s + 1 + m ≤ s + 1 + n) l)))
    set c : Fin (s + n) → ℝ := fun l => if hl : (l : ℕ) < s + m then u ⟨l, hl⟩
      else d ⟨(l : ℕ) + 1, by omega⟩ with hc
    have hu : (fun l => c (Fin.castLE (by omega : s + m ≤ s + n) l)) = u :=
      funext fun l => by
        rw [hc]
        exact dite_eq_left (show (l : ℕ) < s + m from l.isLt)
    refine ⟨(h, w, c), hp, ?_⟩
    rw [padOut_apply]
    dsimp only
    rw [hu, hv]
    refine Prod.ext rfl (Prod.ext rfl (funext fun l => ?_))
    dsimp only
    split_ifs with hl
    · rfl
    · rw [hc]
      have h₁ : ¬(l : ℕ) - 1 < s + m := by omega
      refine (dite_eq_right h₁).trans (congrArg d (Fin.ext ?_))
      change (l : ℕ) - 1 + 1 = l
      omega

end Framing

section Sum

variable {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type v} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover π Y} {ξ : ProjectionBundle Y} {k : ℕ} {z : Chains ℤ U.space (2 * k + 1)}
  {ι : Type} [Fintype ι] [DecidableEq ι] {P : DegreeOneNormalMap.{u} w U A ξ k z}
  {f : ι → FramedTube U P.map k} {i j : ι}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "V" => Fin (2 * k + 1) → ℝ

def HandleChart.ambient (c : HandleChart P f i j) (p : F₁ × F₂) : Cover U P.map :=
  open scoped Classical in
  c.chart (if h : p ∈ handleDomain k then ⟨p, h⟩ else leftTube k (basePoint k, 0))

omit [Fintype ι] [DecidableEq ι] in
theorem HandleChart.ambient_of_mem (c : HandleChart P f i j) {p : F₁ × F₂}
    (hp : p ∈ handleDomain k) : c.ambient p = c.chart ⟨p, hp⟩ := by
  rw [HandleChart.ambient, dite_eq_left hp]

omit [Fintype ι] [DecidableEq ι] in
theorem HandleChart.isLocalDiffeomorphAt_ambient (c : HandleChart P f i j) {p : F₁ × F₂}
    (hp : p ∈ handleDomain k) : IsLocalDiffeomorphAt 𝓘(ℝ, F₁ × F₂) (manifoldModel (2 * k + 1)) ∞
      (fun q => (c.ambient q).1.1) p := by
  classical
  set x₀ : handleDomain k := leftTube k (basePoint k, 0)
  set g : F₁ × F₂ → handleDomain k := fun q =>
    if h : q ∈ handleDomain k then ⟨q, h⟩ else x₀ with hg
  have hgv : ∀ a : handleDomain k, g a.1 = a := fun a => dite_eq_left a.2
  have hgm : ∀ q ∈ (handleDomain k : Set (F₁ × F₂)), (g q).1 = q := fun q hq =>
    congrArg Subtype.val (hgv ⟨q, hq⟩)
  have hgs : ∀ q ∈ (handleDomain k : Set (F₁ × F₂)),
      ContMDiffAt 𝓘(ℝ, F₁ × F₂) 𝓘(ℝ, F₁ × F₂) ∞ g q := by
    intro q hq
    refine Novikov.HomotopySphere.contMDiffAt_opens (contMDiffAt_id.congr_of_eventuallyEq ?_)
    filter_upwards [(handleDomain k).isOpen.mem_nhds hq] with y hy
    exact hgm y hy
  let Φ : PartialDiffeomorph 𝓘(ℝ, F₁ × F₂) 𝓘(ℝ, F₁ × F₂) (F₁ × F₂) (handleDomain k) ∞ :=
    { toFun := g
      invFun := Subtype.val
      source := handleDomain k
      target := univ
      map_source' := fun _ _ => mem_univ _
      map_target' := fun a _ => a.2
      left_inv' := fun q hq => hgm q hq
      right_inv' := fun a _ => hgv a
      open_source := (handleDomain k).isOpen
      open_target := isOpen_univ
      contMDiffOn_toFun := fun q hq => (hgs q hq).contMDiffWithinAt
      contMDiffOn_invFun := contMDiff_subtype_val.contMDiffOn }
  have h₁ : IsLocalDiffeomorphAt 𝓘(ℝ, F₁ × F₂) 𝓘(ℝ, F₁ × F₂) ∞ g p :=
    Φ.isLocalDiffeomorphAt _ _ _ hp
  exact IsLocalDiffeomorphAt.comp (hf := h₁) (hg := c.isSmoothOpenEmbedding.isLocalDiffeomorph (g p))

def HandleChart.signAt (c : HandleChart P f i j) (p : F₁ × F₂) : ℤ :=
  (P.degreeOne.orientation.sign (c.ambient p) : ℤ) *
    (SignType.sign (LinearMap.det
      ((show (F₁ × F₂) →L[ℝ] V from mfderiv 𝓘(ℝ, F₁ × F₂) (manifoldModel (2 * k + 1))
        (fun q => (c.ambient q).1.1) p).toLinearMap ∘ₗ
          (modelSplit k).symm.toLinearEquiv.toLinearMap)) : ℤ)

omit [Fintype ι] [DecidableEq ι] in
theorem HandleChart.isLocallyConstant_signAt (c : HandleChart P f i j) :
    IsLocallyConstant fun p : handleDomain k => c.signAt p.1 := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun p₀ => ?_
  set L := modelSplit k with hL
  have ho : IsOpen ((fun v : V => p₀.1 + L.symm v) ⁻¹' handleDomain k) :=
    (handleDomain k).isOpen.preimage (continuous_const.add L.symm.continuous)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 ho 0 (by
    change p₀.1 + L.symm 0 ∈ handleDomain k
    rw [map_zero, add_zero]
    exact p₀.2)
  set θ : V → F₁ × F₂ := fun v => p₀.1 + L.symm (cubeMap (2 * k + 1) r v) with hθ
  have hmem : ∀ v, θ v ∈ handleDomain k := fun v =>
    hball (mem_ball_zero_iff.2 (norm_cubeMap_lt hr v))
  have hθd : ∀ v, HasFDerivAt θ
      ((L.symm : V →L[ℝ] F₁ × F₂).comp (cubeDeriv (2 * k + 1) r v)) v := fun v =>
    ((L.symm : V →L[ℝ] F₁ × F₂).hasFDerivAt.comp v (hasFDerivAt_cubeMap v)).const_add p₀.1
  have hθs : ContDiff ℝ ∞ θ := by
    have h : ContDiff ℝ ∞ (cubeMap (2 * k + 1) r) := by
      refine contDiff_pi.2 fun l => ?_
      exact contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_pi.1 contDiff_id l))
    exact contDiff_const.add (L.symm.contDiff.comp h)
  have hθl : IsLocalDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, F₁ × F₂) ∞ θ := by
    intro v
    refine Novikov.EndCollar.isLocalDiffeomorphAt_of_injective_fderiv ?_ isOpen_univ
      hθs.contDiffOn (mem_univ v) ?_
    · rw [Module.finrank_fin_fun, Module.finrank_prod, finrank_euclideanSpace_fin,
        finrank_euclideanSpace_fin]
      omega
    · rw [(hθd v).fderiv]
      have h : Injective (cubeDeriv (2 * k + 1) r v) :=
        (LinearEquiv.ofIsUnitDet (M := V) (M' := V)
          (f := (cubeDeriv (2 * k + 1) r v).toLinearMap)
          (v := Pi.basisFun ℝ _) (v' := Pi.basisFun ℝ _) (by
            rw [LinearMap.det_toMatrix]
            exact isUnit_iff_ne_zero.2 (det_cubeDeriv_pos hr v).ne')).injective
      exact L.symm.injective.comp h
  let lam : C(V, Cover U P.map) := ⟨fun v => c.chart ⟨θ v, hmem v⟩,
    c.chart.continuous.comp (hθs.continuous.subtype_mk _)⟩
  let G : C(V, P.manifold) := ⟨fun v => (lam v).1.1,
    continuous_fst.comp (continuous_subtype_val.comp lam.continuous)⟩
  have hG : (G : V → P.manifold) = (fun q => (c.ambient q).1.1) ∘ θ := funext fun v => by
    change (c.chart ⟨θ v, hmem v⟩).1.1 = (c.ambient (θ v)).1.1
    rw [c.ambient_of_mem (hmem v)]
  have hGl : IsLocalDiffeomorph 𝓘(ℝ, V) (manifoldModel (2 * k + 1)) ∞ G := by
    intro v
    rw [hG]
    exact IsLocalDiffeomorphAt.comp (hf := hθl v) (hg := c.isLocalDiffeomorphAt_ambient (hmem v))
  have key : ∀ v, (P.degreeOne.orientation.sign (lam v) : ℤ) *
      (SignType.sign (LinearMap.det (chartDeriv G v).toLinearMap) : ℤ) = c.signAt (θ v) := by
    intro v
    have hlam : lam v = c.ambient (θ v) := (c.ambient_of_mem (hmem v)).symm
    have hd : chartDeriv G v =
        (show (F₁ × F₂) →L[ℝ] V from mfderiv 𝓘(ℝ, F₁ × F₂) (manifoldModel (2 * k + 1))
          (fun q => (c.ambient q).1.1) (θ v)).comp
            ((L.symm : V →L[ℝ] F₁ × F₂).comp (cubeDeriv (2 * k + 1) r v)) := by
      have h₁ : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, F₁ × F₂) θ v := (hθd v).differentiableAt.mdifferentiableAt
      have h₂ := (c.isLocalDiffeomorphAt_ambient (hmem v)).mdifferentiableAt (by simp)
      rw [chartDeriv, hG, mfderiv_comp v h₂ h₁, mfderiv_eq_fderiv, (hθd v).fderiv]
      rfl
    have hdet : LinearMap.det (chartDeriv G v).toLinearMap =
        LinearMap.det ((show (F₁ × F₂) →L[ℝ] V from mfderiv 𝓘(ℝ, F₁ × F₂)
          (manifoldModel (2 * k + 1)) (fun q => (c.ambient q).1.1) (θ v)).toLinearMap ∘ₗ
            L.symm.toLinearEquiv.toLinearMap) * (cubeDeriv (2 * k + 1) r v).det := by
      rw [hd]
      exact LinearMap.det_comp ((show (F₁ × F₂) →L[ℝ] V from mfderiv 𝓘(ℝ, F₁ × F₂)
          (manifoldModel (2 * k + 1)) (fun q => (c.ambient q).1.1) (θ v)).toLinearMap ∘ₗ
            L.symm.toLinearEquiv.toLinearMap) (cubeDeriv (2 * k + 1) r v).toLinearMap
    rw [HandleChart.signAt, hlam, hdet, sign_mul, sign_pos (det_cubeDeriv_pos hr v), mul_one]
  have h0 : θ 0 = p₀.1 := by
    change p₀.1 + L.symm (cubeMap (2 * k + 1) r 0) = p₀.1
    rw [cubeMap_zero, map_zero, add_zero]
  have hnear : ∀ᶠ p : handleDomain k in 𝓝 p₀, ‖L (p.1 - p₀.1)‖ < r := by
    have h : Continuous fun p : handleDomain k => ‖L (p.1 - p₀.1)‖ :=
      (L.continuous.comp (continuous_subtype_val.sub continuous_const)).norm
    refine h.continuousAt.eventually_lt_const ?_
    change ‖L (p₀.1 - p₀.1)‖ < r
    rw [sub_self, map_zero, norm_zero]
    exact hr
  filter_upwards [hnear] with p hp
  have hθp : θ (uncubeMap (2 * k + 1) r (L (p.1 - p₀.1))) = p.1 := by
    change p₀.1 + L.symm (cubeMap (2 * k + 1) r (uncubeMap _ r _)) = p.1
    rw [cubeMap_uncubeMap hr hp, L.symm_apply_apply, add_sub_cancel]
  rw [← hθp, ← h0, ← key, ← key]
  exact chartSign_eq hGl lam (fun _ => rfl) _ _ _

omit [Fintype ι] [DecidableEq ι] in
theorem HandleChart.signAt_eq (c : HandleChart P f i j) {S : Set (F₁ × F₂)}
    (hS : IsPreconnected S) (hSO : S ⊆ handleDomain k) {p q : F₁ × F₂} (hp : p ∈ S) (hq : q ∈ S) :
    c.signAt p = c.signAt q := by
  have h : IsPreconnected (Subtype.val ⁻¹' S : Set (handleDomain k)) := by
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    have e : Subtype.val '' (Subtype.val ⁻¹' S : Set (handleDomain k)) = S := by
      ext x
      exact ⟨fun ⟨_, hy, h⟩ => h ▸ hy, fun hx => ⟨⟨x, hSO hx⟩, hx, rfl⟩⟩
    exact (congrArg IsPreconnected e).mpr hS
  exact c.isLocallyConstant_signAt.apply_eq_of_isPreconnected h (x := ⟨p, hSO hp⟩)
    (y := ⟨q, hSO hq⟩) hp hq

omit [Fintype ι] [DecidableEq ι] in
theorem HandleChart.tubeSign_chart (c : HandleChart P f i j)
    (τ : C(HandleSphere (k + 1) × F₁, handleDomain k)) (c₀ : F₁) {ρ : ℝ}
    (hτ : ∀ q, (τ q).1 = handleTube k c₀ ρ q) (a : HandleSphere (k + 1)) :
    tubeSign P.degreeOne.orientation (oddCoordinates k) (c.chart.comp τ) a =
      c.signAt (handleTube k c₀ ρ (a, 0)) * (sphereSign k a * handleModelSign k ρ a) := by
  have hmem : ∀ q, handleTube k c₀ ρ q ∈ handleDomain k := fun q => hτ q ▸ (τ q).2
  have hchart : ∀ q, c.chart (τ q) = c.ambient (handleTube k c₀ ρ q) := fun q => by
    rw [c.ambient_of_mem (hmem q)]
    exact congrArg c.chart (Subtype.ext (hτ q))
  have hfun : (fun q => ((c.chart.comp τ) q).1.1) =
      (fun p => (c.ambient p).1.1) ∘ handleTube k c₀ ρ :=
    funext fun q => congrArg (fun x : Cover U P.map => x.1.1) (hchart q)
  set p : F₁ × F₂ := handleTube k c₀ ρ (a, 0) with hp
  set D : (F₁ × F₂) →L[ℝ] V := mfderiv 𝓘(ℝ, F₁ × F₂) (manifoldModel (2 * k + 1))
    (fun q => (c.ambient q).1.1) p with hD
  have hder : HasMFDerivAt (tubeModel (k + 1) k) (manifoldModel (2 * k + 1))
      (fun q => ((c.chart.comp τ) q).1.1) (a, 0) (D.comp (handleDeriv k ρ a 0)) := by
    rw [hfun]
    have h := ((c.isLocalDiffeomorphAt_ambient (hmem (a, 0))).mdifferentiableAt
      (by simp)).hasMFDerivAt
    exact h.comp (a, 0) (hasMFDerivAt_handleTube k c₀ ρ a 0)
  set B : V →ₗ[ℝ] V := D.toLinearMap ∘ₗ (modelSplit k).symm.toLinearEquiv.toLinearMap with hB
  set Q := splitTube k with hQ
  have hsplit : tubeSplit k ∘ₗ (oddCoordinates k).symm.toContinuousLinearMap.toLinearMap ∘ₗ
      (D.comp (handleDeriv k ρ a 0)).toLinearMap =
        (Q.toLinearMap ∘ₗ B ∘ₗ Q.symm.toLinearMap) ∘ₗ
          ((handleFrame k).toLinearMap ∘ₗ (handleDeriv k ρ a 0).toLinearMap) := by
    refine LinearMap.ext fun q => ?_
    change Q (D (handleDeriv k ρ a 0 q)) =
      Q (D ((modelSplit k).symm (Q.symm (Q (modelSplit k (handleDeriv k ρ a 0 q))))))
    rw [Q.symm_apply_apply, (modelSplit k).symm_apply_apply]
  have hdet : LinearMap.det (tubeSplit k ∘ₗ
      (oddCoordinates k).symm.toContinuousLinearMap.toLinearMap ∘ₗ
        (D.comp (handleDeriv k ρ a 0)).toLinearMap) =
      LinearMap.det B * LinearMap.det ((handleFrame k).toLinearMap ∘ₗ
        (handleDeriv k ρ a 0).toLinearMap) := by
    rw [hsplit, LinearMap.det_comp, LinearMap.det_conj]
  unfold tubeSign
  rw [hder.mfderiv]
  change (P.degreeOne.orientation.sign (c.chart (τ (a, 0))) : ℤ) * sphereSign k a *
    (SignType.sign (LinearMap.det (tubeSplit k ∘ₗ
      (oddCoordinates k).symm.toContinuousLinearMap.toLinearMap ∘ₗ
        (D.comp (handleDeriv k ρ a 0)).toLinearMap)) : ℤ) = _
  rw [hdet, sign_mul, SignType.coe_mul, hchart, HandleChart.signAt, handleModelSign]
  ring

theorem handleTube_zero (c₀ : F₁) (ρ : ℝ) (a : HandleSphere (k + 1)) :
    handleTube k c₀ ρ (a, 0) = (c₀ + ρ • (a : F₁), 0) := by
  have h : fibreHalf k (swapHead k (0 : F₁)) = 0 := handleFibre_zero k
  refine Prod.ext ?_ ?_
  · change c₀ + (ρ + fibreHalf k (swapHead k 0) 0) • (a : F₁) = _
    rw [h, PiLp.zero_apply, add_zero]
  · change (splitHead k (fibreHalf k (swapHead k 0))).2 = 0
    rw [h, map_zero]
    rfl

omit [Fintype ι] [DecidableEq ι] in
theorem HandleChart.tubeSign_sum (hk : 1 ≤ k) (c : HandleChart P f i j)
    (hf : P.IsTubeSystem f) (a : HandleSphere (k + 1)) :
    tubeSign P.degreeOne.orientation (oddCoordinates k) (c.chart.comp (outerTube k)) a = 1 := by
  have hl : tubeSign P.degreeOne.orientation (oddCoordinates k)
      (c.chart.comp (leftTube k)) a = 1 := c.left ▸ (hf.framed i).tubeSign_eq a
  rw [c.tubeSign_chart (leftTube k) (handleCenter k) (ρ := 1) (fun _ => rfl)] at hl
  rw [c.tubeSign_chart (outerTube k) 0 (ρ := 6) (fun _ => rfl), handleModelSign_outer,
    ← hl]
  congr 1
  have : ConnectedSpace (HandleSphere (k + 1)) := by
    refine isConnected_iff_connectedSpace.1 (isConnected_sphere ?_ 0 zero_le_one)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast Nat.succ_lt_succ hk
  set l : HandleSphere (k + 1) → F₁ × F₂ := fun b => handleTube k (handleCenter k) 1 (b, 0) with hle
  set o : HandleSphere (k + 1) → F₁ × F₂ := fun b => handleTube k 0 6 (b, 0) with hoe
  set S : Set (F₁ × F₂) := range l ∪ segment ℝ (l (basePoint k)) (o (basePoint k)) ∪ range o
    with hS
  have hlc : Continuous l :=
    (handleTube k _ _).continuous.comp (continuous_id.prodMk continuous_const)
  have hoc : Continuous o :=
    (handleTube k _ _).continuous.comp (continuous_id.prodMk continuous_const)
  have hSc : IsPreconnected S := by
    refine IsPreconnected.union (o (basePoint k)) (Or.inr (right_mem_segment ℝ _ _))
      (mem_range_self _) ?_ (isPreconnected_range hoc)
    exact IsPreconnected.union (l (basePoint k)) (mem_range_self _) (left_mem_segment ℝ _ _)
      (isPreconnected_range hlc) (convex_segment _ _).isPreconnected
  have hseg : segment ℝ (l (basePoint k)) (o (basePoint k)) ⊆ handleDomain k := by
    rintro q ⟨s, t, hs, ht, hst, rfl⟩
    have hbase : ((basePoint k : HandleSphere (k + 1)) : F₁) = EuclideanSpace.single 0 1 := rfl
    have hq : s • l (basePoint k) + t • o (basePoint k) =
        (EuclideanSpace.single 0 (4 * s + 6 * t), 0) := by
      rw [hle, hoe]
      simp only [handleTube_zero, hbase, handleCenter, Prod.smul_mk, Prod.mk_add_mk, smul_zero,
        add_zero, zero_add]
      refine Prod.ext (PiLp.ext fun m => ?_) rfl
      by_cases hm : m = 0
      · subst hm
        simp
        ring
      · simp [hm]
    have hx : ∀ y : ℝ, ‖(EuclideanSpace.single 0 y : F₁)‖ = |y| := fun y => by
      rw [PiLp.norm_single, Real.norm_eq_abs]
    have hy₁ : (EuclideanSpace.single 0 (4 * s + 6 * t) : F₁) - handleCenter k =
        EuclideanSpace.single 0 (4 * s + 6 * t - 3) := by
      rw [handleCenter, ← PiLp.single_sub]
    have hy₂ : (EuclideanSpace.single 0 (4 * s + 6 * t) : F₁) + handleCenter k =
        EuclideanSpace.single 0 (4 * s + 6 * t + 3) := by
      rw [handleCenter, ← PiLp.single_add]
    rw [hq]
    refine ⟨?_, ?_, ?_⟩
    · change ‖(EuclideanSpace.single 0 (4 * s + 6 * t) : F₁)‖ < 7
      rw [hx, abs_of_nonneg (by linarith)]
      linarith
    · change 1 / 2 < ‖(EuclideanSpace.single 0 (4 * s + 6 * t) : F₁) - handleCenter k‖
      rw [hy₁, hx, abs_of_nonneg (by linarith)]
      linarith
    · change 1 / 2 < ‖(EuclideanSpace.single 0 (4 * s + 6 * t) : F₁) + handleCenter k‖
      rw [hy₂, hx, abs_of_nonneg (by linarith)]
      linarith
  have hSO : S ⊆ handleDomain k := by
    refine union_subset (union_subset ?_ hseg) ?_
    · rintro _ ⟨b, rfl⟩
      exact handleTube_left_mem k (b, 0)
    · rintro _ ⟨b, rfl⟩
      exact handleTube_outer_mem k (b, 0)
  exact c.signAt_eq hSc hSO (Or.inr (mem_range_self a)) (Or.inl (Or.inl (mem_range_self a)))

theorem injective_handleTube (c₀ : F₁) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    Injective (handleTube k c₀ ρ) := by
  rintro ⟨a, v⟩ ⟨b, e⟩ h
  have hpos : ∀ v : F₁, 0 < ρ + fibreHalf k (swapHead k v) 0 := fun v => by
    have h := abs_lt.1 (abs_handleHeight_lt k v)
    linarith [h.1]
  have hn := congrArg (fun q : F₁ × F₂ => ‖q.1 - c₀‖) h
  change ‖(handleTube k c₀ ρ (a, v)).1 - c₀‖ = ‖(handleTube k c₀ ρ (b, e)).1 - c₀‖ at hn
  rw [norm_handleTube_sub k c₀ hρ, norm_handleTube_sub k c₀ hρ] at hn
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  change c₀ + (ρ + fibreHalf k (swapHead k v) 0) • (a : F₁) =
    c₀ + (ρ + fibreHalf k (swapHead k e) 0) • (b : F₁) at h₁
  change (splitHead k (handleFibre k v)).2 = (splitHead k (handleFibre k e)).2 at h₂
  change ρ + fibreHalf k (swapHead k v) 0 = ρ + fibreHalf k (swapHead k e) 0 at hn
  have hab : a = b := by
    rw [hn] at h₁
    exact Subtype.ext ((smul_right_inj (hpos e).ne').1 (add_left_cancel h₁))
  have hve : v = e := by
    refine injective_handleFibre k ((splitHead k).injective (Prod.ext ?_ h₂))
    exact add_left_cancel hn
  rw [hab, hve]

theorem isOpenEmbedding_outerTube : IsOpenEmbedding (outerTube k) := by
  have hd := isLocalDiffeomorph_handleTube k (0 : F₁) (ρ := 6) (by norm_num)
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (outerTube k).continuous
    (fun p q h => injective_handleTube (0 : F₁) (by norm_num : (1 : ℝ) ≤ 6)
      (congrArg Subtype.val h)) fun s hs => ?_
  have h : outerTube k '' s = Subtype.val ⁻¹' (handleTube k 0 6 '' s) := by
    ext x
    exact ⟨fun ⟨q, hq, e⟩ => ⟨q, hq, congrArg Subtype.val e⟩,
      fun ⟨q, hq, e⟩ => ⟨q, hq, Subtype.ext e⟩⟩
  rw [h]
  exact (hd.isLocalHomeomorph.isOpenMap s hs).preimage continuous_subtype_val

def unitRetract {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 :=
  ⟨(max 1 ‖u‖)⁻¹ • u, by
    have h : (0 : ℝ) < max 1 ‖u‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h.le,
      inv_mul_le_iff₀ h, mul_one]
    exact le_max_right _ _⟩

theorem continuous_unitRetract {m : ℕ} : Continuous (unitRetract (m := m)) := by
  refine Continuous.subtype_mk ?_ _
  exact ((continuous_const.max continuous_norm).inv₀ fun u =>
    (lt_of_lt_of_le one_pos (le_max_left _ _)).ne').smul continuous_id

theorem unitRetract_sphere {m : ℕ} (z : HandleSphere m) :
    unitRetract (z : EuclideanSpace ℝ (Fin m)) = sphereToBall z := by
  refine Subtype.ext ?_
  change (max 1 ‖(z : EuclideanSpace ℝ (Fin m))‖)⁻¹ • (z : EuclideanSpace ℝ (Fin m)) = z
  rw [mem_sphere_zero_iff_norm.1 z.2, max_self, inv_one, one_smul]

omit [Fintype ι] [DecidableEq ι] in
theorem HandleChart.hasMFDerivAt_chart (c : HandleChart P f i j)
    (τ : C(HandleSphere (k + 1) × F₁, handleDomain k)) (c₀ : F₁) {ρ : ℝ}
    (hτ : ∀ q, (τ q).1 = handleTube k c₀ ρ q) (a : HandleSphere (k + 1)) :
    HasMFDerivAt (tubeModel (k + 1) k) (manifoldModel (2 * k + 1))
      (fun q => (c.chart (τ q)).1.1) (a, 0)
      ((show (F₁ × F₂) →L[ℝ] V from mfderiv 𝓘(ℝ, F₁ × F₂) (manifoldModel (2 * k + 1))
        (fun q => (c.ambient q).1.1) (handleTube k c₀ ρ (a, 0))).comp (handleDeriv k ρ a 0)) := by
  have hmem : ∀ q, handleTube k c₀ ρ q ∈ handleDomain k := fun q => hτ q ▸ (τ q).2
  have hfun : (fun q => (c.chart (τ q)).1.1) =
      (fun p => (c.ambient p).1.1) ∘ handleTube k c₀ ρ := funext fun q => by
    change (c.chart (τ q)).1.1 = (c.ambient (handleTube k c₀ ρ q)).1.1
    rw [c.ambient_of_mem (hmem q)]
    exact congrArg (fun x => (c.chart x).1.1) (Subtype.ext (hτ q))
  rw [hfun]
  have h := ((c.isLocalDiffeomorphAt_ambient (hmem (a, 0))).mdifferentiableAt
    (by simp)).hasMFDerivAt
  exact h.comp (a, 0) (hasMFDerivAt_handleTube k c₀ ρ a 0)

def HandleChart.frameMap (c : HandleChart P f i j) (y : F₁) : (F₁ × F₁) →ₗ[ℝ] V × ℝ :=
  let d : (F₁ × F₂) →L[ℝ] V := mfderiv 𝓘(ℝ, F₁ × F₂) (manifoldModel (2 * k + 1))
    (fun q => (c.ambient q).1.1) (y, 0)
  let e : F₁ →L[ℝ] ℝ × F₂ := ((splitHead k : F₁ ≃L[ℝ] ℝ × F₂) : F₁ →L[ℝ] ℝ × F₂).comp
    (fderiv ℝ (handleFibre k) 0)
  let r : (F₁ × F₁) →L[ℝ] F₁ × ℝ := (reflectPair k (handleNormal k y) (handleStretch k y)).comp
    ((ContinuousLinearMap.fst ℝ F₁ F₁).prod
      ((ContinuousLinearMap.fst ℝ ℝ F₂).comp (e.comp (ContinuousLinearMap.snd ℝ F₁ F₁))))
  ((d.comp (((ContinuousLinearMap.fst ℝ F₁ ℝ).comp r).prod
    ((ContinuousLinearMap.snd ℝ ℝ F₂).comp (e.comp (ContinuousLinearMap.snd ℝ F₁ F₁))))).prod
      ((ContinuousLinearMap.snd ℝ F₁ ℝ).comp r)).toLinearMap

omit [Fintype ι] [DecidableEq ι] in
theorem HandleChart.frameMap_apply (c : HandleChart P f i j) (y h e : F₁) :
    c.frameMap y (h, e) =
      ((show (F₁ × F₂) →L[ℝ] V from mfderiv 𝓘(ℝ, F₁ × F₂) (manifoldModel (2 * k + 1))
          (fun q => (c.ambient q).1.1) (y, 0))
        ((reflectPair k (handleNormal k y) (handleStretch k y)
          (h, fderiv ℝ (handleFibre k) 0 e 0)).1,
          (splitHead k (fderiv ℝ (handleFibre k) 0 e)).2),
        (reflectPair k (handleNormal k y) (handleStretch k y)
          (h, fderiv ℝ (handleFibre k) 0 e 0)).2) := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem HandleChart.frameMap_boundary (c : HandleChart P f i j) {y : F₁}
    (a : HandleSphere (k + 1)) {ρ : ℝ} (hρ : ρ ≠ 0) (hn : handleNormal k y = a)
    (hs : handleStretch k y = ρ) (u : F₂) (r : ℝ) (e : F₁) :
    c.frameMap y (sphereTangent k a u + r • (a : F₁), e) =
      ((show (F₁ × F₂) →L[ℝ] V from mfderiv 𝓘(ℝ, F₁ × F₂) (manifoldModel (2 * k + 1))
          (fun q => (c.ambient q).1.1) (y, 0)) (handleDeriv k ρ a 0 (u, e)), r) := by
  rw [c.frameMap_apply, hn, hs, reflectPair_boundary k a hρ]
  have h0 : handleFibre k 0 0 = 0 := by rw [handleFibre_zero, PiLp.zero_apply]
  rw [handleDeriv_apply, h0, add_zero]

omit [Fintype ι] [DecidableEq ι] in
theorem HandleChart.bijective_frameMap (c : HandleChart P f i j) {y : F₁}
    (hy : (y, (0 : F₂)) ∈ handleDomain k) : Bijective (c.frameMap y) := by
  have hd := c.isLocalDiffeomorphAt_ambient hy
  have hdi : Injective (show (F₁ × F₂) →L[ℝ] V from mfderiv 𝓘(ℝ, F₁ × F₂)
      (manifoldModel (2 * k + 1)) (fun q => (c.ambient q).1.1) (y, 0)) := by
    have h := (hd.mfderivToContinuousLinearEquiv (by simp)).injective
    exact h
  have hi : Injective (c.frameMap y) := by
    refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
    obtain ⟨h, e⟩ := q
    rw [c.frameMap_apply] at hq
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hq
    have h₃ := hdi (h₁.trans (map_zero _).symm)
    obtain ⟨h₄, h₅⟩ := Prod.ext_iff.1 h₃
    have h₆ := injective_reflectPair k (handleNormal k y) (handleStretch_pos k y).ne'
      ((Prod.ext h₄ h₂ : reflectPair k (handleNormal k y) (handleStretch k y)
        (h, fderiv ℝ (handleFibre k) 0 e 0) = 0).trans (map_zero _).symm)
    obtain ⟨h₇, h₈⟩ := Prod.ext_iff.1 h₆
    have h₉ : fderiv ℝ (handleFibre k) 0 e = 0 := by
      refine (splitHead k).injective ?_
      rw [map_zero]
      exact Prod.ext h₈ h₅
    have he : e = 0 := injective_fderiv_handleFibre k 0 (by rw [h₉, map_zero])
    exact Prod.ext h₇ he
  have hr : Module.finrank ℝ (F₁ × F₁) = Module.finrank ℝ (V × ℝ) := by
    rw [Module.finrank_prod, Module.finrank_prod, finrank_euclideanSpace_fin,
      Module.finrank_fin_fun, Module.finrank_self]
    omega
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).1 hi⟩

omit [Fintype ι] [DecidableEq ι] in
theorem HandleChart.continuousOn_frameOut (c : HandleChart P f i j) {n : ℕ}
    (q : (F₁ × F₁) × (Fin ξ.amb → ℝ) × (Fin (P.stab + n) → ℝ)) {X : Type*} [TopologicalSpace X]
    {y : X → F₁} (hy : Continuous y) {S : Set X} (hS : ∀ x ∈ S, (y x, (0 : F₂)) ∈ handleDomain k) :
    ContinuousOn (fun x => frameOut P.framing (c.ambient (y x, 0)).1.1 (c.frameMap (y x)) q) S := by
  set ê : F₁ × F₂ → P.manifold := fun p => (c.ambient p).1.1 with hê
  set e : F₁ → ℝ × F₂ := fun v => splitHead k (fderiv ℝ (handleFibre k) 0 v) with he
  set r : X → F₁ × ℝ := fun x => reflectPair k (handleNormal k (y x)) (handleStretch k (y x))
    (q.1.1, (e q.1.2).1) with hr
  have hn := (continuous_handleNormal k).comp hy
  have hs := (continuous_handleStretch k).comp hy
  have hβ : Continuous fun x => reflectRate k (handleNormal k (y x)) (handleStretch k (y x))
      (q.1.1, (e q.1.2).1) := by
    simp only [reflectRate_apply]
    refine (continuous_const.div ((hn.norm.pow 2).add continuous_const) fun x => ?_).mul
      ((hs.mul (hn.inner continuous_const)).sub continuous_const)
    exact (by positivity : (0 : ℝ) < ‖handleNormal k (y x)‖ ^ 2 + 1).ne'
  have hrc : Continuous r := by
    simp only [hr, reflectPair_apply]
    exact ((hs.smul continuous_const).sub (hβ.smul hn)).prodMk
      ((hs.inv₀ fun x => (handleStretch_pos k (y x)).ne').mul (continuous_const.add hβ))
  have hêd : ContMDiffOn 𝓘(ℝ, F₁ × F₂) (manifoldModel (2 * k + 1)) ∞ ê (handleDomain k) :=
    fun p hp => (c.isLocalDiffeomorphAt_ambient hp).contMDiffAt.contMDiffWithinAt
  have htm := hêd.continuousOn_tangentMapWithin (by simp) (handleDomain k).isOpen.uniqueMDiffOn
  set v : X → TangentBundle 𝓘(ℝ, F₁ × F₂) (F₁ × F₂) := fun x =>
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F₁ × F₂)).symm ((y x, 0), ((r x).1, (e q.1.2).2))
    with hv
  have hvc : Continuous v :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F₁ × F₂)).symm.continuous.comp
      ((hy.prodMk continuous_const).prodMk (hrc.fst.prodMk continuous_const))
  have h₁ : ContinuousOn (fun x => tangentMapWithin 𝓘(ℝ, F₁ × F₂) (manifoldModel (2 * k + 1)) ê
      (handleDomain k) (v x)) S :=
    htm.comp hvc.continuousOn fun x hx => hS x hx
  have h₂ := P.framing.continuous.comp_continuousOn (h₁.prodMk (continuous_const
    (y := (q.2.1, fun l => q.2.2 (Fin.castAdd n l))) : Continuous fun _ : X => _).continuousOn)
  have h₃ : ContinuousOn (fun x => (show (V × (Fin ξ.amb → ℝ) × (Fin P.stab → ℝ)) →L[ℝ]
      V × (Fin ξ.rank → ℝ) × (Fin P.stab → ℝ) from P.framing.toFun (ê (y x, 0)))
        ((c.frameMap (y x) q.1).1, q.2.1, fun l => q.2.2 (Fin.castAdd n l))) S := by
    refine h₂.congr fun x hx => ?_
    have hd : tangentMapWithin 𝓘(ℝ, F₁ × F₂) (manifoldModel (2 * k + 1)) ê (handleDomain k) (v x) =
        tangentMap 𝓘(ℝ, F₁ × F₂) (manifoldModel (2 * k + 1)) ê (v x) := by
      unfold tangentMapWithin tangentMap
      rw [mfderivWithin_of_isOpen (handleDomain k).isOpen (show (v x).proj ∈ handleDomain k from hS x hx)]
    change _ = P.framing.toFun (tangentMapWithin _ _ ê (handleDomain k) (v x)).proj
      ((tangentMapWithin _ _ ê (handleDomain k) (v x)).2, _)
    rw [hd]
    rfl
  have h₄ : Continuous fun x => (c.frameMap (y x) q.1).2 := hrc.snd
  have h₅ : Continuous fun p : (V × (Fin ξ.rank → ℝ) × (Fin P.stab → ℝ)) × ℝ =>
      ((p.1.1, p.1.2.1, Fin.append (Fin.snoc (α := fun _ => ℝ) p.1.2.2 p.2)
        fun l => q.2.2 (Fin.natAdd P.stab l)) :
          V × (Fin ξ.rank → ℝ) × (Fin (P.stab + 1 + n) → ℝ)) := by
    refine continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk (continuous_pi fun l => ?_))
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · simp only [Fin.append_left]
      refine Fin.lastCases ?_ (fun l => ?_) l
      · simp only [Fin.snoc_last]
        exact continuous_snd
      · simp only [Fin.snoc_castSucc]
        exact (continuous_apply l).comp continuous_fst.snd.snd
    · simp only [Fin.append_right]
      exact continuous_const
  exact h₅.comp_continuousOn (h₃.prodMk h₄.continuousOn)

omit [Fintype ι] [DecidableEq ι] in
theorem HandleChart.padOut_eq_frameOut (c : HandleChart P f i j) {l : ι}
    (τ : C(HandleSphere (k + 1) × F₁, handleDomain k)) (hτf : f l = c.chart.comp τ) (c₀ : F₁)
    (hτ : ∀ q, (τ q).1 = handleTube k c₀ 1 q)
    (hn : ∀ a : HandleSphere (k + 1), handleNormal k (c₀ + (a : F₁)) = a ∧
      handleStretch k (c₀ + (a : F₁)) = 1)
    {m n : ℕ} (hm : m ≤ n)
    (Φ : closedBall (0 : F₁) 1 →
      (((F₁ × F₁) × (Fin ξ.amb → ℝ) × (Fin (P.stab + m) → ℝ)) →L[ℝ]
        V × (Fin ξ.rank → ℝ) × (Fin (P.stab + 1 + m) → ℝ)))
    (hΦ : ∀ (z : HandleSphere (k + 1)) (v : F₂) (r : ℝ) (e : F₁) (w : Fin ξ.amb → ℝ)
        (cc : Fin (P.stab + m) → ℝ),
      let y := P.framing.toFun (f l (z, 0)).1.1
        (mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) (fun p => (f l p).1.1) (z, 0)
          (v, e), w, fun t => cc (Fin.castAdd m t))
      Φ (sphereToBall z) ((sphereTangent k z v + r • (z : F₁), e), w, cc) =
        (y.1, y.2.1, appendStab (P.stab + 1) m
          (Fin.snoc (α := fun _ => ℝ) y.2.2 r, fun t => cc (Fin.natAdd P.stab t))))
    (z : HandleSphere (k + 1)) :
    padOut (n := n) hm (Φ (sphereToBall z)).toLinearMap =
      frameOut P.framing (c.ambient (c₀ + (z : F₁), 0)).1.1 (c.frameMap (c₀ + (z : F₁))) := by
  refine LinearMap.ext fun q => ?_
  obtain ⟨⟨h, e⟩, w, cc⟩ := q
  obtain ⟨v, hv⟩ := sphere_decomposition k z h
  generalize ⟪(z : F₁), h⟫ = r at hv
  subst hv
  have hy : (c₀ + (z : F₁), (0 : F₂)) = handleTube k c₀ 1 (z, 0) := by
    rw [handleTube_zero, one_smul]
  have hmem : handleTube k c₀ 1 (z, 0) ∈ handleDomain k := hτ (z, 0) ▸ (τ (z, 0)).2
  have hbase : (f l (z, 0)).1.1 = (c.ambient (c₀ + (z : F₁), 0)).1.1 := by
    rw [hy, c.ambient_of_mem hmem, hτf]
    exact congrArg (fun x => (c.chart x).1.1) (Subtype.ext (hτ (z, 0)))
  have hder : mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) (fun p => (f l p).1.1)
      (z, 0) = (show (F₁ × F₂) →L[ℝ] V from mfderiv 𝓘(ℝ, F₁ × F₂) (manifoldModel (2 * k + 1))
        (fun q => (c.ambient q).1.1) (c₀ + (z : F₁), 0)).comp (handleDeriv k 1 z 0) := by
    rw [hτf, hy]
    exact (c.hasMFDerivAt_chart τ c₀ hτ z).mfderiv
  have key := hΦ z v r e w fun t => cc (Fin.castLE (by omega : P.stab + m ≤ P.stab + n) t)
  dsimp only at key
  rw [hbase, hder] at key
  have hT := c.frameMap_boundary (y := c₀ + (z : F₁)) z one_ne_zero (hn z).1 (hn z).2 v r e
  rw [padOut_apply]
  dsimp only
  change _ = frameOut P.framing _ (c.frameMap (c₀ + (z : F₁)))
    ((sphereTangent k z v + r • (z : F₁), e), w, cc)
  rw [frameOut_apply, hT]
  dsimp only
  change (let y := Φ (sphereToBall z) ((sphereTangent k z v + r • (z : F₁), e), w,
    fun t => cc (Fin.castLE (by omega : P.stab + m ≤ P.stab + n) t));
    ((y.1, y.2.1, fun t : Fin (P.stab + 1 + n) =>
      if ht : (t : ℕ) < P.stab + 1 + m then y.2.2 ⟨t, ht⟩ else cc ⟨(t : ℕ) - 1, by omega⟩) :
        V × (Fin ξ.rank → ℝ) × (Fin (P.stab + 1 + n) → ℝ))) = _
  rw [key]
  dsimp only
  refine Prod.ext rfl (Prod.ext rfl (funext fun t => ?_))
  dsimp only
  rw [appendStab_apply]
  refine Fin.addCases (fun t => ?_) (fun t => ?_) t
  · have ht : ((Fin.castAdd n t : Fin (P.stab + 1 + n)) : ℕ) < P.stab + 1 + m := by
      rw [Fin.val_castAdd]
      omega
    rw [dite_eq_left ht, Fin.append_left]
    have e₁ : (⟨(Fin.castAdd n t : Fin (P.stab + 1 + n)), ht⟩ : Fin (P.stab + 1 + m)) =
        Fin.castAdd m t := Fin.ext rfl
    rw [e₁, Fin.append_left]
    rfl
  · rw [Fin.append_right]
    by_cases ht : (t : ℕ) < m
    · have ht' : ((Fin.natAdd (P.stab + 1) t : Fin (P.stab + 1 + n)) : ℕ) < P.stab + 1 + m := by
        rw [Fin.val_natAdd]
        omega
      rw [dite_eq_left ht']
      have e₁ : (⟨(Fin.natAdd (P.stab + 1) t : Fin (P.stab + 1 + n)), ht'⟩ :
          Fin (P.stab + 1 + m)) = Fin.natAdd (P.stab + 1) ⟨t, ht⟩ := Fin.ext rfl
      rw [e₁, Fin.append_right]
      exact congrArg cc (Fin.ext rfl)
    · have ht' : ¬((Fin.natAdd (P.stab + 1) t : Fin (P.stab + 1 + n)) : ℕ) < P.stab + 1 + m := by
        rw [Fin.val_natAdd]
        omega
      rw [dite_eq_right ht']
      refine congrArg cc (Fin.ext ?_)
      change P.stab + 1 + (t : ℕ) - 1 = P.stab + t
      omega

omit [Fintype ι] [DecidableEq ι] in
theorem HandleChart.framingExtends_sum (c : HandleChart P f i j) (hf : P.IsTubeSystem f) :
    ∃ β : SphereDatum P.map (k + 1),
      (∀ x, β.sphere x = (c.chart (outerTube k (x, 0))).1.1) ∧
        FramingExtendsIn P.framing (fun p => (c.chart (outerTube k p)).1.1) β.disc := by
  obtain ⟨β₁, hβ₁, m₁, Φ₁, hc₁, hp₁, hb₁, he₁⟩ := (hf.framed i).framed
  obtain ⟨β₂, hβ₂, m₂, Φ₂, hc₂, hp₂, hb₂, he₂⟩ := (hf.framed j).framed
  set n := max m₁ m₂ with hn
  have hm₁ : m₁ ≤ n := le_max_left _ _
  have hm₂ : m₂ ≤ n := le_max_right _ _
  set cc := handleCenter k with hcc
  let B : Set F₁ := closedBall (0 : F₁) 1
  set u : B → ℝ := fun x => ‖(6 : ℝ) • x.1 - cc‖ with hu
  set v : B → ℝ := fun x => ‖(6 : ℝ) • x.1 + cc‖ with hv
  have huc : Continuous u := ((continuous_subtype_val.const_smul (6 : ℝ)).sub continuous_const).norm
  have hvc : Continuous v := ((continuous_subtype_val.const_smul (6 : ℝ)).add continuous_const).norm
  have huv : ∀ x, u x ≤ 1 → 1 < v x := by
    intro x hx
    change ‖(6 : ℝ) • x.1 + cc‖ > 1
    change ‖(6 : ℝ) • x.1 - cc‖ ≤ 1 at hx
    have h := norm_sub_le_norm_sub_add_norm_sub cc ((6 : ℝ) • x.1) (-cc)
    rw [sub_neg_eq_add, sub_neg_eq_add, ← two_smul ℝ cc, norm_smul, norm_handleCenter,
      norm_sub_rev cc, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
    linarith
  have hdom : ∀ x : B, 1 ≤ u x → 1 ≤ v x → ((6 : ℝ) • x.1, (0 : F₂)) ∈ handleDomain k := by
    intro x h₁ h₂
    have hx : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
    change 1 ≤ ‖(6 : ℝ) • x.1 - cc‖ at h₁
    change 1 ≤ ‖(6 : ℝ) • x.1 + cc‖ at h₂
    refine ⟨?_, lt_of_lt_of_le (by norm_num) h₁, lt_of_lt_of_le (by norm_num) h₂⟩
    change ‖(6 : ℝ) • x.1‖ < 7
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
    linarith
  have hsub : ∀ x : B, u x = 1 → ∃ z : HandleSphere (k + 1), (6 : ℝ) • x.1 - cc = z ∧
      (6 : ℝ) • x.1 = cc + (z : F₁) := fun x hx =>
    ⟨⟨_, mem_sphere_zero_iff_norm.2 hx⟩, rfl, (add_sub_cancel _ _).symm⟩
  have hadd : ∀ x : B, v x = 1 → ∃ z : HandleSphere (k + 1), (6 : ℝ) • x.1 + cc = z ∧
      (6 : ℝ) • x.1 = -cc + (z : F₁) := fun x hx =>
    ⟨⟨_, mem_sphere_zero_iff_norm.2 hx⟩, rfl, by
      change (6 : ℝ) • x.1 = -cc + ((6 : ℝ) • x.1 + cc)
      abel⟩
  set a : B → Y := fun x => β₁.disc (unitRetract ((6 : ℝ) • x.1 - cc)) with ha
  set b : B → Y := fun x => β₂.disc (unitRetract ((6 : ℝ) • x.1 + cc)) with hb
  set d : B → Y := fun x => P.map (c.ambient ((6 : ℝ) • x.1, 0)).1.1 with hd
  have hac : Continuous a := β₁.disc.continuous.comp (continuous_unitRetract.comp
    ((continuous_subtype_val.const_smul (6 : ℝ)).sub continuous_const))
  have hbc : Continuous b := β₂.disc.continuous.comp (continuous_unitRetract.comp
    ((continuous_subtype_val.const_smul (6 : ℝ)).add continuous_const))
  have hdc : ContinuousOn d {x | 1 ≤ u x ∧ 1 ≤ v x} := by
    refine P.map.continuous.comp_continuousOn fun x hx => ?_
    have h := (c.isLocalDiffeomorphAt_ambient (hdom x hx.1 hx.2)).contMDiffAt.continuousAt
    exact (ContinuousAt.comp (g := fun p => (c.ambient p).1.1)
      (f := fun x : B => ((6 : ℝ) • x.1, (0 : F₂))) h
      ((continuous_subtype_val.const_smul (6 : ℝ)).prodMk continuous_const).continuousAt)
        |>.continuousWithinAt
  have had : ∀ x, u x = 1 → a x = d x := by
    intro x hx
    obtain ⟨z, h₁, h₂⟩ := hsub x hx
    change β₁.disc (unitRetract ((6 : ℝ) • x.1 - cc)) = P.map (c.ambient ((6 : ℝ) • x.1, 0)).1.1
    rw [h₁, unitRetract_sphere, β₁.disc_sphere, hβ₁, h₂]
    have hy : (cc + (z : F₁), (0 : F₂)) = handleTube k cc 1 (z, 0) := by
      rw [handleTube_zero, one_smul]
    rw [hy, c.ambient_of_mem (handleTube_left_mem k (z, 0)), c.left]
    rfl
  have hbd : ∀ x, v x = 1 → b x = d x := by
    intro x hx
    obtain ⟨z, h₁, h₂⟩ := hadd x hx
    change β₂.disc (unitRetract ((6 : ℝ) • x.1 + cc)) = P.map (c.ambient ((6 : ℝ) • x.1, 0)).1.1
    rw [h₁, unitRetract_sphere, β₂.disc_sphere, hβ₂, h₂]
    have hy : (-cc + (z : F₁), (0 : F₂)) = handleTube k (-cc) 1 (z, 0) := by
      rw [handleTube_zero, one_smul]
    rw [hy, c.ambient_of_mem (handleTube_right_mem k (z, 0)), c.right]
    rfl
  let disc : C(B, Y) := ⟨fun x => if u x ≤ 1 then a x else if v x ≤ 1 then b x else d x,
    continuous_glue_three huc hvc hac hbc hdc huv had hbd⟩
  have houter : ∀ z : HandleSphere (k + 1),
      ¬u (sphereToBall z) ≤ 1 ∧ ¬v (sphereToBall z) ≤ 1 := by
    intro z
    have hz : ‖(6 : ℝ) • (z : F₁)‖ = 6 := by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 z.2, Real.norm_of_nonneg
        (by norm_num : (0 : ℝ) ≤ 6), mul_one]
    have h₁ := norm_sub_norm_le ((6 : ℝ) • (z : F₁)) cc
    have h₂ := norm_sub_norm_le ((6 : ℝ) • (z : F₁)) (-cc)
    rw [norm_neg, sub_neg_eq_add] at h₂
    rw [hz, hcc, norm_handleCenter] at h₁ h₂
    constructor
    · change ¬‖(6 : ℝ) • (z : F₁) - cc‖ ≤ 1
      rw [hcc]
      linarith
    · change ¬‖(6 : ℝ) • (z : F₁) + cc‖ ≤ 1
      rw [hcc]
      linarith
  have hsph : ∀ z : HandleSphere (k + 1), disc (sphereToBall z) =
      P.map (c.chart (outerTube k (z, 0))).1.1 := by
    intro z
    have h : disc (sphereToBall z) = d (sphereToBall z) := by
      change (if u (sphereToBall z) ≤ 1 then a (sphereToBall z)
        else if v (sphereToBall z) ≤ 1 then b (sphereToBall z) else d (sphereToBall z)) = _
      rw [ite_eq_right (houter z).1, ite_eq_right (houter z).2]
    rw [h]
    change P.map (c.ambient ((6 : ℝ) • (z : F₁), 0)).1.1 = _
    have hy : ((6 : ℝ) • (z : F₁), (0 : F₂)) = handleTube k 0 6 (z, 0) := by
      rw [handleTube_zero, zero_add]
    rw [hy, c.ambient_of_mem (handleTube_outer_mem k (z, 0))]
    rfl
  let outer : C(HandleSphere (k + 1), P.manifold) :=
    ⟨fun z => (c.chart (outerTube k (z, 0))).1.1,
      continuous_fst.comp (continuous_subtype_val.comp (c.chart.continuous.comp
        ((outerTube k).continuous.comp (continuous_id.prodMk continuous_const))))⟩
  set L₁ : B → (((F₁ × F₁) × (Fin ξ.amb → ℝ) × (Fin (P.stab + n) → ℝ)) →ₗ[ℝ]
      V × (Fin ξ.rank → ℝ) × (Fin (P.stab + 1 + n) → ℝ)) := fun x =>
    padOut hm₁ (Φ₁ (unitRetract ((6 : ℝ) • x.1 - cc))).toLinearMap with hL₁
  set L₂ : B → (((F₁ × F₁) × (Fin ξ.amb → ℝ) × (Fin (P.stab + n) → ℝ)) →ₗ[ℝ]
      V × (Fin ξ.rank → ℝ) × (Fin (P.stab + 1 + n) → ℝ)) := fun x =>
    padOut hm₂ (Φ₂ (unitRetract ((6 : ℝ) • x.1 + cc))).toLinearMap with hL₂
  set L₃ : B → (((F₁ × F₁) × (Fin ξ.amb → ℝ) × (Fin (P.stab + n) → ℝ)) →ₗ[ℝ]
      V × (Fin ξ.rank → ℝ) × (Fin (P.stab + 1 + n) → ℝ)) := fun x =>
    frameOut P.framing (c.ambient ((6 : ℝ) • x.1, 0)).1.1 (c.frameMap ((6 : ℝ) • x.1)) with hL₃
  set Φ : B → (((F₁ × F₁) × (Fin ξ.amb → ℝ) × (Fin (P.stab + n) → ℝ)) →L[ℝ]
      V × (Fin ξ.rank → ℝ) × (Fin (P.stab + 1 + n) → ℝ)) := fun x =>
    LinearMap.toContinuousLinearMap
      (if u x ≤ 1 then L₁ x else if v x ≤ 1 then L₂ x else L₃ x) with hΦ
  have hΦq : ∀ x q, Φ x q = if u x ≤ 1 then L₁ x q else if v x ≤ 1 then L₂ x q else L₃ x q := by
    intro x q
    change (if u x ≤ 1 then L₁ x else if v x ≤ 1 then L₂ x else L₃ x) q = _
    split_ifs <;> rfl
  have pad : ∀ (m : ℕ) (hm : m ≤ n) (Ψ : closedBall (0 : F₁) 1 →
      (((F₁ × F₁) × (Fin ξ.amb → ℝ) × (Fin (P.stab + m) → ℝ)) →L[ℝ]
        V × (Fin ξ.rank → ℝ) × (Fin (P.stab + 1 + m) → ℝ))), Continuous Ψ →
      ∀ (y : B → F₁), Continuous y → ∀ q,
        Continuous fun x => padOut (n := n) hm (Ψ (unitRetract (y x))).toLinearMap q := by
    intro m hm Ψ hΨ y hy q
    obtain ⟨h, w, c'⟩ := q
    have h₁ : Continuous fun x => Ψ (unitRetract (y x))
        (h, w, fun l => c' (Fin.castLE (by omega : P.stab + m ≤ P.stab + n) l)) :=
      (hΨ.comp (continuous_unitRetract.comp hy)).clm_apply continuous_const
    refine h₁.fst.prodMk (h₁.snd.fst.prodMk (continuous_pi fun l => ?_))
    by_cases hl : (l : ℕ) < P.stab + 1 + m
    · simp only [hl, dite_true]
      exact (continuous_apply _).comp h₁.snd.snd
    · simp only [hl, dite_false]
      exact continuous_const
  have hΦc : Continuous Φ := by
    refine continuous_clm_apply.2 fun q => ?_
    have e : (fun x => Φ x q) =
        fun x => if u x ≤ 1 then L₁ x q else if v x ≤ 1 then L₂ x q else L₃ x q :=
      funext fun x => hΦq x q
    rw [e]
    refine continuous_glue_three huc hvc
      (pad m₁ hm₁ Φ₁ hc₁ _ ((continuous_subtype_val.const_smul (6 : ℝ)).sub continuous_const) q)
      (pad m₂ hm₂ Φ₂ hc₂ _ ((continuous_subtype_val.const_smul (6 : ℝ)).add continuous_const) q)
      (c.continuousOn_frameOut q (continuous_subtype_val.const_smul (6 : ℝ))
        fun x hx => hdom x hx.1 hx.2) huv (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨z, h₁, h₂⟩ := hsub x hx
      refine LinearMap.congr_fun ?_ q
      change padOut hm₁ (Φ₁ (unitRetract ((6 : ℝ) • x.1 - cc))).toLinearMap =
        frameOut P.framing (c.ambient ((6 : ℝ) • x.1, 0)).1.1 (c.frameMap ((6 : ℝ) • x.1))
      rw [h₁, unitRetract_sphere, h₂]
      exact c.padOut_eq_frameOut (leftTube k) c.left cc (fun _ => rfl) (handle_left_field k) hm₁
        Φ₁ he₁ z
    · obtain ⟨z, h₁, h₂⟩ := hadd x hx
      refine LinearMap.congr_fun ?_ q
      change padOut hm₂ (Φ₂ (unitRetract ((6 : ℝ) • x.1 + cc))).toLinearMap =
        frameOut P.framing (c.ambient ((6 : ℝ) • x.1, 0)).1.1 (c.frameMap ((6 : ℝ) • x.1))
      rw [h₁, unitRetract_sphere, h₂]
      exact c.padOut_eq_frameOut (rightTube k) c.right (-cc) (fun _ => rfl) (handle_right_field k)
        hm₂ Φ₂ he₂ z
  refine ⟨⟨outer, disc, hsph⟩, fun _ => rfl, n, Φ, hΦc, fun x h w c' => ?_, fun x => ?_,
    fun z v' r e w c' => ?_⟩
  · change Φ x (h, ξ.proj (disc x) w, c') = Φ x (h, w, c')
    rw [hΦq, hΦq]
    by_cases hux : u x ≤ 1
    · have hdx : disc x = a x := ite_eq_left hux
      rw [ite_eq_left hux, ite_eq_left hux, hdx]
      change padOut hm₁ (Φ₁ _).toLinearMap (h, ξ.proj (a x) w, c') =
        padOut hm₁ (Φ₁ _).toLinearMap (h, w, c')
      have e : Φ₁ (unitRetract ((6 : ℝ) • x.1 - cc))
          (h, ξ.proj (a x) w, fun l => c' (Fin.castLE (by omega : P.stab + m₁ ≤ P.stab + n) l)) =
          Φ₁ (unitRetract ((6 : ℝ) • x.1 - cc))
            (h, w, fun l => c' (Fin.castLE (by omega : P.stab + m₁ ≤ P.stab + n) l)) :=
        hp₁ _ h w _
      exact congrArg (fun y : V × (Fin ξ.rank → ℝ) × (Fin (P.stab + 1 + m₁) → ℝ) =>
        ((y.1, y.2.1, fun t : Fin (P.stab + 1 + n) =>
          if ht : (t : ℕ) < P.stab + 1 + m₁ then y.2.2 ⟨t, ht⟩ else c' ⟨(t : ℕ) - 1, by omega⟩) :
            V × (Fin ξ.rank → ℝ) × (Fin (P.stab + 1 + n) → ℝ))) e
    · by_cases hvx : v x ≤ 1
      · have hdx : disc x = b x := (ite_eq_right hux).trans (ite_eq_left hvx)
        rw [ite_eq_right hux, ite_eq_right hux, ite_eq_left hvx, ite_eq_left hvx, hdx]
        change padOut hm₂ (Φ₂ _).toLinearMap (h, ξ.proj (b x) w, c') =
          padOut hm₂ (Φ₂ _).toLinearMap (h, w, c')
        have e : Φ₂ (unitRetract ((6 : ℝ) • x.1 + cc))
            (h, ξ.proj (b x) w, fun l => c' (Fin.castLE (by omega : P.stab + m₂ ≤ P.stab + n) l)) =
            Φ₂ (unitRetract ((6 : ℝ) • x.1 + cc))
              (h, w, fun l => c' (Fin.castLE (by omega : P.stab + m₂ ≤ P.stab + n) l)) :=
          hp₂ _ h w _
        exact congrArg (fun y : V × (Fin ξ.rank → ℝ) × (Fin (P.stab + 1 + m₂) → ℝ) =>
          ((y.1, y.2.1, fun t : Fin (P.stab + 1 + n) =>
            if ht : (t : ℕ) < P.stab + 1 + m₂ then y.2.2 ⟨t, ht⟩ else c' ⟨(t : ℕ) - 1, by omega⟩) :
              V × (Fin ξ.rank → ℝ) × (Fin (P.stab + 1 + n) → ℝ))) e
      · have hdx : disc x = d x := (ite_eq_right hux).trans (ite_eq_right hvx)
        rw [ite_eq_right hux, ite_eq_right hux, ite_eq_right hvx, ite_eq_right hvx, hdx]
        exact frameOut_proj P.framing _ _ h w c'
  · have e : ⇑(Φ x) = ⇑(if u x ≤ 1 then L₁ x else if v x ≤ 1 then L₂ x else L₃ x) := rfl
    change BijOn (Φ x) {p | ξ.proj (disc x) p.2.1 = p.2.1} univ
    rw [e]
    by_cases hux : u x ≤ 1
    · have hdx : disc x = a x := ite_eq_left hux
      rw [ite_eq_left hux, hdx]
      exact bijOn_padOut hm₁ _ (fun w => ξ.proj (a x) w = w)
        (hb₁ (unitRetract ((6 : ℝ) • x.1 - cc)))
    · by_cases hvx : v x ≤ 1
      · have hdx : disc x = b x := (ite_eq_right hux).trans (ite_eq_left hvx)
        rw [ite_eq_right hux, ite_eq_left hvx, hdx]
        exact bijOn_padOut hm₂ _ (fun w => ξ.proj (b x) w = w)
          (hb₂ (unitRetract ((6 : ℝ) • x.1 + cc)))
      · have hdx : disc x = d x := (ite_eq_right hux).trans (ite_eq_right hvx)
        rw [ite_eq_right hux, ite_eq_right hvx, hdx]
        exact bijOn_frameOut P.framing _ _
          (c.bijective_frameMap (hdom x (le_of_not_ge hux) (le_of_not_ge hvx)))
  · have hz : Φ (sphereToBall z) = LinearMap.toContinuousLinearMap (L₃ (sphereToBall z)) := by
      change LinearMap.toContinuousLinearMap (if u (sphereToBall z) ≤ 1 then L₁ (sphereToBall z)
        else if v (sphereToBall z) ≤ 1 then L₂ (sphereToBall z) else L₃ (sphereToBall z)) = _
      rw [ite_eq_right (houter z).1, ite_eq_right (houter z).2]
    have hy : ((6 : ℝ) • (z : F₁), (0 : F₂)) = handleTube k 0 6 (z, 0) := by
      rw [handleTube_zero, zero_add]
    have hbase : (c.chart (outerTube k (z, 0))).1.1 = (c.ambient ((6 : ℝ) • (z : F₁), 0)).1.1 := by
      rw [hy, c.ambient_of_mem (handleTube_outer_mem k (z, 0))]
      rfl
    have hder : mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1))
        (fun p => (c.chart (outerTube k p)).1.1) (z, 0) =
          (show (F₁ × F₂) →L[ℝ] V from mfderiv 𝓘(ℝ, F₁ × F₂) (manifoldModel (2 * k + 1))
            (fun q => (c.ambient q).1.1) ((6 : ℝ) • (z : F₁), 0)).comp (handleDeriv k 6 z 0) := by
      rw [hy]
      exact (c.hasMFDerivAt_chart (outerTube k) 0 (fun _ => rfl) z).mfderiv
    have hT := c.frameMap_boundary (y := (6 : ℝ) • (z : F₁)) z (by norm_num : (6 : ℝ) ≠ 0)
      (handle_outer_field k z).1 (handle_outer_field k z).2 v' r e
    dsimp only
    rw [hz, hbase, hder]
    change L₃ (sphereToBall z) ((sphereTangent k z v' + r • (z : F₁), e), w, c') = _
    change frameOut P.framing (c.ambient ((6 : ℝ) • (z : F₁), 0)).1.1
      (c.frameMap ((6 : ℝ) • (z : F₁))) ((sphereTangent k z v' + r • (z : F₁), e), w, c') = _
    rw [frameOut_apply, hT]
    dsimp only
    rw [appendStab_apply]
    rfl

omit [Fintype ι] in
theorem HandleChart.isTubeSystem_sum (hk : 2 ≤ k) (c : HandleChart P f i j)
    (hf : P.IsTubeSystem f) (h : i ≠ j) : P.IsTubeSystem c.sum := by
  have hg : c.sum j = c.chart.comp (outerTube k) := update_self _ _ _
  have ho : ∀ l, l ≠ j → c.sum l = f l := fun l hl => update_of_ne hl _ _
  have framed : IsFramedTube P.framing P.degreeOne.orientation (oddCoordinates k)
      (c.chart.comp (outerTube k)) := by
    refine ⟨⟨c.isSmoothOpenEmbedding.isOpenEmbedding.comp isOpenEmbedding_outerTube,
      fun p => ?_⟩, fun p => c.isInteriorPoint _, c.framingExtends_sum hf,
      c.tubeSign_sum (by omega) hf⟩
    have he : (fun q => ((c.chart.comp (outerTube k)) q).1.1) =
        (fun x => (c.ambient x).1.1) ∘ handleTube k 0 6 := funext fun q => by
      change (c.chart (outerTube k q)).1.1 = (c.ambient (handleTube k 0 6 q)).1.1
      rw [c.ambient_of_mem (handleTube_outer_mem k q)]
      rfl
    rw [he]
    exact IsLocalDiffeomorphAt.comp
      (hf := isLocalDiffeomorph_handleTube k 0 (by norm_num : (1 : ℝ) ≤ 6) p)
      (hg := c.isLocalDiffeomorphAt_ambient (handleTube_outer_mem k p))
  have out : ∀ l, l ≠ j → Disjoint (range fun p => (c.chart (outerTube k p)).1.1)
      (range fun p => (f l p).1.1) := by
    intro l hl
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, hq⟩ := hx'
    by_cases hli : l = i
    · subst hli
      rw [c.left] at hq
      have he := congrArg Subtype.val (c.isSmoothOpenEmbedding.isOpenEmbedding.injective hq)
      change handleTube k (handleCenter k) 1 q = handleTube k 0 6 p at he
      have h₁ := norm_handleTube_sub k 0 (by norm_num : (1 : ℝ) ≤ 6) p
      have h₂ := norm_handleTube_sub k (handleCenter k) le_rfl q
      rw [sub_zero] at h₁
      rw [he] at h₂
      have h₃ := norm_le_norm_sub_add (handleTube k 0 6 p).1 (handleCenter k)
      rw [norm_handleCenter] at h₃
      have h₄ := abs_lt.1 (abs_handleHeight_lt k p.2)
      have h₅ := abs_lt.1 (abs_handleHeight_lt k q.2)
      linarith [h₄.1, h₅.2]
    · exact c.avoid l hli hl _ q hq.symm
  refine ⟨fun l => ?_, fun a b hab => ?_⟩
  · by_cases hl : l = j
    · rw [hl, hg]
      exact framed
    · rw [ho l hl]
      exact hf.framed l
  · change Disjoint (range fun p => (c.sum a p).1.1) (range fun p => (c.sum b p).1.1)
    by_cases ha : a = j
    · have hb : b ≠ j := fun hb => hab (ha.trans hb.symm)
      rw [ha, hg, ho b hb]
      exact out b hb
    · by_cases hb : b = j
      · rw [hb, hg, ho a ha]
        exact (out a ha).symm
      · rw [ho a ha, ho b hb]
        exact hf.disjoint hab

end Sum

end Novikov.WallSurgery.Odd
