module

public import Novikov.TopologicalBordism.TwistedRealization
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

open CategoryTheory Opposite Set Topology Convexity

namespace Novikov

instance (n : SimplexCategory) : T2Space (Delta n) :=
  (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n.len + 1))).t2Space

def simplexOfWeights {n : ℕ} (f : Fin n → ℝ) (h0 : ∀ i, 0 ≤ f i) (h1 : ∑ i, f i = 1) :
    StdSimplex ℝ (Fin n) :=
  ⟨Finsupp.equivFunOnFinite.symm f, fun i => h0 i, by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact h1⟩

theorem continuous_weight {n : ℕ} (i : Fin n) :
    Continuous fun t : StdSimplex ℝ (Fin n) => t.weights i :=
  (continuous_apply i).comp
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin n)).continuous

theorem continuous_to_simplex {X : Type*} [TopologicalSpace X] {n : ℕ}
    (f : X → StdSimplex ℝ (Fin n)) (h : ∀ i, Continuous fun x => (f x).weights i) :
    Continuous f :=
  (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin n)).continuous_iff.mpr (continuous_pi h)

theorem deltaMap_weight {m n : SimplexCategory} (α : m ⟶ n) (t : Delta m) (j : Fin (n.len + 1)) :
    (deltaMap α t).weights j = ∑ i, if α i = j then t.weights i else 0 := by
  classical
  change (t.weights.mapDomain α) j = _
  rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (fun _ => Finsupp.single_zero _),
    Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun i _ => Finsupp.single_apply

theorem deltaMap_weight_pos {m n : SimplexCategory} (α : m ⟶ n) (t : Delta m)
    (j : Fin (n.len + 1)) :
    0 < (deltaMap α t).weights j ↔ ∃ i, α i = j ∧ 0 < t.weights i := by
  classical
  rw [deltaMap_weight]
  constructor
  · intro h
    by_contra hne
    refine h.ne' (Finset.sum_eq_zero fun i _ => ?_)
    split_ifs with hi
    · exact le_antisymm (not_lt.mp fun hp => hne ⟨i, hi, hp⟩) (t.weights_nonneg i)
    · rfl
  · rintro ⟨i, hi, hp⟩
    refine Finset.sum_pos' (fun a _ => ?_) ⟨i, Finset.mem_univ _, by rwa [ite_eq_left hi]⟩
    split_ifs
    exacts [t.weights_nonneg a, le_rfl]

theorem deltaMap_injective {m n : SimplexCategory} (α : m ⟶ n) (h : Function.Injective α) :
    Function.Injective (deltaMap α) := fun a b hab => by
  refine StdSimplex.ext (Finsupp.mapDomain_injective h ?_)
  exact congrArg StdSimplex.weights hab

theorem exists_face {n : SimplexCategory} (t : Delta n) :
    ∃ (p : ℕ) (δ : SimplexCategory.mk p ⟶ n) (t' : Delta (SimplexCategory.mk p)),
      Function.Injective δ ∧ (∀ i, 0 < t'.weights i) ∧ deltaMap δ t' = t := by
  classical
  let P : Finset (Fin (n.len + 1)) := Finset.univ.filter fun i => 0 < t.weights i
  have hP : P.Nonempty := by
    by_contra h
    have h0 : ∀ i, t.weights i = 0 := fun i =>
      le_antisymm (not_lt.mp fun hi => h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
        (t.weights_nonneg i)
    have hs := t.total_of_fintype
    rw [Finset.sum_eq_zero fun i _ => h0 i] at hs
    exact zero_ne_one hs
  have hc : P.card = (P.card - 1) + 1 := by
    have := hP.card_pos
    omega
  let e := P.orderEmbOfFin hc
  have hmem (i) : 0 < t.weights (e i) := (Finset.mem_filter.mp (P.orderEmbOfFin_mem hc i)).2
  have hsum : ∑ i, t.weights (e i) = 1 := by
    have h₁ : ∑ i, t.weights (e i) = ∑ j ∈ P, t.weights j := by
      conv_rhs => rw [← Finset.image_orderEmbOfFin_univ P hc]
      rw [Finset.sum_image fun a _ b _ h => e.injective h]
    have h₂ : ∑ j ∈ P, t.weights j = ∑ j, t.weights j := by
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      exact le_antisymm
        (not_lt.mp fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        (t.weights_nonneg j)
    rw [h₁, h₂]
    exact t.total_of_fintype
  let δ : SimplexCategory.mk (P.card - 1) ⟶ n := SimplexCategory.Hom.mk e.toOrderHom
  let t' : Delta (SimplexCategory.mk (P.card - 1)) :=
    simplexOfWeights (fun i => t.weights (e i)) (fun i => (hmem i).le) hsum
  have hδ : Function.Injective δ := fun a b h => e.injective h
  refine ⟨P.card - 1, δ, t', hδ, hmem, ?_⟩
  refine StdSimplex.ext (Finsupp.ext fun j => ?_)
  rw [deltaMap_weight]
  by_cases hj : 0 < t.weights j
  · obtain ⟨i, hi⟩ : ∃ i, e i = j := by
      have : j ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin P hc]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      exact this
    refine (Finset.sum_eq_single i (fun a _ ha => ?_) (by simp)).trans ?_
    · exact ite_eq_right fun h => ha (e.injective (h.trans hi.symm))
    · refine (ite_eq_left (show δ i = j from hi)).trans ?_
      exact congrArg t.weights hi
  · rw [le_antisymm (not_lt.mp hj) (t.weights_nonneg j)]
    refine Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hj ?_
    exact (show e i = j from h) ▸ hmem i

namespace SimplicialTwist

variable {S : SSet.{0}} {k : ℕ} (τ : SimplicialTwist S k)

theorem continuous_transition {m n : SimplexCategory} (α : m ⟶ n) (x : S.obj (op n)) :
    Continuous fun z : Delta m × RealFiber k => τ.transition α x z.1 z.2 :=
  continuous_snd.comp (τ.map α x).val.continuous

theorem continuous_transition_symm {m n : SimplexCategory} (α : m ⟶ n) (x : S.obj (op n)) :
    Continuous fun z : Delta m × RealFiber k => (τ.transition α x z.1).symm z.2 :=
  continuous_snd.comp (τ.map α x).val.symm.continuous

theorem transition_zero {m n : SimplexCategory} (α : m ⟶ n) (x : S.obj (op n)) (t : Delta m) :
    τ.transition α x t 0 = 0 := fiberAt_zero _ _

theorem transition_comp {l m n : SimplexCategory} (β : l ⟶ m) (α : m ⟶ n) (x : S.obj (op n))
    (t : Delta l) (v : RealFiber k) : τ.transition (β ≫ α) x t v =
      τ.transition β (S.map α.op x) t (τ.transition α x (deltaMap β t) v) :=
  τ.cocycle β α x t v

structure ReducedForm {n : SimplexCategory} (x : S.obj (op n)) (t : Delta n) where
  p : ℕ
  q : ℕ
  face : SimplexCategory.mk p ⟶ n
  inner : Delta (SimplexCategory.mk p)
  face_injective : Function.Injective face
  inner_pos : ∀ i, 0 < inner.weights i
  face_inner : deltaMap face inner = t
  deg : SimplexCategory.mk p ⟶ SimplexCategory.mk q
  deg_epi : Epi deg
  core : S.nonDegenerate q
  core_eq : S.map face.op x = S.map deg.op core.1

theorem nonempty_reducedForm {n : SimplexCategory} (x : S.obj (op n)) (t : Delta n) :
    Nonempty (ReducedForm x t) := by
  obtain ⟨p, δ, t', hδ, hpos, ht⟩ := exists_face t
  obtain ⟨q, f, hf, y, hy⟩ := S.exists_nonDegenerate (S.map δ.op x)
  exact ⟨⟨p, q, δ, t', hδ, hpos, ht, f, hf, y, hy⟩⟩

def reducedForm {n : SimplexCategory} (x : S.obj (op n)) (t : Delta n) : ReducedForm x t :=
  Classical.choice (nonempty_reducedForm x t)

abbrev CorePoint (S : SSet.{0}) :=
  Σ q : ℕ, S.nonDegenerate q × Delta (SimplexCategory.mk q)

def ReducedForm.point {n : SimplexCategory} {x : S.obj (op n)} {t : Delta n}
    (r : ReducedForm x t) : CorePoint S :=
  ⟨r.q, r.core, deltaMap r.deg r.inner⟩

def ReducedForm.frame {n : SimplexCategory} {x : S.obj (op n)} {t : Delta n}
    (r : ReducedForm x t) : RealFiber k ≃ₜ RealFiber k :=
  (τ.transition r.face x r.inner).trans (τ.transition r.deg r.core.1 r.inner).symm

theorem ReducedForm.frame_zero {n : SimplexCategory} {x : S.obj (op n)} {t : Delta n}
    (r : ReducedForm x t) : r.frame τ 0 = 0 := by
  change (τ.transition r.deg r.core.1 r.inner).symm (τ.transition r.face x r.inner 0) = 0
  rw [τ.transition_zero]
  exact (τ.transition r.deg r.core.1 r.inner).symm_apply_eq.mpr (τ.transition_zero _ _ _).symm

theorem ReducedForm.invariant {m n : SimplexCategory} (α : m ⟶ n) (x : S.obj (op n))
    (t : Delta m) (r₁ : ReducedForm (S.map α.op x) t) (r₂ : ReducedForm x (deltaMap α t)) :
    r₁.point = r₂.point ∧
      ∀ v, r₁.frame τ (τ.transition α x t v) = r₂.frame τ v := by
  obtain ⟨p₁, q₁, δ₁, t₁, hδ₁, hpos₁, ht₁, σ₁, hσ₁, z₁, hz₁⟩ := r₁
  obtain ⟨p₂, q₂, δ₂, t₂, hδ₂, hpos₂, ht₂, σ₂, hσ₂, z₂, hz₂⟩ := r₂
  have hcomp : deltaMap (δ₁ ≫ α) t₁ = deltaMap δ₂ t₂ := by
    rw [deltaMap_comp, ht₁, ht₂]
  have himg (i : Fin (p₁ + 1)) : ∃ j : Fin (p₂ + 1), δ₂ j = α (δ₁ i) := by
    have h : 0 < (deltaMap δ₂ t₂).weights (α (δ₁ i)) := by
      rw [← hcomp]
      exact (deltaMap_weight_pos _ _ _).mpr ⟨i, rfl, hpos₁ i⟩
    obtain ⟨j, hj, -⟩ := (deltaMap_weight_pos _ _ _).mp h
    exact ⟨j, hj⟩
  choose e he using himg
  have hmono : Monotone e := by
    intro a b hab
    have hs : StrictMono δ₂.toOrderHom := δ₂.toOrderHom.monotone.strictMono_of_injective hδ₂
    refine hs.le_iff_le.mp ?_
    change δ₂ (e a) ≤ δ₂ (e b)
    rw [he, he]
    exact α.toOrderHom.monotone (δ₁.toOrderHom.monotone hab)
  let ε : SimplexCategory.mk p₁ ⟶ SimplexCategory.mk p₂ := SimplexCategory.Hom.mk ⟨e, hmono⟩
  have hsq : δ₁ ≫ α = ε ≫ δ₂ := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
    exact (he i).symm
  have hinner : deltaMap ε t₁ = t₂ := by
    refine deltaMap_injective δ₂ hδ₂ ?_
    rw [← deltaMap_comp, ← hsq, hcomp]
  have hsurj : Function.Surjective ε := by
    intro j
    have h : 0 < (deltaMap ε t₁).weights j := by
      rw [hinner]
      exact hpos₂ j
    obtain ⟨i, hi, -⟩ := (deltaMap_weight_pos _ _ _).mp h
    exact ⟨i, hi⟩
  have : Epi ε := SimplexCategory.epi_iff_surjective.mpr hsurj
  have hx : S.map δ₂.op x = S.map σ₂.op z₂.1 := hz₂
  have hcore : S.map σ₁.op z₁.1 = S.map (ε ≫ σ₂).op z₂.1 := by
    have e₁ : S.map σ₁.op z₁.1 = S.map (δ₁ ≫ α).op x := by
      rw [← hz₁, op_comp, S.map_comp]
      rfl
    have e₂ : S.map (ε ≫ σ₂).op z₂.1 = S.map (ε ≫ δ₂).op x := by
      rw [op_comp, S.map_comp, op_comp, S.map_comp]
      exact congrArg (S.map ε.op) hx.symm
    rw [e₁, e₂, hsq]
  have : Epi σ₁ := hσ₁
  have : Epi σ₂ := hσ₂
  have hq : q₁ = q₂ := SSet.unique_nonDegenerate_dim S (S.map σ₁.op z₁.1) σ₁ z₁ rfl
    (ε ≫ σ₂) z₂ hcore
  subst hq
  have hz : z₁ = z₂ := SSet.unique_nonDegenerate_simplex S (S.map σ₁.op z₁.1) σ₁ z₁ rfl
    (ε ≫ σ₂) z₂ hcore
  subst hz
  have hσ : σ₁ = ε ≫ σ₂ := SSet.unique_nonDegenerate_map S (S.map σ₁.op z₁.1) σ₁ z₁ rfl
    (ε ≫ σ₂) z₁ hcore
  refine ⟨?_, fun v => ?_⟩
  · change (⟨q₁, z₁, deltaMap σ₁ t₁⟩ : CorePoint S) = ⟨q₁, z₁, deltaMap σ₂ t₂⟩
    rw [hσ, deltaMap_comp, hinner]
  · change (τ.transition σ₁ z₁.1 t₁).symm
        (τ.transition δ₁ (S.map α.op x) t₁ (τ.transition α x t v)) =
      (τ.transition σ₂ z₁.1 t₂).symm (τ.transition δ₂ x t₂ v)
    refine (τ.transition σ₁ z₁.1 t₁).symm_apply_eq.mpr ?_
    have h₁ : τ.transition δ₁ (S.map α.op x) t₁ (τ.transition α x t v) =
        τ.transition (δ₁ ≫ α) x t₁ v := by
      rw [τ.transition_comp, ht₁]
    have h₂ : τ.transition (ε ≫ δ₂) x t₁ v =
        τ.transition ε (S.map δ₂.op x) t₁ (τ.transition δ₂ x t₂ v) := by
      rw [τ.transition_comp, hinner]
    have h₃ (w : RealFiber k) : τ.transition (ε ≫ σ₂) z₁.1 t₁ w =
        τ.transition ε (S.map σ₂.op z₁.1) t₁ (τ.transition σ₂ z₁.1 t₂ w) := by
      rw [τ.transition_comp, hinner]
    rw [h₁, hsq, h₂, hσ, h₃, Homeomorph.apply_symm_apply, hx]

def barycenter (q : ℕ) : StdSimplex ℝ (Fin (q + 1)) :=
  simplexOfWeights (fun _ => (q + 1 : ℝ)⁻¹) (fun _ => by positivity) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity))

def radialScale {q : ℕ} (s : StdSimplex ℝ (Fin (q + 1))) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => 1 - (q + 1 : ℝ) * s.weights i

theorem continuous_radialScale (q : ℕ) :
    Continuous (radialScale : StdSimplex ℝ (Fin (q + 1)) → ℝ) := by
  refine Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ => ?_
  exact continuous_const.sub (continuous_const.mul (continuous_weight i))

theorem le_radialScale {q : ℕ} (s : StdSimplex ℝ (Fin (q + 1))) (i : Fin (q + 1)) :
    1 - (q + 1 : ℝ) * s.weights i ≤ radialScale s :=
  Finset.le_sup' (fun i => 1 - (q + 1 : ℝ) * s.weights i) (Finset.mem_univ i)

theorem radialScale_pos {q : ℕ} {s : StdSimplex ℝ (Fin (q + 1))} (h : s ≠ barycenter q) :
    0 < radialScale s := by
  by_contra hle
  apply h
  have hw (i : Fin (q + 1)) : (q + 1 : ℝ)⁻¹ ≤ s.weights i := by
    have h₁ := (le_radialScale s i).trans (not_lt.mp hle)
    have hq : (0 : ℝ) < q + 1 := by positivity
    rw [inv_le_iff_one_le_mul₀' hq]
    linarith
  refine StdSimplex.ext (Finsupp.ext fun i => ?_)
  change s.weights i = (q + 1 : ℝ)⁻¹
  refine le_antisymm ?_ (hw i)
  by_contra hlt
  have h₁ : ∑ _j : Fin (q + 1), (q + 1 : ℝ)⁻¹ < ∑ j, s.weights j :=
    Finset.sum_lt_sum (fun j _ => hw j) ⟨i, Finset.mem_univ _, not_le.mp hlt⟩
  rw [s.total_of_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    at h₁
  push_cast at h₁
  rw [mul_inv_cancel₀ (by positivity : (q + 1 : ℝ) ≠ 0)] at h₁
  exact lt_irrefl _ h₁

theorem radial_nonneg {q : ℕ} {s : StdSimplex ℝ (Fin (q + 1))} (h : s ≠ barycenter q)
    (i : Fin (q + 1)) :
    0 ≤ (s.weights i - (1 - radialScale s) * (q + 1 : ℝ)⁻¹) / radialScale s := by
  refine div_nonneg ?_ (radialScale_pos h).le
  have h₁ := le_radialScale s i
  have hq : (0 : ℝ) < q + 1 := by positivity
  rw [sub_nonneg, ← div_eq_mul_inv, div_le_iff₀ hq]
  linarith

theorem radial_sum {q : ℕ} {s : StdSimplex ℝ (Fin (q + 1))} (h : s ≠ barycenter q) :
    ∑ i, (s.weights i - (1 - radialScale s) * (q + 1 : ℝ)⁻¹) / radialScale s = 1 := by
  rw [← Finset.sum_div, Finset.sum_sub_distrib, s.total_of_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_one_iff_eq (radialScale_pos h).ne']
  push_cast
  have hq : (q + 1 : ℝ) ≠ 0 := by positivity
  rw [mul_left_comm, mul_inv_cancel₀ hq]
  ring

def radial {q : ℕ} (s : StdSimplex ℝ (Fin (q + 1))) (h : s ≠ barycenter q) :
    StdSimplex ℝ (Fin (q + 1)) :=
  simplexOfWeights _ (radial_nonneg h) (radial_sum h)

theorem radial_boundary {q : ℕ} (s : StdSimplex ℝ (Fin (q + 1))) (h : s ≠ barycenter q) :
    ∃ i, (radial s h).weights i = 0 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun i => 1 - (q + 1 : ℝ) * s.weights i
  refine ⟨i, ?_⟩
  change (s.weights i - (1 - radialScale s) * (q + 1 : ℝ)⁻¹) / radialScale s = 0
  have hi' : radialScale s = 1 - (q + 1 : ℝ) * s.weights i := hi
  have hq : (q + 1 : ℝ) ≠ 0 := by positivity
  rw [show (1 - radialScale s) * (q + 1 : ℝ)⁻¹ = s.weights i by
    rw [hi']
    field_simp
    ring, sub_self, zero_div]

theorem radial_of_boundary {q : ℕ} (s : StdSimplex ℝ (Fin (q + 1))) (h : ∃ i, s.weights i = 0)
    (hs : s ≠ barycenter q) : radial s hs = s := by
  have h1 : radialScale s = 1 := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ => ?_) ?_
    · exact sub_le_self _ (mul_nonneg (by positivity) (s.weights_nonneg i))
    · obtain ⟨i, hi⟩ := h
      have := le_radialScale s i
      rwa [hi, mul_zero, sub_zero] at this
  refine StdSimplex.ext (Finsupp.ext fun i => ?_)
  change (s.weights i - (1 - radialScale s) * (q + 1 : ℝ)⁻¹) / radialScale s = s.weights i
  rw [h1, sub_self, zero_mul, sub_zero, div_one]

theorem ReducedForm.q_le {n : SimplexCategory} {x : S.obj (op n)} {t : Delta n}
    (r : ReducedForm x t) : r.q ≤ r.p := by
  have := r.deg_epi
  exact SimplexCategory.len_le_of_epi r.deg

theorem ReducedForm.p_le {n : SimplexCategory} {x : S.obj (op n)} {t : Delta n}
    (r : ReducedForm x t) : r.p ≤ n.len := by
  have : Mono r.face := SimplexCategory.mono_iff_injective.mpr r.face_injective
  exact SimplexCategory.len_le_of_mono r.face

theorem ReducedForm.q_lt_of_boundary {n : SimplexCategory} {x : S.obj (op n)} {t : Delta n}
    (r : ReducedForm x t) (h : ∃ i, t.weights i = 0) : r.q < n.len := by
  refine lt_of_le_of_lt r.q_le (lt_of_le_of_ne r.p_le fun hp => ?_)
  obtain ⟨i, hi⟩ := h
  have hsurj : Function.Surjective r.face := by
    have hc : Fintype.card (Fin (r.p + 1)) = Fintype.card (Fin (n.len + 1)) := by
      rw [Fintype.card_fin, Fintype.card_fin, hp]
    exact ((Fintype.bijective_iff_injective_and_card r.face.toOrderHom).mpr
      ⟨r.face_injective, hc⟩).2
  obtain ⟨j, hj⟩ := hsurj i
  have : 0 < t.weights i := by
    rw [← r.face_inner]
    exact (deltaMap_weight_pos _ _ _).mpr ⟨j, hj, r.inner_pos j⟩
  exact this.ne' hi

structure ChartValue (k : ℕ) where
  good : Prop
  frame : RealFiber k ≃ₜ RealFiber k

open Classical in
def chartValue (b : CorePoint S) (q : ℕ) (z : S.nonDegenerate q)
    (s : Delta (SimplexCategory.mk q)) : ChartValue k :=
  if q ≤ b.1 then
    ⟨(⟨q, z⟩ : Σ q, S.nonDegenerate q) = ⟨b.1, b.2.1⟩ ∧
      ∀ i : Fin (q + 1), 0 < StdSimplex.weights s i, Homeomorph.refl _⟩
  else
    if hs : s ≠ barycenter q then
      let r := reducedForm z.1 (n := SimplexCategory.mk q) (radial s hs)
      have : r.q < q := r.q_lt_of_boundary (radial_boundary s hs)
      let v := chartValue b r.q r.core (deltaMap r.deg r.inner)
      ⟨v.good, (r.frame τ).trans v.frame⟩
    else ⟨False, Homeomorph.refl _⟩
termination_by q

theorem chartValue_frame_zero (b : CorePoint S) (q : ℕ) (z : S.nonDegenerate q)
    (s : Delta (SimplexCategory.mk q)) : (τ.chartValue b q z s).frame 0 = 0 := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rw [chartValue]
    split_ifs with hq hs
    · rfl
    · change (τ.chartValue b _ _ _).frame (ReducedForm.frame τ _ 0) = 0
      rw [ReducedForm.frame_zero]
      exact ih _ (ReducedForm.q_lt_of_boundary _ (radial_boundary s hs)) _ _
    · rfl

def pointValue (b c : CorePoint S) : ChartValue k := τ.chartValue b c.1 c.2.1 c.2.2

def goodAt (b : CorePoint S) {n : SimplexCategory} (x : S.obj (op n)) (t : Delta n) : Prop :=
  (τ.pointValue b (reducedForm x t).point).good

def frameAt (b : CorePoint S) {n : SimplexCategory} (x : S.obj (op n)) (t : Delta n) :
    RealFiber k ≃ₜ RealFiber k :=
  ((reducedForm x t).frame τ).trans (τ.pointValue b (reducedForm x t).point).frame

theorem ReducedForm.independent {n : SimplexCategory} (x : S.obj (op n)) (t : Delta n)
    (r₁ r₂ : ReducedForm x t) : r₁.point = r₂.point ∧ ∀ v, r₁.frame τ v = r₂.frame τ v := by
  have hx : S.map (𝟙 n).op x = x := by
    rw [op_id, S.map_id]
    rfl
  have key : ∀ (y : S.obj (op n)) (u : Delta n), y = x → u = t →
      ∀ (s₁ : ReducedForm y t) (s₂ : ReducedForm x u),
      (∀ v, τ.transition (𝟙 n) x t v = v) →
      (∀ (a : ReducedForm (S.map (𝟙 n).op x) t) (c : ReducedForm x (deltaMap (𝟙 n) t)),
        a.point = c.point ∧ ∀ v, a.frame τ (τ.transition (𝟙 n) x t v) = c.frame τ v) := by
    intro y u _ _ _ _ _ a c
    exact ReducedForm.invariant τ (𝟙 n) x t a c
  have h := ReducedForm.invariant τ (𝟙 n) x t
  rw [hx, deltaMap_id] at h
  obtain ⟨h₁, h₂⟩ := h r₁ r₂
  refine ⟨h₁, fun v => ?_⟩
  have := h₂ v
  rwa [τ.transition_id] at this

theorem goodAt_eq (b : CorePoint S) {n : SimplexCategory} (x : S.obj (op n)) (t : Delta n)
    (r : ReducedForm x t) : τ.goodAt b x t = (τ.pointValue b r.point).good := by
  unfold goodAt
  rw [(ReducedForm.independent τ x t (reducedForm x t) r).1]

theorem frameAt_eq (b : CorePoint S) {n : SimplexCategory} (x : S.obj (op n)) (t : Delta n)
    (r : ReducedForm x t) (v : RealFiber k) :
    τ.frameAt b x t v = (τ.pointValue b r.point).frame (r.frame τ v) := by
  have h := ReducedForm.independent τ x t (reducedForm x t) r
  change (τ.pointValue b (reducedForm x t).point).frame ((reducedForm x t).frame τ v) = _
  rw [h.1, h.2]

theorem goodAt_step (b : CorePoint S) {m n : SimplexCategory} (α : m ⟶ n) (x : S.obj (op n))
    (t : Delta m) : τ.goodAt b (S.map α.op x) t ↔ τ.goodAt b x (deltaMap α t) := by
  have h := ReducedForm.invariant τ α x t (reducedForm _ _) (reducedForm _ _)
  unfold goodAt
  rw [h.1]

theorem frameAt_step (b : CorePoint S) {m n : SimplexCategory} (α : m ⟶ n) (x : S.obj (op n))
    (t : Delta m) (v : RealFiber k) :
    τ.frameAt b (S.map α.op x) t (τ.transition α x t v) = τ.frameAt b x (deltaMap α t) v := by
  have h := ReducedForm.invariant τ α x t (reducedForm _ _) (reducedForm _ _)
  change (τ.pointValue b (reducedForm (S.map α.op x) t).point).frame
      ((reducedForm (S.map α.op x) t).frame τ (τ.transition α x t v)) =
    (τ.pointValue b (reducedForm x (deltaMap α t)).point).frame
      ((reducedForm x (deltaMap α t)).frame τ v)
  rw [h.1, h.2]

def Regular (b : CorePoint S) {n : SimplexCategory} (x : S.obj (op n)) : Prop :=
  IsOpen {t | τ.goodAt b x t} ∧
    ContinuousOn (fun z : Delta n × RealFiber k => τ.frameAt b x z.1 z.2)
      {z | τ.goodAt b x z.1} ∧
    ContinuousOn (fun z : Delta n × RealFiber k => (τ.frameAt b x z.1).symm z.2)
      {z | τ.goodAt b x z.1}

attribute [local irreducible] goodAt frameAt

theorem frameAt_symm_step (b : CorePoint S) {m n : SimplexCategory} (α : m ⟶ n)
    (x : S.obj (op n)) (t : Delta m) (w : RealFiber k) :
    (τ.frameAt b x (deltaMap α t)).symm w =
      (τ.transition α x t).symm ((τ.frameAt b (S.map α.op x) t).symm w) := by
  refine (τ.frameAt b x (deltaMap α t)).symm_apply_eq.mpr ?_
  rw [← τ.frameAt_step, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

theorem regular_of_degenerate (b : CorePoint S) {n m : SimplexCategory} (σ : n ⟶ m) [Epi σ]
    (y : S.obj (op m)) (h : τ.Regular b y) : τ.Regular b (S.map σ.op y) := by
  have hg : {t : Delta n | τ.goodAt b (S.map σ.op y) t} = deltaMap σ ⁻¹' {t | τ.goodAt b y t} := by
    ext t
    exact τ.goodAt_step b σ y t
  have hg' : {z : Delta n × RealFiber k | τ.goodAt b (S.map σ.op y) z.1} =
      (fun z => deltaMap σ z.1) ⁻¹' {t | τ.goodAt b y t} := by
    ext z
    exact τ.goodAt_step b σ y z.1
  have hf (t : Delta n) (w : RealFiber k) : τ.frameAt b (S.map σ.op y) t w =
      τ.frameAt b y (deltaMap σ t) ((τ.transition σ y t).symm w) := by
    rw [← τ.frameAt_step, Homeomorph.apply_symm_apply]
  have hfs (t : Delta n) (w : RealFiber k) : (τ.frameAt b (S.map σ.op y) t).symm w =
      τ.transition σ y t ((τ.frameAt b y (deltaMap σ t)).symm w) := by
    refine (τ.frameAt b (S.map σ.op y) t).symm_apply_eq.mpr ?_
    rw [τ.frameAt_step, Homeomorph.apply_symm_apply]
  refine ⟨by rw [hg]; exact h.1.preimage (deltaMap σ).continuous, ?_, ?_⟩
  · rw [hg']
    have hm : Continuous fun z : Delta n × RealFiber k =>
        (deltaMap σ z.1, (τ.transition σ y z.1).symm z.2) :=
      ((deltaMap σ).continuous.comp continuous_fst).prodMk (τ.continuous_transition_symm σ y)
    exact (h.2.1.comp hm.continuousOn fun z hz => hz).congr fun z _ => hf z.1 z.2
  · rw [hg']
    have hm : Continuous fun z : Delta n × RealFiber k => (deltaMap σ z.1, z.2) :=
      ((deltaMap σ).continuous.comp continuous_fst).prodMk continuous_snd
    have h₁ : ContinuousOn (fun z : Delta n × RealFiber k =>
        (z.1, (τ.frameAt b y (deltaMap σ z.1)).symm z.2))
        ((fun z => deltaMap σ z.1) ⁻¹' {t | τ.goodAt b y t}) :=
      continuous_fst.continuousOn.prodMk (h.2.2.comp hm.continuousOn fun z hz => hz)
    have h₂ : ContinuousOn (fun z : Delta n × RealFiber k =>
        τ.transition σ y z.1 ((τ.frameAt b y (deltaMap σ z.1)).symm z.2))
        ((fun z => deltaMap σ z.1) ⁻¹' {t | τ.goodAt b y t}) :=
      (τ.continuous_transition σ y).comp_continuousOn h₁
    exact h₂.congr fun z _ => hfs z.1 z.2

theorem regular_of_nonDegenerate (b : CorePoint S) (N : ℕ) (x : S.nonDegenerate N)
    (ih : ∀ M < N, ∀ y : S.obj (op (SimplexCategory.mk M)), τ.Regular b y) :
    τ.Regular b (n := SimplexCategory.mk N) x.1 := by
  have hcanon (t : Delta (SimplexCategory.mk N)) (ht : ∀ i, 0 < t.weights i) :
      (τ.goodAt b (n := SimplexCategory.mk N) x.1 t ↔ (τ.chartValue b N x t).good) ∧
      ∀ v, τ.frameAt b (n := SimplexCategory.mk N) x.1 t v = (τ.chartValue b N x t).frame v := by
    let r : ReducedForm (n := SimplexCategory.mk N) x.1 t :=
      ⟨N, N, 𝟙 _, t, fun _ _ h => h, ht, deltaMap_id _ t, 𝟙 _, inferInstance, x, rfl⟩
    have hp : r.point = ⟨N, x, t⟩ := by
      change (⟨N, x, deltaMap (𝟙 _) t⟩ : CorePoint S) = ⟨N, x, t⟩
      rw [deltaMap_id]
    have hfr (v : RealFiber k) : r.frame τ v = v :=
      (τ.transition (𝟙 _) x.1 t).symm_apply_apply v
    refine ⟨?_, fun v => ?_⟩
    · rw [τ.goodAt_eq b _ t r, hp]
      rfl
    · rw [τ.frameAt_eq b _ t r, hp, hfr]
      rfl
  have hbound (t : Delta (SimplexCategory.mk N)) (ht : ∃ i, t.weights i = 0) :
      (reducedForm (n := SimplexCategory.mk N) x.1 t).point.1 < N :=
    (reducedForm (n := SimplexCategory.mk N) x.1 t).q_lt_of_boundary ht
  have hpos (t : Delta (SimplexCategory.mk N)) (ht : ¬ ∃ i, t.weights i = 0) :
      ∀ i, 0 < t.weights i := fun i =>
    lt_of_le_of_ne (t.weights_nonneg i) fun h => ht ⟨i, h.symm⟩
  by_cases hN : N ≤ b.1
  · have hb (t : Delta (SimplexCategory.mk N)) (ht : τ.goodAt b (n := SimplexCategory.mk N) x.1 t) :
        ∀ i, 0 < t.weights i := by
      by_contra h
      have h0 : ∃ i, t.weights i = 0 := by
        by_contra h'
        exact h (hpos t h')
      have hlt := hbound t h0
      unfold goodAt pointValue at ht
      rw [chartValue, ite_eq_left (show (reducedForm (n := SimplexCategory.mk N) x.1 t).point.1 ≤
        b.1 from (hlt.trans_le hN).le)] at ht
      have e : (reducedForm (n := SimplexCategory.mk N) x.1 t).point.1 = b.1 :=
        congrArg (Sigma.fst (β := fun q => S.nonDegenerate q)) ht.1
      exact (hlt.trans_le hN).ne e
    have hgood : {t : Delta (SimplexCategory.mk N) |
          τ.goodAt b (n := SimplexCategory.mk N) x.1 t} =
        {t | (⟨N, x⟩ : Σ q, S.nonDegenerate q) = ⟨b.1, b.2.1⟩ ∧ ∀ i, 0 < t.weights i} := by
      ext t
      constructor
      · intro ht
        have h := (hcanon t (hb t ht)).1.mp ht
        rw [chartValue, ite_eq_left hN] at h
        exact h
      · intro ht
        refine (hcanon t ht.2).1.mpr ?_
        rw [chartValue, ite_eq_left hN]
        exact ht
    have hfr (z : Delta (SimplexCategory.mk N) × RealFiber k)
        (hz : τ.goodAt b (n := SimplexCategory.mk N) x.1 z.1) :
        τ.frameAt b (n := SimplexCategory.mk N) x.1 z.1 = Homeomorph.refl _ := by
      refine Homeomorph.ext fun v => ?_
      rw [(hcanon z.1 (hb z.1 hz)).2, chartValue, ite_eq_left hN]
    refine ⟨?_, continuous_snd.continuousOn.congr fun z hz => by rw [hfr z hz]; rfl,
      continuous_snd.continuousOn.congr fun z hz => by rw [hfr z hz]; rfl⟩
    rw [hgood]
    have ho : IsOpen {t : Delta (SimplexCategory.mk N) | ∀ i, 0 < t.weights i} := by
      have e : {t : Delta (SimplexCategory.mk N) | ∀ i, 0 < t.weights i} =
          ⋂ i, {t | 0 < t.weights i} := by
        ext t
        simp
      rw [e]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_weight i)
    by_cases hx : (⟨N, x⟩ : Σ q, S.nonDegenerate q) = ⟨b.1, b.2.1⟩
    · simp only [hx, true_and]
      exact ho
    · simp only [hx, false_and]
      exact isOpen_empty
  · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    let n := SimplexCategory.mk (M + 1)
    let face (i : Fin (M + 2)) : SimplexCategory.mk M ⟶ n := SimplexCategory.δ i
    have hface (i : Fin (M + 2)) : IsClosedEmbedding (deltaMap (face i)) := by
      have : Mono (face i) := inferInstanceAs (Mono (SimplexCategory.δ i))
      exact (deltaMap (face i)).continuous.isClosedEmbedding
        (deltaMap_injective _ (SimplexCategory.mono_iff_injective.mp this))
    have hcover (t : Delta n) (ht : ∃ i, t.weights i = 0) :
        ∃ i t', deltaMap (face i) t' = t := by
      obtain ⟨i, hi⟩ := ht
      have hs : ∑ j : Fin (M + 1), t.weights (i.succAbove j) = 1 := by
        have h := t.total_of_fintype
        change ∑ j : Fin (M + 2), t.weights j = 1 at h
        rwa [Fin.sum_univ_succAbove _ i, hi, zero_add] at h
      refine ⟨i, simplexOfWeights (fun j => t.weights (i.succAbove j))
        (fun j => t.weights_nonneg _) hs, ?_⟩
      refine StdSimplex.ext (Finsupp.ext fun a => ?_)
      rw [deltaMap_weight]
      change ∑ j : Fin (M + 1), (if i.succAbove j = a then t.weights (i.succAbove j) else 0) =
        t.weights a
      by_cases ha : a = i
      · subst ha
        rw [hi]
        exact Finset.sum_eq_zero fun j _ => ite_eq_right (Fin.succAbove_ne _ _)
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq ha
        refine (Finset.sum_eq_single j (fun c _ hc => ?_) (by simp)).trans (ite_eq_left rfl)
        exact ite_eq_right fun h => hc (Fin.succAbove_right_injective h)
    have hzero (i : Fin (M + 2)) (t' : Delta (SimplexCategory.mk M)) :
        (deltaMap (face i) t').weights i = 0 := by
      rw [deltaMap_weight]
      exact Finset.sum_eq_zero fun j _ => ite_eq_right (Fin.succAbove_ne i j)
    have hreg (i : Fin (M + 2)) := ih M (by omega) (S.map (face i).op x.1)
    let C : Set (Delta n) := ⋃ i, deltaMap (face i) ''
      {t' | ¬ τ.goodAt b (S.map (face i).op x.1) t'}
    have hC : IsClosed C := isClosed_iUnion_of_finite fun i =>
      (hface i).isClosedMap _ (hreg i).1.isClosed_compl
    have hBC (t : Delta n) (ht : ∃ i, t.weights i = 0) :
        τ.goodAt b (n := n) x.1 t ↔ t ∉ C := by
      constructor
      · intro hg hc
        obtain ⟨i, t', ht', rfl⟩ := mem_iUnion.mp hc
        exact ht' ((τ.goodAt_step b (face i) x.1 t').mpr hg)
      · intro hc
        obtain ⟨i, t', rfl⟩ := hcover t ht
        refine (τ.goodAt_step b (face i) x.1 t').mp ?_
        by_contra h
        exact hc (mem_iUnion.mpr ⟨i, t', h, rfl⟩)
    let U : Set (Delta n) := {t | t ≠ barycenter (M + 1)}
    have hU : IsOpen U := isOpen_compl_singleton
    classical
    let ρ : Delta n → Delta n := fun t => if h : t ≠ barycenter (M + 1) then radial t h else t
    have hρ : ContinuousOn ρ U := by
      rw [continuousOn_iff_continuous_domRestrict]
      have e : U.domRestrict ρ = fun t : U => radial (q := M + 1) t.val t.property := by
        funext t
        exact dite_eq_left t.property
      rw [e]
      refine continuous_to_simplex _ fun i => ?_
      have hμ : Continuous fun t : U => radialScale (q := M + 1) t.val :=
        (continuous_radialScale (M + 1)).comp continuous_subtype_val
      exact (((continuous_weight i).comp continuous_subtype_val).sub
        ((continuous_const.sub hμ).mul continuous_const)).div hμ fun t =>
          (radialScale_pos t.property).ne'
    have hρb (t : Delta n) (ht : t ∈ U) : ∃ i, (ρ t).weights i = 0 := by
      rw [show ρ t = radial (q := M + 1) t ht from dite_eq_left (show t ≠ barycenter (M + 1) from ht)]
      exact radial_boundary (q := M + 1) t ht
    have hrad (t : Delta n) (ht : t ∈ U) :
        (τ.goodAt b (n := n) x.1 t ↔ τ.goodAt b (n := n) x.1 (ρ t)) ∧
          ∀ v, τ.frameAt b (n := n) x.1 t v = τ.frameAt b (n := n) x.1 (ρ t) v := by
      have hρt : ρ t = radial (q := M + 1) t ht := dite_eq_left ht
      by_cases h0 : ∃ i, t.weights i = 0
      · rw [hρt, radial_of_boundary (q := M + 1) t h0 ht]
        exact ⟨Iff.rfl, fun _ => rfl⟩
      · have hc := hcanon t (hpos t h0)
        rw [hρt]
        refine ⟨?_, fun v => ?_⟩
        · rw [hc.1, chartValue, ite_eq_right hN, dite_eq_left (show t ≠ barycenter (M + 1) from ht),
            τ.goodAt_eq b (n := n) x.1 (radial (q := M + 1) t ht)
              (reducedForm (n := n) x.1 (radial (q := M + 1) t ht))]
          rfl
        · rw [hc.2, chartValue, ite_eq_right hN, dite_eq_left (show t ≠ barycenter (M + 1) from ht),
            τ.frameAt_eq b (n := n) x.1 (radial (q := M + 1) t ht)
              (reducedForm (n := n) x.1 (radial (q := M + 1) t ht))]
          rfl
    have hbary : ¬ τ.goodAt b (n := n) x.1 (barycenter (M + 1)) := by
      intro h
      have hp : ∀ i, 0 < (barycenter (M + 1)).weights i := fun _ => by
        change (0 : ℝ) < ((M + 1 : ℕ) + 1 : ℝ)⁻¹
        positivity
      have := (hcanon _ hp).1.mp h
      rw [chartValue, ite_eq_right hN, dite_eq_right (fun h => h rfl)] at this
      exact this
    have hgood : {t : Delta n | τ.goodAt b (n := n) x.1 t} = U ∩ ρ ⁻¹' Cᶜ := by
      ext t
      constructor
      · intro ht
        have htU : t ∈ U := fun h => hbary (h ▸ ht)
        exact ⟨htU, (hBC _ (hρb t htU)).mp ((hrad t htU).1.mp ht)⟩
      · intro ht
        exact (hrad t ht.1).1.mpr ((hBC _ (hρb t ht.1)).mpr ht.2)
    let B : Set (Delta n × RealFiber k) :=
      {z | (∃ i, z.1.weights i = 0) ∧ τ.goodAt b (n := n) x.1 z.1}
    have hB (f : Delta n × RealFiber k → RealFiber k)
        (hf : ∀ i, ContinuousOn (fun z : Delta (SimplexCategory.mk M) × RealFiber k =>
          f (deltaMap (face i) z.1, z.2)) {z | τ.goodAt b (S.map (face i).op x.1) z.1}) :
        ContinuousOn f B := by
      let e (i : Fin (M + 2)) : Delta (SimplexCategory.mk M) × RealFiber k → Delta n × RealFiber k :=
        Prod.map (deltaMap (face i)) id
      have he (i) : IsClosedEmbedding (e i) := (hface i).prodMap IsClosedEmbedding.id
      let P (i : Fin (M + 2)) : Set (Delta n × RealFiber k) := {z | z.1.weights i = 0}
      have hP (i) : IsClosed (P i) :=
        isClosed_eq ((continuous_weight i).comp continuous_fst) continuous_const
      have h₁ (i) : ContinuousOn f (e i '' {z | τ.goodAt b (S.map (face i).op x.1) z.1}) :=
        (he i).isInducing.continuousOn_image_iff.mpr (hf i)
      have h₂ (i) : B ∩ P i ⊆ e i '' {z | τ.goodAt b (S.map (face i).op x.1) z.1} := by
        rintro ⟨t, v⟩ ⟨⟨-, hg⟩, hi⟩
        change t.weights i = 0 at hi
        have hs : ∑ j : Fin (M + 1), t.weights (i.succAbove j) = 1 := by
          have h := t.total_of_fintype
          change ∑ j : Fin (M + 2), t.weights j = 1 at h
          rwa [Fin.sum_univ_succAbove _ i, hi, zero_add] at h
        let t' : Delta (SimplexCategory.mk M) :=
          simplexOfWeights (fun j => t.weights (i.succAbove j)) (fun j => t.weights_nonneg _) hs
        have ht' : deltaMap (face i) t' = t := by
          refine StdSimplex.ext (Finsupp.ext fun a => ?_)
          rw [deltaMap_weight]
          change ∑ j : Fin (M + 1), (if i.succAbove j = a then t.weights (i.succAbove j) else 0) =
            t.weights a
          by_cases ha : a = i
          · subst ha
            rw [hi]
            exact Finset.sum_eq_zero fun j _ => ite_eq_right (Fin.succAbove_ne _ _)
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq ha
            refine (Finset.sum_eq_single j (fun c _ hc => ?_) (by simp)).trans (ite_eq_left rfl)
            exact ite_eq_right fun h => hc (Fin.succAbove_right_injective h)
        refine ⟨(t', v), ?_, Prod.ext ht' rfl⟩
        refine (τ.goodAt_step b (face i) x.1 t').mpr ?_
        rw [ht']
        exact hg
      have hu : B = ⋃ i, B ∩ P i := by
        ext z
        constructor
        · intro hz
          obtain ⟨i, hi⟩ := hz.1
          exact mem_iUnion.mpr ⟨i, hz, hi⟩
        · intro hz
          obtain ⟨i, hi⟩ := mem_iUnion.mp hz
          exact hi.1
      intro z hz
      have hw (i) : ContinuousWithinAt f (B ∩ P i) z := by
        by_cases hi : z ∈ P i
        · exact ((h₁ i).mono (h₂ i)).continuousWithinAt ⟨hz, hi⟩
        · have : 𝓝[B ∩ P i] z = ⊥ := by
            rw [← notMem_closure_iff_nhdsWithin_eq_bot]
            exact fun h => hi ((hP i).closure_subset_iff.mpr inter_subset_right h)
          unfold ContinuousWithinAt
          rw [this]
          exact Filter.tendsto_bot
      unfold ContinuousWithinAt
      conv_lhs => rw [hu]
      rw [nhdsWithin_iUnion]
      exact Filter.tendsto_iSup.mpr hw
    have hBf : ContinuousOn (fun z : Delta n × RealFiber k => τ.frameAt b (n := n) x.1 z.1 z.2)
        B := by
      refine hB _ fun i => ?_
      have h := (hreg i).2.1
      have hm : Continuous fun z : Delta (SimplexCategory.mk M) × RealFiber k =>
          (z.1, τ.transition (face i) x.1 z.1 z.2) :=
        continuous_fst.prodMk (τ.continuous_transition _ _)
      exact (h.comp hm.continuousOn fun z hz => hz).congr fun z _ =>
        (τ.frameAt_step b (face i) x.1 z.1 z.2).symm
    have hBs : ContinuousOn
        (fun z : Delta n × RealFiber k => (τ.frameAt b (n := n) x.1 z.1).symm z.2) B := by
      refine hB _ fun i => ?_
      have h := (hreg i).2.2
      have h₁ : ContinuousOn (fun z : Delta (SimplexCategory.mk M) × RealFiber k =>
          (z.1, (τ.frameAt b (S.map (face i).op x.1) z.1).symm z.2))
          {z | τ.goodAt b (S.map (face i).op x.1) z.1} := continuous_fst.continuousOn.prodMk h
      exact ((τ.continuous_transition_symm (face i) x.1).comp_continuousOn h₁).congr fun z _ =>
        τ.frameAt_symm_step b (face i) x.1 z.1 z.2
    have hm : ContinuousOn (fun z : Delta n × RealFiber k => (ρ z.1, z.2))
        {z | τ.goodAt b (n := n) x.1 z.1} := by
      refine ContinuousOn.prodMk ?_ continuous_snd.continuousOn
      refine hρ.comp continuous_fst.continuousOn fun z hz => ?_
      exact (show z.1 ∈ U ∩ ρ ⁻¹' Cᶜ from hgood ▸ hz).1
    have hmaps : MapsTo (fun z : Delta n × RealFiber k => (ρ z.1, z.2))
        {z | τ.goodAt b (n := n) x.1 z.1} B := by
      intro z hz
      have h : z.1 ∈ U ∩ ρ ⁻¹' Cᶜ := hgood ▸ hz
      exact ⟨hρb _ h.1, (hrad _ h.1).1.mp hz⟩
    have hU' (z : Delta n × RealFiber k) (hz : τ.goodAt b (n := n) x.1 z.1) : z.1 ∈ U :=
      (show z.1 ∈ U ∩ ρ ⁻¹' Cᶜ from hgood ▸ hz).1
    refine ⟨?_, ?_, ?_⟩
    · rw [hgood]
      exact hρ.isOpen_inter_preimage hU hC.isOpen_compl
    · exact (hBf.comp hm hmaps).congr fun z hz => (hrad _ (hU' z hz)).2 _
    · refine (hBs.comp hm hmaps).congr fun z hz => ?_
      have e : τ.frameAt b (n := n) x.1 z.1 = τ.frameAt b (n := n) x.1 (ρ z.1) :=
        Homeomorph.ext (hrad _ (hU' z hz)).2
      change (τ.frameAt b (n := n) x.1 z.1).symm z.2 = (τ.frameAt b (n := n) x.1 (ρ z.1)).symm z.2
      rw [e]

theorem regular (b : CorePoint S) (N : ℕ) (x : S.obj (op (SimplexCategory.mk N))) :
    τ.Regular b x := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases hx : x ∈ S.nonDegenerate N
    · exact τ.regular_of_nonDegenerate b N ⟨x, hx⟩ ih
    · obtain ⟨M, f, hf, y, hy⟩ := S.exists_nonDegenerate x
      have hlt : M < N := by
        have hle : M ≤ N := SimplexCategory.len_le_of_epi f
        refine lt_of_le_of_ne hle fun h => ?_
        subst h
        have : f = 𝟙 _ := SimplexCategory.eq_id_of_epi f
        rw [this] at hy
        apply hx
        rw [hy, op_id, S.map_id]
        exact y.property
      rw [hy]
      exact τ.regular_of_degenerate b f y.1 (ih M hlt y.1)

def chartAt (b : CorePoint S) : τ.Chart where
  W n x t := τ.goodAt b (n := n) x t
  F n x t := τ.frameAt b (n := n) x t
  W_step α x t := τ.goodAt_step b α x t
  F_step α x t v _ := τ.frameAt_step b α x t v
  F_zero n x t := by
    rw [τ.frameAt_eq b (n := n) x t (reducedForm (n := n) x t), ReducedForm.frame_zero]
    exact τ.chartValue_frame_zero _ _ _ _
  isOpen_W n x := (τ.regular b n.len x).1
  continuousOn_F n x := (τ.regular b n.len x).2.1
  continuousOn_F_symm n x := (τ.regular b n.len x).2.2

theorem exists_chart (p : RealizationModel S) : ∃ c : τ.Chart, p ∈ c.baseSet := by
  obtain ⟨⟨n, x, t⟩, rfl⟩ := Quot.mk_surjective p
  let r := reducedForm x t
  let b : CorePoint S := r.point
  refine ⟨τ.chartAt b, ?_⟩
  change τ.goodAt b x t
  rw [τ.goodAt_eq b x t r]
  change (τ.chartValue b r.q r.core (deltaMap r.deg r.inner)).good
  rw [chartValue, ite_eq_left (show r.q ≤ b.1 from le_rfl)]
  refine ⟨rfl, fun i => ?_⟩
  have := r.deg_epi
  obtain ⟨j, hj⟩ := SimplexCategory.epi_iff_surjective.mp r.deg_epi i
  exact (deltaMap_weight_pos r.deg r.inner i).mpr ⟨j, hj, r.inner_pos j⟩

def universalMicrobundle :
    TopologicalMicrobundle (RealizationModel S) τ.Total (RealFiber k) :=
  τ.microbundle τ.exists_chart

theorem isClosed_range_universalSection : IsClosed (range τ.universalMicrobundle.sectionMap) :=
  τ.isClosed_range_zeroSection τ.exists_chart

end SimplicialTwist

end Novikov
