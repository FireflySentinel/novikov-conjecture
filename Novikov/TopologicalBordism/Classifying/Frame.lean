module

public import Novikov.Microbundle.Statements
public import OAI.GeometricTopology.InvarianceOfDomain.Embeddings

@[expose] public section

noncomputable section

open Set Function Topology Filter Metric

namespace Novikov

open TopologicalMicrobundle

universe u v w

variable {n : ℕ} {B : Type u} {E : Type v} [TopologicalSpace B] [TopologicalSpace E]

local notation "V" => (Fin n → ℝ)

structure MFrame (γ : TopologicalMicrobundle B E (Fin n → ℝ)) (A : Type w)
    [TopologicalSpace A] where
  base : C(A, B)
  toFun : C(A × (Fin n → ℝ), E)
  projection : ∀ a v, γ.projection (toFun (a, v)) = base a
  zero : ∀ a, toFun (a, 0) = γ.sectionMap (base a)
  injective : ∀ a, Injective fun v => toFun (a, v)

namespace MFrame

variable {γ : TopologicalMicrobundle B E (Fin n → ℝ)} {A A' : Type w} [TopologicalSpace A]
  [TopologicalSpace A']

theorem eq_of_toFun {F G : MFrame γ A} (h : ∀ a v, F.toFun (a, v) = G.toFun (a, v)) : F = G := by
  have h1 : F.toFun = G.toFun := ContinuousMap.ext fun z => h z.1 z.2
  have h2 : F.base = G.base := ContinuousMap.ext fun a => by
    rw [← F.projection a 0, ← G.projection a 0, h1]
  cases F
  cases G
  subst h1 h2
  rfl

def comp (F : MFrame γ A) (h : C(A', A)) : MFrame γ A' where
  base := F.base.comp h
  toFun := F.toFun.comp (h.prodMap (ContinuousMap.id _))
  projection a v := F.projection (h a) v
  zero a := F.zero (h a)
  injective a := F.injective (h a)

def startPoint (A : Type w) [TopologicalSpace A] : C(A, unitInterval × A) :=
  ⟨fun a => (0, a), continuous_const.prodMk continuous_id⟩

def endPoint (A : Type w) [TopologicalSpace A] : C(A, unitInterval × A) :=
  ⟨fun a => (1, a), continuous_const.prodMk continuous_id⟩

def Homotopic (F G : MFrame γ A) : Prop :=
  ∃ H : MFrame γ (unitInterval × A), H.comp (startPoint A) = F ∧ H.comp (endPoint A) = G

theorem comp_homotopy (F : MFrame γ A) {h₀ h₁ : C(A', A)} (H : h₀.Homotopy h₁) :
    Homotopic (F.comp h₀) (F.comp h₁) := by
  refine ⟨F.comp H.toContinuousMap, eq_of_toFun fun a v => ?_, eq_of_toFun fun a v => ?_⟩
  · change F.toFun (H (0, a), v) = F.toFun (h₀ a, v)
    rw [H.apply_zero]
  · change F.toFun (H (1, a), v) = F.toFun (h₁ a, v)
    rw [H.apply_one]

theorem Homotopic.refl (F : MFrame γ A) : Homotopic F F :=
  ⟨F.comp ⟨Prod.snd, continuous_snd⟩, rfl, rfl⟩

theorem Homotopic.symm {F G : MFrame γ A} (h : Homotopic F G) : Homotopic G F := by
  obtain ⟨H, h0, h1⟩ := h
  refine ⟨H.comp ⟨fun z => (unitInterval.symm z.1, z.2),
    (unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd⟩,
    eq_of_toFun fun a v => ?_, eq_of_toFun fun a v => ?_⟩
  · change H.toFun ((unitInterval.symm 0, a), v) = G.toFun (a, v)
    rw [unitInterval.symm_zero, ← h1]
    rfl
  · change H.toFun ((unitInterval.symm 1, a), v) = F.toFun (a, v)
    rw [unitInterval.symm_one, ← h0]
    rfl

theorem Homotopic.trans {F G K : MFrame γ A} (h : Homotopic F G) (h' : Homotopic G K) :
    Homotopic F K := by
  obtain ⟨H, h0, h1⟩ := h
  obtain ⟨H', h0', h1'⟩ := h'
  set s : unitInterval → unitInterval := fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ))
  set s' : unitInterval → unitInterval := fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)
  have hs : Continuous s := continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)
  have hs' : Continuous s' := continuous_projIcc.comp
    ((continuous_const.mul continuous_subtype_val).sub continuous_const)
  have hmid : ∀ a v, H.toFun ((1, a), v) = H'.toFun ((0, a), v) := fun a v => by
    have e1 := congrArg (fun X : MFrame γ A => X.toFun (a, v)) h1
    have e2 := congrArg (fun X : MFrame γ A => X.toFun (a, v)) h0'
    exact e1.trans e2.symm
  have hmidb (a : A) : H.base (1, a) = H'.base (0, a) := by
    rw [← H.projection (1, a) 0, ← H'.projection (0, a) 0, hmid]
  have hhalf (t : unitInterval) (ht : (t : ℝ) = 1 / 2) : s t = 1 ∧ s' t = 0 := by
    constructor
    · change projIcc 0 1 zero_le_one (2 * (t : ℝ)) = 1
      rw [ht, show (2 : ℝ) * (1 / 2) = 1 by norm_num, projIcc_right]
      rfl
    · change projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1) = 0
      rw [ht, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, projIcc_left]
      rfl
  let T : (unitInterval × A) × V → E := fun z =>
    if (z.1.1 : ℝ) ≤ 1 / 2 then H.toFun ((s z.1.1, z.1.2), z.2)
    else H'.toFun ((s' z.1.1, z.1.2), z.2)
  let b : unitInterval × A → B := fun z =>
    if (z.1 : ℝ) ≤ 1 / 2 then H.base (s z.1, z.2) else H'.base (s' z.1, z.2)
  have hT : Continuous T := by
    refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp
      (continuous_fst.comp continuous_fst)) continuous_const fun z hz => ?_
    · exact H.toFun.continuous.comp (((hs.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_snd.comp continuous_fst)).prodMk continuous_snd)
    · exact H'.toFun.continuous.comp (((hs'.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_snd.comp continuous_fst)).prodMk continuous_snd)
    · rw [(hhalf _ hz).1, (hhalf _ hz).2]
      exact hmid _ _
  have hb : Continuous b := by
    refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_fst) continuous_const
      fun z hz => ?_
    · exact H.base.continuous.comp ((hs.comp continuous_fst).prodMk continuous_snd)
    · exact H'.base.continuous.comp ((hs'.comp continuous_fst).prodMk continuous_snd)
    · rw [(hhalf _ hz).1, (hhalf _ hz).2]
      exact hmidb _
  let M : MFrame γ (unitInterval × A) :=
    { base := ⟨b, hb⟩
      toFun := ⟨T, hT⟩
      projection := fun z x => by
        change γ.projection (T (z, x)) = b z
        simp only [T, b]
        split
        · exact H.projection _ _
        · exact H'.projection _ _
      zero := fun z => by
        change T (z, 0) = γ.sectionMap (b z)
        simp only [T, b]
        split
        · exact H.zero _
        · exact H'.zero _
      injective := fun z x y hxy => by
        change T (z, x) = T (z, y) at hxy
        simp only [T] at hxy
        split at hxy
        · exact H.injective _ hxy
        · exact H'.injective _ hxy }
  refine ⟨M, eq_of_toFun fun a x => ?_, eq_of_toFun fun a x => ?_⟩
  · change T ((0, a), x) = F.toFun (a, x)
    have e : s 0 = 0 := by
      change projIcc 0 1 zero_le_one (2 * (0 : ℝ)) = 0
      rw [mul_zero, projIcc_left]
      rfl
    simp only [T]
    rw [ite_eq_left (show ((0 : unitInterval) : ℝ) ≤ 1 / 2 by norm_num), e, ← h0]
    rfl
  · change T ((1, a), x) = K.toFun (a, x)
    have e : s' 1 = 1 := by
      change projIcc 0 1 zero_le_one (2 * (1 : ℝ) - 1) = 1
      rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num, projIcc_right]
      rfl
    simp only [T]
    rw [ite_eq_right (show ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2 by norm_num), e, ← h1']
    rfl

theorem Homotopic.comp {F G : MFrame γ A} (h : Homotopic F G) (k : C(A', A)) :
    Homotopic (F.comp k) (G.comp k) := by
  obtain ⟨H, h0, h1⟩ := h
  refine ⟨H.comp ((ContinuousMap.id unitInterval).prodMap k), eq_of_toFun fun a v => ?_,
    eq_of_toFun fun a v => ?_⟩
  · exact congrArg (fun X : MFrame γ A => X.toFun (k a, v)) h0
  · exact congrArg (fun X : MFrame γ A => X.toFun (k a, v)) h1

def act (F : MFrame γ A) (w : C(A, Kister.Embeddings n)) : MFrame γ A where
  base := F.base
  toFun := ⟨fun z => F.toFun (z.1, (w z.1).1 z.2), F.toFun.continuous.comp
    (continuous_fst.prodMk (continuous_eval.comp
      (((continuous_subtype_val.comp w.continuous).comp continuous_fst).prodMk continuous_snd)))⟩
  projection a v := F.projection a _
  zero a := by
    change F.toFun (a, (w a).1 0) = _
    rw [(w a).2.2]
    exact F.zero a
  injective a := (F.injective a).comp (w a).2.1

theorem act_homotopic (F : MFrame γ A) {w₀ w₁ : C(A, Kister.Embeddings n)}
    (W : w₀.Homotopy w₁) : Homotopic (F.act w₀) (F.act w₁) := by
  refine ⟨(F.comp ⟨Prod.snd, continuous_snd⟩).act W.toContinuousMap,
    eq_of_toFun fun a v => ?_, eq_of_toFun fun a v => ?_⟩
  · change F.toFun (a, (W (0, a)).1 v) = F.toFun (a, (w₀ a).1 v)
    rw [W.apply_zero]
  · change F.toFun (a, (W (1, a)).1 v) = F.toFun (a, (w₁ a).1 v)
    rw [W.apply_one]

end MFrame

def identityEmbedding (n : ℕ) : Kister.Embeddings n :=
  ⟨ContinuousMap.id _, injective_id, rfl⟩

def compression (ε t : ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  ((1 - t) + t * (ε / (ε + ‖v‖))) • v

theorem norm_compression {ε t : ℝ} (hε : 0 < ε) (ht : t ∈ Icc (0 : ℝ) 1) (v : Fin n → ℝ) :
    ‖compression ε t v‖ = (1 - t) * ‖v‖ + t * (ε * ‖v‖ / (ε + ‖v‖)) := by
  have h : 0 ≤ (1 - t) + t * (ε / (ε + ‖v‖)) :=
    add_nonneg (sub_nonneg.mpr ht.2) (mul_nonneg ht.1
      (div_nonneg hε.le (add_nonneg hε.le (norm_nonneg v))))
  rw [compression, norm_smul, Real.norm_of_nonneg h]
  ring

theorem injective_compression {ε t : ℝ} (hε : 0 < ε) (ht : t ∈ Icc (0 : ℝ) 1) :
    Injective (compression (n := n) ε t) := by
  intro v w h
  have hmono : StrictMonoOn (fun r : ℝ => (1 - t) * r + t * (ε * r / (ε + r))) (Ici 0) := by
    intro a ha b hb hab
    have ha0 : 0 < ε + a := add_pos_of_pos_of_nonneg hε ha
    have hb0 : 0 < ε + b := add_pos_of_pos_of_nonneg hε hb
    have h1 : ε * a / (ε + a) < ε * b / (ε + b) := by
      rw [div_lt_div_iff₀ ha0 hb0]
      nlinarith [mul_lt_mul_of_pos_left hab (mul_pos hε hε)]
    change (1 - t) * a + t * (ε * a / (ε + a)) < (1 - t) * b + t * (ε * b / (ε + b))
    rcases ht.1.lt_or_eq with h0 | h0
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hab.le (sub_nonneg.mpr ht.2))
        (mul_lt_mul_of_pos_left h1 h0)
    · rw [← h0]
      simpa using hab
  have hn : ‖v‖ = ‖w‖ := by
    refine hmono.injOn (norm_nonneg v) (norm_nonneg w) ?_
    change (1 - t) * ‖v‖ + t * (ε * ‖v‖ / (ε + ‖v‖)) =
      (1 - t) * ‖w‖ + t * (ε * ‖w‖ / (ε + ‖w‖))
    rw [← norm_compression hε ht, ← norm_compression hε ht, h]
  have hpos : 0 < (1 - t) + t * (ε / (ε + ‖w‖)) := by
    have h1 : 0 < ε / (ε + ‖w‖) := div_pos hε (add_pos_of_pos_of_nonneg hε (norm_nonneg w))
    rcases ht.1.lt_or_eq with h0 | h0
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos h0 h1)
    · rw [← h0]
      norm_num
  unfold compression at h
  rw [hn] at h
  exact smul_right_injective _ hpos.ne' h

theorem continuous_compression {ε : ℝ} (hε : 0 < ε) {Y : Type*} [TopologicalSpace Y]
    {t : Y → ℝ} {v : Y → Fin n → ℝ} (ht : Continuous t) (hv : Continuous v) :
    Continuous fun y => compression ε (t y) (v y) := by
  refine ((continuous_const.sub ht).add (ht.mul (continuous_const.div
    (continuous_const.add hv.norm) fun y => ?_))).smul hv
  exact (add_pos_of_pos_of_nonneg hε (norm_nonneg _)).ne'

def compressionPath {ε : ℝ} (hε : 0 < ε) : C(unitInterval, Kister.Embeddings n) where
  toFun t := ⟨⟨compression ε t, continuous_compression hε continuous_const continuous_id⟩,
    injective_compression hε t.2, smul_zero _⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    exact continuous_compression hε (continuous_subtype_val.comp continuous_fst) continuous_snd

theorem norm_compression_one_lt {ε : ℝ} (hε : 0 < ε) (v : Fin n → ℝ) :
    ‖compression ε 1 v‖ < ε := by
  rw [norm_compression hε ⟨zero_le_one, le_rfl⟩, sub_self, zero_mul, zero_add, one_mul,
    div_lt_iff₀ (add_pos_of_pos_of_nonneg hε (norm_nonneg v))]
  nlinarith [mul_pos hε hε]

namespace MFrame

variable {γ : TopologicalMicrobundle B E (Fin n → ℝ)} {A : Type w} [TopologicalSpace A]

def compress (F : MFrame γ A) {ε : ℝ} (hε : 0 < ε) : MFrame γ A :=
  F.act (ContinuousMap.const A (compressionPath hε 1))

theorem homotopic_compress (F : MFrame γ A) {ε : ℝ} (hε : 0 < ε) :
    Homotopic F (F.compress hε) := by
  have W : (ContinuousMap.const A (identityEmbedding n)).Homotopy
      (ContinuousMap.const A (compressionPath hε 1)) :=
    { toContinuousMap := (compressionPath hε).comp ⟨Prod.fst, continuous_fst⟩
      map_zero_left := fun _ => by
        refine Subtype.ext (ContinuousMap.ext fun v => ?_)
        change compression ε 0 v = v
        rw [compression, sub_zero, zero_mul, add_zero, one_smul]
      map_one_left := fun _ => rfl }
  have h := F.act_homotopic W
  have e : F.act (ContinuousMap.const A (identityEmbedding n)) = F := eq_of_toFun fun _ _ => rfl
  rwa [e] at h

theorem exists_uniform_ball [CompactSpace A] {W : Set (A × (Fin n → ℝ))} (hW : IsOpen W)
    (h0 : ∀ a, (a, 0) ∈ W) : ∃ ε : ℝ, 0 < ε ∧ ∀ a v, ‖v‖ < ε → (a, v) ∈ W := by
  have h : ∀ᶠ v : Fin n → ℝ in 𝓝 0, ∀ a ∈ (univ : Set A), (a, v) ∈ W := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun a _ => ?_
    have hc : Continuous fun z : (Fin n → ℝ) × A => (z.2, z.1) := continuous_swap
    exact hc.continuousAt.preimage_mem_nhds (hW.mem_nhds (h0 a))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp h
  exact ⟨ε, hε, fun a v hv => hball (by rwa [dist_zero_right]) a (mem_univ a)⟩

theorem homotopic_act_surjective (F : MFrame γ A) (w : C(A, Kister.Embeddings n)) :
    ∃ w' : C(A, Kister.Embeddings n), (∀ a, Surjective (w' a).1) ∧
      Homotopic (F.act w) (F.act w') := by
  obtain ⟨D, h0, h1, -⟩ := Kister.exists_deformation n
  let w' : C(A, Kister.Embeddings n) :=
    ⟨fun a => D (w a, 1), D.continuous.comp (w.continuous.prodMk continuous_const)⟩
  have W : w.Homotopy w' :=
    { toContinuousMap := D.comp ⟨fun z => (w z.2, z.1),
        (w.continuous.comp continuous_snd).prodMk continuous_fst⟩
      map_zero_left := fun a => h0 (w a)
      map_one_left := fun _ => rfl }
  exact ⟨w', fun a => h1 (w a), F.act_homotopic W⟩

end MFrame

section Bundle

variable {γ : TopologicalMicrobundle B E (Fin n → ℝ)} (T : γ.EuclideanBundleNeighborhood)

structure BundleChart (γ : TopologicalMicrobundle B E (Fin n → ℝ)) (W : Set B) where
  map : OpenPartialHomeomorph (B × (Fin n → ℝ)) E
  isOpen : IsOpen W
  source_eq : map.source = W ×ˢ univ
  target_eq : map.target = γ.projection ⁻¹' W
  projection_eq : ∀ z ∈ map.source, γ.projection (map z) = z.1
  zero_eq : ∀ b ∈ W, map (b, 0) = γ.sectionMap b

def IsFiberBundle (γ : TopologicalMicrobundle B E (Fin n → ℝ)) : Prop :=
  ∀ b : B, ∃ W : Set B, b ∈ W ∧ Nonempty (BundleChart γ W)

namespace BundleChart

variable {W : Set B} (c : BundleChart γ W)

theorem mem_target {e : E} (h : γ.projection e ∈ W) : e ∈ c.map.target := by
  rw [c.target_eq]
  exact h

theorem symm_fst {e : E} (h : γ.projection e ∈ W) : (c.map.symm e).1 = γ.projection e := by
  have ht := c.mem_target h
  rw [← c.projection_eq _ (c.map.map_target ht), c.map.right_inv ht]

theorem mem_source {b : B} (h : b ∈ W) (v : Fin n → ℝ) : (b, v) ∈ c.map.source := by
  rw [c.source_eq]
  exact ⟨h, mem_univ _⟩

theorem apply_symm {e : E} (h : γ.projection e ∈ W) :
    c.map (γ.projection e, (c.map.symm e).2) = e := by
  rw [← c.symm_fst h]
  exact c.map.right_inv (c.mem_target h)

theorem symm_apply {b : B} (h : b ∈ W) (v : Fin n → ℝ) : c.map.symm (c.map (b, v)) = (b, v) :=
  c.map.left_inv (c.mem_source h v)

end BundleChart

namespace MFrame

variable {A : Type w} [TopologicalSpace A] (F : MFrame γ A)

def coordinates {W : Set B} (c : BundleChart γ W) (z : A × (Fin n → ℝ)) : A × (Fin n → ℝ) :=
  (z.1, (c.map.symm (F.toFun z)).2)

theorem isOpen_coordinates_image {W : Set B} (c : BundleChart γ W) {O : Set (A × (Fin n → ℝ))}
    (hO : IsOpen O) (hOW : ∀ z ∈ O, F.base z.1 ∈ W) : IsOpen (F.coordinates c '' O) := by
  have hmem (z) (hz : z ∈ O) : γ.projection (F.toFun z) ∈ W := by
    rw [F.projection z.1 z.2]
    exact hOW z hz
  refine isOpen_image_of_fiber_injective hO ?_ (fun _ _ => rfl) fun z hz z' hz' h => ?_
  · refine continuous_fst.continuousOn.prodMk (continuous_snd.comp_continuousOn ?_)
    exact c.map.continuousOn_symm.comp F.toFun.continuous.continuousOn fun z hz =>
      c.mem_target (hmem z hz)
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h3 : F.toFun z = F.toFun z' := by
      rw [← c.apply_symm (hmem z hz), ← c.apply_symm (hmem z' hz'), F.projection z.1 z.2,
        F.projection z'.1 z'.2, h1, h2]
    refine Prod.ext h1 (F.injective z.1 (h3.trans ?_))
    change F.toFun (z'.1, z'.2) = F.toFun (z.1, z'.2)
    rw [h1]

end MFrame

end Bundle

section Trivial

variable (n)

def trivialMicrobundle (A : Type w) [TopologicalSpace A] :
    TopologicalMicrobundle A (A × (Fin n → ℝ)) (Fin n → ℝ) where
  sectionMap := ⟨fun a => (a, 0), continuous_id.prodMk continuous_const⟩
  projection := ⟨Prod.fst, continuous_fst⟩
  projection_section _ := rfl
  localCoordinates _ := ⟨OpenPartialHomeomorph.refl _, mem_univ _, fun _ _ => rfl, fun _ _ => rfl⟩

end Trivial

namespace MFrame

variable {γ : TopologicalMicrobundle B E (Fin n → ℝ)} {A : Type w} [TopologicalSpace A]

theorem isOpenEmbedding_fiber (hγ : IsFiberBundle γ) (F : MFrame γ A) (a : A) :
    IsOpenEmbedding fun v : Fin n → ℝ =>
      (⟨F.toFun (a, v), F.projection a v⟩ : {e : E // γ.projection e = F.base a}) := by
  obtain ⟨W, ha, ⟨c⟩⟩ := hγ (F.base a)
  let h : (Fin n → ℝ) ≃ₜ {e : E // γ.projection e = F.base a} :=
    { toFun := fun v => ⟨c.map (F.base a, v), c.projection_eq _ (c.mem_source ha v)⟩
      invFun := fun e => (c.map.symm e.1).2
      left_inv := fun v => by
        change (c.map.symm (c.map (F.base a, v))).2 = v
        rw [c.symm_apply ha]
      right_inv := fun e => by
        refine Subtype.ext ?_
        have he : γ.projection e.1 ∈ W := by
          rw [e.2]
          exact ha
        conv_rhs => rw [← c.apply_symm he]
        rw [e.2]
      continuous_toFun := Continuous.subtype_mk (c.map.continuousOn.comp_continuous
        (continuous_const.prodMk continuous_id) fun v => c.mem_source ha v) _
      continuous_invFun := continuous_snd.comp (c.map.continuousOn_symm.comp_continuous
        continuous_subtype_val fun e => c.mem_target (by rw [e.2]; exact ha)) }
  set g : (Fin n → ℝ) → Fin n → ℝ := fun v => (c.map.symm (F.toFun (a, v))).2
  have hmem (v : Fin n → ℝ) : γ.projection (F.toFun (a, v)) ∈ W := by
    rw [F.projection]
    exact ha
  have hg : Continuous g := continuous_snd.comp (c.map.continuousOn_symm.comp_continuous
    (F.toFun.continuous.comp (continuous_const.prodMk continuous_id)) fun v =>
      c.mem_target (hmem v))
  have hgi : Injective g := by
    intro v w hvw
    refine F.injective a ?_
    change F.toFun (a, v) = F.toFun (a, w)
    rw [← c.apply_symm (hmem v), ← c.apply_symm (hmem w), F.projection a v, F.projection a w,
      show (c.map.symm (F.toFun (a, v))).2 = (c.map.symm (F.toFun (a, w))).2 from hvw]
  have hgo : IsOpenEmbedding g := IsOpenEmbedding.of_continuous_injective_isOpenMap hg hgi
    fun O hO => OAI.GeometricTopology.InvarianceOfDomain.open_eqdim rfl hg.continuousOn
      hgi.injOn hO
  have e : (fun v => (⟨F.toFun (a, v), F.projection a v⟩ :
      {e : E // γ.projection e = F.base a})) = h ∘ g := by
    funext v
    refine Subtype.ext ?_
    change F.toFun (a, v) = c.map (F.base a, g v)
    conv_lhs => rw [← c.apply_symm (hmem v), F.projection]
  rw [e]
  exact h.isOpenEmbedding.comp hgo

def microbundleMap (hγ : IsFiberBundle γ) (F : MFrame γ A) :
    MicrobundleMap (trivialMicrobundle n A) γ F.base where
  domain := univ
  isOpen_domain := isOpen_univ
  section_mem _ := mem_univ _
  toFun := F.toFun
  continuousOn := F.toFun.continuous.continuousOn
  section_eq := F.zero
  projection_eq z _ := F.projection z.1 z.2
  isOpenEmbedding_fiber a := by
    let h : (Fin n → ℝ) ≃ₜ {z : (univ : Set (A × (Fin n → ℝ))) //
        (trivialMicrobundle n A).projection z = a} :=
      { toFun := fun v => ⟨⟨(a, v), mem_univ _⟩, rfl⟩
        invFun := fun z => z.1.1.2
        left_inv := fun _ => rfl
        right_inv := fun z => Subtype.ext (Subtype.ext (Prod.ext z.2.symm rfl))
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have e := (F.isOpenEmbedding_fiber hγ a).comp h.symm.isOpenEmbedding
    refine (congrArg IsOpenEmbedding (funext fun z => Subtype.ext ?_)).mp e
    change F.toFun (a, z.1.1.2) = F.toFun z.1.1
    rw [show z.1.1 = (a, z.1.1.2) from Prod.ext z.2 rfl]

theorem exists_homotopy_extension [CompactSpace A] [T2Space A] (hγ : IsFiberBundle γ)
    (F : MFrame γ A) (K : C(unitInterval × A, B)) (hK : ∀ a, K (0, a) = F.base a) :
    ∃ H : MFrame γ (unitInterval × A), H.base = K ∧ Homotopic F (H.comp (startPoint A)) := by
  obtain ⟨G, ⟨W₀, hW₀, hW₀s, -, hG₀⟩, -⟩ := microbundleMap_homotopy_relative
    (trivialMicrobundle n A) γ (F.microbundleMap hγ) K hK (C := ∅) (N := ∅) isClosed_empty
    isOpen_empty (empty_subset _) (fun _ _ h => (notMem_empty _ h).elim)
  have h1 : IsOpen {z : (unitInterval × A) × (Fin n → ℝ) | (z.1.1, (z.1.2, z.2)) ∈ G.domain} :=
    G.isOpen_domain.preimage (by fun_prop)
  have h2 : IsOpen {z : (unitInterval × A) × (Fin n → ℝ) | (z.1.2, z.2) ∈ W₀} :=
    hW₀.preimage (by fun_prop)
  obtain ⟨ε₁, hε₁, hb₁⟩ := exists_uniform_ball h1 fun z => G.section_mem z
  obtain ⟨ε₂, hε₂, hb₂⟩ := exists_uniform_ball h2 fun z => hW₀s ⟨z.2, rfl⟩
  set ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  set c : (Fin n → ℝ) → Fin n → ℝ := compression ε 1
  have hc : Continuous c := continuous_compression hε continuous_const continuous_id
  have hmem (z : unitInterval × A) (v : Fin n → ℝ) : (z.1, (z.2, c v)) ∈ G.domain :=
    hb₁ z _ ((norm_compression_one_lt hε v).trans_le (min_le_left _ _))
  have hcz : c 0 = 0 := smul_zero _
  let H : MFrame γ (unitInterval × A) :=
    { base := K
      toFun := ⟨fun z => G.toFun (z.1.1, (z.1.2, c z.2)),
        G.continuousOn.comp_continuous (by fun_prop) fun z => hmem z.1 z.2⟩
      projection := fun z v => G.projection_eq _ (hmem z v)
      zero := fun z => by
        change G.toFun (z.1, (z.2, c 0)) = γ.sectionMap (K z)
        rw [hcz]
        exact G.section_eq z
      injective := fun z v w h => by
        change G.toFun (z.1, (z.2, c v)) = G.toFun (z.1, (z.2, c w)) at h
        have hf := (G.isOpenEmbedding_fiber z).injective
          (a₁ := ⟨⟨(z.1, (z.2, c v)), hmem z v⟩, rfl⟩)
          (a₂ := ⟨⟨(z.1, (z.2, c w)), hmem z w⟩, rfl⟩) (Subtype.ext h)
        exact injective_compression hε ⟨zero_le_one, le_rfl⟩
          (congrArg (fun q => q.1.1.2.2) hf) }
  refine ⟨H, rfl, ?_⟩
  have e : H.comp (startPoint A) = F.compress hε := eq_of_toFun fun a v => by
    change G.toFun (0, (a, c v)) = F.toFun (a, c v)
    exact (hG₀ _ (hb₂ (0, a) _ ((norm_compression_one_lt hε v).trans_le (min_le_right _ _)))).2
  rw [e]
  exact F.homotopic_compress hε

theorem exists_homotopic_of_homotopy [CompactSpace A] [T2Space A] (hγ : IsFiberBundle γ)
    (F : MFrame γ A) {b : C(A, B)} (h : F.base.Homotopy b) :
    ∃ G : MFrame γ A, G.base = b ∧ Homotopic F G := by
  obtain ⟨H, hH, h0⟩ := exists_homotopy_extension hγ F h.toContinuousMap h.apply_zero
  refine ⟨H.comp (endPoint A), ?_, h0.trans ⟨H, rfl, rfl⟩⟩
  refine ContinuousMap.ext fun a => ?_
  change H.base (1, a) = b a
  rw [hH]
  exact h.apply_one a

theorem exists_surjective_homotopic [CompactSpace A] [T2Space A] (hγ : IsFiberBundle γ)
    (hA : IsEuclideanNeighborhoodRetract A) (F : MFrame γ A) :
    ∃ G : MFrame γ A, G.base = F.base ∧ Homotopic F G ∧
      ∀ a e, γ.projection e = F.base a → ∃ v, G.toFun (a, v) = e := by
  set ψ := F.base
  set ξ := γ.comap ψ
  set r : (Fin n → ℝ) → Fin n → ℝ := compression 1 1
  have hr : Continuous r := continuous_compression one_pos continuous_const continuous_id
  have hri : Injective r := injective_compression one_pos ⟨zero_le_one, le_rfl⟩
  have hro : IsOpenMap r := fun O hO => OAI.GeometricTopology.InvarianceOfDomain.open_eqdim rfl
    hr.continuousOn hri.injOn hO
  have hr0 : r 0 = 0 := smul_zero _
  let ι : A × (Fin n → ℝ) → {z : A × E // ψ z.1 = γ.projection z.2} := fun z =>
    ⟨(z.1, F.toFun (z.1, r z.2)), (F.projection _ _).symm⟩
  have hιc : Continuous ι := Continuous.subtype_mk (continuous_fst.prodMk
    (F.toFun.continuous.comp (continuous_fst.prodMk (hr.comp continuous_snd)))) _
  have hιi : Injective ι := by
    intro z z' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (congrArg Subtype.val h)
    refine Prod.ext h1 (hri (F.injective z.1 (h2.trans ?_)))
    change F.toFun (z'.1, r z'.2) = F.toFun (z.1, r z'.2)
    rw [h1]
  have hιo : IsOpenMap ι := by
    intro O hO
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨⟨a₀, v₀⟩, h₀, rfl⟩
    obtain ⟨Wc, ha₀, ⟨c⟩⟩ := hγ (ψ a₀)
    set O' : Set (A × (Fin n → ℝ)) :=
      Prod.map id r '' (O ∩ {z | ψ z.1 ∈ Wc})
    have hO' : IsOpen O' := (IsOpenMap.id.prodMap hro) _
      (hO.inter (c.isOpen.preimage (ψ.continuous.comp continuous_fst)))
    have hOW : ∀ z ∈ O', ψ z.1 ∈ Wc := by
      rintro _ ⟨z, hz, rfl⟩
      exact hz.2
    have himg := F.isOpen_coordinates_image c hO' hOW
    set κ : {z : A × E // ψ z.1 = γ.projection z.2} → A × (Fin n → ℝ) :=
      fun q => (q.1.1, (c.map.symm q.1.2).2)
    set D : Set {z : A × E // ψ z.1 = γ.projection z.2} := {q | ψ q.1.1 ∈ Wc}
    have hD : IsOpen D := c.isOpen.preimage
      (ψ.continuous.comp (continuous_fst.comp continuous_subtype_val))
    have hκ : ContinuousOn κ D := by
      refine (continuous_fst.comp continuous_subtype_val).continuousOn.prodMk
        (continuous_snd.comp_continuousOn (c.map.continuousOn_symm.comp
          (continuous_snd.comp continuous_subtype_val).continuousOn fun q hq => c.mem_target ?_))
      rw [← q.2]
      exact hq
    have hn : D ∩ κ ⁻¹' (F.coordinates c '' O') ∈ 𝓝 (ι (a₀, v₀)) := by
      refine (hκ.isOpen_inter_preimage hD himg).mem_nhds ⟨ha₀, ?_⟩
      exact ⟨(a₀, r v₀), ⟨(a₀, v₀), ⟨h₀, ha₀⟩, rfl⟩, rfl⟩
    refine mem_of_superset hn ?_
    rintro q ⟨hqD, z', ⟨z, hz, rfl⟩, he⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    change z.1 = q.1.1 at h1
    refine ⟨z, hz.1, Subtype.ext (Prod.ext h1 ?_)⟩
    change F.toFun (z.1, r z.2) = q.1.2
    have hp1 : γ.projection (F.toFun (z.1, r z.2)) ∈ Wc := by
      rw [F.projection]
      exact hz.2
    have hp2 : γ.projection q.1.2 ∈ Wc := by
      rw [← q.2]
      exact hqD
    have h3 : (c.map.symm (F.toFun (z.1, r z.2))).2 = (c.map.symm q.1.2).2 := h2
    rw [← c.apply_symm hp1, ← c.apply_symm hp2, F.projection, ← q.2, h3, h1]
  have hemb : IsOpenEmbedding ι := IsOpenEmbedding.of_continuous_injective_isOpenMap hιc hιi hιo
  have hbundle (a₀ : A) : ∃ (W : Set A) (φ : OpenPartialHomeomorph (A × (Fin n → ℝ))
      {z : A × E // ψ z.1 = γ.projection z.2}), a₀ ∈ W ∧ IsOpen W ∧ φ.source = W ×ˢ univ ∧
      φ.target = univ ∩ ξ.projection ⁻¹' W ∧ (∀ z ∈ φ.source, ξ.projection (φ z) = z.1) ∧
      ∀ y ∈ W, φ (y, 0) = ξ.sectionMap y := by
    obtain ⟨Wc, ha₀, ⟨c⟩⟩ := hγ (ψ a₀)
    have hmem (q : {z : A × E // ψ z.1 = γ.projection z.2}) (hq : ψ q.1.1 ∈ Wc) :
        γ.projection q.1.2 ∈ Wc := by
      rw [← q.2]
      exact hq
    classical
    let φ : OpenPartialHomeomorph (A × (Fin n → ℝ)) {z : A × E // ψ z.1 = γ.projection z.2} :=
      { toFun := fun w => if h : ψ w.1 ∈ Wc then
          ⟨(w.1, c.map (ψ w.1, w.2)), (c.projection_eq _ (c.mem_source h _)).symm⟩
          else ξ.sectionMap w.1
        invFun := fun q => (q.1.1, (c.map.symm q.1.2).2)
        source := (ψ ⁻¹' Wc) ×ˢ univ
        target := {q | ψ q.1.1 ∈ Wc}
        map_source' := fun w hw => by
          have h : ψ w.1 ∈ Wc := hw.1
          simp only [dite_eq_left h]
          exact h
        map_target' := fun q hq => ⟨hq, mem_univ _⟩
        left_inv' := fun w hw => by
          have h : ψ w.1 ∈ Wc := hw.1
          simp only [dite_eq_left h]
          refine Prod.ext rfl ?_
          change (c.map.symm (c.map (ψ w.1, w.2))).2 = w.2
          rw [c.symm_apply h]
        right_inv' := fun q hq => by
          have h : ψ q.1.1 ∈ Wc := hq
          simp only [dite_eq_left h]
          refine Subtype.ext (Prod.ext rfl ?_)
          change c.map (ψ q.1.1, (c.map.symm q.1.2).2) = q.1.2
          rw [q.2]
          exact c.apply_symm (hmem q hq)
        open_source := (c.isOpen.preimage ψ.continuous).prod isOpen_univ
        open_target := c.isOpen.preimage
          (ψ.continuous.comp (continuous_fst.comp continuous_subtype_val))
        continuousOn_toFun := by
          apply IsInducing.subtypeVal.continuousOn_iff.mpr
          have h : ContinuousOn (fun w : A × (Fin n → ℝ) => (w.1, c.map (ψ w.1, w.2)))
              ((ψ ⁻¹' Wc) ×ˢ univ) :=
            continuous_fst.continuousOn.prodMk (c.map.continuousOn.comp
              ((ψ.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
              fun w hw => c.mem_source hw.1 _)
          refine h.congr fun w hw => ?_
          have hw' : ψ w.1 ∈ Wc := hw.1
          simp only [comp_apply, dite_eq_left hw']
        continuousOn_invFun := by
          refine (continuous_fst.comp continuous_subtype_val).continuousOn.prodMk
            (continuous_snd.comp_continuousOn (c.map.continuousOn_symm.comp
              (continuous_snd.comp continuous_subtype_val).continuousOn
              fun q hq => c.mem_target (hmem q hq))) }
    have hφ (w : A × (Fin n → ℝ)) (h : ψ w.1 ∈ Wc) : φ w =
        ⟨(w.1, c.map (ψ w.1, w.2)), (c.projection_eq _ (c.mem_source h _)).symm⟩ := dite_eq_left h
    refine ⟨ψ ⁻¹' Wc, φ, ha₀, c.isOpen.preimage ψ.continuous, rfl, (univ_inter _).symm,
      fun w hw => ?_, fun y hy => ?_⟩
    · rw [hφ w hw.1]
      rfl
    · rw [hφ (y, 0) hy]
      exact Subtype.ext (Prod.ext rfl (c.zero_eq _ hy))
  let whole : ξ.EuclideanBundleNeighborhood :=
    { total := univ
      isOpen_total := isOpen_univ
      section_mem := fun _ => mem_univ _
      locallyTrivial := hbundle }
  have hsec (y : A) : ι (y, 0) = ξ.sectionMap y := by
    refine Subtype.ext (Prod.ext rfl ?_)
    change F.toFun (y, r 0) = γ.sectionMap (ψ y)
    rw [hr0]
    exact F.zero y
  let image : ξ.EuclideanBundleNeighborhood :=
    { total := range ι
      isOpen_total := hemb.isOpen_range
      section_mem := fun y => ⟨(y, 0), hsec y⟩
      locallyTrivial := fun x => by
        have : Nonempty (A × (Fin n → ℝ)) := ⟨(x, 0)⟩
        refine ⟨univ, hemb.toOpenPartialHomeomorph ι, mem_univ _, isOpen_univ, ?_, ?_,
          fun _ _ => rfl, fun y _ => hsec y⟩
        · rw [hemb.toOpenPartialHomeomorph_source, univ_prod_univ]
        · rw [hemb.toOpenPartialHomeomorph_target, preimage_univ, inter_univ] }
  obtain ⟨h, hp, hs⟩ := kisterMazur_unique ξ hA image whole
  let e : A × (Fin n → ℝ) ≃ₜ {z : A × E // ψ z.1 = γ.projection z.2} :=
    hemb.isEmbedding.toHomeomorph.trans (h.trans (Homeomorph.Set.univ _))
  have he1 (z : A × (Fin n → ℝ)) : (e z).1.1 = z.1 :=
    hp ⟨ι z, ⟨z, rfl⟩⟩
  have he0 (a : A) : e (a, 0) = ξ.sectionMap a := by
    have h1 : (⟨ι (a, 0), ⟨(a, 0), rfl⟩⟩ : image.total) =
        ⟨ξ.sectionMap a, image.section_mem a⟩ := Subtype.ext (hsec a)
    change (h ⟨ι (a, 0), ⟨(a, 0), rfl⟩⟩).1 = _
    rw [h1]
    exact hs a
  let θ : MFrame γ A :=
    { base := ψ
      toFun := ⟨fun z => (e z).1.2,
        continuous_snd.comp (continuous_subtype_val.comp e.continuous)⟩
      projection := fun a v => by
        change γ.projection (e (a, v)).1.2 = ψ a
        rw [← (e (a, v)).2, he1]
      zero := fun a => by
        change (e (a, 0)).1.2 = γ.sectionMap (ψ a)
        rw [he0]
        rfl
      injective := fun a v w hvw => by
        have h1 : e (a, v) = e (a, w) :=
          Subtype.ext (Prod.ext ((he1 (a, v)).trans (he1 (a, w)).symm) hvw)
        exact (Prod.mk.inj (e.injective h1)).2 }
  have hθs (a : A) (x : E) (hx : γ.projection x = ψ a) : ∃ v, θ.toFun (a, v) = x := by
    refine ⟨(e.symm ⟨(a, x), hx.symm⟩).2, ?_⟩
    have h1 : (e.symm ⟨(a, x), hx.symm⟩).1 = a := by
      have h2 := he1 (e.symm ⟨(a, x), hx.symm⟩)
      rw [e.apply_symm_apply] at h2
      exact h2.symm
    change (e (a, (e.symm ⟨(a, x), hx.symm⟩).2)).1.2 = x
    rw [show (a, (e.symm ⟨(a, x), hx.symm⟩).2) = e.symm ⟨(a, x), hx.symm⟩ from
      Prod.ext h1.symm rfl, e.apply_symm_apply]
  have hθe (a : A) (v : Fin n → ℝ) : (e.symm ⟨(a, F.toFun (a, v)), (F.projection _ _).symm⟩).1 =
      a := by
    have h2 := he1 (e.symm ⟨(a, F.toFun (a, v)), (F.projection _ _).symm⟩)
    rw [e.apply_symm_apply] at h2
    exact h2.symm
  let q : A × (Fin n → ℝ) → Fin n → ℝ := fun z =>
    (e.symm ⟨(z.1, F.toFun z), (F.projection _ _).symm⟩).2
  have hq : Continuous q := continuous_snd.comp (e.symm.continuous.comp
    (Continuous.subtype_mk (continuous_fst.prodMk F.toFun.continuous) _))
  have hθq (a : A) (v : Fin n → ℝ) : θ.toFun (a, q (a, v)) = F.toFun (a, v) := by
    change (e (a, (e.symm ⟨(a, F.toFun (a, v)), _⟩).2)).1.2 = F.toFun (a, v)
    rw [show (a, (e.symm ⟨(a, F.toFun (a, v)), (F.projection _ _).symm⟩).2) =
      e.symm ⟨(a, F.toFun (a, v)), (F.projection _ _).symm⟩ from
      Prod.ext (hθe a v).symm rfl, e.apply_symm_apply]
  let w : C(A, Kister.Embeddings n) :=
    ⟨fun a => ⟨⟨fun v => q (a, v), hq.comp (continuous_const.prodMk continuous_id)⟩,
      fun v v' h => F.injective a (by
        change F.toFun (a, v) = F.toFun (a, v')
        rw [← hθq a v, ← hθq a v']
        exact congrArg (fun x => θ.toFun (a, x)) h), by
      change q (a, 0) = 0
      refine θ.injective a ?_
      change θ.toFun (a, q (a, 0)) = θ.toFun (a, 0)
      rw [hθq, F.zero, θ.zero]⟩, Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ hq) _⟩
  have hF : F = θ.act w := eq_of_toFun fun a v => (hθq a v).symm
  obtain ⟨w', hw', hh⟩ := θ.homotopic_act_surjective w
  refine ⟨θ.act w', rfl, hF ▸ hh, fun a x hx => ?_⟩
  obtain ⟨v, hv⟩ := hθs a x hx
  obtain ⟨v', hv'⟩ := hw' a v
  refine ⟨v', ?_⟩
  change θ.toFun (a, (w' a).1 v') = x
  rw [hv', hv]

end MFrame

end Novikov
