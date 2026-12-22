module

public import Novikov.LefschetzDuality.Global

@[expose] public section

noncomputable section

open Set Function Topology unitInterval OAI.Topology.SingularHomology
open OAI.Topology.SingularHomology.Chains OAI.Topology.SingularHomology.BarycentricSubdivision

namespace Novikov.LefschetzDuality

universe u v w

set_option maxSynthPendingDepth 3

section Prism

variable (R : Type v) [CommRing R] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {f g : C(X, Y)} (T : ContinuousMap.Homotopy f g) (n : ℕ)

def prismOp : Chains R X n →ₗ[R] Chains R Y (n + 1) := (Prism.chainHomotopy R T).h n

lemma exists_prismOp_generator : ∃ y : Chains R (I × Simplex n) (n + 1),
    ∀ τ : SingularSimplex X n,
    prismOp R T n (generator τ) =
      push R (T.toContinuousMap.comp (ContinuousMap.prodMk ContinuousMap.fst
        (τ.comp ContinuousMap.snd))) (n + 1) y := by
  unfold prismOp Prism.chainHomotopy CosemisimplicialSpace.Realization.chainHomotopy
  exact ⟨_, fun τ => CosemisimplicialSpace.Realization.evaluate_generator _ _ _⟩

lemma prismOp_supported {S : Set X} {S' : Set Y} (h : ∀ t, ∀ x ∈ S, T (t, x) ∈ S')
    {c : Chains R X n} (hc : c ∈ supportedIn R S n) :
    prismOp R T n c ∈ supportedIn R S' (n + 1) := by
  obtain ⟨y, hy⟩ := exists_prismOp_generator R T n
  have key : supportedIn R S n ≤ (supportedIn R S' (n + 1)).comap (prismOp R T n) := by
    refine supported_le fun τ hτ => ?_
    rw [Submodule.mem_comap, hy]
    exact push_supportedIn R _ (A := univ) (fun p _ => h p.1 _ (hτ _)) _ (mem_supportedIn_univ y)
  exact key hc

lemma prismOp_succ (x : Chains R X (n + 1)) :
    push R f (n + 1) x - push R g (n + 1) x =
      boundary R (n + 1) (prismOp R T (n + 1) x) + prismOp R T n (boundary R n x) := by
  have e0 : ((Prism.realization T).chainMap (Prism.sliceChains R 0)).f (n + 1) x =
      push R f (n + 1) x := by
    rw [Prism.chainMap_zero]
    rfl
  have e1 : ((Prism.realization T).chainMap (Prism.sliceChains R 1)).f (n + 1) x =
      push R g (n + 1) x := by
    rw [Prism.chainMap_one]
    rfl
  rw [← e0, ← e1]
  exact (Prism.chainHomotopy R T).comm_succ n x

lemma prismOp_zero (x : Chains R X 0) :
    push R f 0 x - push R g 0 x = boundary R 0 (prismOp R T 0 x) := by
  have e0 : ((Prism.realization T).chainMap (Prism.sliceChains R 0)).f 0 x =
      push R f 0 x := by
    rw [Prism.chainMap_zero]
    rfl
  have e1 : ((Prism.realization T).chainMap (Prism.sliceChains R 1)).f 0 x =
      push R g 0 x := by
    rw [Prism.chainMap_one]
    rfl
  rw [← e0, ← e1]
  exact (Prism.chainHomotopy R T).comm_zero x

lemma push_sub_mem {S : Set Y} {S₀ : Set X} (h : ∀ t, ∀ x ∈ S₀, T (t, x) ∈ S)
    (c : Chains R X n)
    (hc : ∀ (k : ℕ) (e : n = k + 1), boundary R k (e ▸ c) ∈ supportedIn R S₀ k) :
    push R f n c - push R g n c ∈ LinearMap.range (boundary R n) ⊔ supportedIn R S n := by
  cases n with
  | zero =>
    rw [prismOp_zero R T]
    exact Submodule.mem_sup_left (LinearMap.mem_range_self _ _)
  | succ n =>
    rw [prismOp_succ R T]
    exact add_mem (Submodule.mem_sup_left (LinearMap.mem_range_self _ _))
      (Submodule.mem_sup_right (prismOp_supported R T n h (hc n rfl)))

end Prism

lemma prismOp_translate (R : Type v) [CommRing R] {π : Type w} [Group π] {E : Type u}
    [TopologicalSpace E] [MulAction π E] [ContinuousConstSMul π E] {f g : C(E, E)}
    (T : ContinuousMap.Homotopy f g) (hT : ∀ (a : π) t x, T (t, a • x) = a • T (t, x))
    (n : ℕ) (a : π) (c : Chains R E n) :
    prismOp R T n (push R (translate π a) n c) =
      push R (translate π a) (n + 1) (prismOp R T n c) := by
  obtain ⟨y, hy⟩ := exists_prismOp_generator R T n
  refine DFunLike.congr_fun (show (prismOp R T n).comp (push R (translate π a) n) =
    (push R (translate π a) (n + 1)).comp (prismOp R T n) from hom_ext fun τ => ?_) c
  rw [LinearMap.comp_apply, LinearMap.comp_apply, push_generator, hy, hy, push_comp]
  refine DFunLike.congr_fun (congrArg (fun k => push R k (n + 1)) ?_) y
  ext p
  exact hT a p.1 (τ p.2)

lemma iterate_homotopic_two (R : Type v) [CommRing R] {X : Type u} [TopologicalSpace X]
    (k : ℕ) {n : ℕ} {P Q : Set X} {c : Chains R X n}
    (hc : ∀ (m : ℕ) (e : n = m + 1), boundary R m (e ▸ c) ∈
      supportedIn R P m ⊔ supportedIn R Q m) :
    c - iterate R k n c ∈
      LinearMap.range (boundary R n) ⊔ (supportedIn R P n ⊔ supportedIn R Q n) := by
  induction k with
  | zero => rw [BarycentricSubdivision.iterate_zero, sub_self]; exact Submodule.zero_mem _
  | succ k ih =>
    have hs : iterate R k n c - subdivide R n (iterate R k n c) ∈
        LinearMap.range (boundary R n) ⊔ (supportedIn R P n ⊔ supportedIn R Q n) := by
      cases n with
      | zero =>
        rw [homotopy_zero]
        exact Submodule.mem_sup_left (LinearMap.mem_range_self _ _)
      | succ m =>
        rw [homotopy_succ]
        refine add_mem (Submodule.mem_sup_left (LinearMap.mem_range_self _ _))
          (Submodule.mem_sup_right ?_)
        have h1 := iterate_two_mono R k (hc m rfl)
        rw [iterate_boundary] at h1
        obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
        rw [← hab, map_add]
        exact add_mem (Submodule.mem_sup_left (homotopyOp_supported R P m ha))
          (Submodule.mem_sup_right (homotopyOp_supported R Q m hb))
    have := add_mem ih hs
    rwa [sub_add_sub_cancel, ← BarycentricSubdivision.iterate_succ] at this

section Collar

variable {X : Type u} [TopologicalSpace X] {A : Set X}

structure Collar (A : Set X) where
  map : A × I → X
  closedEmbedding : IsClosedEmbedding map
  zero (a : A) : map (a, 0) = a
  open_initial : IsOpen (map '' {p | (p.2 : ℝ) < 1})

variable (C : Collar A)

lemma Collar.mem_iff (p : A × I) : C.map p ∈ A ↔ p.2 = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := C.closedEmbedding.injective ((C.zero ⟨_, h⟩).trans rfl)
    exact (congrArg Prod.snd this).symm
  · have e : p = (p.1, 0) := Prod.ext rfl h
    rw [e, C.zero]
    exact p.1.2

def Collar.below (r : ℝ) : Set X := C.map '' {p | (p.2 : ℝ) < r}

lemma Collar.isOpen_below {r : ℝ} (hr : r ≤ 1) : IsOpen (C.below r) := by
  have h1 : IsOpen {p : A × I | (p.2 : ℝ) < r} :=
    isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
  obtain ⟨W, hW, he⟩ := C.closedEmbedding.isInducing.isOpen_iff.mp h1
  have : C.below r = C.map '' {p | (p.2 : ℝ) < 1} ∩ W := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨⟨p, lt_of_lt_of_le hp hr, rfl⟩, ?_⟩
      change p ∈ C.map ⁻¹' W
      rwa [he]
    · rintro ⟨⟨p, -, rfl⟩, hw⟩
      refine ⟨p, ?_, rfl⟩
      have hw' : p ∈ C.map ⁻¹' W := hw
      rwa [he] at hw'
  rw [this]
  exact C.open_initial.inter hW

lemma Collar.subset_below {r : ℝ} (hr : 0 < r) : A ⊆ C.below r := fun x hx =>
  ⟨(⟨x, hx⟩, 0), hr, C.zero _⟩

open Classical in
def Collar.deform (φ : C(I × I, I)) (p : I × X) : X :=
  if h : p.2 ∈ range C.map then C.map (h.choose.1, φ (p.1, h.choose.2)) else p.2

lemma Collar.deform_map (φ : C(I × I, I)) (t : I) (q : A × I) :
    C.deform φ (t, C.map q) = C.map (q.1, φ (t, q.2)) := by
  have h : C.map q ∈ range C.map := mem_range_self q
  unfold Collar.deform
  rw [dite_eq_left h]
  have e := C.closedEmbedding.injective h.choose_spec
  rw [e]

lemma Collar.deform_of_not (φ : C(I × I, I)) (t : I) {x : X} (h : x ∉ range C.map) :
    C.deform φ (t, x) = x := by
  unfold Collar.deform
  exact dite_eq_right h

lemma Collar.continuous_deform (φ : C(I × I, I)) (hφ : ∀ t, φ (t, 1) = 1) :
    Continuous (C.deform φ) := by
  have h₁ : ContinuousOn (C.deform φ) (Prod.snd ⁻¹' range C.map) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let e := C.closedEmbedding.isEmbedding.toHomeomorph
    let k : (Prod.snd ⁻¹' range C.map : Set (I × X)) → A × I := fun p => e.symm ⟨p.1.2, p.2⟩
    have hk : Continuous k := e.symm.continuous.comp
      (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _)
    have he : (Prod.snd ⁻¹' range C.map : Set (I × X)).domRestrict (C.deform φ) =
        fun p => C.map ((k p).1, φ (p.1.1, (k p).2)) := by
      funext p
      have hp : C.map (k p) = p.1.2 := congrArg Subtype.val (e.apply_symm_apply ⟨p.1.2, p.2⟩)
      change C.deform φ p.1 = _
      rw [show p.1 = (p.1.1, C.map (k p)) from Prod.ext rfl hp.symm, C.deform_map]
    rw [he]
    exact C.closedEmbedding.continuous.comp ((continuous_fst.comp hk).prodMk
      (φ.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_snd.comp hk))))
  have h₂ : ContinuousOn (C.deform φ) (Prod.snd ⁻¹' (C.below 1)ᶜ) := by
    refine continuous_snd.continuousOn.congr fun p hp => ?_
    by_cases h : p.2 ∈ range C.map
    · obtain ⟨q, hq⟩ := h
      have h1 : q.2 = 1 := by
        refine le_antisymm q.2.2.2 (show (1 : I) ≤ q.2 from ?_)
        exact not_lt.mp fun hlt => hp ⟨q, hlt, hq⟩
      change C.deform φ (p.1, p.2) = p.2
      rw [← hq, C.deform_map, h1, hφ, ← h1]
    · exact C.deform_of_not φ p.1 h
  rw [← continuousOn_univ]
  have hu : (univ : Set (I × X)) =
      Prod.snd ⁻¹' range C.map ∪ Prod.snd ⁻¹' (C.below 1)ᶜ := by
    refine (eq_univ_of_forall fun p => ?_).symm
    by_cases h : p.2 ∈ range C.map
    · exact Or.inl h
    · exact Or.inr fun ⟨q, _, hq⟩ => h ⟨q, hq⟩
  rw [hu]
  exact h₁.union_of_isClosed h₂ (C.closedEmbedding.isClosed_range.preimage continuous_snd)
    ((C.isOpen_below le_rfl).isClosed_compl.preimage continuous_snd)

def awayParameter : C(I × I, I) :=
  ⟨fun p => ⟨max (p.2 : ℝ) ((p.1 : ℝ) / 2), le_max_of_le_left p.2.2.1,
    max_le p.2.2.2 (by have := p.1.2.2; linarith)⟩,
  Continuous.subtype_mk ((continuous_subtype_val.comp continuous_snd).max
    ((continuous_subtype_val.comp continuous_fst).div_const 2)) _⟩

def intoParameter : C(I × I, I) :=
  ⟨fun p => ⟨(1 - (p.1 : ℝ)) * p.2 + p.1 * min (p.2 : ℝ) (max 0 (2 * p.2 - 1 / 2)), by
    have h0 := p.1.2.1
    have h1 := p.1.2.2
    have h2 := p.2.2.1
    have h3 : 0 ≤ min (p.2 : ℝ) (max 0 (2 * p.2 - 1 / 2)) := le_min h2 (le_max_left _ _)
    exact add_nonneg (mul_nonneg (by linarith) h2) (mul_nonneg h0 h3), by
    have h0 := p.1.2.1
    have h1 := p.1.2.2
    have h2 := p.2.2.2
    have h3 : min (p.2 : ℝ) (max 0 (2 * p.2 - 1 / 2)) ≤ 1 := (min_le_left _ _).trans h2
    nlinarith⟩,
  Continuous.subtype_mk (by fun_prop) _⟩

lemma awayParameter_zero (s : I) : awayParameter (0, s) = s := by
  refine Subtype.ext ?_
  change max (s : ℝ) (((0 : I) : ℝ) / 2) = s
  rw [Set.Icc.coe_zero, zero_div, max_eq_left s.2.1]

lemma awayParameter_one (t : I) : awayParameter (t, 1) = 1 := by
  refine Subtype.ext ?_
  change max ((1 : I) : ℝ) ((t : ℝ) / 2) = ((1 : I) : ℝ)
  rw [Set.Icc.coe_one]
  exact max_eq_left (by have := t.2.2; linarith)

lemma intoParameter_zero (s : I) : intoParameter (0, s) = s := by
  refine Subtype.ext ?_
  change (1 - ((0 : I) : ℝ)) * s + ((0 : I) : ℝ) * min (s : ℝ) (max 0 (2 * s - 1 / 2)) = s
  rw [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]

lemma intoParameter_one (t : I) : intoParameter (t, 1) = 1 := by
  refine Subtype.ext ?_
  change (1 - (t : ℝ)) * ((1 : I) : ℝ) +
    t * min ((1 : I) : ℝ) (max 0 (2 * ((1 : I) : ℝ) - 1 / 2)) = ((1 : I) : ℝ)
  rw [Set.Icc.coe_one, show min (1 : ℝ) (max 0 (2 * 1 - 1 / 2)) = 1 by norm_num]
  ring

lemma intoParameter_apply_zero (t : I) : intoParameter (t, 0) = 0 := by
  refine Subtype.ext ?_
  change (1 - (t : ℝ)) * ((0 : I) : ℝ) +
    t * min ((0 : I) : ℝ) (max 0 (2 * ((0 : I) : ℝ) - 1 / 2)) = ((0 : I) : ℝ)
  rw [Set.Icc.coe_zero, show min (0 : ℝ) (max 0 (2 * 0 - 1 / 2)) = 0 by norm_num]
  ring

lemma intoParameter_one_of_lt {s : I} (h : (s : ℝ) < 1 / 4) : intoParameter (1, s) = 0 := by
  refine Subtype.ext ?_
  change (1 - ((1 : I) : ℝ)) * s + ((1 : I) : ℝ) * min (s : ℝ) (max 0 (2 * s - 1 / 2)) =
    ((0 : I) : ℝ)
  rw [Set.Icc.coe_one, Set.Icc.coe_zero, sub_self, zero_mul, zero_add, one_mul,
    max_eq_left (by linarith), min_eq_right s.2.1]

lemma awayParameter_pos {t s : I} (h : 0 < (s : ℝ)) : 0 < (awayParameter (t, s) : ℝ) :=
  lt_of_lt_of_le h (le_max_left _ _)

end Collar

end Novikov.LefschetzDuality
