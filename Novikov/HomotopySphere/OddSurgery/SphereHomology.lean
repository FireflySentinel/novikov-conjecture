module

public import Novikov.SmoothCobordism.Basic
public import OAI.Topology.SingularHomology.Excision
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section

noncomputable section

open Set Function Metric Topology unitInterval
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.HomotopySphere.OddSurgery

open SmoothCobordism (HandleSphere)

universe u v w

variable {X : Type u} {Y : Type v} {Z : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

abbrev homologyHom (f : C(X, Y)) (n : ℕ) : Homology ℤ X n →ₗ[ℤ] Homology ℤ Y n :=
  Homology.map ℤ f n

lemma homologyHom_comp_apply (g : C(Y, Z)) (f : C(X, Y)) (n : ℕ) (a : Homology ℤ X n) :
    homologyHom g n (homologyHom f n a) = homologyHom (g.comp f) n a := by
  rw [homologyHom, homologyHom, homologyHom, Homology.map_comp]
  rfl

lemma homologyHom_id_apply (n : ℕ) (a : Homology ℤ X n) :
    homologyHom (ContinuousMap.id X) n a = a := by
  rw [homologyHom, Homology.map_id]
  rfl

lemma homologyHom_congr {f g : C(X, Y)} (h : f.Homotopic g) (n : ℕ) (a : Homology ℤ X n) :
    homologyHom f n a = homologyHom g n a := by
  rw [homologyHom, homologyHom, Homology.map_eq_of_homotopic ℤ h]

lemma surjective_of_section (f : C(X, Y)) (g : C(Y, X)) (h : (f.comp g).Homotopic (.id Y))
    (n : ℕ) : Surjective (homologyHom f n) := fun a =>
  ⟨homologyHom g n a, by
    rw [homologyHom_comp_apply, homologyHom_congr h, homologyHom_id_apply]⟩

lemma injective_of_retraction (f : C(X, Y)) (g : C(Y, X)) (h : (g.comp f).Homotopic (.id X))
    (n : ℕ) : Injective (homologyHom f n) :=
  LeftInverse.injective (g := homologyHom g n) fun a => by
    rw [homologyHom_comp_apply, homologyHom_congr h, homologyHom_id_apply]

section Pair

variable (U : Set X)

abbrev pairComplex := Relative.complex ℤ U

lemma subspace_comp_inclusion (n : ℕ) (a : Homology ℤ U n) :
    (supportedComplex ℤ U).inclusion.homologyMap n ((subspaceMap ℤ U).homologyMap n a) =
      homologyHom (Chains.inclusion U) n a := by
  rw [← LinearMap.comp_apply, ← ChainMap.homologyMap_comp, inclusion_comp_subspaceMap]
  rfl

lemma subspace_surjective (n : ℕ) : Surjective ((subspaceMap ℤ U).homologyMap n) :=
  (quasiIso_subspaceMap ℤ U n).2

lemma exact_inclusion_projection (n : ℕ) (x : Homology ℤ X n) :
    (supportedComplex ℤ U).projection.homologyMap n x = 0 ↔
      x ∈ LinearMap.range (homologyHom (Chains.inclusion U) n) := by
  refine ((supportedComplex ℤ U).shortExact.exact_middle n x).trans ⟨?_, ?_⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨a, rfl⟩ := subspace_surjective U n b
    exact ⟨a, (subspace_comp_inclusion U n a).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, subspace_comp_inclusion U n a⟩

lemma subsingleton_pair (n : ℕ) (hs : Surjective (homologyHom (Chains.inclusion U) n))
    (hi : ∀ m, n = m + 1 → Injective (homologyHom (Chains.inclusion U) m)) :
    Subsingleton ((pairComplex U).Homology n) := by
  refine subsingleton_of_forall_eq 0 fun z => ?_
  obtain ⟨x, rfl⟩ : z ∈ Set.range ((supportedComplex ℤ U).projection.homologyMap n) := by
    cases n with
    | zero => exact (supportedComplex ℤ U).shortExact.surjective_zero z
    | succ m =>
      refine ((supportedComplex ℤ U).shortExact.exact_right m z).1 ?_
      obtain ⟨a, ha⟩ := subspace_surjective U m
        ((supportedComplex ℤ U).shortExact.connecting m z)
      have h0 : (supportedComplex ℤ U).inclusion.homologyMap m
          ((supportedComplex ℤ U).shortExact.connecting m z) = 0 :=
        ((supportedComplex ℤ U).shortExact.exact_left m _).2 ⟨z, rfl⟩
      rw [← ha, subspace_comp_inclusion] at h0
      have h1 : a = 0 := hi m rfl (h0.trans (map_zero _).symm)
      rw [← ha, h1, map_zero]
  exact (exact_inclusion_projection U n x).2 (LinearMap.range_eq_top.2 hs ▸ Submodule.mem_top)

lemma surjective_of_subsingleton_pair (n : ℕ) [Subsingleton ((pairComplex U).Homology n)] :
    Surjective (homologyHom (Chains.inclusion U) n) := fun x =>
  (exact_inclusion_projection U n x).1 (Subsingleton.elim _ _)

end Pair

section Excision

variable {N : Type v} [TopologicalSpace N] (f : C(N, X)) {U : Set X} (hU : IsOpen U)
  (hf : IsOpenEmbedding f) (hc : range f ∪ U = univ)

def excisionMap :
    ChainMap (pairComplex (f ⁻¹' U)) (pairComplex U) :=
  Relative.inducedMap ℤ (f ⁻¹' U) U f fun _ h => h

include hU hf hc

lemma subsingleton_pair_of_excision (n : ℕ)
    [Subsingleton ((pairComplex (f ⁻¹' U)).Homology n)] :
    Subsingleton ((pairComplex U).Homology n) :=
  ((Relative.excision ℤ f hU hf hc n).2.subsingleton)

end Excision

lemma excisionMap_connecting {N : Type v} [TopologicalSpace N] (f : C(N, X)) (U : Set X) (n : ℕ)
    (z : (pairComplex (f ⁻¹' U)).Homology (n + 1))
    (a : Homology ℤ (f ⁻¹' U : Set N) n)
    (ha : (subspaceMap ℤ (f ⁻¹' U)).homologyMap n a =
      (supportedComplex ℤ (f ⁻¹' U)).shortExact.connecting n z) :
    (supportedComplex ℤ U).shortExact.connecting n ((excisionMap f).homologyMap (n + 1) z) =
      (subspaceMap ℤ U).homologyMap n
        (homologyHom (f.restrictPreimage U) n a) := by
  have h₁ := LinearMap.congr_fun ((supportedComplex ℤ (f ⁻¹' U)).shortExact.connecting_natural
    (supportedComplex ℤ U).shortExact
    (a := Subcomplex.restrictMap (A := supportedComplex ℤ (f ⁻¹' U)) (F := supportedComplex ℤ U)
      (f := inducedMap ℤ f) (push_supportedIn ℤ f fun _ h => h))
    (b := inducedMap ℤ f) (c := excisionMap f)
    (Subcomplex.inclusion_restrictMap _) (Subcomplex.projection_quotientMap _) n) z
  refine h₁.trans ?_
  rw [LinearMap.comp_apply, ← ha]
  have h₂ : (Subcomplex.restrictMap (A := supportedComplex ℤ (f ⁻¹' U))
        (F := supportedComplex ℤ U) (f := inducedMap ℤ f)
        (push_supportedIn ℤ f fun _ h => h)).comp (subspaceMap ℤ (f ⁻¹' U)) =
      (subspaceMap ℤ U).comp (inducedMap ℤ (f.restrictPreimage U)) := by
    apply ChainMap.ext
    funext m
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact LinearMap.congr_fun (show
      (push ℤ f m).comp (push ℤ (Chains.inclusion (f ⁻¹' U)) m) =
        (push ℤ (Chains.inclusion U) m).comp (push ℤ (f.restrictPreimage U) m) from
      Chains.hom_ext fun t => by
        simp only [LinearMap.comp_apply, push_generator]
        rfl) c
  have h₃ := LinearMap.congr_fun (congrArg (fun φ => ChainMap.homologyMap φ n) h₂) a
  simp only [ChainMap.homologyMap_comp] at h₃
  exact h₃

def prodFst (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] : C(X × Y, X) :=
  ⟨Prod.fst, continuous_fst⟩

abbrev Ambient (m : ℕ) := EuclideanSpace ℝ (Fin m)

def toSphere {m : ℕ} {D : Type u} [TopologicalSpace D] (g : C(D, Ambient m)) (h : ∀ d, g d ≠ 0) :
    C(D, HandleSphere m) :=
  ⟨fun d => ⟨‖g d‖⁻¹ • g d, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (h d))]⟩,
    ((g.continuous.norm.inv₀ fun d => norm_ne_zero_iff.2 (h d)).smul g.continuous).subtype_mk _⟩

lemma norm_sphere {m : ℕ} (x : HandleSphere m) : ‖(x : Ambient m)‖ = 1 :=
  mem_sphere_zero_iff_norm.1 x.2

lemma toSphere_of_norm_one {m : ℕ} {D : Type u} [TopologicalSpace D] (g : C(D, Ambient m))
    (h : ∀ d, g d ≠ 0) (d : D) (hd : ‖g d‖ = 1) : (toSphere g h d : Ambient m) = g d := by
  change ‖g d‖⁻¹ • g d = g d
  rw [hd, inv_one, one_smul]

lemma homotopic_of_segment {m : ℕ} {D : Set (Ambient m)} {A : Type u} [TopologicalSpace A]
    (f g : C(A, D))
    (h : ∀ (t : I) (a : A), (1 - (t : ℝ)) • (f a : Ambient m) + (t : ℝ) • (g a : Ambient m) ∈ D) :
    f.Homotopic g :=
  ⟨{ toFun := fun p => ⟨_, h p.1 p.2⟩
     continuous_toFun := Continuous.subtype_mk (by fun_prop) _
     map_zero_left := fun a => Subtype.ext (by simp)
     map_one_left := fun a => Subtype.ext (by simp) }⟩

structure IsRadial {m : ℕ} (D : Set (Ambient m)) : Prop where
  ne_zero : ∀ v ∈ D, v ≠ 0
  half : ∀ s : HandleSphere m, (1 / 2 : ℝ) • (s : Ambient m) ∈ D
  segment : ∀ v ∈ D, ∀ t : I, (1 - (t : ℝ)) • ((1 / 2 : ℝ) • ‖v‖⁻¹ • v) + (t : ℝ) • v ∈ D

namespace IsRadial

variable {m : ℕ} {D : Set (Ambient m)} (hD : IsRadial D)

def fromSphere : C(HandleSphere m, D) :=
  ⟨fun s => ⟨(1 / 2 : ℝ) • (s : Ambient m), hD.half s⟩,
    Continuous.subtype_mk (Continuous.const_smul continuous_subtype_val (1 / 2 : ℝ)) _⟩

def normalize : C(D, HandleSphere m) :=
  toSphere ⟨Subtype.val, continuous_subtype_val⟩ fun d => hD.ne_zero _ d.2

lemma fromSphere_normalize : (hD.fromSphere.comp hD.normalize).Homotopic (ContinuousMap.id D) :=
  homotopic_of_segment _ _ fun t v => hD.segment v.1 v.2 t

end IsRadial

lemma segment_smul {m : ℕ} {v : Ambient m} (hv : v ≠ 0) (t : I) :
    ∃ c : ℝ, 0 < c ∧ c ≤ max (1 / 2) ‖v‖ / ‖v‖ ∧
      (1 - (t : ℝ)) • ((1 / 2 : ℝ) • ‖v‖⁻¹ • v) + (t : ℝ) • v = c • v := by
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h₀ := t.2.1
  have h₁ := t.2.2
  refine ⟨(1 - (t : ℝ)) * ((1 / 2) * ‖v‖⁻¹) + (t : ℝ), ?_, ?_, ?_⟩
  · rcases eq_or_lt_of_le h₀ with h | h
    · rw [← h]
      simpa using hn
    · have : 0 ≤ (1 - (t : ℝ)) * ((1 / 2) * ‖v‖⁻¹) :=
        mul_nonneg (sub_nonneg.2 h₁) (by positivity)
      linarith
  · rw [le_div_iff₀ hn]
    have e : ((1 - (t : ℝ)) * ((1 / 2) * ‖v‖⁻¹) + (t : ℝ)) * ‖v‖ =
        (1 - (t : ℝ)) * (1 / 2) + (t : ℝ) * ‖v‖ := by
      field_simp
    rw [e]
    have a := mul_le_mul_of_nonneg_left (le_max_left (1 / 2) ‖v‖) (sub_nonneg.2 h₁)
    have b := mul_le_mul_of_nonneg_left (le_max_right (1 / 2) ‖v‖) h₀
    linarith
  · rw [smul_smul, smul_smul, ← add_smul, mul_assoc]

lemma isRadial_punctured (m : ℕ) : IsRadial ({0}ᶜ : Set (Ambient m)) where
  ne_zero _ h := h
  half s := smul_ne_zero (by norm_num)
    (norm_ne_zero_iff.1 (by rw [norm_sphere]; exact one_ne_zero))
  segment v hv t := by
    obtain ⟨c, hc, -, e⟩ := segment_smul hv t
    rw [e]
    exact smul_ne_zero hc.ne' hv

lemma isRadial_puncturedBall (m : ℕ) : IsRadial (ball (0 : Ambient m) 1 \ {0}) where
  ne_zero _ h := h.2
  half s := by
    refine ⟨?_, smul_ne_zero (by norm_num)
      (norm_ne_zero_iff.1 (by rw [norm_sphere]; exact one_ne_zero))⟩
    rw [mem_ball_zero_iff, norm_smul, norm_sphere]
    norm_num
  segment v hv t := by
    obtain ⟨c, hc, hle, e⟩ := segment_smul hv.2 t
    rw [e]
    refine ⟨?_, smul_ne_zero hc.ne' hv.2⟩
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hv.2
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hc.le]
    refine ((le_div_iff₀ hn).1 hle).trans_lt (max_lt (by norm_num) ?_)
    exact mem_ball_zero_iff.1 hv.1

def SliceInjective (m : ℕ) : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (j : ℕ), j < m →
    Injective (homologyHom (prodFst X (HandleSphere (m + 1))) j)

lemma injective_fst_of_equiv {D : Type v} {E : Type w} [TopologicalSpace D] [TopologicalSpace E]
    (a : C(D, E)) (b : C(E, D)) (hab : (b.comp a).Homotopic (ContinuousMap.id D)) (j : ℕ)
    (h : Injective (homologyHom (prodFst X E) j)) : Injective (homologyHom (prodFst X D) j) := by
  have e : prodFst X D = (prodFst X E).comp ((ContinuousMap.id X).prodMap a) := rfl
  have hi : Injective (homologyHom ((ContinuousMap.id X).prodMap a) j) := by
    refine injective_of_retraction _ ((ContinuousMap.id X).prodMap b) ?_ j
    exact (ContinuousMap.Homotopic.refl (ContinuousMap.id X)).prodMap hab
  intro x y hxy
  rw [e, ← homologyHom_comp_apply, ← homologyHom_comp_apply] at hxy
  exact hi (h hxy)

lemma injective_fst_radial {m j : ℕ} {D : Set (Ambient (m + 1))} (hD : IsRadial D)
    (h : SliceInjective.{u} m) (hj : j < m) : Injective (homologyHom (prodFst X D) j) :=
  injective_fst_of_equiv hD.normalize hD.fromSphere hD.fromSphere_normalize j (h X j hj)

def capSet {m : ℕ} (p : HandleSphere m) : Set (HandleSphere m) := {p}ᶜ

lemma contractible_capSet {m : ℕ} (p : HandleSphere m) : ContractibleSpace (capSet p) := by
  have hq : -p ∈ capSet p := fun h => by
    have h' : -(p : Ambient m) = p := congrArg Subtype.val h
    have : (p : Ambient m) = 0 := by
      have h2 : (2 : ℝ) • (p : Ambient m) = 0 := by
        rw [two_smul]
        nth_rw 1 [← h']
        exact neg_add_cancel _
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    have h1 := norm_sphere p
    rw [this, norm_zero] at h1
    exact zero_ne_one h1
  let g : C(I × capSet p, Ambient m) :=
    ⟨fun z => (1 - (z.1 : ℝ)) • (z.2.1 : Ambient m) - (z.1 : ℝ) • (p : Ambient m), by fun_prop⟩
  have hg : ∀ z, g z ≠ 0 := by
    rintro ⟨t, x⟩ h
    have h' : (1 - (t : ℝ)) • (x.1 : Ambient m) = (t : ℝ) • (p : Ambient m) := sub_eq_zero.1 h
    have hn := congrArg norm h'
    rw [norm_smul, norm_smul, norm_sphere, norm_sphere, mul_one, mul_one,
      Real.norm_of_nonneg (sub_nonneg.2 t.2.2), Real.norm_of_nonneg t.2.1] at hn
    have ht : (t : ℝ) = 1 / 2 := by linarith
    rw [ht, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h'
    exact x.2 (Subtype.ext (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) h'))
  have hmem : ∀ z, toSphere g hg z ∈ capSet p := by
    rintro ⟨t, x⟩ h
    have h' : ‖g (t, x)‖⁻¹ • g (t, x) = (p : Ambient m) := congrArg Subtype.val h
    have hgn : 0 < ‖g (t, x)‖ := norm_pos_iff.2 (hg _)
    have h₁ : g (t, x) = ‖g (t, x)‖ • (p : Ambient m) := by
      conv_rhs => rw [← h', smul_inv_smul₀ hgn.ne']
    have h₂ : (1 - (t : ℝ)) • (x.1 : Ambient m) = (‖g (t, x)‖ + t) • (p : Ambient m) := by
      rw [add_smul, ← h₁]
      change _ = (1 - (t : ℝ)) • (x.1 : Ambient m) - (t : ℝ) • (p : Ambient m) +
        (t : ℝ) • (p : Ambient m)
      rw [sub_add_cancel]
    have hn := congrArg norm h₂
    rw [norm_smul, norm_smul, norm_sphere, norm_sphere, mul_one, mul_one,
      Real.norm_of_nonneg (sub_nonneg.2 t.2.2),
      Real.norm_of_nonneg (add_nonneg hgn.le t.2.1)] at hn
    rw [← hn] at h₂
    rcases eq_or_ne (t : ℝ) 1 with ht | ht
    · rw [ht] at hn
      linarith
    · exact x.2 (Subtype.ext (smul_right_injective _ (sub_ne_zero.2 ht.symm) h₂))
  refine (contractible_iff_id_nullhomotopic _).2 ⟨⟨-p, hq⟩, ⟨?_⟩⟩
  refine
    { toFun := fun z => ⟨toSphere g hg z, hmem z⟩
      continuous_toFun := (toSphere g hg).continuous.subtype_mk _
      map_zero_left := fun x => ?_
      map_one_left := fun x => ?_ }
  · apply Subtype.ext
    apply Subtype.ext
    have e : g (0, x) = x.1 := by
      change (1 - (0 : ℝ)) • (x.1 : Ambient m) - (0 : ℝ) • (p : Ambient m) = x.1
      rw [sub_zero, one_smul, zero_smul, sub_zero]
    exact (toSphere_of_norm_one g hg (0, x) (by rw [e, norm_sphere])).trans e
  · apply Subtype.ext
    apply Subtype.ext
    have e : g (1, x) = -(p : Ambient m) := by
      change (1 - (1 : ℝ)) • (x.1 : Ambient m) - (1 : ℝ) • (p : Ambient m) = -p
      rw [sub_self, zero_smul, one_smul, zero_sub]
    exact (toSphere_of_norm_one g hg (1, x) (by rw [e, norm_neg, norm_sphere])).trans e

def pole (m : ℕ) : HandleSphere (m + 1) :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

lemma coe_pole_zero (m : ℕ) : (pole m : Ambient (m + 1)) 0 = 1 := by
  simp [pole]

lemma coe_neg_pole_zero (m : ℕ) : ((-pole m : HandleSphere (m + 1)) : Ambient (m + 1)) 0 = -1 := by
  change -((pole m : Ambient (m + 1)) 0) = -1
  rw [coe_pole_zero]

def bandSet (m : ℕ) : Set (HandleSphere (m + 1)) := {x | x ≠ pole m ∧ x ≠ -pole m}

def consMap (m : ℕ) : C(ℝ × Ambient m, Ambient (m + 1)) :=
  ⟨fun p => WithLp.toLp 2 (Fin.cons p.1 p.2.ofLp), by
    refine (PiLp.continuous_toLp 2 _).comp (Continuous.finCons continuous_fst ?_)
    exact (PiLp.continuous_ofLp 2 _).comp continuous_snd⟩

def tailMap (m : ℕ) : C(Ambient (m + 1), Ambient m) :=
  ⟨fun v => WithLp.toLp 2 (Fin.tail v.ofLp), by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    exact (continuous_apply i.succ).comp (PiLp.continuous_ofLp 2 _)⟩

lemma consMap_tail {m : ℕ} (v : Ambient (m + 1)) : consMap m (v 0, tailMap m v) = v := by
  change WithLp.toLp 2 (Fin.cons (v.ofLp 0) (Fin.tail v.ofLp)) = v
  rw [Fin.cons_self_tail]

lemma tail_consMap {m : ℕ} (a : ℝ) (w : Ambient m) : tailMap m (consMap m (a, w)) = w := by
  change WithLp.toLp 2 (Fin.tail (Fin.cons a w.ofLp : Fin (m + 1) → ℝ)) = w
  rw [Fin.tail_cons]

lemma norm_consMap_zero {m : ℕ} (w : Ambient m) : ‖consMap m (0, w)‖ = ‖w‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine congrArg Real.sqrt ?_
  rw [Fin.sum_univ_succ]
  simp [consMap]

lemma tail_ne_zero_of_mem_band {m : ℕ} (x : bandSet m) : tailMap m x.1.1 ≠ 0 := by
  intro h
  have e : consMap m (x.1.1 0, 0) = x.1.1 := h ▸ consMap_tail x.1.1
  have e' : (x.1.1 : Ambient (m + 1)) = EuclideanSpace.single 0 (x.1.1 0) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · have h := congrArg (fun v : Ambient (m + 1) => v j.succ) e
      simpa [consMap] using h.symm
  have hn : ‖(x.1.1 0 : ℝ)‖ = 1 := by
    have h := norm_sphere x.1
    rw [e'] at h
    simpa using h
  rcases (abs_eq zero_le_one).1 hn with h1 | h1
  · exact x.2.1 (Subtype.ext (e'.trans (by rw [h1]; rfl)))
  · refine x.2.2 (Subtype.ext (e'.trans ?_))
    change _ = -(EuclideanSpace.single 0 (1 : ℝ) : Ambient (m + 1))
    rw [h1]
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

def bandNormalize (m : ℕ) : C(bandSet m, HandleSphere m) :=
  toSphere ((tailMap m).comp ⟨fun x => x.1.1, by fun_prop⟩) tail_ne_zero_of_mem_band

def equator (m : ℕ) : C(HandleSphere m, bandSet m) :=
  ⟨fun s => ⟨⟨consMap m (0, s.1), by
      rw [mem_sphere_zero_iff_norm, norm_consMap_zero, norm_sphere]⟩, by
      have h0 : consMap m (0, s.1) 0 = 0 := by simp [consMap]
      constructor
      · intro h
        have := congrArg (fun y : HandleSphere (m + 1) => (y : Ambient (m + 1)) 0) h
        simp only [h0, coe_pole_zero] at this
        exact zero_ne_one this
      · intro h
        have := congrArg (fun y : HandleSphere (m + 1) => (y : Ambient (m + 1)) 0) h
        simp only [h0, coe_neg_pole_zero] at this
        norm_num at this⟩,
    (((consMap m).continuous.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk
      _).subtype_mk _⟩

lemma equator_bandNormalize (m : ℕ) :
    ((equator m).comp (bandNormalize m)).Homotopic (ContinuousMap.id (bandSet m)) := by
  let g : C(I × bandSet m, Ambient (m + 1)) :=
    ⟨fun z => consMap m ((z.1 : ℝ) * z.2.1.1 0,
        ((1 - (z.1 : ℝ)) * ‖tailMap m z.2.1.1‖⁻¹ + (z.1 : ℝ)) • tailMap m z.2.1.1), by
      have h1 : Continuous fun z : I × bandSet m => (z.2.1.1 : Ambient (m + 1)) := by fun_prop
      have h2 : Continuous fun z : I × bandSet m => tailMap m z.2.1.1 :=
        (tailMap m).continuous.comp h1
      have h3 : Continuous fun z : I × bandSet m =>
          (1 - (z.1 : ℝ)) * ‖tailMap m z.2.1.1‖⁻¹ + (z.1 : ℝ) := by
        have h4 : Continuous fun z : I × bandSet m => ‖tailMap m z.2.1.1‖⁻¹ :=
          h2.norm.inv₀ fun z => norm_ne_zero_iff.2 (tail_ne_zero_of_mem_band _)
        fun_prop
      have h5 : Continuous fun z : I × bandSet m => (z.1 : ℝ) * z.2.1.1 0 := by
        have h6 : Continuous fun z : I × bandSet m => z.2.1.1 0 :=
          ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp h1
        fun_prop
      exact (consMap m).continuous.comp (h5.prodMk (h3.smul h2))⟩
  have hc : ∀ z : I × bandSet m,
      0 < (1 - (z.1 : ℝ)) * ‖tailMap m z.2.1.1‖⁻¹ + (z.1 : ℝ) := by
    intro z
    have hn : 0 < ‖tailMap m z.2.1.1‖⁻¹ :=
      inv_pos.2 (norm_pos_iff.2 (tail_ne_zero_of_mem_band _))
    rcases eq_or_lt_of_le z.1.2.1 with h | h
    · rw [← h]
      simpa using hn
    · have : 0 ≤ (1 - (z.1 : ℝ)) * ‖tailMap m z.2.1.1‖⁻¹ :=
        mul_nonneg (sub_nonneg.2 z.1.2.2) hn.le
      linarith
  have htail : ∀ z, tailMap m (g z) ≠ 0 := by
    intro z
    change tailMap m (consMap m _) ≠ 0
    rw [tail_consMap]
    exact smul_ne_zero (hc z).ne' (tail_ne_zero_of_mem_band _)
  have hg : ∀ z, g z ≠ 0 := fun z h => htail z (by
    rw [h]
    change WithLp.toLp 2 (Fin.tail (0 : Fin (m + 1) → ℝ)) = 0
    exact congrArg _ (funext fun _ => rfl))
  have hmem : ∀ z, toSphere g hg z ∈ bandSet m := by
    intro z
    have key : ∀ y : HandleSphere (m + 1), tailMap m y.1 = 0 → toSphere g hg z ≠ y := by
      intro y hy h
      have h' : ‖g z‖⁻¹ • g z = (y : Ambient (m + 1)) := congrArg Subtype.val h
      have ht := congrArg (tailMap m) h'
      rw [hy] at ht
      have hs : tailMap m (‖g z‖⁻¹ • g z) = ‖g z‖⁻¹ • tailMap m (g z) := rfl
      rw [hs] at ht
      exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 (hg z))) (htail z) ht
    have hp : tailMap m (pole m).1 = 0 := by
      ext i
      change (pole m : Ambient (m + 1)) i.succ = 0
      simp [pole, Fin.succ_ne_zero]
    refine ⟨key _ hp, key _ ?_⟩
    have hs : tailMap m (-pole m : HandleSphere (m + 1)).1 = -tailMap m (pole m).1 := rfl
    rw [hs, hp, neg_zero]
  refine ⟨{ toFun := fun z => ⟨toSphere g hg z, hmem z⟩
            continuous_toFun := (toSphere g hg).continuous.subtype_mk _
            map_zero_left := fun x => ?_
            map_one_left := fun x => ?_ }⟩
  · apply Subtype.ext
    apply Subtype.ext
    have e : g (0, x) = consMap m (0, ‖tailMap m x.1.1‖⁻¹ • tailMap m x.1.1) := by
      change consMap m (((0 : I) : ℝ) * _, _) = _
      rw [Set.Icc.coe_zero, zero_mul, sub_zero, one_mul, add_zero]
    refine (toSphere_of_norm_one g hg (0, x) ?_).trans e
    rw [e, norm_consMap_zero]
    exact norm_sphere (bandNormalize m x)
  · apply Subtype.ext
    apply Subtype.ext
    have e : g (1, x) = x.1.1 := by
      change consMap m (((1 : I) : ℝ) * x.1.1 0,
        ((1 - ((1 : I) : ℝ)) * ‖tailMap m x.1.1‖⁻¹ + ((1 : I) : ℝ)) • tailMap m x.1.1) = x.1.1
      rw [Set.Icc.coe_one, one_mul, sub_self, zero_mul, zero_add, one_smul, consMap_tail]
    exact (toSphere_of_norm_one g hg (1, x) (by rw [e, norm_sphere])).trans e

lemma pole_ne_neg (m : ℕ) : pole m ≠ -pole m := fun h => by
  have := congrArg (fun y : HandleSphere (m + 1) => (y : Ambient (m + 1)) 0) h
  simp only [coe_pole_zero, coe_neg_pole_zero] at this
  norm_num at this

lemma sliceInjective_zero : SliceInjective.{u} 0 := fun _ _ _ hj => absurd hj (Nat.not_lt_zero _)

theorem sliceInjective (m : ℕ) : SliceInjective.{u} m := by
  induction m with
  | zero => exact sliceInjective_zero
  | succ m ih =>
    intro X _ j hj
    let S := HandleSphere (m + 2)
    let north : S := pole (m + 1)
    let U : Set (X × S) := univ ×ˢ capSet north
    let B := capSet (-north)
    let f : C(X × B, X × S) :=
      (ContinuousMap.id X).prodMap ⟨Subtype.val, continuous_subtype_val⟩
    have hU : IsOpen U := isOpen_univ.prod isOpen_compl_singleton
    have hf : IsOpenEmbedding f :=
      IsOpenEmbedding.id.prodMap (isOpen_compl_singleton.isOpenEmbedding_subtypeVal)
    have hn : north ≠ -north := pole_ne_neg (m + 1)
    have hcover : range f ∪ U = univ := by
      refine eq_univ_of_forall fun z => ?_
      by_cases h : z.2 = north
      · exact Or.inl ⟨(z.1, ⟨z.2, h ▸ hn⟩), rfl⟩
      · exact Or.inr ⟨mem_univ _, h⟩
    have : ContractibleSpace B := contractible_capSet _
    have : ContractibleSpace (capSet north) := contractible_capSet _
    let band : C(bandSet (m + 1), B) :=
      ⟨fun x => ⟨x.1, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩
    let P : Set (X × B) := f ⁻¹' U
    have hP : ∀ z : X × B, z ∈ P ↔ z.2.1 ≠ north := fun z =>
      ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
    let θ : C(X × bandSet (m + 1), P) :=
      ⟨fun z => ⟨(z.1, band z.2), (hP _).2 z.2.2.1⟩, by
        exact (continuous_fst.prodMk (band.continuous.comp continuous_snd)).subtype_mk _⟩
    let θ' : C(P, X × bandSet (m + 1)) :=
      ⟨fun z => (z.1.1, ⟨z.1.2.1, (hP _).1 z.2, z.1.2.2⟩), by
        refine (continuous_fst.comp continuous_subtype_val).prodMk (Continuous.subtype_mk ?_ _)
        exact continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)⟩
    have hθ : θ.comp θ' = ContinuousMap.id P := by
      ext1 z
      apply Subtype.ext
      rfl
    have hrel : Subsingleton ((pairComplex P).Homology j) := by
      refine subsingleton_pair P j ?_ fun i hi => ?_
      · have hq : ∃ q : B, q.1 ≠ north := by
          let s : HandleSphere (m + 1) := pole m
          exact ⟨band (equator (m + 1) s), (equator (m + 1) s).2.1⟩
        obtain ⟨q, hq⟩ := hq
        intro a
        let sec : C(X, P) := ⟨fun x => ⟨(x, q), (hP _).2 hq⟩,
          (continuous_id.prodMk continuous_const).subtype_mk _⟩
        have hsec : ((Chains.inclusion P).comp sec).comp (prodFst X B) |>.Homotopic
            (ContinuousMap.id (X × B)) := by
          obtain ⟨y, hy⟩ := id_nullhomotopic B
          have h1 : (ContinuousMap.const B q).Homotopic (ContinuousMap.id B) := by
            have h2 : (ContinuousMap.const B q).Homotopic (ContinuousMap.const B y) := by
              have := hy.comp (ContinuousMap.Homotopic.refl (ContinuousMap.const B q))
              exact this
            exact h2.trans hy.symm
          exact (ContinuousMap.Homotopic.refl (prodFst X B)).prodMk
            (h1.comp (ContinuousMap.Homotopic.refl ⟨Prod.snd, continuous_snd⟩))
        refine ⟨homologyHom sec j (homologyHom (prodFst X B) j a), ?_⟩
        rw [homologyHom_comp_apply, homologyHom_comp_apply, homologyHom_congr hsec,
          homologyHom_id_apply]
      · have hi' : i < m := by omega
        have h1 : Injective (homologyHom (prodFst X (bandSet (m + 1))) i) :=
          injective_fst_of_equiv (bandNormalize (m + 1)) (equator (m + 1))
            (equator_bandNormalize (m + 1)) i (ih X i hi')
        have h2 : Injective (homologyHom ((prodFst X B).comp (Chains.inclusion P)) i) := by
          have e : ((prodFst X B).comp (Chains.inclusion P)).comp θ = prodFst X (bandSet (m + 1)) := rfl
          have hs : Surjective (homologyHom θ i) :=
            surjective_of_section θ θ' (hθ ▸ ContinuousMap.Homotopic.refl _) i
          intro a b hab
          obtain ⟨a, rfl⟩ := hs a
          obtain ⟨b, rfl⟩ := hs b
          rw [homologyHom_comp_apply, homologyHom_comp_apply, e] at hab
          rw [h1 hab]
        intro a b hab
        refine h2 ?_
        rw [← homologyHom_comp_apply, ← homologyHom_comp_apply, hab]
    have : Subsingleton ((pairComplex (f ⁻¹' U)).Homology j) := hrel
    have := subsingleton_pair_of_excision f hU hf hcover j
    have hsurj := surjective_of_subsingleton_pair U j
    let N' : capSet north := Classical.choice inferInstance
    let slice : C(X, X × S) := (ContinuousMap.id X).prodMk (ContinuousMap.const X N'.1)
    have hslice : Surjective (homologyHom slice j) := by
      intro a
      obtain ⟨b, rfl⟩ := hsurj a
      let ρ : C(U, X) := ⟨fun z => z.1.1, by fun_prop⟩
      refine ⟨homologyHom ρ j b, ?_⟩
      rw [homologyHom_comp_apply]
      refine homologyHom_congr ?_ j b
      obtain ⟨y, hy⟩ := id_nullhomotopic (capSet north)
      have h1 : (ContinuousMap.const (capSet north) N').Homotopic
          (ContinuousMap.id (capSet north)) := by
        have h2 : (ContinuousMap.const (capSet north) N').Homotopic
            (ContinuousMap.const (capSet north) y) := by
          have := hy.comp (ContinuousMap.Homotopic.refl (ContinuousMap.const (capSet north) N'))
          exact this
        exact h2.trans hy.symm
      let τ : C(U, capSet north) := ⟨fun z => ⟨z.1.2, z.2.2⟩, by
        exact (continuous_snd.comp continuous_subtype_val).subtype_mk _⟩
      let κ : C(X × capSet north, X × S) :=
        (ContinuousMap.id X).prodMap ⟨Subtype.val, continuous_subtype_val⟩
      exact (ContinuousMap.Homotopic.refl κ).comp
        ((ContinuousMap.Homotopic.refl ρ).prodMk (h1.comp (ContinuousMap.Homotopic.refl τ)))
    intro a b hab
    obtain ⟨a, rfl⟩ := hslice a
    obtain ⟨b, rfl⟩ := hslice b
    rw [homologyHom_comp_apply, homologyHom_comp_apply,
      show (prodFst X S).comp slice = ContinuousMap.id X from rfl,
      homologyHom_id_apply, homologyHom_id_apply] at hab
    rw [hab]

def augmentation (Y : Type u) [TopologicalSpace Y] : Homology ℤ Y 0 →ₗ[ℤ] ℤ :=
  ((singularComplex ℤ Y).boundariesInCycles 0).liftQ
    ((Chains.augment ℤ).comp ((singularComplex ℤ Y).cycles 0).subtype) (by
      intro z hz
      obtain ⟨b, hb⟩ : z.1 ∈ LinearMap.range (Chains.boundary ℤ 0) := hz
      change Chains.augment ℤ z.1 = 0
      rw [← hb, augment_boundary])

lemma augmentation_natural (f : C(X, Y)) (a : Homology ℤ X 0) :
    augmentation Y (homologyHom f 0 a) = augmentation X a := by
  obtain ⟨c, h, rfl⟩ := (singularComplex ℤ X).exists_representative 0 a
  exact augment_push ℤ f c

lemma exists_augmentation_ker_le_zmultiples :
    ∃ g : Homology ℤ (HandleSphere 1) 0, augmentation (HandleSphere 1) g = 0 ∧
      ∀ z, augmentation (HandleSphere 1) z = 0 → z ∈ AddSubgroup.zmultiples g := by
  let point (p : HandleSphere 1) : SingularSimplex (HandleSphere 1) 0 := ContinuousMap.const _ p
  let cls : Chains ℤ (HandleSphere 1) 0 →ₗ[ℤ] Homology ℤ (HandleSphere 1) 0 :=
    ((singularComplex ℤ (HandleSphere 1)).quotientMap 0).comp
      (LinearMap.codRestrict ((singularComplex ℤ (HandleSphere 1)).cycles 0) LinearMap.id
        fun _ => trivial)
  have haug (p : HandleSphere 1) :
      augmentation (HandleSphere 1) (cls (generator (point p))) = 1 :=
    augment_generator ℤ (point p)
  have hpoints : ∀ p : HandleSphere 1, p = pole 0 ∨ p = -pole 0 := by
    intro p
    have hn : ‖(p : Ambient 1).ofLp 0‖ = 1 := by
      have h := norm_sphere p
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)] at h
      exact h
    rcases (abs_eq zero_le_one).1 hn with h | h
    · refine Or.inl (Subtype.ext ?_)
      ext i
      rw [Fin.eq_zero i, h, coe_pole_zero]
    · refine Or.inr (Subtype.ext ?_)
      ext i
      rw [Fin.eq_zero i, h, coe_neg_pole_zero]
  have hspan : ∀ c : Chains ℤ (HandleSphere 1) 0, ∃ α β : ℤ,
      cls c = α • cls (generator (point (pole 0))) +
        β • cls (generator (point (-pole 0))) := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => exact ⟨0, 0, by rw [zero_smul, zero_smul, add_zero]; exact map_zero cls⟩
    | add c d hc hd =>
      obtain ⟨α, β, hc⟩ := hc
      obtain ⟨γ, δ, hd⟩ := hd
      refine ⟨α + γ, β + δ, ?_⟩
      refine (map_add cls c d).trans ?_
      rw [hc, hd, add_smul, add_smul]
      abel
    | single t r =>
      have ht : t = point (t (vertex 0)) := by
        ext1 x
        have : Subsingleton (Simplex 0) := ⟨fun a b => Subtype.ext (funext fun i => by
          have ha := a.2.2
          have hb := b.2.2
          rw [Fin.sum_univ_one] at ha hb
          rw [Fin.eq_zero i, ha, hb])⟩
        exact congrArg t (Subsingleton.elim x (vertex 0))
      have e : (Finsupp.single t r : Chains ℤ (HandleSphere 1) 0) = r • generator t := by
        simp [generator]
      have e' : cls (Finsupp.single t r) = r • cls (generator t) :=
        (congrArg cls e).trans (map_smul cls r _)
      rcases hpoints (t (vertex 0)) with h | h
      · have ht' : t = point (pole 0) := ht.trans (congrArg point h)
        refine ⟨r, 0, e'.trans ?_⟩
        rw [ht']
        module
      · have ht' : t = point (-pole 0) := ht.trans (congrArg point h)
        refine ⟨0, r, e'.trans ?_⟩
        rw [ht']
        module
  refine ⟨cls (generator (point (pole 0))) - cls (generator (point (-pole 0))), ?_, ?_⟩
  · rw [map_sub, haug, haug, sub_self]
  · intro z hz
    obtain ⟨c, h, rfl⟩ := (singularComplex ℤ (HandleSphere 1)).exists_representative 0 z
    obtain ⟨α, β, e⟩ := hspan c
    change augmentation (HandleSphere 1) (cls c) = 0 at hz
    change cls c ∈ _
    rw [e] at hz ⊢
    rw [map_add, map_smul, map_smul, haug, haug, smul_eq_mul, smul_eq_mul, mul_one,
      mul_one] at hz
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨α, ?_⟩
    rw [show β = -α by omega]
    module

lemma exists_injective_sphere_boundary (m : ℕ) :
    ∃ d : Homology ℤ (HandleSphere (m + 2)) (m + 1) →ₗ[ℤ] Homology ℤ (bandSet (m + 1)) m,
      Injective d ∧ ∃ ι : C(bandSet (m + 1), capSet (-pole (m + 1))),
        ∀ a, homologyHom ι m (d a) = 0 := by
  let north : HandleSphere (m + 2) := pole (m + 1)
  let U : Set (HandleSphere (m + 2)) := capSet north
  let B := capSet (-north)
  let f : C(B, HandleSphere (m + 2)) := ⟨Subtype.val, continuous_subtype_val⟩
  have hn : north ≠ -north := pole_ne_neg (m + 1)
  have hU : IsOpen U := isOpen_compl_singleton
  have hf : IsOpenEmbedding f := isOpen_compl_singleton.isOpenEmbedding_subtypeVal
  have hcover : range f ∪ U = univ := by
    refine eq_univ_of_forall fun z => ?_
    by_cases h : z = north
    · exact Or.inl ⟨⟨z, h ▸ hn⟩, rfl⟩
    · exact Or.inr h
  have : ContractibleSpace B := contractible_capSet _
  have : ContractibleSpace U := contractible_capSet _
  let P : Set B := f ⁻¹' U
  let band : C(bandSet (m + 1), B) :=
    ⟨fun x => ⟨x.1, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩
  let θ : C(bandSet (m + 1), P) :=
    ⟨fun x => ⟨band x, x.2.1⟩, band.continuous.subtype_mk _⟩
  let θ' : C(P, bandSet (m + 1)) :=
    ⟨fun z => ⟨z.1.1, z.2, z.1.2⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have hθ : θ'.comp θ = ContinuousMap.id _ := rfl
  have hθ' : θ.comp θ' = ContinuousMap.id _ := rfl
  have hHU : Subsingleton (Homology ℤ U (m + 1)) := subsingleton_of_contractible ℤ m
  have hHB : Subsingleton (Homology ℤ B (m + 1)) := subsingleton_of_contractible ℤ m
  let sU := (supportedComplex ℤ U).shortExact
  let sP := (supportedComplex ℤ P).shortExact
  have hp : Injective ((supportedComplex ℤ U).projection.homologyMap (m + 1)) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨a, rfl⟩ := (exact_inclusion_projection U (m + 1) x).1 hx
    rw [Subsingleton.elim a 0, map_zero]
  have hd : Injective (sP.connecting m) := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    obtain ⟨b, rfl⟩ := (sP.exact_right m z).1 hz
    change Homology ℤ B (m + 1) at b
    rw [Subsingleton.elim b 0]
    exact map_zero _
  let e := LinearEquiv.ofBijective ((excisionMap f (U := U)).homologyMap (m + 1))
    (Relative.excision ℤ f hU hf hcover (m + 1))
  let q := LinearEquiv.ofBijective ((subspaceMap ℤ P).homologyMap m)
    (quasiIso_subspaceMap ℤ P m)
  let d₀ : Homology ℤ (HandleSphere (m + 2)) (m + 1) →ₗ[ℤ] Homology ℤ P m :=
    q.symm.toLinearMap ∘ₗ sP.connecting m ∘ₗ e.symm.toLinearMap ∘ₗ
      (supportedComplex ℤ U).projection.homologyMap (m + 1)
  have hd₀ : Injective d₀ := q.symm.injective.comp (hd.comp (e.symm.injective.comp hp))
  have hinj : Injective (homologyHom θ' m) :=
    injective_of_retraction θ' θ (hθ' ▸ ContinuousMap.Homotopic.refl _) m
  refine ⟨homologyHom θ' m ∘ₗ d₀, hinj.comp hd₀, band, fun a => ?_⟩
  rw [LinearMap.comp_apply, homologyHom_comp_apply,
    show band.comp θ' = Chains.inclusion P from rfl]
  have h0 : (supportedComplex ℤ P).inclusion.homologyMap m
      (sP.connecting m (e.symm ((supportedComplex ℤ U).projection.homologyMap (m + 1) a))) = 0 :=
    (sP.exact_left m _).2 ⟨_, rfl⟩
  rw [← subspace_comp_inclusion]
  refine Eq.trans ?_ h0
  exact congrArg _ (q.apply_symm_apply _)

theorem isAddCyclic_homology_sphere (m : ℕ) (hm : 1 ≤ m) :
    IsAddCyclic (Homology ℤ (HandleSphere (m + 1)) m) := by
  induction m, hm using Nat.le_induction with
  | base =>
    obtain ⟨d, hd, ι, hι⟩ := exists_injective_sphere_boundary 0
    obtain ⟨g, hg, hker⟩ := exists_augmentation_ker_le_zmultiples
    let δ := homologyHom (bandNormalize 1) 0 ∘ₗ d
    have hδ : Injective δ :=
      (injective_of_retraction (bandNormalize 1) (equator 1) (equator_bandNormalize 1) 0).comp hd
    have hmem (a) : δ a ∈ AddSubgroup.zmultiples g := by
      refine hker _ ?_
      change augmentation _ (homologyHom (bandNormalize 1) 0 (d a)) = 0
      rw [augmentation_natural, ← augmentation_natural ι, hι, map_zero]
    exact isAddCyclic_of_injective (δ.toAddMonoidHom.codRestrict (AddSubgroup.zmultiples g) hmem)
      fun a b h => hδ (congrArg Subtype.val h)
  | succ m hm ih =>
    obtain ⟨d, hd, -⟩ := exists_injective_sphere_boundary m
    let δ := homologyHom (bandNormalize (m + 1)) m ∘ₗ d
    have hδ : Injective δ :=
      (injective_of_retraction (bandNormalize (m + 1)) (equator (m + 1))
        (equator_bandNormalize (m + 1)) m).comp hd
    exact isAddCyclic_of_injective δ.toAddMonoidHom hδ

end Novikov.HomotopySphere.OddSurgery
