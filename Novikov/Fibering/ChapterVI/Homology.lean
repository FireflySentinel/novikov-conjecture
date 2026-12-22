module

public import OAI.Topology.SingularHomology.Excision
public import Mathlib.Analysis.Real.Pi.Bounds
public import Novikov.HomotopySphere.OddSurgery.Comparison
public import Novikov.Fibering.Whitehead.Theorem

@[expose] public section

noncomputable section

open Set Function Topology CategoryTheory OAI.Topology.SingularHomology
  OAI.Topology.SingularHomology.Chains
open scoped unitInterval

namespace Novikov.Fibering.ChapterVI

universe u

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem bijective_map_of_comp_left (f : C(X, Y)) (g : C(Y, Z)) (h : C(X, Z))
    (e : h = g.comp f) (n : ℕ) (hg : Bijective (Homology.map ℤ g n))
    (hh : Bijective (Homology.map ℤ h n)) : Bijective (Homology.map ℤ f n) := by
  have key : (Homology.map ℤ g n) ∘ (Homology.map ℤ f n) = Homology.map ℤ h n := by
    rw [e, Homology.map_comp]
    rfl
  rw [← key] at hh
  exact (Bijective.of_comp_iff' hg _).1 hh

theorem bijective_map_of_comp_right (f : C(X, Y)) (g : C(Y, Z)) (h : C(X, Z))
    (e : h = g.comp f) (n : ℕ) (hf : Bijective (Homology.map ℤ f n))
    (hh : Bijective (Homology.map ℤ h n)) : Bijective (Homology.map ℤ g n) := by
  have key : (Homology.map ℤ g n) ∘ (Homology.map ℤ f n) = Homology.map ℤ h n := by
    rw [e, Homology.map_comp]
    rfl
  rw [← key] at hh
  exact (Bijective.of_comp_iff _ hf).1 hh

theorem bijective_map_comp (f : C(X, Y)) (g : C(Y, Z)) (h : C(X, Z)) (e : h = g.comp f) (n : ℕ)
    (hf : Bijective (Homology.map ℤ f n)) (hg : Bijective (Homology.map ℤ g n)) :
    Bijective (Homology.map ℤ h n) := by
  rw [e, Homology.map_comp]
  exact hg.comp hf

theorem bijective_map_homeomorph (e : X ≃ₜ Y) (n : ℕ) :
    Bijective (Homology.map ℤ (e : C(X, Y)) n) :=
  Homology.quasiIso_of_homotopy_inverse ℤ (e : C(X, Y)) (e.symm : C(Y, X))
    (by rw [show (e.symm : C(Y, X)).comp (e : C(X, Y)) = ContinuousMap.id X from
      ContinuousMap.ext e.symm_apply_apply])
    (by rw [show (e : C(X, Y)).comp (e.symm : C(Y, X)) = ContinuousMap.id Y from
      ContinuousMap.ext e.apply_symm_apply]) n

def subsetInclusion {A B : Set Y} (h : A ⊆ B) : C(A, B) :=
  ⟨Set.inclusion h, continuous_inclusion h⟩

theorem bijective_map_of_deformation {A B : Set Y} (h : A ⊆ B) (H : C(unitInterval × B, B))
    (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, (H (1, x)).1 ∈ A)
    (hA : ∀ s (x : B), x.1 ∈ A → H (s, x) = x) (n : ℕ) :
    Bijective (Homology.map ℤ (subsetInclusion h) n) := by
  let r : C(B, A) := ⟨fun x => ⟨(H (1, x)).1, h1 x⟩,
    continuous_induced_rng.2 (show Continuous fun x : B => (H (1, x)).1 from
      continuous_subtype_val.comp (H.continuous.comp
        (continuous_const.prodMk continuous_id)))⟩
  have hri : r.comp (subsetInclusion h) = ContinuousMap.id A := ContinuousMap.ext fun x =>
    Subtype.ext (congrArg (fun z : B => (z : Y)) (hA 1 (subsetInclusion h x) x.2))
  have hir : ((subsetInclusion h).comp r).Homotopic (ContinuousMap.id B) :=
    ContinuousMap.Homotopic.symm
      ⟨{ toContinuousMap := H
         map_zero_left := h0
         map_one_left := fun x => rfl }⟩
  exact Homology.quasiIso_of_homotopy_inverse ℤ (subsetInclusion h) r (by rw [hri]) hir n

def toSupported (A : Set Y) :
    ChainMap (singularComplex ℤ A) (supportedComplex ℤ A).complex where
  f n := (push ℤ (⟨Subtype.val, continuous_subtype_val⟩ : C(A, Y)) n).codRestrict
    (supportedIn ℤ A n) fun c => push_supportedIn ℤ _ (A := univ) (fun x _ => x.2) n
      (mem_supportedIn_univ c)
  comm n x := Subtype.ext <|
    (OAI.Topology.SingularHomology.inducedMap ℤ
      (⟨Subtype.val, continuous_subtype_val⟩ : C(A, Y))).comm n x

theorem toSupported_quasiIso (A : Set Y) : (toSupported A).QuasiIso := by
  refine (toSupported A).quasiIso_of_bijective fun n => ⟨fun a b h => ?_, fun y => ?_⟩
  · exact injective_push ℤ (⟨Subtype.val, continuous_subtype_val⟩ : C(A, Y))
      Subtype.val_injective n (congrArg Subtype.val h)
  · have h := map_supportedIn ℤ (⟨Subtype.val, continuous_subtype_val⟩ : C(A, Y))
      (A := (univ : Set A)) IsInducing.subtypeVal (n := n)
    have e : (⟨Subtype.val, continuous_subtype_val⟩ : C(A, Y)) '' (univ : Set A) = A := by
      rw [image_univ]
      exact Subtype.range_coe
    rw [e] at h
    have hy : y.1 ∈ supportedIn ℤ A n := y.2
    rw [← h] at hy
    obtain ⟨c, -, hc⟩ := hy
    exact ⟨c, Subtype.ext hc⟩

theorem map_val_eq (A : Set Y) (n : ℕ) :
    Homology.map ℤ (⟨Subtype.val, continuous_subtype_val⟩ : C(A, Y)) n =
      (supportedComplex ℤ A).inclusion.homologyMap n ∘ₗ (toSupported A).homologyMap n := by
  rw [← ChainMap.homologyMap_comp]
  rfl

theorem bijective_map_val_of_subsingleton (A : Set Y)
    (h : ∀ n, Subsingleton (Relative.Homology ℤ A n)) (n : ℕ) :
    Bijective (Homology.map ℤ (⟨Subtype.val, continuous_subtype_val⟩ : C(A, Y)) n) := by
  have s := (supportedComplex ℤ A).shortExact
  have hi : Bijective ((supportedComplex ℤ A).inclusion.homologyMap n) := by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      obtain ⟨z, hz⟩ := (s.exact_left n x).1 hx
      have := h (n + 1)
      rw [← hz, Subsingleton.elim (α := Relative.Homology ℤ A (n + 1)) z 0, map_zero]
    · intro y
      have := h n
      exact (s.exact_middle n y).1 (Subsingleton.elim (α := Relative.Homology ℤ A n) _ _)
  have e := map_val_eq (Y := Y) A n
  rw [e]
  exact hi.comp (toSupported_quasiIso A n)

theorem subsingleton_relative_of_bijective_map_val (A : Set Y)
    (h : ∀ n, Bijective (Homology.map ℤ (⟨Subtype.val, continuous_subtype_val⟩ : C(A, Y)) n))
    (n : ℕ) : Subsingleton (Relative.Homology ℤ A n) := by
  have s := (supportedComplex ℤ A).shortExact
  have hi (m : ℕ) : Bijective ((supportedComplex ℤ A).inclusion.homologyMap m) := by
    have e := map_val_eq (Y := Y) A m
    have h1 := h m
    rw [e] at h1
    exact (Bijective.of_comp_iff _ (toSupported_quasiIso A m)).1 h1
  have hp (x : (supportedComplex ℤ A).complex.Homology n) :
      (supportedComplex ℤ A).projection.homologyMap n
        ((supportedComplex ℤ A).inclusion.homologyMap n x) = 0 :=
    (s.exact_middle n).apply_apply_eq_zero x
  have hz (z : (singularComplex ℤ Y).Homology n) :
      (supportedComplex ℤ A).projection.homologyMap n z = 0 := by
    obtain ⟨x, rfl⟩ := (hi n).2 z
    exact hp x
  refine subsingleton_of_forall_eq 0 fun w => ?_
  cases n with
  | zero =>
    obtain ⟨z, rfl⟩ := s.surjective_zero w
    exact hz z
  | succ n =>
    have h0 : s.connecting n w = 0 := by
      refine (hi n).1 ?_
      rw [map_zero]
      exact (s.exact_left n).apply_apply_eq_zero w
    obtain ⟨z, hz'⟩ := (s.exact_right n w).1 h0
    exact hz'.symm.trans (hz z)

theorem isHomologyIso_of_bijective (f : C(X, Y))
    (h : ∀ n, Bijective (Homology.map ℤ f n)) :
    Novikov.Fibering.Whitehead.IsHomologyIso f := by
  intro n
  refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
  change Bijective (Novikov.integralHomologyMap (TopCat.ofHom f) n)
  have e : ∀ a, Novikov.integralHomologyMap (TopCat.ofHom f) n a =
      (Novikov.HomotopySphere.OddSurgery.homologyEquiv Y n).symm
        (Homology.map ℤ f n (Novikov.HomotopySphere.OddSurgery.homologyEquiv X n a)) := by
    intro a
    exact (LinearEquiv.eq_symm_apply _).2
      (Novikov.HomotopySphere.OddSurgery.homologyEquiv_natural f n a)
  rw [show (Novikov.integralHomologyMap (TopCat.ofHom f) n : _ → _) =
    (Novikov.HomotopySphere.OddSurgery.homologyEquiv Y n).symm ∘ Homology.map ℤ f n ∘
      Novikov.HomotopySphere.OddSurgery.homologyEquiv X n from funext e]
  exact (LinearEquiv.bijective _).comp ((h n).comp (LinearEquiv.bijective _))

theorem bijective_map_fibre_slab (h : C(Y, ℝ)) (F : C(ℝ × Y, Y)) (hF0 : ∀ x, F (0, x) = x)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hF : ∀ x t, |h x| < δ → |t| ≤ 2 * δ → h (F (t, x)) = h x + t)
    (T : Y ≃ₜ Y) (hT : ∀ x, h (T x) = h x + 2 * Real.pi)
    (hdown : ∀ x, 0 < h x → h x < δ → h (F (-h x, x)) = 0)
    (hvan : ∀ n, Subsingleton (Relative.Homology ℤ {x | h x ≤ 0} n))
    (hsub : {x | h x = 0} ⊆ {x | 0 ≤ h x ∧ h x ≤ 2 * Real.pi}) (n : ℕ) :
    Bijective (Homology.map ℤ (subsetInclusion hsub) n) := by
  have hpi := Real.pi_gt_three
  set F0 : Set Y := {x | h x = 0} with hF0d
  set band : Set Y := {x | |h x| < δ} with hband
  set slb : Set Y := {x | 0 ≤ h x ∧ h x ≤ 2 * Real.pi} with hslb
  set W : Set Y := {x | -δ < h x ∧ h x ≤ 2 * Real.pi} with hW
  set below : Set Y := {x | h x ≤ 0} with hbelow
  set L : Set Y := {x | h x < δ} with hL
  set belowT : Set Y := {x | h x ≤ 2 * Real.pi} with hbelowT
  have hF0band : F0 ⊆ band := fun x (hx : h x = 0) => by
    change |h x| < δ
    rw [hx, abs_zero]
    exact hδ
  have hslbW : slb ⊆ W := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  have hbandW : band ⊆ W := fun x hx => by
    have := abs_lt.1 (show |h x| < δ from hx)
    exact ⟨this.1, by linarith [this.2]⟩
  have hbelowL : below ⊆ L := fun x (hx : h x ≤ 0) => show h x < δ by linarith
  have hbelowbT : below ⊆ belowT := fun x (hx : h x ≤ 0) =>
    show h x ≤ 2 * Real.pi by linarith
  have hLbT : L ⊆ belowT := fun x (hx : h x < δ) => show h x ≤ 2 * Real.pi by linarith
  have a : Bijective (Homology.map ℤ (subsetInclusion hF0band) n) := by
    have key (s : unitInterval) (x : band) : h (F (-(s : ℝ) * h x.1, x.1)) = (1 - s) * h x.1 := by
      have hx : |h x.1| < δ := x.2
      have hs : |-(s : ℝ) * h x.1| ≤ 2 * δ := by
        rw [abs_mul, abs_neg, abs_of_nonneg s.2.1]
        have := mul_le_mul s.2.2 hx.le (abs_nonneg _) zero_le_one
        linarith
      rw [hF _ _ hx hs]
      ring
    have hm (s : unitInterval) (x : band) : F (-(s : ℝ) * h x.1, x.1) ∈ band := by
      change |h (F _)| < δ
      rw [key, abs_mul, abs_of_nonneg (sub_nonneg.2 s.2.2)]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (by linarith [s.2.1])) x.2
    refine bijective_map_of_deformation hF0band ⟨fun p => ⟨_, hm p.1 p.2⟩, ?_⟩ (fun x => ?_)
      (fun x => ?_) (fun s x hx => ?_) n
    · refine continuous_induced_rng.2 (F.continuous.comp ?_)
      exact (((continuous_subtype_val.comp continuous_fst).neg.mul
        (h.continuous.comp (continuous_subtype_val.comp continuous_snd))).prodMk
        (continuous_subtype_val.comp continuous_snd))
    · refine Subtype.ext ?_
      change F (-((0 : unitInterval) : ℝ) * h x.1, x.1) = x.1
      rw [Set.Icc.coe_zero, neg_zero, zero_mul, hF0]
    · change h (F (-((1 : unitInterval) : ℝ) * h x.1, x.1)) = 0
      rw [key, Set.Icc.coe_one, sub_self, zero_mul]
    · refine Subtype.ext ?_
      change F (-(s : ℝ) * h x.1, x.1) = x.1
      rw [show h x.1 = 0 from hx, mul_zero, hF0]
  have b : Bijective (Homology.map ℤ (subsetInclusion hslbW) n) := by
    have key (s : unitInterval) (x : W) :
        h (F ((s : ℝ) * max (-h x.1) 0, x.1)) = h x.1 + s * max (-h x.1) 0 := by
      have hx : -δ < h x.1 := x.2.1
      rcases le_or_gt 0 (h x.1) with h1 | h1
      · rw [max_eq_right (by linarith), mul_zero, add_zero, hF0]
      · rw [max_eq_left (by linarith)]
        refine hF _ _ (abs_lt.2 ⟨hx, by linarith⟩) ?_
        rw [abs_mul, abs_of_nonneg s.2.1, abs_neg, abs_of_neg h1]
        have := mul_le_of_le_one_left (show 0 ≤ -h x.1 by linarith) s.2.2
        linarith
    have hm (s : unitInterval) (x : W) : F ((s : ℝ) * max (-h x.1) 0, x.1) ∈ W := by
      have hx : -δ < h x.1 ∧ h x.1 ≤ 2 * Real.pi := x.2
      change -δ < h (F _) ∧ h (F _) ≤ 2 * Real.pi
      rw [key]
      have h0 : 0 ≤ (s : ℝ) * max (-h x.1) 0 := mul_nonneg s.2.1 (le_max_right _ _)
      have h1 : (s : ℝ) * max (-h x.1) 0 ≤ max (-h x.1) 0 :=
        mul_le_of_le_one_left (le_max_right _ _) s.2.2
      refine ⟨by linarith, ?_⟩
      rcases le_or_gt 0 (h x.1) with h2 | h2
      · rw [max_eq_right (by linarith), mul_zero, add_zero]
        exact hx.2
      · rw [max_eq_left (by linarith)] at h1 ⊢
        linarith
    refine bijective_map_of_deformation hslbW ⟨fun p => ⟨_, hm p.1 p.2⟩, ?_⟩ (fun x => ?_)
      (fun x => ?_) (fun s x hx => ?_) n
    · refine continuous_induced_rng.2 (F.continuous.comp ?_)
      exact ((continuous_subtype_val.comp continuous_fst).mul
        (((h.continuous.comp (continuous_subtype_val.comp continuous_snd)).neg).max
          continuous_const)).prodMk (continuous_subtype_val.comp continuous_snd)
    · refine Subtype.ext ?_
      change F (((0 : unitInterval) : ℝ) * max (-h x.1) 0, x.1) = x.1
      rw [Set.Icc.coe_zero, zero_mul, hF0]
    · change 0 ≤ h (F (((1 : unitInterval) : ℝ) * max (-h x.1) 0, x.1)) ∧
        h (F (((1 : unitInterval) : ℝ) * max (-h x.1) 0, x.1)) ≤ 2 * Real.pi
      rw [key, Set.Icc.coe_one, one_mul]
      have hx : -δ < h x.1 ∧ h x.1 ≤ 2 * Real.pi := x.2
      rcases le_or_gt 0 (h x.1) with h2 | h2
      · rw [max_eq_right (by linarith), add_zero]
        exact ⟨h2, hx.2⟩
      · rw [max_eq_left (by linarith), add_neg_cancel]
        exact ⟨le_rfl, by positivity⟩
    · refine Subtype.ext ?_
      change F ((s : ℝ) * max (-h x.1) 0, x.1) = x.1
      have h2 : 0 ≤ h x.1 := hx.1
      rw [max_eq_right (by linarith), mul_zero, hF0]
  have c : ∀ m, Bijective (Homology.map ℤ (subsetInclusion hbelowL) m) := by
    intro m
    have key (s : unitInterval) (x : L) :
        h (F (-((s : ℝ) * max (h x.1) 0), x.1)) ≤ h x.1 - s * max (h x.1) 0 ∨
          h x.1 ≤ 0 := by
      rcases le_or_gt (h x.1) 0 with h1 | h1
      · exact Or.inr h1
      · refine Or.inl (le_of_eq ?_)
        have hx : h x.1 < δ := x.2
        rw [max_eq_left h1.le, hF _ _ (abs_lt.2 ⟨by linarith, hx⟩) (by
          rw [abs_neg, abs_mul, abs_of_nonneg s.2.1, abs_of_pos h1]
          have := mul_le_of_le_one_left h1.le s.2.2
          linarith)]
        ring
    have hz (s : unitInterval) (x : L) (h1 : h x.1 ≤ 0) :
        F (-((s : ℝ) * max (h x.1) 0), x.1) = x.1 := by
      rw [max_eq_right h1, mul_zero, neg_zero, hF0]
    have hm (s : unitInterval) (x : L) : F (-((s : ℝ) * max (h x.1) 0), x.1) ∈ L := by
      change h (F _) < δ
      rcases key s x with h1 | h1
      · have h2 : 0 ≤ (s : ℝ) * max (h x.1) 0 := mul_nonneg s.2.1 (le_max_right _ _)
        have hx : h x.1 < δ := x.2
        linarith
      · rw [hz s x h1]
        exact x.2
    refine bijective_map_of_deformation hbelowL ⟨fun p => ⟨_, hm p.1 p.2⟩, ?_⟩ (fun x => ?_)
      (fun x => ?_) (fun s x hx => ?_) m
    · refine continuous_induced_rng.2 (F.continuous.comp ?_)
      exact (((continuous_subtype_val.comp continuous_fst).mul
        ((h.continuous.comp (continuous_subtype_val.comp continuous_snd)).max
          continuous_const)).neg).prodMk (continuous_subtype_val.comp continuous_snd)
    · refine Subtype.ext ?_
      change F (-(((0 : unitInterval) : ℝ) * max (h x.1) 0), x.1) = x.1
      rw [Set.Icc.coe_zero, zero_mul, neg_zero, hF0]
    · change h (F (-(((1 : unitInterval) : ℝ) * max (h x.1) 0), x.1)) ≤ 0
      rw [Set.Icc.coe_one, one_mul]
      rcases le_or_gt (h x.1) 0 with h1 | h1
      · rw [max_eq_right h1, neg_zero, hF0]
        exact h1
      · rw [max_eq_left h1.le, hdown _ h1 x.2]
    · exact Subtype.ext (hz s x hx)
  let ιb : C(below, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  let ιT : C(belowT, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  have d (m : ℕ) : Bijective (Homology.map ℤ ιb m) :=
    bijective_map_val_of_subsingleton below hvan m
  let Tb : below ≃ₜ belowT := T.subtype fun x => by
    change h x ≤ 0 ↔ h (T x) ≤ 2 * Real.pi
    rw [hT]
    constructor <;> intro <;> linarith
  have e (m : ℕ) : Bijective (Homology.map ℤ ιT m) := by
    refine bijective_map_of_comp_right (Tb : C(below, belowT)) ιT ((T : C(Y, Y)).comp ιb)
      (ContinuousMap.ext fun x => rfl) m (bijective_map_homeomorph Tb m) ?_
    exact bijective_map_comp ιb (T : C(Y, Y)) _ rfl m (d m) (bijective_map_homeomorph T m)
  have f (m : ℕ) : Bijective (Homology.map ℤ (subsetInclusion hbelowbT) m) :=
    bijective_map_of_comp_left (subsetInclusion hbelowbT) ιT ιb (ContinuousMap.ext fun x => rfl)
      m (e m) (d m)
  have g (m : ℕ) : Bijective (Homology.map ℤ (subsetInclusion hLbT) m) :=
    bijective_map_of_comp_right (subsetInclusion hbelowL) (subsetInclusion hLbT)
      (subsetInclusion hbelowbT) (ContinuousMap.ext fun x => rfl) m (c m) (f m)
  have hh : Bijective (Homology.map ℤ (subsetInclusion hbandW) n) := by
    set V : Set belowT := {x | h x.1 < δ} with hV
    set U : Set belowT := {x | -δ < h x.1} with hU
    have hVo : IsOpen V := isOpen_lt (h.continuous.comp continuous_subtype_val) continuous_const
    have hUo : IsOpen U := isOpen_lt continuous_const (h.continuous.comp continuous_subtype_val)
    let ι : C(U, belowT) := ⟨Subtype.val, continuous_subtype_val⟩
    have hι : IsOpenEmbedding ι := hUo.isOpenEmbedding_subtypeVal
    have hcov : range ι ∪ V = univ := by
      refine eq_univ_of_forall fun x => ?_
      rcases lt_or_ge (h x.1) δ with h1 | h1
      · exact Or.inr h1
      · exact Or.inl ⟨⟨x, show -δ < h x.1 by linarith⟩, rfl⟩
    have hVrel (m : ℕ) : Subsingleton (Relative.Homology ℤ V m) := by
      refine subsingleton_relative_of_bijective_map_val V (fun j => ?_) m
      let eV : V ≃ₜ L :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, hLbT x.2⟩, x.2⟩
          left_inv := fun x => rfl
          right_inv := fun x => rfl
          continuous_toFun := continuous_induced_rng.2
            (show Continuous fun x : V => x.1.1 from
              continuous_subtype_val.comp continuous_subtype_val)
          continuous_invFun := continuous_induced_rng.2 (continuous_induced_rng.2
            (show Continuous fun x : L => x.1 from continuous_subtype_val)) }
      exact bijective_map_comp (eV : C(V, L)) (subsetInclusion hLbT) _
        (ContinuousMap.ext fun x => rfl) j (bijective_map_homeomorph eV j) (g j)
    have hexc (m : ℕ) : Subsingleton (Relative.Homology ℤ (ι ⁻¹' V) m) := by
      have := hVrel m
      exact (Relative.excision ℤ ι hVo hι hcov m).1.subsingleton
    set P : Set U := ι ⁻¹' V with hP
    have hPU := bijective_map_val_of_subsingleton P hexc n
    let eP : P ≃ₜ band :=
      { toFun := fun x => ⟨x.1.1.1, show |h x.1.1.1| < δ from abs_lt.2 ⟨x.1.2, x.2⟩⟩
        invFun := fun x =>
          ⟨⟨⟨x.1, (hbandW x.2).2⟩, (abs_lt.1 (show |h x.1| < δ from x.2)).1⟩,
            (abs_lt.1 (show |h x.1| < δ from x.2)).2⟩
        left_inv := fun x => rfl
        right_inv := fun x => rfl
        continuous_toFun := continuous_induced_rng.2
          (show Continuous fun x : P => x.1.1.1 from
            continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))
        continuous_invFun := continuous_induced_rng.2 (continuous_induced_rng.2
          (continuous_induced_rng.2 (show Continuous fun x : band => x.1 from
            continuous_subtype_val))) }
    let eU : U ≃ₜ W :=
      { toFun := fun x => ⟨x.1.1, x.2, x.1.2⟩
        invFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩
        left_inv := fun x => rfl
        right_inv := fun x => rfl
        continuous_toFun := continuous_induced_rng.2
          (show Continuous fun x : U => x.1.1 from
            continuous_subtype_val.comp continuous_subtype_val)
        continuous_invFun := continuous_induced_rng.2 (continuous_induced_rng.2
          (show Continuous fun x : W => x.1 from continuous_subtype_val)) }
    refine bijective_map_of_comp_right (eP : C(P, band)) (subsetInclusion hbandW)
      ((eU : C(U, W)).comp ⟨Subtype.val, continuous_subtype_val⟩)
      (ContinuousMap.ext fun x => rfl) n (bijective_map_homeomorph eP n) ?_
    exact bijective_map_comp _ (eU : C(U, W)) _ rfl n hPU (bijective_map_homeomorph eU n)
  have i := bijective_map_comp (subsetInclusion hF0band) (subsetInclusion hbandW)
    ((subsetInclusion hbandW).comp (subsetInclusion hF0band)) rfl n a hh
  exact bijective_map_of_comp_left (subsetInclusion hsub) (subsetInclusion hslbW) _
    (ContinuousMap.ext fun x => rfl) n b i

end Novikov.Fibering.ChapterVI
