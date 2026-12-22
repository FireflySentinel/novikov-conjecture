module

public import Novikov.HomotopySphere.OddSurgery.Lemma56
public import Novikov.HomotopySphere.EvenSurgery.Hurewicz
public import Novikov.HomotopySphere.Disc.Homotopy

@[expose] public section

noncomputable section

open Set Function Metric Topology unitInterval
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (HandleSphere)
open OddSurgery (Ambient pairComplex sliceInjective injective_of_retraction surjective_of_section
  exact_inclusion_projection subspace_surjective subsingleton_pair subsingleton_pair_of_excision
  excisionMap excisionMap_connecting capSet contractible_capSet pole pole_ne_neg bandSet
  bandNormalize equator equator_bandNormalize isRadial_punctured injective_fst_radial
  isAddCyclic_homology_sphere)

universe u

theorem exists_add_of_cover {X : Type u} [TopologicalSpace X] {U V : Set X} (hU : IsOpen U)
    (hV : IsOpen V) (hc : U ∪ V = univ) (m : ℕ)
    [Subsingleton (Homology ℤ (Subtype.val ⁻¹' V : Set U) m)] (x : Homology ℤ X (m + 1)) :
    ∃ (a : Homology ℤ U (m + 1)) (b : Homology ℤ V (m + 1)),
      Homology.map ℤ (Chains.inclusion U) (m + 1) a +
        Homology.map ℤ (Chains.inclusion V) (m + 1) b = x := by
  set f : C(U, X) := Chains.inclusion U with hf
  have hfo : IsOpenEmbedding f := hU.isOpenEmbedding_subtypeVal
  have hcov : range f ∪ V = univ := by
    rw [show range f = U from Subtype.range_coe]
    exact hc
  obtain ⟨z, hz⟩ := (Relative.excision ℤ f hV hfo hcov (m + 1)).2
    ((supportedComplex ℤ V).projection.homologyMap (m + 1) x)
  have h0 : (supportedComplex ℤ (f ⁻¹' V)).shortExact.connecting m z = 0 := by
    obtain ⟨w, hw⟩ := subspace_surjective (f ⁻¹' V) m
      ((supportedComplex ℤ (f ⁻¹' V)).shortExact.connecting m z)
    have : Subsingleton (Homology ℤ (f ⁻¹' V : Set U) m) := ‹_›
    rw [← hw, Subsingleton.elim w 0, map_zero]
  obtain ⟨a, ha⟩ := ((supportedComplex ℤ (f ⁻¹' V)).shortExact.exact_right m z).1 h0
  have e : (Relative.inducedMap ℤ (f ⁻¹' V) V f fun _ h => h).homologyMap (m + 1)
      ((supportedComplex ℤ (f ⁻¹' V)).projection.homologyMap (m + 1) a) =
      (supportedComplex ℤ V).projection.homologyMap (m + 1) (Homology.map ℤ f (m + 1) a) := by
    obtain ⟨c, hc', rfl⟩ := (singularComplex ℤ U).exists_representative (m + 1) a
    rfl
  have h1 : (supportedComplex ℤ V).projection.homologyMap (m + 1)
      (x - Homology.map ℤ f (m + 1) a) = 0 := by
    rw [map_sub, ← hz, ← ha, e, sub_self]
  obtain ⟨b, hb⟩ := (exact_inclusion_projection V (m + 1) _).1 h1
  refine ⟨a, b, ?_⟩
  rw [show Homology.map ℤ (Chains.inclusion V) (m + 1) b = x - Homology.map ℤ f (m + 1) a from hb,
    add_sub_cancel]

theorem exists_fibre_class {a : ℕ} (ha : 2 ≤ a) (s₀ : HandleSphere (a + 1))
    (x : Homology ℤ (HandleSphere (a + 1) × HandleSphere (a + 2)) (a + 1)) :
    ∃ y, Homology.map ℤ ((ContinuousMap.const (HandleSphere (a + 2)) s₀).prodMk
      (ContinuousMap.id _)) (a + 1) y = x := by
  let S := HandleSphere (a + 1)
  let T := HandleSphere (a + 2)
  let U : Set (S × T) := capSet (pole a) ×ˢ univ
  let V : Set (S × T) := capSet (-pole a) ×ˢ univ
  have hU : IsOpen U := isOpen_compl_singleton.prod isOpen_univ
  have hV : IsOpen V := isOpen_compl_singleton.prod isOpen_univ
  have hc : U ∪ V = univ := eq_univ_of_forall fun p => by
    by_cases h : p.1 = pole a
    · exact Or.inr ⟨fun h' => pole_ne_neg a (h.symm.trans h'), mem_univ _⟩
    · exact Or.inl ⟨h, mem_univ _⟩
  have : Subsingleton (Homology ℤ (Subtype.val ⁻¹' V : Set U) a) := by
    have : Subsingleton (Homology ℤ (HandleSphere a) a) := by
      obtain ⟨i, rfl⟩ : ∃ i, a = i + 2 := ⟨a - 2, by omega⟩
      exact _root_.Novikov.HomotopySphere.subsingleton_homology_sphere i (i + 1) (by omega)
    have : Subsingleton (Homology ℤ (bandSet a) a) := ⟨fun x y =>
      injective_of_retraction (bandNormalize a) (equator a) (equator_bandNormalize a) a
        (Subsingleton.elim (α := Homology ℤ (HandleSphere a) a) _ _)⟩
    have : Subsingleton (Homology ℤ (bandSet a × T) a) := ⟨fun x y =>
      sliceInjective (a + 1) (bandSet a) a (by omega)
        (Subsingleton.elim (α := Homology ℤ (bandSet a) a) _ _)⟩
    let e : C((Subtype.val ⁻¹' V : Set U), bandSet a × T) :=
      ⟨fun q => (⟨q.1.1.1, q.1.2.1, q.2.1⟩, q.1.1.2), by fun_prop⟩
    let e' : C(bandSet a × T, (Subtype.val ⁻¹' V : Set U)) :=
      ⟨fun q => ⟨⟨(q.1.1, q.2), q.1.2.1, mem_univ _⟩, q.1.2.2, mem_univ _⟩, by fun_prop⟩
    have h : e'.comp e = ContinuousMap.id _ := rfl
    exact ⟨fun x y => injective_of_retraction e e' (h ▸ ContinuousMap.Homotopic.refl _) a
      (Subsingleton.elim (α := Homology ℤ (bandSet a × T) a) _ _)⟩
  have : PathConnectedSpace S := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
    (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (by omega : 1 < a + 1)) 0 zero_le_one)
  have key : ∀ (p : S) (z : Homology ℤ (capSet p ×ˢ univ : Set (S × T)) (a + 1)),
      ∃ y, Homology.map ℤ ((ContinuousMap.const T s₀).prodMk (ContinuousMap.id T)) (a + 1) y =
        Homology.map ℤ (Chains.inclusion (capSet p ×ˢ univ : Set (S × T))) (a + 1) z := by
    intro p z
    have := contractible_capSet p
    obtain ⟨q⟩ := (inferInstance : Nonempty (capSet p))
    obtain ⟨q', ⟨h₁⟩⟩ := id_nullhomotopic (capSet p)
    have h₂ : (ContinuousMap.id (capSet p)).Homotopic (ContinuousMap.const _ q) :=
      ContinuousMap.Homotopic.trans ⟨h₁⟩ ⟨(PathConnectedSpace.somePath q' q).toHomotopyConst⟩
    obtain ⟨H⟩ := h₂
    let i : C(T, (capSet p ×ˢ univ : Set (S × T))) :=
      ⟨fun t => ⟨(q.1, t), q.2, mem_univ _⟩, by fun_prop⟩
    let r : C((capSet p ×ˢ univ : Set (S × T)), T) := ⟨fun w => w.1.2, by fun_prop⟩
    have hir : (ContinuousMap.id _).Homotopic (i.comp r) := by
      have hH : Continuous fun w : I × (capSet p ×ˢ univ : Set (S × T)) =>
          H (w.1, ⟨w.2.1.1, w.2.2.1⟩) :=
        H.continuous.comp (continuous_fst.prodMk (Continuous.subtype_mk (by fun_prop) _))
      exact ⟨{ toFun := fun w => ⟨((H (w.1, ⟨w.2.1.1, w.2.2.1⟩)).1, w.2.1.2),
                  (H (w.1, ⟨w.2.1.1, w.2.2.1⟩)).2, mem_univ _⟩
               continuous_toFun := Continuous.subtype_mk
                  ((continuous_subtype_val.comp hH).prodMk (by fun_prop)) _
               map_zero_left := fun w => Subtype.ext (Prod.ext
                  (congrArg Subtype.val (H.apply_zero _)) rfl)
               map_one_left := fun w => Subtype.ext (Prod.ext
                  (congrArg Subtype.val (H.apply_one _)) rfl) }⟩
    have hfib : ((Chains.inclusion (capSet p ×ˢ univ : Set (S × T))).comp i).Homotopic
        ((ContinuousMap.const T s₀).prodMk (ContinuousMap.id T)) := by
      have γ := PathConnectedSpace.somePath q.1 s₀
      exact ⟨{ toFun := fun w => (γ w.1, w.2)
               continuous_toFun := (γ.continuous.comp continuous_fst).prodMk continuous_snd
               map_zero_left := fun t => Prod.ext γ.source rfl
               map_one_left := fun t => Prod.ext γ.target rfl }⟩
    refine ⟨Homology.map ℤ r (a + 1) z, ?_⟩
    have hz : Homology.map ℤ i (a + 1) (Homology.map ℤ r (a + 1) z) = z := by
      rw [← LinearMap.comp_apply, ← Homology.map_comp,
        ← Homology.map_eq_of_homotopic ℤ hir, Homology.map_id, LinearMap.id_apply]
    conv_rhs => rw [← hz, ← LinearMap.comp_apply, ← Homology.map_comp]
    rw [Homology.map_eq_of_homotopic ℤ hfib]
  obtain ⟨x₁, x₂, hx⟩ := exists_add_of_cover hU hV hc a x
  obtain ⟨y₁, h₁⟩ := key (pole a) x₁
  obtain ⟨y₂, h₂⟩ := key (-pole a) x₂
  refine ⟨y₁ + y₂, ?_⟩
  rw [map_add, h₁, h₂]
  exact hx

theorem injective_fst_sphereProd {a : ℕ} (ha : 2 ≤ a) :
    Injective (Homology.map ℤ
      (ContinuousMap.fst : C(HandleSphere (a + 2) × HandleSphere (a + 1), HandleSphere (a + 2)))
      (a + 1)) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  let sw : C(HandleSphere (a + 2) × HandleSphere (a + 1),
      HandleSphere (a + 1) × HandleSphere (a + 2)) := ContinuousMap.prodSwap
  obtain ⟨y, hy⟩ := exists_fibre_class ha (pole a) (Homology.map ℤ sw (a + 1) x)
  have hy0 : y = 0 := by
    have h := congrArg (Homology.map ℤ
      (ContinuousMap.snd : C(HandleSphere (a + 1) × HandleSphere (a + 2), _)) (a + 1)) hy
    rw [← LinearMap.comp_apply, ← Homology.map_comp, ← LinearMap.comp_apply,
      ← Homology.map_comp] at h
    rw [show (ContinuousMap.snd : C(HandleSphere (a + 1) × HandleSphere (a + 2), _)).comp
        ((ContinuousMap.const _ (pole a)).prodMk (ContinuousMap.id _)) = ContinuousMap.id _ from
        rfl, Homology.map_id, LinearMap.id_apply] at h
    exact h.trans hx
  rw [hy0, map_zero] at hy
  have hsw : ContinuousMap.prodSwap.comp sw = ContinuousMap.id _ := rfl
  have h := injective_of_retraction sw ContinuousMap.prodSwap
    (hsw ▸ ContinuousMap.Homotopic.refl _) (a + 1)
  exact h (hy.symm.trans (map_zero _).symm)

section Tube

variable {Y : Type u} [TopologicalSpace Y] {m c : ℕ}
  {t : C(HandleSphere (m + 1) × Ambient c, Y)} {U : Set Y}

def puncturedTube (hpre : t ⁻¹' U = {p | p.2 ≠ 0}) :
    (t ⁻¹' U : Set (HandleSphere (m + 1) × Ambient c)) ≃ₜ
      HandleSphere (m + 1) × ({0}ᶜ : Set (Ambient c)) where
  toFun p := (p.1.1, ⟨p.1.2, hpre.le p.2⟩)
  invFun q := ⟨(q.1, q.2.1), hpre.ge q.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun :=
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _

def punctureForward (hpre : t ⁻¹' U = {p | p.2 ≠ 0}) :
    C((t ⁻¹' U : Set (HandleSphere (m + 1) × Ambient c)),
      HandleSphere (m + 1) × ({0}ᶜ : Set (Ambient c))) :=
  ⟨puncturedTube hpre, (puncturedTube hpre).continuous⟩

def punctureBackward (hpre : t ⁻¹' U = {p | p.2 ≠ 0}) :
    C(HandleSphere (m + 1) × ({0}ᶜ : Set (Ambient c)),
      (t ⁻¹' U : Set (HandleSphere (m + 1) × Ambient c))) :=
  ⟨(puncturedTube hpre).symm, (puncturedTube hpre).symm.continuous⟩

theorem punctureBackward_comp_forward (hpre : t ⁻¹' U = {p | p.2 ≠ 0}) :
    (punctureBackward hpre).comp (punctureForward hpre) = ContinuousMap.id _ :=
  ContinuousMap.ext (puncturedTube hpre).symm_apply_apply

def punctureSphere {d : ℕ} {t : C(HandleSphere (m + 1) × Ambient (d + 1), Y)}
    (hpre : t ⁻¹' U = {p | p.2 ≠ 0}) :
    C(HandleSphere (m + 1) × HandleSphere (d + 1),
      (t ⁻¹' U : Set (HandleSphere (m + 1) × Ambient (d + 1)))) :=
  (punctureBackward hpre).comp
    ((ContinuousMap.id _).prodMap (isRadial_punctured (d + 1)).fromSphere)

theorem bijective_punctureSphere {d : ℕ} {t : C(HandleSphere (m + 1) × Ambient (d + 1), Y)}
    (hpre : t ⁻¹' U = {p | p.2 ≠ 0}) (n : ℕ) :
    Bijective (Homology.map ℤ (punctureSphere hpre) n) := by
  let h := isRadial_punctured (d + 1)
  let r : C((t ⁻¹' U : Set (HandleSphere (m + 1) × Ambient (d + 1))),
      HandleSphere (m + 1) × HandleSphere (d + 1)) :=
    ((ContinuousMap.id _).prodMap h.normalize).comp (punctureForward hpre)
  have h₁ : (r.comp (punctureSphere hpre)) = ContinuousMap.id _ := by
    refine ContinuousMap.ext fun p => Prod.ext rfl (Subtype.ext ?_)
    change ‖(1 / 2 : ℝ) • (p.2 : Ambient (d + 1))‖⁻¹ • ((1 / 2 : ℝ) • (p.2 : Ambient (d + 1))) = p.2
    rw [norm_smul, OddSurgery.norm_sphere, mul_one, smul_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      inv_mul_cancel₀ (by norm_num : (1 / 2 : ℝ) ≠ 0), one_smul]
  have h₂ : ((punctureSphere hpre).comp r).Homotopic (ContinuousMap.id _) := by
    have e : (punctureSphere hpre).comp r = (punctureBackward hpre).comp
        (((ContinuousMap.id _).prodMap (h.fromSphere.comp h.normalize)).comp
          (punctureForward hpre)) := rfl
    have e' : (punctureBackward hpre).comp
        (((ContinuousMap.id _).prodMap (ContinuousMap.id _)).comp
          (punctureForward hpre)) = ContinuousMap.id _ :=
      ContinuousMap.ext (puncturedTube hpre).symm_apply_apply
    rw [e, ← e']
    exact (ContinuousMap.Homotopic.refl _).comp
      (((ContinuousMap.Homotopic.refl _).prodMap h.fromSphere_normalize).comp
        (ContinuousMap.Homotopic.refl _))
  exact ⟨injective_of_retraction _ r (h₁ ▸ ContinuousMap.Homotopic.refl _) n,
    surjective_of_section _ r h₂ n⟩

theorem subsingleton_tube_pair (ht : IsOpenEmbedding t) (hU : IsOpen U)
    (hcov : range t ∪ U = univ) (hpre : t ⁻¹' U = {p | p.2 ≠ 0}) (n : ℕ) (hn : n < c) :
    Subsingleton ((pairComplex U).Homology n) := by
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
  have : Subsingleton ((pairComplex (t ⁻¹' U)).Homology n) := by
    refine subsingleton_pair (t ⁻¹' U) n ?_ fun j hj => ?_
    · let e : Ambient (d + 1) := EuclideanSpace.single 0 1
      have he : e ≠ 0 := by
        simp [e]
      let s : C(HandleSphere (m + 1) × Ambient (d + 1),
          (t ⁻¹' U : Set (HandleSphere (m + 1) × Ambient (d + 1)))) :=
        ⟨fun p => ⟨(p.1, e), hpre.ge he⟩,
          (continuous_fst.prodMk continuous_const).subtype_mk _⟩
      refine surjective_of_section _ s ⟨?_⟩ n
      exact
        { toFun := fun w => (w.2.1, (1 - (w.1 : ℝ)) • e + (w.1 : ℝ) • w.2.2)
          continuous_toFun := by fun_prop
          map_zero_left := fun p => Prod.ext rfl (by
            change (1 - (0 : ℝ)) • e + (0 : ℝ) • p.2 = e
            rw [sub_zero, one_smul, zero_smul, add_zero])
          map_one_left := fun p => Prod.ext rfl (by
            change (1 - (1 : ℝ)) • e + (1 : ℝ) • p.2 = p.2
            rw [sub_self, zero_smul, one_smul, zero_add]) }
    · have h₁ : Injective (Homology.map ℤ
          (ContinuousMap.fst.comp (Chains.inclusion (t ⁻¹' U))) j) := by
        have e : ContinuousMap.fst.comp (Chains.inclusion (t ⁻¹' U)) =
            (OddSurgery.prodFst (HandleSphere (m + 1)) ({0}ᶜ : Set (Ambient (d + 1)))).comp
              (punctureForward hpre) := rfl
        rw [e, Homology.map_comp]
        exact (injective_fst_radial (isRadial_punctured _) (sliceInjective d) (by omega)).comp
          (injective_of_retraction _ (punctureBackward hpre)
            (punctureBackward_comp_forward hpre ▸ ContinuousMap.Homotopic.refl _) j)
      rw [Homology.map_comp] at h₁
      exact Injective.of_comp h₁
  exact subsingleton_pair_of_excision t hU ht hcov n

theorem exists_puncture_class (ht : IsOpenEmbedding t) (hU : IsOpen U)
    (hcov : range t ∪ U = univ) (n : ℕ) (y : Homology ℤ U n)
    (hy : Homology.map ℤ (Chains.inclusion U) n y = 0) :
    ∃ w : Homology ℤ (t ⁻¹' U : Set (HandleSphere (m + 1) × Ambient c)) n,
      Homology.map ℤ (Chains.inclusion (t ⁻¹' U)) n w = 0 ∧
        Homology.map ℤ (t.restrictPreimage U) n w = y := by
  let sU := (supportedComplex ℤ U).shortExact
  let sP := (supportedComplex ℤ (t ⁻¹' U)).shortExact
  have h0 : (supportedComplex ℤ U).inclusion.homologyMap n
      ((subspaceMap ℤ U).homologyMap n y) = 0 :=
    (OddSurgery.subspace_comp_inclusion U n y).trans hy
  obtain ⟨z, hz⟩ := (sU.exact_left n _).1 h0
  obtain ⟨z', rfl⟩ := (Relative.excision ℤ t hU ht hcov (n + 1)).2 z
  obtain ⟨w, hw⟩ := subspace_surjective (t ⁻¹' U) n (sP.connecting n z')
  refine ⟨w, ?_, ?_⟩
  · have h := (sP.exact_left n _).2 ⟨z', hw.symm⟩
    exact (OddSurgery.subspace_comp_inclusion (t ⁻¹' U) n w).symm.trans h
  · have h1 := excisionMap_connecting t U n z' w hw
    exact ((quasiIso_subspaceMap ℤ U n).1 (hz.symm.trans h1)).symm

end Tube

theorem injective_inclusion_of_tube {Y : Type u} [TopologicalSpace Y] {a : ℕ} (ha : 2 ≤ a)
    {t : C(HandleSphere (a + 2) × Ambient (a + 1), Y)} {U : Set Y} (ht : IsOpenEmbedding t)
    (hU : IsOpen U) (hcov : range t ∪ U = univ) (hpre : t ⁻¹' U = {p | p.2 ≠ 0}) :
    Injective (Homology.map ℤ (Chains.inclusion U) (a + 1)) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  obtain ⟨w, hw, rfl⟩ := exists_puncture_class (m := a + 1) ht hU hcov (a + 1) y hy
  obtain ⟨v, rfl⟩ := (bijective_punctureSphere (m := a + 1) hpre (a + 1)).2 w
  have hv : v = 0 := by
    refine injective_fst_sphereProd ha ?_
    rw [map_zero]
    have h := congrArg (Homology.map ℤ
      (ContinuousMap.fst : C(HandleSphere (a + 2) × Ambient (a + 1), _)) (a + 1)) hw
    rw [map_zero, ← LinearMap.comp_apply, ← Homology.map_comp, ← LinearMap.comp_apply,
      ← Homology.map_comp] at h
    exact h
  rw [hv, map_zero, map_zero]

theorem isAddCyclic_tube_pair {Y : Type u} [TopologicalSpace Y] {a : ℕ} (ha : 2 ≤ a)
    {t : C(HandleSphere (a + 2) × Ambient (a + 1), Y)} {U : Set Y} (ht : IsOpenEmbedding t)
    (hU : IsOpen U) (hcov : range t ∪ U = univ) (hpre : t ⁻¹' U = {p | p.2 ≠ 0}) :
    IsAddCyclic ((pairComplex U).Homology (a + 1)) := by
  set P := t ⁻¹' U with hP
  let sP := (supportedComplex ℤ P).shortExact
  have hc : IsAddCyclic (Homology ℤ (HandleSphere (a + 2) × HandleSphere (a + 1)) a) := by
    have := isAddCyclic_homology_sphere a (by omega : 1 ≤ a)
    let sw : C(HandleSphere (a + 2) × HandleSphere (a + 1),
        HandleSphere (a + 1) × HandleSphere (a + 2)) := ContinuousMap.prodSwap
    let f := (Homology.map ℤ (ContinuousMap.fst : C(HandleSphere (a + 1) × HandleSphere (a + 2), _))
      a).comp (Homology.map ℤ sw a)
    have hsw : ContinuousMap.prodSwap.comp sw = ContinuousMap.id _ := rfl
    have hf : Injective f :=
      (sliceInjective (a + 1) (HandleSphere (a + 1)) a (by omega)).comp
        (injective_of_retraction sw ContinuousMap.prodSwap
          (hsw ▸ ContinuousMap.Homotopic.refl _) a)
    exact isAddCyclic_of_injective f.toAddMonoidHom hf
  have hcP : IsAddCyclic (Homology ℤ P a) :=
    isAddCyclic_of_surjective (LinearEquiv.ofBijective _
      (bijective_punctureSphere (m := a + 1) hpre a)).toAddEquiv.toAddMonoidHom
      (LinearEquiv.surjective _)
  have hsurj : Surjective (Homology.map ℤ (Chains.inclusion P) (a + 1)) := by
    let e : Ambient (a + 1) := EuclideanSpace.single 0 1
    have he : e ≠ 0 := by
      simp [e]
    let s : C(HandleSphere (a + 2) × Ambient (a + 1), P) :=
      ⟨fun p => ⟨(p.1, e), hpre.ge he⟩, (continuous_fst.prodMk continuous_const).subtype_mk _⟩
    refine surjective_of_section _ s ⟨?_⟩ (a + 1)
    exact
      { toFun := fun w => (w.2.1, (1 - (w.1 : ℝ)) • e + (w.1 : ℝ) • w.2.2)
        continuous_toFun := by fun_prop
        map_zero_left := fun p => Prod.ext rfl (by
          change (1 - (0 : ℝ)) • e + (0 : ℝ) • p.2 = e
          rw [sub_zero, one_smul, zero_smul, add_zero])
        map_one_left := fun p => Prod.ext rfl (by
          change (1 - (1 : ℝ)) • e + (1 : ℝ) • p.2 = p.2
          rw [sub_self, zero_smul, one_smul, zero_add]) }
  have hinj : Injective ((subspaceMap ℤ P).homologyMap a) := (quasiIso_subspaceMap ℤ P a).1
  have hδ : Injective (sP.connecting a) := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    obtain ⟨x, rfl⟩ := (sP.exact_right a z).1 hz
    obtain ⟨p, rfl⟩ := hsurj x
    exact (exact_inclusion_projection P (a + 1) _).2 ⟨p, rfl⟩
  have hrel : IsAddCyclic ((pairComplex P).Homology (a + 1)) := by
    let e := LinearEquiv.ofBijective _ (quasiIso_subspaceMap ℤ P a)
    exact isAddCyclic_of_injective (e.symm.toLinearMap.comp (sP.connecting a)).toAddMonoidHom
      (e.symm.injective.comp hδ)
  exact isAddCyclic_of_surjective
    ((Relative.inducedMap ℤ P U t fun _ h => h).homologyMap (a + 1)).toAddMonoidHom
    (Relative.excision ℤ t hU ht hcov (a + 1)).2

end Novikov.HomotopySphere.EvenSurgery
