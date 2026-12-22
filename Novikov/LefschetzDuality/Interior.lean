module

public import Novikov.LefschetzDuality.Collar
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

noncomputable section

open Set Function Topology unitInterval

namespace Novikov.LefschetzDuality

universe u

variable {M E : Type u} [TopologicalSpace M] [TopologicalSpace E] {A : Set M}

section Lift

variable (C : Collar A) {p : C(E, M)} (hp : IsCoveringMap p)

abbrev Collar.range : Set M := Set.range C.map

def Collar.coordinate : C.range ≃ₜ A × I :=
  C.closedEmbedding.isEmbedding.toHomeomorph.symm

lemma Collar.map_coordinate (x : C.range) : C.map (C.coordinate x) = x.1 :=
  congrArg Subtype.val (C.closedEmbedding.isEmbedding.toHomeomorph.apply_symm_apply x)

lemma Collar.coordinate_map (z : A × I) : C.coordinate ⟨C.map z, mem_range_self z⟩ = z :=
  C.closedEmbedding.isEmbedding.toHomeomorph.symm_apply_apply z

def Collar.track : C(I × (p ⁻¹' C.range), M) :=
  ⟨fun z => C.map ((C.coordinate ⟨p z.2.1, z.2.2⟩).1,
      σ z.1 * (C.coordinate ⟨p z.2.1, z.2.2⟩).2),
    C.closedEmbedding.continuous.comp (by
      have h : Continuous fun z : I × (p ⁻¹' C.range) => C.coordinate ⟨p z.2.1, z.2.2⟩ :=
        C.coordinate.continuous.comp ((p.continuous.comp
          (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
      exact h.fst.prodMk ((continuous_symm.comp continuous_fst).mul h.snd))⟩

lemma Collar.track_zero (e : p ⁻¹' C.range) : C.track (0, e) = p e.1 := by
  change C.map (_, σ 0 * _) = _
  rw [symm_zero, one_mul]
  exact C.map_coordinate ⟨p e.1, e.2⟩

def Collar.slide : C(I × (p ⁻¹' C.range), E) :=
  hp.liftHomotopy C.track ⟨Subtype.val, continuous_subtype_val⟩ C.track_zero

lemma Collar.proj_slide (s : I) (e : p ⁻¹' C.range) : p (C.slide hp (s, e)) = C.track (s, e) :=
  congrFun (hp.liftHomotopy_lifts C.track ⟨Subtype.val, continuous_subtype_val⟩ C.track_zero)
    (s, e)

lemma Collar.slide_zero (e : p ⁻¹' C.range) : C.slide hp (0, e) = e.1 :=
  hp.liftHomotopy_zero C.track ⟨Subtype.val, continuous_subtype_val⟩ C.track_zero e

def Collar.rise : C(I × (p ⁻¹' A), M) :=
  ⟨fun z => C.map (⟨p z.2.1, z.2.2⟩, z.1),
    C.closedEmbedding.continuous.comp
      (((p.continuous.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _).prodMk
        continuous_fst)⟩

lemma Collar.rise_zero (a : p ⁻¹' A) : C.rise (0, a) = p a.1 := C.zero ⟨p a.1, a.2⟩

def Collar.liftMap : C(I × (p ⁻¹' A), E) :=
  hp.liftHomotopy C.rise ⟨Subtype.val, continuous_subtype_val⟩ C.rise_zero

lemma Collar.proj_liftMap (s : I) (a : p ⁻¹' A) :
    p (C.liftMap hp (s, a)) = C.map (⟨p a.1, a.2⟩, s) :=
  congrFun (hp.liftHomotopy_lifts C.rise ⟨Subtype.val, continuous_subtype_val⟩ C.rise_zero)
    (s, a)

lemma Collar.liftMap_zero (a : p ⁻¹' A) : C.liftMap hp (0, a) = a.1 :=
  hp.liftHomotopy_zero C.rise ⟨Subtype.val, continuous_subtype_val⟩ C.rise_zero a

lemma Collar.liftMap_mem_range (s : I) (a : p ⁻¹' A) : C.liftMap hp (s, a) ∈ p ⁻¹' C.range := by
  change p _ ∈ C.range
  rw [C.proj_liftMap]
  exact mem_range_self _

lemma Collar.coordinate_liftMap (s : I) (a : p ⁻¹' A)
    (h : p (C.liftMap hp (s, a)) ∈ C.range) :
    C.coordinate ⟨p (C.liftMap hp (s, a)), h⟩ = (⟨p a.1, a.2⟩, s) := by
  have e : (⟨p (C.liftMap hp (s, a)), h⟩ : C.range) =
      ⟨C.map (⟨p a.1, a.2⟩, s), mem_range_self _⟩ := Subtype.ext (C.proj_liftMap hp s a)
  rw [e, C.coordinate_map]

lemma Collar.slide_liftMap (s : I) (a : p ⁻¹' A) :
    C.slide hp (1, ⟨C.liftMap hp (s, a), C.liftMap_mem_range hp s a⟩) = a.1 := by
  let γ₁ : C(I, E) := ⟨fun t => C.slide hp (t, ⟨C.liftMap hp (s, a),
    C.liftMap_mem_range hp s a⟩), (C.slide hp).continuous.comp
      (continuous_id.prodMk continuous_const)⟩
  let γ₂ : C(I, E) := ⟨fun t => C.liftMap hp (σ t * s, a),
    (C.liftMap hp).continuous.comp ((continuous_symm.mul continuous_const).prodMk
      continuous_const)⟩
  have h : (γ₁ : I → E) = γ₂ := by
    refine hp.eq_of_comp_eq γ₁.continuous γ₂.continuous (funext fun t => ?_) 0 ?_
    · change p (C.slide hp (t, _)) = p (C.liftMap hp (σ t * s, a))
      rw [C.proj_slide, C.proj_liftMap]
      change C.map (_, σ t * _) = _
      rw [C.coordinate_liftMap]
    · change C.slide hp (0, _) = C.liftMap hp (σ 0 * s, a)
      rw [C.slide_zero, symm_zero, one_mul]
  have h1 := congrFun h 1
  change C.slide hp (1, _) = C.liftMap hp (σ 1 * s, a) at h1
  rw [h1, symm_one, zero_mul, C.liftMap_zero]

lemma Collar.slide_one_mem (e : p ⁻¹' C.range) : C.slide hp (1, e) ∈ p ⁻¹' A := by
  change p _ ∈ A
  rw [C.proj_slide]
  change C.map (_, σ 1 * _) ∈ A
  rw [symm_one, zero_mul, C.zero]
  exact Subtype.coe_prop _

lemma Collar.liftMap_slide (e : p ⁻¹' C.range) :
    C.liftMap hp ((C.coordinate ⟨p e.1, e.2⟩).2,
      ⟨C.slide hp (1, e), C.slide_one_mem hp e⟩) = e.1 := by
  set z := C.coordinate ⟨p e.1, e.2⟩ with hz
  have hbase : p (C.slide hp (1, e)) = z.1.1 := by
    rw [C.proj_slide]
    change C.map (z.1, σ 1 * z.2) = _
    rw [symm_one, zero_mul, C.zero]
  let γ₁ : C(I, E) := ⟨fun t => C.liftMap hp (t * z.2,
    ⟨C.slide hp (1, e), C.slide_one_mem hp e⟩), (C.liftMap hp).continuous.comp
      ((continuous_id.mul continuous_const).prodMk continuous_const)⟩
  let γ₂ : C(I, E) := ⟨fun t => C.slide hp (σ t, e),
    (C.slide hp).continuous.comp (continuous_symm.prodMk continuous_const)⟩
  have h : (γ₁ : I → E) = γ₂ := by
    refine hp.eq_of_comp_eq γ₁.continuous γ₂.continuous (funext fun t => ?_) 0 ?_
    · change p (C.liftMap hp (t * z.2, _)) = p (C.slide hp (σ t, e))
      refine (C.proj_liftMap hp _ _).trans (Eq.trans ?_ (C.proj_slide hp (σ t) e).symm)
      refine (congrArg (fun b => C.map (b, t * z.2)) (Subtype.ext hbase)).trans ?_
      change C.map (z.1, t * z.2) = C.map (z.1, σ (σ t) * z.2)
      rw [symm_symm]
    · change C.liftMap hp (0 * z.2, _) = C.slide hp (σ 0, e)
      rw [zero_mul, C.liftMap_zero, symm_zero]
  have h1 := congrFun h 1
  change C.liftMap hp (1 * z.2, _) = C.slide hp (σ 1, e) at h1
  rwa [one_mul, symm_one, C.slide_zero] at h1

def Collar.liftHomeomorph : (p ⁻¹' A) × I ≃ₜ p ⁻¹' C.range where
  toFun z := ⟨C.liftMap hp (z.2, z.1), C.liftMap_mem_range hp z.2 z.1⟩
  invFun e := (⟨C.slide hp (1, e), C.slide_one_mem hp e⟩, (C.coordinate ⟨p e.1, e.2⟩).2)
  left_inv z := by
    have h := C.coordinate_liftMap hp z.2 z.1 (C.liftMap_mem_range hp z.2 z.1)
    exact Prod.ext (Subtype.ext (C.slide_liftMap hp z.2 z.1)) (congrArg (fun w => w.2) h)
  right_inv e := Subtype.ext (C.liftMap_slide hp e)
  continuous_toFun := ((C.liftMap hp).continuous.comp
    (continuous_snd.prodMk continuous_fst)).subtype_mk _
  continuous_invFun :=
    (((C.slide hp).continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _).prodMk
      (continuous_snd.comp (C.coordinate.continuous.comp
        ((p.continuous.comp continuous_subtype_val).subtype_mk _)))

def Collar.lift : Collar (p ⁻¹' A) where
  map z := (C.liftHomeomorph hp z).1
  closedEmbedding :=
    (C.closedEmbedding.isClosed_range.preimage p.continuous).isClosedEmbedding_subtypeVal.comp
      (C.liftHomeomorph hp).isClosedEmbedding
  zero a := C.liftMap_zero hp a
  open_initial := by
    have h : (fun z => (C.liftHomeomorph hp z).1) '' {z | (z.2 : ℝ) < 1} =
        p ⁻¹' (C.map '' {z | (z.2 : ℝ) < 1}) := by
      ext e
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨(⟨p z.1.1, z.1.2⟩, z.2), hz, (C.proj_liftMap hp z.2 z.1).symm⟩
      · rintro ⟨w, hw, he⟩
        have hr : e ∈ p ⁻¹' C.range := ⟨w, he⟩
        refine ⟨(C.liftHomeomorph hp).symm ⟨e, hr⟩, ?_, ?_⟩
        · change ((C.coordinate ⟨p e, hr⟩).2 : ℝ) < 1
          have e1 : (⟨p e, hr⟩ : C.range) = ⟨C.map w, mem_range_self w⟩ := Subtype.ext he.symm
          rwa [e1, C.coordinate_map]
        · exact congrArg Subtype.val ((C.liftHomeomorph hp).apply_symm_apply ⟨e, hr⟩)
    rw [h]
    exact C.open_initial.preimage p.continuous

lemma Collar.proj_lift (a : p ⁻¹' A) (s : I) :
    p ((C.lift hp).map (a, s)) = C.map (⟨p a.1, a.2⟩, s) :=
  C.proj_liftMap hp s a

end Lift

section Stretch

variable {X : Type u} [TopologicalSpace X] {B : Set X} (C : Collar B)
  {Y : Type*} [TopologicalSpace Y]

open Classical in
def Collar.stretchFun (φ : I → I) (x : X) : X :=
  if h : x ∈ C.range then C.map ((C.coordinate ⟨x, h⟩).1, φ (C.coordinate ⟨x, h⟩).2) else x

lemma Collar.stretchFun_map (φ : I → I) (z : B × I) :
    C.stretchFun φ (C.map z) = C.map (z.1, φ z.2) := by
  unfold stretchFun
  rw [dite_eq_left (mem_range_self z), C.coordinate_map]

lemma Collar.stretchFun_of_not {φ : I → I} {x : X} (h : x ∉ C.range) : C.stretchFun φ x = x :=
  dite_eq_right h

def Collar.stretch (φ : C(Y × I, I)) (hφ : ∀ y, φ (y, 1) = 1) : C(Y × X, X) := by
  refine ⟨fun w => C.stretchFun (fun s => φ (w.1, s)) w.2, ?_⟩
  let F : Set (Y × X) := univ ×ˢ (C.map '' {z | (z.2 : ℝ) < 1})ᶜ
  let R : Set (Y × X) := univ ×ˢ C.range
  have hF : IsClosed F := isClosed_univ.prod C.open_initial.isClosed_compl
  have hR : IsClosed R := isClosed_univ.prod C.closedEmbedding.isClosed_range
  have hcover : F ∪ R = univ := by
    refine eq_univ_of_forall fun w => ?_
    by_cases h : w.2 ∈ C.range
    · exact .inr ⟨mem_univ _, h⟩
    · exact .inl ⟨mem_univ _, fun ⟨z, _, hz⟩ => h ⟨z, hz⟩⟩
  have hFc : ContinuousOn (fun w : Y × X => C.stretchFun (fun s => φ (w.1, s)) w.2) F := by
    refine continuous_snd.continuousOn.congr fun w hw => ?_
    by_cases h : w.2 ∈ C.range
    · obtain ⟨z, hz⟩ := h
      have h1 : z.2 = 1 := by
        by_contra hne
        exact hw.2 ⟨z, lt_of_le_of_ne z.2.2.2 fun e => hne (Subtype.ext e), hz⟩
      rw [← hz, C.stretchFun_map, h1, hφ, ← h1]
    · exact C.stretchFun_of_not h
  have hRc : ContinuousOn (fun w : Y × X => C.stretchFun (fun s => φ (w.1, s)) w.2) R := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hz : Continuous fun w : R => C.coordinate ⟨w.1.2, w.2.2⟩ :=
      C.coordinate.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    have h : (R.domRestrict fun w => C.stretchFun (fun s => φ (w.1, s)) w.2) = fun w : R =>
        C.map ((C.coordinate ⟨w.1.2, w.2.2⟩).1,
          φ (w.1.1, (C.coordinate ⟨w.1.2, w.2.2⟩).2)) :=
      funext fun w => dite_eq_left w.2.2
    rw [h]
    exact C.closedEmbedding.continuous.comp (hz.fst.prodMk (φ.continuous.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk hz.snd)))
  have h := hFc.union_of_isClosed hRc hF hR
  rwa [hcover, continuousOn_univ] at h

lemma Collar.stretch_apply (φ : C(Y × I, I)) (hφ : ∀ y, φ (y, 1) = 1) (y : Y) (x : X) :
    C.stretch φ hφ (y, x) = C.stretchFun (fun s => φ (y, s)) x := rfl

lemma Collar.stretchFun_comp (φ ψ : I → I) (x : X) :
    C.stretchFun φ (C.stretchFun ψ x) = C.stretchFun (φ ∘ ψ) x := by
  by_cases h : x ∈ C.range
  · obtain ⟨z, rfl⟩ := h
    rw [C.stretchFun_map, C.stretchFun_map, C.stretchFun_map]
    rfl
  · rw [C.stretchFun_of_not h, C.stretchFun_of_not h, C.stretchFun_of_not h]

lemma Collar.stretchFun_id (x : X) : C.stretchFun id x = x := by
  by_cases h : x ∈ C.range
  · obtain ⟨z, rfl⟩ := h
    exact C.stretchFun_map id z
  · exact C.stretchFun_of_not h

lemma Collar.stretchFun_not_mem {φ : I → I} (hφ : ∀ s, s ≠ 0 → φ s ≠ 0) {x : X} (hx : x ∉ B) :
    C.stretchFun φ x ∉ B := by
  by_cases h : x ∈ C.range
  · obtain ⟨z, rfl⟩ := h
    rw [C.stretchFun_map, C.mem_iff]
    exact hφ _ fun h0 => hx ((C.mem_iff z).mpr h0)
  · rwa [C.stretchFun_of_not h]

end Stretch

end Novikov.LefschetzDuality
