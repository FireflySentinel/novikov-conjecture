module

public import Novikov.Fibering.ChapterVI.Triple

@[expose] public section

noncomputable section

open Set Function Topology OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped unitInterval

namespace Novikov.Fibering.ClosedExcision

section Subspace

variable {X : Type*} [TopologicalSpace X] {U V : Set X}

theorem quasiIso_subspacePair :
    ∃ e : ChainMap (Relative.complex ℤ (Subtype.val ⁻¹' U : Set V)) (pairComplex U V),
      e.QuasiIso ∧ ∀ (n : ℕ) (x : Chains ℤ V n),
        e.f n (Submodule.Quotient.mk x) =
          Submodule.Quotient.mk ⟨push ℤ (Chains.inclusion V) n x,
            push_supportedIn ℤ (Chains.inclusion V) (A := univ) (fun y _ => y.2) n
              (mem_supportedIn_univ x)⟩ := by
  have hval (n : ℕ) (x : Chains ℤ V n) :
      push ℤ (Chains.inclusion V) n x ∈ supportedIn ℤ V n :=
    push_supportedIn ℤ (Chains.inclusion V) (A := univ) (fun y _ => y.2) n (mem_supportedIn_univ x)
  have hmem (n : ℕ) (x : Chains ℤ V n) :
      push ℤ (Chains.inclusion V) n x ∈ supportedIn ℤ U n ↔
        x ∈ supportedIn ℤ (Subtype.val ⁻¹' U : Set V) n := by
    refine ⟨fun hx => supportedIn_preimage ℤ (Chains.inclusion V) IsEmbedding.subtypeVal _ hx,
      fun hx => push_supportedIn ℤ (Chains.inclusion V) (fun y hy => hy) n hx⟩
  let F (n : ℕ) : Chains ℤ V n →ₗ[ℤ] (supportedComplex ℤ V).complex.M n :=
    (push ℤ (Chains.inclusion V) n).codRestrict (supportedIn ℤ V n) (hval n)
  let e : ChainMap (Relative.complex ℤ (Subtype.val ⁻¹' U : Set V)) (pairComplex U V) :=
    { f := fun n => Submodule.mapQ (supportedIn ℤ (Subtype.val ⁻¹' U : Set V) n)
        ((pairSub U V).chains n) (F n) fun x hx => (hmem n x).2 hx
      comm := fun n x => by
        obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        exact congrArg Submodule.Quotient.mk
          (Subtype.ext (push_boundary ℤ (Chains.inclusion V) n c)) }
  refine ⟨e, ChainMap.quasiIso_of_bijective e fun n => ⟨?_, ?_⟩, fun n x => rfl⟩
  · refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    have h1 : F n c ∈ (pairSub U V).chains n := (Submodule.Quotient.mk_eq_zero _).1 hz
    exact (Submodule.Quotient.mk_eq_zero _).2 ((hmem n c).1 h1)
  · intro z
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    have hc : c.1 ∈ (supportedIn ℤ (univ : Set V) n).map (push ℤ (Chains.inclusion V) n) := by
      rw [map_supportedIn ℤ (Chains.inclusion V) (n := n) IsInducing.subtypeVal]
      have : (Chains.inclusion V) '' univ = V := by
        change Subtype.val '' (univ : Set V) = V
        rw [image_univ, Subtype.range_coe]
      rw [this]
      exact c.2
    obtain ⟨d, -, hd⟩ := hc
    exact ⟨Submodule.Quotient.mk d, congrArg Submodule.Quotient.mk (Subtype.ext hd)⟩

end Subspace

section Retract

variable {W : Type*} [TopologicalSpace W] {A Y U : Set W} (H : C(unitInterval × U, W))

theorem quasiIso_retract (hA : IsClosed A) (hAY : A ∪ Y = univ) (hU : IsOpen U) (hAU : A ⊆ U)
    (h1 : ∀ x, H (1, x) = x.1) (h0 : ∀ x, H (0, x) ∈ A) (hHU : ∀ t x, H (t, x) ∈ U)
    (hfix : ∀ t (x : U), x.1 ∈ A → H (t, x) = x.1) (hHY : ∀ t (x : U), x.1 ∈ Y → H (t, x) ∈ Y) :
    (Relative.inducedMap ℤ (Subtype.val ⁻¹' A : Set Y) A (Chains.inclusion Y)
      (fun _ h => h)).QuasiIso := by
  set V : Set W := Aᶜ with hVdef
  have hV : IsOpen V := hA.isOpen_compl
  have hUV : U ∪ V = univ := eq_univ_of_forall fun x => by
    by_cases h : x ∈ A
    · exact Or.inl (hAU h)
    · exact Or.inr h
  let ex1 := Relative.excision ℤ (V := U) (Chains.inclusion V) hU hV.isOpenEmbedding_subtypeVal
    (by
      change range (Subtype.val : V → W) ∪ U = univ
      rw [Subtype.range_coe, union_comm, hUV])
  let UY : Set Y := Subtype.val ⁻¹' U
  have hUY : IsOpen UY := hU.preimage continuous_subtype_val
  have hVY (x : V) : x.1 ∈ Y := by
    have : x.1 ∈ A ∪ Y := by rw [hAY]; trivial
    exact this.resolve_left x.2
  let j : C(V, Y) := ⟨fun x => ⟨x.1, hVY x⟩, continuous_subtype_val.subtype_mk _⟩
  have hj : IsOpenEmbedding j := by
    refine ⟨?_, ?_⟩
    · exact IsEmbedding.codRestrict IsEmbedding.subtypeVal Y hVY
    · have : range j = Subtype.val ⁻¹' V := by
        ext y
        constructor
        · rintro ⟨x, rfl⟩
          exact x.2
        · intro hy
          exact ⟨⟨y.1, hy⟩, rfl⟩
      rw [this]
      exact hV.preimage continuous_subtype_val
  have hjU : range j ∪ UY = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases h : y.1 ∈ A
    · exact Or.inr (hAU h)
    · exact Or.inl ⟨⟨y.1, h⟩, rfl⟩
  have ex2 := Relative.excision ℤ (V := UY) j hUY hj hjU
  let ρ : C(Y, W) := Chains.inclusion Y
  have hρ : MapsTo ρ UY U := fun _ h => h
  have hZU : MapsTo (ContinuousMap.id Y) (Subtype.val ⁻¹' A : Set Y) UY := fun _ h => hAU h
  have hUAW : MapsTo (ContinuousMap.id W) A U := hAU
  have retract : ∃ r : C(UY, (Subtype.val ⁻¹' A : Set Y)),
      (r.comp (Relative.restrictMap (Subtype.val ⁻¹' A : Set Y) UY (ContinuousMap.id Y)
        hZU)).Homotopic (.id _) ∧
      ((Relative.restrictMap (Subtype.val ⁻¹' A : Set Y) UY (ContinuousMap.id Y) hZU).comp
        r).Homotopic (.id _) := by
    let j : C(UY, U) := ⟨fun y => ⟨y.1.1, y.2⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    have hY (t : unitInterval) (y : UY) : H (t, j y) ∈ Y := hHY t (j y) y.1.2
    have hc : Continuous fun p : unitInterval × UY => H (p.1, j p.2) :=
      H.continuous.comp (continuous_fst.prodMk (j.continuous.comp continuous_snd))
    let r : C(UY, (Subtype.val ⁻¹' A : Set Y)) :=
      ⟨fun y => ⟨⟨H (0, j y), hY 0 y⟩, h0 (j y)⟩,
        ((hc.comp (continuous_const.prodMk continuous_id)).subtype_mk _).subtype_mk _⟩
    refine ⟨r, ?_, ?_⟩
    · have : r.comp (Relative.restrictMap (Subtype.val ⁻¹' A : Set Y) UY (ContinuousMap.id Y)
          hZU) = .id _ :=
        ContinuousMap.ext fun z => Subtype.ext (Subtype.ext (hfix 0 _ z.2))
      rw [this]
    · refine ⟨⟨⟨fun p => ⟨⟨H (p.1, j p.2), hY p.1 p.2⟩, hHU _ _⟩,
        (hc.subtype_mk _).subtype_mk _⟩, fun y => rfl, fun y => ?_⟩⟩
      exact Subtype.ext (Subtype.ext (h1 (j y)))
  have retractW : ∃ r : C(U, A),
      (r.comp (Relative.restrictMap A U (ContinuousMap.id W) hUAW)).Homotopic (.id _) ∧
      ((Relative.restrictMap A U (ContinuousMap.id W) hUAW).comp r).Homotopic (.id _) := by
    let r : C(U, A) := ⟨fun x => ⟨H (0, x), h0 x⟩,
      (H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
    refine ⟨r, ?_, ?_⟩
    · have : r.comp (Relative.restrictMap A U (ContinuousMap.id W) hUAW) = .id _ :=
        ContinuousMap.ext fun a => Subtype.ext (hfix 0 _ a.2)
      rw [this]
    · exact ⟨⟨⟨fun p => ⟨H (p.1, p.2), hHU _ _⟩, H.continuous.subtype_mk _⟩, fun x => rfl,
        fun x => Subtype.ext (h1 x)⟩⟩
  obtain ⟨r, hr1, hr2⟩ := retract
  obtain ⟨s, hs1, hs2⟩ := retractW
  have q1 : (Relative.inducedMap ℤ (Subtype.val ⁻¹' A : Set Y) UY (ContinuousMap.id Y)
      hZU).QuasiIso := by
    refine Relative.quasiIso_of_pair ℤ _ _ _ hZU ?_ ?_
    · refine Homology.quasiIso_of_homotopy_inverse ℤ _ (ContinuousMap.id Y) ?_ ?_ <;> rfl
    · exact Homology.quasiIso_of_homotopy_inverse ℤ _ r hr1 hr2
  have q2 : (Relative.inducedMap ℤ A U (ContinuousMap.id W) hUAW).QuasiIso := by
    refine Relative.quasiIso_of_pair ℤ _ _ _ hUAW ?_ ?_
    · refine Homology.quasiIso_of_homotopy_inverse ℤ _ (ContinuousMap.id W) ?_ ?_ <;> rfl
    · exact Homology.quasiIso_of_homotopy_inverse ℤ _ s hs1 hs2
  intro n
  have hjUV : MapsTo j (Chains.inclusion V ⁻¹' U) UY := fun _ h => h
  have e1 : (Relative.inducedMap ℤ UY U ρ hρ).comp
      (Relative.inducedMap ℤ (Chains.inclusion V ⁻¹' U) UY j hjUV) =
        Relative.inducedMap ℤ (Chains.inclusion V ⁻¹' U) U (Chains.inclusion V) (fun _ h => h) :=
    (relativeMap_comp j ρ (Chains.inclusion V) rfl hjUV hρ (fun _ h => h)).symm
  have q3 : Bijective ((Relative.inducedMap ℤ UY U ρ hρ).homologyMap n) := by
    have h := congrArg (fun φ => φ.homologyMap n) e1
    simp only [ChainMap.homologyMap_comp] at h
    have h4 := ex1 n
    rw [← h] at h4
    exact (Bijective.of_comp_iff _ (ex2 n)).1 h4
  have e2 : (Relative.inducedMap ℤ UY U ρ hρ).comp
      (Relative.inducedMap ℤ (Subtype.val ⁻¹' A : Set Y) UY (ContinuousMap.id Y) hZU) =
        (Relative.inducedMap ℤ A U (ContinuousMap.id W) hUAW).comp
          (Relative.inducedMap ℤ (Subtype.val ⁻¹' A : Set Y) A ρ (fun _ h => h)) := by
    have h : MapsTo ρ (Subtype.val ⁻¹' A : Set Y) U := fun _ h => hAU h
    exact (relativeMap_comp (ContinuousMap.id Y) ρ ρ rfl hZU hρ h).symm.trans
      (relativeMap_comp ρ (ContinuousMap.id W) ρ rfl (fun _ h => h) hUAW h)
  have h := congrArg (fun φ => φ.homologyMap n) e2
  simp only [ChainMap.homologyMap_comp] at h
  have h5 : Bijective (((Relative.inducedMap ℤ A U (ContinuousMap.id W) hUAW).homologyMap n) ∘ₗ
      ((Relative.inducedMap ℤ (Subtype.val ⁻¹' A : Set Y) A ρ (fun _ h => h)).homologyMap n)) := by
    rw [← h]
    exact q3.comp (q1 n)
  exact (Bijective.of_comp_iff' (q2 n) _).1 h5

end Retract

section Ambient

variable {X : Type*} [TopologicalSpace X] {A Y : Set X}

theorem quasiIso_pairMap_of_retract (hA : IsClosed A) {O : Set X} (hO : IsOpen O) (hAO : A ⊆ O)
    (H : C(unitInterval × (O ∩ (A ∪ Y) : Set X), X)) (h1 : ∀ x, H (1, x) = x.1)
    (h0 : ∀ x, H (0, x) ∈ A) (hHO : ∀ t x, H (t, x) ∈ O ∩ (A ∪ Y))
    (hfix : ∀ t x, x.1 ∈ A → H (t, x) = x.1) (hHY : ∀ t x, x.1 ∈ Y → H (t, x) ∈ Y) :
    (pairMap (U := A ∩ Y) (V := Y) (U' := A) (V' := A ∪ Y) (ContinuousMap.id X)
      inter_subset_left subset_union_right).QuasiIso := by
  let W : Set X := A ∪ Y
  let AW : Set W := Subtype.val ⁻¹' A
  let YW : Set W := Subtype.val ⁻¹' Y
  let U : Set W := Subtype.val ⁻¹' O
  let j : C(U, (O ∩ (A ∪ Y) : Set X)) := ⟨fun x => ⟨x.1.1, x.2, x.1.2⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have hc : Continuous fun p : unitInterval × U => H (p.1, j p.2) :=
    H.continuous.comp (continuous_fst.prodMk (j.continuous.comp continuous_snd))
  let HW : C(unitInterval × U, W) := ⟨fun p => ⟨H (p.1, j p.2), (hHO _ _).2⟩, hc.subtype_mk _⟩
  have q := quasiIso_retract (A := AW) (Y := YW) (U := U) HW (hA.preimage continuous_subtype_val)
    (eq_univ_of_forall fun w => w.2) (hO.preimage continuous_subtype_val) (fun _ h => hAO h)
    (fun x => Subtype.ext (h1 (j x))) (fun x => h0 (j x)) (fun t x => (hHO t (j x)).1)
    (fun t x h => Subtype.ext (hfix t (j x) h)) (fun t x h => hHY t (j x) h)
  obtain ⟨e₁, q₁, he₁⟩ := quasiIso_subspacePair (U := A) (V := W)
  let toYW : C(Y, YW) :=
    ⟨fun y => ⟨⟨y.1, Or.inr y.2⟩, y.2⟩, (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  let eY : Y ≃ₜ YW :=
    { toFun := toYW
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := toYW.continuous
      continuous_invFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have hm : MapsTo toYW (Subtype.val ⁻¹' (A ∩ Y) : Set Y) (Subtype.val ⁻¹' AW) :=
    fun y hy => hy.1
  have q₂ : (Relative.inducedMap ℤ (Subtype.val ⁻¹' (A ∩ Y) : Set Y) (Subtype.val ⁻¹' AW) toYW
      hm).QuasiIso := by
    refine Relative.quasiIso_of_pair ℤ _ _ _ hm ?_ ?_
    · refine Homology.quasiIso_of_homotopy_inverse ℤ _ (eY.symm : C(YW, Y)) ?_ ?_ <;> rfl
    · let g : C((Subtype.val ⁻¹' AW : Set YW), (Subtype.val ⁻¹' (A ∩ Y) : Set Y)) :=
        ⟨fun y => ⟨⟨y.1.1.1, y.1.2⟩, y.2, y.1.2⟩,
          ((continuous_subtype_val.comp (continuous_subtype_val.comp
            continuous_subtype_val)).subtype_mk _).subtype_mk _⟩
      refine Homology.quasiIso_of_homotopy_inverse ℤ _ g ?_ ?_ <;> rfl
  obtain ⟨e₂, q₃, he₂⟩ := quasiIso_subspacePair (U := A ∩ Y) (V := Y)
  intro n
  have key : (pairMap (U := A ∩ Y) (V := Y) (U' := A) (V' := W) (ContinuousMap.id X)
      inter_subset_left subset_union_right).comp e₂ =
        e₁.comp ((Relative.inducedMap ℤ (Subtype.val ⁻¹' AW : Set YW) AW (Chains.inclusion YW)
          (fun _ h => h)).comp
            (Relative.inducedMap ℤ (Subtype.val ⁻¹' (A ∩ Y) : Set Y) (Subtype.val ⁻¹' AW) toYW
              hm)) := by
    apply ChainMap.ext
    funext m
    refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    change (pairMap (U := A ∩ Y) (V := Y) (U' := A) (V' := W) (ContinuousMap.id X)
      inter_subset_left subset_union_right).f m (e₂.f m (Submodule.Quotient.mk x)) =
        e₁.f m (Submodule.Quotient.mk (push ℤ (Chains.inclusion YW) m (push ℤ toYW m x)))
    refine (congrArg _ (he₂ m x)).trans (Eq.trans ?_ (he₁ m _).symm)
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    change push ℤ (ContinuousMap.id X) m (push ℤ (Chains.inclusion Y) m x) =
      push ℤ (Chains.inclusion W) m (push ℤ (Chains.inclusion YW) m (push ℤ toYW m x))
    rw [push_id]
    exact ((congrArg (push ℤ (Chains.inclusion W) m)
      (push_comp ℤ toYW (Chains.inclusion YW) m x)).trans
        (push_comp ℤ ((Chains.inclusion YW).comp toYW) (Chains.inclusion W) m x)).symm
  have h := congrArg (fun φ => φ.homologyMap n) key
  simp only [ChainMap.homologyMap_comp] at h
  have h2 : Bijective (((pairMap (U := A ∩ Y) (V := Y) (U' := A) (V' := W) (ContinuousMap.id X)
      inter_subset_left subset_union_right).homologyMap n) ∘ₗ e₂.homologyMap n) := by
    rw [h]
    exact (q₁ n).comp ((q n).comp (q₂ n))
  exact (Bijective.of_comp_iff _ (q₃ n)).1 h2

theorem projection_mem_cycles_of_pair {U V : Set X} {n : ℕ} (c : (supportedComplex ℤ V).complex.M n)
    (h : (Submodule.Quotient.mk c : (pairComplex U V).M n) ∈ (pairComplex U V).cycles n) :
    ∀ m (e : n = m + 1), boundary ℤ m (e ▸ c.1) ∈ supportedIn ℤ U m := by
  intro m e
  subst e
  exact (Submodule.Quotient.mk_eq_zero ((pairSub U V).chains m)).1 h

theorem mk_mem_cycles_pair {U V : Set X} {n : ℕ} (c : (supportedComplex ℤ V).complex.M n)
    (h : ∀ m (e : n = m + 1), boundary ℤ m (e ▸ c.1) ∈ supportedIn ℤ U m) :
    (Submodule.Quotient.mk c : (pairComplex U V).M n) ∈ (pairComplex U V).cycles n := by
  cases n with
  | zero => exact (pairComplex U V).mem_cycles_zero _
  | succ n => exact (Submodule.Quotient.mk_eq_zero ((pairSub U V).chains n)).2 (h n rfl)

theorem mk_mem_boundaries_pair {U V : Set X} {n : ℕ} (c : (supportedComplex ℤ V).complex.M n) :
    (Submodule.Quotient.mk c : (pairComplex U V).M n) ∈ (pairComplex U V).boundaries n ↔
      ∃ z ∈ supportedIn ℤ V (n + 1),
        (show Chains ℤ X n from c.1) - boundary ℤ n z ∈ supportedIn ℤ U n := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    refine ⟨z.1, z.2, ?_⟩
    have h := (Submodule.Quotient.eq ((pairSub U V).chains n)).1 hz
    have h' : boundary ℤ n z.1 - (show Chains ℤ X n from c.1) ∈ supportedIn ℤ U n := h
    rw [← neg_sub]
    exact Submodule.neg_mem _ h'
  · rintro ⟨z, hz, h⟩
    refine ⟨Submodule.Quotient.mk ⟨z, hz⟩, (Submodule.Quotient.eq ((pairSub U V).chains n)).2 ?_⟩
    change boundary ℤ n z - (show Chains ℤ X n from c.1) ∈ supportedIn ℤ U n
    rw [← neg_sub]
    exact Submodule.neg_mem _ h

theorem pairMap_id_mk {U V U' V' : Set X} (hU : MapsTo (ContinuousMap.id X) U U')
    (hV : MapsTo (ContinuousMap.id X) V V') (n : ℕ) (c : (supportedComplex ℤ V).complex.M n) :
    (pairMap (ContinuousMap.id X) hU hV).f n (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk ⟨c.1, supportedComplex_mono hV n c.2⟩ :=
  congrArg Submodule.Quotient.mk (Subtype.ext (push_id ℤ n c.1))

theorem quasiIso_pairMap_swap
    (h : (pairMap (U := Y ∩ A) (V := A) (U' := Y) (V' := Y ∪ A) (ContinuousMap.id X)
      inter_subset_left subset_union_right).QuasiIso) :
    (pairMap (U := A ∩ Y) (V := Y) (U' := A) (V' := A ∪ Y) (ContinuousMap.id X)
      inter_subset_left subset_union_right).QuasiIso := by
  have hinter (m : ℕ) (c : Chains ℤ X m) :
      c ∈ supportedIn ℤ (A ∩ Y) m ↔ c ∈ supportedIn ℤ A m ∧ c ∈ supportedIn ℤ Y m := by
    change c ∈ (supportedComplex ℤ (A ∩ Y)).chains m ↔ _
    rw [supportedComplex_inter]
    exact Iff.rfl
  have hbb (m : ℕ) (c : Chains ℤ X (m + 1 + 1)) :
      boundary ℤ m (boundary ℤ (m + 1) c) = 0 := (singularComplex ℤ X).d_sq m c
  have hAu (m : ℕ) : supportedIn ℤ A m ≤ supportedIn ℤ (A ∪ Y) m :=
    supportedComplex_mono subset_union_left m
  have hYu (m : ℕ) : supportedIn ℤ Y m ≤ supportedIn ℤ (A ∪ Y) m :=
    supportedComplex_mono subset_union_right m
  have hcomm : Y ∪ A = A ∪ Y := union_comm Y A
  have E (m : ℕ) (x : Chains ℤ X (m + 1)) (hx : x ∈ supportedIn ℤ (A ∪ Y) (m + 1))
      (a' y' : Chains ℤ X m) (ha' : a' ∈ supportedIn ℤ A m) (hy' : y' ∈ supportedIn ℤ Y m)
      (hb : boundary ℤ m x = a' + y') :
      ∃ z ∈ supportedIn ℤ (A ∪ Y) (m + 1 + 1), ∃ a ∈ supportedIn ℤ A (m + 1),
        ∃ y ∈ supportedIn ℤ Y (m + 1), x - boundary ℤ (m + 1) z = a + y := by
    have hxu : x ∈ supportedIn ℤ (Y ∪ A) (m + 1) := hcomm.symm ▸ hx
    have ha'cyc : ∀ j (e : m = j + 1), boundary ℤ j (e ▸ a') ∈ supportedIn ℤ (Y ∩ A) j := by
      intro j e
      subst e
      have h1 : boundary ℤ j a' = -boundary ℤ j y' := by
        have h2 := congrArg (boundary ℤ j) hb
        rw [hbb, map_add] at h2
        exact eq_neg_of_add_eq_zero_left h2.symm
      rw [inter_comm]
      refine (hinter j _).2 ⟨(supportedComplex ℤ A).d_mem ha', ?_⟩
      rw [h1]
      exact Submodule.neg_mem _ ((supportedComplex ℤ Y).d_mem hy')
    let α : (pairComplex (Y ∩ A) A).M m := Submodule.Quotient.mk ⟨a', ha'⟩
    have hα : α ∈ (pairComplex (Y ∩ A) A).cycles m := mk_mem_cycles_pair _ ha'cyc
    have hαb : α ∈ (pairComplex (Y ∩ A) A).boundaries m := by
      refine ((ChainMap.injective_iff _ m).1 (h m).1) α hα ?_
      refine Eq.mp (congrArg (fun w => w ∈ (pairComplex Y (Y ∪ A)).boundaries m)
        (pairMap_id_mk _ _ m _).symm) ?_
      refine (mk_mem_boundaries_pair _).2 ⟨x, hxu, ?_⟩
      change a' - boundary ℤ m x ∈ supportedIn ℤ Y m
      rw [hb, sub_add_cancel_left]
      exact Submodule.neg_mem _ hy'
    obtain ⟨a'', ha'', hc⟩ := (mk_mem_boundaries_pair _).1 hαb
    change a' - boundary ℤ m a'' ∈ supportedIn ℤ (Y ∩ A) m at hc
    rw [inter_comm, hinter] at hc
    have hx' : x - a'' ∈ supportedIn ℤ (Y ∪ A) (m + 1) :=
      Submodule.sub_mem _ hxu (hcomm.symm ▸ hAu _ ha'')
    have hbx' : boundary ℤ m (x - a'') ∈ supportedIn ℤ Y m := by
      rw [map_sub, hb, show a' + y' - boundary ℤ m a'' = (a' - boundary ℤ m a'') + y' by abel]
      exact Submodule.add_mem _ hc.2 hy'
    let ξ : (pairComplex Y (Y ∪ A)).M (m + 1) := Submodule.Quotient.mk ⟨x - a'', hx'⟩
    have hξ : ξ ∈ (pairComplex Y (Y ∪ A)).cycles (m + 1) := by
      refine mk_mem_cycles_pair _ fun j e => ?_
      obtain rfl : m = j := Nat.succ_injective e
      exact hbx'
    obtain ⟨q, hq, hdiff⟩ := (ChainMap.surjective_iff _ (m + 1)).1 (h (m + 1)).2 ξ hξ
    obtain ⟨a1, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    replace hdiff := Eq.mp (congrArg (fun w : (pairComplex Y (Y ∪ A)).M (m + 1) =>
      w - Submodule.Quotient.mk ⟨x - a'', hx'⟩ ∈ (pairComplex Y (Y ∪ A)).boundaries (m + 1))
      (pairMap_id_mk _ _ (m + 1) a1)) hdiff
    obtain ⟨z, hz, hzY⟩ := (mk_mem_boundaries_pair
      (⟨a1.1, supportedComplex_mono subset_union_right _ a1.2⟩ - ⟨x - a'', hx'⟩)).1 hdiff
    change (show Chains ℤ X (m + 1) from a1.1) - (x - a'') - boundary ℤ (m + 1) z ∈
      supportedIn ℤ Y (m + 1) at hzY
    refine ⟨-z, Submodule.neg_mem _ (hcomm ▸ hz), a'' + (show Chains ℤ X (m + 1) from a1.1),
      Submodule.add_mem _ ha'' a1.2,
      -((show Chains ℤ X (m + 1) from a1.1) - (x - a'') - boundary ℤ (m + 1) z),
      Submodule.neg_mem _ hzY, ?_⟩
    rw [map_neg]
    abel
  have E0 (x : Chains ℤ X 0) (hx : x ∈ supportedIn ℤ (A ∪ Y) 0) :
      ∃ a ∈ supportedIn ℤ A 0, ∃ y ∈ supportedIn ℤ Y 0, x = a + y := by
    have h1 : supportedIn ℤ (A ∪ Y) 0 ≤ supportedIn ℤ A 0 ⊔ supportedIn ℤ Y 0 := by
      refine supported_le fun q hq => ?_
      let pt : Simplex 0 := vertex 0
      have hsub (t : Simplex 0) : t = pt := by
        refine Subtype.ext (funext fun i => ?_)
        obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
        have h1 := t.2.2
        have h2 := pt.2.2
        rw [Fin.sum_univ_one] at h1 h2
        exact h1.trans h2.symm
      rcases hq pt with h2 | h2
      · exact Submodule.mem_sup_left (generator_mem_supported fun t => hsub t ▸ h2)
      · exact Submodule.mem_sup_right (generator_mem_supported fun t => hsub t ▸ h2)
    obtain ⟨a, ha, y, hy, h2⟩ := Submodule.mem_sup.1 (h1 hx)
    exact ⟨a, ha, y, hy, h2.symm⟩
  intro n
  constructor
  · refine (ChainMap.injective_iff _ n).2 fun q hq hb => ?_
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    replace hb := Eq.mp (congrArg (fun w => w ∈ (pairComplex A (A ∪ Y)).boundaries n)
      (pairMap_id_mk _ _ n y)) hb
    obtain ⟨w, hw, hwA⟩ := (mk_mem_boundaries_pair _).1 hb
    change (show Chains ℤ X n from y.1) - boundary ℤ n w ∈ supportedIn ℤ A n at hwA
    have hbw : boundary ℤ n w = -((show Chains ℤ X n from y.1) - boundary ℤ n w) +
        (show Chains ℤ X n from y.1) := by abel
    obtain ⟨z, -, a', ha', y', hy', h2⟩ := E n w hw _ _ (Submodule.neg_mem _ hwA) y.2 hbw
    have h3 : boundary ℤ n w = boundary ℤ n a' + boundary ℤ n y' := by
      have h4 := congrArg (boundary ℤ n) h2
      rw [map_sub, hbb, sub_zero, map_add] at h4
      exact h4
    refine (mk_mem_boundaries_pair y).2 ⟨y', hy', (hinter n _).2 ⟨?_, ?_⟩⟩
    · have h5 : (show Chains ℤ X n from y.1) - boundary ℤ n y' =
          ((show Chains ℤ X n from y.1) - boundary ℤ n w) + boundary ℤ n a' := by
        rw [h3]
        abel
      rw [h5]
      exact Submodule.add_mem _ hwA ((supportedComplex ℤ A).d_mem ha')
    · exact Submodule.sub_mem _ y.2 ((supportedComplex ℤ Y).d_mem hy')
  · refine (ChainMap.surjective_iff _ n).2 fun τ hτ => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ τ
    obtain ⟨z, hz, a, ha, y, hy, h2⟩ : ∃ z ∈ supportedIn ℤ (A ∪ Y) (n + 1),
        ∃ a ∈ supportedIn ℤ A n, ∃ y ∈ supportedIn ℤ Y n,
          (show Chains ℤ X n from x.1) - boundary ℤ n z = a + y := by
      cases n with
      | zero =>
        obtain ⟨a, ha, y, hy, h2⟩ := E0 x.1 x.2
        exact ⟨0, Submodule.zero_mem _, a, ha, y, hy, by rw [map_zero, sub_zero, h2]⟩
      | succ n =>
        refine E n x.1 x.2 (boundary ℤ n x.1) 0 ?_ (Submodule.zero_mem _) (add_zero _).symm
        exact projection_mem_cycles_of_pair x hτ n rfl
    have hycyc : ∀ j (e : n = j + 1), boundary ℤ j (e ▸ y) ∈ supportedIn ℤ (A ∩ Y) j := by
      intro j e
      subst e
      refine (hinter j _).2 ⟨?_, (supportedComplex ℤ Y).d_mem hy⟩
      have h3 := projection_mem_cycles_of_pair x hτ j rfl
      have h4 : boundary ℤ j y = boundary ℤ j x.1 - boundary ℤ j a := by
        have h5 := congrArg (boundary ℤ j) h2
        rw [map_sub, hbb, sub_zero, map_add] at h5
        rw [h5]
        abel
      rw [h4]
      exact Submodule.sub_mem _ h3 ((supportedComplex ℤ A).d_mem ha)
    refine ⟨Submodule.Quotient.mk ⟨y, hy⟩, mk_mem_cycles_pair _ hycyc, ?_⟩
    refine Eq.mp (congrArg (fun w : (pairComplex A (A ∪ Y)).M n =>
      w - (show (pairComplex A (A ∪ Y)).M n from Submodule.Quotient.mk x) ∈
        (pairComplex A (A ∪ Y)).boundaries n)
      (pairMap_id_mk _ _ n ⟨y, hy⟩).symm) ?_
    refine (mk_mem_boundaries_pair (⟨y, supportedComplex_mono subset_union_right _ hy⟩ - x)).2
      ⟨-z, Submodule.neg_mem _ hz, ?_⟩
    change y - (show Chains ℤ X n from x.1) - boundary ℤ n (-z) ∈ supportedIn ℤ A n
    have h6 : y - (show Chains ℤ X n from x.1) - boundary ℤ n (-z) = -a := by
      rw [map_neg, sub_neg_eq_add]
      have h7 : (show Chains ℤ X n from x.1) = a + y + boundary ℤ n z := by
        rw [← h2]
        abel
      rw [h7]
      abel
    rw [h6]
    exact Submodule.neg_mem _ ha

end Ambient

end Novikov.Fibering.ClosedExcision
