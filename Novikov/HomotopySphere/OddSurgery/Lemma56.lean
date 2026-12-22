module

public import Novikov.HomotopySphere.OddSurgery.Modification
public import Novikov.HomotopySphere.OddSurgery.SphereHomology
public import Novikov.HomotopySphere.OddSurgery.Comparison

@[expose] public section

noncomputable section

open Set Function Metric Topology unitInterval AddSubgroup
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.OddSurgery

open SmoothCobordism (CompactManifold SurgeryTube Surgery HandleSphere openUnitBall)

universe u v

section Exact

variable {X : Type u} {N : Type v} [TopologicalSpace X] [TopologicalSpace N] {S : Type}
  [TopologicalSpace S]

theorem nonempty_quotient_equiv_of_excision (f : C(N, X)) {U : Set X} (hU : IsOpen U)
    (hf : IsOpenEmbedding f) (hc : range f ∪ U = univ) (c : C(S, N)) (s : C(S, f ⁻¹' U))
    (hcs : c.Homotopic ((Chains.inclusion (f ⁻¹' U)).comp s)) (m : ℕ)
    (hsurj : Surjective (homologyHom c (m + 1)))
    (hinj : Injective (homologyHom (Chains.inclusion (f ⁻¹' U)) m)) :
    Nonempty ((Homology ℤ X (m + 1) ⧸
        (homologyHom (f.comp c) (m + 1)).toAddMonoidHom.range) ≃+
      (Homology ℤ U (m + 1) ⧸
        (homologyHom (f.restrictPreimage U) (m + 1)).toAddMonoidHom.range)) := by
  let P : Set N := f ⁻¹' U
  let g : C(P, U) := f.restrictPreimage U
  let i := homologyHom (Chains.inclusion U) (m + 1)
  have hcomm : (Chains.inclusion U).comp g = f.comp (Chains.inclusion P) := rfl
  have hig (z : Homology ℤ P (m + 1)) :
      i (homologyHom g (m + 1) z) = homologyHom f (m + 1)
        (homologyHom (Chains.inclusion P) (m + 1) z) := by
    rw [homologyHom_comp_apply, homologyHom_comp_apply, hcomm]
  have hfc (w : Homology ℤ S (m + 1)) :
      homologyHom (f.comp c) (m + 1) w =
        homologyHom f (m + 1) (homologyHom c (m + 1) w) :=
    (homologyHom_comp_apply f c (m + 1) w).symm
  have hcw (w : Homology ℤ S (m + 1)) : homologyHom c (m + 1) w =
      homologyHom (Chains.inclusion P) (m + 1) (homologyHom s (m + 1) w) := by
    rw [homologyHom_comp_apply, homologyHom_congr hcs]
  have : Subsingleton ((pairComplex (f ⁻¹' U)).Homology (m + 1)) := by
    refine subsingleton_pair P (m + 1) (fun a => ?_) fun j hj => ?_
    · obtain ⟨w, rfl⟩ := hsurj a
      exact ⟨_, (hcw w).symm⟩
    · obtain rfl : j = m := by omega
      exact hinj
  have := subsingleton_pair_of_excision f hU hf hc (m + 1)
  have hi : Surjective i := surjective_of_subsingleton_pair U (m + 1)
  have hker : (homologyHom (f.comp c) (m + 1)).toAddMonoidHom.range.comap i.toAddMonoidHom =
      (homologyHom g (m + 1)).toAddMonoidHom.range := by
    ext x
    constructor
    · rintro ⟨w, hw⟩
      change homologyHom (f.comp c) (m + 1) w = i x at hw
      let y := x - homologyHom g (m + 1) (homologyHom s (m + 1) w)
      have hy : i y = 0 := by
        change i (x - _) = 0
        rw [map_sub, hig, ← hcw, ← hfc, hw, sub_self]
      let sU := (supportedComplex ℤ U).shortExact
      let sP := (supportedComplex ℤ P).shortExact
      have h0 : (supportedComplex ℤ U).inclusion.homologyMap (m + 1)
          ((subspaceMap ℤ U).homologyMap (m + 1) y) = 0 :=
        (subspace_comp_inclusion U (m + 1) y).trans hy
      obtain ⟨z, hz⟩ := (sU.exact_left (m + 1) _).1 h0
      obtain ⟨z', rfl⟩ := (Relative.excision ℤ f hU hf hc (m + 1 + 1)).2 z
      obtain ⟨a, ha⟩ := subspace_surjective P (m + 1) (sP.connecting (m + 1) z')
      have h1 := excisionMap_connecting f U (m + 1) z' a ha
      have h2 : y = homologyHom g (m + 1) a :=
        (quasiIso_subspaceMap ℤ U (m + 1)).1 (hz.symm.trans h1)
      refine ⟨homologyHom s (m + 1) w + a, ?_⟩
      change homologyHom g (m + 1) (homologyHom s (m + 1) w + a) = x
      rw [map_add, ← h2]
      exact add_sub_cancel _ x
    · rintro ⟨z, rfl⟩
      change i (homologyHom g (m + 1) z) ∈ (homologyHom (f.comp c) (m + 1)).toAddMonoidHom.range
      obtain ⟨w, hw⟩ := hsurj (homologyHom (Chains.inclusion P) (m + 1) z)
      refine ⟨w, ?_⟩
      change homologyHom (f.comp c) (m + 1) w = _
      rw [hfc, hw, hig]
  let φ := (QuotientAddGroup.mk' (homologyHom (f.comp c) (m + 1)).toAddMonoidHom.range).comp
    i.toAddMonoidHom
  have hφ : Surjective φ := (QuotientAddGroup.mk'_surjective _).comp hi
  have hφker : φ.ker = (homologyHom g (m + 1)).toAddMonoidHom.range := by
    rw [← hker]
    ext x
    exact QuotientAddGroup.eq_zero_iff _
  exact ⟨((QuotientAddGroup.quotientAddEquivOfEq hφker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ)).symm⟩

end Exact

variable {k : ℕ}

def unit (k : ℕ) : Ambient (k + 1) := (pole k : Ambient (k + 1))

lemma unit_ne_zero (k : ℕ) : unit k ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [unit, norm_sphere]; exact one_ne_zero)

lemma range_addMonoidHom_eq_of_equiv {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] (e : A ≃+ B) (a : C →+ A) (b : C →+ B) (h : ∀ x, e (a x) = b x) :
    a.range.map e.toAddMonoidHom = b.range := by
  rw [AddMonoidHom.map_range]
  exact congrArg AddMonoidHom.range (AddMonoidHom.ext h)

theorem nonempty_quotient_equiv_surgery (hk : 1 ≤ k)
    {V W : CompactManifold.{u} (manifoldModel (2 * k + 1))} {T : SurgeryTube V (k + 1) k}
    (s : Surgery T W) :
    Nonempty ((Homology ℤ V k ⧸ (homologyHom (coreMap T) k).toAddMonoidHom.range) ≃+
      (Homology ℤ W k ⧸ (homologyHom (beltMap s) k).toAddMonoidHom.range)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  let S := HandleSphere (m + 1 + 1)
  let E := Ambient (m + 1 + 1)
  have hTo := T.isSmoothOpenEmbedding.isOpenEmbedding
  have hso := s.old_isSmoothOpenEmbedding.isOpenEmbedding
  have hsn := s.new_isSmoothOpenEmbedding.isOpenEmbedding
  let f : C(S × E, V) := ⟨T.toFun, hTo.continuous⟩
  let U : Set V := T.complement
  have hU : IsOpen U := T.complement.isOpen
  have hcover : range f ∪ U = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ T.core
    · obtain ⟨a, rfl⟩ := hx
      exact Or.inl ⟨(a, 0), rfl⟩
    · exact Or.inr hx
  let P : Set (S × E) := f ⁻¹' U
  have hP (z : S × E) : z ∈ P ↔ z.2 ≠ 0 := by
    change f z ∉ T.core ↔ _
    refine not_congr ⟨fun ⟨a, ha⟩ => ?_, fun h => ⟨z.1, ?_⟩⟩
    · exact (congrArg Prod.snd (hTo.injective ha)).symm
    · exact congrArg T.toFun (Prod.ext rfl h.symm)
  let c : C(S, S × E) := (ContinuousMap.id S).prodMk (ContinuousMap.const S 0)
  let sec : C(S, P) :=
    ⟨fun a => ⟨(a, unit (m + 1)), (hP _).2 (unit_ne_zero _)⟩,
      (continuous_id.prodMk continuous_const).subtype_mk _⟩
  have hcs : c.Homotopic ((Chains.inclusion P).comp sec) := by
    refine ⟨{ toFun := fun z => (z.2, (z.1 : ℝ) • unit (m + 1))
              continuous_toFun := by fun_prop
              map_zero_left := fun a => ?_
              map_one_left := fun a => ?_ }⟩
    · exact Prod.ext rfl (zero_smul ℝ _)
    · exact Prod.ext rfl (one_smul ℝ _)
  have hsurj : Surjective (homologyHom c (m + 1)) := by
    refine surjective_of_section c (prodFst S E) ⟨?_⟩ _
    exact
      { toFun := fun z => (z.2.1, (z.1 : ℝ) • z.2.2)
        continuous_toFun := by fun_prop
        map_zero_left := fun a => Prod.ext rfl (zero_smul ℝ _)
        map_one_left := fun a => Prod.ext rfl (one_smul ℝ _) }
  let D : Set E := {0}ᶜ
  let θ : C(S × D, P) :=
    ⟨fun z => ⟨(z.1, z.2.1), (hP _).2 z.2.2⟩,
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  let θ' : C(P, S × D) :=
    ⟨fun z => (z.1.1, ⟨z.1.2, (hP _).1 z.2⟩),
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)⟩
  have hθ : θ.comp θ' = ContinuousMap.id P := rfl
  have hinj : Injective (homologyHom (Chains.inclusion P) m) := by
    have h1 : Injective (homologyHom (prodFst S D) m) :=
      injective_fst_radial (isRadial_punctured _) (sliceInjective (m + 1)) (by omega)
    have h2 : Surjective (homologyHom θ m) :=
      surjective_of_section θ θ' (hθ ▸ ContinuousMap.Homotopic.refl _) m
    intro a b hab
    obtain ⟨a, rfl⟩ := h2 a
    obtain ⟨b, rfl⟩ := h2 b
    have h3 := congrArg (homologyHom (prodFst S E) m) hab
    simp only [homologyHom_comp_apply] at h3
    rw [h1 (show homologyHom (prodFst S D) m a = homologyHom (prodFst S D) m b from h3)]
  obtain ⟨e₁⟩ := nonempty_quotient_equiv_of_excision f hU hTo hcover c sec hcs m hsurj hinj
  let B := openUnitBall (m + 1 + 1)
  let f' : C(B × S, W) := ⟨s.new, hsn.continuous⟩
  let U' : Set W := range s.old
  have hU' : IsOpen U' := hso.isOpen_range
  have hcover' : range f' ∪ U' = univ := by
    rw [union_comm]
    exact s.covers
  let P' : Set (B × S) := f' ⁻¹' U'
  have hP' (z : B × S) : z ∈ P' ↔ (z.1 : E) ≠ 0 := by
    change (∃ a, s.old a = s.new (z.1, z.2)) ↔ _
    constructor
    · rintro ⟨a, ha⟩
      exact ((s.old_eq_new a z.1 z.2).1 ha).1
    · intro hz
      have hn : ‖(z.1 : E)‖ ≠ 0 := norm_ne_zero_iff.2 hz
      let dir : S := ⟨‖(z.1 : E)‖⁻¹ • (z.1 : E), by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]⟩
      have hy : ‖(z.1 : E)‖ • (z.2 : E) ≠ 0 :=
        smul_ne_zero hn (norm_ne_zero_iff.1 (by rw [norm_sphere]; exact one_ne_zero))
      have ha : f (dir, ‖(z.1 : E)‖ • (z.2 : E)) ∈ U := (hP (dir, _)).2 hy
      exact ⟨⟨_, ha⟩, (s.old_eq_new _ z.1 z.2).2 ⟨hz, dir, (smul_inv_smul₀ hn _).symm, rfl⟩⟩
  let zeroB : B := ⟨0, mem_ball_self one_pos⟩
  have hhalf : (1 / 2 : ℝ) • unit (m + 1) ∈ ball (0 : E) 1 := by
    rw [mem_ball_zero_iff, norm_smul, unit, norm_sphere]
    norm_num
  have hsmul (t : I) {x : E} (hx : x ∈ ball (0 : E) 1) : (t : ℝ) • x ∈ ball (0 : E) 1 := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans_lt (mem_ball_zero_iff.1 hx)
  let c' : C(S, B × S) := (ContinuousMap.const S zeroB).prodMk (ContinuousMap.id S)
  let sec' : C(S, P') :=
    ⟨fun y => ⟨(⟨_, hhalf⟩, y), (hP' _).2 (smul_ne_zero (by norm_num) (unit_ne_zero _))⟩,
      (continuous_const.prodMk continuous_id).subtype_mk _⟩
  have hcs' : c'.Homotopic ((Chains.inclusion P').comp sec') := by
    refine ⟨{ toFun := fun z => (⟨_, hsmul z.1 hhalf⟩, z.2)
              continuous_toFun := by
                refine (Continuous.subtype_mk ?_ _).prodMk continuous_snd
                fun_prop
              map_zero_left := fun a => ?_
              map_one_left := fun a => ?_ }⟩
    · exact Prod.ext (Subtype.ext (zero_smul ℝ _)) rfl
    · exact Prod.ext (Subtype.ext (one_smul ℝ _)) rfl
  let snd' : C(B × S, S) := ⟨Prod.snd, continuous_snd⟩
  have hsurj' : Surjective (homologyHom c' (m + 1)) := by
    refine surjective_of_section c' snd' ⟨?_⟩ _
    exact
      { toFun := fun z => (⟨_, hsmul z.1 z.2.1.2⟩, z.2.2)
        continuous_toFun := by
          refine (Continuous.subtype_mk ?_ _).prodMk (continuous_snd.comp continuous_snd)
          fun_prop
        map_zero_left := fun a => Prod.ext (Subtype.ext (zero_smul ℝ _)) rfl
        map_one_left := fun a => Prod.ext (Subtype.ext (one_smul ℝ _)) rfl }
  let D' : Set E := ball 0 1 \ {0}
  let κ : C(S × D', P') :=
    ⟨fun z => ⟨(⟨z.2.1, z.2.2.1⟩, z.1), (hP' _).2 z.2.2.2⟩, by
      refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _)
        continuous_fst) _
      exact continuous_subtype_val.comp continuous_snd⟩
  let κ' : C(P', S × D') :=
    ⟨fun z => (z.1.2, ⟨z.1.1.1, z.1.1.2, (hP' _).1 z.2⟩), by
      refine (continuous_snd.comp continuous_subtype_val).prodMk (Continuous.subtype_mk ?_ _)
      exact continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)⟩
  have hκ : κ.comp κ' = ContinuousMap.id P' := rfl
  have hinj' : Injective (homologyHom (Chains.inclusion P') m) := by
    have h1 : Injective (homologyHom (prodFst S D') m) :=
      injective_fst_radial (isRadial_puncturedBall _) (sliceInjective (m + 1)) (by omega)
    have h2 : Surjective (homologyHom κ m) :=
      surjective_of_section κ κ' (hκ ▸ ContinuousMap.Homotopic.refl _) m
    intro a b hab
    obtain ⟨a, rfl⟩ := h2 a
    obtain ⟨b, rfl⟩ := h2 b
    have h3 := congrArg (homologyHom snd' m) hab
    simp only [homologyHom_comp_apply] at h3
    rw [h1 (show homologyHom (prodFst S D') m a = homologyHom (prodFst S D') m b from h3)]
  obtain ⟨e₂⟩ := nonempty_quotient_equiv_of_excision f' hU' hsn hcover' c' sec' hcs' m hsurj' hinj'
  let old : U ≃ₜ U' := hso.isEmbedding.toHomeomorph
  let g : C(P, U) := f.restrictPreimage U
  let g' : C(P', U') := f'.restrictPreimage U'
  let og : C(P, U') := (old : C(U, U')).comp g
  let h : C(P', P) :=
    ⟨fun z => ⟨(⟨‖(z.1.1 : E)‖⁻¹ • (z.1.1 : E), by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 ((hP' _).1 z.2))]⟩,
        ‖(z.1.1 : E)‖ • (z.1.2 : E)),
      (hP _).2 (smul_ne_zero (norm_ne_zero_iff.2 ((hP' _).1 z.2))
        (norm_ne_zero_iff.1 (by rw [norm_sphere]; exact one_ne_zero)))⟩, by
      have h1 : Continuous fun z : P' => (z.1.1 : E) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
      refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_) _
      · exact (h1.norm.inv₀ fun z => norm_ne_zero_iff.2 ((hP' _).1 z.2)).smul h1
      · exact h1.norm.smul (continuous_subtype_val.comp
          (continuous_snd.comp continuous_subtype_val))⟩
  have hgh : og.comp h = g' := by
    ext1 z
    apply Subtype.ext
    have hz : (z.1.1 : E) ≠ 0 := (hP' _).1 z.2
    exact (s.old_eq_new (g (h z)) z.1.1 z.1.2).2
      ⟨hz, (h z).1.1, (smul_inv_smul₀ (norm_ne_zero_iff.2 hz) _).symm, rfl⟩
  have hhalf' (dir : S) : (1 / 2 : ℝ) • (dir : E) ∈ ball (0 : E) 1 ∧ (1 / 2 : ℝ) • (dir : E) ≠ 0 :=
    ⟨((isRadial_puncturedBall _).half dir).1, ((isRadial_puncturedBall _).half dir).2⟩
  have hv (z : P) : ‖(z.1.2 : E)‖⁻¹ • z.1.2 ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 ((hP _).1 z.2))]
  have h2 : Continuous fun z : P => (z.1.2 : E) := continuous_snd.comp continuous_subtype_val
  have h3 : Continuous fun z : P => ‖(z.1.2 : E)‖⁻¹ :=
    h2.norm.inv₀ fun z => norm_ne_zero_iff.2 ((hP _).1 z.2)
  let h' : C(P, P') :=
    ⟨fun z => ⟨(⟨_, (hhalf' z.1.1).1⟩, ⟨_, hv z⟩), (hP' _).2 (hhalf' z.1.1).2⟩, by
      refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _)
        (Continuous.subtype_mk (h3.smul h2) _)) _
      exact (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).const_smul
        (1 / 2 : ℝ)⟩
  have hhh : (h.comp h').Homotopic (ContinuousMap.id P) := by
    have key (z : P) : (h (h' z)).1 = (z.1.1, (1 / 2 : ℝ) • ‖(z.1.2 : E)‖⁻¹ • z.1.2) := by
      have hn : ‖(1 / 2 : ℝ) • (z.1.1 : E)‖ = 1 / 2 := by
        rw [norm_smul, norm_sphere]
        norm_num
      refine Prod.ext (Subtype.ext ?_) ?_
      · change ‖(1 / 2 : ℝ) • (z.1.1 : E)‖⁻¹ • (1 / 2 : ℝ) • (z.1.1 : E) = z.1.1
        rw [hn, smul_smul]
        norm_num
      · change ‖(1 / 2 : ℝ) • (z.1.1 : E)‖ • ‖(z.1.2 : E)‖⁻¹ • z.1.2 = _
        rw [hn]
    have hne (t : I) (z : P) : (1 - (t : ℝ)) • ((1 / 2 : ℝ) • ‖(z.1.2 : E)‖⁻¹ • z.1.2) +
        (t : ℝ) • z.1.2 ≠ 0 := by
      obtain ⟨r, hr, -, e⟩ := segment_smul ((hP _).1 z.2) t
      rw [e]
      exact smul_ne_zero hr.ne' ((hP _).1 z.2)
    refine ⟨{ toFun := fun w => ⟨(w.2.1.1, _), (hP _).2 (hne w.1 w.2)⟩
              continuous_toFun := by
                have a1 : Continuous fun w : I × P => w.2.1.1 :=
                  continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
                have a2 : Continuous fun w : I × P => (w.2.1.2 : E) := h2.comp continuous_snd
                have a3 : Continuous fun w : I × P => ‖(w.2.1.2 : E)‖⁻¹ := h3.comp continuous_snd
                have a4 : Continuous fun w : I × P => (w.1 : ℝ) :=
                  continuous_subtype_val.comp continuous_fst
                exact Continuous.subtype_mk (a1.prodMk
                  (((continuous_const.sub a4).smul ((a3.smul a2).const_smul (1 / 2 : ℝ))).add
                    (a4.smul a2))) _
              map_zero_left := fun z => ?_
              map_one_left := fun z => ?_ }⟩
    · apply Subtype.ext
      refine Eq.trans ?_ (key z).symm
      refine Prod.ext rfl ?_
      change (1 - ((0 : I) : ℝ)) • _ + ((0 : I) : ℝ) • _ = _
      rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
    · apply Subtype.ext
      refine Prod.ext rfl ?_
      change (1 - ((1 : I) : ℝ)) • _ + ((1 : I) : ℝ) • _ = z.1.2
      rw [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
  have hrange : (homologyHom og (m + 1)).toAddMonoidHom.range =
      (homologyHom g' (m + 1)).toAddMonoidHom.range := by
    apply le_antisymm
    · rintro _ ⟨a, rfl⟩
      refine ⟨homologyHom h' (m + 1) a, ?_⟩
      change homologyHom g' (m + 1) (homologyHom h' (m + 1) a) = homologyHom og (m + 1) a
      rw [← hgh, ← homologyHom_comp_apply, homologyHom_comp_apply h,
        homologyHom_congr hhh, homologyHom_id_apply]
    · rintro _ ⟨a, rfl⟩
      refine ⟨homologyHom h (m + 1) a, ?_⟩
      change homologyHom og (m + 1) (homologyHom h (m + 1) a) = homologyHom g' (m + 1) a
      rw [homologyHom_comp_apply, hgh]
  let oldEquiv : Homology ℤ U (m + 1) ≃+ Homology ℤ U' (m + 1) :=
    AddEquiv.ofBijective (homologyHom (old : C(U, U')) (m + 1)).toAddMonoidHom
      ⟨injective_of_retraction _ (old.symm : C(U', U))
        (by rw [old.symm_comp_toContinuousMap]) _,
       surjective_of_section _ (old.symm : C(U', U))
        (by rw [old.toContinuousMap_comp_symm]) _⟩
  have e₃ : (homologyHom g (m + 1)).toAddMonoidHom.range.map oldEquiv.toAddMonoidHom =
      (homologyHom g' (m + 1)).toAddMonoidHom.range :=
    (range_addMonoidHom_eq_of_equiv oldEquiv _ (homologyHom og (m + 1)).toAddMonoidHom
      fun x => homologyHom_comp_apply (old : C(U, U')) g (m + 1) x).trans hrange
  exact ⟨e₁.trans ((QuotientAddGroup.congr _ _ oldEquiv e₃).trans e₂.symm)⟩

lemma range_integralHomologyMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) :
    (integralHomologyMap (TopCat.ofHom f) n).toAddMonoidHom.range.map
        (homologyEquiv Y n).toAddEquiv.toAddMonoidHom =
      (homologyHom f n).toAddMonoidHom.range := by
  rw [AddMonoidHom.map_range]
  ext b
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨homologyEquiv X n a, (homologyEquiv_natural f n a).symm⟩
  · rintro ⟨a, rfl⟩
    refine ⟨(homologyEquiv X n).symm a, ?_⟩
    change homologyEquiv Y n (integralHomologyMap (TopCat.ofHom f) n _) = homologyHom f n a
    rw [homologyEquiv_natural, LinearEquiv.apply_symm_apply]
    rfl

def uliftDownMap (Y : Type) [TopologicalSpace Y] : C(ULift.{u} Y, Y) :=
  ⟨ULift.down, continuous_uliftDown⟩

lemma surjective_homology_uliftDown (Y : Type) [TopologicalSpace Y] (n : ℕ) :
    Surjective (homologyHom (uliftDownMap.{u} Y) n) :=
  surjective_of_section _ ⟨ULift.up, continuous_uliftUp⟩ (ContinuousMap.Homotopic.refl _) n

lemma injective_homology_uliftDown (Y : Type) [TopologicalSpace Y] (n : ℕ) :
    Injective (homologyHom (uliftDownMap.{u} Y) n) :=
  injective_of_retraction _ ⟨ULift.up, continuous_uliftUp⟩ (ContinuousMap.Homotopic.refl _) n

lemma sphereClasses_map {X : Type u} [TopologicalSpace X] (f : C(HandleSphere (k + 1), X)) :
    (sphereClasses k f).map (homologyEquiv X k).toAddEquiv.toAddMonoidHom =
      (homologyHom f k).toAddMonoidHom.range := by
  refine (range_integralHomologyMap (f.comp (uliftDownMap.{u} _)) k).trans ?_
  ext b
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨_, homologyHom_comp_apply f (uliftDownMap.{u} _) k a⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨a, rfl⟩ := surjective_homology_uliftDown.{u} _ k a
    exact ⟨a, (homologyHom_comp_apply f (uliftDownMap.{u} _) k a).symm⟩

theorem nonempty_quotient_coreClasses_equiv (hk : 1 ≤ k)
    {V W : CompactManifold.{u} (manifoldModel (2 * k + 1))} {T : SurgeryTube V (k + 1) k}
    (s : Surgery T W) :
    Nonempty (integralHomology (TopCat.of V) k ⧸ coreClasses T ≃+
      integralHomology (TopCat.of W) k ⧸ beltClasses s) := by
  obtain ⟨e⟩ := nonempty_quotient_equiv_surgery hk s
  exact ⟨(QuotientAddGroup.congr _ _ (homologyEquiv V k).toAddEquiv
      (sphereClasses_map (coreMap T))).trans (e.trans
    (QuotientAddGroup.congr _ _ (homologyEquiv W k).toAddEquiv
      (sphereClasses_map (beltMap s))).symm)⟩

theorem exists_sphereClasses_eq_zmultiples (hk : 1 ≤ k) {X : Type u} [TopologicalSpace X]
    (f : C(HandleSphere (k + 1), X)) : ∃ y, sphereClasses k f = zmultiples y := by
  have h₁ := isAddCyclic_homology_sphere k hk
  have h₂ : IsAddCyclic (integralHomology (TopCat.of (ULift.{u} (HandleSphere (k + 1)))) k) := by
    let φ : integralHomology (TopCat.of (ULift.{u} (HandleSphere (k + 1)))) k →+
        Homology ℤ (HandleSphere (k + 1)) k :=
      (homologyHom (uliftDownMap.{u} _) k).toAddMonoidHom.comp
        (homologyEquiv (ULift.{u} (HandleSphere (k + 1))) k).toAddEquiv.toAddMonoidHom
    exact isAddCyclic_of_injective φ
      ((injective_homology_uliftDown.{u} _ k).comp (homologyEquiv _ k).injective)
  obtain ⟨g, hg⟩ := h₂.exists_generator
  let F : integralHomology (TopCat.of (ULift.{u} (HandleSphere (k + 1)))) k →+
      integralHomology (TopCat.of X) k :=
    (integralHomologyMap (TopCat.ofHom (f.comp (uliftDownMap.{u} _))) k).toAddMonoidHom
  refine ⟨F g, ?_⟩
  change F.range = zmultiples (F g)
  rw [← AddMonoidHom.map_zmultiples, AddMonoidHom.range_eq_map]
  exact congrArg (AddSubgroup.map F) (eq_top_iff.2 fun x _ => hg x).symm

end Novikov.HomotopySphere.OddSurgery
