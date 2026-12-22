module

public import Novikov.SmoothCobordism.HandleHomology.Local
public import Novikov.SmoothCobordism.HandleHomology.Disjoint
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.SmoothCobordism.HandleHomology

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField

universe u

theorem relative_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {U : Set X} {V : Set Y} {W : Set Z} (f : C(X, Y)) (g : C(Y, Z))
    (hf : MapsTo f U V) (hg : MapsTo g V W) (h : MapsTo (g.comp f) U W) (n : ℕ) :
    (Relative.inducedMap ℤ U W (g.comp f) h).homologyMap n =
      (Relative.inducedMap ℤ V W g hg).homologyMap n ∘ₗ
        (Relative.inducedMap ℤ U V f hf).homologyMap n := by
  have e : Relative.inducedMap ℤ U W (g.comp f) h =
      (Relative.inducedMap ℤ V W g hg).comp (Relative.inducedMap ℤ U V f hf) := by
    apply ChainMap.ext
    funext m
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change (Submodule.Quotient.mk (push ℤ (g.comp f) m y) : (Relative.complex ℤ W).M m) =
      Submodule.Quotient.mk (push ℤ g m (push ℤ f m y))
    refine congrArg _ (DFunLike.congr_fun (show push ℤ (g.comp f) m =
      (push ℤ g m).comp (push ℤ f m) from hom_ext fun σ => ?_) y)
    rw [LinearMap.comp_apply, push_generator, push_generator, push_generator,
      ContinuousMap.comp_assoc]
  rw [e, ChainMap.homologyMap_comp]

def modelBall (k l : ℕ) (ε : ℝ) : Set (Model k l) := {z | radius z < 2 * ε}

theorem isOpen_modelBall (k l : ℕ) (ε : ℝ) : IsOpen (modelBall k l ε) :=
  isOpen_lt contDiff_radius.continuous continuous_const

theorem convex_modelBall (k l : ℕ) (ε : ℝ) : Convex ℝ (modelBall k l ε) := by
  have h₁ : ConvexOn ℝ univ fun z : Model k l => ‖z.1‖ ^ 2 :=
    ((convexOn_norm convex_univ).comp_linearMap (LinearMap.fst ℝ _ _)).pow
      (fun _ _ => norm_nonneg _) 2
  have h₂ : ConvexOn ℝ univ fun z : Model k l => ‖z.2‖ ^ 2 :=
    ((convexOn_norm convex_univ).comp_linearMap (LinearMap.snd ℝ _ _)).pow
      (fun _ _ => norm_nonneg _) 2
  have h := (h₁.add (h₂.smul zero_le_two)).convex_lt (2 * ε)
  simpa [modelBall, radius, smul_eq_mul] using h

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}
  {ξ : f.GradientLikeField} {level : ℝ} {ι : Type u} [Fintype ι] (L : LevelCharts ξ level ι)

theorem exists_modelChart {l : ℕ} (i : ι) (hi : (L.chart i).index = l) :
    ∃ e : C(modelBall k l L.ε, c.total), IsOpenEmbedding e ∧
      (∀ z, f (e z) = level - ‖z.1.1‖ ^ 2 + ‖z.1.2‖ ^ 2) ∧
      (∀ z, L.lowered (e z) = level - ‖z.1.1‖ ^ 2 + ‖z.1.2‖ ^ 2 - bump L.ε (radius z.1)) ∧
      (∀ x, L.drop i x ≠ 0 → x ∈ range e) ∧ range e ⊆ L.core i ∧
      ∀ z, ∃ w : (L.chart i).domain, HEq w.1 z.1 ∧ (L.chart i).toFun w = e z := by
  obtain rfl := hi
  let j : modelBall k (L.chart i).index L.ε → (L.chart i).domain :=
    fun z => ⟨z.1, L.mem_domain i z.1 (le_of_lt z.2)⟩
  have hj : IsOpenEmbedding j := by
    refine IsOpenEmbedding.of_comp j (g := Subtype.val)
      (L.chart i).domain.isOpen.isOpenEmbedding_subtypeVal ?_
    exact (isOpen_modelBall _ _ _).isOpenEmbedding_subtypeVal
  have he := (L.chart i).isSmoothOpenEmbedding.isOpenEmbedding.comp hj
  have hcore (z) : (L.chart i).toFun (j z) ∈ L.core i :=
    ⟨j z, show radius z.1 ≤ 2 * L.ε from le_of_lt z.2, rfl⟩
  refine ⟨⟨(L.chart i).toFun ∘ j, he.continuous⟩, he, fun z => L.value_chart i (j z),
    fun z => ?_, fun x hx => ?_, range_subset_iff.2 hcore, fun z => ⟨j z, HEq.rfl, rfl⟩⟩
  · change L.lowered ((L.chart i).toFun (j z)) = _
    rw [L.lowered_eq_sub fun m hm h => hm (L.eq_of_mem_core h (hcore z)), L.value_chart,
      L.drop_apply]
  · have hr : x ∈ range (L.chart i).toFun := by
      by_contra hr
      exact hx (by rw [LevelCharts.drop, dite_eq_right hr])
    obtain ⟨z, rfl⟩ := hr
    rw [L.drop_apply] at hx
    exact ⟨⟨z.1, lt_of_not_ge fun h => hx (bump_eq_zero L.pos h)⟩, rfl⟩

theorem exists_level_sheets {l : ℕ} (hl : ∀ i, (L.chart i).index = l) {E : Type u}
    [TopologicalSpace E] {π : Type u} [Group π] [MulAction π E] [ContinuousConstSMul π E]
    (p : C(E, c.total)) (hp : IsQuotientCoveringMap p π) :
    let Y : Set E := p ⁻¹' {x | L.lowered x < level - L.ε}
    let A : Set Y := Subtype.val ⁻¹' (p ⁻¹' {x | f x < level - L.ε})
    ∃ e : ι → C(modelBall k l L.ε, c.total), ∃ t : ι → C(modelBall k l L.ε, E),
    ∃ j : π × ι → C(modelTotal k l L.ε, Y), ∃ hj : ∀ s, MapsTo (j s) (modelSub k l L.ε) A,
      (∀ i, IsOpenEmbedding (e i)) ∧
      (∀ i z, f (e i z) = level - ‖z.1.1‖ ^ 2 + ‖z.1.2‖ ^ 2) ∧
      (∀ i z, ∃ w : (L.chart i).domain, HEq w.1 z.1 ∧ (L.chart i).toFun w = e i z) ∧
      (∀ i, range (e i) ⊆ L.core i) ∧
      (∀ i z, p (t i z) = e i z) ∧
      (∀ g i z, (j (g, i) z).1 = g • t i ⟨z.1, z.2.1⟩) ∧
      ∀ n, Bijective (Finsupp.lsum ℤ fun s : π × ι =>
        (Relative.inducedMap ℤ (modelSub k l L.ε) A (j s) (hj s)).homologyMap n) := by
  intro Y A
  let _ : TopologicalSpace π := ⊥
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology π := ⟨rfl⟩
  have : DiscreteTopology ι := ⟨rfl⟩
  have cov : IsCoveringMap p := hp.isCoveringMap
  have hπ (g : π) (x : E) : p (g • x) = p x := hp.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩
  have hfree (g g' : π) (x : E) (h : g • x = g' • x) : g = g' := by
    obtain ⟨U, hU, hd⟩ := hp.disjoint x
    have h' : (g'⁻¹ * g) • x = x := by rw [mul_smul, h, inv_smul_smul]
    have := hd (g'⁻¹ * g) ⟨x, ⟨x, mem_of_mem_nhds hU, h'⟩, mem_of_mem_nhds hU⟩
    exact (inv_mul_eq_one.1 this).symm
  choose e he hef heF hed hec hew using fun i => exists_modelChart L i (hl i)
  have : ContractibleSpace (modelBall k l L.ε) :=
    (convex_modelBall k l L.ε).contractibleSpace ⟨0, by
      change radius (0 : Model k l) < 2 * L.ε
      simp [radius, L.pos]⟩
  have : LocallyPathConnectedSpace (modelBall k l L.ε) :=
    (isOpen_modelBall k l L.ε).locallyPathConnectedSpace
  have hlift (i : ι) : ∃ t : C(modelBall k l L.ε, E), p ∘ t = e i := by
    obtain ⟨a⟩ : Nonempty (modelBall k l L.ε) := inferInstance
    obtain ⟨x, hx⟩ := hp.toIsQuotientMap.surjective (e i a)
    obtain ⟨t, ⟨_, ht⟩, _⟩ := cov.existsUnique_continuousMap_lifts (e i) a x hx
    exact ⟨t, ht⟩
  choose t ht using hlift
  have ht' (i : ι) (z) : p (t i z) = e i z := congrFun (ht i) z
  let Φ : (π × ι) × modelBall k l L.ε → E := fun q => q.1.1 • t q.1.2 q.2
  have hpΦ (q) : p (Φ q) = e q.1.2 q.2 := (hπ _ _).trans (ht' _ _)
  have hΦc : Continuous Φ := continuous_prod_of_discrete_left.2 fun s =>
    (continuous_const_smul s.1).comp (t s.2).continuous
  have hΦo : IsOpenMap Φ := by
    refine isOpenMap_prod_of_discrete_left.2 fun s => ?_
    refine (IsLocalHomeomorph.of_comp (g := p) ?_ cov.isLocalHomeomorph
      ((continuous_const_smul s.1).comp (t s.2).continuous)).isOpenMap
    have : p ∘ (fun z => Φ (s, z)) = e s.2 := funext fun z => hpΦ (s, z)
    exact this ▸ (he s.2).isLocalHomeomorph
  have hΦi : Injective Φ := by
    rintro ⟨⟨g, i⟩, z⟩ ⟨⟨g', i'⟩, z'⟩ h
    have h' : e i z = e i' z' := by
      have := congrArg p h
      rwa [hpΦ, hpΦ] at this
    obtain rfl : i = i' := L.eq_of_mem_core (hec i (mem_range_self z))
      (h' ▸ hec i' (mem_range_self z'))
    obtain rfl := (he i).injective h'
    obtain rfl := hfree g g' _ h
    rfl
  have hΦ : IsOpenEmbedding Φ := .of_continuous_injective_isOpenMap hΦc hΦi hΦo
  let m : modelTotal k l L.ε → modelBall k l L.ε := fun z => ⟨z.1, z.2.1⟩
  have hm : IsEmbedding m :=
    IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
      IsEmbedding.subtypeVal
  have hF (s : π × ι) (z : modelTotal k l L.ε) :
      L.lowered (p (Φ (s, m z))) < level - L.ε := by
    rw [hpΦ, heF]
    have := z.2.2
    change level - ‖z.1.1‖ ^ 2 + ‖z.1.2‖ ^ 2 - bump L.ε (radius z.1) < level - L.ε
    linarith
  have hA (s : π × ι) (z : modelTotal k l L.ε) :
      f (p (Φ (s, m z))) < level - L.ε ↔ z ∈ modelSub k l L.ε := by
    rw [hpΦ, hef]
    change level - ‖z.1.1‖ ^ 2 + ‖z.1.2‖ ^ 2 < level - L.ε ↔
      ‖z.1.2‖ ^ 2 - ‖z.1.1‖ ^ 2 < -L.ε
    constructor <;> intro h <;> linarith
  let j (s : π × ι) : C(modelTotal k l L.ε, Y) :=
    ⟨fun z => ⟨Φ (s, m z), hF s z⟩,
      (hΦc.comp (continuous_const.prodMk hm.continuous)).subtype_mk _⟩
  have hj (s) : MapsTo (j s) (modelSub k l L.ε) A := fun z hz => (hA s z).2 hz
  refine ⟨e, t, j, hj, he, hef, hew, hec, ht', fun _ _ _ => rfl, fun n => ?_⟩
  set O : Set Y := {y | p y.1 ∈ ⋃ i, range (e i)} with hO
  have hOo : IsOpen O :=
    (isOpen_iUnion fun i => (he i).isOpen_range).preimage
      (p.continuous.comp continuous_subtype_val)
  let incl : C(O, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  have hAo : IsOpen A := (isOpen_lt f.contMDiff.continuous continuous_const).preimage
    (p.continuous.comp continuous_subtype_val)
  have hcover : range incl ∪ A = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : f (p y.1) < level - L.ε
    · exact Or.inr hy
    refine Or.inl ⟨⟨y, ?_⟩, rfl⟩
    have h₁ : L.lowered (p y.1) < level - L.ε := y.2
    have h₂ : ∃ i, L.drop i (p y.1) ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      rw [LevelCharts.lowered, Finset.sum_eq_zero fun i _ => h i, sub_zero] at h₁
      exact hy h₁
    obtain ⟨i, hi⟩ := h₂
    exact mem_iUnion.2 ⟨i, hed i _ hi⟩
  have hmemO (q : (π × ι) × modelTotal k l L.ε) : j q.1 q.2 ∈ O :=
    mem_iUnion.2 ⟨q.1.2, m q.2, (hpΦ (q.1, m q.2)).symm⟩
  let h₀ : (π × ι) × modelTotal k l L.ε → O := fun q => ⟨j q.1 q.2, hmemO q⟩
  have h₀e : IsEmbedding h₀ := by
    have hc : Continuous h₀ := by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      exact hΦc.comp (continuous_fst.prodMk (hm.continuous.comp continuous_snd))
    refine IsEmbedding.of_comp hc (continuous_subtype_val.comp continuous_subtype_val) ?_
    exact hΦ.isEmbedding.comp (IsEmbedding.id.prodMap hm)
  have h₀s : Surjective h₀ := by
    rintro ⟨⟨y, hy⟩, hyO⟩
    obtain ⟨i, w, hw⟩ := mem_iUnion.1 hyO
    obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 (show p y = p (t i w) by rw [ht']; exact hw.symm)
    have hyΦ : y = Φ ((g, i), w) := hg.symm
    have hwm : w.1 ∈ modelTotal k l L.ε := by
      refine ⟨w.2, ?_⟩
      have h₁ : L.lowered (p y) < level - L.ε := hy
      rw [show p y = e i w from hw.symm, heF] at h₁
      linarith
    exact ⟨((g, i), ⟨w.1, hwm⟩), Subtype.ext (Subtype.ext hyΦ.symm)⟩
  let h := h₀e.toHomeomorphOfSurjective h₀s
  have hpre : h ⁻¹' (incl ⁻¹' A) = (Prod.snd ⁻¹' modelSub k l L.ε :
      Set ((π × ι) × modelTotal k l L.ε)) :=
    Set.ext fun q => hA q.1 q.2
  have hex := Relative.excision ℤ incl hAo hOo.isOpenEmbedding_subtypeVal hcover
  have hhom : ∀ (U : Set ((π × ι) × modelTotal k l L.ε)), h ⁻¹' (incl ⁻¹' A) = U →
      ∀ hU : MapsTo h U (incl ⁻¹' A),
        (Relative.inducedMap ℤ U (incl ⁻¹' A) h hU).QuasiIso := by
    rintro _ rfl _
    exact Relative.quasiIso_homeomorph ℤ (incl ⁻¹' A) h (hAo.preimage incl.continuous)
  have hU : MapsTo h (Prod.snd ⁻¹' modelSub k l L.ε) (incl ⁻¹' A) := fun q hq => by
    rwa [← hpre] at hq
  have heq : (Finsupp.lsum ℤ fun s : π × ι =>
        (Relative.inducedMap ℤ (modelSub k l L.ε) A (j s) (hj s)).homologyMap n) =
      (Relative.inducedMap ℤ (incl ⁻¹' A) A incl (fun _ hx => hx)).homologyMap n ∘ₗ
        (Relative.inducedMap ℤ (Prod.snd ⁻¹' modelSub k l L.ε) (incl ⁻¹' A) h hU).homologyMap n ∘ₗ
          Finsupp.lsum ℤ fun s : π × ι => (Relative.inducedMap ℤ (modelSub k l L.ε)
            (Prod.snd ⁻¹' modelSub k l L.ε) (sheetInclusion (modelTotal k l L.ε) s)
              (fun _ hx => hx)).homologyMap n := by
    refine Finsupp.lhom_ext fun s x => ?_
    simp only [LinearMap.comp_apply, Finsupp.lsum_single]
    have h₁ := DFunLike.congr_fun (relative_comp (sheetInclusion (modelTotal k l L.ε) s)
      (h : C((π × ι) × modelTotal k l L.ε, O)) (U := modelSub k l L.ε)
      (V := Prod.snd ⁻¹' modelSub k l L.ε) (W := incl ⁻¹' A) (fun _ hx => hx) hU
      (fun _ hx => hU hx) n) x
    have h₂ := DFunLike.congr_fun (relative_comp
      ((h : C((π × ι) × modelTotal k l L.ε, O)).comp (sheetInclusion (modelTotal k l L.ε) s))
      incl (U := modelSub k l L.ε) (V := incl ⁻¹' A) (W := A) (fun _ hx => hU hx)
      (fun _ hx => hx) (hj s) n) x
    exact h₂.trans (congrArg _ h₁)
  rw [heq]
  exact ((hex n).comp (hhom _ hpre hU n)).comp
    (bijective_sheets (S := π × ι) (modelSub k l L.ε) n)

end Novikov.SmoothCobordism.HandleHomology
