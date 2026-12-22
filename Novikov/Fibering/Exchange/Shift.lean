module

public import Novikov.Fibering.ChapterVI.Cover
public import Novikov.Fibering.ChapterVI.Exchange
public import Novikov.Fibering.Exchange.Excision
public import Novikov.Fibering.FibreCollar
public import Mathlib.Geometry.Manifold.Instances.Sphere

@[expose] public section

noncomputable section

open Set Function Topology OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism Novikov.LefschetzDuality
open scoped Manifold ContDiff unitInterval

namespace Novikov.Fibering.Splitting

variable {k : ℕ} {M : CompactManifold.{0} (manifoldModel (k + 2))} {f : C(M, Circle)}
  {B : CompactManifold.{0} (closedModel (k + 1))} {β : BoundaryParametrization B M}
  {C : CircleCover f} (S : Splitting β C)

theorem proj_smul (γ : C.group) (x : C.total) : C.proj (γ • x) = C.proj x :=
  C.isQuotientCoveringMap.apply_eq_iff_mem_orbit.2 ⟨γ, rfl⟩

def shiftMap (u : C(M, ℝ)) : C(M, Circle) :=
  ⟨fun x => S.map x * Circle.exp (-u x),
    S.map.continuous.mul (Circle.exp.continuous.comp u.continuous.neg)⟩

theorem shiftMap_comp_boundary {u : C(M, ℝ)} (h : ∀ b, u (β b) = 0) :
    S.shiftMap u ∘ β = S.map ∘ β := by
  funext b
  change S.map (β b) * Circle.exp (-u (β b)) = S.map (β b)
  rw [h, neg_zero, Circle.exp_zero, mul_one]

def shift (u : C(M, ℝ)) (hu : ContMDiff (manifoldModel (k + 2)) 𝓘(ℝ) ∞ u)
    (hb : ∀ b, u (β b) = 0)
    (hr : ∀ x, S.shiftMap u x = 1 →
      Surjective (mfderiv (manifoldModel (k + 2)) (𝓡 1) (S.shiftMap u) x)) :
    Splitting β C where
  map := S.shiftMap u
  smooth := S.smooth.mul (contMDiff_circleExp.comp hu.neg)
  regular := hr
  regular_boundary b h := by
    have e := S.shiftMap_comp_boundary hb
    rw [e]
    exact S.regular_boundary b ((congrFun e b).symm.trans h)
  homotopicRel := by
    refine S.homotopicRel.trans ⟨⟨⟨⟨fun p => S.map p.2 * Circle.exp (-((p.1 : ℝ) * u p.2)), ?_⟩,
      fun x => ?_, fun x => ?_⟩, fun t x hx => ?_⟩⟩
    · exact (S.map.continuous.comp continuous_snd).mul (Circle.exp.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).mul
          (u.continuous.comp continuous_snd)).neg)
    · change S.map x * Circle.exp (-(((0 : unitInterval) : ℝ) * u x)) = S.map x
      rw [Set.Icc.coe_zero, zero_mul, neg_zero, Circle.exp_zero, mul_one]
    · change S.map x * Circle.exp (-(((1 : unitInterval) : ℝ) * u x)) =
        S.map x * Circle.exp (-u x)
      rw [Set.Icc.coe_one, one_mul]
    · rw [← β.range_eq] at hx
      obtain ⟨b, rfl⟩ := hx
      change S.map (β b) * Circle.exp (-((t : ℝ) * u (β b))) = S.map (β b)
      rw [hb, mul_zero, neg_zero, Circle.exp_zero, mul_one]
  height := ⟨fun x => S.height x - u (C.proj x),
    S.height.continuous.sub (u.continuous.comp C.proj.continuous)⟩
  exp_height x := by
    change Circle.exp (S.height x - u (C.proj x)) =
      S.map (C.proj x) * Circle.exp (-u (C.proj x))
    rw [sub_eq_add_neg, Circle.exp_add, S.exp_height]
  height_smul γ x := by
    change S.height (γ • x) - u (C.proj (γ • x)) =
      S.height x - u (C.proj x) + 2 * Real.pi * (Multiplicative.toAdd (C.degree γ) : ℤ)
    rw [proj_smul, S.height_smul]
    ring

theorem invariant_slab : C.Invariant (ChapterVI.slab S) :=
  ⟨fun g _ hx => ⟨S.invariant_above.mapsTo g hx.1, S.invariant_belowT.mapsTo g hx.2⟩⟩

theorem invariant_fibre : C.Invariant S.fibre :=
  ⟨fun g x hx => by
    change S.height ((g : C.group) • x) = 0
    rw [S.height_smul_ker]
    exact hx⟩

theorem isClosed_below : IsClosed S.below := isClosed_le S.height.continuous continuous_const

theorem isClosed_above : IsClosed S.above := isClosed_le continuous_const S.height.continuous

theorem fibre_subset_slab : S.fibre ⊆ ChapterVI.slab S := fun x (hx : S.height x = 0) =>
  ⟨hx.ge, hx.le.trans (by positivity)⟩

structure Retraction (A Y : Set C.total) where
  nbhd : Set C.total
  isOpen : IsOpen nbhd
  subset : A ⊆ nbhd
  map : C(unitInterval × (nbhd ∩ (A ∪ Y) : Set C.total), C.total)
  one : ∀ x, map (1, x) = x.1
  zero : ∀ x, map (0, x) ∈ A
  mem : ∀ t x, map (t, x) ∈ nbhd ∩ (A ∪ Y)
  fix : ∀ t x, x.1 ∈ A → map (t, x) = x.1
  preserve : ∀ t x, x.1 ∈ Y → map (t, x) ∈ Y

theorem bijective_pairInc_of_quasiIso {A Y Z A' Y' : Set C.total}
    (h : (pairMap (U := A ∩ Y) (V := Y) (U' := A) (V' := A ∪ Y) (ContinuousMap.id C.total)
      inter_subset_left subset_union_right).QuasiIso) (hZ : A ∩ Y = Z) (hA' : A = A')
    (hY' : A ∪ Y = Y') (hZi : C.Invariant Z) (hYi : C.Invariant Y) (hAi : C.Invariant A')
    (hUi : C.Invariant Y') (hZA : Z ⊆ A') (hYY : Y ⊆ Y') (n : ℕ) :
    Bijective (C.pairInc hZi hYi hAi hUi hZA hYY n) := by
  subst hZ hA' hY'
  exact h n

theorem nonempty_retraction_of_fibre (next : Splitting β C) {Y : Set C.total} (hY : IsClosed Y)
    (hfib : next.above ∩ Y = next.fibre) : Nonempty (Retraction (C := C) Y next.above) := by
  obtain ⟨col⟩ := next.nonempty_fibreCollar
  set F : Set next.above := Subtype.val ⁻¹' next.fibre with hF
  set T : Set next.above := col.map '' {p | (p.2 : ℝ) < 1} with hT
  let K : F × unitInterval → C.total := fun p => (col.map p).1
  have hK : IsClosedEmbedding K :=
    next.isClosed_above.isClosedEmbedding_subtypeVal.comp col.closedEmbedding
  let O : Set C.total := (Subtype.val '' Tᶜ)ᶜ
  have hO : IsOpen O :=
    (next.isClosed_above.isClosedEmbedding_subtypeVal.isClosedMap _
      col.open_initial.isClosed_compl).isOpen_compl
  have hfibY : next.fibre ⊆ Y := fun x hx => (hfib.ge hx).2
  have hYO : Y ⊆ O := by
    rintro x hxY ⟨w, hw, rfl⟩
    have h1 : w ∈ F := hfib.le ⟨w.2, hxY⟩
    exact hw ⟨(⟨w, h1⟩, 0), show ((0 : unitInterval) : ℝ) < 1 by norm_num, col.zero ⟨w, h1⟩⟩
  have hcase (x : C.total) (hx : x ∈ O ∩ (Y ∪ next.above)) :
      x ∈ Y ∨ ∃ p : F × unitInterval, (p.2 : ℝ) < 1 ∧ K p = x := by
    rcases hx.2 with h | h
    · exact Or.inl h
    · have h1 : (⟨x, h⟩ : next.above) ∈ T := by
        by_contra hcon
        exact hx.1 ⟨⟨x, h⟩, hcon, rfl⟩
      obtain ⟨p, hp, e⟩ := h1
      exact Or.inr ⟨p, hp, congrArg Subtype.val e⟩
  have hKY (p : F × unitInterval) (h : K p ∈ Y) : p.2 = 0 :=
    (col.mem_iff p).1 (hfib.le ⟨(col.map p).2, h⟩)
  let e := hK.isEmbedding.toHomeomorph
  classical
  let H : unitInterval × C.total → C.total := fun p =>
    if p.2 ∈ Y then p.2 else
      if h : p.2 ∈ range K then K ((e.symm ⟨p.2, h⟩).1, p.1 * (e.symm ⟨p.2, h⟩).2) else p.2
  have hHY (t : unitInterval) (x : C.total) (hx : x ∈ Y) : H (t, x) = x := ite_eq_left hx
  have hHK (t : unitInterval) (p : F × unitInterval) : H (t, K p) = K (p.1, t * p.2) := by
    by_cases h : K p ∈ Y
    · have h2 : p.2 = 0 := hKY p h
      rw [hHY t _ h, h2, mul_zero]
      exact congrArg K (Prod.ext rfl h2)
    · have h3 : K p ∈ range K := mem_range_self p
      have h4 : e.symm ⟨K p, h3⟩ = p := e.symm_apply_eq.2 (Subtype.ext rfl)
      simp only [H, ite_eq_right h, dite_eq_left h3, h4]
  have h1c : ContinuousOn H (univ ×ˢ Y) :=
    continuous_snd.continuousOn.congr fun p hp => hHY p.1 p.2 hp.2
  have h2c : ContinuousOn H (univ ×ˢ range K) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : (univ ×ˢ range K).domRestrict H = fun p =>
        K ((e.symm ⟨p.1.2, p.2.2⟩).1, p.1.1 * (e.symm ⟨p.1.2, p.2.2⟩).2) := by
      funext p
      have hp : K (e.symm ⟨p.1.2, p.2.2⟩) = p.1.2 :=
        congrArg Subtype.val (e.apply_symm_apply ⟨p.1.2, p.2.2⟩)
      change H (p.1.1, p.1.2) = _
      conv_lhs => rw [← hp, hHK]
    rw [he]
    have hc : Continuous fun p : (univ ×ˢ range K : Set (unitInterval × C.total)) =>
        e.symm ⟨p.1.2, p.2.2⟩ :=
      e.symm.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    refine hK.continuous.comp ((continuous_fst.comp hc).prodMk ?_)
    exact Continuous.subtype_mk (Continuous.mul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
      (continuous_subtype_val.comp (continuous_snd.comp hc))) _
  have h3c : ContinuousOn H (univ ×ˢ (O ∩ (Y ∪ next.above))) := by
    refine (h1c.union_of_isClosed h2c (isClosed_univ.prod hY)
      (isClosed_univ.prod hK.isClosed_range)).mono ?_
    rintro ⟨t, x⟩ ⟨-, hx⟩
    rcases hcase x hx with h | ⟨p, -, rfl⟩
    · exact Or.inl ⟨trivial, h⟩
    · exact Or.inr ⟨trivial, mem_range_self p⟩
  have hmem (t : unitInterval) (x : C.total) (hx : x ∈ O ∩ (Y ∪ next.above)) :
      H (t, x) ∈ O ∩ (Y ∪ next.above) := by
    rcases hcase x hx with h | ⟨p, hp, rfl⟩
    · rw [hHY t x h]
      exact hx
    · rw [hHK]
      refine ⟨?_, Or.inr (col.map _).2⟩
      rintro ⟨w, hw, h⟩
      exact hw ⟨(p.1, t * p.2), lt_of_le_of_lt (mul_le_of_le_one_left p.2.2.1 t.2.2) hp,
        Subtype.ext h.symm⟩
  exact ⟨{
    nbhd := O
    isOpen := hO
    subset := hYO
    map := ⟨fun p => H (p.1, p.2.1), h3c.comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      fun p => ⟨trivial, p.2.2⟩⟩
    one := fun x => by
      change H (1, x.1) = x.1
      rcases hcase x.1 x.2 with h | ⟨p, -, h⟩
      · exact hHY 1 _ h
      · rw [← h, hHK, one_mul]
    zero := fun x => by
      change H (0, x.1) ∈ Y
      rcases hcase x.1 x.2 with h | ⟨p, -, h⟩
      · rw [hHY 0 _ h]
        exact h
      · rw [← h, hHK, zero_mul]
        refine hfibY ?_
        have h4 : K (p.1, 0) = (p.1 : next.above).1 := congrArg Subtype.val (col.zero p.1)
        rw [h4]
        exact p.1.2
    mem := fun t x => hmem t x.1 x.2
    fix := fun t x hx => hHY t _ hx
    preserve := fun t x hx => by
      change H (t, x.1) ∈ next.above
      by_cases h : x.1 ∈ Y
      · rw [hHY t _ h]
        exact hx
      · obtain ⟨p, -, e'⟩ := (hcase x.1 x.2).resolve_left h
        rw [← e', hHK]
        exact (col.map _).2 }⟩

section Data

variable (r : ℕ) (y : S.PHT (r + 1)) (next : Splitting β C)

theorem invariant_slab_inter : C.Invariant (ChapterVI.slab S ∩ next.below) :=
  ⟨fun g _ hx => ⟨S.invariant_slab.mapsTo g hx.1, next.invariant_below.mapsTo g hx.2⟩⟩

structure SlabData where
  below_le : S.below ⊆ next.below
  le_belowT : next.below ⊆ S.belowT
  above_le : next.above ⊆ S.above
  retraction : Retraction (C := C) S.below (ChapterVI.slab S ∩ next.below)
  simplyConnected : SimplyConnectedSpace next.fibre
  vanishing : ∀ i, i ≠ r + 1 → Subsingleton (C.PH S.fibre (ChapterVI.slab S ∩ next.below)
    S.invariant_fibre (S.invariant_slab_inter next) i)
  generator : C.PH S.fibre (ChapterVI.slab S ∩ next.below) S.invariant_fibre
    (S.invariant_slab_inter next) (r + 1)
  free : Bijective fun a : C.Ring => a • generator
  image : C.pairInc S.invariant_fibre (S.invariant_slab_inter next) S.invariant_below
    S.invariant_belowT (fun _ h => le_of_eq h) (fun _ h => le_belowT h.2) (r + 1) generator = y
  above_vanishing : ∀ i, i ≠ k + 1 - r →
    Subsingleton (C.PH next.fibre (ChapterVI.slab S ∩ next.below)
    next.invariant_fibre (S.invariant_slab_inter next) i)

variable {S r y next}

theorem nonempty_exchange_of_slabData (d : SlabData S r y next) :
    Nonempty (S.Exchange r y) := by
  have hfib : S.below ∩ (ChapterVI.slab S ∩ next.below) = S.fibre := by
    refine Subset.antisymm (fun x hx => le_antisymm hx.1 hx.2.1.1) fun x hx => ?_
    exact ⟨le_of_eq hx, S.fibre_subset_slab hx, d.below_le (le_of_eq hx)⟩
  have hun : S.below ∪ (ChapterVI.slab S ∩ next.below) = next.below := by
    refine Subset.antisymm (union_subset d.below_le fun x hx => hx.2) fun x hx => ?_
    rcases le_or_gt (S.height x) 0 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨⟨h.le, d.le_belowT hx⟩, hx⟩
  have hfib' : next.above ∩ (ChapterVI.slab S ∩ next.below) = next.fibre := by
    refine Subset.antisymm (fun x hx => le_antisymm hx.2.2 hx.1) fun x hx => ?_
    exact ⟨le_of_eq hx.symm, ⟨d.above_le (le_of_eq hx.symm), d.le_belowT (le_of_eq hx)⟩,
      le_of_eq hx⟩
  have hun' : next.above ∪ (ChapterVI.slab S ∩ next.below) = S.above := by
    refine Subset.antisymm (union_subset d.above_le fun x hx => hx.1.1) fun x hx => ?_
    rcases le_total 0 (next.height x) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨⟨hx, d.le_belowT h⟩, h⟩
  have hY : IsClosed (ChapterVI.slab S ∩ next.below) :=
    (S.isClosed_above.inter (isClosed_le S.height.continuous continuous_const)).inter
      next.isClosed_below
  have h1 (n : ℕ) : Bijective (C.pairInc S.invariant_fibre (S.invariant_slab_inter next)
      S.invariant_below next.invariant_below (fun _ h => le_of_eq h) (fun _ h => h.2) n) :=
    bijective_pairInc_of_quasiIso (ClosedExcision.quasiIso_pairMap_of_retract S.isClosed_below
      d.retraction.isOpen d.retraction.subset d.retraction.map d.retraction.one d.retraction.zero
      d.retraction.mem d.retraction.fix d.retraction.preserve) hfib rfl hun _ _ _ _ _ _ n
  obtain ⟨ret⟩ := nonempty_retraction_of_fibre next hY hfib'
  have h2 (n : ℕ) : Bijective (C.pairInc next.invariant_fibre (S.invariant_slab_inter next)
      next.invariant_above S.invariant_above (fun _ h => le_of_eq (Eq.symm h))
      (fun _ h => h.1.1) n) :=
    bijective_pairInc_of_quasiIso (ClosedExcision.quasiIso_pairMap_swap
      (ClosedExcision.quasiIso_pairMap_of_retract hY ret.isOpen ret.subset ret.map ret.one
        ret.zero ret.mem ret.fix ret.preserve)) hfib' rfl hun' _ _ _ _ _ _ n
  let e (n : ℕ) := LinearEquiv.ofBijective _ (h1 n)
  refine ⟨{
    next := next
    below_le := d.below_le
    le_belowT := d.le_belowT
    above_le := d.above_le
    simplyConnected := d.simplyConnected
    vanishing := fun i hi => ?_
    generator := e (r + 1) d.generator
    free := ?_
    image := ?_
    above_vanishing := fun i hi => ?_ }⟩
  · have := d.vanishing i hi
    exact (e i).symm.toEquiv.subsingleton
  · have h : (fun a : C.Ring => a • e (r + 1) d.generator) =
        e (r + 1) ∘ fun a : C.Ring => a • d.generator :=
      funext fun a => ((e (r + 1)).map_smul a d.generator).symm
    rw [h]
    exact (e (r + 1)).bijective.comp d.free
  · refine Eq.trans ?_ d.image
    change (pairMap (ContinuousMap.id C.total) _ _).homologyMap (r + 1)
      ((pairMap (ContinuousMap.id C.total) _ _).homologyMap (r + 1) d.generator) =
        (pairMap (ContinuousMap.id C.total) _ _).homologyMap (r + 1) d.generator
    have h := pairMap_comp (U := S.fibre) (V := (ChapterVI.slab S) ∩ next.below) (U' := S.below)
      (V' := next.below) (U'' := S.below) (V'' := S.belowT) (ContinuousMap.id C.total)
      (ContinuousMap.id C.total) (ContinuousMap.id C.total) rfl (fun _ h => le_of_eq h)
      (fun _ h => h.2) (mapsTo_id _) d.le_belowT (fun _ h => le_of_eq h)
      (fun _ h => d.le_belowT h.2)
    have h' := congrArg (fun φ => φ.homologyMap (r + 1)) h
    simp only [ChainMap.homologyMap_comp] at h'
    exact (LinearMap.congr_fun h' d.generator).symm
  · have := d.above_vanishing i hi
    exact (LinearEquiv.ofBijective _ (h2 i)).symm.toEquiv.subsingleton

end Data

end Novikov.Fibering.Splitting
