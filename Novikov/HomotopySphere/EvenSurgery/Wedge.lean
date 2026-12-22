module

public import Novikov.HomotopySphere.EvenSurgery.TubeHomology
public import Novikov.Microbundle.Basic
public import Novikov.SmoothCobordism.Slide.Sphere
public import OAI.Topology.HomologySphere.HomotopyEquivalence

@[expose] public section

noncomputable section

open Set Function Metric Topology unitInterval
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped NNReal

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (HandleSphere)

universe u

variable {r k : ℕ}

abbrev bouquetAxis (k : ℕ) : EuclideanSpace ℝ (Fin (k + 1)) := EuclideanSpace.single 0 1

theorem norm_bouquetAxis : ‖bouquetAxis k‖ = 1 := by
  simp

def bouquetSet (r k : ℕ) : Set (Fin r → EuclideanSpace ℝ (Fin (k + 1))) :=
  {x | (∀ i, ‖x i - bouquetAxis k‖ = 1) ∧ ∀ i j, i ≠ j → x i = 0 ∨ x j = 0}

abbrev SphereBouquet (r k : ℕ) := bouquetSet r k

theorem isCompact_bouquetSet : IsCompact (bouquetSet r k) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have e : bouquetSet r k = (⋂ i, {x | ‖x i - bouquetAxis k‖ = 1}) ∩
        ⋂ (i) (j) (_ : i ≠ j), {x | x i = 0} ∪ {x | x j = 0} := by
      ext x
      simp only [bouquetSet, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union]
    rw [e]
    refine IsClosed.inter (isClosed_iInter fun i => ?_)
      (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_)
    · exact isClosed_eq ((continuous_apply i).sub continuous_const).norm continuous_const
    · exact (isClosed_eq (continuous_apply i) continuous_const).union
        (isClosed_eq (continuous_apply j) continuous_const)
  · refine (isBounded_closedBall (x := (0 : Fin r → EuclideanSpace ℝ (Fin (k + 1))))
      (r := 2)).subset fun x hx => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_two]
    intro i
    have h := norm_le_norm_add_norm_sub' (x i) (bouquetAxis k)
    rw [norm_bouquetAxis, hx.1 i] at h
    linarith

instance compactSpace_sphereBouquet : CompactSpace (SphereBouquet r k) :=
  isCompact_iff_compactSpace.1 isCompact_bouquetSet

theorem zero_mem_bouquetSet : (0 : Fin r → EuclideanSpace ℝ (Fin (k + 1))) ∈ bouquetSet r k :=
  ⟨fun i => by rw [Pi.zero_apply, zero_sub, norm_neg, norm_bouquetAxis], fun _ _ _ => Or.inl rfl⟩

def bouquetBase (r k : ℕ) : SphereBouquet r k := ⟨0, zero_mem_bouquetSet⟩

def bouquetOthers (i : Fin r) (x : Fin r → EuclideanSpace ℝ (Fin (k + 1))) : ℝ≥0 :=
  (Finset.univ.erase i).sup fun j => ‖x j‖₊

def bouquetShrink (x : Fin r → EuclideanSpace ℝ (Fin (k + 1))) (i : Fin r) :
    EuclideanSpace ℝ (Fin (k + 1)) :=
  (max 0 (‖x i‖ - bouquetOthers i x) / ‖x i‖) • x i

theorem norm_bouquetShrink_le (x : Fin r → EuclideanSpace ℝ (Fin (k + 1))) (i : Fin r) :
    ‖bouquetShrink x i‖ ≤ ‖x i‖ := by
  have h0 : 0 ≤ max 0 (‖x i‖ - bouquetOthers i x) / ‖x i‖ :=
    div_nonneg (le_max_left _ _) (norm_nonneg _)
  have h1 : max 0 (‖x i‖ - bouquetOthers i x) / ‖x i‖ ≤ 1 :=
    div_le_one_of_le₀ (max_le (norm_nonneg _) (sub_le_self _ (bouquetOthers i x).2))
      (norm_nonneg _)
  rw [bouquetShrink, norm_smul, Real.norm_of_nonneg h0]
  exact mul_le_of_le_one_left (norm_nonneg _) h1

theorem continuous_bouquetShrink (i : Fin r) :
    Continuous fun x : Fin r → EuclideanSpace ℝ (Fin (k + 1)) => bouquetShrink x i := by
  have ho : Continuous fun x : Fin r → EuclideanSpace ℝ (Fin (k + 1)) => bouquetOthers i x :=
    Continuous.finset_sup_apply fun j _ => (continuous_apply j).nnnorm
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x i = 0
  · have h0 : bouquetShrink x i = 0 := by
      rw [bouquetShrink, hx, smul_zero]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (fun y => norm_bouquetShrink_le y i) ?_
    have h : Filter.Tendsto (fun y : Fin r → EuclideanSpace ℝ (Fin (k + 1)) => ‖y i‖) (𝓝 x) (𝓝 ‖x i‖) :=
      ((continuous_apply i).norm).tendsto x
    rwa [hx, norm_zero] at h
  · have hn : Continuous fun y : Fin r → EuclideanSpace ℝ (Fin (k + 1)) => ‖y i‖ :=
      (continuous_apply i).norm
    exact ((continuousAt_const.max (hn.continuousAt.sub
      (NNReal.continuous_coe.comp ho).continuousAt)).div hn.continuousAt
      (norm_ne_zero_iff.2 hx)).smul (continuous_apply i).continuousAt

theorem bouquetShrink_pair (x : Fin r → EuclideanSpace ℝ (Fin (k + 1))) {i j : Fin r}
    (hij : i ≠ j) : bouquetShrink x i = 0 ∨ bouquetShrink x j = 0 := by
  have key : ∀ i j : Fin r, i ≠ j → ‖x i‖ ≤ ‖x j‖ → bouquetShrink x i = 0 := by
    intro i j hij h
    have h' : ‖x j‖₊ ≤ bouquetOthers i x :=
      Finset.le_sup (f := fun j => ‖x j‖₊) (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ _⟩)
    have h'' : ‖x i‖ - bouquetOthers i x ≤ 0 := sub_nonpos.2 (h.trans (NNReal.coe_le_coe.2 h'))
    rw [bouquetShrink, max_eq_left h'', zero_div, zero_smul]
  rcases le_total ‖x i‖ ‖x j‖ with h | h
  · exact Or.inl (key i j hij h)
  · exact Or.inr (key j i hij.symm h)

theorem bouquetShrink_of_mem {x : Fin r → EuclideanSpace ℝ (Fin (k + 1))}
    (hx : x ∈ bouquetSet r k) (i : Fin r) : bouquetShrink x i = x i := by
  by_cases h : x i = 0
  · rw [bouquetShrink, h, smul_zero]
  have h0 : bouquetOthers i x = 0 := by
    refine le_antisymm (Finset.sup_le fun j hj => ?_) bot_le
    have := (hx.2 i j (Finset.mem_erase.1 hj).1.symm).resolve_left h
    rw [this, nnnorm_zero]
  rw [bouquetShrink, h0, NNReal.coe_zero, sub_zero, max_eq_right (norm_nonneg _),
    div_self (norm_ne_zero_iff.2 h), one_smul]

theorem isEuclideanNeighborhoodRetract_sphereBouquet :
    IsEuclideanNeighborhoodRetract (SphereBouquet r k) := by
  let E := Fin r → EuclideanSpace ℝ (Fin (k + 1))
  let L : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  let N : Set E := {x | ∀ i, bouquetShrink x i ≠ bouquetAxis k}
  have hN : IsOpen N := by
    have e : N = ⋂ i, (fun x => bouquetShrink x i) ⁻¹' {bouquetAxis k}ᶜ := by
      ext x
      simp only [N, mem_ofPred_eq, mem_iInter, mem_preimage, mem_compl_iff, mem_singleton_iff]
    rw [e]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_compl_singleton.preimage (continuous_bouquetShrink i)
  let V : Set (Fin (Module.finrank ℝ E) → ℝ) := L.symm ⁻¹' N
  have hsub : ∀ z : SphereBouquet r k, L z.1 ∈ V := fun z => by
    change ∀ i, bouquetShrink (L.symm (L z.1)) i ≠ bouquetAxis k
    intro i h
    rw [L.symm_apply_apply, bouquetShrink_of_mem z.2] at h
    have h1 := z.2.1 i
    rw [h, sub_self, norm_zero] at h1
    exact zero_ne_one h1
  let ρ : V → E := fun v i => bouquetAxis k +
    ‖bouquetShrink (L.symm v.1) i - bouquetAxis k‖⁻¹ •
      (bouquetShrink (L.symm v.1) i - bouquetAxis k)
  have hρ : ∀ v, ρ v ∈ bouquetSet r k := by
    intro v
    have hne : ∀ i, bouquetShrink (L.symm v.1) i - bouquetAxis k ≠ 0 := fun i =>
      sub_ne_zero.2 (v.2 i)
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · change ‖bouquetAxis k + _ - bouquetAxis k‖ = 1
      rw [add_sub_cancel_left, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne i))]
    · have h0 : ∀ i, bouquetShrink (L.symm v.1) i = 0 → ρ v i = 0 := fun i hi => by
        change bouquetAxis k + _ = 0
        rw [hi, zero_sub, norm_neg, norm_bouquetAxis, inv_one, one_smul, add_neg_cancel]
      exact (bouquetShrink_pair _ hij).imp (h0 i) (h0 j)
  have hρc : Continuous ρ := by
    refine continuous_pi fun i => continuous_const.add ?_
    have h : Continuous fun v : V => bouquetShrink (L.symm v.1) i - bouquetAxis k :=
      ((continuous_bouquetShrink i).comp (L.symm.continuous.comp continuous_subtype_val)).sub
        continuous_const
    exact (h.norm.inv₀ fun v => norm_ne_zero_iff.2 (sub_ne_zero.2 (v.2 i))).smul h
  refine ⟨_, V, hN.preimage L.symm.continuous,
    ⟨fun z => ⟨L z.1, hsub z⟩,
      (L.continuous.comp continuous_subtype_val).subtype_mk _⟩,
    ⟨fun v => ⟨ρ v, hρ v⟩, hρc.subtype_mk _⟩, fun z => Subtype.ext (funext fun i => ?_)⟩
  change bouquetAxis k + ‖bouquetShrink (L.symm (L z.1)) i - bouquetAxis k‖⁻¹ •
    (bouquetShrink (L.symm (L z.1)) i - bouquetAxis k) = z.1 i
  rw [L.symm_apply_apply, bouquetShrink_of_mem z.2, z.2.1 i, inv_one, one_smul,
    add_sub_cancel]

theorem add_bouquetAxis_norm (u : HandleSphere (k + 1)) :
    ‖(u : EuclideanSpace ℝ (Fin (k + 1))) + bouquetAxis k - bouquetAxis k‖ = 1 := by
  rw [add_sub_cancel_right]
  exact mem_sphere_zero_iff_norm.1 u.2

theorem single_mem_bouquetSet (i : Fin r) (u : HandleSphere (k + 1)) :
    Pi.single i ((u : EuclideanSpace ℝ (Fin (k + 1))) + bouquetAxis k) ∈ bouquetSet r k := by
  refine ⟨fun j => ?_, fun a b hab => ?_⟩
  · rcases eq_or_ne j i with rfl | h
    · rw [Pi.single_eq_same]
      exact add_bouquetAxis_norm u
    · rw [Pi.single_eq_of_ne h, zero_sub, norm_neg, norm_bouquetAxis]
  · rcases eq_or_ne a i with rfl | h
    · exact Or.inr (Pi.single_eq_of_ne hab.symm _)
    · exact Or.inl (Pi.single_eq_of_ne h _)

def bouquetInclusion (i : Fin r) : C(HandleSphere (k + 1), SphereBouquet r k) :=
  ⟨fun u => ⟨_, single_mem_bouquetSet i u⟩, by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_single (A := fun _ : Fin r => EuclideanSpace ℝ (Fin (k + 1))) i).comp
      (continuous_subtype_val.add continuous_const)⟩

def bouquetProjection (i : Fin r) : C(SphereBouquet r k, HandleSphere (k + 1)) :=
  ⟨fun z => ⟨z.1 i - bouquetAxis k, mem_sphere_zero_iff_norm.2 (z.2.1 i)⟩,
    Continuous.subtype_mk (((continuous_apply i).comp continuous_subtype_val).sub
      continuous_const) _⟩

def bouquetSouth (k : ℕ) : HandleSphere (k + 1) :=
  ⟨-bouquetAxis k, by rw [mem_sphere_zero_iff_norm, norm_neg, norm_bouquetAxis]⟩

theorem exists_bouquetLift {X : Type*} [TopologicalSpace X]
    (φ : Fin r → C(HandleSphere (k + 1), X)) (y₀ : X) (h : ∀ i, φ i (bouquetSouth k) = y₀) :
    ∃ Φ : C(SphereBouquet r k, X), ∀ i, Φ.comp (bouquetInclusion i) = φ i := by
  classical
  let f : SphereBouquet r k → X := fun z =>
    if hz : ∃ i, z.1 i ≠ 0 then φ hz.choose (bouquetProjection hz.choose z) else y₀
  have hf : ∀ (i : Fin r) (z : SphereBouquet r k), (∀ j, j ≠ i → z.1 j = 0) →
      f z = φ i (bouquetProjection i z) := by
    intro i z hz
    by_cases hz' : ∃ i, z.1 i ≠ 0
    · have hi : hz'.choose = i := by
        by_contra hne
        exact hz'.choose_spec (hz _ hne)
      change dite _ _ _ = _
      rw [dite_eq_left hz', hi]
    · change dite _ _ _ = _
      rw [dite_eq_right hz']
      have e : bouquetProjection i z = bouquetSouth k := by
        refine Subtype.ext ?_
        change z.1 i - bouquetAxis k = -bouquetAxis k
        rw [not_exists_not.1 hz' i, zero_sub]
      rw [e, h]
  let A : Option (Fin r) → Set (SphereBouquet r k) := fun o =>
    Option.elim o {z | ∀ j, z.1 j = 0} fun i => {z | ∀ j, j ≠ i → z.1 j = 0}
  have hA : ∀ o, IsClosed (A o) := by
    intro o
    have hz : ∀ j : Fin r, IsClosed {z : SphereBouquet r k | z.1 j = 0} := fun j =>
      isClosed_eq ((continuous_apply j).comp continuous_subtype_val) continuous_const
    cases o with
    | none =>
      change IsClosed {z : SphereBouquet r k | ∀ j, z.1 j = 0}
      rw [ofPred_forall]
      exact isClosed_iInter hz
    | some i =>
      change IsClosed {z : SphereBouquet r k | ∀ j, j ≠ i → z.1 j = 0}
      rw [ofPred_forall]
      refine isClosed_iInter fun j => ?_
      rw [ofPred_forall]
      exact isClosed_iInter fun _ => hz j
  have hcov : ⋃ o, A o = univ := by
    refine eq_univ_of_forall fun z => mem_iUnion.2 ?_
    by_cases hz : ∃ i, z.1 i ≠ 0
    · obtain ⟨i, hi⟩ := hz
      exact ⟨some i, fun j hj => (z.2.2 i j hj.symm).resolve_left hi⟩
    · exact ⟨none, not_exists_not.1 hz⟩
  have hfc : Continuous f := by
    refine (locallyFinite_of_finite A).continuous hcov hA fun o => ?_
    cases o with
    | none =>
      refine (continuousOn_const (c := y₀)).congr fun z hz => ?_
      change dite _ _ _ = _
      exact dite_eq_right fun ⟨i, hi⟩ => hi (hz i)
    | some i =>
      exact ((φ i).continuous.comp (bouquetProjection i).continuous).continuousOn.congr
        fun z hz => hf i z hz
  refine ⟨⟨f, hfc⟩, fun i => ContinuousMap.ext fun u => ?_⟩
  change f (bouquetInclusion i u) = φ i u
  rw [hf i (bouquetInclusion i u) fun j hj =>
    Pi.single_eq_of_ne (M := fun _ : Fin r => EuclideanSpace ℝ (Fin (k + 1))) hj _]
  refine congrArg (φ i) (Subtype.ext ?_)
  change Pi.single (M := fun _ : Fin r => EuclideanSpace ℝ (Fin (k + 1))) i
    ((u : EuclideanSpace ℝ (Fin (k + 1))) + bouquetAxis k) i - bouquetAxis k = u
  rw [Pi.single_eq_same, add_sub_cancel_right]

def bouquetOpen (J : Finset (Fin r)) : Set (SphereBouquet r k) :=
  {z | ∀ i ∉ J, z.1 i ≠ (2 : ℝ) • bouquetAxis k}

theorem isOpen_bouquetOpen (J : Finset (Fin r)) : IsOpen (bouquetOpen (k := k) J) := by
  have e : bouquetOpen (k := k) J = ⋂ i ∈ (Jᶜ : Finset (Fin r)),
      {z : SphereBouquet r k | z.1 i ≠ (2 : ℝ) • bouquetAxis k} := by
    ext z
    simp only [bouquetOpen, mem_ofPred_eq, mem_iInter, Finset.mem_compl]
  rw [e]
  exact isOpen_biInter_finset fun i _ =>
    isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const

def bouquetArc (t : I) (v : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin (k + 1)) :=
  (1 - (t : ℝ)) • (v - bouquetAxis k) + (t : ℝ) • -bouquetAxis k

def bouquetSlide (t : I) (v : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin (k + 1)) :=
  bouquetAxis k + ‖bouquetArc t v‖⁻¹ • bouquetArc t v

theorem bouquetArc_ne_smul {v : EuclideanSpace ℝ (Fin (k + 1))} (hv : ‖v - bouquetAxis k‖ = 1)
    (hv2 : v ≠ (2 : ℝ) • bouquetAxis k) (t : I) {c : ℝ} (hc : 0 ≤ c) :
    bouquetArc t v ≠ c • bouquetAxis k := by
  intro h
  have h1 : (1 - (t : ℝ)) • (v - bouquetAxis k) = (c + t) • bouquetAxis k := by
    rw [add_smul, ← h, bouquetArc, smul_neg, neg_add_cancel_right]
  have h2 : 1 - (t : ℝ) = c + t := by
    have := congrArg norm h1
    rwa [norm_smul, norm_smul, hv, norm_bouquetAxis, mul_one, mul_one,
      Real.norm_of_nonneg (sub_nonneg.2 t.2.2), Real.norm_of_nonneg (add_nonneg hc t.2.1)] at this
  rw [← h2] at h1
  rcases eq_or_ne (1 - (t : ℝ)) 0 with h0 | h0
  · have := t.2.1
    linarith
  · have h3 := smul_right_injective _ h0 h1
    exact hv2 (by rw [two_smul, ← sub_eq_iff_eq_add.1 h3])

theorem bouquetArc_ne_zero {v : EuclideanSpace ℝ (Fin (k + 1))} (hv : ‖v - bouquetAxis k‖ = 1)
    (hv2 : v ≠ (2 : ℝ) • bouquetAxis k) (t : I) : bouquetArc t v ≠ 0 := by
  have h := bouquetArc_ne_smul hv hv2 t (le_refl 0)
  rwa [zero_smul] at h

theorem bouquetSlide_zero {v : EuclideanSpace ℝ (Fin (k + 1))} (hv : ‖v - bouquetAxis k‖ = 1) :
    bouquetSlide 0 v = v := by
  have e : bouquetArc 0 v = v - bouquetAxis k := by
    rw [bouquetArc, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
  rw [bouquetSlide, e, hv, inv_one, one_smul, add_sub_cancel]

theorem bouquetSlide_of_arc {t : I} {v : EuclideanSpace ℝ (Fin (k + 1))}
    (h : bouquetArc t v = -bouquetAxis k) : bouquetSlide t v = 0 := by
  rw [bouquetSlide, h, norm_neg, norm_bouquetAxis, inv_one, one_smul, add_neg_cancel]

theorem bouquetSlide_one (v : EuclideanSpace ℝ (Fin (k + 1))) : bouquetSlide 1 v = 0 :=
  bouquetSlide_of_arc (by rw [bouquetArc, Set.Icc.coe_one, sub_self, zero_smul, one_smul,
    zero_add])

theorem bouquetSlide_origin (t : I) : bouquetSlide t (0 : EuclideanSpace ℝ (Fin (k + 1))) = 0 :=
  bouquetSlide_of_arc (by
    rw [bouquetArc, zero_sub, ← add_smul, sub_add_cancel, one_smul])

theorem bouquetSlide_ne {v : EuclideanSpace ℝ (Fin (k + 1))} (hv : ‖v - bouquetAxis k‖ = 1)
    (hv2 : v ≠ (2 : ℝ) • bouquetAxis k) (t : I) :
    bouquetSlide t v ≠ (2 : ℝ) • bouquetAxis k := by
  intro h
  have h0 := bouquetArc_ne_zero hv hv2 t
  rw [bouquetSlide, two_smul] at h
  have h1 := add_left_cancel h
  refine bouquetArc_ne_smul hv hv2 t (norm_nonneg (bouquetArc t v)) ?_
  rw [← h1, smul_inv_smul₀ (norm_ne_zero_iff.2 h0)]

theorem norm_bouquetSlide {v : EuclideanSpace ℝ (Fin (k + 1))} (hv : ‖v - bouquetAxis k‖ = 1)
    (hv2 : v ≠ (2 : ℝ) • bouquetAxis k) (t : I) : ‖bouquetSlide t v - bouquetAxis k‖ = 1 := by
  rw [bouquetSlide, add_sub_cancel_left, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (bouquetArc_ne_zero hv hv2 t))]

theorem exists_bouquetDeformation (J : Finset (Fin r)) :
    ∃ H : C(I × bouquetOpen (k := k) J, bouquetOpen (k := k) J),
      (∀ z, H (0, z) = z) ∧ (∀ t z, ∀ i ∈ J, (H (t, z)).1.1 i = z.1.1 i) ∧
        ∀ z, ∀ i ∉ J, (H (1, z)).1.1 i = 0 := by
  classical
  let g : I → bouquetOpen (k := k) J → Fin r → EuclideanSpace ℝ (Fin (k + 1)) :=
    fun t z i => if i ∈ J then z.1.1 i else bouquetSlide t (z.1.1 i)
  have hg : ∀ t z, g t z ∈ bouquetSet r k := by
    intro t z
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · by_cases hi : i ∈ J
      · simp only [g, ite_eq_left hi]
        exact z.1.2.1 i
      · simp only [g, ite_eq_right hi]
        exact norm_bouquetSlide (z.1.2.1 i) (z.2 i hi) t
    · have h0 : ∀ i, z.1.1 i = 0 → g t z i = 0 := fun i hi => by
        by_cases h : i ∈ J
        · simp only [g, ite_eq_left h, hi]
        · simp only [g, ite_eq_right h, hi, bouquetSlide_origin]
      exact (z.1.2.2 i j hij).imp (h0 i) (h0 j)
  have hg' : ∀ t z, (⟨g t z, hg t z⟩ : SphereBouquet r k) ∈ bouquetOpen (k := k) J := by
    intro t z i hi
    change g t z i ≠ _
    simp only [g, ite_eq_right hi]
    exact bouquetSlide_ne (z.1.2.1 i) (z.2 i hi) t
  have hc : Continuous fun p : I × bouquetOpen (k := k) J => g p.1 p.2 := by
    refine continuous_pi fun i => ?_
    have hz : Continuous fun p : I × bouquetOpen (k := k) J => p.2.1.1 i :=
      (continuous_apply i).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    by_cases hi : i ∈ J
    · simp only [g, ite_eq_left hi]
      exact hz
    · simp only [g, ite_eq_right hi]
      have ht : Continuous fun p : I × bouquetOpen (k := k) J => (p.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      have ha : Continuous fun p : I × bouquetOpen (k := k) J => bouquetArc p.1 (p.2.1.1 i) :=
        ((continuous_const.sub ht).smul (hz.sub continuous_const)).add (ht.smul continuous_const)
      exact continuous_const.add ((ha.norm.inv₀ fun p => norm_ne_zero_iff.2
        (bouquetArc_ne_zero (p.2.1.2.1 i) (p.2.2 i hi) p.1)).smul ha)
  refine ⟨⟨fun p => ⟨⟨g p.1 p.2, hg _ _⟩, hg' _ _⟩,
    (hc.subtype_mk _).subtype_mk _⟩, fun z => ?_, fun t z i hi => ?_, fun z i hi => ?_⟩
  · refine Subtype.ext (Subtype.ext (funext fun i => ?_))
    change g 0 z i = z.1.1 i
    by_cases hi : i ∈ J
    · simp only [g, ite_eq_left hi]
    · simp only [g, ite_eq_right hi]
      exact bouquetSlide_zero (z.1.2.1 i)
  · change g t z i = z.1.1 i
    simp only [g, ite_eq_left hi]
  · change g 1 z i = 0
    simp only [g, ite_eq_right hi, bouquetSlide_one]

theorem contractibleSpace_bouquetOpen_empty :
    ContractibleSpace (bouquetOpen (r := r) (k := k) ∅) := by
  obtain ⟨H, h0, -, h1⟩ := exists_bouquetDeformation (r := r) (k := k) ∅
  have hb : bouquetBase r k ∈ bouquetOpen (k := k) ∅ := fun i _ h => by
    have h' : (0 : EuclideanSpace ℝ (Fin (k + 1))) = (2 : ℝ) • bouquetAxis k := h
    have := congrArg norm h'
    rw [norm_zero, norm_smul, norm_bouquetAxis] at this
    norm_num at this
  refine (contractible_iff_id_nullhomotopic _).2 ⟨⟨_, hb⟩, ⟨{
    toContinuousMap := H
    map_zero_left := h0
    map_one_left := fun z => Subtype.ext (Subtype.ext (funext fun i => ?_)) }⟩⟩
  exact h1 z i (Finset.notMem_empty i)

def bouquetAxisInclusion (i : Fin r) : C(HandleSphere (k + 1), bouquetOpen (k := k) {i}) :=
  ⟨fun u => ⟨bouquetInclusion i u, fun j hj h => by
    have h' : Pi.single (M := fun _ : Fin r => EuclideanSpace ℝ (Fin (k + 1))) i
        ((u : EuclideanSpace ℝ (Fin (k + 1))) + bouquetAxis k) j = (2 : ℝ) • bouquetAxis k := h
    rw [Pi.single_eq_of_ne (Finset.notMem_singleton.1 hj)] at h'
    have := congrArg norm h'
    rw [norm_zero, norm_smul, norm_bouquetAxis] at this
    norm_num at this⟩,
    (bouquetInclusion i).continuous.subtype_mk _⟩

def bouquetAxisProjection (i : Fin r) : C(bouquetOpen (r := r) (k := k) {i}, HandleSphere (k + 1)) :=
  (bouquetProjection i).comp ⟨Subtype.val, continuous_subtype_val⟩

theorem bouquetAxisProjection_comp_inclusion (i : Fin r) :
    (bouquetAxisProjection (k := k) i).comp (bouquetAxisInclusion i) = ContinuousMap.id _ := by
  refine ContinuousMap.ext fun u => Subtype.ext ?_
  change Pi.single (M := fun _ : Fin r => EuclideanSpace ℝ (Fin (k + 1))) i
    ((u : EuclideanSpace ℝ (Fin (k + 1))) + bouquetAxis k) i - bouquetAxis k = u
  rw [Pi.single_eq_same, add_sub_cancel_right]

theorem homotopic_bouquetAxisInclusion_comp_projection (i : Fin r) :
    (ContinuousMap.id (bouquetOpen (r := r) (k := k) {i})).Homotopic
      ((bouquetAxisInclusion i).comp (bouquetAxisProjection i)) := by
  obtain ⟨H, h0, hJ, h1⟩ := exists_bouquetDeformation (r := r) (k := k) {i}
  refine ⟨{
    toContinuousMap := H
    map_zero_left := h0
    map_one_left := fun z => Subtype.ext (Subtype.ext (funext fun j => ?_)) }⟩
  change (H (1, z)).1.1 j = Pi.single (M := fun _ : Fin r => EuclideanSpace ℝ (Fin (k + 1))) i
    (z.1.1 i - bouquetAxis k + bouquetAxis k) j
  rw [sub_add_cancel]
  rcases eq_or_ne j i with rfl | hj
  · rw [Pi.single_eq_same]
    exact hJ 1 z j (Finset.mem_singleton_self j)
  · rw [Pi.single_eq_of_ne hj]
    exact h1 z j (Finset.notMem_singleton.2 hj)

theorem bouquetOpen_mono {J K : Finset (Fin r)} (h : J ⊆ K) :
    bouquetOpen (k := k) J ⊆ bouquetOpen K :=
  fun _ hz i hi => hz i fun hJ => hi (h hJ)

theorem bouquetOpen_univ : bouquetOpen (r := r) (k := k) Finset.univ = univ :=
  eq_univ_of_forall fun _ i hi => absurd (Finset.mem_univ i) hi

theorem bouquetOpen_cover (J : Finset (Fin r)) (j : Fin r) :
    bouquetOpen (k := k) (insert j J) ⊆ bouquetOpen J ∪ bouquetOpen {j} := by
  intro z hz
  by_cases h : z.1 j = (2 : ℝ) • bouquetAxis k
  · refine Or.inr fun i hi hc => ?_
    have h0 : z.1 j ≠ 0 := by
      rw [h]
      intro h0
      have := congrArg norm h0
      rw [norm_zero, norm_smul, norm_bouquetAxis] at this
      norm_num at this
    rw [(z.2.2 j i (Finset.notMem_singleton.1 hi).symm).resolve_left h0] at hc
    have := congrArg norm hc
    rw [norm_zero, norm_smul, norm_bouquetAxis] at this
    norm_num at this
  · refine Or.inl fun i hi => ?_
    rcases eq_or_ne i j with rfl | hij
    · exact h
    · exact hz i fun hm => (Finset.mem_insert.1 hm).elim hij hi

theorem bouquetOpen_inter {J : Finset (Fin r)} {j : Fin r} (hj : j ∉ J) :
    bouquetOpen (k := k) J ∩ bouquetOpen {j} = bouquetOpen ∅ := by
  refine Subset.antisymm (fun z hz i _ => ?_) (subset_inter
    (bouquetOpen_mono (Finset.empty_subset _)) (bouquetOpen_mono (Finset.empty_subset _)))
  rcases eq_or_ne i j with rfl | hij
  · exact hz.1 i hj
  · exact hz.2 i (Finset.notMem_singleton.2 hij)

def subsetHomeomorph {X : Type*} [TopologicalSpace X] {A B : Set X} (h : A ⊆ B) :
    (Subtype.val ⁻¹' A : Set B) ≃ₜ A where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x := ⟨⟨x.1, h x.2⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

theorem simplyConnectedSpace_bouquetOpen (hk : 2 ≤ k) (J : Finset (Fin r)) :
    SimplyConnectedSpace (bouquetOpen (k := k) J) := by
  induction J using Finset.induction_on with
  | empty =>
    have := contractibleSpace_bouquetOpen_empty (r := r) (k := k)
    infer_instance
  | insert j J hj ih =>
    let X := bouquetOpen (k := k) (insert j J)
    let U : Set X := Subtype.val ⁻¹' bouquetOpen J
    let V : Set X := Subtype.val ⁻¹' bouquetOpen {j}
    have hJ : bouquetOpen (k := k) J ⊆ bouquetOpen (insert j J) :=
      bouquetOpen_mono (Finset.subset_insert _ _)
    have hjs : bouquetOpen (k := k) {j} ⊆ bouquetOpen (insert j J) :=
      bouquetOpen_mono (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))
    have hU : IsOpen U := (isOpen_bouquetOpen _).preimage continuous_subtype_val
    have hV : IsOpen V := (isOpen_bouquetOpen _).preimage continuous_subtype_val
    have hc : U ∪ V = univ := eq_univ_of_forall fun x => bouquetOpen_cover J j x.2
    have : SimplyConnectedSpace U := (subsetHomeomorph hJ).toHomotopyEquiv.simplyConnectedSpace
    have : SimplyConnectedSpace V := by
      have : PathConnectedSpace (HandleSphere (k + 1)) :=
        isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
          (by
            rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
            exact_mod_cast (by omega : 1 < k + 1)) 0 zero_le_one)
      have : SimplyConnectedSpace (HandleSphere (k + 1)) :=
        SmoothCobordism.Slide.simplyConnectedSpace_sphere
          (by rw [finrank_euclideanSpace_fin]; omega)
      have e : ContinuousMap.HomotopyEquiv (bouquetOpen (k := k) {j}) (HandleSphere (k + 1)) :=
        { toFun := bouquetAxisProjection j
          invFun := bouquetAxisInclusion j
          left_inv := (homotopic_bouquetAxisInclusion_comp_projection j).symm
          right_inv := by rw [bouquetAxisProjection_comp_inclusion] }
      have : SimplyConnectedSpace (bouquetOpen (k := k) {j}) := e.simplyConnectedSpace
      exact (subsetHomeomorph hjs).toHomotopyEquiv.simplyConnectedSpace
    have : PathConnectedSpace (U ∩ V : Set X) := by
      have h : PathConnectedSpace (bouquetOpen (r := r) (k := k) ∅) := by
        have := contractibleSpace_bouquetOpen_empty (r := r) (k := k)
        infer_instance
      let e : (U ∩ V : Set X) ≃ₜ bouquetOpen (r := r) (k := k) ∅ :=
        { toFun := fun x => ⟨x.1.1, (bouquetOpen_inter hj).le x.2⟩
          invFun := fun x => ⟨⟨x.1, hJ ((bouquetOpen_inter hj).ge x.2).1⟩,
            (bouquetOpen_inter hj).ge x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := Continuous.subtype_mk
            (continuous_subtype_val.comp continuous_subtype_val) _
          continuous_invFun :=
            (continuous_subtype_val.subtype_mk _).subtype_mk _ }
      exact e.symm.surjective.pathConnectedSpace e.symm.continuous
    exact OAI.Topology.HomologySphere.simplyConnected_union hU hV hc

theorem simplyConnectedSpace_sphereBouquet (hk : 2 ≤ k) :
    SimplyConnectedSpace (SphereBouquet r k) := by
  have := simplyConnectedSpace_bouquetOpen (r := r) hk Finset.univ
  exact ((Homeomorph.setCongr bouquetOpen_univ).trans
    (Homeomorph.Set.univ _)).symm.toHomotopyEquiv.simplyConnectedSpace

theorem exists_sum_bouquetInclusion (p : ℕ) (x : Homology ℤ (SphereBouquet r k) (p + 2)) :
    ∃ c : Fin r → Homology ℤ (HandleSphere (k + 1)) (p + 2),
      x = ∑ i, Homology.map ℤ (bouquetInclusion i) (p + 2) (c i) := by
  classical
  have key : ∀ (J : Finset (Fin r)) (y : Homology ℤ (bouquetOpen (k := k) J) (p + 2)),
      ∃ c : Fin r → Homology ℤ (HandleSphere (k + 1)) (p + 2),
        Homology.map ℤ (Chains.inclusion (bouquetOpen (k := k) J)) (p + 2) y =
          ∑ i, Homology.map ℤ (bouquetInclusion i) (p + 2) (c i) := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      intro y
      have := contractibleSpace_bouquetOpen_empty (r := r) (k := k)
      have := subsingleton_of_contractible ℤ (X := bouquetOpen (r := r) (k := k) ∅) (p + 1)
      refine ⟨0, ?_⟩
      rw [Subsingleton.elim y 0, map_zero]
      exact (Finset.sum_eq_zero fun i _ =>
        map_zero (Homology.map ℤ (bouquetInclusion i) (p + 2))).symm
    | insert j J hj ih =>
      intro y
      let X := bouquetOpen (k := k) (insert j J)
      let U : Set X := Subtype.val ⁻¹' bouquetOpen J
      let V : Set X := Subtype.val ⁻¹' bouquetOpen {j}
      have hJ : bouquetOpen (k := k) J ⊆ bouquetOpen (insert j J) :=
        bouquetOpen_mono (Finset.subset_insert _ _)
      have hjs : bouquetOpen (k := k) {j} ⊆ bouquetOpen (insert j J) :=
        bouquetOpen_mono (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))
      have hU : IsOpen U := (isOpen_bouquetOpen _).preimage continuous_subtype_val
      have hV : IsOpen V := (isOpen_bouquetOpen _).preimage continuous_subtype_val
      have hc : U ∪ V = univ := eq_univ_of_forall fun x => bouquetOpen_cover J j x.2
      have : Subsingleton (Homology ℤ (Subtype.val ⁻¹' V : Set U) (p + 1)) := by
        have := contractibleSpace_bouquetOpen_empty (r := r) (k := k)
        have := subsingleton_of_contractible ℤ (X := bouquetOpen (r := r) (k := k) ∅) p
        let e : (Subtype.val ⁻¹' V : Set U) ≃ₜ bouquetOpen (r := r) (k := k) ∅ :=
          { toFun := fun x => ⟨x.1.1.1, (bouquetOpen_inter hj).le ⟨x.1.2, x.2⟩⟩
            invFun := fun x => ⟨⟨⟨x.1, hJ ((bouquetOpen_inter hj).ge x.2).1⟩,
              ((bouquetOpen_inter hj).ge x.2).1⟩, ((bouquetOpen_inter hj).ge x.2).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp
              (continuous_subtype_val.comp continuous_subtype_val)) _
            continuous_invFun :=
              ((continuous_subtype_val.subtype_mk _).subtype_mk _).subtype_mk _ }
        exact ⟨fun a b => (injective_homology_of_homeomorph e.symm (p + 1))
          (Subsingleton.elim _ _)⟩
      obtain ⟨a, b, hab⟩ := exists_add_of_cover hU hV hc (p + 1) y
      let eU := subsetHomeomorph hJ
      let eV := subsetHomeomorph hjs
      obtain ⟨c, hc'⟩ := ih (Homology.map ℤ (eU : C(U, bouquetOpen (k := k) J)) (p + 2) a)
      let b' := Homology.map ℤ (eV : C(V, bouquetOpen (k := k) {j})) (p + 2) b
      let d := Homology.map ℤ (bouquetAxisProjection (r := r) (k := k) j) (p + 2) b'
      refine ⟨c + Pi.single j d, ?_⟩
      have hsplit : ∑ i, Homology.map ℤ (bouquetInclusion (k := k) i) (p + 2)
          ((c + Pi.single j d : Fin r → _) i) =
          ∑ i, Homology.map ℤ (bouquetInclusion (k := k) i) (p + 2) (c i) +
            Homology.map ℤ (bouquetInclusion (k := k) j) (p + 2) d := by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
        congr 1
        refine (Finset.sum_eq_single j (fun i _ hi => ?_)
          (fun h => absurd (Finset.mem_univ j) h)).trans ?_
        · rw [Pi.single_eq_of_ne hi, map_zero]
        · rw [Pi.single_eq_same]
      rw [hsplit, ← hab, map_add, ← hc']
      congr 1
      · rw [← LinearMap.comp_apply, ← Homology.map_comp, ← LinearMap.comp_apply,
          ← Homology.map_comp]
        rfl
      · have hb' : Homology.map ℤ (bouquetAxisInclusion (r := r) (k := k) j) (p + 2) d = b' := by
          rw [← LinearMap.comp_apply, ← Homology.map_comp,
            ← Homology.map_eq_of_homotopic ℤ (homotopic_bouquetAxisInclusion_comp_projection j),
            Homology.map_id, LinearMap.id_apply]
        have e : bouquetInclusion (r := r) (k := k) j =
            (Chains.inclusion (bouquetOpen (k := k) {j})).comp (bouquetAxisInclusion j) := rfl
        rw [e, Homology.map_comp, LinearMap.comp_apply, hb']
        change _ = Homology.map ℤ (Chains.inclusion (bouquetOpen (k := k) {j})) (p + 2) b'
        rw [← LinearMap.comp_apply, ← Homology.map_comp, ← LinearMap.comp_apply,
          ← Homology.map_comp]
        rfl
  let f : C(SphereBouquet r k, bouquetOpen (r := r) (k := k) Finset.univ) :=
    ⟨fun z => ⟨z, bouquetOpen_univ.ge (mem_univ z)⟩, continuous_id.subtype_mk _⟩
  obtain ⟨c, hc⟩ := key Finset.univ (Homology.map ℤ f (p + 2) x)
  refine ⟨c, Eq.trans ?_ hc⟩
  rw [← LinearMap.comp_apply, ← Homology.map_comp,
    show (Chains.inclusion (bouquetOpen (r := r) (k := k) Finset.univ)).comp f =
      ContinuousMap.id _ from rfl, Homology.map_id, LinearMap.id_apply]

end Novikov.HomotopySphere.EvenSurgery
