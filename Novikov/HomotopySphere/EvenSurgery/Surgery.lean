module

public import Novikov.HomotopySphere.EvenSurgery.Parallelizable
public import Novikov.HomotopySphere.EvenSurgery.Naturality
public import Novikov.HomotopySphere.EvenSurgery.Disjoint
public import Novikov.HomotopySphere.EvenSurgery.FundamentalChain
public import Novikov.HomotopySphere.EvenSurgery.Contractible
public import Novikov.HomotopySphere.EvenSurgery.FramedTube
public import Novikov.HomotopySphere.OddSurgery.Finiteness
public import Novikov.HomotopySphere.OddSurgery.Connectivity
public import Novikov.WallSurgery.Normal.Surgery

@[expose] public section

noncomputable section

open Set Function Metric Topology unitInterval TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.LefschetzDuality
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (CompactManifold BoundaryParametrization SurgeryTube Surgery HandleSphere
  openUnitBall)
open OddSurgery (IsConnectedBelow surgeryCore isOpenEmbedding_surgeryCore)

universe u

def homotopyEquivOfDeformation {X : Type u} [TopologicalSpace X] (A : Set X) (H : C(I × X, X))
    (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, H (1, x) ∈ A) (hA : ∀ t x, x ∈ A → H (t, x) ∈ A) :
    ContinuousMap.HomotopyEquiv A X where
  toFun := Chains.inclusion A
  invFun := ⟨fun x => ⟨H (1, x), h1 x⟩,
    (H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  left_inv := ContinuousMap.Homotopic.symm ⟨{
    toFun := fun p => ⟨H (p.1, p.2.1), hA p.1 p.2.1 p.2.2⟩
    continuous_toFun := (H.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left := fun x => Subtype.ext (h0 x.1)
    map_one_left := fun _ => rfl }⟩
  right_inv := ContinuousMap.Homotopic.symm ⟨{
    toContinuousMap := H
    map_zero_left := h0
    map_one_left := fun _ => rfl }⟩

theorem bijective_map_homotopyEquiv {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) : Bijective (Homology.map ℤ e.toFun n) := by
  obtain ⟨H⟩ := e.left_inv
  obtain ⟨H'⟩ := e.right_inv
  exact ⟨OddSurgery.injective_of_retraction e.toFun e.invFun ⟨H⟩ n,
    OddSurgery.surjective_of_section e.toFun e.invFun ⟨H'⟩ n⟩

section Tube

variable {d q m : ℕ} {V : CompactManifold.{u} (manifoldModel d)} (T : SurgeryTube V q m)

theorem tube_cover : range (T.toFun) ∪ (T.complement : Set V) = univ := by
  refine eq_univ_of_forall fun x => ?_
  by_cases hx : x ∈ T.core
  · obtain ⟨a, rfl⟩ := hx
    exact Or.inl ⟨(a, 0), rfl⟩
  · exact Or.inr hx

theorem tube_mem_complement (p : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) :
    T.toFun p ∈ T.complement ↔ p.2 ≠ 0 := by
  refine not_congr ⟨fun ⟨a, ha⟩ => ?_, fun h => ⟨p.1, ?_⟩⟩
  · exact (congrArg Prod.snd (T.isSmoothOpenEmbedding.isOpenEmbedding.injective ha)).symm
  · exact congrArg T.toFun (Prod.ext rfl h.symm)

theorem tube_isInteriorPoint (p : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) :
    (manifoldModel d).IsInteriorPoint (T.toFun p) :=
  ((T.isSmoothOpenEmbedding.isLocalDiffeomorph p).isInteriorPoint_iff (by simp)).1
    BoundarylessManifold.isInteriorPoint

theorem bijective_inclusion_compl_closedTube {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    Bijective (Homology.map ℤ (Chains.inclusion
      (Subtype.val ⁻¹' (T.toFun '' (univ ×ˢ closedBall 0 R))ᶜ : Set T.complement)) n) := by
  have hTo := T.isSmoothOpenEmbedding.isOpenEmbedding
  rcases isEmpty_or_nonempty (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) with he | hne
  · refine bijective_map_homotopyEquiv (homotopyEquivOfDeformation _ ⟨fun p => p.2, continuous_snd⟩
      (fun _ => rfl) (fun x => ?_) (fun _ _ h => h)) n
    rintro ⟨a, -⟩
    exact he.false a
  set f : I × (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) →
      HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) := fun w =>
    (w.2.1, ((1 - (w.1 : ℝ)) + (w.1 : ℝ) * (max ‖w.2.2‖ (R + 1) / ‖w.2.2‖)) • w.2.2) with hf
  have hfac (t : I) {v : EuclideanSpace ℝ (Fin (m + 1))} (hv : v ≠ 0) :
      1 ≤ (1 - (t : ℝ)) + (t : ℝ) * (max ‖v‖ (R + 1) / ‖v‖) := by
    have h1 : 1 ≤ max ‖v‖ (R + 1) / ‖v‖ :=
      (one_le_div (norm_pos_iff.2 hv)).2 (le_max_left _ _)
    have := mul_le_mul_of_nonneg_left h1 t.2.1
    linarith
  have hfid (t : I) (p : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)))
      (hp : R + 2 < ‖p.2‖) : f (t, p) = p := by
    refine Prod.ext rfl ?_
    change ((1 - (t : ℝ)) + (t : ℝ) * (max ‖p.2‖ (R + 1) / ‖p.2‖)) • p.2 = p.2
    rw [max_eq_left (by linarith), div_self (by linarith : (0 : ℝ) < ‖p.2‖).ne', mul_one,
      sub_add_cancel, one_smul]
  let G : I × V → V := fun w => extend T.toFun (fun p => T.toFun (f (w.1, p))) id w.2
  have hGin (t : I) (p) : G (t, T.toFun p) = T.toFun (f (t, p)) :=
    hTo.injective.extend_apply _ _ _
  have hGout (t : I) (x : V) (hx : x ∉ range T.toFun) : G (t, x) = x := extend_apply' _ _ _ hx
  have hGfar (t : I) (x : V) (hx : x ∉ T.toFun '' (univ ×ˢ closedBall 0 (R + 2))) :
      G (t, x) = x := by
    by_cases h : x ∈ range T.toFun
    · obtain ⟨p, rfl⟩ := h
      rw [hGin, hfid]
      by_contra hp
      exact hx ⟨p, ⟨mem_univ _, mem_closedBall_zero_iff.2 (not_lt.1 hp)⟩, rfl⟩
    · exact hGout t x h
  have hcl : IsClosed (T.toFun '' (univ ×ˢ closedBall 0 (R + 2))) :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image hTo.continuous).isClosed
  have hmem (t : I) (x : V) (hx : x ∈ T.complement) : G (t, x) ∈ T.complement := by
    by_cases h : x ∈ range T.toFun
    · obtain ⟨p, rfl⟩ := h
      have hp := (tube_mem_complement T p).1 hx
      rw [hGin, tube_mem_complement]
      exact smul_ne_zero (zero_lt_one.trans_le (hfac t hp)).ne' hp
    · rwa [hGout t x h]
  have hGc : ContinuousOn G {w | w.2 ∈ T.complement} := by
    intro w hw
    refine ContinuousAt.continuousWithinAt ?_
    by_cases h : w.2 ∈ range T.toFun
    · obtain ⟨p, hp⟩ := h
      have hp0 : p.2 ≠ 0 := (tube_mem_complement T p).1 (hp ▸ hw)
      have hmap : IsOpenEmbedding (Prod.map (id : I → I) T.toFun) :=
        IsOpenEmbedding.id.prodMap hTo
      have e : w = Prod.map id T.toFun (w.1, p) := Prod.ext rfl hp.symm
      rw [e, ← hmap.continuousAt_iff]
      have e' : G ∘ Prod.map id T.toFun = T.toFun ∘ f := funext fun z => hGin _ _
      rw [e']
      refine hTo.continuous.continuousAt.comp ((continuous_fst.comp continuous_snd).continuousAt.prodMk
        ?_)
      have hv : ContinuousAt (fun z : I × (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) =>
          z.2.2) (w.1, p) := (continuous_snd.comp continuous_snd).continuousAt
      have ht : ContinuousAt (fun z : I × (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) =>
          (z.1 : ℝ)) (w.1, p) := (continuous_subtype_val.comp continuous_fst).continuousAt
      exact ((continuousAt_const.sub ht).add (ht.mul
        ((hv.norm.max continuousAt_const).div hv.norm (norm_ne_zero_iff.2 hp0)))).smul hv
    · have hfar : ∀ᶠ z : I × V in 𝓝 w, G z = z.2 := by
        have : w.2 ∉ T.toFun '' (univ ×ˢ closedBall 0 (R + 2)) := fun h' =>
          h (image_subset_range _ _ h')
        filter_upwards [(hcl.isOpen_compl.preimage continuous_snd).mem_nhds this] with z hz
        exact hGfar z.1 z.2 hz
      exact continuous_snd.continuousAt.congr (hfar.mono fun _ e => e.symm)
  let H : C(I × T.complement, T.complement) :=
    ⟨fun w => ⟨G (w.1, w.2.1), hmem _ _ w.2.2⟩,
      (hGc.comp_continuous (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
        fun w => w.2.2).subtype_mk _⟩
  refine bijective_map_homotopyEquiv (homotopyEquivOfDeformation _ H (fun x => Subtype.ext ?_)
    (fun x => ?_) (fun t x hx => ?_)) n
  · change G (0, x.1) = x.1
    by_cases h : x.1 ∈ range T.toFun
    · obtain ⟨p, hp⟩ := h
      rw [← hp, hGin]
      refine congrArg T.toFun (Prod.ext rfl ?_)
      change ((1 - (0 : ℝ)) + (0 : ℝ) * (max ‖p.2‖ (R + 1) / ‖p.2‖)) • p.2 = p.2
      rw [sub_zero, zero_mul, add_zero, one_smul]
    · exact hGout _ _ h
  · change G (1, x.1) ∉ T.toFun '' (univ ×ˢ closedBall 0 R)
    by_cases h : x.1 ∈ range T.toFun
    · obtain ⟨p, hp⟩ := h
      have hp0 : p.2 ≠ 0 := (tube_mem_complement T p).1 (hp ▸ x.2)
      rw [← hp, hGin]
      rintro ⟨z, ⟨-, hz⟩, hzp⟩
      have e := congrArg Prod.snd (hTo.injective hzp)
      rw [mem_closedBall_zero_iff, e] at hz
      change ‖((1 - (1 : ℝ)) + (1 : ℝ) * (max ‖p.2‖ (R + 1) / ‖p.2‖)) • p.2‖ ≤ R at hz
      rw [sub_self, zero_add, one_mul, norm_smul, Real.norm_of_nonneg (div_nonneg
        ((norm_nonneg _).trans (le_max_left _ _)) (norm_nonneg _)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 hp0)] at hz
      linarith [le_max_right ‖p.2‖ (R + 1)]
    · rw [hGout _ _ h]
      exact fun h' => h (image_subset_range _ _ h')
  · change G (t, x.1) ∉ T.toFun '' (univ ×ˢ closedBall 0 R)
    by_cases h : x.1 ∈ range T.toFun
    · obtain ⟨p, hp⟩ := h
      have hp0 : p.2 ≠ 0 := (tube_mem_complement T p).1 (hp ▸ x.2)
      have hpR : R < ‖p.2‖ := by
        by_contra hc
        exact hx ⟨p, ⟨mem_univ _, mem_closedBall_zero_iff.2 (not_lt.1 hc)⟩, hp⟩
      rw [← hp, hGin]
      rintro ⟨z, ⟨-, hz⟩, hzp⟩
      have e := congrArg Prod.snd (hTo.injective hzp)
      rw [mem_closedBall_zero_iff, e] at hz
      change ‖((1 - (t : ℝ)) + (t : ℝ) * (max ‖p.2‖ (R + 1) / ‖p.2‖)) • p.2‖ ≤ R at hz
      rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans (hfac t hp0))] at hz
      exact absurd hz (not_le.2 (hpR.trans_le (le_mul_of_one_le_left (norm_nonneg _) (hfac t hp0))))
    · rw [hGout _ _ h]
      exact fun h' => h (image_subset_range _ _ h')

end Tube

theorem exists_generator_of_dual {Y : Type u} [TopologicalSpace Y] (X : Set Y) (A : Set X)
    (hA : ∀ n, Bijective (Homology.map ℤ (Chains.inclusion A) n)) (m : ℕ)
    (hc : IsAddCyclic ((Relative.complex ℤ X).Homology (m + 1)))
    (Φ : LefschetzDuality.Cochain ℤ Y (m + 1)) (hΦ : coboundary ℤ (m + 1) Φ = 0)
    (hΦA : ∀ a : Chains ℤ A (m + 1),
      Φ (push ℤ (Chains.inclusion X) (m + 1) (push ℤ (Chains.inclusion A) (m + 1) a)) = 0)
    (μ : Chains ℤ Y (m + 1)) (hμ : Chains.boundary ℤ m μ = 0) (h1 : Φ μ = 1) :
    (∀ x : Chains ℤ X (m + 1), Chains.boundary ℤ m x = 0 →
      Φ (push ℤ (Chains.inclusion X) (m + 1) x) = 0) ∧
    (∀ y : Chains ℤ Y (m + 1), Chains.boundary ℤ m y = 0 → Φ y = 0 →
      ∃ x : Chains ℤ X (m + 1), Chains.boundary ℤ m x = 0 ∧
        ∃ w, y - push ℤ (Chains.inclusion X) (m + 1) x = Chains.boundary ℤ (m + 1) w) ∧
    ∀ z : Chains ℤ X m, (∃ b, Chains.boundary ℤ m b = push ℤ (Chains.inclusion X) m z) →
      ∃ b₀, Chains.boundary ℤ m b₀ = z := by
  set ι := Chains.inclusion X with hι
  set α := Chains.inclusion A with hα
  have hιi (j : ℕ) : Injective (push ℤ ι j) := injective_push ℤ ι Subtype.val_injective j
  have hΦd (w : Chains ℤ Y (m + 2)) : Φ (Chains.boundary ℤ (m + 1) w) = 0 :=
    LinearMap.congr_fun hΦ w
  have surj (j : ℕ) (x : Chains ℤ X j) (hx : x ∈ (singularComplex ℤ X).cycles j) :
      ∃ (a : Chains ℤ A j) (_ : a ∈ (singularComplex ℤ A).cycles j) (b : Chains ℤ X (j + 1)),
        x = push ℤ α j a + Chains.boundary ℤ j b := by
    obtain ⟨u, hu⟩ := (hA j).2 ((singularComplex ℤ X).cycleClass x hx)
    obtain ⟨a, ha, rfl⟩ := (singularComplex ℤ A).exists_representative j u
    have e : Homology.map ℤ α j ((singularComplex ℤ A).cycleClass a ha) =
        (singularComplex ℤ X).cycleClass _ ((inducedMap ℤ α).maps_cycles ha) :=
      (inducedMap ℤ α).homologyMap_cycleClass ha
    obtain ⟨b, hb⟩ := ((singularComplex ℤ X).cycleClass_eq_iff hx _).1 (hu.symm.trans e)
    refine ⟨a, ha, b, ?_⟩
    have hb' : Chains.boundary ℤ j b = x - push ℤ α j a := hb
    rw [hb']
    abel
  have inj (j : ℕ) (a : Chains ℤ A j) (ha : a ∈ (singularComplex ℤ A).cycles j)
      (b : Chains ℤ X (j + 1)) (hb : push ℤ α j a = Chains.boundary ℤ j b) :
      ∃ a₁ : Chains ℤ A (j + 1), Chains.boundary ℤ j a₁ = a := by
    have h0 : Homology.map ℤ α j ((singularComplex ℤ A).cycleClass a ha) =
        Homology.map ℤ α j 0 := by
      rw [map_zero]
      refine ((inducedMap ℤ α).homologyMap_cycleClass ha).trans ?_
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨b, hb.symm⟩
    exact (Submodule.Quotient.mk_eq_zero ((singularComplex ℤ A).boundariesInCycles j)).1
      ((hA j).1 h0)
  have hcyc (x : Chains ℤ X (m + 1)) (hx : Chains.boundary ℤ m x = 0) : Φ (push ℤ ι (m + 1) x) = 0 := by
    obtain ⟨a, -, b, e⟩ := surj (m + 1) x (((singularComplex ℤ X).mem_cycles_succ m x).2 hx)
    rw [e, map_add, map_add, hΦA, push_boundary, hΦd, add_zero]
  have hmemX (j : ℕ) (x : Chains ℤ X j) : push ℤ ι j x ∈ supportedIn ℤ X j :=
    push_inclusion_mem ℤ X x
  have hrel (j : ℕ) (c : Chains ℤ Y (j + 1)) (hc : Chains.boundary ℤ j c ∈ supportedIn ℤ X j) :
      (supportedComplex ℤ X).projection.f (j + 1) c ∈ (Relative.complex ℤ X).cycles (j + 1) :=
    (supportedComplex ℤ X).projection_mem_cycles.2 hc
  obtain ⟨e, he⟩ := hc.exists_generator
  obtain ⟨q, hq, hqe⟩ := (Relative.complex ℤ X).exists_representative (m + 1) e
  obtain ⟨c₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  let c : Chains ℤ Y (m + 1) := c₁
  have hcX : Chains.boundary ℤ m c ∈ supportedIn ℤ X m :=
    (supportedComplex ℤ X).projection_mem_cycles.1 hq
  rw [← range_push_inclusion] at hcX
  obtain ⟨c₀, hc₀⟩ := hcX
  have hc₀c : c₀ ∈ (singularComplex ℤ X).cycles m := by
    cases m with
    | zero => exact Complex.mem_cycles_zero _ _
    | succ i =>
      refine ((singularComplex ℤ X).mem_cycles_succ i c₀).2 (hιi i ?_)
      change push ℤ ι i (Chains.boundary ℤ i c₀) = push ℤ ι i 0
      rw [map_zero, push_boundary, hc₀]
      exact (singularComplex ℤ Y).d_sq i c
  obtain ⟨n₀, hn₀, b, hb⟩ := surj m c₀ hc₀c
  set c' : Chains ℤ Y (m + 1) := c - push ℤ ι (m + 1) b with hc'
  have hc'd : Chains.boundary ℤ m c' = push ℤ ι m (push ℤ α m n₀) := by
    rw [hc', map_sub, ← hc₀, ← push_boundary, ← map_sub]
    exact congrArg _ (sub_eq_of_eq_add hb)
  have hc'r := hrel m c' (by rw [hc'd]; exact hmemX _ _)
  have hcls : (Relative.complex ℤ X).cycleClass _ hc'r = e := by
    rw [← hqe]
    refine congrArg (Submodule.Quotient.mk (p := (Relative.complex ℤ X).boundariesInCycles (m + 1)))
      (Subtype.ext ((Submodule.Quotient.eq _).2 ?_))
    change c' - c ∈ supportedIn ℤ X (m + 1)
    rw [hc', sub_sub_cancel_left]
    exact neg_mem (hmemX _ _)
  clear_value c'
  have decomp (y : Chains ℤ Y (m + 1)) (hy : Chains.boundary ℤ m y ∈ supportedIn ℤ X m) :
      ∃ a : ℤ, ∃ w x, y - a • c' - Chains.boundary ℤ (m + 1) w = push ℤ ι (m + 1) x := by
    obtain ⟨a, ha⟩ := AddSubgroup.mem_zmultiples_iff.1
      (he ((Relative.complex ℤ X).cycleClass _ (hrel m y hy)))
    have har := hrel m (a • c') (by
      rw [map_zsmul]
      exact zsmul_mem (by rw [hc'd]; exact hmemX _ _) a)
    have h : (Relative.complex ℤ X).cycleClass _ (hrel m y hy) =
        (Relative.complex ℤ X).cycleClass _ har := by
      rw [← ha, ← hcls]
      exact (Submodule.Quotient.mk_smul _ _ _).symm.trans (congrArg Submodule.Quotient.mk
        (Subtype.ext (map_zsmul ((supportedComplex ℤ X).projection.f (m + 1)) a c').symm))
    obtain ⟨w, hw⟩ := exists_boundary_of_relative_cycleClass_eq X m y (a • c') _ _ h
    rw [← range_push_inclusion] at hw
    obtain ⟨x, hx⟩ := hw
    exact ⟨a, w, x, hx.symm⟩
  have hbd (x : Chains ℤ X (m + 1)) (hx : Chains.boundary ℤ m x ∈
      LinearMap.range ((push ℤ α m))) (a : Chains ℤ A m) (ha : Chains.boundary ℤ m x = push ℤ α m a)
      (hac : a ∈ (singularComplex ℤ A).cycles m) : Φ (push ℤ ι (m + 1) x) = 0 := by
    obtain ⟨a₁, ha₁⟩ := inj m a hac x ha.symm
    have h0 := hcyc (x - push ℤ α (m + 1) a₁) (by
      rw [map_sub, ← push_boundary, ha₁, ha, sub_self])
    rwa [map_sub, map_sub, hΦA, sub_zero] at h0
  have hΦc (a : ℤ) (w : Chains ℤ Y (m + 2)) (x : Chains ℤ X (m + 1))
      (y : Chains ℤ Y (m + 1)) (e : y - a • c' - Chains.boundary ℤ (m + 1) w = push ℤ ι (m + 1) x) :
      Φ y = a * Φ c' + Φ (push ℤ ι (m + 1) x) := by
    rw [← e, map_sub, map_sub, map_zsmul, hΦd, sub_zero, smul_eq_mul]
    ring
  obtain ⟨d, w, x, hdx⟩ := decomp μ (by rw [hμ]; exact zero_mem _)
  have hx0 : Φ (push ℤ ι (m + 1) x) = 0 := by
    have hxd : Chains.boundary ℤ m x = push ℤ α m (-d • n₀) := by
      refine hιi m ?_
      rw [push_boundary, ← hdx, map_sub, map_sub, map_zsmul, hμ, hc'd]
      have h2 : Chains.boundary ℤ m (Chains.boundary ℤ (m + 1) w) = 0 :=
        (singularComplex ℤ Y).d_sq m w
      rw [h2, sub_zero, zero_sub, map_zsmul, map_zsmul, neg_smul]
    exact hbd x ⟨_, hxd.symm⟩ _ hxd (zsmul_mem hn₀ (-d))
  have hd : d * Φ c' = 1 := by
    rw [← h1, hΦc d w x μ hdx, hx0, add_zero]
  have hd2 : d * d = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hd with h | h <;> rw [h] <;> norm_num
  have main (y : Chains ℤ Y (m + 1)) (hy : Chains.boundary ℤ m y ∈ supportedIn ℤ X m) :
      ∃ a : ℤ, ∃ w x, y - a • μ - Chains.boundary ℤ (m + 1) w = push ℤ ι (m + 1) x := by
    obtain ⟨a, w', x', h'⟩ := decomp y hy
    refine ⟨a * d, w' - (a * d) • w, x' - (a * d) • x, ?_⟩
    have e : c' = d • (μ - Chains.boundary ℤ (m + 1) w - push ℤ ι (m + 1) x) := by
      have : μ - Chains.boundary ℤ (m + 1) w - push ℤ ι (m + 1) x = d • c' := by
        rw [← hdx]
        abel
      rw [this, smul_smul, hd2, one_smul]
    rw [e] at h'
    rw [map_sub (push ℤ ι (m + 1)), map_zsmul (push ℤ ι (m + 1)), ← h',
      map_sub (Chains.boundary ℤ (m + 1)), map_zsmul (Chains.boundary ℤ (m + 1))]
    module
  refine ⟨hcyc, fun y hy h0 => ?_, fun z ⟨b₁, hb₁⟩ => ?_⟩
  · obtain ⟨a, w', x', h'⟩ := main y (by rw [hy]; exact zero_mem _)
    have hx' : Chains.boundary ℤ m x' = 0 := by
      refine hιi m ?_
      have h2 : Chains.boundary ℤ m (Chains.boundary ℤ (m + 1) w') = 0 :=
        (singularComplex ℤ Y).d_sq m w'
      rw [map_zero, push_boundary, ← h', map_sub, map_sub, map_zsmul, hy, hμ, h2, smul_zero,
        sub_zero, sub_zero]
    have ha : a = 0 := by
      have e := congrArg Φ h'
      rw [map_sub, map_sub, map_zsmul, h1, h0, hΦd, sub_zero, zero_sub, smul_eq_mul, mul_one,
        hcyc x' hx'] at e
      exact neg_eq_zero.1 e
    refine ⟨x', hx', w', ?_⟩
    rw [← h', ha, zero_smul, sub_zero]
    abel
  · have hb₁X : Chains.boundary ℤ m b₁ ∈ supportedIn ℤ X m := by
      rw [hb₁]
      exact hmemX _ _
    obtain ⟨a, w', x', h'⟩ := main b₁ hb₁X
    refine ⟨x', hιi m ?_⟩
    have h2 : Chains.boundary ℤ m (Chains.boundary ℤ (m + 1) w') = 0 :=
      (singularComplex ℤ Y).d_sq m w'
    rw [push_boundary, ← h', map_sub, map_sub, map_zsmul, hμ, h2, smul_zero, sub_zero, sub_zero,
      hb₁]

theorem injective_inclusion_of_subsingleton_pair {Y : Type u} [TopologicalSpace Y] (U : Set Y)
    (i : ℕ) [Subsingleton ((Relative.complex ℤ U).Homology (i + 1))] :
    Injective (Homology.map ℤ (Chains.inclusion U) i) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have h0 : (supportedComplex ℤ U).inclusion.homologyMap i
      ((subspaceMap ℤ U).homologyMap i x) = 0 :=
    (OddSurgery.subspace_comp_inclusion U i x).trans hx
  obtain ⟨z, hz⟩ := ((supportedComplex ℤ U).shortExact.exact_left i _).1 h0
  rw [Subsingleton.elim z 0, map_zero] at hz
  exact (quasiIso_subspaceMap ℤ U i).1 (hz.symm.trans (map_zero _).symm)

section Complement

variable {d q m : ℕ} {V : CompactManifold.{u} (manifoldModel d)} (T : SurgeryTube V q m)

theorem simplyConnectedSpace_complement (hq : 1 ≤ q) (hm : 2 ≤ m) [PathConnectedSpace V]
    (hπ : ∀ x : V, Subsingleton (HomotopyGroup.Pi 1 V x)) : SimplyConnectedSpace T.complement := by
  have hτ := isOpenEmbedding_surgeryCore T
  have : PathConnectedSpace T.complement := by
    obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have : Nonempty T.complement := by
      let s₀ : HandleSphere (p + 1) := ⟨EuclideanSpace.single 0 1, by simp⟩
      let v₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
      have hv : v₀ ≠ 0 := by simp [v₀]
      exact ⟨⟨T.toFun (s₀, v₀), (tube_mem_complement T _).2 hv⟩⟩
    exact ⟨this, fun a b => OddSurgery.joined_old (surgeryCore T)
      (ContinuousMap.id ((OddSurgery.tubeCore (surgeryCore T))ᶜ : Set V)) hτ (by omega) a b⟩
  refine simplyConnectedSpace_of_subsingleton_pi fun x => ?_
  let τ' : C(PEmpty.{1} × OddSurgery.unitDisc 2, ((OddSurgery.tubeCore (surgeryCore T))ᶜ : Set V)) :=
    ⟨fun p => p.1.elim, continuous_of_const fun p => p.1.elim⟩
  have hτ' : IsOpenEmbedding τ' :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap τ'.continuous (fun p => p.1.elim)
      fun s _ => by
        have : τ' '' s = ∅ := eq_empty_of_forall_notMem fun y ⟨p, _⟩ => p.1.elim
        rw [this]
        exact isOpen_empty
  have hr : range (ContinuousMap.id ((OddSurgery.tubeCore (surgeryCore T))ᶜ : Set V)) =
      (OddSurgery.tubeCore τ')ᶜ := by
    rw [show OddSurgery.tubeCore τ' = ∅ from eq_empty_of_forall_notMem fun y ⟨p, _⟩ => p.elim,
      compl_empty]
    exact range_id
  have := hπ x.1
  exact OddSurgery.subsingleton_homotopyGroup_old (surgeryCore T) τ'
    (ContinuousMap.id ((OddSurgery.tubeCore (surgeryCore T))ᶜ : Set V)) hτ hτ'
    IsOpenEmbedding.id hr (i := 1) (by omega) (by omega) x

end Complement

theorem injective_and_vanishing_complement {d a : ℕ} {V : CompactManifold.{u} (manifoldModel d)}
    (T : SurgeryTube V (a + 2) a) (i : ℕ) (hi : i < a) :
    Injective (Homology.map ℤ (Chains.inclusion (T.complement : Set V)) i) := by
  have hTo := T.isSmoothOpenEmbedding.isOpenEmbedding
  have : Subsingleton ((Relative.complex ℤ (T.complement : Set V)).Homology (i + 1)) :=
    subsingleton_tube_pair (m := a + 1) (t := ⟨T.toFun, hTo.continuous⟩) hTo
      T.complement.isOpen (tube_cover T) (Set.ext fun p => tube_mem_complement T p) (i + 1)
      (by omega)
  exact injective_inclusion_of_subsingleton_pair _ i

def meridianRadius : ℝ := (Real.sqrt (1 + (1 / 2) ^ 2))⁻¹ * (1 / 2)

theorem meridianRadius_pos : 0 < meridianRadius :=
  mul_pos (inv_pos.2 (Real.sqrt_pos.2 (by norm_num))) (by norm_num)

section Belt

variable {d a : ℕ} {V W : CompactManifold.{u} (manifoldModel d)} (T : SurgeryTube V (a + 2) a)

def meridian (b₀ : HandleSphere (a + 1)) : C(HandleSphere (a + 2), T.complement) :=
  ⟨fun v => ⟨T.toFun (v, meridianRadius • (b₀ : EuclideanSpace ℝ (Fin (a + 1)))),
    (tube_mem_complement T _).2 (smul_ne_zero meridianRadius_pos.ne'
      (norm_ne_zero_iff.1 (by
        rw [mem_sphere_zero_iff_norm.1 b₀.2]
        exact one_ne_zero)))⟩,
    (T.isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const)).subtype_mk _⟩

variable {T} (s : Surgery T W)

def surgeryOldMap : C(T.complement, W) :=
  ⟨s.old, s.old_isSmoothOpenEmbedding.isOpenEmbedding.continuous⟩

theorem surgery_homology (ha : 2 ≤ a) (b₀ : HandleSphere (a + 1))
    (g : Homology ℤ (HandleSphere (a + 2)) (a + 1)) (hg : AddSubgroup.zmultiples g = ⊤) :
    (∀ i ≤ a + 1, Surjective (Homology.map ℤ (surgeryOldMap s) i)) ∧
      (∀ i < a + 1, Injective (Homology.map ℤ (surgeryOldMap s) i)) ∧
      ∀ x, Homology.map ℤ (surgeryOldMap s) (a + 1) x = 0 ↔
        ∃ c : ℤ, x = c • Homology.map ℤ (meridian T b₀) (a + 1) g := by
  have hso := s.old_isSmoothOpenEmbedding.isOpenEmbedding
  have hsn := s.new_isSmoothOpenEmbedding.isOpenEmbedding
  let S := HandleSphere (a + 1)
  let E := OddSurgery.Ambient (a + 2)
  let τ : S × E ≃ₜ openUnitBall (a + 2) × S :=
    (Homeomorph.prodComm S E).trans
      ((Homeomorph.unitBall (E := E)).prodCongr (Homeomorph.refl S))
  let t : C(S × E, W) := ⟨s.new ∘ τ, hsn.continuous.comp τ.continuous⟩
  have ht : IsOpenEmbedding t := hsn.comp τ.isOpenEmbedding
  let U : Set W := range s.old
  have hU : IsOpen U := hso.isOpen_range
  have hcov : range t ∪ U = univ := by
    have e : range t = range s.new := τ.surjective.range_comp s.new
    rw [e, union_comm]
    exact s.covers
  have hball (v : E) : (Homeomorph.unitBall v : E) = 0 ↔ v = 0 := by
    change (Real.sqrt (1 + ‖v‖ ^ 2))⁻¹ • v = 0 ↔ v = 0
    exact smul_eq_zero_iff_right (inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne')
  have hpre : t ⁻¹' U = {p | p.2 ≠ 0} := by
    ext p
    change (∃ c, s.old c = s.new (Homeomorph.unitBall p.2, p.1)) ↔ p.2 ≠ 0
    refine Iff.trans ?_ (not_congr (hball p.2))
    constructor
    · rintro ⟨c, hc⟩
      exact ((s.old_eq_new c _ _).1 hc).1
    · intro hz
      set x : E := (Homeomorph.unitBall p.2 : E) with hx
      have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hz
      let dir : HandleSphere (a + 2) := ⟨‖x‖⁻¹ • x, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]⟩
      have hy : ‖x‖ • (p.1 : EuclideanSpace ℝ (Fin (a + 1))) ≠ 0 :=
        smul_ne_zero hn (norm_ne_zero_iff.1 (by
          rw [mem_sphere_zero_iff_norm.1 p.1.2]
          exact one_ne_zero))
      have hmem : T.toFun (dir, ‖x‖ • (p.1 : EuclideanSpace ℝ (Fin (a + 1)))) ∈ T.complement :=
        (tube_mem_complement T _).2 hy
      exact ⟨⟨_, hmem⟩, (s.old_eq_new _ _ p.1).2 ⟨hz, dir, (smul_inv_smul₀ hn _).symm, rfl⟩⟩
  have hpair (i : ℕ) (hi : i < a + 2) : Subsingleton ((Relative.complex ℤ U).Homology i) :=
    subsingleton_tube_pair (m := a) ht hU hcov hpre i hi
  let e : T.complement ≃ₜ U := hso.isEmbedding.toHomeomorph
  have hcomp (i : ℕ) (x : Homology ℤ T.complement i) :
      Homology.map ℤ (surgeryOldMap s) i x =
        Homology.map ℤ (Chains.inclusion U) i (Homology.map ℤ (e : C(T.complement, U)) i x) := by
    rw [← LinearMap.comp_apply, ← Homology.map_comp]
    rfl
  have he (i : ℕ) : Bijective (Homology.map ℤ (e : C(T.complement, U)) i) :=
    ⟨injective_homology_of_homeomorph e.symm i, fun y =>
      ⟨Homology.map ℤ (e.symm : C(U, T.complement)) i y, by
        rw [← LinearMap.comp_apply, ← Homology.map_comp,
          show (e : C(T.complement, U)).comp (e.symm : C(U, T.complement)) = ContinuousMap.id U from
            ContinuousMap.ext e.apply_symm_apply, Homology.map_id, LinearMap.id_apply]⟩⟩
  have hsurj (i : ℕ) (hi : i ≤ a + 1) : Surjective (Homology.map ℤ (surgeryOldMap s) i) := by
    have := hpair i (by omega)
    intro y
    obtain ⟨u, hu⟩ := OddSurgery.surjective_of_subsingleton_pair U i y
    obtain ⟨x, hx⟩ := (he i).2 u
    exact ⟨x, by rw [hcomp, hx]; exact hu⟩
  have hinj (i : ℕ) (hi : i < a + 1) : Injective (Homology.map ℤ (surgeryOldMap s) i) := by
    have := hpair (i + 1) (by omega)
    intro x y hxy
    rw [hcomp, hcomp] at hxy
    exact (he i).1 (injective_inclusion_of_subsingleton_pair U i hxy)
  let core : C(S, S × E) := (ContinuousMap.id S).prodMk (ContinuousMap.const S 0)
  have hmer : Homology.map ℤ (surgeryOldMap s) (a + 1)
      (Homology.map ℤ (meridian T b₀) (a + 1) g) = 0 := by
    let v (r : ℝ) (w : HandleSphere (a + 2)) : E := r • (w : E)
    have hv (w : HandleSphere (a + 2)) : (Homeomorph.unitBall (v (1 / 2) w) : E) =
        meridianRadius • (w : E) := by
      change (Real.sqrt (1 + ‖v (1 / 2) w‖ ^ 2))⁻¹ • v (1 / 2) w = meridianRadius • (w : E)
      have hn : ‖v (1 / 2) w‖ = 1 / 2 := by
        change ‖(1 / 2 : ℝ) • (w : E)‖ = 1 / 2
        rw [norm_smul, mem_sphere_zero_iff_norm.1 w.2, mul_one]
        norm_num
      rw [hn, meridianRadius, mul_smul]
    let f : C(HandleSphere (a + 2), W) :=
      ⟨fun w => s.new (Homeomorph.unitBall (v (1 / 2) w), b₀),
        hsn.continuous.comp ((Homeomorph.unitBall.continuous.comp
          (continuous_subtype_val.const_smul (1 / 2 : ℝ))).prodMk continuous_const)⟩
    have hf : (surgeryOldMap s).comp (meridian T b₀) = f := by
      refine ContinuousMap.ext fun w => ?_
      have hx : (Homeomorph.unitBall (v (1 / 2) w) : E) = meridianRadius • (w : E) := hv w
      have hxn : ‖(Homeomorph.unitBall (v (1 / 2) w) : E)‖ = meridianRadius := by
        rw [hx, norm_smul, mem_sphere_zero_iff_norm.1 w.2, mul_one,
          Real.norm_of_nonneg meridianRadius_pos.le]
      refine (s.old_eq_new _ _ _).2 ⟨?_, w, ?_, ?_⟩
      · refine norm_ne_zero_iff.1 ?_
        rw [hxn]
        exact meridianRadius_pos.ne'
      · rw [hxn, hx]
      · rw [hxn]
        rfl
    let c : C(HandleSphere (a + 2), W) := ContinuousMap.const _ (s.new (Homeomorph.unitBall 0, b₀))
    have hfc : f.Homotopic c := by
      refine ContinuousMap.Homotopic.symm ⟨{
        toFun := fun p => s.new (Homeomorph.unitBall (v ((p.1 : ℝ) / 2) p.2), b₀)
        continuous_toFun := hsn.continuous.comp ((Homeomorph.unitBall.continuous.comp
          (((continuous_subtype_val.comp continuous_fst).div_const 2).smul
            (continuous_subtype_val.comp continuous_snd))).prodMk continuous_const)
        map_zero_left := fun w => ?_
        map_one_left := fun w => rfl }⟩
      change s.new (Homeomorph.unitBall (((0 : ℝ) / 2) • (w : E)), b₀) =
        s.new (Homeomorph.unitBall 0, b₀)
      rw [zero_div, zero_smul]
    have hc : c = (ContinuousMap.const PUnit.{1} (s.new (Homeomorph.unitBall 0, b₀))).comp
        (ContinuousMap.const (HandleSphere (a + 2)) PUnit.unit) := rfl
    have : Subsingleton (Homology ℤ PUnit.{1} (a + 1)) := subsingleton_of_contractible ℤ a
    rw [← LinearMap.comp_apply, ← Homology.map_comp, hf, Homology.map_eq_of_homotopic ℤ hfc, hc,
      Homology.map_comp, LinearMap.comp_apply,
      Subsingleton.elim (Homology.map ℤ (ContinuousMap.const (HandleSphere (a + 2)) PUnit.unit)
        (a + 1) g) 0, map_zero]
  refine ⟨hsurj, hinj, fun x => ⟨fun hx => ?_, ?_⟩⟩
  swap
  · rintro ⟨c, rfl⟩
    rw [map_zsmul, hmer]
    exact zsmul_zero c
  rw [hcomp] at hx
  obtain ⟨w, -, hw⟩ := exists_puncture_class (m := a) ht hU hcov (a + 1) _ hx
  obtain ⟨v, rfl⟩ := (bijective_punctureSphere (m := a) (d := a + 1) hpre (a + 1)).2 w
  obtain ⟨y, rfl⟩ := exists_fibre_class ha b₀ v
  obtain ⟨c, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1
    (hg ▸ AddSubgroup.mem_top y : y ∈ AddSubgroup.zmultiples g)
  refine ⟨c, (he (a + 1)).1 ?_⟩
  rw [← hw, map_zsmul (Homology.map ℤ (e : C(T.complement, U)) (a + 1)),
    map_zsmul, map_zsmul, map_zsmul]
  refine congrArg (c • ·) ?_
  rw [← LinearMap.comp_apply (Homology.map ℤ (punctureSphere hpre) (a + 1)),
    ← Homology.map_comp, ← LinearMap.comp_apply (Homology.map ℤ (t.restrictPreimage U) (a + 1)),
    ← Homology.map_comp, ← LinearMap.comp_apply (Homology.map ℤ (e : C(T.complement, U)) (a + 1)),
    ← Homology.map_comp]
  refine LinearMap.congr_fun (congrArg (fun f => Homology.map ℤ f (a + 1))
    (ContinuousMap.ext fun w => Subtype.ext ?_)) g
  change s.new (Homeomorph.unitBall ((1 / 2 : ℝ) • (w : E)), b₀) = s.old (meridian T b₀ w)
  have hv : (Homeomorph.unitBall ((1 / 2 : ℝ) • (w : E)) : E) = meridianRadius • (w : E) := by
    change (Real.sqrt (1 + ‖(1 / 2 : ℝ) • (w : E)‖ ^ 2))⁻¹ • (1 / 2 : ℝ) • (w : E) =
      meridianRadius • (w : E)
    have hn : ‖(1 / 2 : ℝ) • (w : E)‖ = 1 / 2 := by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 w.2, mul_one]
      norm_num
    rw [hn, meridianRadius, mul_smul]
  have hxn : ‖(Homeomorph.unitBall ((1 / 2 : ℝ) • (w : E)) : E)‖ = meridianRadius := by
    rw [hv, norm_smul, mem_sphere_zero_iff_norm.1 w.2, mul_one,
      Real.norm_of_nonneg meridianRadius_pos.le]
  refine ((s.old_eq_new _ _ _).2 ⟨?_, w, ?_, ?_⟩).symm
  · refine norm_ne_zero_iff.1 ?_
    rw [hxn]
    exact meridianRadius_pos.ne'
  · rw [hxn, hv]
  · rw [hxn]
    rfl

end Belt

namespace Filling

variable {n k : ℕ} {M : OrientedHomotopySphere.{u} n}

theorem exists_dual_cocycle (F : Filling k M) (hk : 3 ≤ k) (h : k + k = n + 1)
    (T : SurgeryTube F.total (k + 1) (k - 1)) (g : Homology ℤ (HandleSphere (k + 1)) k) :
    ∃ (Φ : compactCocycles ℤ (∅ : Set F.total) k) (R : ℝ), 0 ≤ R ∧
      (∀ c ∈ supportedIn ℤ (T.toFun '' (univ ×ˢ closedBall 0 R))ᶜ k, Φ.1 c = 0) ∧
      ∀ y : (singularComplex ℤ F.total).cycles k,
        F.form (Homology.map ℤ ⟨fun a => T.toFun (a, 0),
            T.isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
              (continuous_id.prodMk continuous_const)⟩ k g)
          ((singularComplex ℤ F.total).cycleClass y.1 y.2) = Φ.1 y.1 := by
  have hTo := T.isSmoothOpenEmbedding.isOpenEmbedding
  let Ω : Opens F.total := ⟨range T.toFun, hTo.isOpen_range⟩
  have hint (y : Ω) : (manifoldModel (n + 1)).IsInteriorPoint y.1 := by
    obtain ⟨z, hz⟩ := y.2
    rw [← hz]
    exact tube_isInteriorPoint T z
  have hcol := isCollaredManifold_empty_of_isInteriorPoint Ω hint
  have hdisj : Disjoint (Ω : Set F.total) (range F.boundaryMap) := by
    refine Set.disjoint_left.2 fun y hy hb => ?_
    obtain ⟨b, rfl⟩ := hb
    have hbd : F.boundaryMap b ∈ (manifoldModel (n + 1)).boundary F.total :=
      F.boundary.range_eq.le ⟨b, rfl⟩
    exact (manifoldModel (n + 1)).disjoint_interior_boundary.le_bot ⟨hint ⟨_, hy⟩, hbd⟩
  obtain ⟨μ, hμ⟩ := exists_fundamentalFamily_open F.isFundamentalChain.relative Ω hdisj
  obtain ⟨D, hD⟩ := exists_relativeDuality ℤ hcol μ k k h
  let core : C(HandleSphere (k + 1), Ω) := ⟨fun a => ⟨T.toFun (a, 0), mem_range_self _⟩,
    (hTo.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : compactCocycles ℤ (∅ : Set Ω) k,
      compactClass ℤ φ = D.symm (Homology.map ℤ core k g) :=
    Submodule.Quotient.mk_surjective _ _
  obtain ⟨K, Φ, x, hK, hΦ, hrel, hx, -⟩ := F.exists_related_of_family hk h μ
    (j := Chains.inclusion (Ω : Set F.total)) Ω.isOpen.isOpenEmbedding_subtypeVal hμ φ D hD
  have hxc : (singularComplex ℤ F.total).cycleClass x.1 x.2 =
      Homology.map ℤ ⟨fun a => T.toFun (a, 0), hTo.continuous.comp
        (continuous_id.prodMk continuous_const)⟩ k g := by
    refine hx.trans ((congrArg (fun z => Homology.map ℤ (Chains.inclusion (Ω : Set F.total)) k (D z))
      hφ).trans ((congrArg (Homology.map ℤ (Chains.inclusion (Ω : Set F.total)) k)
        (D.apply_symm_apply _)).trans ?_))
    exact (LinearMap.congr_fun (Homology.map_comp ℤ core (Chains.inclusion (Ω : Set F.total)) k)
      g).symm
  have hbounded : Bornology.IsBounded
      (Prod.snd '' (T.toFun ⁻¹' (Subtype.val '' K : Set F.total))) := by
    have hc : IsCompact (T.toFun ⁻¹' (Subtype.val '' K : Set F.total)) :=
      hTo.isEmbedding.isInducing.isCompact_preimage' (hK.image continuous_subtype_val) (by
        rintro _ ⟨y, -, rfl⟩
        exact y.2)
    exact (hc.image continuous_snd).isBounded
  obtain ⟨R, hR⟩ := hbounded.subset_closedBall 0
  refine ⟨Φ, max R 0, le_max_right _ _, fun c hc => hΦ c ?_, fun y => ?_⟩
  · refine supportedComplex_mono (compl_subset_compl.2 ?_) k hc
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨p, hp⟩ := y.2
    refine ⟨p, ⟨mem_univ _, ?_⟩, hp⟩
    refine closedBall_subset_closedBall (le_max_left _ _) (hR ⟨p, ?_, rfl⟩)
    exact ⟨y, hy, hp.symm⟩
  · rw [← hxc]
    exact F.form_of_related hk h hrel y

theorem exists_compatible_chain (F F' : Filling (k + 1) M) (ha : 2 ≤ k)
    (h : k + 1 + (k + 1) = n + 1) (T : SurgeryTube F.total (k + 2) k) (s : Surgery T F'.total)
    (hβ : ∀ b, ∃ hb : F.boundary b ∈ T.complement, F'.boundary b = s.old ⟨F.boundary b, hb⟩)
    (hH : Subsingleton (Homology ℤ F'.total (n + 1))) (U : Opens F.total)
    (hUT : ∀ x ∈ U, x ∈ T.complement)
    (hUi : ∀ x ∈ U, (manifoldModel (n + 1)).IsInteriorPoint x) (μ : FundamentalFamily (∅ : Set U) n)
    (hμ : ∀ (K : Set U) (hK : IsCompact K), ∃ w,
      push ℤ (Chains.inclusion (U : Set F.total)) (n + 1) (μ.chain K hK) - F.chain -
        Chains.boundary ℤ (n + 1) w ∈ supportedIn ℤ (Subtype.val '' K : Set F.total)ᶜ (n + 1))
    (j' : C(U, F'.total)) (hj' : ∀ x : U, j' x = s.old ⟨x.1, hUT x.1 x.2⟩)
    (K : Set U) (hK : IsCompact K) :
    ∃ w, push ℤ j' (n + 1) (μ.chain K hK) - F'.chain - Chains.boundary ℤ (n + 1) w ∈
      supportedIn ℤ (j' '' K)ᶜ (n + 1) := by
  have hTo := T.isSmoothOpenEmbedding.isOpenEmbedding
  let X : Set F.total := T.complement
  let jX := Chains.inclusion X
  let ι₀ : C(U, X) := ⟨fun x => ⟨x.1, hUT x.1 x.2⟩, continuous_subtype_val.subtype_mk _⟩
  let old := surgeryOldMap s
  have hj : j' = old.comp ι₀ := ContinuousMap.ext hj'
  have hjXi (m : ℕ) : Injective (push ℤ jX m) := injective_push ℤ jX Subtype.val_injective m
  set KV : Set F.total := Subtype.val '' K with hKV
  have hKVc : IsCompact KV := hK.image continuous_subtype_val
  have hKX : KV ⊆ X := by
    rintro _ ⟨x, -, rfl⟩
    exact hUT x.1 x.2
  obtain ⟨ε, hε, hε2, hεK⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∀ p : HandleSphere (k + 2) × EuclideanSpace ℝ (Fin (k + 1)), ‖p.2‖ < ε → T.toFun p ∉ KV := by
    obtain ⟨O, O', -, hO', hO, h0, hsub⟩ := generalized_tube_lemma
      (isCompact_univ : IsCompact (univ : Set (HandleSphere (k + 2))))
      (isCompact_singleton (x := (0 : EuclideanSpace ℝ (Fin (k + 1)))))
      (hKVc.isClosed.isOpen_compl.preimage hTo.continuous) (by
        rintro ⟨u, v⟩ ⟨-, hv⟩
        rw [mem_singleton_iff] at hv
        subst hv
        exact fun hm => hKX hm ⟨u, rfl⟩)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO' 0 (h0 rfl)
    refine ⟨min ε (1 / 2), lt_min hε (by norm_num), min_le_right _ _, fun p hp => ?_⟩
    exact hsub ⟨hO (mem_univ p.1), hball (mem_ball_zero_iff.2 (hp.trans_le (min_le_left _ _)))⟩
  set Q : Set F.total := T.toFun '' (univ ×ˢ ball 0 ε) with hQ
  have hQo : IsOpen Q := hTo.isOpenMap _ (isOpen_univ.prod isOpen_ball)
  have hQK : Q ⊆ KVᶜ := by
    rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
    exact hεK p (mem_ball_zero_iff.1 hp)
  have hXQ : X ∪ Q = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ T.core
    · obtain ⟨u, rfl⟩ := hx
      exact Or.inr ⟨(u, 0), ⟨mem_univ _, mem_ball_self hε⟩, rfl⟩
    · exact Or.inl hx
  obtain ⟨hβc, c₁, hc, hz₁⟩ := F.isFundamentalChain.oriented
  obtain ⟨hβc', c₂, hc'', hz₂⟩ := F'.isFundamentalChain.oriented
  obtain ⟨d₂, hd₂⟩ := ((singularComplex ℤ M.space).cycleClass_eq_iff c₂.2 c₁.2).1
    (hc''.trans hc.symm)
  obtain ⟨d, c, c'', hz, hz'', hd⟩ : ∃ (d : Chains ℤ M.space (n + 1))
      (c c'' : Chains ℤ M.space n),
      Chains.boundary ℤ n F.chain =
        push ℤ (⟨fun x => F.boundary x, hβc⟩ : C(M.space, F.total)) n c ∧
      Chains.boundary ℤ n F'.chain =
        push ℤ (⟨fun x => F'.boundary x, hβc'⟩ : C(M.space, F'.total)) n c'' ∧
      Chains.boundary ℤ n d = c'' - c := ⟨d₂, c₁.1, c₂.1, hz₁, hz₂, hd₂⟩
  let β₀ : C(M.space, X) := ⟨fun b => ⟨F.boundary b, (hβ b).1⟩, hβc.subtype_mk _⟩
  have hβ' : (⟨fun x => F'.boundary x, hβc'⟩ : C(M.space, F'.total)) = old.comp β₀ :=
    ContinuousMap.ext fun b => (hβ b).2
  have hzX : Chains.boundary ℤ n F.chain = push ℤ jX n (push ℤ β₀ n c) := by
    exact hz.trans (push_comp ℤ β₀ jX n c).symm
  obtain ⟨y, -, hy⟩ := Excision.exists_small_representative (R := ℤ) (U := X) (V := Q)
    (n := n + 1) T.complement.isOpen hQo F.chain (by
      change F.chain ∈ supportedIn ℤ (X ∪ Q) (n + 1)
      rw [hXQ]
      exact mem_supportedIn_univ _) (by
      refine (Subcomplex.projection_mem_cycles _).2 ?_
      change Chains.boundary ℤ n F.chain ∈ supportedIn ℤ X n ⊔ supportedIn ℤ Q n
      rw [hzX]
      exact Submodule.mem_sup_left (push_inclusion_mem ℤ X _))
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1
    (show F.chain - Chains.boundary ℤ (n + 1) y ∈
      supportedIn ℤ X (n + 1) ⊔ supportedIn ℤ Q (n + 1) from hy)
  rw [← range_push_inclusion] at hp
  obtain ⟨a₀, rfl⟩ := hp
  set d₀ : Chains ℤ X n := push ℤ β₀ n c - Chains.boundary ℤ n a₀ with hd₀
  have hd₀q : push ℤ jX n d₀ = Chains.boundary ℤ n q := by
    have e : q = F.chain - Chains.boundary ℤ (n + 1) y - push ℤ jX (n + 1) a₀ :=
      eq_sub_of_add_eq' hpq
    have h2 : Chains.boundary ℤ n (Chains.boundary ℤ (n + 1) y) = 0 :=
      (singularComplex ℤ F.total).d_sq n y
    rw [e, map_sub (Chains.boundary ℤ n), map_sub (Chains.boundary ℤ n), h2, sub_zero, hzX, hd₀,
      map_sub, push_boundary]
  have hd₀Q : d₀ ∈ supportedIn ℤ (jX ⁻¹' Q) n := by
    refine mem_supportedIn_of_push jX Subtype.val_injective Q n d₀ ?_
    rw [hd₀q]
    exact (supportedComplex ℤ Q).d_mem hq
  rw [← range_push_inclusion] at hd₀Q
  obtain ⟨d₁, hd₁⟩ := hd₀Q
  let W₀ : Set X := jX ⁻¹' Q
  let B : Set (EuclideanSpace ℝ (Fin (k + 2))) := ball 0 ε
  let S := HandleSphere (k + 1)
  have hBu : B ⊆ openUnitBall (k + 2) := ball_subset_ball (by linarith)
  let eT := hTo.toOpenPartialHomeomorph T.toFun
  have hrange (x : W₀) : x.1.1 ∈ range T.toFun := image_subset_range _ _ x.2
  have hpre (x : W₀) : T.toFun (eT.symm x.1.1) = x.1.1 := by
    obtain ⟨p, hp⟩ := hrange x
    have e : eT.symm x.1.1 = p := hp ▸ hTo.toOpenPartialHomeomorph_left_inv _
    rw [e, hp]
  have hcoord : Continuous fun x : W₀ => eT.symm x.1.1 := by
    refine eT.continuousOn_symm.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) fun x => ?_
    rw [hTo.toOpenPartialHomeomorph_target]
    exact hrange x
  have hnorm (x : W₀) : ‖(eT.symm x.1.1).2‖ < ε := by
    obtain ⟨p, ⟨-, hp⟩, hpx⟩ := x.2
    have e : eT.symm x.1.1 = p := by
      change eT.symm (jX x.1) = p
      rw [← hpx]
      exact hTo.toOpenPartialHomeomorph_left_inv _
    rw [e]
    exact mem_ball_zero_iff.1 hp
  have hne (x : W₀) : (eT.symm x.1.1).2 ≠ 0 :=
    (tube_mem_complement T _).1 ((hpre x).symm ▸ x.1.2)
  have hn0 (x : W₀) : ‖(eT.symm x.1.1).2‖ ≠ 0 := norm_ne_zero_iff.2 (hne x)
  have h1 : Continuous fun x : W₀ => (eT.symm x.1.1).2 := continuous_snd.comp hcoord
  have hu (x : W₀) : ‖(eT.symm x.1.1).2‖ • ((eT.symm x.1.1).1 : EuclideanSpace ℝ (Fin (k + 2))) ∈
      B := by
    change _ ∈ ball (0 : EuclideanSpace ℝ (Fin (k + 2))) ε
    rw [mem_ball_zero_iff, norm_smul, norm_norm, mem_sphere_zero_iff_norm.1 (eT.symm x.1.1).1.2,
      mul_one]
    exact hnorm x
  have hv (x : W₀) : ‖(eT.symm x.1.1).2‖⁻¹ • (eT.symm x.1.1).2 ∈
      sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hn0 x)]
  let ψ : C(W₀, B × S) :=
    ⟨fun x => (⟨_, hu x⟩, ⟨_, hv x⟩),
      (Continuous.subtype_mk (h1.norm.smul (continuous_subtype_val.comp
        (continuous_fst.comp hcoord))) _).prodMk
        (Continuous.subtype_mk ((h1.norm.inv₀ hn0).smul h1) _)⟩
  let κ : C(B × S, F'.total) :=
    ⟨fun x => s.new (⟨x.1.1, hBu x.1.2⟩, x.2),
      s.new_isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
        (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd)⟩
  have hκψ : κ.comp ψ = old.comp (Chains.inclusion W₀) := by
    refine ContinuousMap.ext fun x => ?_
    refine ((s.old_eq_new _ _ _).2 ⟨?_, (eT.symm x.1.1).1, ?_, ?_⟩).symm
    · change ‖(eT.symm x.1.1).2‖ • ((eT.symm x.1.1).1 : EuclideanSpace ℝ (Fin (k + 2))) ≠ 0
      refine smul_ne_zero (hn0 x) (norm_ne_zero_iff.1 ?_)
      rw [mem_sphere_zero_iff_norm.1 (eT.symm x.1.1).1.2]
      exact one_ne_zero
    · change ‖(eT.symm x.1.1).2‖ • ((eT.symm x.1.1).1 : EuclideanSpace ℝ (Fin (k + 2))) =
        ‖‖(eT.symm x.1.1).2‖ • ((eT.symm x.1.1).1 : EuclideanSpace ℝ (Fin (k + 2)))‖ •
          ((eT.symm x.1.1).1 : EuclideanSpace ℝ (Fin (k + 2)))
      rw [norm_smul, norm_norm, mem_sphere_zero_iff_norm.1 (eT.symm x.1.1).1.2, mul_one]
    · change x.1.1 = T.toFun ((eT.symm x.1.1).1,
        ‖‖(eT.symm x.1.1).2‖ • ((eT.symm x.1.1).1 : EuclideanSpace ℝ (Fin (k + 2)))‖ •
          ‖(eT.symm x.1.1).2‖⁻¹ • (eT.symm x.1.1).2)
      rw [norm_smul, norm_norm, mem_sphere_zero_iff_norm.1 (eT.symm x.1.1).1.2, mul_one,
        smul_inv_smul₀ (hn0 x)]
      exact (hpre x).symm
  have hd₁c : Chains.boundary ℤ (k + k) (show Chains ℤ W₀ (k + k + 1) from
      (show n = k + k + 1 by omega) ▸ d₁) = 0 := by
    obtain rfl : n = k + k + 1 := by omega
    change Chains.boundary ℤ (k + k) d₁ = 0
    refine injective_push ℤ (Chains.inclusion W₀) Subtype.val_injective _ (hjXi _ ?_)
    rw [map_zero, map_zero, push_boundary, push_boundary, hd₁, hd₀q]
    exact (singularComplex ℤ F.total).d_sq _ q
  obtain rfl : n = k + k + 1 := by omega
  have hBS : Subsingleton (Homology ℤ (B × S) (k + k + 1)) := by
    have : ContractibleSpace B := (convex_ball _ _).contractibleSpace ⟨0, mem_ball_self hε⟩
    have : Subsingleton (Homology ℤ S (k + k + 1)) := by
      obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      subst hm
      exact _root_.Novikov.HomotopySphere.subsingleton_homology_sphere m _ (by omega)
    obtain ⟨b₁, ⟨H⟩⟩ := id_nullhomotopic B
    let sec : C(S, B × S) := (ContinuousMap.const S b₁).prodMk (ContinuousMap.id S)
    let pr : C(B × S, S) := ⟨Prod.snd, continuous_snd⟩
    have hh : (sec.comp pr).Homotopic (ContinuousMap.id (B × S)) :=
      ContinuousMap.Homotopic.symm ⟨{
        toFun := fun w => (H (w.1, w.2.1), w.2.2)
        continuous_toFun := (H.continuous.comp (continuous_fst.prodMk
          (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)
        map_zero_left := fun w => Prod.ext (H.apply_zero _) rfl
        map_one_left := fun w => Prod.ext (H.apply_one _) rfl }⟩
    have hinj := OddSurgery.injective_of_retraction pr sec hh (k + k + 1)
    exact ⟨fun a b => hinj (Subsingleton.elim _ _)⟩
  have hψc : push ℤ ψ (k + k + 1) d₁ ∈ (singularComplex ℤ (B × S)).cycles (k + k + 1) := by
    refine ((singularComplex ℤ (B × S)).mem_cycles_succ (k + k) _).2 ?_
    change Chains.boundary ℤ (k + k) (push ℤ ψ (k + k + 1) d₁) = 0
    rw [← push_boundary]
    exact (congrArg (push ℤ ψ (k + k)) hd₁c).trans (map_zero _)
  obtain ⟨e', he'⟩ : ∃ e' : Chains ℤ (B × S) (k + k + 2),
      Chains.boundary ℤ (k + k + 1) e' = push ℤ ψ (k + k + 1) d₁ :=
    ((singularComplex ℤ (B × S)).subsingleton_homology_iff (k + k + 1)).1 hBS hψc
  set b' := push ℤ κ (k + k + 2) e' with hb'
  have hb'd : Chains.boundary ℤ (k + k + 1) b' = push ℤ old (k + k + 1) d₀ := by
    rw [hb', ← push_boundary, he', push_comp, hκψ, ← push_comp, hd₁]
  have hz' : Chains.boundary ℤ (k + k + 1) (push ℤ old (k + k + 2) a₀ + b') =
      push ℤ old (k + k + 1) (push ℤ β₀ (k + k + 1) c) := by
    rw [map_add, hb'd, ← push_boundary, ← map_add, hd₀, add_sub_cancel]
  set z'' : Chains ℤ F'.total (k + k + 2) := F'.chain with hz''def
  have hcycle : z'' - (push ℤ old (k + k + 2) a₀ + b') -
      push ℤ (old.comp β₀) (k + k + 2) d ∈
      (singularComplex ℤ F'.total).cycles (k + k + 2) := by
    refine ((singularComplex ℤ F'.total).mem_cycles_succ (k + k + 1) _).2 ?_
    change Chains.boundary ℤ (k + k + 1) (z'' - (push ℤ old (k + k + 2) a₀ + b') -
      push ℤ (old.comp β₀) (k + k + 2) d) = 0
    rw [map_sub, map_sub, hz', hz'', hβ', ← push_boundary, hd, map_sub, ← push_comp, ← push_comp]
    abel
  obtain ⟨e, he⟩ : ∃ e : Chains ℤ F'.total (k + k + 3), Chains.boundary ℤ (k + k + 2) e =
      z'' - (push ℤ old (k + k + 2) a₀ + b') - push ℤ (old.comp β₀) (k + k + 2) d :=
    ((singularComplex ℤ F'.total).subsingleton_homology_iff (k + k + 2)).1 hH hcycle
  obtain ⟨w, hw⟩ := hμ K hK
  set r₁ := push ℤ (Chains.inclusion (U : Set F.total)) (k + k + 2) (μ.chain K hK) - F.chain -
    Chains.boundary ℤ (k + k + 2) w with hr₁
  set A : Chains ℤ X (k + k + 2) := push ℤ ι₀ (k + k + 2) (μ.chain K hK) - a₀ with hA
  have hAV : push ℤ jX (k + k + 2) A =
      Chains.boundary ℤ (k + k + 2) (w + y) + (r₁ + q) := by
    have e₁ : push ℤ jX (k + k + 2) (push ℤ ι₀ (k + k + 2) (μ.chain K hK)) =
        push ℤ (Chains.inclusion (U : Set F.total)) (k + k + 2) (μ.chain K hK) := by
      rw [push_comp]
      rfl
    have e₂ : push ℤ jX (k + k + 2) a₀ = F.chain - Chains.boundary ℤ (k + k + 2) y - q :=
      eq_sub_of_add_eq hpq
    rw [hA, map_sub, e₁, e₂, map_add, hr₁]
    abel
  have hr : r₁ + q ∈ supportedIn ℤ KVᶜ (k + k + 2) :=
    add_mem hw (supportedComplex_mono hQK (k + k + 2) hq)
  have hAr : Chains.boundary ℤ (k + k + 1) A ∈ supportedIn ℤ (jX ⁻¹' KVᶜ) (k + k + 1) := by
    refine mem_supportedIn_of_push jX Subtype.val_injective _ _ _ ?_
    have h2 : Chains.boundary ℤ (k + k + 1) (Chains.boundary ℤ (k + k + 2) (w + y)) = 0 :=
      (singularComplex ℤ F.total).d_sq (k + k + 1) (w + y)
    rw [push_boundary, hAV, map_add, h2, zero_add]
    exact (supportedComplex ℤ KVᶜ).d_mem hr
  have hArel : (supportedComplex ℤ (jX ⁻¹' KVᶜ)).projection.f (k + k + 2) A ∈
      (Relative.complex ℤ (jX ⁻¹' KVᶜ)).cycles (k + k + 2) :=
    (supportedComplex ℤ _).projection_mem_cycles.2 hAr
  have h0rel : (supportedComplex ℤ (jX ⁻¹' KVᶜ)).projection.f (k + k + 2) 0 ∈
      (Relative.complex ℤ (jX ⁻¹' KVᶜ)).cycles (k + k + 2) := by
    rw [map_zero]
    exact zero_mem _
  have hm : MapsTo jX (jX ⁻¹' KVᶜ) KVᶜ := mapsTo_preimage _ _
  have hexc : (Relative.inducedMap ℤ (jX ⁻¹' KVᶜ) KVᶜ jX hm).QuasiIso := by
    refine Relative.excision ℤ jX hKVc.isClosed.isOpen_compl
      T.complement.isOpen.isOpenEmbedding_subtypeVal (eq_univ_of_forall fun x => ?_)
    by_cases hx : x ∈ KV
    · exact Or.inl ⟨⟨x, hKX hx⟩, rfl⟩
    · exact Or.inr hx
  have hcls : (Relative.complex ℤ (jX ⁻¹' KVᶜ)).cycleClass _ hArel =
      (Relative.complex ℤ (jX ⁻¹' KVᶜ)).cycleClass _ h0rel := by
    refine (hexc (k + k + 2)).1 ?_
    rw [(Relative.inducedMap ℤ (jX ⁻¹' KVᶜ) KVᶜ jX hm).homologyMap_cycleClass hArel,
      (Relative.inducedMap ℤ (jX ⁻¹' KVᶜ) KVᶜ jX hm).homologyMap_cycleClass h0rel]
    refine ((Relative.complex ℤ KVᶜ).cycleClass_eq_iff _ _).2
      ⟨(supportedComplex ℤ KVᶜ).projection.f (k + k + 3) (w + y), ?_⟩
    have h3 : (supportedComplex ℤ KVᶜ).projection.f (k + k + 2) (push ℤ jX (k + k + 2) A) =
        (Relative.complex ℤ KVᶜ).d (k + k + 2)
          ((supportedComplex ℤ KVᶜ).projection.f (k + k + 3) (w + y)) := by
      rw [hAV]
      refine (LinearMap.map_add ((supportedComplex ℤ KVᶜ).projection.f (k + k + 2)) _ _).trans ?_
      have h4 : (supportedComplex ℤ KVᶜ).projection.f (k + k + 2) (r₁ + q) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 hr
      rw [h4, add_zero]
      exact (supportedComplex ℤ KVᶜ).projection.comm (k + k + 2) (w + y)
    have h5 : (Relative.inducedMap ℤ (jX ⁻¹' KVᶜ) KVᶜ jX hm).f (k + k + 2)
        ((supportedComplex ℤ (jX ⁻¹' KVᶜ)).projection.f (k + k + 2) 0) = 0 := by
      rw [map_zero, map_zero]
    exact h3.symm.trans ((sub_zero _).symm.trans (congrArg _ h5.symm))
  obtain ⟨w₁, hw₁⟩ := exists_boundary_of_relative_cycleClass_eq (jX ⁻¹' KVᶜ) (k + k + 1) A 0
    hArel h0rel hcls
  rw [sub_zero] at hw₁
  have himage : MapsTo old (jX ⁻¹' KVᶜ) (j' '' K)ᶜ := by
    rintro x hx ⟨u, hu, hux⟩
    rw [hj] at hux
    have e : ι₀ u = x := s.old_isSmoothOpenEmbedding.isOpenEmbedding.injective hux
    exact hx ⟨u, hu, congrArg Subtype.val e⟩
  have hb'K : b' ∈ supportedIn ℤ (j' '' K)ᶜ (k + k + 2) := by
    have hm' : MapsTo κ univ (j' '' K)ᶜ := by
      rintro x - ⟨u, hu, hux⟩
      rw [hj] at hux
      have h6 := (s.old_eq_new (ι₀ u) ⟨x.1.1, hBu x.1.2⟩ x.2).1 hux
      obtain ⟨-, v, -, hv'⟩ := h6
      have hx1 : ‖x.1.1‖ < ε := mem_ball_zero_iff.1 x.1.2
      refine hεK (v, ‖x.1.1‖ • (x.2 : EuclideanSpace ℝ (Fin (k + 1)))) ?_
        (show T.toFun (v, ‖x.1.1‖ • (x.2 : EuclideanSpace ℝ (Fin (k + 1)))) ∈ KV from
          hv' ▸ ⟨u, hu, rfl⟩)
      change ‖‖x.1.1‖ • (x.2 : EuclideanSpace ℝ (Fin (k + 1)))‖ < ε
      rw [norm_smul, norm_norm, mem_sphere_zero_iff_norm.1 x.2.2, mul_one]
      exact hx1
    exact push_supportedIn ℤ κ hm' _ (mem_supportedIn_univ _)
  have hdK : push ℤ (old.comp β₀) (k + k + 2) d ∈
      supportedIn ℤ (j' '' K)ᶜ (k + k + 2) := by
    have hm' : MapsTo (old.comp β₀) univ (j' '' K)ᶜ := by
      rintro x - ⟨u, -, hux⟩
      rw [hj] at hux
      have e : ι₀ u = β₀ x := s.old_isSmoothOpenEmbedding.isOpenEmbedding.injective hux
      have e' : u.1 = F.boundary x := congrArg Subtype.val e
      have hbd : u.1 ∈ (manifoldModel (k + k + 1 + 1)).boundary F.total := by
        rw [e']
        exact F.boundary.range_eq.le ⟨x, rfl⟩
      exact (manifoldModel (k + k + 1 + 1)).disjoint_interior_boundary.le_bot
        ⟨hUi u.1 u.2, hbd⟩
    exact push_supportedIn ℤ (old.comp β₀) hm' _ (mem_supportedIn_univ _)
  refine ⟨push ℤ old (k + k + 3) w₁ - e, ?_⟩
  have e₁ : push ℤ j' (k + k + 2) (μ.chain K hK) =
      push ℤ old (k + k + 2) A + push ℤ old (k + k + 2) a₀ := by
    rw [hj, ← push_comp, hA, map_sub, sub_add_cancel]
  have e₂ : z'' = Chains.boundary ℤ (k + k + 2) e + (push ℤ old (k + k + 2) a₀ + b') +
      push ℤ (old.comp β₀) (k + k + 2) d := by
    rw [he]
    abel
  have e₃ : push ℤ j' (k + k + 2) (μ.chain K hK) - z'' -
      Chains.boundary ℤ (k + k + 2) (push ℤ old (k + k + 3) w₁ - e) =
      push ℤ old (k + k + 2) (A - Chains.boundary ℤ (k + k + 2) w₁) - b' -
        push ℤ (old.comp β₀) (k + k + 2) d := by
    rw [e₁, e₂, map_sub (Chains.boundary ℤ (k + k + 2)), ← push_boundary,
      map_sub (push ℤ old (k + k + 2)) A]
    abel
  rw [e₃]
  exact sub_mem (sub_mem (push_supportedIn ℤ old himage _ hw₁) hb'K) hdK

theorem exists_surgery (F : Filling k M) (hk : 3 ≤ k) (h : k + k = n + 1) {ε : ℤ}
    (s : IsotropicSplitting F.form ε) (hs : F.Represented s.lam) :
    ∃ (F' : Filling k M) (e : F'.homology ≃ₗ[ℤ] s.rest),
      (∀ a b, F'.form a b = s.restForm (e a) (e b)) ∧
        ∀ a, F.Represented (e a) → F'.Represented a := by
  obtain ⟨T₁, g, hg, hlam₁⟩ := hs
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
  have ha : 2 ≤ a := by omega
  have hPC := F.isConnectedBelow.1
  obtain ⟨T₀, core, W, ⟨sur⟩, framed⟩ : ∃ T : SurgeryTube F.total (a + 2) a,
      (∀ z, T.toFun (z, 0) = T₁.toFun (z, 0)) ∧
        ∃ W : CompactManifold.{u} (manifoldModel (n + 1)), ∃ _ : Nonempty (Surgery T W),
          Even (a + 1) → ∃ (η : WallSurgery.Normal.ProjectionBundle W) (m : ℕ), η.amb = 0 ∧
            η.rank = 0 ∧
            Nonempty (WallSurgery.Normal.StableFraming (manifoldModel (n + 1)) η m) := by
    by_cases heven : Even (a + 1)
    · obtain ⟨T, core, W, s', η, m, data⟩ :=
        exists_framed_surgery_of_tube (V := F.total) h heven F.isParallelizable T₁
      exact ⟨T, core, W, ⟨s'⟩, fun _ => ⟨η, m, data⟩⟩
    · obtain ⟨W, ⟨s'⟩⟩ := Novikov.WallSurgery.Normal.exists_surgery
        (show SurgeryTube F.total (a + 2) a from T₁)
      exact ⟨T₁, fun _ => rfl, W, ⟨s'⟩, fun e => absurd e heven⟩
  have hlam₀ : Homology.map ℤ ⟨fun b => T₀.toFun (b, 0),
      T₀.isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
        (continuous_id.prodMk continuous_const)⟩ (a + 1) g = s.lam := by
    refine Eq.trans ?_ hlam₁
    exact congrArg (fun q => Homology.map ℤ q (a + 1) g) (ContinuousMap.ext core)
  let T : SurgeryTube F.total (a + 2) a := T₀
  have hTo := T.isSmoothOpenEmbedding.isOpenEmbedding
  let t : C(HandleSphere (a + 2) × OddSurgery.Ambient (a + 1), F.total) :=
    ⟨T.toFun, hTo.continuous⟩
  have hπ1 : ∀ x : F.total, Subsingleton (HomotopyGroup.Pi 1 F.total x) :=
    F.isConnectedBelow.2 1 one_pos (by omega)
  obtain ⟨β', hβ'⟩ := OddSurgery.exists_boundaryParametrization F.boundary sur
  let X : Set F.total := T.complement
  have hpre : t ⁻¹' X = {p | p.2 ≠ 0} := Set.ext fun p => tube_mem_complement T p
  let ιX : Homology ℤ T.complement (a + 1) →ₗ[ℤ] Homology ℤ F.total (a + 1) :=
    Homology.map ℤ (Chains.inclusion X) (a + 1)
  have hιinj : Injective ιX :=
    injective_inclusion_of_tube ha (t := t) hTo T.complement.isOpen (tube_cover T) hpre
  obtain ⟨Φ, R, hR, hΦ, hform⟩ := F.exists_dual_cocycle hk h T₀ g
  replace hform (y : (singularComplex ℤ F.total).cycles (a + 1)) :
      F.form s.lam ((singularComplex ℤ F.total).cycleClass y.1 y.2) = Φ.1 y.1 := by
    rw [← hlam₀]
    exact hform y
  let A : Set T.complement := Subtype.val ⁻¹' (T.toFun '' (univ ×ˢ closedBall 0 R))ᶜ
  have hΦA (c : Chains ℤ A (a + 1)) :
      Φ.1 (push ℤ (Chains.inclusion X) (a + 1) (push ℤ (Chains.inclusion A) (a + 1) c)) = 0 := by
    refine hΦ _ ?_
    rw [push_comp]
    exact push_supportedIn ℤ ((Chains.inclusion X).comp (Chains.inclusion A)) (A := univ)
      (fun x _ => x.2) _ (mem_supportedIn_univ _)
  obtain ⟨μ₀, hμ₀, hμc⟩ := (singularComplex ℤ F.total).exists_representative (a + 1) s.mu
  have h1 : Φ.1 μ₀ = 1 :=
    (hform ⟨μ₀, hμ₀⟩).symm.trans ((congrArg (F.form s.lam) hμc).trans s.lam_mu)
  obtain ⟨hcyc, hker, hbd⟩ := exists_generator_of_dual X A
    (bijective_inclusion_compl_closedTube T hR) a
    (isAddCyclic_tube_pair ha (t := t) hTo T.complement.isOpen (tube_cover T) hpre) Φ.1
    (LinearMap.mem_ker.1 Φ.2.2) hΦA μ₀
    (((singularComplex ℤ F.total).mem_cycles_succ a μ₀).1 hμ₀) h1
  have hιB (x : Homology ℤ T.complement (a + 1)) : F.form s.lam (ιX x) = 0 := by
    obtain ⟨x₀, hx₀, rfl⟩ := (singularComplex ℤ T.complement).exists_representative (a + 1) x
    have hy := (inducedMap ℤ (Chains.inclusion X)).maps_cycles hx₀
    have e : ιX ((singularComplex ℤ T.complement).cycleClass x₀ hx₀) =
        (singularComplex ℤ F.total).cycleClass _ hy :=
      (inducedMap ℤ (Chains.inclusion X)).homologyMap_cycleClass hx₀
    rw [e]
    exact (hform ⟨_, hy⟩).trans
      (hcyc x₀ (((singularComplex ℤ T.complement).mem_cycles_succ a x₀).1 hx₀))
  have hBι (y : Homology ℤ F.total (a + 1)) (hy : F.form s.lam y = 0) : ∃ x, ιX x = y := by
    obtain ⟨y₀, hy₀, rfl⟩ := (singularComplex ℤ F.total).exists_representative (a + 1) y
    obtain ⟨x₀, hx₀, w, hw⟩ := hker y₀ (((singularComplex ℤ F.total).mem_cycles_succ a y₀).1 hy₀)
      ((hform ⟨y₀, hy₀⟩).symm.trans hy)
    have hx : x₀ ∈ (singularComplex ℤ T.complement).cycles (a + 1) :=
      ((singularComplex ℤ T.complement).mem_cycles_succ a x₀).2 hx₀
    have hx' := (inducedMap ℤ (Chains.inclusion X)).maps_cycles hx
    refine ⟨(singularComplex ℤ T.complement).cycleClass x₀ hx, ?_⟩
    refine ((inducedMap ℤ (Chains.inclusion X)).homologyMap_cycleClass hx).trans ?_
    exact (((singularComplex ℤ F.total).cycleClass_eq_iff hy₀ hx').2 ⟨w, hw.symm⟩).symm
  let b₀ : HandleSphere (a + 1) := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨hsurj, -, hkerσ⟩ := surgery_homology sur ha b₀ g hg
  set m := Homology.map ℤ (meridian T b₀) (a + 1) g with hm
  set σW := Homology.map ℤ (surgeryOldMap sur) (a + 1) with hσW
  have hιm : ιX m = s.lam := by
    rw [← hlam₀]
    refine (LinearMap.congr_fun (Homology.map_comp ℤ (meridian T b₀) (Chains.inclusion X) (a + 1))
      g).symm.trans ?_
    refine LinearMap.congr_fun (Homology.map_eq_of_homotopic ℤ ?_ (a + 1)) g
    refine ContinuousMap.Homotopic.symm ⟨{
      toFun := fun p => T.toFun (p.2, ((p.1 : ℝ) * meridianRadius) •
        (b₀ : EuclideanSpace ℝ (Fin (a + 1))))
      continuous_toFun := hTo.continuous.comp (continuous_snd.prodMk
        (((continuous_subtype_val.comp continuous_fst).mul continuous_const).smul
          continuous_const))
      map_zero_left := fun v => ?_
      map_one_left := fun v => ?_ }⟩
    · change T.toFun (v, ((0 : ℝ) * meridianRadius) • (b₀ : EuclideanSpace ℝ (Fin (a + 1)))) =
        T.toFun (v, 0)
      rw [zero_mul, zero_smul]
    · change T.toFun (v, ((1 : ℝ) * meridianRadius) • (b₀ : EuclideanSpace ℝ (Fin (a + 1)))) =
        T.toFun (v, meridianRadius • (b₀ : EuclideanSpace ℝ (Fin (a + 1))))
      rw [one_mul]
  have hHX (i : ℕ) (h0 : 0 < i) (hi : i < a + 1) : Subsingleton (Homology ℤ T.complement i) := by
    have := F.subsingleton_homology h0 hi
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hi' | rfl
    · exact (injective_and_vanishing_complement T i hi').subsingleton
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    refine subsingleton_of_forall_eq 0 fun z => ?_
    obtain ⟨z₀, hz₀, rfl⟩ := (singularComplex ℤ T.complement).exists_representative (j + 1) z
    have hz' := (inducedMap ℤ (Chains.inclusion X)).maps_cycles hz₀
    obtain ⟨b, hb⟩ := (Submodule.Quotient.mk_eq_zero
      ((singularComplex ℤ F.total).boundariesInCycles (j + 1))).1
      (Subsingleton.elim ((singularComplex ℤ F.total).cycleClass _ hz') 0)
    obtain ⟨b₁, hb₁⟩ := hbd z₀ ⟨b, hb⟩
    exact (Submodule.Quotient.mk_eq_zero
      ((singularComplex ℤ T.complement).boundariesInCycles (j + 1))).2 ⟨b₁, hb₁⟩
  have hWpc : PathConnectedSpace W :=
    OddSurgery.pathConnectedSpace_of_surgery (by omega) (by omega) sur
  have hWsc : SimplyConnectedSpace W := simplyConnectedSpace_of_subsingleton_pi fun w =>
    OddSurgery.subsingleton_homotopyGroup_surgery (by omega) (by omega) sur (i := 1) one_pos
      (by omega) (by omega) hπ1 w
  have hHW (i : ℕ) (h0 : 0 < i) (hi : i < a + 1) : Subsingleton (Homology ℤ W i) := by
    have := hHX i h0 hi
    exact (hsurj i hi.le).subsingleton
  have hWconn : IsConnectedBelow (a + 1) W := by
    refine ⟨hWpc, fun i h0 hi w => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact subsingleton_homotopyGroup_of_homology (a + 1) hHW j hi w
  have : Nonempty M.space := by
    obtain ⟨e⟩ := M.homotopyEquivSphere
    exact ⟨e.invFun ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.2 (by simp)⟩⟩
  have : Nonempty M.toCompactManifold := this
  have : PathConnectedSpace (range F.boundary.toFun) := F.pathConnectedSpace_boundary (by omega)
  have : PathConnectedSpace M.space :=
    F.boundary.isSmoothEmbedding.isEmbedding.toHomeomorph.symm.surjective.pathConnectedSpace
      F.boundary.isSmoothEmbedding.isEmbedding.toHomeomorph.symm.continuous
  have : PathConnectedSpace M.toCompactManifold := ‹PathConnectedSpace M.space›
  have hβc : Continuous β'.toFun := β'.isSmoothEmbedding.isEmbedding.continuous
  have : PathConnectedSpace (range β'.toFun) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_range hβc)
  have hβH (i : ℕ) (h0 : 0 < i) (hi : i < n) :
      Subsingleton (Homology ℤ (range β'.toFun) i) := by
    have := subsingleton_homology_of_homotopySphere M h0 hi
    let e : M.space ≃ₜ range β'.toFun := β'.isSmoothEmbedding.isEmbedding.toHomeomorph
    have hinj := injective_homology_of_homeomorph (X := range β'.toFun) (Y := M.space) e i
    exact ⟨fun x y => hinj (Subsingleton.elim (α := Homology ℤ M.space i) _ _)⟩
  obtain ⟨z', hz'⟩ := exists_isFundamentalChain (by omega : 2 ≤ a + 1) h M W β' hHW
  have hHWa (i : ℕ) (hi : a + 1 < i) : Subsingleton (Homology ℤ W i) :=
    subsingleton_homology_of_lt_degree (range β'.toFun)
      (LefschetzDuality.isCollaredManifold_range_boundaryParametrization β') hz'.relative β' h hβH
      hHW rfl i hi
  have := F.finite_homology
  have := F.free_homology hk h
  have hε : ε * ε = 1 := by
    have e : ε = (-1) ^ (a + 1) := by
      rw [← s.mu_lam, F.form_swap hk h s.lam s.mu, s.lam_mu, mul_one]
    rw [e, ← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hle : s.rest ≤ LinearMap.range ιX := fun y hy => hBι y hy.1
  let eK := LinearEquiv.ofInjective ιX hιinj
  let e' : s.rest →ₗ[ℤ] Homology ℤ W (a + 1) :=
    σW ∘ₗ eK.symm.toLinearMap ∘ₗ Submodule.inclusion hle
  have heK (r : s.rest) : ιX (eK.symm (Submodule.inclusion hle r)) = r.1 :=
    congrArg Subtype.val (eK.apply_symm_apply (Submodule.inclusion hle r))
  have he' : Bijective e' := by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun r hr => ?_
      obtain ⟨c, hc⟩ := (hkerσ _).1 hr
      change eK.symm (Submodule.inclusion hle r) = c • m at hc
      have e : r.1 = c • s.lam := by
        rw [← heK r, hc, map_zsmul, hιm]
      have h2 : F.form s.mu r.1 = 0 := r.2.2
      rw [e, map_zsmul, s.mu_lam, smul_eq_mul] at h2
      have hc0 : c = 0 := (mul_eq_zero.1 h2).resolve_right fun h0 => by
        rw [h0, mul_zero] at hε
        exact zero_ne_one hε
      exact Subtype.ext (e.trans (by rw [hc0, zero_smul]; rfl))
    · intro y
      obtain ⟨x, rfl⟩ := hsurj (a + 1) le_rfl y
      set c : ℤ := ε * F.form s.mu (ιX x) with hc
      have hr : ιX x - c • s.lam ∈ s.rest := by
        refine ⟨?_, ?_⟩
        · change F.form s.lam (ιX x - c • s.lam) = 0
          rw [map_sub, map_zsmul, hιB, s.lam_lam, smul_zero, sub_zero]
        · change F.form s.mu (ιX x - c • s.lam) = 0
          rw [map_sub, map_zsmul, s.mu_lam, smul_eq_mul, hc, mul_right_comm, hε, one_mul, sub_self]
      refine ⟨⟨_, hr⟩, ?_⟩
      have e : eK.symm (Submodule.inclusion hle ⟨_, hr⟩) = x - c • m := by
        refine hιinj ((heK ⟨_, hr⟩).trans ?_)
        rw [map_sub, map_zsmul, hιm]
      have h0 : σW m = 0 := (hkerσ m).2 ⟨1, (one_zsmul _).symm⟩
      change σW (eK.symm (Submodule.inclusion hle ⟨_, hr⟩)) = σW x
      rw [e, map_sub, map_zsmul, h0]
      exact (congrArg (σW x - ·) (zsmul_zero c)).trans (sub_zero _)
  let eW := LinearEquiv.ofBijective e' he'
  have : SimplyConnectedSpace T.complement :=
    simplyConnectedSpace_complement T (by omega) ha hπ1
  have hpar : IsParallelizable W := by
    by_cases heven : Even (a + 1)
    · obtain ⟨η, m, amb, rank, ⟨G⟩⟩ := framed heven
      have : ConnectedSpace W := inferInstance
      exact Closing.isParallelizable_of_stableFraming (n := n) (by omega) β' η amb rank G
    let bW := (Module.finBasis ℤ s.rest).map eW
    choose f w hw hf using fun i => exists_sphere_map a (by omega) (X := T.complement) hHX
      (eK.symm (Submodule.inclusion hle (Module.finBasis ℤ s.rest i)))
    refine isParallelizable_of_sphere_basis (k := a + 1) (by omega) (by omega : 1 ≤ n) β'
      F.isParallelizable T.complement sur.old sur.old_isSmoothOpenEmbedding f bW w hw
      (fun i => ?_) (fun i h0 hi => ?_)
    · change Homology.map ℤ ((surgeryOldMap sur).comp (f i)) (a + 1) (w i) = _
      rw [Homology.map_comp, LinearMap.comp_apply, hf i]
      rfl
    · rcases lt_or_gt_of_ne hi with hi | hi
      · exact hHW i h0 hi
      · exact hHWa i hi
  let F' : Filling (a + 1) M := ⟨W, β', hpar, hWconn, z', hz'⟩
  let U : Opens F.total := T.complement ⊓
    ⟨(manifoldModel (n + 1)).interior F.total,
      (manifoldModel (n + 1)).isOpen_interior (n := ∞) (by simp)⟩
  have hcore : IsCompact T.core := isCompact_range
    (hTo.continuous.comp (continuous_id.prodMk continuous_const))
  have hdisj : Disjoint T.core (range F.boundary.toFun) := by
    refine Set.disjoint_left.2 fun y hy hb => ?_
    obtain ⟨u, rfl⟩ := hy
    have hbd : T.toFun (u, 0) ∈ (manifoldModel (n + 1)).boundary F.total :=
      F.boundary.range_eq.le hb
    exact (manifoldModel (n + 1)).disjoint_interior_boundary.le_bot
      ⟨tube_isInteriorPoint T (u, 0), hbd⟩
  obtain ⟨H, h0, h1i, hint, hcoreH⟩ :=
    OddSurgery.exists_push_into_interior_of_disjoint F.boundary T.core hcore hdisj
  have hinterior (x : F.total) (hx : x ∉ range F.boundary.toFun) :
      (manifoldModel (n + 1)).IsInteriorPoint x := by
    rcases (manifoldModel (n + 1)).isInteriorPoint_or_isBoundaryPoint x with h | h
    · exact h
    · exact absurd (F.boundary.range_eq.ge h) hx
  have hnotb (x : F.total) (hx : (manifoldModel (n + 1)).IsInteriorPoint x) :
      x ∉ range F.boundary.toFun := fun hb =>
    (manifoldModel (n + 1)).disjoint_interior_boundary.le_bot ⟨hx, F.boundary.range_eq.le hb⟩
  let HX : C(I × T.complement, T.complement) :=
    ⟨fun p => ⟨H (p.1, p.2.1), fun hc => p.2.2 ((hcoreH _ _).1 hc)⟩,
      (H.continuous.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  let Ai : Set T.complement := Subtype.val ⁻¹' (manifoldModel (n + 1)).interior F.total
  let eA : ContinuousMap.HomotopyEquiv Ai T.complement :=
    homotopyEquivOfDeformation Ai HX (fun x => Subtype.ext (h0 x.1))
      (fun x => hinterior _ (h1i x.1)) (fun t x hx => hinterior _ (hint t x.1 (hnotb _ hx)))
  let eU : U ≃ₜ Ai :=
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      invFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let eUX : ContinuousMap.HomotopyEquiv U T.complement := eU.toHomotopyEquiv.trans eA
  have hUX (i : ℕ) : Bijective (Homology.map ℤ eUX.toFun i) := bijective_map_homotopyEquiv eUX i
  have : SimplyConnectedSpace U := eUX.simplyConnectedSpace
  have hUle : U ≤ T.complement := inf_le_left
  have hdisjU : Disjoint (U : Set F.total) (range F.boundaryMap) :=
    Set.disjoint_left.2 fun y hy hb => hnotb y hy.2 hb
  obtain ⟨μ, hμ⟩ := exists_fundamentalFamily_open F.isFundamentalChain.relative U hdisjU
  have hcolU := isCollaredManifold_empty_of_isInteriorPoint U fun y => y.2.2
  let j' : C(U, W) := (surgeryOldMap sur).comp eUX.toFun
  have hj' : IsOpenEmbedding j' :=
    sur.old_isSmoothOpenEmbedding.isOpenEmbedding.comp
      (Opens.isOpenEmbedding_of_le hUle)
  have hHn : Subsingleton (Homology ℤ F'.total (n + 1)) := hHWa (n + 1) (by omega)
  have hμ' (K : Set U) (hK : IsCompact K) := F.exists_compatible_chain F' ha h T sur hβ' hHn U
    (fun x hx => hx.1) (fun x hx => hx.2) μ hμ j' (fun _ => rfl) K hK
  have key (c : Homology ℤ W (a + 1)) : ∃ x : Homology ℤ U (a + 1),
      Homology.map ℤ (Chains.inclusion (U : Set F.total)) (a + 1) x = (eW.symm c).1 ∧
        Homology.map ℤ j' (a + 1) x = c := by
    obtain ⟨x, hx⟩ := (hUX (a + 1)).2 (eK.symm (Submodule.inclusion hle (eW.symm c)))
    refine ⟨x, ?_, ?_⟩
    · rw [show Chains.inclusion (U : Set F.total) = (Chains.inclusion X).comp eUX.toFun from rfl,
        Homology.map_comp, LinearMap.comp_apply, hx]
      exact heK _
    · rw [show j' = (surgeryOldMap sur).comp eUX.toFun from rfl, Homology.map_comp,
        LinearMap.comp_apply, hx]
      exact eW.apply_symm_apply c
  refine ⟨F', eW.symm, fun c d => ?_, fun c hc => ?_⟩
  · obtain ⟨x, hx, hx'⟩ := key c
    obtain ⟨y, hy, hy'⟩ := key d
    have e := F.form_map_eq_form_map F' hk h hcolU μ
      (j := Chains.inclusion (U : Set F.total)) U.isOpen.isOpenEmbedding_subtypeVal
      (j' := j') hj' hμ hμ' x y
    rw [hx, hx', hy, hy'] at e
    exact e.symm
  · obtain ⟨T', g', hg', hT'⟩ := hc
    obtain ⟨T'', hT'', hdis⟩ := F.exists_tube_disjoint hk h T₀ T' g g' hg hg' s.lam _ hlam₀ hT'
      ⟨s.mu, s.lam_mu⟩ (eW.symm c).2.1
    have hX (p) : T''.toFun p ∈ T.complement := fun hp =>
      Set.disjoint_left.1 hdis hp (mem_range_self p)
    obtain ⟨w₀⟩ : Nonempty W := inferInstance
    set G : F.total → W := extend (Subtype.val : T.complement → F.total) sur.old (fun _ => w₀)
      with hG
    have hGv : G ∘ (Subtype.val : T.complement → F.total) = sur.old :=
      funext fun x => Subtype.val_injective.extend_apply sur.old (fun _ => w₀) x
    have hGT (p) : G (T''.toFun p) = sur.old ⟨T''.toFun p, hX p⟩ := congrFun hGv ⟨_, hX p⟩
    have hld : IsLocalDiffeomorph ((𝓡 (a + 1 + 1 - 1)).prod (𝓡 (a + 1 - 1 + 1)))
        (manifoldModel (n + 1)) ∞ (G ∘ T''.toFun) := fun p => by
      refine (T''.isSmoothOpenEmbedding.isLocalDiffeomorph p).comp (manifoldModel (n + 1)) _
        (isLocalDiffeomorphAt_of_comp_val T.complement G ⟨_, hX p⟩ ?_)
      change IsLocalDiffeomorphAt _ _ _ (G ∘ (Subtype.val : T.complement → F.total)) _
      rw [hGv]
      exact sur.old_isSmoothOpenEmbedding.isLocalDiffeomorph _
    have hinj : Injective (G ∘ T''.toFun) := fun p q hpq => by
      change G (T''.toFun p) = G (T''.toFun q) at hpq
      rw [hGT, hGT] at hpq
      exact T''.isSmoothOpenEmbedding.isOpenEmbedding.injective (congrArg Subtype.val
        (sur.old_isSmoothOpenEmbedding.isOpenEmbedding.injective hpq))
    have hcont : Continuous (G ∘ T''.toFun) := continuous_iff_continuousAt.2 fun p =>
      (hld p).contMDiffAt.continuousAt
    refine ⟨⟨T''.dim_eq, G ∘ T''.toFun,
      ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj hld.isOpenMap, hld⟩⟩,
      g', hg', ?_⟩
    let core : C(HandleSphere (a + 1 + 1), T.complement) :=
      ⟨fun v => ⟨T''.toFun (v, 0), hX _⟩, (T''.isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
        (continuous_id.prodMk continuous_const)).subtype_mk _⟩
    have hcore : Homology.map ℤ core (a + 1) g' =
        eK.symm (Submodule.inclusion hle (eW.symm c)) := by
      refine hιinj (Eq.trans ?_ (heK _).symm)
      refine (LinearMap.congr_fun (Homology.map_comp ℤ core (Chains.inclusion X) (a + 1))
        g').symm.trans ?_
      exact hT''
    have e : Homology.map ℤ ((surgeryOldMap sur).comp core) (a + 1) g' = c := by
      rw [Homology.map_comp, LinearMap.comp_apply, hcore]
      exact eW.apply_symm_apply c
    refine Eq.trans (LinearMap.congr_fun (congrArg (fun φ => Homology.map ℤ φ (a + 1))
      (ContinuousMap.ext fun v => ?_)) g') e
    exact hGT (v, 0)

end Filling

end Novikov.HomotopySphere.EvenSurgery
