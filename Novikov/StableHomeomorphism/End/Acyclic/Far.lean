module

public import Novikov.StableHomeomorphism.End.Acyclic.Finiteness

@[expose] public section

noncomputable section

open Set Function Topology Metric OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism
open scoped Manifold ContDiff unitInterval

namespace Novikov.EndCollar

universe u

theorem exists_bound_of_chain {X : Type*} [TopologicalSpace X] {p : X → ℝ} (hp : Continuous p)
    {n : ℕ} (z : Chains ℤ X n) : ∃ b : ℝ, z ∈ supportedIn ℤ {x | p x < b} n := by
  have hmono {a b : ℝ} (hab : a ≤ b) : supportedIn ℤ {x | p x < a} n ≤
      supportedIn ℤ {x | p x < b} n :=
    supportedComplex_mono (fun _ h => lt_of_lt_of_le h hab) n
  induction z using Chains.induction with
  | z => exact ⟨0, Submodule.zero_mem _⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨max a b, add_mem (hmono (le_max_left a b) ha) (hmono (le_max_right a b) hb)⟩
  | unit τ a =>
    obtain ⟨b, hb⟩ := (isCompact_range (hp.comp τ.continuous)).bddAbove
    refine ⟨b + 1, Submodule.smul_mem _ _ (generator_mem_supported fun t => ?_)⟩
    exact lt_of_le_of_lt (hb (mem_range_self t)) (lt_add_one b)

theorem quasiIso_of_strongDeformation {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (i : C(X, Y)) (hi : IsEmbedding i) (D : C(I × Y, Y)) (h0 : ∀ y, D (0, y) = y)
    (h1 : ∀ y, D (1, y) ∈ range i) (hfix : ∀ u x, D (u, i x) = i x) :
    (inducedMap ℤ i).QuasiIso := by
  choose g hg using h1
  have hgc : Continuous g := hi.continuous_iff.2 (by
    rw [show i ∘ g = fun y => D (1, y) from funext hg]
    exact D.continuous.comp (continuous_const.prodMk continuous_id))
  have hgi : (⟨g, hgc⟩ : C(Y, X)).comp i = ContinuousMap.id X :=
    ContinuousMap.ext fun x => hi.injective ((hg (i x)).trans (hfix 1 x))
  refine Homology.quasiIso_of_homotopy_inverse ℤ i ⟨g, hgc⟩
    (hgi ▸ ContinuousMap.Homotopic.refl _) (ContinuousMap.Homotopic.symm ?_)
  exact ⟨{ toFun := D
           continuous_toFun := D.continuous
           map_zero_left := h0
           map_one_left := fun y => (hg y).symm }⟩

variable {m : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (Fin (m + 2) → ℝ) W]

def Cut.beyond (c c' : Cut m W) : Set c.side := Subtype.val ⁻¹' c'.coside

namespace Cut

theorem sideLevel_subset_beyond (c c' : Cut m W) (hcc : c'.side ⊆ interior c.side) :
    c.sideLevel ⊆ c.beyond c' := by
  intro x hx h
  obtain ⟨s, hs⟩ := hx
  change c.map (s, 0) = (x : W) at hs
  have h1 : c.map (s, 0) ∈ interior c.side := hs.symm ▸ hcc (interior_subset h)
  exact lt_irrefl (0 : ℝ) ((c.mem_interior_side s 0).1 h1)

theorem exists_far (c : Cut m W) (h : W ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 × ℝ)
    (hm : 4 ≤ m) {r : ℝ} (hc : c.IsEnd (fun x => (h x).2) r) (P : Cut m W → Prop)
    (next : ∀ r', ∃ c' : Cut m W, c'.IsEnd (fun x => (h x).2) r' ∧ P c') :
    ∃ c' : Cut m W, c'.IsEnd (fun x => (h x).2) r ∧ P c' ∧
      (∀ s, ∀ t ∈ Icc (0 : ℝ) 1, c.map (s, t) ∉ c'.side) ∧
      ∃ hcc : c'.side ⊆ interior c.side,
        (Relative.inducedMap ℤ c.sideLevel (c.beyond c') (ContinuousMap.id c.side)
          (c.sideLevel_subset_beyond c' hcc)).homologyMap m = 0 := by
  have : T2Space W := h.symm.t2Space
  have ht : Continuous fun x => (h x).2 := continuous_snd.comp h.continuous
  obtain ⟨-, b, hb⟩ := hc
  have := c.finite_relative_homology h (by omega : 2 ≤ m)
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := ℤ)
    (M := (Relative.complex ℤ c.sideLevel).Homology m)
  choose z hz hzg using fun i =>
    (Relative.complex ℤ c.sideLevel).exists_representative m (g i)
  choose w hw using fun i => (supportedComplex ℤ c.sideLevel).shortExact.surjective m (z i)
  have hval : Continuous fun x : c.side => (h x.1).2 := ht.comp continuous_subtype_val
  choose B hB using fun i => exists_bound_of_chain hval (w i)
  obtain ⟨M, hM⟩ := (finite_range B).bddAbove
  obtain ⟨M', hM'⟩ := ((isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).image
    (ht.comp c.smooth.isOpenEmbedding.continuous)).bddAbove
  set d := max (max r (b + 1)) (max M (M' + 1)) with hd
  have hdr : r ≤ d := le_trans (le_max_left _ _) (le_max_left _ _)
  have hdb : b + 1 ≤ d := le_trans (le_max_right _ _) (le_max_left _ _)
  have hdM : M ≤ d := le_trans (le_max_left _ _) (le_max_right _ _)
  have hdM' : M' + 1 ≤ d := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨c', ⟨hfar, hup⟩, hP⟩ := next d
  have hcc : c'.side ⊆ interior c.side := fun x hx =>
    interior_maximal (s := c.side) (t := {x | b < (h x).2}) (fun y (hy : b < (h y).2) => hb (show b ≤ (h y).2 from le_of_lt hy))
      (isOpen_lt continuous_const ht) (show b < (h x).2 by
        have h1 : d ≤ (h x).2 := hfar hx
        linarith)
  refine ⟨c', ⟨fun x hx => le_trans hdr (hfar hx), hup⟩, hP, fun s t hts hmem => ?_, hcc, ?_⟩
  · have h1 : d ≤ (h (c.map (s, t))).2 := hfar hmem
    have h2 : (h (c.map (s, t))).2 ≤ M' :=
      hM' (mem_image_of_mem _ (show (s, t) ∈ univ ×ˢ Icc (0 : ℝ) 1 from ⟨mem_univ _, hts⟩))
    linarith
  · refine LinearMap.ext_on hg ?_
    rintro _ ⟨i, rfl⟩
    set ρ := Relative.inducedMap ℤ c.sideLevel (c.beyond c') (ContinuousMap.id c.side)
      (c.sideLevel_subset_beyond c' hcc) with hρ
    have hlow : {x : c.side | (h x.1).2 < B i} ⊆ c.beyond c' := fun x (hx : _ < B i) hi => by
      have h1 : d ≤ (h x.1).2 := hfar (interior_subset hi)
      have h2 : B i ≤ M := hM (mem_range_self i)
      linarith
    have hsupp : w i ∈ supportedIn ℤ (c.beyond c') m := supportedComplex_mono hlow m (hB i)
    have h0 : ρ.f m (z i) = 0 := by
      rw [← hw i]
      change (supportedComplex ℤ (c.beyond c')).projection.f m
        (push ℤ (ContinuousMap.id c.side) m (w i)) = 0
      refine (congrArg _ (push_id ℤ m (w i))).trans ?_
      exact (supportedComplex ℤ (c.beyond c')).projection_eq_zero_iff.2 hsupp
    rw [LinearMap.zero_apply, ← hzg i, ρ.homologyMap_cycleClass (hz i)]
    refine ((Relative.complex ℤ (c.beyond c')).cycleClass_eq_zero_iff _).2 ?_
    rw [h0]
    exact zero_mem _

theorem exists_collar_subset (c : Cut m W) {U : Set W} (hU : IsOpen U)
    (h0 : ∀ s, c.map (s, 0) ∈ U) : ∃ ε > 0, ∀ s, ∀ t ∈ Icc (-ε) 0, c.map (s, t) ∈ U := by
  obtain ⟨A, B, -, hB, hA, hA0, hAB⟩ := generalized_tube_lemma (isCompact_univ (X := c.S))
    (isCompact_singleton (x := (0 : ℝ))) (hU.preimage c.smooth.isOpenEmbedding.continuous) (by
      rintro ⟨s, t⟩ ⟨-, ht⟩
      obtain rfl : t = 0 := ht
      exact h0 s)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hB 0 (hA0 rfl)
  refine ⟨ε / 2, half_pos hε, fun s t ht => ?_⟩
  have h1 : t ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonpos ht.2]
    linarith [ht.1]
  exact hAB ⟨hA (mem_univ s), hb h1⟩

theorem exists_collarPush (c : Cut m W) (τ : C(I × ℝ, ℝ)) (O : Set W) (hO : IsOpen O)
    (hid : ∀ s t, c.map (s, t) ∈ O → ∀ u, τ (u, t) = t) (T : Set W)
    (hT : T ⊆ range c.map ∪ O) :
    ∃ F : C(I × T, W), (∀ u (x : T), (x : W) ∈ O → F (u, x) = x) ∧
      ∀ u (x : T) s t, c.map (s, t) = x → F (u, x) = c.map (s, τ (u, t)) := by
  classical
  rcases isEmpty_or_nonempty c.S with hS | hS
  · exact ⟨⟨fun q => q.2.1, continuous_subtype_val.comp continuous_snd⟩, fun _ _ _ => rfl,
      fun _ _ s => (hS.false s).elim⟩
  have : Nonempty (c.S × ℝ) := ⟨(Classical.arbitrary c.S, 0)⟩
  set e := c.smooth.isOpenEmbedding.toOpenPartialHomeomorph c.map with he
  have hinv (p : c.S × ℝ) : e.symm (c.map p) = p :=
    c.smooth.isOpenEmbedding.toOpenPartialHomeomorph_left_inv c.map
  set F : I × T → W := fun q =>
    if q.2.1 ∈ range c.map then c.map ((e.symm q.2.1).1, τ (q.1, (e.symm q.2.1).2))
    else q.2.1 with hF
  have hval (u : I) (x : T) (s : c.S) (t : ℝ) (hx : c.map (s, t) = x) :
      F (u, x) = c.map (s, τ (u, t)) := by
    have h1 : (x : W) ∈ range c.map := ⟨(s, t), hx⟩
    simp only [hF, ite_eq_left h1]
    rw [← hx, hinv]
  have hO' (u : I) (x : T) (hx : (x : W) ∈ O) : F (u, x) = x := by
    by_cases h : (x : W) ∈ range c.map
    · obtain ⟨⟨s, t⟩, hst⟩ := h
      rw [hval u x s t hst, hid s t (hst ▸ hx) u, hst]
    · simp only [hF, ite_eq_right h]
  have h1 : ContinuousOn F {q : I × T | q.2.1 ∈ range c.map} := by
    have h2 : ContinuousOn (fun q : I × T => e.symm q.2.1) {q | q.2.1 ∈ range c.map} :=
      e.continuousOn_symm.comp (continuous_subtype_val.comp continuous_snd).continuousOn
        fun q hq => by
          rw [he, c.smooth.isOpenEmbedding.toOpenPartialHomeomorph_target]
          exact hq
    refine (c.smooth.isOpenEmbedding.continuous.comp_continuousOn
      ((continuous_fst.comp_continuousOn h2).prodMk (τ.continuous.comp_continuousOn
        (continuous_fst.continuousOn.prodMk (continuous_snd.comp_continuousOn h2))))).congr
      fun q hq => ?_
    exact ite_eq_left hq
  have h3 : ContinuousOn F {q : I × T | q.2.1 ∈ O} :=
    (continuous_subtype_val.comp continuous_snd).continuousOn.congr fun q hq => hO' q.1 q.2 hq
  have hcont : Continuous F := by
    have hU : (univ : Set (I × T)) = {q | q.2.1 ∈ range c.map} ∪ {q | q.2.1 ∈ O} :=
      (eq_univ_of_forall (s := {q : I × T | q.2.1 ∈ range c.map} ∪ {q | q.2.1 ∈ O})
        fun q => hT q.2.2).symm
    rw [← continuousOn_univ, hU]
    exact h1.union_of_isOpen h3
      (c.smooth.isOpenEmbedding.isOpen_range.preimage
        (continuous_subtype_val.comp continuous_snd))
      (hO.preimage (continuous_subtype_val.comp continuous_snd))
  exact ⟨⟨F, hcont⟩, hO', hval⟩

theorem quasiIso_inclusion_beyond [T2Space W] (c c' : Cut m W)
    (hcc : c'.side ⊆ interior c.side)
    (hm : MapsTo (Set.inclusion (hcc.trans interior_subset)) c'.sideLevel (c.beyond c')) :
    (Relative.inducedMap ℤ c'.sideLevel (c.beyond c')
      (⟨Set.inclusion (hcc.trans interior_subset), continuous_inclusion _⟩ :
        C(c'.side, c.side)) hm).QuasiIso := by
  have hsub : c'.side ⊆ c.side := hcc.trans interior_subset
  obtain ⟨ε, hε, hεc⟩ := c'.exists_collar_subset isOpen_interior
    (fun s => hcc ((c'.mem_side s 0).2 le_rfl))
  set B1 : Set c.side :=
    Subtype.val ⁻¹' (c'.sideᶜ ∪ c'.map '' (univ ×ˢ Iio (1 : ℝ))) with hB1
  set V1 : Set c.side :=
    Subtype.val ⁻¹' (interior c'.side ∪ c'.map '' (univ ×ˢ Ioi (-ε))) with hV1
  have hopen (J : Set ℝ) (hJ : IsOpen J) : IsOpen (c'.map '' (univ ×ˢ J)) :=
    c'.smooth.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod hJ)
  have hB1o : IsOpen B1 :=
    (c'.isClosed.isOpen_compl.union (hopen _ isOpen_Iio)).preimage continuous_subtype_val
  have hV1o : IsOpen V1 :=
    (isOpen_interior.union (hopen _ isOpen_Ioi)).preimage continuous_subtype_val
  have hmem (s : c'.S) (t : ℝ) (J : Set ℝ) : c'.map (s, t) ∈ c'.map '' (univ ×ˢ J) ↔ t ∈ J := by
    rw [c'.smooth.isOpenEmbedding.injective.mem_set_image]
    simp
  have hbB1 : c.beyond c' ⊆ B1 := fun x hx => by
    by_cases h : (x : W) ∈ c'.side
    · obtain ⟨s, hs⟩ := c'.mem_level h hx
      refine Or.inr ?_
      change c'.map (s, 0) = (x : W) at hs
      rw [← hs, hmem]
      exact zero_lt_one' ℝ
    · exact Or.inl h
  obtain ⟨F, hFO, hF⟩ := c'.exists_collarPush
    ⟨fun q => q.2 - q.1 * max q.2 0, continuous_snd.sub
      ((continuous_subtype_val.comp continuous_fst).mul (continuous_snd.max continuous_const))⟩
    c'.sideᶜ c'.isClosed.isOpen_compl (fun s t ht u => by
      have h1 : t < 0 := not_le.1 fun h => ht ((c'.mem_side s t).2 h)
      change t - u * max t 0 = t
      rw [max_eq_right h1.le, mul_zero, sub_zero])
    (c'.sideᶜ ∪ c'.map '' (univ ×ˢ Iio (1 : ℝ)))
    (union_subset subset_union_right
      ((image_subset_range _ _).trans subset_union_left))
  obtain ⟨G, hGO, hG⟩ := c'.exists_collarPush
    ⟨fun q => q.2 - q.1 * min q.2 0, continuous_snd.sub
      ((continuous_subtype_val.comp continuous_fst).mul (continuous_snd.min continuous_const))⟩
    (interior c'.side) isOpen_interior (fun s t ht u => by
      have h1 : 0 < t := (c'.mem_interior_side s t).1 ht
      change t - u * min t 0 = t
      rw [min_eq_right h1.le, mul_zero, sub_zero])
    (interior c'.side ∪ c'.map '' (univ ×ˢ Ioi (-ε)))
    (union_subset subset_union_right
      ((image_subset_range _ _).trans subset_union_left))
  have htime (u : I) {t : ℝ} :
      (0 ≤ t → t - u * max t 0 = (1 - u) * t) ∧ (t ≤ 0 → t - u * max t 0 = t) ∧
        (t ≤ 0 → t - u * min t 0 = (1 - u) * t) ∧ (0 ≤ t → t - u * min t 0 = t) := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [max_eq_left h]; ring
    · rw [max_eq_right h, mul_zero, sub_zero]
    · rw [min_eq_left h]; ring
    · rw [min_eq_right h, mul_zero, sub_zero]
  have hu (u : I) : 0 ≤ 1 - (u : ℝ) := sub_nonneg.2 u.2.2
  have hFcases (u : I) (x : (c'.sideᶜ ∪ c'.map '' (univ ×ˢ Iio (1 : ℝ)) : Set W)) :
      F (u, x) = x ∨ ∃ s t, c'.map (s, t) = x ∧ 0 ≤ t ∧ t < 1 ∧
        F (u, x) = c'.map (s, (1 - u) * t) := by
    by_cases h : (x : W) ∈ c'.side
    · have h1 := x.2.resolve_left (not_not.2 h)
      obtain ⟨⟨s, t⟩, ⟨-, ht⟩, hst⟩ := h1
      have h0 : 0 ≤ t := (c'.mem_side s t).1 (hst ▸ h)
      refine Or.inr ⟨s, t, hst, h0, ht, (hF u x s t hst).trans ?_⟩
      exact congrArg (fun v => c'.map (s, v)) ((htime u).1 h0)
    · exact Or.inl (hFO u x h)
  have hFT (u : I) (x : (c'.sideᶜ ∪ c'.map '' (univ ×ˢ Iio (1 : ℝ)) : Set W)) :
      F (u, x) ∈ c'.sideᶜ ∪ c'.map '' (univ ×ˢ Iio (1 : ℝ)) := by
    rcases hFcases u x with h | ⟨s, t, -, h0, ht, h⟩
    · rw [h]
      exact x.2
    · refine Or.inr (h ▸ (hmem _ _ _).2 ?_)
      exact lt_of_le_of_lt (mul_le_of_le_one_left h0 (sub_le_self _ u.2.1)) ht
  have hFside (u : I) (x : (c'.sideᶜ ∪ c'.map '' (univ ×ˢ Iio (1 : ℝ)) : Set W))
      (hx : (x : W) ∈ c.side) : F (u, x) ∈ c.side := by
    rcases hFcases u x with h | ⟨s, t, -, h0, -, h⟩
    · rwa [h]
    · exact h ▸ hsub ((c'.mem_side _ _).2 (mul_nonneg (hu u) h0))
  have q1 : (Relative.inducedMap ℤ (c.beyond c') B1 (ContinuousMap.id c.side) hbB1).QuasiIso := by
    refine Relative.quasiIso_of_pair ℤ (c.beyond c') B1 (ContinuousMap.id c.side) hbB1 ?_ ?_
    · rw [inducedMap_id]
      exact ChainMap.quasiIso_of_bijective _ fun _ => bijective_id
    have hD : ∀ y : B1, ((y : c.side) : W) ∈ c'.sideᶜ ∪ c'.map '' (univ ×ˢ Iio (1 : ℝ)) :=
      fun y => y.2
    let D : C(I × B1, B1) := ⟨fun q => ⟨⟨F (q.1, ⟨_, hD q.2⟩), hFside q.1 ⟨_, hD q.2⟩
        q.2.1.2⟩, hFT q.1 ⟨_, hD q.2⟩⟩, ((F.continuous.comp (continuous_fst.prodMk
        (((continuous_subtype_val.comp continuous_subtype_val).comp continuous_snd).subtype_mk
          _))).subtype_mk _).subtype_mk _⟩
    have h0 (y : B1) : D (0, y) = y := by
      refine Subtype.ext (Subtype.ext ?_)
      change F (0, ⟨_, hD y⟩) = _
      rcases hFcases 0 ⟨_, hD y⟩ with h | ⟨s, t, hst, -, -, h⟩
      · exact h
      · rw [Set.Icc.coe_zero, sub_zero, one_mul] at h
        exact h.trans hst
    have h1 (y : B1) : F (1, ⟨_, hD y⟩) ∉ interior c'.side := by
      rcases hFcases 1 ⟨_, hD y⟩ with h | ⟨s, t, -, -, -, h⟩
      · rw [h]
        by_cases h' : ((y : c.side) : W) ∈ c'.side
        · obtain ⟨⟨s, t⟩, ⟨-, -⟩, hst⟩ := (hD y).resolve_left (not_not.2 h')
          have h0 : 0 ≤ t := (c'.mem_side s t).1 (hst ▸ h')
          have h2 : F (1, ⟨_, hD y⟩) = c'.map (s, (1 - ((1 : I) : ℝ)) * t) :=
            (hF 1 ⟨_, hD y⟩ s t hst).trans
              (congrArg (fun v => c'.map (s, v)) ((htime 1).1 h0))
          rw [Set.Icc.coe_one, sub_self, zero_mul] at h2
          rw [show ((y : c.side) : W) = c'.map (s, 0) from h.symm.trans h2, c'.mem_interior_side]
          exact lt_irrefl 0
        · exact fun hi => h' (interior_subset hi)
      · rw [h, Set.Icc.coe_one, sub_self, zero_mul, c'.mem_interior_side]
        exact lt_irrefl 0
    have hfix (u : I) (y : B1) (hy : (y : c.side) ∈ c.beyond c') : D (u, y) = y := by
      refine Subtype.ext (Subtype.ext ?_)
      change F (u, ⟨_, hD y⟩) = ((y : c.side) : W)
      by_cases h' : ((y : c.side) : W) ∈ c'.side
      · obtain ⟨s, hs⟩ := c'.mem_level h' hy
        change c'.map (s, 0) = _ at hs
        exact (hF u ⟨_, hD y⟩ s 0 hs).trans ((congrArg (fun v => c'.map (s, v))
          ((htime u).2.1 le_rfl)).trans hs)
      · exact hFO u _ h'
    refine quasiIso_of_strongDeformation _ (IsEmbedding.inclusion hbB1) D h0
      (fun y => ⟨⟨(D (1, y)).1, h1 y⟩, rfl⟩) (fun u x => hfix u _ x.2)
  let k : C(V1, c.side) := ⟨Subtype.val, continuous_subtype_val⟩
  have q2 : (Relative.inducedMap ℤ (k ⁻¹' B1) B1 k (fun _ h => h)).QuasiIso := by
    refine Relative.excision ℤ k hB1o hV1o.isOpenEmbedding_subtypeVal
      (eq_univ_of_forall fun x => ?_)
    by_cases h : (x : W) ∈ interior c'.side
    · exact Or.inl ⟨⟨x, Or.inl h⟩, rfl⟩
    · exact Or.inr (hbB1 h)
  have hV1sub : ∀ s, ∀ t, -ε < t → c'.map (s, t) ∈ c.side := fun s t ht => by
    by_cases h : t ≤ 0
    · exact interior_subset (hεc s t ⟨ht.le, h⟩)
    · exact hsub ((c'.mem_side s t).2 (not_le.1 h).le)
  have hsideV1 (x : c'.side) : (Set.inclusion hsub x) ∈ V1 := by
    by_cases h : (x : W) ∈ interior c'.side
    · exact Or.inl h
    · obtain ⟨s, hs⟩ := c'.mem_level x.2 h
      refine Or.inr ?_
      change c'.map (s, 0) = (x : W) at hs
      change (x : W) ∈ _
      rw [← hs, hmem]
      exact neg_lt_zero.2 hε
  let i : C(c'.side, V1) := ⟨fun x => ⟨Set.inclusion hsub x, hsideV1 x⟩,
    (continuous_inclusion hsub).subtype_mk _⟩
  set B2 : Set c'.side := i ⁻¹' (k ⁻¹' B1) with hB2
  have q3 : (Relative.inducedMap ℤ B2 (k ⁻¹' B1) i (fun _ h => h)).QuasiIso := by
    have hmemV1 (y : V1) : ((y : c.side) : W) ∈
        interior c'.side ∪ c'.map '' (univ ×ˢ Ioi (-ε)) := y.2
    have hGcases (u : I) (y : V1) : G (u, ⟨_, hmemV1 y⟩) = ((y : c.side) : W) ∨
        ∃ s t, c'.map (s, t) = ((y : c.side) : W) ∧ -ε < t ∧ t ≤ 0 ∧
          G (u, ⟨_, hmemV1 y⟩) = c'.map (s, (1 - u) * t) := by
      by_cases h : ((y : c.side) : W) ∈ interior c'.side
      · exact Or.inl (hGO u _ h)
      obtain ⟨⟨s, t⟩, ⟨-, ht⟩, hst⟩ := (hmemV1 y).resolve_left h
      have h0 : t ≤ 0 := not_lt.1 fun h' => h (hst ▸ (c'.mem_interior_side s t).2 h')
      exact Or.inr ⟨s, t, hst, ht, h0, (hG u ⟨_, hmemV1 y⟩ s t hst).trans
        (congrArg (fun v => c'.map (s, v)) ((htime u).2.2.1 h0))⟩
    have hbound (u : I) {t : ℝ} (ht : -ε < t) (h0 : t ≤ 0) :
        -ε < (1 - u) * t ∧ (1 - u) * t ≤ 0 := by
      have h1 : t ≤ (1 - u) * t := by
        have := mul_nonneg u.2.1 (neg_nonneg.2 h0)
        nlinarith
      exact ⟨ht.trans_le h1, mul_nonpos_of_nonneg_of_nonpos (hu u) h0⟩
    have hGV (u : I) (y : V1) : G (u, ⟨_, hmemV1 y⟩) ∈
        interior c'.side ∪ c'.map '' (univ ×ˢ Ioi (-ε)) := by
      rcases hGcases u y with h | ⟨s, t, -, ht, h0, h⟩
      · rw [h]
        exact hmemV1 y
      · exact Or.inr (h ▸ (hmem _ _ _).2 (hbound u ht h0).1)
    have hGside (u : I) (y : V1) : G (u, ⟨_, hmemV1 y⟩) ∈ c.side := by
      rcases hGcases u y with h | ⟨s, t, -, ht, h0, h⟩
      · rw [h]
        exact y.1.2
      · exact h ▸ hV1sub _ _ (hbound u ht h0).1
    let D : C(I × V1, V1) := ⟨fun q => ⟨⟨G (q.1, ⟨_, hmemV1 q.2⟩), hGside q.1 q.2⟩,
        hGV q.1 q.2⟩, ((G.continuous.comp (continuous_fst.prodMk
          (((continuous_subtype_val.comp continuous_subtype_val).comp continuous_snd).subtype_mk
            _))).subtype_mk _).subtype_mk _⟩
    have h0 (y : V1) : D (0, y) = y := by
      refine Subtype.ext (Subtype.ext ?_)
      change G (0, ⟨_, hmemV1 y⟩) = _
      rcases hGcases 0 y with h | ⟨s, t, hst, -, -, h⟩
      · exact h
      · rw [Set.Icc.coe_zero, sub_zero, one_mul] at h
        exact h.trans hst
    have h1 (y : V1) : ((D (1, y) : c.side) : W) ∈ c'.side := by
      change G (1, ⟨_, hmemV1 y⟩) ∈ c'.side
      by_cases h : ((y : c.side) : W) ∈ interior c'.side
      · rw [hGO 1 ⟨_, hmemV1 y⟩ h]
        exact interior_subset h
      rcases hGcases 1 y with h' | ⟨s, t, -, -, -, h'⟩
      · obtain ⟨⟨s, t⟩, -, hst⟩ := (hmemV1 y).resolve_left h
        have h0 : t ≤ 0 := not_lt.1 fun h'' => h (hst ▸ (c'.mem_interior_side s t).2 h'')
        have h2 : G (1, ⟨_, hmemV1 y⟩) = c'.map (s, (1 - ((1 : I) : ℝ)) * t) :=
          (hG 1 ⟨_, hmemV1 y⟩ s t hst).trans
            (congrArg (fun v => c'.map (s, v)) ((htime 1).2.2.1 h0))
        rw [h2, Set.Icc.coe_one, sub_self, zero_mul]
        exact (c'.mem_side s 0).2 le_rfl
      · rw [h', Set.Icc.coe_one, sub_self, zero_mul]
        exact (c'.mem_side s 0).2 le_rfl
    have hfix (u : I) (y : V1) (hy : ((y : c.side) : W) ∈ c'.side) : D (u, y) = y := by
      refine Subtype.ext (Subtype.ext ?_)
      change G (u, ⟨_, hmemV1 y⟩) = _
      rcases hGcases u y with h | ⟨s, t, hst, -, h0, h⟩
      · exact h
      · have ht0 : t = 0 := le_antisymm h0 ((c'.mem_side s t).1 (hst ▸ hy))
        rw [ht0, mul_zero] at h
        exact h.trans (ht0 ▸ hst)
    have hrange (y : V1) (hy : ((y : c.side) : W) ∈ c'.side) : y ∈ range i :=
      ⟨⟨_, hy⟩, rfl⟩
    have hemb : IsEmbedding i :=
      IsEmbedding.of_comp i.continuous (continuous_subtype_val.comp continuous_subtype_val)
        IsEmbedding.subtypeVal
    refine Relative.quasiIso_of_pair ℤ B2 (k ⁻¹' B1) i (fun _ h => h) ?_ ?_
    · exact quasiIso_of_strongDeformation i hemb D h0 (fun y => hrange _ (h1 y))
        fun u x => hfix u (i x) x.2
    have hDB (u : I) (y : V1) (hy : y ∈ k ⁻¹' B1) : D (u, y) ∈ k ⁻¹' B1 := by
      change G (u, ⟨_, hmemV1 y⟩) ∈ c'.sideᶜ ∪ c'.map '' (univ ×ˢ Iio (1 : ℝ))
      rcases hGcases u y with h | ⟨s, t, -, ht, h0, h⟩
      · rw [h]
        exact hy
      · refine Or.inr (h ▸ (hmem _ _ _).2 ?_)
        exact lt_of_le_of_lt (hbound u ht h0).2 (zero_lt_one' ℝ)
    let D' : C(I × (k ⁻¹' B1 : Set V1), (k ⁻¹' B1 : Set V1)) :=
      ⟨fun q => ⟨D (q.1, q.2.1), hDB q.1 q.2.1 q.2.2⟩,
        (D.continuous.comp (continuous_fst.prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
    refine quasiIso_of_strongDeformation (Relative.restrictMap B2 (k ⁻¹' B1) i fun _ h => h)
      (IsEmbedding.of_comp (Relative.restrictMap B2 (k ⁻¹' B1) i fun _ h => h).continuous
        continuous_subtype_val (hemb.comp IsEmbedding.subtypeVal)) D'
      (fun y => Subtype.ext (h0 y.1)) (fun y => ?_)
      (fun u x => Subtype.ext (hfix u (i x.1) x.1.2))
    obtain ⟨x, hx⟩ := hrange _ (h1 y.1)
    exact ⟨⟨x, show i x ∈ k ⁻¹' B1 from hx ▸ hDB 1 y.1 y.2⟩, Subtype.ext hx⟩
  have hlevel : c'.sideLevel ⊆ B2 := by
    rintro x ⟨s, hs⟩
    change c'.map (s, 0) = (x : W) at hs
    refine Or.inr ?_
    change (x : W) ∈ _
    rw [← hs, hmem]
    exact zero_lt_one' ℝ
  have q4 : (Relative.inducedMap ℤ c'.sideLevel B2 (ContinuousMap.id c'.side) hlevel).QuasiIso := by
    refine Relative.quasiIso_of_pair ℤ c'.sideLevel B2 (ContinuousMap.id c'.side) hlevel ?_ ?_
    · rw [inducedMap_id]
      exact ChainMap.quasiIso_of_bijective _ fun _ => bijective_id
    have hD (y : B2) : ((y : c'.side) : W) ∈ c'.sideᶜ ∪ c'.map '' (univ ×ˢ Iio (1 : ℝ)) := y.2
    have hcoord (y : B2) : ∃ s t, c'.map (s, t) = ((y : c'.side) : W) ∧ 0 ≤ t ∧ t < 1 := by
      obtain ⟨⟨s, t⟩, ⟨-, ht⟩, hst⟩ := (hD y).resolve_left (not_not.2 y.1.2)
      exact ⟨s, t, hst, (c'.mem_side s t).1 (hst ▸ y.1.2), ht⟩
    have hFB (u : I) (y : B2) : ∃ s t, c'.map (s, t) = ((y : c'.side) : W) ∧ 0 ≤ t ∧ t < 1 ∧
        F (u, ⟨_, hD y⟩) = c'.map (s, (1 - u) * t) := by
      obtain ⟨s, t, hst, h0, ht⟩ := hcoord y
      exact ⟨s, t, hst, h0, ht, (hF u ⟨_, hD y⟩ s t hst).trans
        (congrArg (fun v => c'.map (s, v)) ((htime u).1 h0))⟩
    have hFs (u : I) (y : B2) : F (u, ⟨_, hD y⟩) ∈ c'.side := by
      obtain ⟨s, t, -, h0, -, h⟩ := hFB u y
      exact h ▸ (c'.mem_side _ _).2 (mul_nonneg (hu u) h0)
    let D : C(I × B2, B2) := ⟨fun q => ⟨⟨F (q.1, ⟨_, hD q.2⟩), hFs q.1 q.2⟩, hFT q.1 ⟨_, hD q.2⟩⟩,
      ((F.continuous.comp (continuous_fst.prodMk (((continuous_subtype_val.comp
        continuous_subtype_val).comp continuous_snd).subtype_mk _))).subtype_mk _).subtype_mk _⟩
    refine quasiIso_of_strongDeformation _ (IsEmbedding.of_comp
      (Relative.restrictMap c'.sideLevel B2 (ContinuousMap.id c'.side) hlevel).continuous
      continuous_subtype_val IsEmbedding.subtypeVal) D (fun y => ?_) (fun y => ?_) fun u x => ?_
    · refine Subtype.ext (Subtype.ext ?_)
      obtain ⟨s, t, hst, -, -, h⟩ := hFB 0 y
      rw [Set.Icc.coe_zero, sub_zero, one_mul] at h
      exact h.trans hst
    · obtain ⟨s, t, -, -, -, h⟩ := hFB 1 y
      rw [Set.Icc.coe_one, sub_self, zero_mul] at h
      exact ⟨⟨(D (1, y)).1, s, h.symm⟩, rfl⟩
    · refine Subtype.ext (Subtype.ext ?_)
      obtain ⟨s, hs⟩ := x.2
      change c'.map (s, 0) = ((x : c'.side) : W) at hs
      change F (u, _) = ((x : c'.side) : W)
      exact (hF u _ s 0 hs).trans ((congrArg (fun v => c'.map (s, v))
        ((htime u).2.1 le_rfl)).trans hs)
  set j : C(c'.side, c.side) := ⟨Set.inclusion hsub, continuous_inclusion _⟩ with hj
  have e : (Relative.inducedMap ℤ (c.beyond c') B1 (ContinuousMap.id c.side) hbB1).comp
      (Relative.inducedMap ℤ c'.sideLevel (c.beyond c') j hm) =
        (Relative.inducedMap ℤ (k ⁻¹' B1) B1 k (fun _ h => h)).comp
          ((Relative.inducedMap ℤ B2 (k ⁻¹' B1) i (fun _ h => h)).comp
            (Relative.inducedMap ℤ c'.sideLevel B2 (ContinuousMap.id c'.side) hlevel)) := by
    refine ChainMap.ext (funext fun n => LinearMap.ext fun x => ?_)
    obtain ⟨x, rfl⟩ := (supportedComplex ℤ c'.sideLevel).shortExact.surjective n x
    change (supportedComplex ℤ B1).projection.f n
        (push ℤ (ContinuousMap.id c.side) n (push ℤ j n x)) =
      (supportedComplex ℤ B1).projection.f n
        (push ℤ k n (push ℤ i n (push ℤ (ContinuousMap.id c'.side) n x)))
    simp only [push_id, push_comp]
    exact congrArg _ (congrArg (push ℤ (k.comp i) n) (push_id ℤ n x).symm)
  intro n
  have h1 := ChainMap.quasiIso_comp _ _ (ChainMap.quasiIso_comp _ _ q4 q3) q2 n
  rw [← e, ChainMap.homologyMap_comp] at h1
  exact (Bijective.of_comp_iff' (q1 n) _).1 h1

end Cut

end Novikov.EndCollar
