module

public import Novikov.StableHomeomorphism.End.Middle.Exchange
public import Novikov.StableHomeomorphism.End.Middle.Cochain

@[expose] public section

noncomputable section

open Set Function Topology Metric
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism Novikov.Fibering Novikov.LefschetzDuality
open scoped Manifold ContDiff unitInterval

namespace Novikov.EndCollar

universe u

theorem subsingleton_homology_of_homeomorph {A B : Type u} [TopologicalSpace A]
    [TopologicalSpace B] (e : A ≃ₜ B) (n : ℕ) [Subsingleton (Homology ℤ B n)] :
    Subsingleton (Homology ℤ A n) := by
  have h : (e.symm : C(B, A)).comp (e : C(A, B)) = ContinuousMap.id A :=
    ContinuousMap.ext e.symm_apply_apply
  refine subsingleton_of_forall_eq 0 fun a => ?_
  have h1 : Homology.map ℤ ((e.symm : C(B, A)).comp (e : C(A, B))) n a = a := by
    rw [h, Homology.map_id, LinearMap.id_apply]
  rw [← h1, Homology.map_comp, LinearMap.comp_apply,
    Subsingleton.elim (Homology.map ℤ (e : C(A, B)) n a) 0, map_zero]

variable {m : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (Fin (m + 2) → ℝ) W]

variable (h : W ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 × ℝ)

def overHomeomorph (b : ℝ) : {y : W | b < (h y).2} ≃ₜ W :=
  let e₁ : {y : W | b < (h y).2} ≃ₜ
      {z : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 × ℝ | b < z.2} :=
    h.subtype fun _ => Iff.rfl
  let e₂ : {z : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 × ℝ | b < z.2} ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 × Ioi b :=
    { toFun := fun z => (z.1.1, ⟨z.1.2, z.2⟩)
      invFun := fun z => ⟨(z.1, z.2.1), z.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
      continuous_invFun := (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _ }
  let e₃ : Ioi b ≃ₜ Ioi (0 : ℝ) :=
    (Homeomorph.addRight (-b)).subtype fun x => by
      change b < x ↔ 0 < x + -b
      constructor <;> intro hx <;> linarith
  (e₁.trans (e₂.trans ((Homeomorph.refl _).prodCongr
    (e₃.trans Real.expOrderIso.toHomeomorph.symm)))).trans h.symm

include h

omit [ChartedSpace (Fin (m + 2) → ℝ) W] in
theorem pathConnectedSpace_over (hm : 4 ≤ m) (b : ℝ) :
    PathConnectedSpace {y : W | b < (h y).2} := by
  have := simplyConnectedSpace_of_homeomorph hm h
  exact (overHomeomorph h b).symm.surjective.pathConnectedSpace
    (overHomeomorph h b).symm.continuous

omit [ChartedSpace (Fin (m + 2) → ℝ) W] in
theorem subsingleton_homology_over (b : ℝ) (i : ℕ) (hi : 1 ≤ i) (him : i ≤ m) :
    Subsingleton (Homology ℤ {y : W | b < (h y).2} i) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have := subsingleton_homology_end h k (by omega)
  exact subsingleton_homology_of_homeomorph (overHomeomorph h b) (k + 1)

namespace Cut

theorem hasAcyclicEnds_side (hm : 4 ≤ m) (s : Cut m W) {r : ℝ}
    (hs : s.IsEnd (fun x => (h x).2) r) : HasAcyclicEnds s.side m := by
  intro K hK
  have hp : Continuous fun x => (h x).2 := continuous_snd.comp h.continuous
  obtain ⟨hr, b₀, hb₀⟩ := hs
  obtain ⟨b₁, hb₁⟩ := (hK.image (hp.comp continuous_subtype_val)).bddAbove
  set b := max b₀ b₁ with hb
  have hsub : {y : W | b < (h y).2} ⊆ s.side := fun y hy =>
    hb₀ (show b₀ ≤ (h y).2 from (le_max_left _ _).trans (le_of_lt hy))
  let U : Set s.side := {x | b < (h x.1).2}
  let e : U ≃ₜ {y : W | b < (h y).2} :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun y => ⟨⟨y.1, hsub y.2⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  refine ⟨U, ?_, ?_, ?_, fun i hi him => ?_⟩
  · refine disjoint_left.2 fun x hx hxK => ?_
    have h1 : (h x.1).2 ≤ b₁ := hb₁ ⟨x, hxK, rfl⟩
    exact absurd (lt_of_lt_of_le (show b < (h x.1).2 from hx) h1) (not_lt.2 (le_max_right _ _))
  · rw [Subtype.isCompact_iff]
    have hc : IsCompact (h ⁻¹' (univ ×ˢ Icc r b)) :=
      h.isCompact_preimage.2 (isCompact_univ.prod isCompact_Icc)
    refine hc.of_isClosed_subset ?_ ?_
    · have e : Subtype.val '' Uᶜ = s.side ∩ {y | (h y).2 ≤ b} := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x.2, not_lt.1 (show ¬b < (h x.1).2 from hx)⟩
        · rintro ⟨hy, hyb⟩
          exact ⟨⟨y, hy⟩, (show ¬b < (h y).2 from not_lt.2 hyb), rfl⟩
      rw [e]
      exact s.isClosed.inter (isClosed_le hp continuous_const)
    · rintro y ⟨x, hx, rfl⟩
      exact ⟨mem_univ _, hr x.2, not_lt.1 (show ¬b < (h x.1).2 from hx)⟩
  · have := pathConnectedSpace_over h hm b
    exact e.symm.surjective.pathConnectedSpace e.symm.continuous
  · have := subsingleton_homology_over h b i hi him
    exact subsingleton_homology_of_homeomorph e i

theorem isCompact_region_of_isEnd (c d : Cut m W) {r b : ℝ}
    (hc : c.side ⊆ {x | r ≤ (h x).2}) (hd : {x | b ≤ (h x).2} ⊆ d.side) :
    IsCompact (region c d) := by
  have hp : Continuous fun x => (h x).2 := continuous_snd.comp h.continuous
  have hK : IsCompact (h ⁻¹' (univ ×ˢ Icc r b)) :=
    h.isCompact_preimage.2 (isCompact_univ.prod isCompact_Icc)
  refine hK.of_isClosed_subset (c.isClosed.inter d.isClosed_coside)
    fun x hx => ⟨mem_univ _, hc hx.1, ?_⟩
  by_contra hn
  exact hx.2 (interior_maximal (s := d.side) (t := {x | b < (h x).2})
    (fun y (hy : b < (h y).2) => hd (show b ≤ (h y).2 from le_of_lt hy))
    (isOpen_lt continuous_const hp) (not_le.1 hn))

theorem exists_beyond (c : Cut m W) {r : ℝ} (hc : c.IsEnd (fun x => (h x).2) r) (B : ℝ)
    (Q : Cut m W → Prop)
    (next : ∀ r', ∃ d : Cut m W, d.IsEnd (fun x => (h x).2) r' ∧ Q d) :
    ∃ d : Cut m W, d.IsEnd (fun x => (h x).2) r ∧ Q d ∧ d.side ⊆ {x | B ≤ (h x).2} ∧
      d.side ⊆ interior c.side ∧ IsCompact (region c d) := by
  have hp : Continuous fun x => (h x).2 := continuous_snd.comp h.continuous
  obtain ⟨hr, b, hb⟩ := hc
  obtain ⟨d, ⟨hdr, b', hb'⟩, hQ⟩ := next (max B (max r b) + 1)
  have h1 : d.side ⊆ {x | b < (h x).2} := fun x hx => by
    have h2 : max B (max r b) + 1 ≤ (h x).2 := hdr hx
    have h3 : b ≤ max B (max r b) := (le_max_right _ _).trans (le_max_right _ _)
    change b < (h x).2
    linarith
  refine ⟨d, ⟨fun x hx => ?_, b', hb'⟩, hQ, fun x hx => ?_, h1.trans ?_,
    isCompact_region_of_isEnd h c d hr hb'⟩
  · have h2 : max B (max r b) + 1 ≤ (h x).2 := hdr hx
    have h3 : r ≤ max B (max r b) := (le_max_left _ _).trans (le_max_right _ _)
    change r ≤ (h x).2
    linarith
  · have h2 : max B (max r b) + 1 ≤ (h x).2 := hdr hx
    have h3 : B ≤ max B (max r b) := le_max_left _ _
    change B ≤ (h x).2
    linarith
  · exact interior_maximal (s := c.side) (t := {x | b < (h x).2})
      (fun y (hy : b < (h y).2) => hb (show b ≤ (h y).2 from le_of_lt hy))
      (isOpen_lt continuous_const hp)

omit h

theorem subsingleton_of_span_zero {M : Type*} [AddCommGroup M] [Module ℤ M] (s : Fin 0 → M)
    (hs : Submodule.span ℤ (range s) = ⊤) : Subsingleton M := by
  rw [range_eq_empty, Submodule.span_empty] at hs
  refine subsingleton_of_forall_eq 0 fun x => ?_
  exact (Submodule.mem_bot ℤ).1 (hs ▸ Submodule.mem_top)

include h

variable [IsManifold (closedModel (m + 2)) ∞ W]

theorem exists_kill (hm : 4 ≤ m) {k : ℕ} (hk : 2 ≤ k) (hkm : k + 2 ≤ m) (r : ℝ)
    (next : ∀ r', ∃ d : Cut m W, d.IsEnd (fun x => (h x).2) r' ∧ d.IsSimplyConnected ∧
      ∀ i < k + 1, Subsingleton ((Relative.complex ℤ d.sideLevel).Homology i))
    (n : ℕ) (c : Cut m W) (hc : c.IsEnd (fun x => (h x).2) r) (hsc : c.IsSimplyConnected)
    (hlow : ∀ i < k + 1, Subsingleton ((Relative.complex ℤ c.sideLevel).Homology i))
    (s : Fin n → (Relative.complex ℤ c.sideLevel).Homology (k + 1))
    (hs : Submodule.span ℤ (range s) = ⊤) :
    ∃ c' : Cut m W, c'.IsEnd (fun x => (h x).2) r ∧ c'.IsSimplyConnected ∧
      ∀ i < k + 2, Subsingleton ((Relative.complex ℤ c'.sideLevel).Homology i) := by
  have : T2Space W := h.symm.t2Space
  have : SecondCountableTopology W := h.secondCountableTopology
  have := simplyConnectedSpace_of_homeomorph hm h
  induction n generalizing c with
  | zero =>
    refine ⟨c, hc, hsc, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact hlow i hi
    · exact subsingleton_of_span_zero s hs
  | succ n ih =>
    obtain ⟨y₀, hy₀, hy⟩ :=
      (Relative.complex ℤ c.sideLevel).exists_representative (k + 1) (s 0)
    obtain ⟨z, rfl⟩ := (supportedComplex ℤ c.sideLevel).shortExact.surjective (k + 1) y₀
    have hz : boundary ℤ k z ∈ supportedIn ℤ c.sideLevel k :=
      (Subcomplex.projection_mem_cycles _).1 hy₀
    have hp : Continuous fun x : c.side => (h x.1).2 :=
      (continuous_snd.comp h.continuous).comp continuous_subtype_val
    obtain ⟨B, hB⟩ := exists_bound_of_chain hp z
    obtain ⟨d, hd, ⟨hdsc, hdlow⟩, hdB, hsub, hcpt⟩ := exists_beyond h c hc B
      (fun d => d.IsSimplyConnected ∧
        ∀ i < k + 1, Subsingleton ((Relative.complex ℤ d.sideLevel).Homology i)) next
    have hdc : d.side ⊆ c.side := hsub.trans interior_subset
    have hzV : z ∈ supportedIn ℤ (c.beyond d) (k + 1) :=
      supportedComplex_mono (show {x : c.side | (h x.1).2 < B} ⊆ c.beyond d from
        fun x hx h' => absurd (show (h x.1).2 < B from hx) (not_lt.2 (hdB (interior_subset h')))) (k + 1) hB
    let zV : (supportedComplex ℤ (c.beyond d)).complex.M (k + 1) := ⟨z, hzV⟩
    have hκ : (pairSub c.sideLevel (c.beyond d)).projection.f (k + 1) zV ∈
        (pairComplex c.sideLevel (c.beyond d)).cycles (k + 1) :=
      (Subcomplex.projection_mem_cycles _).2 hz
    set κ := (pairComplex c.sideLevel (c.beyond d)).cycleClass _ hκ with hκdef
    have hκy : (tripleIncl c.sideLevel (c.beyond d)).homologyMap (k + 1) κ = s 0 := by
      rw [← hy, hκdef, ChainMap.homologyMap_cycleClass]
      rfl
    have : SimplyConnectedSpace c.S := hsc.1
    have : SimplyConnectedSpace d.S := hdsc.1
    have hlowp (i : ℕ) (hi : i < k) :
        Subsingleton ((pairComplex c.sideLevel (c.beyond d)).Homology i) := by
      refine subsingleton_pair_of_triple (c.sideLevel_subset_beyond d hsub) i
        (hlow i (by omega)) ?_
      obtain ⟨e⟩ := c.nonempty_excision d hdc (i + 1)
      have := hdlow (i + 1) (by omega)
      exact e.symm.injective.subsingleton
    obtain ⟨e, hde, hec, hesc, hvan, a, -, ha⟩ :=
      c.exists_handle_exchange d hsub hcpt hk hkm hlowp κ
    have hec' : e.side ⊆ c.side := hec.trans interior_subset
    have heend : e.IsEnd (fun x => (h x).2) r := by
      obtain ⟨-, b, hb⟩ := hd
      exact ⟨hec'.trans hc.1, b, hb.trans (hde.trans interior_subset)⟩
    have : SimplyConnectedSpace e.S := hesc
    have heq (i : ℕ) := Classical.choice (c.nonempty_excision e hec' i)
    have hUV : c.sideLevel ⊆ c.beyond e := c.sideLevel_subset_beyond e hec
    have E := tripleShortExact hUV
    have hbl (i : ℕ) (hi : i < k + 1) :
        Subsingleton ((Relative.complex ℤ (c.beyond e)).Homology i) := by
      have h0 := hlow i hi
      cases i with
      | zero =>
        exact subsingleton_relative_of_triple_zero hUV fun y => ⟨0, Subsingleton.elim _ _⟩
      | succ i =>
        exact subsingleton_relative_of_triple hUV i (fun y => ⟨0, Subsingleton.elim _ _⟩)
          (hvan i (by omega))
    set pr := (tripleProj hUV).homologyMap (k + 1) with hpr
    have hsurj : Surjective pr := fun x => by
      have := hvan k (by omega)
      exact (E.exact_right k x).1 (Subsingleton.elim _ _)
    have h0 : pr (s 0) = 0 := by
      rw [← hκy, ← ha]
      exact (E.exact_middle (k + 1) _).2 ⟨a, rfl⟩
    set s' : Fin n → (Relative.complex ℤ e.sideLevel).Homology (k + 1) :=
      fun i => (heq (k + 1)).symm (pr (s i.succ)) with hs'
    have hspan : Submodule.span ℤ (range s') = ⊤ := by
      refine Submodule.eq_top_iff'.2 fun x => ?_
      obtain ⟨w, hw⟩ := hsurj (heq (k + 1) x)
      have hw' : w ∈ Submodule.span ℤ (range s) := hs ▸ Submodule.mem_top
      have h1 : Submodule.span ℤ (range s) ≤
          (Submodule.span ℤ (range s')).comap
            ((heq (k + 1)).symm.toLinearMap.comp pr) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨i, rfl⟩
        change (heq (k + 1)).symm (pr (s i)) ∈ Submodule.span ℤ (range s')
        refine Fin.cases ?_ (fun j => ?_) i
        · rw [h0, map_zero]
          exact zero_mem _
        · exact Submodule.subset_span ⟨j, rfl⟩
      have h2 : (heq (k + 1)).symm (pr w) ∈ Submodule.span ℤ (range s') := h1 hw'
      rwa [hw, LinearEquiv.symm_apply_apply] at h2
    refine ih e heend e.isSimplyConnected_of_level (fun i hi => ?_) s' hspan
    have := hbl i hi
    exact (heq i).injective.subsingleton

theorem exists_connected (hm : 4 ≤ m)
    (hsimp : ∀ r, ∃ c : Cut m W, c.IsEnd (fun x => (h x).2) r ∧ c.IsSimplyConnected)
    (j : ℕ) (hj : 3 ≤ j) (hjm : j ≤ m) (r : ℝ) :
    ∃ c : Cut m W, c.IsEnd (fun x => (h x).2) r ∧ c.IsSimplyConnected ∧
      ∀ i < j, Subsingleton ((Relative.complex ℤ c.sideLevel).Homology i) := by
  induction j, hj using Nat.le_induction generalizing r with
  | base =>
    obtain ⟨c, hc, hsc⟩ := hsimp r
    exact ⟨c, hc, hsc, fun i hi => c.subsingleton_relative_low h hm hsc i hi⟩
  | succ j hj ih =>
    obtain ⟨c, hc, hsc, hlow⟩ := ih (by omega) r
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have := finite_of_fg (c.fg_relative_side h k (by omega))
    obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin
      (R := ℤ) (M := (Relative.complex ℤ c.sideLevel).Homology (k + 1))
    exact exists_kill h hm (by omega) (by omega) r (fun r' => ih (by omega) r') n c hc hsc hlow
      s hs

end Cut

end Novikov.EndCollar
