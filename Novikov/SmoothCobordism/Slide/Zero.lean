module

public import Novikov.SmoothCobordism.Slide.Separation
public import Novikov.SmoothCobordism.Slide.Ordered
public import OAI.Topology.SingularHomology.Excision
public import Mathlib.Topology.Covering.Quotient
public import Novikov.SmoothCobordism.HandleHomology.Main
import Novikov.SmoothCobordism.HandleHomology
import Novikov.SmoothCobordism.Uniqueness

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric OAI.Topology.SingularHomology
  OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level
  Novikov.SmoothCobordism.HandleHomology

universe u

theorem exists_joined_of_subsingleton_homology_zero {X : Type u} [TopologicalSpace X] (A : Set X)
    (h : Subsingleton (Relative.Homology ℤ A 0)) (x : X) : ∃ a ∈ A, Joined x a := by
  classical
  by_contra hx
  set φ : X → ℤ := fun y => if ∃ a ∈ A, Joined y a then 0 else 1 with hφ
  have hjoin : ∀ y z, Joined y z → φ y = φ z := by
    intro y z hyz
    have e : (∃ a ∈ A, Joined y a) ↔ ∃ a ∈ A, Joined z a :=
      ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, hyz.symm.trans h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, hyz.trans h⟩⟩
    simp only [hφ, e]
  set ev : Chains ℤ X 0 →ₗ[ℤ] ℤ :=
    Finsupp.linearCombination ℤ fun σ : SingularSimplex X 0 => φ (σ (vertex 0)) with hev
  have hgen : ∀ σ : SingularSimplex X 0, ev (generator σ) = φ (σ (vertex 0)) := by
    intro σ
    change Finsupp.linearCombination ℤ _ (Finsupp.single σ 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
  have hbd : ∀ y : Chains ℤ X 1, ev (boundary ℤ 0 y) = 0 := by
    have e : ev.comp (boundary ℤ 0) = (0 : Chains ℤ X 1 →ₗ[ℤ] ℤ) := by
      refine hom_ext fun σ => ?_
      rw [LinearMap.comp_apply, boundary_generator, map_sum, LinearMap.zero_apply,
        Fin.sum_univ_two]
      rw [map_smul, map_smul, hgen, hgen]
      have : ContractibleSpace (Simplex 1) :=
        (OAI.Analysis.FunctionSimplex.convex_stdSimplex ℝ _).contractibleSpace
          ⟨_, (vertex 0 : Simplex 1).2⟩
      have hj : φ ((σ.comp (facet 0)) (vertex 0)) = φ ((σ.comp (facet 1)) (vertex 0)) :=
        hjoin _ _ ((PathConnectedSpace.joined (facet 0 (vertex 0))
          (facet 1 (vertex 0))).map σ.continuous)
      rw [hj]
      simp
    exact fun y => DFunLike.congr_fun e y
  have hsup : ∀ z ∈ (supportedComplex ℤ A).chains 0, ev z = 0 := by
    intro z hz
    have hle : supportedIn ℤ A 0 ≤ LinearMap.ker ev := by
      intro w hw
      rw [LinearMap.mem_ker, hev, Finsupp.linearCombination_apply]
      refine Finset.sum_eq_zero fun σ hσ => ?_
      have hσA : σ ∈ simplicesIn A 0 := hw hσ
      have h0 : φ (σ (vertex 0)) = 0 :=
        ite_eq_left ⟨σ (vertex 0), hσA (vertex 0), Joined.refl _⟩
      change w σ • φ (σ (vertex 0)) = 0
      rw [h0, smul_zero]
    exact hle hz
  have hcyc : (supportedComplex ℤ A).projection.f 0 (generator (ContinuousMap.const _ x)) ∈
      (supportedComplex ℤ A).quotientComplex.boundaries 0 := by
    have hz : (supportedComplex ℤ A).projection.f 0 (generator (ContinuousMap.const _ x)) ∈
        (supportedComplex ℤ A).quotientComplex.cycles 0 := Complex.mem_cycles_zero _ _
    refine (Complex.cycleClass_eq_zero_iff _ hz).mp ?_
    exact h.elim _ _
  obtain ⟨y, hy⟩ := (supportedComplex ℤ A).projection_mem_boundaries.mp hcyc
  have h1 := hsup _ hy
  have h2 : ev (generator (ContinuousMap.const _ x)) = 0 := by
    have h3 := (map_sub ev (generator (ContinuousMap.const _ x)) (boundary ℤ 0 y)).symm.trans h1
    exact (sub_eq_zero.mp h3).trans (hbd y)
  rw [hgen] at h2
  change (if ∃ a ∈ A, Joined x a then (0 : ℤ) else 1) = 0 at h2
  rw [ite_eq_right hx] at h2
  exact one_ne_zero h2

theorem subsingleton_relative_sublevel_trans {X : Type u} [TopologicalSpace X] {E : Type u}
    [TopologicalSpace E] (p : C(E, X)) {A M Y : Set X} (hAM : A ⊆ M) (hMY : M ⊆ Y) {n : ℕ}
    (h₁ : Subsingleton (Relative.Homology ℤ (sublevelPair p A M) n))
    (h₂ : Subsingleton (Relative.Homology ℤ (sublevelPair p M Y) n)) :
    Subsingleton (Relative.Homology ℤ (sublevelPair p A Y) n) := by
  have S := shortExact_triple p hAM hMY
  refine ⟨fun a b => ?_⟩
  have key : ∀ z : Relative.Homology ℤ (sublevelPair p A Y) n, z = 0 := by
    intro z
    obtain ⟨w, hw⟩ := (S.exact_middle n z).1 (Subsingleton.elim _ _)
    rw [← hw, show w = 0 from Subsingleton.elim _ _, map_zero]
  rw [key a, key b]

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}
  {g : c.MorseFunction} {η : g.GradientLikeField}

def bandValue (k i : ℕ) : ℝ := 1 / 2 + (i : ℝ) / (2 * (k + 3))

theorem exists_joinedIn_lower {E : Type u} [TopologicalSpace E] [SimplyConnectedSpace E]
    {π : Type u} [Group π] [MulAction π E] [ContinuousConstSMul π E] (p : C(E, c.total))
    (hp : IsQuotientCoveringMap p π) (η : g.GradientLikeField) (hV : Nonempty V)
    (hlow : ∀ r ∈ g.criticalPoints, g r < 1 / 2 ∨
      ∃ i, 2 ≤ i ∧ i ≤ k + 2 ∧ r ∈ η.criticalOfIndex i ∧ g r = bandValue k i)
    {x : c.total} (hx : g x ≤ 1 / 2) : ∃ v, g v = 0 ∧ JoinedIn {y | g y ≤ 1 / 2} x v := by
  have hden : (0 : ℝ) < 2 * (k + 3) := by positivity
  set t : ℕ → ℝ := fun i => 1 / 2 + ((i : ℝ) + 1 / 2) / (2 * (k + 3)) with ht
  have htlt : ∀ i ≤ k + 2, t i < 1 := by
    intro i hi
    have h : ((i : ℝ) + 1 / 2) / (2 * (k + 3)) < 1 / 2 := by
      rw [div_lt_iff₀ hden]
      have : (i : ℝ) ≤ k + 2 := by exact_mod_cast hi
      linarith
    change 1 / 2 + _ < (1 : ℝ)
    linarith
  have htgt : ∀ i, 1 / 2 < t i := fun i => by
    have : 0 < ((i : ℝ) + 1 / 2) / (2 * (k + 3)) := by positivity
    change 1 / 2 < 1 / 2 + _
    linarith
  have htmono : ∀ i j, i < j → t i < t j := by
    intro i j hij
    have : (i : ℝ) < j := by exact_mod_cast hij
    change 1 / 2 + _ < 1 / 2 + _
    gcongr
  have hbt : ∀ i j, i < j → bandValue k j ≠ t i ∧ t i < bandValue k j := by
    intro i j hij
    have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have h2 : t i < bandValue k j := by
      change 1 / 2 + _ < 1 / 2 + _
      gcongr
      linarith
    exact ⟨h2.ne', h2⟩
  have hbt' : ∀ i j, j ≤ i → bandValue k j < t i := by
    intro i j hij
    have h1 : (j : ℝ) ≤ i := by exact_mod_cast hij
    change 1 / 2 + _ < 1 / 2 + _
    gcongr
    linarith
  have hreg : ∀ i, ∀ r ∈ g.criticalPoints, g r ≠ t i := by
    intro i r hr h
    rcases hlow r hr with h' | ⟨j, -, -, -, e⟩
    · rw [h] at h'
      exact absurd h' (not_lt.mpr (htgt i).le)
    · rw [e] at h
      rcases lt_or_ge i j with hij | hij
      · exact (hbt i j hij).1 h
      · exact (hbt' i j hij).ne h
  have hhalf : ∀ r ∈ g.criticalPoints, g r ≠ 1 / 2 := by
    intro r hr h
    rcases hlow r hr with h' | ⟨j, h2, -, -, e⟩
    · exact h'.ne h
    · have : 0 < (j : ℝ) / (2 * (k + 3)) := by
        have : (2 : ℝ) ≤ j := by exact_mod_cast h2
        exact div_pos (by linarith) hden
      rw [e] at h
      change 1 / 2 + _ = (1 / 2 : ℝ) at h
      linarith
  have hone : ∀ r ∈ g.criticalPoints, g r ≠ 1 := fun r hr =>
    (mem_Ioo_of_mem_criticalPoints hr).2.ne
  set X : ℝ → Set c.total := fun s => g ⁻¹' Iic s with hX
  have hmono : ∀ {a b : ℝ}, a ≤ b → X a ⊆ X b := fun h => preimage_mono (Iic_subset_Iic.2 h)
  have hband : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → (∀ r ∈ g.criticalPoints, g r ≠ a ∧ g r ≠ b) →
      ∀ l, 2 ≤ l → (∀ r ∈ g.criticalPoints, g r ∈ Ioo a b → r ∈ η.criticalOfIndex l) →
      Subsingleton (Relative.Homology ℤ (sublevelPair p (X a) (X b)) 1) := by
    intro a b ha hab hb hr l hl2 hl
    exact (η.exists_basis_homology_sublevel ha hab hb hr hl2 hl p hp).1 1 (by omega)
  have hstep : ∀ i, 1 ≤ i → i ≤ k + 2 →
      Subsingleton (Relative.Homology ℤ (sublevelPair p (X (1 / 2)) (X (t i))) 1) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      intro h
      refine hband _ _ (by norm_num) (htgt 1) (htlt 1 h).le
        (fun r hr => ⟨hhalf r hr, hreg 1 r hr⟩) 2 le_rfl fun r hr hm => ?_
      rcases hlow r hr with h' | ⟨j, h2, -, -, e⟩
      · exact absurd hm.1 (not_lt.mpr h'.le)
      · rw [e] at hm
        exact absurd hm.2 (not_lt.mpr (hbt 1 j (by omega)).2.le)
    | succ i hi ih =>
      intro h
      refine subsingleton_relative_sublevel_trans p (hmono (htgt i).le)
        (hmono (htmono i (i + 1) (by omega)).le) (ih (by omega)) ?_
      refine hband _ _ (by linarith [htgt i]) (htmono i (i + 1) (by omega)) (htlt _ h).le
        (fun r hr => ⟨hreg i r hr, hreg (i + 1) r hr⟩) (i + 1) (by omega) fun r hr hm => ?_
      rcases hlow r hr with h' | ⟨j, -, -, hj, e⟩
      · exact absurd (hm.1.trans h') (not_lt.mpr (htgt i).le)
      · rw [e] at hm
        have h1 : i < j := by
          by_contra hc
          exact absurd hm.1 (not_lt.mpr (hbt' i j (not_lt.mp hc)).le)
        have h2 : j ≤ i + 1 := by
          by_contra hc
          exact absurd hm.2 (not_lt.mpr (hbt (i + 1) j (not_le.mp hc)).2.le)
        obtain rfl : j = i + 1 := by omega
        exact hj
  have htop : Subsingleton (Relative.Homology ℤ (sublevelPair p (X (1 / 2)) (X 1)) 1) := by
    refine subsingleton_relative_sublevel_trans p (hmono (htgt (k + 2)).le)
      (hmono (htlt (k + 2) le_rfl).le) (hstep (k + 2) (by omega) le_rfl) ?_
    refine hband _ _ (by linarith [htgt (k + 2)]) (htlt _ le_rfl) le_rfl
      (fun r hr => ⟨hreg _ r hr, hone r hr⟩) 2 le_rfl fun r hr hm => ?_
    rcases hlow r hr with h' | ⟨j, -, hj, -, e⟩
    · exact absurd (hm.1.trans h') (not_lt.mpr (htgt _).le)
    · rw [e] at hm
      exact absurd hm.1 (not_lt.mpr (hbt' (k + 2) j hj).le)
  have hX1 : ∀ e : E, p e ∈ X 1 := fun e => (g.mem_Icc _).2
  have h01 : X 0 ⊆ X (1 / 2) := hmono (by norm_num)
  have htopzero : Subsingleton (Relative.Homology ℤ (sublevelPair p (X 0) (X 1)) 0) := by
    have : PathConnectedSpace (p ⁻¹' X 1) := by
      have e : p ⁻¹' X 1 = univ := eq_univ_of_forall hX1
      exact isPathConnected_iff_pathConnectedSpace.mp (e ▸ isPathConnected_univ)
    have : Nonempty (sublevelPair p (X 0) (X 1)) := by
      obtain ⟨v⟩ := hV
      obtain ⟨e, he⟩ := hp.surjective (c.lower v)
      refine ⟨⟨⟨e, hX1 e⟩, ?_⟩⟩
      change g (p e) ≤ 0
      rw [he, (g.eq_zero_iff _).mpr (mem_range_self v)]
    exact Relative.subsingleton_zero ℤ _
  have hzero : Subsingleton
      (Relative.Homology ℤ (sublevelPair p (X 0) (X (1 / 2))) 0) := by
    have S := shortExact_triple p h01 (hmono (by norm_num : (1 / 2 : ℝ) ≤ 1))
    refine ⟨fun a b => ?_⟩
    have key : ∀ z : Relative.Homology ℤ (sublevelPair p (X 0) (X (1 / 2))) 0, z = 0 := by
      intro z
      have h0 : (tripleIn p (A := X 0) (hmono (by norm_num : (1 / 2 : ℝ) ≤ 1))).homologyMap 0 z =
          0 := Subsingleton.elim _ _
      obtain ⟨w, hw⟩ := (S.exact_left 0 z).1 h0
      rw [← hw, show w = 0 from Subsingleton.elim _ _, map_zero]
    rw [key a, key b]
  obtain ⟨e, he⟩ := hp.surjective x
  have hxm : e ∈ p ⁻¹' X (1 / 2) := by
    change g (p e) ≤ 1 / 2
    rw [he]
    exact hx
  obtain ⟨a, ha, hj⟩ := exists_joined_of_subsingleton_homology_zero _ hzero ⟨e, hxm⟩
  refine ⟨p a.1, le_antisymm ha (g.mem_Icc _).1, ?_⟩
  obtain ⟨γ⟩ := hj
  refine ⟨⟨⟨fun s => p (γ s).1, p.continuous.comp (continuous_subtype_val.comp γ.continuous)⟩,
    ?_, ?_⟩, fun s => (γ s).2⟩
  · change p (γ 0).1 = x
    rw [γ.source, he]
  · change p (γ 1).1 = p a.1
    rw [γ.target]

theorem isOpen_value_Ioo : IsOpen {y : c.total | g y ∈ Ioo (0 : ℝ) 1} :=
  isOpen_Ioo.preimage g.contMDiff.continuous

theorem exists_open_rightHandSet_zero {r x : c.total} (hr : r ∈ η.criticalOfIndex 0)
    (hx : g x ∈ Ioo (0 : ℝ) 1) (h : x ∈ η.rightHandSet r) :
    ∃ U : Set c.total, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, g y ∈ Ioo (0 : ℝ) 1 ∧
      y ∈ η.rightHandSet r := by
  obtain ⟨D⟩ := nonempty_modelDisc η hr
  set s := D.radius with hs
  have hs0 : 0 < s := D.radius_pos
  set S : Set (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin (k + 2 - 0))) :=
    D.domain ∩ {z | ‖z.2‖ < s} with hS
  have hSo : IsOpen S := D.isOpen_domain.inter (isOpen_lt continuous_snd.norm continuous_const)
  set W : Set c.total := D.toFun '' D.domain ∩ D.inv ⁻¹' S with hW
  have hWo : IsOpen W := D.contMDiffOn_inv.continuousOn.isOpen_inter_preimage D.isOpen_image hSo
  have h0 : (0 : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin (k + 2 - 0))) ∈ D.domain :=
    D.mem_domain 0 (by simp [D.radius_pos.le]) (by simp [D.radius_pos.le])
  have hrW : r ∈ W := by
    refine ⟨⟨0, h0, D.apply_zero⟩, ?_⟩
    have e : D.inv r = 0 := by
      have h := D.inv_apply 0 h0
      rwa [D.apply_zero] at h
    rw [mem_preimage, e]
    exact ⟨h0, by simpa using hs0⟩
  have hsub : ∀ w ∈ W, w ∈ η.rightHandSet r := by
    rintro w ⟨hwi, hwS⟩
    obtain ⟨-, hw2⟩ := D.apply_inv w hwi
    have e : D.toFun (0, (D.inv w).2) = w := by
      rw [show ((0 : EuclideanSpace ℝ (Fin 0)), (D.inv w).2) = D.inv w from
        Prod.ext (Subsingleton.elim _ _) rfl, hw2]
    rw [← e]
    exact toFun_mem_rightHandSet D (le_trans hwS.2.le (by linarith))
  have hrc : r ∈ g.criticalPoints := hr.1
  have hlim := (mem_rightHandSet_iff η hx hrc).mp h
  obtain ⟨t, ht⟩ := (hlim.eventually (hWo.mem_nhds hrW)).exists
  refine ⟨{y | g y ∈ Ioo (0 : ℝ) 1} ∩ flow η t ⁻¹' W,
    isOpen_value_Ioo.inter (hWo.preimage (continuous_flow_point η t)), ⟨hx, ht⟩, ?_⟩
  rintro y ⟨hy, hyW⟩
  exact ⟨hy, (flow_mem_rightHandSet_iff hy hrc t).mp (hsub _ hyW)⟩

def comesFromLower (η : g.GradientLikeField) (ε : ℝ) : Set c.total :=
  {y | ∃ t ≤ (0 : ℝ), g (flow η t y) < ε}

theorem isOpen_comesFromLower (η : g.GradientLikeField) (ε : ℝ) :
    IsOpen (comesFromLower η ε) := by
  have e : comesFromLower η ε = ⋃ t ∈ Iic (0 : ℝ), (fun y => g (flow η t y)) ⁻¹' Iio ε := by
    ext y
    simp [comesFromLower]
  rw [e]
  exact isOpen_biUnion fun t _ =>
    isOpen_Iio.preimage (g.contMDiff.continuous.comp (continuous_flow_point η t))

theorem mem_comesFromLower_of_flow {ε : ℝ} {y : c.total} {s : ℝ}
    (h : flow η s y ∈ comesFromLower η ε) : y ∈ comesFromLower η ε := by
  obtain ⟨t, ht, hv⟩ := h
  rw [flow_flow] at hv
  exact ⟨min (t + s) 0, min_le_right _ _,
    lt_of_le_of_lt (monotone_value_flow η y (min_le_left _ _)) hv⟩

theorem notMem_comesFromLower {ε : ℝ} {r y : c.total} (hr : r ∈ g.criticalPoints)
    (hε : ε ≤ g r) (h : y ∈ η.rightHandSet r) : y ∉ comesFromLower η ε := by
  rintro ⟨t, -, hv⟩
  have hry : g r ≤ g y := by
    obtain ⟨γ, h0, hγ, hlim⟩ := h
    rw [← h0]
    exact η.le_apply_of_mem_rightHandSet hγ hlim le_rfl
  have hr01 := mem_Ioo_of_mem_criticalPoints hr
  rcases lt_or_eq_of_le (g.mem_Icc y).2 with hy1 | hy1
  · have hy : g y ∈ Ioo (0 : ℝ) 1 := ⟨hr01.1.trans_le hry, hy1⟩
    have hlim := (mem_rightHandSet_iff η hy hr).mp h
    have hg : Tendsto (fun s => g (flow η s y)) atBot (𝓝 (g r)) :=
      (g.contMDiff.continuous.tendsto r).comp hlim
    have : g r ≤ g (flow η t y) := (monotone_value_flow η y).le_of_tendsto hg t
    exact absurd hv (not_lt.mpr (hε.trans this))
  · rw [flow_of_value_endpoint η (Or.inr hy1), hy1] at hv
    exact absurd hv (not_lt.mpr (hε.trans hr01.2.le))

theorem exists_one_handle_single_end {E : Type u} [TopologicalSpace E] [SimplyConnectedSpace E]
    {π : Type u} [Group π] [MulAction π E] [ContinuousConstSMul π E] (p : C(E, c.total))
    (hp : IsQuotientCoveringMap p π) (η : g.GradientLikeField) (hV : Nonempty V)
    (h₀ : ∀ r ∈ η.criticalOfIndex 0, g r = 1 / 8)
    (h₁ : ∀ r ∈ η.criticalOfIndex 1, g r = 3 / 8)
    (h₂ : ∀ i, 2 ≤ i → ∀ r ∈ η.criticalOfIndex i, g r = bandValue k i)
    {z : c.total} (hz : z ∈ η.criticalOfIndex 0) :
    ∃ q ∈ η.criticalOfIndex 1, ∃ w w' : c.total, g w = 1 / 4 ∧ g w' = 1 / 4 ∧
      w ∈ η.leftHandSet q ∧ w' ∈ η.leftHandSet q ∧ w ∈ η.rightHandSet z ∧
      w' ∉ η.rightHandSet z := by
  by_contra hcon
  have hsame : ∀ q ∈ η.criticalOfIndex 1, ∀ w w' : c.total, g w = 1 / 4 → g w' = 1 / 4 →
      w ∈ η.leftHandSet q → w' ∈ η.leftHandSet q → w ∈ η.rightHandSet z →
      w' ∈ η.rightHandSet z := by
    intro q hq w w' hw hw' hl hl' hr
    by_contra hc
    exact hcon ⟨q, hq, w, w', hw, hw', hl, hl', hr, hc⟩
  have hidx : ∀ r, r ∈ g.criticalPoints → ∃ i, i ≤ k + 2 ∧ r ∈ η.criticalOfIndex i :=
    fun r hr => ⟨η.index r hr, η.index_le r hr, hr, rfl⟩
  have hval : ∀ r ∈ g.criticalPoints, 1 / 8 ≤ g r := by
    intro r hr
    obtain ⟨i, -, hi⟩ := hidx r hr
    match i, hi with
    | 0, hi => exact (h₀ r hi).ge
    | 1, hi => rw [h₁ r hi]; norm_num
    | i + 2, hi =>
      rw [h₂ _ (by omega) r hi]
      have : (0 : ℝ) ≤ ((i + 2 : ℕ) : ℝ) / (2 * (k + 3)) := by positivity
      change (1 / 8 : ℝ) ≤ 1 / 2 + _
      linarith
  have hsmall : ∀ r ∈ g.criticalPoints, g r ≤ 1 / 2 →
      r ∈ η.criticalOfIndex 0 ∨ r ∈ η.criticalOfIndex 1 := by
    intro r hr h
    obtain ⟨i, -, hi⟩ := hidx r hr
    match i, hi with
    | 0, hi => exact Or.inl hi
    | 1, hi => exact Or.inr hi
    | i + 2, hi =>
      rw [h₂ _ (by omega) r hi] at h
      have : (0 : ℝ) < ((i + 2 : ℕ) : ℝ) / (2 * (k + 3)) := by positivity
      change 1 / 2 + _ ≤ (1 / 2 : ℝ) at h
      linarith
  set ε : ℝ := 1 / 16 with hε
  set T : c.total → Prop := fun q => ∀ w, g w = 1 / 4 → w ∈ η.leftHandSet q →
    w ∈ η.rightHandSet z with hT
  set F : c.total → Prop := fun q => ∀ w, g w = 1 / 4 → w ∈ η.leftHandSet q →
    w ∉ η.rightHandSet z with hF
  have hTF : ∀ q ∈ η.criticalOfIndex 1, T q ∨ F q := by
    intro q hq
    by_cases h : ∃ w, g w = 1 / 4 ∧ w ∈ η.leftHandSet q ∧ w ∈ η.rightHandSet z
    · obtain ⟨w, hw, hl, hr⟩ := h
      exact Or.inl fun w' hw' hl' => hsame q hq w w' hw hw' hl hl' hr
    · exact Or.inr fun w hw hl hr => h ⟨w, hw, hl, hr⟩
  set P : Set c.total := {y | g y ∈ Ioo (0 : ℝ) 1 ∧ (y ∈ η.rightHandSet z ∨
    ∃ q ∈ η.criticalOfIndex 1, y ∈ η.rightHandSet q ∧ T q)} with hP
  set N : Set c.total := comesFromLower η ε ∪ {y | g y ∈ Ioo (0 : ℝ) 1 ∧
    ((∃ r ∈ η.criticalOfIndex 0, r ≠ z ∧ y ∈ η.rightHandSet r) ∨
      ∃ q ∈ η.criticalOfIndex 1, y ∈ η.rightHandSet q ∧ F q)} with hN
  have hPflow : ∀ (s : ℝ) (y : c.total), g y ∈ Ioo (0 : ℝ) 1 → flow η s y ∈ P → y ∈ P := by
    rintro s y hy ⟨-, h | ⟨q, hq, h, hTq⟩⟩
    · exact ⟨hy, Or.inl ((flow_mem_rightHandSet_iff hy hz.1 s).mp h)⟩
    · exact ⟨hy, Or.inr ⟨q, hq, (flow_mem_rightHandSet_iff hy hq.1 s).mp h, hTq⟩⟩
  have hNflow : ∀ (s : ℝ) (y : c.total), g y ∈ Ioo (0 : ℝ) 1 → flow η s y ∈ N → y ∈ N := by
    rintro s y hy (h | ⟨-, ⟨r, hr, hrz, h⟩ | ⟨q, hq, h, hFq⟩⟩)
    · exact Or.inl (mem_comesFromLower_of_flow h)
    · exact Or.inr ⟨hy, Or.inl ⟨r, hr, hrz, (flow_mem_rightHandSet_iff hy hr.1 s).mp h⟩⟩
    · exact Or.inr ⟨hy, Or.inr ⟨q, hq, (flow_mem_rightHandSet_iff hy hq.1 s).mp h, hFq⟩⟩
  have hbelow : ∀ y, g y ∈ Ioo (0 : ℝ) 1 → g y ≤ 1 / 2 →
      (∃ r ∈ g.criticalPoints, g r ≤ g y ∧ y ∈ η.rightHandSet r) ∨ y ∈ comesFromLower η ε := by
    intro y hy _
    rcases tendsto_criticalPoint_or_tendsto_zero η hy with ⟨r, hr, hlim⟩ | hlim
    · refine Or.inl ⟨r, hr, ?_, (mem_rightHandSet_iff η hy hr).mpr hlim⟩
      have hg : Tendsto (fun s => g (flow η s y)) atBot (𝓝 (g r)) :=
        (g.contMDiff.continuous.tendsto r).comp hlim
      have h := (monotone_value_flow η y).le_of_tendsto hg 0
      simpa only [flow_zero] using h
    · obtain ⟨t, h, h'⟩ := ((hlim.eventually (gt_mem_nhds (show (0 : ℝ) < ε by
        rw [hε]; norm_num))).and (eventually_le_atBot (0 : ℝ))).exists
      exact Or.inr ⟨t, h', h⟩
  have hlowopen : ∀ y, g y ∈ Ioo (0 : ℝ) 1 → g y < 3 / 8 →
      (y ∈ η.rightHandSet z → ∃ U : Set c.total, IsOpen U ∧ y ∈ U ∧ U ⊆ P) ∧
      (y ∉ η.rightHandSet z → ∃ U : Set c.total, IsOpen U ∧ y ∈ U ∧ U ⊆ N) := by
    intro y hy hy38
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨U, hUo, hyU, hU⟩ := exists_open_rightHandSet_zero hz hy h
      exact ⟨U, hUo, hyU, fun w hw => ⟨(hU w hw).1, Or.inl (hU w hw).2⟩⟩
    rcases hbelow y hy (by linarith) with ⟨r, hr, hry, hyr⟩ | hL
    · have hr0 : r ∈ η.criticalOfIndex 0 := by
        rcases hsmall r hr (by linarith) with h' | h'
        · exact h'
        · rw [h₁ r h'] at hry
          exact absurd hy38 (not_lt.mpr hry)
      have hrz : r ≠ z := fun e => h (e ▸ hyr)
      obtain ⟨U, hUo, hyU, hU⟩ := exists_open_rightHandSet_zero hr0 hy hyr
      exact ⟨U, hUo, hyU, fun w hw =>
        Or.inr ⟨(hU w hw).1, Or.inl ⟨r, hr0, hrz, (hU w hw).2⟩⟩⟩
    · exact ⟨_, isOpen_comesFromLower η ε, hL, subset_union_left⟩
  have hone : ∀ q ∈ η.criticalOfIndex 1, ∀ x, g x ∈ Ioo (0 : ℝ) 1 → x ∈ η.rightHandSet q →
      ∃ (D : ModelDisc η q 1), 1 / 4 < g q - D.radius ^ 2 := by
    intro q hq x _ _
    exact exists_shrunk_disc η hq (by rw [h₁ q hq]; norm_num)
  have hhandle : ∀ q ∈ η.criticalOfIndex 1, ∀ x, g x ∈ Ioo (0 : ℝ) 1 → x ∈ η.rightHandSet q →
      ∀ Q : Set c.total, (∀ (s : ℝ) (y : c.total), g y ∈ Ioo (0 : ℝ) 1 → flow η s y ∈ Q →
        y ∈ Q) → (∀ y, g y ∈ Ioo (0 : ℝ) 1 → y ∈ η.rightHandSet q → y ∈ Q) →
      (∀ w, g w ∈ Ioo (1 / 4 : ℝ) (3 / 8) → w ∈ η.leftHandSet q →
        ∃ U : Set c.total, IsOpen U ∧ w ∈ U ∧ U ⊆ Q) →
      ∃ U : Set c.total, IsOpen U ∧ x ∈ U ∧ U ⊆ Q := by
    intro q hq x hx hxq Q hQflow hQq hQcore
    obtain ⟨D, hD⟩ := hone q hq x hx hxq
    set s := D.radius with hs
    have hs0 : 0 < s := D.radius_pos
    have hqc : q ∈ g.criticalPoints := hq.1
    set e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1 with he
    have hen : ‖e‖ = 1 := by rw [he, PiLp.norm_single, norm_one]
    have hcore : ∀ σ : ℝ, |σ| = 1 → ∃ δ > 0, ∀ z₁ z₂, ‖z₁ - (σ * s) • e‖ < δ → ‖z₂‖ < δ →
        (z₁, z₂) ∈ D.domain ∧ D.toFun (z₁, z₂) ∈ Q := by
      intro σ hσ
      have hn : ‖(σ * s) • e‖ = s := by
        rw [norm_smul, hen, mul_one, Real.norm_eq_abs, abs_mul, hσ, one_mul, abs_of_pos hs0]
      have hdom : ((σ * s) • e, (0 : EuclideanSpace ℝ (Fin (k + 2 - 1)))) ∈ D.domain :=
        D.mem_domain _ (by
          change ‖(σ * s) • e‖ ≤ 2 * s
          rw [hn]
          linarith) (by simp [D.radius_pos.le])
      have hw : D.toFun ((σ * s) • e, 0) ∈ η.leftHandSet q :=
        D.mem_leftHandSet (by
          rw [hn]
          linarith)
      have hv : g (D.toFun ((σ * s) • e, 0)) = g q - s ^ 2 := by
        rw [D.value _ hdom]
        simp [hn]
      have hwI : g (D.toFun ((σ * s) • e, 0)) ∈ Ioo (1 / 4 : ℝ) (3 / 8) := by
        rw [hv]
        refine ⟨hD, ?_⟩
        rw [h₁ q hq]
        have := pow_pos hs0 2
        linarith
      obtain ⟨U, hUo, hwU, hU⟩ := hQcore _ hwI hw
      have hnhds : D.domain ∩ D.toFun ⁻¹' U ∈
          𝓝 ((σ * s) • e, (0 : EuclideanSpace ℝ (Fin (k + 2 - 1)))) := by
        refine inter_mem (D.isOpen_domain.mem_nhds hdom) ?_
        exact ((D.contMDiffOn.continuousOn.continuousAt
          (D.isOpen_domain.mem_nhds hdom))).preimage_mem_nhds (hUo.mem_nhds hwU)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
      refine ⟨δ, hδ, fun z₁ z₂ hz₁ hz₂ => ?_⟩
      have hm : (z₁, z₂) ∈ Metric.ball ((σ * s) • e,
          (0 : EuclideanSpace ℝ (Fin (k + 2 - 1)))) δ := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_zero_right]
        exact ⟨hz₁, hz₂⟩
      exact ⟨(hball hm).1, hU (hball hm).2⟩
    obtain ⟨δ₁, hδ₁, hc₁⟩ := hcore 1 abs_one
    obtain ⟨δ₂, hδ₂, hc₂⟩ := hcore (-1) (by rw [abs_neg, abs_one])
    set δ := min (min δ₁ δ₂) s with hδ
    have hδ0 : 0 < δ := lt_min (lt_min hδ₁ hδ₂) hs0
    set S : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin (k + 2 - 1))) :=
      D.domain ∩ {z | ‖z.1‖ < s ∧ ‖z.2‖ < δ} with hS
    have hSo : IsOpen S := D.isOpen_domain.inter
      ((isOpen_lt continuous_fst.norm continuous_const).inter
        (isOpen_lt continuous_snd.norm continuous_const))
    set W : Set c.total := D.toFun '' D.domain ∩ D.inv ⁻¹' S with hW
    have hWo : IsOpen W :=
      D.contMDiffOn_inv.continuousOn.isOpen_inter_preimage D.isOpen_image hSo
    have h0 : (0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin (k + 2 - 1))) ∈ D.domain :=
      D.mem_domain 0 (by simp [D.radius_pos.le]) (by simp [D.radius_pos.le])
    have hqW : q ∈ W := by
      refine ⟨⟨0, h0, D.apply_zero⟩, ?_⟩
      have e : D.inv q = 0 := by
        have h := D.inv_apply 0 h0
        rwa [D.apply_zero] at h
      rw [mem_preimage, e]
      exact ⟨h0, by simpa using hs0, by simpa using hδ0⟩
    have hlim := (mem_rightHandSet_iff η hx hqc).mp hxq
    obtain ⟨t, ht⟩ := (hlim.eventually (hWo.mem_nhds hqW)).exists
    refine ⟨{y | g y ∈ Ioo (0 : ℝ) 1} ∩ flow η t ⁻¹' W,
      isOpen_value_Ioo.inter (hWo.preimage (continuous_flow_point η t)), ⟨hx, ht⟩, ?_⟩
    rintro y ⟨hy, hyW⟩
    refine hQflow t y hy ?_
    set w := flow η t y with hwdef
    have hwI : g w ∈ Ioo (0 : ℝ) 1 := value_flow_mem_Ioo η hy t
    obtain ⟨hwi, hwS⟩ := hyW
    obtain ⟨hdomw, hww⟩ := D.apply_inv w hwi
    set z₁ := (D.inv w).1 with hz₁
    set z₂ := (D.inv w).2 with hz₂
    have hz1s : ‖z₁‖ < s := hwS.2.1
    have hz2δ : ‖z₂‖ < δ := hwS.2.2
    have hz2s : ‖z₂‖ < s := hz2δ.trans_le (min_le_right _ _)
    by_cases hzero : z₁ = 0
    · refine hQq w hwI ?_
      have e : D.toFun (0, z₂) = w := by
        rw [← hzero]
        exact hww
      rw [← e]
      exact toFun_mem_rightHandSet D (by linarith)
    have hzn : 0 < ‖z₁‖ := norm_pos_iff.mpr hzero
    set τ : ℝ := Real.log (‖z₁‖ / s) with hτ
    have hτ0 : τ ≤ 0 := Real.log_nonpos (div_nonneg hzn.le hs0.le) ((div_le_one hs0).mpr hz1s.le)
    have hexp : Real.exp τ = ‖z₁‖ / s := Real.exp_log (div_pos hzn hs0)
    have hexp' : Real.exp (-τ) = s / ‖z₁‖ := by rw [Real.exp_neg, hexp, inv_div]
    set α : ℝ → c.total := fun a => D.toFun (Real.exp (-1 * a) • z₁, Real.exp (1 * a) • z₂) with hα
    have hdom : ∀ a, τ ≤ a → a ≤ 0 →
        (Real.exp (-1 * a) • z₁, Real.exp (1 * a) • z₂) ∈ D.domain := by
      intro a haτ ha0
      refine D.mem_domain _ ?_ ?_
      · change ‖Real.exp (-1 * a) • z₁‖ ≤ 2 * s
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, neg_one_mul]
        have h : Real.exp (-a) ≤ s / ‖z₁‖ := hexp' ▸ Real.exp_le_exp.mpr (by linarith)
        have h' := mul_le_mul_of_nonneg_right h (norm_nonneg z₁)
        rw [div_mul_cancel₀ _ hzn.ne'] at h'
        linarith
      · change ‖Real.exp (1 * a) • z₂‖ ≤ 2 * s
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        refine le_trans (mul_le_of_le_one_left (norm_nonneg _) ?_) (by linarith)
        exact Real.exp_le_one_iff.mpr (by linarith)
    have hsmem : ∀ a : ℝ, |a| ≤ |τ| → 0 ≤ a * τ → τ ≤ a ∧ a ≤ 0 := by
      intro a ha hat
      rw [abs_of_nonpos hτ0] at ha
      rcases hτ0.lt_or_eq with hneg | heq
      · have ha0 : a ≤ 0 := by
          by_contra h
          exact absurd hat (not_le.mpr (mul_neg_of_pos_of_neg (not_le.mp h) hneg))
        exact ⟨by linarith [neg_le_abs a], ha0⟩
      · rw [heq, neg_zero] at ha
        have h := abs_nonpos_iff.mp ha
        exact ⟨by rw [h, heq], h.le⟩
    have hcurve : ∀ a, τ ≤ a → a ≤ 0 → HasMFDerivAt 𝓘(ℝ) (cobordismModel (k + 1)) α a
        ((1 : ℝ →L[ℝ] ℝ).smulRight (η.toFun (α a))) := fun a haτ ha0 => by
      have h := D.hasMFDerivAt_curve (σ := 1) (hdom a haτ ha0)
      rw [one_smul] at h
      exact h
    obtain ⟨a, ha⟩ := exists_flow_eq_of_integralCurve (η := η) (α := α) (t := τ)
      (fun a h1 h2 => hcurve a (hsmem a h1 h2).1 (hsmem a h1 h2).2)
      (fun a h1 h2 => apply_toFun_mem_Ioo D (hdom a (hsmem a h1 h2).1 (hsmem a h1 h2).2))
    have hα0 : α 0 = w := by
      change D.toFun (Real.exp (-1 * 0) • z₁, Real.exp (1 * 0) • z₂) = w
      rw [mul_zero, mul_zero, Real.exp_zero, one_smul, one_smul]
      exact hww
    have hατ : α τ = D.toFun ((s / ‖z₁‖) • z₁, (‖z₁‖ / s) • z₂) := by
      change D.toFun (Real.exp (-1 * τ) • z₁, Real.exp (1 * τ) • z₂) = _
      rw [neg_one_mul, one_mul, hexp, hexp']
    refine hQflow a w hwI ?_
    rw [← hα0, ← ha, hατ]
    have hz2' : ‖(‖z₁‖ / s) • z₂‖ < δ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hzn.le hs0.le)]
      exact lt_of_le_of_lt
        (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hs0).mpr hz1s.le)) hz2δ
    have hz1e : z₁ = z₁ 0 • e := by
      ext i
      rw [Subsingleton.elim i 0, he]
      simp
    have hz1n : ‖z₁‖ = |z₁ 0| := by
      conv_lhs => rw [hz1e]
      rw [norm_smul, hen, mul_one, Real.norm_eq_abs]
    have hmem : ∀ σ : ℝ, (s / ‖z₁‖) • z₁ = (σ * s) • e → ∀ δ', δ ≤ δ' → 0 < δ' →
        ‖(s / ‖z₁‖) • z₁ - (σ * s) • e‖ < δ' := by
      intro σ h δ' _ hδ'
      rw [h, sub_self, norm_zero]
      exact hδ'
    have hsign : ∀ σ : ℝ, z₁ 0 = σ * ‖z₁‖ → (s / ‖z₁‖) • z₁ = (σ * s) • e := by
      intro σ h
      conv_lhs => arg 2; rw [hz1e, h]
      rw [smul_smul]
      congr 1
      field_simp
    have hδ₁' : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hδ₂' : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
    rcases le_total 0 (z₁ 0) with hpos | hneg
    · have h := hsign 1 (by rw [one_mul, hz1n, abs_of_nonneg hpos])
      exact (hc₁ _ _ (hmem 1 h δ₁ hδ₁' hδ₁) (hz2'.trans_le hδ₁')).2
    · have h := hsign (-1) (by rw [neg_one_mul, hz1n, abs_of_nonpos hneg, neg_neg])
      exact (hc₂ _ _ (hmem (-1) h δ₂ hδ₂' hδ₂) (hz2'.trans_le hδ₂')).2
  have hhit : ∀ q ∈ η.criticalOfIndex 1, ∀ w, g w ∈ Ioo (1 / 4 : ℝ) (3 / 8) →
      w ∈ η.leftHandSet q → ∃ t : ℝ, g (flow η t w) = 1 / 4 ∧ flow η t w ∈ η.leftHandSet q := by
    intro q hq w hw hl
    have hwI : g w ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hex : ∃ T : ℝ, T ≤ 0 ∧ g (flow η T w) < 1 / 4 := by
      rcases hbelow w hwI (by linarith [hw.2]) with ⟨r, hr, hrw, hwr⟩ | ⟨t, ht, hv⟩
      · have hr0 : r ∈ η.criticalOfIndex 0 := by
          rcases hsmall r hr (by linarith [hw.2]) with h' | h'
          · exact h'
          · rw [h₁ r h'] at hrw
            exact absurd hw.2 (not_lt.mpr hrw)
        have hlim := (mem_rightHandSet_iff η hwI hr).mp hwr
        have hg : Tendsto (fun s => g (flow η s w)) atBot (𝓝 (g r)) :=
          (g.contMDiff.continuous.tendsto r).comp hlim
        have hlt : g r < 1 / 4 := by
          rw [h₀ r hr0]
          norm_num
        obtain ⟨T, h, h'⟩ := ((hg.eventually (gt_mem_nhds hlt)).and
          (eventually_le_atBot (0 : ℝ))).exists
        exact ⟨T, h', h⟩
      · exact ⟨t, ht, hv.trans (by rw [hε]; norm_num)⟩
    obtain ⟨T, hT0, hTv⟩ := hex
    obtain ⟨t, -, htv⟩ := intermediate_value_Icc hT0
      (g.contMDiff.continuous.comp (continuous_flow_time η w)).continuousOn
      (show (1 / 4 : ℝ) ∈ Icc (g (flow η T w)) (g (flow η 0 w)) from
        ⟨hTv.le, by rw [flow_zero]; exact hw.1.le⟩)
    exact ⟨t, htv, (flow_mem_leftHandSet_iff hwI hq.1 t).mpr hl⟩
  have hPo : IsOpen P := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    obtain ⟨hxI, h | ⟨q, hq, h, hTq⟩⟩ := hx
    · obtain ⟨U, hUo, hxU, hU⟩ := exists_open_rightHandSet_zero hz hxI h
      exact mem_of_superset (hUo.mem_nhds hxU) fun w hw => ⟨(hU w hw).1, Or.inl (hU w hw).2⟩
    obtain ⟨U, hUo, hxU, hU⟩ := hhandle q hq x hxI h P hPflow
      (fun y hy h => ⟨hy, Or.inr ⟨q, hq, h, hTq⟩⟩) fun w hw hl => by
        have hwI : g w ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hw.1], by linarith [hw.2]⟩
        obtain ⟨t, htv, htl⟩ := hhit q hq w hw hl
        have htI : g (flow η t w) ∈ Ioo (0 : ℝ) 1 := value_flow_mem_Ioo η hwI t
        obtain ⟨U, hUo, hwU, hU⟩ := (hlowopen _ htI (by rw [htv]; norm_num)).1 (hTq _ htv htl)
        refine ⟨{y | g y ∈ Ioo (0 : ℝ) 1} ∩ flow η t ⁻¹' U,
          isOpen_value_Ioo.inter (hUo.preimage (continuous_flow_point η t)), ⟨hwI, hwU⟩,
          fun y hy => hPflow t y hy.1 (hU hy.2)⟩
    exact mem_of_superset (hUo.mem_nhds hxU) hU
  have hNo : IsOpen N := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    rcases hx with hx | ⟨hxI, ⟨r, hr, hrz, h⟩ | ⟨q, hq, h, hFq⟩⟩
    · exact mem_of_superset ((isOpen_comesFromLower η ε).mem_nhds hx) subset_union_left
    · obtain ⟨U, hUo, hxU, hU⟩ := exists_open_rightHandSet_zero hr hxI h
      exact mem_of_superset (hUo.mem_nhds hxU) fun w hw =>
        Or.inr ⟨(hU w hw).1, Or.inl ⟨r, hr, hrz, (hU w hw).2⟩⟩
    obtain ⟨U, hUo, hxU, hU⟩ := hhandle q hq x hxI h N hNflow
      (fun y hy h => Or.inr ⟨hy, Or.inr ⟨q, hq, h, hFq⟩⟩) fun w hw hl => by
        have hwI : g w ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hw.1], by linarith [hw.2]⟩
        obtain ⟨t, htv, htl⟩ := hhit q hq w hw hl
        have htI : g (flow η t w) ∈ Ioo (0 : ℝ) 1 := value_flow_mem_Ioo η hwI t
        obtain ⟨U, hUo, hwU, hU⟩ := (hlowopen _ htI (by rw [htv]; norm_num)).2 (hFq _ htv htl)
        refine ⟨{y | g y ∈ Ioo (0 : ℝ) 1} ∩ flow η t ⁻¹' U,
          isOpen_value_Ioo.inter (hUo.preimage (continuous_flow_point η t)), ⟨hwI, hwU⟩,
          fun y hy => hNflow t y hy.1 (hU hy.2)⟩
    exact mem_of_superset (hUo.mem_nhds hxU) hU
  have hcover : ∀ y, g y ≤ 1 / 2 → y ∈ P ∨ y ∈ N := by
    intro y hy
    rcases (g.mem_Icc y).1.lt_or_eq with h0 | h0
    swap
    · refine Or.inr (Or.inl ⟨0, le_rfl, ?_⟩)
      rw [flow_zero, ← h0, hε]
      norm_num
    have hyI : g y ∈ Ioo (0 : ℝ) 1 := ⟨h0, by linarith⟩
    rcases hbelow y hyI hy with ⟨r, hr, hry, hyr⟩ | hL
    swap
    · exact Or.inr (Or.inl hL)
    rcases hsmall r hr (hry.trans hy) with hr0 | hr1
    · rcases eq_or_ne r z with e | e
      · exact Or.inl ⟨hyI, Or.inl (e ▸ hyr)⟩
      · exact Or.inr (Or.inr ⟨hyI, Or.inl ⟨r, hr0, e, hyr⟩⟩)
    · rcases hTF r hr1 with h | h
      · exact Or.inl ⟨hyI, Or.inr ⟨r, hr1, hyr, h⟩⟩
      · exact Or.inr (Or.inr ⟨hyI, Or.inr ⟨r, hr1, hyr, h⟩⟩)
  have hdisj : ∀ y, y ∈ P → y ∉ N := by
    rintro y ⟨hyI, hyP⟩ hyN
    have hfrom : ∃ r ∈ g.criticalPoints, y ∈ η.rightHandSet r ∧
        (r = z ∨ (r ∈ η.criticalOfIndex 1 ∧ T r)) := by
      rcases hyP with h | ⟨q, hq, h, hTq⟩
      · exact ⟨z, hz.1, h, Or.inl rfl⟩
      · exact ⟨q, hq.1, h, Or.inr ⟨hq, hTq⟩⟩
    obtain ⟨r, hr, hyr, hrcase⟩ := hfrom
    rcases hyN with hL | ⟨-, ⟨r', hr', hrz, h⟩ | ⟨q, hq, h, hFq⟩⟩
    · exact notMem_comesFromLower hr (le_trans (by rw [hε]; norm_num) (hval r hr)) hyr hL
    · have e : r = r' := by
        by_contra hne
        exact disjoint_left.mp (disjoint_rightHandSet η hne) hyr h
      rcases hrcase with rfl | ⟨⟨_, h1⟩, -⟩
      · exact hrz e.symm
      · obtain ⟨_, h0⟩ := hr'
        subst e
        omega
    · have e : r = q := by
        by_contra hne
        exact disjoint_left.mp (disjoint_rightHandSet η hne) hyr h
      subst e
      rcases hrcase with rfl | ⟨-, hTq⟩
      · obtain ⟨_, h0⟩ := hz
        obtain ⟨_, h1⟩ := hq
        omega
      · obtain ⟨D, hD⟩ := exists_shrunk_disc (a := 1 / 4) η hq (by rw [h₁ r hq]; norm_num)
        set e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1 with he
        have hen : ‖e₁‖ = 1 := by rw [he, PiLp.norm_single, norm_one]
        have hn : ‖D.radius • e₁‖ = D.radius := by
          rw [norm_smul, hen, mul_one, Real.norm_of_nonneg D.radius_pos.le]
        have hdom : (D.radius • e₁, (0 : EuclideanSpace ℝ (Fin (k + 2 - 1)))) ∈ D.domain :=
          D.mem_domain _ (by
            change ‖D.radius • e₁‖ ≤ 2 * D.radius
            rw [hn]
            linarith [D.radius_pos]) (by simp [D.radius_pos.le])
        have hwl : D.toFun (D.radius • e₁, 0) ∈ η.leftHandSet r :=
          D.mem_leftHandSet (by
            rw [hn]
            linarith [D.radius_pos])
        have hwv : g (D.toFun (D.radius • e₁, 0)) = g r - D.radius ^ 2 := by
          rw [D.value _ hdom]
          simp [hn]
        have hwI : g (D.toFun (D.radius • e₁, 0)) ∈ Ioo (1 / 4 : ℝ) (3 / 8) := by
          rw [hwv]
          refine ⟨hD, ?_⟩
          rw [h₁ r hq]
          have := pow_pos D.radius_pos 2
          linarith
        obtain ⟨t, htv, htl⟩ := hhit r hq _ hwI hwl
        exact hFq _ htv htl (hTq _ htv htl)
  have hzv : g z = 1 / 8 := h₀ z hz
  have hzI : g z ∈ Ioo (0 : ℝ) 1 := by rw [hzv]; norm_num
  have hzP : z ∈ P := by
    refine ⟨hzI, Or.inl ((mem_rightHandSet_iff η hzI hz.1).mpr ?_)⟩
    simp only [flow_criticalPoint η hz.1]
    exact tendsto_const_nhds
  obtain ⟨v, hv, hjoin⟩ := exists_joinedIn_lower p hp η hV (fun r hr => by
    obtain ⟨i, hi, hri⟩ := hidx r hr
    match i, hi, hri with
    | 0, _, hri => exact Or.inl (by rw [h₀ r hri]; norm_num)
    | 1, _, hri => exact Or.inl (by rw [h₁ r hri]; norm_num)
    | i + 2, hi, hri => exact Or.inr ⟨i + 2, by omega, hi, hri, h₂ _ (by omega) r hri⟩)
    (x := z) (by rw [hzv]; norm_num)
  have hvN : v ∈ N := by
    refine Or.inl ⟨0, le_rfl, ?_⟩
    rw [flow_zero, hv, hε]
    norm_num
  obtain ⟨γ, hγ⟩ := hjoin
  have hpre := isPreconnected_range γ.continuous P N hPo hNo
    (by
      rintro _ ⟨s, rfl⟩
      exact hcover _ (hγ s))
    ⟨z, ⟨0, γ.source⟩, hzP⟩ ⟨v, ⟨1, γ.target⟩, hvN⟩
  obtain ⟨y, -, hyP, hyN⟩ := hpre
  exact hdisj y hyP hyN

end Novikov.SmoothCobordism.Slide
