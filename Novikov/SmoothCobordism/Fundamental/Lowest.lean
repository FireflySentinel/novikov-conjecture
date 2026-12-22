module

public import Novikov.SmoothCobordism.Fundamental.Bottom
public import Novikov.SmoothCobordism.Fundamental.Free
public import Novikov.SmoothCobordism.Fundamental.Level
public import Novikov.SmoothCobordism.Fundamental.Whitney
public import Novikov.SmoothCobordism.Slide.Zero
public import Novikov.SmoothCobordism.Rearrange.Isotopy

@[expose] public section

noncomputable section

open Set Function Filter Topology OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.Topology.SingularHomology.Endpoints
open Novikov.SmoothCobordism.HandleHomology

namespace Novikov.SmoothCobordism.RelativeCobordism

universe u

open MorseFunction MorseFunction.GradientLikeField LevelGroup Slide Whitney

theorem pathConnectedSpace_of_subsingleton_homology_one {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] (A : Set X) (hA : A.Nonempty)
    (h : Subsingleton (Relative.Homology ℤ A 1)) : PathConnectedSpace A := by
  classical
  obtain ⟨a, ha⟩ := hA
  refine isPathConnected_iff_pathConnectedSpace.1 ⟨a, ha, fun {b} hb => ?_⟩
  by_contra hab
  set φ : X → ℤ := fun y => if JoinedIn A a y then 0 else 1 with hφ
  set ev : Chains ℤ X 0 →ₗ[ℤ] ℤ :=
    Finsupp.linearCombination ℤ fun σ : SingularSimplex X 0 => φ (σ (vertex 0)) with hev
  have hgen : ∀ σ : SingularSimplex X 0, ev (generator σ) = φ (σ (vertex 0)) := by
    intro σ
    change Finsupp.linearCombination ℤ _ (Finsupp.single σ 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
  have hsim : ∀ σ ∈ simplicesIn A 1, ev (boundary ℤ 0 (generator σ)) = 0 := by
    intro σ hσ
    have : ContractibleSpace (Simplex 1) :=
      (OAI.Analysis.FunctionSimplex.convex_stdSimplex ℝ _).contractibleSpace
        ⟨_, (vertex 0 : Simplex 1).2⟩
    have hj : JoinedIn A ((σ.comp (facet 0)) (vertex 0)) ((σ.comp (facet 1)) (vertex 0)) :=
      ⟨(PathConnectedSpace.somePath (facet 0 (vertex 0)) (facet 1 (vertex 0))).map σ.continuous,
        fun t => hσ _⟩
    have e : φ ((σ.comp (facet 0)) (vertex 0)) = φ ((σ.comp (facet 1)) (vertex 0)) := by
      have e' : JoinedIn A a ((σ.comp (facet 0)) (vertex 0)) ↔
          JoinedIn A a ((σ.comp (facet 1)) (vertex 0)) :=
        ⟨fun h => h.trans hj, fun h => h.trans hj.symm⟩
      simp only [hφ, e']
    rw [boundary_generator, map_sum, Fin.sum_univ_two, map_smul, map_smul, hgen, hgen, e]
    simp
  have hsup : ∀ s ∈ supportedIn ℤ A 1, ev (boundary ℤ 0 s) = 0 := by
    intro s hs
    have hsum : ∑ σ ∈ s.support, s σ • generator (R := ℤ) σ = s := by
      conv_rhs => rw [← Finsupp.sum_single s]
      refine Finset.sum_congr rfl fun σ _ => ?_
      change s σ • Finsupp.single σ (1 : ℤ) = Finsupp.single σ (s σ)
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [← hsum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun σ hσ => ?_
    have hσA : σ ∈ simplicesIn A 1 := hs hσ
    rw [map_smul, map_smul, hsim σ hσA, smul_zero]
  set z : Chains ℤ X 1 :=
    pathLift ℤ a (generator (ContinuousMap.const _ b)) with hz
  have haug : augment ℤ (generator (R := ℤ) (ContinuousMap.const (Simplex 0) b)) = 1 := by
    exact augment_generator ℤ _
  have hbz : boundary ℤ 0 z = generator (ContinuousMap.const _ b) -
      generator (ContinuousMap.const _ a) := by
    rw [hz, boundary_pathLift, haug, one_smul]
  have hmem : boundary ℤ 0 z ∈ supportedIn ℤ A 0 := by
    rw [hbz]
    exact Submodule.sub_mem _ (generator_mem_supported fun _ => hb)
      (generator_mem_supported fun _ => ha)
  have hcyc : (Submodule.Quotient.mk z : (Relative.complex ℤ A).M 1) ∈
      (Relative.complex ℤ A).cycles 1 :=
    (Submodule.Quotient.mk_eq_zero _).2 hmem
  obtain ⟨e, he⟩ := ((Relative.complex ℤ A).cycleClass_eq_zero_iff hcyc).1
    (h.elim _ _)
  obtain ⟨e, rfl⟩ := Submodule.Quotient.mk_surjective (supportedIn ℤ A 2) e
  have hs : boundary ℤ 1 e - z ∈ supportedIn ℤ A 1 :=
    (Submodule.Quotient.eq (supportedIn ℤ A 1)).1 he
  have h0 := hsup _ hs
  have hdd : boundary ℤ 0 (boundary ℤ 1 e) = 0 := (singularComplex ℤ X).d_sq 0 e
  rw [map_sub, hdd, zero_sub, map_neg, neg_eq_zero, hbz, map_sub, hgen,
    hgen] at h0
  change (if JoinedIn A a b then (0 : ℤ) else 1) - (if JoinedIn A a a then (0 : ℤ) else 1) = 0 at h0
  rw [ite_eq_right hab, ite_eq_left (JoinedIn.refl ha), sub_zero] at h0
  exact one_ne_zero h0

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

theorem pathConnectedSpace_lower_of_nice [ConnectedSpace c.total] {ξ : f.GradientLikeField}
    (hξ : ξ.IsNice) (hlow : ∀ l < 2, ξ.criticalOfIndex l = ∅)
    {E : Type u} [TopologicalSpace E] [SimplyConnectedSpace E] {π : Type u} [Group π]
    [MulAction π E] [ContinuousConstSMul π E] (P : C(E, c.total)) (hP : IsQuotientCoveringMap P π) :
    PathConnectedSpace V := by
  have hπ : ∀ (g : π) x, P (g • x) = P x := fun g _ => hP.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩
  have hsub : ∀ {a b : ℕ}, a ≤ b →
      f ⁻¹' Iic (niceLevel k a) ⊆ f ⁻¹' Iic (niceLevel k b) := fun h =>
    preimage_mono (Iic_subset_Iic.2 (niceLevel_strictMono.monotone h))
  have hslab : ∀ n, n + 1 ≤ k + 3 → ∀ i < 2, Subsingleton (Relative.Homology ℤ
      (sublevelPair P (f ⁻¹' Iic (niceLevel k n)) (f ⁻¹' Iic (niceLevel k (n + 1)))) i) := by
    intro n hn i hi
    rcases lt_or_ge n 2 with h | h
    · have : IsEmpty {q // q ∈ f.criticalPoints ∧
          f q ∈ Ioo (niceLevel k n) (niceLevel k (n + 1))} :=
        ⟨fun q => (hlow n h).le (hξ.mem_slab q.2.1 q.2.2)⟩
      have H := handleBasis_sublevel ξ.speedFlow P hP hπ (l := i + 2) (by omega)
        (niceLevel_nonneg (k := k) n) (niceLevel_strictMono n.lt_succ_self) (niceLevel_le_one hn)
        (fun _ hq => ⟨hξ.ne_niceLevel hq _, hξ.ne_niceLevel hq _⟩)
        fun q hq hm => ((hlow n h).le (hξ.mem_slab hq hm)).elim
      exact H.1 i (by omega)
    · exact (hξ.handleBasis P hP hπ h hn).1 i (by omega)
  have hchain : ∀ m, m ≤ k + 3 → ∀ i < 2, Subsingleton (Relative.Homology ℤ
      (sublevelPair P (f ⁻¹' Iic (niceLevel k 0)) (f ⁻¹' Iic (niceLevel k m))) i) := by
    intro m hm i hi
    induction m with
    | zero => exact subsingleton_relative_univ (eq_univ_of_forall fun x => x.2) i
    | succ m ih =>
      exact subsingleton_of_triple P (hsub (Nat.zero_le _)) (hsub m.le_succ) (ih (by omega))
        (hslab m hm i hi)
  have htop : f ⁻¹' Iic (niceLevel k (k + 3)) ⊆ f ⁻¹' Iic 1 :=
    preimage_mono (Iic_subset_Iic.2 (niceLevel_le_one le_rfl))
  have hall : ∀ i < 2, Subsingleton (Relative.Homology ℤ
      (sublevelPair P (f ⁻¹' Iic (niceLevel k 0)) (f ⁻¹' Iic 1)) i) := fun i hi =>
    subsingleton_of_triple P (hsub (Nat.zero_le _)) htop (hchain _ le_rfl i hi)
      (hξ.subsingleton_top P hP hπ i)
  have huniv : f ⁻¹' Iic (1 : ℝ) = univ := eq_univ_of_forall fun x => (f.mem_Icc x).2
  have h0 : f ⁻¹' Iic (niceLevel k 0) = range c.lower := preimage_Iic_zero f
  let Y : Set c.total := f ⁻¹' Iic 1
  have hY : ∀ e : E, P e ∈ Y := fun e => (f.mem_Icc (P e)).2
  let ρ : E → P ⁻¹' Y := fun e => ⟨e, hY e⟩
  have hρ : Continuous ρ := continuous_id.subtype_mk _
  have : PathConnectedSpace (P ⁻¹' Y) :=
    (show Surjective ρ from fun e => ⟨e.1, rfl⟩).pathConnectedSpace hρ
  set A := sublevelPair P (f ⁻¹' Iic (niceLevel k 0)) Y with hA
  have hAne : A.Nonempty := by
    obtain ⟨e⟩ := (inferInstance : Nonempty E)
    obtain ⟨a, ha, -⟩ := exists_joined_of_subsingleton_homology_zero A (hall 0 (by omega)) (ρ e)
    exact ⟨a, ha⟩
  have : PathConnectedSpace A :=
    pathConnectedSpace_of_subsingleton_homology_one A hAne (hall 1 (by omega))
  have hmem : ∀ a : A, P a.1.1 ∈ range c.lower := fun a => h0 ▸ a.2
  let σ : A → range c.lower := fun a => ⟨P a.1.1, hmem a⟩
  have hσ : Continuous σ :=
    (P.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  have hσs : Surjective σ := by
    rintro ⟨y, hy⟩
    obtain ⟨e, he⟩ := hP.surjective y
    have h₁ : ρ e ∈ A := by
      change P e ∈ f ⁻¹' Iic (niceLevel k 0)
      rw [h0, he]
      exact hy
    exact ⟨⟨ρ e, h₁⟩, Subtype.ext he⟩
  have : PathConnectedSpace (range c.lower) := hσs.pathConnectedSpace hσ
  let e := c.lower_isSmoothEmbedding.isEmbedding.toHomeomorph
  exact e.symm.surjective.pathConnectedSpace e.symm.continuous

theorem exists_lowest_of_entry_eq_zero [ConnectedSpace c.total] {q s α β : ℕ} {x : c.total}
    {ξ : f.GradientLikeField} (hξ : ξ.IsNice) (hlow : ∀ l < q + 2, ξ.criticalOfIndex l = ∅)
    (m : Marking ξ q s α β x) (hm : m.value = niceLevel k (q + 3))
    (hπ : ∀ v : V, Bijective (FundamentalGroup.map
      ⟨c.lower, c.lower_isSmoothEmbedding.contMDiff.continuous⟩ v))
    {E : Type u} [TopologicalSpace E] [SimplyConnectedSpace E] {π : Type u} [Group π]
    [MulAction π E] [ContinuousConstSMul π E] (P : C(E, c.total)) (hP : IsQuotientCoveringMap P π)
    (i : Fin α) (hrow : ∀ b, m.entry i b = 0) :
    ∃ (ζ : f.GradientLikeField) (g : c.MorseFunction) (η : g.GradientLikeField),
      (∃ t, m.value < t ∧ t < niceValue k (q + 3) ∧
        ∀ y, f y ∉ Ioo m.value t → ζ.toFun y = ξ.toFun y) ∧
      η.toFun = ζ.toFun ∧ g.criticalPoints = f.criticalPoints ∧
      (∀ l, η.criticalOfIndex l = ξ.criticalOfIndex l) ∧ g (m.high i) = 1 / 4 ∧
      (∀ p ∈ f.criticalPoints, p ≠ m.high i → g p ∈ Ioo (1 / 2 : ℝ) 1) ∧
      (∀ᶠ y in 𝓝ˢ ((cobordismModel (k + 1)).boundary c.total), g y = f y) ∧
      HandleBasis P (fun g _ => hP.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩) (range c.lower)
        (g ⁻¹' Iic (1 / 2)) (q + 3) PUnit := by
  have hdim := m.dim_eq
  have hlow2 : ∀ l < 2, ξ.criticalOfIndex l = ∅ := fun l hl => hlow l (by omega)
  have := pathConnectedSpace_lower_of_nice hξ hlow2 P hP
  set b : ℝ := niceLevel k 1 with hb
  have hb0 : 0 < b := (niceLevel_nonneg (k := k) 0).trans_lt (niceLevel_strictMono (by omega))
  have hba : b < m.value := by
    rw [hm]
    exact niceLevel_strictMono (by omega)
  have hbc : ∀ p ∈ f.criticalPoints, b < f p := niceLevel_one_lt ξ hξ hlow2
  have hbase : IsGoodLevel ξ b b :=
    isGoodLevel_base ξ hπ hb0 (hba.trans m.value_lt_one) hbc
  have hgood : IsGoodLevel ξ b m.value := by
    rw [hm]
    exact isGoodLevel_nice ξ hξ hlow2 hbase (n := q + 2) (by omega) (by omega) (by omega)
  have hreg : IsRegularLevel f m.value := fun p hp => by
    rw [hm]
    exact hξ.ne_niceLevel hp _
  have hbelow : ∀ p ∈ f.criticalPoints, f p < m.value → ∃ j, m.low j = p := by
    intro p hp h
    have hidx : ξ.index p hp = q + 2 := by
      have h1 : ¬ ξ.index p hp < q + 2 := fun h' =>
        (hlow _ h').le (show p ∈ ξ.criticalOfIndex (ξ.index p hp) from ⟨hp, rfl⟩)
      have h2 : ¬ q + 3 ≤ ξ.index p hp := fun h' => by
        rw [hm, hξ.value_eq hp] at h
        refine absurd h (not_lt.2 ((niceLevel_lt_niceValue _).le.trans ?_))
        unfold niceValue
        gcongr
      omega
    have h3 : p ∈ ξ.criticalOfIndex (q + 2) := ⟨hp, hidx⟩
    rwa [← m.range_low] at h3
  have := m.pathConnectedSpace_of_good hreg hgood
  obtain ⟨F, Φ, hF, hF0, hFs, hF1, hdisj⟩ := m.exists_disjoint_of_entry_eq_zero
    (m.injective_interiorInclusion_of_good hreg hgood)
    (fun _ => m.injective_compl_belt_of_good hreg hgood hb0 hba hbc hbelow) i hrow
  have hav : m.value < niceValue k (q + 3) := hm ▸ niceLevel_lt_niceValue (q + 3)
  set t : ℝ := (m.value + niceValue k (q + 3)) / 2 with ht
  have hat : m.value < t := by linarith
  have htv : t < niceValue k (q + 3) := by linarith
  have ht1 : t < 1 := by
    refine htv.trans ((niceValue_lt_niceLevel (q + 3)).trans_le (niceLevel_le_one ?_))
    omega
  have hcrit : ∀ p ∈ f.criticalPoints, f p ∉ Icc m.value t := by
    intro p hp h
    rw [hξ.value_eq hp] at h
    rcases lt_or_ge (ξ.index p hp) (q + 3) with hn | hn
    · refine absurd h.1 (not_le.2 ?_)
      rw [hm]
      exact (niceValue_lt_niceLevel _).trans_le (niceLevel_strictMono.monotone (by omega))
    · refine absurd h.2 (not_le.2 (htv.trans_le ?_))
      unfold niceValue
      gcongr
  obtain ⟨ζ, heq, hidx, hleft, hright⟩ :=
    ξ.exists_field_of_isotopy m.level m.value_pos hat ht1 hcrit F hF hF0 hFs
  have hζ : ζ.IsNice := fun n p hp => hξ n p (hidx n ▸ hp)
  have hhigh : m.high i ∈ ξ.criticalOfIndex (q + 3) := m.range_high ▸ mem_range_self i
  have hfree : ∀ p ∈ f.criticalPoints, ¬ Rearrange.Link ζ p (m.high i) := by
    refine IsNice.not_link_of_disjoint hζ (l := q + 2) (hidx _ ▸ hhigh)
      (fun n hn => (hidx n).trans (hlow n hn)) fun z hz => ?_
    rw [hidx] at hz
    obtain ⟨j, rfl⟩ := m.range_low.symm ▸ hz
    refine disjoint_left.2 fun w hw hw' => ?_
    obtain ⟨y, rfl⟩ : w ∈ range m.level.incl := by
      rw [m.level.range_eq]
      change f w = m.value
      rw [hm]
      exact hw.2
    have h1 : y ∈ range (m.belt j) := by
      rw [m.range_belt, ← hright (m.low j)
        (m.range_low ▸ mem_range_self j : m.low j ∈ ξ.criticalOfIndex (q + 2)).1
        (m.apply_low_lt j)]
      exact hw.1
    have h2 : y ∈ range (Φ ∘ m.sphere i) := by
      have h3 : y ∈ m.level.incl ⁻¹' ζ.leftHandSet (m.high i) := hw'
      rw [hleft _ hhigh.1 (m.lt_apply_high i), hF1, ← m.range_sphere] at h3
      rw [range_comp]
      exact h3
    exact disjoint_left.1 (hdisj j) h2 h1
  obtain ⟨g, η, hgc, hη, hgidx, hgp, hgq, hbd, H⟩ :=
    ζ.exists_single_handle (p := m.high i) (l := q + 3) (hidx _ ▸ hhigh) (by omega) hfree P hP
  exact ⟨ζ, g, η, ⟨t, hat, htv, fun y hy => heq hy⟩, hη, hgc, fun l => (hgidx l).trans (hidx l), hgp, hgq, hbd, H⟩

end Novikov.SmoothCobordism.RelativeCobordism
