module

public import Novikov.HomotopySphere.EvenSurgery.OpenDuality
public import Novikov.HomotopySphere.EvenSurgery.Hurewicz
public import Novikov.StableHomeomorphism.End.Acyclic.Orientation
public import Novikov.LefschetzDuality.Interior

@[expose] public section

noncomputable section

open Set Function Topology unitInterval
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.LefschetzDuality
open Novikov.HomotopySphere.EvenSurgery
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

universe u

section Collar

variable {X : Type u} [TopologicalSpace X] {B : Set X} (C : Collar B)

def pushParameterFamily : C(I × I, I) :=
  ⟨fun p => ⟨p.2.1 + p.1.1 * (1 - p.2.1) / 2, by
    have h1 := p.1.2
    have h2 := p.2.2
    have h3 : 0 ≤ p.1.1 * (1 - p.2.1) := mul_nonneg h1.1 (sub_nonneg.2 h2.2)
    have h4 : p.1.1 * (1 - p.2.1) ≤ 1 - p.2.1 :=
      mul_le_of_le_one_left (sub_nonneg.2 h2.2) h1.2
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩, by
    refine Continuous.subtype_mk ?_ _
    fun_prop⟩

def pullParameterFamily : C(I × I, I) :=
  ⟨fun p => ⟨max 0 (2 * p.2.1 - 1), le_max_left _ _,
    max_le zero_le_one (by linarith [p.2.2.2])⟩, by
    refine Continuous.subtype_mk ?_ _
    fun_prop⟩

lemma pushParameterFamily_one (t : I) : pushParameterFamily (t, 1) = 1 := by
  refine Subtype.ext ?_
  change (1 : ℝ) + t.1 * (1 - 1) / 2 = 1
  ring

lemma pullParameterFamily_one (t : I) : pullParameterFamily (t, 1) = 1 := by
  refine Subtype.ext ?_
  change max (0 : ℝ) (2 * 1 - 1) = 1
  norm_num

def _root_.Novikov.LefschetzDuality.Collar.pushHomotopy : C(I × X, X) := C.stretch pushParameterFamily pushParameterFamily_one

def _root_.Novikov.LefschetzDuality.Collar.pushIn : C(X, X) :=
  C.pushHomotopy.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))

def _root_.Novikov.LefschetzDuality.Collar.pullOut : C(X, X) :=
  (C.stretch pullParameterFamily pullParameterFamily_one).comp
    ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id _))

lemma _root_.Novikov.LefschetzDuality.Collar.pushHomotopy_apply (t : I) (x : X) :
    C.pushHomotopy (t, x) = C.stretchFun (fun s => pushParameterFamily (t, s)) x := rfl

lemma _root_.Novikov.LefschetzDuality.Collar.pushIn_apply (x : X) :
    C.pushIn x = C.stretchFun (fun s => pushParameterFamily (1, s)) x := rfl

lemma _root_.Novikov.LefschetzDuality.Collar.pullOut_apply (x : X) :
    C.pullOut x = C.stretchFun (fun s => pullParameterFamily (0, s)) x := rfl

lemma _root_.Novikov.LefschetzDuality.Collar.pushIn_map (z : B × I) : C.pushIn (C.map z) =
    C.map (z.1, pushParameterFamily (1, z.2)) := by
  rw [C.pushIn_apply, Collar.stretchFun_map]

lemma _root_.Novikov.LefschetzDuality.Collar.pullOut_map (z : B × I) : C.pullOut (C.map z) =
    C.map (z.1, pullParameterFamily (0, z.2)) := by
  rw [C.pullOut_apply, Collar.stretchFun_map]

lemma _root_.Novikov.LefschetzDuality.Collar.pushIn_of_not {x : X} (hx : x ∉ Set.range C.map) : C.pushIn x = x := by
  rw [C.pushIn_apply, Collar.stretchFun_of_not _ hx]

lemma _root_.Novikov.LefschetzDuality.Collar.pullOut_of_not {x : X} (hx : x ∉ Set.range C.map) : C.pullOut x = x := by
  rw [C.pullOut_apply, Collar.stretchFun_of_not _ hx]

lemma coe_pushParameterFamily_one (s : I) :
    (pushParameterFamily (1, s) : ℝ) = (1 + s.1) / 2 := by
  change s.1 + (1 : ℝ) * (1 - s.1) / 2 = (1 + s.1) / 2
  ring

lemma _root_.Novikov.LefschetzDuality.Collar.pushHomotopy_zero (x : X) : C.pushHomotopy (0, x) = x := by
  rw [C.pushHomotopy_apply]
  have h : (fun s => pushParameterFamily (0, s)) = id := by
    funext s
    refine Subtype.ext ?_
    change s.1 + (0 : ℝ) * (1 - s.1) / 2 = s.1
    ring
  rw [h, Collar.stretchFun_id]

lemma _root_.Novikov.LefschetzDuality.Collar.pushHomotopy_notMem (t : I) {x : X} (hx : x ∉ B) : C.pushHomotopy (t, x) ∉ B := by
  rw [C.pushHomotopy_apply]
  refine Collar.stretchFun_not_mem _ (fun s hs h0 => ?_) hx
  have h1 : s.1 + t.1 * (1 - s.1) / 2 = 0 := congrArg Subtype.val h0
  have h2 : 0 ≤ t.1 * (1 - s.1) := mul_nonneg t.2.1 (sub_nonneg.2 s.2.2)
  exact hs (Subtype.ext (le_antisymm (show s.1 ≤ 0 by linarith) s.2.1))

lemma _root_.Novikov.LefschetzDuality.Collar.pushIn_notMem (x : X) : C.pushIn x ∉ B := by
  by_cases h : x ∈ Set.range C.map
  · obtain ⟨z, rfl⟩ := h
    rw [C.pushIn_map, C.mem_iff]
    intro h0
    have h1 := congrArg Subtype.val h0
    rw [coe_pushParameterFamily_one] at h1
    change (1 + z.2.1) / 2 = 0 at h1
    linarith [z.2.2.1]
  · rw [C.pushIn_of_not h]
    intro hx
    exact h ⟨(⟨x, hx⟩, 0), C.zero _⟩

lemma _root_.Novikov.LefschetzDuality.Collar.pullOut_pushIn (x : X) : C.pullOut (C.pushIn x) = x := by
  by_cases h : x ∈ Set.range C.map
  · obtain ⟨z, rfl⟩ := h
    rw [C.pushIn_map, C.pullOut_map]
    refine congrArg C.map (Prod.ext rfl (Subtype.ext ?_))
    change max (0 : ℝ) (2 * (pushParameterFamily (1, z.2) : ℝ) - 1) = z.2.1
    rw [coe_pushParameterFamily_one, show 2 * ((1 + z.2.1) / 2) - 1 = z.2.1 by ring,
      max_eq_right z.2.2.1]
  · rw [C.pushIn_of_not h, C.pullOut_of_not h]

lemma _root_.Novikov.LefschetzDuality.Collar.pushIn_notMem_below (x : X) : C.pushIn x ∉ C.below (1 / 2) := by
  rintro ⟨z, hz, e⟩
  by_cases h : x ∈ Set.range C.map
  · obtain ⟨y, rfl⟩ := h
    rw [C.pushIn_map] at e
    have h1 := congrArg (fun q => (q.2 : ℝ)) (C.closedEmbedding.injective e)
    rw [coe_pushParameterFamily_one] at h1
    change (z.2 : ℝ) < 1 / 2 at hz
    linarith [y.2.2.1]
  · rw [C.pushIn_of_not h] at e
    exact h ⟨z, e⟩

lemma _root_.Novikov.LefschetzDuality.Collar.pushIn_pullOut {x : X} (hx : x ∉ C.below (1 / 2)) : C.pushIn (C.pullOut x) = x := by
  by_cases h : x ∈ Set.range C.map
  · obtain ⟨z, rfl⟩ := h
    have hz : 1 / 2 ≤ (z.2 : ℝ) := not_lt.1 fun hlt => hx ⟨z, hlt, rfl⟩
    rw [C.pullOut_map, C.pushIn_map]
    refine congrArg C.map (Prod.ext rfl (Subtype.ext ?_))
    rw [coe_pushParameterFamily_one]
    change (1 + max (0 : ℝ) (2 * z.2.1 - 1)) / 2 = z.2.1
    rw [max_eq_right (by linarith)]
    ring
  · rw [C.pullOut_of_not h, C.pushIn_of_not h]

def _root_.Novikov.LefschetzDuality.Collar.interiorHomotopyEquiv : ContinuousMap.HomotopyEquiv X ↥(Bᶜ) where
  toFun := ⟨fun x => ⟨C.pushIn x, C.pushIn_notMem x⟩, C.pushIn.continuous.subtype_mk _⟩
  invFun := ⟨Subtype.val, continuous_subtype_val⟩
  left_inv := by
    refine ⟨ContinuousMap.Homotopy.symm ?_⟩
    exact { toContinuousMap := C.pushHomotopy
            map_zero_left := C.pushHomotopy_zero
            map_one_left := fun _ => rfl }
  right_inv := by
    refine ⟨ContinuousMap.Homotopy.symm ?_⟩
    exact
      { toFun := fun q => ⟨C.pushHomotopy (q.1, q.2.1), C.pushHomotopy_notMem q.1 q.2.2⟩
        continuous_toFun := (C.pushHomotopy.continuous.comp
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
        map_zero_left := fun x => Subtype.ext (C.pushHomotopy_zero x.1)
        map_one_left := fun _ => rfl }

end Collar

theorem nonempty_fundamentalFamily_homeomorph {X Z : Type u} [TopologicalSpace X]
    [TopologicalSpace Z] [T2Space X] [T2Space Z] {n : ℕ} (e : X ≃ₜ Z) {A : Set X} {A' : Set Z}
    (hA : e ⁻¹' A' = A) (μ : FundamentalFamily A' n) : Nonempty (FundamentalFamily A n) := by
  have hmaps (K : Set X) : MapsTo (e.symm : C(Z, X)) (e '' K)ᶜ Kᶜ := fun y hy h =>
    hy ⟨e.symm y, h, e.apply_symm_apply y⟩
  have hmA : MapsTo (e.symm : C(Z, X)) A' A := fun y hy => by
    rw [← hA]
    change e (e.symm y) ∈ A'
    rwa [e.apply_symm_apply]
  refine ⟨⟨fun K hK => push ℤ (e.symm : C(Z, X)) (n + 1) (μ.chain (e '' K) (hK.image e.continuous)),
    fun K hK => ?_, fun K L hK hL hKL => ?_, fun K hK x hx hxA => ?_⟩⟩
  · rw [← push_boundary]
    obtain ⟨a, ha, b, hb, hab⟩ :=
      Submodule.mem_sup.1 (μ.boundary_mem (e '' K) (hK.image e.continuous))
    rw [← hab, map_add]
    exact add_mem (Submodule.mem_sup_left (push_supportedIn ℤ _ hmA n ha))
      (Submodule.mem_sup_right (push_supportedIn ℤ _ (hmaps K) n hb))
  · have h := μ.sub_mem (e '' K) (e '' L) (hK.image e.continuous) (hL.image e.continuous)
      (image_mono hKL)
    obtain ⟨y, hy, b, hb, hyb⟩ := Submodule.mem_sup.1 h
    obtain ⟨d, ⟨a, rfl⟩, s, hs, hds⟩ := Submodule.mem_sup.1 hy
    rw [← map_sub, ← hyb, ← hds, map_add, map_add]
    refine add_mem (add_mem (Submodule.mem_sup_left (Submodule.mem_sup_left ?_))
      (Submodule.mem_sup_left (Submodule.mem_sup_right (push_supportedIn ℤ _ hmA (n + 1) hs))))
      (Submodule.mem_sup_right (push_supportedIn ℤ _ (hmaps K) (n + 1) hb))
    exact ⟨push ℤ (e.symm : C(Z, X)) (n + 2) a, (push_boundary ℤ _ (n + 1) a).symm⟩
  · have hj : IsOpenEmbedding (e.symm : C(Z, X)) := e.symm.isOpenEmbedding
    have hxA' : e x ∉ A' := fun h => hxA (hA ▸ h)
    have hgen := μ.isLocalGenerator (e '' K) (hK.image e.continuous) (e x)
      (mem_image_of_mem e hx) hxA'
    have h := (localGenerator_push hj hgen.1).1 hgen
    have hx' : (e.symm : C(Z, X)) (e x) = x := e.symm_apply_apply x
    rwa [hx'] at h

theorem nonempty_fundamentalFamily_of_collar {X : Type u} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [SimplyConnectedSpace X] {B : Set X} (C : Collar B) (n : ℕ)
    [ChartedSpace (Fin (n + 1) → ℝ) ↥(Bᶜ)] : Nonempty (FundamentalFamily B n) := by
  have : SimplyConnectedSpace ↥(Bᶜ) := C.interiorHomotopyEquiv.symm.simplyConnectedSpace
  have := small_of_secondCountable.{u} ↥(Bᶜ)
  let Y := Shrink.{0} ↥(Bᶜ)
  let : TopologicalSpace Y := TopologicalSpace.induced (equivShrink ↥(Bᶜ)).symm inferInstance
  let h : ↥(Bᶜ) ≃ₜ Y :=
    ((equivShrink ↥(Bᶜ)).symm.toHomeomorphOfIsInducing ⟨rfl⟩ : Y ≃ₜ ↥(Bᶜ)).symm
  have : SimplyConnectedSpace Y := h.symm.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨ν⟩ := Novikov.EndCollar.nonempty_orientationFamily (d := n + 1) (W := ↥(Bᶜ)) h
  let Z : Set ↥(Bᶜ) := {x | x.1 ∉ C.below (1 / 2)}
  have hZ : IsClosed Z :=
    (C.isOpen_below (by norm_num)).isClosed_compl.preimage continuous_subtype_val
  let A' : Set Z := {z | z.1.1 ∈ C.map '' {p | (p.2 : ℝ) = 1 / 2}}
  let q : ↥(Bᶜ) → Z := fun x =>
    ⟨⟨C.pushIn (C.pullOut x.1), C.pushIn_notMem _⟩, C.pushIn_notMem_below _⟩
  have hq : Continuous q :=
    ((C.pushIn.continuous.comp (C.pullOut.continuous.comp
      continuous_subtype_val)).subtype_mk _).subtype_mk _
  let r : C((univ : Set ↥(Bᶜ)), Z) := ⟨fun x => q x.1, hq.comp continuous_subtype_val⟩
  have hint : ∀ z : Z, z ∉ A' → (z : ↥(Bᶜ)) ∈ interior Z := by
    intro z hz
    let F : Set X := C.map '' {p | (p.2 : ℝ) ≤ 1 / 2}
    have hF : IsClosed F := C.closedEmbedding.isClosedMap _
      (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)
    have hzF : z.1.1 ∉ F := by
      rintro ⟨p, hp, e⟩
      rcases lt_or_eq_of_le (show (p.2 : ℝ) ≤ 1 / 2 from hp) with hlt | heq
      · exact z.2 ⟨p, hlt, e⟩
      · exact hz ⟨p, heq, e⟩
    refine mem_interior.2 ⟨{w : ↥(Bᶜ) | w.1 ∉ F}, fun w hw hb => hw ?_,
      hF.isOpen_compl.preimage continuous_subtype_val, hzF⟩
    obtain ⟨p, hp, e⟩ := hb
    exact ⟨p, le_of_lt (show (p.2 : ℝ) < 1 / 2 from hp), e⟩
  obtain ⟨μ⟩ := Novikov.EndCollar.nonempty_fundamentalFamily_of_retraction (dim := n) ν hZ
    (A := A') isOpen_univ (subset_univ _) r (fun x hx => by
      change ((q x.1 : Z) : ↥(Bᶜ)) = x.1
      exact Subtype.ext (C.pushIn_pullOut hx)) (fun x hx => by
      have hb : x.1.1 ∈ C.below (1 / 2) := not_not.1 hx
      obtain ⟨p, hp, e⟩ := hb
      refine ⟨(p.1, ⟨1 / 2, by norm_num, by norm_num⟩), rfl, ?_⟩
      change _ = C.pushIn (C.pullOut x.1.1)
      rw [← e, C.pullOut_map, C.pushIn_map]
      refine congrArg C.map (Prod.ext rfl (Subtype.ext ?_))
      rw [coe_pushParameterFamily_one]
      change (1 / 2 : ℝ) = (1 + max (0 : ℝ) (2 * p.2.1 - 1)) / 2
      change (p.2 : ℝ) < 1 / 2 at hp
      rw [max_eq_left (by linarith), add_zero]) hint
  let e : X ≃ₜ Z :=
    { toFun := fun x => ⟨⟨C.pushIn x, C.pushIn_notMem x⟩, C.pushIn_notMem_below x⟩
      invFun := fun z => C.pullOut z.1.1
      left_inv := C.pullOut_pushIn
      right_inv := fun z => Subtype.ext (Subtype.ext (C.pushIn_pullOut z.2))
      continuous_toFun := (C.pushIn.continuous.subtype_mk _).subtype_mk _
      continuous_invFun := C.pullOut.continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val) }
  refine nonempty_fundamentalFamily_homeomorph e ?_ μ
  ext x
  change C.pushIn x ∈ C.map '' {p | (p.2 : ℝ) = 1 / 2} ↔ x ∈ B
  by_cases h : x ∈ Set.range C.map
  · obtain ⟨y, rfl⟩ := h
    rw [C.pushIn_map, C.mem_iff]
    constructor
    · rintro ⟨p, hp, e⟩
      have h1 := congrArg (fun q => (q.2 : ℝ)) (C.closedEmbedding.injective e)
      rw [coe_pushParameterFamily_one] at h1
      change (p.2 : ℝ) = 1 / 2 at hp
      exact Subtype.ext (show (y.2 : ℝ) = 0 by linarith)
    · intro h0
      refine ⟨(y.1, pushParameterFamily (1, y.2)), ?_, rfl⟩
      change (pushParameterFamily (1, y.2) : ℝ) = 1 / 2
      rw [coe_pushParameterFamily_one, h0, Set.Icc.coe_zero, add_zero]
  · rw [C.pushIn_of_not h]
    constructor
    · rintro ⟨p, -, rfl⟩
      exact (h (mem_range_self p)).elim
    · intro hx
      exact (h ⟨(⟨x, hx⟩, 0), C.zero _⟩).elim

theorem exists_fundamentalFamily_restrict_relative {V : Type u} [TopologicalSpace V] [T2Space V]
    {n : ℕ} {A : Set V} (μ : FundamentalFamily A n) (Ω : TopologicalSpace.Opens V)
    (hΩ : Disjoint (Ω : Set V) A) :
    ∃ μ' : FundamentalFamily (∅ : Set Ω) n, ∀ (K : Set Ω) (hK : IsCompact K),
      ∃ w, push ℤ (Chains.inclusion (Ω : Set V)) (n + 1) (μ'.chain K hK) -
        μ.chain (Subtype.val '' K) (hK.image continuous_subtype_val) -
        Chains.boundary ℤ (n + 1) w ∈ supportedIn ℤ (Subtype.val '' K : Set V)ᶜ (n + 1) := by
  set j : C(Ω, V) := Chains.inclusion (Ω : Set V) with hj
  have hjo : IsOpenEmbedding j := Ω.isOpen.isOpenEmbedding_subtypeVal
  have hpre (K : Set Ω) : j ⁻¹' (Subtype.val '' K)ᶜ = Kᶜ := by
    rw [preimage_compl]
    exact congrArg compl (preimage_image_eq K Subtype.val_injective)
  have hi (K : Set Ω) (hK : IsCompact K) : IsCompact (Subtype.val '' K : Set V) :=
    hK.image continuous_subtype_val
  have hAK (K : Set Ω) : A ⊆ (Subtype.val '' K : Set V)ᶜ := by
    rintro a ha ⟨x, -, rfl⟩
    exact Set.disjoint_left.1 hΩ x.2 ha
  have hbdK (K : Set Ω) (hK : IsCompact K) : Chains.boundary ℤ n (μ.chain _ (hi K hK)) ∈
      supportedIn ℤ (Subtype.val '' K : Set V)ᶜ n :=
    (sup_le (fun c hc => supportedComplex_mono (hAK K) n hc) le_rfl :
      supportedIn ℤ A n ⊔ supportedIn ℤ (Subtype.val '' K : Set V)ᶜ n ≤
        supportedIn ℤ (Subtype.val '' K : Set V)ᶜ n) (μ.boundary_mem _ (hi K hK))
  have hrel (K : Set Ω) (hK : IsCompact K) :
      (supportedComplex ℤ (Subtype.val '' K : Set V)ᶜ).projection.f (n + 1) (μ.chain _ (hi K hK)) ∈
        (Relative.complex ℤ (Subtype.val '' K : Set V)ᶜ).cycles (n + 1) :=
    (supportedComplex ℤ _).projection_mem_cycles.2 (hbdK K hK)
  have key : ∀ (K : Set Ω) (hK : IsCompact K), ∃ c : Chains ℤ Ω (n + 1),
      (supportedComplex ℤ (Kᶜ : Set Ω)).projection.f (n + 1) c ∈
        (Relative.complex ℤ (Kᶜ : Set Ω)).cycles (n + 1) ∧
      ∃ w, push ℤ j (n + 1) c - μ.chain _ (hi K hK) - Chains.boundary ℤ (n + 1) w ∈
        supportedIn ℤ (Subtype.val '' K : Set V)ᶜ (n + 1) := by
    intro K hK
    have h := exists_relative_cycle_lift hjo (Subtype.val '' K : Set V)ᶜ
      (hi K hK).isClosed.isOpen_compl
      (eq_univ_of_forall fun y => by
        by_cases hy : y ∈ (Subtype.val '' K : Set V)
        · obtain ⟨x, -, rfl⟩ := hy
          exact Or.inl ⟨x, rfl⟩
        · exact Or.inr hy) n _ (hrel K hK)
    rwa [hpre K] at h
  choose c hc w hw using key
  have hbd (K : Set Ω) (hK : IsCompact K) :
      Chains.boundary ℤ n (c K hK) ∈ supportedIn ℤ (Kᶜ : Set Ω) n :=
    (supportedComplex ℤ (Kᶜ : Set Ω)).projection_mem_cycles.1 (hc K hK)
  refine ⟨⟨c, fun K hK => Submodule.mem_sup_right (hbd K hK), fun K L hK hL hKL => ?_,
    fun K hK x hx _ => ?_⟩, fun K hK => ⟨w K hK, hw K hK⟩⟩
  · have hcL : (supportedComplex ℤ (Kᶜ : Set Ω)).projection.f (n + 1) (c L hL) ∈
        (Relative.complex ℤ (Kᶜ : Set Ω)).cycles (n + 1) :=
      (supportedComplex ℤ (Kᶜ : Set Ω)).projection_mem_cycles.2
        (supportedComplex_mono (compl_subset_compl.2 hKL) n (hbd L hL))
    have hm : MapsTo j (Kᶜ : Set Ω) (Subtype.val '' K : Set V)ᶜ := fun y hy h => by
      exact hy ((Subtype.val_injective.mem_set_image).1 h)
    set ρ := Relative.inducedMap ℤ (Kᶜ : Set Ω) (Subtype.val '' K : Set V)ᶜ j hm with hρ
    have hq : ρ.QuasiIso := by
      have h : ∀ (T : Set Ω), T = j ⁻¹' (Subtype.val '' K)ᶜ →
          ∀ hm : MapsTo j T (Subtype.val '' K : Set V)ᶜ,
          (Relative.inducedMap ℤ T (Subtype.val '' K : Set V)ᶜ j hm).QuasiIso := by
        rintro T rfl hm
        refine Relative.excision ℤ j (hi K hK).isClosed.isOpen_compl hjo
          (eq_univ_of_forall fun y => ?_)
        by_cases hy : y ∈ (Subtype.val '' K : Set V)
        · obtain ⟨x, -, rfl⟩ := hy
          exact Or.inl ⟨x, rfl⟩
        · exact Or.inr hy
      exact h _ (hpre K).symm hm
    have hcls : ρ.homologyMap (n + 1)
        ((Relative.complex ℤ (Kᶜ : Set Ω)).cycleClass _ hcL) =
        ρ.homologyMap (n + 1)
        ((Relative.complex ℤ (Kᶜ : Set Ω)).cycleClass _ (hc K hK)) := by
      rw [ρ.homologyMap_cycleClass, ρ.homologyMap_cycleClass]
      refine ((Relative.complex ℤ (Subtype.val '' K : Set V)ᶜ).cycleClass_eq_iff _ _).2 ?_
      set π := (supportedComplex ℤ (Subtype.val '' K : Set V)ᶜ).projection with hπ
      have hwL : push ℤ j (n + 1) (c L hL) - μ.chain _ (hi L hL) -
          Chains.boundary ℤ (n + 1) (w L hL) ∈
          supportedIn ℤ (Subtype.val '' K : Set V)ᶜ (n + 1) :=
        supportedComplex_mono (compl_subset_compl.2 (image_mono hKL)) (n + 1) (hw L hL)
      have hfam := (sup_le (sup_le le_sup_left (le_sup_of_le_right fun c hc =>
          supportedComplex_mono (hAK K) (n + 1) hc)) le_sup_right :
        LinearMap.range (Chains.boundary ℤ (n + 1)) ⊔ supportedIn ℤ A (n + 1) ⊔
          supportedIn ℤ (Subtype.val '' K : Set V)ᶜ (n + 1) ≤
          LinearMap.range (Chains.boundary ℤ (n + 1)) ⊔
            supportedIn ℤ (Subtype.val '' K : Set V)ᶜ (n + 1))
        (μ.sub_mem _ _ (hi K hK) (hi L hL) (image_mono hKL))
      obtain ⟨_, ⟨a, rfl⟩, r, hr, har⟩ := Submodule.mem_sup.1 hfam
      have hdiff : push ℤ j (n + 1) (c L hL) - push ℤ j (n + 1) (c K hK) -
          Chains.boundary ℤ (n + 1) (w L hL - w K hK + a) ∈
            supportedIn ℤ (Subtype.val '' K : Set V)ᶜ (n + 1) := by
        have := add_mem (sub_mem hwL (hw K hK)) hr
        convert this using 1
        rw [map_add, map_sub, eq_sub_of_add_eq' har]
        abel
      refine ⟨π.f (n + 2) (w L hL - w K hK + a), ?_⟩
      have h0 := (Submodule.Quotient.mk_eq_zero _).2 hdiff
      change π.f (n + 1) _ = 0 at h0
      have h1 := (LinearMap.sub_mem_ker_iff (f := π.f (n + 1))).1 (LinearMap.mem_ker.2 h0)
      exact (π.comm (n + 1) _).symm.trans (h1.symm.trans (LinearMap.map_sub (π.f (n + 1)) _ _))
    have h := ((Relative.complex ℤ (Kᶜ : Set Ω)).cycleClass_eq_iff _ _).1 ((hq (n + 1)).1 hcls)
    obtain ⟨y, hy⟩ := h
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    set π := (supportedComplex ℤ (Kᶜ : Set Ω)).projection with hπ
    have h0 : π.f (n + 1) (c L hL - c K hK - Chains.boundary ℤ (n + 1) b) = 0 :=
      LinearMap.mem_ker.1 ((LinearMap.sub_mem_ker_iff (f := π.f (n + 1))).2
        ((LinearMap.map_sub (π.f (n + 1)) _ _).trans
          (hy.symm.trans (π.comm (n + 1) b).symm)))
    have hmem := (Submodule.Quotient.mk_eq_zero _).1 h0
    refine Submodule.mem_sup.2 ⟨Chains.boundary ℤ (n + 1) b, Submodule.mem_sup_left ⟨b, rfl⟩,
      _, hmem, ?_⟩
    abel
  · have hxc : (supportedComplex ℤ ({x}ᶜ : Set Ω)).projection.f (n + 1) (c K hK) ∈
        (Relative.complex ℤ ({x}ᶜ : Set Ω)).cycles (n + 1) :=
      (supportedComplex ℤ ({x}ᶜ : Set Ω)).projection_mem_cycles.2
        (supportedComplex_mono (compl_subset_compl.2 (singleton_subset_iff.2 hx)) n (hbd K hK))
    refine (localGenerator_push hjo hxc).2 ?_
    refine isLocalGenerator_of_sub_mem (μ.isLocalGenerator _ (hi K hK) (j x)
      (mem_image_of_mem _ hx) (fun h => Set.disjoint_left.1 hΩ x.2 h)) ?_
    have hsub : (Subtype.val '' K : Set V)ᶜ ⊆ ({j x}ᶜ : Set V) :=
      compl_subset_compl.2 (singleton_subset_iff.2 (mem_image_of_mem _ hx))
    refine Submodule.mem_sup.2 ⟨Chains.boundary ℤ (n + 1) (w K hK), ⟨_, rfl⟩,
      _, supportedComplex_mono hsub (n + 1) (hw K hK), ?_⟩
    abel

theorem exists_extension_dual_relative {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] {n k p : ℕ} (h : p + (k + 1) = n + 1) {j : C(X, Y)}
    (hj : IsOpenEmbedding j) (μ : FundamentalFamily (∅ : Set X) n)
    {B : Set Y} (ν : FundamentalFamily B n) (hB : Disjoint (range j) B)
    (hμ : ∀ (K : Set X) (hK : IsCompact K), ∃ w,
      push ℤ j (n + 1) (μ.chain K hK) - ν.chain (j '' K) (hK.image j.continuous) -
        Chains.boundary ℤ (n + 1) w ∈ supportedIn ℤ (j '' K)ᶜ (n + 1))
    (φ : compactCocycles ℤ (∅ : Set X) (k + 1)) (K : Set X) (hK : IsCompact K)
    (hφK : ∀ c ∈ supportedIn ℤ Kᶜ (k + 1), φ.1 c = 0)
    (hc : capAt ℤ p (k + 1) (n + 1) h φ.1 (intCast ℤ (n + 1) (μ.chain K hK)) ∈
      (singularComplex ℤ X).cycles p) :
    ∃ (Φ : compactCocycles ℤ B (k + 1)) (χ : LefschetzDuality.Cochain ℤ X k)
      (hC : capAt ℤ p (k + 1) (n + 1) h Φ.1 (intCast ℤ (n + 1)
        (ν.chain (j '' K) (hK.image j.continuous))) ∈ (singularComplex ℤ Y).cycles p),
      (∀ c ∈ supportedIn ℤ (j '' K)ᶜ (k + 1), Φ.1 c = 0) ∧
      (∀ c ∈ supportedIn ℤ Kᶜ k, χ c = 0) ∧ Φ.1 ∘ₗ push ℤ j (k + 1) - φ.1 = coboundary ℤ k χ ∧
      (singularComplex ℤ Y).cycleClass _ hC =
        Homology.map ℤ j p ((singularComplex ℤ X).cycleClass _ hc) := by
  have cast {Z : Type u} [TopologicalSpace Z] (m : ℕ) (a : Chains ℤ Z m) :
      intCast ℤ m a = a := Finsupp.ext fun _ => rfl
  have hφ : coboundary ℤ (k + 1) φ.1 = 0 := LinearMap.mem_ker.1 φ.2.2
  obtain ⟨Φ, χ, hΦ, hΦK, hχK, hdiff⟩ := exists_extension_compact hj hK k φ.1 hφ hφK
  have hΦc : Φ ∈ compactCocycles ℤ B (k + 1) := by
    refine ⟨⟨fun c hc => ?_, j '' K, hK.image j.continuous, hΦK⟩, LinearMap.mem_ker.2 hΦ⟩
    refine hΦK c (supportedComplex_mono ?_ (k + 1) hc)
    rintro y hy ⟨x, -, rfl⟩
    exact Set.disjoint_left.1 hB (mem_range_self x) hy
  obtain ⟨a, ha⟩ := hμ K hK
  obtain ⟨r, hr, hra⟩ : ∃ r ∈ supportedIn ℤ (j '' K)ᶜ (n + 1),
      ν.chain (j '' K) (hK.image j.continuous) =
        push ℤ j (n + 1) (μ.chain K hK) - Chains.boundary ℤ (n + 1) a - r :=
    ⟨_, ha, by abel⟩
  obtain ⟨b, hb⟩ := exists_boundary_capAt_boundary p (k + 1) (n + 1) h Φ hΦ a
  set zX := capAt ℤ p (k + 1) (n + 1) h (Φ ∘ₗ push ℤ j (k + 1)) (μ.chain K hK) with hzX
  have hbdμ : Chains.boundary ℤ n (μ.chain K hK) ∈ supportedIn ℤ (Kᶜ : Set X) n := by
    have h' := μ.boundary_mem K hK
    rwa [supportedIn_empty_eq_bot, bot_sup_eq] at h'
  have hcap : capAt ℤ p (k + 1) (n + 1) h Φ (ν.chain (j '' K) (hK.image j.continuous)) =
      push ℤ j p zX - Chains.boundary ℤ p b := by
    have h0 : capAt ℤ p (k + 1) (n + 1) h Φ r = 0 :=
      cap_eq_zero (j '' K)ᶜ p (k + 1) (n + 1) h Φ hΦK r hr
    rw [hra, map_sub, map_sub, h0, sub_zero, hb, cap_push]
  have hzX' : zX = capAt ℤ p (k + 1) (n + 1) h φ.1 (μ.chain K hK) +
      capAt ℤ p (k + 1) (n + 1) h (coboundary ℤ k χ) (μ.chain K hK) := by
    have e : Φ ∘ₗ push ℤ j (k + 1) = φ.1 + coboundary ℤ k χ := by
      rw [← hdiff]
      exact (add_sub_cancel _ _).symm
    rw [hzX, e]
    refine DFunLike.congr_fun (show capAt ℤ p (k + 1) (n + 1) h (φ.1 + coboundary ℤ k χ) =
      capAt ℤ p (k + 1) (n + 1) h φ.1 + capAt ℤ p (k + 1) (n + 1) h (coboundary ℤ k χ) from
      Chains.hom_ext fun s => ?_) (μ.chain K hK)
    simp only [capAt, LinearMap.add_apply, linearExtend_generator, add_smul]
  obtain ⟨e, he⟩ := exists_boundary_capAt_coboundary p k n h χ (μ.chain K hK)
    (Kᶜ : Set X) hχK hbdμ
  have hzXc : zX ∈ (singularComplex ℤ X).cycles p := by
    rw [hzX', he]
    have hc' := hc
    rw [cast] at hc'
    exact add_mem hc' ((singularComplex ℤ X).boundaries_le_cycles p ⟨e, rfl⟩)
  have hpc : push ℤ j p zX ∈ (singularComplex ℤ Y).cycles p := (inducedMap ℤ j).maps_cycles hzXc
  have hC : capAt ℤ p (k + 1) (n + 1) h Φ (ν.chain (j '' K) (hK.image j.continuous)) ∈
      (singularComplex ℤ Y).cycles p := by
    rw [hcap]
    exact sub_mem hpc ((singularComplex ℤ Y).boundaries_le_cycles p ⟨b, rfl⟩)
  refine ⟨⟨Φ, hΦc⟩, χ, by rw [cast]; exact hC, hΦK, hχK, hdiff, ?_⟩
  have e₁ : (singularComplex ℤ X).cycleClass zX hzXc =
      (singularComplex ℤ X).cycleClass _ hc := by
    refine ((singularComplex ℤ X).cycleClass_eq_iff _ _).2 ⟨e, ?_⟩
    change Chains.boundary ℤ p e = zX - capAt ℤ p (k + 1) (n + 1) h φ.1
      (intCast ℤ (n + 1) (μ.chain K hK))
    rw [hzX', he, cast, add_sub_cancel_left]
  have e₂ : (singularComplex ℤ Y).cycleClass (push ℤ j p zX) hpc =
      Homology.map ℤ j p ((singularComplex ℤ X).cycleClass zX hzXc) :=
    ((inducedMap ℤ j).homologyMap_cycleClass hzXc).symm
  rw [← e₁, ← e₂]
  refine ((singularComplex ℤ Y).cycleClass_eq_iff _ _).2 ⟨-b, ?_⟩
  change Chains.boundary ℤ p (-b) = capAt ℤ p (k + 1) (n + 1) h Φ
    (intCast ℤ (n + 1) (ν.chain (j '' K) (hK.image j.continuous))) - push ℤ j p zX
  rw [map_neg, cast, hcap]
  abel

end Novikov.WallSurgery.Odd
