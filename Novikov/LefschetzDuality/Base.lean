module

public import Novikov.LefschetzDuality.Glue
public import Novikov.LefschetzDuality.Euclid
public import Novikov.ConvexOpenCovers
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

@[expose] public section

noncomputable section

open Set Function Topology Metric OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.LefschetzDuality

universe u v w

set_option maxSynthPendingDepth 3

variable {R : Type v} [CommRing R] {π : Type w} [Group π] {E M : Type u} [TopologicalSpace E]
  [TopologicalSpace M] [MulAction π E] [ContinuousConstSMul π E] {f : C(E, M)}
  {hf : IsQuotientCoveringMap f π} {N : ℕ} {μ : OrientationFamily M N}

lemma dual_empty [T2Space M] : Dual R hf μ (∅ : Set M) := by
  have hz : ∀ (p : ℕ), ∀ c ∈ supportedIn R (f ⁻¹' (∅ : Set M)) p, c = 0 := by
    intro p c hc
    have h : supportedIn R (f ⁻¹' (∅ : Set M)) p ≤ ⊥ := by
      refine supported_le fun σ hσ => ?_
      exact absurd (hσ (vertex 0)) (notMem_empty _)
    exact (Submodule.mem_bot R).mp (h hc)
  have hψ : ∀ (q : ℕ) (ψ : Chains R E q →ₗ[R] MonoidAlgebra R π) (K : Set M),
      K ⊆ ∅ → Off f K ψ → ψ = 0 := by
    intro q ψ K hK ho
    refine LinearMap.ext fun c => ?_
    rw [LinearMap.zero_apply]
    refine ho c ?_
    rw [subset_empty_iff.mp hK, compl_empty, preimage_univ]
    exact mem_supportedIn_univ c
  have hc : ∀ (q : ℕ) (ψ : Chains R E q →ₗ[R] MonoidAlgebra R π), ψ = 0 → Cobound f ∅ q ψ := by
    rintro (_ | q) ψ rfl
    · rfl
    · exact ⟨0, ⟨eq_zero' q, ∅, isCompact_empty, Subset.rfl, fun _ _ => rfl⟩,
        (LinearMap.zero_comp _).symm⟩
  refine ⟨fun p q h c hcV _ => ?_, fun p q h ψ K hK hKV _ _ ho _ _ _ => ?_, fun q _ ψ hψV _ => ?_,
    fun p _ c hcV _ => ⟨0, Submodule.zero_mem _, by rw [map_zero]; exact hz p c hcV⟩⟩
  · refine ⟨0, eq_zero' q, LinearMap.zero_comp _, ∅, isCompact_empty, Subset.rfl,
      fun _ _ => rfl, ?_⟩
    obtain ⟨z, hz'⟩ := exists_rep μ (V := (∅ : Set M)) isOpen_empty isCompact_empty Subset.rfl
    refine ⟨z, hz', ?_⟩
    rw [hz p c hcV, zero_sub]
    refine Bounds.neg ?_
    unfold cap
    rw [baseCap_zero]
    exact Bounds.zero
  · exact hc q ψ (hψ q ψ K hKV ho)
  · obtain ⟨-, K, -, hKV, ho⟩ := hψV
    exact hc q ψ (hψ q ψ K hKV ho)

lemma dual_iUnion [T2Space M] {ι : Type*} [Nonempty ι] [Preorder ι] [IsDirectedOrder ι]
    (U : ι → Set M) (hm : Monotone U) (hU : ∀ i, IsOpen (U i))
    (hd : ∀ i, Dual R hf μ (U i)) : Dual R hf μ (⋃ i, U i) := by
  have hcpt : ∀ K : Set M, IsCompact K → K ⊆ ⋃ i, U i → ∃ i, K ⊆ U i := fun K hK h =>
    hK.elim_directed_cover U hU h hm.directed_le
  have hchain : ∀ (p : ℕ) (c : Chains R E p), c ∈ supportedIn R (f ⁻¹' ⋃ i, U i) p →
      ∃ i, c ∈ supportedIn R (f ⁻¹' U i) p := by
    intro p c hc
    have hg : f '' geometricSupport c ⊆ ⋃ i, U i := by
      rw [image_subset_iff]
      exact (mem_supportedIn c).mp hc
    obtain ⟨i, hi⟩ := hcpt _ ((isCompact_geometricSupport c).image f.continuous) hg
    exact ⟨i, (mem_supportedIn c).mpr (image_subset_iff.mp hi)⟩
  refine ⟨fun p q h c hc hcy => ?_, fun p q h ψ K hK hKV hψ hψc ho z hz hb => ?_,
    fun q hq ψ hψV hψc => ?_, fun p hp c hc hcy => ?_⟩
  rotate_left 3
  · obtain ⟨i, hi⟩ := hchain p c hc
    obtain ⟨w, hw, e⟩ := (hd i).vanHo p hp c hi hcy
    exact ⟨w, supportedComplex_mono (preimage_mono (subset_iUnion U i)) _ hw, e⟩
  · obtain ⟨i, hi⟩ := hchain p c hc
    obtain ⟨ψ, hψ, hψc, K, hK, hKV, ho, z, hz, hb⟩ := (hd i).surj p q h c hi hcy
    exact ⟨ψ, hψ, hψc, K, hK, hKV.trans (subset_iUnion U i), ho, z,
      hz.mono_open μ (subset_iUnion U i), hb.mono (subset_iUnion U i)⟩
  · obtain ⟨i, hi⟩ := hcpt K hK hKV
    obtain ⟨w, hw, hwe⟩ := hb
    obtain ⟨j, hj⟩ := hchain (p + 1) w hw
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    have hKk : K ⊆ U k := hi.trans (hm hik)
    have hb' : Bounds R f (U k) p (cap R hf p q h ψ z) :=
      ⟨w, supportedComplex_mono (preimage_mono (hm hjk)) _ hj, hwe⟩
    obtain ⟨z', hz'⟩ := exists_rep μ (hU k) hK hKk
    have hind := cap_indep (hf := hf) (μ := μ) (isOpen_iUnion hU) h hψ hψc hKV ho
      (hz'.mono_open μ (subset_iUnion U k)) hz
    obtain ⟨w', hw', hwe'⟩ := hind
    obtain ⟨l, hl⟩ := hchain (p + 1) w' hw'
    obtain ⟨m, hkm, hlm⟩ := exists_ge_ge k l
    have hzm := hz'.mono_open μ (hm hkm)
    have hbm : Bounds R f (U m) p (cap R hf p q h ψ z') := by
      have e : cap R hf p q h ψ z' =
          (cap R hf p q h ψ z' - cap R hf p q h ψ z) + cap R hf p q h ψ z := by
        rw [sub_add_cancel]
      rw [e]
      exact Bounds.add ⟨w', supportedComplex_mono (preimage_mono (hm hlm)) _ hl, hwe'⟩
        (hb'.mono (hm hkm))
    have := (hd m).inj p q h ψ K hK (hKk.trans (hm hkm)) hψ hψc ho z' hzm hbm
    cases q with
    | zero => exact this
    | succ q =>
      obtain ⟨χ, ⟨hχ, L, hL, hLV, hχo⟩, e⟩ := this
      exact ⟨χ, ⟨hχ, L, hL, hLV.trans (subset_iUnion U m), hχo⟩, e⟩
  · obtain ⟨hψ, K, hK, hKV, ho⟩ := hψV
    obtain ⟨i, hi⟩ := hcpt K hK hKV
    have := (hd i).van q hq ψ ⟨hψ, K, hK, hi, ho⟩ hψc
    cases q with
    | zero => exact this
    | succ q =>
      obtain ⟨χ, ⟨hχ, L, hL, hLV, hχo⟩, e⟩ := this
      exact ⟨χ, ⟨hχ, L, hL, hLV.trans (subset_iUnion U i), hχo⟩, e⟩

lemma dual_union [T2Space M] [LocallyCompactSpace M] {U V : Set M} (hU : IsOpen U)
    (hV : IsOpen V) (hA : Dual R hf μ U) (hB : Dual R hf μ V) (hW : Dual R hf μ (U ∩ V)) :
    Dual R hf μ (U ∪ V) :=
  ⟨surj_union hU hV hA hB hW, inj_union hU hV hA hB hW, van_union hU hV hA hB hW,
    vanHo_union hU hV hA hB hW⟩

lemma dual_biUnion [T2Space M] [LocallyCompactSpace M] (P : Set M → Prop)
    (hP : ∀ A, P A → IsOpen A ∧ Dual R hf μ A) (hPi : ∀ A B, P A → P B → P (A ∩ B))
    {ι : Type*} (U : ι → Set M) (hU : ∀ i, P (U i)) : Dual R hf μ (⋃ i, U i) := by
  classical
  have hfin : ∀ F : Finset ι, IsOpen (⋃ i ∈ F, U i) ∧ Dual R hf μ (⋃ i ∈ F, U i) := by
    intro F
    exact predicate_finite_union_of_intersections
      (fun A => IsOpen A ∧ Dual R hf μ A) P hPi hP ⟨isOpen_empty, dual_empty⟩
      (fun A B hA hB hAB => ⟨hA.1.union hB.1, dual_union hA.1 hB.1 hA.2 hB.2 hAB.2⟩) F U
      (fun i _ => hU i)
  have e : (⋃ i, U i) = ⋃ F : Finset ι, ⋃ i ∈ F, U i := by
    refine Subset.antisymm (iUnion_subset fun i x hx => mem_iUnion.mpr ⟨{i}, ?_⟩)
      (iUnion_subset fun F => iUnion₂_subset fun i _ => subset_iUnion U i)
    simpa using hx
  rw [e]
  exact dual_iUnion _ (fun F G h => biUnion_subset_biUnion_left h) (fun F => (hfin F).1)
    fun F => (hfin F).2

def IsRelCycle (R : Type*) [CommRing R] {X : Type*} [TopologicalSpace X] (S : Set X) :
    (q : ℕ) → Chains R X q → Prop
  | 0, _ => True
  | k + 1, x => boundary R k x ∈ supportedIn R S k

lemma ball_local_homology (N : ℕ) (r : ℝ) (hr : 0 ≤ r) {z₀ : Chains ℤ (Fin N → ℝ) N}
    (hz : IsRelCycle ℤ (ballRadius N r) N z₀)
    (hgen : ∀ h : (supportedComplex ℤ ({0}ᶜ : Set (Fin N → ℝ))).projection.f N z₀ ∈
        (Relative.complex ℤ ({0}ᶜ : Set (Fin N → ℝ))).cycles N,
      ∃ e : Relative.Homology ℤ ({0}ᶜ : Set (Fin N → ℝ)) N ≃ₗ[ℤ] ℤ,
        e ((Relative.complex ℤ ({0}ᶜ : Set (Fin N → ℝ))).cycleClass _ h) = 1) :
    (∀ (q : ℕ) (x : Chains ℤ (Fin N → ℝ) q), IsRelCycle ℤ (ballRadius N r) q x →
      ∃ (y : Chains ℤ (Fin N → ℝ) (q + 1)) (a : ℤ), (q ≠ N → a = 0) ∧
        ∀ h : q = N, x - boundary ℤ q y - a • (h.symm ▸ z₀) ∈ supportedIn ℤ (ballRadius N r) q) ∧
    (∀ (q : ℕ) (x : Chains ℤ (Fin N → ℝ) q), q ≠ N → IsRelCycle ℤ (ballRadius N r) q x →
      ∃ y : Chains ℤ (Fin N → ℝ) (q + 1),
        x - boundary ℤ q y ∈ supportedIn ℤ (ballRadius N r) q) ∧
    (∀ a : ℤ, a • z₀ ∈ LinearMap.range (boundary ℤ N) ⊔ supportedIn ℤ (ballRadius N r) N →
      a = 0) := by
  set B := ballRadius N r with hB
  set ρ := Relative.inducedMap ℤ B ({0}ᶜ : Set (Fin N → ℝ)) (ContinuousMap.id _)
    (ballRadius_subset hr) with hρ
  have hq : ρ.QuasiIso := quasiIso_ballRadius N r hr
  have hsm : supportedIn ℤ B N ≤ supportedIn ℤ ({0}ᶜ : Set (Fin N → ℝ)) N := fun c hc =>
    supportedComplex_mono (ballRadius_subset hr) N hc
  have hcyc : ∀ (q : ℕ) (x : Chains ℤ (Fin N → ℝ) q), IsRelCycle ℤ B q x →
      (supportedComplex ℤ B).projection.f q x ∈ (Relative.complex ℤ B).cycles q := by
    intro q x hx
    cases q with
    | zero => exact Complex.mem_cycles_zero _ _
    | succ k => exact (Subcomplex.projection_mem_cycles _).mpr hx
  have hρx : ∀ (q : ℕ) (x : Chains ℤ (Fin N → ℝ) q), ρ.f q
      ((supportedComplex ℤ B).projection.f q x) =
        (supportedComplex ℤ ({0}ᶜ : Set (Fin N → ℝ))).projection.f q x := by
    intro q x
    change (supportedComplex ℤ ({0}ᶜ : Set (Fin N → ℝ))).projection.f q
      (push ℤ (ContinuousMap.id _) q x) = _
    rw [push_id]
  have hzc := hcyc N z₀ hz
  have hz0 : (supportedComplex ℤ ({0}ᶜ : Set (Fin N → ℝ))).projection.f N z₀ ∈
      (Relative.complex ℤ ({0}ᶜ : Set (Fin N → ℝ))).cycles N := by
    rw [← hρx]
    exact ρ.maps_cycles hzc
  obtain ⟨e, he⟩ := hgen hz0
  set cz := (Relative.complex ℤ B).cycleClass _ hzc with hcz
  have hρcz : ρ.homologyMap N cz =
      (Relative.complex ℤ ({0}ᶜ : Set (Fin N → ℝ))).cycleClass _ hz0 := by
    rw [hcz, ρ.homologyMap_cycleClass]
    change (Relative.complex ℤ ({0}ᶜ : Set (Fin N → ℝ))).quotientMap N _ =
      (Relative.complex ℤ ({0}ᶜ : Set (Fin N → ℝ))).quotientMap N _
    exact congrArg _ (Subtype.ext (hρx N z₀))
  have hspan : ∀ w : (Relative.complex ℤ B).Homology N, ∃ a : ℤ, w = a • cz := by
    intro w
    refine ⟨e (ρ.homologyMap N w), (hq N).1 ?_⟩
    rw [map_zsmul, hρcz]
    refine e.injective ?_
    rw [map_zsmul, he, smul_eq_mul, mul_one]
  have hfree : ∀ a : ℤ, a • cz = 0 → a = 0 := by
    intro a ha
    have h := congrArg (fun w => e (ρ.homologyMap N w)) ha
    simpa [hρcz, he] using h
  have hvan : ∀ q, q ≠ N → Subsingleton ((Relative.complex ℤ B).Homology q) := by
    intro q hqN
    have := subsingleton_localHomology N q hqN
    exact ⟨fun a b => (hq q).1 (Subsingleton.elim (α := Relative.Homology ℤ
      ({0}ᶜ : Set (Fin N → ℝ)) q) _ _)⟩
  have hbd : ∀ (q : ℕ) (x : Chains ℤ (Fin N → ℝ) q),
      (supportedComplex ℤ B).projection.f q x ∈ (Relative.complex ℤ B).boundaries q →
      ∃ y : Chains ℤ (Fin N → ℝ) (q + 1), x - boundary ℤ q y ∈ supportedIn ℤ B q :=
    fun q x h => (Subcomplex.projection_mem_boundaries _).mp h
  have hoff : ∀ (q : ℕ) (x : Chains ℤ (Fin N → ℝ) q), q ≠ N → IsRelCycle ℤ B q x →
      ∃ y : Chains ℤ (Fin N → ℝ) (q + 1), x - boundary ℤ q y ∈ supportedIn ℤ B q := by
    intro q x hqN hx
    have := hvan q hqN
    refine hbd q x (((Relative.complex ℤ B).cycleClass_eq_zero_iff (hcyc q x hx)).mp ?_)
    exact Subsingleton.elim (α := (Relative.complex ℤ B).Homology q) _ _
  refine ⟨fun q x hx => ?_, hoff, fun a ha => ?_⟩
  · by_cases hqN : q = N
    · subst hqN
      obtain ⟨a, ha⟩ := hspan ((Relative.complex ℤ B).cycleClass _ (hcyc q x hx))
      have e0 : (supportedComplex ℤ B).projection.f q (x - a • z₀) =
          (supportedComplex ℤ B).projection.f q x -
            a • (supportedComplex ℤ B).projection.f q z₀ :=
        (map_sub _ _ _).trans (congrArg _ (map_zsmul _ _ _))
      have hsub : (supportedComplex ℤ B).projection.f q (x - a • z₀) ∈
          (Relative.complex ℤ B).cycles q := by
        rw [e0]
        exact sub_mem (hcyc q x hx) (Submodule.smul_of_tower_mem _ a hzc)
      have h0 : (Relative.complex ℤ B).cycleClass _ hsub = 0 := by
        have e1 : (Relative.complex ℤ B).cycleClass _ hsub =
            (Relative.complex ℤ B).cycleClass _ (hcyc q x hx) - a • cz := by
          rw [hcz]
          change (Relative.complex ℤ B).quotientMap q _ =
            (Relative.complex ℤ B).quotientMap q _ - a • (Relative.complex ℤ B).quotientMap q _
          refine Eq.trans (congrArg _ (Subtype.ext ?_))
            ((map_sub _ _ _).trans (congrArg _ (map_zsmul _ _ _)))
          exact e0
        rw [e1, ha, sub_self]
      obtain ⟨y, hy⟩ := hbd q _ (((Relative.complex ℤ B).cycleClass_eq_zero_iff _).mp h0)
      refine ⟨y, a, fun h => absurd rfl h, fun _ => ?_⟩
      rwa [sub_right_comm] at hy
    · obtain ⟨y, hy⟩ := hoff q x hqN hx
      refine ⟨y, 0, fun _ => rfl, fun h => absurd h hqN⟩
  · refine hfree a ?_
    obtain ⟨b, ⟨y, rfl⟩, s, hs, hbs⟩ := Submodule.mem_sup.mp ha
    have h0 : (supportedComplex ℤ B).projection.f N (a • z₀) ∈
        (Relative.complex ℤ B).boundaries N := by
      refine (Subcomplex.projection_mem_boundaries _).mpr ⟨y, ?_⟩
      change a • z₀ - boundary ℤ N y ∈ supportedIn ℤ B N
      rwa [← hbs, add_sub_cancel_left]
    have hac : (supportedComplex ℤ B).projection.f N (a • z₀) ∈
        (Relative.complex ℤ B).cycles N := by
      have e0 : (supportedComplex ℤ B).projection.f N (a • z₀) =
          a • (supportedComplex ℤ B).projection.f N z₀ := map_zsmul _ _ _
      rw [e0]
      exact Submodule.smul_of_tower_mem _ a hzc
    have e1 : (Relative.complex ℤ B).cycleClass _ hac = a • cz := by
      rw [hcz]
      change (Relative.complex ℤ B).quotientMap N _ =
        a • (Relative.complex ℤ B).quotientMap N _
      refine Eq.trans (congrArg _ (Subtype.ext ?_)) (map_zsmul _ _ _)
      exact map_zsmul _ _ _
    rw [← e1]
    exact ((Relative.complex ℤ B).cycleClass_eq_zero_iff hac).mpr h0

end Novikov.LefschetzDuality
