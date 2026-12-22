module

public import Novikov.SmoothCobordism.Whitney.Disk
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.SmoothCobordism.Whitney

set_option maxSynthPendingDepth 3

theorem exists_cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K U : Set E} (hK : IsClosed K) (hU : IsOpen U) (h : K ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∀ᶠ x in 𝓝ˢ K, χ x = 1) ∧ ∀ᶠ x in 𝓝ˢ Uᶜ, χ x = 0 := by
  obtain ⟨f, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) 𝓘(ℝ, E)
    hU.isClosed_compl hK (disjoint_compl_left_iff_subset.mpr h)
  exact ⟨f, f.contMDiff.contDiff, h1, h0⟩

theorem contDiff_cutoff_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) {U : Set E}
    (hU : IsOpen U) (h0 : ∀ᶠ x in 𝓝ˢ Uᶜ, χ x = 0) {f : E → F} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiff ℝ ∞ fun x => χ x • f x := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ U
  · exact hχ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
  · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [mem_nhdsSet_iff_forall.mp h0 x hx] with y hy
    rw [hy, zero_smul]

def leftInv {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] (L : F →L[ℝ] G) :
    G →L[ℝ] F :=
  (ContinuousLinearMap.adjoint L ∘L L).inverse ∘L ContinuousLinearMap.adjoint L

theorem isInvertible_of_injective_self {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {L : F →L[ℝ] F} (h : Injective L) : L.IsInvertible :=
  ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap h).toContinuousLinearEquiv, by
    ext x
    rfl⟩

theorem isInvertible_adjoint_comp {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {L : F →L[ℝ] G} (hL : Injective L) :
    have : CompleteSpace F := FiniteDimensional.complete ℝ F
    (ContinuousLinearMap.adjoint L ∘L L).IsInvertible := by
  intro _
  refine isInvertible_of_injective_self ((injective_iff_map_eq_zero _).mpr fun v hv => ?_)
  have h1 : ⟪ContinuousLinearMap.adjoint L (L v), v⟫ = 0 := by
    rw [show ContinuousLinearMap.adjoint L (L v) = 0 from hv, inner_zero_left]
  rw [ContinuousLinearMap.adjoint_inner_left, inner_self_eq_zero] at h1
  exact hL (h1.trans (map_zero L).symm)

theorem leftInv_apply {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {L : F →L[ℝ] G} (hL : Injective L) (v : F) :
    have : CompleteSpace F := FiniteDimensional.complete ℝ F
    leftInv L (L v) = v := by
  intro _
  exact (isInvertible_adjoint_comp hL).inverse_apply_self v

theorem contDiffAt_leftInv {X F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] {L : X → F →L[ℝ] G}
    {x : X} (hL : ContDiffAt ℝ ∞ L x) (hi : Injective (L x)) :
    have : CompleteSpace F := FiniteDimensional.complete ℝ F
    have : CompleteSpace G := FiniteDimensional.complete ℝ G
    ContDiffAt ℝ ∞ (fun y => leftInv (L y)) x := by
  intro _ _
  have h1 : ContDiffAt ℝ ∞ (fun y => ContinuousLinearMap.adjoint (L y)) x :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := F) (F := G)).toContinuousLinearEquiv.contDiff.contDiffAt.comp
      x hL
  exact (contDiffAt_inverse_apply (h1.clm_comp hL) (isInvertible_adjoint_comp hi)).clm_comp h1

namespace Ambient

variable {EV V : Type*} [NormedAddCommGroup EV] [NormedSpace ℝ EV] [FiniteDimensional ℝ EV]
  [TopologicalSpace V] [ChartedSpace EV V] [IsManifold 𝓘(ℝ, EV) ∞ V] (A : Ambient EV V)

def formOp (B : V → EuclideanSpace ℝ (Fin A.N) →L[ℝ] EuclideanSpace ℝ (Fin A.N) →L[ℝ] ℝ)
    (x : V) : EuclideanSpace ℝ (Fin A.N) →L[ℝ] EuclideanSpace ℝ (Fin A.N) :=
  ∑ i, ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin A.N) ℝ i)).comp
    (B x)).smulRight (EuclideanSpace.basisFun (Fin A.N) ℝ i)

omit [FiniteDimensional ℝ EV] [IsManifold 𝓘(ℝ, EV) ∞ V] in
theorem inner_formOp
    (B : V → EuclideanSpace ℝ (Fin A.N) →L[ℝ] EuclideanSpace ℝ (Fin A.N) →L[ℝ] ℝ) (x : V)
    (a b : EuclideanSpace ℝ (Fin A.N)) : ⟪A.formOp B x a, b⟫ = B x a b := by
  set bs := EuclideanSpace.basisFun (Fin A.N) ℝ with hbs
  have h : A.formOp B x a = ∑ i, B x a (bs i) • bs i := by
    simp only [formOp, sum_apply, hbs]
    rfl
  rw [h, sum_inner]
  conv_rhs => rw [← bs.sum_repr' b]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, map_smul, smul_eq_mul, mul_comm]

omit [FiniteDimensional ℝ EV] [IsManifold 𝓘(ℝ, EV) ∞ V] in
theorem contMDiff_formOp {B : V → EuclideanSpace ℝ (Fin A.N) →L[ℝ]
    EuclideanSpace ℝ (Fin A.N) →L[ℝ] ℝ} (hB : A.IsForm B) :
    ContMDiff 𝓘(ℝ, EV) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N) →L[ℝ] EuclideanSpace ℝ (Fin A.N)) ∞
      (A.formOp B) := by
  have h : ContDiff ℝ ∞ fun C : EuclideanSpace ℝ (Fin A.N) →L[ℝ] EuclideanSpace ℝ (Fin A.N) →L[ℝ] ℝ
      => ∑ i, ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin A.N) ℝ i)).comp
        C).smulRight (EuclideanSpace.basisFun (Fin A.N) ℝ i) := by
    refine ContDiff.sum fun i _ => ?_
    exact (contDiff_const.clm_comp contDiff_id).smulRight contDiff_const
  exact h.contMDiff.comp hB.contMDiff

theorem exists_diskFrame
    {B : V → EuclideanSpace ℝ (Fin A.N) →L[ℝ] EuclideanSpace ℝ (Fin A.N) →L[ℝ] ℝ}
    (hB : A.IsForm B) {κ : ℝ × ℝ → V} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hKU : Planar.shifted ⊆ U) (hκ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EV) ∞ κ U)
    (himm : ∀ z ∈ U, Injective (A.tangentMap κ z)) {r s : ℕ} (hs : 2 ≤ s)
    (hdim : finrank ℝ EV = 2 + (r + s)) {V1 : Set (ℝ × ℝ)} (hV1 : IsOpen V1)
    (hFV : ∀ z, Planar.level (z + Planar.centre) = 1 → z ∈ V1)
    {E0 : ℝ × ℝ → EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin A.N)}
    (hE0 : ContDiffOn ℝ ∞ E0 V1)
    (hE0b : ∀ z, Planar.level (z + Planar.centre) = 1 → Injective (E0 z) ∧
      (∀ a, E0 z a ∈ A.tangent (κ z)) ∧ ∀ v a, B (κ z) (A.tangentMap κ z v) (E0 z a) = 0) :
    ∃ (n : ℝ × ℝ → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s) →L[ℝ]
        EuclideanSpace ℝ (Fin A.N)) (O : Set (ℝ × ℝ)), ContDiff ℝ ∞ n ∧ IsOpen O ∧
      Planar.shifted ⊆ O ∧ O ⊆ U ∧ (∀ z ∈ O, Injective (n z) ∧ (∀ w, n z w ∈ A.tangent (κ z)) ∧
        (∀ w v, B (κ z) (A.tangentMap κ z v) (n z w) = 0) ∧
        ∀ a b, B (κ z) (n z (a, 0)) (n z (0, b)) = 0) ∧
      ∀ z, Planar.level (z + Planar.centre) = 1 → ∀ᶠ y in 𝓝 z, ∀ a, E0 y a ∈ A.tangent (κ y) →
        (∀ v, B (κ y) (A.tangentMap κ y v) (E0 y a) = 0) → n y (a, 0) = E0 y a := by
  set c := Planar.centre with hc
  set lv : ℝ × ℝ → ℝ := fun z => Planar.level (z + c) with hlv
  have hlc : Continuous lv := Planar.continuous_level.comp (continuous_id.add continuous_const)
  have hlt : ∀ (t : ℝ), 0 ≤ t → ∀ z, lv (t • z) = t * lv z := by
    intro t ht z
    change Planar.level (t • z + c) = t * Planar.level (z + c)
    have h := Planar.level_scale ht (z + c)
    rw [← hc, add_sub_cancel_right, add_comm] at h
    exact h
  have hl0 : lv 0 = 0 := by
    change Planar.level (0 + c) = 0
    rw [zero_add]
    exact Planar.level_eq_zero.mpr rfl
  have hsh : ∀ z, z ∈ Planar.shifted ↔ lv z ≤ 1 := by
    intro z
    change z ∈ Planar.shifted ↔ Planar.level (z + c) ≤ 1
    rw [Planar.level_le_one, ← Planar.mem_shifted, ← hc, add_sub_cancel_right]
  have hbig : IsCompact {z | lv z ≤ 2} := by
    have hsub : {z | lv z ≤ 2} ⊆ (fun w => (2 : ℝ) • w) '' Planar.shifted := by
      intro z hz
      refine ⟨(2 : ℝ)⁻¹ • z, (hsh _).mpr ?_, smul_inv_smul₀ two_ne_zero z⟩
      rw [hlt _ (by norm_num)]
      have : lv z ≤ 2 := hz
      linarith
    exact (Planar.isCompact_shifted.image (continuous_id.const_smul (2 : ℝ))).of_isClosed_subset
      (isClosed_le hlc continuous_const) hsub
  have thick : ∀ W : Set (ℝ × ℝ), IsOpen W → Planar.shifted ⊆ W →
      ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ ∀ z, lv z ≤ 1 + η → z ∈ W := by
    intro W hW hKW
    have hS : IsCompact ({z | lv z ≤ 2} \ W) := hbig.diff hW
    rcases ({z | lv z ≤ 2} \ W).eq_empty_or_nonempty with h | h
    · refine ⟨1 / 2, by norm_num, le_rfl, fun z hz => ?_⟩
      by_contra hzW
      have h2 : lv z ≤ 2 := by linarith
      exact (h ▸ ⟨h2, hzW⟩ : z ∈ (∅ : Set (ℝ × ℝ)))
    · obtain ⟨z0, hz0, hmin⟩ := hS.exists_isMinOn h hlc.continuousOn
      have h0 : 1 < lv z0 := not_le.mp fun hle => hz0.2 (hKW ((hsh _).mpr hle))
      refine ⟨min ((lv z0 - 1) / 2) (1 / 2), lt_min (by linarith) (by norm_num),
        min_le_right _ _, fun z hz => ?_⟩
      by_contra hzW
      have h2 : lv z ≤ 2 := by
        have := min_le_right ((lv z0 - 1) / 2) (1 / 2 : ℝ)
        linarith
      have h3 : lv z0 ≤ lv z := hmin ⟨h2, hzW⟩
      have := min_le_left ((lv z0 - 1) / 2) (1 / 2 : ℝ)
      linarith
  have clamp : ∀ W : Set (ℝ × ℝ), IsOpen W → Planar.shifted ⊆ W →
      ∃ (cl : ℝ × ℝ → ℝ × ℝ) (O : Set (ℝ × ℝ)), ContDiff ℝ ∞ cl ∧ (∀ z, cl z ∈ W) ∧ IsOpen O ∧
        StarConvex ℝ 0 O ∧ Planar.shifted ⊆ O ∧ (∀ z ∈ O, cl z = z) ∧ O ⊆ W := by
    intro W hW hKW
    obtain ⟨η, hη, hη1, hηW⟩ := thick W hW hKW
    have hK : IsClosed {z | lv z ≤ 1 + η / 2} := isClosed_le hlc continuous_const
    have hO : IsOpen {z | lv z < 1 + η} := isOpen_lt hlc continuous_const
    obtain ⟨χ, hχ, h1, h0⟩ := exists_cutoff hK hO fun z (hz : lv z ≤ 1 + η / 2) =>
      show lv z < 1 + η by linarith
    obtain ⟨f, hf, hf0⟩ : ∃ f : ℝ × ℝ → ℝ, ContDiff ℝ ∞ f ∧ f = fun z => χ z ^ 2 / (χ z ^ 2 +
        (1 - χ z) ^ 2) := by
      refine ⟨_, ?_, rfl⟩
      refine (hχ.pow 2).div ((hχ.pow 2).add ((contDiff_const.sub hχ).pow 2)) fun z => ?_
      nlinarith [sq_nonneg (2 * χ z - 1)]
    have hf01 : ∀ z, f z ∈ Icc (0 : ℝ) 1 := by
      intro z
      have hd : 0 < χ z ^ 2 + (1 - χ z) ^ 2 := by nlinarith [sq_nonneg (2 * χ z - 1)]
      rw [hf0]
      refine ⟨div_nonneg (sq_nonneg _) hd.le, (div_le_one hd).mpr ?_⟩
      exact le_add_of_nonneg_right (sq_nonneg _)
    have hff : ∀ z, χ z = 0 → f z = 0 := by
      intro z h
      rw [hf0]
      simp [h]
    have hff1 : ∀ z, χ z = 1 → f z = 1 := by
      intro z h
      rw [hf0]
      simp [h]
    refine ⟨fun z => f z • z, {z | lv z < 1 + η / 2}, hf.smul contDiff_id, fun z => ?_,
      isOpen_lt hlc continuous_const, ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
    · refine hηW _ ?_
      rw [hlt _ (hf01 z).1]
      by_cases h : lv z < 1 + η
      · have h2 : 0 ≤ lv z := Planar.level_nonneg _
        exact (mul_le_of_le_one_left h2 (hf01 z).2).trans h.le
      · have h2 : χ z = 0 := mem_of_mem_nhds (s := {y | χ y = 0}) (mem_nhdsSet_iff_forall.mp h0 z h)
        rw [hff z h2, zero_mul]
        linarith
    · intro z hz a b ha hb hab
      rw [smul_zero, zero_add]
      change lv (b • z) < 1 + η / 2
      rw [hlt b hb]
      have h2 : 0 ≤ lv z := Planar.level_nonneg _
      have h3 : b ≤ 1 := by linarith
      exact lt_of_le_of_lt (mul_le_of_le_one_left h2 h3) hz
    · have := (hsh z).mp hz
      change lv z < 1 + η / 2
      linarith
    · have h2 : χ z = 1 := mem_of_mem_nhds (s := {y | χ y = 1})
        (mem_nhdsSet_iff_forall.mp h1 z (show lv z ≤ 1 + η / 2 from le_of_lt hz))
      change f z • z = z
      rw [hff1 z h2, one_smul]
    · refine hηW z ?_
      have : lv z < 1 + η / 2 := hz
      linarith
  obtain ⟨cl, O1, hcl, hclU, hO1, hstar1, hKO1, hcl1, hO1U⟩ := clamp U hU hKU
  obtain ⟨n0, hn0, hn0O⟩ := A.exists_normalFrame hB hU hκ himm hcl hclU hO1 hstar1 hcl1
    (s := r + s) (by rw [hdim, finrank_prod, finrank_self])
  set Fr : Set (ℝ × ℝ) := {z | lv z = 1} with hFr
  have hFrc : IsClosed Fr := isClosed_eq hlc continuous_const
  have hFrK : Fr ⊆ Planar.shifted := fun z (hz : lv z = 1) => (hsh z).mpr hz.le
  set V2 : Set (ℝ × ℝ) := V1 ∩ O1 with hV2
  have hV2o : IsOpen V2 := hV1.inter hO1
  have hFV2 : Fr ⊆ V2 := fun z hz => ⟨hFV z hz, hKO1 (hFrK hz)⟩
  set e0 : ℝ × ℝ → EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin (r + s)) :=
    fun z => (leftInv (n0 z)) ∘L E0 z with he0
  have he0s : ContDiffOn ℝ ∞ e0 V2 := by
    intro z hz
    have h1 := contDiffAt_leftInv hn0.contDiffAt (hn0O z hz.2).1
    exact (h1.clm_comp (hE0.contDiffAt (hV1.mem_nhds hz.1))).contDiffWithinAt
  have hne0 : ∀ z ∈ Fr, ∀ a, n0 z (e0 z a) = E0 z a := by
    intro z hz a
    have hzO : z ∈ O1 := hKO1 (hFrK hz)
    obtain ⟨-, ht, ho⟩ := hE0b z hz
    obtain ⟨w, hw⟩ := (hn0O z hzO).2.2.2 (E0 z a) (ht a) fun v => ho v a
    change n0 z (leftInv (n0 z) (E0 z a)) = E0 z a
    rw [← hw, leftInv_apply (hn0O z hzO).1]
  have he0i : ∀ z ∈ Fr, Injective (e0 z) := by
    intro z hz a b h
    refine (hE0b z hz).1 ?_
    rw [← hne0 z hz a, ← hne0 z hz b, h]
  obtain ⟨χ1, hχ1, h11, h10⟩ := exists_cutoff hFrc hV2o hFV2
  set E : ℝ × ℝ → EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin (r + s)) :=
    fun z => χ1 z • e0 z with hE
  have hEs : ContDiff ℝ ∞ E := contDiff_cutoff_smul hχ1 hV2o h10 he0s
  set G : Set (ℝ × ℝ) := interior {z | χ1 z = 1} ∩
    (V2 ∩ e0 ⁻¹' {L : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin (r + s)) |
      Injective L}) with hG
  have hGo : IsOpen G := isOpen_interior.inter
    (he0s.continuousOn.isOpen_inter_preimage hV2o ContinuousLinearMap.isOpen_injective)
  have hFrG : Fr ⊆ G := fun z hz =>
    ⟨mem_interior_iff_mem_nhds.mpr (mem_nhdsSet_iff_forall.mp h11 z hz), hFV2 hz, he0i z hz⟩
  obtain ⟨χ2, hχ2, h21, h20⟩ := exists_cutoff hFrc hGo hFrG
  set μ : ℝ × ℝ → ℝ := fun z => 1 - χ2 z with hμ
  have hμs : ContDiff ℝ ∞ μ := contDiff_const.sub hχ2
  have hEi : ∀ z ∈ Planar.shifted, μ z = 0 → Injective (E z) := by
    intro z _ h
    have h1 : χ2 z = 1 := by
      have : 1 - χ2 z = 0 := h
      linarith
    have h2 : z ∈ G := by
      by_contra hc'
      have h3 : χ2 z = 0 := mem_of_mem_nhds (s := {y | χ2 y = 0})
        (mem_nhdsSet_iff_forall.mp h20 z hc')
      rw [h3] at h1
      exact zero_ne_one h1
    have h3 : χ1 z = 1 := interior_subset (s := {y | χ1 y = 1}) h2.1
    change Injective (χ1 z • e0 z)
    rw [h3, one_smul]
    exact h2.2.2
  obtain ⟨W, hW⟩ := exists_injective_perturbation hs hEs hμs hEi
  set e' : ℝ × ℝ → EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin (r + s)) :=
    fun z => E z + μ z • W with he'
  have he's : ContDiff ℝ ∞ e' := hEs.add (hμs.smul contDiff_const)
  have he'b : ∀ z ∈ Fr, e' z = e0 z := by
    intro z hz
    have h1 : χ1 z = 1 := mem_of_mem_nhds (s := {y | χ1 y = 1})
      (mem_nhdsSet_iff_forall.mp h11 z hz)
    have h2 : χ2 z = 1 := mem_of_mem_nhds (s := {y | χ2 y = 1})
      (mem_nhdsSet_iff_forall.mp h21 z hz)
    change χ1 z • e0 z + (1 - χ2 z) • W = e0 z
    rw [h1, h2, one_smul, sub_self, zero_smul, add_zero]
  set O2 : Set (ℝ × ℝ) := O1 ∩ e' ⁻¹'
    {L : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin (r + s)) | Injective L} with hO2
  have hO2o : IsOpen O2 :=
    hO1.inter (ContinuousLinearMap.isOpen_injective.preimage he's.continuous)
  have hKO2 : Planar.shifted ⊆ O2 := fun z hz => ⟨hKO1 hz, hW z hz⟩
  obtain ⟨cl2, O3, hcl2, hcl2O, hO3, hstar3, hKO3, hcl3, hO3O⟩ := clamp O2 hO2o hKO2
  set p : ℝ × ℝ → EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin (r + s)) :=
    fun z => e' (cl2 z) with hp
  set M : ℝ × ℝ → EuclideanSpace ℝ (Fin (r + s)) →L[ℝ] EuclideanSpace ℝ (Fin (r + s)) :=
    fun z => ContinuousLinearMap.adjoint (n0 (cl2 z)) ∘L A.formOp B (κ (cl2 z)) ∘L n0 (cl2 z)
    with hM
  have hps : ContDiff ℝ ∞ p := he's.comp hcl2
  have hMs : ContDiff ℝ ∞ M := by
    have h1 : ContDiff ℝ ∞ fun z => n0 (cl2 z) := hn0.comp hcl2
    have h2 : ContDiff ℝ ∞ fun z => ContinuousLinearMap.adjoint (n0 (cl2 z)) :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (r + s)))
        (F := EuclideanSpace ℝ (Fin A.N))).toContinuousLinearEquiv.contDiff.comp h1
    have h3 : ContDiff ℝ ∞ fun z => A.formOp B (κ (cl2 z)) := by
      have h4 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EV) ∞ fun z => κ (cl2 z) :=
        hκ.comp_contMDiff hcl2.contMDiff fun z => hO1U (hcl2O z).1
      exact ((A.contMDiff_formOp hB).comp h4).contDiff
    exact h2.clm_comp (h3.clm_comp h1)
  set Mt : ℝ × ℝ → EuclideanSpace ℝ (Fin (r + s)) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    fun z => ContinuousLinearMap.adjoint (p z) ∘L M z with hMt
  have hMts : ContDiff ℝ ∞ Mt :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin r))
      (F := EuclideanSpace ℝ (Fin (r + s)))).toContinuousLinearEquiv.contDiff.comp hps).clm_comp hMs
  have hinv : ∀ z, (Mt z ∘L p z).IsInvertible := by
    intro z
    refine isInvertible_of_injective_self ((injective_iff_map_eq_zero _).mpr fun a ha => ?_)
    have h1 : ⟪(Mt z ∘L p z) a, a⟫ = 0 := by
      rw [show (Mt z ∘L p z) a = 0 from ha, inner_zero_left]
    have h2 : ⟪(Mt z ∘L p z) a, a⟫ =
        B (κ (cl2 z)) (n0 (cl2 z) (p z a)) (n0 (cl2 z) (p z a)) := by
      change ⟪ContinuousLinearMap.adjoint (p z) (ContinuousLinearMap.adjoint (n0 (cl2 z))
        (A.formOp B (κ (cl2 z)) (n0 (cl2 z) (p z a)))), a⟫ = _
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
        A.inner_formOp]
    have h3 : n0 (cl2 z) (p z a) = 0 := by
      by_contra h
      have h4 := hB.pos (κ (cl2 z)) _ ((hn0O _ (hcl2O z).1).2.1 _) h
      rw [← h2, h1] at h4
      exact lt_irrefl _ h4
    have h4 : p z a = 0 := (hn0O _ (hcl2O z).1).1 (h3.trans (map_zero _).symm)
    exact (hcl2O z).2 (h4.trans (map_zero (e' (cl2 z))).symm)
  set Q : ℝ × ℝ → EuclideanSpace ℝ (Fin (r + s)) →L[ℝ] EuclideanSpace ℝ (Fin (r + s)) :=
    fun z => .id ℝ _ - p z ∘L (Mt z ∘L p z).inverse ∘L Mt z with hQ
  have hQs : ContDiff ℝ ∞ Q := by
    refine contDiff_const.sub (hps.clm_comp (ContDiff.clm_comp ?_ hMts))
    exact contDiff_iff_contDiffAt.mpr fun z =>
      contDiffAt_inverse_apply (hMts.clm_comp hps).contDiffAt (hinv z)
  have hMQ : ∀ z v, Mt z (Q z v) = 0 := by
    intro z v
    change Mt z (v - p z ((Mt z ∘L p z).inverse (Mt z v))) = 0
    rw [map_sub]
    have h := (hinv z).self_apply_inverse (Mt z v)
    exact sub_eq_zero.mpr h.symm
  have hQfix : ∀ z v, Mt z v = 0 → Q z v = v := by
    intro z v h
    change v - p z ((Mt z ∘L p z).inverse (Mt z v)) = v
    rw [h, map_zero, map_zero, sub_zero]
  have hQid : ∀ z ∈ O3, Q z ∘L Q z = Q z := fun z _ =>
    ContinuousLinearMap.ext fun v => hQfix z _ (hMQ z v)
  have hrank : finrank ℝ (LinearMap.range (Q 0).toLinearMap) = s := by
    have h1 : LinearMap.range (Q 0).toLinearMap = LinearMap.ker (Mt 0).toLinearMap := by
      refine le_antisymm ?_ fun v hv => ⟨v, hQfix 0 v hv⟩
      rintro _ ⟨v, rfl⟩
      exact hMQ 0 v
    have h2 : Surjective (Mt 0).toLinearMap := fun a =>
      ⟨p 0 ((Mt 0 ∘L p 0).inverse a), (hinv 0).self_apply_inverse a⟩
    have h3 := LinearMap.finrank_range_add_finrank_ker (Mt 0).toLinearMap
    rw [LinearMap.range_eq_top.mpr h2, finrank_top, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin] at h3
    rw [h1]
    omega
  obtain ⟨f, hf, hfO⟩ := exists_frame_of_projections hQs hO3 hstar3 hQid hrank
  set n : ℝ × ℝ → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s) →L[ℝ]
      EuclideanSpace ℝ (Fin A.N) := fun z =>
    n0 z ∘L (e' z ∘L ContinuousLinearMap.fst ℝ _ _ + f z ∘L ContinuousLinearMap.snd ℝ _ _) with hn
  have hns : ContDiff ℝ ∞ n :=
    hn0.clm_comp ((he's.clm_comp contDiff_const).add (hf.clm_comp contDiff_const))
  refine ⟨n, O3, hns, hO3, hKO3, fun z hz => hO1U (hO3O hz).1, fun z hz => ?_, fun z hz => ?_⟩
  · have hzO : z ∈ O1 := (hO3O hz).1
    have hcz : cl2 z = z := hcl3 z hz
    refine ⟨(injective_iff_map_eq_zero _).mpr fun w hw => ?_, fun w => (hn0O z hzO).2.1 _,
      fun w v => (hn0O z hzO).2.2.1 _ _, fun a b => ?_⟩
    swap
    · have h3 : f z b ∈ LinearMap.range (Q z).toLinearMap := by
        rw [← (hfO z hz).2]
        exact ⟨b, rfl⟩
      obtain ⟨v, hv⟩ := h3
      have h4 : Mt z (f z b) = 0 := by
        rw [← hv]
        exact hMQ z v
      have h5 : ⟪Mt z (f z b), a⟫ = B (κ z) (n0 z (f z b)) (n0 z (e' z a)) := by
        change ⟪ContinuousLinearMap.adjoint (p z) (ContinuousLinearMap.adjoint (n0 (cl2 z))
          (A.formOp B (κ (cl2 z)) (n0 (cl2 z) (f z b)))), a⟫ = _
        rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
          A.inner_formOp]
        change B (κ (cl2 z)) (n0 (cl2 z) (f z b)) (n0 (cl2 z) (e' (cl2 z) a)) = _
        rw [hcz]
      rw [h4, inner_zero_left] at h5
      have h6 : n z (a, 0) = n0 z (e' z a) := by
        change n0 z (e' z a + f z 0) = n0 z (e' z a)
        rw [map_zero, add_zero]
      have h7 : n z (0, b) = n0 z (f z b) := by
        change n0 z (e' z 0 + f z b) = n0 z (f z b)
        rw [map_zero, zero_add]
      rw [h6, h7, hB.symm (κ z) _ ((hn0O z hzO).2.1 _) _ ((hn0O z hzO).2.1 _)]
      exact h5.symm
    have h1 : e' z w.1 + f z w.2 = 0 := (hn0O z hzO).1 (hw.trans (map_zero _).symm)
    have h2 : Mt z (f z w.2) = 0 := by
      have h3 : f z w.2 ∈ LinearMap.range (Q z).toLinearMap := by
        rw [← (hfO z hz).2]
        exact ⟨w.2, rfl⟩
      obtain ⟨v, hv⟩ := h3
      rw [← hv]
      exact hMQ z v
    have h4 : (Mt z ∘L p z) w.1 = 0 := by
      have h5 := congrArg (Mt z) h1
      rw [map_add, h2, add_zero, map_zero] at h5
      change Mt z (e' (cl2 z) w.1) = 0
      rw [hcz]
      exact h5
    have h6 : w.1 = 0 := by
      have h7 := (hinv z).inverse_apply_self w.1
      rw [h4, map_zero] at h7
      exact h7.symm
    rw [h6, map_zero, zero_add] at h1
    have h8 : w.2 = 0 := (hfO z hz).1 (h1.trans (map_zero _).symm)
    exact Prod.ext h6 h8
  · have hzF : z ∈ Fr := hz
    have hzO1 : z ∈ O1 := hKO1 (hFrK hzF)
    have h1 := mem_nhdsSet_iff_forall.mp h11 z hzF
    have h2 := mem_nhdsSet_iff_forall.mp h21 z hzF
    filter_upwards [h1, h2, hO1.mem_nhds hzO1] with y h1 h2 h3 a ht ho
    have h4 : e' y = e0 y := by
      have h5 : χ1 y = 1 := h1
      have h6 : χ2 y = 1 := h2
      change χ1 y • e0 y + (1 - χ2 y) • W = e0 y
      rw [h5, h6, one_smul, sub_self, zero_smul, add_zero]
    change n0 y (e' y a + f y 0) = E0 y a
    rw [map_zero, add_zero, h4]
    change n0 y (leftInv (n0 y) (E0 y a)) = E0 y a
    obtain ⟨w, hw⟩ := (hn0O y h3).2.2.2 (E0 y a) ht ho
    rw [← hw, leftInv_apply (hn0O y h3).1]

end Ambient

end Novikov.SmoothCobordism.Whitney
