module

public import Novikov.Microbundle.BundleExtension
public import Novikov.Microbundle.Cubes
public import Mathlib.Topology.EMetricSpace.Paracompact

public import Novikov.TopologicalBordism.Classifying.Germ

@[expose] public section

noncomputable section

open Set Topology Function Metric

namespace Novikov.TopologicalMicrobundle

universe u v

variable {n N : ℕ} {E : Type v} [TopologicalSpace E] {V : Set (Fin N → ℝ)}

open Cubes

def skeleton (V : Set (Fin N → ℝ)) (d : ℕ) : Set V := {y | (cellOf V y.1).free.card < d}

def cellCoordinates (c : Cell N) (y : Fin N → ℝ) : c.free → ℝ :=
  fun i => 2 * (2 ^ c.level * y i.1 - c.corner i.1) - 1

def cellCenter (c : Cell N) : Fin N → ℝ :=
  fun i => (c.corner i + if i ∈ c.free then 1 / 2 else 0) / 2 ^ c.level

theorem continuous_cellCoordinates (c : Cell N) : Continuous (cellCoordinates c) :=
  continuous_pi fun i => (continuous_const.mul
    ((continuous_const.mul (continuous_apply i.1)).sub continuous_const)).sub continuous_const

theorem cellCoordinates_scale (c : Cell N) (t : ℝ) (y : Fin N → ℝ) :
    cellCoordinates c (cellCenter c + t • (y - cellCenter c)) = t • cellCoordinates c y := by
  funext i
  have h : (2 : ℝ) ^ c.level ≠ 0 := by positivity
  simp only [cellCoordinates, cellCenter, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    ite_eq_left i.2]
  field_simp
  ring

theorem mem_carrier_iff (c : Cell N) (y : Fin N → ℝ) :
    y ∈ c.carrier ↔ ‖cellCoordinates c y‖ ≤ 1 ∧
      ∀ i ∉ c.free, 2 ^ c.level * y i = c.corner i := by
  refine and_congr ?_ Iff.rfl
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  constructor
  · intro h i
    have := h i.1 i.2
    rw [Real.norm_eq_abs, abs_le]
    unfold cellCoordinates
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · intro h i hi
    have := h ⟨i, hi⟩
    rw [Real.norm_eq_abs, abs_le] at this
    unfold cellCoordinates at this
    exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem mem_interior_iff (c : Cell N) (y : Fin N → ℝ) :
    y ∈ c.interior ↔ ‖cellCoordinates c y‖ < 1 ∧
      ∀ i ∉ c.free, 2 ^ c.level * y i = c.corner i := by
  refine and_congr ?_ Iff.rfl
  rw [pi_norm_lt_iff zero_lt_one]
  constructor
  · intro h i
    have := h i.1 i.2
    rw [Real.norm_eq_abs, abs_lt]
    unfold cellCoordinates
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · intro h i hi
    have := h ⟨i, hi⟩
    rw [Real.norm_eq_abs, abs_lt] at this
    unfold cellCoordinates at this
    exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem scale_notMem_free (c : Cell N) (t : ℝ) {y : Fin N → ℝ}
    (hy : ∀ i ∉ c.free, 2 ^ c.level * y i = c.corner i) :
    ∀ i ∉ c.free, 2 ^ c.level * (cellCenter c + t • (y - cellCenter c)) i = c.corner i := by
  intro i hi
  have h : (2 : ℝ) ^ c.level ≠ 0 := by positivity
  have e : y i = cellCenter c i := by
    refine mul_left_cancel₀ h ?_
    rw [hy i hi, cellCenter, ite_eq_right hi, add_zero, mul_div_cancel₀ _ h]
  rw [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, e, sub_self, smul_zero, add_zero, ← e]
  exact hy i hi

theorem isCompact_carrier (c : Cell N) : IsCompact c.carrier := by
  have hcl : IsClosed c.carrier := by
    have e : c.carrier = {y | ‖cellCoordinates c y‖ ≤ 1} ∩
        ⋂ i, ⋂ (_ : i ∉ c.free), {y : Fin N → ℝ | 2 ^ c.level * y i = c.corner i} := by
      ext y
      rw [mem_carrier_iff]
      simp
    rw [e]
    exact (isClosed_le (continuous_cellCoordinates c).norm continuous_const).inter
      (isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (continuous_const.mul (continuous_apply i)) continuous_const)
  refine Metric.isCompact_of_isClosed_isBounded hcl
    ((isBounded_closedBall (x := cellCenter c) (r := 1)).subset fun y hy => ?_)
  rw [mem_closedBall, dist_pi_le_iff zero_le_one]
  intro i
  have h : (0 : ℝ) < 2 ^ c.level := by positivity
  have h1 : (1 : ℝ) ≤ 2 ^ c.level := one_le_pow₀ one_le_two
  have key : |2 ^ c.level * y i - 2 ^ c.level * cellCenter c i| ≤ 1 := by
    rw [cellCenter, mul_div_cancel₀ _ h.ne', abs_le]
    by_cases hi : i ∈ c.free
    · rw [ite_eq_left hi]
      have := hy.1 i hi
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · rw [ite_eq_right hi, hy.2 i hi]
      norm_num
  rw [← mul_sub, abs_mul, abs_of_pos h] at key
  rw [Real.dist_eq]
  nlinarith [abs_nonneg (y i - cellCenter c i)]

section Open

variable (hV : IsOpen V)
include hV

theorem carrier_subset_of_mem_image {c : Cell N} (hc : c ∈ cellOf V '' V) : c.carrier ⊆ V := by
  obtain ⟨x, hx, rfl⟩ := hc
  exact fun y hy => (cellOf_of_mem_carrier hV hx hy).1

theorem level_le_of_mem_carrier {c : Cell N} (hc : c ∈ cellOf V '' V) {y : Fin N → ℝ}
    (hy : y ∈ c.carrier) : c.level ≤ level V y := by
  obtain ⟨x, hx, rfl⟩ := hc
  obtain ⟨m, hm, hxm⟩ := level_mem hV hx
  have h := carrier_cellOf_subset_cube rfl hxm hy
  exact le_level hV (cube_subset_of_good hm.1 h) hm h

theorem locallyFinite_carrier :
    LocallyFinite fun c : cellOf V '' V => (Subtype.val ⁻¹' c.1.carrier : Set V) := by
  intro x
  obtain ⟨δ, K, hδ, -, hK⟩ := exists_level_bound hV x.2
  refine ⟨Subtype.val ⁻¹' ball x.1 δ,
    (isOpen_ball.preimage continuous_subtype_val).mem_nhds (mem_ball_self hδ), ?_⟩
  let T : Set (Cell N) := {c | c ∈ cellOf V '' V ∧ (c.carrier ∩ ball x.1 δ).Nonempty}
  have hT : T.Finite := by
    let M : ℕ → ℤ := fun i => ⌈(2 : ℝ) ^ K * (‖x.1‖ + δ)⌉ + 1
    let S : Set (ℕ × (Fin N → ℤ) × Finset (Fin N)) :=
      Iic K ×ˢ ((Set.univ.pi fun _ => Icc (-M 0) (M 0)) ×ˢ univ)
    have hS : S.Finite := (finite_Iic K).prod
      ((Set.Finite.pi fun _ => finite_Icc _ _).prod finite_univ)
    refine (hS.image fun q => (⟨q.1, q.2.1, q.2.2⟩ : Cell N)).subset ?_
    rintro c ⟨hc, y, hy, hyb⟩
    have hyV := carrier_subset_of_mem_image hV hc hy
    have hlev : c.level ≤ K := by
      refine (level_le_of_mem_carrier hV hc hy).trans ?_
      obtain ⟨m, hm, hym⟩ := level_mem hV hyV
      exact hK y hyb _ _ hm hym
    refine ⟨(c.level, c.corner, c.free), ⟨hlev, fun i _ => ?_, mem_univ _⟩, rfl⟩
    have h2 : (0 : ℝ) < 2 ^ c.level := by positivity
    have hyi : |y i| ≤ ‖x.1‖ + δ := by
      have h₁ : |y i - x.1 i| < δ := by
        have := (dist_le_pi_dist y x.1 i).trans_lt (mem_ball.mp hyb)
        rwa [Real.dist_eq] at this
      have h₂ : |x.1 i| ≤ ‖x.1‖ := by
        rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x.1 i
      have := abs_sub_abs_le_abs_sub (y i) (x.1 i)
      linarith
    have hb : |2 ^ c.level * y i| ≤ (2 : ℝ) ^ K * (‖x.1‖ + δ) := by
      rw [abs_mul, abs_of_pos h2]
      exact mul_le_mul (pow_le_pow_right₀ one_le_two hlev) hyi (abs_nonneg _) (by positivity)
    have hc1 : |(c.corner i : ℝ) - 2 ^ c.level * y i| ≤ 1 := by
      rw [abs_le]
      by_cases hi : i ∈ c.free
      · have := hy.1 i hi
        exact ⟨by linarith [this.2], by linarith [this.1]⟩
      · rw [hy.2 i hi]; norm_num
    have hc2 : |(c.corner i : ℝ)| ≤ M 0 := by
      have h₁ := abs_sub_abs_le_abs_sub (c.corner i : ℝ) (2 ^ c.level * y i)
      have h₂ := Int.le_ceil ((2 : ℝ) ^ K * (‖x.1‖ + δ))
      simp only [M]
      push_cast
      linarith
    rw [abs_le] at hc2
    exact ⟨by exact_mod_cast hc2.1, by exact_mod_cast hc2.2⟩
  refine (hT.preimage Subtype.val_injective.injOn).subset fun c hc => ?_
  obtain ⟨y, hy, hyb⟩ := hc
  exact ⟨c.2, y.1, hy, hyb⟩

theorem isClosed_skeleton (d : ℕ) : IsClosed (skeleton V d) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy
  have hd : d ≤ (cellOf V y.1).free.card := not_lt.mp hy
  obtain ⟨t, ht, hfin⟩ := locallyFinite_carrier hV y
  let J := {c : cellOf V '' V | ((Subtype.val ⁻¹' c.1.carrier : Set V) ∩ t).Nonempty ∧
    y.1 ∉ c.1.carrier}
  have hJ : J.Finite := hfin.subset fun c hc => hc.1
  have hcl : IsClosed (⋃ c ∈ J, (Subtype.val ⁻¹' c.1.carrier : Set V)) :=
    hJ.isClosed_biUnion fun c _ =>
      (isCompact_carrier c.1).isClosed.preimage continuous_subtype_val
  have hyn : y ∉ ⋃ c ∈ J, (Subtype.val ⁻¹' c.1.carrier : Set V) := fun h => by
    obtain ⟨c, hc, h⟩ := mem_iUnion₂.mp h
    exact hc.2 h
  filter_upwards [ht, hcl.isOpen_compl.mem_nhds hyn] with z hzt hz
  have hzc : z.1 ∈ (cellOf V z.1).carrier :=
    (cellOf V z.1).interior_subset_carrier (mem_interior_cellOf V z.1)
  have hy' : y.1 ∈ (cellOf V z.1).carrier := by
    by_contra h
    exact hz (mem_iUnion₂.mpr ⟨⟨_, z.1, z.2, rfl⟩, ⟨⟨z, hzc, hzt⟩, h⟩, hzc⟩)
  have h := (cellOf_of_mem_carrier hV z.2 hy').2.2.1
  exact not_lt.mpr (hd.trans (Finset.card_le_card h))

theorem mem_skeleton_iff_of_mem_carrier {c : Cell N} (hc : c ∈ cellOf V '' V) {y : V}
    (hy : y.1 ∈ c.carrier) : y ∈ skeleton V c.free.card ↔ y.1 ∉ c.interior := by
  obtain ⟨x, hx, rfl⟩ := hc
  constructor
  · intro h hi
    rw [skeleton, mem_ofPred_eq, (cellOf_eq_of_mem_interior hV hx hi).2] at h
    exact lt_irrefl _ h
  · exact fun h => (cellOf_of_mem_carrier hV hx hy).2.2.2 h

theorem exists_collaredCells (d : ℕ) :
    ∃ (ι : Type) (c : CollaredCells ι (skeleton V d)),
      skeleton V d ∪ ⋃ i, c.cell i = skeleton V (d + 1) := by
  classical
  let I := {c : cellOf V '' V // c.1.free.card = d}
  have hsub : ∀ i : I, i.1.1.carrier ⊆ V := fun i => carrier_subset_of_mem_image hV i.1.2
  let cell : I → Set V := fun i => Subtype.val ⁻¹' i.1.1.carrier
  let height : I → V → ℝ := fun i y => ‖cellCoordinates i.1.1 y.1‖
  let proj : I → V → (Fin N → ℝ) := fun i y =>
    cellCenter i.1.1 + (max (height i y) (1 / 2))⁻¹ • (y.1 - cellCenter i.1.1)
  let retraction : I → V → V := fun i y => if h : proj i y ∈ V then ⟨_, h⟩ else y
  have hmax : ∀ i y, (0 : ℝ) < max (height i y) (1 / 2) := fun i y =>
    lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hheight : ∀ i, Continuous (height i) := fun i =>
    ((continuous_cellCoordinates _).comp continuous_subtype_val).norm
  have hproj : ∀ i, Continuous (proj i) := fun i =>
    continuous_const.add ((((hheight i).max continuous_const).inv₀
      fun y => (hmax i y).ne').smul (continuous_subtype_val.sub continuous_const))
  have hsk : ∀ i : I, ∀ y ∈ cell i, y ∈ skeleton V d ↔ y.1 ∉ i.1.1.interior := by
    intro i y hy
    have h := mem_skeleton_iff_of_mem_carrier hV i.1.2 hy
    rwa [i.2] at h
  have hone : ∀ i : I, ∀ y ∈ cell i, height i y = 1 ↔ y ∈ skeleton V d := by
    intro i y hy
    have hm := (mem_carrier_iff _ _).mp hy
    rw [hsk i y hy, mem_interior_iff]
    constructor
    · intro h hn
      exact hn.1.ne h
    · intro h
      exact le_antisymm hm.1 (not_lt.mp fun hlt => h ⟨hlt, hm.2⟩)
  have hret : ∀ i, ∀ y ∈ cell i, 1 / 2 ≤ height i y →
      proj i y ∈ i.1.1.carrier ∧ ‖cellCoordinates i.1.1 (proj i y)‖ = 1 := by
    intro i y hy h
    have hm := (mem_carrier_iff _ _).mp hy
    have e : max (height i y) (1 / 2) = height i y := max_eq_left h
    have h0 : 0 < height i y := lt_of_lt_of_le (by norm_num) h
    have hn : ‖cellCoordinates i.1.1 (proj i y)‖ = 1 := by
      simp only [proj, e]
      rw [cellCoordinates_scale, norm_smul, norm_inv, Real.norm_of_nonneg h0.le]
      exact inv_mul_cancel₀ h0.ne'
    exact ⟨(mem_carrier_iff _ _).mpr ⟨hn.le, scale_notMem_free _ _ hm.2⟩, hn⟩
  have hretv : ∀ i, ∀ y ∈ cell i, 1 / 2 ≤ height i y → (retraction i y).1 = proj i y := by
    intro i y hy h
    have hm := hsub i (hret i y hy h).1
    simp only [retraction, dite_eq_left hm]
  have hcenter : ∀ i : I, cellCenter i.1.1 ∈ i.1.1.carrier := by
    intro i
    have h0 : cellCenter i.1.1 = cellCenter i.1.1 + (0 : ℝ) • (cellCenter i.1.1 -
        cellCenter i.1.1) := by rw [zero_smul, add_zero]
    refine (mem_carrier_iff _ _).mpr ⟨?_, fun j hj => ?_⟩
    · rw [h0, cellCoordinates_scale, zero_smul, norm_zero]; exact zero_le_one
    · rw [cellCenter, ite_eq_right hj, add_zero, mul_div_cancel₀]
      positivity
  have hscale : ∀ (i : I) (t : unitInterval), ∀ y ∈ i.1.1.carrier,
      cellCenter i.1.1 + (t : ℝ) • (y - cellCenter i.1.1) ∈ i.1.1.carrier := by
    intro i t y hy
    have hm := (mem_carrier_iff _ _).mp hy
    refine (mem_carrier_iff _ _).mpr ⟨?_, scale_notMem_free _ _ hm.2⟩
    rw [cellCoordinates_scale, norm_smul, Real.norm_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans hm.1
  let c : CollaredCells I (skeleton V d) :=
    { cell := cell
      isClosed_base := isClosed_skeleton hV d
      isCompact_cell := fun i => by
        refine (IsEmbedding.subtypeVal.isCompact_iff).mpr ?_
        rw [image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hsub i)]
        exact isCompact_carrier _
      locallyFinite := (locallyFinite_carrier hV).comp_injective Subtype.val_injective
      inter_subset := fun i j hij y hy => by
        by_contra hn
        have hi : y.1 ∈ i.1.1.interior := by
          by_contra h
          exact hn ((hsk i y hy.1).mpr h)
        have hj : y.1 ∈ j.1.1.interior := by
          by_contra h
          exact hn ((hsk j y hy.2).mpr h)
        obtain ⟨x, hx, hxi⟩ := i.1.2
        obtain ⟨x', hx', hxj⟩ := j.1.2
        rw [← hxi] at hi
        rw [← hxj] at hj
        refine hij (Subtype.ext (Subtype.ext ?_))
        rw [← hxi, ← hxj, ← (cellOf_eq_of_mem_interior hV hx hi).2,
          (cellOf_eq_of_mem_interior hV hx' hj).2]
      height := height
      retraction := retraction
      continuousOn_height := fun i => (hheight i).continuousOn
      height_mem := fun i y hy => ⟨norm_nonneg _, ((mem_carrier_iff _ _).mp hy).1⟩
      height_eq_one := hone
      continuousOn_retraction := fun i => by
        rw [IsInducing.subtypeVal.continuousOn_iff]
        exact (hproj i).continuousOn.congr fun y hy => hretv i y hy.1 hy.2
      retraction_mem := fun i y hy h => by
        have hv := hretv i y hy h
        have hc : retraction i y ∈ cell i := by
          change (retraction i y).1 ∈ i.1.1.carrier
          rw [hv]; exact (hret i y hy h).1
        refine ⟨hc, (hone i _ hc).mp ?_⟩
        change ‖cellCoordinates i.1.1 (retraction i y).1‖ = 1
        rw [hv]; exact (hret i y hy h).2
      retraction_eq := fun i y hy => by
        have h1 : height i y = 1 := (hone i y hy.1).mpr hy.2
        have h : 1 / 2 ≤ height i y := by rw [h1]; norm_num
        refine Subtype.ext ((hretv i y hy.1 h).trans ?_)
        have e : max (height i y) (1 / 2) = 1 := by rw [h1]; norm_num
        simp only [proj, e, inv_one, one_smul, add_sub_cancel]
      contractible := fun i => by
        have hz : (⟨cellCenter i.1.1, hsub i (hcenter i)⟩ : V) ∈ cell i := hcenter i
        have hm : ∀ w : unitInterval × cell i,
            cellCenter i.1.1 + (w.1 : ℝ) • (w.2.1.1 - cellCenter i.1.1) ∈ i.1.1.carrier :=
          fun w => hscale i w.1 _ w.2.2
        let H : C(unitInterval × cell i, cell i) :=
          ⟨fun w => ⟨⟨_, hsub i (hm w)⟩, hm w⟩,
            Continuous.subtype_mk (Continuous.subtype_mk (continuous_const.add
              ((continuous_subtype_val.comp continuous_fst).smul
                ((continuous_subtype_val.comp (continuous_subtype_val.comp
                  continuous_snd)).sub continuous_const))) _) _⟩
        refine ⟨H, ⟨_, hz⟩, fun y => ?_, fun y => ?_⟩
        · refine Subtype.ext (Subtype.ext ?_)
          change cellCenter i.1.1 + ((0 : unitInterval) : ℝ) • _ = _
          rw [Set.Icc.coe_zero, zero_smul, add_zero]
        · refine Subtype.ext (Subtype.ext ?_)
          change cellCenter i.1.1 + ((1 : unitInterval) : ℝ) • (y.1.1 - cellCenter i.1.1) = _
          rw [Set.Icc.coe_one, one_smul, add_sub_cancel] }
  refine ⟨I, c, ?_⟩
  ext y
  constructor
  · rintro (h | h)
    · exact Nat.lt_succ_of_lt h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    obtain ⟨x, hx, hxi⟩ := i.1.2
    have h := cellOf_of_mem_carrier hV hx (y := y.1) (hxi ▸ hi)
    have hcard := Finset.card_le_card h.2.2.1
    rw [hxi, i.2] at hcard
    exact Nat.lt_succ_of_le hcard
  · intro h
    rcases (Nat.le_of_lt_succ h).lt_or_eq with h' | h'
    · exact Or.inl h'
    refine Or.inr (mem_iUnion.mpr ⟨⟨⟨cellOf V y.1, y.1, y.2, rfl⟩, h'⟩, ?_⟩)
    exact (cellOf V y.1).interior_subset_carrier (mem_interior_cellOf V y.1)

theorem hasBundlesOver_univ (b : TopologicalMicrobundle V E (Fin n → ℝ)) {O : Set E}
    (hOc : b.IsCharted O) : b.HasBundlesOver O univ := by
  have h : ∀ d, b.HasBundlesOver O (skeleton V d) := by
    intro d
    induction d with
    | zero =>
      have e : skeleton V 0 = ∅ := eq_empty_of_forall_notMem fun y hy => Nat.not_lt_zero _ hy
      rw [e]
      exact fun O' _ _ _ => ⟨∅, empty_subset _, fun x hx => hx.elim⟩
    | succ d ih =>
      obtain ⟨ι, c, e⟩ := exists_collaredCells hV d
      rw [← e]
      exact b.hasBundlesOver_union hOc c ih
  have e : skeleton V (N + 1) = univ := eq_univ_of_forall fun y =>
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))
  exact e ▸ h (N + 1)

end Open

end Novikov.TopologicalMicrobundle

namespace Novikov

open TopologicalMicrobundle

universe u v

theorem exists_euclideanBundleNeighborhood_subset {n : ℕ} {X : Type u} {E : Type v}
    [TopologicalSpace X] [TopologicalSpace E] (b : TopologicalMicrobundle X E (Fin n → ℝ))
    (hX : IsEuclideanNeighborhoodRetract X) {D : Set E} (hD : IsOpen D)
    (hsD : ∀ x, b.sectionMap x ∈ D) : ∃ U : b.EuclideanBundleNeighborhood, U.total ⊆ D := by
  classical
  obtain ⟨N, V, hV, i, r, hri⟩ := hX
  let a := b.comap r
  let Z := {y : V × E // r y.1 = b.projection y.2}
  let O : Set Z := {z | (∃ c : OpenPartialHomeomorph Z (V × (Fin n → ℝ)),
    z ∈ c.source ∧ ∀ w ∈ c.source, (c w).1 = a.projection w)} ∩ {z | z.1.2 ∈ D}
  have hO : IsOpen O := by
    refine IsOpen.inter ?_ (hD.preimage (continuous_snd.comp continuous_subtype_val))
    refine isOpen_iff_forall_mem_open.mpr ?_
    rintro z ⟨c, hz, hc⟩
    exact ⟨c.source, fun w hw => ⟨c, hw, hc⟩, c.open_source, hz⟩
  have hOc : a.IsCharted O := fun z hz => hz.1
  have hsO : ∀ y, a.sectionMap y ∈ O := by
    intro y
    obtain ⟨c, hc, hp, -⟩ := a.localCoordinates y
    exact ⟨⟨c, hc, hp⟩, hsD _⟩
  obtain ⟨T, hT, hTb⟩ := hasBundlesOver_univ hV a hOc O Subset.rfl hO hsO
  have hTO : T ⊆ O := fun z hz => (hT hz).1
  have hTo : IsOpen T := by
    have h := a.isOpen_of_isBundleOver hOc hTO hTb
    have hc : Continuous fun z : Z => (⟨z, mem_univ _⟩ : a.projection ⁻¹' univ) :=
      continuous_id.subtype_mk _
    exact h.preimage hc
  let j : E → Z := fun e => ⟨(i (b.projection e), e), hri _⟩
  have hj : Continuous j :=
    ((i.continuous.comp b.projection.continuous).prodMk continuous_id).subtype_mk _
  let TB : Set E := j ⁻¹' T
  have hTB : IsOpen TB := hTo.preimage hj
  have hsec : ∀ x, j (b.sectionMap x) = a.sectionMap (i x) := by
    intro x
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change i (b.projection (b.sectionMap x)) = i x
      rw [b.projection_section]
    · change b.sectionMap x = b.sectionMap (r (i x))
      rw [hri]
  have hsT : ∀ y : V, a.sectionMap y ∈ T := by
    intro y
    obtain ⟨W, -, hyW, ⟨τ⟩⟩ := hTb y (mem_univ _)
    rw [← τ.zero y ⟨hyW, mem_univ _⟩]
    exact τ.mem y ⟨hyW, mem_univ _⟩ 0
  refine ⟨⟨TB, hTB, fun x => ?_, fun x => ?_⟩, fun e he => (hTO he).2⟩
  · change j (b.sectionMap x) ∈ T
    rw [hsec]; exact hsT _
  obtain ⟨W, hW, hxW, ⟨τ⟩⟩ := hTb (i x) (mem_univ _)
  let WX : Set X := i ⁻¹' W
  have hWX : IsOpen WX := hW.preimage i.continuous
  have hmW : ∀ y ∈ WX, i y ∈ W ∩ univ := fun y hy => ⟨hy, mem_univ _⟩
  let f : X × (Fin n → ℝ) → E := fun w => (τ.toFun (i w.1, w.2)).1.2
  let g : E → X × (Fin n → ℝ) := fun e => (b.projection e, τ.coord (j e))
  have hfp : ∀ y ∈ WX, ∀ v, b.projection (f (y, v)) = y := by
    intro y hy v
    have h₁ : (τ.toFun (i y, v)).1.1 = i y := τ.proj _ (hmW y hy) v
    refine (τ.toFun (i y, v)).2.symm.trans ?_
    rw [h₁, hri]
  have hfj : ∀ y ∈ WX, ∀ v, j (f (y, v)) = τ.toFun (i y, v) := by
    intro y hy v
    refine Subtype.ext (Prod.ext ?_ rfl)
    change i (b.projection (f (y, v))) = (τ.toFun (i y, v)).1.1
    rw [hfp y hy]
    exact (τ.proj _ (hmW y hy) v).symm
  let src : Set (X × (Fin n → ℝ)) := WX ×ˢ univ
  let tgt : Set E := TB ∩ b.projection ⁻¹' WX
  have hjp : ∀ e ∈ tgt, a.projection (j e) ∈ W ∩ univ := fun e he => hmW _ he.2
  let pe : PartialEquiv (X × (Fin n → ℝ)) E :=
    { toFun := f
      invFun := g
      source := src
      target := tgt
      map_source' := fun w hw => by
        refine ⟨?_, ?_⟩
        · change j (f (w.1, w.2)) ∈ T
          rw [hfj _ hw.1]; exact τ.mem _ (hmW _ hw.1) _
        · change b.projection (f (w.1, w.2)) ∈ WX
          rw [hfp _ hw.1]; exact hw.1
      map_target' := fun e he => ⟨he.2, mem_univ _⟩
      left_inv' := fun w hw => by
        refine Prod.ext (hfp _ hw.1 _) ?_
        change τ.coord (j (f (w.1, w.2))) = w.2
        rw [hfj _ hw.1, τ.coord_toFun _ (hmW _ hw.1)]
      right_inv' := fun e he => by
        have h := τ.toFun_coord (j e) he.1 (hjp e he)
        change (τ.toFun (a.projection (j e), τ.coord (j e))).1.2 = e
        rw [h] }
  have hfc : ContinuousOn f src := by
    refine (continuous_snd.comp continuous_subtype_val).comp_continuousOn ?_
    exact τ.continuousOn_toFun.comp ((i.continuous.comp continuous_fst).prodMk
      continuous_snd).continuousOn fun w hw => ⟨hmW _ hw.1, mem_univ _⟩
  have hgc : ContinuousOn g tgt :=
    b.projection.continuous.continuousOn.prodMk (τ.continuousOn_coord.comp hj.continuousOn
      fun e he => ⟨he.1, hjp e he⟩)
  let Φ : OpenPartialHomeomorph (X × (Fin n → ℝ)) E :=
    { toPartialEquiv := pe
      open_source := hWX.prod isOpen_univ
      open_target := hTB.inter (hWX.preimage b.projection.continuous)
      continuousOn_toFun := hfc
      continuousOn_invFun := hgc }
  refine ⟨WX, Φ, hxW, hWX, rfl, rfl, fun z hz => hfp _ hz.1 _, fun y hy => ?_⟩
  change (τ.toFun (i y, 0)).1.2 = b.sectionMap y
  rw [τ.zero _ (hmW y hy)]
  change b.sectionMap (r (i y)) = b.sectionMap y
  rw [hri]

theorem kisterMazur_unique_germ {n : ℕ} {X : Type u} {E : Type v} [TopologicalSpace X]
    [TopologicalSpace E] (b : TopologicalMicrobundle X E (Fin n → ℝ))
    (hX : IsEuclideanNeighborhoodRetract X) (U₁ U₂ : b.EuclideanBundleNeighborhood) :
    ∃ h : U₁.total ≃ₜ U₂.total, (∀ z, b.projection (h z).1 = b.projection z.1) ∧
      (∀ x, (h ⟨b.sectionMap x, U₁.section_mem x⟩).1 = b.sectionMap x) ∧
      ∀ (y : X) (s : (Fin n → ℝ) → U₁.total), Continuous s → Function.Injective s →
        (∀ v, b.projection (s v).1 = y) → (s 0).1 = b.sectionMap y →
        ∀ (κ : E → Fin n → ℝ) (W : Set E), IsOpen W → b.sectionMap y ∈ W → ContinuousOn κ W →
          InjOn κ (W ∩ b.projection ⁻¹' {y}) → κ (b.sectionMap y) = 0 →
          germDegree (fun v => κ (h (s v)).1) = germDegree (fun v => κ (s v).1) := by
  have hmetric : T2Space X ∧ ParacompactSpace X := by
    obtain ⟨N, V, -, i, r, hri⟩ := hX
    have he : IsEmbedding i :=
      Function.LeftInverse.isEmbedding (f := r) hri r.continuous i.continuous
    have : TopologicalSpace.MetrizableSpace X := he.metrizableSpace
    let := TopologicalSpace.metrizableSpaceMetric X
    exact ⟨inferInstance, inferInstance⟩
  have := hmetric.1
  have := hmetric.2
  obtain ⟨U₃, h₃⟩ := exists_euclideanBundleNeighborhood_subset b hX
    (U₁.isOpen_total.inter U₂.isOpen_total) fun x => ⟨U₁.section_mem x, U₂.section_mem x⟩
  have charts : ∀ U : b.EuclideanBundleNeighborhood, ∀ y : X, ∃ (V : Set X)
      (φ : OpenPartialHomeomorph (X × (Fin n → ℝ)) E), y ∈ V ∧ IsOpen V ∧
      b.IsBundleChart U.total V φ := by
    intro U y
    obtain ⟨V, φ, hy, hV, hs, ht, hp, hz⟩ := U.locallyTrivial y
    exact ⟨V, φ, hy, hV, ⟨hs, ht, hp, hz⟩⟩
  have iso : ∀ U : b.EuclideanBundleNeighborhood, U₃.total ⊆ U.total →
      ∃ h : U₃.total ≃ₜ U.total, (∀ z, b.projection (h z).1 = b.projection z.1) ∧
        (∀ x, (h ⟨b.sectionMap x, U₃.section_mem x⟩).1 = b.sectionMap x) ∧
        ∀ y, ∃ H : unitInterval × {z // z ∈ U₃.total ∧ b.projection z = y} → E, Continuous H ∧
          (∀ t, Function.Injective fun z => H (t, z)) ∧ (∀ t z, b.projection (H (t, z)) = y) ∧
          (∀ t z, z.1 = b.sectionMap y → H (t, z) = b.sectionMap y) ∧
          (∀ z, H (0, z) = z.1) ∧ ∀ z, H (1, z) = (h ⟨z.1, z.2.1⟩).1 := by
    intro U hU
    obtain ⟨g, hg, hgi⟩ := b.exists_bundle_isomorphism_isotopic hU (charts U₃) (charts U)
    obtain ⟨k, hkc, hk, hkg⟩ := b.exists_fiber_inverse g hg (charts U₃) (charts U)
    let h : U₃.total ≃ₜ U.total :=
      { toFun := fun z => ⟨g.toFun z.1, g.mapsTo z.2⟩
        invFun := fun w => ⟨k w.1, (hk _ w.2).1⟩
        left_inv := fun z => Subtype.ext (hkg _ z.2)
        right_inv := fun w => Subtype.ext (hk _ w.2).2.1
        continuous_toFun := g.continuousOn.domRestrict.subtype_mk _
        continuous_invFun := hkc.domRestrict.subtype_mk _ }
    exact ⟨h, fun z => g.projection_eq _ z.2, fun x => g.section_eq x, hgi⟩
  obtain ⟨h₁, hp₁, hs₁, hi₁⟩ := iso U₁ fun z hz => (h₃ hz).1
  obtain ⟨h₂, hp₂, hs₂, hi₂⟩ := iso U₂ fun z hz => (h₃ hz).2
  refine ⟨h₁.symm.trans h₂, fun z => ?_, fun x => ?_, ?_⟩
  · change b.projection (h₂ (h₁.symm z)).1 = _
    rw [hp₂, ← hp₁, h₁.apply_symm_apply]
  · have e : h₁.symm ⟨b.sectionMap x, U₁.section_mem x⟩ =
        ⟨b.sectionMap x, U₃.section_mem x⟩ :=
      h₁.symm_apply_eq.mpr (Subtype.ext (hs₁ x).symm)
    change (h₂ (h₁.symm _)).1 = _
    rw [e]; exact hs₂ x
  intro y s hsc hsi hsp hs0 κ W hW hyW hκc hκi hκ0
  let t : (Fin n → ℝ) → U₃.total := fun v => h₁.symm (s v)
  have htc : Continuous t := h₁.symm.continuous.comp hsc
  have hti : Function.Injective t := h₁.symm.injective.comp hsi
  have htp (v : Fin n → ℝ) : b.projection (t v).1 = y := by
    rw [← hp₁, h₁.apply_symm_apply, hsp]
  have ht0 : (t 0).1 = b.sectionMap y := by
    have e : t 0 = ⟨b.sectionMap y, U₃.section_mem y⟩ :=
      h₁.symm_apply_eq.mpr (Subtype.ext (hs0.trans (hs₁ y).symm))
    rw [e]
  have key (h : U₃.total → E)
      (hi : ∃ H : unitInterval × {z // z ∈ U₃.total ∧ b.projection z = y} → E, Continuous H ∧
        (∀ a, Function.Injective fun z => H (a, z)) ∧ (∀ a z, b.projection (H (a, z)) = y) ∧
        (∀ a z, z.1 = b.sectionMap y → H (a, z) = b.sectionMap y) ∧
        (∀ z, H (0, z) = z.1) ∧ ∀ z, H (1, z) = h ⟨z.1, z.2.1⟩) :
      germDegree (fun v => κ (h (t v))) = germDegree (fun v => κ (t v).1) := by
    obtain ⟨H, hHc, hHi, hHp, hHs, hH0, hH1⟩ := hi
    let w : (Fin n → ℝ) → {z // z ∈ U₃.total ∧ b.projection z = y} :=
      fun v => ⟨(t v).1, (t v).2, htp v⟩
    have hwc : Continuous w := (continuous_subtype_val.comp htc).subtype_mk _
    have hw0 : (w 0).1 = b.sectionMap y := ht0
    have hHw : Continuous fun a : unitInterval × (Fin n → ℝ) => H (a.1, w a.2) :=
      hHc.comp (continuous_fst.prodMk (hwc.comp continuous_snd))
    have htube : ∀ᶠ v in 𝓝 (0 : Fin n → ℝ), ∀ a ∈ (univ : Set unitInterval), H (a, w v) ∈ W := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun a _ => ?_
      have hc : Continuous fun z : (Fin n → ℝ) × unitInterval => H (z.2, w z.1) :=
        hHc.comp (continuous_snd.prodMk (hwc.comp continuous_fst))
      refine (hW.preimage hc).mem_nhds ?_
      change H (a, w 0) ∈ W
      rw [hHs a (w 0) hw0]
      exact hyW
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp htube
    have hmem (a : unitInterval) (v : Fin n → ℝ) (hv : v ∈ Metric.closedBall (0 : Fin n → ℝ) r) :
        H (a, w v) ∈ W ∩ b.projection ⁻¹' {y} :=
      ⟨hsub hv a (mem_univ a), hHp a (w v)⟩
    have hd := germDegree_eq_of_homotopy (n := n) hr
      (fun a : unitInterval × (Fin n → ℝ) => κ (H (a.1, w a.2)))
      (hκc.comp hHw.continuousOn fun a ha => (hmem a.1 a.2 ha.2).1)
      (fun a v hv v' hv' e => by
        have e' := hκi (hmem a v hv) (hmem a v' hv') e
        have e'' := hHi a e'
        exact hti (Subtype.ext (congrArg Subtype.val e'' :)))
      (fun a => by
        change κ (H (a, w 0)) = 0
        rw [hHs a (w 0) hw0, hκ0])
    have e0 : (fun v => κ (H (0, w v))) = fun v => κ (t v).1 := funext fun v => by rw [hH0]
    have e1 : (fun v => κ (H (1, w v))) = fun v => κ (h (t v)) := funext fun v => by rw [hH1]
    rw [e0, e1] at hd
    exact hd.symm
  have e1 : (fun v => κ (s v).1) = fun v => κ (h₁ (t v)).1 :=
    funext fun v => by rw [h₁.apply_symm_apply]
  change germDegree (fun v => κ (h₂ (t v)).1) = _
  rw [e1, key (fun z => (h₂ z).1) (hi₂ y), key (fun z => (h₁ z).1) (hi₁ y)]

theorem kisterMazur_unique {n : ℕ} {X : Type u} {E : Type v} [TopologicalSpace X]
    [TopologicalSpace E] (b : TopologicalMicrobundle X E (Fin n → ℝ))
    (hX : IsEuclideanNeighborhoodRetract X) (U₁ U₂ : b.EuclideanBundleNeighborhood) :
    ∃ h : U₁.total ≃ₜ U₂.total, (∀ z, b.projection (h z).1 = b.projection z.1) ∧
      ∀ x, (h ⟨b.sectionMap x, U₁.section_mem x⟩).1 = b.sectionMap x := by
  obtain ⟨h, hp, hs, -⟩ := kisterMazur_unique_germ b hX U₁ U₂
  exact ⟨h, hp, hs⟩

end Novikov
