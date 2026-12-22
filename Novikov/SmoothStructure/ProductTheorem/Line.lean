module

public import Novikov.SmoothStructure.ProductTheorem.ChartCase
public import Mathlib.Order.Zorn
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff ENNReal

namespace Novikov

open DiffStructure Windowblind

theorem exists_extension_of_concordance {n : ℕ} (hn : 4 ≤ n) {X : Type*} [TopologicalSpace X]
    [MetrizableSpace X] (σ : DiffStructure (lineModel (n + 1)) X) (U : Opens X)
    (τ : DiffStructure (lineModel (n + 1)) U) (Γ : (σ.restrict U).Concordance τ) :
    ∃ σ₁ : DiffStructure (lineModel (n + 1)) X, σ₁.restrict U = τ := by
  let _ := metrizableSpaceMetric X
  have vU : IsOpenEmbedding (Subtype.val : U → X) := U.isOpen.isOpenEmbedding_subtypeVal
  let μ : ModelEquiv (lineModel (n + 1)) (manifoldModel (n + 2)) :=
    ⟨snocHalf n, snocModel n, snoc_model n⟩
  set Φ := (σ.restrict U).changeModel μ with hΦ
  set Ψ := μ.prodRight (𝓡∂ 1) with hΨ
  set Γ' := Γ.total.changeModel Ψ with hΓ'
  let _ : ChartedSpace (ManifoldHalfSpace (n + 2)) U := Φ.chartedSpace
  have Γc : Γ'.HasProductCorners ((manifoldModel (n + 2)).boundary U) interval.boundary := by
    have b : (manifoldModel (n + 2)).boundary U = (σ.restrict U).boundary :=
      boundary_changeModel _ μ
    rw [b]
    exact hasProductCorners_changeModel Γ.corners μ Ψ fun _ => rfl
  have Γ0 : Φ.IsSliceOf Γ' 0 := Γ.slice_zero.changeModel μ Ψ
  have Γ1 : (τ.changeModel μ).IsSliceOf Γ' 1 := Γ.slice_one.changeModel μ Ψ
  have empty : Γ'.restrict ⟨(∅ : Set U) ×ˢ univ, isOpen_empty.prod isOpen_univ⟩
      = (Φ.prod interval).restrict ⟨(∅ : Set U) ×ˢ univ, isOpen_empty.prod isOpen_univ⟩ := by
    have : IsEmpty (⟨(∅ : Set U) ×ˢ univ, isOpen_empty.prod isOpen_univ⟩ :
        Opens (U × unitInterval)) := ⟨fun w => w.2.1⟩
    exact Subsingleton.elim _ _
  let ε : C(U × unitInterval, ℝ≥0∞) :=
    ⟨fun w => infEDist (w.1 : X) (U : Set X)ᶜ / 2,
      (ENNReal.continuous_div_const 2 two_ne_zero).comp
        (continuous_infEDist.comp (continuous_subtype_val.comp continuous_fst))⟩
  have hε : ∀ w, 0 < ε w := by
    intro w
    refine ENNReal.div_pos (fun h => ?_) ENNReal.ofNat_ne_top
    have : (w.1 : X) ∈ closure (U : Set X)ᶜ := mem_closure_iff_infEDist_zero.2 h
    rw [U.isOpen.isClosed_compl.closure_eq] at this
    exact this w.1.2
  obtain ⟨h, -, himb, -, -, -, hresp, hsurj, hsmall⟩ :=
    concordance_implies_isotopy_complement (σ := Φ) (Γ := Γ') Γc Γ0 (C := ∅) (U := ∅) (D := univ)
      (V := univ) isClosed_empty isOpen_empty subset_rfl empty isClosed_univ isOpen_univ
      (subset_univ _) ε hε (Or.inl (by omega))
  obtain ⟨Ho, cat⟩ : (Φ.prod interval).IsImbedding Γ' (h.slice 1) := by
    refine isImbedding_of_near_univ ?_
    rwa [empty_union, univ_prod_univ] at himb
  have at1 : ∀ x : U, (h.slice 1 (x, 1)).2 = 1 := fun x =>
    (hresp 1 ⟨mem_univ x, mem_singleton _⟩).2
  have sur1 : ∀ x : U, ∃ y, h.slice 1 (y, 1) = (x, 1) := by
    intro x
    obtain ⟨z, hz, e⟩ := hsurj 1 (show (x, (1 : unitInterval)) ∈ univ ×ˢ {1} from
      ⟨mem_univ _, mem_singleton _⟩)
    have z2 : z.2 = 1 := hz.2
    exact ⟨z.1, by rw [show (z.1, (1 : unitInterval)) = z from Prod.ext rfl z2.symm]; exact e⟩
  have sym1 : ∀ x : U, ((h.slice 1).symm (x, 1)).2 = 1 := by
    intro x
    obtain ⟨y, e⟩ := sur1 x
    rw [← e, (h.slice 1).symm_apply_apply]
  let κ : U ≃ₜ U :=
    { toFun := fun x => (h.slice 1 (x, 1)).1
      invFun := fun x => ((h.slice 1).symm (x, 1)).1
      left_inv := fun x => by
        have e : ((h.slice 1 (x, 1)).1, (1 : unitInterval)) = h.slice 1 (x, 1) :=
          Prod.ext rfl (at1 x).symm
        change ((h.slice 1).symm ((h.slice 1 (x, 1)).1, 1)).1 = x
        rw [e, (h.slice 1).symm_apply_apply]
      right_inv := fun x => by
        have e : (((h.slice 1).symm (x, 1)).1, (1 : unitInterval)) = (h.slice 1).symm (x, 1) :=
          Prod.ext rfl (sym1 x).symm
        change (h.slice 1 (((h.slice 1).symm (x, 1)).1, 1)).1 = x
        rw [e, (h.slice 1).apply_symm_apply]
      continuous_toFun := continuous_fst.comp ((h.slice 1).continuous.comp
        (continuous_id.prodMk continuous_const))
      continuous_invFun := continuous_fst.comp ((h.slice 1).symm.continuous.comp
        (continuous_id.prodMk continuous_const)) }
  have level : ∀ x, h.slice 1 (x, 1) = (κ x, 1) := fun x => Prod.ext rfl (at1 x)
  have κρ : (τ.changeModel μ).comap κ κ.isOpenEmbedding = Φ := by
    have hN : IsOpenEmbedding fun z : (⊤ : Opens (U × unitInterval)) => h.slice 1 z.1 :=
      Ho.comp (⊤ : Opens (U × unitInterval)).isOpen.isOpenEmbedding_subtypeVal
    have e : Γ'.comap _ hN = (Φ.prod interval).restrict ⊤ := by
      rw [DiffStructure.restrict, ← cat, comap_comp]
      rfl
    have f := face_eq Γ1 (G := h.slice 1) ⊤ hN e κ.isOpenEmbedding level ⊤ fun _ _ => trivial
    refine eq_of_restrict_cover (ι := Unit) (fun _ => ⊤) (fun _ => ⟨(), trivial⟩) fun _ => f
  have κρ' : τ.comap κ κ.isOpenEmbedding = σ.restrict U := by
    have a := congrArg (fun θ : DiffStructure _ U => θ.changeModel μ.symm) κρ
    simp only [hΦ, ← changeModel_comap, changeModel_symm] at a
    exact a
  have close : ∀ y : U, edist (κ y : X) y < infEDist (y : X) (range (Subtype.val : U → X))ᶜ / 2 := by
    intro y
    have a := hsmall 1 (y, 1)
    rw [level] at a
    change edist (κ y, (1 : unitInterval)) (y, 1) < infEDist (y : X) (U : Set X)ᶜ / 2 at a
    rw [Subtype.range_coe]
    refine lt_of_le_of_lt ?_ a
    rw [Prod.edist_eq]
    exact le_max_left _ _
  obtain ⟨K, Kj, -⟩ := exists_homeomorph_extend vU κ close
  refine ⟨σ.comap K.symm K.symm.isOpenEmbedding, ?_⟩
  have e : (K.symm : X → X) ∘ (Subtype.val : U → X) = Subtype.val ∘ κ.symm := by
    funext u
    refine K.symm_apply_eq.2 ?_
    change (u : X) = K (κ.symm u)
    rw [Kj, κ.apply_symm_apply]
  have a : (σ.comap K.symm K.symm.isOpenEmbedding).restrict U
      = (σ.restrict U).comap κ.symm κ.symm.isOpenEmbedding := by
    rw [DiffStructure.restrict, DiffStructure.restrict, comap_comp, comap_comp]
    simp only [e]
  have i : (κ : U → U) ∘ κ.symm = id := funext κ.apply_symm_apply
  rw [a, ← κρ', comap_comp]
  simp only [i, DiffStructure.comap_id]

theorem isOpenEmbedding_of_strictMono_fibres {F : ℝ → unitInterval → ℝ}
    (Fc : Continuous fun z : ℝ × unitInterval => F z.1 z.2) (Fm : ∀ t, StrictMono fun r => F r t) :
    IsOpenEmbedding fun z : ℝ × unitInterval => (F z.1 z.2, z.2) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (Fc.prodMk continuous_snd)
    (fun a b h => ?_) fun O hO => ?_
  · have t := congrArg Prod.snd h
    have v := congrArg Prod.fst h
    change a.2 = b.2 at t
    change F a.1 a.2 = F b.1 b.2 at v
    rw [← t] at v
    exact Prod.ext ((Fm a.2).injective v) t
  · refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨⟨r, t⟩, h, rfl⟩
    obtain ⟨A, B, hA, hB, rA, tB, sub⟩ := isOpen_prod_iff.1 hO r t h
    obtain ⟨d, hd, ds⟩ := Metric.isOpen_iff.1 hA r rA
    have inA : ∀ s ∈ Icc (r - d / 2) (r + d / 2), s ∈ A := by
      intro s hs
      refine ds ?_
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    have lo : F (r - d / 2) t < F r t := Fm t (by linarith)
    have hi : F r t < F (r + d / 2) t := Fm t (by linarith)
    have cl : Continuous fun w : ℝ × unitInterval => F (r - d / 2) w.2 :=
      Fc.comp (continuous_const.prodMk continuous_snd)
    have ch : Continuous fun w : ℝ × unitInterval => F (r + d / 2) w.2 :=
      Fc.comp (continuous_const.prodMk continuous_snd)
    have e1 : ∀ᶠ w : ℝ × unitInterval in 𝓝 (F r t, t), F (r - d / 2) w.2 < w.1 :=
      (isOpen_lt cl continuous_fst).mem_nhds lo
    have e2 : ∀ᶠ w : ℝ × unitInterval in 𝓝 (F r t, t), w.1 < F (r + d / 2) w.2 :=
      (isOpen_lt continuous_fst ch).mem_nhds hi
    have e3 : ∀ᶠ w : ℝ × unitInterval in 𝓝 (F r t, t), w.2 ∈ B :=
      continuous_snd.continuousAt.preimage_mem_nhds (hB.mem_nhds tB)
    filter_upwards [e1, e2, e3] with w a b c
    have cs : Continuous fun s => F s w.2 := Fc.comp (continuous_id.prodMk continuous_const)
    obtain ⟨s, hs, es⟩ := intermediate_value_Icc (show r - d / 2 ≤ r + d / 2 by linarith)
      cs.continuousOn ⟨a.le, b.le⟩
    exact ⟨(s, w.2), sub ⟨inA s hs, c⟩, Prod.ext es rfl⟩

def cylinder {M : Type*} [TopologicalSpace M] (U : Opens M) : Opens (M × ℝ) :=
  ⟨(U : Set M) ×ˢ univ, U.isOpen.prod isOpen_univ⟩

def cylinderHomeomorph {M : Type*} [TopologicalSpace M] (U : Opens M) : cylinder U ≃ₜ U × ℝ where
  toFun w := (⟨w.1.1, w.2.1⟩, w.1.2)
  invFun p := ⟨((p.1 : M), p.2), p.1.2, mem_univ _⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
    (continuous_snd.comp continuous_subtype_val)
  continuous_invFun := ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk
    _

def cylinderStructure {M : Type*} [TopologicalSpace M] {m : ℕ} (U : Opens M)
    (τ : DiffStructure (manifoldModel m) U) : DiffStructure (lineModel m) (cylinder U) :=
  (τ.prod lineStructure).comap (cylinderHomeomorph U) (cylinderHomeomorph U).isOpenEmbedding

def shiftUp (s : ℝ) : ℝ := 1 + Real.exp s

theorem isOpenEmbedding_shiftUp : IsOpenEmbedding shiftUp :=
  (Homeomorph.addLeft (1 : ℝ)).isOpenEmbedding.comp Real.isOpenEmbedding_exp

theorem lineStructure_comap_shiftUp :
    lineStructure.comap shiftUp isOpenEmbedding_shiftUp = lineStructure := by
  have s : lineStructure.Smooth lineStructure shiftUp :=
    smooth_ofChartedSpace (contDiff_const.add Real.contDiff_exp).contMDiff
  refine comap_eq_of_smooth _ s (g := fun r => Real.log (r - 1)) (fun x => ?_) ?_
  · change Real.log (1 + Real.exp x - 1) = x
    rw [add_sub_cancel_left, Real.log_exp]
  · have pos : ∀ r ∈ range shiftUp, r - 1 ≠ 0 := by
      rintro _ ⟨x, rfl⟩
      change 1 + Real.exp x - 1 ≠ 0
      rw [add_sub_cancel_left]
      exact (Real.exp_pos _).ne'
    have a : ContDiffOn ℝ ∞ (fun r => Real.log (r - 1)) (range shiftUp) :=
      (contDiff_id.sub contDiff_const).contDiffOn.log pos
    exact smoothOn_ofChartedSpace isOpenEmbedding_shiftUp.isOpen_range a.contMDiffOn

def ChartSolvable (n : ℕ) (K : Type*) [TopologicalSpace K] : Prop :=
  ∀ (Φ : DiffStructure (lineModel (n + 1)) (K × ℝ)) (U : Opens K)
    (ρ : DiffStructure (manifoldModel (n + 1)) U),
    Φ.comap (Prod.map Subtype.val id)
      (U.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id) = ρ.prod lineStructure →
    ∃ σ : DiffStructure (manifoldModel (n + 1)) K, σ.restrict U = ρ ∧
      ∃ Γ : Φ.Concordance (σ.prod lineStructure), Γ.IsConditioned ∧ Γ.IsRel (U ×ˢ univ)

theorem chartSolvable_interior {n : ℕ} (hn : 4 ≤ n) : ChartSolvable n (Fin (n + 1) → ℝ) := by
  intro Φ U ρ hρ
  refine product_structure_of_standard hn
    (fun Φ => exists_concordance_standard_interior hn (Homeomorph.refl _) Φ)
    (Or.inr fun σ => ?_) Φ U ρ hρ
  rw [boundary_congr σ ((halfStructure (n + 1)).comap (openHalf n) (isOpenEmbedding_openHalf n)),
    boundary_comap]
  refine eq_empty_of_forall_notMem fun x hx => ?_
  have b : (halfStructure (n + 1)).boundary = (manifoldModel (n + 1)).boundary _ :=
    DiffStructure.boundary_eq _
  have p : 0 < (openHalf n x).1 0 := by
    rw [openHalf_zero]
    exact Real.exp_pos _
  rw [mem_preimage, b, mem_boundary_iff_of_chart (e := OpenPartialHomeomorph.refl _) (mem_univ _),
    SmoothCobordism.MorseExistence.range_manifoldModel] at hx
  have f := (isOpenMap_eval (X := fun _ : Fin (n + 1) => ℝ) 0).preimage_frontier_eq_frontier_preimage
    (continuous_apply (A := fun _ : Fin (n + 1) => ℝ) 0) (Ici (0 : ℝ))
  rw [frontier_Ici] at f
  exact p.ne' ((Set.ext_iff.1 f _).2 hx)

theorem chartSolvable_boundary {n : ℕ} (hn : 5 ≤ n) :
    ChartSolvable n (ManifoldHalfSpace (n + 1)) := by
  intro Φ U ρ hρ
  have : LocallyCompactSpace (ManifoldHalfSpace (n + 1)) :=
    (manifoldModel (n + 1)).locallyCompactSpace
  exact product_structure_of_standard (by omega)
    (fun Φ => exists_concordance_standard_boundary hn (Homeomorph.refl _) Φ) (Or.inl (by omega))
    Φ U ρ hρ

theorem exists_chart_embedding {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace (n + 1)) M] (x : M)
    (hx : x ∈ (manifoldModel (n + 1)).boundary M → 5 ≤ n) :
    (∃ v : (Fin (n + 1) → ℝ) → M, IsOpenEmbedding v ∧ x ∈ range v) ∨
      (5 ≤ n ∧ ∃ v : ManifoldHalfSpace (n + 1) → M, IsOpenEmbedding v ∧ x ∈ range v) := by
  set c := chartAt (ManifoldHalfSpace (n + 1)) x with hc
  have xs : x ∈ c.source := mem_chart_source _ x
  set a : Fin (n + 1) → ℝ := (c x).1 with ha
  have co : IsOpenEmbedding (c.target.domRestrict c.symm) := c.symm.isOpenEmbedding_restrict
  obtain ⟨T, To, hT⟩ := (IsInducing.subtypeVal (t := {v : Fin (n + 1) → ℝ |
    ∀ i : Fin (n + 1), i.val = 0 → 0 ≤ v i})).isOpen_iff.1 c.open_target
  have aT : a ∈ T := by
    have h : c x ∈ c.target := c.map_source xs
    rw [← hT] at h
    exact h
  have build : ∀ (r : ℝ), 0 < r → ball a r ⊆ T →
      IsOpenEmbedding (fun y : Fin (n + 1) → ℝ => a + shrinkFactor r 1 y • y) ∧
      (∀ y : Fin (n + 1) → ℝ, a + shrinkFactor r 1 y • y ∈ T) := by
    intro r hr sub
    have F := isOpenEmbedding_shrink (E := Fin (n + 1) → ℝ) hr (c := fun _ => 1) continuous_const
      (fun _ => zero_le_one)
    have e : IsOpenEmbedding fun y : Fin (n + 1) → ℝ => shrinkFactor r 1 y • y :=
      isOpenEmbedding_of_prod F (t := 0) (fun _ => rfl) fun _ => rfl
    refine ⟨(Homeomorph.addLeft a).isOpenEmbedding.comp e, fun y => sub ?_⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    have h := mul_norm_shrink_lt hr (c := 1) zero_le_one y
    rwa [one_mul] at h
  have val0 : ∀ r : ℝ, a + shrinkFactor r 1 (0 : Fin (n + 1) → ℝ) • (0 : Fin (n + 1) → ℝ) = a :=
    fun r => by rw [smul_zero, add_zero]
  by_cases hi : 0 < a 0
  · left
    have o : IsOpen (T ∩ {y : Fin (n + 1) → ℝ | 0 < y 0}) :=
      To.inter (isOpen_lt continuous_const (continuous_apply 0))
    obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.1 o a ⟨aT, hi⟩
    obtain ⟨Eo, ET⟩ := build r hr (sub.trans inter_subset_left)
    have pos0 : ∀ y : Fin (n + 1) → ℝ, 0 < (a + shrinkFactor r 1 y • y) 0 := by
      intro y
      refine (sub ?_).2
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      have h := mul_norm_shrink_lt hr (c := 1) zero_le_one y
      rwa [one_mul] at h
    have pos : ∀ y : Fin (n + 1) → ℝ, ∀ i : Fin (n + 1), i.val = 0 →
        0 ≤ (a + shrinkFactor r 1 y • y) i := by
      intro y i hi0
      obtain rfl : i = 0 := Fin.ext hi0
      exact (pos0 y).le
    have tg : ∀ y, (⟨_, pos y⟩ : ManifoldHalfSpace (n + 1)) ∈ c.target := by
      intro y
      rw [← hT]
      exact ET y
    let R : Set (Fin (n + 1) → ℝ) := {v | 0 < v 0}
    have Ro : IsOpen R := isOpen_lt continuous_const (continuous_apply 0)
    let j : R → ManifoldHalfSpace (n + 1) := fun v => ⟨v.1, fun i hi0 => by
      obtain rfl : i = 0 := Fin.ext hi0
      exact le_of_lt v.2⟩
    have jo : IsOpenEmbedding j := by
      refine IsOpenEmbedding.of_continuous_injective_isOpenMap
        (continuous_subtype_val.subtype_mk _)
        (fun u v h => by
          have k := congrArg Subtype.val h
          exact Subtype.ext k) fun O hO => ?_
      have e : j '' O = Subtype.val ⁻¹' (Subtype.val '' O) := by
        refine Subset.antisymm ?_ ?_
        · rintro _ ⟨u, hu, rfl⟩
          exact ⟨u, hu, rfl⟩
        · rintro z ⟨u, hu, e⟩
          exact ⟨u, hu, Subtype.ext e⟩
      rw [e]
      exact (Ro.isOpenEmbedding_subtypeVal.isOpenMap O hO).preimage continuous_subtype_val
    let E1 : (Fin (n + 1) → ℝ) → R := fun y => ⟨_, pos0 y⟩
    have E1o : IsOpenEmbedding E1 := IsOpenEmbedding.of_comp E1 Ro.isOpenEmbedding_subtypeVal Eo
    let w : (Fin (n + 1) → ℝ) → c.target := fun y => ⟨⟨_, pos y⟩, tg y⟩
    have wo : IsOpenEmbedding w :=
      IsOpenEmbedding.of_comp w c.open_target.isOpenEmbedding_subtypeVal (jo.comp E1o)
    refine ⟨c.target.domRestrict c.symm ∘ w, co.comp wo, 0, ?_⟩
    change c.symm ⟨_, pos 0⟩ = x
    rw [show (⟨_, pos 0⟩ : ManifoldHalfSpace (n + 1)) = c x from Subtype.ext (val0 r)]
    exact c.left_inv xs
  · have a0 : a 0 = 0 := le_antisymm (not_lt.1 hi) ((c x).2 0 rfl)
    have xb : x ∈ (manifoldModel (n + 1)).boundary M := by
      rw [mem_boundary_iff_of_chart xs, SmoothCobordism.MorseExistence.range_manifoldModel]
      have f := (isOpenMap_eval (X := fun _ : Fin (n + 1) => ℝ)
        0).preimage_frontier_eq_frontier_preimage
        (continuous_apply (A := fun _ : Fin (n + 1) => ℝ) 0) (Ici (0 : ℝ))
      rw [frontier_Ici] at f
      exact (Set.ext_iff.1 f a).1 a0
    right
    refine ⟨hx xb, ?_⟩
    obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.1 To a aT
    obtain ⟨Eo, ET⟩ := build r hr sub
    let half : Set (Fin (n + 1) → ℝ) := {v | ∀ i : Fin (n + 1), i.val = 0 → 0 ≤ v i}
    have pre : (fun y : Fin (n + 1) → ℝ => a + shrinkFactor r 1 y • y) ⁻¹' half = half := by
      ext y
      have p := shrinkFactor_pos hr zero_le_one y
      refine forall_congr' fun i => imp_congr_right fun hi0 => ?_
      obtain rfl : i = 0 := Fin.ext hi0
      change 0 ≤ a 0 + shrinkFactor r 1 y * y 0 ↔ 0 ≤ y 0
      rw [a0, zero_add]
      exact ⟨fun h => nonneg_of_mul_nonneg_right h p, fun h => mul_nonneg p.le h⟩
    have keep : ∀ y : ManifoldHalfSpace (n + 1), a + shrinkFactor r 1 y.1 • y.1 ∈ half := by
      intro y
      have h : y.1 ∈ (fun y : Fin (n + 1) → ℝ => a + shrinkFactor r 1 y • y) ⁻¹' half := by
        rw [pre]
        exact y.2
      exact h
    let E' : ManifoldHalfSpace (n + 1) → ManifoldHalfSpace (n + 1) := fun y => ⟨_, keep y⟩
    have E : IsOpenEmbedding E' := by
      have c : Continuous E' :=
        (Eo.continuous.comp continuous_subtype_val).subtype_mk _
      refine IsOpenEmbedding.of_continuous_injective_isOpenMap c (fun u v h => ?_) fun O hO => ?_
      · have k := congrArg Subtype.val h
        exact Subtype.ext (Eo.injective k)
      obtain ⟨V, Vo, rfl⟩ := isOpen_induced_iff.1 hO
      have e : E' '' (Subtype.val ⁻¹' V)
          = Subtype.val ⁻¹' ((fun y : Fin (n + 1) → ℝ => a + shrinkFactor r 1 y • y) '' V) := by
        refine Subset.antisymm ?_ ?_
        · rintro _ ⟨u, hu, rfl⟩
          exact ⟨u.1, hu, rfl⟩
        · rintro z ⟨u, hu, e⟩
          have h : u ∈ half := by
            rw [← pre]
            change a + shrinkFactor r 1 u • u ∈ half
            rw [show a + shrinkFactor r 1 u • u = z.1 from e]
            exact z.2
          exact ⟨⟨u, h⟩, hu, Subtype.ext e⟩
      rw [e]
      exact (Eo.isOpenMap V Vo).preimage continuous_subtype_val
    have tg : ∀ y : ManifoldHalfSpace (n + 1), ∀ h : ∀ i : Fin (n + 1), i.val = 0 →
        0 ≤ (a + shrinkFactor r 1 y.1 • y.1) i,
        (⟨_, h⟩ : ManifoldHalfSpace (n + 1)) ∈ c.target := by
      intro y h
      rw [← hT]
      exact ET y.1
    let w : ManifoldHalfSpace (n + 1) → c.target := fun y => ⟨E' y, tg y _⟩
    have wo : IsOpenEmbedding w :=
      IsOpenEmbedding.of_comp w c.open_target.isOpenEmbedding_subtypeVal E
    refine ⟨c.target.domRestrict c.symm ∘ w, co.comp wo, boundaryHalf 0, ?_⟩
    change c.symm (E' (boundaryHalf 0)) = x
    have z : (boundaryHalf (0 : Fin n → ℝ)).1 = 0 := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · rfl
    have e : E' (boundaryHalf 0) = c x := by
      refine Subtype.ext ?_
      change a + shrinkFactor r 1 (boundaryHalf (0 : Fin n → ℝ)).1 • (boundaryHalf (0 : Fin n → ℝ)).1
        = a
      rw [z]
      exact val0 r
    rw [e]
    exact c.left_inv xs

end Novikov
