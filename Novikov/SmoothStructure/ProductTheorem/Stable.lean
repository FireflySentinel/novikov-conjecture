module

public import Novikov.SmoothStructure.ProductTheorem.Concatenation
public import Novikov.SmoothStructure.Product.Local
public import Novikov.StableHomeomorphism.Kirby
public import Novikov.StableHomeomorphism.Germ.HalfSpace

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff

namespace Novikov

open DiffStructure Windowblind

section Isotopic

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def IsotopicToRefl (g : X ≃ₜ X) : Prop :=
  ∃ H : Isotopy X X, H.slice 0 = Homeomorph.refl X ∧ H.slice 1 = g

def isotopyOfSlices (f : unitInterval → X → Y) (g : unitInterval → Y → X) (fg : ∀ t y, f t (g t y) = y)
    (gf : ∀ t x, g t (f t x) = x) (hf : Continuous fun z : unitInterval × X => f z.1 z.2)
    (hg : Continuous fun z : unitInterval × Y => g z.1 z.2) : Isotopy X Y :=
  ⟨⟨⟨fun z => (z.1, f z.1 z.2), fun z => (z.1, g z.1 z.2),
    fun z => Prod.ext rfl (gf z.1 z.2), fun z => Prod.ext rfl (fg z.1 z.2)⟩,
    continuous_fst.prodMk hf, continuous_fst.prodMk hg⟩, fun _ => rfl⟩

theorem Isotopy.continuous_slice (H : Isotopy X Y) :
    Continuous fun z : unitInterval × X => H.slice z.1 z.2 :=
  continuous_snd.comp H.toHomeomorph.continuous

theorem Isotopy.continuous_slice_symm (H : Isotopy X Y) :
    Continuous fun z : unitInterval × Y => (H.slice z.1).symm z.2 :=
  continuous_snd.comp H.toHomeomorph.symm.continuous

theorem isotopicToRefl_of_slices (g : X ≃ₜ X) (f f' : unitInterval → X → X)
    (fg : ∀ t y, f t (f' t y) = y) (gf : ∀ t x, f' t (f t x) = x)
    (hf : Continuous fun z : unitInterval × X => f z.1 z.2)
    (hf' : Continuous fun z : unitInterval × X => f' z.1 z.2) (h0 : ∀ x, f 0 x = x)
    (h1 : ∀ x, f 1 x = g x) : IsotopicToRefl g :=
  ⟨isotopyOfSlices f f' fg gf hf hf', Homeomorph.ext h0, Homeomorph.ext h1⟩

theorem IsotopicToRefl.mul {g h : X ≃ₜ X} (hg : IsotopicToRefl g) (hh : IsotopicToRefl h) :
    IsotopicToRefl (g * h) := by
  obtain ⟨G, G0, G1⟩ := hg
  obtain ⟨H, H0, H1⟩ := hh
  refine isotopicToRefl_of_slices _ (fun t x => G.slice t (H.slice t x))
    (fun t x => (H.slice t).symm ((G.slice t).symm x)) (fun t y => by simp)
    (fun t x => by simp)
    (G.continuous_slice.comp (continuous_fst.prodMk H.continuous_slice))
    (H.continuous_slice_symm.comp (continuous_fst.prodMk G.continuous_slice_symm))
    (fun x => ?_) fun x => ?_
  · rw [G0, H0]
    rfl
  · rw [G1, H1]
    rfl

theorem IsotopicToRefl.inv {g : X ≃ₜ X} (hg : IsotopicToRefl g) : IsotopicToRefl g⁻¹ := by
  obtain ⟨G, G0, G1⟩ := hg
  refine isotopicToRefl_of_slices _ (fun t x => (G.slice t).symm x) (fun t x => G.slice t x)
    (fun t y => by simp) (fun t x => by simp) G.continuous_slice_symm G.continuous_slice
    (fun x => ?_) fun x => ?_
  · rw [G0]
    rfl
  · rw [G1]
    rfl

theorem isotopicToRefl_one : IsotopicToRefl (1 : X ≃ₜ X) :=
  isotopicToRefl_of_slices _ (fun _ x => x) (fun _ x => x) (fun _ _ => rfl) (fun _ _ => rfl)
    continuous_snd continuous_snd (fun _ => rfl) fun _ => rfl

def isotopicSubgroup (X : Type*) [TopologicalSpace X] : Subgroup (X ≃ₜ X) where
  carrier := {g | IsotopicToRefl g}
  mul_mem' := IsotopicToRefl.mul
  one_mem' := isotopicToRefl_one
  inv_mem' := IsotopicToRefl.inv

end Isotopic

section Alexander

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem isotopicToRefl_of_eqOn_ball {g : E ≃ₜ E} {ε : ℝ} (hε : 0 < ε) (h : EqOn g id (ball 0 ε)) :
    IsotopicToRefl g := by
  have key : ∀ k : E ≃ₜ E, EqOn k id (ball 0 ε) →
      Continuous fun z : unitInterval × E => if (z.1 : ℝ) = 0 then z.2
        else (z.1 : ℝ)⁻¹ • k ((z.1 : ℝ) • z.2) := by
    intro k hk
    refine continuous_iff_continuousAt.2 fun z => ?_
    have tc : Continuous fun z : unitInterval × E => (z.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    by_cases hz : (z.1 : ℝ) = 0
    · have near : ∀ᶠ w : unitInterval × E in 𝓝 z, (w.1 : ℝ) • w.2 ∈ ball (0 : E) ε := by
        have c : Continuous fun w : unitInterval × E => (w.1 : ℝ) • w.2 := tc.smul continuous_snd
        refine c.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds ?_)
        rw [hz, zero_smul]
        exact mem_ball_self hε
      refine continuous_snd.continuousAt.congr (near.mono fun w hw => ?_)
      dsimp only
      split_ifs with h0
      · rfl
      · rw [hk hw, id_eq, inv_smul_smul₀ h0]
    · have ne : ∀ᶠ w : unitInterval × E in 𝓝 z, (w.1 : ℝ) ≠ 0 := tc.continuousAt.eventually_ne hz
      have c : ContinuousAt (fun w : unitInterval × E =>
          (w.1 : ℝ)⁻¹ • k ((w.1 : ℝ) • w.2)) z :=
        (tc.continuousAt.inv₀ hz).smul (k.continuous.comp (tc.smul continuous_snd)).continuousAt
      exact c.congr (ne.mono fun w hw => (ite_eq_right hw).symm)
  have h' : EqOn g.symm id (ball 0 ε) := fun x hx => by
    apply g.injective
    rw [g.apply_symm_apply, id_eq, h hx, id_eq]
  refine isotopicToRefl_of_slices g
    (fun t x => if (t : ℝ) = 0 then x else (t : ℝ)⁻¹ • g ((t : ℝ) • x))
    (fun t x => if (t : ℝ) = 0 then x else (t : ℝ)⁻¹ • g.symm ((t : ℝ) • x))
    (fun t y => ?_) (fun t x => ?_) (key g h) (key g.symm h') (fun x => ?_) fun x => ?_
  · split_ifs with h0
    · rfl
    · rw [smul_inv_smul₀ h0, g.apply_symm_apply, inv_smul_smul₀ h0]
  · split_ifs with h0
    · rfl
    · rw [smul_inv_smul₀ h0, g.symm_apply_apply, inv_smul_smul₀ h0]
  · exact ite_eq_left Set.Icc.coe_zero
  · rw [ite_eq_right (show ((1 : unitInterval) : ℝ) ≠ 0 by norm_num), Set.Icc.coe_one, inv_one,
      one_smul, one_smul]

theorem isotopicToRefl_of_isStableHomeomorph {g : E ≃ₜ E} (hg : IsStableHomeomorph g) :
    IsotopicToRefl g := by
  refine (Subgroup.closure_le (isotopicSubgroup E)).2 ?_ hg
  rintro k ⟨U, hU, ⟨p, hp⟩, hk⟩
  obtain ⟨ε, hε, sub⟩ := Metric.isOpen_iff.1 hU p hp
  set T : E ≃ₜ E := Homeomorph.addRight p with hT
  have h : IsotopicToRefl ((T.trans k).trans T.symm) := by
    refine isotopicToRefl_of_eqOn_ball hε fun x hx => ?_
    have m : x + p ∈ U := by
      refine sub ?_
      rwa [mem_ball, dist_eq_norm, add_sub_cancel_right, ← mem_ball_zero_iff]
    change T.symm (k (x + p)) = x
    rw [hk m]
    exact T.symm_apply_apply x
  obtain ⟨H, H0, H1⟩ := h
  refine isotopicToRefl_of_slices k (fun t x => T (H.slice t (T.symm x)))
    (fun t x => T ((H.slice t).symm (T.symm x))) (fun t y => by simp) (fun t x => by simp)
    (T.continuous.comp (H.continuous_slice.comp
      (continuous_fst.prodMk (T.symm.continuous.comp continuous_snd))))
    (T.continuous.comp (H.continuous_slice_symm.comp
      (continuous_fst.prodMk (T.symm.continuous.comp continuous_snd))))
    (fun x => ?_) fun x => ?_
  · rw [H0]
    exact T.apply_symm_apply x
  · rw [H1]
    change T (T.symm (k (T (T.symm x)))) = k x
    rw [T.apply_symm_apply, T.apply_symm_apply]

end Alexander

section Shrink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def shrinkFactor (r c : ℝ) (x : E) : ℝ := (1 + c * ‖x‖ / r)⁻¹

omit [NormedSpace ℝ E] in
theorem shrinkFactor_pos {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (x : E) : 0 < shrinkFactor r c x :=
  inv_pos.2 (add_pos_of_pos_of_nonneg one_pos (div_nonneg (mul_nonneg hc (norm_nonneg _)) hr.le))

theorem norm_shrink {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (x : E) :
    ‖shrinkFactor r c x • x‖ = shrinkFactor r c x * ‖x‖ := by
  rw [norm_smul, Real.norm_of_nonneg (shrinkFactor_pos hr hc x).le]

theorem mul_norm_shrink_lt {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (x : E) :
    c * ‖shrinkFactor r c x • x‖ < r := by
  have d : 0 < 1 + c * ‖x‖ / r :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg (mul_nonneg hc (norm_nonneg _)) hr.le)
  rw [norm_shrink hr hc, shrinkFactor, inv_mul_eq_div, mul_div_assoc', div_lt_iff₀ d, mul_add,
    mul_one, mul_div_cancel₀ _ hr.ne']
  linarith

theorem isOpenEmbedding_shrink {r : ℝ} (hr : 0 < r) {c : unitInterval → ℝ} (cc : Continuous c)
    (c0 : ∀ t, 0 ≤ c t) :
    IsOpenEmbedding fun z : E × unitInterval => (shrinkFactor r (c z.2) z.1 • z.1, z.2) := by
  let R : Set (E × unitInterval) := {z | c z.2 * ‖z.1‖ < r}
  have Ro : IsOpen R := isOpen_lt ((cc.comp continuous_snd).mul continuous_fst.norm)
    continuous_const
  have den : ∀ z : E × unitInterval, (0 : ℝ) < 1 + c z.2 * ‖z.1‖ / r := fun z =>
    add_pos_of_pos_of_nonneg one_pos (div_nonneg (mul_nonneg (c0 _) (norm_nonneg _)) hr.le)
  have den' : ∀ z : R, (0 : ℝ) < 1 - c z.1.2 * ‖z.1.1‖ / r := fun z => by
    have h : c z.1.2 * ‖z.1.1‖ < r := z.2
    rw [sub_pos, div_lt_one hr]
    exact h
  let h : E × unitInterval ≃ₜ R :=
    { toFun := fun z => ⟨(shrinkFactor r (c z.2) z.1 • z.1, z.2), mul_norm_shrink_lt hr (c0 _) _⟩
      invFun := fun z => ((1 - c z.1.2 * ‖z.1.1‖ / r)⁻¹ • z.1.1, z.1.2)
      left_inv := fun z => by
        refine Prod.ext ?_ rfl
        change (1 - c z.2 * ‖shrinkFactor r (c z.2) z.1 • z.1‖ / r)⁻¹ •
          shrinkFactor r (c z.2) z.1 • z.1 = z.1
        have e : 1 - c z.2 * ‖shrinkFactor r (c z.2) z.1 • z.1‖ / r
            = shrinkFactor r (c z.2) z.1 := by
          have h := mul_inv_cancel₀ (den z).ne'
          rw [norm_shrink hr (c0 _), shrinkFactor]
          linear_combination (-1 : ℝ) * h
        rw [e, inv_smul_smul₀ (shrinkFactor_pos hr (c0 _) _).ne']
      right_inv := fun z => by
        refine Subtype.ext (Prod.ext ?_ rfl)
        change shrinkFactor r (c z.1.2) ((1 - c z.1.2 * ‖z.1.1‖ / r)⁻¹ • z.1.1) •
          (1 - c z.1.2 * ‖z.1.1‖ / r)⁻¹ • z.1.1 = z.1.1
        have d := den' z
        have e : shrinkFactor r (c z.1.2) ((1 - c z.1.2 * ‖z.1.1‖ / r)⁻¹ • z.1.1)
            = 1 - c z.1.2 * ‖z.1.1‖ / r := by
          have h := mul_inv_cancel₀ d.ne'
          rw [shrinkFactor, norm_smul, Real.norm_of_nonneg (inv_pos.2 d).le]
          refine inv_eq_of_mul_eq_one_left ?_
          linear_combination (c z.1.2 * ‖z.1.1‖ / r) * h
        rw [e, smul_inv_smul₀ d.ne']
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.prodMk ?_ continuous_snd) _
        refine Continuous.smul ?_ continuous_fst
        exact (continuous_const.add (((cc.comp continuous_snd).mul continuous_fst.norm).div_const
          r)).inv₀ fun z => (den z).ne'
      continuous_invFun := by
        have v : Continuous fun z : R => z.1 := continuous_subtype_val
        refine Continuous.prodMk (Continuous.smul ?_ (continuous_fst.comp v))
          (continuous_snd.comp v)
        refine (continuous_const.sub ((((cc.comp (continuous_snd.comp v)).mul
          (continuous_fst.comp v).norm)).div_const r)).inv₀ fun z => (den' z).ne' }
  exact Ro.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding

end Shrink

section Core

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {k : ℕ} {L : E ≃L[ℝ] (Fin (k + 1) → ℝ)}
  {φ : H ≃ₜ ManifoldHalfSpace (k + 1)} (hφ : ∀ h, manifoldModel (k + 1) (φ h) = L (I h))
  {Y : Type*} [TopologicalSpace Y]

include hφ in
theorem exists_concordance_of_germ (Φ S : DiffStructure I Y) (g ρ : Y ≃ₜ Y)
    (hρ : S.comap ρ ρ.isOpenEmbedding = S) (iso : IsotopicToRefl (ρ.symm.trans g)) (W : Opens Y)
    (hW : Φ.restrict W = (S.comap g g.isOpenEmbedding).restrict W)
    (F : Y × unitInterval → Y × unitInterval) (hF : IsOpenEmbedding F) (e : Y → Y)
    (he : IsOpenEmbedding e) (F0 : ∀ y (t : unitInterval), (t : ℝ) < 1 / 4 → F (y, t) = (y, t))
    (F1 : ∀ y (t : unitInterval), 3 / 4 < (t : ℝ) → F (y, t) = (e y, t))
    (F2 : ∀ z, (F z).2 = z.2) (eW : ∀ y, e y ∈ W) :
    ∃ Γ : Φ.Concordance S, Γ.IsConditioned := by
  have symm_lt : ∀ t : unitInterval, (t : ℝ) < 1 / 4 → 3 / 4 < (unitInterval.symm t : ℝ) := by
    intro t ht
    rw [unitInterval.coe_symm_eq]
    linarith
  have symm_gt : ∀ t : unitInterval, 3 / 4 < (t : ℝ) → (unitInterval.symm t : ℝ) < 1 / 4 := by
    intro t ht
    rw [unitInterval.coe_symm_eq]
    linarith
  obtain ⟨Γa, ca, -⟩ := exists_concordance_of_embedding hφ Φ F hF IsOpenEmbedding.id he F0 F1 F2
  set s : Y × unitInterval → Y × unitInterval := Prod.map id unitInterval.symm with hs
  have so : IsOpenEmbedding s := IsOpenEmbedding.id.prodMap isOpenEmbedding_symm_interval
  set G : Y × unitInterval → Y × unitInterval := Prod.map g id ∘ s ∘ F ∘ s with hG
  have Go : IsOpenEmbedding G :=
    (g.isOpenEmbedding.prodMap IsOpenEmbedding.id).comp (so.comp (hF.comp so))
  have Gv : ∀ y t, G (y, t) = (g (F (y, unitInterval.symm t)).1, t) := by
    intro y t
    refine Prod.ext rfl ?_
    change unitInterval.symm (F (y, unitInterval.symm t)).2 = t
    rw [F2, unitInterval.symm_symm]
  obtain ⟨Γb, cb, -⟩ := exists_concordance_of_embedding hφ S G Go (g.isOpenEmbedding.comp he)
    g.isOpenEmbedding (fun y t ht => by rw [Gv, F1 y _ (symm_lt t ht)]; rfl)
    (fun y t ht => by rw [Gv, F0 y _ (symm_gt t ht)]) fun z => by
      obtain ⟨y, t⟩ := z
      rw [Gv]
  obtain ⟨K, K0, K1⟩ := iso
  let P : Y × unitInterval ≃ₜ Y × unitInterval :=
    { toFun := fun z => (K.slice (thirds (unitInterval.symm z.2)) (ρ z.1), z.2)
      invFun := fun z => (ρ.symm ((K.slice (thirds (unitInterval.symm z.2))).symm z.1), z.2)
      left_inv := fun z => by simp
      right_inv := fun z => by simp
      continuous_toFun := by
        refine Continuous.prodMk ?_ continuous_snd
        exact K.continuous_slice.comp ((continuous_thirds.comp
          (unitInterval.continuous_symm.comp continuous_snd)).prodMk
          (ρ.continuous.comp continuous_fst))
      continuous_invFun := by
        refine Continuous.prodMk (ρ.symm.continuous.comp ?_) continuous_snd
        exact K.continuous_slice_symm.comp ((continuous_thirds.comp
          (unitInterval.continuous_symm.comp continuous_snd)).prodMk continuous_fst) }
  obtain ⟨Γc, cc, -⟩ := exists_concordance_of_embedding hφ S P P.isOpenEmbedding
    g.isOpenEmbedding ρ.isOpenEmbedding
    (fun y t ht => by
      refine Prod.ext ?_ rfl
      change K.slice (thirds (unitInterval.symm t)) (ρ y) = g y
      rw [thirds_of_ge (by linarith [symm_lt t ht]), K1]
      change g (ρ.symm (ρ y)) = g y
      rw [ρ.symm_apply_apply])
    (fun y t ht => by
      refine Prod.ext ?_ rfl
      change K.slice (thirds (unitInterval.symm t)) (ρ y) = ρ y
      rw [thirds_of_le (by linarith [symm_gt t ht]), K0]
      rfl) fun _ => rfl
  have ab : Φ.comap e he = S.comap (g ∘ e) (g.isOpenEmbedding.comp he) := by
    rw [comap_eq_of_eq_restrict hW he eW, comap_comp]
  have cast : ∀ σ σ' τ τ' : DiffStructure I Y, σ = σ' → τ = τ' →
      (∃ Γ : σ.Concordance τ, Γ.IsConditioned) → ∃ Γ : σ'.Concordance τ', Γ.IsConditioned := by
    rintro σ _ τ _ rfl rfl h
    exact h
  obtain ⟨Γ1, c1⟩ := cast _ _ _ _ (comap_id Φ) ab ⟨Γa, ca⟩
  obtain ⟨Γ3, c3⟩ := cast _ _ _ _ (rfl : S.comap g g.isOpenEmbedding = _) hρ ⟨Γc, cc⟩
  obtain ⟨Γ2, c2, -⟩ := Γ1.exists_trans hφ Γb c1 cb
  obtain ⟨Γ, c, -⟩ := Γ2.exists_trans hφ Γ3 c2 c3
  exact ⟨Γ, c⟩

end Core

section Models

variable (m : ℕ)

abbrev lineModel : ModelWithCorners ℝ ((Fin m → ℝ) × ℝ) (ModelProd (ManifoldHalfSpace m) ℝ) :=
  (manifoldModel m).prod 𝓘(ℝ, ℝ)

def halfStructure : DiffStructure (manifoldModel m) (ManifoldHalfSpace m) :=
  ofChartedSpace _ _

def openHalf (x : Fin (m + 1) → ℝ) : ManifoldHalfSpace (m + 1) :=
  ⟨Function.update x 0 (Real.exp (x 0)), fun i hi => by
    obtain rfl : i = 0 := Fin.ext hi
    rw [Function.update_self]
    exact (Real.exp_pos _).le⟩

theorem openHalf_zero (x : Fin (m + 1) → ℝ) : (openHalf m x).1 0 = Real.exp (x 0) := by
  change Function.update x 0 (Real.exp (x 0)) 0 = _
  rw [Function.update_self]

theorem isOpenEmbedding_openHalf : IsOpenEmbedding (openHalf m) := by
  let R : Set (ManifoldHalfSpace (m + 1)) := {y | 0 < y.1 0}
  have Ro : IsOpen R := isOpen_lt continuous_const
    ((continuous_apply 0).comp continuous_subtype_val)
  have pos : ∀ x, openHalf m x ∈ R := fun x => by
    change 0 < (openHalf m x).1 0
    rw [openHalf_zero]
    exact Real.exp_pos _
  let h : (Fin (m + 1) → ℝ) ≃ₜ R :=
    { toFun := fun x => ⟨openHalf m x, pos x⟩
      invFun := fun y => Function.update y.1.1 0 (Real.log (y.1.1 0))
      left_inv := fun x => by
        change Function.update (openHalf m x).1 0 (Real.log ((openHalf m x).1 0)) = x
        rw [openHalf_zero, Real.log_exp]
        change Function.update (Function.update x 0 (Real.exp (x 0))) 0 (x 0) = x
        rw [Function.update_idem, Function.update_eq_self]
      right_inv := fun y => by
        refine Subtype.ext (Subtype.ext ?_)
        change Function.update (Function.update y.1.1 0 (Real.log (y.1.1 0))) 0
          (Real.exp (Function.update y.1.1 0 (Real.log (y.1.1 0)) 0)) = y.1.1
        rw [Function.update_self, Real.exp_log y.2, Function.update_idem, Function.update_eq_self]
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact continuous_id.update 0 (Real.continuous_exp.comp (continuous_apply 0))
      continuous_invFun := by
        have v : Continuous fun y : R => y.1.1 :=
          continuous_subtype_val.comp continuous_subtype_val
        exact v.update 0 (((continuous_apply 0).comp v).log fun y => ne_of_gt y.2) }
  exact Ro.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding

theorem range_openHalf : range (openHalf m) = {y | 0 < y.1 0} := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, rfl⟩
    change 0 < (openHalf m x).1 0
    rw [openHalf_zero]
    exact Real.exp_pos _
  refine ⟨Function.update y.1 0 (Real.log (y.1 0)), Subtype.ext ?_⟩
  change Function.update (Function.update y.1 0 (Real.log (y.1 0))) 0
    (Real.exp (Function.update y.1 0 (Real.log (y.1 0)) 0)) = y.1
  rw [Function.update_self, Real.exp_log hy, Function.update_idem, Function.update_eq_self]

def splitHalf (n : ℕ) : ManifoldHalfSpace (n + 2) ≃ₜ ModelProd (ManifoldHalfSpace (n + 1)) ℝ where
  toFun y := (⟨Fin.removeNth (α := fun _ => ℝ) 1 y.1, fun i hi => by
    obtain rfl : i = 0 := Fin.ext hi
    exact y.2 0 rfl⟩, y.1 1)
  invFun p := ⟨Fin.insertNth (α := fun _ => ℝ) 1 p.2 p.1.1, fun i hi => by
    obtain rfl : i = 0 := Fin.ext hi
    have e : Fin.insertNth (α := fun _ => ℝ) 1 p.2 p.1.1 0 = p.1.1 0 := by
      have h := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 1 p.2 p.1.1 0
      rwa [Fin.one_succAbove_zero] at h
    rw [e]
    exact p.1.2 0 rfl⟩
  left_inv y := Subtype.ext (Fin.insertNth_self_removeNth 1 y.1)
  right_inv p := Prod.ext (Subtype.ext (Fin.removeNth_insertNth (α := fun _ => ℝ) 1 p.2 p.1.1))
    (Fin.insertNth_apply_same (α := fun _ => ℝ) 1 p.2 p.1.1)
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.subtype_mk (continuous_pi fun i => ?_) _)
      ((continuous_apply 1).comp continuous_subtype_val)
    exact (continuous_apply _).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact Continuous.finInsertNth (A := fun _ => ℝ) 1 continuous_snd
      (continuous_subtype_val.comp continuous_fst)

theorem splitHalf_zero (n : ℕ) (y : ManifoldHalfSpace (n + 2)) : (splitHalf n y).1.1 0 = y.1 0 := by
  change Fin.removeNth (α := fun _ => ℝ) 1 y.1 0 = y.1 0
  rw [Fin.removeNth_apply, Fin.one_succAbove_zero]

def productHalf (n : ℕ) : DiffStructure (lineModel (n + 1)) (ManifoldHalfSpace (n + 2)) :=
  ((halfStructure (n + 1)).prod lineStructure).comap (splitHalf n) (splitHalf n).isOpenEmbedding

theorem productHalf_boundary (n : ℕ) : (productHalf n).boundary = {y | y.1 0 = 0} := by
  have b : ((halfStructure (n + 1)).prod lineStructure).boundary
      = {p : ModelProd (ManifoldHalfSpace (n + 1)) ℝ | p.1.1 0 = 0} := by
    have e : ((halfStructure (n + 1)).prod lineStructure).boundary
        = (lineModel (n + 1)).boundary (ManifoldHalfSpace (n + 1) × ℝ) :=
      DiffStructure.boundary_eq _
    rw [e, ModelWithCorners.boundary_of_boundaryless_right]
    ext p
    have h : p.1 ∈ (manifoldModel (n + 1)).boundary (ManifoldHalfSpace (n + 1))
        ↔ p.1.1 0 = 0 := by
      rw [mem_boundary_iff_of_chart (e := OpenPartialHomeomorph.refl _) (mem_univ _),
        SmoothCobordism.MorseExistence.range_manifoldModel]
      have f := (isOpenMap_eval (X := fun _ : Fin (n + 1) => ℝ) 0).preimage_frontier_eq_frontier_preimage
        (continuous_apply (A := fun _ : Fin (n + 1) => ℝ) 0) (Ici (0 : ℝ))
      rw [frontier_Ici] at f
      exact (Set.ext_iff.1 f p.1.1).symm
    change p.1 ∈ (manifoldModel (n + 1)).boundary (ManifoldHalfSpace (n + 1)) ∧ p.2 ∈ univ ↔ _
    rw [h]
    exact and_iff_left (mem_univ _)
  ext y
  rw [productHalf, boundary_comap, b]
  change (splitHalf n y).1.1 0 = 0 ↔ y.1 0 = 0
  rw [splitHalf_zero]

theorem refl_mem_atlas_ofChartedSpace {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) :
    OpenPartialHomeomorph.refl H ∈ (ofChartedSpace I H).atlas :=
  IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) (M := H) (I.symm 0)

theorem chart_restrict_eq {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    (σ : DiffStructure I M) {e : OpenPartialHomeomorph M H} (he : e ∈ σ.atlas)
    (h : IsOpenEmbedding fun x : (⟨e.source, e.open_source⟩ : Opens M) => e x.1) :
    σ.restrict ⟨e.source, e.open_source⟩ = (ofChartedSpace I H).comap (fun x => e x.1) h := by
  set W : Opens M := ⟨e.source, e.open_source⟩ with hW
  have v : IsOpenEmbedding (Subtype.val : W → M) := W.isOpen.isOpenEmbedding_subtypeVal
  cases isEmpty_or_nonempty W with
  | inl x => exact Subsingleton.elim _ _
  | inr ne =>
    have : Nonempty M := ne.map Subtype.val
    set c := (v.toOpenPartialHomeomorph (Subtype.val : W → M)).trans e with hc
    have m1 : c ∈ (σ.restrict W).atlas := σ.mem_atlas_comap v he
    have m2 : c ∈ ((ofChartedSpace I H).comap (fun x : W => e x.1) h).atlas := by
      have m := (ofChartedSpace I H).mem_atlas_comap h (refl_mem_atlas_ofChartedSpace I)
      refine mem_atlas_of_eqOnSource _ m ⟨?_, fun x _ => rfl⟩
      ext x
      have hx : x.1 ∈ e.source := x.2
      simp [hc, hx]
    refine eq_of_cover {c} (singleton_subset_iff.2 m1) (singleton_subset_iff.2 m2) fun x =>
      ⟨c, mem_singleton _, ?_⟩
    have hx : x.1 ∈ e.source := x.2
    simp [hc, hx]

theorem productHalf_chart (n : ℕ) {Y : Type*} [TopologicalSpace Y]
    (σ : DiffStructure (lineModel (n + 1)) Y) (y₀ : Y) :
    ∃ (W : Opens Y) (ψ : W → ManifoldHalfSpace (n + 2)) (hψ : IsOpenEmbedding ψ), y₀ ∈ W ∧
      σ.restrict W = (productHalf n).comap ψ hψ := by
  obtain ⟨e, he, hx⟩ := σ.cover y₀
  set W : Opens Y := ⟨e.source, e.open_source⟩ with hW
  have v : IsOpenEmbedding (Subtype.val : W → Y) := W.isOpen.isOpenEmbedding_subtypeVal
  have h : IsOpenEmbedding fun x : W => e x.1 := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (e.continuousOn.comp_continuous continuous_subtype_val fun x => x.2)
      (fun a b hab => Subtype.ext (e.injOn a.2 b.2 hab)) fun O hO => ?_
    have o := e.isOpen_image_of_subset_source (v.isOpenMap O hO)
      (image_subset_iff.2 fun x _ => x.2)
    rwa [image_image] at o
  have ψo : IsOpenEmbedding ((splitHalf n).symm ∘ fun x : W => e x.1) :=
    (splitHalf n).symm.isOpenEmbedding.comp h
  refine ⟨W, _, ψo, hx, ?_⟩
  have std : ofChartedSpace (lineModel (n + 1)) (ModelProd (ManifoldHalfSpace (n + 1)) ℝ)
      = (halfStructure (n + 1)).prod lineStructure := by
    have m := prod_mem_atlas (halfStructure (n + 1)) lineStructure
      (refl_mem_atlas_ofChartedSpace (manifoldModel (n + 1)))
      (refl_mem_atlas_ofChartedSpace 𝓘(ℝ, ℝ))
    rw [OpenPartialHomeomorph.refl_prod_refl] at m
    refine eq_of_cover {OpenPartialHomeomorph.refl _} ?_ ?_ fun x =>
      ⟨_, mem_singleton _, mem_univ _⟩
    · rintro _ rfl
      exact refl_mem_atlas_ofChartedSpace (lineModel (n + 1))
    · rintro _ rfl
      exact m
  rw [chart_restrict_eq σ he h, std, productHalf, comap_comp]
  congr 1
  funext x
  exact ((splitHalf n).apply_symm_apply _).symm

end Models

end Novikov
