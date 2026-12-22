module

public import Novikov.StableHomeomorphism.Cap.Ends
public import Novikov.StableHomeomorphism.Cap.Charts
public import Novikov.StableHomeomorphism.Pullback
public import Novikov.StableHomeomorphism.PuncturedTorus
public import Novikov.StableHomeomorphism.End.Collar
public import Mathlib.Analysis.Normed.Group.AddCircle

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric Real
open scoped Manifold ContDiff

namespace Novikov.Cap

open SmoothCobordism (closedModel IsSmoothOpenEmbedding)
open HomotopySphere

variable {m : ℕ}

theorem isLocalDiffeomorph_of_charts {n : ℕ} {P : Type*} [TopologicalSpace P]
    [ChartedSpace (Fin n → ℝ) P] [IsManifold (closedModel n) ∞ P] {f : P → Fin n → ℝ}
    (h : ∀ x, ∃ c ∈ IsManifold.maximalAtlas (closedModel n) ∞ P, x ∈ c.source ∧
      EqOn f c c.source) :
    IsLocalDiffeomorph (closedModel n) 𝓘(ℝ, Fin n → ℝ) ∞ f := by
  intro x
  obtain ⟨c, hc, hx, he⟩ := h x
  let Φ : PartialDiffeomorph (closedModel n) 𝓘(ℝ, Fin n → ℝ) P (Fin n → ℝ) ∞ :=
    { toFun := f
      invFun := c.symm
      source := c.source
      target := c.target
      map_source' := fun y hy => he hy ▸ c.map_source hy
      map_target' := fun _ hy => c.map_target hy
      left_inv' := fun y hy => by
        rw [he hy]
        exact c.left_inv hy
      right_inv' := fun y hy => by
        rw [he (c.map_target hy)]
        exact c.right_inv hy
      open_source := c.open_source
      open_target := c.open_target
      contMDiffOn_toFun := (contMDiffOn_of_mem_maximalAtlas hc).congr he
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas hc }
  exact Φ.isLocalDiffeomorphAt _ _ _ hx

theorem isSmoothOpenEmbedding_of_comp {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ} {A P : Type*} [TopologicalSpace A]
    [ChartedSpace H A] [TopologicalSpace P] [ChartedSpace (Fin n → ℝ) P]
    [IsManifold (closedModel n) ∞ P] [Nonempty A] {f : P → Fin n → ℝ}
    (hf : IsLocalDiffeomorph (closedModel n) 𝓘(ℝ, Fin n → ℝ) ∞ f) {h : A → P}
    (hh : IsOpenEmbedding h) {k : A → Fin n → ℝ}
    (hk : IsLocalDiffeomorph I 𝓘(ℝ, Fin n → ℝ) ∞ k) (e : ∀ a, f (h a) = k a) :
    IsSmoothOpenEmbedding I (closedModel n) h := by
  have hs : ContMDiff I (closedModel n) ∞ h := by
    intro a
    obtain ⟨Φ, hΦ, hfΦ⟩ := exists_partialDiffeomorph_of_isLocalDiffeomorphAt (hf (h a))
    have h1 : ContMDiffAt I 𝓘(ℝ, Fin n → ℝ) ∞ k a := hk.contMDiff a
    have hmem : k a ∈ Φ.target := by
      rw [← e, hfΦ hΦ]
      exact Φ.toOpenPartialHomeomorph.map_source hΦ
    have h2 := (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hmem)).comp a h1
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hh.continuous.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds hΦ)]
      with b hb
    change h b = Φ.invFun (k b)
    rw [← e, hfΦ hb]
    exact (Φ.toOpenPartialHomeomorph.left_inv hb).symm
  set g : P → A := invFun h with hg
  refine HomotopySphere.isSmoothOpenEmbedding_of_inverse hh hs g
    (leftInverse_invFun hh.injective) fun a => ?_
  obtain ⟨Ψ, hΨ, hkΨ⟩ := exists_partialDiffeomorph_of_isLocalDiffeomorphAt (hk a)
  have hmem : f (h a) ∈ Ψ.target := by
    rw [e, hkΨ hΨ]
    exact Ψ.toOpenPartialHomeomorph.map_source hΨ
  have h1 := (Ψ.contMDiffOn_invFun.contMDiffAt (Ψ.open_target.mem_nhds hmem)).comp (h a)
    (hf.contMDiff (h a))
  refine h1.congr_of_eventuallyEq ?_
  have hsrc : h '' Ψ.source ∈ 𝓝 (h a) :=
    hh.isOpenMap.image_mem_nhds (Ψ.open_source.mem_nhds hΨ)
  filter_upwards [hsrc] with p hp
  obtain ⟨b, hb, rfl⟩ := hp
  change g (h b) = Ψ.invFun (f (h b))
  rw [e, hkΨ hb, hg, leftInverse_invFun hh.injective b]
  exact (Ψ.toOpenPartialHomeomorph.left_inv hb).symm

def liftCube {n : ℕ} (u : UnitAddTorus (Fin n)) : Fin n → ℝ :=
  fun i => (AddCircle.equivIco (1 : ℝ) 0 (u i) : ℝ)

theorem torusProjection_liftCube {n : ℕ} (u : UnitAddTorus (Fin n)) :
    torusProjection n (liftCube u) = u :=
  funext fun i => (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply (u i)

theorem liftCube_torusProjection {n : ℕ} {x : Fin n → ℝ} (h : ∀ i, x i ∈ Ico (0 : ℝ) 1) :
    liftCube (torusProjection n x) = x := by
  funext i
  have h' : x i ∈ Ico (0 : ℝ) (0 + 1) := by
    rw [zero_add]
    exact h i
  exact congrArg Subtype.val ((AddCircle.equivIco (1 : ℝ) 0).apply_symm_apply ⟨x i, h'⟩)

theorem liftCube_mem {n : ℕ} (u : UnitAddTorus (Fin n)) (i : Fin n) :
    liftCube u i ∈ Ico (0 : ℝ) 1 := by
  have h := (AddCircle.equivIco (1 : ℝ) 0 (u i)).2
  exact ⟨h.1, h.2.trans_eq (zero_add 1)⟩

theorem torusProjection_eq_iff {n : ℕ} {x y : Fin n → ℝ} :
    torusProjection n x = torusProjection n y ↔ ∃ k : Fin n → ℤ, y = x + fun i => (k i : ℝ) := by
  have key : ∀ a b : ℝ, (a : UnitAddCircle) = (b : UnitAddCircle) ↔ ∃ k : ℤ, b = a + k := by
    intro a b
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [zsmul_eq_mul, mul_one] at hk
      rw [hk]
      ring
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [zsmul_eq_mul, mul_one, hk]
      ring
  constructor
  · intro h
    choose k hk using fun i => (key (x i) (y i)).1 (congrFun h i)
    exact ⟨k, funext hk⟩
  · rintro ⟨k, rfl⟩
    exact funext fun i => (key _ _).2 ⟨k i, rfl⟩

theorem exists_holes (hm : 5 ≤ m) (η : ℝ) (hη : 0 < η)
    (F : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)) (hF : IsLatticePeriodic F)
    (hloc : ∀ x, NearInteger η x → ∃ e : OpenPartialHomeomorph (Fin (m + 1) → ℝ)
      (Fin (m + 1) → ℝ), x ∈ e.source ∧ ⇑e = F)
    (lam : ℕ) (hlam : lam ≠ 0) :
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : ChartedSpace (Fin (m + 1) → ℝ) P)
      (_ : IsManifold (closedModel (m + 1)) ∞ P) (_ : T2Space P)
      (ι : P → UnitAddTorus (Fin (m + 1))) (_ : IsOpenEmbedding ι)
      (f : P → Fin (m + 1) → ℝ)
      (_ : IsLocalDiffeomorph (closedModel (m + 1)) 𝓘(ℝ, Fin (m + 1) → ℝ) ∞ f)
      (S : OrientedHomotopySphere.{0} m) (E : (Fin (m + 1) → Fin lam) → End ι S),
      (∀ j j', j ≠ j' → Disjoint (E j).region (E j').region) ∧
      (∀ t ∉ range ι, ∃ j, t ∈ (E j).core) ∧
      (∀ j j' d r, (E j).jetDet f d r = (E j').jetDet f d r) ∧
      ∀ p x, torusProjection (m + 1) x = ι p →
        NearInteger η ((lam : ℝ) • x) ∧ f p = F ((lam : ℝ) • x) := by
  set η' := min η (1 / 4) / 2 with hη'
  have hη'0 : 0 < η' := by
    have := lt_min hη (by norm_num : (0 : ℝ) < 1 / 4)
    positivity
  have hη'η : η' < η := by
    have := min_le_left η (1 / 4)
    have := lt_min hη (by norm_num : (0 : ℝ) < 1 / 4)
    rw [hη']
    linarith
  have hη'4 : η' ≤ 1 / 8 := by
    have := min_le_right η (1 / 4)
    rw [hη']
    linarith
  set a := 1 / 2 - η' with ha
  set b := 1 / 2 - η' / 2 with hb
  have ha0 : 0 < a := by
    rw [ha]
    linarith
  have hab : a < b := by
    rw [ha, hb]
    linarith
  have hb2 : b < 1 / 2 := by
    rw [hb]
    linarith
  have hlam0 : (0 : ℝ) < lam := by exact_mod_cast Nat.pos_of_ne_zero hlam
  set half : Fin (m + 1) → ℝ := fun _ => 1 / 2 with hhalf
  have hbox : ∀ v : Fin (m + 1) → ℝ, ‖v‖ < 1 / 2 → ∀ i, (half + v) i ∈ Ioo (0 : ℝ) 1 := by
    intro v hv i
    have h1 : |v i| < 1 / 2 := (norm_le_pi_norm v i).trans_lt hv
    rw [abs_lt] at h1
    exact ⟨by
      change 0 < 1 / 2 + v i
      linarith, by
      change 1 / 2 + v i < 1
      linarith⟩
  have hF0 : ∀ x y, torusProjection (m + 1) x = torusProjection (m + 1) y → F x = F y := by
    intro x y h
    obtain ⟨k, rfl⟩ := torusProjection_eq_iff.1 h
    exact (hF x k).symm
  set f₀ : UnitAddTorus (Fin (m + 1)) → Fin (m + 1) → ℝ := fun u => F (liftCube u) with hf₀
  have hf₀q : ∀ x, f₀ (torusProjection (m + 1) x) = F x := fun x =>
    hF0 _ _ (torusProjection_liftCube _)
  set ρ : UnitAddTorus (Fin (m + 1)) → ℝ :=
    fun u => ‖fun i => ‖u i - ((1 / 2 : ℝ) : UnitAddCircle)‖‖ with hρ
  have hρc : Continuous ρ :=
    (continuous_pi fun i => ((continuous_apply i).sub continuous_const).norm).norm
  have hcirc : ∀ t : ℝ, t ∈ Ico (0 : ℝ) 1 →
      ‖(t : UnitAddCircle) - ((1 / 2 : ℝ) : UnitAddCircle)‖ = |t - 1 / 2| := by
    intro t ht
    rw [← AddCircle.coe_sub]
    refine (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 ?_
    rw [abs_one, abs_le]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hρl : ∀ u, ρ u = ‖liftCube u - half‖ := by
    intro u
    have e : (fun i => ‖u i - ((1 / 2 : ℝ) : UnitAddCircle)‖) =
        fun i => ‖(liftCube u - half) i‖ := by
      funext i
      have h := hcirc _ (liftCube_mem u i)
      have h2 : ((liftCube u i : ℝ) : UnitAddCircle) = u i :=
        congrFun (torusProjection_liftCube u) i
      rw [h2] at h
      rw [h]
      rfl
    change ‖fun i => ‖u i - ((1 / 2 : ℝ) : UnitAddCircle)‖‖ = ‖liftCube u - half‖
    rw [e]
    simp only [Pi.norm_def, nnnorm_norm]
  set Z : Set (UnitAddTorus (Fin (m + 1))) := {u | a < ρ u} with hZ
  have hZo : IsOpen Z := isOpen_lt continuous_const hρc
  have hnear : ∀ u ∈ Z, ∀ x, torusProjection (m + 1) x = u → NearInteger η x := by
    intro u hu x hx
    have h1 : ∃ i, a < ‖u i - ((1 / 2 : ℝ) : UnitAddCircle)‖ := by
      by_contra h
      push Not at h
      refine (not_le.2 (show a < ρ u from hu)) ?_
      refine (pi_norm_le_iff_of_nonneg ha0.le).2 fun i => ?_
      rw [norm_norm]
      exact h i
    obtain ⟨i, hi⟩ := h1
    refine ⟨i, ?_⟩
    have h2 : (x i : UnitAddCircle) = u i := congrFun hx i
    have h3 : |x i - round (x i)| = ‖u i‖ := by
      rw [← h2, AddCircle.norm_eq]
      simp
    have h4 : ‖u i‖ < η' := by
      set t := liftCube u i with ht
      have htm := liftCube_mem u i
      have h5 : ((t : ℝ) : UnitAddCircle) = u i := congrFun (torusProjection_liftCube u) i
      rw [← h5, hcirc t htm] at hi
      rw [← h5]
      rw [ha] at hi
      rcases lt_abs.1 hi with h | h
      · have e : ((t : ℝ) : UnitAddCircle) = ((t - 1 : ℝ) : UnitAddCircle) := by
          rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
        rw [e]
        refine lt_of_le_of_lt QuotientAddGroup.norm_mk_le_norm ?_
        rw [Real.norm_eq_abs, abs_lt]
        exact ⟨by linarith, by linarith [htm.2]⟩
      · refine lt_of_le_of_lt QuotientAddGroup.norm_mk_le_norm ?_
        rw [Real.norm_eq_abs, abs_lt]
        exact ⟨by linarith [htm.1], by linarith⟩
    rw [h3]
    exact (h4.trans hη'η).le
  have hsheet := isLocalHomeomorph_torusProjection (m + 1)
  set μ : UnitAddTorus (Fin (m + 1)) → UnitAddTorus (Fin (m + 1)) :=
    torusCovering (m + 1) lam with hμ
  have hμl := isLocalHomeomorph_torusCovering (m + 1) hlam
  set PO : Opens (UnitAddTorus (Fin (m + 1))) := ⟨μ ⁻¹' Z, hZo.preimage hμl.continuous⟩ with hPO
  set ι : PO → UnitAddTorus (Fin (m + 1)) := Subtype.val with hι
  have hιo : IsOpenEmbedding ι := PO.isOpen.isOpenEmbedding_subtypeVal
  set f : PO → Fin (m + 1) → ℝ := fun z => f₀ (μ z.1) with hf
  have hfl : IsLocalHomeomorph f := by
    refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun z => ?_
    set u := μ z.1 with hu
    obtain ⟨s, hs, hse⟩ := hsheet (liftCube u)
    obtain ⟨eF, heF, heFe⟩ := hloc (liftCube u)
      (hnear u z.2 _ (torusProjection_liftCube u))
    obtain ⟨c, hc, hce⟩ := (hμl.comp hιo.isLocalHomeomorph) z
    have hsu : u ∈ s.target := by
      have h := s.map_source hs
      rwa [← hse, torusProjection_liftCube] at h
    have hsl : s.symm u = liftCube u := by
      have h := s.left_inv hs
      rwa [← hse, torusProjection_liftCube] at h
    set e := (c.trans s.symm).trans eF with he
    have hcz : c z = u := (congrFun hce z).symm
    have hze : z ∈ e.source := by
      refine ⟨⟨hc, ?_⟩, ?_⟩
      · change c z ∈ s.target
        rw [hcz]
        exact hsu
      · change s.symm (c z) ∈ eF.source
        rw [hcz, hsl]
        exact heF
    refine ⟨e.source, e.open_source.mem_nhds hze, ?_⟩
    have heq : e.source.domRestrict f = e.source.domRestrict e := by
      funext y
      have h1 : y.1 ∈ (c.trans s.symm).source := y.2.1
      have h2 : c y.1 = μ y.1.1 := (congrFun hce y.1).symm
      have h3 : torusProjection (m + 1) (s.symm (c y.1)) = c y.1 := by
        have h4 := s.right_inv h1.2
        rwa [← hse] at h4
      change f₀ (μ y.1.1) = eF (s.symm (c y.1))
      rw [heFe, ← h2]
      conv_lhs => rw [← h3]
      exact hf₀q _
    rw [heq]
    exact e.isOpenEmbedding_restrict
  set csP : ChartedSpace (Fin (m + 1) → ℝ) PO := pullbackChartedSpace (H := Fin (m + 1) → ℝ) hfl
    with hcsP
  have mfP : IsManifold (closedModel (m + 1)) ∞ PO := by
    have := hasGroupoid_pullback hfl (contDiffGroupoid ∞ (closedModel (m + 1)))
    exact IsManifold.mk' _ _ _
  have hfd : IsLocalDiffeomorph (closedModel (m + 1)) 𝓘(ℝ, Fin (m + 1) → ℝ) ∞ f := by
    refine isLocalDiffeomorph_of_charts fun x => ⟨chartAt (Fin (m + 1) → ℝ) x,
      IsManifold.chart_mem_maximalAtlas x, mem_chart_source _ x, fun y _ => ?_⟩
    exact (congrFun (localSheet_coe hfl x) y).symm
  set AO : Opens (Fin (m + 1) → ℝ) :=
    ⟨{v | a < ‖v‖ ∧ ‖v‖ < b}, (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)⟩ with hAO
  set fA : AO → Fin (m + 1) → ℝ := fun v => F (half + v.1) with hfA
  have hfAl : IsLocalHomeomorph fA := by
    intro v
    have hv : NearInteger η (half + v.1) := by
      refine hnear (torusProjection (m + 1) (half + v.1)) ?_ _ rfl
      have h1 : ‖v.1‖ < 1 / 2 := v.2.2.trans hb2
      change a < ρ (torusProjection (m + 1) (half + v.1))
      rw [hρl, liftCube_torusProjection fun i => Ioo_subset_Ico_self (hbox _ h1 i),
        add_sub_cancel_left]
      exact v.2.1
    obtain ⟨eF, heF, heFe⟩ := hloc _ hv
    set t : (Fin (m + 1) → ℝ) ≃ₜ (Fin (m + 1) → ℝ) := Homeomorph.addLeft half with ht
    have : Nonempty AO := ⟨v⟩
    set c := (AO.openPartialHomeomorphSubtypeCoe this).trans
      (t.toOpenPartialHomeomorph.trans eF) with hc
    refine ⟨c, ⟨mem_univ _, mem_univ _, heF⟩, ?_⟩
    funext w
    change F (half + w.1) = eF (half + w.1)
    rw [heFe]
  set csA : ChartedSpace (Fin (m + 1) → ℝ) AO := pullbackChartedSpace (H := Fin (m + 1) → ℝ) hfAl
    with hcsA
  have mfA : IsManifold (closedModel (m + 1)) ∞ AO := by
    have := hasGroupoid_pullback hfAl (contDiffGroupoid ∞ (closedModel (m + 1)))
    exact IsManifold.mk' _ _ _
  have hfAd : IsLocalDiffeomorph (closedModel (m + 1)) 𝓘(ℝ, Fin (m + 1) → ℝ) ∞ fA := by
    refine isLocalDiffeomorph_of_charts fun x => ⟨chartAt (Fin (m + 1) → ℝ) x,
      IsManifold.chart_mem_maximalAtlas x, mem_chart_source _ x, fun y _ => ?_⟩
    exact (congrFun (localSheet_coe hfAl x) y).symm
  set D : (Fin (m + 1) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) := discCoords (m + 1) with hD
  have hnz : ∀ v : AO, D v.1 ≠ 0 := fun v h => by
    have h1 : v.1 = 0 := D.injective (h.trans (map_zero _).symm)
    have h2 := v.2.1
    rw [h1, norm_zero] at h2
    linarith
  have hnzs : ∀ s : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, D.symm s.1 ≠ 0 := by
    intro s h
    have h1 : s.1 = 0 := D.symm.injective (h.trans (map_zero _).symm)
    have h2 := mem_sphere_zero_iff_norm.1 s.2
    rw [h1, norm_zero] at h2
    exact zero_ne_one h2
  set lv : AO → ℝ := fun v => log (‖v.1‖ - a) - log (b - ‖v.1‖) with hlv
  have hlvc : Continuous lv := by
    have h1 : Continuous fun v : AO => ‖v.1‖ := continuous_subtype_val.norm
    exact ((h1.sub continuous_const).log fun v => (sub_pos.2 v.2.1).ne').sub
      ((continuous_const.sub h1).log fun v => (sub_pos.2 v.2.2).ne')
  set rad : ℝ → ℝ := fun t => (a + b * exp t) / (1 + exp t) with hrad
  have hden : ∀ t, 0 < 1 + exp t := fun t => by positivity
  have hrada : ∀ t, rad t - a = (b - a) * exp t / (1 + exp t) := fun t => by
    simp only [hrad]
    field_simp
    ring
  have hradb : ∀ t, b - rad t = (b - a) / (1 + exp t) := fun t => by
    simp only [hrad]
    field_simp
    ring
  have hrad1 : ∀ t, a < rad t := fun t => by
    have h := hrada t
    have : 0 < (b - a) * exp t / (1 + exp t) :=
      div_pos (mul_pos (sub_pos.2 hab) (exp_pos _)) (hden t)
    linarith
  have hrad2 : ∀ t, rad t < b := fun t => by
    have h := hradb t
    have : 0 < (b - a) / (1 + exp t) := div_pos (sub_pos.2 hab) (hden t)
    linarith
  have hradc : Continuous rad :=
    (continuous_const.add (continuous_const.mul continuous_exp)).div
      (continuous_const.add continuous_exp) fun t => (hden t).ne'
  set vec : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × ℝ → Fin (m + 1) → ℝ :=
    fun p => (rad p.2 / ‖D.symm p.1.1‖) • D.symm p.1.1 with hvec
  have hvecn : ∀ p, ‖vec p‖ = rad p.2 := fun p => by
    simp only [hvec]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (ha0.trans (hrad1 _)).le (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 (hnzs _))]
  set dirv : AO → sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := fun v =>
    ⟨‖D v.1‖⁻¹ • D v.1, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (hnz v))⟩ with hdirv
  set hA : AO ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × ℝ :=
    { toFun := fun v => (dirv v, lv v)
      invFun := fun p => ⟨vec p, by
        change a < ‖vec p‖ ∧ ‖vec p‖ < b
        rw [hvecn]
        exact ⟨hrad1 _, hrad2 _⟩⟩
      left_inv := fun v => by
        refine Subtype.ext ?_
        have h0 : v.1 ≠ 0 := fun h => hnz v (by rw [h, map_zero])
        have h1 : 0 < ‖v.1‖ - a := sub_pos.2 v.2.1
        have h2 : 0 < b - ‖v.1‖ := sub_pos.2 v.2.2
        have h3 : rad (lv v) = ‖v.1‖ := by
          have h4 : exp (lv v) = (‖v.1‖ - a) / (b - ‖v.1‖) := by
            simp only [hlv]
            rw [exp_sub, exp_log h1, exp_log h2]
          simp only [hrad, h4]
          have h5 : b - a ≠ 0 := (sub_pos.2 hab).ne'
          rw [div_eq_iff]
          · field_simp
            ring
          · have : 0 < (‖v.1‖ - a) / (b - ‖v.1‖) := div_pos h1 h2
            positivity
        have h6 : D.symm (dirv v).1 = ‖D v.1‖⁻¹ • v.1 := by
          change D.symm (‖D v.1‖⁻¹ • D v.1) = _
          rw [map_smul, D.symm_apply_apply]
        have h7 : 0 < ‖D v.1‖ := norm_pos_iff.2 (hnz v)
        change (rad (lv v) / ‖D.symm (dirv v).1‖) • D.symm (dirv v).1 = v.1
        rw [h3, h6, norm_smul, norm_inv, norm_norm, smul_smul]
        have h8 : ‖v.1‖ / (‖D v.1‖⁻¹ * ‖v.1‖) * ‖D v.1‖⁻¹ = 1 := by
          have h9 : ‖v.1‖ ≠ 0 := norm_ne_zero_iff.2 h0
          field_simp
        rw [h8, one_smul]
      right_inv := fun p => by
        have hr0 : 0 < rad p.2 := ha0.trans (hrad1 _)
        have hn : 0 < ‖D.symm p.1.1‖ := norm_pos_iff.2 (hnzs _)
        have hs : ‖p.1.1‖ = 1 := mem_sphere_zero_iff_norm.1 p.1.2
        have hDv : D (vec p) = (rad p.2 / ‖D.symm p.1.1‖) • p.1.1 := by
          simp only [hvec]
          rw [map_smul, D.apply_symm_apply]
        refine Prod.ext (Subtype.ext ?_) ?_
        · change ‖D (vec p)‖⁻¹ • D (vec p) = p.1.1
          rw [hDv, norm_smul, Real.norm_of_nonneg (div_pos hr0 hn).le, hs, mul_one,
            inv_smul_smul₀ (div_pos hr0 hn).ne']
        · change log (‖vec p‖ - a) - log (b - ‖vec p‖) = p.2
          rw [hvecn, hrada, hradb,
            log_div (mul_pos (sub_pos.2 hab) (exp_pos _)).ne' (hden _).ne',
            log_div (sub_pos.2 hab).ne' (hden _).ne',
            log_mul (sub_pos.2 hab).ne' (exp_pos _).ne', log_exp]
          ring
      continuous_toFun := by
        have h1 : Continuous fun v : AO => D v.1 := D.continuous.comp continuous_subtype_val
        exact ((h1.norm.inv₀ fun v => norm_ne_zero_iff.2 (hnz v)).smul h1).subtype_mk _
          |>.prodMk hlvc
      continuous_invFun := by
        have h1 : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × ℝ =>
            D.symm p.1.1 := D.symm.continuous.comp (continuous_subtype_val.comp continuous_fst)
        exact (((hradc.comp continuous_snd).div h1.norm fun p =>
          norm_ne_zero_iff.2 (hnzs _)).smul h1).subtype_mk _ } with hhA
  obtain ⟨S, ⟨Φ⟩⟩ := Novikov.EndCollar.exists_diffeomorph_homotopySphere_prod_line m hm AO hA
  have : PathConnectedSpace S.space := S.pathConnectedSpace (by omega)
  set H : S.space × ℝ ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × ℝ :=
    Φ.symm.toHomeomorph.trans hA with hH
  obtain ⟨σ, hσ, hlow, hhigh⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∀ c : ℝ, ∃ M : ℝ, ∀ y : S.space, ∀ t ≤ c, lv (Φ.symm (y, σ * t)) ≤ M) ∧
      ∀ c : ℝ, ∃ M : ℝ, ∀ y : S.space, ∀ t, c ≤ t → M ≤ lv (Φ.symm (y, σ * t)) := by
    set l : S.space × ℝ → ℝ := fun p => lv (Φ.symm p) with hl
    have hlc : Continuous l := hlvc.comp Φ.symm.continuous
    have hcpt : ∀ L : ℝ, ∃ c : ℝ, 0 ≤ c ∧ ∀ y t, |l (y, t)| ≤ L → |t| ≤ c := by
      intro L
      have h1 : IsCompact (H ⁻¹' (univ ×ˢ Icc (-L) L)) := by
        have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
          isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
        exact H.isCompact_preimage.2 (isCompact_univ.prod isCompact_Icc)
      obtain ⟨c, hc⟩ := (h1.image continuous_snd).isBounded.exists_norm_le
      refine ⟨max c 0, le_max_right _ _, fun y t h => ?_⟩
      have h2 : (y, t) ∈ H ⁻¹' (univ ×ˢ Icc (-L) L) := ⟨mem_univ _, abs_le.1 h⟩
      exact (hc t ⟨(y, t), h2, rfl⟩).trans (le_max_left _ _)
    have hside : ∀ τ : ℝ, (τ = 1 ∨ τ = -1) →
        (∀ L : ℝ, ∃ c, ∀ y t, c < t → L < l (y, τ * t)) ∨
        ∀ L : ℝ, ∃ c, ∀ y t, c < t → l (y, τ * t) < -L := by
      intro τ hτ
      have hτa : ∀ t : ℝ, |τ * t| = |t| := fun t => by
        rcases hτ with h | h <;> simp [h]
      have hsign : ∀ L : ℝ, 0 ≤ L → ∀ c : ℝ, 0 ≤ c → (∀ y t, |l (y, t)| ≤ L → |t| ≤ c) →
          (∀ y t, c < t → L < l (y, τ * t)) ∨ ∀ y t, c < t → l (y, τ * t) < -L := by
        intro L hL c hc h
        have havoid : ∀ y t, c < t → L < |l (y, τ * t)| := by
          intro y t ht
          by_contra hcon
          have h1 := h y _ (not_lt.1 hcon)
          rw [hτa, abs_of_pos (hc.trans_lt ht)] at h1
          exact (not_le.2 ht) h1
        set W : Set (S.space × ℝ) := univ ×ˢ Ioi c with hW
        have hWc : IsPreconnected W := isPreconnected_univ.prod isPreconnected_Ioi
        set g : S.space × ℝ → ℝ := fun p => l (p.1, τ * p.2) with hg
        have hgc : Continuous g :=
          hlc.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))
        have himg : IsPreconnected (g '' W) := hWc.image g hgc.continuousOn
        by_cases hpos : ∃ p ∈ W, L < g p
        · left
          obtain ⟨p, hp, hpL⟩ := hpos
          intro y t ht
          by_contra hcon
          have h1 := havoid y t ht
          have h2 : l (y, τ * t) < -L := by
            rcases lt_abs.1 h1 with h3 | h3
            · exact absurd h3 hcon
            · linarith
          have h3 : (0 : ℝ) ∈ g '' W := by
            refine himg.ordConnected.out (mem_image_of_mem g (show (y, t) ∈ W from
              ⟨mem_univ _, ht⟩)) (mem_image_of_mem g hp) ⟨?_, ?_⟩
            · change l (y, τ * t) ≤ 0
              linarith
            · linarith
          obtain ⟨q, hq, hq0⟩ := h3
          have h4 := havoid q.1 q.2 hq.2
          change l (q.1, τ * q.2) = 0 at hq0
          rw [hq0, abs_zero] at h4
          linarith
        · right
          intro y t ht
          have h1 := havoid y t ht
          rcases lt_abs.1 h1 with h3 | h3
          · exact absurd ⟨(y, t), ⟨mem_univ _, ht⟩, h3⟩ hpos
          · linarith
      obtain ⟨c₀, hc₀, h₀⟩ := hcpt 0
      obtain ⟨y₀⟩ : Nonempty S.space := PathConnectedSpace.nonempty
      rcases hsign 0 le_rfl c₀ hc₀ h₀ with hs | hs
      · left
        intro L
        obtain ⟨c, hc, h⟩ := hcpt (max L 0)
        refine ⟨max c c₀, fun y t ht => ?_⟩
        rcases hsign (max L 0) (le_max_right _ _) c hc h with h' | h'
        · exact lt_of_le_of_lt (le_max_left _ _) (h' y t ((le_max_left _ _).trans_lt ht))
        · have h1 := hs y (max c c₀ + 1) (by linarith [le_max_right c c₀])
          have h2 := h' y (max c c₀ + 1) (by linarith [le_max_left c c₀])
          linarith [le_max_right L 0]
      · right
        intro L
        obtain ⟨c, hc, h⟩ := hcpt (max L 0)
        refine ⟨max c c₀, fun y t ht => ?_⟩
        rcases hsign (max L 0) (le_max_right _ _) c hc h with h' | h'
        · have h1 := hs y (max c c₀ + 1) (by linarith [le_max_right c c₀])
          have h2 := h' y (max c c₀ + 1) (by linarith [le_max_left c c₀])
          linarith [le_max_right L 0]
        · refine lt_of_lt_of_le (h' y t ((le_max_left _ _).trans_lt ht)) ?_
          linarith [le_max_left L 0]
    have hsurj : ∀ L : ℝ, ∃ y t, l (y, t) = L := by
      intro L
      obtain ⟨s⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) := by
        have : Nonempty S.space := PathConnectedSpace.nonempty
        exact ⟨(H (Classical.arbitrary S.space, 0)).1⟩
      refine ⟨(H.symm (s, L)).1, (H.symm (s, L)).2, ?_⟩
      have h := congrArg Prod.snd (H.apply_symm_apply (s, L))
      exact h
    have hmid : ∀ c : ℝ, ∃ M : ℝ, ∀ y : S.space, ∀ t ∈ Icc (-c) c, |l (y, t)| ≤ M := by
      intro c
      obtain ⟨M, hM⟩ := (isCompact_univ.prod (isCompact_Icc (a := -c) (b := c))
        ).exists_bound_of_continuousOn (s := (univ : Set S.space) ×ˢ Icc (-c) c) hlc.continuousOn
      exact ⟨M, fun y t ht => hM (y, t) ⟨mem_univ _, ht⟩⟩
    have both : ∀ τ : ℝ, (τ = 1 ∨ τ = -1) →
        (∀ L : ℝ, ∃ c, ∀ y t, c < t → L < l (y, τ * t)) →
        ∀ L : ℝ, ∃ c, ∀ y t, c < t → l (y, -τ * t) < -L := by
      intro τ hτ hup
      have hτ' : -τ = 1 ∨ -τ = -1 := by
        rcases hτ with h | h <;> simp [h]
      rcases hside (-τ) hτ' with hup' | h
      · exfalso
        obtain ⟨c₁, h₁⟩ := hup 0
        obtain ⟨c₂, h₂⟩ := hup' 0
        set c := max (max c₁ c₂) 0 + 1 with hc
        obtain ⟨M, hM⟩ := hmid c
        obtain ⟨y, t, h⟩ := hsurj (-(max M 0) - 1)
        have hc1 : c₁ < c := by
          linarith [le_max_left c₁ c₂, le_max_left (max c₁ c₂) 0]
        have hc2 : c₂ < c := by
          linarith [le_max_right c₁ c₂, le_max_left (max c₁ c₂) 0]
        have hneg : l (y, t) < 0 := by
          rw [h]
          linarith [le_max_right M 0]
        by_cases ht : t ∈ Icc (-c) c
        · have h3 := (abs_le.1 (hM y t ht)).1
          linarith [le_max_left M 0]
        have hττ : τ * τ = 1 := by
          rcases hτ with h | h <;> simp [h]
        have h3 : c < τ * t ∨ c < -τ * t := by
          have h4 : c < |t| := by
            rw [lt_abs]
            rcases not_and_or.1 ht with h5 | h5
            · exact Or.inr (by linarith [not_le.1 h5])
            · exact Or.inl (not_le.1 h5)
          rcases hτ with h | h <;> rcases lt_abs.1 h4 with h5 | h5 <;> simp [h, h5]
        rcases h3 with h3 | h3
        · have h4 := h₁ y (τ * t) (hc1.trans h3)
          rw [← mul_assoc, hττ, one_mul] at h4
          linarith
        · have h4 := h₂ y (-τ * t) (hc2.trans h3)
          rw [← mul_assoc, neg_mul_neg, hττ, one_mul] at h4
          linarith
      · exact h
    have good : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
        (∀ L : ℝ, ∃ c, ∀ y t, c < t → L < l (y, σ * t)) →
        (∀ L : ℝ, ∃ c, ∀ y t, c < t → l (y, -σ * t) < -L) →
        (∀ c : ℝ, ∃ M : ℝ, ∀ y : S.space, ∀ t ≤ c, l (y, σ * t) ≤ M) ∧
        ∀ c : ℝ, ∃ M : ℝ, ∀ y : S.space, ∀ t, c ≤ t → M ≤ l (y, σ * t) := by
      intro σ hσ hup hdown
      have hσa : ∀ t : ℝ, |σ * t| = |t| := fun t => by
        rcases hσ with h | h <;> simp [h]
      have hmidσ : ∀ d : ℝ, ∃ M : ℝ, ∀ y : S.space, ∀ t, |t| ≤ d → |l (y, σ * t)| ≤ M := by
        intro d
        obtain ⟨M, hM⟩ := hmid d
        exact ⟨M, fun y t ht => hM y _ (abs_le.1 (by rwa [hσa]))⟩
      constructor
      · intro c
        obtain ⟨c₁, h₁⟩ := hdown 0
        obtain ⟨M, hM⟩ := hmidσ (max |c| |c₁|)
        refine ⟨max M 0, fun y t ht => ?_⟩
        by_cases h : |t| ≤ max |c| |c₁|
        · exact ((le_abs_self _).trans (hM y t h)).trans (le_max_left _ _)
        have htneg : c₁ < -t := by
          rcases lt_abs.1 (not_le.1 h) with h2 | h2
          · have h3 : t ≤ |c| := ht.trans (le_abs_self _)
            linarith [le_max_left |c| |c₁|]
          · linarith [le_max_right |c| |c₁|, le_abs_self c₁]
        have h2 := h₁ y (-t) htneg
        rw [neg_mul_neg, neg_zero] at h2
        exact h2.le.trans (le_max_right _ _)
      · intro c
        obtain ⟨c₁, h₁⟩ := hup 0
        obtain ⟨M, hM⟩ := hmidσ (max |c| |c₁|)
        refine ⟨min (-M) 0, fun y t ht => ?_⟩
        by_cases h : |t| ≤ max |c| |c₁|
        · exact (min_le_left _ _).trans (abs_le.1 (hM y t h)).1
        have htpos : c₁ < t := by
          rcases lt_abs.1 (not_le.1 h) with h2 | h2
          · linarith [le_max_right |c| |c₁|, le_abs_self c₁]
          · have h3 : -|c| ≤ t := (neg_abs_le c).trans ht
            linarith [le_max_left |c| |c₁|]
        exact (min_le_right _ _).trans (h₁ y t htpos).le
    rcases hside 1 (Or.inl rfl) with hup | hdn
    · exact ⟨1, Or.inl rfl, good 1 (Or.inl rfl) hup (both 1 (Or.inl rfl) hup)⟩
    · rcases hside (-1) (Or.inr rfl) with hup | hdn'
      · have h := both (-1) (Or.inr rfl) hup
        exact ⟨-1, Or.inr rfl, good (-1) (Or.inr rfl) hup h⟩
      · exfalso
        obtain ⟨c₁, h₁⟩ := hdn 0
        obtain ⟨c₂, h₂⟩ := hdn' 0
        set c := max (max c₁ c₂) 0 + 1 with hc
        obtain ⟨M, hM⟩ := hmid c
        obtain ⟨y, t, h⟩ := hsurj (max M 0 + 1)
        have hc1 : c₁ < c := by
          linarith [le_max_left c₁ c₂, le_max_left (max c₁ c₂) 0]
        have hc2 : c₂ < c := by
          linarith [le_max_right c₁ c₂, le_max_left (max c₁ c₂) 0]
        have hpos : 0 < l (y, t) := by
          rw [h]
          linarith [le_max_right M 0]
        by_cases ht : t ∈ Icc (-c) c
        · have h3 := (abs_le.1 (hM y t ht)).2
          linarith [le_max_left M 0]
        rcases not_and_or.1 ht with h5 | h5
        · have h4 := h₂ y (-t) (by linarith [not_le.1 h5])
          rw [neg_mul_neg, one_mul, neg_zero] at h4
          linarith
        · have h4 := h₁ y t (by linarith [not_le.1 h5])
          rw [one_mul, neg_zero] at h4
          linarith
  have hσ2 : σ * σ = 1 := by
    rcases hσ with h | h <;> simp [h]
  set fl : (S.space × ℝ) ≃ₘ⟮endModel m, endModel m⟯ (S.space × ℝ) :=
    { toFun := fun p => (p.1, σ * p.2)
      invFun := fun p => (p.1, σ * p.2)
      left_inv := fun p => Prod.ext rfl (by
        change σ * (σ * p.2) = p.2
        rw [← mul_assoc, hσ2, one_mul])
      right_inv := fun p => Prod.ext rfl (by
        change σ * (σ * p.2) = p.2
        rw [← mul_assoc, hσ2, one_mul])
      contMDiff_toFun := contMDiff_fst.prodMk
        ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_snd)
      contMDiff_invFun := contMDiff_fst.prodMk
        ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_snd) } with hfl'
  set Ψ : (S.space × ℝ) ≃ₘ⟮endModel m, closedModel (m + 1)⟯ AO := fl.trans Φ.symm with hΨ
  set κ : S.space × ℝ → Fin (m + 1) → ℝ := fun p => (Ψ p).1 with hκ
  have hκv : ∀ p, κ p = (Φ.symm (p.1, σ * p.2)).1 := fun _ => rfl
  have hκoe : IsOpenEmbedding κ :=
    AO.isOpen.isOpenEmbedding_subtypeVal.comp Ψ.toHomeomorph.isOpenEmbedding
  have hκA : ∀ p, a < ‖κ p‖ ∧ ‖κ p‖ < b := fun p => (Ψ p).2
  have hκsurj : ∀ v, a < ‖v‖ → ‖v‖ < b → ∃ p, κ p = v := fun v h1 h2 =>
    ⟨Ψ.symm ⟨v, h1, h2⟩, congrArg Subtype.val (Ψ.apply_symm_apply ⟨v, h1, h2⟩)⟩
  have hlvrad : ∀ v : AO, v.1 = v.1 → ‖v.1‖ = rad (lv v) := by
    intro v _
    have h := congrArg Subtype.val (hA.symm_apply_apply v)
    have h2 := hvecn (hA v)
    change vec (hA v) = v.1 at h
    rw [h] at h2
    exact h2
  have hradm : Monotone rad := by
    intro s t hst
    have h1 := hrada s
    have h2 := hrada t
    have h3 : (b - a) * exp s / (1 + exp s) ≤ (b - a) * exp t / (1 + exp t) := by
      rw [div_le_div_iff₀ (hden _) (hden _)]
      have h4 := mul_le_mul_of_nonneg_left (exp_le_exp.2 hst) (sub_pos.2 hab).le
      linarith
    linarith
  have hK1 : ∀ c : ℝ, ∃ r, a < r ∧ r < b ∧ ∀ p : S.space × ℝ, p.2 ≤ c → ‖κ p‖ ≤ r := by
    intro c
    obtain ⟨M, hM⟩ := hlow c
    refine ⟨rad M, hrad1 _, hrad2 _, fun p hp => ?_⟩
    change ‖(Ψ p).1‖ ≤ rad M
    rw [hlvrad _ rfl]
    exact hradm (hM p.1 p.2 hp)
  have hK2 : ∀ c : ℝ, ∃ r, a < r ∧ r < b ∧ ∀ p : S.space × ℝ, c ≤ p.2 → r ≤ ‖κ p‖ := by
    intro c
    obtain ⟨M, hM⟩ := hhigh c
    refine ⟨rad M, hrad1 _, hrad2 _, fun p hp => ?_⟩
    change rad M ≤ ‖(Ψ p).1‖
    rw [hlvrad _ rfl]
    exact hradm (hM p.1 p.2 hp)
  set gj : (Fin (m + 1) → Fin lam) → (Fin (m + 1) → ℝ) → UnitAddTorus (Fin (m + 1)) :=
    fun j v => torusProjection (m + 1) fun i => ((1 / 2 + v i) + (j i : ℕ)) / lam with hgj
  have hμg : ∀ j v, μ (gj j v) = torusProjection (m + 1) (half + v) := by
    intro j v
    funext i
    change lam • ((((1 / 2 + v i) + (j i : ℕ)) / lam : ℝ) : UnitAddCircle) =
      (((1 / 2 + v i : ℝ)) : UnitAddCircle)
    have h0 : ((((j i : ℕ)) : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨((j i : ℕ) : ℤ), by simp⟩
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hlam0.ne', AddCircle.coe_add, h0,
      add_zero]
  have hrange01 : ∀ (j : Fin (m + 1) → Fin lam) (v : Fin (m + 1) → ℝ), ‖v‖ < 1 / 2 →
      ∀ i, ((1 / 2 + v i) + (j i : ℕ)) / (lam : ℝ) ∈ Ico (0 : ℝ) 1 := by
    intro j v hv i
    have h1 := hbox v hv i
    change 1 / 2 + v i ∈ Ioo (0 : ℝ) 1 at h1
    have h2 : ((j i : ℕ) : ℝ) + 1 ≤ lam := by exact_mod_cast (j i).2
    have h3 : (0 : ℝ) ≤ (j i : ℕ) := Nat.cast_nonneg _
    refine ⟨div_nonneg (by linarith [h1.1]) hlam0.le, (div_lt_one hlam0).2 (by linarith [h1.2])⟩
  have hsame : ∀ (j j' : Fin (m + 1) → Fin lam) (v v' : Fin (m + 1) → ℝ), ‖v‖ < 1 / 2 →
      ‖v'‖ < 1 / 2 → gj j v = gj j' v' → j = j' ∧ v = v' := by
    intro j j' v v' hv hv' e
    have h1 := congrArg liftCube e
    simp only [hgj] at h1
    rw [liftCube_torusProjection (hrange01 j v hv),
      liftCube_torusProjection (hrange01 j' v' hv')] at h1
    have h2 : ∀ i, (1 / 2 + v i) + ((j i : ℕ) : ℝ) = (1 / 2 + v' i) + ((j' i : ℕ) : ℝ) :=
      fun i => (div_left_inj' hlam0.ne').1 (congrFun h1 i)
    have h3 : ∀ i, (j i : ℕ) = (j' i : ℕ) := by
      intro i
      have a1 := hbox v hv i
      have a2 := hbox v' hv' i
      change 1 / 2 + v i ∈ Ioo (0 : ℝ) 1 at a1
      change 1 / 2 + v' i ∈ Ioo (0 : ℝ) 1 at a2
      have h4 := h2 i
      have h5 : ((j i : ℕ) : ℝ) < ((j' i : ℕ) : ℝ) + 1 := by linarith [a1.1, a2.2]
      have h6 : ((j' i : ℕ) : ℝ) < ((j i : ℕ) : ℝ) + 1 := by linarith [a2.1, a1.2]
      have h7 : (j i : ℕ) < (j' i : ℕ) + 1 := by exact_mod_cast h5
      have h8 : (j' i : ℕ) < (j i : ℕ) + 1 := by exact_mod_cast h6
      omega
    refine ⟨funext fun i => Fin.ext (h3 i), funext fun i => ?_⟩
    have h4 := h2 i
    rw [h3 i] at h4
    linarith
  set box : Set (Fin (m + 1) → ℝ) := ball 0 (1 / 2) with hbx
  have hboxm : ∀ v, v ∈ box ↔ ‖v‖ < 1 / 2 := fun v => mem_ball_zero_iff
  have hgjc : ∀ j, Continuous (gj j) := fun j =>
    hsheet.continuous.comp (continuous_pi fun i =>
      ((continuous_const.add (continuous_apply i)).add continuous_const).div_const _)
  have hgjo : ∀ j, ∀ U : Set (Fin (m + 1) → ℝ), IsOpen U → IsOpen (gj j '' U) := by
    intro j U hU
    set L : (Fin (m + 1) → ℝ) ≃ₜ (Fin (m + 1) → ℝ) :=
      (Homeomorph.addLeft (half + fun i => ((j i : ℕ) : ℝ))).trans
        (Homeomorph.smulOfNeZero ((lam : ℝ)⁻¹) (inv_ne_zero hlam0.ne')) with hL
    have e : gj j = torusProjection (m + 1) ∘ L := by
      funext v
      refine congrArg (torusProjection (m + 1)) (funext fun i => ?_)
      change ((1 / 2 + v i) + ((j i : ℕ) : ℝ)) / lam =
        (lam : ℝ)⁻¹ * ((1 / 2 + ((j i : ℕ) : ℝ)) + v i)
      rw [div_eq_inv_mul]
      ring
    rw [e, image_comp]
    exact hsheet.isOpenMap _ (L.isOpenMap _ hU)
  have haZ : ∀ v : Fin (m + 1) → ℝ, ‖v‖ < 1 / 2 → ∀ j, (gj j v ∈ (PO : Set _) ↔ a < ‖v‖) := by
    intro v hv j
    change a < ρ (μ (gj j v)) ↔ a < ‖v‖
    rw [hμg, hρl, liftCube_torusProjection fun i => Ioo_subset_Ico_self (hbox v hv i),
      add_sub_cancel_left]
  have hκ2 : ∀ p, ‖κ p‖ < 1 / 2 := fun p => (hκA p).2.trans hb2
  have hJm : ∀ j p, gj j (κ p) ∈ (PO : Set _) := fun j p => (haZ _ (hκ2 p) j).2 (hκA p).1
  set J : (Fin (m + 1) → Fin lam) → S.space × ℝ → PO := fun j p => ⟨gj j (κ p), hJm j p⟩ with hJ
  have hfJ : ∀ j p, f (J j p) = fA (Ψ p) := by
    intro j p
    change f₀ (μ (gj j (κ p))) = F (half + κ p)
    rw [hμg, hf₀q]
  have hJoe : ∀ j, IsOpenEmbedding (J j) := by
    intro j
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (((hgjc j).comp hκoe.continuous).subtype_mk _) (fun p q e => ?_) fun U hU => ?_
    · have h1 := hsame j j (κ p) (κ q) (hκ2 p) (hκ2 q) (congrArg Subtype.val e)
      exact hκoe.injective h1.2
    · have h1 : IsOpen (gj j '' (κ '' U)) := hgjo j _ (hκoe.isOpenMap _ hU)
      have e : J j '' U = Subtype.val ⁻¹' (gj j '' (κ '' U)) := by
        refine Subset.antisymm ?_ ?_
        · rintro _ ⟨p, hp, rfl⟩
          exact ⟨κ p, ⟨p, hp, rfl⟩, rfl⟩
        · rintro z ⟨_, ⟨p, hp, rfl⟩, e⟩
          exact ⟨p, hp, Subtype.ext e⟩
      rw [e]
      exact h1.preimage continuous_subtype_val
  have hfAΨ : IsLocalDiffeomorph (endModel m) 𝓘(ℝ, Fin (m + 1) → ℝ) ∞ (fun p => fA (Ψ p)) :=
    fun p => IsLocalDiffeomorphAt.comp (K := 𝓘(ℝ, Fin (m + 1) → ℝ)) (P := Fin (m + 1) → ℝ)
      (hf := Ψ.isLocalDiffeomorph p) (hg := hfAd (Ψ p))
  obtain ⟨y₀⟩ : Nonempty S.space := PathConnectedSpace.nonempty
  have : Nonempty (S.space × ℝ) := ⟨(y₀, 0)⟩
  have hJs : ∀ j, IsSmoothOpenEmbedding (endModel m) (closedModel (m + 1)) (J j) := fun j =>
    isSmoothOpenEmbedding_of_comp hfd (hJoe j) hfAΨ (hfJ j)
  set core : (Fin (m + 1) → Fin lam) → Set (UnitAddTorus (Fin (m + 1))) :=
    fun j => gj j '' closedBall 0 a with hcore
  have ha2 : a < 1 / 2 := hab.trans hb2
  have hnot : ∀ j p, ι (J j p) ∉ core j := by
    rintro j p ⟨v, hv, e⟩
    have hv1 := mem_closedBall_zero_iff.1 hv
    have h1 := hsame j j v (κ p) (hv1.trans_lt ha2) (hκ2 p) e
    rw [h1.2] at hv1
    exact (not_le.2 (hκA p).1) hv1
  have himg : ∀ j (I : Set ℝ), core j ∪ (fun p => ι (J j p)) '' (univ ×ˢ I) =
      gj j '' (closedBall 0 a ∪ κ '' (univ ×ˢ I)) := by
    intro j I
    rw [image_union, ← image_comp]
    rfl
  have hhull : ∀ j (c : ℝ), IsCompact (core j ∪ (fun p => ι (J j p)) '' (univ ×ˢ Iic c)) := by
    intro j c
    rw [himg]
    refine IsCompact.image ?_ (hgjc j)
    obtain ⟨r, har, hrb, hr⟩ := hK1 c
    have e : closedBall 0 a ∪ κ '' (univ ×ˢ Iic c) =
        closedBall 0 r \ κ '' (univ ×ˢ Ioi c) := by
      refine Subset.antisymm ?_ ?_
      · rintro v (hv | ⟨p, ⟨-, hp⟩, rfl⟩)
        · have hv1 := mem_closedBall_zero_iff.1 hv
          refine ⟨mem_closedBall_zero_iff.2 (hv1.trans har.le), ?_⟩
          rintro ⟨p, -, rfl⟩
          exact (not_le.2 (hκA p).1) hv1
        · refine ⟨mem_closedBall_zero_iff.2 (hr p hp), ?_⟩
          rintro ⟨q, ⟨-, hq⟩, e⟩
          rw [hκoe.injective e] at hq
          exact (not_lt.2 (show p.2 ≤ c from hp)) hq
      · rintro v ⟨hv, hn⟩
        have hv1 := mem_closedBall_zero_iff.1 hv
        rcases le_or_gt ‖v‖ a with h | h
        · exact Or.inl (mem_closedBall_zero_iff.2 h)
        obtain ⟨p, rfl⟩ := hκsurj v h (hv1.trans_lt hrb)
        refine Or.inr ⟨p, ⟨mem_univ _, ?_⟩, rfl⟩
        exact not_lt.1 fun hc => hn ⟨p, ⟨mem_univ _, hc⟩, rfl⟩
    rw [e]
    exact (isCompact_closedBall _ _).diff
      (hκoe.isOpenMap _ (isOpen_univ.prod isOpen_Ioi))
  have hdeep : ∀ j (c : ℝ), IsOpen (core j ∪ (fun p => ι (J j p)) '' (univ ×ˢ Iio c)) := by
    intro j c
    rw [himg]
    refine hgjo j _ ?_
    obtain ⟨r, har, hrb, hr⟩ := hK2 c
    have e : closedBall 0 a ∪ κ '' (univ ×ˢ Iio c) = ball 0 r ∪ κ '' (univ ×ˢ Iio c) := by
      refine Subset.antisymm (union_subset_union_left _ (closedBall_subset_ball har))
        (union_subset (fun v hv => ?_) subset_union_right)
      have hv1 := mem_ball_zero_iff.1 hv
      rcases le_or_gt ‖v‖ a with h | h
      · exact Or.inl (mem_closedBall_zero_iff.2 h)
      obtain ⟨p, rfl⟩ := hκsurj v h (hv1.trans hrb)
      exact Or.inr ⟨p, ⟨mem_univ _, not_le.1 fun hc => (not_le.2 hv1) (hr p hc)⟩, rfl⟩
    rw [e]
    exact isOpen_ball.union (hκoe.isOpenMap _ (isOpen_univ.prod isOpen_Iio))
  have hsec : ∀ j, ∃ s : UnitAddTorus (Fin (m + 1)) → Fin (m + 1) → ℝ,
      ContinuousOn s (core j) ∧ ∀ x ∈ core j, torusProjection (m + 1) (s x) = x := by
    intro j
    have : CompactSpace (closedBall (0 : Fin (m + 1) → ℝ) a) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    set g : closedBall (0 : Fin (m + 1) → ℝ) a → UnitAddTorus (Fin (m + 1)) :=
      fun v => gj j v.1 with hg
    have hginj : Injective g := fun v w e => by
      refine Subtype.ext (hsame j j v.1 w.1 ?_ ?_ e).2
      · exact (mem_closedBall_zero_iff.1 v.2).trans_lt ha2
      · exact (mem_closedBall_zero_iff.1 w.2).trans_lt ha2
    have hge : IsClosedEmbedding g :=
      ((hgjc j).comp continuous_subtype_val).isClosedEmbedding hginj
    set hh := hge.isEmbedding.toHomeomorph with hhh
    have hrg : range g = core j := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨v, rfl⟩
        exact ⟨v.1, v.2, rfl⟩
      · rintro _ ⟨v, hv, rfl⟩
        exact ⟨⟨v, hv⟩, rfl⟩
    set s : UnitAddTorus (Fin (m + 1)) → Fin (m + 1) → ℝ := fun x =>
      open scoped Classical in if hx : x ∈ range g then
        fun i => ((1 / 2 + (hh.symm ⟨x, hx⟩).1 i) + (j i : ℕ)) / lam else 0 with hs
    refine ⟨s, ?_, ?_⟩
    · rw [← hrg]
      refine continuousOn_iff_continuous_domRestrict.2 ?_
      have e : (range g).domRestrict s = fun x => fun i =>
          ((1 / 2 + (hh.symm x).1 i) + (j i : ℕ)) / (lam : ℝ) := by
        funext x
        exact dite_eq_left x.2
      rw [e]
      exact continuous_pi fun i => ((continuous_const.add ((continuous_apply i).comp
        (continuous_subtype_val.comp hh.symm.continuous))).add continuous_const).div_const _
    · intro x hx
      rw [← hrg] at hx
      have e : s x = fun i => ((1 / 2 + (hh.symm ⟨x, hx⟩).1 i) + (j i : ℕ)) / (lam : ℝ) :=
        dite_eq_left hx
      rw [e]
      exact congrArg Subtype.val (hh.apply_symm_apply ⟨x, hx⟩)
  set E : (Fin (m + 1) → Fin lam) → End ι S := fun j =>
    { core := core j
      map := J j
      embedding := hJs j
      not_mem_core := hnot j
      isPreconnected_core := (convex_closedBall _ _).isPreconnected.image _ (hgjc j).continuousOn
      isCompact_hull := hhull j
      isOpen_deep := hdeep j
      exists_section := hsec j } with hE
  have hregion : ∀ j, (E j).region ⊆ gj j '' box := by
    rintro j x (⟨v, hv, rfl⟩ | ⟨p, rfl⟩)
    · exact ⟨v, (hboxm v).2 ((mem_closedBall_zero_iff.1 hv).trans_lt ha2), rfl⟩
    · exact ⟨κ p, (hboxm _).2 (hκ2 p), rfl⟩
  refine ⟨PO, inferInstance, csP, mfP, inferInstance, ι, hιo, f, hfd, S, E, ?_, ?_, ?_, ?_⟩
  · intro j j' hjj
    refine (disjoint_left.2 fun x hx hx' => ?_).mono (hregion j) (hregion j')
    obtain ⟨v, hv, rfl⟩ := hx
    obtain ⟨v', hv', e⟩ := hx'
    exact hjj (hsame j j' v v' ((hboxm _).1 hv) ((hboxm _).1 hv') e.symm).1
  · intro t ht
    have h1 : ρ (μ t) ≤ a := not_lt.1 fun h => ht ⟨⟨t, h⟩, rfl⟩
    set w := liftCube t with hw
    have hw0 : ∀ i, 0 ≤ (lam : ℝ) * w i := fun i =>
      mul_nonneg hlam0.le (liftCube_mem t i).1
    have hjlt : ∀ i, ⌊(lam : ℝ) * w i⌋₊ < lam := fun i => by
      rw [Nat.floor_lt (hw0 i)]
      exact mul_lt_of_lt_one_right hlam0 (liftCube_mem t i).2
    set j : Fin (m + 1) → Fin lam := fun i => ⟨⌊(lam : ℝ) * w i⌋₊, hjlt i⟩ with hj
    set v : Fin (m + 1) → ℝ := fun i => Int.fract ((lam : ℝ) * w i) - 1 / 2 with hv
    have hfr : half + v = fun i => Int.fract ((lam : ℝ) * w i) := funext fun i => by
      change 1 / 2 + (Int.fract ((lam : ℝ) * w i) - 1 / 2) = _
      ring
    have hfloor : ∀ i, ((j i : ℕ) : ℝ) + Int.fract ((lam : ℝ) * w i) = (lam : ℝ) * w i := by
      intro i
      change ((⌊(lam : ℝ) * w i⌋₊ : ℕ) : ℝ) + _ = _
      rw [natCast_floor_eq_intCast_floor (hw0 i)]
      exact Int.floor_add_fract _
    have hgt : gj j v = t := by
      rw [← torusProjection_liftCube t]
      refine congrArg (torusProjection (m + 1)) (funext fun i => ?_)
      change ((1 / 2 + (Int.fract ((lam : ℝ) * w i) - 1 / 2)) + ((j i : ℕ) : ℝ)) / lam = w i
      rw [div_eq_iff hlam0.ne', mul_comm (w i)]
      linarith [hfloor i]
    have hμt : μ t = torusProjection (m + 1) (half + v) := by rw [← hgt, hμg]
    have hfri : ∀ i, (half + v) i ∈ Ico (0 : ℝ) 1 := fun i => by
      rw [hfr]
      exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hvn : ‖v‖ ≤ a := by
      rw [hμt, hρl, liftCube_torusProjection hfri, add_sub_cancel_left] at h1
      exact h1
    exact ⟨j, v, mem_closedBall_zero_iff.2 hvn, hgt⟩
  · intro j j' d r
    have e : (E j).jet f d = (E j').jet f d := funext fun p => by
      change f (J j (d p.1, p.2)) = f (J j' (d p.1, p.2))
      rw [hfJ, hfJ]
    unfold End.jetDet
    rw [e]
  · intro p x hx
    have hμx : μ p.1 = torusProjection (m + 1) ((lam : ℝ) • x) := by
      rw [show p.1 = torusProjection (m + 1) x from hx.symm]
      funext i
      change lam • ((x i : ℝ) : UnitAddCircle) = (((lam : ℝ) * x i : ℝ) : UnitAddCircle)
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    refine ⟨hnear _ p.2 _ hμx.symm, ?_⟩
    change f₀ (μ p.1) = _
    rw [hμx, hf₀q]

end Novikov.Cap
