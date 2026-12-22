module

public import Novikov.SmoothCobordism.HandleHomology.Modify
public import Novikov.LefschetzDuality.Euclid
public import Novikov.IntegralEuclideanLocalHomology

@[expose] public section

noncomputable section

open Set Function Topology unitInterval
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.SmoothCobordism.HandleHomology

theorem lt_add_bump {ε s : ℝ} (hε : 0 < ε) (hs : 0 ≤ s) : ε < s + bump ε s := by
  have h : Monotone fun t => t + bump ε t := by
    refine monotone_of_hasDerivAt_nonneg (fun t => (hasDerivAt_id t).add (hasDerivAt_bump ε t))
      fun t => ?_
    have := slope_le ε t
    change (0 : ℝ) ≤ 1 + -slope ε t
    linarith
  have h' := h hs
  simp only [zero_add] at h'
  exact (lt_bump_zero hε).trans_le h'

theorem monotone_sub_bump (ε s : ℝ) : Monotone fun w => w - bump ε (s + 2 * w) := by
  refine monotone_of_hasDerivAt_nonneg
    (f' := fun w => 1 - -slope ε (s + 2 * w) * 2) (fun w => ?_) fun w => ?_
  · have h : HasDerivAt (fun w => s + 2 * w) 2 w := by
      simpa using ((hasDerivAt_id w).const_mul 2).const_add s
    have h' : HasDerivAt (fun w => bump ε (s + 2 * w)) (-slope ε (s + 2 * w) * 2) w := by
      have := (hasDerivAt_bump ε (s + 2 * w)).comp w h
      exact this
    exact (hasDerivAt_id w).sub h'
  · have := slope_nonneg ε (s + 2 * w)
    change (0 : ℝ) ≤ 1 - -slope ε (s + 2 * w) * 2
    linarith

section Model

variable (k l : ℕ) (ε : ℝ)

def modelTotal : Set (Model k l) :=
  {z | radius z < 2 * ε ∧ ‖z.2‖ ^ 2 - ‖z.1‖ ^ 2 - bump ε (radius z) < -ε}

def modelSub : Set (modelTotal k l ε) := {z | ‖z.1.2‖ ^ 2 - ‖z.1.1‖ ^ 2 < -ε}

def ball : Set (EuclideanSpace ℝ (Fin l)) := {u | ‖u‖ ^ 2 < 2 * ε}

def annulus : Set (ball l ε) := {u | ε < ‖u.1‖ ^ 2}

def punctured : Set (ball l ε) := {u | u.1 ≠ 0}

variable {k l ε}

theorem mem_modelTotal_left (hε : 0 < ε) (u : ball l ε) :
    ((u.1, 0) : Model k l) ∈ modelTotal k l ε := by
  have hr : radius ((u.1, 0) : Model k l) = ‖u.1‖ ^ 2 := by simp [radius]
  refine ⟨hr.trans_lt u.2, ?_⟩
  have := lt_add_bump hε (sq_nonneg ‖u.1‖)
  simp only [hr, norm_zero]
  linarith

theorem mem_ball_of_mem_modelTotal {z : Model k l} (hz : z ∈ modelTotal k l ε) :
    z.1 ∈ ball l ε :=
  lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hz.1

theorem mem_modelTotal_smul {z : Model k l} (hz : z ∈ modelTotal k l ε) (t : I) :
    ((z.1, (t : ℝ) • z.2) : Model k l) ∈ modelTotal k l ε ∧
      ‖(t : ℝ) • z.2‖ ^ 2 ≤ ‖z.2‖ ^ 2 := by
  have h : ‖(t : ℝ) • z.2‖ ^ 2 ≤ ‖z.2‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg t.2.1]
    exact pow_le_pow_left₀ (mul_nonneg t.2.1 (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _) t.2.2) 2
  refine ⟨⟨?_, ?_⟩, h⟩
  · refine lt_of_le_of_lt ?_ hz.1
    unfold radius
    exact add_le_add_right (mul_le_mul_of_nonneg_left h zero_le_two) _
  · have hm := monotone_sub_bump ε (‖z.1‖ ^ 2) h
    have h₂ := hz.2
    unfold radius at h₂ ⊢
    simp only at hm ⊢
    linarith

variable (k l)

def modelInclusion (hε : 0 < ε) : C(ball l ε, modelTotal k l ε) :=
  ⟨fun u => ⟨(u.1, 0), mem_modelTotal_left hε u⟩,
    (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩

theorem quasiIso_model (hε : 0 < ε) :
    ∃ h : MapsTo (modelInclusion k l hε) (annulus l ε) (modelSub k l ε),
      (Relative.inducedMap ℤ (annulus l ε) (modelSub k l ε) (modelInclusion k l hε) h).QuasiIso := by
  set f := modelInclusion k l hε with hfdef
  let g : C(modelTotal k l ε, ball l ε) :=
    ⟨fun z => ⟨z.1.1, mem_ball_of_mem_modelTotal z.2⟩,
      (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩
  have hf : MapsTo f (annulus l ε) (modelSub k l ε) := fun u hu => by
    change ‖(0 : EuclideanSpace ℝ (Fin (k + 2 - l)))‖ ^ 2 - ‖u.1‖ ^ 2 < -ε
    change ε < ‖u.1‖ ^ 2 at hu
    rw [norm_zero]
    linarith
  have hg : MapsTo g (modelSub k l ε) (annulus l ε) := fun z hz => by
    change ‖z.1.2‖ ^ 2 - ‖z.1.1‖ ^ 2 < -ε at hz
    change ε < ‖z.1.1‖ ^ 2
    have := sq_nonneg ‖z.1.2‖
    linarith
  let H : C(I × modelTotal k l ε, modelTotal k l ε) :=
    ⟨fun p => ⟨(p.2.1.1, (p.1 : ℝ) • p.2.1.2), (mem_modelTotal_smul p.2.2 p.1).1⟩,
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
        ((continuous_subtype_val.comp continuous_fst).smul
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))).subtype_mk _⟩
  have hgf : g.comp f = .id _ := ContinuousMap.ext fun u => rfl
  have h0 (z) : H (0, z) = f (g z) := Subtype.ext (Prod.ext rfl (zero_smul ℝ z.1.2))
  have h1 (z) : H (1, z) = z := Subtype.ext (Prod.ext rfl (one_smul ℝ z.1.2))
  have hHA (t : I) (z) (hz : z ∈ modelSub k l ε) : H (t, z) ∈ modelSub k l ε := by
    change ‖(t : ℝ) • z.1.2‖ ^ 2 - ‖z.1.1‖ ^ 2 < -ε
    change ‖z.1.2‖ ^ 2 - ‖z.1.1‖ ^ 2 < -ε at hz
    have := (mem_modelTotal_smul z.2 t).2
    linarith
  refine ⟨hf, Relative.quasiIso_of_pair ℤ _ _ f hf ?_ ?_⟩
  · refine Homology.quasiIso_of_homotopy_inverse ℤ f g (hgf ▸ ContinuousMap.Homotopic.refl _) ?_
    exact ⟨{ toContinuousMap := H, map_zero_left := h0, map_one_left := h1 }⟩
  · refine Homology.quasiIso_of_homotopy_inverse ℤ _ (Relative.restrictMap _ _ g hg) ?_ ?_
    · exact (ContinuousMap.ext fun u => Subtype.ext (Subtype.ext rfl) :
        (Relative.restrictMap _ _ g hg).comp (Relative.restrictMap _ _ f hf) = .id _) ▸
          ContinuousMap.Homotopic.refl _
    · exact ⟨{ toFun := fun p => ⟨H (p.1, p.2.1), hHA _ _ p.2.2⟩
               continuous_toFun := (H.continuous.comp (continuous_fst.prodMk
                 (continuous_subtype_val.comp continuous_snd))).subtype_mk _
               map_zero_left := fun z => Subtype.ext (h0 z.1)
               map_one_left := fun z => Subtype.ext (h1 z.1) }⟩

theorem quasiIso_annulus (hε : 0 < ε) :
    ∃ h : MapsTo (ContinuousMap.id (ball l ε)) (annulus l ε) (punctured l ε),
      (Relative.inducedMap ℤ (annulus l ε) (punctured l ε) (ContinuousMap.id _) h).QuasiIso := by
  have h : MapsTo (ContinuousMap.id (ball l ε)) (annulus l ε) (punctured l ε) := fun u hu h0 => by
    change ε < ‖u.1‖ ^ 2 at hu
    rw [show u.1 = 0 from h0, norm_zero] at hu
    linarith
  refine ⟨h, Relative.quasiIso_of_pair ℤ _ _ _ h ?_ ?_⟩
  · exact Homology.quasiIso_of_homotopy_inverse ℤ _ (ContinuousMap.id _)
      (ContinuousMap.Homotopic.refl _) (ContinuousMap.Homotopic.refl _)
  set ρ : ℝ := √(3 * ε / 2) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (by linarith)
  have hρ2 : ρ ^ 2 = 3 * ε / 2 := Real.sq_sqrt (by linarith)
  have hn (s : ℝ) (hs : 0 < s) (hs2 : s ^ 2 < 2 * ε) (t : I) :
      0 < (1 - (t : ℝ)) * ρ + t * s ∧ ((1 - (t : ℝ)) * ρ + t * s) ^ 2 < 2 * ε ∧
        (ε < s ^ 2 → ε < ((1 - (t : ℝ)) * ρ + t * s) ^ 2) := by
    have h0 := t.2.1
    have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
    set a := √(2 * ε) with ha
    set b := √ε with hb
    have ha2 : a ^ 2 = 2 * ε := Real.sq_sqrt (by linarith)
    have hb2 : b ^ 2 = ε := Real.sq_sqrt hε.le
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have hb0 : 0 ≤ b := Real.sqrt_nonneg _
    have hsa : s < a := lt_of_pow_lt_pow_left₀ 2 ha0 (ha2 ▸ hs2)
    have hρa : ρ < a := lt_of_pow_lt_pow_left₀ 2 ha0 (by rw [hρ2, ha2]; linarith)
    have hbρ : b < ρ := lt_of_pow_lt_pow_left₀ 2 hρ0.le (by rw [hρ2, hb2]; linarith)
    have hconv (u v w : ℝ) (hu : w < u) (hv : w < v) :
        w < (1 - (t : ℝ)) * u + t * v := by
      rcases eq_or_lt_of_le h0 with h | h
      · rw [← h]; linarith
      · nlinarith
    have hpos : 0 < (1 - (t : ℝ)) * ρ + t * s := hconv _ _ _ hρ0 hs
    have hlt : (1 - (t : ℝ)) * ρ + t * s < a := by
      have := hconv (-ρ) (-s) (-a) (neg_lt_neg hρa) (neg_lt_neg hsa)
      linarith
    refine ⟨hpos, ha2 ▸ pow_lt_pow_left₀ hlt hpos.le two_ne_zero, fun hs' => ?_⟩
    have hbs : b < s := lt_of_pow_lt_pow_left₀ 2 hs.le (hb2.symm ▸ hs')
    exact hb2 ▸ pow_lt_pow_left₀ (hconv _ _ _ hbρ hbs) hb0 two_ne_zero
  let γ (t : I) (u : EuclideanSpace ℝ (Fin l)) : EuclideanSpace ℝ (Fin l) :=
    (((1 - (t : ℝ)) * ρ + t * ‖u‖) / ‖u‖) • u
  have hγ (t : I) (u : punctured l ε) : ‖γ t u.1.1‖ = (1 - (t : ℝ)) * ρ + t * ‖u.1.1‖ := by
    have hs : 0 < ‖u.1.1‖ := norm_pos_iff.2 u.2
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hn _ hs u.1.2 t).1.le hs.le),
      div_mul_cancel₀ _ hs.ne']
  have hmem (t : I) (u : punctured l ε) : γ t u.1.1 ∈ ball l ε := by
    change ‖γ t u.1.1‖ ^ 2 < 2 * ε
    rw [hγ]
    exact (hn _ (norm_pos_iff.2 u.2) u.1.2 t).2.1
  have hγ0 (t : I) (u : punctured l ε) : (⟨γ t u.1.1, hmem t u⟩ : ball l ε) ∈ punctured l ε := by
    change γ t u.1.1 ≠ 0
    rw [← norm_pos_iff, hγ]
    exact (hn _ (norm_pos_iff.2 u.2) u.1.2 t).1
  have hγA (u : punctured l ε) : (⟨γ 0 u.1.1, hmem 0 u⟩ : ball l ε) ∈ annulus l ε := by
    change ε < ‖γ 0 u.1.1‖ ^ 2
    rw [hγ, Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero, hρ2]
    linarith
  have hγc : Continuous fun p : I × punctured l ε => γ p.1 p.2.1.1 := by
    have hv : Continuous fun p : I × punctured l ε => p.2.1.1 :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
    have ht : Continuous fun p : I × punctured l ε => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact (((((continuous_const.sub ht).mul continuous_const).add (ht.mul hv.norm)).div hv.norm
      fun p => (norm_pos_iff.2 p.2.2).ne').smul hv)
  let g : C(punctured l ε, annulus l ε) :=
    ⟨fun u => ⟨⟨γ 0 u.1.1, hmem 0 u⟩, hγA u⟩,
      ((hγc.comp (continuous_const.prodMk continuous_id)).subtype_mk _).subtype_mk _⟩
  have hγ1 (u : punctured l ε) : γ 1 u.1.1 = u.1.1 := by
    have hs : ‖u.1.1‖ ≠ 0 := norm_ne_zero_iff.2 u.2
    change (((1 - ((1 : I) : ℝ)) * ρ + ((1 : I) : ℝ) * ‖u.1.1‖) / ‖u.1.1‖) • u.1.1 = u.1.1
    rw [Icc.coe_one, sub_self, zero_mul, zero_add, one_mul, div_self hs, one_smul]
  refine Homology.quasiIso_of_homotopy_inverse ℤ _ g ?_ ?_
  · have hA (t : I) (u : annulus l ε) :
        ε < ‖γ t u.1.1‖ ^ 2 := by
      have hu : u.1 ∈ punctured l ε := h u.2
      rw [hγ t ⟨u.1, hu⟩]
      exact (hn _ (norm_pos_iff.2 hu) u.1.2 t).2.2 u.2
    refine ⟨{ toFun := fun p => ⟨⟨γ p.1 p.2.1.1, hmem p.1 ⟨p.2.1, h p.2.2⟩⟩, hA _ _⟩
              continuous_toFun := ((hγc.comp (continuous_fst.prodMk
                (((continuous_subtype_val.comp continuous_snd)).subtype_mk
                  fun p => h p.2.2))).subtype_mk _).subtype_mk _
              map_zero_left := fun u => rfl
              map_one_left := fun u => Subtype.ext (Subtype.ext (hγ1 ⟨u.1, h u.2⟩)) }⟩
  · exact ⟨{ toFun := fun p => ⟨⟨γ p.1 p.2.1.1, hmem p.1 p.2⟩, hγ0 p.1 p.2⟩
             continuous_toFun := (hγc.subtype_mk _).subtype_mk _
             map_zero_left := fun u => rfl
             map_one_left := fun u => Subtype.ext (Subtype.ext (hγ1 u)) }⟩

def modelHomologyEquiv (hε : 0 < ε) (n : ℕ) :
    Relative.Homology ℤ (modelSub k l ε) n ≃ₗ[ℤ]
      Relative.Homology ℤ ({0}ᶜ : Set (Fin l → ℝ)) n := by
  have h₁ := quasiIso_model k l hε
  have h₂ := quasiIso_annulus l hε
  let e : EuclideanSpace ℝ (Fin l) ≃ₜ (Fin l → ℝ) :=
    (EuclideanSpace.equiv (Fin l) ℝ).toHomeomorph
  let i : C(ball l ε, EuclideanSpace ℝ (Fin l)) := ⟨Subtype.val, continuous_subtype_val⟩
  have hi : IsOpenEmbedding i :=
    (isOpen_lt (continuous_norm.pow 2) continuous_const : IsOpen (ball l ε)).isOpenEmbedding_subtypeVal
  have hcover : range i ∪ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin l))) = univ := by
    refine eq_univ_of_forall fun u => ?_
    by_cases hu : u = 0
    · refine Or.inl ⟨⟨u, ?_⟩, rfl⟩
      change ‖u‖ ^ 2 < 2 * ε
      rw [hu, norm_zero]
      linarith
    · exact Or.inr hu
  have h₃ := Relative.excision ℤ i (isOpen_compl_singleton (x := (0 : EuclideanSpace ℝ (Fin l))))
    hi hcover
  have he : e ⁻¹' ({0}ᶜ : Set (Fin l → ℝ)) = ({0}ᶜ : Set (EuclideanSpace ℝ (Fin l))) := by
    ext u
    exact not_congr ((EuclideanSpace.equiv (Fin l) ℝ).map_eq_zero_iff)
  have h₄ : ∀ (U : Set (EuclideanSpace ℝ (Fin l))), e ⁻¹' ({0}ᶜ : Set (Fin l → ℝ)) = U →
      ∀ hU : MapsTo e U ({0}ᶜ : Set (Fin l → ℝ)),
        (Relative.inducedMap ℤ U ({0}ᶜ : Set (Fin l → ℝ)) e hU).QuasiIso := by
    rintro _ rfl _
    exact Relative.quasiIso_homeomorph ℤ ({0}ᶜ : Set (Fin l → ℝ)) e isOpen_compl_singleton
  have h₄' := h₄ _ he fun u hu => by rwa [← he] at hu
  exact ((LinearEquiv.ofBijective _ (h₁.choose_spec n)).symm.trans
    (LinearEquiv.ofBijective _ (h₂.choose_spec n))).trans
      ((LinearEquiv.ofBijective _ (h₃ n)).trans (LinearEquiv.ofBijective _ (h₄' n)))

theorem subsingleton_model (hε : 0 < ε) {n : ℕ} (hn : n ≠ l) :
    Subsingleton (Relative.Homology ℤ (modelSub k l ε) n) :=
  have := Novikov.LefschetzDuality.subsingleton_localHomology l n hn
  (modelHomologyEquiv k l hε n).injective.subsingleton

theorem nonempty_modelHomologyEquiv (hε : 0 < ε) (hl : 2 ≤ l) :
    Nonempty (Relative.Homology ℤ (modelSub k l ε) l ≃ₗ[ℤ] ℤ) := by
  obtain ⟨d, rfl⟩ : ∃ d, l = d + 2 := ⟨l - 2, by omega⟩
  exact ⟨(modelHomologyEquiv k (d + 2) hε (d + 2)).trans (Novikov.oaiLocalEuclideanTopEquiv ℤ d)⟩

end Model

end Novikov.SmoothCobordism.HandleHomology
