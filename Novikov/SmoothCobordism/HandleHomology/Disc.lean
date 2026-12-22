module

public import Novikov.SmoothCobordism.HandleHomology
public import Novikov.SmoothCobordism.Slide.Ordered
import Novikov.SmoothCobordism.Slide.Orbit

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.HandleHomology

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField

universe u v

abbrev Disc (l : ℕ) := Metric.closedBall (0 : EuclideanSpace ℝ (Fin l)) 1

def discSphere (l : ℕ) : Set (Disc l) := {z | ‖z.1‖ = 1}

def discScale {l : ℕ} {ε ρ : ℝ} (hρ : ρ ^ 2 = 3 * ε / 2) (hε : 0 < ε) :
    C(Disc l, ball l ε) :=
  ⟨fun z => ⟨ρ • z.1, by
    have hz : ‖z.1‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    change ‖ρ • z.1‖ ^ 2 < 2 * ε
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hρ]
    have : ‖z.1‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
    nlinarith⟩,
    (continuous_subtype_val.const_smul ρ).subtype_mk _⟩

theorem mapsTo_discScale {l : ℕ} {ε ρ : ℝ} (hρ : ρ ^ 2 = 3 * ε / 2) (hε : 0 < ε) :
    MapsTo (discScale (l := l) hρ hε) (discSphere l) (annulus l ε) := fun z (hz : ‖z.1‖ = 1) => by
  change ε < ‖ρ • z.1‖ ^ 2
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hρ, hz]
  linarith

theorem convex_ball_model (l : ℕ) (ε : ℝ) : Convex ℝ (ball l ε) := by
  have h := ((convexOn_norm (convex_univ (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin l)))).pow
    (fun _ _ => norm_nonneg _) 2).convex_lt (2 * ε)
  simpa [ball] using h

theorem homotopic_of_convex {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] {s : Set E} (hs : Convex ℝ s) (f g : C(X, s)) : f.Homotopic g := by
  refine ⟨{ toFun := fun p => ⟨(1 - (p.1 : ℝ)) • (f p.2).1 + (p.1 : ℝ) • (g p.2).1,
              hs (f p.2).2 (g p.2).2 (sub_nonneg.2 p.1.2.2) p.1.2.1 (sub_add_cancel 1 _)⟩
            continuous_toFun := ?_
            map_zero_left := fun x => Subtype.ext (by simp)
            map_one_left := fun x => Subtype.ext (by simp) }⟩
  have h₁ : Continuous fun p : unitInterval × X => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  exact (((continuous_const.sub h₁).smul (continuous_subtype_val.comp
    (f.continuous.comp continuous_snd))).add (h₁.smul (continuous_subtype_val.comp
      (g.continuous.comp continuous_snd)))).subtype_mk _

theorem quasiIso_discScale (l : ℕ) {ε ρ : ℝ} (hρ : ρ ^ 2 = 3 * ε / 2) (hρ0 : 0 < ρ)
    (hε : 0 < ε) :
    (Relative.inducedMap ℤ (discSphere l) (annulus l ε) (discScale hρ hε)
      (mapsTo_discScale hρ hε)).QuasiIso := by
  have hnorm (u : annulus l ε) : 0 < ‖u.1.1‖ := by
    have h : ε < ‖u.1.1‖ ^ 2 := u.2
    refine (norm_nonneg _).lt_of_ne fun h0 => ?_
    rw [← h0] at h
    linarith
  have h0 : (0 : EuclideanSpace ℝ (Fin l)) ∈ Metric.closedBall 0 1 := by simp
  have hg : Continuous fun u : ball l ε => (‖u.1‖ ^ 2 / (2 * ε)) := by
    exact ((continuous_norm.comp continuous_subtype_val).pow 2).div_const _
  let back : C(ball l ε, Disc l) := ContinuousMap.const _ ⟨0, h0⟩
  refine Relative.quasiIso_of_pair ℤ _ _ _ _ ?_ ?_
  · exact Homology.quasiIso_of_homotopy_inverse ℤ _ back
      (homotopic_of_convex (convex_closedBall _ _) _ _)
      (homotopic_of_convex (convex_ball_model l ε) _ _)
  have hr (u : annulus l ε) : ‖(‖u.1.1‖⁻¹ • u.1.1)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hnorm u).ne']
  let r : C(annulus l ε, discSphere l) :=
    ⟨fun u => ⟨⟨‖u.1.1‖⁻¹ • u.1.1, mem_closedBall_zero_iff.2 (hr u).le⟩, hr u⟩,
      (((continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val)).inv₀
        fun u => (hnorm u).ne').smul
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _ |>.subtype_mk _⟩
  refine Homology.quasiIso_of_homotopy_inverse ℤ _ r ?_ ?_
  · have e : r.comp (Relative.restrictMap _ _ (discScale hρ hε) (mapsTo_discScale hρ hε)) =
        ContinuousMap.id _ := by
      refine ContinuousMap.ext fun z => Subtype.ext (Subtype.ext ?_)
      have hz : ‖z.1.1‖ = 1 := z.2
      change ‖ρ • z.1.1‖⁻¹ • ρ • z.1.1 = z.1.1
      rw [norm_smul, Real.norm_of_nonneg hρ0.le, hz, mul_one, smul_smul,
        inv_mul_cancel₀ hρ0.ne', one_smul]
    exact e ▸ ContinuousMap.Homotopic.refl _
  have hpos (t : unitInterval) (u : annulus l ε) :
      0 < (1 - (t : ℝ)) * (ρ / ‖u.1.1‖) + t := by
    have h₁ : 0 < ρ / ‖u.1.1‖ := div_pos hρ0 (hnorm u)
    rcases eq_or_lt_of_le t.2.1 with h | h
    · rw [← h]
      simpa using h₁
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 t.2.2) h₁.le) h
  have hn (t : unitInterval) (u : annulus l ε) :
      ‖((1 - (t : ℝ)) * (ρ / ‖u.1.1‖) + t) • u.1.1‖ = (1 - t) * ρ + t * ‖u.1.1‖ := by
    rw [norm_smul, Real.norm_of_nonneg (hpos t u).le, add_mul, mul_assoc,
      div_mul_cancel₀ _ (hnorm u).ne']
  have hmem (t : unitInterval) (u : annulus l ε) :
      ε < ((1 - (t : ℝ)) * ρ + t * ‖u.1.1‖) ^ 2 ∧
        ((1 - (t : ℝ)) * ρ + t * ‖u.1.1‖) ^ 2 < 2 * ε := by
    have h₁ : √ε < ρ := by
      rw [Real.sqrt_lt' hρ0, hρ]
      linarith
    have h₂ : ρ < √(2 * ε) := by
      rw [Real.lt_sqrt hρ0.le, hρ]
      linarith
    have h₃ : √ε < ‖u.1.1‖ := by
      rw [Real.sqrt_lt' (hnorm u)]
      exact u.2
    have h₄ : ‖u.1.1‖ < √(2 * ε) := by
      rw [Real.lt_sqrt (norm_nonneg _)]
      exact u.1.2
    have hc : Convex ℝ (Ioo √ε √(2 * ε)) := convex_Ioo _ _
    have h := hc ⟨h₁, h₂⟩ ⟨h₃, h₄⟩ (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))
    simp only [smul_eq_mul] at h
    have h0 : 0 ≤ (1 - (t : ℝ)) * ρ + t * ‖u.1.1‖ :=
      (Real.sqrt_nonneg _).trans h.1.le
    exact ⟨(Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt h.1)).1 h.1,
      (Real.lt_sqrt h0).1 h.2⟩
  let H : unitInterval × annulus l ε → annulus l ε := fun p =>
    ⟨⟨((1 - (p.1 : ℝ)) * (ρ / ‖p.2.1.1‖) + p.1) • p.2.1.1, by
      change _ ^ 2 < 2 * ε
      rw [hn]
      exact (hmem _ _).2⟩, by
      change ε < ‖((1 - (p.1 : ℝ)) * (ρ / ‖p.2.1.1‖) + p.1) • p.2.1.1‖ ^ 2
      rw [hn]
      exact (hmem _ _).1⟩
  have hH : Continuous H := by
    have hv : Continuous fun p : unitInterval × annulus l ε => p.2.1.1 :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
    have ht : Continuous fun p : unitInterval × annulus l ε => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (((continuous_const.sub ht).mul (continuous_const.div hv.norm
      fun p => (hnorm p.2).ne')).add ht).smul hv
  refine ⟨{ toFun := H, continuous_toFun := hH
            map_zero_left := fun u => Subtype.ext (Subtype.ext ?_)
            map_one_left := fun u => Subtype.ext (Subtype.ext ?_) }⟩
  · change ((1 - ((0 : unitInterval) : ℝ)) * (ρ / ‖u.1.1‖) + ((0 : unitInterval) : ℝ)) • u.1.1 =
      ρ • ‖u.1.1‖⁻¹ • u.1.1
    rw [Set.Icc.coe_zero, sub_zero, one_mul, add_zero, smul_smul, div_eq_mul_inv]
  · change ((1 - ((1 : unitInterval) : ℝ)) * (ρ / ‖u.1.1‖) + ((1 : unitInterval) : ℝ)) • u.1.1 =
      u.1.1
    rw [Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_smul]

theorem nonempty_discHomologyEquiv (l : ℕ) (hl : 2 ≤ l) :
    Nonempty (Relative.Homology ℤ (discSphere l) l ≃ₗ[ℤ] ℤ) := by
  have hρ : √(3 / 2) ^ 2 = 3 * (1 : ℝ) / 2 := by
    rw [Real.sq_sqrt (by norm_num), mul_one]
  have h := quasiIso_discScale l hρ (Real.sqrt_pos.2 (by norm_num)) one_pos
  obtain ⟨e⟩ := nonempty_modelHomologyEquiv 0 l one_pos hl
  obtain ⟨_, hm⟩ := quasiIso_model 0 l one_pos
  exact ⟨((LinearEquiv.ofBijective _ (h l)).trans (LinearEquiv.ofBijective _ (hm l))).trans e⟩

def discClass (l : ℕ) (hl : 2 ≤ l) : Relative.Homology ℤ (discSphere l) l :=
  (Classical.choice (nonempty_discHomologyEquiv l hl)).symm 1

theorem symm_trans_symm_apply {R M N P : Type*} [CommSemiring R] [AddCommMonoid M]
    [AddCommMonoid N] [AddCommMonoid P] [Module R M] [Module R N] [Module R P] (A : M ≃ₗ[R] N)
    (B : M ≃ₗ[R] P) (x : P) : (A.symm.trans B).symm x = A (B.symm x) := rfl

theorem relative_self {X : Type u} [TopologicalSpace X] {A : Set X} (h : MapsTo (ContinuousMap.id X) A A)
    (n : ℕ) : (Relative.inducedMap ℤ A A (ContinuousMap.id X) h).homologyMap n = LinearMap.id := by
  have e : Relative.inducedMap ℤ A A (ContinuousMap.id X) h = ChainMap.id _ := by
    apply ChainMap.ext
    funext m
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact congrArg Submodule.Quotient.mk (push_id ℤ m y)
  rw [e, ChainMap.homologyMap_id]

theorem relative_congr {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X}
    {B : Set Y} {f g : C(X, Y)} (h : f = g) (hf : MapsTo f A B) (hg : MapsTo g A B) (n : ℕ) :
    (Relative.inducedMap ℤ A B f hf).homologyMap n =
      (Relative.inducedMap ℤ A B g hg).homologyMap n := by
  subst h
  rfl

theorem relative_apply_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {U : Set X} {V : Set Y} {W : Set Z} (f : C(X, Y)) (g : C(Y, Z))
    (k : C(X, Z)) (e : g.comp f = k) (hf : MapsTo f U V) (hg : MapsTo g V W) (hk : MapsTo k U W)
    (n : ℕ) (x : (Relative.complex ℤ U).Homology n) :
    (Relative.inducedMap ℤ V W g hg).homologyMap n
        ((Relative.inducedMap ℤ U V f hf).homologyMap n x) =
      (Relative.inducedMap ℤ U W k hk).homologyMap n x := by
  subst e
  exact (LinearMap.congr_fun (relative_comp f g hf hg hk n) x).symm

theorem relative_eq_of_homotopy {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} {f g : C(X, Y)} (H : ContinuousMap.Homotopy f g)
    (hH : ∀ t, ∀ x ∈ A, H (t, x) ∈ B) (hf : MapsTo f A B) (hg : MapsTo g A B) (n : ℕ) :
    (Relative.inducedMap ℤ A B f hf).homologyMap n =
      (Relative.inducedMap ℤ A B g hg).homologyMap n := by
  set A' : Set (unitInterval × X) := Prod.snd ⁻¹' A with hA'
  let pr : C(unitInterval × X, X) := ContinuousMap.snd
  let sl (t : unitInterval) : C(X, unitInterval × X) :=
    (ContinuousMap.const X t).prodMk (ContinuousMap.id X)
  have hpr : MapsTo pr A' A := fun _ h => h
  have hsl (t : unitInterval) : MapsTo (sl t) A A' := fun _ h => h
  have hHm : MapsTo H.toContinuousMap A' B := fun z hz => hH z.1 z.2 hz
  have hdef : ((sl 0).comp pr).Homotopic (ContinuousMap.id _) := by
    refine ⟨{ toFun := fun z => (z.1 * z.2.1, z.2.2)
              continuous_toFun := ((continuous_fst.mul (continuous_fst.comp continuous_snd)).prodMk
                (continuous_snd.comp continuous_snd))
              map_zero_left := fun z => Prod.ext (zero_mul _) rfl
              map_one_left := fun z => Prod.ext (one_mul _) rfl }⟩
  have hqi : (Relative.inducedMap ℤ A' A pr hpr).QuasiIso := by
    refine Relative.quasiIso_of_pair ℤ A' A pr hpr ?_ ?_
    · exact Homology.quasiIso_of_homotopy_inverse ℤ pr (sl 0) hdef
        (ContinuousMap.Homotopic.refl _)
    refine Homology.quasiIso_of_homotopy_inverse ℤ _ (Relative.restrictMap A A' (sl 0) (hsl 0)) ?_
      (ContinuousMap.Homotopic.refl _)
    refine ⟨{ toFun := fun z => ⟨(z.1 * z.2.1.1, z.2.1.2), z.2.2⟩
              continuous_toFun := ((continuous_fst.mul (continuous_fst.comp
                (continuous_subtype_val.comp continuous_snd))).prodMk
                (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _
              map_zero_left := fun z => Subtype.ext (Prod.ext (zero_mul _) rfl)
              map_one_left := fun z => Subtype.ext (Prod.ext (one_mul _) rfl) }⟩
  have hsec (t : unitInterval) : (Relative.inducedMap ℤ A' A pr hpr).homologyMap n ∘ₗ
      (Relative.inducedMap ℤ A A' (sl t) (hsl t)).homologyMap n = LinearMap.id :=
    (relative_comp (sl t) pr (hsl t) hpr (fun _ h => h) n).symm.trans (relative_self _ n)
  have heq : (Relative.inducedMap ℤ A A' (sl 0) (hsl 0)).homologyMap n =
      (Relative.inducedMap ℤ A A' (sl 1) (hsl 1)).homologyMap n := by
    refine LinearMap.ext fun x => (hqi n).injective ?_
    exact (LinearMap.congr_fun (hsec 0) x).trans (LinearMap.congr_fun (hsec 1) x).symm
  have key (t : unitInterval) (f' : C(X, Y)) (h' : MapsTo f' A B)
      (e : f' = H.toContinuousMap.comp (sl t)) :
      (Relative.inducedMap ℤ A B f' h').homologyMap n =
        (Relative.inducedMap ℤ A' B H.toContinuousMap hHm).homologyMap n ∘ₗ
          (Relative.inducedMap ℤ A A' (sl t) (hsl t)).homologyMap n := by
    subst e
    exact relative_comp (sl t) H.toContinuousMap (hsl t) hHm h' n
  rw [key 0 f hf (ContinuousMap.ext fun x => (H.apply_zero x).symm),
    key 1 g hg (ContinuousMap.ext fun x => (H.apply_one x).symm), heq]

theorem relative_eq_zero {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X}
    {B : Set Y} (f : C(X, Y)) (hf : MapsTo f A B) (h : ∀ x, f x ∈ B) (n : ℕ) :
    (Relative.inducedMap ℤ A B f hf).homologyMap n = 0 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨c, hc, rfl⟩ := (Relative.complex ℤ A).exists_representative n x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have e : (Relative.inducedMap ℤ A B f hf).f n (Submodule.Quotient.mk y) = 0 := by
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    exact push_supportedIn ℤ f (A := univ) (fun z _ => h z) n (mem_supportedIn_univ y)
  exact ((Relative.complex ℤ B).cycleClass_eq_zero_iff _).2 (e ▸ zero_mem _)

theorem quasiIso_inclusion_of_deformation {X : Type u} [TopologicalSpace X] (A : Set X)
    (H : C(unitInterval × X, X)) (H0 : ∀ x, H (0, x) = x) (hA : ∀ s, ∀ x ∈ A, H (s, x) ∈ A)
    (H1 : ∀ x, H (1, x) ∈ A) :
    (OAI.Topology.SingularHomology.inducedMap ℤ
      (ContinuousMap.mk (Subtype.val : A → X) continuous_subtype_val)).QuasiIso := by
  let g : C(X, A) := ⟨fun x => ⟨H (1, x), H1 x⟩,
    (H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  refine Homology.quasiIso_of_homotopy_inverse ℤ _ g ?_ ?_
  · refine ContinuousMap.Homotopic.symm ⟨?_⟩
    exact
      { toFun := fun z => ⟨H (z.1, z.2.1), hA _ _ z.2.2⟩
        continuous_toFun := (H.continuous.comp (continuous_fst.prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _
        map_zero_left := fun x => Subtype.ext (H0 x.1)
        map_one_left := fun _ => rfl }
  · refine ContinuousMap.Homotopic.symm ⟨?_⟩
    exact
      { toContinuousMap := H
        map_zero_left := H0
        map_one_left := fun _ => rfl }

def normalModel (k l : ℕ) (ε : ℝ) : Set (Model k l) :=
  {z | radius z < 2 * ε ∧ ‖z.2‖ ^ 2 - ‖z.1‖ ^ 2 < ε}

def normalPunctured (k l : ℕ) (ε : ℝ) : Set (normalModel k l ε) := {z | z.1.1 ≠ 0}

def normalInclusion (k l : ℕ) {ε : ℝ} (hε : 0 < ε) : C(ball l ε, normalModel k l ε) :=
  ⟨fun u => ⟨(u.1, 0), by
    have hu : ‖u.1‖ ^ 2 < 2 * ε := u.2
    refine ⟨by simpa [radius] using hu, ?_⟩
    have := sq_nonneg ‖u.1‖
    simp only [norm_zero]
    linarith⟩, (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩

theorem quasiIso_normal (k l : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : MapsTo (normalInclusion k l hε) (punctured l ε) (normalPunctured k l ε),
      (Relative.inducedMap ℤ (punctured l ε) (normalPunctured k l ε) (normalInclusion k l hε)
        h).QuasiIso := by
  set f := normalInclusion k l hε with hfdef
  have hfst (z : normalModel k l ε) : z.1.1 ∈ ball l ε :=
    lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) z.2.1
  let g : C(normalModel k l ε, ball l ε) :=
    ⟨fun z => ⟨z.1.1, hfst z⟩, (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩
  have hf : MapsTo f (punctured l ε) (normalPunctured k l ε) := fun _ h => h
  have hg : MapsTo g (normalPunctured k l ε) (punctured l ε) := fun _ h => h
  have hsm (z : normalModel k l ε) (t : unitInterval) :
      ((z.1.1, (t : ℝ) • z.1.2) : Model k l) ∈ normalModel k l ε := by
    have h : ‖(t : ℝ) • z.1.2‖ ^ 2 ≤ ‖z.1.2‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg t.2.1]
      exact pow_le_pow_left₀ (mul_nonneg t.2.1 (norm_nonneg _))
        (mul_le_of_le_one_left (norm_nonneg _) t.2.2) 2
    have h₁ : radius z.1 < 2 * ε := z.2.1
    refine ⟨?_, ?_⟩
    · unfold radius at h₁ ⊢
      simp only
      linarith
    · have h₂ := z.2.2
      linarith
  let H : C(unitInterval × normalModel k l ε, normalModel k l ε) :=
    ⟨fun q => ⟨(q.2.1.1, (q.1 : ℝ) • q.2.1.2), hsm q.2 q.1⟩,
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
        ((continuous_subtype_val.comp continuous_fst).smul
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))).subtype_mk _⟩
  have h0 (z) : H (0, z) = f (g z) := Subtype.ext (Prod.ext rfl (zero_smul ℝ z.1.2))
  have h1 (z) : H (1, z) = z := Subtype.ext (Prod.ext rfl (one_smul ℝ z.1.2))
  refine ⟨hf, Relative.quasiIso_of_pair ℤ _ _ f hf ?_ ?_⟩
  · refine Homology.quasiIso_of_homotopy_inverse ℤ f g ?_ ?_
    · exact (ContinuousMap.ext fun u => rfl : g.comp f = ContinuousMap.id _) ▸
        ContinuousMap.Homotopic.refl _
    · exact ⟨{ toContinuousMap := H, map_zero_left := h0, map_one_left := h1 }⟩
  · refine Homology.quasiIso_of_homotopy_inverse ℤ _ (Relative.restrictMap _ _ g hg) ?_ ?_
    · exact (ContinuousMap.ext fun u => Subtype.ext (Subtype.ext rfl) :
        (Relative.restrictMap _ _ g hg).comp (Relative.restrictMap _ _ f hf) = .id _) ▸
          ContinuousMap.Homotopic.refl _
    · exact ⟨{ toFun := fun q => ⟨H (q.1, q.2.1), q.2.2⟩
               continuous_toFun := (H.continuous.comp (continuous_fst.prodMk
                 (continuous_subtype_val.comp continuous_snd))).subtype_mk _
               map_zero_left := fun z => Subtype.ext (h0 z.1)
               map_one_left := fun z => Subtype.ext (h1 z.1) }⟩

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}
  {ξ : f.GradientLikeField}

theorem chart_mem_rightHandSet {q : c.total} (C : CriticalChart f ξ.toFun q) {ε : ℝ}
    (hdom : ∀ z : Model k C.index, radius z < 2 * ε → z ∈ C.domain) (w : C.domain)
    (hw : w.1.1 = 0) (hr : radius w.1 < 2 * ε) : C.toFun w ∈ ξ.rightHandSet q := by
  classical
  set v := w.1.2 with hv
  set ζ : ℝ → Model k C.index := fun t => (0, Real.exp t • v) with hζ
  have hζr (t : ℝ) (ht : t ≤ 0) : radius (ζ t) < 2 * ε := by
    refine lt_of_le_of_lt ?_ hr
    have he : ‖Real.exp t • v‖ ≤ ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ht)
    unfold radius
    rw [hw]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) he 2) zero_le_two)
  have hζc : ContDiff ℝ ∞ ζ := contDiff_const.prodMk (Real.contDiff_exp.smul contDiff_const)
  set σ : ℝ → C.domain := fun t =>
    if h : radius (ζ t) < 2 * ε then ⟨ζ t, hdom _ h⟩ else ⟨0, C.zero_mem⟩ with hσ
  have hσv (t : ℝ) (h : radius (ζ t) < 2 * ε) : (σ t).1 = ζ t := by
    rw [hσ]
    simp only [dite_eq_left h]
  set γ : ℝ → c.total := fun t => C.toFun (σ t) with hγ
  have hint : IsMIntegralCurveOn γ ξ.toFun (Iic 0) := by
    intro t ht
    refine HasMFDerivAt.hasMFDerivWithinAt ?_
    have hnear : ∀ᶠ s in 𝓝 t, radius (ζ s) < 2 * ε :=
      (contDiff_radius.continuous.comp hζc.continuous).continuousAt.eventually_lt_const
        (hζr t ht)
    have heq : (fun s => (σ s).1) =ᶠ[𝓝 t] ζ := hnear.mono hσv
    have hd : HasFDerivAt ζ ((1 : ℝ →L[ℝ] ℝ).smulRight ((0, Real.exp t • v) : Model k C.index))
        t := by
      have h : HasDerivAt ζ ((0, Real.exp t • v) : Model k C.index) t :=
        (hasDerivAt_const t _).prodMk ((Real.hasDerivAt_exp t).smul_const v)
      exact h.hasFDerivAt
    have hσs : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, Model k C.index) ∞ σ t := by
      have h : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, Model k C.index) ∞ (fun s => (σ s).1) t :=
        hζc.contMDiff.contMDiffAt.congr_of_eventuallyEq heq
      rw [contMDiffAt_iff] at h ⊢
      exact ⟨IsInducing.subtypeVal.continuousAt_iff.mpr h.1, h.2⟩
    have hσd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, Model k C.index) σ t :=
      hσs.mdifferentiableAt (by simp)
    have h₁ := (RelativeCobordism.MorseFunction.GradientLikeField.hasMFDerivAt_opens_val
      C.domain (σ t)).comp t hσd.hasMFDerivAt
    have h₂ := hd.hasMFDerivAt.congr_of_eventuallyEq heq
    have h₃ := hasMFDerivAt_unique h₁ h₂
    have he : MDifferentiableAt 𝓘(ℝ, Model k C.index) (cobordismModel (k + 1)) C.toFun (σ t) :=
      (C.isSmoothOpenEmbedding.isLocalDiffeomorph _).mdifferentiableAt (by simp)
    refine (he.hasMFDerivAt.comp t hσd.hasMFDerivAt).congr_mfderiv ?_
    refine ContinuousLinearMap.ext_ring ?_
    have h₄ := DFunLike.congr_fun h₃ (1 : ℝ)
    change mfderiv 𝓘(ℝ, Model k C.index) (cobordismModel (k + 1)) C.toFun (σ t)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, Model k C.index) σ t (1 : ℝ)) = (1 : ℝ) • ξ.toFun (γ t)
    rw [one_smul]
    have h₅ : mfderiv 𝓘(ℝ) 𝓘(ℝ, Model k C.index) σ t (1 : ℝ) =
        ((-(σ t).1.1, (σ t).1.2) : Model k C.index) := by
      refine h₄.trans ?_
      change (1 : ℝ) • ((0, Real.exp t • v) : Model k C.index) = _
      rw [one_smul, hσv t (hζr t ht), hζ]
      exact Prod.ext neg_zero.symm rfl
    rw [h₅]
    exact C.field (σ t)
  have h0 : γ 0 = C.toFun w := by
    refine congrArg C.toFun (Subtype.ext ?_)
    rw [hσv 0 (hζr 0 le_rfl), hζ]
    exact Prod.ext hw.symm (by simp [hv])
  have hlim : Tendsto γ atBot (𝓝 q) := by
    have h : Tendsto σ atBot (𝓝 ⟨0, C.zero_mem⟩) := by
      refine tendsto_subtype_rng.2 ?_
      have h₁ : Tendsto ζ atBot (𝓝 0) := by
        have := (Real.tendsto_exp_atBot.smul_const v)
        rw [zero_smul] at this
        exact (tendsto_const_nhds (x := (0 : EuclideanSpace ℝ (Fin C.index)))).prodMk_nhds this
      refine h₁.congr' ?_
      exact (eventually_le_atBot 0).mono fun t ht => (hσv t (hζr t ht)).symm
    have := (C.isSmoothOpenEmbedding.isOpenEmbedding.continuous.tendsto _).comp h
    rwa [C.apply_zero] at this
  exact ⟨γ, h0, hint, hlim⟩

theorem chart_mem_leftHandSet {q : c.total} (C : CriticalChart f ξ.toFun q) {ε : ℝ}
    (hdom : ∀ z : Model k C.index, radius z < 2 * ε → z ∈ C.domain) (w : C.domain)
    (hw : w.1.2 = 0) (hr : radius w.1 < 2 * ε) : C.toFun w ∈ ξ.leftHandSet q := by
  classical
  set u := w.1.1 with hu
  set ζ : ℝ → Model k C.index := fun t => (Real.exp (-t) • u, 0) with hζ
  have hζr (t : ℝ) (ht : 0 ≤ t) : radius (ζ t) < 2 * ε := by
    refine lt_of_le_of_lt ?_ hr
    have he : ‖Real.exp (-t) • u‖ ≤ ‖u‖ := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (neg_nonpos.2 ht))
    unfold radius
    rw [hw]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) he 2) le_rfl
  have hζc : ContDiff ℝ ∞ ζ :=
    (Real.contDiff_exp.comp contDiff_neg |>.smul contDiff_const).prodMk contDiff_const
  set σ : ℝ → C.domain := fun t =>
    if h : radius (ζ t) < 2 * ε then ⟨ζ t, hdom _ h⟩ else ⟨0, C.zero_mem⟩ with hσ
  have hσv (t : ℝ) (h : radius (ζ t) < 2 * ε) : (σ t).1 = ζ t := by
    rw [hσ]
    simp only [dite_eq_left h]
  set γ : ℝ → c.total := fun t => C.toFun (σ t) with hγ
  have hint : IsMIntegralCurveOn γ ξ.toFun (Ici 0) := by
    intro t ht
    refine HasMFDerivAt.hasMFDerivWithinAt ?_
    have hnear : ∀ᶠ s in 𝓝 t, radius (ζ s) < 2 * ε :=
      (contDiff_radius.continuous.comp hζc.continuous).continuousAt.eventually_lt_const
        (hζr t ht)
    have heq : (fun s => (σ s).1) =ᶠ[𝓝 t] ζ := hnear.mono hσv
    have hd : HasFDerivAt ζ
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((-(Real.exp (-t) • u), 0) : Model k C.index)) t := by
      have h : HasDerivAt ζ ((-(Real.exp (-t) • u), 0) : Model k C.index) t := by
        have h₁ : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t :=
          (hasDerivAt_neg t).exp.congr_deriv (by ring)
        have h₂ := h₁.smul_const u
        rw [neg_smul] at h₂
        exact h₂.prodMk (hasDerivAt_const t _)
      exact h.hasFDerivAt
    have hσs : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, Model k C.index) ∞ σ t := by
      have h : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, Model k C.index) ∞ (fun s => (σ s).1) t :=
        hζc.contMDiff.contMDiffAt.congr_of_eventuallyEq heq
      rw [contMDiffAt_iff] at h ⊢
      exact ⟨IsInducing.subtypeVal.continuousAt_iff.mpr h.1, h.2⟩
    have hσd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, Model k C.index) σ t :=
      hσs.mdifferentiableAt (by simp)
    have h₁ := (RelativeCobordism.MorseFunction.GradientLikeField.hasMFDerivAt_opens_val
      C.domain (σ t)).comp t hσd.hasMFDerivAt
    have h₂ := hd.hasMFDerivAt.congr_of_eventuallyEq heq
    have h₃ := hasMFDerivAt_unique h₁ h₂
    have he : MDifferentiableAt 𝓘(ℝ, Model k C.index) (cobordismModel (k + 1)) C.toFun (σ t) :=
      (C.isSmoothOpenEmbedding.isLocalDiffeomorph _).mdifferentiableAt (by simp)
    refine (he.hasMFDerivAt.comp t hσd.hasMFDerivAt).congr_mfderiv ?_
    refine ContinuousLinearMap.ext_ring ?_
    have h₄ := DFunLike.congr_fun h₃ (1 : ℝ)
    change mfderiv 𝓘(ℝ, Model k C.index) (cobordismModel (k + 1)) C.toFun (σ t)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, Model k C.index) σ t (1 : ℝ)) = (1 : ℝ) • ξ.toFun (γ t)
    rw [one_smul]
    have h₅ : mfderiv 𝓘(ℝ) 𝓘(ℝ, Model k C.index) σ t (1 : ℝ) =
        ((-(σ t).1.1, (σ t).1.2) : Model k C.index) := by
      refine h₄.trans ?_
      change (1 : ℝ) • ((-(Real.exp (-t) • u), 0) : Model k C.index) = _
      rw [one_smul, hσv t (hζr t ht), hζ]
    rw [h₅]
    exact C.field (σ t)
  have h0 : γ 0 = C.toFun w := by
    refine congrArg C.toFun (Subtype.ext ?_)
    rw [hσv 0 (hζr 0 le_rfl), hζ]
    exact Prod.ext (by simp [hu]) hw.symm
  have hlim : Tendsto γ atTop (𝓝 q) := by
    have h : Tendsto σ atTop (𝓝 ⟨0, C.zero_mem⟩) := by
      refine tendsto_subtype_rng.2 ?_
      have h₁ : Tendsto ζ atTop (𝓝 0) := by
        have := (Real.tendsto_exp_neg_atTop_nhds_zero.smul_const u)
        rw [zero_smul] at this
        exact this.prodMk_nhds
          (tendsto_const_nhds (x := (0 : EuclideanSpace ℝ (Fin (k + 2 - C.index)))))
      refine h₁.congr' ?_
      exact (eventually_ge_atTop 0).mono fun t ht => (hσv t (hζr t ht)).symm
    have := (C.isSmoothOpenEmbedding.isOpenEmbedding.continuous.tendsto _).comp h
    rwa [C.apply_zero] at this
  exact ⟨γ, h0, hint, hlim⟩

theorem chart_model_mem_leftHandSet {q : c.total} (C : CriticalChart f ξ.toFun q) {l : ℕ}
    (h : C.index = l) {ε : ℝ} (e : modelBall k l ε → c.total)
    (hrel : ∀ z, ∃ w : C.domain, HEq w.1 z.1 ∧ C.toFun w = e z) (z : modelBall k l ε)
    (hz : z.1.2 = 0) : e z ∈ ξ.leftHandSet q := by
  subst h
  have hdom (z : Model k C.index) (hr : radius z < 2 * ε) : z ∈ C.domain := by
    obtain ⟨w, hw, -⟩ := hrel ⟨z, hr⟩
    exact (eq_of_heq hw : w.1 = z) ▸ w.2
  obtain ⟨w, hw, he⟩ := hrel z
  have hw' : w.1 = z.1 := eq_of_heq hw
  rw [← he]
  exact chart_mem_leftHandSet C hdom w (hw' ▸ hz) (hw' ▸ z.2)

theorem exists_normal_of_mem_rightHandSet {q : c.total} (hq : q ∈ f.criticalPoints)
    (C : CriticalChart f ξ.toFun q) {ε : ℝ} (hε : 0 < ε)
    (hdom : ∀ z : Model k C.index, radius z < 2 * ε → z ∈ C.domain) {x : c.total}
    (hx : x ∈ ξ.rightHandSet q) (hx01 : f x ∈ Ioo (0 : ℝ) 1) (hxq : f x < f q + ε) :
    ∃ w : C.domain, w.1.1 = 0 ∧ radius w.1 < 2 * ε ∧ C.toFun w = x := by
  classical
  set S := ξ.speedFlow with hS
  have hlim : Tendsto (fun t => S.Φ (-t) x) atTop (𝓝 q) := by
    have h := (Rearrange.mem_rightHandSet_iff ξ hx01 hq).1 hx
    exact h.comp tendsto_neg_atTop_atBot
  set U : Set C.domain := {w | radius w.1 < 2 * ε} with hU
  have hUo : IsOpen U :=
    isOpen_lt (contDiff_radius.continuous.comp continuous_subtype_val) continuous_const
  have hemb := C.isSmoothOpenEmbedding.isOpenEmbedding
  set W : Set c.total := C.toFun '' U with hW
  have hWo : IsOpen W := hemb.isOpenMap _ hUo
  have h0U : (⟨0, C.zero_mem⟩ : C.domain) ∈ U := by
    change radius (0 : Model k C.index) < 2 * ε
    simp [radius, hε]
  have hqW : q ∈ W := ⟨_, h0U, C.apply_zero⟩
  set H : c.total → ℝ := fun y =>
    if h : y ∈ range C.toFun then ‖h.choose.1.1‖ ^ 2 else 0 with hH
  have hHC (w : C.domain) : H (C.toFun w) = ‖w.1.1‖ ^ 2 := by
    have h : C.toFun w ∈ range C.toFun := mem_range_self w
    rw [hH]
    simp only [dite_eq_left h]
    rw [hemb.injective h.choose_spec]
  have hH0 (y) : 0 ≤ H y := by
    rw [hH]
    dsimp only
    split
    · exact sq_nonneg _
    · exact le_rfl
  have hHd (y : c.total) (t : ℝ) (w : C.domain) (hw : S.Φ t y = C.toFun w) :
      HasDerivAt (fun s => H (S.Φ s y))
        ((f (S.Φ t y) * (1 - f (S.Φ t y))) * (-2 * ‖w.1.1‖ ^ 2)) t := by
    have hd := C.isSmoothOpenEmbedding.isLocalDiffeomorph w
    set N : Model k C.index → ℝ := fun z => ‖z.1‖ ^ 2 with hN
    have hNc : ContDiff ℝ ∞ N := contDiff_fst.norm_sq ℝ
    have hHs : ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ) ∞ H (C.toFun w) := by
      have hs : ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ) ∞
          (fun y => N (hd.localInverse y).1) (C.toFun w) :=
        hNc.contMDiff.contMDiffAt.comp _
          (contMDiff_subtype_val.contMDiffAt.comp _ hd.contMDiffAt_localInverse)
      refine hs.congr_of_eventuallyEq ?_
      filter_upwards [hd.localInverse_eventuallyEq_right] with y hy
      conv_lhs => rw [show y = C.toFun (hd.localInverse y) from hy.symm]
      exact hHC _
    have hF : MDifferentiableAt (cobordismModel (k + 1)) 𝓘(ℝ) H (C.toFun w) :=
      hHs.mdifferentiableAt (by simp)
    have he : MDifferentiableAt 𝓘(ℝ, Model k C.index) (cobordismModel (k + 1)) C.toFun w :=
      hd.mdifferentiableAt (by simp)
    have h₁ : HasFDerivAt N (2 • (innerSL ℝ w.1.1).comp (ContinuousLinearMap.fst ℝ _ _)) w.1 :=
      (hasFDerivAt_fst (p := w.1)).norm_sq
    have h₄ := hF.hasMFDerivAt.comp w he.hasMFDerivAt
    have h₅ := h₁.hasMFDerivAt.comp w
      (RelativeCobordism.MorseFunction.GradientLikeField.hasMFDerivAt_opens_val C.domain w)
    have hcomp : H ∘ C.toFun = N ∘ Subtype.val := funext hHC
    have h₆ := hasMFDerivAt_unique h₄ (h₅.congr_of_eventuallyEq (Eventually.of_forall
      (congrFun hcomp)))
    have h₇ := DFunLike.congr_fun h₆ ((-w.1.1, w.1.2) : Model k C.index)
    have h₈ : (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) H (C.toFun w)
        (ξ.toFun (C.toFun w))) = -2 * ‖w.1.1‖ ^ 2 := by
      rw [← C.field w]
      refine h₇.trans ?_
      change (2 • (innerSL ℝ w.1.1).comp (ContinuousLinearMap.fst ℝ _ _))
        ((-w.1.1, w.1.2) : Model k C.index) = _
      rw [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', map_neg,
        innerSL_apply_apply, real_inner_self_eq_norm_sq, nsmul_eq_mul]
      push_cast
      ring
    have h := S.hasDerivAt_comp (G := H) (x := y) (t := t) (hw ▸ hF)
    refine h.congr_deriv ?_
    rw [smul_eq_mul]
    congr 1
    rw [← h₈, ← hw]
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1
    ((hlim.eventually (hWo.mem_nhds hqW)).and (eventually_ge_atTop 0))
  have hHq : H q = 0 := by
    have := hHC ⟨0, C.zero_mem⟩
    rw [C.apply_zero] at this
    rw [this]
    simp
  have hHc : ContinuousAt H q := by
    have h := hHd q 0 ⟨0, C.zero_mem⟩ (by rw [S.zero, C.apply_zero])
    have hd := C.isSmoothOpenEmbedding.isLocalDiffeomorph ⟨0, C.zero_mem⟩
    have hs : ContinuousAt (fun y => ‖(hd.localInverse y).1.1‖ ^ 2)
        (C.toFun ⟨0, C.zero_mem⟩) :=
      (continuous_fst.norm.pow 2).continuousAt.comp
        (continuous_subtype_val.continuousAt.comp hd.contMDiffAt_localInverse.continuousAt)
    rw [C.apply_zero] at hs
    refine hs.congr ?_
    have h' := hd.localInverse_eventuallyEq_right
    rw [C.apply_zero] at h'
    filter_upwards [h'] with y hy
    conv_rhs => rw [show y = C.toFun (hd.localInverse y) from hy.symm]
    exact (hHC _).symm
  have hzero : H (S.Φ (-t₀) x) = 0 := by
    have hderiv (t : ℝ) (ht : t₀ ≤ t) : ∃ w : C.domain, HasDerivAt (fun s => H (S.Φ (-s) x))
        ((f (S.Φ (-t) x) * (1 - f (S.Φ (-t) x))) * (2 * ‖w.1.1‖ ^ 2)) t := by
      obtain ⟨w, -, hw⟩ := (ht₀ t ht).1
      refine ⟨w, ?_⟩
      have h := (hHd x (-t) w hw.symm).comp t (hasDerivAt_neg t)
      refine h.congr_deriv ?_
      ring
    have hmono : MonotoneOn (fun s => H (S.Φ (-s) x)) (Ici t₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun t ht => ?_) (fun t ht => ?_)
        fun t ht => ?_
      · obtain ⟨_, h⟩ := hderiv t ht
        exact h.continuousAt.continuousWithinAt
      · obtain ⟨_, h⟩ := hderiv t (interior_subset ht)
        exact h.differentiableAt.differentiableWithinAt
      · obtain ⟨_, h⟩ := hderiv t (interior_subset ht)
        rw [h.deriv]
        exact mul_nonneg (SpeedFlow.speed_nonneg _) (mul_nonneg zero_le_two (sq_nonneg _))
    have hl : Tendsto (fun s => H (S.Φ (-s) x)) atTop (𝓝 0) := hHq ▸ hHc.tendsto.comp hlim
    exact le_antisymm (ge_of_tendsto hl ((eventually_ge_atTop t₀).mono fun t ht =>
      hmono self_mem_Ici ht ht)) (hH0 _)
  obtain ⟨w₀, hw₀U, hw₀⟩ := (ht₀ t₀ le_rfl).1
  have ht₀0 : 0 ≤ t₀ := (ht₀ t₀ le_rfl).2
  have hfval (w : C.domain) (h : w.1.1 = 0) : f (C.toFun w) = f q + ‖w.1.2‖ ^ 2 := by
    rw [C.value, h]
    simp
  set K : Set (Model k C.index) := {z | z.1 = 0 ∧ ‖z.2‖ ^ 2 ≤ f x - f q} with hK
  have hKr (z) (hz : z ∈ K) : radius z < 2 * ε := by
    unfold radius
    rw [hz.1, norm_zero]
    have := hz.2
    nlinarith
  set KD : Set C.domain := {w | w.1 ∈ K} with hKD
  have hKc : IsCompact (C.toFun '' KD) := by
    refine IsCompact.image ?_ hemb.continuous
    refine (Topology.IsInducing.subtypeVal.isCompact_iff).2 ?_
    have himg : Subtype.val '' KD = K := by
      refine Set.ext fun z => ⟨?_, fun hz => ⟨⟨z, hdom z (hKr z hz)⟩, hz, rfl⟩⟩
      rintro ⟨w, hw, rfl⟩
      exact hw
    have hKcl : IsClosed K :=
      (isClosed_eq continuous_fst continuous_const).inter
        (isClosed_le (continuous_snd.norm.pow 2) continuous_const)
    have hKcpt : IsCompact K := by
      refine (isCompact_radius_le (2 * (f x - f q))).of_isClosed_subset hKcl fun z hz => ?_
      change radius z ≤ 2 * (f x - f q)
      unfold radius
      rw [hz.1, norm_zero]
      have := hz.2
      nlinarith
    exact himg ▸ hKcpt
  have hle (s : ℝ) (hs : s ≤ t₀) : f (S.Φ s (C.toFun w₀)) ≤ f x := by
    have h := S.monotone_value (C.toFun w₀) hs
    have e : S.Φ t₀ (C.toFun w₀) = x := by rw [hw₀, S.add, add_neg_cancel, S.zero]
    simp only [e] at h
    exact h
  have hw₀1 : w₀.1.1 = 0 := by
    have := hHC w₀
    rw [hw₀, hzero] at this
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this.symm)
  set T : Set ℝ := {s | S.Φ s (C.toFun w₀) ∈ C.toFun '' KD} with hT
  have h0T : (0 : ℝ) ∈ T := by
    refine ⟨w₀, ⟨hw₀1, ?_⟩, (S.zero _).symm⟩
    have h := hle 0 ht₀0
    rw [S.zero, hfval w₀ hw₀1] at h
    linarith
  have hsub : Icc 0 t₀ ⊆ T := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin
      ((hKc.isClosed.preimage (S.continuous_time _)).inter isClosed_Icc) h0T fun s hs => ?_
    obtain ⟨⟨w, hwK, hws⟩, hs0, hst⟩ := hs
    have hwW : S.Φ s (C.toFun w₀) ∈ W := ⟨w, hKr _ hwK, hws⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
      ((S.continuous_time (C.toFun w₀)).continuousAt.preimage_mem_nhds (hWo.mem_nhds hwW))
    set d := min (δ / 2) (t₀ - s) with hd
    have hd0 : 0 < d := lt_min (half_pos hδ) (sub_pos.2 hst)
    have hin (a : ℝ) (ha : a ∈ Icc s (s + d)) : S.Φ a (C.toFun w₀) ∈ W := by
      refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have := min_le_left (δ / 2) (t₀ - s)
      constructor <;> linarith [ha.1, ha.2]
    have hda (a : ℝ) (ha : a ∈ Icc s (s + d)) : ∃ w : C.domain,
        S.Φ a (C.toFun w₀) = C.toFun w ∧
        HasDerivAt (fun b => H (S.Φ b (C.toFun w₀)))
          ((f (S.Φ a (C.toFun w₀)) * (1 - f (S.Φ a (C.toFun w₀)))) * (-2 * ‖w.1.1‖ ^ 2)) a := by
      obtain ⟨w', -, hw'⟩ := hin a ha
      exact ⟨w', hw'.symm, hHd _ _ _ hw'.symm⟩
    have hanti : AntitoneOn (fun b => H (S.Φ b (C.toFun w₀))) (Icc s (s + d)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun a ha => ?_) (fun a ha => ?_)
        fun a ha => ?_
      · obtain ⟨_, -, h⟩ := hda a ha
        exact h.continuousAt.continuousWithinAt
      · obtain ⟨_, -, h⟩ := hda a (interior_subset ha)
        exact h.differentiableAt.differentiableWithinAt
      · obtain ⟨_, -, h⟩ := hda a (interior_subset ha)
        rw [h.deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (SpeedFlow.speed_nonneg _)
          (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
    have hHs : H (S.Φ s (C.toFun w₀)) = 0 := by
      rw [← hws, hHC, hwK.1, norm_zero]
      ring
    refine mem_of_superset (Ioo_mem_nhdsGT (show s < s + d by linarith)) fun a ha => ?_
    have haI : a ∈ Icc s (s + d) := ⟨ha.1.le, ha.2.le⟩
    obtain ⟨w', hw', -⟩ := hda a haI
    have h0 : H (S.Φ a (C.toFun w₀)) = 0 :=
      le_antisymm (hHs ▸ hanti (left_mem_Icc.2 (by linarith)) haI ha.1.le) (hH0 _)
    have hw'1 : w'.1.1 = 0 := by
      rw [hw', hHC] at h0
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)
    refine ⟨w', ⟨hw'1, ?_⟩, hw'.symm⟩
    have h := hle a (ha.2.le.trans (by
      have := min_le_right (δ / 2) (t₀ - s)
      linarith))
    rw [hw', hfval w' hw'1] at h
    linarith
  obtain ⟨w, hwK, hws⟩ := hsub (right_mem_Icc.2 ht₀0)
  refine ⟨w, hwK.1, hKr _ hwK, hws.trans ?_⟩
  rw [hw₀, S.add, add_neg_cancel, S.zero]

theorem chart_model_center {q : c.total} (C : CriticalChart f ξ.toFun q) {l : ℕ}
    (h : C.index = l) {ε : ℝ} (e : modelBall k l ε → c.total)
    (hrel : ∀ z, ∃ w : C.domain, HEq w.1 z.1 ∧ C.toFun w = e z) (z : modelBall k l ε)
    (hz : z.1 = 0) : e z = q := by
  subst h
  obtain ⟨w, hw, he⟩ := hrel z
  rw [← he, show w = ⟨0, C.zero_mem⟩ from Subtype.ext ((eq_of_heq hw).trans hz)]
  exact C.apply_zero

theorem chart_model_mem_rightHandSet {q : c.total} (C : CriticalChart f ξ.toFun q) {l : ℕ}
    (h : C.index = l) {ε : ℝ} (e : modelBall k l ε → c.total)
    (hrel : ∀ z, ∃ w : C.domain, HEq w.1 z.1 ∧ C.toFun w = e z) (z : modelBall k l ε)
    (hz : z.1.1 = 0) : e z ∈ ξ.rightHandSet q := by
  subst h
  have hdom (z : Model k C.index) (hr : radius z < 2 * ε) : z ∈ C.domain := by
    obtain ⟨w, hw, -⟩ := hrel ⟨z, hr⟩
    exact (eq_of_heq hw : w.1 = z) ▸ w.2
  obtain ⟨w, hw, he⟩ := hrel z
  have hw' : w.1 = z.1 := eq_of_heq hw
  rw [← he]
  exact chart_mem_rightHandSet C hdom w (hw' ▸ hz) (hw' ▸ z.2)

theorem exists_chart_model_of_mem_rightHandSet {q : c.total} (hq : q ∈ f.criticalPoints)
    (C : CriticalChart f ξ.toFun q) {l : ℕ} (h : C.index = l) {ε : ℝ} (hε : 0 < ε)
    (e : modelBall k l ε → c.total)
    (hrel : ∀ z, ∃ w : C.domain, HEq w.1 z.1 ∧ C.toFun w = e z) {x : c.total}
    (hx : x ∈ ξ.rightHandSet q) (hx01 : f x ∈ Ioo (0 : ℝ) 1) (hxq : f x < f q + ε) :
    ∃ z : modelBall k l ε, z.1.1 = 0 ∧ e z = x := by
  subst h
  have hdom (z : Model k C.index) (hr : radius z < 2 * ε) : z ∈ C.domain := by
    obtain ⟨w, hw, -⟩ := hrel ⟨z, hr⟩
    exact (eq_of_heq hw : w.1 = z) ▸ w.2
  obtain ⟨w, hw1, hwr, hwx⟩ := exists_normal_of_mem_rightHandSet hq C hε hdom hx hx01 hxq
  obtain ⟨w', hw', he⟩ := hrel ⟨w.1, hwr⟩
  refine ⟨⟨w.1, hwr⟩, hw1, he.symm.trans ?_⟩
  rw [show w' = w from Subtype.ext (eq_of_heq hw'), hwx]

theorem le_value_of_mem_rightHandSet {q x : c.total} (h : x ∈ ξ.rightHandSet q) : f q ≤ f x := by
  obtain ⟨γ, h0, hγ, hlim⟩ := h
  exact h0 ▸ ξ.le_apply_of_mem_rightHandSet hγ hlim le_rfl

theorem flow_mem_rightHandSet {q x : c.total} (hq : q ∈ f.criticalPoints)
    (hx : f x ∈ Ioo (0 : ℝ) 1) (h : x ∈ ξ.rightHandSet q) (s : ℝ) :
    ξ.speedFlow.Φ s x ∈ ξ.rightHandSet q := by
  have hs := ξ.speedFlow.value_mem_Ioo hx s
  refine (Rearrange.mem_rightHandSet_iff ξ hs hq).2 ?_
  have h' := (Rearrange.mem_rightHandSet_iff ξ hx hq).1 h
  have e : (fun t => Rearrange.flow ξ (-t) (ξ.speedFlow.Φ s x)) =
      (fun t => Rearrange.flow ξ (-t) x) ∘ fun t => t - s := by
    funext t
    change Rearrange.flow ξ (-t) (Rearrange.flow ξ s x) = Rearrange.flow ξ (-(t - s)) x
    rw [Rearrange.flow_flow, neg_sub, neg_add_eq_sub]
  have h'' : Tendsto (fun t => Rearrange.flow ξ (-t) x) atTop (𝓝 q) :=
    h'.comp tendsto_neg_atTop_atBot
  have := e ▸ h''.comp (tendsto_atTop_add_const_right atTop (-s) tendsto_id)
  exact (this.comp tendsto_neg_atBot_atTop).congr fun t => by simp [comp_apply]

theorem eq_of_mem_rightHandSet_of_value {q x : c.total} (hq : q ∈ f.criticalPoints)
    (hx : f x ∈ Ioo (0 : ℝ) 1) (h : x ∈ ξ.rightHandSet q) (hv : f x = f q) : x = q := by
  set S := ξ.speedFlow with hS
  by_cases hc : x ∈ f.criticalPoints
  · have h' := ((Rearrange.mem_rightHandSet_iff ξ hx hq).1 h).comp tendsto_neg_atTop_atBot
    have e : (fun t => Rearrange.flow ξ (-t) x) = fun _ => x :=
      funext fun t => S.apply_critical hc (-t)
    rw [show (fun t => Rearrange.flow ξ t x) ∘ Neg.neg = fun _ => x from e] at h'
    exact tendsto_nhds_unique tendsto_const_nhds h'
  have h₁ := le_value_of_mem_rightHandSet (flow_mem_rightHandSet hq hx h (-1))
  have h₂ := S.strictMono_value hx hc (show (-1 : ℝ) < 0 by norm_num)
  simp only [S.zero] at h₂
  exact absurd (h₁.trans_lt h₂) (by rw [hv]; exact lt_irrefl _)

structure LiftedFlow {E : Type u} [TopologicalSpace E] (S : SpeedFlow ξ) (p : C(E, c.total)) where
  G : ℝ → E → E
  continuous : Continuous (uncurry G)
  zero : ∀ x, G 0 x = x
  proj : ∀ t x, p (G t x) = S.Φ t (p x)

theorem nonempty_liftedFlow {E : Type u} [TopologicalSpace E] (S : SpeedFlow ξ)
    (p : C(E, c.total)) (hp : IsCoveringMap p) : Nonempty (LiftedFlow S p) := by
  let H : C(unitInterval × (ℝ × E), c.total) :=
    ⟨fun z => S.Φ ((z.1 : ℝ) * z.2.1) (p z.2.2),
      S.continuous.comp (((continuous_subtype_val.comp continuous_fst).mul
        (continuous_fst.comp continuous_snd)).prodMk
        (p.continuous.comp (continuous_snd.comp continuous_snd)))⟩
  let g : C(ℝ × E, E) := ⟨Prod.snd, continuous_snd⟩
  have H0 (a : ℝ × E) : H (0, a) = p (g a) := by
    change S.Φ (0 * _) (p a.2) = p a.2
    rw [zero_mul, S.zero]
  set L := hp.liftHomotopy H g H0 with hL
  have hpL (z) : p (L z) = H z := congrFun (hp.liftHomotopy_lifts H g H0) z
  have hL0 (a : ℝ × E) : L (0, a) = a.2 := hp.liftHomotopy_zero H g H0 a
  refine ⟨⟨fun t x => L (1, (t, x)), L.continuous.comp
    (continuous_const.prodMk continuous_id), fun x => ?_, fun t x => ?_⟩⟩
  · have h : (fun s : unitInterval => L (s, ((0 : ℝ), x))) = fun _ => x := by
      refine hp.eq_of_comp_eq (L.continuous.comp (continuous_id.prodMk continuous_const))
        continuous_const (funext fun s => ?_) 0 (hL0 _)
      change p (L (s, ((0 : ℝ), x))) = p x
      rw [hpL]
      change S.Φ ((s : ℝ) * 0) (p x) = p x
      rw [mul_zero, S.zero]
    exact congrFun h 1
  · rw [hpL]
    change S.Φ (((1 : unitInterval) : ℝ) * t) (p x) = S.Φ t (p x)
    rw [Set.Icc.coe_one, one_mul]

namespace LiftedFlow

variable {E : Type u} [TopologicalSpace E] {S : SpeedFlow ξ} {p : C(E, c.total)}
  (F : LiftedFlow S p)

theorem continuous_time (x : E) : Continuous fun t => F.G t x :=
  F.continuous.comp (continuous_id.prodMk continuous_const)

theorem continuous_point (t : ℝ) : Continuous (F.G t) :=
  F.continuous.comp (continuous_const.prodMk continuous_id)

theorem add (hp : IsCoveringMap p) (s t : ℝ) (x : E) : F.G s (F.G t x) = F.G (s + t) x := by
  have h : (fun s => F.G s (F.G t x)) = fun s => F.G (s + t) x := by
    refine hp.eq_of_comp_eq (F.continuous_time _)
      ((F.continuous_time x).comp (continuous_id.add continuous_const)) (funext fun s => ?_) 0 ?_
    · change p (F.G s (F.G t x)) = p (F.G (s + t) x)
      rw [F.proj, F.proj, F.proj, S.add]
    · simp only [F.zero, zero_add]
  exact congrFun h s

theorem smul (hp : IsCoveringMap p) {π : Type*} [Group π] [MulAction π E]
    [ContinuousConstSMul π E] (hπ : ∀ (g : π) x, p (g • x) = p x) (t : ℝ) (g : π) (x : E) :
    F.G t (g • x) = g • F.G t x := by
  have h : (fun t => F.G t (g • x)) = fun t => g • F.G t x := by
    refine hp.eq_of_comp_eq (F.continuous_time _)
      ((continuous_const_smul g).comp (F.continuous_time x)) (funext fun s => ?_) 0 ?_
    · change p (F.G s (g • x)) = p (g • F.G s x)
      rw [F.proj, hπ, hπ, F.proj]
    · simp only [F.zero]
  exact congrFun h t

end LiftedFlow

theorem exists_disc_basis (ξ : f.GradientLikeField) {a level b : ℝ} (ha : 0 < a)
    (hal : a < level) (hlb : level < b) (hb : b < 1)
    (hcrit : ∀ q ∈ f.criticalPoints, f q ∈ Icc a b → f q = level) {l : ℕ} (hl2 : 2 ≤ l)
    (hl : ∀ q ∈ f.criticalPoints, f q = level → q ∈ ξ.criticalOfIndex l) {E : Type u}
    [TopologicalSpace E] {π : Type u} [Group π] [MulAction π E] [ContinuousConstSMul π E]
    (p : C(E, c.total)) (hp : IsQuotientCoveringMap p π)
    (hπ : ∀ (g : π) x, p (g • x) = p x) :
    ∃ Φ : {q // q ∈ f.criticalPoints ∧ f q = level} → C(Disc l, p ⁻¹' (f ⁻¹' Iic b)),
      ∃ hΦ : ∀ i, MapsTo (Φ i) (discSphere l) (sublevelPair p (f ⁻¹' Iic a) (f ⁻¹' Iic b)),
      let β i := (Relative.inducedMap ℤ (discSphere l)
        (sublevelPair p (f ⁻¹' Iic a) (f ⁻¹' Iic b)) (Φ i) (hΦ i)).homologyMap l (discClass l hl2)
      (∀ i, ∃ C : CriticalChart f ξ.toFun i.1, C.index = l ∧ ∃ r > 0, ∀ z : Disc l, ‖z.1‖ ≤ r →
        ∃ w : C.domain, HEq w.1 ((z.1, 0) : Model k l) ∧ C.toFun w = p (Φ i z).1) ∧
      (∀ n, n ≠ l → Subsingleton (Relative.Homology ℤ
        (sublevelPair p (f ⁻¹' Iic a) (f ⁻¹' Iic b)) n)) ∧
      Bijective (orbitSum p hπ (f ⁻¹' Iic a) (f ⁻¹' Iic b) l β) ∧
      (∀ (g : π) i,
        let R := connectedComponentIn
          {y : p ⁻¹' (f ⁻¹' Iic b) | p y.1 ∈ ξ.rightHandSet i.1} (Φ i ⟨0, by simp⟩)
        let W := (coverTranslate p hπ (f ⁻¹' Iic b) g '' R)ᶜ
        ∃ h : MapsTo (ContinuousMap.id (p ⁻¹' (f ⁻¹' Iic b)))
            (sublevelPair p (f ⁻¹' Iic a) (f ⁻¹' Iic b)) W,
          let j := (Relative.inducedMap ℤ (sublevelPair p (f ⁻¹' Iic a) (f ⁻¹' Iic b)) W
            (ContinuousMap.id _) h).homologyMap l
          (∀ (g' : π) i', (g', i') ≠ (g, i) →
            j (translateHomology p hπ (f ⁻¹' Iic a) (f ⁻¹' Iic b) g' l (β i')) = 0) ∧
          ∃ e : Relative.Homology ℤ W l ≃ₗ[ℤ] ℤ,
            e (j (translateHomology p hπ (f ⁻¹' Iic a) (f ⁻¹' Iic b) g l (β i))) = 1) ∧
      (∀ i z, p (Φ i z).1 ∈ ξ.leftHandSet i.1) ∧
      (∀ i (z : Disc l), z.1 ≠ 0 → f (p (Φ i z).1) < level) ∧
      (∀ i (z : Disc l), 0 < f (p (Φ i z).1)) ∧
      ∃ ε > 0, ∃ T : {q // q ∈ f.criticalPoints ∧ f q = level} → C(modelBall k l ε, E),
        (∀ i, ∃ C : CriticalChart f ξ.toFun i.1, C.index = l ∧
          ∀ w, ∃ w' : C.domain, HEq w'.1 w.1 ∧ C.toFun w' = p (T i w)) ∧
        (∃ r > 0, ∀ i (z : Disc l), ‖z.1‖ ≤ r → ∃ h : ((z.1, 0) : Model k l) ∈ modelBall k l ε,
          (Φ i z).1 = T i ⟨(z.1, 0), h⟩) ∧
        (∀ i w, f (p (T i w)) ≤ b) ∧
        ∃ F : LiftedFlow ξ.speedFlow p, ∀ i,
          let R := connectedComponentIn
            {y : p ⁻¹' (f ⁻¹' Iic b) | p y.1 ∈ ξ.rightHandSet i.1} (Φ i ⟨0, by simp⟩)
          (∀ (g : π) (w : modelBall k l ε), w.1.1 = 0 →
            ∀ h : g • T i w ∈ p ⁻¹' (f ⁻¹' Iic b),
              ⟨g • T i w, h⟩ ∈ coverTranslate p hπ (f ⁻¹' Iic b) g '' R) ∧
          (∀ (g g' : π) y, y ∈ coverTranslate p hπ (f ⁻¹' Iic b) g '' R →
            y ∈ coverTranslate p hπ (f ⁻¹' Iic b) g' '' R → g = g') ∧
          (∀ y : p ⁻¹' (f ⁻¹' Iic b), p y.1 ∈ ξ.rightHandSet i.1 →
            ∃ g : π, y ∈ coverTranslate p hπ (f ⁻¹' Iic b) g '' R) ∧
          ∀ (g : π) (y y' : p ⁻¹' (f ⁻¹' Iic b)) (s : ℝ), 0 ≤ s → y'.1 = F.G (-s) y.1 →
            (y' ∈ coverTranslate p hπ (f ⁻¹' Iic b) g '' R ↔
              y ∈ coverTranslate p hπ (f ⁻¹' Iic b) g '' R) := by
  let S := ξ.speedFlow
  let ι := {q // q ∈ f.criticalPoints ∧ f q = level}
  have : Finite ι := (ξ.finite_criticalPoints.subset fun _ h => h.1).to_subtype
  have := Fintype.ofFinite ι
  have hcov := hp.isCoveringMap
  have hfree (g g' : π) (x : E) (h : g • x = g' • x) : g = g' := by
    obtain ⟨U, hU, hd⟩ := hp.disjoint x
    have h' : (g'⁻¹ * g) • x = x := by rw [mul_smul, h, inv_smul_smul]
    have := hd (g'⁻¹ * g) ⟨x, ⟨x, mem_of_mem_nhds hU, h'⟩, mem_of_mem_nhds hU⟩
    exact (inv_mul_eq_one.1 this).symm
  obtain ⟨L, hL, hLε⟩ := nonempty_levelCharts ξ level (ι := ι) (fun i => i.1)
    Subtype.val_injective (fun i => i.2.1) (fun i => i.2.2)
    (lt_min (lt_min (half_pos (sub_pos.2 hal)) (half_pos (sub_pos.2 hlb)))
      (show (0 : ℝ) < 1 / 6 by norm_num))
  have hε := L.pos
  have hεa : 2 * L.ε < level - a := by
    have := hLε.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    linarith
  have hεb : 2 * L.ε < b - level := by
    have := hLε.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have hε6 : L.ε < 1 / 6 := hLε.trans_le (min_le_right _ _)
  have hpt (i : ι) : L.point i = i.1 := by rw [hL]
  have hind (i : ι) : (L.chart i).index = l := by
    have hi : L.point i ∈ ξ.criticalOfIndex l := by
      rw [hpt]
      exact hl i.1 i.2.1 i.2.2
    obtain ⟨_, h⟩ := hi
    exact (L.index_chart i).trans h
  obtain ⟨V₁, V₃, V₄⟩ := level_vanishing S p hcov L ha hb hεa hεb hcrit
    fun q hq hv => ⟨⟨q, hq, hv⟩, by rw [hL]⟩
  obtain ⟨e, t, jm, hjm, he, hef, hew, hec, ht, htr, hbij⟩ := exists_level_sheets L hind p hp
  have hchart (i : ι) : ∃ C : CriticalChart f ξ.toFun i.1, C.index = l ∧
      ∀ z, ∃ w : C.domain, HEq w.1 z.1 ∧ C.toFun w = e i z := by
    have key (q : c.total) (h : L.point i = q) : ∃ C : CriticalChart f ξ.toFun q, C.index = l ∧
        ∀ z, ∃ w : C.domain, HEq w.1 z.1 ∧ C.toFun w = e i z := by
      subst h
      exact ⟨L.chart i, hind i, hew i⟩
    exact key i.1 (hpt i)
  choose C hCl hCe using hchart
  let ρ := √(3 * L.ε / 2)
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (by linarith)
  have hρ2 : ρ ^ 2 = 3 * L.ε / 2 := Real.sq_sqrt (by linarith)
  have hρh : ρ < 1 / 2 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [hρ2]
    linarith
  have hball (u : EuclideanSpace ℝ (Fin l)) (hu : ‖u‖ ≤ ρ) :
      ((u, 0) : Model k l) ∈ modelBall k l L.ε := by
    have : ‖u‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
    change ‖u‖ ^ 2 + 2 * ‖(0 : EuclideanSpace ℝ (Fin (k + 2 - l)))‖ ^ 2 < 2 * L.ε
    rw [norm_zero]
    nlinarith
  let m : Disc l → EuclideanSpace ℝ (Fin l) := fun z => (ρ / max ‖z.1‖ ρ) • z.1
  have hm (z) : m z = (ρ / max ‖z.1‖ ρ) • z.1 := rfl
  have hmax (z : Disc l) : 0 < max ‖z.1‖ ρ := lt_max_of_lt_right hρ0
  have hmn (z : Disc l) : ‖m z‖ ≤ ρ := by
    rw [hm]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρ0.le (hmax z).le), div_mul_eq_mul_div,
      div_le_iff₀ (hmax z)]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hρ0.le
  have hmc : Continuous m :=
    (continuous_const.div (continuous_subtype_val.norm.max continuous_const)
      fun z => (hmax z).ne').smul continuous_subtype_val
  have hmin (z : Disc l) (hz : ‖z.1‖ ≤ ρ) : m z = z.1 := by
    rw [hm]
    rw [max_eq_right hz, div_self hρ0.ne', one_smul]
  have hmout (z : Disc l) (hz : ρ ≤ ‖z.1‖) : ‖m z‖ = ρ := by
    have h0 : 0 < ‖z.1‖ := hρ0.trans_le hz
    rw [hm]
    rw [max_eq_left hz, norm_smul, Real.norm_of_nonneg (div_nonneg hρ0.le h0.le),
      div_mul_cancel₀ _ h0.ne']
  let pt : ι → Disc l → c.total := fun i z => e i ⟨(m z, 0), hball _ (hmn z)⟩
  have hpt' (i z) : pt i z = e i ⟨(m z, 0), hball _ (hmn z)⟩ := rfl
  have hptc (i : ι) : Continuous (pt i) :=
    (e i).continuous.comp ((hmc.prodMk continuous_const).subtype_mk _)
  have hfpt (i : ι) (z) : f (pt i z) = level - ‖m z‖ ^ 2 := by
    rw [hpt', hef]
    simp
  let top := level - ρ ^ 2
  have htop : top = level - ρ ^ 2 := rfl
  have htopa : a < top := by
    rw [htop, hρ2]
    linarith
  have htopl : top < level := by
    rw [htop, hρ2]
    linarith
  obtain ⟨α, hα, hα0, hαc⟩ : ∃ α < a, 0 < α ∧ ∀ q ∈ f.criticalPoints, f q ∉ Icc α top := by
    have h₁ : ∀ᶠ α in 𝓝[<] a, ∀ v ∈ f '' f.criticalPoints, v < a → v < α := by
      refine (ξ.finite_criticalPoints.image f).eventually_all.2 fun v _ => ?_
      by_cases hv : v < a
      · exact nhdsWithin_le_nhds ((eventually_gt_nhds hv).mono fun _ h _ => h)
      · exact Eventually.of_forall fun _ h => (hv h).elim
    obtain ⟨α, ⟨h, h0⟩, hα⟩ :=
      ((h₁.and (nhdsWithin_le_nhds (eventually_gt_nhds ha))).and self_mem_nhdsWithin).exists
    refine ⟨α, hα, h0, fun q hq hmem => ?_⟩
    rcases lt_or_ge (f q) a with hlt | hge
    · exact hmem.1.not_gt (h _ (mem_image_of_mem f hq) hlt)
    have := hcrit q hq ⟨hge, hmem.2.trans (htopl.le.trans hlb.le)⟩
    exact hmem.2.not_gt (this ▸ htopl)
  have hD := descending S hα0 (htopl.trans (hlb.trans hb)) hαc
  obtain ⟨τ, hτ⟩ := hD.exists_hittingTime hα htopa.le
  let out : Set (Disc l) := {z | ρ ≤ ‖z.1‖}
  have hfo (i : ι) (z : out) : f (pt i z.1) ≤ top := by
    rw [hfpt, hmout _ z.2]
  let time : Disc l → ℝ := fun z => (max ‖z.1‖ ρ - ρ) / (1 - ρ)
  have htime (z) : time z = (max ‖z.1‖ ρ - ρ) / (1 - ρ) := rfl
  have htime0 (z) : 0 ≤ time z :=
    div_nonneg (sub_nonneg.2 (le_max_right _ _)) (by linarith)
  have htimec : Continuous time :=
    ((continuous_subtype_val.norm.max continuous_const).sub continuous_const).div_const _
  have htime_in (z : Disc l) (hz : ‖z.1‖ ≤ ρ) : time z = 0 := by
    rw [htime, max_eq_right hz, sub_self, zero_div]
  have htime1 (z : Disc l) (hz : ‖z.1‖ = 1) : time z = 1 := by
    rw [htime, hz, max_eq_left (by linarith), div_self (by linarith : (1 : ℝ) - ρ ≠ 0)]
  classical
  let φ : ι → Disc l → c.total := fun i z =>
    if h : ρ ≤ ‖z.1‖ then S.Φ (-(time z * τ ⟨pt i z, hfo i ⟨z, h⟩⟩)) (pt i z) else pt i z
  have hφ (i z) : φ i z = if h : ρ ≤ ‖z.1‖ then
      S.Φ (-(time z * τ ⟨pt i z, hfo i ⟨z, h⟩⟩)) (pt i z) else pt i z := rfl
  have hφin (i : ι) (z) (hz : ‖z.1‖ ≤ ρ) : φ i z = pt i z := by
    rw [hφ]
    split
    · rw [htime_in z hz, zero_mul, neg_zero, S.zero]
    · rfl
  have hφout (i : ι) (z) (hz : ρ ≤ ‖z.1‖) :
      φ i z = S.Φ (-(time z * τ ⟨pt i z, hfo i ⟨z, hz⟩⟩)) (pt i z) := by
    rw [hφ]
    exact dite_eq_left hz
  have hφc (i : ι) : Continuous (φ i) := by
    have h₁ : ContinuousOn (φ i) {z : Disc l | ‖z.1‖ ≤ ρ} :=
      (hptc i).continuousOn.congr fun z hz => hφin i z hz
    have h₂ : ContinuousOn (φ i) out := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : Set.domRestrict out (φ i) =
          fun z : out => S.Φ (-(time z.1 * τ ⟨pt i z.1, hfo i z⟩)) (pt i z.1) :=
        funext fun z => hφout i z.1 z.2
      rw [this]
      exact S.continuous.comp ((((htimec.comp continuous_subtype_val).mul
        (τ.continuous.comp (((hptc i).comp continuous_subtype_val).subtype_mk _))).neg).prodMk
          ((hptc i).comp continuous_subtype_val))
    rw [← continuousOn_univ]
    have hu : (univ : Set (Disc l)) = {z : Disc l | ‖z.1‖ ≤ ρ} ∪ out :=
      (eq_univ_of_forall fun (z : Disc l) =>
        show ‖z.1‖ ≤ ρ ∨ ρ ≤ ‖z.1‖ from le_total _ _).symm
    rw [hu]
    exact h₁.union_of_isClosed h₂
      (isClosed_le continuous_subtype_val.norm continuous_const)
      (isClosed_le continuous_const continuous_subtype_val.norm)
  have hfout (i : ι) (z) (hz : ρ ≤ ‖z.1‖) : f (φ i z) ≤ top := by
    rw [hφout i z hz]
    exact flow_mem_sublevel S _ (hfo i ⟨z, hz⟩) _
      (mul_nonneg (htime0 _) (hτ _).1)
  have hfin (i : ι) (z) (hz : ‖z.1‖ ≤ ρ) : f (φ i z) = level - ‖z.1‖ ^ 2 := by
    rw [hφin i z hz, hfpt, hmin z hz]
  have hflevel (i : ι) (z) : f (φ i z) ≤ level := by
    rcases le_total ‖z.1‖ ρ with hz | hz
    · rw [hfin i z hz]
      exact sub_le_self _ (sq_nonneg _)
    · exact (hfout i z hz).trans htopl.le
  have hflt (i : ι) (z) (hz : z.1 ≠ 0) : f (φ i z) < level := by
    rcases le_total ‖z.1‖ ρ with h | h
    · rw [hfin i z h]
      exact sub_lt_self _ (pow_pos (norm_pos_iff.2 hz) 2)
    · exact (hfout i z h).trans_lt htopl
  have hfsphere (i : ι) (z) (hz : z ∈ discSphere l) : f (φ i z) ≤ a := by
    have h1 : ‖z.1‖ = 1 := hz
    have hz' : ρ ≤ ‖z.1‖ := by linarith
    rw [hφout i z hz', htime1 z h1, one_mul]
    exact (hτ _).2
  have hφpos (i : ι) (z) : 0 < f (φ i z) := by
    have htop0 : 0 < top := ha.trans htopa
    rcases le_total ‖z.1‖ ρ with h | h
    · rw [hfin i z h]
      have h1 := pow_le_pow_left₀ (norm_nonneg _) h 2
      rw [htop] at htop0
      linarith
    · rw [hφout i z h]
      refine (S.value_mem_Ioo ⟨?_, ?_⟩ _).1
      · rw [hfpt, hmout _ h, ← htop]
        exact htop0
      · rw [hfpt]
        exact (sub_le_self _ (sq_nonneg _)).trans_lt (hlb.trans hb)
  let z0 : Disc l := ⟨0, by simp⟩
  have hz0n : ‖z0.1‖ ≤ ρ := by
    change ‖(0 : EuclideanSpace ℝ (Fin l))‖ ≤ ρ
    simpa using hρ0.le
  have hm0 : (⟨(m z0, 0), hball _ (hmn z0)⟩ : modelBall k l L.ε) =
      ⟨0, hball 0 (by simpa using hρ0.le)⟩ :=
    Subtype.ext (Prod.ext (hmin z0 hz0n) rfl)
  have : ContractibleSpace (Disc l) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin l)) 1).contractibleSpace
      ⟨0, by simp⟩
  have : LocallyPathConnectedSpace (Disc l) := by
    have := Slide.stronglyLocallyContractibleSpace_of_convex
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin l)) 1)
    infer_instance
  have hlift (i : ι) : ∃ T : C(Disc l, E), T z0 = t i ⟨0, hball 0 (by simpa using hρ0.le)⟩ ∧
      p ∘ T = φ i := by
    obtain ⟨T, hT, _⟩ := hcov.existsUnique_continuousMap_lifts ⟨φ i, hφc i⟩ z0
      (t i ⟨0, hball 0 (by simpa using hρ0.le)⟩) (by
        rw [ht]
        change _ = φ i z0
        rw [hφin i z0 hz0n, hpt', ← hm0])
    exact ⟨T, hT.1, hT.2⟩
  choose T hT0 hT using hlift
  have hpT (i : ι) (z) : p (T i z) = φ i z := congrFun (hT i) z
  let Φ : ι → C(Disc l, p ⁻¹' (f ⁻¹' Iic b)) := fun i =>
    ⟨fun z => ⟨T i z, show f (p (T i z)) ≤ b by
      rw [hpT]
      exact (hflevel i z).trans hlb.le⟩, (T i).continuous.subtype_mk _⟩
  have hΦ (i) : MapsTo (Φ i) (discSphere l) (sublevelPair p (f ⁻¹' Iic a) (f ⁻¹' Iic b)) :=
    fun z hz => show f (p (T i z)) ≤ a by
      rw [hpT]
      exact hfsphere i z hz
  refine ⟨Φ, hΦ, ?_⟩
  intro β
  let Ia : Set c.total := f ⁻¹' Iic a
  let Ib : Set c.total := f ⁻¹' Iic b
  let S₂ : Set c.total := {x | f x < level - L.ε}
  let S₃ : Set c.total := {x | L.lowered x < level - L.ε}
  let S₄ : Set c.total := {x | f x < level + L.ε}
  have h₁₂ : Ia ⊆ S₂ := fun x (hx : f x ≤ a) => show f x < level - L.ε by linarith
  have h₂₃ : S₂ ⊆ S₃ := fun x hx => (L.lowered_le x).trans_lt hx
  have h₃₄ : S₃ ⊆ S₄ := fun x (hx : L.lowered x < level - L.ε) =>
    (L.lowered_lt_iff x).1 (by linarith)
  have h₄b : S₄ ⊆ Ib := fun x (hx : f x < level + L.ε) => show f x ≤ b by linarith
  have V₅ (n) : Subsingleton (Relative.Homology ℤ (sublevelPair p S₃ Ib) n) := by
    have := V₃ n
    exact (bijective_tripleIn p (A := S₃) h₃₄ h₄b V₄ n).surjective.subsingleton
  let α := fun n => (tripleOut p (Y := Ib) h₁₂).homologyMap n
  let α' := fun n => (tripleIn p (A := S₂) (h₃₄.trans h₄b)).homologyMap n
  have hα (n) : Bijective (α n) := bijective_tripleOut p h₁₂ (h₂₃.trans (h₃₄.trans h₄b)) V₁ n
  have hα' (n) : Bijective (α' n) := bijective_tripleIn p h₂₃ (h₃₄.trans h₄b) V₅ n
  have hαT (g : π) (w : Relative.Homology ℤ (sublevelPair p Ia Ib) l) :
      α l (translateHomology p hπ Ia Ib g l w) = translateHomology p hπ S₂ Ib g l (α l w) := by
    have h₁ := DFunLike.congr_fun (relative_comp (coverTranslate p hπ Ib g) (ContinuousMap.id _)
      (mapsTo_coverTranslate p hπ Ia Ib g) (mapsTo_enlarge p h₁₂)
      (fun _ h => mapsTo_enlarge p h₁₂ (mapsTo_coverTranslate p hπ Ia Ib g h)) l) w
    have h₂ := DFunLike.congr_fun (relative_comp (ContinuousMap.id _) (coverTranslate p hπ Ib g)
      (mapsTo_enlarge p h₁₂) (mapsTo_coverTranslate p hπ S₂ Ib g)
      (fun _ h => mapsTo_coverTranslate p hπ S₂ Ib g (mapsTo_enlarge p h₁₂ h)) l) w
    exact h₁.symm.trans h₂
  have hα'T (g : π) (w : Relative.Homology ℤ (sublevelPair p S₂ S₃) l) :
      α' l (translateHomology p hπ S₂ S₃ g l w) = translateHomology p hπ S₂ Ib g l (α' l w) := by
    have hι := mapsTo_stepMap p (A := S₂) (h₃₄.trans h₄b)
    have h₁ := DFunLike.congr_fun (relative_comp (coverTranslate p hπ S₃ g)
      (stepMap p (h₃₄.trans h₄b)) (mapsTo_coverTranslate p hπ S₂ S₃ g) hι
      (fun _ h => hι (mapsTo_coverTranslate p hπ S₂ S₃ g h)) l) w
    have h₂ := DFunLike.congr_fun (relative_comp (stepMap p (h₃₄.trans h₄b))
      (coverTranslate p hπ Ib g) hι (mapsTo_coverTranslate p hπ S₂ Ib g)
      (fun _ h => mapsTo_coverTranslate p hπ S₂ Ib g (hι h)) l) w
    exact h₁.symm.trans h₂
  have D := quasiIso_discScale l hρ2 hρ0 hε
  obtain ⟨hmi, hM⟩ := quasiIso_model k l hε
  let Ψm := (LinearEquiv.ofBijective _ (D l)).trans (LinearEquiv.ofBijective _ (hM l))
  let κ := discClass l hl2
  let γ := Ψm κ
  let eγ := Ψm.symm.trans (Classical.choice (nonempty_discHomologyEquiv l hl2))
  have hγe : eγ.symm 1 = γ :=
    symm_trans_symm_apply Ψm (Classical.choice (nonempty_discHomologyEquiv l hl2)) 1
  let γq : ι → Relative.Homology ℤ (sublevelPair p S₂ S₃) l := fun i =>
    (Relative.inducedMap ℤ (modelSub k l L.ε) (sublevelPair p S₂ S₃)
      (jm (1, i)) (hjm (1, i))).homologyMap l γ
  have hγq (i) : γq i = (Relative.inducedMap ℤ (modelSub k l L.ε) (sublevelPair p S₂ S₃)
      (jm (1, i)) (hjm (1, i))).homologyMap l γ := rfl
  have hsc (z : Disc l) : ‖(ρ • z.1)‖ ≤ ρ := by
    have h1 : ‖z.1‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    rw [norm_smul, Real.norm_of_nonneg hρ0.le]
    exact mul_le_of_le_one_right hρ0.le h1
  have hsmem (z : Disc l) : ρ • z.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin l)) 1 :=
    mem_closedBall_zero_iff.2 ((hsc z).trans (by linarith))
  let sc : C(Disc l, Disc l) := ⟨fun z => ⟨ρ • z.1, hsmem z⟩,
    (continuous_subtype_val.const_smul ρ).subtype_mk _⟩
  have hTsc (i : ι) (z : Disc l) : T i (sc z) = t i ⟨(ρ • z.1, 0), hball _ (hsc z)⟩ := by
    have h : (fun z => T i (sc z)) = fun z : Disc l => t i ⟨(ρ • z.1, 0), hball _ (hsc z)⟩ := by
      refine hcov.eq_of_comp_eq ((T i).continuous.comp sc.continuous)
        ((t i).continuous.comp (((continuous_subtype_val.const_smul ρ).prodMk
          continuous_const).subtype_mk _)) (funext fun w => ?_) z0 ?_
      · change p (T i (sc w)) = p (t i _)
        rw [hpT, ht, hφin i (sc w) (hsc w), hpt']
        exact congrArg (e i) (Subtype.ext (Prod.ext (hmin (sc w) (hsc w)) rfl))
      · have h0 : sc z0 = z0 := Subtype.ext (smul_zero ρ)
        change T i (sc z0) = t i _
        rw [h0, hT0]
        exact congrArg (t i) (Subtype.ext (Prod.ext (smul_zero ρ).symm rfl))
    exact congrFun h z
  let H : ι → C(unitInterval × Disc l, p ⁻¹' Ib) := fun i =>
    (Φ i).comp ⟨fun q => ⟨((1 - (q.1 : ℝ)) + q.1 * ρ) • q.2.1, by
      have h1 : ‖q.2.1‖ ≤ 1 := mem_closedBall_zero_iff.1 q.2.2
      have h0 := q.1.2.1
      have h2 := q.1.2.2
      have hc0 : 0 ≤ (1 - (q.1 : ℝ)) + q.1 * ρ :=
        add_nonneg (sub_nonneg.2 h2) (mul_nonneg h0 hρ0.le)
      refine mem_closedBall_zero_iff.2 ?_
      rw [norm_smul, Real.norm_of_nonneg hc0]
      refine (mul_le_mul (show (1 - (q.1 : ℝ)) + q.1 * ρ ≤ 1 by nlinarith) h1
        (norm_nonneg _) zero_le_one).trans (one_mul _).le⟩, by
      exact (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).smul
          (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  have hrad (q : unitInterval) (z : Disc l) (hz : z ∈ discSphere l) :
      ρ ≤ ‖((1 - (q : ℝ)) + q * ρ) • z.1‖ := by
    have h1 : ‖z.1‖ = 1 := hz
    have h0 := q.2.1
    have h2 := q.2.2
    have hc0 : 0 ≤ (1 - (q : ℝ)) + q * ρ :=
      add_nonneg (sub_nonneg.2 h2) (mul_nonneg h0 hρ0.le)
    rw [norm_smul, Real.norm_of_nonneg hc0, h1, mul_one]
    nlinarith
  have hH0 (i) (z : Disc l) : H i (0, z) = Φ i z := by
    refine congrArg (Φ i) (Subtype.ext ?_)
    change ((1 - ((0 : unitInterval) : ℝ)) + ((0 : unitInterval) : ℝ) * ρ) • z.1 = z.1
    rw [Set.Icc.coe_zero, sub_zero, zero_mul, add_zero, one_smul]
  have hH1 (i) (z : Disc l) : H i (1, z) = Φ i (sc z) := by
    refine congrArg (Φ i) (Subtype.ext ?_)
    change ((1 - ((1 : unitInterval) : ℝ)) + ((1 : unitInterval) : ℝ) * ρ) • z.1 = ρ • z.1
    rw [Set.Icc.coe_one, sub_self, one_mul, zero_add]
  have hHf (i) (q : unitInterval) (z) (hz : z ∈ discSphere l) : f (p (H i (q, z)).1) ≤ top := by
    change f (p (T i _)) ≤ top
    rw [hpT]
    exact hfout i _ (hrad q z hz)
  have hhtp (i : ι) : ∃ K : ContinuousMap.Homotopy (Φ i) ((Φ i).comp sc),
      ∀ (r : unitInterval) (z : Disc l), z ∈ discSphere l → f (p (K (r, z)).1) ≤ top :=
    ⟨⟨H i, hH0 i, hH1 i⟩, hHf i⟩
  have hαβ (i : ι) : α l (β i) = α' l (γq i) := by
    obtain ⟨K, hK⟩ := hhtp i
    have h2m : MapsTo (Φ i) (discSphere l) (sublevelPair p S₂ Ib) :=
      fun z hz => h₁₂ (hΦ i hz)
    have htl : top < level - L.ε := by
      change level - ρ ^ 2 < level - L.ε
      rw [hρ2]
      linarith
    have h2s : MapsTo ((Φ i).comp sc) (discSphere l) (sublevelPair p S₂ Ib) := fun z hz => by
      change f (p ((Φ i).comp sc z).1) < level - L.ε
      rw [← K.apply_one]
      exact (hK 1 z hz).trans_lt htl
    have e₁ : α l (β i) = (Relative.inducedMap ℤ (discSphere l) (sublevelPair p S₂ Ib) (Φ i)
        h2m).homologyMap l κ :=
      relative_apply_comp (Φ i) (ContinuousMap.id _) (Φ i) (ContinuousMap.id_comp _) (hΦ i)
        (mapsTo_enlarge p h₁₂) h2m l κ
    have e₂ := DFunLike.congr_fun (relative_eq_of_homotopy (A := discSphere l)
      (B := sublevelPair p S₂ Ib) K (fun r z hz => (hK r z hz).trans_lt htl) h2m h2s l) κ
    let G1 := (modelInclusion k l hε).comp (discScale hρ2 hε)
    have hG1m : MapsTo G1 (discSphere l) (modelSub k l L.ε) :=
      fun z hz => hmi (mapsTo_discScale hρ2 hε hz)
    have e₃ : γ = (Relative.inducedMap ℤ (discSphere l) (modelSub k l L.ε) G1
        hG1m).homologyMap l κ :=
      relative_apply_comp (discScale hρ2 hε) (modelInclusion k l hε) G1 rfl
        (mapsTo_discScale hρ2 hε) hmi hG1m l κ
    have hcomp : ((stepMap p (h₃₄.trans h₄b)).comp ((jm (1, i)).comp G1)) = (Φ i).comp sc := by
      refine ContinuousMap.ext fun z => Subtype.ext ?_
      change (jm (1, i) (G1 z)).1 = T i (sc z)
      rw [htr, one_smul, hTsc]
      rfl
    have hm2 : MapsTo ((jm (1, i)).comp G1) (discSphere l) (sublevelPair p S₂ S₃) :=
      fun z hz => hjm _ (hG1m hz)
    have e₄ : α' l (γq i) = (Relative.inducedMap ℤ (discSphere l) (sublevelPair p S₂ Ib)
        ((Φ i).comp sc) h2s).homologyMap l κ := by
      have h₁ : γq i = (Relative.inducedMap ℤ (discSphere l) (sublevelPair p S₂ S₃)
          ((jm (1, i)).comp G1) hm2).homologyMap l κ := by
        rw [hγq, e₃]
        exact relative_apply_comp G1 (jm (1, i)) _ rfl hG1m (hjm _) hm2 l κ
      rw [h₁]
      exact relative_apply_comp ((jm (1, i)).comp G1) (stepMap p (h₃₄.trans h₄b))
        ((Φ i).comp sc) hcomp hm2 (mapsTo_stepMap p (A := S₂) (h₃₄.trans h₄b)) h2s l κ
    exact e₁.trans (e₂.trans e₄.symm)
  have hsum : Bijective (orbitSum p hπ S₂ S₃ l γq) := by
    have key (w) (hw : eγ.symm 1 = w) : Bijective (orbitSum p hπ S₂ S₃ l fun i =>
        (Relative.inducedMap ℤ (modelSub k l L.ε) (sublevelPair p S₂ S₃)
          (jm (1, i)) (hjm (1, i))).homologyMap l w) :=
      hw ▸ bijective_orbitSum_sheets p hπ (A := S₂) (Y := S₃) jm hjm
        (fun g i z => by rw [htr, htr, one_smul]) (hbij l) eγ
    exact key γ hγe
  obtain ⟨F⟩ := nonempty_liftedFlow S p hcov
  let Y : Set E := p ⁻¹' Ib
  have hlI : level ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans hal, hlb.trans hb⟩
  have h01 (x : c.total) (h1 : level ≤ f x) (h2 : f x ≤ b) : f x ∈ Ioo (0 : ℝ) 1 :=
    ⟨hlI.1.trans_le h1, h2.trans_lt hb⟩
  have htopen (i' : ι) : IsOpenMap (t i') := by
    refine (IsLocalHomeomorph.of_comp (g := p) ?_ hcov.isLocalHomeomorph
      (t i').continuous).isOpenMap
    have : p ∘ t i' = e i' := funext (ht i')
    exact this ▸ (he i').isLocalHomeomorph
  have hsheet (g₁ g₂ : π) (i₁ i₂ : ι) (w₁ w₂ : modelBall k l L.ε)
      (h : g₁ • t i₁ w₁ = g₂ • t i₂ w₂) : g₁ = g₂ ∧ i₁ = i₂ ∧ w₁ = w₂ := by
    have h' : e i₁ w₁ = e i₂ w₂ := by
      have := congrArg p h
      rwa [hπ, hπ, ht, ht] at this
    obtain rfl : i₁ = i₂ := L.eq_of_mem_core (hec i₁ (mem_range_self w₁))
      (h' ▸ hec i₂ (mem_range_self w₂))
    obtain rfl := (he i₁).injective h'
    exact ⟨hfree _ _ _ h, rfl, rfl⟩
  have hper : ∀ i : ι,
      let R := connectedComponentIn
        {y : p ⁻¹' Ib | p y.1 ∈ ξ.rightHandSet i.1} (Φ i ⟨0, by simp⟩)
      (∀ g : π,
        let W := (coverTranslate p hπ Ib g '' R)ᶜ
        ∃ h : MapsTo (ContinuousMap.id (p ⁻¹' Ib)) (sublevelPair p Ia Ib) W,
          let j := (Relative.inducedMap ℤ (sublevelPair p Ia Ib) W (ContinuousMap.id _)
            h).homologyMap l
          (∀ (g' : π) i', (g', i') ≠ (g, i) →
            j (translateHomology p hπ Ia Ib g' l (β i')) = 0) ∧
          ∃ e : Relative.Homology ℤ W l ≃ₗ[ℤ] ℤ,
            e (j (translateHomology p hπ Ia Ib g l (β i))) = 1) ∧
      (∀ (g : π) (w : modelBall k l L.ε), w.1.1 = 0 → ∀ h : g • t i w ∈ p ⁻¹' Ib,
        ⟨g • t i w, h⟩ ∈ coverTranslate p hπ Ib g '' R) ∧
      (∀ (g g' : π) y, y ∈ coverTranslate p hπ Ib g '' R →
        y ∈ coverTranslate p hπ Ib g' '' R → g = g') ∧
      (∀ y : p ⁻¹' Ib, p y.1 ∈ ξ.rightHandSet i.1 → ∃ g : π, y ∈ coverTranslate p hπ Ib g '' R) ∧
      ∀ (g : π) (y y' : p ⁻¹' Ib) (s : ℝ), 0 ≤ s → y'.1 = F.G (-s) y.1 →
        (y' ∈ coverTranslate p hπ Ib g '' R ↔ y ∈ coverTranslate p hπ Ib g '' R) := by
    intro i R
    let q : c.total := i.1
    have hqc : q ∈ f.criticalPoints := i.2.1
    have hqv : f q = level := i.2.2
    let Nm : Set (modelBall k l L.ε) := {w | w.1.1 = 0}
    let N : π → Set E := fun g₁ => (fun w => g₁ • t i w) '' Nm
    let Ball : π → Set E := fun g₁ => range fun w => g₁ • t i w
    have hBallo (g₁ : π) : IsOpen (Ball g₁) :=
      ((isOpenMap_smul g₁).comp (htopen i)).isOpen_range
    have hNB (g₁ : π) : N g₁ ⊆ Ball g₁ := image_subset_range _ _
    have hBd (g₁ g₂ : π) (x : E) (h₁ : x ∈ Ball g₁) (h₂ : x ∈ Ball g₂) : g₁ = g₂ := by
      obtain ⟨w₁, rfl⟩ := h₁
      obtain ⟨w₂, h⟩ := h₂
      exact (hsheet _ _ _ _ _ _ h).1.symm
    have hNf (w : modelBall k l L.ε) (hw : w ∈ Nm) :
        f (e i w) = level + ‖w.1.2‖ ^ 2 ∧ ‖w.1.2‖ ^ 2 < L.ε := by
      have hw1 : w.1.1 = 0 := hw
      have hr : ‖w.1.1‖ ^ 2 + 2 * ‖w.1.2‖ ^ 2 < 2 * L.ε := w.2
      rw [hw1, norm_zero] at hr
      refine ⟨?_, by linarith⟩
      rw [hef, hw1, norm_zero]
      ring
    have hNR (w : modelBall k l L.ε) (hw : w ∈ Nm) : e i w ∈ ξ.rightHandSet q :=
      chart_model_mem_rightHandSet (C i) (hCl i) (e i) (hCe i) w hw
    have hNv (g₁ : π) (x : E) (hx : x ∈ N g₁) :
        p x ∈ ξ.rightHandSet q ∧ level ≤ f (p x) ∧ f (p x) < level + L.ε := by
      obtain ⟨w, hw, rfl⟩ := hx
      obtain ⟨h1, h2⟩ := hNf w hw
      rw [hπ, ht]
      refine ⟨hNR w hw, ?_, ?_⟩ <;> rw [h1]
      · linarith [sq_nonneg ‖w.1.2‖]
      · linarith
    have hfib (x : E) (w : modelBall k l L.ε) (h : p x = e i w) : ∃ g₁ : π, x = g₁ • t i w := by
      obtain ⟨g₁, hg⟩ := hp.apply_eq_iff_mem_orbit.1 (show p x = p (t i w) by rw [ht]; exact h)
      exact ⟨g₁, hg.symm⟩
    have hN2 (x : E) (hx : p x ∈ ξ.rightHandSet q) (hxb : f (p x) ≤ b)
        (hxε : f (p x) < level + L.ε) : ∃ g₁ : π, x ∈ N g₁ := by
      have h1 := le_value_of_mem_rightHandSet hx
      rw [hqv] at h1
      obtain ⟨w, hw, hwe⟩ := exists_chart_model_of_mem_rightHandSet hqc (C i) (hCl i) hε (e i)
        (hCe i) hx (h01 _ h1 hxb) (by rw [hqv]; exact hxε)
      obtain ⟨g₁, hg⟩ := hfib x w hwe.symm
      exact ⟨g₁, w, hw, hg.symm⟩
    let Fq : Set Y := {y | p y.1 ∈ ξ.rightHandSet q}
    have hFv (y : Y) (hy : y ∈ Fq) : level ≤ f (p y.1) ∧ f (p y.1) ≤ b :=
      ⟨hqv ▸ le_value_of_mem_rightHandSet hy, y.2⟩
    have hinv (x : E) (hx : p x ∈ ξ.rightHandSet q) (h1 : level ≤ f (p x)) (h2 : f (p x) ≤ b)
        (s : ℝ) : p (F.G s x) ∈ ξ.rightHandSet q := by
      rw [F.proj]
      exact flow_mem_rightHandSet hqc (h01 _ h1 h2) hx s
    have hdown (x : E) (s : ℝ) (hs : 0 ≤ s) : f (p (F.G (-s) x)) ≤ f (p x) := by
      rw [F.proj]
      exact flow_mem_sublevel S _ le_rfl s hs
    have hstay (x : E) (g₁ : π) (s : ℝ) (hs : F.G (-s) x ∈ N g₁) (s' : ℝ) (hs' : s ≤ s') :
        F.G (-s') x ∈ N g₁ := by
      obtain ⟨h1, h2, h3⟩ := hNv g₁ _ hs
      have hmem (r : ℝ) (hr : s ≤ r) : ∃ g₂ : π, F.G (-r) x ∈ N g₂ := by
        have e1 : F.G (-r) x = F.G (-(r - s)) (F.G (-s) x) := by
          rw [F.add hcov]
          congr 1
          ring
        have hd := hdown (F.G (-s) x) (r - s) (sub_nonneg.2 hr)
        refine hN2 _ ?_ ?_ ?_
        · rw [e1]
          exact hinv _ h1 h2 (h3.le.trans (by linarith)) _
        · rw [e1]
          exact hd.trans (h3.le.trans (by linarith))
        · rw [e1]
          exact hd.trans_lt h3
      have hc : Continuous fun r => F.G (-r) x := (F.continuous_time x).comp continuous_neg
      have hsub : Ici s ⊆ (fun r => F.G (-r) x) ⁻¹' Ball g₁ := by
        refine IsPreconnected.subset_left_of_subset_union (v := (fun r => F.G (-r) x) ⁻¹'
          ⋃ g₂ ∈ {g₂ : π | g₂ ≠ g₁}, Ball g₂) ((hBallo g₁).preimage hc)
          ((isOpen_biUnion fun g₂ _ => hBallo g₂).preimage hc) ?_ (fun r hr => ?_)
          ⟨s, le_rfl, hNB _ hs⟩ isPreconnected_Ici
        · refine disjoint_left.2 fun r hr hr' => ?_
          obtain ⟨g₂, hg₂, h⟩ := mem_iUnion₂.1 hr'
          exact hg₂ (hBd _ _ _ h hr)
        obtain ⟨g₂, hg₂⟩ := hmem r hr
        by_cases h : g₂ = g₁
        · exact Or.inl (h ▸ hNB _ hg₂)
        · exact Or.inr (mem_iUnion₂.2 ⟨g₂, h, hNB _ hg₂⟩)
      obtain ⟨g₂, hg₂⟩ := hmem s' hs'
      obtain rfl := hBd _ _ _ (hNB _ hg₂) (hsub hs')
      exact hg₂
    let R' : π → Set Y := fun g₁ => {y | ∃ s, 0 ≤ s ∧ F.G (-s) y.1 ∈ N g₁}
    have hR'F (g₁ : π) : R' g₁ ⊆ Fq := by
      rintro y ⟨s, hs, hy⟩
      obtain ⟨h1, h2, h3⟩ := hNv g₁ _ hy
      have := hinv _ h1 h2 (h3.le.trans (by linarith)) s
      rwa [F.add hcov, add_neg_cancel, F.zero] at this
    have hR'd (g₁ g₂ : π) (y : Y) (h₁ : y ∈ R' g₁) (h₂ : y ∈ R' g₂) : g₁ = g₂ := by
      obtain ⟨s₁, -, h₁⟩ := h₁
      obtain ⟨s₂, -, h₂⟩ := h₂
      have k₁ := hstay _ _ _ h₁ _ (le_max_left s₁ s₂)
      have k₂ := hstay _ _ _ h₂ _ (le_max_right s₁ s₂)
      exact hBd _ _ _ (hNB _ k₁) (hNB _ k₂)
    have hev (y : Y) (hy : y ∈ Fq) : ∃ g₁, y ∈ R' g₁ := by
      obtain ⟨h1, h2⟩ := hFv y hy
      have hlim := (Rearrange.mem_rightHandSet_iff ξ (h01 _ h1 h2) hqc).1 hy
      have hlim' := (f.contMDiff.continuous.tendsto q).comp (hlim.comp tendsto_neg_atTop_atBot)
      rw [hqv] at hlim'
      obtain ⟨s, hs, hs0⟩ := ((hlim'.eventually_lt_const (show level < level + L.ε by
        linarith)).and (eventually_ge_atTop 0)).exists
      have hs' : f (p (F.G (-s) y.1)) < level + L.ε := by
        rw [F.proj]
        exact hs
      obtain ⟨g₁, hg⟩ := hN2 _ (hinv _ hy h1 h2 _) ((hdown _ _ hs0).trans h2) hs'
      exact ⟨g₁, s, hs0, hg⟩
    have hΦ0 : (Φ i z0).1 = (1 : π) • t i ⟨0, hball 0 (by simpa using hρ0.le)⟩ := by
      change T i z0 = _
      rw [hT0, one_smul]
    have h0N : (⟨0, hball 0 (by simpa using hρ0.le)⟩ : modelBall k l L.ε) ∈ Nm := rfl
    have h0R : Φ i z0 ∈ R' 1 := ⟨0, le_rfl, by
      rw [neg_zero, F.zero, hΦ0]
      exact ⟨_, h0N, rfl⟩⟩
    have hR'c : IsPreconnected (R' 1) := by
      refine isPreconnected_of_forall (Φ i z0) fun y hy => ?_
      obtain ⟨s, hs, hyN⟩ := hy
      have hyF : y ∈ Fq := hR'F 1 ⟨s, hs, hyN⟩
      obtain ⟨h1, h2⟩ := hFv y hyF
      have hmemY (u : Icc (0 : ℝ) s) : F.G (-u.1) y.1 ∈ Y :=
        show f (p (F.G (-u.1) y.1)) ≤ b from (hdown _ _ u.2.1).trans h2
      let path : Icc (0 : ℝ) s → Y := fun u => ⟨F.G (-u.1) y.1, hmemY u⟩
      have hpath : Continuous path :=
        (((F.continuous_time y.1).comp continuous_neg).comp continuous_subtype_val).subtype_mk _
      have hNY : ∀ w ∈ Nm, (1 : π) • t i w ∈ Y := fun w hw => by
        change f (p ((1 : π) • t i w)) ≤ b
        rw [one_smul, ht]
        obtain ⟨h3, h4⟩ := hNf w hw
        rw [h3]
        linarith
      let disk : Nm → Y := fun w => ⟨(1 : π) • t i w.1, hNY w.1 w.2⟩
      have hdisk : Continuous disk :=
        (((t i).continuous.comp continuous_subtype_val).const_smul _).subtype_mk _
      have hNmc : PreconnectedSpace Nm := by
        have hcv : Convex ℝ {z : Model k l | z ∈ modelBall k l L.ε ∧ z.1 = 0} :=
          (convex_modelBall k l L.ε).inter ((convex_singleton (𝕜 := ℝ)
            (0 : EuclideanSpace ℝ (Fin l))).linear_preimage (LinearMap.fst ℝ _ _))
        have : PreconnectedSpace {z : Model k l | z ∈ modelBall k l L.ε ∧ z.1 = 0} :=
          Subtype.preconnectedSpace hcv.isPreconnected
        let incl : {z : Model k l | z ∈ modelBall k l L.ε ∧ z.1 = 0} → Nm :=
          fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
        have hincl : Continuous incl := (continuous_subtype_val.subtype_mk _).subtype_mk _
        have hsurj : Surjective incl := fun w => ⟨⟨w.1.1, w.1.2, w.2⟩, rfl⟩
        exact ⟨hsurj.range_eq ▸ isPreconnected_range hincl⟩
      have hdR : range disk ⊆ R' 1 := by
        rintro _ ⟨w, rfl⟩
        exact ⟨0, le_rfl, by
          rw [neg_zero, F.zero]
          exact ⟨w.1, w.2, rfl⟩⟩
      have hpR : range path ⊆ R' 1 := by
        rintro _ ⟨u, rfl⟩
        refine ⟨s - u.1, sub_nonneg.2 u.2.2, ?_⟩
        change F.G (-(s - u.1)) (F.G (-u.1) y.1) ∈ N 1
        rw [F.add hcov, show -(s - u.1) + -u.1 = -s by ring]
        exact hyN
      have : PreconnectedSpace (Icc (0 : ℝ) s) := Subtype.preconnectedSpace isPreconnected_Icc
      have hend : path ⟨s, hs, le_rfl⟩ ∈ range disk := by
        obtain ⟨w, hw, hwe⟩ := hyN
        exact ⟨⟨w, hw⟩, Subtype.ext hwe⟩
      refine ⟨range disk ∪ range path, union_subset hdR hpR, Or.inl ?_, Or.inr ?_,
        IsPreconnected.union (path ⟨s, hs, le_rfl⟩) hend (mem_range_self _)
          (isPreconnected_range hdisk) (isPreconnected_range hpath)⟩
      · exact ⟨⟨_, h0N⟩, Subtype.ext hΦ0.symm⟩
      · refine ⟨⟨0, le_rfl, hs⟩, Subtype.ext ?_⟩
        change F.G (-0) y.1 = y.1
        rw [neg_zero, F.zero]
    have hRR : R = R' 1 := by
      refine Subset.antisymm (fun y hy => ?_)
        (hR'c.subset_connectedComponentIn h0R (hR'F 1))
      let U : Set π → Set Y := fun G₁ => ⋃ g₁ ∈ G₁, ⋃ s ∈ Ici (0 : ℝ),
        {y : Y | F.G (-s) y.1 ∈ Ball g₁ ∧ f (p (F.G (-s) y.1)) < level + L.ε}
      have hUo (G₁ : Set π) : IsOpen (U G₁) := by
        refine isOpen_biUnion fun g₁ _ => isOpen_biUnion fun s _ => ?_
        have hc : Continuous fun y : Y => F.G (-s) y.1 :=
          (F.continuous_point _).comp continuous_subtype_val
        exact ((hBallo g₁).preimage hc).inter
          (isOpen_lt (f.contMDiff.continuous.comp (p.continuous.comp hc)) continuous_const)
      have hUF (G₁ : Set π) (y : Y) (hyF : y ∈ Fq) (hyU : y ∈ U G₁) : ∃ g₁ ∈ G₁, y ∈ R' g₁ := by
        obtain ⟨g₁, hg₁, hy'⟩ := mem_iUnion₂.1 hyU
        obtain ⟨s, hs, hB, hv⟩ := mem_iUnion₂.1 hy'
        obtain ⟨h1, h2⟩ := hFv y hyF
        obtain ⟨g₂, hg₂⟩ := hN2 _ (hinv _ hyF h1 h2 _) ((hdown _ _ hs).trans h2) hv
        obtain rfl := hBd _ _ _ (hNB _ hg₂) hB
        exact ⟨g₂, hg₁, s, hs, hg₂⟩
      have hRU (g₁ : π) (G₁ : Set π) (hg : g₁ ∈ G₁) : R' g₁ ⊆ U G₁ := by
        rintro y ⟨s, hs, hyN⟩
        exact mem_iUnion₂.2 ⟨g₁, hg, mem_iUnion₂.2 ⟨s, hs, hNB _ hyN, (hNv _ _ hyN).2.2⟩⟩
      have hsub : R ⊆ Fq := connectedComponentIn_subset _ _
      have hR0 : Φ i z0 ∈ R := mem_connectedComponentIn (hR'F 1 h0R)
      by_contra hy1
      obtain ⟨g₁, hg₁⟩ := hev y (hsub hy)
      have hg1 : g₁ ≠ 1 := fun h => hy1 (h ▸ hg₁)
      obtain ⟨z, hzR, hz1, hz2⟩ := isPreconnected_connectedComponentIn
        (U {1}) (U {g₂ | g₂ ≠ 1}) (hUo _) (hUo _) (fun z hz => by
          obtain ⟨g₂, hg₂⟩ := hev z (hsub hz)
          by_cases h : g₂ = 1
          · exact Or.inl (hRU g₂ {1} h hg₂)
          · exact Or.inr (hRU g₂ {g₂ | g₂ ≠ 1} h hg₂))
        ⟨_, hR0, hRU 1 {1} rfl h0R⟩ ⟨y, hy, hRU g₁ {g₂ | g₂ ≠ 1} hg1 hg₁⟩
      obtain ⟨g₂, hg₂, k₂⟩ := hUF _ z (hsub hzR) hz1
      obtain ⟨g₃, hg₃, k₃⟩ := hUF _ z (hsub hzR) hz2
      exact hg₃ ((hR'd _ _ _ k₃ k₂).trans hg₂)
    have hRtr (g₁ : π) : coverTranslate p hπ Ib g₁ '' R = R' g₁ := by
      have hGN (s : ℝ) (x : E) (g₂ : π) :
          F.G (-s) x ∈ N g₂ → F.G (-s) (g₁ • x) ∈ N (g₁ * g₂) := by
        rintro ⟨w, hw, hwe⟩
        rw [F.smul hcov hπ, ← hwe]
        exact ⟨w, hw, mul_smul g₁ g₂ (t i w)⟩
      rw [hRR]
      refine Subset.antisymm ?_ fun y hy => ?_
      · rintro _ ⟨y, ⟨s, hs, h⟩, rfl⟩
        refine ⟨s, hs, ?_⟩
        have := hGN s y.1 1 h
        rwa [mul_one] at this
      obtain ⟨s, hs, h⟩ := hy
      have hmemY : g₁⁻¹ • y.1 ∈ Y := show f (p (g₁⁻¹ • y.1)) ≤ b by
        rw [hπ]
        exact y.2
      refine ⟨⟨g₁⁻¹ • y.1, hmemY⟩, ⟨s, hs, ?_⟩, Subtype.ext (smul_inv_smul g₁ y.1)⟩
      change F.G (-s) (g₁⁻¹ • y.1) ∈ N 1
      obtain ⟨w, hw, hwe⟩ := h
      rw [F.smul hcov hπ, ← hwe]
      exact ⟨w, hw, (one_smul π (t i w)).trans (inv_smul_smul g₁ (t i w)).symm⟩
    refine ⟨fun g => ?_, fun g w hw h => ?_, fun g g' y h₁ h₂ => ?_, fun y hy => ?_,
      fun g y y' s hs hyy => ?_⟩
    rotate_left
    · rw [hRtr]
      refine ⟨0, le_rfl, ?_⟩
      rw [neg_zero, F.zero]
      exact ⟨w, hw, rfl⟩
    · rw [hRtr] at h₁ h₂
      exact hR'd _ _ _ h₁ h₂
    · obtain ⟨g₁, hg₁⟩ := hev y hy
      exact ⟨g₁, by rwa [hRtr]⟩
    · rw [hRtr]
      constructor
      · rintro ⟨r, hr, h⟩
        refine ⟨r + s, add_nonneg hr hs, ?_⟩
        rw [hyy, F.add hcov, ← neg_add] at h
        exact h
      · rintro ⟨r, hr, h⟩
        have h' := hstay _ _ _ h _ (le_max_left r s)
        refine ⟨max r s - s, sub_nonneg.2 (le_max_right _ _), ?_⟩
        rw [hyy, F.add hcov, show -(max r s - s) + -s = -max r s by ring]
        exact h'
    intro W
    have hWR : W = (R' g)ᶜ := congrArg compl (hRtr g)
    have hAW (g₁ : π) : MapsTo (ContinuousMap.id (p ⁻¹' Ib)) (sublevelPair p Ia Ib) (R' g₁)ᶜ :=
      fun y (hy : f (p y.1) ≤ a) h => by
        have := (hFv y (hR'F g₁ h)).1
        linarith
    have hW : MapsTo (ContinuousMap.id (p ⁻¹' Ib)) (sublevelPair p Ia Ib) W := hWR ▸ hAW g
    refine ⟨hW, ?_⟩
    intro j
    have hmain : ∀ (W' : Set (p ⁻¹' Ib)) (hW' : MapsTo (ContinuousMap.id (p ⁻¹' Ib))
        (sublevelPair p Ia Ib) W'), W' = (R' g)ᶜ →
        let j' := (Relative.inducedMap ℤ (sublevelPair p Ia Ib) W' (ContinuousMap.id _)
          hW').homologyMap l
        (∀ (g' : π) i', (g', i') ≠ (g, i) → j' (translateHomology p hπ Ia Ib g' l (β i')) = 0) ∧
          ∃ e : Relative.Homology ℤ W' l ≃ₗ[ℤ] ℤ,
            e (j' (translateHomology p hπ Ia Ib g l (β i))) = 1 := by
      rintro W' hW' rfl j'
      have hcompβ (g' : π) (i' : ι)
          (hm : MapsTo ((coverTranslate p hπ Ib g').comp (Φ i')) (discSphere l) (R' g)ᶜ) :
          j' (translateHomology p hπ Ia Ib g' l (β i')) =
            (Relative.inducedMap ℤ (discSphere l) (R' g)ᶜ
              ((coverTranslate p hπ Ib g').comp (Φ i')) hm).homologyMap l κ := by
        have m1 : MapsTo ((coverTranslate p hπ Ib g').comp (Φ i')) (discSphere l)
            (sublevelPair p Ia Ib) :=
          fun z hz => mapsTo_coverTranslate p hπ Ia Ib g' (hΦ i' hz)
        have h₁ := DFunLike.congr_fun (relative_comp (Φ i') (coverTranslate p hπ Ib g') (hΦ i')
          (mapsTo_coverTranslate p hπ Ia Ib g') m1 l) κ
        have h₂ := DFunLike.congr_fun (relative_comp ((coverTranslate p hπ Ib g').comp (Φ i'))
          (ContinuousMap.id _) m1 hW' hm l) κ
        exact (congrArg j' h₁.symm).trans h₂.symm
      refine ⟨fun g' i' hne => ?_, ?_⟩
      · have hall (z : Disc l) : coverTranslate p hπ Ib g' (Φ i' z) ∈ (R' g)ᶜ := by
          intro h
          have h1 := (hFv _ (hR'F g h)).1
          have h2 := hR'F g h
          change level ≤ f (p (g' • T i' z)) at h1
          change p (g' • T i' z) ∈ ξ.rightHandSet q at h2
          rw [hπ, hpT] at h1 h2
          have hz : z.1 = 0 := by
            by_contra hz
            exact (hflt i' z hz).not_ge h1
          have hzz : z = z0 := Subtype.ext hz
          have hi' : φ i' z0 = i'.1 := by
            rw [hφin i' z0 hz0n, hpt', hm0]
            exact chart_model_center (C i') (hCl i') (e i') (hCe i') _ rfl
          rw [hzz, hi'] at h2
          have hii : i'.1 = q := eq_of_mem_rightHandSet_of_value hqc
            (i'.2.2.symm ▸ hlI) h2 (i'.2.2.trans hqv.symm)
          obtain rfl : i' = i := Subtype.ext hii
          have hfix : F.G (-0) (g' • T i' z) = g' • t i' ⟨0, hball 0 (by simpa using hρ0.le)⟩ := by
            rw [neg_zero, F.zero, hzz, hT0]
          have hg' : coverTranslate p hπ Ib g' (Φ i' z) ∈ R' g' := ⟨0, le_rfl, by
            change F.G (-0) (g' • T i' z) ∈ N g'
            rw [hfix]
            exact ⟨_, h0N, rfl⟩⟩
          exact hne (by rw [hR'd _ _ _ hg' h])
        rw [hcompβ g' i' (fun z _ => hall z)]
        exact DFunLike.congr_fun (relative_eq_zero _ _ hall l) κ
      have hone : ∀ (g₁ : π), ∃ Ψ : Relative.Homology ℤ (discSphere l) l ≃ₗ[ℤ]
          Relative.Homology ℤ (R' 1)ᶜ l,
          ∀ (hm : MapsTo (Φ i) (discSphere l) (R' 1)ᶜ),
            Ψ κ = (Relative.inducedMap ℤ (discSphere l) (R' 1)ᶜ (Φ i) hm).homologyMap l κ := by
        intro _
        let Z : Set (p ⁻¹' Ib) := {y | f (p y.1) < level + L.ε}
        let VZ : Set Z := {z | z.1 ∉ R' 1}
        have hR'back (y : p ⁻¹' Ib) (hy : y ∉ R' 1) (u : ℝ) (hu : 0 ≤ u)
            (hm : F.G (-u) y.1 ∈ Y) : (⟨F.G (-u) y.1, hm⟩ : Y) ∉ R' 1 := by
          rintro ⟨s, hs, h⟩
          refine hy ⟨s + u, add_nonneg hs hu, ?_⟩
          change F.G (-s) (F.G (-u) y.1) ∈ N 1 at h
          rwa [F.add hcov, ← neg_add] at h
        obtain ⟨α₁, hα₁, hα₂⟩ : ∃ α₁, level < α₁ ∧ α₁ < level + L.ε / 2 :=
          exists_between (by linarith)
        have hDd := descending S (α := α₁) (β := b) (hlI.1.trans hα₁) hb fun q' hq' hm => by
          have := hcrit q' hq' ⟨hal.le.trans (hα₁.le.trans hm.1), hm.2⟩
          exact (hm.1.trans_eq this).not_gt hα₁
        obtain ⟨τ', hτ'⟩ := hDd.exists_hittingTime hα₂ (by linarith)
        have hyb (y : p ⁻¹' Ib) : f (p y.1) ≤ b := y.2
        let τy : p ⁻¹' Ib → ℝ := fun y => τ' ⟨p y.1, hyb y⟩
        have hτc : Continuous τy :=
          τ'.continuous.comp ((p.continuous.comp continuous_subtype_val).subtype_mk _)
        have hτ0 (y) : 0 ≤ τy y := (hτ' _).1
        have hdm (s : unitInterval) (y : p ⁻¹' Ib) : 0 ≤ (s : ℝ) * τy y :=
          mul_nonneg s.2.1 (hτ0 y)
        have hdY (s : unitInterval) (y : p ⁻¹' Ib) : F.G (-((s : ℝ) * τy y)) y.1 ∈ Y :=
          show f (p (F.G (-((s : ℝ) * τy y)) y.1)) ≤ b from (hdown _ _ (hdm s y)).trans (hyb y)
        let K : unitInterval × (p ⁻¹' Ib) → p ⁻¹' Ib :=
          fun w => ⟨F.G (-((w.1 : ℝ) * τy w.2)) w.2.1, hdY _ _⟩
        have hKc : Continuous K :=
          (F.continuous.comp ((((continuous_subtype_val.comp continuous_fst).mul
            (hτc.comp continuous_snd)).neg).prodMk
              (continuous_subtype_val.comp continuous_snd))).subtype_mk _
        have hK0 (y) : K (0, y) = y := Subtype.ext (by
          change F.G (-(((0 : unitInterval) : ℝ) * τy y)) y.1 = y.1
          rw [Set.Icc.coe_zero, zero_mul, neg_zero, F.zero])
        have hKZ (s) (y) (hy : y ∈ Z) : K (s, y) ∈ Z :=
          show f (p (F.G (-((s : ℝ) * τy y)) y.1)) < level + L.ε from
            (hdown _ _ (hdm s y)).trans_lt hy
        have hKR (s) (y) (hy : y ∉ R' 1) : K (s, y) ∉ R' 1 := hR'back y hy _ (hdm s y) _
        have hK1 (y) : K (1, y) ∈ Z := by
          change f (p (F.G (-(((1 : unitInterval) : ℝ) * τy y)) y.1)) < level + L.ε
          rw [Set.Icc.coe_one, one_mul, F.proj]
          exact (hτ' _).2.trans_lt (by linarith)
        let iZ : C(Z, p ⁻¹' Ib) := ⟨Subtype.val, continuous_subtype_val⟩
        have hiZ : MapsTo iZ VZ (R' 1)ᶜ := fun _ h => h
        have hdef : (Relative.inducedMap ℤ VZ (R' 1)ᶜ iZ hiZ).QuasiIso := by
          refine Relative.quasiIso_of_pair ℤ _ _ _ hiZ ?_ ?_
          · exact quasiIso_inclusion_of_deformation Z ⟨K, hKc⟩ hK0 hKZ hK1
          let back : C(((R' 1)ᶜ : Set (p ⁻¹' Ib)), VZ) :=
            ⟨fun y => ⟨⟨K (1, y.1), hK1 _⟩, hKR _ _ y.2⟩,
              ((hKc.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _).subtype_mk _⟩
          refine Homology.quasiIso_of_homotopy_inverse ℤ _ back ?_ ?_
          · refine ContinuousMap.Homotopic.symm ⟨?_⟩
            exact
              { toFun := fun w => ⟨⟨K (w.1, w.2.1.1), hKZ _ _ w.2.1.2⟩, hKR _ _ w.2.2⟩
                continuous_toFun := ((hKc.comp (continuous_fst.prodMk (continuous_subtype_val.comp
                  (continuous_subtype_val.comp continuous_snd)))).subtype_mk _).subtype_mk _
                map_zero_left := fun w => Subtype.ext (Subtype.ext (hK0 _))
                map_one_left := fun _ => rfl }
          · refine ContinuousMap.Homotopic.symm ⟨?_⟩
            exact
              { toFun := fun w => ⟨K (w.1, w.2.1), hKR _ _ w.2.2⟩
                continuous_toFun := (hKc.comp (continuous_fst.prodMk
                  (continuous_subtype_val.comp continuous_snd))).subtype_mk _
                map_zero_left := fun w => Subtype.ext (hK0 _)
                map_one_left := fun _ => rfl }
        have hnm (w : normalModel k l L.ε) : radius w.1 < 2 * L.ε := w.2.1
        let tn : normalModel k l L.ε → E := fun w => t i ⟨w.1, hnm w⟩
        have htnc : Continuous tn :=
          (t i).continuous.comp (continuous_subtype_val.subtype_mk _)
        have hfe (w : modelBall k l L.ε) :
            f (p (t i w)) < level + L.ε ↔ ‖w.1.2‖ ^ 2 - ‖w.1.1‖ ^ 2 < L.ε := by
          rw [ht, hef]
          constructor <;> intro h <;> linarith
        have htnZ (w) : f (p (tn w)) < level + L.ε := (hfe _).2 w.2.2
        have htnY (w) : tn w ∈ Y := show f (p (tn w)) ≤ b from (htnZ w).le.trans (by linarith)
        let O : Set Z := {z | z.1.1 ∈ Ball 1}
        have hOo : IsOpen O :=
          (hBallo 1).preimage (continuous_subtype_val.comp continuous_subtype_val)
        have hBall1 (w : modelBall k l L.ε) : t i w ∈ Ball 1 := ⟨w, one_smul _ _⟩
        let h₀ : normalModel k l L.ε → O := fun w =>
          ⟨⟨⟨tn w, htnY w⟩, htnZ w⟩, hBall1 _⟩
        have htinj : Injective (t i) := fun a b h => by
          have := congrArg p h
          rw [ht, ht] at this
          exact (he i).injective this
        have htemb : IsOpenEmbedding (t i) :=
          .of_continuous_injective_isOpenMap (t i).continuous htinj (htopen i)
        have h₀e : IsEmbedding h₀ := by
          have hc : Continuous h₀ :=
            ((htnc.subtype_mk _).subtype_mk _).subtype_mk _
          refine IsEmbedding.of_comp hc (continuous_subtype_val.comp
            (continuous_subtype_val.comp continuous_subtype_val)) ?_
          exact htemb.isEmbedding.comp (IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _)
            continuous_subtype_val IsEmbedding.subtypeVal)
        have h₀s : Surjective h₀ := by
          rintro ⟨⟨⟨x, hxY⟩, hxZ⟩, hxB⟩
          obtain ⟨w, hw⟩ := hxB
          have hw' : t i w = x := by simpa using hw
          have hwm : w.1 ∈ normalModel k l L.ε := by
            refine ⟨w.2, (hfe w).1 ?_⟩
            rw [hw']
            exact hxZ
          exact ⟨⟨w.1, hwm⟩, Subtype.ext (Subtype.ext (Subtype.ext hw'))⟩
        let hh := h₀e.toHomeomorphOfSurjective h₀s
        have hNZ (x : Y) (hx : x ∈ Z) : x ∈ R' 1 ↔ x.1 ∈ N 1 := by
          refine ⟨fun h => ?_, fun h => ⟨0, le_rfl, by rwa [neg_zero, F.zero]⟩⟩
          obtain ⟨g₂, hg₂⟩ := hN2 _ (hR'F 1 h) x.2 hx
          obtain rfl := hR'd _ _ _ (show x ∈ R' g₂ from
            ⟨0, le_rfl, by rwa [neg_zero, F.zero]⟩) h
          exact hg₂
        let incl : C(O, Z) := ⟨Subtype.val, continuous_subtype_val⟩
        have hN1 (w : modelBall k l L.ε) : t i w ∈ N 1 ↔ w.1.1 = 0 := by
          refine ⟨fun ⟨w', hw', h⟩ => ?_, fun h => ⟨w, h, one_smul _ _⟩⟩
          have h' : t i w' = t i w := by simpa using h
          exact htinj h' ▸ hw'
        have hVo : IsOpen VZ := by
          refine isOpen_iff_forall_mem_open.2 fun z hz => ?_
          have hzZ : f (p z.1.1) < level + L.ε := z.2
          have hzN : z.1.1 ∉ N 1 := fun h => hz ((hNZ z.1 z.2).2 h)
          have hback (O' : Set E) (hO' : IsOpen O') (hzO : z.1.1 ∈ O')
              (hd : ∀ x ∈ O', f (p x) < level + L.ε → x ∉ N 1) :
              ∃ U ⊆ VZ, IsOpen U ∧ z ∈ U := by
            refine ⟨{w : Z | w.1.1 ∈ O'}, fun w hw h => hd _ hw w.2 ((hNZ w.1 w.2).1 h),
              hO'.preimage (continuous_subtype_val.comp continuous_subtype_val), hzO⟩
          by_cases hr : p z.1.1 ∈ range (e i)
          · obtain ⟨w, hw⟩ := hr
            obtain ⟨g₂, hg₂⟩ := hfib _ w hw.symm
            by_cases hg : g₂ = 1
            · rw [hg, one_smul] at hg₂
              have hw1 : w.1.1 ≠ 0 := fun h => hzN (hg₂ ▸ (hN1 w).2 h)
              refine hback (t i '' {w | w.1.1 ≠ 0}) (htopen i _ (isOpen_ne.preimage
                (continuous_fst.comp continuous_subtype_val))) ⟨w, hw1, hg₂.symm⟩ ?_
              rintro _ ⟨w', hw', rfl⟩ -
              exact fun h => hw' ((hN1 w').1 h)
            · refine hback (Ball g₂) (hBallo g₂) ⟨w, hg₂.symm⟩ fun x hx _ h => ?_
              exact hg (hBd _ _ _ hx (hNB _ h))
          obtain ⟨δ, hδ1, hδ2⟩ : ∃ δ, max (f (p z.1.1) - level) 0 < δ ∧ δ < L.ε :=
            exists_between (max_lt (by linarith) hε)
          let Kδ : Set (modelBall k l L.ε) := {w | w.1.1 = 0 ∧ ‖w.1.2‖ ^ 2 ≤ δ}
          have hKc : IsCompact (e i '' Kδ) := by
            refine IsCompact.image ?_ (e i).continuous
            refine (Topology.IsInducing.subtypeVal.isCompact_iff).2 ?_
            let KM : Set (Model k l) := {z | z.1 = 0 ∧ ‖z.2‖ ^ 2 ≤ δ}
            have hKr (z) (hz : z ∈ KM) : radius z < 2 * L.ε := by
              unfold radius
              rw [hz.1, norm_zero]
              have := hz.2
              nlinarith
            have himg : Subtype.val '' Kδ = KM := by
              refine Set.ext fun z => ⟨?_, fun hz => ⟨⟨z, hKr z hz⟩, hz, rfl⟩⟩
              rintro ⟨w, hw, rfl⟩
              exact hw
            have hKcl : IsClosed KM :=
              (isClosed_eq continuous_fst continuous_const).inter
                (isClosed_le (continuous_snd.norm.pow 2) continuous_const)
            refine himg ▸ (isCompact_radius_le (2 * δ)).of_isClosed_subset hKcl fun z hz => ?_
            change radius z ≤ 2 * δ
            unfold radius
            rw [hz.1, norm_zero]
            have := hz.2
            nlinarith
          refine hback (p ⁻¹' ((e i '' Kδ)ᶜ ∩ {x | f x < level + δ}))
            ((hKc.isClosed.isOpen_compl.inter
              (isOpen_lt f.contMDiff.continuous continuous_const)).preimage p.continuous)
            ⟨fun h => hr (image_subset_range _ _ h), ?_⟩ ?_
          · change f (p z.1.1) < level + δ
            linarith [le_max_left (f (p z.1.1) - level) 0]
          · rintro x ⟨hxK, hxv⟩ - ⟨w, hw, rfl⟩
            have hxv' : f (p ((1 : π) • t i w)) < level + δ := hxv
            rw [one_smul, ht, (hNf w hw).1] at hxv'
            refine hxK ⟨w, ⟨hw, by linarith⟩, ?_⟩
            change e i w = p ((1 : π) • t i w)
            rw [one_smul, ht]
        have hcover : range incl ∪ VZ = univ := by
          refine eq_univ_of_forall fun z => ?_
          by_cases h : z.1 ∈ R' 1
          · exact Or.inl ⟨⟨z, hNB 1 ((hNZ z.1 z.2).1 h)⟩, rfl⟩
          · exact Or.inr h
        have hex := Relative.excision ℤ incl hVo hOo.isOpenEmbedding_subtypeVal hcover
        have hpre : hh ⁻¹' (incl ⁻¹' VZ) = normalPunctured k l L.ε := by
          refine Set.ext fun w => ?_
          change (⟨tn w, htnY w⟩ : Y) ∉ R' 1 ↔ w.1.1 ≠ 0
          rw [hNZ _ (htnZ w)]
          exact not_congr (hN1 _)
        have hhom : ∀ (U : Set (normalModel k l L.ε)), hh ⁻¹' (incl ⁻¹' VZ) = U →
            ∀ hU : MapsTo hh U (incl ⁻¹' VZ),
              (Relative.inducedMap ℤ U (incl ⁻¹' VZ) hh hU).QuasiIso := by
          rintro _ rfl _
          exact Relative.quasiIso_homeomorph ℤ (incl ⁻¹' VZ) hh (hVo.preimage incl.continuous)
        have hhU : MapsTo hh (normalPunctured k l L.ε) (incl ⁻¹' VZ) := fun w hw => by
          rwa [← hpre] at hw
        have hhq := hhom _ hpre hhU
        obtain ⟨hn1, hN1q⟩ := quasiIso_normal k l hε
        obtain ⟨ha1, hA1q⟩ := quasiIso_annulus l hε
        let Ψ := (((((LinearEquiv.ofBijective _ (D l)).trans
          (LinearEquiv.ofBijective _ (hA1q l))).trans (LinearEquiv.ofBijective _ (hN1q l))).trans
          (LinearEquiv.ofBijective _ (hhq l))).trans (LinearEquiv.ofBijective _ (hex l))).trans
          (LinearEquiv.ofBijective _ (hdef l))
        refine ⟨Ψ, fun hm => ?_⟩
        let G1 : C(Disc l, ball l L.ε) := discScale hρ2 hε
        let G2 : C(Disc l, ball l L.ε) := (ContinuousMap.id _).comp G1
        let G3 : C(Disc l, normalModel k l L.ε) := (normalInclusion k l hε).comp G2
        let G4 : C(Disc l, O) := (hh : C(normalModel k l L.ε, O)).comp G3
        let G5 : C(Disc l, Z) := incl.comp G4
        let G6 : C(Disc l, p ⁻¹' Ib) := iZ.comp G5
        have m1 : MapsTo G1 (discSphere l) (annulus l L.ε) := mapsTo_discScale hρ2 hε
        have m2 : MapsTo G2 (discSphere l) (punctured l L.ε) := fun z hz => ha1 (m1 hz)
        have m3 : MapsTo G3 (discSphere l) (normalPunctured k l L.ε) := fun z hz => hn1 (m2 hz)
        have m4 : MapsTo G4 (discSphere l) (incl ⁻¹' VZ) := fun z hz => hhU (m3 hz)
        have m5 : MapsTo G5 (discSphere l) VZ := fun z hz => m4 hz
        have m6 : MapsTo G6 (discSphere l) (R' 1)ᶜ := fun z hz => hiZ (m5 hz)
        have c2 := DFunLike.congr_fun (relative_comp G1 (ContinuousMap.id _) m1 ha1 m2 l) κ
        have c3 := DFunLike.congr_fun (relative_comp G2 (normalInclusion k l hε) m2 hn1 m3 l) κ
        have c4 := DFunLike.congr_fun (relative_comp G3 (hh : C(normalModel k l L.ε, O)) m3 hhU
          m4 l) κ
        have c5 := DFunLike.congr_fun (relative_comp G4 incl m4 (fun _ h => h) m5 l) κ
        have c6 := DFunLike.congr_fun (relative_comp G5 iZ m5 hiZ m6 l) κ
        have hΨκ : Ψ κ = (Relative.inducedMap ℤ (discSphere l) (R' 1)ᶜ G6 m6).homologyMap l κ := by
          refine Eq.trans ?_ c6.symm
          refine congrArg ((Relative.inducedMap ℤ VZ (R' 1)ᶜ iZ hiZ).homologyMap l) ?_
          refine Eq.trans ?_ c5.symm
          refine congrArg ((Relative.inducedMap ℤ (incl ⁻¹' VZ) VZ incl
            (fun _ h => h)).homologyMap l) ?_
          refine Eq.trans ?_ c4.symm
          refine congrArg ((Relative.inducedMap ℤ (normalPunctured k l L.ε) (incl ⁻¹' VZ)
            (hh : C(normalModel k l L.ε, O)) hhU).homologyMap l) ?_
          refine Eq.trans ?_ c3.symm
          refine congrArg ((Relative.inducedMap ℤ (punctured l L.ε) (normalPunctured k l L.ε)
            (normalInclusion k l hε) hn1).homologyMap l) ?_
          exact c2.symm
        have hG6' : G6 = (Φ i).comp sc := by
          refine ContinuousMap.ext fun z => Subtype.ext ?_
          change t i _ = T i (sc z)
          rw [hTsc]
          rfl
        have hms : MapsTo ((Φ i).comp sc) (discSphere l) (R' 1)ᶜ := hG6' ▸ m6
        refine hΨκ.trans ?_
        rw [relative_congr hG6' m6 hms l]
        obtain ⟨K, hK⟩ := hhtp i
        refine (DFunLike.congr_fun (relative_eq_of_homotopy (A := discSphere l) (B := (R' 1)ᶜ) K
          (fun r z hz h => ?_) hm hms l) κ).symm
        exact (hK r z hz).not_gt (htopl.trans_le (hFv _ (hR'F 1 h)).1)
      obtain ⟨Ψ, hΨ⟩ := hone 1
      have hm1 : MapsTo (Φ i) (discSphere l) (R' 1)ᶜ := fun z hz h => by
        obtain ⟨K, hK⟩ := hhtp i
        have h0 := hK 0 z hz
        rw [K.apply_zero] at h0
        exact h0.not_gt (htopl.trans_le (hFv _ (hR'F 1 h)).1)
      have htrR (g₁ g₂ : π) : MapsTo (coverTranslate p hπ Ib g₁) (R' g₂)ᶜ (R' (g₁ * g₂))ᶜ := by
        intro y hy h
        refine hy ?_
        rw [← hRtr] at h ⊢
        obtain ⟨r, hr, hre⟩ := h
        refine ⟨r, hr, Subtype.ext ?_⟩
        have := congrArg (fun w : p ⁻¹' Ib => g₁⁻¹ • w.1) hre
        change g₁⁻¹ • (g₁ * g₂) • r.1 = g₁⁻¹ • g₁ • y.1 at this
        rwa [mul_smul, inv_smul_smul, inv_smul_smul] at this
      have mg : MapsTo (coverTranslate p hπ Ib g) (R' 1)ᶜ (R' g)ᶜ := by
        have := htrR g 1
        rwa [mul_one] at this
      have mg' : MapsTo (coverTranslate p hπ Ib g⁻¹) (R' g)ᶜ (R' 1)ᶜ := by
        have := htrR g⁻¹ g
        rwa [inv_mul_cancel] at this
      let Tg := (Relative.inducedMap ℤ (R' 1)ᶜ (R' g)ᶜ (coverTranslate p hπ Ib g) mg).homologyMap l
      have hTgb : Bijective Tg := by
        have k (g₁ g₂ : π) (A₁ A₂ : Set (p ⁻¹' Ib)) (hg : g₁ * g₂ = 1)
            (m₂ : MapsTo (coverTranslate p hπ Ib g₂) A₁ A₂)
            (m₁ : MapsTo (coverTranslate p hπ Ib g₁) A₂ A₁) :
            (Relative.inducedMap ℤ A₂ A₁ (coverTranslate p hπ Ib g₁) m₁).homologyMap l ∘ₗ
              (Relative.inducedMap ℤ A₁ A₂ (coverTranslate p hπ Ib g₂) m₂).homologyMap l =
                LinearMap.id := by
          have hid : (coverTranslate p hπ Ib g₁).comp (coverTranslate p hπ Ib g₂) =
              ContinuousMap.id _ := by
            refine ContinuousMap.ext fun y => Subtype.ext ?_
            change g₁ • g₂ • y.1 = y.1
            rw [smul_smul, hg, one_smul]
          have mc : MapsTo ((coverTranslate p hπ Ib g₁).comp (coverTranslate p hπ Ib g₂)) A₁ A₁ :=
            fun y hy => m₁ (m₂ hy)
          refine (relative_comp _ _ m₂ m₁ mc l).symm.trans ?_
          have midm : MapsTo (ContinuousMap.id (p ⁻¹' Ib)) A₁ A₁ := fun _ h => h
          rw [relative_congr hid mc midm l, relative_self]
        refine Function.bijective_iff_has_inverse.2
          ⟨(Relative.inducedMap ℤ (R' g)ᶜ (R' 1)ᶜ (coverTranslate p hπ Ib g⁻¹) mg').homologyMap l,
            fun w => ?_, fun w => ?_⟩
        · exact LinearMap.congr_fun (k g⁻¹ g _ _ (inv_mul_cancel g) mg mg') w
        · exact LinearMap.congr_fun (k g g⁻¹ _ _ (mul_inv_cancel g) mg' mg) w
      let E' := (Ψ.trans (LinearEquiv.ofBijective Tg hTgb))
      refine ⟨E'.symm.trans (Classical.choice (nonempty_discHomologyEquiv l hl2)), ?_⟩
      have hval : j' (translateHomology p hπ Ia Ib g l (β i)) = E' κ := by
        have mgc : MapsTo ((coverTranslate p hπ Ib g).comp (Φ i)) (discSphere l) (R' g)ᶜ :=
          fun z hz => mg (hm1 hz)
        rw [hcompβ g i mgc]
        have h := DFunLike.congr_fun (relative_comp (Φ i) (coverTranslate p hπ Ib g) hm1 mg
          mgc l) κ
        exact h.trans (congrArg Tg (hΨ hm1).symm)
      let Cd : Relative.Homology ℤ (discSphere l) l ≃ₗ[ℤ] ℤ :=
        Classical.choice (nonempty_discHomologyEquiv l hl2)
      have h1 : Cd (E'.symm (E' κ)) = 1 :=
        (congrArg (fun x => Cd x) (E'.symm_apply_apply κ)).trans (Cd.apply_symm_apply 1)
      exact (congrArg (fun x => (E'.symm.trans Cd) x) hval).trans h1
    exact hmain W hW hWR
  refine ⟨fun i => ?_, fun n hn => ?_, ?_, fun g i => (hper i).1 g, fun i z => ?_,
    fun i z hz => (congrArg f (hpT i z)).trans_lt (hflt i z hz),
    fun i z => (hφpos i z).trans_eq (congrArg f (hpT i z)).symm,
    L.ε, hε, t, fun i => ⟨C i, hCl i, fun w => ?_⟩, ⟨ρ, hρ0, fun i z hz => ⟨hball _ hz, ?_⟩⟩,
    fun i w => ?_, F, fun i => (hper i).2⟩
  · refine ⟨C i, hCl i, ρ, hρ0, fun z hz => ?_⟩
    obtain ⟨w, hw, hwe⟩ := hCe i ⟨(z.1, 0), hball _ hz⟩
    refine ⟨w, hw, hwe.trans ?_⟩
    change _ = p (T i z)
    rw [hpT, hφin i z hz, hpt']
    exact congrArg (e i) (Subtype.ext (Prod.ext (hmin z hz).symm rfl))
  · have := subsingleton_model k l hε hn
    have : Subsingleton (Relative.Homology ℤ (sublevelPair p S₂ S₃) n) :=
      (hbij n).surjective.subsingleton
    have : Subsingleton (Relative.Homology ℤ (sublevelPair p S₂ Ib) n) :=
      (hα' n).surjective.subsingleton
    exact (hα n).injective.subsingleton
  · have heq : (α l) ∘ (orbitSum p hπ Ia Ib l β) = (α' l) ∘ (orbitSum p hπ S₂ S₃ l γq) := by
      have h : (tripleOut p (Y := Ib) h₁₂).homologyMap l ∘ₗ orbitSum p hπ Ia Ib l β =
          (tripleIn p (A := S₂) (h₃₄.trans h₄b)).homologyMap l ∘ₗ
            orbitSum p hπ S₂ S₃ l γq := by
        refine Finsupp.lhom_ext fun x r => ?_
        have h₁ : orbitSum p hπ Ia Ib l β (Finsupp.single x r) =
            r • translateHomology p hπ Ia Ib x.1 l (β x.2) := orbitSum_single p hπ Ia Ib l β x r
        have h₂ : orbitSum p hπ S₂ S₃ l γq (Finsupp.single x r) =
            r • translateHomology p hπ S₂ S₃ x.1 l (γq x.2) :=
          orbitSum_single p hπ S₂ S₃ l γq x r
        refine ((congrArg (α l) h₁).trans (map_zsmul _ r _)).trans (Eq.trans ?_
          ((congrArg (α' l) h₂).trans (map_zsmul _ r _)).symm)
        exact congrArg (r • ·) ((hαT _ _).trans ((congrArg _ (hαβ x.2)).trans (hα'T _ _).symm))
      exact congrArg DFunLike.coe h
    have h : Bijective (α l ∘ orbitSum p hπ Ia Ib l β) := heq ▸ (hα' l).comp hsum
    exact (Bijective.of_comp_iff' (hα l) _).1 h
  · change p (T i z) ∈ _
    rw [hpT]
    have hpt_left : pt i z ∈ ξ.leftHandSet i.1 :=
      chart_model_mem_leftHandSet (C i) (hCl i) (e i) (hCe i) _ rfl
    rcases le_total ‖z.1‖ ρ with hz | hz
    · rw [hφin i z hz]
      exact hpt_left
    · rw [hφout i z hz]
      refine (Slide.flow_mem_leftHandSet_iff ?_ i.2.1 _).2 hpt_left
      have h := hfo i ⟨z, hz⟩
      refine ⟨?_, h.trans_lt (htopl.trans (hlb.trans hb))⟩
      rw [hfpt, hmout _ hz, ← htop]
      exact ha.trans htopa
  · obtain ⟨v, hv, hve⟩ := hCe i w
    exact ⟨v, hv, hve.trans (ht i w).symm⟩
  · change T i z = _
    have hu : ρ⁻¹ • z.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin l)) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hρ0.le,
        inv_mul_le_one₀ hρ0]
      exact hz
    have h := hTsc i ⟨ρ⁻¹ • z.1, hu⟩
    have e₁ : sc ⟨ρ⁻¹ • z.1, hu⟩ = z := Subtype.ext (smul_inv_smul₀ hρ0.ne' z.1)
    rw [e₁] at h
    refine h.trans (congrArg (t i) (Subtype.ext (Prod.ext ?_ rfl)))
    exact smul_inv_smul₀ hρ0.ne' z.1
  · rw [ht, hef]
    have h : ‖w.1.1‖ ^ 2 + 2 * ‖w.1.2‖ ^ 2 < 2 * L.ε := w.2
    linarith [sq_nonneg ‖w.1.1‖]

end Novikov.SmoothCobordism.HandleHomology
