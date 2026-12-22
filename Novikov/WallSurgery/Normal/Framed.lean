module

public import Novikov.WallSurgery.Normal.Complete
public import Novikov.WallSurgery.Immersion.Classification
public import Novikov.WallSurgery.Immersion.PairCollar
public import Novikov.SmoothCobordism.Slide.Interior

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module Bundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Normal

universe u v

open SmoothCobordism (closedModel CompactManifold HandleSphere)
open SmoothCobordism.Slide (ManifoldInterior)

section Solve

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold J ∞ N]

theorem continuous_solve_tangent {C W : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    [FiniteDimensional ℝ C] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {Y : Type*} [TopologicalSpace Y] {b : Y → N} (hb : Continuous b)
    (M : Y → (E × C) →L[ℝ] W) (hM : ∀ y, Bijective (M y))
    (hc : Continuous fun p : {p : Y × TangentBundle J N × C // p.2.1.proj = b p.1} =>
      M p.1.1 ((show E from p.1.2.1.2), p.1.2.2))
    {Z : Type*} [TopologicalSpace Z] {y : Z → Y} (hy : Continuous y) {w : Z → W}
    (hw : Continuous w) (u : Z → E) (c : Z → C) (huc : ∀ z, M (y z) (u z, c z) = w z) :
    Continuous (fun z => (⟨b (y z), u z⟩ : TangentBundle J N)) ∧ Continuous c := by
  suffices h : ∀ z₀, ContinuousAt (fun z => (⟨b (y z), u z⟩ : TangentBundle J N)) z₀ ∧
      ContinuousAt c z₀ from
    ⟨continuous_iff_continuousAt.2 fun z => (h z).1, continuous_iff_continuousAt.2 fun z => (h z).2⟩
  intro z₀
  set e := trivializationAt E (TangentSpace J : N → Type _) (b (y z₀)) with he
  set O : Set Z := (fun z => b (y z)) ⁻¹' e.baseSet with hO
  have hOo : IsOpen O := e.open_baseSet.preimage (hb.comp hy)
  have hz₀ : z₀ ∈ O := show b (y z₀) ∈ e.baseSet from
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace J : N → Type _) (b (y z₀))
  let S : O → (E × C) →L[ℝ] W := fun z =>
    (M (y z.1)).comp ((show E →L[ℝ] E from e.symmL ℝ (b (y z.1))).prodMap
      (ContinuousLinearMap.id ℝ C))
  have hsymm : Continuous fun p : O × E =>
      (⟨b (y p.1.1), e.symm (b (y p.1.1)) p.2⟩ : TangentBundle J N) :=
    e.continuousOn_symm.comp_continuous
      (((hb.comp hy).comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
      fun p => ⟨p.1.2, mem_univ _⟩
  have hS : Continuous S := by
    refine continuous_clm_apply.2 fun v => ?_
    have h₁ : Continuous fun z : O =>
        (⟨(y z.1, (⟨b (y z.1), e.symm (b (y z.1)) v.1⟩ : TangentBundle J N), v.2), rfl⟩ :
          {p : Y × TangentBundle J N × C // p.2.1.proj = b p.1}) :=
      ((hy.comp continuous_subtype_val).prodMk
        ((hsymm.comp (continuous_id.prodMk continuous_const)).prodMk continuous_const)).subtype_mk _
    refine (hc.comp h₁).congr fun z => ?_
    have h₂ : e.symmL ℝ (b (y z.1)) v.1 = e.symm (b (y z.1)) v.1 := e.symmL_apply z.2 v.1
    exact congrArg (fun a => M (y z.1) (a, v.2)) h₂.symm
  have hbij : ∀ z : O, Bijective (S z) := fun z => by
    refine (hM (y z.1)).comp ?_
    have h : Bijective (show E →L[ℝ] E from e.symmL ℝ (b (y z.1))) :=
      bijective_iff_has_inverse.2 ⟨e.continuousLinearMapAt ℝ (b (y z.1)),
        fun a => e.continuousLinearMapAt_symmL z.2 a,
        fun a => e.symmL_continuousLinearMapAt z.2 a⟩
    exact h.prodMap bijective_id
  let T : O → (E × C) ≃L[ℝ] W := fun z =>
    (LinearEquiv.ofBijective (S z).toLinearMap (hbij z)).toContinuousLinearEquiv
  have hTS : ∀ z, (T z : (E × C) →L[ℝ] W) = S z := fun z => rfl
  have hinv : Continuous fun z : O => (S z).inverse := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    have h := (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) (T z)).continuousAt
    rw [hTS] at h
    exact h.comp hS.continuousAt
  set q : O → E × C := fun z => (S z).inverse (w z.1) with hq
  have hqc : Continuous q := hinv.clm_apply (hw.comp continuous_subtype_val)
  have hSq : ∀ z : O, S z (q z) = w z.1 := fun z => by
    have h : (S z).inverse = ((T z).symm : W →L[ℝ] E × C) := by
      rw [← hTS, ContinuousLinearMap.inverse_equiv]
    change S z ((S z).inverse (w z.1)) = w z.1
    rw [h]
    exact (T z).apply_symm_apply _
  have hsol : ∀ z : O, (show E from e.symm (b (y z.1)) (q z).1) = u z.1 ∧ (q z).2 = c z.1 := by
    intro z
    have h := (hM (y z.1)).injective ((hSq z).trans (huc z.1).symm)
    exact ⟨(e.symmL_apply z.2 (q z).1).symm.trans (congrArg Prod.fst h), congrArg Prod.snd h⟩
  have key : Continuous (fun z : O => (⟨b (y z.1), u z.1⟩ : TangentBundle J N)) ∧
      Continuous fun z : O => c z.1 := by
    constructor
    · refine (hsymm.comp (continuous_id.prodMk hqc.fst)).congr fun z => ?_
      exact congrArg (TotalSpace.mk (b (y z.1))) (hsol z).1
    · exact hqc.snd.congr fun z => (hsol z).2
  refine ⟨?_, ?_⟩
  · exact (continuousOn_iff_continuous_domRestrict.2 key.1).continuousAt (hOo.mem_nhds hz₀)
  · exact (continuousOn_iff_continuous_domRestrict.2 key.2).continuousAt (hOo.mem_nhds hz₀)

end Solve

section Sphere

variable {q : ℕ}

def sphereFrame (z : HandleSphere q) :
    (EuclideanSpace ℝ (Fin (q - 1)) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
  (coreDerivative z).comp (ContinuousLinearMap.fst ℝ _ _) +
    (ContinuousLinearMap.snd ℝ _ _).smulRight (z : EuclideanSpace ℝ (Fin q))

theorem sphereFrame_apply (z : HandleSphere q) (p : EuclideanSpace ℝ (Fin (q - 1)) × ℝ) :
    sphereFrame z p = coreDerivative z p.1 + p.2 • (z : EuclideanSpace ℝ (Fin q)) := rfl

theorem bijective_sphereFrame (z : HandleSphere q) : Bijective (sphereFrame z) := by
  cases q with
  | zero => exact isEmptyElim z
  | succ p =>
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (p + 1))) = p + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    have hinj : Injective (coreDerivative z) := injective_mvfderiv_subtypeVal_sphere (n := p) z
    have horth : ∀ a, ⟪(z : EuclideanSpace ℝ (Fin (p + 1))), coreDerivative z a⟫ = 0 := fun a => by
      have h₁ : coreDerivative z a ∈ (ℝ ∙ (z : EuclideanSpace ℝ (Fin (p + 1))))ᗮ := by
        have h₀ := range_mvfderiv_subtypeVal (n := p) z
        rw [← h₀]
        exact ⟨a, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 h₁
    have hi : Injective (sphereFrame z) := by
      refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
      rw [sphereFrame_apply] at ha
      have h₃ := congrArg (fun w => ⟪(z : EuclideanSpace ℝ (Fin (p + 1))), w⟫) ha
      rw [inner_add_right, horth, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_coe_handleSphere, one_pow, mul_one, zero_add, inner_zero_right] at h₃
      rw [h₃, zero_smul, add_zero] at ha
      exact Prod.ext (hinj (ha.trans (map_zero _).symm)) h₃
    have hd : finrank ℝ (EuclideanSpace ℝ (Fin (p + 1 - 1)) × ℝ) =
        finrank ℝ (EuclideanSpace ℝ (Fin (p + 1))) := by
      simp only [finrank_prod, finrank_euclideanSpace_fin, finrank_self]
      omega
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (sphereFrame z).toLinearMap) hd).1 hi⟩

def sphereEquiv (z : HandleSphere q) :
    (EuclideanSpace ℝ (Fin (q - 1)) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin q) :=
  (LinearEquiv.ofBijective (sphereFrame z).toLinearMap
    (bijective_sphereFrame z)).toContinuousLinearEquiv

theorem sphereEquiv_apply (z : HandleSphere q) (p : EuclideanSpace ℝ (Fin (q - 1)) × ℝ) :
    sphereEquiv z p = coreDerivative z p.1 + p.2 • (z : EuclideanSpace ℝ (Fin q)) := rfl

theorem continuous_sphereEquiv {Z : Type*} [TopologicalSpace Z] {t : Z →
    TangentBundle (𝓡 (q - 1)) (HandleSphere q)} (ht : Continuous t) {ρ : Z → ℝ}
    (hρ : Continuous ρ) :
    Continuous fun x => sphereEquiv (t x).proj
      ((show EuclideanSpace ℝ (Fin (q - 1)) from (t x).2), ρ x) := by
  have h₁ : Continuous fun x => coreDerivative (t x).proj
      (show EuclideanSpace ℝ (Fin (q - 1)) from (t x).2) :=
    (continuous_tangent_value (I := 𝓡 (q - 1)) (M := HandleSphere q)
      (f := ((↑) : HandleSphere q → EuclideanSpace ℝ (Fin q)))
      (contMDiff_coe_handleSphere q)).comp ht
  have h₂ : Continuous fun x => ((t x).proj : EuclideanSpace ℝ (Fin q)) :=
    continuous_subtype_val.comp ((FiberBundle.continuous_proj _ _).comp ht)
  exact h₁.add (hρ.smul h₂)

end Sphere

section Push

theorem exists_inward_push {k : ℕ} (V : CompactManifold.{u} (manifoldModel (k + 1))) :
    ∃ H : C(unitInterval × V, V), (∀ x, H (0, x) = x) ∧
      ∀ t x, (t ≠ 0 ∨ x ∈ (manifoldModel (k + 1)).interior V) →
        H (t, x) ∈ (manifoldModel (k + 1)).interior V := by
  have hint : ∀ x : V, x ∉ (manifoldModel (k + 1)).boundary V →
      x ∈ (manifoldModel (k + 1)).interior V := fun x hx => by
    rw [← (manifoldModel (k + 1)).compl_boundary]
    exact hx
  by_cases hB : IsEmpty ((manifoldModel (k + 1)).boundary V)
  · refine ⟨ContinuousMap.snd, fun _ => rfl, fun t x _ => hint x fun hx => ?_⟩
    exact hB.false ⟨x, hx⟩
  rw [not_isEmpty_iff] at hB
  have : Nonempty (boundaryOf k V) := hB
  obtain ⟨c⟩ := nonempty_boundaryCollar (m := k) (N := V)
  have hBc : IsClosed ((manifoldModel (k + 1)).boundary V) := by
    rw [← (manifoldModel (k + 1)).compl_interior]
    exact (ModelWithCorners.isOpen_interior (I := manifoldModel (k + 1)) (M := V) (n := ∞)
      (by simp)).isClosed_compl
  have : CompactSpace (boundaryOf k V) := isCompact_iff_compactSpace.1 hBc.isCompact
  set K : Set V := (fun p : boundaryOf k V × ℝ => c.toFun (p.1, halfLine p.2)) ''
    (univ ×ˢ Icc 0 1) with hK
  set O : Set V := c.toFun '' {p | p.2.1 0 < 1} with hO
  have hKc : IsClosed K := ((isCompact_univ.prod isCompact_Icc).image
    (c.isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
      (continuous_fst.prodMk (continuous_halfLine.comp continuous_snd)))).isClosed
  have hOo : IsOpen O := c.isSmoothOpenEmbedding.isOpenEmbedding.isOpenMap _ (isOpen_lt
    ((PiLp.continuous_apply 2 _ (0 : Fin 1)).comp (continuous_subtype_val.comp continuous_snd))
    continuous_const)
  have hOK : O ⊆ K := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨(p.1, p.2.1 0), ⟨mem_univ _, p.2.2, le_of_lt hp⟩, ?_⟩
    change c.toFun (p.1, halfLine (p.2.1 0)) = c.toFun p
    rw [halfLine_height]
  have hKr : K ⊆ range c.toFun := by
    rintro _ ⟨p, _, rfl⟩
    exact mem_range_self _
  set f : unitInterval × V → V := fun w => c.toFun ((c.back w.2).1,
    halfLine ((c.back w.2).2.1 0 + w.1 * (1 - (c.back w.2).2.1 0))) with hf
  classical
  set H : unitInterval × V → V := fun w => if w.2 ∈ K then f w else w.2 with hH
  have hback : ∀ (y : boundaryOf k V) (a : ℝ), 0 ≤ a →
      c.back (c.toFun (y, halfLine a)) = (y, halfLine a) := fun y a _ => c.back_apply _
  have hKf : ∀ (t : unitInterval) (y : boundaryOf k V) (a : ℝ), a ∈ Icc (0 : ℝ) 1 →
      H (t, c.toFun (y, halfLine a)) = c.toFun (y, halfLine (a + t * (1 - a))) := by
    intro t y a ha
    have hm : c.toFun (y, halfLine a) ∈ K := ⟨(y, a), ⟨mem_univ _, ha⟩, rfl⟩
    change (if c.toFun (y, halfLine a) ∈ K then f (t, c.toFun (y, halfLine a)) else _) = _
    rw [ite_eq_left hm, hf]
    dsimp only
    rw [hback y a ha.1, halfLine_apply ha.1]
  have hcf : ContinuousOn f (univ ×ˢ K) := by
    have hb : ContinuousOn (fun w : unitInterval × V => c.back w.2) (univ ×ˢ K) :=
      c.contMDiffOn_back.continuousOn.comp continuousOn_snd fun w hw => hKr hw.2
    have hh : ContinuousOn (fun w : unitInterval × V => (c.back w.2).2.1 0) (univ ×ˢ K) :=
      ((PiLp.continuous_apply 2 _ (0 : Fin 1)).comp
        continuous_subtype_val).comp_continuousOn hb.snd
    refine c.isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp_continuousOn
      (hb.fst.prodMk (continuous_halfLine.comp_continuousOn (hh.add ?_)))
    exact (continuous_subtype_val.comp continuous_fst).continuousOn.mul (continuousOn_const.sub hh)
  have hHc : Continuous H := by
    have h₁ : ContinuousOn H (univ ×ˢ K) := hcf.congr fun w hw => ite_eq_left hw.2
    have h₂ : ContinuousOn H (univ ×ˢ Oᶜ) := by
      refine continuousOn_snd.congr fun w hw => ?_
      by_cases hm : w.2 ∈ K
      · obtain ⟨⟨y, a⟩, ⟨_, ha⟩, he⟩ := hm
        have ha1 : a = 1 := by
          refine le_antisymm ha.2 (not_lt.1 fun hlt => hw.2 ?_)
          exact ⟨(y, halfLine a), by
            change (halfLine a).1 0 < 1
            rw [halfLine_apply ha.1]
            exact hlt, he⟩
        have he' : w = (w.1, c.toFun (y, halfLine a)) := Prod.ext rfl he.symm
        rw [he', hKf _ _ _ ha, ha1]
        congr 2
        ring_nf
      · exact ite_eq_right hm
    have h := h₁.union_of_isClosed h₂ (isClosed_univ.prod hKc)
      (isClosed_univ.prod hOo.isClosed_compl)
    rw [← continuousOn_univ]
    refine h.mono fun w _ => ?_
    by_cases hm : w.2 ∈ O
    · exact Or.inl ⟨mem_univ _, hOK hm⟩
    · exact Or.inr ⟨mem_univ _, hm⟩
  refine ⟨⟨H, hHc⟩, fun x => ?_, fun t x ht => ?_⟩
  · by_cases hm : x ∈ K
    · obtain ⟨⟨y, a⟩, ⟨_, ha⟩, rfl⟩ := hm
      change H (0, c.toFun (y, halfLine a)) = c.toFun (y, halfLine a)
      rw [hKf _ _ _ ha, Set.Icc.coe_zero, zero_mul, add_zero]
    · exact ite_eq_right hm
  · change H (t, x) ∈ _
    by_cases hm : x ∈ K
    · obtain ⟨⟨y, a⟩, ⟨_, ha⟩, rfl⟩ := hm
      change H (t, c.toFun (y, halfLine a)) ∈ _
      rw [hKf _ _ _ ha]
      refine hint _ fun hbd => ?_
      have h0 := (c.mem_boundary_iff y _).1 hbd
      have hnn : 0 ≤ a + t * (1 - a) :=
        add_nonneg ha.1 (mul_nonneg t.2.1 (sub_nonneg.2 ha.2))
      rw [halfLine_apply hnn] at h0
      have ha0 : a = 0 := by
        have := mul_nonneg t.2.1 (sub_nonneg.2 ha.2)
        have := ha.1
        linarith
      rw [ha0] at h0
      have ht0 : t = 0 := Subtype.ext (by simpa using h0)
      rcases ht with ht | ht
      · exact ht ht0
      · have hb : c.toFun (y, halfLine a) ∈ (manifoldModel (k + 1)).boundary V := by
          refine (c.mem_boundary_iff y _).2 ?_
          rw [halfLine_apply ha.1, ha0]
        rw [← (manifoldModel (k + 1)).compl_boundary] at ht
        exact ht hb
    · rw [show H (t, x) = x from ite_eq_right hm]
      refine hint _ fun hbd => hm ?_
      refine ⟨(⟨x, hbd⟩, 0), ⟨mem_univ _, le_rfl, zero_le_one⟩, ?_⟩
      change c.toFun (⟨x, hbd⟩, halfLine 0) = x
      rw [show halfLine 0 = 0 from halfLine_height 0]
      exact c.apply_zero _

end Push

section Radial

variable {q : ℕ} {Z : Type*} [TopologicalSpace Z]

def radialExt (s₀ : HandleSphere q) (τ : ℝ) (δ : closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 → Z)
    (σ : ℝ → HandleSphere q → Z) (x : closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) : Z :=
  if (1 + τ) * ‖x.1‖ ≤ 1 then δ (ballRetract ((1 + τ) • x.1))
  else σ ((1 + τ) * ‖x.1‖ - 1) (normalizeTo s₀ x.1)

theorem continuousOn_normalizeTo (s₀ : HandleSphere q) :
    ContinuousOn (normalizeTo s₀) {x : EuclideanSpace ℝ (Fin q) | x ≠ 0} := fun _ hx =>
  (contMDiffAt_normalizeTo s₀ hx).continuousAt.continuousWithinAt

theorem coe_normalizeTo (s₀ : HandleSphere q) {x : EuclideanSpace ℝ (Fin q)} (hx : x ≠ 0) :
    (normalizeTo s₀ x : EuclideanSpace ℝ (Fin q)) = ‖x‖⁻¹ • x := by
  conv_rhs => arg 2; rw [← norm_smul_normalizeTo s₀ x]
  rw [inv_smul_smul₀ (norm_ne_zero_iff.2 hx)]

theorem continuous_radialExt {Y : Type*} [TopologicalSpace Y] (s₀ : HandleSphere q)
    {δ : Y × closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 → Z} (hδ : Continuous δ) {τ : Y → ℝ}
    (hτ : Continuous τ) {σ : Y → ℝ → HandleSphere q → Z}
    (hσ : Continuous fun p : Y × ℝ × HandleSphere q => σ p.1 p.2.1 p.2.2) (h : ∀ y, 0 ≤ τ y)
    (h0 : ∀ y z, σ y 0 z = δ (y, sphereToBall z)) :
    Continuous fun p : Y × closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 =>
      radialExt s₀ (τ p.1) (fun x => δ (p.1, x)) (σ p.1) p.2 := by
  set f : Y × closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 → ℝ := fun p =>
    (1 + τ p.1) * ‖p.2.1‖ with hf
  have hfc : Continuous f := (continuous_const.add (hτ.comp continuous_fst)).mul
    (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
  have hne : ∀ p, 1 ≤ f p → p.2.1 ≠ 0 := fun p hp h0 => by
    rw [hf] at hp
    dsimp only at hp
    rw [h0, norm_zero, mul_zero] at hp
    exact absurd hp (not_le.2 one_pos)
  refine continuous_if_le hfc continuous_const (Continuous.continuousOn ?_) ?_ fun p hp => ?_
  · exact hδ.comp (continuous_fst.prodMk (continuous_ballRetract.comp
      ((continuous_const.add (hτ.comp continuous_fst)).smul
        (continuous_subtype_val.comp continuous_snd))))
  · refine hσ.comp_continuousOn (continuousOn_fst.prodMk
      ((hfc.sub continuous_const).continuousOn.prodMk ?_))
    exact (continuousOn_normalizeTo s₀).comp
      (continuous_subtype_val.comp continuous_snd).continuousOn fun p hp => hne p hp
  · have hp0 : p.2.1 ≠ 0 := hne p hp.ge
    have hnorm : ‖(1 + τ p.1) • p.2.1‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [h p.1])]
      exact hp
    have hz : ballRetract ((1 + τ p.1) • p.2.1) = sphereToBall (normalizeTo s₀ p.2.1) := by
      refine Subtype.ext ?_
      rw [ballRetract_of_norm_le hnorm.le]
      change _ = (normalizeTo s₀ p.2.1 : EuclideanSpace ℝ (Fin q))
      rw [coe_normalizeTo s₀ hp0]
      congr 1
      exact eq_inv_of_mul_eq_one_left hp
    rw [hz, show (1 + τ p.1) * ‖p.2.1‖ - 1 = 0 by rw [show (1 + τ p.1) * ‖p.2.1‖ = 1 from hp,
      sub_self], h0]

omit [TopologicalSpace Z] in
theorem radialExt_sphere (s₀ : HandleSphere q) {τ : ℝ} (hτ : 0 ≤ τ)
    {δ : closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 → Z} {σ : ℝ → HandleSphere q → Z}
    (h0 : ∀ z, σ 0 z = δ (sphereToBall z)) (z : HandleSphere q) :
    radialExt s₀ τ δ σ (sphereToBall z) = σ τ z := by
  have hz : ‖(sphereToBall z).1‖ = 1 := norm_coe_handleSphere z
  rw [radialExt, hz, mul_one]
  split_ifs with h
  · have hτ0 : τ = 0 := le_antisymm (by linarith) hτ
    rw [hτ0, h0, add_zero, one_smul]
    exact congrArg δ (Subtype.ext (ballRetract_of_norm_le hz.le))
  · rw [add_sub_cancel_left]
    congr 1
    have h := normalizeTo_smul s₀ z one_pos
    rwa [one_smul] at h

omit [TopologicalSpace Z] in
theorem radialExt_of_le (s₀ : HandleSphere q) {τ : ℝ}
    {δ : closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 → Z} {σ : ℝ → HandleSphere q → Z}
    {x : closedBall (0 : EuclideanSpace ℝ (Fin q)) 1} (hx : (1 + τ) * ‖x.1‖ ≤ 1) :
    radialExt s₀ τ δ σ x = δ (ballRetract ((1 + τ) • x.1)) := ite_eq_left hx

omit [TopologicalSpace Z] in
theorem radialExt_zero (s₀ : HandleSphere q)
    {δ : closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 → Z} {σ : ℝ → HandleSphere q → Z}
    (x : closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) : radialExt s₀ 0 δ σ x = δ x := by
  have hx : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
  rw [radialExt_of_le s₀ (by simpa using hx), add_zero, one_smul]
  exact congrArg δ (Subtype.ext (ballRetract_of_norm_le hx))

end Radial

section Datum

variable {M : Type u} {X : Type v} [TopologicalSpace M] [TopologicalSpace X] {φ : C(M, X)} {q : ℕ}

theorem SphereDatum.Homotopic.symm {α β : SphereDatum φ q} (h : α.Homotopic β) :
    β.Homotopic α := by
  obtain ⟨S, D, h₀, h₁, h₂, h₃, h₄⟩ := h
  let σ : C(unitInterval, unitInterval) := ⟨unitInterval.symm, unitInterval.continuous_symm⟩
  refine ⟨S.comp (σ.prodMap (ContinuousMap.id _)), D.comp (σ.prodMap (ContinuousMap.id _)),
    fun z => ?_, fun z => ?_, fun x => ?_, fun x => ?_, fun t z => h₄ _ z⟩
  · change S (unitInterval.symm 0, z) = _
    rw [unitInterval.symm_zero, h₁]
  · change S (unitInterval.symm 1, z) = _
    rw [unitInterval.symm_one, h₀]
  · change D (unitInterval.symm 0, x) = _
    rw [unitInterval.symm_zero, h₃]
  · change D (unitInterval.symm 1, x) = _
    rw [unitInterval.symm_one, h₂]

def followDisc (α : SphereDatum φ q) (s₀ : HandleSphere q) (S : C(unitInterval × HandleSphere q, M))
    (τ : ℝ) (x : closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) : X :=
  radialExt s₀ τ α.disc (fun a z => φ (S (projIcc 0 1 zero_le_one a, z))) x

theorem followDisc_compat (α : SphereDatum φ q) (S : C(unitInterval × HandleSphere q, M))
    (h : ∀ z, S (0, z) = α.sphere z) (z : HandleSphere q) :
    φ (S (projIcc 0 1 zero_le_one 0, z)) = α.disc (sphereToBall z) := by
  rw [projIcc_left, α.disc_sphere]
  exact congrArg φ (h z)

theorem continuous_followDisc (α : SphereDatum φ q) (s₀ : HandleSphere q)
    (S : C(unitInterval × HandleSphere q, M)) (h : ∀ z, S (0, z) = α.sphere z) :
    Continuous fun p : unitInterval × closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 =>
      followDisc α s₀ S p.1 p.2 :=
  continuous_radialExt (Y := unitInterval) s₀ (δ := fun p => α.disc p.2)
    (α.disc.continuous.comp continuous_snd) continuous_subtype_val
    (σ := fun _ a z => φ (S (projIcc 0 1 zero_le_one a, z)))
    (φ.continuous.comp (S.continuous.comp
      ((continuous_projIcc.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd)))) (fun t => t.2.1)
    fun _ z => followDisc_compat α S h z

def SphereDatum.follow (α : SphereDatum φ q) (s₀ : HandleSphere q)
    (S : C(unitInterval × HandleSphere q, M)) (h : ∀ z, S (0, z) = α.sphere z) :
    SphereDatum φ q where
  sphere := S.comp ⟨fun z => (1, z), continuous_const.prodMk continuous_id⟩
  disc := ⟨fun x => followDisc α s₀ S ((1 : unitInterval) : ℝ) x,
    (continuous_followDisc α s₀ S h).comp (continuous_const.prodMk continuous_id)⟩
  disc_sphere z := by
    change followDisc α s₀ S ((1 : unitInterval) : ℝ) (sphereToBall z) = φ (S (1, z))
    rw [followDisc, radialExt_sphere s₀ (1 : unitInterval).2.1 (followDisc_compat α S h),
      projIcc_val]

theorem SphereDatum.homotopic_follow (α : SphereDatum φ q) (s₀ : HandleSphere q)
    (S : C(unitInterval × HandleSphere q, M)) (h : ∀ z, S (0, z) = α.sphere z) :
    α.Homotopic (α.follow s₀ S h) := by
  refine ⟨S, ⟨fun p => followDisc α s₀ S p.1 p.2, continuous_followDisc α s₀ S h⟩, h,
    fun _ => rfl, fun x => ?_, fun _ => rfl, fun t z => ?_⟩
  · change radialExt s₀ 0 α.disc (fun a z => φ (S (projIcc 0 1 zero_le_one a, z))) x = α.disc x
    exact radialExt_zero (Z := X) s₀ x
  · change followDisc α s₀ S (t : ℝ) (sphereToBall z) = φ (S (t, z))
    rw [followDisc, radialExt_sphere s₀ t.2.1 (followDisc_compat α S h), projIcc_val]

theorem exists_homotopy_in {β₁ β₂ : SphereDatum φ q} (h : β₁.Homotopic β₂) (s₀ : HandleSphere q)
    (H : C(unitInterval × M, M)) (hH : ∀ x, H (0, x) = x) {U : Set M}
    (hU : ∀ t x, (t ≠ 0 ∨ x ∈ U) → H (t, x) ∈ U) (h₁ : ∀ z, β₁.sphere z ∈ U)
    (h₂ : ∀ z, β₂.sphere z ∈ U) :
    ∃ (S : C(unitInterval × HandleSphere q, M))
      (D : C(unitInterval × closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, X)),
      (∀ z, S (0, z) = β₁.sphere z) ∧ (∀ z, S (1, z) = β₂.sphere z) ∧
        (∀ x, D (0, x) = β₁.disc x) ∧ (∀ x, D (1, x) = β₂.disc x) ∧
        (∀ t z, D (t, sphereToBall z) = φ (S (t, z))) ∧ ∀ t z, S (t, z) ∈ U := by
  obtain ⟨S, D, hS₀, hS₁, hD₀, hD₁, hc⟩ := h
  have hτ : ∀ t : unitInterval, (t : ℝ) * (1 - t) ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨mul_nonneg t.2.1 (sub_nonneg.2 t.2.2),
      (mul_le_mul t.2.2 (sub_le_self 1 t.2.1) (sub_nonneg.2 t.2.2) zero_le_one).trans_eq (one_mul 1)⟩
  set τ : unitInterval → unitInterval := fun t => ⟨(t : ℝ) * (1 - t), hτ t⟩ with hτd
  have hτc : Continuous τ := (continuous_subtype_val.mul
    (continuous_const.sub continuous_subtype_val)).subtype_mk _
  set σ : unitInterval → ℝ → HandleSphere q → X := fun t a z =>
    φ (H (projIcc 0 1 zero_le_one a, S (t, z))) with hσ
  have h0 : ∀ t z, σ t 0 z = D (t, sphereToBall z) := fun t z => by
    rw [hσ]
    dsimp only
    rw [projIcc_left, hc]
    exact congrArg φ (hH _)
  have hDc : Continuous fun p : unitInterval × closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 =>
      radialExt s₀ (τ p.1 : ℝ) (fun x => D (p.1, x)) (σ p.1) p.2 :=
    continuous_radialExt (Y := unitInterval) s₀ (δ := D) D.continuous
      (continuous_subtype_val.comp hτc) (σ := σ)
      (φ.continuous.comp (H.continuous.comp
        ((continuous_projIcc.comp (continuous_fst.comp continuous_snd)).prodMk
          (S.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))))
      (fun t => (τ t).2.1) h0
  have h00 : (τ 0 : ℝ) = 0 := by simp [hτd]
  have h11 : (τ 1 : ℝ) = 0 := by simp [hτd]
  have hS'c : Continuous fun p : unitInterval × HandleSphere q => H (τ p.1, S p) :=
    H.continuous.comp ((hτc.comp continuous_fst).prodMk S.continuous)
  have hτ0 : τ 0 = 0 := Subtype.ext h00
  have hτ1 : τ 1 = 0 := Subtype.ext h11
  refine ⟨⟨_, hS'c⟩, ⟨_, hDc⟩, fun z => ?_, fun z => ?_, fun x => ?_, fun x => ?_,
    fun t z => ?_, fun t z => ?_⟩
  · change H (τ 0, S (0, z)) = _
    rw [hτ0, hH, hS₀]
  · change H (τ 1, S (1, z)) = _
    rw [hτ1, hH, hS₁]
  · change radialExt s₀ (τ 0 : ℝ) (fun x => D (0, x)) (σ 0) x = _
    rw [h00, radialExt_zero, hD₀]
  · change radialExt s₀ (τ 1 : ℝ) (fun x => D (1, x)) (σ 1) x = _
    rw [h11, radialExt_zero, hD₁]
  · change radialExt s₀ (τ t : ℝ) (fun x => D (t, x)) (σ t) (sphereToBall z) =
      φ (H (τ t, S (t, z)))
    rw [radialExt_sphere s₀ (τ t).2.1 (h0 t), hσ]
    dsimp only
    rw [projIcc_val]
  · refine hU _ _ ?_
    by_cases ht : τ t = 0
    · refine Or.inr ?_
      have h : (t : ℝ) * (1 - t) = 0 := congrArg Subtype.val ht
      rcases mul_eq_zero.1 h with h | h
      · have e : t = 0 := Subtype.ext h
        rw [e, hS₀]
        exact h₁ z
      · have e : t = 1 := Subtype.ext (by
          change (t : ℝ) = 1
          linarith)
        rw [e, hS₁]
        exact h₂ z
    · exact Or.inl ht

end Datum

end Novikov.WallSurgery.Normal
