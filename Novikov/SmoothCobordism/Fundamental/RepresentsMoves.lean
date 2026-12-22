module

public import Novikov.SmoothCobordism.Fundamental.Represents
public import Novikov.SmoothCobordism.Slide.FlowLevel
public import Novikov.SmoothCobordism.Slide.Orbit
public import Novikov.SmoothCobordism.Slide.Remove
public import Novikov.SmoothCobordism.Slide.Transfer
public import Novikov.SmoothCobordism.Slide.LevelDiffeomorph
public import Novikov.SmoothCobordism.HandleHomology.Level

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric OAI.Topology.SingularHomology
  OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff unitInterval

namespace Novikov.SmoothCobordism.Slide

universe u

open Novikov.Fibering HandleHomology Whitney Inverse RelativeCobordism
  RelativeCobordism.MorseFunction RelativeCobordism.MorseFunction.GradientLikeField Rearrange

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f g : c.MorseFunction}

theorem monotone_value_flow_of_toFun_eq {ξ : f.GradientLikeField} {η : g.GradientLikeField}
    (hηξ : η.toFun = ξ.toFun) (x : c.total) : Monotone fun t => f (flow η t x) := by
  refine monotone_of_hasDerivAt_nonneg
    (f' := fun t => speed (g (flow η t x)) * rate ξ (flow η t x)) (fun t => ?_)
    fun t => mul_nonneg (speed_nonneg (g.mem_Icc _)) (rate_nonneg ξ _)
  set J := cobordismModel (k + 1)
  have hf : MDifferentiableAt J 𝓘(ℝ) f (flow η t x) :=
    (f.contMDiff _).mdifferentiableAt (by simp)
  have hc := hf.hasMFDerivAt.comp t (isMIntegralCurve_flow η x t)
  have hc' : HasFDerivAt (𝕜 := ℝ) (fun s : ℝ => (show ℝ from f (flow η s x)))
      (show ℝ →L[ℝ] ℝ from (mfderiv J 𝓘(ℝ) f (flow η t x)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (field η (flow η t x)))) t :=
    hasMFDerivAt_iff_hasFDerivAt.mp hc
  refine hc'.hasDerivAt.congr_deriv ?_
  change (show ℝ from mfderiv J 𝓘(ℝ) f (flow η t x) ((1 : ℝ) • field η (flow η t x))) = _
  have e : field η (flow η t x) = speed (g (flow η t x)) • ξ.toFun (flow η t x) := by
    change speed (g (flow η t x)) • η.toFun (flow η t x) = _
    rw [hηξ]
  rw [one_smul, e]
  change (show ℝ from mfderiv J 𝓘(ℝ) f (flow η t x)
    (speed (g (flow η t x)) • ξ.toFun (flow η t x))) = _
  rw [map_smul]
  rfl

theorem exists_flow_eq_flow_of_toFun_eq {ξ : f.GradientLikeField} {η : g.GradientLikeField}
    (hηξ : η.toFun = ξ.toFun) (x : c.total) (hx : f x ∈ Ioo (0 : ℝ) 1) (s : ℝ) :
    ∃ s', flow η s x = flow ξ s' x := by
  have key : ∀ (y : c.total), f y ∈ Ioo (0 : ℝ) 1 → ∀ a : ℝ, 0 ≤ a →
      ∃ a', flow η a y = flow ξ a' y := by
    intro y hy a ha
    have hI (t : ℝ) : f (flow η t y) ∈ Ioo (0 : ℝ) 1 :=
      (apply_mem_Ioo_iff g f _).1 (value_flow_mem_Ioo η ((apply_mem_Ioo_iff f g _).1 hy) t)
    set h : ℝ → ℝ := fun t => speed (g (flow η t y)) / speed (f (flow η t y)) with hh
    have hc : Continuous h :=
      (contDiff_speed.continuous.comp (g.contMDiff.continuous.comp (continuous_flow_time η y))).div
        (contDiff_speed.continuous.comp (f.contMDiff.continuous.comp (continuous_flow_time η y)))
        fun t => (speed_pos (hI t)).ne'
    have e := flow_eq_of_isMIntegralCurveOn_smul ξ hc ha (α := fun t => flow η t y) fun t _ => by
      refine (isMIntegralCurve_flow η y t).hasMFDerivWithinAt.congr_mfderiv ?_
      have e : h t • field ξ (flow η t y) = field η (flow η t y) := by
        change h t • (speed (f (flow η t y)) • ξ.toFun (flow η t y)) =
          speed (g (flow η t y)) • η.toFun (flow η t y)
        rw [hηξ, smul_smul]
        congr 1
        exact div_mul_cancel₀ _ (speed_pos (hI t)).ne'
      rw [e]
    refine ⟨∫ t in (0 : ℝ)..a, h t, e.trans ?_⟩
    rw [flow_zero]
  rcases le_total 0 s with hs | hs
  · exact key x hx s hs
  have hy : f (flow η s x) ∈ Ioo (0 : ℝ) 1 :=
    (apply_mem_Ioo_iff g f _).1 (value_flow_mem_Ioo η ((apply_mem_Ioo_iff f g _).1 hx) s)
  obtain ⟨a', ha'⟩ := key _ hy (-s) (neg_nonneg.2 hs)
  rw [flow_neg_flow] at ha'
  refine ⟨-a', ?_⟩
  conv_rhs => rw [ha', flow_neg_flow]

theorem path_homotopic_of_mem_orbit (ξ : f.GradientLikeField) {x : c.total}
    (hx : f x ∈ Ioo (0 : ℝ) 1) (hxc : x ∉ f.criticalPoints) {a b : c.total} (γ₁ γ₂ : Path a b)
    (h₁ : ∀ t, γ₁ t ∈ range fun s => flow ξ s x) (h₂ : ∀ t, γ₂ t ∈ range fun s => flow ξ s x) :
    γ₁.Homotopic γ₂ := by
  have hm := strictMono_value_flow ξ hx hxc
  have hfc : Continuous fun s => f (flow ξ s x) :=
    f.contMDiff.continuous.comp (continuous_flow_time ξ x)
  have he : IsEmbedding fun s => f (flow ξ s x) :=
    hm.isEmbedding_of_ordConnected (isPreconnected_range hfc).ordConnected
  choose β₁ hβ₁ using h₁
  choose β₂ hβ₂ using h₂
  have hc₁ : Continuous β₁ := he.continuous_iff.2
    ((f.contMDiff.continuous.comp γ₁.continuous).congr fun t => congrArg f (hβ₁ t).symm)
  have hc₂ : Continuous β₂ := he.continuous_iff.2
    ((f.contMDiff.continuous.comp γ₂.continuous).congr fun t => congrArg f (hβ₂ t).symm)
  have hinj : Injective fun s => flow ξ s x := fun s s' h => hm.injective (congrArg f h)
  have h0 : β₁ 0 = β₂ 0 :=
    hinj ((hβ₁ 0).trans ((γ₁.source.trans γ₂.source.symm).trans (hβ₂ 0).symm))
  have h1 : β₁ 1 = β₂ 1 :=
    hinj ((hβ₁ 1).trans ((γ₁.target.trans γ₂.target.symm).trans (hβ₂ 1).symm))
  refine ⟨{ toFun := fun z => flow ξ ((1 - (z.1 : ℝ)) * β₁ z.2 + z.1 * β₂ z.2) x
            continuous_toFun := (continuous_flow_time ξ x).comp
              (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
                (hc₁.comp continuous_snd)).add
                ((continuous_subtype_val.comp continuous_fst).mul (hc₂.comp continuous_snd)))
            map_zero_left := fun t => ?_
            map_one_left := fun t => ?_
            prop' := fun s t ht => ?_ }⟩
  · change flow ξ ((1 - ((0 : I) : ℝ)) * β₁ t + ((0 : I) : ℝ) * β₂ t) x = γ₁ t
    rw [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
    exact hβ₁ t
  · change flow ξ ((1 - ((1 : I) : ℝ)) * β₁ t + ((1 : I) : ℝ) * β₂ t) x = γ₂ t
    rw [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
    exact hβ₂ t
  · have e : β₁ t = β₂ t := by
      rcases ht with rfl | rfl
      exacts [h0, h1]
    change flow ξ ((1 - (s : ℝ)) * β₁ t + (s : ℝ) * β₂ t) x = γ₁ t
    rw [← e, ← add_mul, sub_add_cancel, one_mul]
    exact hβ₁ t

theorem pathCover_lift_endpoint {X : Type*} [TopologicalSpace X] [StronglyLocallyContractibleSpace X]
    [PathConnectedSpace X] {x y z : X} (a : Path x y) (γ : Path y z) (P : C(I, PathCover x))
    (hP : ∀ t, (P t).1 = γ t) (h0 : P 0 = ⟨y, .mk a⟩) : P 1 = ⟨z, .mk (a.trans γ)⟩ := by
  have hcov := (isQuotientCoveringMap_pathCover (x₀ := x)).isCoveringMap
  let Q₁ : Path (⟨x, .refl x⟩ : PathCover x) ⟨y, .mk a⟩ :=
    { toContinuousMap := canonicalLift a
      source' := initialPath_zero_eq a
      target' := initialPath_one_eq a }
  let Q₂ : Path (⟨y, .mk a⟩ : PathCover x) (P 1) :=
    { toContinuousMap := P
      source' := h0
      target' := rfl }
  have h : ((Q₁.trans Q₂ : Path _ (P 1)) : C(I, PathCover x)) = canonicalLift (a.trans γ) := by
    refine DFunLike.coe_injective (hcov.eq_of_comp_eq (Q₁.trans Q₂).continuous
      (canonicalLift (a.trans γ)).continuous (funext fun t => ?_) 0 ?_)
    · change ((Q₁.trans Q₂) t).1 = (a.trans γ) t
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs with ht
      · rfl
      · exact hP _
    · change (Q₁.trans Q₂) 0 = canonicalLift (a.trans γ) 0
      rw [Path.source]
      exact (initialPath_zero_eq (a.trans γ)).symm
  have h1 := DFunLike.congr_fun h 1
  rw [ContinuousMap.coe_coe, Path.target] at h1
  exact h1.trans (initialPath_one_eq (a.trans γ))

variable {x : c.total}

theorem coverAct_mul (A : Set c.total) (n : ℕ) (a b : FundamentalGroup c.total x)
    (e : Relative.Homology ℤ (coverProj c x ⁻¹' A) n) :
    coverAct A n a (coverAct A n b e) = coverAct A n (a * b) e := by
  have := stronglyLocallyContractibleSpace_total c
  exact relative_apply_comp (coverDeck b) (coverDeck a) (coverDeck (a * b))
    (ContinuousMap.ext fun z => (mul_smul a b z).symm) (mapsTo_coverDeck A b)
    (mapsTo_coverDeck A a) (mapsTo_coverDeck A (a * b)) n e

def coverTerm (A : Set c.total) (n : ℕ) (v : MonoidAlgebra ℤ (FundamentalGroup c.total x))
    (e : Relative.Homology ℤ (coverProj c x ⁻¹' A) n) :
    Relative.Homology ℤ (coverProj c x ⁻¹' A) n :=
  v.coeff.sum fun h a => a • coverAct A n h e

theorem coverTerm_single (A : Set c.total) (n : ℕ) (h : FundamentalGroup c.total x) (a : ℤ)
    (e : Relative.Homology ℤ (coverProj c x ⁻¹' A) n) :
    coverTerm A n (MonoidAlgebra.single h a) e = a • coverAct A n h e := by
  unfold coverTerm
  rw [MonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (zero_smul ℤ _)

theorem coverTerm_add (A : Set c.total) (n : ℕ)
    (v w : MonoidAlgebra ℤ (FundamentalGroup c.total x))
    (e : Relative.Homology ℤ (coverProj c x ⁻¹' A) n) :
    coverTerm A n (v + w) e = coverTerm A n v e + coverTerm A n w e := by
  unfold coverTerm
  rw [MonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => zero_smul ℤ _) fun _ _ _ => add_smul _ _ _

theorem coverTerm_mul_single (A : Set c.total) (n : ℕ)
    (v : MonoidAlgebra ℤ (FundamentalGroup c.total x)) (γ : FundamentalGroup c.total x) (b : ℤ)
    (e : Relative.Homology ℤ (coverProj c x ⁻¹' A) n) :
    coverTerm A n (v * MonoidAlgebra.single γ b) e = coverTerm A n v (b • coverAct A n γ e) := by
  induction v using MonoidAlgebra.induction_linear with
  | zero =>
    rw [zero_mul]
    simp [coverTerm]
  | add v w hv hw => rw [add_mul, coverTerm_add, coverTerm_add, hv, hw]
  | single h a =>
    rw [MonoidAlgebra.single_mul_single, coverTerm_single, coverTerm_single, map_zsmul,
      smul_smul, coverAct_mul]

namespace Marking

variable {ξ : f.GradientLikeField} {q s α β : ℕ}

theorem isCoreClass_reframe (m : Marking ξ q s α β x) (i : Fin α) (ε : ℤˣ)
    (γ : FundamentalGroup c.total x) (ℓ : Path x x)
    (hℓ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ) = γ⁻¹)
    (o : Fin α → ManifoldOrientation (EuclideanSpace ℝ (Fin (q + 2))) (HandleSphere (q + 3)))
    (a : ∀ i, Path x (m.level.incl (m.sphere i m.spherePoint)))
    (ho : ∀ y, (o i).sign y = ε * (m.orient i).sign y)
    (ha : Path.Homotopic.Quotient.mk (a i) = Path.Homotopic.Quotient.mk (ℓ.trans (m.arc i)))
    (e : Relative.Homology ℤ (coverProj c x ⁻¹' {y | f y ≤ m.value}) (q + 3))
    (he : m.IsCoreClass i e) :
    ({ m with orient := o, arc := a } : Marking ξ q s α β x).IsCoreClass i
      ((ε : ℤ) • coverAct {y | f y ≤ m.value} (q + 3) γ e) := by
  have := stronglyLocallyContractibleSpace_total c
  obtain ⟨F, z, d, ⟨hFb, hFz⟩, ⟨hz, hzy⟩, hd, h, rfl⟩ := he
  have hγ : (FundamentalGroup.toPath γ).symm = Path.Homotopic.Quotient.mk ℓ :=
    (congrArg FundamentalGroup.toPath hℓ).symm
  refine ⟨(coverDeck γ).comp F, (ε : ℤ) • z, (ε : ℤ) • d, ⟨fun y ρ => ?_, hFz⟩, ?_, ?_, ?_⟩
  · change γ • F (sphereIncl _ y) = _
    rw [hFb y ρ, pathCover_smul]
    refine Sigma.ext rfl (heq_of_eq ?_)
    change (FundamentalGroup.toPath γ).symm.trans
        (Path.Homotopic.Quotient.mk ((m.arc i).trans (ρ.map (m.continuous_incl_sphere i)))) =
      Path.Homotopic.Quotient.mk ((a i).trans (ρ.map (m.continuous_incl_sphere i)))
    rw [hγ, Path.Homotopic.Quotient.mk_trans (a i), ha]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  · have hz' : (Submodule.Quotient.mk ((ε : ℤ) • z) :
        (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).M (q + 2)) ∈
          (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycles (q + 2) :=
      Submodule.smul_mem _ (ε : ℤ) hz
    refine ⟨hz', fun y => ?_⟩
    have e1 : (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycleClass _ hz' =
        (ε : ℤ) • (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycleClass _ hz :=
      (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycleClass_smul (ε : ℤ) hz
    rw [e1, map_zsmul, hzy, smul_smul]
    congr 1
    change (ε : ℤ) * ((m.orient i).sign y : ℤ) = ((o i).sign y : ℤ)
    rw [ho, Units.val_mul]
  · rw [map_zsmul, hd, map_zsmul]
  · have hF : push ℤ ((coverDeck γ).comp F) (q + 3) ((ε : ℤ) • d) =
        (ε : ℤ) • push ℤ (coverDeck γ) (q + 3) (push ℤ F (q + 3) d) := by
      rw [map_zsmul, push_comp]
    have h1 : (Submodule.Quotient.mk (push ℤ (coverDeck γ) (q + 3) (push ℤ F (q + 3) d)) :
        (Relative.complex ℤ (coverProj c x ⁻¹' {y | f y ≤ m.value})).M (q + 3)) ∈
          (Relative.complex ℤ (coverProj c x ⁻¹' {y | f y ≤ m.value})).cycles (q + 3) :=
      (Relative.inducedMap ℤ _ _ (coverDeck γ)
        (mapsTo_coverDeck {y | f y ≤ m.value} γ)).maps_cycles h
    have h2 : (Submodule.Quotient.mk (push ℤ ((coverDeck γ).comp F) (q + 3) ((ε : ℤ) • d)) :
        (Relative.complex ℤ (coverProj c x ⁻¹' {y | f y ≤ m.value})).M (q + 3)) ∈
          (Relative.complex ℤ (coverProj c x ⁻¹' {y | f y ≤ m.value})).cycles (q + 3) := by
      rw [hF]
      exact Submodule.smul_mem _ (ε : ℤ) h1
    refine ⟨h2, ?_⟩
    have e1 : (Relative.complex ℤ (coverProj c x ⁻¹' {y | f y ≤ m.value})).cycleClass _ h2 =
        (ε : ℤ) •
          (Relative.complex ℤ (coverProj c x ⁻¹' {y | f y ≤ m.value})).cycleClass _ h1 := by
      refine Eq.trans ?_
        ((Relative.complex ℤ (coverProj c x ⁻¹' {y | f y ≤ m.value})).cycleClass_smul (ε : ℤ) h1)
      congr 1
      exact congrArg Submodule.Quotient.mk hF
    rw [e1]
    congr 1

theorem represents_smul (m : Marking ξ q s α β x) (i : Fin α) (ε : ℤˣ)
    (γ : FundamentalGroup c.total x) (ℓ : Path x x)
    (hℓ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ) = γ⁻¹)
    (u : Fin α → MonoidAlgebra ℤ (FundamentalGroup c.total x))
    (z : Relative.Homology ℤ (coverProj c x ⁻¹' range c.lower) (q + 3)) :
    Marking.Represents
        ({ m with
          orient := update m.orient i ((m.orient i).smul ε)
          arc := update m.arc i (ℓ.trans (m.arc i)) } : Marking ξ q s α β x) u z ↔
      m.Represents (update u i (u i * MonoidAlgebra.single γ (ε : ℤ))) z := by
  set m' : Marking ξ q s α β x :=
    { m with
      orient := update m.orient i ((m.orient i).smul ε)
      arc := update m.arc i (ℓ.trans (m.arc i)) } with hm'
  set A : Set c.total := {y | f y ≤ m.value} with hA
  have hcomb (e : Fin α → Relative.Homology ℤ (coverProj c x ⁻¹' A) (q + 3)) :
      coverCombination A (q + 3) u (update e i ((ε : ℤ) • coverAct A (q + 3) γ (e i))) =
        coverCombination A (q + 3) (update u i (u i * MonoidAlgebra.single γ (ε : ℤ))) e := by
    refine Finset.sum_congr rfl fun j _ => ?_
    change coverTerm A (q + 3) (u j) (update e i ((ε : ℤ) • coverAct A (q + 3) γ (e i)) j) =
      coverTerm A (q + 3) (update u i (u i * MonoidAlgebra.single γ (ε : ℤ)) j) (e j)
    by_cases hj : j = i
    · subst hj
      rw [update_self, update_self, coverTerm_mul_single]
    · rw [update_of_ne hj, update_of_ne hj]
  have hfwd (e : Relative.Homology ℤ (coverProj c x ⁻¹' A) (q + 3)) (he : m.IsCoreClass i e) :
      m'.IsCoreClass i ((ε : ℤ) • coverAct A (q + 3) γ e) :=
    m.isCoreClass_reframe i ε γ ℓ hℓ _ _
      (fun y => by rw [update_self]; rfl) (by rw [update_self]) e he
  have hbwd (e : Relative.Homology ℤ (coverProj c x ⁻¹' A) (q + 3)) (he : m'.IsCoreClass i e) :
      m.IsCoreClass i ((ε : ℤ) • coverAct A (q + 3) γ⁻¹ e) := by
    refine m'.isCoreClass_reframe i ε γ⁻¹ ℓ.symm ?_ m.orient m.arc (fun y => ?_) ?_ e he
    · exact congrArg Inv.inv hℓ
    · have h : m'.orient i = (m.orient i).smul ε := update_self _ _ _
      rw [h]
      change (m.orient i).sign y = ε * (ε * (m.orient i).sign y)
      rw [← mul_assoc, Int.units_mul_self, one_mul]
    · have h : m'.arc i = ℓ.trans (m.arc i) := update_self _ _ _
      change _ = Path.Homotopic.Quotient.mk (ℓ.symm.trans (m'.arc i))
      rw [h]
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
      rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans]
  have hsame (j : Fin α) (hj : j ≠ i)
      (e : Relative.Homology ℤ (coverProj c x ⁻¹' A) (q + 3)) :
      m'.IsCoreClass j e ↔ m.IsCoreClass j e := by
    have h1 : m'.orient j = m.orient j := update_of_ne hj _ _
    have h2 : m'.arc j = m.arc j := update_of_ne hj _ _
    unfold IsCoreClass IsCoreMap IsSphereCycle
    rw [h1, h2]
  have hcancel (e : Relative.Homology ℤ (coverProj c x ⁻¹' A) (q + 3)) :
      (ε : ℤ) • coverAct A (q + 3) γ ((ε : ℤ) • coverAct A (q + 3) γ⁻¹ e) = e := by
    rw [map_zsmul, smul_smul, coverAct_mul, mul_inv_cancel, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, one_smul]
    have := stronglyLocallyContractibleSpace_total c
    have h1 : coverDeck (c := c) (x := x) 1 = ContinuousMap.id (PathCover x) :=
      ContinuousMap.ext fun z => one_smul _ z
    refine (LinearMap.congr_fun (relative_congr h1 (mapsTo_coverDeck A 1) (fun _ h => h)
      (q + 3)) e).trans ?_
    exact LinearMap.congr_fun (relative_self (A := coverProj c x ⁻¹' A) (fun _ h => h) (q + 3)) e
  constructor
  · rintro ⟨e, he, hz⟩
    set e₀ := update e i ((ε : ℤ) • coverAct A (q + 3) γ⁻¹ (e i)) with he₀
    have hback : update e₀ i ((ε : ℤ) • coverAct A (q + 3) γ (e₀ i)) = e := by
      rw [he₀, update_self, update_idem, hcancel, update_eq_self]
    refine ⟨e₀, fun j => ?_, ?_⟩
    · by_cases hj : j = i
      · subst hj
        rw [he₀, update_self]
        exact hbwd _ (he j)
      · rw [he₀, update_of_ne hj]
        exact (hsame j hj _).1 (he j)
    · rw [← hcomb e₀, hback]
      exact hz
  · rintro ⟨e, he, hz⟩
    refine ⟨update e i ((ε : ℤ) • coverAct A (q + 3) γ (e i)), fun j => ?_, ?_⟩
    · by_cases hj : j = i
      · subst hj
        rw [update_self]
        exact hfwd _ (he j)
      · rw [update_of_ne hj]
        exact (hsame j hj _).2 (he j)
    · change m.toLevel (q + 3) z = _
      rw [hcomb]
      exact hz

end Marking

theorem mapsTo_coverIncl {A A' : Set c.total} (h : A ⊆ A') :
    MapsTo (ContinuousMap.id (PathCover x)) (coverProj c x ⁻¹' A) (coverProj c x ⁻¹' A') :=
  fun _ ha => h ha

def coverIncl {A A' : Set c.total} (h : A ⊆ A') (n : ℕ) :
    Relative.Homology ℤ (coverProj c x ⁻¹' A) n →ₗ[ℤ]
      Relative.Homology ℤ (coverProj c x ⁻¹' A') n :=
  (Relative.inducedMap ℤ _ _ (ContinuousMap.id (PathCover x)) (mapsTo_coverIncl h)).homologyMap n

theorem coverIncl_coverAct {A A' : Set c.total} (h : A ⊆ A') (n : ℕ)
    (a : FundamentalGroup c.total x) (e : Relative.Homology ℤ (coverProj c x ⁻¹' A) n) :
    coverIncl h n (coverAct A n a e) = coverAct A' n a (coverIncl h n e) := by
  have := stronglyLocallyContractibleSpace_total c
  have hm : MapsTo (coverDeck (c := c) (x := x) a) (coverProj c x ⁻¹' A) (coverProj c x ⁻¹' A') :=
    fun z hz => h hz
  refine (relative_apply_comp (coverDeck a) (ContinuousMap.id _) (coverDeck a) rfl
    (mapsTo_coverDeck A a) (mapsTo_coverIncl h) hm n e).trans ?_
  exact (relative_apply_comp (ContinuousMap.id _) (coverDeck a) (coverDeck a) rfl
    (mapsTo_coverIncl h) (mapsTo_coverDeck A' a) hm n e).symm

theorem coverIncl_coverCombination {A A' : Set c.total} (h : A ⊆ A') (n : ℕ) {ι : Type*}
    [Fintype ι] (u : ι → MonoidAlgebra ℤ (FundamentalGroup c.total x))
    (e : ι → Relative.Homology ℤ (coverProj c x ⁻¹' A) n) :
    coverIncl h n (coverCombination A n u e) =
      coverCombination A' n u fun i => coverIncl h n (e i) := by
  unfold coverCombination
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun a _ => ?_
  rw [map_zsmul, coverIncl_coverAct]

theorem injective_coverIncl_of_deformation {A A' : Set c.total} (h : A ⊆ A')
    (D : C(I × (coverProj c x ⁻¹' A' : Set (PathCover x)),
      (coverProj c x ⁻¹' A' : Set (PathCover x))))
    (h0 : ∀ a, D (0, a) = a)
    (h1 : ∀ a, (D (1, a)).1 ∈ coverProj c x ⁻¹' A)
    (hfix : ∀ (t : I) (a : (coverProj c x ⁻¹' A' : Set (PathCover x))),
      a.1 ∈ coverProj c x ⁻¹' A → D (t, a) = a) (n : ℕ) :
    Injective (coverIncl (x := x) h n) := by
  have hST : coverProj c x ⁻¹' A ⊆ coverProj c x ⁻¹' A' := fun _ ha => h ha
  let ι : C((coverProj c x ⁻¹' A : Set (PathCover x)), (coverProj c x ⁻¹' A' : Set (PathCover x))) :=
    ⟨inclusion hST, continuous_inclusion hST⟩
  let r : C((coverProj c x ⁻¹' A' : Set (PathCover x)), (coverProj c x ⁻¹' A : Set (PathCover x))) :=
    ⟨fun a => ⟨(D (1, a)).1, h1 a⟩,
      (continuous_subtype_val.comp (D.continuous.comp
        (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have hrι : r.comp ι = ContinuousMap.id _ :=
    ContinuousMap.ext fun a => Subtype.ext
      (congrArg Subtype.val (hfix 1 (inclusion hST a) a.2) :)
  have hιr : (ι.comp r).Homotopic (ContinuousMap.id _) :=
    ⟨ContinuousMap.Homotopy.symm
      { toContinuousMap := D
        map_zero_left := h0
        map_one_left := fun _ => Subtype.ext rfl }⟩
  have hqι : (inducedMap ℤ ι).QuasiIso :=
    Homology.quasiIso_of_homotopy_inverse ℤ ι r (hrι ▸ ContinuousMap.Homotopic.refl _) hιr
  have hq : (Relative.inducedMap ℤ (coverProj c x ⁻¹' A) (coverProj c x ⁻¹' A')
      (ContinuousMap.id (PathCover x)) (mapsTo_coverIncl h)).QuasiIso := by
    refine Relative.quasiIso_of_pair ℤ (coverProj c x ⁻¹' A) (coverProj c x ⁻¹' A')
      (ContinuousMap.id (PathCover x)) (mapsTo_coverIncl h) ?_ ?_
    · rw [inducedMap_id]
      intro i
      rw [ChainMap.homologyMap_id]
      exact bijective_id
    · exact hqι
  exact (hq n).1

namespace Marking

variable {ξ : f.GradientLikeField} {q s α β : ℕ}

def Preserves {η : g.GradientLikeField} (m : Marking ξ q s α β x) (m' : Marking η q s α β x) :
    Prop :=
  ∀ (u : Fin α → MonoidAlgebra ℤ (FundamentalGroup c.total x))
    (z : Relative.Homology ℤ (coverProj c x ⁻¹' range c.lower) (q + 3)),
    m.Represents u z → m'.Represents u z

theorem represents_of_flow [ConnectedSpace c.total] {η : g.GradientLikeField}
    (m : Marking ξ q s α β x) (m' : Marking η q s α β x) (hηξ : η.toFun = ξ.toFun)
    (hsep : ∀ p ∈ f.criticalPoints,
      f p < m.value ∧ g p < m'.value ∨ m.value < f p ∧ m'.value < g p)
    (hhigh : m'.high = m.high) (horient : m'.orient = m.orient)
    (hpoint : m'.spherePoint = m.spherePoint)
    (hsph : ∀ i y, m'.level.incl (m'.sphere i y) =
      flow η (levelTime η m'.value (m.level.incl (m.sphere i y))) (m.level.incl (m.sphere i y)))
    (harc : ∀ i (γ : Path (m.level.incl (m.sphere i m.spherePoint))
        (m'.level.incl (m'.sphere i m'.spherePoint))),
      (∀ t : I, γ t = flow η (t * levelTime η m'.value (m.level.incl (m.sphere i m.spherePoint)))
        (m.level.incl (m.sphere i m.spherePoint))) →
      Path.Homotopic.Quotient.mk (m'.arc i) = Path.Homotopic.Quotient.mk ((m.arc i).trans γ))
    (u : Fin α → MonoidAlgebra ℤ (FundamentalGroup c.total x))
    (z : Relative.Homology ℤ (coverProj c x ⁻¹' range c.lower) (q + 3))
    (hz : m.Represents u z) : m'.Represents u z := by
  have := stronglyLocallyContractibleSpace_total c
  have : PathConnectedSpace c.total := pathConnectedSpace_total
  have hcov : IsCoveringMap (coverProj c x) :=
    (isQuotientCoveringMap_pathCover (x₀ := x)).isCoveringMap
  set v := m.value with hv
  set v' := m'.value with hv'
  have hcrit : g.criticalPoints = f.criticalPoints := criticalPoints_eq_of_toFun_eq hηξ
  have hreg : ∀ p ∈ g.criticalPoints, g p ≠ v' := by
    intro p hp h
    rcases hsep p (hcrit ▸ hp) with ⟨-, h'⟩ | ⟨-, h'⟩
    · exact h'.ne h
    · exact h'.ne' h
  have hleft : ∀ p, η.leftHandSet p = ξ.leftHandSet p := leftHandSet_congr hηξ
  have hfmono : ∀ y, Monotone fun t => f (flow η t y) := monotone_value_flow_of_toFun_eq hηξ
  have hfc : Continuous f := f.contMDiff.continuous
  have hgc : Continuous g := g.contMDiff.continuous
  have hv'0 : 0 < v' := m'.value_pos
  set θ : c.total → ℝ := levelTime η v' with hθ
  set A : Set c.total := {y | f y ≤ v ∨ g y ≤ v'} with hA
  have hAc : IsClosed A := (isClosed_le hfc continuous_const).union (isClosed_le hgc continuous_const)
  have hθv : ∀ y ∈ levelDomain η v', g (flow η (θ y) y) = v' := fun y hy => apply_levelPush hy
  have hθ0 : ∀ y, g y ∈ Ioo (0 : ℝ) 1 → g y = v' → θ y = 0 := fun y hy h =>
    levelTime_eq hreg hy (by rw [flow_zero]; exact h)
  have hdomA : ∀ y ∈ A, v' ≤ g y → y ∈ levelDomain η v' := by
    intro y hy hvy
    have h1 : g y < 1 := by
      refine lt_of_le_of_ne (g.mem_Icc y).2 fun h => ?_
      have h2 : f y = 1 := (f.eq_one_iff y).2 ((g.eq_one_iff y).1 h)
      rcases hy with hy | hy
      · exact absurd m.value_lt_one (not_lt.2 (h2 ▸ hy))
      · exact absurd m'.value_lt_one (not_lt.2 (h ▸ hy))
    have hyI : g y ∈ Ioo (0 : ℝ) 1 := ⟨hv'0.trans_le hvy, h1⟩
    refine ⟨hyI, ?_⟩
    rcases hvy.eq_or_lt with h | h
    · exact ⟨0, by rw [flow_zero]; exact h.symm⟩
    have hfy : f y ≤ v := hy.resolve_right (not_le.2 h)
    have hback : ∃ t ≤ (0 : ℝ), g (flow η t y) ≤ v' := by
      rcases Rearrange.tendsto_criticalPoint_or_tendsto_zero η hyI with ⟨p, hp, ht⟩ | ht
      · have h2 : f p ≤ v := by
          refine le_of_tendsto ((hfc.tendsto p).comp ht) ?_
          filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht0
          have h3 := hfmono y ht0
          simp only [flow_zero] at h3
          exact h3.trans hfy
        have h3 : g p < v' := by
          rcases hsep p (hcrit ▸ hp) with ⟨-, h'⟩ | ⟨h', -⟩
          · exact h'
          · exact absurd h2 (not_le.2 h')
        obtain ⟨t, h4, h5⟩ := ((((hgc.tendsto p).comp ht).eventually (gt_mem_nhds h3)).and
          (eventually_le_atBot (0 : ℝ))).exists
        exact ⟨t, h5, le_of_lt h4⟩
      · obtain ⟨t, h4, h5⟩ := ((ht.eventually (gt_mem_nhds hv'0)).and
          (eventually_le_atBot (0 : ℝ))).exists
        exact ⟨t, h5, le_of_lt h4⟩
    obtain ⟨t, ht0, htv⟩ := hback
    obtain ⟨s₁, -, hs₁⟩ := intermediate_value_Icc ht0
      (hgc.comp (continuous_flow_time η y)).continuousOn
      (show v' ∈ Icc (g (flow η t y)) (g (flow η 0 y)) from ⟨htv, by rw [flow_zero]; exact h.le⟩)
    exact ⟨s₁, hs₁⟩
  have hπv : ∀ i y, y ∈ ξ.leftHandSet (m.high i) → v ≤ f y → g y ≤ v' →
      y ∈ levelDomain η v' := by
    intro i y hy hvy hgy
    have hp : m.high i ∈ f.criticalPoints :=
      (m.range_high ▸ mem_range_self i : m.high i ∈ ξ.criticalOfIndex (q + 3)).1
    have hfy : f y ∈ Ioo (0 : ℝ) 1 := ⟨m.value_pos.trans_le hvy,
      (apply_le_of_mem_leftHandSet' ξ hy).trans_lt (Rearrange.mem_Ioo_of_mem_criticalPoints hp).2⟩
    have hyI : g y ∈ Ioo (0 : ℝ) 1 := (apply_mem_Ioo_iff f g y).1 hfy
    have h3 : v' < g (m.high i) := by
      rcases hsep _ hp with ⟨h', -⟩ | ⟨-, h'⟩
      · exact absurd h' (not_lt.2 (m.lt_apply_high i).le)
      · exact h'
    have ht : Tendsto (fun t => flow η t y) atTop (𝓝 (m.high i)) :=
      (Rearrange.mem_leftHandSet_iff η hyI (hcrit.symm ▸ hp)).1 (hleft _ ▸ hy)
    obtain ⟨t, h4, h5⟩ := ((((hgc.tendsto _).comp ht).eventually (lt_mem_nhds h3)).and
      (eventually_ge_atTop (0 : ℝ))).exists
    obtain ⟨s₁, -, hs₁⟩ := intermediate_value_Icc h5
      (hgc.comp (continuous_flow_time η y)).continuousOn
      (show v' ∈ Icc (g (flow η 0 y)) (g (flow η t y)) from
        ⟨by rw [flow_zero]; exact hgy, le_of_lt h4⟩)
    exact ⟨hyI, s₁, hs₁⟩
  have hθc : ContinuousOn θ (levelDomain η v') := continuousOn_levelTime hreg
  set A' : Set c.total := {y | g y ≤ v'} with hA'
  set W : Set c.total := {y | f y ≤ v} with hW
  have hA'A : A' ⊆ A := fun _ h => Or.inr h
  have hWA : W ⊆ A := fun _ h => Or.inl h
  have hinj : Injective (coverIncl (x := x) hA'A (q + 3)) := by
    set sA : c.total → ℝ := fun y => if g y ≤ v' then 0 else θ y with hsA
    have hsAc : ContinuousOn sA A := by
      have h1 : ContinuousOn sA (A ∩ {y | g y ≤ v'}) :=
        continuousOn_const.congr fun y hy => ite_eq_left hy.2
      have h2 : ContinuousOn sA (A ∩ {y | v' ≤ g y}) := by
        refine (hθc.mono fun y hy => hdomA y hy.1 hy.2).congr fun y hy => ?_
        by_cases h : g y ≤ v'
        · have e : g y = v' := le_antisymm h hy.2
          change (if g y ≤ v' then 0 else θ y) = θ y
          rw [ite_eq_left h, hθ0 y (hdomA y hy.1 hy.2).1 e]
        · exact ite_eq_right h
      have h3 := h1.union_of_isClosed h2 (hAc.inter (isClosed_le hgc continuous_const))
        (hAc.inter (isClosed_le continuous_const hgc))
      refine h3.mono fun y hy => ?_
      rcases le_total (g y) v' with h | h
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, h⟩
    have hsAfix : ∀ y ∈ A', sA y = 0 := fun y hy => ite_eq_left hy
    have hsAend : ∀ y ∈ A, g (flow η (sA y) y) ≤ v' := by
      intro y hy
      by_cases h : g y ≤ v'
      · rw [show sA y = 0 from ite_eq_left h, flow_zero]
        exact h
      · rw [show sA y = θ y from ite_eq_right h, hθv y (hdomA y hy (not_le.1 h).le)]
    have hsAstay : ∀ (t : I), ∀ y ∈ A, flow η (t * sA y) y ∈ A := by
      intro t y hy
      by_cases h : g y ≤ v'
      · rw [show sA y = 0 from ite_eq_left h, mul_zero, flow_zero]
        exact hy
      have hfy : f y ≤ v := hy.resolve_right h
      have hd := hdomA y hy (not_le.1 h).le
      have hneg : θ y ≤ 0 := by
        by_contra hc'
        have h1 := (monotone_value_flow η y : Monotone fun t => g (flow η t y)) (not_le.1 hc').le
        simp only [flow_zero, hθv y hd] at h1
        exact h h1
      refine Or.inl ?_
      have h1 := hfmono y (show t * sA y ≤ 0 by
        rw [show sA y = θ y from ite_eq_right h]
        exact mul_nonpos_of_nonneg_of_nonpos t.2.1 hneg)
      simp only [flow_zero] at h1
      exact h1.trans hfy
    set Ac : Set (PathCover x) := coverProj c x ⁻¹' A with hAcov
    let H : C(I × Ac, c.total) :=
      ⟨fun a => flow η (a.1 * sA (coverProj c x a.2.1)) (coverProj c x a.2.1), by
        have h1 : Continuous fun a : I × Ac => coverProj c x a.2.1 :=
          (coverProj c x).continuous.comp (continuous_subtype_val.comp continuous_snd)
        have h2 : Continuous fun a : I × Ac => sA (coverProj c x a.2.1) :=
          hsAc.comp_continuous h1 fun a => a.2.2
        exact (continuous_flow η).comp
          (((continuous_subtype_val.comp continuous_fst).mul h2).prodMk h1)⟩
    let ι : C(Ac, PathCover x) := ⟨Subtype.val, continuous_subtype_val⟩
    have hH0 : ∀ a, H (0, a) = coverProj c x (ι a) := fun a => by
      change flow η (((0 : I) : ℝ) * _) _ = _
      rw [Set.Icc.coe_zero, zero_mul, flow_zero]
      rfl
    set L := hcov.liftHomotopy H ι hH0 with hL
    have hpL (a) : coverProj c x (L a) = H a := congrFun (hcov.liftHomotopy_lifts H ι hH0) a
    have hL0 (a : Ac) : L (0, a) = a.1 := hcov.liftHomotopy_zero H ι hH0 a
    have hLA (t : I) (a : Ac) : L (t, a) ∈ Ac := by
      change coverProj c x (L (t, a)) ∈ A
      rw [hpL]
      exact hsAstay t _ a.2
    let D : C(I × Ac, Ac) := ⟨fun a => ⟨L a, hLA a.1 a.2⟩, L.continuous.subtype_mk _⟩
    refine injective_coverIncl_of_deformation hA'A D (fun a => Subtype.ext (hL0 a))
      (fun a => ?_) (fun t a ha => Subtype.ext ?_) (q + 3)
    · change coverProj c x (L (1, a)) ∈ A'
      rw [hpL]
      change g (flow η (((1 : I) : ℝ) * _) _) ≤ v'
      rw [Set.Icc.coe_one, one_mul]
      exact hsAend _ a.2
    · have h1 := hcov.eq_of_comp_eq (g₁ := fun s : I => L (s, a)) (g₂ := fun _ => a.1)
        (L.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
        (funext fun s => by
          change coverProj c x (L (s, a)) = coverProj c x a.1
          rw [hpL]
          change flow η (s * sA (coverProj c x a.1)) (coverProj c x a.1) = _
          rw [hsAfix _ ha, mul_zero, flow_zero]) 0 (hL0 a)
      exact congrFun h1 t
  have key (i : Fin α) (e : Relative.Homology ℤ (coverProj c x ⁻¹' W) (q + 3))
      (he : m.IsCoreClass i e) :
      ∃ e' : Relative.Homology ℤ (coverProj c x ⁻¹' A') (q + 3),
        m'.IsCoreClass i e' ∧ coverIncl hA'A (q + 3) e' = coverIncl hWA (q + 3) e := by
    obtain ⟨F, a, d, ⟨hFb, hFz⟩, ha, hd, hcyc, rfl⟩ := he
    set xs : C(HandleSphere (q + 3), c.total) :=
      ⟨fun y => m.level.incl (m.sphere i y), m.continuous_incl_sphere i⟩ with hxs
    set xs' : C(HandleSphere (q + 3), c.total) :=
      ⟨fun y => m'.level.incl (m'.sphere i y), m'.continuous_incl_sphere i⟩ with hxs'
    have hxv (y) : f (xs y) = v := by
      have h : xs y ∈ f.toFun ⁻¹' {v} := m.level.range_eq ▸ mem_range_self _
      exact h
    have hxv' (y) : g (xs' y) = v' := by
      have h : xs' y ∈ g.toFun ⁻¹' {v'} := m'.level.range_eq ▸ mem_range_self _
      exact h
    have hxl (y) : xs y ∈ ξ.leftHandSet (m.high i) :=
      (m.range_sphere i ▸ mem_range_self y :
        m.sphere i y ∈ m.level.incl ⁻¹' ξ.leftHandSet (m.high i))
    have hxd (y) : xs y ∈ levelDomain η v' := by
      rcases le_total (g (xs y)) v' with h | h
      · exact hπv i _ (hxl y) (hxv y).ge h
      · exact hdomA _ (Or.inl (hxv y).le) h
    set T : HandleSphere (q + 3) → ℝ := fun y => θ (xs y) with hT
    have hTc : Continuous T := hθc.comp_continuous xs.continuous hxd
    have hTx (y) : flow η (T y) (xs y) = xs' y := (hsph i y).symm
    have hTg (y) : g (flow η (T y) (xs y)) = v' := by rw [hTx, hxv']
    have hxn (y) : xs y ∉ g.criticalPoints := notMem_criticalPoints_of_mem_levelDomain hreg (hxd y)
    have hgs (y) : StrictMono fun t => g (flow η t (xs y)) :=
      strictMono_value_flow η (hxd y).1 (hxn y)
    have hFb' (y) : coverProj c x (F (sphereIncl _ y)) = xs y :=
      congrArg Sigma.fst (hFb y (PathConnectedSpace.somePath _ _))
    have hzn : ∀ w : Disc (q + 3), ‖w.1‖ ≤ 1 := fun w => mem_closedBall_zero_iff.1 w.2
    have hden (t : I) (w : Disc (q + 3)) : 0 < max (1 - (t : ℝ) / 2) ‖w.1‖ :=
      lt_of_lt_of_le (by linarith [t.2.2]) (le_max_left _ _)
    set κ : I × Disc (q + 3) → Disc (q + 3) := fun a =>
      ⟨(max (1 - (a.1 : ℝ) / 2) ‖a.2.1‖)⁻¹ • a.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv,
          Real.norm_of_nonneg (hden a.1 a.2).le, inv_mul_le_one₀ (hden a.1 a.2)]
        exact le_max_right _ _⟩ with hκ
    have hκc : Continuous κ := by
      refine Continuous.subtype_mk ?_ _
      have h1 : Continuous fun a : I × Disc (q + 3) => max (1 - (a.1 : ℝ) / 2) ‖a.2.1‖ :=
        (continuous_const.sub ((continuous_subtype_val.comp continuous_fst).div_const 2)).max
          (continuous_subtype_val.comp continuous_snd).norm
      exact (h1.inv₀ fun a => (hden a.1 a.2).ne').smul (continuous_subtype_val.comp continuous_snd)
    have hκ0 (w) : κ (0, w) = w := by
      refine Subtype.ext ?_
      change (max (1 - ((0 : I) : ℝ) / 2) ‖w.1‖)⁻¹ • w.1 = w.1
      rw [Set.Icc.coe_zero, zero_div, sub_zero, max_eq_left (hzn w), inv_one, one_smul]
    have hκS (t : I) (y : HandleSphere (q + 3)) : κ (t, sphereIncl _ y) = sphereIncl _ y := by
      refine Subtype.ext ?_
      have hn : ‖(sphereIncl (q + 3) y).1‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
      change (max (1 - (t : ℝ) / 2) ‖(sphereIncl (q + 3) y).1‖)⁻¹ • (sphereIncl (q + 3) y).1 = _
      rw [hn, max_eq_right (by linarith [t.2.1]), inv_one, one_smul]
    set w : Disc (q + 3) → c.total := fun z => coverProj c x (F (κ (1, z))) with hw
    have hwc : Continuous w :=
      (coverProj c x).continuous.comp (F.continuous.comp
        (hκc.comp (continuous_const.prodMk continuous_id)))
    have hwl (z) : w z ∈ ξ.leftHandSet (m.high i) ∧ v ≤ f (w z) := hFz _
    set π : Disc (q + 3) → ℝ := fun z => if g (w z) ≤ v' then θ (w z) else 0 with hπ
    have hwd (z) (h : g (w z) ≤ v') : w z ∈ levelDomain η v' :=
      hπv i _ (hwl z).1 (hwl z).2 h
    have hπc : Continuous π := by
      have h1 : ContinuousOn π {z | g (w z) ≤ v'} :=
        (hθc.comp hwc.continuousOn fun z hz => hwd z hz).congr fun z hz => ite_eq_left hz
      have h2 : ContinuousOn π {z | v' ≤ g (w z)} := by
        refine (continuousOn_const (c := (0 : ℝ))).congr fun z hz => ?_
        by_cases h : g (w z) ≤ v'
        · change (if g (w z) ≤ v' then θ (w z) else 0) = 0
          rw [ite_eq_left h, hθ0 _ (hwd z h).1 (le_antisymm h hz)]
        · exact ite_eq_right h
      have h3 := h1.union_of_isClosed h2 (isClosed_le (hgc.comp hwc) continuous_const)
        (isClosed_le continuous_const (hgc.comp hwc))
      refine continuousOn_univ.1 (h3.mono fun z _ => ?_)
      exact le_total (g (w z)) v'
    have hdirmem : ∀ z : EuclideanSpace ℝ (Fin (q + 3)), z ≠ 0 →
        ‖z‖⁻¹ • z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (q + 3))) 1 := fun z hz => by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
    set dir : Disc (q + 3) → HandleSphere (q + 3) := fun z =>
      if h : z.1 = 0 then m.spherePoint else ⟨‖z.1‖⁻¹ • z.1, hdirmem _ h⟩ with hdir
    have hdirc : ContinuousOn dir {z | z.1 ≠ 0} := by
      rw [continuousOn_iff_continuous_domRestrict]
      have h1 : Continuous fun z : {z : Disc (q + 3) | z.1 ≠ 0} =>
          (z.1.1 : EuclideanSpace ℝ _) := continuous_subtype_val.comp continuous_subtype_val
      have h2 : Continuous fun z : {z : Disc (q + 3) | z.1 ≠ 0} =>
          (⟨‖z.1.1‖⁻¹ • z.1.1, hdirmem _ z.2⟩ : HandleSphere (q + 3)) :=
        (((h1.norm.inv₀ fun z => norm_ne_zero_iff.2 z.2).smul h1)).subtype_mk _
      exact h2.congr fun z => (show dir z.1 = ⟨‖z.1.1‖⁻¹ • z.1.1, hdirmem _ z.2⟩ from
        dite_eq_right z.2).symm
    have hdir1 (z : Disc (q + 3)) (hz : 1 / 2 ≤ ‖z.1‖) : κ (1, z) = sphereIncl _ (dir z) := by
      have h0 : z.1 ≠ 0 := fun h => by
        rw [h, norm_zero] at hz
        norm_num at hz
      refine Subtype.ext ?_
      change (max (1 - ((1 : I) : ℝ) / 2) ‖z.1‖)⁻¹ • z.1 =
        ((if h : z.1 = 0 then m.spherePoint else
          (⟨‖z.1‖⁻¹ • z.1, hdirmem _ h⟩ : HandleSphere (q + 3)) : HandleSphere (q + 3)) :
            EuclideanSpace ℝ (Fin (q + 3)))
      rw [dite_eq_right h0, Set.Icc.coe_one, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        max_eq_right hz]
    have hdirS (y : HandleSphere (q + 3)) : dir (sphereIncl _ y) = y := by
      have hn : ‖(sphereIncl (q + 3) y).1‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
      have h0 : (sphereIncl (q + 3) y).1 ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; exact one_ne_zero)
      change (if h : (sphereIncl (q + 3) y).1 = 0 then m.spherePoint else
        (⟨‖(sphereIncl (q + 3) y).1‖⁻¹ • (sphereIncl (q + 3) y).1, hdirmem _ h⟩ :
          HandleSphere (q + 3))) = y
      rw [dite_eq_right h0]
      refine Subtype.ext ?_
      change ‖(sphereIncl (q + 3) y).1‖⁻¹ • (sphereIncl (q + 3) y).1 = y.1
      rw [hn, inv_one, one_smul]
      rfl
    set μ : Disc (q + 3) → ℝ := fun z =>
      if ‖z.1‖ ≤ 1 / 2 then 0 else (2 * ‖z.1‖ - 1) * min 0 (T (dir z)) with hμ
    have hμc : Continuous μ := by
      have hn : Continuous fun z : Disc (q + 3) => ‖z.1‖ := continuous_subtype_val.norm
      have h1 : ContinuousOn μ {z | ‖z.1‖ ≤ 1 / 2} :=
        (continuousOn_const (c := (0 : ℝ))).congr fun z hz => ite_eq_left hz
      have h2 : ContinuousOn μ {z | 1 / 2 ≤ ‖z.1‖} := by
        have hd : ContinuousOn dir {z | (1 : ℝ) / 2 ≤ ‖z.1‖} := hdirc.mono fun z hz h => by
          change (1 : ℝ) / 2 ≤ ‖z.1‖ at hz
          rw [h, norm_zero] at hz
          norm_num at hz
        have h3 : ContinuousOn (fun z => (2 * ‖z.1‖ - 1) * min 0 (T (dir z)))
            {z | (1 : ℝ) / 2 ≤ ‖z.1‖} :=
          ((continuousOn_const.mul hn.continuousOn).sub continuousOn_const).mul
            ((continuous_const.min continuous_id).comp_continuousOn (hTc.comp_continuousOn hd))
        refine h3.congr fun z hz => ?_
        by_cases h : ‖z.1‖ ≤ 1 / 2
        · have e : ‖z.1‖ = 1 / 2 := le_antisymm h hz
          change (if ‖z.1‖ ≤ 1 / 2 then 0 else (2 * ‖z.1‖ - 1) * min 0 (T (dir z))) =
            (2 * ‖z.1‖ - 1) * min 0 (T (dir z))
          rw [ite_eq_left h, e, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, zero_mul]
        · exact ite_eq_right h
      have h3 := h1.union_of_isClosed h2 (isClosed_le hn continuous_const)
        (isClosed_le continuous_const hn)
      refine continuousOn_univ.1 (h3.mono fun z _ => ?_)
      exact le_total ‖z.1‖ (1 / 2)
    set τ : Disc (q + 3) → ℝ := fun z => π z + μ z with hτ
    have hπS (z : Disc (q + 3)) (y : HandleSphere (q + 3)) (h : w z = xs y) :
        π z = max 0 (T y) := by
      change (if g (w z) ≤ v' then θ (w z) else 0) = max 0 (T y)
      rw [h]
      by_cases h1 : g (xs y) ≤ v'
      · rw [ite_eq_left h1, max_eq_right]
        refine (hgs y).le_iff_le.1 ?_
        simp only [flow_zero, hTg]
        exact h1
      · rw [ite_eq_right h1, max_eq_left]
        refine (hgs y).le_iff_le.1 ?_
        simp only [flow_zero, hTg]
        exact (not_le.1 h1).le
    have hτS (y : HandleSphere (q + 3)) : τ (sphereIncl _ y) = T y := by
      have hn : ‖(sphereIncl (q + 3) y).1‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
      have h1 : w (sphereIncl _ y) = xs y := by
        change coverProj c x (F (κ (1, sphereIncl _ y))) = xs y
        rw [hκS, hFb']
      have h2 : μ (sphereIncl _ y) = min 0 (T y) := by
        change (if ‖(sphereIncl (q + 3) y).1‖ ≤ 1 / 2 then 0 else _) = _
        rw [ite_eq_right (by rw [hn]; norm_num), hn, hdirS,
          show (2 : ℝ) * 1 - 1 = 1 by norm_num, one_mul]
      change π _ + μ _ = T y
      rw [hπS _ y h1, h2, max_add_min, zero_add]
    have hend (z : Disc (q + 3)) :
        flow η (τ z) (w z) ∈ ξ.leftHandSet (m.high i) ∧ v' ≤ g (flow η (τ z) (w z)) := by
      have hfw : f (w z) ∈ Ioo (0 : ℝ) 1 := by
        have hp : m.high i ∈ f.criticalPoints :=
          (m.range_high ▸ mem_range_self i : m.high i ∈ ξ.criticalOfIndex (q + 3)).1
        exact ⟨m.value_pos.trans_le (hwl z).2, (apply_le_of_mem_leftHandSet' ξ (hwl z).1).trans_lt
          (Rearrange.mem_Ioo_of_mem_criticalPoints hp).2⟩
      have hgw : g (w z) ∈ Ioo (0 : ℝ) 1 := (apply_mem_Ioo_iff f g _).1 hfw
      have hp' : m.high i ∈ g.criticalPoints :=
        hcrit.symm ▸ (m.range_high ▸ mem_range_self i : m.high i ∈ ξ.criticalOfIndex (q + 3)).1
      refine ⟨?_, ?_⟩
      · rw [← hleft]
        exact (flow_mem_leftHandSet_iff (ξ := η) hgw hp' _).2 ((hleft _).symm ▸ (hwl z).1)
      by_cases hz : ‖z.1‖ ≤ 1 / 2
      · have h2 : τ z = π z := by
          change π z + (if ‖z.1‖ ≤ 1 / 2 then 0 else _) = π z
          rw [ite_eq_left hz, add_zero]
        rw [h2]
        by_cases h1 : g (w z) ≤ v'
        · rw [show π z = θ (w z) from ite_eq_left h1, hθv _ (hwd z h1)]
        · rw [show π z = 0 from ite_eq_right h1, flow_zero]
          exact (not_le.1 h1).le
      · have h1 : w z = xs (dir z) := by
          change coverProj c x (F (κ (1, z))) = _
          rw [hdir1 z (not_le.1 hz).le, hFb']
        have h2 : τ z = max 0 (T (dir z)) + (2 * ‖z.1‖ - 1) * min 0 (T (dir z)) := by
          change π z + (if ‖z.1‖ ≤ 1 / 2 then 0 else _) = _
          rw [ite_eq_right hz, hπS z _ h1]
        have h3 : T (dir z) ≤ τ z := by
          rw [h2]
          rcases le_total 0 (T (dir z)) with h | h
          · rw [max_eq_right h, min_eq_left h, mul_zero, add_zero]
          · rw [max_eq_left h, min_eq_right h, zero_add]
            have h4 : 2 * ‖z.1‖ - 1 ≤ 1 := by linarith [hzn z]
            nlinarith
        have h4 := (hgs (dir z)).monotone h3
        simp only [hTg] at h4
        rw [h1]
        exact h4
    set K : C(I × Disc (q + 3), c.total) :=
      ⟨fun a => flow η (a.1 * τ a.2) (coverProj c x (F (κ a))), by
        exact (continuous_flow η).comp
          (((continuous_subtype_val.comp continuous_fst).mul
            ((hπc.add hμc).comp continuous_snd)).prodMk
              ((coverProj c x).continuous.comp (F.continuous.comp hκc)))⟩ with hK
    have hK0 : ∀ z, K (0, z) = coverProj c x (F z) := fun z => by
      change flow η (((0 : I) : ℝ) * _) (coverProj c x (F (κ (0, z)))) = _
      rw [Set.Icc.coe_zero, zero_mul, flow_zero, hκ0]
    set L := hcov.liftHomotopy K F hK0 with hL
    have hpL (a) : coverProj c x (L a) = K a := congrFun (hcov.liftHomotopy_lifts K F hK0) a
    have hL0 (z) : L (0, z) = F z := hcov.liftHomotopy_zero K F hK0 z
    set F' : C(Disc (q + 3), PathCover x) :=
      L.comp ((ContinuousMap.const _ (1 : I)).prodMk (ContinuousMap.id _)) with hF'
    have hF'p (z) : coverProj c x (F' z) = flow η (τ z) (w z) := by
      change coverProj c x (L (1, z)) = _
      rw [hpL]
      change flow η (((1 : I) : ℝ) * τ z) (coverProj c x (F (κ (1, z)))) = _
      rw [Set.Icc.coe_one, one_mul]
    have hKS (t : I) (y : HandleSphere (q + 3)) :
        K (t, sphereIncl _ y) = flow η (t * T y) (xs y) := by
      change flow η (t * τ (sphereIncl _ y)) (coverProj c x (F (κ (t, sphereIncl _ y)))) = _
      rw [hτS, hκS, hFb']
    have hbd (t : I) : ∀ z ∈ range (sphereIncl (q + 3)), L (t, z) ∈ coverProj c x ⁻¹' A := by
      rintro _ ⟨y, rfl⟩
      change coverProj c x (L (t, sphereIncl _ y)) ∈ A
      rw [hpL, hKS]
      rcases le_total 0 (T y) with h | h
      · refine Or.inr ?_
        have h1 := (hgs y).monotone (show (t : ℝ) * T y ≤ T y from
          mul_le_of_le_one_left h t.2.2)
        simp only [hTg] at h1
        exact h1
      · refine Or.inl ?_
        have h1 := hfmono (xs y) (mul_nonpos_of_nonneg_of_nonpos t.2.1 h)
        simp only [flow_zero, hxv] at h1
        exact h1
    have hF'S (y : HandleSphere (q + 3)) : coverProj c x (F' (sphereIncl _ y)) = xs' y := by
      rw [hF'p, hτS]
      have h1 : w (sphereIncl _ y) = xs y := by
        change coverProj c x (F (κ (1, sphereIncl _ y))) = xs y
        rw [hκS, hFb']
      rw [h1, hTx]
    let Hxs : ContinuousMap.Homotopy xs xs' :=
      { toFun := fun a => flow η (a.1 * T a.2) (xs a.2)
        continuous_toFun := (continuous_flow η).comp
          (((continuous_subtype_val.comp continuous_fst).mul (hTc.comp continuous_snd)).prodMk
            (xs.continuous.comp continuous_snd))
        map_zero_left := fun y => by
          change flow η (((0 : I) : ℝ) * T y) (xs y) = xs y
          rw [Set.Icc.coe_zero, zero_mul, flow_zero]
        map_one_left := fun y => by
          change flow η (((1 : I) : ℝ) * T y) (xs y) = xs' y
          rw [Set.Icc.coe_one, one_mul, hTx] }
    have hcore : m'.IsCoreMap i F' := by
      refine ⟨fun y ρ => ?_, fun z => ?_⟩
      · have key : ∀ (p₀ : HandleSphere (q + 3)) (hp₀ : p₀ = m.spherePoint)
            (a' : Path x (xs' p₀)),
            Path.Homotopic.Quotient.mk a' = Path.Homotopic.Quotient.mk
              ((m.arc i).trans ((Hxs.evalAt m.spherePoint).cast rfl (congrArg xs' hp₀))) →
            ∀ ρ : Path p₀ y, F' (sphereIncl _ y) =
              ⟨xs' y, Path.Homotopic.Quotient.mk (a'.trans (ρ.map xs'.continuous))⟩ := by
          intro p₀ hp₀
          subst hp₀
          intro a' ha' ρ
          have h1 := pathCover_lift_endpoint ((m.arc i).trans (ρ.map xs.continuous))
            (Hxs.evalAt y) ⟨fun t => L (t, sphereIncl _ y),
              L.continuous.comp (continuous_id.prodMk continuous_const)⟩
            (fun t => by
              change coverProj c x (L (t, sphereIncl _ y)) = _
              rw [hpL, hKS]
              rfl)
            (by
              change L (0, sphereIncl _ y) = _
              rw [hL0]
              exact hFb y ρ)
          change F' (sphereIncl _ y) = _ at h1
          rw [h1]
          refine Sigma.ext rfl (heq_of_eq ?_)
          change Path.Homotopic.Quotient.mk
              (((m.arc i).trans (ρ.map xs.continuous)).trans (Hxs.evalAt y)) =
            Path.Homotopic.Quotient.mk (a'.trans (ρ.map xs'.continuous))
          have h2 := homotopic_path_transfer Hxs ρ
          rw [Path.Homotopic.Quotient.mk_trans a', ha']
          have e : (Hxs.evalAt m.spherePoint).cast rfl (congrArg xs' rfl) =
              Hxs.evalAt m.spherePoint := rfl
          rw [e]
          simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
            at h2 ⊢
          rw [h2]
        refine key m'.spherePoint hpoint (m'.arc i) (harc i _ fun t => ?_) ρ
        rfl
      · change coverProj c x (F' z) ∈ η.leftHandSet (m'.high i) ∧ v' ≤ g (coverProj c x (F' z))
        rw [hF'p, hhigh, hleft]
        exact hend z
    have hsc : m'.IsSphereCycle i a := by
      unfold IsSphereCycle
      rw [horient]
      exact ha
    have hbdry : boundary ℤ (q + 2) (push ℤ F' (q + 3) d) =
        push ℤ (F'.comp (sphereIncl (q + 3))) (q + 2) a := by
      rw [← push_boundary, hd, push_comp]
    have hcyc' : (Submodule.Quotient.mk (push ℤ F' (q + 3) d) :
        (Relative.complex ℤ (coverProj c x ⁻¹' A')).M (q + 3)) ∈
          (Relative.complex ℤ (coverProj c x ⁻¹' A')).cycles (q + 3) := by
      refine (Submodule.Quotient.mk_eq_zero _).2 ?_
      change boundary ℤ (q + 2) (push ℤ F' (q + 3) d) ∈
        supportedIn ℤ (coverProj c x ⁻¹' A') (q + 2)
      rw [hbdry]
      refine push_supportedIn ℤ (F'.comp (sphereIncl (q + 3)))
        (show MapsTo (F'.comp (sphereIncl (q + 3))) univ (coverProj c x ⁻¹' A') from
          fun y _ => ?_) _ (mem_supportedIn_univ a)
      change g (coverProj c x (F' (sphereIncl _ y))) ≤ v'
      rw [hF'S, hxv']
    refine ⟨_, ⟨F', a, d, hcore, hsc, hd, hcyc', rfl⟩, ?_⟩
    have hδ : (Submodule.Quotient.mk d :
        (Relative.complex ℤ (range (sphereIncl (q + 3)))).M (q + 3)) ∈
          (Relative.complex ℤ (range (sphereIncl (q + 3)))).cycles (q + 3) := by
      refine (Submodule.Quotient.mk_eq_zero _).2 ?_
      change boundary ℤ (q + 2) d ∈ supportedIn ℤ (range (sphereIncl (q + 3))) (q + 2)
      rw [hd]
      exact push_supportedIn ℤ (sphereIncl (q + 3))
        (show MapsTo (sphereIncl (q + 3)) univ (range (sphereIncl (q + 3))) from
          fun y _ => mem_range_self y) _ (mem_supportedIn_univ a)
    have hF'A : MapsTo F' (range (sphereIncl (q + 3))) (coverProj c x ⁻¹' A) := hbd 1
    have hFA : MapsTo F (range (sphereIncl (q + 3))) (coverProj c x ⁻¹' A) := fun z hz => by
      rw [← hL0]
      exact hbd 0 z hz
    let HF : ContinuousMap.Homotopy F F' :=
      { toContinuousMap := L
        map_zero_left := hL0
        map_one_left := fun _ => rfl }
    have h1 := LinearMap.congr_fun (relative_eq_of_homotopy
      (A := range (sphereIncl (q + 3))) (B := coverProj c x ⁻¹' A) HF (fun t z hz => hbd t z hz)
      hFA hF'A (q + 3))
      ((Relative.complex ℤ (range (sphereIncl (q + 3)))).cycleClass _ hδ)
    have h2 (G : C(Disc (q + 3), PathCover x)) (C' : Set c.total) (hC : C' ⊆ A)
        (hG : MapsTo G (range (sphereIncl (q + 3))) (coverProj c x ⁻¹' A))
        (hc' : (Submodule.Quotient.mk (push ℤ G (q + 3) d) :
          (Relative.complex ℤ (coverProj c x ⁻¹' C')).M (q + 3)) ∈
            (Relative.complex ℤ (coverProj c x ⁻¹' C')).cycles (q + 3)) :
        coverIncl hC (q + 3) ((Relative.complex ℤ (coverProj c x ⁻¹' C')).cycleClass _ hc') =
          (Relative.inducedMap ℤ _ _ G hG).homologyMap (q + 3)
            ((Relative.complex ℤ (range (sphereIncl (q + 3)))).cycleClass _ hδ) := by
      refine ((Relative.inducedMap ℤ _ _ (ContinuousMap.id (PathCover x))
        (mapsTo_coverIncl hC)).homologyMap_cycleClass hc').trans ?_
      refine Eq.trans ?_ ((Relative.inducedMap ℤ _ _ G hG).homologyMap_cycleClass hδ).symm
      congr 1
      exact congrArg Submodule.Quotient.mk (push_id ℤ (q + 3) (push ℤ G (q + 3) d))
    rw [h2 F' A' hA'A hF'A hcyc', h2 F W hWA hFA hcyc]
    exact h1.symm
  obtain ⟨e, he, hze⟩ := hz
  choose e' he' hee using fun i => key i (e i) (he i)
  refine ⟨e', he', hinj ?_⟩
  have hlA' : range c.lower ⊆ A' := by
    rintro _ ⟨b, rfl⟩
    change g (c.lower b) ≤ v'
    rw [(g.eq_zero_iff _).2 (mem_range_self b)]
    exact hv'0.le
  have hlW : range c.lower ⊆ W := by
    rintro _ ⟨b, rfl⟩
    change f (c.lower b) ≤ v
    rw [(f.eq_zero_iff _).2 (mem_range_self b)]
    exact m.value_pos.le
  have h1 : coverIncl hA'A (q + 3) (coverIncl (x := x) hlA' (q + 3) z) =
      coverIncl hWA (q + 3) (coverIncl (x := x) hlW (q + 3) z) := by
    have h2 (C' : Set c.total) (hl : range c.lower ⊆ C') (hC : C' ⊆ A) :
        coverIncl hC (q + 3) (coverIncl (x := x) hl (q + 3) z) =
          coverIncl (x := x) (hl.trans hC) (q + 3) z :=
      relative_apply_comp (ContinuousMap.id _) (ContinuousMap.id _) (ContinuousMap.id _) rfl
        (mapsTo_coverIncl hl) (mapsTo_coverIncl hC) (mapsTo_coverIncl (hl.trans hC)) (q + 3) z
    rw [h2 A' hlA' hA'A, h2 W hlW hWA]
  change coverIncl hA'A (q + 3) (coverIncl (x := x) hlA' (q + 3) z) =
    coverIncl hA'A (q + 3) (coverCombination A' (q + 3) u e')
  change coverIncl (x := x) hlW (q + 3) z = coverCombination W (q + 3) u e at hze
  rw [h1, hze, coverIncl_coverCombination, coverIncl_coverCombination]
  simp only [hee]

end Marking

end Novikov.SmoothCobordism.Slide
