module

public import Novikov.HomotopySphere.EvenSurgery.Disjoint.LocalIntersection.ModelDisc

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Module unitInterval
open OAI.Topology.SingularHomology
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (HandleSphere)
open SmoothCobordism.Whitney SmoothCobordism.Slide SmoothCobordism.Slide.Inverse

universe u

section Local

variable (q : ℕ)

local notation "𝔼" => EuclideanSpace ℝ (Fin (q + 2))

local notation "ℙ" => Fin (q + 2) → ℝ

local notation "𝒮" => HandleSphere (q + 3)

variable {EV V : Type*} [NormedAddCommGroup EV] [NormedSpace ℝ EV] [FiniteDimensional ℝ EV]
  [TopologicalSpace V] [ChartedSpace EV V] [IsManifold 𝓘(ℝ, EV) ∞ V]
  {Y : Type u} [TopologicalSpace Y] (ι : C(V, Y)) {f : HandleSphere (q + 3) → V}
  (hf : IsSmoothSheet (EuclideanSpace ℝ (Fin (q + 2))) EV f)

include hf

theorem exists_isDiscClass (hι : IsOpenEmbedding ι) (y : 𝒮) (A : 𝔼 →L[ℝ] EV)
    (hA : Injective (A.coprod (sheetDerivative q (EV := EV) f y))) : ∃ a, IsDiscClass q ι f y A a := by
  obtain ⟨δ, hδ, h⟩ := exists_radius_modelDisc q ι hf hι y (ContinuousMap.const I A) (fun _ => hA)
    (fun p => A p.2) one_pos (A.continuous.comp continuous_snd).continuousOn
    (fun c hc => Eventually.of_forall fun w _ => by
      change ‖A w - A w‖ ≤ c * ‖w‖
      rw [sub_self, norm_zero]
      positivity)
  refine ⟨discClass q (range (ι ∘ f))ᶜ (modelDisc q ι f y δ A 0), δ, hδ, fun ε hε => ?_⟩
  let E : C(I, ℝ) := ⟨fun t => (1 - (t : ℝ)) * ε + t * δ,
    ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)⟩
  have hE (t : I) : E t ∈ Ioc 0 δ := by
    have h₁ := t.2.1
    have h₂ := t.2.2
    have h₃ := hε.1
    have h₄ := hε.2
    change (1 - (t : ℝ)) * ε + t * δ ∈ Ioc 0 δ
    refine ⟨?_, by nlinarith⟩
    have h₅ : ε ≤ (1 - (t : ℝ)) * ε + t * δ := by nlinarith
    exact h₃.trans_le h₅
  obtain ⟨h₁, h₂⟩ := h E (ContinuousMap.const I 0) hE (fun _ => by
    change ‖(0 : 𝔼)‖ ≤ δ
    rw [norm_zero]
    exact hδ.le)
  have e₀ : E 0 = ε := by
    change (1 - (0 : ℝ)) * ε + 0 * δ = ε
    ring
  have e₁ : E 1 = δ := by
    change (1 - (1 : ℝ)) * ε + 1 * δ = δ
    ring
  rw [e₀, e₁] at h₂
  have h₃ := h₁ 0
  rw [e₀] at h₃
  exact ⟨h₃.1, h₃.2, h₂⟩

theorem isDiscClass_of_smooth (hι : IsOpenEmbedding ι) (y : 𝒮) (g : 𝔼 → V) (hg0 : g 0 = f y)
    (hg : ∀ᶠ w in 𝓝 0, ContMDiffAt 𝓘(ℝ, 𝔼) 𝓘(ℝ, EV) ∞ g w) (A : 𝔼 →L[ℝ] EV)
    (hA' : HasFDerivAt (fun w => chartAt EV (f y) (g w)) A 0)
    (hA : Injective (A.coprod (sheetDerivative q (EV := EV) f y)))
    (a : Relative.Homology ℤ (range (ι ∘ f))ᶜ (q + 2)) (ha : IsDiscClass q ι f y A a) :
    ∃ δ > (0 : ℝ), ∀ ε ∈ Ioc 0 δ,
      MapsTo (fun v => ι (g (shrink q ε v))) ({0}ᶜ : Set ℙ) (range (ι ∘ f))ᶜ ∧
        discClass q (range (ι ∘ f))ᶜ (fun v => ι (g (shrink q ε v))) = a := by
  set c := chartAt EV (f y) with hc
  set γ : 𝔼 → EV := fun w => c (g w) - c (f y) with hγ
  have h00 : chartSheet q (EV := EV) f y 0 = c (f y) := by
    change c (f (sphereParam q y 0)) = c (f y)
    rw [sphereParam_zero]
  have hsrc : ∀ᶠ w in 𝓝 (0 : 𝔼), g w ∈ c.source ∧ ContinuousAt γ w := by
    have h₁ : ∀ᶠ w in 𝓝 (0 : 𝔼), g w ∈ c.source := by
      refine hg.self_of_nhds.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds ?_)
      rw [hg0]
      exact mem_chart_source _ _
    filter_upwards [h₁, hg] with w h₂ h₃
    exact ⟨h₂, ((c.continuousAt h₂).comp h₃.continuousAt).sub continuousAt_const⟩
  obtain ⟨ρ, hρ, k⟩ := Metric.eventually_nhds_iff.1 hsrc
  let Γ : I × 𝔼 → EV := fun p => (1 - (p.1 : ℝ)) • γ p.2 + (p.1 : ℝ) • A p.2
  have hΓc : ContinuousOn Γ (univ ×ˢ ball 0 ρ) := by
    refine continuousOn_of_forall_continuousAt fun p hp => ?_
    have h₁ : ContinuousAt (fun p : I × 𝔼 => γ p.2) p :=
      (k (mem_ball.1 hp.2)).2.comp (f := Prod.snd) continuousAt_snd
    have h₂ : Continuous fun p : I × 𝔼 => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub h₂).continuousAt.smul h₁).add
      (h₂.continuousAt.smul (A.continuous.comp continuous_snd).continuousAt)
  have hγ0 : γ 0 = 0 := by
    change c (g 0) - c (f y) = 0
    rw [hg0, sub_self]
  have hΓ : ∀ b > (0 : ℝ), ∀ᶠ w in 𝓝 0, ∀ t,
      ‖Γ (t, w) - (ContinuousMap.const I A) t w‖ ≤ b * ‖w‖ := by
    intro b hb
    have h := (hA'.sub_const (c (f y))).isLittleO.def hb
    filter_upwards [h] with w hw t
    have e : γ w - γ 0 - A (w - 0) = γ w - A w := by rw [hγ0, sub_zero, sub_zero]
    change ‖γ w - γ 0 - A (w - 0)‖ ≤ b * ‖w - 0‖ at hw
    rw [e, sub_zero] at hw
    have e' : Γ (t, w) - A w = (1 - (t : ℝ)) • (γ w - A w) := by
      change (1 - (t : ℝ)) • γ w + (t : ℝ) • A w - A w = _
      module
    change ‖Γ (t, w) - A w‖ ≤ b * ‖w‖
    rw [e', norm_smul, Real.norm_of_nonneg (sub_nonneg.2 t.2.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [t.2.1])).trans hw
  obtain ⟨δ, hδ, h⟩ := exists_radius_modelDisc q ι hf hι y (ContinuousMap.const I A) (fun _ => hA)
    Γ hρ hΓc hΓ
  obtain ⟨δ', hδ', h'⟩ := ha
  set C := ‖((chartEquiv q).symm : ℙ →L[ℝ] 𝔼)‖ with hC
  have hC0 : 0 ≤ C := norm_nonneg _
  refine ⟨min (min δ δ') (ρ / (2 * (C + 1))), lt_min (lt_min hδ hδ') (by positivity),
    fun ε hε => ?_⟩
  have hεδ : ε ∈ Ioc 0 δ := ⟨hε.1, hε.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hεδ' : ε ∈ Ioc 0 δ' := ⟨hε.1, hε.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hw (v : ℙ) : g (shrink q ε v) ∈ c.source := by
    refine (k ?_).1
    rw [dist_zero_right]
    refine (norm_shrink_le q hε.1.le v).trans_lt ?_
    refine (mul_le_mul_of_nonneg_left (hε.2.trans (min_le_right _ _)) hC0).trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨h₁, h₂⟩ := h (ContinuousMap.const I ε) (ContinuousMap.const I 0) (fun _ => hεδ)
    (fun _ => by
      change ‖(0 : 𝔼)‖ ≤ δ
      rw [norm_zero]
      exact hδ.le)
  have e₀ : modelDisc q ι f y ε (fun w => Γ (0, w)) 0 = fun v => ι (g (shrink q ε v)) := by
    funext v
    change ι (c.symm (chartSheet q (EV := EV) f y 0 + ((1 - (0 : ℝ)) • γ (shrink q ε v) +
      (0 : ℝ) • A (shrink q ε v)))) = _
    rw [sub_zero, one_smul, zero_smul, add_zero, h00]
    change ι (c.symm (c (f y) + (c (g (shrink q ε v)) - c (f y)))) = _
    rw [add_sub_cancel, c.left_inv (hw v)]
  have e₁ : modelDisc q ι f y ε (fun w => Γ (1, w)) 0 = modelDisc q ι f y ε A 0 := by
    funext v
    change ι (c.symm (chartSheet q (EV := EV) f y 0 + ((1 - (1 : ℝ)) • γ (shrink q ε v) +
      (1 : ℝ) • A (shrink q ε v)))) = _
    rw [sub_self, zero_smul, zero_add, one_smul]
    rfl
  change discClass q _ (modelDisc q ι f y ε (fun w => Γ (0, w)) 0) =
    discClass q _ (modelDisc q ι f y ε (fun w => Γ (1, w)) 0) at h₂
  have h₃ := (h₁ 0).2
  change MapsTo (modelDisc q ι f y ε (fun w => Γ (0, w)) 0) _ _ at h₃
  rw [e₀] at h₂ h₃
  rw [e₁] at h₂
  exact ⟨h₃, h₂.trans (h' ε hεδ').2.2⟩

end Local

end Novikov.HomotopySphere.EvenSurgery
