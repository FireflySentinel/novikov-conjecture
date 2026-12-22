module

public import Novikov.SmoothCobordism.Slide.Eliminate.One.Orbits
public import Novikov.SmoothCobordism.Slide.Eliminate.One.Path
public import Novikov.SmoothCobordism.Slide.Eliminate.One.Cover
public import Novikov.SmoothCobordism.Slide.Eliminate.One.Interior
public import Novikov.SmoothCobordism.Slide.Orbit

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology TopologicalSpace Module
open scoped Manifold ContDiff unitInterval

namespace Novikov.SmoothCobordism.Slide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level LevelGroup

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}

theorem homotopic_of_chart [ConnectedSpace c.total] (hk : 1 ≤ k) {g₂ g₃ : c.MorseFunction}
    (ζ : g₂.GradientLikeField) (η₃ : g₃.GradientLikeField) {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1)
    (hreg : ∀ r ∈ g₃.criticalPoints, g₃ r ≠ b)
    (hlow : ∀ r (hr : r ∈ g₃.criticalPoints), g₃ r < b → 1 + η₃.index r hr < k + 2)
    (hhigh : ∀ r (hr : r ∈ g₃.criticalPoints), b < g₃ r →
      1 + (k + 2 - η₃.index r hr) < k + 2)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {ρ cv : ℝ} (hρ : 0 < ρ)
    {β : X → c.total} {κ : c.total → X} (hβc : ContinuousOn β (ball 0 ρ))
    (hκc : ContinuousOn κ (β '' ball 0 ρ)) (hκβ : ∀ w ∈ ball (0 : X) ρ, κ (β w) = w)
    (hβ : ∀ w ∈ ball (0 : X) ρ, β w ∈ (cobordismModel (k + 1)).interior c.total ∧
      β w ∈ hitSet η₃ b)
    {T : HandleSphere 2 → c.total} (hTc : Continuous T)
    (hchart : ∀ θ, T θ ∈ hitSet ζ cv ∧
      ∃ w ∈ ball (0 : X) ρ, hitPoint ζ cv (T θ) = β w ∧ hitPoint η₃ b (β w) = T θ)
    {h : EuclideanSpace ℝ (Fin 2) → c.total} (hhc : ContinuousOn h (closedBall 0 1))
    (hh : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      h x ∈ (cobordismModel (k + 1)).interior c.total ∧ h x ∈ hitSet η₃ b)
    (A G : C(HandleSphere 2, levelSet g₃ b)) (hA : ∀ θ, (A θ : c.total) = T θ)
    (hG : ∀ θ : HandleSphere 2, (G θ : c.total) = hitPoint η₃ b (h θ)) : A.Homotopic G := by
  have h0mem : (0 : X) ∈ ball (0 : X) ρ := mem_ball_self hρ
  obtain ⟨w, hw⟩ : ∃ w : HandleSphere 2 → X, w = fun θ => κ (hitPoint ζ cv (T θ)) := ⟨_, rfl⟩
  have hwθ : ∀ θ, w θ ∈ ball (0 : X) ρ ∧ hitPoint ζ cv (T θ) = β (w θ) ∧
      hitPoint η₃ b (β (w θ)) = T θ := by
    intro θ
    obtain ⟨-, w', hw', h1, h2⟩ := hchart θ
    have e : w θ = w' := by
      rw [hw]
      change κ (hitPoint ζ cv (T θ)) = w'
      rw [h1, hκβ w' hw']
    rw [e]
    exact ⟨hw', h1, h2⟩
  have hwc : Continuous w := by
    have h1 : Continuous fun θ => hitPoint ζ cv (T θ) :=
      (contMDiffOn_hitPoint ζ cv).continuousOn.comp_continuous hTc fun θ => (hchart θ).1
    rw [hw]
    exact hκc.comp_continuous h1 fun θ => ⟨w θ, (hwθ θ).1, (hwθ θ).2.1.symm⟩
  have hsmul : ∀ (s : I) (x : X), x ∈ ball (0 : X) ρ → (1 - (s : ℝ)) • x ∈ ball (0 : X) ρ := by
    intro s x hx
    rw [mem_ball_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 s.2.2)]
    exact (mul_le_of_le_one_left (norm_nonneg x) (by linarith [s.2.1])).trans_lt hx
  have hφc : ContinuousOn (fun x => hitPoint η₃ b (β x)) (ball 0 ρ) :=
    (contMDiffOn_hitPoint η₃ b).continuousOn.comp hβc fun x hx => (hβ x hx).2
  have hφl : ∀ x ∈ ball (0 : X) ρ, hitPoint η₃ b (β x) ∈ levelSet g₃ b := fun x hx =>
    levelPush_mem_levelSet η₃ (hβ x hx).1 (hβ x hx).2
  have h0ball : (0 : EuclideanSpace ℝ (Fin 2)) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    mem_closedBall_self zero_le_one
  have hψl : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      hitPoint η₃ b (h x) ∈ levelSet g₃ b := fun x hx =>
    levelPush_mem_levelSet η₃ (hh x hx).1 (hh x hx).2
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : levelSet g₃ b, (a₀ : c.total) = hitPoint η₃ b (β 0) :=
    ⟨⟨_, hφl 0 h0mem⟩, rfl⟩
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : levelSet g₃ b, (b₀ : c.total) = hitPoint η₃ b (h 0) :=
    ⟨⟨_, hψl 0 h0ball⟩, rfl⟩
  have hcw : Continuous fun z : I × HandleSphere 2 => (1 - (z.1 : ℝ)) • w z.2 :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul (hwc.comp continuous_snd)
  have hcA : Continuous fun z : I × HandleSphere 2 => hitPoint η₃ b (β ((1 - (z.1 : ℝ)) • w z.2)) :=
    hφc.comp_continuous hcw fun z => hsmul z.1 _ (hwθ z.2).1
  have hA0 : A.Homotopic (ContinuousMap.const _ a₀) := by
    have hm : ∀ z : I × HandleSphere 2,
        hitPoint η₃ b (β ((1 - (z.1 : ℝ)) • w z.2)) ∈ levelSet g₃ b := fun z =>
      hφl _ (hsmul z.1 _ (hwθ z.2).1)
    have h0 : ∀ θ, hitPoint η₃ b (β ((1 - ((0 : I) : ℝ)) • w θ)) = (A θ : c.total) := by
      intro θ
      rw [show ((0 : I) : ℝ) = 0 from rfl, sub_zero, one_smul, hA]
      exact (hwθ θ).2.2
    have h1 : ∀ θ : HandleSphere 2,
        hitPoint η₃ b (β ((1 - ((1 : I) : ℝ)) • w θ)) = (a₀ : c.total) := by
      intro θ
      rw [show ((1 : I) : ℝ) = 1 from rfl, sub_self, zero_smul, ha₀]
    exact ⟨⟨⟨fun z => ⟨_, hm z⟩, hcA.subtype_mk hm⟩, fun θ => Subtype.ext (h0 θ),
      fun θ => Subtype.ext (h1 θ)⟩⟩
  have hθsmul : ∀ (s : I) (θ : HandleSphere 2),
      (1 - (s : ℝ)) • (θ : EuclideanSpace ℝ (Fin 2)) ∈ closedBall 0 1 := by
    intro s θ
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 s.2.2),
      norm_eq_of_mem_sphere θ, mul_one]
    linarith [s.2.1]
  have hch : Continuous fun z : I × HandleSphere 2 =>
      (1 - (z.1 : ℝ)) • (z.2 : EuclideanSpace ℝ (Fin 2)) :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)
  have hcG : Continuous fun z : I × HandleSphere 2 =>
      hitPoint η₃ b (h ((1 - (z.1 : ℝ)) • (z.2 : EuclideanSpace ℝ (Fin 2)))) :=
    (contMDiffOn_hitPoint η₃ b).continuousOn.comp_continuous
      (hhc.comp_continuous hch fun z => hθsmul z.1 z.2) fun z => (hh _ (hθsmul z.1 z.2)).2
  have hG0 : G.Homotopic (ContinuousMap.const _ b₀) := by
    have hm : ∀ z : I × HandleSphere 2,
        hitPoint η₃ b (h ((1 - (z.1 : ℝ)) • (z.2 : EuclideanSpace ℝ (Fin 2)))) ∈ levelSet g₃ b :=
      fun z => hψl _ (hθsmul z.1 z.2)
    have h0 : ∀ θ : HandleSphere 2,
        hitPoint η₃ b (h ((1 - ((0 : I) : ℝ)) • (θ : EuclideanSpace ℝ (Fin 2)))) =
          (G θ : c.total) := by
      intro θ
      rw [show ((0 : I) : ℝ) = 0 from rfl, sub_zero, one_smul, hG]
    have h1 : ∀ θ : HandleSphere 2,
        hitPoint η₃ b (h ((1 - ((1 : I) : ℝ)) • (θ : EuclideanSpace ℝ (Fin 2)))) =
          (b₀ : c.total) := by
      intro θ
      rw [show ((1 : I) : ℝ) = 1 from rfl, sub_self, zero_smul, hb₀]
    exact ⟨⟨⟨fun z => ⟨_, hm z⟩, hcG.subtype_mk hm⟩, fun θ => Subtype.ext (h0 θ),
      fun θ => Subtype.ext (h1 θ)⟩⟩
  have hjoin : JoinedIn (levelSet g₃ b) (a₀ : c.total) (b₀ : c.total) :=
    joinedIn_levelSet η₃ hb hreg hk hlow hhigh a₀.2 b₀.2
  refine hA0.trans (ContinuousMap.Homotopic.trans ?_ hG0.symm)
  exact ⟨{ toFun := fun z => ⟨hjoin.somePath z.1, hjoin.somePath_mem z.1⟩
           continuous_toFun := (hjoin.somePath.continuous.comp continuous_fst).subtype_mk _
           map_zero_left := fun _ => Subtype.ext hjoin.somePath.source
           map_one_left := fun _ => Subtype.ext hjoin.somePath.target }⟩

end Novikov.SmoothCobordism.Slide
