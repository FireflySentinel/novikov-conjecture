module

public import Novikov.SmoothCobordism.HandleSlide.SlideAssemble
public import Novikov.SmoothCobordism.Fundamental.SlideAlgebra

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff unitInterval

namespace Novikov.SmoothCobordism.HandleSlide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level Slide Slide.Inverse Whitney
  HandleHomology Novikov.Fibering SphereSum

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}
  {ξ : f.GradientLikeField} {q s α β : ℕ} {x : c.total}

theorem pathCover_mk_congr_base {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] {x : X} {S : Type*} [TopologicalSpace S] (T U : S → X)
    (hT : Continuous T) (hU : Continuous U) (h : T = U) {s₀ s₁ y : S} (hs : s₀ = s₁)
    (a : Path x (T s₀)) (b : Path x (U s₁)) (hab : ∀ t, a t = b t) (ρ₀ : Path s₀ y)
    (ρ₁ : Path s₁ y) (hρ : ∀ t, ρ₀ t = ρ₁ t) :
    (⟨T y, .mk (a.trans (ρ₀.map hT))⟩ : PathCover x) = ⟨U y, .mk (b.trans (ρ₁.map hU))⟩ := by
  subst hs
  have e : ρ₀ = ρ₁ := Path.ext (funext hρ)
  subst e
  exact pathCover_mk_congr T U hT hU h a b hab ρ₀

theorem represents_slide_of_coreMap [ConnectedSpace c.total] {η : f.GradientLikeField}
    (m : Marking ξ q s α β x) (m' : Marking η q s α β x) {i j : Fin α} (hij : i ≠ j)
    (S' : HandleSphere (q + 3) → m.level.manifold) (hS'c : Continuous S')
    (hS'sp : S' m.spherePoint = m.sphere i m.spherePoint)
    (hv : m'.value = m.value) (hhigh : m'.high = m.high) (horient : m'.orient = m.orient)
    (hspt : m'.spherePoint = m.spherePoint)
    (hsph : ∀ a θ, m'.level.incl (m'.sphere a θ) =
      m.level.incl (Function.update m.sphere i S' a θ))
    (harc : ∀ a t, m'.arc a t = m.arc a t)
    (hbelow : ∀ a, ∀ z ∈ f.criticalPoints, Rearrange.Link ξ z (m.high a) → f z < m.value)
    (hbelow' : ∀ a, ∀ z ∈ f.criticalPoints, Rearrange.Link η z (m.high a) → f z < m.value)
    (hleft : ∀ a, a ≠ i → ξ.leftHandSet (m.high a) = η.leftHandSet (m.high a))
    (hcore : ∀ ei ej, m.IsCoreClass i ei → m.IsCoreClass j ej →
      ∃ (F : C(Disc (q + 3), PathCover x))
        (a : OAI.Topology.SingularHomology.Chains ℤ (HandleSphere (q + 3)) (q + 2))
        (d : OAI.Topology.SingularHomology.Chains ℤ (Disc (q + 3)) (q + 3)),
        ((∀ (y : HandleSphere (q + 3)) (ρ : Path m.spherePoint y),
            F (sphereIncl _ y) = ⟨m.level.incl (S' y),
              .mk (((m.arc i).cast rfl (congrArg m.level.incl hS'sp)).trans
                (ρ.map (m.continuous_incl.comp hS'c)))⟩) ∧
          ∀ z, (F z).1 ∈ η.leftHandSet (m.high i) ∧ m.value ≤ f (F z).1) ∧
        m.IsSphereCycle i a ∧
        OAI.Topology.SingularHomology.Chains.boundary ℤ (q + 2) d =
          OAI.Topology.SingularHomology.Chains.push ℤ (sphereIncl (q + 3)) (q + 2) a ∧
        ∃ h : (Submodule.Quotient.mk (OAI.Topology.SingularHomology.Chains.push ℤ F (q + 3) d) :
            (OAI.Topology.SingularHomology.Relative.complex ℤ
              (coverProj c x ⁻¹' {y | f y ≤ m.value})).M (q + 3)) ∈
              (OAI.Topology.SingularHomology.Relative.complex ℤ
                (coverProj c x ⁻¹' {y | f y ≤ m.value})).cycles (q + 3),
          ei + ej = (OAI.Topology.SingularHomology.Relative.complex ℤ
            (coverProj c x ⁻¹' {y | f y ≤ m.value})).cycleClass _ h)
    (u : Fin α → MonoidAlgebra ℤ (FundamentalGroup c.total x))
    (z : OAI.Topology.SingularHomology.Relative.Homology ℤ (coverProj c x ⁻¹' range c.lower)
      (q + 3)) :
    m'.Represents u z ↔ m.Represents (Matrix.vecMul u (1 + Matrix.single i j 1)) z := by
  have := stronglyLocallyContractibleSpace_total c
  have : PathConnectedSpace c.total := RelativeCobordism.pathConnectedSpace_total
  have hshift : ∀ w, m.levelShift m' hv.ge (q + 3) w =
      (show OAI.Topology.SingularHomology.Relative.Homology ℤ
        (coverProj c x ⁻¹' {y | f y ≤ m'.value}) (q + 3) from hv ▸ w) := by
    intro w
    obtain ⟨d', v', p1, p2, l', lo, li, rl, hi', hii, rh, a1, a2, md, sp', se, rs, si, bl, be, rb,
      bi, tr, ar, ori, nr⟩ := m'
    dsimp only at hv ⊢
    subst hv
    exact WallSurgery.Odd.relativeMap_id _ _ _ w
  have hmap : ∀ (a : Fin α) (S : HandleSphere (q + 3) → m.level.manifold) (hS : Continuous S)
      (F : C(Disc (q + 3), PathCover x))
      (b : Path x (m.level.incl (S m.spherePoint))),
      (∀ (y : HandleSphere (q + 3)) (ρ : Path m.spherePoint y),
          F (sphereIncl _ y) = ⟨m.level.incl (S y),
            .mk (b.trans (ρ.map (m.continuous_incl.comp hS)))⟩) →
      (∀ z, (F z).1 ∈ η.leftHandSet (m.high a) ∧ m.value ≤ f (F z).1) →
      (∀ θ, m'.level.incl (m'.sphere a θ) = m.level.incl (S θ)) →
      (∀ t, m'.arc a t = b t) → m'.IsCoreMap a F := by
    intro a S hS F b h1 h2 h3 h4
    refine ⟨fun y ρ => ?_, fun z => ?_⟩
    · refine (h1 y (ρ.cast hspt.symm rfl)).trans (pathCover_mk_congr_base (m.level.incl ∘ S)
        (fun θ => m'.level.incl (m'.sphere a θ)) (m.continuous_incl.comp hS)
        (m'.continuous_incl_sphere a) (funext fun θ => (h3 θ).symm) hspt.symm b (m'.arc a)
        (fun t => (h4 t).symm) (ρ.cast hspt.symm rfl) ρ fun _ => rfl)
    · rw [hhigh, hv]
      exact h2 z
  have hclass : ∀ (a : Fin α) (F : C(Disc (q + 3), PathCover x))
      (a0 : OAI.Topology.SingularHomology.Chains ℤ (HandleSphere (q + 3)) (q + 2))
      (d0 : OAI.Topology.SingularHomology.Chains ℤ (Disc (q + 3)) (q + 3)),
      m'.IsCoreMap a F → m.IsSphereCycle a a0 →
      OAI.Topology.SingularHomology.Chains.boundary ℤ (q + 2) d0 =
        OAI.Topology.SingularHomology.Chains.push ℤ (sphereIncl (q + 3)) (q + 2) a0 →
      ∀ h0 : (Submodule.Quotient.mk (OAI.Topology.SingularHomology.Chains.push ℤ F (q + 3) d0) :
          (OAI.Topology.SingularHomology.Relative.complex ℤ
            (coverProj c x ⁻¹' {y | f y ≤ m.value})).M (q + 3)) ∈
            (OAI.Topology.SingularHomology.Relative.complex ℤ
              (coverProj c x ⁻¹' {y | f y ≤ m.value})).cycles (q + 3),
      m'.IsCoreClass a (m.levelShift m' hv.ge (q + 3)
        ((OAI.Topology.SingularHomology.Relative.complex ℤ
          (coverProj c x ⁻¹' {y | f y ≤ m.value})).cycleClass _ h0)) := by
    intro a F a0 d0 hF ha hd h0
    have ha' : m'.IsSphereCycle a a0 := by
      unfold Marking.IsSphereCycle at ha ⊢
      rw [horient]
      exact ha
    rw [hshift]
    have key : ∀ (v : ℝ) (e : v = m.value), ∃ h1 : (Submodule.Quotient.mk
          (OAI.Topology.SingularHomology.Chains.push ℤ F (q + 3) d0) :
          (OAI.Topology.SingularHomology.Relative.complex ℤ
            (coverProj c x ⁻¹' {y | f y ≤ v})).M (q + 3)) ∈
            (OAI.Topology.SingularHomology.Relative.complex ℤ
              (coverProj c x ⁻¹' {y | f y ≤ v})).cycles (q + 3),
        (show OAI.Topology.SingularHomology.Relative.Homology ℤ
          (coverProj c x ⁻¹' {y | f y ≤ v}) (q + 3) from
            e.symm ▸ (OAI.Topology.SingularHomology.Relative.complex ℤ
              (coverProj c x ⁻¹' {y | f y ≤ m.value})).cycleClass _ h0) =
          (OAI.Topology.SingularHomology.Relative.complex ℤ
            (coverProj c x ⁻¹' {y | f y ≤ v})).cycleClass _ h1 := by
      intro v e
      subst e
      exact ⟨h0, rfl⟩
    obtain ⟨h1, e1⟩ := key m'.value hv
    exact ⟨F, a0, d0, hF, ha', hd, h1, e1⟩
  refine Marking.represents_iff_of_slide m m' hij hv hbelow (fun a z hz h => ?_)
    (fun a ha e he => ?_) (fun ei ej hei hej => ?_) u z
  · rw [hv]
    exact hbelow' a z hz (hhigh ▸ h)
  · obtain ⟨F, a0, d0, hF, ha0, hd0, h0, rfl⟩ := he
    refine hclass a F a0 d0 ?_ ha0 hd0 h0
    refine hmap a (m.sphere a) (m.isSmoothEmbedding_sphere a).isEmbedding.continuous F (m.arc a)
      hF.1 (fun z => hleft a ha ▸ hF.2 z) (fun θ => ?_) (harc a)
    rw [hsph, update_of_ne ha]
  · obtain ⟨F, a0, d0, ⟨hb, hz0⟩, ha0, hd0, h0, he0⟩ := hcore ei ej hei hej
    rw [he0]
    refine hclass i F a0 d0 ?_ ha0 hd0 h0
    refine hmap i S' hS'c F _ hb hz0 (fun θ => ?_) (harc i)
    rw [hsph, update_self]

end Novikov.SmoothCobordism.HandleSlide
