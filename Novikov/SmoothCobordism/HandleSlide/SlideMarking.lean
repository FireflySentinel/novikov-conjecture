module

public import Novikov.SmoothCobordism.HandleSlide.SlideWire
public import Novikov.SmoothCobordism.Rearrange.Values

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff unitInterval

namespace Novikov.SmoothCobordism.HandleSlide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level Slide Slide.Inverse Whitney
  HandleHomology Novikov.Fibering

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}
  {ξ : f.GradientLikeField} {q s α β : ℕ} {x : c.total}

theorem link_value_lt (m : Marking ξ q s α β x) (i : Fin α) (hv : m.value = 1 / 4)
    (hval : ∀ p ∈ f.criticalPoints, p ∈ ξ.criticalOfIndex (q + 2) ∧ f p = 1 / 8 ∨
      p ∈ ξ.criticalOfIndex (q + 3) ∧ p ≠ m.high i ∧ f p = 1 / 2 ∨
      p = m.high i ∧ f p = 3 / 4 ∨
      (∃ l, q + 4 ≤ l ∧ p ∈ ξ.criticalOfIndex l) ∧ 3 / 4 < f p)
    (ζ : f.GradientLikeField) (hζ : ∀ l, ζ.criticalOfIndex l = ξ.criticalOfIndex l)
    (ho : ζ.IsOrdered) (a : Fin α) (p : c.total) (hp : p ∈ f.criticalPoints)
    (h : Rearrange.Link ζ p (m.high a)) : f p < m.value := by
  have hhighm : ∀ a, m.high a ∈ ξ.criticalOfIndex (q + 3) := fun a =>
    m.range_high ▸ mem_range_self a
  have hl : ∀ l, p ∈ ξ.criticalOfIndex l → l < q + 3 := fun l hl =>
    ho l (q + 3) p (m.high a) ((hζ l).symm ▸ hl) ((hζ _).symm ▸ hhighm a) h.2.2.1
      (nonempty_of_link ζ h)
  rcases hval p hp with ⟨-, e'⟩ | ⟨h1, -, -⟩ | ⟨h1, -⟩ | ⟨⟨l, hl4, h1⟩, -⟩
  · rw [e', hv]
    norm_num
  · exact absurd (hl _ h1) (lt_irrefl _)
  · exact absurd (hl _ (h1 ▸ hhighm i)) (lt_irrefl _)
  · exact absurd (hl _ h1) (by omega)

theorem exists_slid_marking (m : Marking ξ q s α β x) {i j : Fin α} (hij : i ≠ j)
    (η : f.GradientLikeField) (hηidx : ∀ l, η.criticalOfIndex l = ξ.criticalOfIndex l)
    (hbelow : ∀ a, ∀ z ∈ f.criticalPoints, Rearrange.Link ξ z (m.high a) → f z < m.value)
    (hbelow' : ∀ a, ∀ z ∈ f.criticalPoints, Rearrange.Link η z (m.high a) → f z < m.value)
    (S' : HandleSphere (q + 3) → m.level.manifold) (hS'c : Continuous S')
    (hS'emb : Manifold.IsSmoothEmbedding (𝓡 (q + 2)) (manifoldModel (k + 1)) ∞ S')
    (hrangeS' : range S' = m.level.incl ⁻¹' η.leftHandSet (m.high i))
    (hS'int : ∀ θ, (manifoldModel (k + 1)).IsInteriorPoint (S' θ))
    (hS'tr : ∀ b, IsTransverse (EuclideanSpace ℝ (Fin (q + 2)))
      (EuclideanSpace ℝ (Fin (s + 3))) (manifoldModel (k + 1)) S' (m.belt b))
    (hsp : S' m.spherePoint = m.sphere i m.spherePoint)
    (hleft : ∀ a, a ≠ i → ξ.leftHandSet (m.high a) = η.leftHandSet (m.high a))
    (hbeltR : ∀ b, m.level.incl ⁻¹' ξ.rightHandSet (m.low b) =
      m.level.incl ⁻¹' η.rightHandSet (m.low b))
    (hentry : ∀ b, m.entryWith S' hS'c (m.orient i)
      ((m.arc i).cast rfl (congrArg m.level.incl hsp)) b = m.entry i b + m.entry j b)
    (hcore : ∀ [ConnectedSpace c.total], ∀ ei ej, m.IsCoreClass i ei → m.IsCoreClass j ej →
      ∃ (F : C(Disc (q + 3), PathCover x))
        (a : OAI.Topology.SingularHomology.Chains ℤ (HandleSphere (q + 3)) (q + 2))
        (d : OAI.Topology.SingularHomology.Chains ℤ (Disc (q + 3)) (q + 3)),
        ((∀ (y : HandleSphere (q + 3)) (ρ : Path m.spherePoint y),
            F (sphereIncl _ y) = ⟨m.level.incl (S' y),
              .mk (((m.arc i).cast rfl (congrArg m.level.incl hsp)).trans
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
            (coverProj c x ⁻¹' {y | f y ≤ m.value})).cycleClass _ h) :
    ∃ m' : Marking η q s α β x, m'.value = m.value ∧ m'.low = m.low ∧ m'.high = m.high ∧
      (∀ a b, m'.entry a b = if a = i then m.entry i b + m.entry j b else m.entry a b) ∧
      ∀ [ConnectedSpace c.total] (u : Fin α → MonoidAlgebra ℤ (FundamentalGroup c.total x))
        (z : OAI.Topology.SingularHomology.Relative.Homology ℤ (coverProj c x ⁻¹' range c.lower)
          (q + 3)),
        m'.Represents u z ↔ m.Represents (Matrix.vecMul u (1 + Matrix.single i j 1)) z := by
  classical
  let sp := m.spherePoint
  have hspi : ∀ a, Function.update m.sphere i S' a sp = m.sphere a sp := by
    intro a
    rcases eq_or_ne a i with rfl | ha
    · rw [update_self]
      exact hsp
    · rw [update_of_ne ha]
  have hsemb : ∀ a, Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2)))
      (manifoldModel (k + 1)) ∞ (Function.update m.sphere i S' a) := by
    intro a
    rcases eq_or_ne a i with rfl | ha
    · rw [update_self]
      exact hS'emb
    · rw [update_of_ne ha]
      exact m.isSmoothEmbedding_sphere a
  let m' : Marking η q s α β x :=
    { dim_eq := m.dim_eq
      value := m.value
      value_pos := m.value_pos
      value_lt_one := m.value_lt_one
      level := m.level
      low := m.low
      low_injective := m.low_injective
      range_low := m.range_low.trans (hηidx _).symm
      high := m.high
      high_injective := m.high_injective
      range_high := m.range_high.trans (hηidx _).symm
      apply_low_lt := m.apply_low_lt
      lt_apply_high := m.lt_apply_high
      model := m.model
      sphere := Function.update m.sphere i S'
      isSmoothEmbedding_sphere := hsemb
      range_sphere := fun a => by
        rcases eq_or_ne a i with rfl | ha
        · rw [update_self]
          exact hrangeS'
        · rw [update_of_ne ha, m.range_sphere, hleft a ha]
      sphere_interior := fun a => by
        rcases eq_or_ne a i with rfl | ha
        · rw [update_self]
          rintro _ ⟨θ, rfl⟩
          exact hS'int θ
        · rw [update_of_ne ha]
          exact m.sphere_interior a
      belt := m.belt
      isSmoothEmbedding_belt := m.isSmoothEmbedding_belt
      range_belt := fun b => by
        rw [m.range_belt, hbeltR b]
      belt_interior := m.belt_interior
      isTransverse := fun a b => by
        rcases eq_or_ne a i with rfl | ha
        · rw [update_self]
          exact hS'tr b
        · rw [update_of_ne ha]
          exact m.isTransverse a b
      orient := m.orient
      normal := m.normal
      spherePoint := sp
      beltPoint := m.beltPoint
      arc := fun a => (m.arc a).cast rfl (congrArg m.level.incl (hspi a))
      arc' := m.arc' }
  have hentry_congr : ∀ (S₁ S₂ : HandleSphere (q + 3) → m.level.manifold) (h₁ : Continuous S₁)
      (h₂ : Continuous S₂) (o : ManifoldOrientation (EuclideanSpace ℝ (Fin (q + 2)))
        (HandleSphere (q + 3))) (δ₁ : Path x (m.level.incl (S₁ m.spherePoint)))
      (δ₂ : Path x (m.level.incl (S₂ m.spherePoint))) (b : Fin β), S₁ = S₂ → (∀ t, δ₁ t = δ₂ t) →
      m.entryWith S₁ h₁ o δ₁ b = m.entryWith S₂ h₂ o δ₂ b := by
    intro S₁ S₂ h₁ h₂ o δ₁ δ₂ b e' hδ
    subst e'
    have : δ₁ = δ₂ := Path.ext (funext hδ)
    subst this
    rfl
  refine ⟨m', rfl, rfl, rfl, fun a b => ?_, fun u z => ?_⟩
  swap
  · exact represents_slide_of_coreMap m m' hij S' hS'c hsp rfl rfl rfl rfl (fun _ _ => rfl)
      (fun _ _ => rfl) hbelow hbelow' hleft hcore u z
  change m.entryWith (Function.update m.sphere i S' a) (hsemb a).isEmbedding.continuous
    (m.orient a) ((m.arc a).cast rfl (congrArg m.level.incl (hspi a))) b = _
  split_ifs with ha
  swap
  · exact hentry_congr _ _ _ (m.isSmoothEmbedding_sphere a).isEmbedding.continuous _ _ _ b
      (update_of_ne ha _ _) fun _ => rfl
  subst a
  refine Eq.trans (hentry_congr (Function.update m.sphere i S' i) S' _ hS'c _ _
    ((m.arc i).cast rfl (congrArg m.level.incl hsp)) b (update_self _ _ _) (fun _ => rfl)) ?_
  exact hentry b

end Novikov.SmoothCobordism.HandleSlide
