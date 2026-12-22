module

public import Novikov.SmoothCobordism.Fundamental.CoreClass
public import Novikov.SmoothCobordism.Fundamental.SlideCombination

@[expose] public section

noncomputable section

open Set Function Matrix OAI.Topology.SingularHomology

namespace Novikov.SmoothCobordism.Slide

universe u

open Novikov.Fibering Inverse HandleHomology

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {g : c.MorseFunction}
  {η₀ η : g.GradientLikeField} {q s α β : ℕ} {x : c.total}

def Marking.levelShift (m₀ : Marking η₀ q s α β x) (m' : Marking η q s α β x)
    (h : m₀.value ≤ m'.value) (n : ℕ) :
    Relative.Homology ℤ (coverProj c x ⁻¹' {y | g y ≤ m₀.value}) n →ₗ[ℤ]
      Relative.Homology ℤ (coverProj c x ⁻¹' {y | g y ≤ m'.value}) n :=
  (Relative.inducedMap ℤ (coverProj c x ⁻¹' {y | g y ≤ m₀.value})
    (coverProj c x ⁻¹' {y | g y ≤ m'.value}) (ContinuousMap.id (PathCover x))
    fun _ hy => le_trans (α := ℝ) hy h).homologyMap n

theorem Marking.represents_iff_of_slide [ConnectedSpace c.total] (m₀ : Marking η₀ q s α β x)
    (m' : Marking η q s α β x) {i j : Fin α} (hij : i ≠ j) (hv : m'.value = m₀.value)
    (h₀ : ∀ a, ∀ z ∈ g.criticalPoints, Rearrange.Link η₀ z (m₀.high a) → g z < m₀.value)
    (h' : ∀ a, ∀ z ∈ g.criticalPoints, Rearrange.Link η z (m'.high a) → g z < m'.value)
    (hfix : ∀ a, a ≠ i → ∀ e, m₀.IsCoreClass a e →
      m'.IsCoreClass a (m₀.levelShift m' hv.ge (q + 3) e))
    (hsum : ∀ ei ej, m₀.IsCoreClass i ei → m₀.IsCoreClass j ej →
      m'.IsCoreClass i (m₀.levelShift m' hv.ge (q + 3) (ei + ej)))
    (u : Fin α → MonoidAlgebra ℤ (FundamentalGroup c.total x))
    (z : Relative.Homology ℤ (coverProj c x ⁻¹' range c.lower) (q + 3)) :
    m'.Represents u z ↔ m₀.Represents (u ᵥ* (1 + Matrix.single i j 1)) z := by
  set ι := m₀.levelShift m' hv.ge (q + 3) with hι
  have hinj : Injective ι := by
    have hge : MapsTo (ContinuousMap.id (PathCover x)) (coverProj c x ⁻¹' {y | g y ≤ m'.value})
        (coverProj c x ⁻¹' {y | g y ≤ m₀.value}) := fun _ h => le_trans (α := ℝ) h hv.le
    have hle : MapsTo (ContinuousMap.id (PathCover x)) (coverProj c x ⁻¹' {y | g y ≤ m₀.value})
        (coverProj c x ⁻¹' {y | g y ≤ m'.value}) := fun _ h => le_trans (α := ℝ) h hv.ge
    refine LeftInverse.injective (g := (Relative.inducedMap ℤ
      (coverProj c x ⁻¹' {y | g y ≤ m'.value}) (coverProj c x ⁻¹' {y | g y ≤ m₀.value})
      (ContinuousMap.id (PathCover x)) hge).homologyMap (q + 3)) fun w => ?_
    have hself : MapsTo (ContinuousMap.id (PathCover x))
        (coverProj c x ⁻¹' {y | g y ≤ m₀.value}) (coverProj c x ⁻¹' {y | g y ≤ m₀.value}) :=
      fun _ h => h
    have h₁ := relative_apply_comp (U := coverProj c x ⁻¹' {y | g y ≤ m₀.value})
      (V := coverProj c x ⁻¹' {y | g y ≤ m'.value}) (W := coverProj c x ⁻¹' {y | g y ≤ m₀.value})
      (ContinuousMap.id (PathCover x)) (ContinuousMap.id (PathCover x))
      (ContinuousMap.id (PathCover x)) rfl hle hge hself (q + 3) w
    exact h₁.trans (LinearMap.congr_fun (relative_self hself (q + 3)) w)
  choose e₀ he₀ using fun a => m₀.exists_isCoreClass a
  set e₁ := update e₀ i (e₀ i + e₀ j) with he₁
  have he' : ∀ a, m'.IsCoreClass a (ι (e₁ a)) := by
    intro a
    by_cases ha : a = i
    · subst ha
      rw [he₁, update_self]
      exact hsum _ _ (he₀ a) (he₀ j)
    · rw [he₁, update_of_ne ha]
      exact hfix a ha _ (he₀ a)
  have hrep' : m'.Represents u z ↔
      m'.toLevel (q + 3) z = coverCombination _ (q + 3) u fun a => ι (e₁ a) := by
    refine ⟨fun ⟨e, he, hz⟩ => ?_, fun hz => ⟨_, he', hz⟩⟩
    have h : e = fun a => ι (e₁ a) :=
      funext fun a => m'.isCoreClass_unique a (h' a) (he a) (he' a)
    rw [← h]
    exact hz
  have hrep₀ : ∀ w, m₀.Represents w z ↔
      m₀.toLevel (q + 3) z = coverCombination _ (q + 3) w e₀ := by
    intro w
    refine ⟨fun ⟨e, he, hz⟩ => ?_, fun hz => ⟨e₀, he₀, hz⟩⟩
    have h : e = e₀ := funext fun a => m₀.isCoreClass_unique a (h₀ a) (he a) (he₀ a)
    rw [← h]
    exact hz
  have hlevel : m'.toLevel (q + 3) z = ι (m₀.toLevel (q + 3) z) := by
    have hle : MapsTo (ContinuousMap.id (PathCover x)) (coverProj c x ⁻¹' {y | g y ≤ m₀.value})
        (coverProj c x ⁻¹' {y | g y ≤ m'.value}) := fun _ h => le_trans (α := ℝ) h hv.ge
    exact (relative_apply_comp (ContinuousMap.id (PathCover x)) (ContinuousMap.id (PathCover x))
      (ContinuousMap.id (PathCover x)) rfl m₀.mapsTo_lower_level hle m'.mapsTo_lower_level
      (q + 3) z).symm
  have hle : MapsTo (ContinuousMap.id (PathCover x)) (coverProj c x ⁻¹' {y | g y ≤ m₀.value})
      (coverProj c x ⁻¹' {y | g y ≤ m'.value}) := fun _ h => le_trans (α := ℝ) h hv.ge
  have hmap : coverCombination _ (q + 3) u (fun a => ι (e₁ a)) =
      ι (coverCombination _ (q + 3) u e₁) := coverCombination_map (q + 3) hle u e₁
  rw [hrep', hrep₀, hlevel, hmap, he₁, coverCombination_update_add]
  exact hinj.eq_iff

end Novikov.SmoothCobordism.Slide
