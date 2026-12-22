module

public import Novikov.SmoothCobordism.Slide.InverseAbove
public import Novikov.SmoothCobordism.Slide.InverseVanish
public import Novikov.SmoothCobordism.Slide.InverseHighBasis
public import Novikov.SmoothCobordism.Slide.InverseHighStep

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Matrix
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide.Inverse

open Whitney HandleHomology RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Novikov.Fibering

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}

theorem high_side {q s α β : ℕ} {x : c.total} {f : c.MorseFunction}
    {ξ : f.GradientLikeField} (m : Marking ξ q s α β x) {g : c.MorseFunction}
    (η : g.GradientLikeField) (hgc : g.criticalPoints = f.criticalPoints)
    (hηξ : η.toFun = ξ.toFun)
    (hhigh : ∀ i, m.high i ∈ η.criticalOfIndex (q + 3))
    (hlow : ∀ j, m.low j ∈ η.criticalOfIndex (q + 2))
    (hcritv : ∀ y ∈ g.criticalPoints, (y ∈ range m.low ∧ g y = 1 / 4) ∨
      (y ∈ range m.high ∧ g y = 3 / 4) ∨
      ∃ l, q + 4 ≤ l ∧ l ≤ k + 2 ∧ y ∈ η.criticalOfIndex l ∧ g y = 1 - 1 / ((l : ℝ) + 8))
    {E π : Type u} [TopologicalSpace E] [Group π] [MulAction π E] [ContinuousConstSMul π E]
    (p : C(E, c.total)) (hp : IsQuotientCoveringMap p π) (hπ : ∀ (a : π) y, p (a • y) = p y)
    (Φ : C(ℝ × E, E)) (hΦp : ∀ t e, p (Φ (t, e)) = flow η t (p e)) (hΦ0 : ∀ e, Φ (0, e) = e)
    (L : LevelCharts η (3 / 4) (ULift.{u} (Fin α))) (hL : ∀ i, L.point i = m.high i.down)
    (hind : ∀ i, (L.chart i).index = q + 3) (hε : L.ε < 1 / 32) (A : Set c.total)
    (hAU : A ⊆ {y | g y < 3 / 4 - L.ε}) (hUY : {y : c.total | g y < 3 / 4 - L.ε} ⊆ g ⁻¹' Iic 1)
    (T₁ : ℝ) (Sl : Fin α → C(HandleSphere (q + 3), E))
    (hSl : ∀ i a, p (Sl i a) = m.level.incl (m.sphere i a))
    (hT₁ : ∀ i a, g (flow η (-T₁) (m.level.incl (m.sphere i a))) < 1 / 2)
    (z : Fin α → Relative.Homology ℤ (∅ : Set (HandleSphere (q + 3))) (q + 2))
    (hz : ∀ i w, ∃ n : ℤ, w = n • z i)
    (hzu : ∀ i, IsUnit (chartCoordinates q m.spherePoint (z i)))
    (F : Fin α → C(HandleSphere (q + 3), p ⁻¹' {y | g y < 3 / 4 - L.ε}))
    (hF : ∀ i a, (F i a).1 = Φ (-T₁, Sl i a))
    (hFA : ∀ i, MapsTo (F i) (∅ : Set (HandleSphere (q + 3)))
      (sublevelPair p A {y | g y < 3 / 4 - L.ε})) :
    Surjective ((tripleIn p (A := A) hUY).homologyMap (q + 2)) ∧
    LinearMap.range (Finsupp.linearCombination ℤ fun y : π × Fin α =>
        translateHom p hπ A {y | g y < 3 / 4 - L.ε} (q + 2) y.1
          ((Relative.inducedMap ℤ _ _ (F y.2) (hFA y.2)).homologyMap (q + 2) (z y.2))) =
      LinearMap.ker ((tripleIn p (A := A) hUY).homologyMap (q + 2)) ∧
    ((∀ n, Subsingleton (Relative.Homology ℤ (sublevelPair p A (g ⁻¹' Iic 1)) n) ∨ n ≠ q + 3) →
      f.criticalPoints ⊆ range m.low ∪ range m.high →
      Injective (Finsupp.linearCombination ℤ fun y : π × Fin α =>
        translateHom p hπ A {y | g y < 3 / 4 - L.ε} (q + 2) y.1
          ((Relative.inducedMap ℤ _ _ (F y.2) (hFA y.2)).homologyMap (q + 2) (z y.2)))) := by
  have hpos := L.pos
  have hcov := hp.isCoveringMap
  have hYall : ∀ y, y ∈ g ⁻¹' Iic (1 : ℝ) := fun y => (g.mem_Icc y).2
  have hUS : {y : c.total | g y < 3 / 4 - L.ε} ⊆ {y : c.total | L.lowered y < 3 / 4 - L.ε} :=
    fun y hy => (L.lowered_le y).trans_lt hy
  have hSY : {y : c.total | L.lowered y < 3 / 4 - L.ε} ⊆ g ⁻¹' Iic 1 := fun y _ => hYall y
  have h1112 : ∀ y ∈ g.criticalPoints, g y = 1 / 4 ∨ g y = 3 / 4 ∨ 11 / 12 ≤ g y := by
    intro y hy
    rcases hcritv y hy with ⟨-, h⟩ | ⟨-, h⟩ | ⟨l, hl, -, -, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (h ▸ eleven_div_twelve_le hl))
  have hpt : ∀ y ∈ g.criticalPoints, g y = 3 / 4 → ∃ i, L.point i = y := by
    intro y hy hv
    rcases hcritv y hy with ⟨-, h⟩ | ⟨⟨i, rfl⟩, -⟩ | ⟨l, hl, -, -, h⟩
    · rw [hv] at h
      norm_num at h
    · exact ⟨⟨i⟩, hL _⟩
    · have := eleven_div_twelve_le hl
      rw [← h, hv] at this
      norm_num at this
  have habove : ∀ n < q + 4, Subsingleton (Relative.Homology ℤ
      (sublevelPair p {y | L.lowered y < 3 / 4 - L.ε} (g ⁻¹' Iic 1)) n) := by
    intro n hn
    refine high_level_facts (π := π) η p hcov L hε h1112 hpt _ ?_
    refine subsingleton_above η p hp q (fun w hw => ?_) _ hn
    rcases hcritv w hw with ⟨-, h⟩ | ⟨-, h⟩ | h
    · exact Or.inl (by rw [h]; norm_num)
    · exact Or.inl (by rw [h]; norm_num)
    · exact Or.inr h
  obtain ⟨χ, βc, hχ, hβ, hUS0, hdata⟩ := exists_high_basis η p hp hπ L hind hε z hz
  have hsd : ∀ i, ∃ (a : π) (n : ℤˣ), boundaryMap p hAU hUY hSY q (βc i) =
      (n : ℤ) • translateHom p hπ A {y | g y < 3 / 4 - L.ε} (q + 2) a
        ((Relative.inducedMap ℤ _ _ (F i) (hFA i)).homologyMap (q + 2) (z i)) := by
    intro i
    obtain ⟨bd, core, zc, y, sph, r, v, hr0, hr2, hbd, hcb, hyz, ⟨hcore, hy, hv⟩, hzc, hzcl⟩ :=
      hdata i
    obtain ⟨hMi, hχ0, hχopen, hχinj⟩ := hχ i
    exact boundaryMap_core m η hgc hηξ hcritv p hp hπ Φ hΦp hΦ0 i hε hMi (hχ0.trans (hL _))
      hχopen hχinj hAU hUY hSY (βc i) hr0 hr2 v bd hbd core sph hcb zc y hyz hcore hy (hv hSY)
      (z i) hzc hzcl (hz i) (hzu i) T₁ (Sl i) (hSl i) (hT₁ i) (F i) (hF i) (hFA i)
  choose a n hsd using hsd
  obtain ⟨D, hD⟩ : ∃ D : Relative.Homology ℤ (sublevelPair p {y | g y < 3 / 4 - L.ε}
      {y | L.lowered y < 3 / 4 - L.ε}) (q + 3) →+
      Relative.Homology ℤ (sublevelPair p A {y | g y < 3 / 4 - L.ε}) (q + 2),
      ∀ w, D w = boundaryMap p hAU hUY hSY q w :=
    ⟨AddMonoidHom.mk' (boundaryMap p hAU hUY hSY q) (boundaryMap_add p hAU hUY hSY q),
      fun _ => rfl⟩
  obtain ⟨hrange, hinj⟩ := range_of_basis_boundary
    (translateHom p hπ {y | g y < 3 / 4 - L.ε} {y | L.lowered y < 3 / 4 - L.ε} (q + 3))
    (translateHom p hπ A {y | g y < 3 / 4 - L.ε} (q + 2)) βc hβ D
    (fun b w => by rw [hD, hD]; exact boundaryMap_translate p hπ hAU hUY hSY q b w)
    (fun i => (Relative.inducedMap ℤ _ _ (F i) (hFA i)).homologyMap (q + 2) (z i)) a n
    (fun i => (hD _).trans (hsd i))
  have hUY2 : Subsingleton (Relative.Homology ℤ
      (sublevelPair p {y | g y < 3 / 4 - L.ε} (g ⁻¹' Iic 1)) (q + 2)) :=
    subsingleton_trans p hUS hSY (q + 2) hUS0 (habove _ (by omega))
  refine ⟨surjective_of_subsingleton_right (shortExact_triple p hAU hUY) (q + 2) hUY2, ?_,
    fun hlo hcrit => hinj ?_⟩
  · have hιsur : Surjective ((tripleIn p (A := {y | g y < 3 / 4 - L.ε}) hSY).homologyMap
        (q + 3)) := surjective_tripleIn p hUS hSY (q + 3) (habove _ (by omega))
    have h := range_connectingDeg_comp (shortExact_triple p hAU hUY) (q + 2) (q + 3) rfl
      ((tripleIn p (A := {y | g y < 3 / 4 - L.ε}) hSY).homologyMap (q + 3)) hιsur
    refine SetLike.ext fun t => ?_
    refine (hrange t).trans (Iff.trans ?_ (h t))
    exact exists_congr fun v => by rw [hD]; rfl
  · have hSY0 : ∀ n, Subsingleton (Relative.Homology ℤ (sublevelPair p
        {y | L.lowered y < 3 / 4 - L.ε} (g ⁻¹' Iic 1)) n) := by
      intro n
      refine high_level_facts (π := π) η p hcov L hε h1112 hpt n ?_
      refine vanishing_upper η.speedFlow p hcov (η := 13 / 16) ⟨by norm_num, by norm_num⟩
        (fun w hw => ?_) n
      rcases hcritv w hw with ⟨-, h⟩ | ⟨-, h⟩ | ⟨l, hl, -, ⟨_, hi⟩, -⟩
      · rw [h]
        norm_num
      · rw [h]
        norm_num
      · rcases hcrit (hgc ▸ hw) with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · obtain ⟨_, h'⟩ := hlow j
          have := h'.symm.trans hi
          omega
        · obtain ⟨_, h'⟩ := hhigh j
          have := h'.symm.trans hi
          omega
    have hιbij := bijective_tripleIn p hUS hSY hSY0 (q + 3)
    have hAY3 := (hlo (q + 3)).resolve_right fun h => h rfl
    have h := injective_connectingDeg_comp (shortExact_triple p hAU hUY) (q + 2) (q + 3) rfl
      ((tripleIn p (A := {y | g y < 3 / 4 - L.ε}) hSY).homologyMap (q + 3)) hιbij.1 hAY3
    intro a b hab
    rw [hD, hD] at hab
    exact h hab


end Novikov.SmoothCobordism.Slide.Inverse
