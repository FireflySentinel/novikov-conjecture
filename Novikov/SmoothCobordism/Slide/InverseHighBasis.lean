module

public import Novikov.SmoothCobordism.Slide.InverseAbove
public import Novikov.SmoothCobordism.Slide.InverseHighCore
public import Novikov.SmoothCobordism.Slide.InverseHighHomotopy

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

theorem bijective_linearCombination_ulift {π H : Type*} {γ : Type*} [AddCommGroup H]
    (F : π → ULift.{u} γ → H)
    (h : Bijective (Finsupp.linearCombination ℤ fun y : π × ULift.{u} γ => F y.1 y.2)) :
    Bijective (Finsupp.linearCombination ℤ fun y : π × γ => F y.1 ⟨y.2⟩) := by
  let e : π × γ ≃ π × ULift.{u} γ := Equiv.prodCongr (Equiv.refl π) Equiv.ulift.symm
  have he : ⇑(Finsupp.linearCombination ℤ fun y : π × γ => F y.1 ⟨y.2⟩) =
      ⇑(Finsupp.linearCombination ℤ fun y : π × ULift.{u} γ => F y.1 y.2) ∘
        ⇑(Finsupp.domLCongr (R := ℤ) (M := ℤ) e) := by
    funext v
    change _ = Finsupp.linearCombination ℤ (fun y : π × ULift.{u} γ => F y.1 y.2)
      (Finsupp.equivMapDomain e v)
    rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.linearCombination_mapDomain]
    rfl
  rw [he]
  exact h.comp (Finsupp.domLCongr e).bijective

theorem exists_high_basis {q α : ℕ} {g : c.MorseFunction} (η : g.GradientLikeField)
    {E π : Type u} [TopologicalSpace E] [Group π] [MulAction π E] [ContinuousConstSMul π E]
    (p : C(E, c.total)) (hp : IsQuotientCoveringMap p π) (hπ : ∀ (a : π) y, p (a • y) = p y)
    (L : LevelCharts η (3 / 4) (ULift.{u} (Fin α))) (hind : ∀ i, (L.chart i).index = q + 3)
    (hε : L.ε < 1 / 32) (z : Fin α → Relative.Homology ℤ (∅ : Set (HandleSphere (q + 3))) (q + 2))
    (hz : ∀ i w, ∃ n : ℤ, w = n • z i) :
    ∃ (χ : Fin α → Model k (q + 3) → c.total) (β : Fin α → Relative.Homology ℤ (sublevelPair p
        {y | g y < 3 / 4 - L.ε} {y | L.lowered y < 3 / 4 - L.ε}) (q + 3)),
      (∀ i, IsModel η (χ i) (3 / 4) L.ε ∧ χ i 0 = L.point ⟨i⟩ ∧
        (∀ N ⊆ modelBall k (q + 3) L.ε, IsOpen N → IsOpen (χ i '' N)) ∧
        InjOn (χ i) (modelBall k (q + 3) L.ε)) ∧
      Bijective (Finsupp.linearCombination ℤ fun w : π × Fin α =>
        translateHom p hπ {y | g y < 3 / 4 - L.ε} {y | L.lowered y < 3 / 4 - L.ε} (q + 3) w.1
          (β w.2)) ∧
      Subsingleton (Relative.Homology ℤ (sublevelPair p {y | g y < 3 / 4 - L.ε}
        {y | L.lowered y < 3 / 4 - L.ε}) (q + 2)) ∧
      ∀ i, ∃ (bd : C(HandleSphere (q + 3), p ⁻¹' {y | g y < 3 / 4 - L.ε}))
        (core : C(HandleHomology.ball (q + 3) L.ε, p ⁻¹' (g ⁻¹' Iic 1)))
        (zc : Chains ℤ (HandleSphere (q + 3)) (q + 2))
        (y : Chains ℤ (HandleHomology.ball (q + 3) L.ε) (q + 3))
        (sph : C(HandleSphere (q + 3), HandleHomology.ball (q + 3) L.ε))
        (r : ℝ) (v : ℤˣ),
        0 < r ∧ r ^ 2 = 3 * L.ε / 2 ∧
        (∀ θ, p (bd θ).1 = χ i (r • (θ : EuclideanSpace ℝ (Fin (q + 3))), 0)) ∧
        (∀ θ, (core (sph θ)).1 = (bd θ).1) ∧
        boundary ℤ (q + 2) y = push ℤ sph (q + 2) zc ∧
        (∃ hcore : MapsTo core (annulus (q + 3) L.ε)
            (sublevelPair p {y | g y < 3 / 4 - L.ε} (g ⁻¹' Iic 1)),
          ∃ hy : (supportedComplex ℤ (annulus (q + 3) L.ε)).projection.f (q + 3) y ∈
              (Relative.complex ℤ (annulus (q + 3) L.ε)).cycles (q + 3),
          ∀ hUS : {y : c.total | L.lowered y < 3 / 4 - L.ε} ⊆ g ⁻¹' Iic 1,
            (tripleIn p (A := {y | g y < 3 / 4 - L.ε}) hUS).homologyMap (q + 3) (β i) =
              (v : ℤ) • (Relative.inducedMap ℤ (annulus (q + 3) L.ε)
                (sublevelPair p {y | g y < 3 / 4 - L.ε} (g ⁻¹' Iic 1)) core hcore).homologyMap
                  (q + 3) ((Relative.complex ℤ (annulus (q + 3) L.ε)).cycleClass _ hy)) ∧
        ∃ hzc : (supportedComplex ℤ (∅ : Set (HandleSphere (q + 3)))).projection.f (q + 2) zc ∈
            (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycles (q + 2),
          (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycleClass _ hzc = z i := by
  have hpos := L.pos
  have hYall : ∀ y, y ∈ g ⁻¹' Iic (1 : ℝ) := fun y => (g.mem_Icc y).2
  obtain ⟨e₂, t₂, j₂, hj₂, hopen₂, hval₂, hchart₂, -, ht₂, hjt₂, hbij₂⟩ :=
    exists_level_sheets L hind p hp
  have hmodel : ∀ i : Fin α, ∃ χ : Model k (q + 3) → c.total, IsModel η χ (3 / 4) L.ε ∧
      χ 0 = L.point ⟨i⟩ ∧ (∀ w : modelBall k (q + 3) L.ε, χ w.1 = e₂ ⟨i⟩ w) := by
    intro i
    obtain ⟨χ, hag, hχ0, hsm, -, hfield⟩ := exists_vector_chart η (L.chart ⟨i⟩) (hind ⟨i⟩)
      (modelBall k (q + 3) L.ε) (isOpen_modelBall _ _ _) (e₂ ⟨i⟩) (hchart₂ ⟨i⟩)
    refine ⟨χ, ⟨hpos, by linarith, by linarith, hsm, hfield, fun w hw => ?_⟩, hχ0, hag⟩
    rw [hag ⟨w, hw⟩]
    exact hval₂ ⟨i⟩ ⟨w, hw⟩
  choose χ hM hχ0 hag using hmodel
  have hχopen : ∀ i, ∀ N ⊆ modelBall k (q + 3) L.ε, IsOpen N → IsOpen (χ i '' N) := by
    intro i N hN hNo
    have h : χ i '' N = e₂ ⟨i⟩ '' (Subtype.val ⁻¹' N) := by
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨⟨w, hN hw⟩, hw, (hag i ⟨w, hN hw⟩).symm⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w.1, hw, hag i w⟩
    rw [h]
    exact (hopen₂ ⟨i⟩).isOpenMap _ (hNo.preimage continuous_subtype_val)
  have hχinj : ∀ i, InjOn (χ i) (modelBall k (q + 3) L.ε) := by
    intro i a ha b hb h
    have h' : e₂ ⟨i⟩ ⟨a, ha⟩ = e₂ ⟨i⟩ ⟨b, hb⟩ := by
      rw [← hag, ← hag]
      exact h
    exact congrArg Subtype.val ((hopen₂ ⟨i⟩).injective h')
  obtain ⟨E₀⟩ := nonempty_modelHomologyEquiv k (q + 3) hpos (by omega)
  have horb := bijective_orbitSum_sheets p hπ (A := {y | g y < 3 / 4 - L.ε})
    (Y := {y | L.lowered y < 3 / 4 - L.ε}) j₂ hj₂
    (fun a i w => by rw [hjt₂, hjt₂, one_smul]) (hbij₂ (q + 3)) E₀
  have hβ := bijective_linearCombination_ulift
    (fun a i => translateHom p hπ {y | g y < 3 / 4 - L.ε} {y | L.lowered y < 3 / 4 - L.ε}
      (q + 3) a ((Relative.inducedMap ℤ (modelSub k (q + 3) L.ε) (sublevelPair p
        {y | g y < 3 / 4 - L.ε} {y | L.lowered y < 3 / 4 - L.ε}) (j₂ (1, i))
          (hj₂ (1, i))).homologyMap (q + 3) (E₀.symm 1))) horb
  have hpj : ∀ i w, p (j₂ (1, ⟨i⟩) w).1 = χ i w.1 := by
    intro i w
    rw [hjt₂, one_smul, ht₂]
    exact (hag i ⟨w.1, w.2.1⟩).symm
  refine ⟨χ, fun i => (Relative.inducedMap ℤ (modelSub k (q + 3) L.ε) (sublevelPair p
    {y | g y < 3 / 4 - L.ε} {y | L.lowered y < 3 / 4 - L.ε}) (j₂ (1, ⟨i⟩))
      (hj₂ (1, ⟨i⟩))).homologyMap (q + 3) (E₀.symm 1),
    fun i => ⟨hM i, hχ0 i, hχopen i, hχinj i⟩, hβ, ?_, fun i => ?_⟩
  · have := subsingleton_model k (q + 3) hpos (n := q + 2) (by omega)
    exact (hbij₂ (q + 2)).surjective.subsingleton
  · exact exists_core_data η p hpos (hM i) {y | L.lowered y < 3 / 4 - L.ε} (j₂ (1, ⟨i⟩))
      (hj₂ (1, ⟨i⟩)) (hpj i) (z i) (hz i) E₀

end Novikov.SmoothCobordism.Slide.Inverse
