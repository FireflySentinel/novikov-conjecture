module

public import Novikov.SmoothCobordism.Fundamental.Represents
public import Novikov.SmoothCobordism.Slide.InverseBelt

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Matrix
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide

open Whitney HandleHomology RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Novikov.Fibering Inverse

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}
  {ξ : f.GradientLikeField} {q s α β : ℕ} {x : c.total}

theorem coreMap_sphereIncl [ConnectedSpace c.total] (m : Marking ξ q s α β x) {i : Fin α}
    {F : C(Disc (q + 3), PathCover x)} (hF : m.IsCoreMap i F) (y : HandleSphere (q + 3)) :
    F (sphereIncl (q + 3) y) = (m.attachingMap i y).1 := by
  have : PathConnectedSpace c.total := RelativeCobordism.pathConnectedSpace_total
  have : SimplyConnectedSpace (HandleSphere (q + 3)) :=
    simplyConnectedSpace_sphere (by rw [finrank_euclideanSpace_fin]; omega)
  have hcov : IsCoveringMap (coverProj c x) :=
    (isQuotientCoveringMap_pathCover (x₀ := x)).isCoveringMap
  have h₀ : F (sphereIncl (q + 3) m.spherePoint) = m.liftedSphere i m.spherePoint := by
    rw [hF.1 m.spherePoint (Path.refl _), m.liftedSphere_spherePoint]
    refine Sigma.ext rfl (heq_of_eq ?_)
    change Path.Homotopic.Quotient.mk ((m.arc i).trans ((Path.refl m.spherePoint).map
      (m.continuous_incl_sphere i))) = Path.Homotopic.Quotient.mk (m.arc i)
    rw [Path.Homotopic.Quotient.mk_trans]
    exact Path.Homotopic.Quotient.trans_refl _
  refine congrFun (hcov.eq_of_comp_eq (F.continuous.comp (sphereIncl (q + 3)).continuous)
    (m.liftedSphere i).continuous (funext fun w => ?_) m.spherePoint h₀) y
  change (F (sphereIncl (q + 3) w)).1 = coverProj c x (m.liftedSphere i w)
  rw [m.proj_liftedSphere, hF.1 w (PathConnectedSpace.somePath m.spherePoint w)]

theorem coreSum_filling (m : Marking ξ q s α β x)
    (u : Fin α → MonoidAlgebra ℤ (FundamentalGroup c.total x))
    (z : Relative.Homology ℤ (coverProj c x ⁻¹' range c.lower) (q + 3))
    (e : Fin α → Relative.Homology ℤ (coverProj c x ⁻¹' {y | f y ≤ m.value}) (q + 3))
    (F : Fin α → C(Disc (q + 3), PathCover x)) (d : Fin α → Chains ℤ (Disc (q + 3)) (q + 3))
    (hcyc : ∀ i, (supportedComplex ℤ (coverProj c x ⁻¹' {y | f y ≤ m.value})).projection.f (q + 3)
      (push ℤ (F i) (q + 3) (d i)) ∈
        (Relative.complex ℤ (coverProj c x ⁻¹' {y | f y ≤ m.value})).cycles (q + 3))
    (hec : ∀ i, e i = (Relative.complex ℤ (coverProj c x ⁻¹' {y | f y ≤ m.value})).cycleClass _
      (hcyc i))
    (hz : m.toLevel (q + 3) z = coverCombination {y | f y ≤ m.value} (q + 3) u e) :
    ∃ zc : Chains ℤ (PathCover x) (q + 3),
      boundary ℤ (q + 2) zc ∈ supportedIn ℤ (coverProj c x ⁻¹' range c.lower) (q + 2) ∧
      (supportedComplex ℤ (coverProj c x ⁻¹' {y | f y ≤ m.value})).projection.f (q + 3)
        (zc - ∑ i, (u i).coeff.sum fun g n => n • push ℤ (coverDeck g) (q + 3)
          (push ℤ (F i) (q + 3) (d i))) ∈
        (Relative.complex ℤ (coverProj c x ⁻¹' {y | f y ≤ m.value})).boundaries (q + 3) := by
  obtain ⟨cz, hcz, hzc⟩ := (Relative.complex ℤ
    (coverProj c x ⁻¹' range c.lower)).exists_representative (q + 3) z
  obtain ⟨zc, rfl⟩ := (supportedComplex ℤ (coverProj c x ⁻¹' range c.lower)).shortExact.surjective
    (q + 3) cz
  have hzb := (supportedComplex ℤ (coverProj c x ⁻¹' range c.lower)).projection_mem_cycles.mp hcz
  have hcc : coverCombination {y | f y ≤ m.value} (q + 3) u e =
      ∑ i, (u i).coeff.sum fun g n => n • (Relative.inducedMap ℤ _ _ (coverDeck g)
        (mapsTo_coverDeck {y | f y ≤ m.value} g)).homologyMap (q + 3)
          ((Relative.complex ℤ (coverProj c x ⁻¹' {y | f y ≤ m.value})).cycleClass _ (hcyc i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hec i]
    rfl
  rw [hcc, ← hzc] at hz
  exact ⟨zc, hzb, projection_boundaries_of_homologous (coverProj c x ⁻¹' range c.lower)
    (coverProj c x ⁻¹' {y | f y ≤ m.value}) m.mapsTo_lower_level coverDeck (mapsTo_coverDeck _)
    (q + 3) (fun i => push ℤ (F i) (q + 3) (d i)) hcyc (fun i => (u i).coeff) zc hcz hz⟩

theorem boundary_coreSum [ConnectedSpace c.total] (m : Marking ξ q s α β x)
    (u : Fin α → MonoidAlgebra ℤ (FundamentalGroup c.total x))
    (F : Fin α → C(Disc (q + 3), PathCover x)) (d : Fin α → Chains ℤ (Disc (q + 3)) (q + 3))
    (a : Fin α → Chains ℤ (HandleSphere (q + 3)) (q + 2))
    (hd : ∀ i, boundary ℤ (q + 2) (d i) = push ℤ (sphereIncl (q + 3)) (q + 2) (a i))
    (hlift : ∀ i y, F i (sphereIncl (q + 3) y) = (m.attachingMap i y).1) :
    boundary ℤ (q + 2) (∑ i, (u i).coeff.sum fun g n => n • push ℤ (coverDeck g) (q + 3)
        (push ℤ (F i) (q + 3) (d i))) =
      push ℤ (ContinuousMap.mk (Subtype.val :
          coverProj c x ⁻¹' (f ⁻¹' Iic m.value) → PathCover x) continuous_subtype_val) (q + 2)
        (∑ i, (u i).coeff.sum fun g n => n • push ℤ (coverTranslate (coverProj c x)
          coverProj_smul (f ⁻¹' Iic m.value) g) (q + 2)
            (push ℤ (m.attachingMap i) (q + 2) (a i))) := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_finsuppSum, map_finsuppSum]
  refine Finsupp.sum_congr fun g _ => ?_
  rw [map_zsmul, map_zsmul]
  refine congrArg _ ?_
  have h₁ : (coverDeck g).comp ((F i).comp (sphereIncl (q + 3))) =
      (ContinuousMap.mk (Subtype.val : coverProj c x ⁻¹' (f ⁻¹' Iic m.value) → PathCover x)
        continuous_subtype_val).comp ((coverTranslate (coverProj c x) coverProj_smul
          (f ⁻¹' Iic m.value) g).comp (m.attachingMap i)) := by
    refine ContinuousMap.ext fun y => ?_
    change g • F i (sphereIncl (q + 3) y) = g • (m.attachingMap i y).1
    rw [hlift]
  rw [← push_boundary, ← push_boundary, hd, push_comp, push_comp, push_comp, push_comp]
  exact congrArg (fun G => push ℤ G (q + 2) (a i)) h₁

theorem Marking.sum_attachingClass_eq_zero [ConnectedSpace c.total] (m : Marking ξ q s α β x)
    {u : Fin α → MonoidAlgebra ℤ (FundamentalGroup c.total x)}
    {z : Relative.Homology ℤ (coverProj c x ⁻¹' range c.lower) (q + 3)}
    (h : m.Represents u z) :
    ∑ i, MonoidAlgebra.lift ℤ (Module.End ℤ _) _ (translateHom (coverProj c x) coverProj_smul
      (f ⁻¹' Iic 0) (f ⁻¹' Iic m.value) (q + 2)) (u i) (m.attachingClass i (f ⁻¹' Iic 0)) = 0 := by
  obtain ⟨e, he, hz⟩ := h
  choose F a d hF ha hd hcyc hec using he
  have hlift : ∀ i y, F i (sphereIncl (q + 3) y) = (m.attachingMap i y).1 := fun i y =>
    coreMap_sphereIncl m (hF i) y
  have hsph := fun i => m.attachingClass_eq_cycleClass i (ha i).choose (ha i).choose_spec
    (f ⁻¹' Iic 0)
  choose hsc hsphi using hsph
  obtain ⟨zc, hzc, hzdiff⟩ := coreSum_filling m u z e F d hcyc hec hz
  have hzb : boundary ℤ (q + 2) zc ∈ supportedIn ℤ
      (Subtype.val '' sublevelPair (coverProj c x) (f ⁻¹' Iic 0) (f ⁻¹' Iic m.value)) (q + 2) := by
    refine supportedComplex_mono (fun y (hy : coverProj c x y ∈ range c.lower) => ?_) _ hzc
    have h₂ : f (coverProj c x y) = 0 := (f.eq_zero_iff _).mpr hy
    exact ⟨⟨y, show f (coverProj c x y) ≤ m.value by rw [h₂]; exact m.value_pos.le⟩,
      show f (coverProj c x y) ≤ 0 from h₂.le, rfl⟩
  have hPR := projection_boundaries_of_filling (coverProj c x ⁻¹' (f ⁻¹' Iic m.value))
    (sublevelPair (coverProj c x) (f ⁻¹' Iic 0) (f ⁻¹' Iic m.value)) (q + 1) zc _ _ hzb
    (boundary_coreSum m u F d a hd hlift) hzdiff
  obtain ⟨hR', hRsum⟩ := sum_cycleClass_push
    (sublevelPair (coverProj c x) (f ⁻¹' Iic 0) (f ⁻¹' Iic m.value))
    (coverTranslate (coverProj c x) coverProj_smul (f ⁻¹' Iic m.value))
    (mapsTo_coverTranslate (coverProj c x) coverProj_smul (f ⁻¹' Iic 0) (f ⁻¹' Iic m.value))
    (q + 2) (fun i => push ℤ (m.attachingMap i) (q + 2) (a i)) hsc fun i => (u i).coeff
  have hz0 : (Relative.complex ℤ (sublevelPair (coverProj c x) (f ⁻¹' Iic 0)
      (f ⁻¹' Iic m.value))).cycleClass _ hR' = 0 :=
    (Complex.cycleClass_eq_zero_iff _ _).mpr hPR
  rw [hz0] at hRsum
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hRsum
  rw [lift_apply_apply, hsphi i]
  rfl

theorem vecMul_eq_zero_of_basis {π H : Type*} [Group π] [AddCommGroup H]
    (T : π →* Module.End ℤ H) {α β : Type*} [Fintype α] [Fintype β] (b : β → H)
    (hb : Bijective (Finsupp.linearCombination ℤ fun y : π × β => T y.1 (b y.2)))
    (a : α → H) (M : Matrix α β (MonoidAlgebra ℤ π))
    (ha : ∀ i, a i = ∑ j, MonoidAlgebra.lift ℤ (Module.End ℤ H) π T (M i j) (b j))
    (u : α → MonoidAlgebra ℤ π)
    (hu : ∑ i, MonoidAlgebra.lift ℤ (Module.End ℤ H) π T (u i) (a i) = 0) :
    Matrix.vecMul u M = 0 := by
  have hbij := bijective_sum_lift T b hb
  generalize MonoidAlgebra.lift ℤ (Module.End ℤ H) π T = A at ha hu hbij
  have h₀ : Matrix.vecMul u M = fun _ => 0 := by
    refine hbij.1 ?_
    change ∑ j, A (Matrix.vecMul u M j) (b j) = ∑ j, A 0 (b j)
    simp only [map_zero, LinearMap.zero_apply, Finset.sum_const_zero]
    refine Eq.trans ?_ hu
    simp only [Matrix.vecMul, dotProduct, map_sum, map_mul, LinearMap.sum_apply,
      Module.End.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ha, map_sum]
  exact h₀

theorem Marking.vecMul_entry_of_represents [ConnectedSpace c.total] (m : Marking ξ q s α β x)
    (hord : ξ.IsOrdered) (h0 : ∀ l < q + 2, ξ.criticalOfIndex l = ∅)
    (hlow : ∀ p ∈ f.criticalPoints, f p ≤ m.value → p ∈ range m.low)
    {u : Fin α → MonoidAlgebra ℤ (FundamentalGroup c.total x)}
    {z : Relative.Homology ℤ (coverProj c x ⁻¹' range c.lower) (q + 3)}
    (h : m.Represents u z) : Matrix.vecMul u (Matrix.of m.entry) = 0 := by
  obtain ⟨b, hb, hs⟩ := m.exists_belt_basis hord h0 hlow
  exact vecMul_eq_zero_of_basis _ b hb _ (Matrix.of m.entry) hs u (m.sum_attachingClass_eq_zero h)

end Novikov.SmoothCobordism.Slide
