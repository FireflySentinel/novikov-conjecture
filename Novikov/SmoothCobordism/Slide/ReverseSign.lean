module

public import Novikov.SmoothCobordism.Slide.ReverseBasic
public import Novikov.SmoothCobordism.Slide.Orientation

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Matrix Novikov.Fibering
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide

open Whitney

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {q s : ℕ} {x : c.total}

theorem Marking.exists_reverse_sign {α β q₀ : ℕ} [ConnectedSpace c.total] {f : c.MorseFunction}
    {ξ : f.GradientLikeField} (m : Marking ξ (q₀ + 1) s α β x)
    (hcrit : ∀ p ∈ f.criticalPoints, p ∈ range m.low ∨ p ∈ range m.high) :
    ∃ (w : FundamentalGroup c.total x →* ℤˣ)
      (oB : Fin β → ManifoldOrientation (EuclideanSpace ℝ (Fin (s + 3))) (HandleSphere (s + 4)))
      (nA : ∀ i, NormalOrientation (EuclideanSpace ℝ (Fin (q₀ + 3))) (manifoldModel (k + 1))
        (m.sphere i)) (δ : Fin α → ℤˣ) (η : Fin β → ℤˣ),
      ∀ i j a b (h : m.sphere i b = m.belt j a), (oB j).sign a * (nA i).sign b =
        η j * δ i * w (m.crossing i j b a h) * (m.orient i).sign b * (m.normal j).sign a := by
  have : PathConnectedSpace c.total := RelativeCobordism.pathConnectedSpace_total
  have : ∀ r, SimplyConnectedSpace (HandleSphere (r + 3)) := simplyConnectedSpace_handleSphere
  have : ∀ r, LocallyPathConnectedSpace (HandleSphere (r + 3)) := fun r =>
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin (r + 2))) (HandleSphere (r + 3))
  obtain ⟨o, w, ho, hw⟩ := exists_sign_pathCover (cobordismModel (k + 1)) x
  let oB : Fin β → ManifoldOrientation (EuclideanSpace ℝ (Fin (s + 3))) (HandleSphere (s + 4)) :=
    fun _ => (nonempty_manifoldOrientation_sphere (s + 1)).some
  let nA : ∀ i, NormalOrientation (EuclideanSpace ℝ (Fin (q₀ + 3))) (manifoldModel (k + 1))
      (m.sphere i) := fun i =>
    (nonempty_normalOrientation_sphere (s := q₀) (m.isSmoothEmbedding_sphere i)
      (m.sphere_interior i)).some
  let e : ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] (Fin (k + 1) → ℝ) × ℝ :=
    (ContinuousLinearEquiv.refl ℝ (Fin (k + 1) → ℝ)).prodCongr
      (ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin, Module.finrank_self]))
  let τ : m.level.manifold → ℤˣ :=
    levelSign (cobordismModel (k + 1)) (manifoldModel (k + 1)) e m.level.incl ξ.toFun
  have hincl : ContMDiff (manifoldModel (k + 1)) (cobordismModel (k + 1)) ∞ m.level.incl :=
    m.level.isSmoothEmbedding.contMDiff
  have hval : ∀ y, f (m.level.incl y) = m.value := fun y => by
    have h : m.level.incl y ∈ f ⁻¹' {m.value} := m.level.range_eq ▸ mem_range_self y
    exact h
  have hinj : ∀ y, Injective (levelFrame (cobordismModel (k + 1)) (manifoldModel (k + 1))
      m.level.incl ξ.toFun y) := by
    intro y
    have hreg : m.level.incl y ∉ f.criticalPoints := by
      intro h
      rcases hcrit _ h with ⟨j, hj⟩ | ⟨i, hi⟩
      · have := m.apply_low_lt j
        rw [hj, hval] at this
        exact lt_irrefl _ this
      · have := m.lt_apply_high i
        rw [hi, hval] at this
        exact lt_irrefl _ this
    have hf : MDifferentiableAt (cobordismModel (k + 1)) 𝓘(ℝ) f (m.level.incl y) :=
      f.contMDiff.mdifferentiableAt (by simp)
    have hcomp : ∀ u, mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) f (m.level.incl y)
        (mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) m.level.incl y u) = 0 := by
      intro u
      have h₁ := mfderiv_comp_apply y hf (hincl.mdifferentiableAt (by simp)) u
      have h₂ : (f ∘ m.level.incl : m.level.manifold → ℝ) = fun _ => m.value := funext hval
      rw [h₂, mfderiv_const] at h₁
      exact h₁.symm
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv' : mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) m.level.incl y v.1 +
        v.2 • ξ.toFun (m.level.incl y) = 0 := hv
    have h₃ := congrArg (mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) f (m.level.incl y)) hv'
    rw [map_add, map_smul, map_zero] at h₃
    erw [hcomp, zero_add] at h₃
    have ht : v.2 = 0 := (smul_eq_zero.mp h₃).resolve_right (ξ.pos _ hreg).ne'
    rw [ht, zero_smul, add_zero] at hv'
    have hu : v.1 = 0 := m.level.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) y
      (hv'.trans (map_zero _).symm)
    exact Prod.ext hu ht
  have hlevel : ∀ {r : ℕ} {j : HandleSphere (r + 3) → m.level.manifold}
      (hj : Continuous j) (hint : ∀ y, (manifoldModel (k + 1)).IsInteriorPoint (j y))
      (G : C(HandleSphere (r + 3), PathCover x)) (hG : ∀ y, (G y).1 = m.level.incl (j y)) s₀,
      ∀ᶠ t in 𝓝 s₀, o (G t) * τ (j t) =
        o (G s₀) * τ (j s₀) * unitSign (chartDet (manifoldModel (k + 1)) (j s₀) (j t)) := by
    intro r j hj hint G hG s₀
    have h₁ := eventually_levelSign (cobordismModel (k + 1)) (manifoldModel (k + 1)) hincl
      ξ.contMDiff.continuous e (y₀ := j s₀)
      (((manifoldModel (k + 1)).isOpen_interior (M := m.level.manifold)
        (n := ∞) (by simp)).mem_nhds (hint s₀))
      (Eventually.of_forall hinj)
    filter_upwards [hj.continuousAt.eventually h₁, G.continuous.continuousAt.eventually (ho (G s₀))]
      with t ht ho'
    rw [ho', hG, hG, mul_assoc, ht, ← mul_assoc]
  have hA : ∀ i, ∃ G : C(HandleSphere (q₀ + 1 + 3), PathCover x), ∀ y,
      G y = ⟨m.level.incl (m.sphere i y), .mk ((m.arc i).trans
        ((PathConnectedSpace.somePath m.spherePoint y).map (m.continuous_incl_sphere i)))⟩ :=
    fun i => exists_sphere_lift ⟨_, m.continuous_incl_sphere i⟩ m.spherePoint (m.arc i)
  have hB : ∀ j, ∃ G : C(HandleSphere (s + 1 + 3), PathCover x), ∀ y,
      G y = ⟨m.level.incl (m.belt j y), .mk ((m.arc' j).symm.trans
        ((PathConnectedSpace.somePath m.beltPoint y).map (m.continuous_incl_belt j)))⟩ :=
    fun j => exists_sphere_lift ⟨_, m.continuous_incl_belt j⟩ m.beltPoint (m.arc' j).symm
  choose GA hGA using hA
  choose GB hGB using hB
  let δ : Fin α → ℤˣ := fun i => (m.orient i).sign m.spherePoint * (nA i).sign m.spherePoint *
    (o (GA i m.spherePoint) * τ (m.sphere i m.spherePoint))
  let η : Fin β → ℤˣ := fun j => (oB j).sign m.beltPoint * (m.normal j).sign m.beltPoint *
    (o (GB j m.beltPoint) * τ (m.belt j m.beltPoint))
  have hδ : ∀ i y, (m.orient i).sign y * (nA i).sign y * (o (GA i y) * τ (m.sphere i y)) = δ i := by
    intro i y
    have hj : Continuous (m.sphere i) := (m.isSmoothEmbedding_sphere i).isEmbedding.continuous
    have hint : ∀ t, (manifoldModel (k + 1)).IsInteriorPoint (m.sphere i t) :=
      fun t => m.sphere_interior i (mem_range_self t)
    exact exists_const_sphere_sign (r := q₀ + 1) (m.isSmoothEmbedding_sphere i).contMDiff hint
      (m.orient i) (nA i) (GA i) τ o
      (hlevel hj hint (GA i) fun t => congrArg Sigma.fst (hGA i t)) y m.spherePoint
  have hη : ∀ j y, (oB j).sign y * (m.normal j).sign y * (o (GB j y) * τ (m.belt j y)) = η j := by
    intro j y
    have hj : Continuous (m.belt j) := (m.isSmoothEmbedding_belt j).isEmbedding.continuous
    have hint : ∀ t, (manifoldModel (k + 1)).IsInteriorPoint (m.belt j t) :=
      fun t => m.belt_interior j (mem_range_self t)
    exact exists_const_sphere_sign (r := s + 1) (m.isSmoothEmbedding_belt j).contMDiff hint
      (oB j) (m.normal j) (GB j) τ o
      (hlevel hj hint (GB j) fun t => congrArg Sigma.fst (hGB j t)) y m.beltPoint
  have hsign : ∀ i j a b (h : m.sphere i b = m.belt j a),
      (oB j).sign a * (nA i).sign b =
        η j * δ i * w (m.crossing i j b a h) * (m.orient i).sign b * (m.normal j).sign a := by
    intro i j a b h
    have hlift : GB j a = m.crossing i j b a h • GA i b := by
      rw [hGA, hGB]
      exact (smul_lift_eq (i := m.level.incl ∘ m.sphere i) (j := m.level.incl ∘ m.belt j)
        (m.continuous_incl_sphere i) (m.continuous_incl_belt j) (m.arc i) (m.arc' j) b a
        (congrArg m.level.incl h)).symm
    have h₁ := hδ i b
    have h₂ := hη j a
    rw [hlift, hw, ← h] at h₂
    have key : ∀ oA na ob nb ot tt ww d n : ℤˣ, oA * na * (ot * tt) = d →
        ob * nb * (ww * ot * tt) = n → ob * na = n * d * ww * oA * nb := by
      intro oA na ob nb ot tt ww d n hd hn
      have e : n * d * ww * oA * nb = ob * na *
          ((nb * nb) * (ww * ww) * (ot * ot) * (tt * tt) * (oA * oA)) := by
        rw [← hd, ← hn]
        ac_rfl
      simp only [Int.units_mul_self, mul_one] at e
      exact e.symm
    exact key _ _ _ _ _ _ _ _ _ h₁ h₂
  exact ⟨w, oB, nA, δ, η, hsign⟩

end Novikov.SmoothCobordism.Slide
