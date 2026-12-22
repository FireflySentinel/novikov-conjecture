module

public import Novikov.SmoothCobordism.HandleSlide.Avoid
public import Novikov.SmoothCobordism.HandleSlide.SlideTools
public import Novikov.SmoothCobordism.HandleSlide.Finger
public import Novikov.SmoothCobordism.HandleSlide.Crossings
public import Novikov.SmoothCobordism.HandleSlide.Entries
public import Novikov.SmoothCobordism.HandleSlide.SlideData
public import Novikov.SmoothCobordism.HandleSlide.SlideParts
public import Novikov.SmoothCobordism.HandleSlide.SlideLoop
public import Novikov.SmoothCobordism.HandleSlide.SlideSegments
public import Novikov.SmoothCobordism.HandleSlide.SlidePush
public import Novikov.SmoothCobordism.HandleSlide.SlideWire
public import Novikov.SmoothCobordism.HandleSlide.SlideTrace
public import Novikov.SmoothCobordism.Fundamental.SlideAlgebra
public import Novikov.SmoothCobordism.Rearrange.Values
public import Novikov.SmoothCobordism.HandleSlide.PushOff
public import Novikov.SmoothCobordism.HandleSlide.PointPush
public import Novikov.SmoothCobordism.HandleSlide.Reposition
public import Novikov.SmoothCobordism.SphereSum.Main
public import Novikov.SmoothCobordism.Rearrange.Isotopy
public import Novikov.SmoothCobordism.Slide.IsotopyDiffeomorph
public import Novikov.SmoothCobordism.Slide.Interior

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Module OAI OAI.DifferentialTopology
open OAI.GeometricTopology.SmoothEmbedding
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.SmoothCobordism.HandleSlide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level Slide Whitney LevelGroup SphereSum

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}
  {ξ : f.GradientLikeField} {q s α β : ℕ} {x : c.total}

theorem exists_slide_setup [PathConnectedSpace V]
    (m : Marking ξ q s α β x) (hord : ξ.IsOrdered) {i j : Fin α} (hij : i ≠ j)
    (hv : m.value = 1 / 4)
    (hval : ∀ p ∈ f.criticalPoints, p ∈ ξ.criticalOfIndex (q + 2) ∧ f p = 1 / 8 ∨
      p ∈ ξ.criticalOfIndex (q + 3) ∧ p ≠ m.high i ∧ f p = 1 / 2 ∨
      p = m.high i ∧ f p = 3 / 4 ∨
      (∃ l, q + 4 ≤ l ∧ p ∈ ξ.criticalOfIndex l) ∧ 3 / 4 < f p) :
    ∃ (D : ModelDisc ξ (m.high j) (q + 3)) (w : ℝ) (L : f.Level w)
      (Φ : PartialDiffeomorph (manifoldModel (k + 1)) (manifoldModel (k + 1)) m.level.manifold
        L.manifold ∞)
      (θ₀ θN : HandleSphere (q + 3))
      (φ : HandleSphere (q + 3) ≃ₘ⟮𝓡 (q + 2), 𝓡 (q + 2)⟯ HandleSphere (q + 3))
      (G : ℝ → HandleSphere (q + 3) → m.level.manifold)
      (y : ℝ → EuclideanSpace ℝ (Fin (k + 2 - (q + 3)))) (W : Set (HandleSphere (q + 3)))
      (ε μ ρ : ℝ) (e : EuclideanSpace ℝ (Fin (k + 2 - (q + 3)))),
      3 / 8 < f (m.high j) - D.radius ^ 2 ∧ w = f (m.high j) + D.radius ^ 2 ∧
      Φ.source = m.level.incl ⁻¹' Level.hitSet ξ w ∧
      Φ.target = L.incl ⁻¹' Level.hitSet ξ m.value ∧
      (∀ y ∈ Φ.source, L.incl (Φ y) = Level.hitPoint ξ w (m.level.incl y)) ∧
      (∀ θ, m.sphere i θ ∈ Φ.source) ∧
      θ₀ ∉ {θ | ∃ b, m.sphere i θ ∈ range (m.belt b)} ∧ θ₀ ≠ m.spherePoint ∧
      θ₀ ≠ -m.spherePoint ∧
      (∀ θ, (∃ b, m.sphere i θ ∈ range (m.belt b)) → θ ≠ -θ₀) ∧
      θN ∉ {θ | ∃ b, m.sphere j θ ∈ range (m.belt b)} ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 (q + 2))) (manifoldModel (k + 1)) ∞ (uncurry G) ∧
      G 0 = m.sphere j ∧ Continuous y ∧ y 0 = 0 ∧
      (∀ μ, Manifold.IsSmoothEmbedding (𝓡 (q + 2)) (manifoldModel (k + 1)) ∞ (G μ)) ∧
      (∀ μ θ, pushOffPoint D (φ θ : EuclideanSpace ℝ (Fin (q + 3))) (y μ) ∈
        Level.hitSet ξ m.value ∧ m.level.incl (G μ θ) =
          Level.hitPoint ξ m.value (pushOffPoint D (φ θ : EuclideanSpace ℝ (Fin (q + 3))) (y μ))) ∧
      IsOpen W ∧ θN ∈ W ∧ (∀ θ ∈ W, m.level.incl (G μ θ) ∈ levelDomain ξ (1 / 16)) ∧
      0 < ρ ∧ ρ < D.radius / 5 ∧ ρ < ε / 10 ∧
      (∀ ⦃z : EuclideanSpace ℝ (Fin (k + 2 - (q + 3)))⦄, dist z 0 < ε →
        (∀ u ∈ sphere (0 : EuclideanSpace ℝ (Fin (q + 3))) 1,
          pushOffPoint D u z ∈ Level.hitSet ξ m.value ∧
            Level.hitPoint ξ m.value (pushOffPoint D u z) ∈
              (range fun θ => m.level.incl (m.sphere i θ))ᶜ) ∧
          Level.hitPoint ξ m.value (pushOffPoint D (φ θN : EuclideanSpace ℝ (Fin (q + 3))) z) ∈
            levelDomain ξ (1 / 16)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ‖y (t * μ)‖ < min (D.radius / 5) (ε / 10)) ∧
      ((∀ b, IsTransverse (EuclideanSpace ℝ (Fin (q + 2))) (EuclideanSpace ℝ (Fin (s + 3)))
          (manifoldModel (k + 1)) (G μ) (m.belt b)) ∧
        ∀ H : Path (m.level.incl (m.sphere j m.spherePoint)) (m.level.incl (G μ m.spherePoint)),
          (∀ t : unitInterval, H t = m.level.incl (G ((t : ℝ) * μ) m.spherePoint)) →
          ∀ (hc : Continuous (G μ)) (b : Fin β),
            m.entryWith (G μ) hc (m.orient j) ((m.arc j).trans H) b = m.entry j b) ∧
      ‖e‖ = 1 ∧ ρ • e = y μ ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 3 * ρ →
        (∀ u ∈ sphere (0 : EuclideanSpace ℝ (Fin (q + 3))) 1,
          pushOffPoint D u (t • e) ∈ Level.hitSet ξ m.value ∧
            Level.hitPoint ξ m.value (pushOffPoint D u (t • e)) ∈
              (range fun θ => m.level.incl (m.sphere i θ))ᶜ) ∧
          Level.hitPoint ξ m.value
            (pushOffPoint D (φ θN : EuclideanSpace ℝ (Fin (q + 3))) (t • e)) ∈
              levelDomain ξ (1 / 16)) ∧
      (∀ z : EuclideanSpace ℝ (Fin (q + 3)), z ≠ 0 → ‖z‖ ≤ 3 * ρ →
        coreDiskPoint D e z = levelPush ξ w (pushOffPoint D (‖z‖⁻¹ • z) (‖z‖ • e)) ∧
        coreDiskPoint D e z ∈ levelDomain ξ m.value ∧
        levelPush ξ m.value (coreDiskPoint D e z) =
          Level.hitPoint ξ m.value (pushOffPoint D (‖z‖⁻¹ • z) (‖z‖ • e))) ∧
      coreDiskPoint D e 0 ∉ levelDomain ξ m.value := by
  have hk : 1 ≤ k := by
    have := m.dim_eq
    omega
  have hlowm : ∀ b, m.low b ∈ ξ.criticalOfIndex (q + 2) := fun b =>
    m.range_low ▸ mem_range_self b
  have hhighm : ∀ a, m.high a ∈ ξ.criticalOfIndex (q + 3) := fun a =>
    m.range_high ▸ mem_range_self a
  have huniq : ∀ (p : c.total) (l l' : ℕ), p ∈ ξ.criticalOfIndex l →
      p ∈ ξ.criticalOfIndex l' → l = l' := by
    rintro p l l' ⟨_, h⟩ ⟨_, h'⟩
    exact h.symm.trans h'
  have hflow : ∀ b, f (m.low b) = 1 / 8 := by
    intro b
    rcases hval _ (hlowm b).1 with ⟨-, h⟩ | ⟨h, -, -⟩ | ⟨h, -⟩ | ⟨⟨l, hl, h⟩, -⟩
    · exact h
    · exact absurd (huniq _ _ _ h (hlowm b)) (by omega)
    · exact absurd (huniq _ _ _ (h ▸ hhighm i) (hlowm b)) (by omega)
    · exact absurd (huniq _ _ _ h (hlowm b)) (by omega)
  have hfi : f (m.high i) = 3 / 4 := by
    rcases hval _ (hhighm i).1 with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, h⟩ | ⟨⟨l, hl, h⟩, -⟩
    · exact absurd (huniq _ _ _ h (hhighm i)) (by omega)
    · exact absurd rfl h
    · exact h
    · exact absurd (huniq _ _ _ h (hhighm i)) (by omega)
  have hfa : ∀ a, a ≠ i → f (m.high a) = 1 / 2 := by
    intro a ha
    rcases hval _ (hhighm a).1 with ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨⟨l, hl, h⟩, -⟩
    · exact absurd (huniq _ _ _ h (hhighm a)) (by omega)
    · exact h
    · exact absurd (m.high_injective h) ha
    · exact absurd (huniq _ _ _ h (hhighm a)) (by omega)
  have hcv : ∀ p ∈ f.criticalPoints, f p = 1 / 8 ∨ f p = 1 / 2 ∨ f p = 3 / 4 ∨ 3 / 4 < f p := by
    intro p hp
    rcases hval p hp with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h))]
  have noconn : ∀ (p p' : c.total) (l l' : ℕ), p ≠ p' → p ∈ ξ.criticalOfIndex l →
      p' ∈ ξ.criticalOfIndex l' → l' ≤ l → ∀ z, z ∈ ξ.rightHandSet p → z ∉ ξ.leftHandSet p' := by
    intro p p' l l' hne hp hp' hle z hz hz'
    exact absurd (hord l l' p p' hp hp' hne ⟨z, hz, hz'⟩) (not_lt.2 hle)
  have hsp : (q + 3 : ℕ) = q + 1 + 2 := by omega
  obtain ⟨D, hD⟩ := exists_shrunk_disc ξ (hhighm j) (a := 3 / 8)
    (by rw [hfa j hij.symm]; norm_num)
  have hfj : f (m.high j) = 1 / 2 := hfa j hij.symm
  have hr0 : 0 < D.radius := D.radius_pos
  have hr2 : D.radius ^ 2 < 1 / 8 := by linarith [hD, hfj]
  obtain ⟨w, hwdef⟩ : ∃ w, w = f (m.high j) + D.radius ^ 2 := ⟨_, rfl⟩
  have hw1 : 1 / 2 < w := by
    rw [hwdef, hfj]
    linarith [pow_pos hr0 2]
  have hw2 : w < 5 / 8 := by
    rw [hwdef, hfj]
    linarith
  have hwI : w ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hwreg : ∀ p ∈ f.criticalPoints, f p ≠ w := by
    intro p hp h
    rcases hcv p hp with e | e | e | e <;> linarith
  have hvI : m.value ∈ Ioo (0 : ℝ) 1 := ⟨m.value_pos, m.value_lt_one⟩
  have hvreg : ∀ p ∈ f.criticalPoints, f p ≠ m.value := by
    intro p hp h
    rw [hv] at h
    rcases hcv p hp with e | e | e | e <;> linarith
  have hbreg : ∀ p ∈ f.criticalPoints, f p ≠ 1 / 16 := by
    intro p hp h
    rcases hcv p hp with e | e | e | e <;> linarith
  have hbI : (1 / 16 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨L⟩ := f.exists_level hk hwI.1 hwI.2 hwreg
  have hspne : Nonempty (HandleSphere (q + 3)) := ⟨m.spherePoint⟩
  have : Nonempty m.level.manifold := ⟨m.sphere i m.spherePoint⟩
  have hIV : ∀ y, f (m.level.incl y) = m.value := fun y => by
    have h : m.level.incl y ∈ f.toFun ⁻¹' {m.value} := m.level.range_eq ▸ mem_range_self y
    exact h
  have hIL : ∀ z, f (L.incl z) = w := fun z => by
    have h : L.incl z ∈ f.toFun ⁻¹' {w} := L.range_eq ▸ mem_range_self z
    exact h
  have hIVc : Continuous m.level.incl := m.continuous_incl
  have hILc : Continuous L.incl := L.isSmoothEmbedding.isEmbedding.continuous
  have hsphL : ∀ a y, m.level.incl (m.sphere a y) ∈ ξ.leftHandSet (m.high a) := by
    intro a y
    have h : m.sphere a y ∈ range (m.sphere a) := mem_range_self y
    rwa [m.range_sphere] at h
  have hbeltR : ∀ b y, m.level.incl (m.belt b y) ∈ ξ.rightHandSet (m.low b) := by
    intro b y
    have h : m.belt b y ∈ range (m.belt b) := mem_range_self y
    rwa [m.range_belt] at h
  have hdomv : ∀ z, f z = m.value → z ∈ levelDomain ξ m.value := fun z hz =>
    ⟨hz.symm ▸ hvI, 0, by rw [flow_zero, hz]⟩
  have hflowS : ∀ θ, m.level.incl (m.sphere i θ) ∈ Level.hitSet ξ w := by
    intro θ
    let z := m.level.incl (m.sphere i θ)
    have hz : z = m.level.incl (m.sphere i θ) := rfl
    have hzv : f z = m.value := hIV _
    have hz01 : f z ∈ Ioo (0 : ℝ) 1 := hzv.symm ▸ hvI
    have hlim : Tendsto (fun t => flow ξ t z) atTop (𝓝 (m.high i)) :=
      (mem_leftHandSet_iff ξ hz01 (hhighm i).1).1 (hsphL i θ)
    have hlim' : Tendsto (fun t => f (flow ξ t z)) atTop (𝓝 (3 / 4)) :=
      hfi ▸ (f.contMDiff.continuous.tendsto _).comp hlim
    obtain ⟨T, hT, hT0⟩ := ((hlim'.eventually (lt_mem_nhds (show w < 3 / 4 by linarith))).and
      (eventually_ge_atTop (0 : ℝ))).exists
    have hcont : Continuous fun t => f (flow ξ t z) :=
      f.contMDiff.continuous.comp ((continuous_flow ξ).comp (continuous_id.prodMk continuous_const))
    have h0 : f (flow ξ 0 z) ≤ w := by
      rw [flow_zero, hzv, hv]
      linarith
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc hT0 hcont.continuousOn ⟨h0, hT.le⟩
    refine ⟨hz01, fun h => hvreg z h hzv, t, ht⟩
  have : Nonempty L.manifold := by
    have h := value_hitPoint (hflowS m.spherePoint)
    have h' : Level.hitPoint ξ w (m.level.incl (m.sphere i m.spherePoint)) ∈
        f.toFun ⁻¹' {w} := h
    rw [← L.range_eq] at h'
    exact ⟨h'.choose⟩
  obtain ⟨Φ, hΦs, hΦt, hΦv⟩ := exists_level_partialDiffeomorph (ξ := ξ) (η := ξ) rfl m.level L
  have hΦmem : ∀ y, m.level.incl y ∈ Level.hitSet ξ w → y ∈ Φ.source := fun y hy => by
    rw [hΦs]
    exact hy
  have hΦsymm : ∀ z ∈ Φ.target, Φ.invFun z ∈ Φ.source ∧ Φ (Φ.invFun z) = z ∧
      m.level.incl (Φ.invFun z) = Level.hitPoint ξ m.value (L.incl z) := by
    intro z hz
    have h₁ : Φ.invFun z ∈ Φ.source := Φ.map_target' hz
    have h₂ : Φ (Φ.invFun z) = z := Φ.right_inv' hz
    refine ⟨h₁, h₂, ?_⟩
    have h₃ := hΦv _ h₁
    rw [h₂] at h₃
    rw [hΦs] at h₁
    rw [h₃]
    exact (hitPoint_hitPoint hwI h₁ (hIV _)).2.symm
  have hloc : ∀ y ∈ Φ.source,
      IsLocalDiffeomorphAt (manifoldModel (k + 1)) (manifoldModel (k + 1)) ∞ Φ y :=
    fun y hy => PartialDiffeomorph.isLocalDiffeomorphAt _ _ _ Φ hy
  have hsrcS : ∀ θ, m.sphere i θ ∈ Φ.source := fun θ => hΦmem _ (hflowS θ)
  have hintS : ∀ θ, (manifoldModel (k + 1)).IsInteriorPoint (Φ (m.sphere i θ)) := fun θ =>
    ((hloc _ (hsrcS θ)).isInteriorPoint_iff (by simp)).mp
      (m.sphere_interior i (mem_range_self θ))
  let S : HandleSphere (q + 3) → ManifoldInterior (manifoldModel (k + 1)) L.manifold :=
    fun θ => ManifoldInterior.mk (Φ (m.sphere i θ)) (hintS θ)
  have hSemb : Manifold.IsSmoothEmbedding (𝓡 (q + 2)) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ S :=
    ManifoldInterior.isSmoothEmbedding_mk
      (isSmoothEmbedding_comp_of_isLocalDiffeomorphAt (m.isSmoothEmbedding_sphere i) hsrcS hloc
        Φ.toPartialEquiv.injOn) hintS
  let IM : ManifoldInterior (manifoldModel (k + 1)) L.manifold → c.total :=
    fun z => L.incl z.val
  have hIMc : Continuous IM := hILc.comp ManifoldInterior.continuous_val
  have hIMw : ∀ z, f (IM z) = w := fun z => hIL _
  have hIMinj : Injective IM := fun a b h =>
    ManifoldInterior.val_injective (L.isSmoothEmbedding.isEmbedding.injective h)
  have hSval : ∀ θ, IM (S θ) = Level.hitPoint ξ w (m.level.incl (m.sphere i θ)) := fun θ =>
    hΦv _ (hsrcS θ)
  have hSv : ∀ θ, IM (S θ) ∈ levelDomain ξ m.value ∧
      levelPush ξ m.value (IM (S θ)) = m.level.incl (m.sphere i θ) := by
    intro θ
    have h := hitPoint_hitPoint hwI (hflowS θ) (hIV _)
    rw [hSval]
    exact ⟨⟨h.1.1, h.1.2.2⟩, h.2⟩
  let Y : Set (ManifoldInterior (manifoldModel (k + 1)) L.manifold) :=
    {z | IM z ∈ levelDomain ξ m.value ∧ IM z ∈ levelDomain ξ (1 / 16)}
  have hY : Y = {z | IM z ∈ levelDomain ξ m.value ∧ IM z ∈ levelDomain ξ (1 / 16)} := rfl
  have hYo : IsOpen Y := ((isOpen_levelDomain hvreg).preimage hIMc).inter
    ((isOpen_levelDomain hbreg).preimage hIMc)
  have hbelt := mem_levelDomain_bottom_iff m i hv hval hflow hbreg hvreg
  have hfin : ∀ a : Fin α, {θ : HandleSphere (q + 3) | ∃ b, m.sphere a θ ∈ range (m.belt b)}.Finite := by
    intro a
    have h : ∀ b, {p : HandleSphere (q + 3) × HandleSphere (s + 4) |
        m.sphere a p.1 = m.belt b p.2}.Finite := fun b =>
      finite_crossings m.dim_eq (m.isSmoothEmbedding_sphere a)
        (fun z => m.sphere_interior a (mem_range_self z)) (m.isSmoothEmbedding_belt b)
        (fun z => m.belt_interior b (mem_range_self z)) (m.isTransverse a b)
    refine (finite_iUnion fun b => (h b).image Prod.fst).subset ?_
    rintro θ ⟨b, z, hz⟩
    exact mem_iUnion.2 ⟨b, (θ, z), hz.symm, rfl⟩
  have hinf : (univ : Set (HandleSphere (q + 3))).Infinite := by
    have hc : PathConnectedSpace (HandleSphere (q + 3)) := pathConnectedSpace_handleSphere (q + 1)
    refine isPreconnected_univ.infinite_of_nontrivial ⟨m.spherePoint, mem_univ _,
      -m.spherePoint, mem_univ _, ?_⟩
    exact ne_neg_of_mem_unit_sphere ℝ m.spherePoint
  obtain ⟨θ₀, -, hθ₀⟩ := hinf.exists_notMem_finset
    ((hfin i).toFinset ∪ {m.spherePoint, -m.spherePoint} ∪
      (hfin i).toFinset.image fun θ => -θ)
  simp only [Finset.mem_union, Set.Finite.mem_toFinset, Finset.mem_insert, Finset.mem_singleton,
    not_or] at hθ₀
  obtain ⟨⟨hθ₀F, hθ₀sp, hθ₀neg⟩, hθ₀F'⟩ := hθ₀
  have hFneg : ∀ θ, (∃ b, m.sphere i θ ∈ range (m.belt b)) → θ ≠ -θ₀ := by
    rintro θ h rfl
    exact hθ₀F' (Finset.mem_image.2 ⟨-θ₀, (hfin i).mem_toFinset.2 h, neg_neg θ₀⟩)
  obtain ⟨θN, -, hθN⟩ := hinf.exists_notMem_finset (hfin j).toFinset
  rw [Set.Finite.mem_toFinset] at hθN
  have hreg' : ∀ r ∈ f.criticalPoints, r ≠ m.high j → m.value ≤ f r →
      ¬(ξ.rightHandSet r ∩ ξ.leftHandSet (m.high j)).Nonempty := by
    rintro r hr hne hle ⟨z, hz, hz'⟩
    rw [hv] at hle
    have hidx : ∃ l, q + 3 ≤ l ∧ r ∈ ξ.criticalOfIndex l := by
      rcases hval r hr with ⟨-, h⟩ | ⟨h, -, -⟩ | ⟨h, -⟩ | ⟨⟨l, hl, h⟩, -⟩
      · linarith
      · exact ⟨q + 3, le_rfl, h⟩
      · exact ⟨q + 3, le_rfl, h ▸ hhighm i⟩
      · exact ⟨l, by omega, h⟩
    obtain ⟨l, hl, h⟩ := hidx
    exact noconn r (m.high j) l (q + 3) hne h (hhighm j) hl z hz hz'
  obtain ⟨φ, G, y, hGs, hG0, hyc, hy0, hGemb, hGint, -, hyne, hyr, hGpt, hGtr⟩ :=
    exists_pushOff m j D (by rw [hv]; linarith) hreg' ∅ isClosed_empty (empty_disjoint _)
  have hu : ∀ θ : HandleSphere (q + 3), ‖(θ : EuclideanSpace ℝ (Fin (q + 3)))‖ = 1 := fun θ =>
    mem_sphere_zero_iff_norm.1 θ.2
  let uN : EuclideanSpace ℝ (Fin (q + 3)) := (φ θN : EuclideanSpace ℝ (Fin (q + 3)))
  have huN : uN = (φ θN : EuclideanSpace ℝ (Fin (q + 3))) := rfl
  let P : EuclideanSpace ℝ (Fin (q + 3)) → EuclideanSpace ℝ (Fin (k + 2 - (q + 3))) → c.total :=
    fun u z => pushOffPoint D u z
  have hP : P = fun u z => pushOffPoint D u z := rfl
  have hP0 : ∀ θ : HandleSphere (q + 3), P (φ θ) 0 ∈ Level.hitSet ξ m.value ∧
      Level.hitPoint ξ m.value (P (φ θ) 0) = m.level.incl (m.sphere j θ) := by
    intro θ
    have h := hGpt 0 θ
    rw [hy0, hG0] at h
    exact ⟨h.1, h.2.symm⟩
  have hSjb : m.level.incl (m.sphere j θN) ∈ levelDomain ξ (1 / 16) :=
    (hbelt _).2 fun b h => hθN ⟨b, h⟩
  obtain ⟨ε, hε, hεP⟩ := exists_tube_pushOff m hij D φ G y hG0 hy0 hGpt hbelt θN hθN hbreg
  have hGc : Continuous fun q' : ℝ × HandleSphere (q + 3) => m.level.incl (G q'.1 q'.2) :=
    hIVc.comp hGs.continuous
  have hW : ∀ᶠ q' in 𝓝 (0 : ℝ) ×ˢ 𝓝 θN, m.level.incl (G q'.1 q'.2) ∈ levelDomain ξ (1 / 16) := by
    rw [← nhds_prod_eq]
    refine hGc.continuousAt.preimage_mem_nhds ((isOpen_levelDomain hbreg).mem_nhds ?_)
    change m.level.incl (G 0 θN) ∈ _
    rw [hG0]
    exact hSjb
  obtain ⟨p₁, hp₁, p₂, hp₂, hW'⟩ := eventually_prod_iff.1 hW
  obtain ⟨W, hWp, hWo, hWN⟩ := _root_.eventually_nhds_iff.1 hp₂
  have hylim : Tendsto y (𝓝 0) (𝓝 0) := hy0 ▸ hyc.tendsto 0
  have hyseg : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      ‖y (t * μ)‖ < min (D.radius / 5) (ε / 10) := by
    have h := hylim.norm
    rw [norm_zero] at h
    obtain ⟨δ', hδ', hb⟩ := Metric.eventually_nhds_iff.1 (h.eventually (gt_mem_nhds
      (lt_min (show 0 < D.radius / 5 by linarith) (show 0 < ε / 10 by linarith))))
    refine Metric.eventually_nhds_iff.2 ⟨δ', hδ', fun μ' hμ' t ht => hb ?_⟩
    rw [dist_zero_right, Real.norm_eq_abs] at hμ' ⊢
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt hμ'
  obtain ⟨μ, ⟨⟨hyμs, hμtr⟩, hμW⟩, hμ0⟩ :=
    ((((hyseg.and hGtr).and hp₁).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
  have hμ : μ ≠ 0 := hμ0
  have hμy : ‖y μ‖ < min (D.radius / 5) (ε / 10) := by
    have h := hyμs 1 ⟨zero_le_one, le_rfl⟩
    rwa [one_mul] at h
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = ‖y μ‖ := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := hρdef ▸ norm_pos_iff.2 (hyne μ hμ)
  have hρr5 : ρ < D.radius / 5 := hρdef ▸ hμy.trans_le (min_le_left _ _)
  have hρr : ρ < D.radius / 4 := by linarith
  have hρε10 : ρ < ε / 10 := hρdef ▸ hμy.trans_le (min_le_right _ _)
  have hρε : ρ < ε / 3 := by linarith
  let e : EuclideanSpace ℝ (Fin (k + 2 - (q + 3))) := ρ⁻¹ • y μ
  have hedef : e = ρ⁻¹ • y μ := rfl
  have he : ‖e‖ = 1 := by
    rw [hedef, norm_smul, norm_inv, Real.norm_of_nonneg hρ0.le, ← hρdef, inv_mul_cancel₀ hρ0.ne']
  have hρe : ρ • e = y μ := smul_inv_smul₀ hρ0.ne' _
  let G₁ : HandleSphere (q + 3) → m.level.manifold := G μ
  have hG₁ : G₁ = G μ := rfl
  have hG₁c : Continuous G₁ := (hGemb μ).isEmbedding.continuous
  have htubeρ : ∀ t : ℝ, 0 ≤ t → t ≤ 3 * ρ →
      (∀ u ∈ sphere (0 : EuclideanSpace ℝ (Fin (q + 3))) 1,
        P u (t • e) ∈ Level.hitSet ξ m.value ∧ Level.hitPoint ξ m.value (P u (t • e)) ∈
          (range fun θ => m.level.incl (m.sphere i θ))ᶜ) ∧
      Level.hitPoint ξ m.value (P uN (t • e)) ∈ levelDomain ξ (1 / 16) := by
    intro t ht0 ht
    refine hεP ?_
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht0, he, mul_one]
    linarith
  have hlow0 : 0 < f (m.high j) - D.radius ^ 2 := by
    rw [hfj]
    linarith
  have hcore : ∀ z : EuclideanSpace ℝ (Fin (q + 3)), z ≠ 0 → ‖z‖ ≤ 3 * ρ →
      coreDiskPoint D e z = levelPush ξ w (P (‖z‖⁻¹ • z) (‖z‖ • e)) ∧
      coreDiskPoint D e z ∈ levelDomain ξ m.value ∧
      levelPush ξ m.value (coreDiskPoint D e z) =
        Level.hitPoint ξ m.value (P (‖z‖⁻¹ • z) (‖z‖ • e)) := by
    intro z hz hzρ
    have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hu1 : ‖‖z‖⁻¹ • z‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hzn.ne']
    have h := levelPush_pushOffPoint D hu1 he hzn (by linarith) hlow0
      (by rw [hfj]; linarith) (fun q' hq' => hwdef ▸ hwreg q' hq')
    rw [smul_inv_smul₀ hzn.ne', ← hwdef] at h
    have hPh := ((htubeρ ‖z‖ hzn.le hzρ).1 _ (mem_sphere_zero_iff_norm.2 hu1)).1
    have hPd : P (‖z‖⁻¹ • z) (‖z‖ • e) ∈ levelDomain ξ m.value := ⟨hPh.1, hPh.2.2⟩
    refine ⟨h.symm, ?_, ?_⟩
    · rw [← h]
      exact (flow_mem_levelDomain_iff ξ _ _ _).2 hPd
    · rw [← h]
      have h01 : f (P (‖z‖⁻¹ • z) (‖z‖ • e)) ∈ Ioo (0 : ℝ) 1 := hPh.1
      have hw' : P (‖z‖⁻¹ • z) (‖z‖ • e) ∈ levelDomain ξ w := by
        have hv' : f (levelPush ξ w (P (‖z‖⁻¹ • z) (‖z‖ • e))) = w := by
          have h' : levelPush ξ w (P (‖z‖⁻¹ • z) (‖z‖ • e)) =
              coreDiskPoint D e (‖z‖ • (‖z‖⁻¹ • z)) := by
            rw [hwdef]
            exact levelPush_pushOffPoint D hu1 he hzn (by linarith) hlow0
              (by rw [hfj]; linarith) (fun q' hq' => hwdef ▸ hwreg q' hq')
          rw [h', smul_inv_smul₀ hzn.ne', hwdef]
          exact value_coreDiskPoint D he (by linarith)
        exact ⟨h01, _, hv'⟩
      exact levelPush_flow hvreg h01 hPd _
  have hcore0 : coreDiskPoint D e 0 ∉ levelDomain ξ m.value := by
    have hz : f (coreDiskPoint D e 0) = w := by
      rw [hwdef]
      exact value_coreDiskPoint D he (by rw [norm_zero]; exact hr0.le)
    refine (notMem_levelDomain_iff_right (ξ := ξ) hvreg hvI hwreg hwI (by rw [hv]; linarith)
      hz).2 ⟨m.high j, (hhighm j).1, by rw [hfj, hv]; norm_num, by rw [hfj]; exact hw1, ?_⟩
    have h := coreDiskPoint_zero_mem_rightHandSet D he
    exact h

  exact ⟨D, w, L, Φ, θ₀, θN, φ, G, y, W, ε, μ, ρ, e, hD, hwdef, hΦs, hΦt, hΦv, hsrcS, hθ₀F,
    hθ₀sp, hθ₀neg, hFneg, hθN, hGs, hG0, hyc, hy0, hGemb, hGpt, hWo, hWN,
    fun θ h => hW' hμW (hWp _ h), hρ0, hρr5, hρε10, hεP, hyμs, hμtr, he, hρe, htubeρ, hcore, hcore0⟩

end Novikov.SmoothCobordism.HandleSlide
