module

public import Novikov.SmoothCobordism.Slide.Inverse
public import Novikov.SmoothCobordism.Slide.Elimination
public import Novikov.SmoothCobordism.Slide.MorseReverse
public import Novikov.SmoothCobordism.Slide.OrientationCover

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Matrix Novikov.Fibering
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide

open Whitney

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {q s : ℕ} {x : c.total}

theorem exists_sphere_lift [PathConnectedSpace c.total]
    [StronglyLocallyContractibleSpace c.total] {N : Type*} [TopologicalSpace N]
    [SimplyConnectedSpace N] [LocallyPathConnectedSpace N] (F : C(N, c.total)) (n₀ : N)
    (α : Path x (F n₀)) :
    ∃ G : C(N, PathCover x), ∀ y,
      G y = ⟨F y, .mk (α.trans ((PathConnectedSpace.somePath n₀ y).map F.continuous))⟩ := by
  have hcov : IsCoveringMap fun a : PathCover x => a.1 :=
    (isQuotientCoveringMap_pathCover (x₀ := x)).isCoveringMap
  obtain ⟨G, ⟨hG0, hG⟩, -⟩ := hcov.existsUnique_continuousMap_lifts F n₀ ⟨F n₀, .mk α⟩ rfl
  exact ⟨G, fun y => Inverse.pathCover_lift_apply G F (congrFun hG) _ α hG0⟩

theorem smul_crossing {X : Type u} [TopologicalSpace X] {x y w : X}
    (a : Path.Homotopic.Quotient x y) (b : Path.Homotopic.Quotient y w)
    (d : Path.Homotopic.Quotient w x) :
    (FundamentalGroup.fromPath (a.trans (b.trans d)) : FundamentalGroup X x) •
        (⟨y, a⟩ : PathCover x) = ⟨y, d.symm.trans b.symm⟩ := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  change (a.trans (b.trans d)).symm.trans a = d.symm.trans b.symm
  rw [quotient_symm_comp, quotient_symm_comp, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]

theorem sigma_mk_trans_symm {X : Type u} [TopologicalSpace X] {x y z w : X} (h : y = z)
    (d : Path.Homotopic.Quotient w x) (r : Path w z) (q : Path y w)
    (hq : Path.Homotopic q (r.symm.cast h rfl)) :
    (⟨y, d.symm.trans (Path.Homotopic.Quotient.mk q).symm⟩ : PathCover x) =
      ⟨z, d.symm.trans (.mk r)⟩ := by
  subst h
  rw [Path.Homotopic.Quotient.eq.mpr hq]
  refine Sigma.ext rfl (heq_of_eq (congrArg d.symm.trans ?_))
  exact quotient_symm_symm (Path.Homotopic.Quotient.mk r)

theorem smul_lift_eq {X : Type u} {S S' : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [TopologicalSpace S'] [PathConnectedSpace S] [SimplyConnectedSpace S'] {x : X} {i : S → X}
    {j : S' → X} (hi : Continuous i) (hj : Continuous j) {m₀ : S} {n₀ : S'} (α : Path x (i m₀))
    (β : Path (j n₀) x) (a : S) (b : S') (h : i a = j b) :
    Whitney.crossingElement hi hj α β a b h •
        (⟨i a, .mk (α.trans ((PathConnectedSpace.somePath m₀ a).map hi))⟩ : PathCover x) =
      ⟨j b, .mk (β.symm.trans ((PathConnectedSpace.somePath n₀ b).map hj))⟩ := by
  set P := (PathConnectedSpace.somePath m₀ a).map hi with hP
  set Q := ((PathConnectedSpace.somePath b n₀).map hj).cast h rfl with hQ
  have e : Whitney.crossingElement hi hj α β a b h = FundamentalGroup.fromPath
      ((Path.Homotopic.Quotient.mk (α.trans P)).trans
        ((Path.Homotopic.Quotient.mk Q).trans (.mk β))) := by
    refine congrArg FundamentalGroup.fromPath ?_
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc, ← hP,
      ← hQ]
  have hQ' : Path.Homotopic Q
      (((PathConnectedSpace.somePath n₀ b).map hj).symm.cast h rfl) := by
    have h₁ := (SimplyConnectedSpace.paths_homotopic (PathConnectedSpace.somePath b n₀)
      (PathConnectedSpace.somePath n₀ b).symm).map ⟨j, hj⟩
    exact h₁.pathCast h rfl
  rw [e, smul_crossing]
  exact sigma_mk_trans_symm h _ _ _ hQ'

theorem exists_const_sphere_sign [PathConnectedSpace c.total] {n r : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace n) M] [IsManifold (manifoldModel n) ∞ M]
    {j : HandleSphere (r + 3) → M}
    (hj : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (r + 2))) (manifoldModel n) ∞ j)
    (hint : ∀ y, (manifoldModel n).IsInteriorPoint (j y))
    (oS : ManifoldOrientation (EuclideanSpace ℝ (Fin (r + 2))) (HandleSphere (r + 3)))
    (nS : NormalOrientation (EuclideanSpace ℝ (Fin (r + 2))) (manifoldModel n) j)
    (G : C(HandleSphere (r + 3), PathCover x)) (τ : M → ℤˣ) (o : PathCover x → ℤˣ)
    (hτ : ∀ s₀, ∀ᶠ s in 𝓝 s₀,
      o (G s) * τ (j s) = o (G s₀) * τ (j s₀) * unitSign (chartDet (manifoldModel n) (j s₀) (j s)))
    (s s' : HandleSphere (r + 3)) :
    oS.sign s * nS.sign s * (o (G s) * τ (j s)) =
      oS.sign s' * nS.sign s' * (o (G s') * τ (j s')) := by
  have hloc : IsLocallyConstant fun s => oS.sign s * nS.sign s * (o (G s) * τ (j s)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun s₀ => ?_
    have h₁ : ∀ᶠ s in 𝓝 s₀, j s ∈ (chartAt (ManifoldHalfSpace n) (j s₀)).source :=
      hj.continuous.continuousAt.preimage_mem_nhds
        ((chartAt (ManifoldHalfSpace n) (j s₀)).open_source.mem_nhds
        (mem_chart_source (ManifoldHalfSpace n) (j s₀)))
    have h₂ : ∀ᶠ s in 𝓝 s₀, s ∈ (chartAt (EuclideanSpace ℝ (Fin (r + 2))) s₀).source :=
      (chartAt (EuclideanSpace ℝ (Fin (r + 2))) s₀).open_source.mem_nhds
        (mem_chart_source (EuclideanSpace ℝ (Fin (r + 2))) s₀)
    filter_upwards [h₁, h₂, oS.compatible s₀, nS.compatible s₀, hτ s₀] with s hs₁ hs₂ ho hn ht
    have hM : chartDet (manifoldModel n) (j s₀) (j s) ≠ 0 :=
      chartDet_ne_zero _ hs₁ (hint s)
    have hS : chartDet 𝓘(ℝ, EuclideanSpace ℝ (Fin (r + 2))) s₀ s ≠ 0 :=
      chartDet_ne_zero _ hs₂ BoundarylessManifold.isInteriorPoint
    have ho' : oS.sign s = oS.sign s₀ *
        unitSign (chartDet 𝓘(ℝ, EuclideanSpace ℝ (Fin (r + 2))) s₀ s) := by
      refine Units.ext ?_
      rw [Units.val_mul, coe_unitSign hS]
      exact ho
    have hn' : nS.sign s = nS.sign s₀ *
        unitSign (chartDet (manifoldModel n) (j s₀) (j s)) *
        unitSign (chartDet 𝓘(ℝ, EuclideanSpace ℝ (Fin (r + 2))) s₀ s) := by
      refine Units.ext ?_
      rw [Units.val_mul, Units.val_mul, coe_unitSign hS, coe_unitSign hM]
      exact hn
    have key : ∀ a b m d t : ℤˣ, a * d * (b * m * d) * (t * m) = a * b * t := by decide
    rw [ho', hn', ht]
    exact key _ _ _ _ _
  exact hloc.apply_eq_of_preconnectedSpace _ _

theorem crossingElement_swap {X M N : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [TopologicalSpace N] [SimplyConnectedSpace M] [SimplyConnectedSpace N] {i : M → X}
    {j : N → X} (hi : Continuous i) (hj : Continuous j) {x₀ : X} {m₀ : M} {n₀ : N}
    (α : Path x₀ (i m₀)) (β : Path (j n₀) x₀) (a : M) (b : N) (h : i a = j b) :
    Whitney.crossingElement hj hi β.symm α.symm b a h.symm =
      (Whitney.crossingElement hi hj α β a b h)⁻¹ := by
  have key : ∀ {u v z w : X} (e : u = z) (p₁ : Path v u) (p₂ : Path z w) (α : Path x₀ v)
      (β : Path w x₀) (p₁' : Path u v) (p₂' : Path w z), Path.Homotopic p₁' p₁.symm →
      Path.Homotopic p₂' p₂.symm →
      (FundamentalGroup.fromPath (.mk (β.symm.trans (p₂'.trans
          ((p₁'.cast e.symm rfl).trans α.symm)))) : FundamentalGroup X x₀) =
        (FundamentalGroup.fromPath (.mk (α.trans (p₁.trans
          ((p₂.cast e rfl).trans β)))))⁻¹ := by
    intro u v z w e p₁ p₂ α β p₁' p₂' h₁ h₂
    subst e
    refine congrArg FundamentalGroup.fromPath ?_
    change Path.Homotopic.Quotient.mk (β.symm.trans (p₂'.trans (p₁'.trans α.symm))) =
      (Path.Homotopic.Quotient.mk (α.trans (p₁.trans (p₂.trans β)))).symm
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq.mpr h₁,
      Path.Homotopic.Quotient.eq.mpr h₂, Path.Homotopic.Quotient.mk_symm, quotient_symm_comp,
      Path.Homotopic.Quotient.trans_assoc]
  refine key h _ ((PathConnectedSpace.somePath b n₀).map hj) α β
    ((PathConnectedSpace.somePath a m₀).map hi) _ ?_ ?_
  · exact (SimplyConnectedSpace.paths_homotopic (PathConnectedSpace.somePath a m₀)
      (PathConnectedSpace.somePath m₀ a).symm).map ⟨i, hi⟩
  · exact (SimplyConnectedSpace.paths_homotopic (PathConnectedSpace.somePath n₀ b)
      (PathConnectedSpace.somePath b n₀).symm).map ⟨j, hj⟩

theorem simplyConnectedSpace_handleSphere (r : ℕ) : SimplyConnectedSpace (HandleSphere (r + 3)) :=
  have : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (r + 3))) 1) :=
    Whitney.pathConnectedSpace_handleSphere (r + 1)
  simplyConnectedSpace_sphere (by rw [finrank_euclideanSpace_fin]; omega)

def Marking.reverse {α β q₀ : ℕ} {f : c.MorseFunction} {ξ : f.GradientLikeField}
    (m : Marking ξ (q₀ + 1) s α β x)
    (oB : Fin β → ManifoldOrientation (EuclideanSpace ℝ (Fin (s + 3))) (HandleSphere (s + 4)))
    (nA : ∀ i, NormalOrientation (EuclideanSpace ℝ (Fin (q₀ + 3))) (manifoldModel (k + 1))
      (m.sphere i)) :
    Marking ξ.reverse (s + 1) q₀ β α x where
  dim_eq := by
    have := m.dim_eq
    omega
  value := 1 - m.value
  value_pos := sub_pos.2 m.value_lt_one
  value_lt_one := sub_lt_self _ m.value_pos
  level :=
    { manifold := m.level.manifold
      incl := m.level.incl
      isSmoothEmbedding := m.level.isSmoothEmbedding
      range_eq := by
        refine m.level.range_eq.trans (Set.ext fun z => ?_)
        change f z = m.value ↔ 1 - f z = 1 - m.value
        exact sub_right_inj.symm }
  low := m.high
  low_injective := m.high_injective
  range_low := by
    have := m.dim_eq
    rw [ξ.criticalOfIndex_reverse (by omega), m.range_high]
    exact congrArg _ (by omega)
  high := m.low
  high_injective := m.low_injective
  range_high := by
    have := m.dim_eq
    rw [ξ.criticalOfIndex_reverse (by omega), m.range_low]
    exact congrArg _ (by omega)
  apply_low_lt i := sub_lt_sub_left (m.lt_apply_high i) 1
  lt_apply_high j := sub_lt_sub_left (m.apply_low_lt j) 1
  model := (ContinuousLinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin (s + 3)))
    (EuclideanSpace ℝ (Fin (q₀ + 3)))).trans m.model
  sphere := m.belt
  isSmoothEmbedding_sphere := m.isSmoothEmbedding_belt
  range_sphere j := by
    rw [ξ.leftHandSet_reverse]
    exact m.range_belt j
  sphere_interior := m.belt_interior
  belt := m.sphere
  isSmoothEmbedding_belt := m.isSmoothEmbedding_sphere
  range_belt i := by
    rw [ξ.rightHandSet_reverse]
    exact m.range_sphere i
  belt_interior := m.sphere_interior
  isTransverse j i a b h z := by
    obtain ⟨v, hv⟩ := m.isTransverse i j b a h.symm z
    exact ⟨(v.2, v.1), (add_comm _ _).trans hv⟩
  orient := oB
  normal := nA
  spherePoint := m.beltPoint
  beltPoint := m.spherePoint
  arc j := (m.arc' j).symm
  arc' i := (m.arc i).symm

def antiTranspose {R m n : Type*} [Add R] (σ : R ≃+ R) (A : Matrix m n R) : Matrix n m R :=
  Matrix.of fun i j => σ (A j i)

theorem antiTranspose_mul {R l m n : Type*} [Ring R] [Fintype m] (σ : R ≃+ R)
    (hmul : ∀ a b, σ (a * b) = σ b * σ a) (A : Matrix l m R) (B : Matrix m n R) :
    antiTranspose σ (A * B) = antiTranspose σ B * antiTranspose σ A := by
  ext1 i j
  simp only [antiTranspose, Matrix.of_apply, Matrix.mul_apply, map_sum, hmul]

theorem antiTranspose_diagonal {R n : Type*} [Ring R] [DecidableEq n] (σ : R ≃+ R)
    (hone : σ 1 = 1) (v : n → ℤˣ) :
    antiTranspose σ (diagonal fun i => ((v i : ℤ) : R)) = diagonal fun i => ((v i : ℤ) : R) := by
  ext1 i j
  simp only [antiTranspose, Matrix.of_apply]
  by_cases h : i = j
  · subst h
    rw [diagonal_apply_eq, ← zsmul_one, map_zsmul, hone]
  · rw [diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h), map_zero]

theorem exists_rightInverse_of_anti {R α β : Type*} [Ring R] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (σ : R ≃+ R) (hmul : ∀ a b, σ (a * b) = σ b * σ a)
    (hone : σ 1 = 1) (hσ : ∀ a, σ (σ a) = a) (M : Matrix α β R) (M' : Matrix β α R)
    (N' : Matrix α β R) (ε : β → ℤˣ) (δ : α → ℤˣ) (hM : ∀ j i, M' j i = ε j • δ i • σ (M i j))
    (hN : N' * M' = 1) : ∃ N : Matrix β α R, M * N = 1 := by
  set D : Matrix α α R := diagonal fun i => ((δ i : ℤ) : R) with hD
  set H : Matrix β β R := diagonal fun j => ((ε j : ℤ) : R) with hH
  have hDD : D * D = 1 := by
    rw [hD, diagonal_mul_diagonal, ← diagonal_one]
    refine congrArg _ (funext fun i => ?_)
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hM' : M' = H * antiTranspose σ M * D := by
    ext1 j i
    rw [hD, hH, mul_diagonal, diagonal_mul]
    change M' j i = ((ε j : ℤ) : R) * σ (M i j) * ((δ i : ℤ) : R)
    rw [hM, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul,
      (Int.cast_commute (δ i : ℤ) (σ (M i j))).eq, mul_assoc]
  have h₁ : D * M * H * antiTranspose σ N' = 1 := by
    have h := congrArg (antiTranspose σ) hN
    have h1 : antiTranspose σ (1 : Matrix α α R) = 1 := by
      rw [← diagonal_one]
      simpa using antiTranspose_diagonal σ hone (1 : α → ℤˣ)
    have h2 : antiTranspose σ (antiTranspose σ M) = M := by
      ext1 i j
      exact hσ (M i j)
    rw [antiTranspose_mul σ hmul, hM', antiTranspose_mul σ hmul, antiTranspose_mul σ hmul, h2, hD,
      antiTranspose_diagonal σ hone, hH, antiTranspose_diagonal σ hone, h1, ← hD, ← hH] at h
    simpa only [Matrix.mul_assoc] using h
  refine ⟨H * antiTranspose σ N' * D, ?_⟩
  have h₂ := congrArg (fun A => D * A * D) h₁
  simp only [Matrix.mul_one, hDD] at h₂
  simp only [Matrix.mul_assoc] at h₂ ⊢
  rwa [← Matrix.mul_assoc D D, hDD, Matrix.one_mul] at h₂

end Novikov.SmoothCobordism.Slide
