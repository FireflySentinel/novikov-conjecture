module

public import Novikov.HomotopySphere.EvenSurgery.Closing.CollarNormal
public import Novikov.HomotopySphere.EvenSurgery.Closing.Surgery
public import Novikov.HomotopySphere.EvenSurgery.Closing.TransportCobordism
public import Novikov.HomotopySphere.Collar

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery.Closing

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization HandleSphere
  IsSmoothOpenEmbedding)
open WallSurgery.Normal (ProjectionBundle StableFraming NormalMap)

theorem exists_framing_of_stably {n s t : ℕ} {H : Type} [TopologicalSpace H]
    {J : ModelWithCorners ℝ (Fin (n + 1) → ℝ) H} {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold J ∞ M] [TopologicalSpace M'] [ChartedSpace H M']
    [IsManifold J ∞ M'] {η : ProjectionBundle M} {η' : ProjectionBundle M'} (hr : η.rank = 0)
    {i : HandleSphere (n + 1) → M} {N : (u : HandleSphere (n + 1)) → TangentSpace J (i u)}
    (hT : IsTransverse i N) {i' : HandleSphere (n + 1) → M'}
    {N' : (u : HandleSphere (n + 1)) → TangentSpace J (i' u)}
    (A : StableFraming J η s) (A₁ : StableFraming J η t) (A₂ : StableFraming J η' t)
    (hA : A.StablyHomotopic A₁)
    (h : MatrixHomotopic (boundaryMatrix A₁ i N) (boundaryMatrix A₂ i' N')) :
    ∃ (j : ℕ) (F' : StableFraming J η' (s + j)),
      MatrixEquivalent (boundaryMatrix F' i' N')
        (fun u => castMatrix (Nat.add_assoc (n + 1) s j)
          (stabMatrix (boundaryMatrix A i N u) j)) := by
  obtain ⟨a, b, e, hom⟩ := hA
  have key : ∀ (d : ℕ) (e : s + a = d) (B₁ : StableFraming J η d) (B₂ : StableFraming J η' d),
      (e ▸ A.stabilize a).Homotopic B₁ →
      MatrixHomotopic (boundaryMatrix B₁ i N) (boundaryMatrix B₂ i' N') →
      ∃ F' : StableFraming J η' (s + a),
        MatrixHomotopic (boundaryMatrix (A.stabilize a) i N) (boundaryMatrix F' i' N') := by
    rintro d rfl B₁ B₂ hom h
    exact ⟨B₂, (matrixHomotopic_boundaryMatrix_of_homotopic hom hr hT).trans h⟩
  have h' : MatrixHomotopic (boundaryMatrix (A₁.stabilize b) i N)
      (boundaryMatrix (A₂.stabilize b) i' N') := by
    rw [boundaryMatrix_stabilize_eq, boundaryMatrix_stabilize_eq]
    exact (h.stab b).cast (Nat.add_assoc (n + 1) t b)
  obtain ⟨F', H⟩ := key _ e _ _ hom h'
  rw [boundaryMatrix_stabilize_eq] at H
  exact ⟨a, F', H.symm.equivalent⟩

theorem exists_connected_framed (n m s : ℕ) (hm : 1 ≤ m) (h2m : 2 * m ≤ n + 1) (hn : 1 ≤ n)
    (S : OrientedHomotopySphere.{0} n)
    (e : S.space ≃ₘ⟮closedModel n, 𝓡 n⟯ HandleSphere (n + 1))
    (V : CompactManifold.{0} (manifoldModel (n + 1))) [ConnectedSpace V]
    (β : BoundaryParametrization S.toCompactManifold V)
    (F : StableFraming (manifoldModel (n + 1)) (nullBundle V) s)
    (κ : S.space × EuclideanHalfSpace 1 → V)
    (hκ : IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) κ)
    (hκ0 : ∀ x, κ (x, halfLine 0 le_rfl) = β.toFun x) :
    ∃ (V' : CompactManifold.{0} (manifoldModel (n + 1)))
      (β' : BoundaryParametrization S.toCompactManifold V')
      (κ' : S.space × EuclideanHalfSpace 1 → V'),
      IsParallelizable V' ∧ OddSurgery.IsConnectedBelow m V' ∧
      IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) κ' ∧
      (∀ x, κ' (x, halfLine 0 le_rfl) = β'.toFun x) ∧
      ∃ (j : ℕ) (F' : StableFraming (manifoldModel (n + 1)) (nullBundle V') (s + j)),
        MatrixEquivalent (boundaryMatrix F' (fun u => β'.toFun (e.symm u)) (collarNormal e β' κ'))
          (fun u => castMatrix (Nat.add_assoc (n + 1) s j)
            (stabMatrix (boundaryMatrix F (fun u => β.toFun (e.symm u)) (collarNormal e β κ) u)
              j)) := by
  let ξ := nullBundle PUnit.{1}
  let P : NormalMap.{0} ξ (n + 1) := ⟨V, ContinuousMap.const V PUnit.unit, s, F⟩
  obtain ⟨P', ⟨B₁, c, ⟨G⟩⟩, hconn⟩ :=
    WallSurgery.Normal.exists_normalBordant_isConnectedMap P (d := m) h2m
  have connected : OddSurgery.IsConnectedBelow m P'.manifold :=
    isConnectedBelow_of_isConnectedMap P'.map hm hconn
  obtain ⟨φ, hφ⟩ := exists_diffeomorph_of_boundaryParametrization β c.boundary₀
  let β' : BoundaryParametrization S.toCompactManifold P'.manifold :=
    { toFun := c.boundary₁ ∘ φ
      isSmoothEmbedding := SmoothCobordism.isSmoothEmbedding_comp_diffeomorph φ
        c.boundary₁.isSmoothEmbedding
      range_eq := by
        rw [← c.boundary₁.range_eq]
        exact φ.surjective.range_comp _ }
  have : PathConnectedSpace P'.manifold := connected.1
  have : Nonempty S.space := by
    obtain ⟨x⟩ := (inferInstance : Nonempty V)
    have := S.pathConnectedSpace hn
    exact PathConnectedSpace.nonempty
  have : Nonempty S.toCompactManifold := this
  have parallel : IsParallelizable P'.manifold :=
    isParallelizable_of_stableFraming hn β' (ξ.pullback P'.map) rfl rfl P'.framing
  obtain ⟨κ', hκ', hκ0'⟩ := HomotopySphere.exists_collar (M := S.toCompactManifold)
    (W := P'.manifold) (i := β'.toFun) β'.isSmoothEmbedding β'.range_eq.subset
  obtain ⟨F₁, hF₁, hsh⟩ := G.restrict_lower
  obtain ⟨F₂, hF₂, -⟩ := G.restrict_upper
  have core := matrixHomotopic_of_cobordism e c β β' φ (ξ := ξ) (ψ := G.map) G.framing rfl rfl
    hφ (fun _ => rfl) κ hκ hκ0 κ' hκ' hκ0' G.inward G.isInwardNormal_inward G.inward'
    G.isInwardNormal_inward' F₁ hF₁ F₂ hF₂
  obtain ⟨j, F', H⟩ := exists_framing_of_stably (η := ξ.pullback P.map) rfl
    (isTransverse_collarNormal e β κ hκ hκ0) F F₁ F₂ hsh core
  exact ⟨P'.manifold, β', κ', parallel, connected, hκ', hκ0', j, F', H⟩

end Novikov.HomotopySphere.EvenSurgery.Closing
