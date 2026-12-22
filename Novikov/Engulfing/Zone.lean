module

public import Novikov.Engulfing.Grid
public import Novikov.Engulfing.GeneralPosition
public import Novikov.Engulfing.Motion
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Analysis.Convex.Caratheodory

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module
open scoped Manifold ContDiff

namespace Novikov.Engulfing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

def pieceImage (p : M × Finset E) : Set M :=
  (chartAt E p.1).symm '' convexHull ℝ (p.2 : Set E)

def PieceValid (p : M × Finset E) : Prop :=
  convexHull ℝ (p.2 : Set E) ⊆ (chartAt E p.1).target ∧ p.2.card + 2 ≤ finrank ℝ E

def PiecesCompatible (A : Set (M × Finset E)) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, Disjoint (pieceImage p) (pieceImage q) ∨ p.1 = q.1

def IsSink (V C : Set M) : Prop :=
  ∃ D : ℝ → M → M, Continuous (uncurry D) ∧ (∀ x, D 0 x = x) ∧ (∀ x, D 1 x ∈ V) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, D s x ∈ V) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, D s x ∈ C → x ∈ C

omit [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem IsSink.conj {V C : Set M} (h : IsSink V C) (e : M ≃ₜ M) : IsSink (e '' V) (e '' C) := by
  obtain ⟨D, Dc, D0, D1, DV, DC⟩ := h
  refine ⟨fun s x => e (D s (e.symm x)), ?_, fun x => ?_, fun x => ?_, ?_, ?_⟩
  · exact e.continuous.comp (Dc.comp (continuous_fst.prodMk (e.symm.continuous.comp
      continuous_snd)))
  · simp only [D0, Homeomorph.apply_symm_apply]
  · exact mem_image_of_mem e (D1 _)
  · rintro s hs _ ⟨y, hy, rfl⟩
    exact mem_image_of_mem e (by rw [e.symm_apply_apply]; exact DV s hs y hy)
  · rintro s hs x ⟨c, hc, he⟩
    have h1 := DC s hs (e.symm x) (e.injective he ▸ hc)
    exact ⟨_, h1, e.apply_symm_apply x⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem IsSink.image {V C : Set M} (h : IsSink V C) (F : Motion 𝓘(ℝ, E) M) (hF : F.Fixes C) :
    IsSink (F.homeomorph '' V) C := by
  have e : F.homeomorph '' C = C :=
    (image_congr fun x hx => hF.homeomorph_apply hx).trans (image_id' C)
  have h' := h.conj F.homeomorph
  rwa [e] at h'

def IsFixedOn (A : Set (M × Finset E)) {d : ℕ} (Λ : (Fin d → ℝ) → M)
    (r : ℕ × Finset (Fin d → ℤ)) : Prop :=
  0 < r.1 ∧ IsMeshSimplex r.1 r.2 ∧ ∃ p ∈ A, ∃ a : (Fin d → ℤ) → E,
    (∀ z ∈ r.2, a z ∈ convexHull ℝ (p.2 : Set E)) ∧
      ∀ y ∈ gridSimplex r.1 r.2, Λ y = (chartAt E p.1).symm (gridInterp a ((r.1 : ℝ) • y))

structure Patch (M : Type*) where
  dim : ℕ
  map : (Fin dim → ℝ) → M
  fixed : Finset (ℕ × Finset (Fin dim → ℤ))

def Patch.Admissible (P : Patch M) (A : Set (M × Finset E)) (V : Set M) : Prop :=
  P.dim + 3 ≤ finrank ℝ E ∧ ContinuousOn P.map (orderedSimplex P.dim) ∧
    MapsTo P.map (orderedSimplex P.dim) V ∧ ∀ r ∈ P.fixed, IsFixedOn A P.map r

def Patch.Follows (P : Patch M) (V : Set M) (Λ : (Fin P.dim → ℝ) → M) (ε : ℝ) : Prop :=
  ContinuousOn Λ (orderedSimplex P.dim) ∧ MapsTo Λ (orderedSimplex P.dim) V ∧
    (∀ y ∈ orderedSimplex P.dim, dist (Λ y) (P.map y) < ε) ∧
      ∀ r ∈ P.fixed, EqOn Λ P.map (gridSimplex r.1 r.2)

variable (E M) in
def Engulfs (𝔐 : Motion 𝓘(ℝ, E) M → Prop) (k : ℕ) : Prop :=
  ∀ V C : Set M, IsOpen V → IsClosed C → C ⊆ V → IsSink V C →
  ∀ A N : Finset (M × Finset E), (∀ p, p ∈ A ∨ p ∈ N → PieceValid p) →
  PiecesCompatible ((A : Set (M × Finset E)) ∪ N) → (∀ p ∈ A, pieceImage p ⊆ V) →
  (∀ p ∈ N, p.2.card ≤ k) →
  ∀ (ι : Type) [Finite ι] (P : ι → Patch M), (∀ i, (P i).Admissible (A : Set (M × Finset E)) V) →
  ∀ ε > (0 : ℝ), ∃ h : Motion 𝓘(ℝ, E) M, 𝔐 h ∧ h.Fixes C ∧
    (∀ p, p ∈ A ∨ p ∈ N → pieceImage p ⊆ h.homeomorph '' V) ∧
    ∃ Λ : ∀ i, (Fin (P i).dim → ℝ) → M, ∀ i, (P i).Follows (h.homeomorph '' V) (Λ i) ε

def zoneCut (o : E) (r : ℝ) (x : E) : ℝ :=
  max 0 (min 1 ((4 / 5 * r - dist x o) / (r / 20)))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem zoneCut_nonneg (o : E) (r : ℝ) (x : E) : 0 ≤ zoneCut o r x := le_max_left _ _

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem zoneCut_le_one (o : E) (r : ℝ) (x : E) : zoneCut o r x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem zoneCut_eq_one {o : E} {r : ℝ} (hr : 0 < r) {x : E} (h : dist x o ≤ 3 / 4 * r) :
    zoneCut o r x = 1 := by
  have : 1 ≤ (4 / 5 * r - dist x o) / (r / 20) := by
    rw [one_le_div (by positivity)]
    linarith
  rw [zoneCut, min_eq_left this, max_eq_right zero_le_one]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem zoneCut_eq_zero {o : E} {r : ℝ} (hr : 0 < r) {x : E} (h : 4 / 5 * r ≤ dist x o) :
    zoneCut o r x = 0 := by
  have : (4 / 5 * r - dist x o) / (r / 20) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  rw [zoneCut, max_eq_left ((min_le_right _ _).trans this)]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem continuous_zoneCut (o : E) (r : ℝ) : Continuous (zoneCut o r) :=
  continuous_const.max (continuous_const.min
    ((continuous_const.sub (continuous_id.dist continuous_const)).div_const _))

structure ZoneModulus (c : M) (o : E) (r ε δ η : ℝ) : Prop where
  etaPos : 0 < η
  etaRadius : η ≤ r / 40
  deltaPos : 0 < δ
  deltaEpsilon : δ ≤ ε / 4
  chart : ∀ x ∈ (chartAt E c).symm '' closedBall o (9 / 10 * r), ∀ x', dist x x' ≤ δ →
    x' ∈ (chartAt E c).source ∧ dist (chartAt E c x) (chartAt E c x') < η
  inverse : ∀ a ∈ closedBall o (9 / 10 * r), ∀ b ∈ closedBall o (9 / 10 * r), dist a b < 3 * η →
    dist ((chartAt E c).symm a) ((chartAt E c).symm b) < ε / 4

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem exists_chart_modulus (c : M) (o : E) {r : ℝ} (hr : 0 < r)
    (hsub : closedBall o r ⊆ (chartAt E c).target) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ x ∈ (chartAt E c).symm '' closedBall o (9 / 10 * r), ∀ x', dist x x' ≤ δ →
      x' ∈ (chartAt E c).source ∧ dist (chartAt E c x) (chartAt E c x') < η := by
  set φ := chartAt E c with hφ
  have sub : closedBall o (9 / 10 * r) ⊆ φ.target :=
    (closedBall_subset_closedBall (by linarith)).trans hsub
  have Kc : IsCompact (φ.symm '' closedBall o (9 / 10 * r)) :=
    (isCompact_closedBall _ _).image_of_continuousOn (φ.continuousOn_symm.mono sub)
  have Ks : φ.symm '' closedBall o (9 / 10 * r) ⊆ φ.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact φ.map_target (sub hy)
  obtain ⟨δ1, δ10, h1⟩ := Kc.exists_thickening_subset_open φ.open_source Ks
  have h2 := Kc.uniformContinuousAt_of_continuousAt (r := {p : E × E | dist p.1 p.2 < η}) φ
    (fun x hx => φ.continuousAt (Ks hx)) (dist_mem_uniformity hη)
  obtain ⟨δ2, δ20, h3⟩ := Metric.mem_uniformity_dist.1 h2
  refine ⟨min δ1 δ2 / 2, by positivity, fun x hx x' hd => ?_⟩
  have m1 : min δ1 δ2 ≤ δ1 := min_le_left _ _
  have m2 : min δ1 δ2 ≤ δ2 := min_le_right _ _
  have m0 : 0 < min δ1 δ2 := lt_min δ10 δ20
  refine ⟨h1 (mem_thickening_iff.2 ⟨x, hx, by rw [dist_comm]; linarith⟩), ?_⟩
  exact h3 (show dist x x' < δ2 by linarith) hx

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem exists_symm_modulus (c : M) (o : E) {r : ℝ} (hr : 0 < r)
    (hsub : closedBall o r ⊆ (chartAt E c).target) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ a ∈ closedBall o (9 / 10 * r), ∀ b ∈ closedBall o (9 / 10 * r), dist a b < η →
      dist ((chartAt E c).symm a) ((chartAt E c).symm b) < ε := by
  have sub : closedBall o (9 / 10 * r) ⊆ (chartAt E c).target :=
    (closedBall_subset_closedBall (by linarith)).trans hsub
  have h := (isCompact_closedBall o (9 / 10 * r)).uniformContinuousOn_of_continuous
    ((chartAt E c).continuousOn_symm.mono sub)
  obtain ⟨η, η0, hη⟩ := Metric.uniformContinuousOn_iff.1 h ε hε
  exact ⟨η, η0, fun a ha b hb hab => hη a ha b hb hab⟩

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem exists_zoneModulus (c : M) (o : E) {r : ℝ} (hr : 0 < r)
    (hsub : closedBall o r ⊆ (chartAt E c).target) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ η, ZoneModulus (E := E) c o r ε δ η := by
  obtain ⟨η1, η10, h1⟩ := exists_symm_modulus c o hr hsub (show 0 < ε / 4 by positivity)
  set η := min (η1 / 3) (r / 40) with hη
  have η0 : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨δ, δ0, h2⟩ := exists_chart_modulus c o hr hsub η0
  refine ⟨min δ (ε / 4), η, η0, min_le_right _ _, lt_min δ0 (by positivity), min_le_right _ _,
    fun x hx x' hd => h2 x hx x' (hd.trans (min_le_left _ _)), fun a ha b hb hab => ?_⟩
  have : η ≤ η1 / 3 := min_le_left _ _
  exact h1 a ha b hb (by linarith)

omit [FiniteDimensional ℝ E] in
theorem gridInterp_image_gridSimplex {d m : ℕ} (hm : 0 < m) {ρ : Finset (Fin d → ℤ)}
    (hρ : IsGridChain ρ) (a : (Fin d → ℤ) → E) :
    (fun y => gridInterp a ((m : ℝ) • y)) '' gridSimplex m ρ =
      convexHull ℝ (a '' (ρ : Set (Fin d → ℤ))) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  apply Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact gridInterp_mem_convexHull a _ ρ (gridSupport_subset_of_mem_gridSimplex hm hρ hy)
  intro x hx
  classical
  rw [← Finset.coe_image] at hx
  have key : convexHull ℝ (a '' (ρ : Set (Fin d → ℤ))) ⊆
      (fun y => gridInterp a ((m : ℝ) • y)) '' gridSimplex m ρ := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨(m : ℝ)⁻¹ • gridPoint z, subset_convexHull ℝ _ ⟨z, hz, rfl⟩, ?_⟩
      change gridInterp a ((m : ℝ) • (m : ℝ)⁻¹ • gridPoint z) = a z
      rw [smul_inv_smul₀ hm']
      have h := gridInterp_centerMass (S := {z}) (fun u hu v hv => by
          rw [Finset.mem_singleton] at hu hv
          subst hu hv
          exact Or.inl fun _ => ⟨le_rfl, by omega⟩) a ({()} : Finset Unit) (fun _ => 1)
        (fun _ => gridPoint z) (fun _ _ => zero_le_one) (by simp)
        (fun _ _ => subset_convexHull ℝ _ ⟨z, by simp, rfl⟩)
      have h1 : hat (gridPoint z - gridPoint z) = 1 := by
        rw [sub_self]
        have e : gridGauge (0 : Fin d → ℝ) = 0 := by
          have := gridGauge_le_two_mul_norm (0 : Fin d → ℝ)
          rw [norm_zero, mul_zero] at this
          exact le_antisymm this ((norm_nonneg _).trans (norm_le_gridGauge _))
        rw [hat, e, sub_zero, max_eq_right zero_le_one]
      have h2 := hat_eq_of_chain (S := {z}) (fun u hu v hv => by
          rw [Finset.mem_singleton] at hu hv
          subst hu hv
          exact Or.inl fun _ => ⟨le_rfl, by omega⟩) (fun _ => 1) (fun _ _ => zero_le_one) (by simp)
        (Finset.mem_singleton_self z)
      have h3 : gridSupport (gridPoint z) ⊆ {z} :=
        gridSupport_subset_of_mem_convexHull (S := {z}) (fun u hu v hv => by
          rw [Finset.mem_singleton] at hu hv
          subst hu hv
          exact Or.inl fun _ => ⟨le_rfl, by omega⟩)
          (subset_convexHull ℝ _ ⟨z, by simp, rfl⟩)
      rw [gridInterp_eq_sum _ a {z} h3, Finset.sum_singleton, h1, one_smul]
    · rintro _ ⟨y1, h1, rfl⟩ _ ⟨y2, h2, rfl⟩ s t hs ht hst
      refine ⟨s • y1 + t • y2, (convex_convexHull ℝ _) h1 h2 hs ht hst, ?_⟩
      have h := gridInterp_centerMass hρ a (Finset.univ : Finset (Fin 2)) ![s, t]
        ![(m : ℝ) • y1, (m : ℝ) • y2]
        (fun j _ => by fin_cases j <;> simpa) (by simp [Fin.sum_univ_two, hst])
        (fun j _ => by
          fin_cases j
          · exact smul_mem_of_mem_gridSimplex hm h1
          · exact smul_mem_of_mem_gridSimplex hm h2)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
      change gridInterp a ((m : ℝ) • (s • y1 + t • y2)) = _
      rw [smul_add, smul_comm (m : ℝ) s, smul_comm (m : ℝ) t]
      exact h
  rw [Finset.coe_image] at hx
  exact key hx

omit [FiniteDimensional ℝ E] in
theorem gridInterp_mesh_refine {d m m' : ℕ} (hm : 0 < m) (hm' : 0 < m') (hdvd : m ∣ m')
    {ρ : Finset (Fin d → ℤ)} (hρ : IsGridChain ρ) (a b : (Fin d → ℤ) → E) {y : Fin d → ℝ}
    (hy : y ∈ gridSimplex m ρ)
    (hb : ∀ w ∈ gridSupport ((m' : ℝ) • y),
      b w = gridInterp a ((m : ℝ) • ((m' : ℝ)⁻¹ • gridPoint w))) :
    gridInterp b ((m' : ℝ) • y) = gridInterp a ((m : ℝ) • y) := by
  obtain ⟨r, rfl⟩ := hdvd
  have hr : 0 < r := Nat.pos_of_mul_pos_left hm'
  have hm'0 : ((m * r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hm'.ne'
  set s := gridSupport (((m * r : ℕ) : ℝ) • y) with hs
  have sum1 : ∑ w ∈ s, hat (((m * r : ℕ) : ℝ) • y - gridPoint w) = 1 := sum_hat_gridSupport _
  have pt : ∑ w ∈ s, hat (((m * r : ℕ) : ℝ) • y - gridPoint w) •
      ((m : ℝ) • (((m * r : ℕ) : ℝ)⁻¹ • gridPoint w)) = (m : ℝ) • y := by
    have h : ∑ w ∈ s, hat (((m * r : ℕ) : ℝ) • y - gridPoint w) • gridPoint w =
        ((m * r : ℕ) : ℝ) • y :=
      gridInterp_affine (AffineMap.id ℝ (Fin d → ℝ)) _
    simp_rw [smul_comm (hat _) (m : ℝ), smul_comm (hat _) (((m * r : ℕ) : ℝ)⁻¹)]
    rw [← Finset.smul_sum, ← Finset.smul_sum, h, inv_smul_smul₀ hm'0]
  have h := gridInterp_centerMass hρ a s (fun w => hat (((m * r : ℕ) : ℝ) • y - gridPoint w))
    (fun w => (m : ℝ) • (((m * r : ℕ) : ℝ)⁻¹ • gridPoint w)) (fun _ _ => hat_nonneg _) sum1
    (fun w hw => smul_mem_of_mem_gridSimplex hm (gridSupport_fine hm hr hρ hy hw))
  rw [pt] at h
  rw [h]
  exact Finset.sum_congr rfl fun w hw => by rw [hb w hw]

end Novikov.Engulfing
