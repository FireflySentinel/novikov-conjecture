module

public import Novikov.WallSurgery.Tori.Signature.Fundamental
public import Novikov.WallSurgery.Tori.Signature.Uniqueness
public import Novikov.WallSurgery.Tori.CobordismDegree
public import Novikov.WallSurgery.Even.Fundamental
public import Novikov.WallSurgery.Even.CoverEquivalence
public import Novikov.WallSurgery.Even.SimplexGenerator

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (CompactManifold)
open Novikov.LefschetzDuality (IsCollaredManifold localGenerator_congr
  isCollaredManifold_range_boundaryParametrization)
open _root_.Novikov.WallSurgery.Normal (NormalMap)
open _root_.Novikov.WallSurgery.Even (Cover Orientation IsOrientationChain IsFramingOrientation
  DegreeOneData simplexCoord push_sub_mem_of_sum exists_shrink sub_mem_of_homotopy
  isLocalGenerator_chart isLocalGenerator_units_smul simplexCoord_ne_zero_of_mem_boundary
  sliceSimplex)

variable {k n : ℕ} {y y' : StructureRep k n}

theorem Cobordism.exists_isFundamentalChain_of_degreeOneData (c : Cobordism y y') {N M : ℕ}
    (hN : k + 1 + n = N) (hM : M = k + n) (E : (Fin (M + 1) → ℝ) ≃L[ℝ] (Fin N → ℝ))
    (hE : ∀ v (i : Fin N) (j : Fin (M + 1)), (j : ℕ) = i → E v i = v j)
    (X : NormalMap.{0} c.data.1.bundle N) (hX : HEq X c.normalMap)
    (d : DegreeOneData (manifoldModel N) (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n)
      (targetBoundary (k + 1) n : Set (Target (k + 1) n)) X.map M E (targetChain (k + 1) n M))
    (hf : IsFramingOrientation (targetCover (k + 1) n) X.framing d.orientation) :
    ∃ z, c.IsFundamentalChain z := by
  subst hN hM
  obtain rfl := eq_of_heq hX
  obtain ⟨e, he⟩ : ∃ e : DegreeOneData (manifoldModel (k + 1 + n)) (1 : FreeAbelian n →* ℤˣ)
      (targetCover (k + 1) n) (targetBoundary (k + 1) n : Set (Target (k + 1) n)) c.data.2.map
      (k + n) E (targetChain (k + 1) n (k + n)),
      IsFramingOrientation (targetCover (k + 1) n) c.data.2.framing e.orientation := ⟨d, hf⟩
  have hE' : E = dimensionCongr k n :=
    ContinuousLinearEquiv.ext (funext fun v => funext fun i =>
      (hE v i (Fin.cast (Nat.add_right_comm k 1 n) i) rfl).trans rfl)
  set base := Cover.base (targetCover (k + 1) n) c.data.2.map
  refine ⟨push ℤ base (k + n + 1) e.chain, e.orientation, e.chain, he, ?_, rfl, ?_, ?_⟩
  · rw [← hE']
    exact e.isOrientationChain
  · obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 e.boundary_chain
    have hb' := _root_.Novikov.WallSurgery.Odd.push_twistRelations_eq_zero (M := c.data.2.manifold)
      (f := base) (fun _ _ => rfl) (k + n) hb
    rw [← push_boundary]
    change push ℤ base (k + n) (boundary ℤ (k + n) e.chain) ∈ _
    rw [← hab, map_add, hb', add_zero]
    exact push_supportedIn ℤ base (fun _ hx => hx) _ ha
  · obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 e.push_chain
    obtain ⟨a₁, ⟨w, rfl⟩, a₂, ha₂, rfl⟩ := Submodule.mem_sup.1 ha
    have hb' := _root_.Novikov.WallSurgery.Odd.push_twistRelations_eq_zero
      (E := (targetCover (k + 1) n).space) (f := (targetCover (k + 1) n).proj)
      (fun g x => (targetCover (k + 1) n).proj_smul g x) (k + n + 1) hb
    have hcomm : (targetCover (k + 1) n).proj.comp
        (Cover.map (targetCover (k + 1) n) c.data.2.map) = c.data.2.map.comp base :=
      ContinuousMap.ext fun x => x.2.symm
    have h := congrArg (push ℤ (targetCover (k + 1) n).proj (k + n + 1)) hab
    rw [map_add, map_add, hb', add_zero, map_sub, push_comp, hcomm, ← push_comp,
      push_boundary] at h
    refine Submodule.mem_sup.2 ⟨_, ⟨_, rfl⟩, _, ?_, h⟩
    exact push_supportedIn ℤ (targetCover (k + 1) n).proj (fun _ hx => hx) _ ha₂

theorem Cobordism.exists_isFundamentalChain (h : 5 ≤ k + n) (he : Even (k + n))
    (c : Cobordism y y') : ∃ z, c.IsFundamentalChain z := by
  obtain ⟨j, hj⟩ := he
  have hN : k + 1 + n = 2 * j + 1 := by omega
  obtain ⟨e, hf⟩ := c.exists_degreeOneData h hN
  exact c.exists_isFundamentalChain_of_degreeOneData hN (by omega : 2 * j = k + n)
    (ContinuousLinearEquiv.refl ℝ (Fin (2 * j + 1) → ℝ))
    (fun v _ _ hij => congrArg v (Fin.ext hij.symm)) _ (eqRec_heq _ _) e hf

theorem Cobordism.exists_local_simplex (c : Cobordism y y')
    {o : Orientation (manifoldModel (k + 1 + n)) (1 : FreeAbelian n →* ℤˣ)
      (targetCover (k + 1) n) c.data.2.map}
    {l : Chains ℤ (Cover (targetCover (k + 1) n) c.data.2.map) (k + n + 1)}
    (hl : IsOrientationChain (manifoldModel (k + 1 + n)) o (dimensionCongr k n) l)
    (hb : boundary ℤ (k + n) (push ℤ (Cover.base (targetCover (k + 1) n) c.data.2.map)
      (k + n + 1) l) ∈ supportedIn ℤ c.boundarySet (k + n))
    (x : Cover (targetCover (k + 1) n) c.data.2.map) (hx : x.1.1 ∉ c.boundarySet) :
    ∃ μ : C(Simplex (k + n + 1), c.data.2.manifold), ∃ r : ℝ, 0 < r ∧
      (∀ a, μ a ∈ (chartAt (ManifoldHalfSpace (k + 1 + n)) x.1.1).source ∧
        extChartAt (manifoldModel (k + 1 + n)) x.1.1 (μ a) =
          extChartAt (manifoldModel (k + 1 + n)) x.1.1 x.1.1 +
            r • dimensionCongr k n (simplexCoord (k + n + 1) a)) ∧
      push ℤ (Cover.base (targetCover (k + 1) n) c.data.2.map) (k + n + 1) l -
          (o.sign x : ℤ) • generator μ ∈
        LinearMap.range (boundary ℤ (k + n + 1)) ⊔
          supportedIn ℤ ({x.1.1}ᶜ : Set c.data.2.manifold) (k + n + 1) := by
  have hx' : (manifoldModel (k + 1 + n)).IsInteriorPoint x.1.1 :=
    ((manifoldModel (k + 1 + n)).isInteriorPoint_or_isBoundaryPoint x.1.1).resolve_right hx
  obtain ⟨τ, ⟨r, hr, hτ⟩, h0, hsum⟩ := hl x hx'
  set base := Cover.base (targetCover (k + 1) n) c.data.2.map
  have hzero : ∀ a, base (τ a) = x.1.1 → simplexCoord (k + n + 1) a = 0 := by
    intro a e
    have h' := (hτ a).2
    rw [show (τ a).1.1 = x.1.1 from e, left_eq_add, smul_eq_zero] at h'
    exact (dimensionCongr k n).map_eq_zero_iff.1 (h'.resolve_left hr.ne')
  refine ⟨base.comp τ, r, hr, hτ, ?_⟩
  refine push_sub_mem_of_sum
    (_root_.Novikov.WallSurgery.Even.Cover.isQuotientCoveringMap_base _ _) l τ x (o.sign x)
    ?_ (fun a e => h0 a (hzero a e)) ?_ ?_
  · exact (Subcomplex.projection_mem_cycles _).2 ((mem_supportedIn _).2
      (((mem_supportedIn _).1 hb).trans (subset_compl_singleton_iff.2 hx)))
  · refine (Subcomplex.projection_mem_cycles _).2 ?_
    change boundary ℤ (k + n) (generator (base.comp τ)) ∈ _
    rw [boundary_generator]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (generator_mem_supported fun b e => simplexCoord_ne_zero_of_mem_boundary
        (OAI.Topology.HomotopyGroup.SimplexBoundary.facet_mem_boundary i b) (hzero _ e))
  · filter_upwards [hsum] with S hS
    simpa only [MonoidHom.one_apply, Units.val_one, one_smul] using hS

theorem generator_sub_mem_of_chart {M E H : Type*} [TopologicalSpace M] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] (J : ModelWithCorners ℝ E H) [ChartedSpace H M]
    {m : ℕ} (e : (Fin (m + 1) → ℝ) ≃L[ℝ] E) {x : M} (μ μ' : C(Simplex (m + 1), M)) {r r' : ℝ}
    (hr : 0 < r) (hr' : 0 < r')
    (hμ : ∀ a, μ a ∈ (chartAt H x).source ∧
      extChartAt J x (μ a) = extChartAt J x x + r • e (simplexCoord (m + 1) a))
    (hμ' : ∀ a, μ' a ∈ (chartAt H x).source ∧
      extChartAt J x (μ' a) = extChartAt J x x + r' • e (simplexCoord (m + 1) a)) :
    generator μ - generator μ' ∈
      LinearMap.range (boundary ℤ (m + 1)) ⊔ supportedIn ℤ ({x}ᶜ : Set M) (m + 1) := by
  wlog h : r' ≤ r generalizing μ μ' r r' with H₀
  · rw [← neg_sub]
    exact neg_mem (H₀ μ' μ hr' hr hμ' hμ (le_of_not_ge h))
  have hd0 : 0 < r' / r := div_pos hr' hr
  have hd1 : r' / r ≤ 1 := (div_le_one hr).2 h
  obtain ⟨S, hS0, hS⟩ := exists_shrink (m + 1) (r' / r) hd0.le hd1
  have e0 : (μ.comp S).comp (sliceSimplex 0 (m + 1)) = μ :=
    ContinuousMap.ext fun a => congrArg μ (hS0 a)
  have e1 : (μ.comp S).comp (sliceSimplex 1 (m + 1)) = μ' := by
    refine ContinuousMap.ext fun a => ?_
    have h₁ := hμ (S (1, a))
    refine (extChartAt J x).injOn (by rw [extChartAt_source]; exact h₁.1)
      (by rw [extChartAt_source]; exact (hμ' a).1) ?_
    change extChartAt J x (μ (S (1, a))) = extChartAt J x (μ' a)
    rw [h₁.2, (hμ' a).2, hS, Set.Icc.coe_one, one_mul, sub_sub_cancel, map_smul, smul_smul,
      mul_div_cancel₀ _ hr.ne']
  have key := sub_mem_of_homotopy (μ.comp S) (A := ({x}ᶜ : Set M)) fun t a ha hx => by
    have hs : 0 < 1 - (t : ℝ) * (1 - r' / r) := by
      have h0 := t.2.1
      have h1 := t.2.2
      nlinarith
    have hx' : extChartAt J x (μ (S (t, a))) = extChartAt J x x := congrArg _ hx
    rw [(hμ _).2, hS, map_smul, smul_smul, add_eq_left, smul_eq_zero] at hx'
    rcases hx' with h' | h'
    · exact (mul_pos hr hs).ne' h'
    · exact simplexCoord_ne_zero_of_mem_boundary ha (e.map_eq_zero_iff.1 h')
  rwa [e0, e1] at key

theorem isCollaredManifold_boundary_of_eq {N m : ℕ} (hN : N = m + 1)
    (M : CompactManifold.{0} (manifoldModel N)) :
    IsCollaredManifold m ((manifoldModel N).boundary M) := by
  subst hN
  obtain ⟨B, ⟨β⟩⟩ := _root_.Novikov.WallSurgery.Normal.exists_boundaryManifold M
  rw [← β.range_eq]
  exact isCollaredManifold_range_boundaryParametrization β

theorem Cobordism.IsFundamentalChain.isFundamentalChain {c : Cobordism y y'}
    {z : Chains ℤ c.data.2.manifold (k + n + 1)} (h : 1 ≤ k + n) (hz : c.IsFundamentalChain z) :
    Novikov.LefschetzDuality.IsFundamentalChain c.boundarySet (k + n) z := by
  obtain ⟨o, l, -, hl, rfl, hb, -⟩ := hz
  refine ⟨hb, fun x hx => ?_⟩
  obtain ⟨x, rfl⟩ := (_root_.Novikov.WallSurgery.Even.Cover.isQuotientCoveringMap_base
    (targetCover (k + 1) n) c.data.2.map).surjective x
  obtain ⟨μ, r, hr, hμ, hsub⟩ := c.exists_local_simplex hl hb x hx
  have hx' : (manifoldModel (k + 1 + n)).IsInteriorPoint x.1.1 :=
    ((manifoldModel (k + 1 + n)).isInteriorPoint_or_isBoundaryPoint x.1.1).resolve_right hx
  exact localGenerator_congr hsub (isLocalGenerator_units_smul _
    (isLocalGenerator_chart (manifoldModel (k + 1 + n)) h (dimensionCongr k n) hx' μ hr hμ))

theorem Cobordism.IsFundamentalChain.sub_mem {c : Cobordism y y'}
    {z z' : Chains ℤ c.data.2.manifold (k + n + 1)} (hz : c.IsFundamentalChain z)
    (hz' : c.IsFundamentalChain z') :
    z - z' ∈ LinearMap.range (boundary ℤ (k + n + 1)) ⊔
      supportedIn ℤ c.boundarySet (k + n + 1) := by
  obtain ⟨o, l, hf, hl, hzl, hb, hp⟩ := hz
  obtain ⟨o', l', hf', hl', hzl', hb', hp'⟩ := hz'
  obtain ⟨δ, hδ⟩ := exists_orientation_unit c.data.2.framing hf hf'
  have hδδ : (δ : ℤ) * δ = 1 := congrArg Units.val (Int.units_mul_self δ)
  have h₁ : z - (δ : ℤ) • z' ∈ LinearMap.range (boundary ℤ (k + n + 1)) ⊔
      supportedIn ℤ c.boundarySet (k + n + 1) := by
    refine mem_boundary_sup_of_forall_local
      (isCollaredManifold_boundary_of_eq (by omega : k + 1 + n = k + n + 1) c.data.2.manifold)
      _ ?_ fun x hx => ?_
    · rw [map_sub, map_zsmul]
      exact _root_.sub_mem hb (Submodule.smul_mem _ _ hb')
    · obtain ⟨x, rfl⟩ := (_root_.Novikov.WallSurgery.Even.Cover.isQuotientCoveringMap_base
        (targetCover (k + 1) n) c.data.2.map).surjective x
      obtain ⟨μ, r, hr, hμ, h⟩ := c.exists_local_simplex hl (hzl ▸ hb) x hx
      obtain ⟨μ', r', hr', hμ', h'⟩ := c.exists_local_simplex hl' (hzl' ▸ hb') x hx
      have hg := generator_sub_mem_of_chart (manifoldModel (k + 1 + n)) (dimensionCongr k n)
        μ μ' hr hr' hμ hμ'
      rw [← hzl] at h
      rw [← hzl', hδ x, Units.val_mul] at h'
      have e : z - (δ : ℤ) • z' = (z - (o.sign x : ℤ) • generator μ) -
          (δ : ℤ) • (z' - ((δ : ℤ) * (o.sign x : ℤ)) • generator μ') +
          (o.sign x : ℤ) • (generator μ - generator μ') := by
        rw [smul_sub (δ : ℤ), smul_smul, ← mul_assoc, hδδ, one_mul, smul_sub]
        abel
      rw [e]
      exact add_mem (_root_.sub_mem h (Submodule.smul_mem _ _ h')) (Submodule.smul_mem _ _ hg)
  have h₂ : push ℤ c.data.2.map (k + n + 1) (z - (δ : ℤ) • z') ∈
      LinearMap.range (boundary ℤ (k + n + 1)) ⊔
        supportedIn ℤ (targetBoundary (k + 1) n : Set (Target (k + 1) n)) (k + n + 1) := by
    obtain ⟨a, ⟨w, rfl⟩, s, hs, e⟩ := Submodule.mem_sup.1 h₁
    rw [← e, map_add, push_boundary]
    exact Submodule.add_mem_sup ⟨_, rfl⟩
      (push_supportedIn ℤ c.data.2.map (fun x hx => c.data.2.norm_map x hx) _ hs)
  have h₃ : (1 - (δ : ℤ)) • push ℤ (targetCover (k + 1) n).proj (k + n + 1)
      (targetChain (k + 1) n (k + n)) ∈ LinearMap.range (boundary ℤ (k + n + 1)) ⊔
        supportedIn ℤ (targetBoundary (k + 1) n : Set (Target (k + 1) n)) (k + n + 1) := by
    have h := add_mem (_root_.sub_mem h₂ hp) (Submodule.smul_mem _ (δ : ℤ) hp')
    rw [map_sub, map_zsmul] at h
    convert h using 1
    rw [sub_smul, one_smul, smul_sub]
    abel
  rcases Int.units_eq_one_or δ with rfl | rfl
  · rwa [Units.val_one, one_smul] at h₁
  · rw [Units.val_neg, Units.val_one, sub_neg_eq_add, one_add_one_eq_two] at h₃
    exact (two_zsmul_targetChain_notMem (Nat.succ_pos k)
      (by omega : k + n + 1 = k + 1 + n) h₃).elim

end Novikov.WallSurgery.Tori
