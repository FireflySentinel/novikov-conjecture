module

public import Novikov.HomotopySphere.EvenSurgery.Filling
public import Novikov.HomotopySphere.EvenSurgery.Closing.Surgery
public import Novikov.HomotopySphere.RelativeFundamentalChain

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.Analysis
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization)
open LefschetzDuality (compactCocycles compactClass capAt intCast coboundary IsLocalGenerator)

universe u

variable {n k : ℕ}

theorem exists_isFundamentalChain (hk : 2 ≤ k) (h : k + k = n + 1)
    (M : OrientedHomotopySphere.{u} n) (V : CompactManifold.{u} (manifoldModel (n + 1)))
    (β : BoundaryParametrization M.toCompactManifold V) [SimplyConnectedSpace V]
    (hV : ∀ i, 0 < i → i < k → Subsingleton (Homology ℤ V i)) :
    ∃ z, IsFundamentalChain M β z := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : Nonempty M.space := by
    obtain ⟨e⟩ := M.homotopyEquivSphere
    exact ⟨e.invFun ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.2 (by simp)⟩⟩
  have : Nonempty M.toCompactManifold := this
  obtain ⟨z₀, hz₀⟩ := exists_relativeFundamentalChain β
  have hβ : Continuous fun x => β x := β.isSmoothEmbedding.isEmbedding.continuous
  let βc : C(M.space, V) := ⟨fun x => β x, hβ⟩
  set A := range β.toFun with hAdef
  have hcol : LefschetzDuality.IsCollaredManifold (m + 1) A :=
    LefschetzDuality.isCollaredManifold_range_boundaryParametrization β
  let ψ : M.space ≃ₜ A := β.isSmoothEmbedding.isEmbedding.toHomeomorph
  have : PathConnectedSpace A := by
    have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1) :=
      isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
        (by
          rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
          exact_mod_cast (by omega : 1 < m + 1 + 1)) 0 zero_le_one)
    have : PathConnectedSpace M.space := by
      obtain ⟨e⟩ := M.homotopyEquivSphere
      refine ⟨this.nonempty.map e.invFun, fun x y => ?_⟩
      obtain ⟨H⟩ := e.left_inv
      have back (w : M.space) : Joined (e.invFun (e.toFun w)) w :=
        ⟨⟨⟨fun t => H (t, w), H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
          H.apply_zero w, H.apply_one w⟩⟩
      exact (back x).symm.trans (((PathConnectedSpace.joined (e.toFun x) (e.toFun y)).map
        e.invFun.continuous).trans (back y))
    exact ψ.surjective.pathConnectedSpace ψ.continuous
  have : LocallyPathConnectedSpace (ManifoldHalfSpace (m + 1 + 1)) := by
    have h : Convex ℝ {v : Fin (m + 1 + 1) → ℝ | ∀ i : Fin (m + 1 + 1), i.val = 0 → 0 ≤ v i} :=
      fun x hx y hy s t hs ht _ i hi =>
        add_nonneg (mul_nonneg hs (hx i hi)) (mul_nonneg ht (hy i hi))
    exact h.locallyPathConnectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (ManifoldHalfSpace (m + 1 + 1)) V
  have hHA : ∀ i, 0 < i → i < m + 1 → Subsingleton (Homology ℤ A i) := fun i h0 hi => by
    have := subsingleton_homology_of_homotopySphere M h0 hi
    have hinj := injective_homology_of_homeomorph ψ.symm (X := M.space) i
    have hinj' : Injective (Homology.map ℤ (ψ.symm : C(A, M.space)) i) :=
      injective_homology_of_homeomorph ψ i
    exact ⟨fun a b => hinj' (Subsingleton.elim _ _)⟩
  obtain ⟨D, hD⟩ := LefschetzDuality.exists_lefschetzDuality_absolute ℤ hcol hz₀ (m + 2) 0 rfl
  obtain ⟨D', -⟩ := LefschetzDuality.exists_lefschetzDuality_relative ℤ hcol hz₀ (m + 1) 1 rfl
  have hVn : Subsingleton (Homology ℤ V (m + 1)) := by
    have hsub : Subsingleton (LefschetzDuality.CompactCohomology ℤ A 1) := by
      refine subsingleton_of_forall_eq 0 fun a => ?_
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      exact (Submodule.Quotient.mk_eq_zero _).2
        (mem_compactCoboundaries_of_relative A (n := m + 1) (by omega : 1 < m + 1) hHA
          (fun i h0 hi => hV i h0 (by omega)) φ)
    exact ⟨fun a b => D'.symm.injective (Subsingleton.elim _ _)⟩
  have hcast : ∀ (j : ℕ) (c : Chains ℤ V j), intCast ℤ j c = c := fun _ _ =>
    Finsupp.ext fun _ => rfl
  have hunit : (augment ℤ (X := V)) ∈ compactCocycles ℤ (∅ : Set V) 0 := by
    refine ⟨by rw [compactCochains_empty]; exact Submodule.mem_top, ?_⟩
    exact LinearMap.mem_ker.2 (LinearMap.ext fun c => augment_boundary ℤ c)
  have hcap : capAt ℤ (m + 2) 0 (m + 2) rfl (augment ℤ) z₀ = z₀ := by
    refine LinearMap.congr_fun (show capAt ℤ (m + 2) 0 (m + 2) rfl (augment ℤ (X := V)) =
      LinearMap.id from Chains.hom_ext fun σ => ?_) z₀
    simp only [capAt, linearExtend_generator, augment_generator, one_smul, LinearMap.id_apply]
    refine congrArg generator (ContinuousMap.ext fun t => congrArg σ ?_)
    change FunctionSimplex.stdSimplex.map _ t = t
    refine Subtype.ext ?_
    change FunOnFinite.linearMap ℝ ℝ (Fin.castLE _) t.1 = t.1
    rw [show (Fin.castLE (le_refl (m + 2 + 1)) : Fin (m + 2 + 1) → Fin (m + 2 + 1)) = id from
      funext fun i => Fin.ext rfl, FunOnFinite.linearMap_id]
    rfl
  obtain ⟨hc₀, hD₀⟩ := hD ⟨augment ℤ, hunit⟩
  simp only [hcast, hcap] at hc₀ hD₀
  have hconstant : ∀ φ : compactCocycles ℤ (∅ : Set V) 0, ∃ r : ℤ, φ.1 = r • augment ℤ := by
    intro φ
    have : Subsingleton (Simplex 0) :=
      inferInstanceAs (Subsingleton (↥(FunctionSimplex.stdSimplex ℝ (Fin 1))))
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    refine ⟨φ.1 (generator (ContinuousMap.const (Simplex 0) v₀)), Chains.hom_ext fun σ => ?_⟩
    have hσ : σ = ContinuousMap.const (Simplex 0) (σ (vertex 0)) :=
      ContinuousMap.ext fun t => congrArg σ (Subsingleton.elim _ _)
    have h₁ : φ.1 (Chains.boundary ℤ 0 (generator (pathSimplex
        (PathConnectedSpace.somePath v₀ (σ (vertex 0)))))) = 0 :=
      LinearMap.congr_fun (LinearMap.mem_ker.1 φ.2.2) _
    rw [boundary_pathSimplex, map_sub, ← hσ, sub_eq_zero] at h₁
    rw [LinearMap.smul_apply, augment_generator, smul_eq_mul, mul_one, h₁]
  set c₀ := (Relative.complex ℤ A).cycleClass _ hc₀ with hc₀def
  have hgen : ∀ a : Relative.Homology ℤ A (m + 2), ∃ r : ℤ, a = r • c₀ := by
    intro a
    obtain ⟨φ, hφ⟩ := Submodule.Quotient.mk_surjective _ (D.symm a)
    obtain ⟨r, hr⟩ := hconstant φ
    refine ⟨r, ?_⟩
    have e : compactClass ℤ φ = r • compactClass ℤ ⟨augment ℤ, hunit⟩ := by
      rw [← map_smul]
      exact congrArg _ (Subtype.ext hr)
    have : D (compactClass ℤ φ) = a := by
      rw [show compactClass ℤ φ = D.symm a from hφ, D.apply_symm_apply]
    rw [← this, e, map_smul, hD₀]
  have hbd : Chains.boundary ℤ (m + 1) z₀ ∈ supportedIn ℤ A (m + 1) := hz₀.boundary_mem
  rw [← range_push_inclusion] at hbd
  obtain ⟨e₀, he₀⟩ := hbd
  have he₀cyc : Chains.boundary ℤ m e₀ = 0 := by
    apply injective_push ℤ (Chains.inclusion A) Subtype.val_injective m
    rw [map_zero, push_boundary, he₀]
    exact (singularComplex ℤ V).d_sq m z₀
  have he₀mem : e₀ ∈ (singularComplex ℤ A).cycles (m + 1) :=
    ((singularComplex ℤ A).mem_cycles_succ m e₀).2 he₀cyc
  have main : ∀ (y : Chains ℤ A (m + 1)) (hy : y ∈ (singularComplex ℤ A).cycles (m + 1)),
      ∃ r : ℤ, (singularComplex ℤ A).cycleClass y hy =
        r • (singularComplex ℤ A).cycleClass e₀ he₀mem := by
    intro y hy
    have hycyc : Chains.boundary ℤ m y = 0 := ((singularComplex ℤ A).mem_cycles_succ m y).1 hy
    have hzero : (singularComplex ℤ V).cycleClass (push ℤ (Chains.inclusion A) (m + 1) y)
        ((inducedMap ℤ (Chains.inclusion A)).maps_cycles hy) = 0 := hVn.elim _ _
    obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero
      ((singularComplex ℤ V).boundariesInCycles (m + 1))).1 hzero
    let w' : Chains ℤ V (m + 2) := w
    have hw' : Chains.boundary ℤ (m + 1) w' = push ℤ (Chains.inclusion A) (m + 1) y := hw
    have hrel : (supportedComplex ℤ A).projection.f (m + 2) w' ∈
        (Relative.complex ℤ A).cycles (m + 2) := by
      refine (supportedComplex ℤ A).projection_mem_cycles.mpr ?_
      change Chains.boundary ℤ (m + 1) w' ∈ supportedIn ℤ A (m + 1)
      rw [hw']
      exact push_inclusion_mem ℤ A y
    obtain ⟨r, hr⟩ := hgen ((Relative.complex ℤ A).cycleClass _ hrel)
    rw [hc₀def] at hr
    have hr' : (Relative.complex ℤ A).cycleClass _ hrel = (Relative.complex ℤ A).cycleClass
        ((supportedComplex ℤ A).projection.f (m + 2) (r • z₀))
        ((congrArg (· ∈ (Relative.complex ℤ A).cycles (m + 2))
          (LinearMap.map_smul ((supportedComplex ℤ A).projection.f (m + 2)) r z₀)).mpr
          (Submodule.smul_mem _ r hc₀)) := by
      refine hr.trans ?_
      change r • Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      rw [← Submodule.Quotient.mk_smul]
      exact congrArg _ (Subtype.ext (map_smul _ r z₀).symm)
    obtain ⟨q, hq⟩ := exists_boundary_of_relative_cycleClass_eq A (m + 1) w' (r • z₀) _ _ hr'
    refine ⟨r, ?_⟩
    have hdq : push ℤ (Chains.inclusion A) (m + 1) y -
        r • Chains.boundary ℤ (m + 1) z₀ ∈
        LinearMap.range ((Chains.boundary ℤ (m + 1)).comp
          (push ℤ (Chains.inclusion A) (m + 2))) := by
      rw [← range_push_inclusion] at hq
      obtain ⟨v, hv⟩ := hq
      refine ⟨v, ?_⟩
      rw [LinearMap.comp_apply, hv, map_sub, map_sub, map_smul, hw']
      rw [show Chains.boundary ℤ (m + 1) (Chains.boundary ℤ (m + 2) q) = 0 from
        (singularComplex ℤ V).d_sq (m + 1) q, sub_zero]
    obtain ⟨v, hv⟩ := hdq
    have hv' : y - r • e₀ = Chains.boundary ℤ (m + 1) v := by
      apply injective_push ℤ (Chains.inclusion A) Subtype.val_injective (m + 1)
      rw [map_sub, map_smul, he₀, push_boundary]
      exact hv.symm
    have h := ((singularComplex ℤ A).cycleClass_eq_iff hy (Submodule.smul_mem _ r he₀mem)).2
      ⟨v, hv'.symm⟩
    exact h
  have hsurj : ∀ b : Homology ℤ A (m + 1),
      ∃ r : ℤ, b = r • (singularComplex ℤ A).cycleClass e₀ he₀mem := by
    intro b
    obtain ⟨y, hy, rfl⟩ := (singularComplex ℤ A).exists_representative (m + 1) b
    exact main y hy
  set Ψ := OddSurgery.homologyEquiv M.space (m + 1) with hΨ
  have hψinj : Injective (Homology.map ℤ (ψ : C(M.space, A)) (m + 1)) :=
    injective_homology_of_homeomorph ψ.symm (m + 1)
  have hψsurj : ∀ b : Homology ℤ A (m + 1),
      Homology.map ℤ (ψ : C(M.space, A)) (m + 1)
        (Homology.map ℤ (ψ.symm : C(A, M.space)) (m + 1) b) = b := by
    intro b
    have h₁ := LinearMap.congr_fun
      (Homology.map_comp ℤ (ψ.symm : C(A, M.space)) (ψ : C(M.space, A)) (m + 1)) b
    rw [show (ψ : C(M.space, A)).comp (ψ.symm : C(A, M.space)) = ContinuousMap.id A from
      ContinuousMap.ext ψ.apply_symm_apply, Homology.map_id] at h₁
    exact h₁.symm
  set g₀ := Homology.map ℤ (ψ.symm : C(A, M.space)) (m + 1)
    ((singularComplex ℤ A).cycleClass e₀ he₀mem) with hg₀
  have hfund : ∃ r : ℤ, Ψ M.fundamentalClass = r • g₀ := by
    obtain ⟨r, hr⟩ := hsurj (Homology.map ℤ (ψ : C(M.space, A)) (m + 1) (Ψ M.fundamentalClass))
    refine ⟨r, hψinj ?_⟩
    rw [map_smul, hg₀, hψsurj]
    exact hr
  obtain ⟨r, hr⟩ := hfund
  have hunitr : r = 1 ∨ r = -1 := by
    obtain ⟨p⟩ := (inferInstance : Nonempty M.space)
    obtain ⟨e, he⟩ := M.localOrientation p
    have hM : M.fundamentalClass = r • Ψ.symm g₀ := by
      apply Ψ.injective
      rw [map_zsmul, Ψ.apply_symm_apply, hr]
    rw [hM, map_zsmul, map_zsmul, smul_eq_mul] at he
    exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ he)
  have hrr : r * r = 1 := by
    rcases hunitr with rfl | rfl <;> norm_num
  obtain ⟨cM, hcM, hcMclass⟩ :=
    (singularComplex ℤ M.space).exists_representative (m + 1) (Ψ M.fundamentalClass)
  obtain ⟨d, hd⟩ : ∃ d : Chains ℤ M.space (m + 2), Chains.boundary ℤ (m + 1) d =
      (show Chains ℤ M.space (m + 1) from cM) -
        r • push ℤ (ψ.symm : C(A, M.space)) (m + 1) e₀ := by
    have hmem : push ℤ (ψ.symm : C(A, M.space)) (m + 1) e₀ ∈
        (singularComplex ℤ M.space).cycles (m + 1) :=
      (inducedMap ℤ (ψ.symm : C(A, M.space))).maps_cycles he₀mem
    have h : (singularComplex ℤ M.space).cycleClass cM hcM =
        (singularComplex ℤ M.space).cycleClass _ (Submodule.smul_mem _ r hmem) := by
      rw [hcMclass, hr]
      rfl
    obtain ⟨d, hd⟩ := ((singularComplex ℤ M.space).cycleClass_eq_iff hcM _).1 h
    exact ⟨d, hd⟩
  refine ⟨r • z₀ + push ℤ βc (m + 2) d, ⟨⟨?_, fun x hx => ?_⟩, hβ, ⟨cM, hcM⟩, hcMclass, ?_⟩⟩
  all_goals
    have hβψ : βc = (Chains.inclusion A).comp (ψ : C(M.space, A)) := ContinuousMap.ext fun _ => rfl
    have hdA : push ℤ βc (m + 2) d ∈ supportedIn ℤ A (m + 2) :=
      push_supportedIn ℤ βc (A := univ) (fun p _ => mem_range_self p) _
        (mem_supportedIn_univ _)
  · change Chains.boundary ℤ (m + 1) (r • z₀ + push ℤ βc (m + 2) d) ∈ supportedIn ℤ A (m + 1)
    rw [map_add, map_smul]
    refine add_mem (Submodule.smul_mem _ r hz₀.boundary_mem) ?_
    exact (supportedComplex ℤ A).d_mem hdA
  · obtain ⟨hz, e, he⟩ := hz₀.isLocalGenerator x hx
    have hd0 : (supportedComplex ℤ ({x}ᶜ : Set V)).projection.f (m + 2) (push ℤ βc (m + 2) d) =
        0 := by
      refine (supportedComplex ℤ ({x}ᶜ : Set V)).projection_eq_zero_iff.2 ?_
      exact supportedComplex_mono (fun y hy (h : y = x) => hx (h ▸ hy)) _ hdA
    have heq : (supportedComplex ℤ ({x}ᶜ : Set V)).projection.f (m + 2)
        (r • z₀ + push ℤ βc (m + 2) d) =
        r • (supportedComplex ℤ ({x}ᶜ : Set V)).projection.f (m + 2) z₀ := by
      refine (LinearMap.map_add _ _ _).trans ?_
      rw [hd0, add_zero]
      exact LinearMap.map_smul _ _ _
    have hz' : (supportedComplex ℤ ({x}ᶜ : Set V)).projection.f (m + 2)
        (r • z₀ + push ℤ βc (m + 2) d) ∈ (Relative.complex ℤ ({x}ᶜ : Set V)).cycles (m + 2) :=
      heq ▸ Submodule.smul_mem _ r hz
    refine ⟨hz', e.trans (LinearEquiv.smulOfUnit (Units.mkOfMulEqOne r r hrr)), ?_⟩
    have hclass : (Relative.complex ℤ ({x}ᶜ : Set V)).cycleClass _ hz' =
        r • (Relative.complex ℤ ({x}ᶜ : Set V)).cycleClass _ hz := by
      change Submodule.Quotient.mk _ = r • Submodule.Quotient.mk _
      rw [← Submodule.Quotient.mk_smul]
      exact congrArg _ (Subtype.ext heq)
    rw [hclass, map_smul, LinearEquiv.trans_apply, he]
    change r • (r • (1 : ℤ)) = 1
    rw [smul_eq_mul, smul_eq_mul, mul_one, hrr]
  · change Chains.boundary ℤ (m + 1) (r • z₀ + push ℤ βc (m + 2) d) = push ℤ βc (m + 1) cM
    have hpd : Chains.boundary ℤ (m + 1) (push ℤ βc (m + 2) d) =
        push ℤ βc (m + 1) (Chains.boundary ℤ (m + 1) d) := (push_boundary ℤ βc (m + 1) d).symm
    have he : push ℤ βc (m + 1) (push ℤ (ψ.symm : C(A, M.space)) (m + 1) e₀) =
        Chains.boundary ℤ (m + 1) z₀ := by
      rw [← he₀]
      refine LinearMap.congr_fun (show (push ℤ βc (m + 1)).comp
        (push ℤ (ψ.symm : C(A, M.space)) (m + 1)) = push ℤ (Chains.inclusion A) (m + 1) from
          Chains.hom_ext fun σ => ?_) e₀
      rw [LinearMap.comp_apply, push_generator, push_generator, push_generator]
      refine congrArg generator (ContinuousMap.ext fun t => ?_)
      exact congrArg Subtype.val (ψ.apply_symm_apply (σ t))
    rw [map_add, map_smul, hpd, hd, map_sub, map_smul, he, add_sub_cancel]

theorem exists_connected_filling (hk : 3 ≤ k) (h : k + k = n + 1)
    (M : OrientedHomotopySphere.{u} n) (hM : BoundsParallelizable M) :
    ∃ (V : CompactManifold.{u} (manifoldModel (n + 1)))
      (_ : BoundaryParametrization M.toCompactManifold V),
      IsParallelizable V ∧ OddSurgery.IsConnectedBelow k V := by
  obtain ⟨V, ⟨β⟩, hV⟩ := hM
  have : Nonempty M.toCompactManifold := by
    obtain ⟨e⟩ := M.homotopyEquivSphere
    exact ⟨e.invFun ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.2 (by simp)⟩⟩
  obtain ⟨V', c, -, hpar, hconn, -⟩ :=
    Closing.exists_connected_bordant (k := k) (by omega) (by omega) (by omega) β hV
  exact ⟨V', c.boundary₁, hpar, hconn⟩

theorem exists_filling (hk : 3 ≤ k) (h : k + k = n + 1) (M : OrientedHomotopySphere.{u} n)
    (hM : BoundsParallelizable M) : Nonempty (Filling k M) := by
  obtain ⟨V, β, hpar, hconn⟩ := exists_connected_filling hk h M hM
  have := hconn.1
  have : SimplyConnectedSpace V :=
    simplyConnectedSpace_of_subsingleton_pi (hconn.2 1 one_pos (by omega))
  obtain ⟨z, hz⟩ := exists_isFundamentalChain (by omega) h M V β fun i h0 hi => by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact subsingleton_homology_of_homotopyGroup k hconn.2 j hi
  exact ⟨⟨V, β, hpar, hconn, z, hz⟩⟩

end Novikov.HomotopySphere.EvenSurgery
