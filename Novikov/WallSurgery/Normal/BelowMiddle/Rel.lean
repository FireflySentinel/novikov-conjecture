module

public import Novikov.WallSurgery.Normal.BelowMiddle.Defs
public import Novikov.Fibering.Whitehead.Connected
public import Novikov.Fibering.Whitehead.Theorem
public import Novikov.HomotopySphere.EvenSurgery.Hurewicz
public import Novikov.HomotopySphere.OddSurgery.Comparison
public import OAI.Topology.HomologySphere.NeighborhoodExtension

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Module CategoryTheory HomologicalComplex
open scoped Manifold ContDiff unitInterval Topology.Homotopy

namespace Novikov.WallSurgery.Normal

universe u v w

open OAI.Topology.SingularHomology OAI.Topology.HomotopyGroup OAI.Topology.HomologySphere
open Novikov.Serre Novikov.Fibering.Whitehead
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.HomotopySphere.OddSurgery (homologyEquiv homologyEquiv_natural)

theorem injective_singularMap_of_homology {A B : Type w} [TopologicalSpace A]
    [TopologicalSpace B] (f : C(A, B)) (n : ℕ) (h : Injective (Homology.map ℤ f n)) :
    Injective (homologyMap ((singularFunctor ℤ).map (TopCat.ofHom f)) n) := by
  change Injective (integralHomologyMap (TopCat.ofHom f) n)
  intro a b hab
  apply (homologyEquiv A n).injective
  apply h
  rw [← homologyEquiv_natural, ← homologyEquiv_natural, hab]

theorem surjective_singularMap_of_homology {A B : Type w} [TopologicalSpace A]
    [TopologicalSpace B] (f : C(A, B)) (n : ℕ) (h : Surjective (Homology.map ℤ f n)) :
    Surjective (homologyMap ((singularFunctor ℤ).map (TopCat.ofHom f)) n) := by
  change Surjective (integralHomologyMap (TopCat.ofHom f) n)
  intro y
  obtain ⟨x, hx⟩ := h (homologyEquiv B n y)
  refine ⟨(homologyEquiv A n).symm x, (homologyEquiv B n).injective ?_⟩
  rw [homologyEquiv_natural, LinearEquiv.apply_symm_apply, hx]

theorem subsingleton_homology_of_cubicalBoundary {F : Type w} [TopologicalSpace F] (n : ℕ)
    (h : ∀ z : NChains ℤ F (n + 1), Serre.boundary ℤ F n z = 0 →
      ∃ w, Serre.boundary ℤ F (n + 1) w = z) : Subsingleton (Homology ℤ F (n + 1)) := by
  have cube : ((cubeFunctor ℤ).obj (TopCat.of F)).ExactAt (n + 1) := by
    rw [exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
    intro c hc
    obtain ⟨d, hd⟩ := h c ((cubeFunctor_d _ _ _).symm.trans hc)
    exact ⟨d, (cubeFunctor_d _ _ _).trans hd⟩
  rw [exactAt_iff_isZero_homology] at cube
  have zero := cube.of_iso (cubeHomologyIso ℤ (TopCat.of F) (n + 1)).symm
  have : Subsingleton (integralHomology (TopCat.of F) (n + 1)) :=
    ModuleCat.subsingleton_of_isZero zero
  exact (homologyEquiv F (n + 1)).symm.toEquiv.subsingleton

theorem homotopic_const_boundary {F : Type} [TopologicalSpace F] (x : F) (m : ℕ)
    (H : Hurewicz.SimplexHomotopies x (fun i => i < m) m)
    (v : C(SimplexBoundary.boundary m, F)) : v.Homotopic (ContinuousMap.const _ x) := by
  have cover := boundary_isFaceUnion m
  have small : ∀ (k : ℕ) (f : SimplexFace.IndexMap k m),
      SimplexFace.ContainedIn (B := SimplexBoundary.boundary m) f → k < m := by
    intro k f r
    refine lt_of_le_of_ne (SimplexFace.dim_le f) fun hk => ?_
    subst hk
    let c : Simplex k := ⟨fun _ => ((k : ℝ) + 1)⁻¹, fun _ => by positivity, by
      change (∑ _ : Fin (k + 1), ((k : ℝ) + 1)⁻¹) = 1
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add_one,
        mul_inv_cancel₀ (by positivity)]⟩
    obtain ⟨j, hj⟩ := r (mem_range_self c)
    obtain ⟨i, rfl⟩ := Finite.surjective_of_injective f.injective j
    rw [SimplexFace.inclusion_apply] at hj
    exact inv_ne_zero (by positivity : (k : ℝ) + 1 ≠ 0) hj
  let G := (SimplexFace.isQuotientMap_glue cover).lift (SimplexFace.faceHomotopy H v)
    (SimplexFace.faceHomotopy_factors H v)
  have S : G.comp SimplexFace.glue = SimplexFace.faceHomotopy H v :=
    (SimplexFace.isQuotientMap_glue cover).lift_comp _ _
  have K : ∀ {k : ℕ} (f : SimplexFace.IndexMap k m)
      (r : SimplexFace.ContainedIn (B := SimplexBoundary.boundary m) f) (i : I) (z : Simplex k),
      G (i, ⟨SimplexFace.inclusion f z, r (mem_range_self z)⟩) =
        H.homotopy k (v.comp (SimplexFace.restrictInclusion f r)) (i, z) := fun f r i z =>
    DFunLike.congr_fun S (show SimplexFace.FaceCylinders (SimplexBoundary.boundary m) from
      ⟨⟨⟨_, Nat.lt_succ_of_le (SimplexFace.dim_le f)⟩, f, r⟩, i, z⟩)
  refine ⟨⟨G, ?_, ?_⟩⟩
  · rintro ⟨y, hy⟩
    obtain ⟨l, f, ⟨z, rfl⟩, r⟩ := cover y hy
    exact (K f r 0 z).trans (H.at_zero _ (SimplexFace.dim_le f) _ z)
  · rintro ⟨y, hy⟩
    obtain ⟨l, f, ⟨z, rfl⟩, r⟩ := cover y hy
    exact (K f r 1 z).trans (H.at_one _ (SimplexFace.dim_le f) (small _ f r) _ z)

theorem homotopic_const_of_boundary_le_one {F : Type w} [TopologicalSpace F]
    [PathConnectedSpace F] (m : ℕ) (hm : m ≤ 1) (v : C(SimplexBoundary.boundary m, F)) :
    ∃ x, v.Homotopic (ContinuousMap.const _ x) := by
  have : Finite (SimplexBoundary.boundary m) := by
    interval_cases m
    · have : IsEmpty (SimplexBoundary.boundary 0) := ⟨fun s => by
        obtain ⟨j, hj⟩ := s.2
        have h : (∑ k, s.1.1 k) = 1 := s.1.2.2
        rw [Fin.fin_one_eq_zero j] at hj
        rw [Fin.sum_univ_one] at h
        exact zero_ne_one (hj.symm.trans h)⟩
      infer_instance
    · exact ((Set.toFinite {vertex 0, vertex 1}).subset fun s hs =>
        (Hurewicz.LowDegree.mem_boundary_one s).1 hs).to_subtype
  obtain ⟨x⟩ := (inferInstance : Nonempty F)
  let γ := fun s => PathConnectedSpace.somePath (v s) x
  exact ⟨x, ⟨⟨⟨fun q => γ q.2 q.1,
    continuous_prod_of_discrete_right.2 fun s => (γ s).continuous⟩,
    fun s => (γ s).source, fun s => (γ s).target⟩⟩⟩

theorem isConnectedMap_of_homology {Y B : Type w} [TopologicalSpace Y] [TopologicalSpace B]
    [SimplyConnectedSpace Y] [SimplyConnectedSpace B] [Small.{0} Y] [Small.{0} B]
    (f : C(Y, B)) (q : ℕ)
    (inj : ∀ n < q, Injective (Homology.map ℤ f n))
    (surj : ∀ n ≤ q, Surjective (Homology.map ℤ f n)) : IsConnectedMap q f := by
  intro r hr α
  obtain ⟨y₀⟩ : Nonempty Y := inferInstance
  have total : ContinuousMap.HomotopyEquiv (MappingPathSpace f) Y :=
    { toFun := pathRetraction f
      invFun := pathSection f
      left_inv := ⟨pathShrink f⟩
      right_inv := by rw [pathRetraction_comp_pathSection] }
  have : SimplyConnectedSpace (MappingPathSpace f) := total.simplyConnectedSpace
  have retr : ∀ n, Bijective (Homology.map ℤ (pathRetraction f) n) := by
    intro n
    have h₁ : (Homology.map ℤ (pathRetraction f) n).comp (Homology.map ℤ (pathSection f) n) =
        LinearMap.id := by
      rw [← Homology.map_comp, pathRetraction_comp_pathSection, Homology.map_id]
    have h₂ : (Homology.map ℤ (pathSection f) n).comp (Homology.map ℤ (pathRetraction f) n) =
        LinearMap.id := by
      rw [← Homology.map_comp, Homology.map_eq_of_homotopic ℤ ⟨pathShrink f⟩, Homology.map_id]
    exact ⟨LeftInverse.injective (LinearMap.congr_fun h₂),
      RightInverse.surjective (LinearMap.congr_fun h₁)⟩
  have ends : (pathEnd f).Homotopic (f.comp (pathRetraction f)) := by
    have h := (ContinuousMap.Homotopic.refl (pathEnd f)).comp ⟨pathShrink f⟩
    rw [ContinuousMap.comp_id] at h
    exact h.symm
  have eqv : ∀ n, ⇑(Homology.map ℤ (pathEnd f) n) =
      Homology.map ℤ f n ∘ Homology.map ℤ (pathRetraction f) n := by
    intro n
    rw [Homology.map_eq_of_homotopic ℤ ends, Homology.map_comp]
    rfl
  have fibre : ∀ x₀ : MappingPathSpace f,
      ∀ v : C(SimplexBoundary.boundary r, Fibre (pathEnd f) x₀),
      ∃ z, v.Homotopic (ContinuousMap.const _ z) := by
    intro x₀ v
    have hp := isSerreFibration_pathEnd f
    have := subsingleton_pi_one_of_simplyConnected B (pathEnd f x₀)
    have := subsingleton_pi_one_of_simplyConnected (MappingPathSpace f) x₀
    have : PathConnectedSpace (Fibre (pathEnd f) x₀) := pathConnectedSpace_fibre hp
    rcases le_or_gt r 1 with h1 | h2
    · exact homotopic_const_of_boundary_le_one r h1 v
    have hpath : ∀ e, pathEnd f e = pathEnd f x₀ →
        ∃ γ : Path e x₀, ∀ t, pathEnd f (γ t) = pathEnd f x₀ := by
      intro e he
      let γ := PathConnectedSpace.somePath (⟨e, he⟩ : Fibre (pathEnd f) x₀) (fibreBase _ x₀)
      exact ⟨γ.map continuous_subtype_val, fun t => (γ t).2⟩
    have cyc : ∀ n, n + 1 < q → ∀ z : NChains ℤ (Fibre (pathEnd f) x₀) (n + 1),
        Serre.boundary ℤ _ n z = 0 → ∃ w, Serre.boundary ℤ _ (n + 1) w = z := by
      intro n hn
      refine exists_boundary_of_fibreAcyclicity n
        (fibreAcyclicity_of_homology hp hpath (n + 1) (fun k hk => ?_) fun k hk => ?_)
      · refine exists_boundary_of_injective_homology (pathEnd f) k
          (injective_singularMap_of_homology _ _ ?_)
        rw [eqv]
        exact (inj (k + 1) (by omega)).comp (retr _).1
      · refine exists_cycle_of_surjective_homology (pathEnd f) (k + 1)
          (surjective_singularMap_of_homology _ _ ?_)
        rw [eqv]
        exact (surj (k + 1 + 1) (by omega)).comp (retr _).2
    have comm : ∀ a b : FundamentalGroup (Fibre (pathEnd f) x₀) (fibreBase _ x₀),
        a * b = b * a := by
      intro a b
      let μ := HomotopyGroup.pi1MulEquivFundamentalGroup (X := Fibre (pathEnd f) x₀)
        (x := fibreBase (pathEnd f) x₀)
      refine μ.symm.injective ?_
      rw [map_mul, map_mul]
      exact fibre_mul_comm hp _ _
    have : SimplyConnectedSpace (Fibre (pathEnd f) x₀) :=
      simplyConnectedSpace_of_firstHomology (fibreBase _ x₀) comm (cyc 0 (by omega))
    have : Small.{0} C(I, B) := small_of_injective DFunLike.coe_injective
    let Z := Shrink.{0} (Fibre (pathEnd f) x₀)
    let : TopologicalSpace Z :=
      TopologicalSpace.induced (equivShrink (Fibre (pathEnd f) x₀)).symm inferInstance
    let d : Z ≃ₜ Fibre (pathEnd f) x₀ :=
      (equivShrink (Fibre (pathEnd f) x₀)).symm.toHomeomorphOfIsInducing ⟨rfl⟩
    have : SimplyConnectedSpace Z := d.toHomotopyEquiv.simplyConnectedSpace
    let z : Z := d.symm (fibreBase (pathEnd f) x₀)
    have vanish := Novikov.HomotopySphere.EvenSurgery.vanishes_of_homology_lt z r
      fun i h0 hi => by
        obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
        have := subsingleton_homology_of_cubicalBoundary n (cyc n (by omega))
        have back : (Homology.map ℤ (d.symm : C(Fibre (pathEnd f) x₀, Z)) (n + 1)).comp
            (Homology.map ℤ (d : C(Z, Fibre (pathEnd f) x₀)) (n + 1)) = LinearMap.id := by
          have e₁ : (d.symm : C(Fibre (pathEnd f) x₀, Z)).comp
              (d : C(Z, Fibre (pathEnd f) x₀)) = ContinuousMap.id Z :=
            ContinuousMap.ext d.symm_apply_apply
          rw [← Homology.map_comp, e₁, Homology.map_id]
        have inj : Injective (Homology.map ℤ (d : C(Z, Fibre (pathEnd f) x₀)) (n + 1)) :=
          fun a b hab => (LinearMap.congr_fun back a).symm.trans
            ((congrArg (Homology.map ℤ (d.symm : C(Fibre (pathEnd f) x₀, Z)) (n + 1)) hab).trans
              (LinearMap.congr_fun back b))
        exact inj.subsingleton
    obtain ⟨H⟩ := Hurewicz.SimplexHomotopies.exists_of_vanishes (x := z)
      (p := fun i => i < r) (n := r) (fun i _ hi => vanish i hi) (fun _ _ hi => by omega)
    have h := (ContinuousMap.Homotopic.refl (d : C(Z, Fibre (pathEnd f) x₀))).comp
      (homotopic_const_boundary z r H ((d.symm : C(Fibre (pathEnd f) x₀, Z)).comp v))
    have e₂ : (d : C(Z, Fibre (pathEnd f) x₀)).comp
        ((d.symm : C(Fibre (pathEnd f) x₀, Z)).comp v) = v :=
      ContinuousMap.ext fun s => d.apply_symm_apply (v s)
    rw [e₂, ContinuousMap.comp_const] at h
    exact ⟨_, h⟩
  have null : ∀ (y : B) (v : C(SimplexBoundary.boundary r, PathFibre f y)),
      ∃ z, v.Homotopic (ContinuousMap.const _ z) := by
    intro y v
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : MappingPathSpace f, pathEnd f x₀ = y :=
      let γ := PathConnectedSpace.somePath (f y₀) y
      ⟨⟨(y₀, γ.toContinuousMap), γ.source⟩, γ.target⟩
    subst hx₀
    exact fibre x₀ v
  obtain ⟨e, he⟩ := exists_simplex_ball_homeomorph r
  have bd : ∀ z : HandleSphere r, e.symm (sphereToBall z) ∈ SimplexBoundary.boundary r :=
    fun z => by
      rw [he, e.apply_symm_apply]
      exact mem_sphere_zero_iff_norm.1 z.2
  have sph : ∀ s : SimplexBoundary.boundary r,
      (e s.1 : EuclideanSpace ℝ (Fin r)) ∈ sphere (0 : EuclideanSpace ℝ (Fin r)) 1 :=
    fun s => mem_sphere_zero_iff_norm.2 ((he s.1).1 s.2)
  let sig : C(Simplex r, B) := α.disc.comp ⟨e, e.continuous⟩
  let g : C(SimplexBoundary.boundary r, MappingPathSpace f) :=
    (pathSection f).comp (α.sphere.comp ⟨fun s => ⟨_, sph s⟩,
      (continuous_subtype_val.comp (e.continuous.comp continuous_subtype_val)).subtype_mk _⟩)
  have hg : ∀ s : SimplexBoundary.boundary r, pathEnd f (g s) = sig s.1 := fun s =>
    (α.disc_sphere ⟨_, sph s⟩).symm
  obtain ⟨G, hG, hGb⟩ := exists_lift_simplex f r null sig g hg
  have hs : ∀ z, G (e.symm (sphereToBall z)) = pathSection f (α.sphere z) := fun z => by
    rw [hGb ⟨_, bd z⟩]
    refine congrArg (fun y => pathSection f (α.sphere y)) (Subtype.ext ?_)
    change (e (e.symm (sphereToBall z)) : EuclideanSpace ℝ (Fin r)) = z.1
    rw [e.apply_symm_apply]
    rfl
  let h : C(closedBall (0 : EuclideanSpace ℝ (Fin r)) 1, Y) :=
    (pathRetraction f).comp (G.comp ⟨e.symm, e.symm.continuous⟩)
  refine ⟨h, fun z => congrArg (pathRetraction f) (hs z),
    ⟨⟨⟨⟨fun p => (G (e.symm p.2)).1.2 p.1, ?_⟩, fun b => (G (e.symm b)).2, fun b => ?_⟩,
      ?_⟩⟩⟩
  · exact continuous_eval.comp ((continuous_snd.comp (continuous_subtype_val.comp
      (G.continuous.comp (e.symm.continuous.comp continuous_snd)))).prodMk continuous_fst)
  · exact (hG (e.symm b)).trans (congrArg α.disc (e.apply_symm_apply b))
  · rintro t _ ⟨z, rfl⟩
    change (G (e.symm (sphereToBall z))).1.2 t = f (h (sphereToBall z))
    change _ = f (pathRetraction f (G (e.symm (sphereToBall z))))
    rw [hs]
    rfl

end Novikov.WallSurgery.Normal
