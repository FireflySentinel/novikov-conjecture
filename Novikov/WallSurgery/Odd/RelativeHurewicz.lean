module

public import Novikov.Fibering.Whitehead.Connected
public import Novikov.HomotopySphere.EvenSurgery.SphereMaps
public import Novikov.SerreClass.Projection.Free
public import Novikov.SerreClass.HomotopyTorsion
public import Novikov.WallSurgery.Odd.Reversal
public import Novikov.WallSurgery.Odd.TubeModel

@[expose] public section

noncomputable section

open Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains OAI.Topology.HomotopyGroup
open scoped unitInterval Topology.Homotopy

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.Serre Novikov.Fibering.Whitehead
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover sphereClass)

universe u v

theorem subsingleton_pi_of_boundary_null {F : Type*} [TopologicalSpace F] (j : ℕ)
    (null : ∀ v : C(SimplexBoundary.boundary (j + 2), F),
      ∃ w, v.Homotopic (ContinuousMap.const _ w)) (x : F) :
    Subsingleton (HomotopyGroup.Pi (j + 1) F x) := by
  have key : ∀ a : Ω^ (Fin (j + 1)) F x, GenLoop.Homotopic a GenLoop.const := by
    intro a
    obtain ⟨e, he⟩ :=
      Novikov.HomotopySphere.EvenSurgery.exists_simplex_cube_homeomorph (j + 1)
    obtain ⟨q, p₀, hqb, hqs, hqi⟩ :=
      Novikov.HomotopySphere.EvenSurgery.exists_simplex_collapse j
    have hq : IsQuotientMap q :=
      (q.continuous.isClosedMap).isQuotientMap q.continuous hqs
    let f : C(Simplex (j + 1), F) :=
      ⟨fun s => a (e s), a.1.continuous.comp e.continuous⟩
    have hfb : ∀ s ∈ SimplexBoundary.boundary (j + 1), f s = x := fun s hs =>
      a.2 _ ((he s).1 hs)
    have hfac : FactorsThrough f q := fun s t hst => by
      rcases hqi s t hst with h | ⟨hs, ht⟩
      · rw [h]
      · rw [hfb s hs, hfb t ht]
    let g : C(HandleSphere (j + 1 + 1), F) := hq.lift f hfac
    have hg : g.comp q = f := hq.lift_comp _ hfac
    obtain ⟨e', he'⟩ := exists_simplex_ball_homeomorph (j + 2)
    have bd : ∀ z : HandleSphere (j + 2), e'.symm (sphereToBall z) ∈
        SimplexBoundary.boundary (j + 2) := fun z => by
      rw [he', e'.apply_symm_apply]
      exact mem_sphere_zero_iff_norm.1 z.2
    let sph : C(HandleSphere (j + 2), SimplexBoundary.boundary (j + 2)) :=
      ⟨fun z => ⟨e'.symm (sphereToBall z), bd z⟩,
        (e'.symm.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩
    let τ : C(SimplexBoundary.boundary (j + 2), HandleSphere (j + 2)) :=
      ⟨fun s => ⟨(e' s.1 : EuclideanSpace ℝ (Fin (j + 2))),
          mem_sphere_zero_iff_norm.2 ((he' s.1).1 s.2)⟩,
        (continuous_subtype_val.comp (e'.continuous.comp continuous_subtype_val)).subtype_mk _⟩
    have hτσ : τ.comp sph = ContinuousMap.id _ := by
      refine ContinuousMap.ext fun z => Subtype.ext ?_
      change (e' (e'.symm (sphereToBall z)) : EuclideanSpace ℝ (Fin (j + 2))) = z.1
      rw [e'.apply_symm_apply]
      rfl
    obtain ⟨w, hw⟩ := null (g.comp τ)
    have h := hw.comp (ContinuousMap.Homotopic.refl sph)
    rw [ContinuousMap.comp_assoc, hτσ, ContinuousMap.comp_id] at h
    obtain ⟨H⟩ := h
    let G : C(I × (Fin (j + 1) → I), F) :=
      H.toContinuousMap.comp ((ContinuousMap.id I).prodMap
        (q.comp ⟨e.symm, e.symm.continuous⟩))
    refine genLoop_homotopic_const_of_free a G (fun y => ?_) (fun t y hy y' hy' => ?_) w
      fun y => ?_
    · change H (0, q (e.symm y)) = a y
      rw [H.apply_zero]
      refine (DFunLike.congr_fun hg (e.symm y)).trans ?_
      change a (e (e.symm y)) = a y
      rw [e.apply_symm_apply]
    · have hb : ∀ y ∈ Cube.boundary (Fin (j + 1)), q (e.symm y) = p₀ := fun y hy =>
        hqb _ ((he _).2 (by rwa [e.apply_symm_apply]))
      change H (t, q (e.symm y)) = H (t, q (e.symm y'))
      rw [hb y hy, hb y' hy']
    · exact H.apply_one _
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.inductionOn with
  | h a =>
    induction b using Quotient.inductionOn with
    | h b => exact Quotient.sound ((key a).trans (key b).symm)

theorem exists_sphere_map_of_boundary_null {F : Type*} [TopologicalSpace F] [Small.{0} F]
    [Nonempty F] {j : ℕ} (hj : 1 ≤ j)
    (null : ∀ m ≤ j + 1, ∀ v : C(SimplexBoundary.boundary m, F),
      ∃ w, v.Homotopic (ContinuousMap.const _ w))
    (x : Homology ℤ F (j + 1)) :
    ∃ (g : C(HandleSphere (j + 1 + 1), F))
      (w : Homology ℤ (HandleSphere (j + 1 + 1)) (j + 1)),
      AddSubgroup.zmultiples w = ⊤ ∧ Homology.map ℤ g (j + 1) w = x := by
  let Z := Shrink.{0} F
  let : TopologicalSpace Z := TopologicalSpace.induced (equivShrink F).symm inferInstance
  let e : Z ≃ₜ F := (equivShrink F).symm.toHomeomorphOfIsInducing ⟨rfl⟩
  have nullZ : ∀ m ≤ j + 1, ∀ v : C(SimplexBoundary.boundary m, Z),
      ∃ w, v.Homotopic (ContinuousMap.const _ w) := fun m hm v => by
    obtain ⟨w, hw⟩ := null m hm ((e : C(Z, F)).comp v)
    refine ⟨e.symm w, ?_⟩
    have h := (ContinuousMap.Homotopic.refl (e.symm : C(F, Z))).comp hw
    have h₁ : (e.symm : C(F, Z)).comp ((e : C(Z, F)).comp v) = v :=
      ContinuousMap.ext fun s => e.symm_apply_apply _
    rwa [h₁] at h
  have : Nonempty Z := ⟨e.symm (Classical.arbitrary F)⟩
  have : PathConnectedSpace Z := by
    refine ⟨inferInstance, fun a b => ?_⟩
    have two : ∀ s ∈ SimplexBoundary.boundary 1, s = vertex 0 ∨ s = vertex 1 := by
      intro s hs
      obtain ⟨i, hi⟩ := hs
      have h₁ : s.1 0 + s.1 1 = 1 := (Fin.sum_univ_two _).symm.trans s.2.2
      have key : ∀ l : Fin 2, s.1 l = 1 → s = vertex l := fun l hl => by
        refine Subtype.ext (funext fun m => ?_)
        change s.1 m = (Pi.single l 1 : Fin 2 → ℝ) m
        by_cases hm : m = l
        · rw [hm, hl, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hm]
          fin_cases l <;> fin_cases m <;> simp at hm hl ⊢ <;> linarith
      fin_cases i
      · change s.1 0 = 0 at hi
        exact Or.inr (key 1 (by linarith))
      · change s.1 1 = 0 at hi
        exact Or.inl (key 0 (by linarith))
    have : Finite (SimplexBoundary.boundary 1) :=
      ((Set.toFinite {vertex (0 : Fin 2), vertex 1}).subset two).to_subtype
    have mem : ∀ l : Fin 2, vertex l ∈ SimplexBoundary.boundary 1 := fun l => by
      fin_cases l
      · exact ⟨1, show (Pi.single 0 1 : Fin 2 → ℝ) 1 = 0 from
          Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0) (1 : ℝ)⟩
      · exact ⟨0, show (Pi.single 1 1 : Fin 2 → ℝ) 0 = 0 from
          Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1) (1 : ℝ)⟩
    classical
    let v : C(SimplexBoundary.boundary 1, Z) :=
      ⟨fun s => if s.1 = vertex 0 then a else b, continuous_of_discreteTopology⟩
    obtain ⟨w, ⟨H⟩⟩ := nullZ 1 (by omega) v
    have h₀ : v ⟨vertex 0, mem 0⟩ = a := ite_eq_left rfl
    have h₁ : v ⟨vertex 1, mem 1⟩ = b := by
      refine ite_eq_right fun h => ?_
      have h' := congrFun (congrArg Subtype.val h) 1
      change (Pi.single 1 1 : Fin 2 → ℝ) 1 = (Pi.single 0 1 : Fin 2 → ℝ) 1 at h'
      rw [Pi.single_eq_same, Pi.single_eq_of_ne (by decide)] at h'
      exact one_ne_zero h'
    have P := H.evalAt ⟨vertex 0, mem 0⟩
    have Q := H.evalAt ⟨vertex 1, mem 1⟩
    exact ⟨(P.cast h₀.symm rfl).trans (Q.cast h₁.symm rfl).symm⟩
  have pi : ∀ i, 0 < i → i < j + 1 → ∀ z : Z, Subsingleton (HomotopyGroup.Pi i Z z) := by
    intro i h0 hi z
    obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
    exact subsingleton_pi_of_boundary_null l (nullZ (l + 2) (by omega)) z
  have : SimplyConnectedSpace Z :=
    Novikov.HomotopySphere.EvenSurgery.simplyConnectedSpace_of_subsingleton_pi
      (pi 1 one_pos (by omega))
  obtain ⟨z⟩ := (inferInstance : Nonempty Z)
  have hv : ∀ i < j + 1, Hurewicz.Vanishes z i := by
    intro i hi
    cases i with
    | zero => exact Hurewicz.LowDegree.vanishes_zero
    | succ i =>
      have := pi (i + 1) i.succ_pos hi z
      exact vanishes_of_subsingleton (i + 1)
  have hH : ∀ i, 0 < i → i < j + 1 → Subsingleton (Homology ℤ Z i) := fun i h0 hi => by
    obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
    exact Novikov.HomotopySphere.EvenSurgery.subsingleton_homology_of_vanishes z (j + 1) hv l hi
  obtain ⟨g, w, hw, hg⟩ := Novikov.HomotopySphere.EvenSurgery.exists_sphere_map_zero j hj z hH
    (Homology.map ℤ (e.symm : C(F, Z)) (j + 1) x)
  refine ⟨(e : C(Z, F)).comp g, w, hw, ?_⟩
  refine (LinearMap.congr_fun (Homology.map_comp ℤ g (e : C(Z, F)) (j + 1)) w).trans ?_
  change Homology.map ℤ (e : C(Z, F)) (j + 1) (Homology.map ℤ g (j + 1) w) = x
  rw [hg]
  refine (LinearMap.congr_fun (Homology.map_comp ℤ (e.symm : C(F, Z)) (e : C(Z, F)) (j + 1))
    x).symm.trans ?_
  have back : (e : C(Z, F)).comp (e.symm : C(F, Z)) = ContinuousMap.id F :=
    ContinuousMap.ext fun a => e.apply_symm_apply a
  rw [back]
  exact LinearMap.congr_fun (Homology.map_id ℤ F (j + 1)) x

theorem small_paths_universalCover {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y]
    [T2Space Y] [Small.{0} Y] (U : UniversalCover π Y) :
    Small.{0} U.space ∧ Small.{0} C(I, U.space) := by
  have hU : Small.{0} U.space := by
    choose lft hlft using U.isQuotientCoveringMap.surjective
    refine small_of_surjective (f := fun p : Y × π => p.2 • lft p.1) fun x => ?_
    obtain ⟨g, hg⟩ := U.isQuotientCoveringMap.apply_eq_iff_mem_orbit.1 (hlft (U.proj x)).symm
    exact ⟨(_, g), hg⟩
  refine ⟨hU, ?_⟩
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense I
  have := hDc.to_subtype
  refine small_of_injective (f := fun γ : C(I, U.space) =>
    ((fun t : D => U.proj (γ t.1)), γ 0)) fun γ δ h => ?_
  obtain ⟨h₁, h₀⟩ := Prod.ext_iff.1 h
  have hp : (fun t => U.proj (γ t)) = fun t => U.proj (δ t) :=
    Continuous.ext_on hD (U.proj.continuous.comp γ.continuous)
      (U.proj.continuous.comp δ.continuous) fun t ht => congrFun h₁ ⟨t, ht⟩
  exact ContinuousMap.ext (congrFun (U.isQuotientCoveringMap.isCoveringMap.eq_of_comp_eq
    γ.continuous δ.continuous hp 0 h₀))

theorem exists_sphereDatum_of_nullhomotopy {M : Type u} {X : Type v} [TopologicalSpace M]
    [TopologicalSpace X] {φ : C(M, X)} {k : ℕ} (s : C(HandleSphere (k + 1), M))
    (γ : C(I × HandleSphere (k + 1), X)) (x : X) (h0 : ∀ z, γ (0, z) = φ (s z))
    (h1 : ∀ z, γ (1, z) = x) : ∃ α : SphereDatum φ (k + 1), α.sphere = s := by
  have hB : ∀ q : I × HandleSphere (k + 1), (1 - (q.1 : ℝ)) • q.2.1 ∈
      closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := fun q => by
    rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 q.2.2, mul_one,
      Real.norm_of_nonneg (by linarith [q.1.2.2])]
    linarith [q.1.2.1]
  let r : C(I × HandleSphere (k + 1), closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    ⟨fun q => ⟨(1 - (q.1 : ℝ)) • q.2.1, hB q⟩,
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  have : CompactSpace (HandleSphere (k + 1)) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have rs : Surjective r := by
    rintro ⟨y, hy⟩
    have hy' : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.1 hy
    by_cases h : y = 0
    · refine ⟨(1, basePoint k), Subtype.ext ?_⟩
      change (1 - ((1 : I) : ℝ)) • (basePoint k).1 = y
      rw [Set.Icc.coe_one, sub_self, zero_smul, h]
    · have hn : 0 < ‖y‖ := norm_pos_iff.2 h
      refine ⟨(⟨1 - ‖y‖, by linarith, by linarith⟩, ⟨‖y‖⁻¹ • y, ?_⟩), Subtype.ext ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      · change (1 - (1 - ‖y‖)) • ‖y‖⁻¹ • y = y
        rw [sub_sub_cancel, smul_inv_smul₀ hn.ne']
  have hr : IsQuotientMap r := r.continuous.isClosedMap.isQuotientMap r.continuous rs
  have hfac : FactorsThrough γ r := by
    rintro ⟨t, z⟩ ⟨t', z'⟩ h
    have h' : (1 - (t : ℝ)) • z.1 = (1 - (t' : ℝ)) • z'.1 := congrArg Subtype.val h
    have hn := congrArg norm h'
    rw [norm_smul, norm_smul, mem_sphere_zero_iff_norm.1 z.2, mem_sphere_zero_iff_norm.1 z'.2,
      mul_one, mul_one, Real.norm_of_nonneg (by linarith [t.2.2]),
      Real.norm_of_nonneg (by linarith [t'.2.2])] at hn
    have ht : t = t' := Subtype.ext (by linarith)
    subst ht
    by_cases h1t : (t : ℝ) = 1
    · have : t = 1 := Subtype.ext h1t
      rw [this, h1, h1]
    · have hz : z = z' := Subtype.ext
        ((smul_right_inj (sub_ne_zero.2 (Ne.symm h1t))).1 h')
      rw [hz]
  have hD : (hr.lift γ hfac).comp r = γ := hr.lift_comp _ hfac
  refine ⟨⟨s, hr.lift γ hfac, fun z => ?_⟩, rfl⟩
  have e : sphereToBall z = r (0, z) := Subtype.ext (by
    change z.1 = (1 - ((0 : I) : ℝ)) • z.1
    rw [Set.Icc.coe_zero, sub_zero, one_smul])
  rw [e, ← h0]
  exact DFunLike.congr_fun hD (0, z)

theorem exists_sphereDatum_of_homologyMap_eq_zero {π : Type} [Group π] {M : Type u}
    {Y : Type v} [TopologicalSpace M] [TopologicalSpace Y] [T2Space Y] [Small.{0} Y]
    [CompactSpace M] [T2Space M] [Small.{0} M] (U : UniversalCover π Y) (φ : C(M, Y)) {j : ℕ}
    (hj : 1 ≤ j) (hφ : IsConnectedMap (j + 1) φ) (x : Homology ℤ (Cover U φ) (j + 1))
    (hx : (inducedMap ℤ (Cover.map U φ)).homologyMap (j + 1) x = 0) :
    ∃ α : SphereDatum (Cover.map U φ) (j + 1 + 1), sphereImage α.sphere = x := by
  obtain ⟨e₀⟩ : Nonempty U.space := inferInstance
  have : Nonempty (Cover U φ) := by
    have he : IsEmpty (HandleSphere 0) := inferInstance
    let α : SphereDatum φ 0 :=
      { sphere := ⟨fun z => (he.false z).elim, continuous_of_const fun z => (he.false z).elim⟩
        disc := ContinuousMap.const _ (U.proj e₀)
        disc_sphere := fun z => (he.false z).elim }
    obtain ⟨h, -⟩ := hφ 0 (Nat.zero_le _) α
    obtain ⟨e, he'⟩ := U.isQuotientCoveringMap.surjective
      (φ (h ⟨0, mem_closedBall_self zero_le_one⟩))
    exact ⟨⟨(h ⟨0, mem_closedBall_self zero_le_one⟩, e), he'.symm⟩⟩
  let f := Cover.map U φ
  let e : C(Cover U φ, ULift.{v} C(M, I) → I) :=
    ⟨fun a g => g.down (Cover.base U φ a), continuous_pi fun g =>
      g.down.continuous.comp (Cover.base U φ).continuous⟩
  let up : C(U.space, ULift.{u} U.space) := ⟨ULift.up, continuous_uliftUp⟩
  let dn : C(ULift.{u} U.space, U.space) := ⟨ULift.down, continuous_uliftDown⟩
  let f' := up.comp f
  let ι := f'.prodMk e
  have : PathConnectedSpace (ULift.{u} U.space) :=
    ULift.up_surjective.pathConnectedSpace continuous_uliftUp
  have inj : Injective ι := by
    intro a b hab
    refine Subtype.ext (Prod.ext ?_ (congrArg (fun q => q.1.down) hab))
    by_contra hne
    obtain ⟨g, g0, g1, g01⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := a.1.1)) (isClosed_singleton (x := b.1.1))
      (disjoint_singleton.mpr hne)
    have := congrFun (congrArg Prod.snd hab)
      ⟨⟨fun m => ⟨g m, g01 m⟩, g.continuous.subtype_mk _⟩⟩
    have v : g a.1.1 = g b.1.1 := congrArg Subtype.val this
    rw [g0 rfl, g1 rfl] at v
    exact zero_ne_one v
  have null : ∀ m ≤ j + 1, ∀ (y : ULift.{u} U.space × (ULift.{v} C(M, I) → I))
      (v : C(SimplexBoundary.boundary m, PathFibre ι y)),
      ∃ w, v.Homotopic (ContinuousMap.const _ w) := by
    intro m hm y v
    refine null_of_relative_lift f' e m (fun a D hD => ?_) y v
    obtain ⟨h, hs, ⟨H⟩⟩ := exists_relative_lift U φ hφ hm a (dn.comp D)
      fun s => congrArg ULift.down (hD s)
    exact ⟨h, hs, ⟨⟨⟨⟨fun q => ULift.up (H q), continuous_uliftUp.comp H.continuous⟩,
      fun x => congrArg ULift.up (H.apply_zero x),
      fun x => congrArg ULift.up (H.apply_one x)⟩,
      fun t x hx => congrArg ULift.up (H.eq_fst t hx)⟩⟩⟩
  obtain ⟨S⟩ := nonempty_compression inj (j + 1) null (j + 1) le_rfl
  obtain ⟨z, hz, rfl⟩ := (singularComplex ℤ (Cover U φ)).exists_representative (j + 1) x
  let s : C(ULift.{u} U.space, ULift.{u} U.space × (ULift.{v} C(M, I) → I)) :=
    ⟨fun y => (y, fun _ => 0), continuous_id.prodMk continuous_const⟩
  have homotopic : ContinuousMap.Homotopic ι (s.comp f') := by
    refine ⟨⟨⟨fun q => (f' q.2, fun g => unitInterval.symm q.1 * e q.2 g), ?_⟩, fun a => ?_,
      fun a => ?_⟩⟩
    · refine (f'.continuous.comp continuous_snd).prodMk (continuous_pi fun g => ?_)
      exact Continuous.subtype_mk ((continuous_subtype_val.comp
        (unitInterval.continuous_symm.comp continuous_fst)).mul
        (continuous_subtype_val.comp ((continuous_apply g).comp
          (e.continuous.comp continuous_snd)))) _
    · refine Prod.ext rfl (funext fun g => ?_)
      change unitInterval.symm 0 * e a g = e a g
      rw [unitInterval.symm_zero, one_mul]
    · refine Prod.ext rfl (funext fun g => ?_)
      change unitInterval.symm 1 * e a g = 0
      rw [unitInterval.symm_one, zero_mul]
  have zero : Homology.map ℤ ι (j + 1)
      ((singularComplex ℤ (Cover U φ)).cycleClass z hz) = 0 := by
    rw [Homology.map_eq_of_homotopic ℤ homotopic, Homology.map_comp, LinearMap.comp_apply]
    change Homology.map ℤ s (j + 1) (Homology.map ℤ (up.comp f) (j + 1) _) = 0
    rw [Homology.map_comp, LinearMap.comp_apply]
    change Homology.map ℤ s (j + 1) (Homology.map ℤ up (j + 1)
      ((inducedMap ℤ f).homologyMap (j + 1) _)) = 0
    rw [hx, map_zero, map_zero]
  change (inducedMap ℤ ι).homologyMap (j + 1) _ = 0 at zero
  rw [ChainMap.homologyMap_cycleClass,
    (singularComplex ℤ (ULift.{u} U.space × (ULift.{v} C(M, I) → I))).cycleClass_eq_zero_iff]
    at zero
  obtain ⟨c, hc⟩ := zero
  replace hc : push ℤ ι (j + 1) z = Chains.boundary ℤ (j + 1) c := hc.symm
  let r : Chains ℤ (ULift.{u} U.space × (ULift.{v} C(M, I) → I)) (j + 1) →ₗ[ℤ]
      Chains ℤ (Cover U φ) (j + 1) :=
    linearExtend fun τ => generator ((pathRetraction ι).comp (S.lift (j + 1) τ))
  have rz : r (push ℤ ι (j + 1) z) = z := by
    have retr : r.comp (push ℤ ι (j + 1)) = LinearMap.id := by
      refine hom_ext fun τ => ?_
      rw [LinearMap.comp_apply, push_generator, linearExtend_generator, S.base (j + 1) le_rfl,
        LinearMap.id_apply, ← ContinuousMap.comp_assoc, pathRetraction_comp_pathSection,
        ContinuousMap.id_comp]
    exact LinearMap.congr_fun retr z
  choose g hg hend using
    fun τ : C(Simplex (j + 1 + 1), ULift.{u} U.space × (ULift.{v} C(M, I) → I)) =>
    S.exists_boundary_lift τ
  let F := {w : MappingPathSpace f' // pathEnd f' w = ULift.up e₀}
  have lift : ∀ τ : C(Simplex (j + 1 + 1), ULift.{u} U.space × (ULift.{v} C(M, I) → I)),
      ∃ K : C(SimplexBoundary.boundary (j + 1 + 1), F),
        ((pathRetraction f').comp ⟨Subtype.val, continuous_subtype_val⟩).comp K =
          (pathRetraction ι).comp (g τ) := by
    intro τ
    let τ₁ : C(Simplex (j + 1 + 1), U.space) := dn.comp (ContinuousMap.fst.comp τ)
    let c₀ : Simplex (j + 1 + 1) := vertex 0
    obtain ⟨H⟩ : τ₁.Homotopic (ContinuousMap.const _ e₀) := by
      have h : τ₁.Homotopic (ContinuousMap.const _ (τ₁ c₀)) :=
        ⟨⟨⟨fun q => τ₁ (mixSimplex q.2 c₀ q.1), τ₁.continuous.comp
          (continuous_mixSimplex continuous_snd continuous_const continuous_fst)⟩,
          fun x => congrArg τ₁ (mixSimplex_zero _ _),
          fun x => congrArg τ₁ (mixSimplex_one _ _)⟩⟩
      exact h.trans ⟨(PathConnectedSpace.somePath (τ₁ c₀) e₀).toHomotopyConst⟩
    let γ₁ : ∀ s : SimplexBoundary.boundary (j + 1 + 1), Path (f (g τ s).1.1) (τ₁ s.1) :=
      fun s =>
      { toFun := fun t => ((g τ s).1.2 t).1.down
        continuous_toFun := continuous_uliftDown.comp
          (continuous_fst.comp (g τ s).1.2.continuous)
        source' := congrArg (fun q => q.1.down) (g τ s).2
        target' := congrArg (fun q => q.1.down) (hend τ s) }
    let γ₂ : ∀ s : SimplexBoundary.boundary (j + 1 + 1), Path (τ₁ s.1) e₀ := fun s =>
      H.evalAt s.1
    have c₁ : Continuous ↿γ₁ := by
      have h : Continuous fun q : SimplexBoundary.boundary (j + 1 + 1) × I =>
          (g τ q.1).1.2 q.2 := continuous_eval.comp
        ((continuous_snd.comp (continuous_subtype_val.comp
          ((g τ).continuous.comp continuous_fst))).prodMk continuous_snd)
      exact continuous_uliftDown.comp (continuous_fst.comp h)
    have c₂ : Continuous ↿γ₂ := H.continuous.comp
      (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
    have c := Path.trans_continuous_family γ₁ c₁ γ₂ c₂
    let P : C(SimplexBoundary.boundary (j + 1 + 1), C(I, ULift.{u} U.space)) :=
      ContinuousMap.curry ⟨_, continuous_uliftUp.comp c⟩
    have P0 : ∀ s, P s 0 = f' (g τ s).1.1 := fun s =>
      congrArg ULift.up ((γ₁ s).trans (γ₂ s)).source
    have P1 : ∀ s, P s 1 = ULift.up e₀ := fun s =>
      congrArg ULift.up ((γ₁ s).trans (γ₂ s)).target
    exact ⟨⟨fun s => ⟨⟨((g τ s).1.1, P s), P0 s⟩, P1 s⟩,
      (((continuous_fst.comp (continuous_subtype_val.comp (g τ).continuous)).prodMk
        P.continuous).subtype_mk _).subtype_mk _⟩, rfl⟩
  choose K hK using lift
  let ε : Fin (j + 1 + 2) → C(Simplex (j + 1), SimplexBoundary.boundary (j + 1 + 1)) :=
    fun i => ⟨fun p => ⟨facet i p, SimplexBoundary.facet_mem_boundary i p⟩,
      (facet i).continuous.subtype_mk _⟩
  let w : Chains ℤ (SimplexBoundary.boundary (j + 1 + 1)) (j + 1) :=
    ∑ i : Fin (j + 1 + 2), (-1 : ℤ) ^ i.val • generator (ε i)
  have wc : Chains.boundary ℤ j w = 0 := by
    let val : C(SimplexBoundary.boundary (j + 1 + 1), Simplex (j + 1 + 1)) :=
      ⟨Subtype.val, continuous_subtype_val⟩
    have hw : push ℤ val (j + 1) w =
        Chains.boundary ℤ (j + 1) (generator (ContinuousMap.id (Simplex (j + 1 + 1)))) := by
      rw [boundary_generator, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, push_generator]
      rfl
    refine push_injective val Subtype.val_injective j ?_
    rw [push_boundary, hw, map_zero]
    exact (singularComplex ℤ (Simplex (j + 1 + 1))).d_sq j _
  let T : Chains ℤ (ULift.{u} U.space × (ULift.{v} C(M, I) → I)) (j + 1 + 1) →ₗ[ℤ]
      Chains ℤ F (j + 1) :=
    linearExtend fun τ => push ℤ (K τ) (j + 1) w
  have Tc : Chains.boundary ℤ j (T c) = 0 := by
    have h : (Chains.boundary ℤ j).comp T = 0 := by
      refine hom_ext fun τ => ?_
      rw [LinearMap.comp_apply, linearExtend_generator, LinearMap.zero_apply, ← push_boundary,
        wc, map_zero]
    exact LinearMap.congr_fun h c
  let pr : C(F, Cover U φ) := (pathRetraction f').comp ⟨Subtype.val, continuous_subtype_val⟩
  have prT : push ℤ pr (j + 1) (T c) = z := by
    have h : (push ℤ pr (j + 1)).comp T = r.comp (Chains.boundary ℤ (j + 1)) := by
      refine hom_ext fun τ => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, linearExtend_generator,
        boundary_generator, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, map_smul, push_generator, push_generator,
        linearExtend_generator, ← ContinuousMap.comp_assoc, hK]
      congr 2
      exact ContinuousMap.ext fun p => congrArg (fun q => q.1.1) (hg τ i p)
    exact (LinearMap.congr_fun h c).trans ((congrArg r hc.symm).trans rz)
  have Tcyc : T c ∈ (singularComplex ℤ F).cycles (j + 1) :=
    ((singularComplex ℤ F).mem_cycles_succ j _).2 Tc
  have class_eq : Homology.map ℤ pr (j + 1) ((singularComplex ℤ F).cycleClass (T c) Tcyc) =
      (singularComplex ℤ (Cover U φ)).cycleClass z hz := by
    refine ((inducedMap ℤ pr).homologyMap_cycleClass Tcyc).trans ?_
    exact congrArg ((singularComplex ℤ (Cover U φ)).quotientMap (j + 1)) (Subtype.ext prT)
  have nullF : ∀ m ≤ j + 1, ∀ v : C(SimplexBoundary.boundary m, F),
      ∃ w, v.Homotopic (ContinuousMap.const _ w) := by
    intro m hm v
    let a : C(SimplexBoundary.boundary m, Cover U φ) := pr.comp v
    let δ : SimplexBoundary.boundary m × I → ULift.{u} U.space × (ULift.{v} C(M, I) → I) :=
      fun q => ((v q.1).1.1.2 q.2, fun k => mixI q.2 (e (a q.1) k) 0)
    have δc : Continuous δ := by
      have h : Continuous fun q : SimplexBoundary.boundary m × I => (v q.1).1.1.2 q.2 :=
        continuous_eval.comp ((continuous_snd.comp (continuous_subtype_val.comp
          (continuous_subtype_val.comp (v.continuous.comp continuous_fst)))).prodMk
            continuous_snd)
      exact h.prodMk (continuous_pi fun k =>
        continuous_mixI continuous_snd
        (((continuous_apply k).comp e.continuous).comp (a.continuous.comp continuous_fst))
        continuous_const)
    let Δ : C(SimplexBoundary.boundary m,
        C(I, ULift.{u} U.space × (ULift.{v} C(M, I) → I))) :=
      ContinuousMap.curry ⟨δ, δc⟩
    have Δ0 : ∀ s, Δ s 0 = ι (a s) := fun s =>
      Prod.ext (v s).1.2 (funext fun k => mixI_zero _ _)
    have Δ1 : ∀ s, Δ s 1 = (ULift.up e₀, fun _ => 0) := fun s =>
      Prod.ext (v s).2 (funext fun k => mixI_one _ _)
    let v' : C(SimplexBoundary.boundary m, PathFibre ι (ULift.up e₀, fun _ => 0)) :=
      ⟨fun s => ⟨⟨(a s, Δ s), Δ0 s⟩, Δ1 s⟩,
        ((a.continuous.prodMk Δ.continuous).subtype_mk _).subtype_mk _⟩
    obtain ⟨w', hw'⟩ := null m hm _ v'
    have hP : ∀ q : PathFibre ι (ULift.up e₀, fun _ => 0),
        (ContinuousMap.fst.comp q.1.1.2) 0 = f' q.1.1.1 := fun q => congrArg Prod.fst q.1.2
    let P : C(PathFibre ι (ULift.up e₀, fun _ => 0), F) :=
      ⟨fun q => ⟨⟨(q.1.1.1, ContinuousMap.fst.comp q.1.1.2), hP q⟩, congrArg Prod.fst q.2⟩,
        ((((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
          ((ContinuousMap.continuous_postcomp ContinuousMap.fst).comp
            (continuous_snd.comp (continuous_subtype_val.comp
              continuous_subtype_val)))).subtype_mk _).subtype_mk _)⟩
    have hPv : P.comp v' = v := rfl
    refine ⟨P w', ?_⟩
    have h := (ContinuousMap.Homotopic.refl P).comp hw'
    rwa [hPv] at h
  have : Small.{0} F := by
    have := (small_paths_universalCover U).1
    have := (small_paths_universalCover U).2
    have : Small.{0} (Cover U φ) := small_of_injective
      (f := fun a : Cover U φ => (a.1 : M × U.space)) fun _ _ h => Subtype.ext h
    refine small_of_injective (f := fun q : F => (q.1.1.1, dn.comp q.1.1.2)) fun p q h => ?_
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    exact Subtype.ext (Subtype.ext (Prod.ext h₁ (ContinuousMap.ext fun t =>
      ULift.down_injective (DFunLike.congr_fun h₂ t))))
  have : Nonempty F := by
    obtain ⟨a⟩ := (inferInstance : Nonempty (Cover U φ))
    let p := PathConnectedSpace.somePath (f' a) (ULift.up e₀)
    exact ⟨⟨⟨(a, p.toContinuousMap), p.source⟩, p.target⟩⟩
  obtain ⟨G, w₀, hw₀, hG⟩ := exists_sphere_map_of_boundary_null hj nullF
    ((singularComplex ℤ F).cycleClass (T c) Tcyc)
  have gen : ∀ y : Homology ℤ (HandleSphere (j + 1 + 1)) (j + 1),
      ∃ n : ℤ, y = n • sphereClass (j + 1) := by
    refine Classical.epsilon_spec (p := fun z : Homology ℤ (HandleSphere (j + 1 + 1)) (j + 1) =>
      ∀ y, ∃ n : ℤ, y = n • z) ?_
    obtain ⟨z, hz⟩ := (Novikov.HomotopySphere.OddSurgery.isAddCyclic_homology_sphere (j + 1)
      (by omega)).exists_generator
    refine ⟨z, fun y => ?_⟩
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (hz y)
    exact ⟨n, hn.symm⟩
  obtain ⟨a, ha⟩ := gen w₀
  obtain ⟨b, hb⟩ := AddSubgroup.mem_zmultiples_iff.1
    (show sphereClass (j + 1) ∈ AddSubgroup.zmultiples w₀ by rw [hw₀]; trivial)
  have hab : b * a = 1 := by
    have h : (b * a - 1) • sphereClass (j + 1) = 0 := by
      rw [sub_smul, one_smul, mul_smul, ← ha, hb, sub_self]
    exact sub_eq_zero.1 (eq_zero_of_zsmul_sphereClass (by omega) _ h)
  have hclass : a • sphereImage (pr.comp G) =
      (singularComplex ℤ (Cover U φ)).cycleClass z hz := by
    rw [← class_eq, ← hG, ha, map_zsmul, map_zsmul]
    congr 1
    exact LinearMap.congr_fun (Homology.map_comp ℤ G pr (j + 1)) (sphereClass (j + 1))
  have sphere : ∃ K₀ : C(HandleSphere (j + 1 + 1), F),
      sphereImage (pr.comp K₀) = (singularComplex ℤ (Cover U φ)).cycleClass z hz := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (mul_comm b a ▸ hab) with h | h
    · rw [h, one_smul] at hclass
      exact ⟨G, hclass⟩
    · rw [h, neg_one_zsmul] at hclass
      refine ⟨G.comp ⟨sphereReflection (j + 1), (sphereReflection (j + 1)).continuous⟩, ?_⟩
      rw [← hclass]
      exact sphereImage_comp_sphereReflection (j + 1) (by omega) (pr.comp G)
  obtain ⟨K₀, hK₀⟩ := sphere
  have hΓ : Continuous fun q : I × HandleSphere (j + 1 + 1) => (K₀ q.2).1.1.2 q.1 :=
    continuous_eval.comp
      ((continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp
        (K₀.continuous.comp continuous_snd)))).prodMk continuous_fst)
  let Γ : C(I × HandleSphere (j + 1 + 1), U.space) := dn.comp ⟨_, hΓ⟩
  obtain ⟨α, hα⟩ := exists_sphereDatum_of_nullhomotopy (φ := f) (pr.comp K₀) Γ e₀
    (fun z => congrArg ULift.down (K₀ z).1.2) fun z => congrArg ULift.down (K₀ z).2
  exact ⟨α, hα ▸ hK₀⟩

end Novikov.WallSurgery.Odd
