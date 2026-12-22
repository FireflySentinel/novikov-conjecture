module

public import Novikov.WallSurgery.Normal.Basic
public import Novikov.WallSurgery.Normal.BelowMiddle
public import Novikov.HomotopySphere.Framed.Parallelizable.NormalFrame
public import Novikov.HomotopySphere.Framed.Parallelizable.NullHomotopic
public import Novikov.HomotopySphere.Framed.Obstruction.FreeClass
public import Novikov.HomotopySphere.PontryaginThom
public import Novikov.HomotopySphere.OddSurgery.Modification
public import Novikov.SmoothCobordism.Slide.Reverse
public import Mathlib.Geometry.Manifold.WhitneyEmbedding
public import Mathlib.Topology.Compactification.OnePoint.Sphere

@[expose] public section

noncomputable section

open Set Function Metric Topology Module
open scoped Manifold ContDiff unitInterval Topology.Homotopy

namespace Novikov.HomotopySphere.EvenSurgery.Closing

open SmoothCobordism (closedModel cobordismModel CompactManifold BoundaryParametrization
  RelativeCobordism HandleSphere IsCorner)
open WallSurgery.Normal (ProjectionBundle StableFraming NormalMap NormalBordism NormalBordant
  IsConnectedMap SphereDatum sphereToBall)

universe u v

open Framed (HasFrame hasFrame_of_hasFrame_prod_euclidean
  hasFrame_of_hasFrame_prod_of_nullhomotopic)

def nullBundle (X : Type v) [TopologicalSpace X] : ProjectionBundle X where
  amb := 0
  rank := 0
  proj := ContinuousMap.const X 0
  idem _ := by
    ext v
    rfl
  finrank_range _ := Module.finrank_zero_of_subsingleton

instance finiteCWPoint : RelCWComplex.Finite (univ : Set PUnit.{v + 1}) where
  eventually_isEmpty_cell := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    exact inferInstanceAs (IsEmpty PEmpty)
  finite_cell m := by
    cases m with
    | zero => exact inferInstanceAs (Finite (univ : Set PUnit.{v + 1}))
    | succ j => exact inferInstanceAs (Finite PEmpty)

theorem exists_stableFraming_of_isParallelizable {n : ℕ}
    (V : CompactManifold.{u} (manifoldModel (n + 1))) (hV : IsParallelizable V)
    (η : ProjectionBundle V) (ha : η.amb = 0) (hr : η.rank = 0) :
    Nonempty (StableFraming (manifoldModel (n + 1)) η 0) := by
  obtain ⟨Φ, hΦ, hΦl⟩ := hV
  have : Subsingleton (Fin η.amb → ℝ) := by
    rw [ha]
    infer_instance
  have : Subsingleton (Fin η.rank → ℝ) := by
    rw [hr]
    infer_instance
  let L (x : V) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
    (IsLinearMap.mk' _ (hΦl x)).toContinuousLinearMap
  have hΦL (x : V) (v : Fin (n + 1) → ℝ) : Φ ⟨x, v⟩ = (x, L x v) :=
    Prod.ext (hΦ _) rfl
  refine ⟨{
    toFun := fun x => ((L x).comp (ContinuousLinearMap.fst ℝ (Fin (n + 1) → ℝ)
      ((Fin η.amb → ℝ) × (Fin 0 → ℝ)))).prod 0
    continuous := ?_
    apply_proj := fun _ _ _ _ => rfl
    bijOn := fun x => ⟨fun _ _ => mem_univ _, ?_, ?_⟩ }⟩
  · exact (continuous_snd.comp (Φ.continuous.comp continuous_fst)).prodMk continuous_const
  · intro p _ q _ h
    have h₁ : L x p.1 = L x q.1 := (Prod.ext_iff.1 h).1
    have h₂ : Φ ⟨x, p.1⟩ = Φ ⟨x, q.1⟩ := by
      refine (hΦL x p.1).trans (Eq.trans ?_ (hΦL x q.1).symm)
      rw [h₁]
    exact Prod.ext (congrArg (fun z : TangentBundle (manifoldModel (n + 1)) V =>
      (show Fin (n + 1) → ℝ from z.2)) (Φ.injective h₂)) (Subsingleton.elim _ _)
  · intro y _
    obtain ⟨⟨z, v⟩, hz⟩ := Φ.surjective (x, y.1)
    have hzx : z = x := (hΦ ⟨z, v⟩).symm.trans (congrArg Prod.fst hz)
    subst hzx
    refine ⟨(v, 0, 0), ?_, Prod.ext (congrArg Prod.snd ((hΦL z v).symm.trans hz))
      (Subsingleton.elim _ _)⟩
    exact Subsingleton.elim (α := Fin η.amb → ℝ) _ _

theorem isConnectedBelow_of_isConnectedMap {V : Type u} [TopologicalSpace V]
    (φ : C(V, PUnit.{v + 1})) {k : ℕ} (hk : 1 ≤ k) (h : IsConnectedMap k φ) :
    OddSurgery.IsConnectedBelow k V := by
  have extend (q : ℕ) (hq : q ≤ k) (f : C(HandleSphere q, V)) :
      ∃ g : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, V),
        ∀ z, g (sphereToBall z) = f z := by
    obtain ⟨g, hg, -⟩ := h q hq ⟨f, ContinuousMap.const _ PUnit.unit, fun _ => rfl⟩
    exact ⟨g, hg⟩
  have : Nonempty V := by
    obtain ⟨g, -⟩ := extend 0 (Nat.zero_le _)
      ⟨fun z => isEmptyElim z, continuous_of_discreteTopology⟩
    exact ⟨g ⟨0, mem_closedBall_self zero_le_one⟩⟩
  have joined (a b : V) : Joined a b := by
    have unit (z : HandleSphere 1) : z.1 0 = 1 ∨ z.1 0 = -1 := by
      have hz : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.1 z.2
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_one, Real.norm_eq_abs,
        sq_abs, sq_eq_one_iff] at hz
      exact hz
    have pos : IsClopen {z : HandleSphere 1 | 0 < z.1 0} := by
      have c : Continuous fun z : HandleSphere 1 => z.1 0 :=
        (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp continuous_subtype_val
      refine ⟨?_, isOpen_lt continuous_const c⟩
      have e : {z : HandleSphere 1 | 0 < z.1 0} = {z : HandleSphere 1 | 0 ≤ z.1 0} := by
        ext z
        change 0 < z.1 0 ↔ 0 ≤ z.1 0
        rcases unit z with hz | hz <;> rw [hz] <;> norm_num
      rw [e]
      exact isClosed_le continuous_const c
    classical
    let f : C(HandleSphere 1, V) := ⟨fun z => if 0 < z.1 0 then a else b, by
      refine (IsLocallyConstant.iff_isOpen_fiber.2 fun y => ?_).continuous
      have e : (fun z : HandleSphere 1 => if 0 < z.1 0 then a else b) ⁻¹' {y} =
          {z | 0 < z.1 0 ∧ a = y} ∪ {z | ¬0 < z.1 0 ∧ b = y} := by
        ext z
        change (if 0 < z.1 0 then a else b) = y ↔
          (0 < z.1 0 ∧ a = y) ∨ (¬0 < z.1 0 ∧ b = y)
        by_cases hz : 0 < z.1 0
        · rw [ite_eq_left hz]
          exact ⟨fun h => Or.inl ⟨hz, h⟩, fun h => h.elim And.right fun h => absurd hz h.1⟩
        · rw [ite_eq_right hz]
          exact ⟨fun h => Or.inr ⟨hz, h⟩, fun h => h.elim (fun h => absurd h.1 hz) And.right⟩
      rw [e]
      refine IsOpen.union ?_ ?_
      · by_cases hy : a = y
        · simp only [hy, and_true]
          exact pos.isOpen
        · simp only [hy, and_false, ofPred_false]
          exact isOpen_empty
      · by_cases hy : b = y
        · simp only [hy, and_true]
          exact pos.compl.isOpen
        · simp only [hy, and_false, ofPred_false]
          exact isOpen_empty⟩
    obtain ⟨g, hg⟩ := extend 1 hk f
    have m (s : ℝ) (hs : |s| = 1) : (EuclideanSpace.single (0 : Fin 1) s) ∈
        sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
      rw [mem_sphere_zero_iff_norm, PiLp.norm_single, Real.norm_eq_abs, hs]
    have : PathConnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
      isPathConnected_iff_pathConnectedSpace.1 ((convex_closedBall _ _).isPathConnected
        ⟨0, mem_closedBall_self zero_le_one⟩)
    let za : HandleSphere 1 := ⟨_, m 1 abs_one⟩
    let zb : HandleSphere 1 := ⟨_, m (-1) (by rw [abs_neg, abs_one])⟩
    have ha : g (sphereToBall za) = a := by
      rw [hg]
      exact ite_eq_left (show 0 < (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 by simp)
    have hb : g (sphereToBall zb) = b := by
      rw [hg]
      exact ite_eq_right (show ¬0 < (EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)) 0 by simp)
    rw [← ha, ← hb]
    exact (PathConnectedSpace.joined _ _).map g.continuous
  refine ⟨⟨this, joined⟩, fun i hi hik x => ?_⟩
  have : NeZero i := ⟨hi.ne'⟩
  have trivial (α : HomotopyGroup.Pi i V x) :
      α = Quotient.mk _ (GenLoop.const : GenLoop (Fin i) V x) := by
    induction α using Quotient.inductionOn with
    | h β =>
      obtain ⟨G, hG, hGβ⟩ := exists_basedMap_loop β
      let e : OnePoint (Fin i → ℝ) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (i + 1))) 1 :=
        onePointEquivSphereOfFinrankEq (by rw [finrank_fin_fun, Fintype.card_fin])
      obtain ⟨g, hg⟩ := extend (i + 1) hik (G.comp (e.symm : C(_, OnePoint (Fin i → ℝ))))
      let j (c : Fin i → I) : EuclideanSpace ℝ (Fin (i + 1)) := (e (cubeCollapse i c)).1
      have mem (p : I × (Fin i → I)) :
          (1 - (p.1 : ℝ)) • j p.2 + (p.1 : ℝ) • (e OnePoint.infty).1 ∈
            closedBall (0 : EuclideanSpace ℝ (Fin (i + 1))) 1 :=
        convex_closedBall _ _ (sphere_subset_closedBall (e _).2)
          (sphere_subset_closedBall (e _).2) (sub_nonneg.2 p.1.2.2) p.1.2.1
          (sub_add_cancel _ _)
      have jc : Continuous j := continuous_subtype_val.comp
        (e.continuous.comp (cubeCollapse i).continuous)
      have time : Continuous fun p : I × (Fin i → I) => (p.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      have path : Continuous fun p : I × (Fin i → I) =>
          (1 - (p.1 : ℝ)) • j p.2 + (p.1 : ℝ) • (e OnePoint.infty).1 :=
        ((continuous_const.sub time).smul (jc.comp continuous_snd)).add
          (time.smul continuous_const)
      refine Quotient.sound ⟨{
        toFun := fun p => g ⟨_, mem p⟩
        continuous_toFun := g.continuous.comp (path.subtype_mk _)
        map_zero_left := fun c => ?_
        map_one_left := fun c => ?_
        prop' := fun t c hc => ?_ }⟩
      · have z : (⟨_, mem (0, c)⟩ : closedBall (0 : EuclideanSpace ℝ (Fin (i + 1))) 1) =
            sphereToBall (e (cubeCollapse i c)) := by
          refine Subtype.ext ?_
          change (1 - ((0 : I) : ℝ)) • j c + ((0 : I) : ℝ) • (e OnePoint.infty).1 = j c
          rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
        change g _ = β.1 c
        rw [z, hg, ← hGβ]
        exact congrArg G (e.symm_apply_apply _)
      · have z : (⟨_, mem (1, c)⟩ : closedBall (0 : EuclideanSpace ℝ (Fin (i + 1))) 1) =
            sphereToBall (e OnePoint.infty) := by
          refine Subtype.ext ?_
          change (1 - ((1 : I) : ℝ)) • j c + ((1 : I) : ℝ) • (e OnePoint.infty).1 =
            (e OnePoint.infty).1
          rw [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
        change g _ = x
        rw [z, hg]
        exact (congrArg G (e.symm_apply_apply _)).trans hG
      · have jinf : j c = (e OnePoint.infty).1 :=
          congrArg (fun y => (e y).1) (cubeCollapse_boundary hc)
        have z : (⟨_, mem (t, c)⟩ : closedBall (0 : EuclideanSpace ℝ (Fin (i + 1))) 1) =
            sphereToBall (e OnePoint.infty) := by
          refine Subtype.ext ?_
          change (1 - (t : ℝ)) • j c + (t : ℝ) • (e OnePoint.infty).1 = (e OnePoint.infty).1
          rw [jinf, ← add_smul, sub_add_cancel, one_smul]
        change g _ = β.1 c
        rw [z, hg, β.2 c hc]
        exact (congrArg G (e.symm_apply_apply _)).trans hG
  exact ⟨fun a b => (trivial a).trans (trivial b).symm⟩

section Parallel

variable {n s : ℕ} {V : CompactManifold.{u} (manifoldModel (n + 1))}
  {B : CompactManifold.{u} (closedModel n)} {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def tangentProjection (j : V → F) (x : V) : F →L[ℝ] F :=
  ContinuousLinearMap.id ℝ F - Framed.normalProjection (manifoldModel (n + 1)) j x

theorem tangentProjection_properties (j : V → F)
    (hji : ∀ x (v : TangentSpace (manifoldModel (n + 1)) x),
      mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, F) j x v = 0 → v = 0) (x : V) :
    (∀ v, tangentProjection j x (tangentProjection j x v) = tangentProjection j x v) ∧
    (∀ v : Fin (n + 1) → ℝ, Framed.normalProjection (manifoldModel (n + 1)) j x
      (mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, F) j x v) = 0) ∧
    (∀ v : Fin (n + 1) → ℝ, tangentProjection j x
      (mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, F) j x v) =
        mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, F) j x v) ∧
    (∀ w, mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, F) j x
      (Framed.tangentPart (manifoldModel (n + 1)) j x w) = tangentProjection j x w) ∧
    Injective fun v : Fin (n + 1) → ℝ => mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, F) j x v := by
  have hPP (v : F) : Framed.normalProjection (manifoldModel (n + 1)) j x
      (Framed.normalProjection (manifoldModel (n + 1)) j x v) =
      Framed.normalProjection (manifoldModel (n + 1)) j x v :=
    DFunLike.congr_fun (Framed.normalProjection_idem (manifoldModel (n + 1)) hji x) v
  have hPdj (v : Fin (n + 1) → ℝ) : Framed.normalProjection (manifoldModel (n + 1)) j x
      (mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, F) j x v) = 0 :=
    Framed.normalProjection_mfderiv (manifoldModel (n + 1)) hji x v
  have hQv (v : F) : tangentProjection j x v =
      v - Framed.normalProjection (manifoldModel (n + 1)) j x v := rfl
  refine ⟨fun v => ?_, hPdj, fun v => ?_,
    fun w => Framed.mfderiv_tangentPart (manifoldModel (n + 1)) x w, ?_⟩
  · have h0 : Framed.normalProjection (manifoldModel (n + 1)) j x (tangentProjection j x v) = 0 := by
      rw [hQv, map_sub, hPP, sub_self]
    rw [hQv (tangentProjection j x v), h0, sub_zero]
  · exact (hQv _).trans ((congrArg
      (fun w => mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, F) j x v - w) (hPdj v)).trans (sub_zero _))
  · exact (injective_iff_map_eq_zero
      (mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, F) j x)).2 fun v hv => hji x v hv

theorem hasFrame_tangent_of_stableFraming {j : V → F}
    (hj : ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, F) ∞ j)
    (hji : ∀ x (v : TangentSpace (manifoldModel (n + 1)) x),
      mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, F) j x v = 0 → v = 0)
    (η : ProjectionBundle V) (ha : η.amb = 0) (hr : η.rank = 0)
    (Gs : StableFraming (manifoldModel (n + 1)) η (s + 1)) :
    HasFrame (EuclideanSpace ℝ (Fin (n + 1 + (s + 1))))
      (fun x => (tangentProjection j x).prodMap
        (ContinuousLinearMap.id ℝ (Fin (s + 1) → ℝ))) := by
  have : Subsingleton (Fin η.amb → ℝ) := by
    rw [ha]
    infer_instance
  have : Subsingleton (Fin η.rank → ℝ) := by
    rw [hr]
    infer_instance
  set P := Framed.normalProjection (manifoldModel (n + 1)) j with hP
  set Q : V → F →L[ℝ] F := tangentProjection j with hQ
  have hPc : Continuous P := Framed.continuous_normalProjection (manifoldModel (n + 1)) hj hji
  have hQv : ∀ x v, Q x v = v - P x v := fun _ _ => rfl
  set dj : V → (Fin (n + 1) → ℝ) →L[ℝ] F := fun x => mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, F) j x with hdj
  have hPdj : ∀ x v, P x (dj x v) = 0 := fun x v => (tangentProjection_properties j hji x).2.1 v
  have hQdj : ∀ x v, Q x (dj x v) = dj x v := fun x v =>
    (tangentProjection_properties j hji x).2.2.1 v
  have hdjQ : ∀ x w, dj x (Framed.tangentPart (manifoldModel (n + 1)) j x w) = Q x w := fun x w =>
    (tangentProjection_properties j hji x).2.2.2.1 w
  have hdjinj : ∀ x, Injective (dj x) := fun x => (tangentProjection_properties j hji x).2.2.2.2
  set R := Fin (s + 1) → ℝ with hR
  set fr : (x : V) → ((Fin (n + 1) → ℝ) × (Fin η.amb → ℝ) × R) →L[ℝ]
      (Fin (n + 1) → ℝ) × (Fin η.rank → ℝ) × R := fun x => Gs.toFun x with hfr₀
  have frbij (x : V) : Bijective (fr x) := by
    have b := Gs.bijOn x
    refine ⟨fun p q h => b.injOn (Subsingleton.elim (α := Fin η.amb → ℝ) _ _)
      (Subsingleton.elim (α := Fin η.amb → ℝ) _ _) h, fun y => ?_⟩
    obtain ⟨p, -, hp⟩ := b.surjOn (mem_univ y)
    exact ⟨p, hp⟩
  set tang : V → (F × R) →L[ℝ] (Fin (n + 1) → ℝ) × (Fin η.amb → ℝ) × R := fun x =>
    ((Framed.tangentPart (manifoldModel (n + 1)) j x).comp (ContinuousLinearMap.fst ℝ F R)).prod
      ((0 : (F × R) →L[ℝ] (Fin η.amb → ℝ)).prod (ContinuousLinearMap.snd ℝ F R)) with htang
  set K : V → (F × R) →L[ℝ] ((Fin (n + 1) → ℝ) × R) × F := fun x =>
    (((ContinuousLinearMap.fst ℝ _ _).comp ((fr x).comp (tang x))).prod
      ((ContinuousLinearMap.snd ℝ _ R).comp ((ContinuousLinearMap.snd ℝ _ _).comp
        ((fr x).comp (tang x))))).prod ((P x).comp (ContinuousLinearMap.fst ℝ F R)) with hK
  have hframe (v : F × R) : Continuous fun x => fr x (tang x v) := by
    have h : Continuous fun x : V =>
        Gs.toFun x (Framed.tangentPart (manifoldModel (n + 1)) j x v.1, (0 : Fin η.amb → ℝ), v.2) :=
      Gs.continuous.comp
        (((Framed.continuous_tangentPart (manifoldModel (n + 1)) hj hji).comp
          (continuous_id.prodMk continuous_const)).prodMk
            (continuous_const.prodMk continuous_const))
    exact h
  have hKc : Continuous K := by
    refine continuous_clm_apply.2 fun v => ?_
    exact ((continuous_fst.comp (hframe v)).prodMk
      (continuous_snd.comp (continuous_snd.comp (hframe v)))).prodMk
        (hPc.clm_apply continuous_const)
  have Kinj (x : V) : Injective (K x) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hw
    change P x w.1 = 0 at h₂
    obtain ⟨h₃, h₄⟩ := Prod.mk.inj h₁
    change (fr x (tang x w)).1 = 0 at h₃
    change (fr x (tang x w)).2.2 = 0 at h₄
    have hfr0 : fr x (tang x w) = 0 := Prod.ext h₃ (Prod.ext (Subsingleton.elim _ _) h₄)
    have ht : tang x w = 0 := (frbij x).1 (hfr0.trans (map_zero (fr x)).symm)
    obtain ⟨t₁, t₂⟩ := Prod.mk.inj ht
    change Framed.tangentPart (manifoldModel (n + 1)) j x w.1 = 0 at t₁
    refine Prod.ext ?_ (Prod.ext_iff.1 t₂).2
    have hQ0 : Q x w.1 = 0 := by rw [← hdjQ, t₁, map_zero]
    rw [hQv, h₂, sub_zero] at hQ0
    exact hQ0
  set ep : EuclideanSpace ℝ (Fin (n + 1 + (s + 1))) ≃L[ℝ] (Fin (n + 1) → ℝ) × R :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [finrank_euclideanSpace_fin, finrank_prod, finrank_fin_fun, finrank_fin_fun]) with hep
  set eU : EuclideanSpace ℝ (Fin (finrank ℝ (F × R))) ≃L[ℝ] F × R :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin with heU
  set eG : (((Fin (n + 1) → ℝ) × R) × F) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (finrank ℝ (((Fin (n + 1) → ℝ) × R) × F))) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm with heG
  set D : V → EuclideanSpace ℝ (Fin (finrank ℝ (F × R))) →L[ℝ]
      EuclideanSpace ℝ (Fin (finrank ℝ (((Fin (n + 1) → ℝ) × R) × F))) := fun x =>
    (eG : (((Fin (n + 1) → ℝ) × R) × F) →L[ℝ] _).comp ((K x).comp (eU : _ →L[ℝ] F × R)) with hD
  have Dinj (x : V) : Injective (D x) := fun a b h =>
    eU.injective (Kinj x (eG.injective h))
  have Dc : Continuous D := continuous_const.clm_comp (hKc.clm_comp continuous_const)
  set C : V → EuclideanSpace ℝ (Fin (n + 1 + (s + 1))) →L[ℝ] F × R := fun x =>
    (eU : _ →L[ℝ] F × R).comp ((Framed.leftInverseMap (D x)).comp
      ((eG : (((Fin (n + 1) → ℝ) × R) × F) →L[ℝ] _).comp
        ((ContinuousLinearMap.inl ℝ ((Fin (n + 1) → ℝ) × R) F).comp
          (ep : EuclideanSpace ℝ (Fin (n + 1 + (s + 1))) →L[ℝ] (Fin (n + 1) → ℝ) × R)))) with hC
  set Qs : V → (F × R) →L[ℝ] (F × R) := fun x =>
    (Q x).prodMap (ContinuousLinearMap.id ℝ R) with hQs
  have value (x : V) (a : EuclideanSpace ℝ (Fin (n + 1 + (s + 1)))) (w : F × R)
      (hw : K x w = ((ep a), 0)) : C x a = w := by
    have e : eG ((ep a), 0) = D x (eU.symm w) := by
      change eG ((ep a), 0) = eG (K x (eU (eU.symm w)))
      rw [eU.apply_symm_apply, hw]
    change eU (Framed.leftInverseMap (D x) (eG ((ep a), 0))) = w
    rw [e, Framed.leftInverseMap_apply_self (Dinj x), eU.apply_symm_apply]
  have KQ (x : V) (v : Fin (n + 1) → ℝ) (c : R) :
      K x (dj x v, c) = (((fr x (v, 0, c)).1, (fr x (v, 0, c)).2.2), 0) := by
    have t : tang x (dj x v, c) = (v, 0, c) :=
      Prod.ext (Framed.tangentPart_mfderiv (manifoldModel (n + 1)) hji x v) rfl
    refine Prod.ext (Prod.ext ?_ ?_) (hPdj x v)
    · change (fr x (tang x (dj x v, c))).1 = _
      rw [t]
    · change (fr x (tang x (dj x v, c))).2.2 = _
      rw [t]
  have preimage (x : V) (a : EuclideanSpace ℝ (Fin (n + 1 + (s + 1)))) :
      ∃ (v : Fin (n + 1) → ℝ) (c : R), C x a = (dj x v, c) ∧
        ((fr x (v, 0, c)).1, (fr x (v, 0, c)).2.2) = ep a := by
    obtain ⟨y, hy⟩ := (frbij x).2 ((ep a).1, 0, (ep a).2)
    have hy' : (y.1, (0 : Fin η.amb → ℝ), y.2.2) = y :=
      Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) rfl)
    have e : ((fr x (y.1, 0, y.2.2)).1, (fr x (y.1, 0, y.2.2)).2.2) = ep a := by
      rw [hy', hy]
    exact ⟨y.1, y.2.2, value x a _ ((KQ x y.1 y.2.2).trans (by rw [e])), e⟩
  have hCfr : HasFrame (EuclideanSpace ℝ (Fin (n + 1 + (s + 1)))) Qs := by
    refine ⟨C, ?_, fun x => ?_, fun x => ?_⟩
    · have hL : Continuous fun x => Framed.leftInverseMap (D x) := by
        rw [← continuousOn_univ]
        exact Framed.continuousOn_leftInverseMap Dc.continuousOn fun x _ => Dinj x
      exact continuous_const.clm_comp (hL.clm_comp continuous_const)
    · intro a b h
      obtain ⟨v, c, h₁, e₁⟩ := preimage x a
      obtain ⟨v', c', h₂, e₂⟩ := preimage x b
      rw [h₁, h₂] at h
      obtain ⟨hv, hc⟩ := Prod.ext_iff.1 h
      have hv' : v = v' := hdjinj x hv
      refine ep.injective (e₁.symm.trans (Eq.trans ?_ e₂))
      rw [hv', show c = c' from hc]
    · apply Subset.antisymm
      · rintro _ ⟨a, rfl⟩
        obtain ⟨v, c, h₁, -⟩ := preimage x a
        change C x a ∈ range (Qs x)
        rw [h₁]
        exact ⟨(dj x v, c), Prod.ext (hQdj x v) rfl⟩
      · rintro _ ⟨⟨w, c⟩, rfl⟩
        set v := Framed.tangentPart (manifoldModel (n + 1)) j x w with hv
        have hw : Qs x (w, c) = (dj x v, c) := Prod.ext (hdjQ x w).symm rfl
        refine ⟨ep.symm ((fr x (v, 0, c)).1, (fr x (v, 0, c)).2.2), ?_⟩
        change C x _ = Qs x (w, c)
        rw [hw]
        exact value x _ _ ((KQ x v c).trans (by rw [ep.apply_symm_apply]))
  exact hCfr

set_option synthInstance.maxHeartbeats 100000 in
theorem isParallelizable_of_hasFrame_tangent [ConnectedSpace V] [Nonempty B] (hn : 1 ≤ n)
    (β : BoundaryParametrization B V) {j : V → F}
    (hj : ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, F) ∞ j)
    (hji : ∀ x (v : TangentSpace (manifoldModel (n + 1)) x),
      mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, F) j x v = 0 → v = 0)
    (hCfr : HasFrame (EuclideanSpace ℝ (Fin (n + 1 + (s + 1))))
      (fun x => (tangentProjection j x).prodMap
        (ContinuousLinearMap.id ℝ (Fin (s + 1) → ℝ)))) :
    IsParallelizable V := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set Q : V → F →L[ℝ] F := tangentProjection j with hQ
  have hPc : Continuous (Framed.normalProjection (manifoldModel (n + 1)) j) :=
    Framed.continuous_normalProjection (manifoldModel (n + 1)) hj hji
  have hQc : Continuous Q := continuous_const.sub hPc
  have hQQ : ∀ x v, Q x (Q x v) = Q x v := fun x v => (tangentProjection_properties j hji x).1 v
  have hQi : ∀ x, Q x * Q x = Q x := fun x => ContinuousLinearMap.ext (hQQ x)
  set dj : V → (Fin (n + 1) → ℝ) →L[ℝ] F := fun x => mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, F) j x with hdj
  have hQdj : ∀ x v, Q x (dj x v) = dj x v := fun x v =>
    (tangentProjection_properties j hji x).2.2.1 v
  have hdjQ : ∀ x w, dj x (Framed.tangentPart (manifoldModel (n + 1)) j x w) = Q x w := fun x w =>
    (tangentProjection_properties j hji x).2.2.2.1 w
  set R := Fin (s + 1) → ℝ with hR
  have hfr1 : HasFrame (EuclideanSpace ℝ (Fin (n + 2)))
      (fun x => (Q x).prodMap (ContinuousLinearMap.id ℝ ℝ)) := by
    refine hasFrame_of_hasFrame_prod_euclidean (manifoldModel (n + 1)) (k := n + 2) (by rw [finrank_fin_fun]; omega)
      s (fun x => (Q x).prodMap (ContinuousLinearMap.id ℝ ℝ))
      (fun x => ContinuousLinearMap.ext fun v => Prod.ext (hQQ x v.1) rfl) ?_
    obtain ⟨e1⟩ : Nonempty (R ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin s)) :=
      FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by
        rw [finrank_fin_fun, finrank_prod, finrank_self, finrank_euclideanSpace_fin]
        omega)
    let e2 : (F × R) ≃L[ℝ] (F × ℝ) × EuclideanSpace ℝ (Fin s) :=
      ((ContinuousLinearEquiv.refl ℝ F).prodCongr e1).trans
        (ContinuousLinearEquiv.prodAssoc ℝ F ℝ (EuclideanSpace ℝ (Fin s))).symm
    obtain ⟨e3⟩ : Nonempty (EuclideanSpace ℝ (Fin (n + 2 + s)) ≃L[ℝ]
        EuclideanSpace ℝ (Fin (n + 1 + (s + 1)))) :=
      FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by
        rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
        omega)
    exact HasFrame.conj e2 e3 (fun _ _ => rfl) hCfr
  have hbd : (manifoldModel (n + 1)).boundary V = range β := β.range_eq.symm
  have hfr2 : HasFrame (EuclideanSpace ℝ (Fin (n + 1))) Q := by
    refine hasFrame_of_hasFrame_prod_of_nullhomotopic (k := n + 1) hQi (fun u hu => ?_) hfr1
    exact Framed.exists_homotopy_const_of_boundary hn β.isSmoothEmbedding β.range_eq u hu
  obtain ⟨A, hA⟩ := hfr2
  set T : (Fin (n + 1) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm with hT
  set LC : V → F →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := fun x =>
    Framed.leftInverseMap (A x) with hLC
  have hLCc : Continuous LC := by
    rw [← continuousOn_univ]
    exact Framed.continuousOn_leftInverseMap hA.continuous.continuousOn fun x _ => hA.injective x
  have hALC : ∀ x v, A x (LC x (dj x v)) = dj x v := by
    intro x v
    have h2 : dj x v ∈ range (A x) := by
      rw [hA.range_eq x]
      exact ⟨dj x v, hQdj x v⟩
    obtain ⟨t, ht⟩ := h2
    rw [← ht, hLC]
    dsimp only
    rw [Framed.leftInverseMap_apply_self (hA.injective x)]
  have hQA : ∀ x t, Q x (A x t) = A x t := by
    intro x t
    have h2 : A x t ∈ range (Q x) := hA.range_eq x ▸ mem_range_self t
    obtain ⟨w, hw⟩ := h2
    rw [← hw, hQQ]
  set fw : TangentBundle (manifoldModel (n + 1)) V → V × (Fin (n + 1) → ℝ) := fun v =>
    (v.proj, T.symm (LC v.proj (dj v.proj v.2))) with hfw
  set bw : V × (Fin (n + 1) → ℝ) → TangentBundle (manifoldModel (n + 1)) V := fun p =>
    ⟨p.1, Framed.tangentPart (manifoldModel (n + 1)) j p.1 (A p.1 (T p.2))⟩ with hbw
  have hleft : ∀ v, bw (fw v) = v := by
    rintro ⟨x, v⟩
    have h2 : Framed.tangentPart (manifoldModel (n + 1)) j x (A x (T (T.symm (LC x (dj x v))))) = v := by
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact (congrArg (fun w => Framed.tangentPart (manifoldModel (n + 1)) j x w) (hALC x v)).trans
        (Framed.tangentPart_mfderiv (manifoldModel (n + 1)) hji x v)
    exact congrArg (fun w : Fin (n + 1) → ℝ => (⟨x, w⟩ : TangentBundle (manifoldModel (n + 1)) V)) h2
  have hright : ∀ p, fw (bw p) = p := by
    rintro ⟨x, t⟩
    refine Prod.ext rfl ?_
    change T.symm (LC x (dj x (Framed.tangentPart (manifoldModel (n + 1)) j x (A x (T t))))) = t
    rw [hdjQ, hQA, hLC]
    dsimp only
    rw [Framed.leftInverseMap_apply_self (hA.injective x), ContinuousLinearEquiv.symm_apply_apply]
  have hfwc : Continuous fw := by
    have hpr : Continuous fun v : TangentBundle (manifoldModel (n + 1)) V => v.proj :=
      FiberBundle.continuous_proj (Fin (n + 1) → ℝ) (TangentSpace (manifoldModel (n + 1)))
    have htm : Continuous fun v : TangentBundle (manifoldModel (n + 1)) V => dj v.proj v.2 := by
      have h2 := hj.continuous_tangentMap (mod_cast le_top)
      exact continuous_snd.comp
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).continuous.comp h2)
    exact hpr.prodMk (T.symm.continuous.comp ((hLCc.comp hpr).clm_apply htm))
  have hbwc : Continuous bw :=
    (Framed.continuous_tangentPart (manifoldModel (n + 1)) hj hji).comp
      (continuous_fst.prodMk ((hA.continuous.comp continuous_fst).clm_apply
        (T.continuous.comp continuous_snd)))
  refine ⟨⟨⟨fw, bw, hleft, hright⟩, hfwc, hbwc⟩, fun _ => rfl, fun x => ?_⟩
  exact ((T.symm : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] (Fin (n + 1) → ℝ)).comp
    ((LC x).comp (dj x))).toLinearMap.isLinear

set_option synthInstance.maxHeartbeats 100000 in
theorem exists_immersion_codim (V : CompactManifold.{u} (manifoldModel (n + 1))) :
    ∃ (N : ℕ) (j : V → EuclideanSpace ℝ (Fin N)),
      ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ j ∧
      ∀ x (v : TangentSpace (manifoldModel (n + 1)) x),
        mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) j x v = 0 → v = 0 := by
  obtain ⟨N, j₀, hj₀, -, hj₀d⟩ : ∃ (N : ℕ) (e : V → EuclideanSpace ℝ (Fin N)),
      ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e ∧
        IsClosedEmbedding e ∧ ∀ x : V, Injective
          (mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e x) :=
    exists_embedding_euclidean_of_compact
  exact ⟨N, j₀, hj₀, fun x v hv =>
    hj₀d x (hv.trans (map_zero (mfderiv (manifoldModel (n + 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin N)) j₀ x)).symm)⟩

theorem isParallelizable_of_stableFraming [ConnectedSpace V] [Nonempty B] (hn : 1 ≤ n)
    (β : BoundaryParametrization B V) (η : ProjectionBundle V) (ha : η.amb = 0)
    (hr : η.rank = 0) (G₀ : StableFraming (manifoldModel (n + 1)) η s) :
    IsParallelizable V := by
  obtain ⟨N, j, hj, hji⟩ := exists_immersion_codim (n := n) V
  exact isParallelizable_of_hasFrame_tangent hn β hj hji
    (hasFrame_tangent_of_stableFraming hj hji η ha hr (G₀.stabilize 1))

end Parallel

theorem exists_diffeomorph_of_boundaryParametrization {n : ℕ}
    {B B₁ : CompactManifold.{u} (closedModel n)}
    {V : CompactManifold.{u} (manifoldModel (n + 1))} (β : BoundaryParametrization B V)
    (β₁ : BoundaryParametrization B₁ V) :
    ∃ φ : B ≃ₘ⟮closedModel n, closedModel n⟯ B₁, ∀ b, β₁ (φ b) = β b := by
  let e := β.isSmoothEmbedding.isEmbedding.toHomeomorph
  let e₁ := β₁.isSmoothEmbedding.isEmbedding.toHomeomorph
  let φ : B ≃ₜ B₁ := e.trans ((Homeomorph.setCongr
    (β.range_eq.trans β₁.range_eq.symm)).trans e₁.symm)
  have h (b : B) : β₁ (φ b) = β b :=
    congrArg Subtype.val (e₁.apply_symm_apply _)
  have h' (b : B₁) : β (φ.symm b) = β₁ b := by rw [← h, φ.apply_symm_apply]
  have smooth : ContMDiff (closedModel n) (closedModel n) ∞ φ := fun b => by
    refine (ContMDiffAt.iff_comp_isImmersionAtOfComplement
      (β₁.isSmoothEmbedding.isImmersion.isImmersionOfComplement_complement (φ b))).2
      ⟨φ.continuous.continuousAt, ?_⟩
    rw [show (β₁ : B₁ → V) ∘ φ = β from funext h]
    exact β.isSmoothEmbedding.isImmersion.contMDiff b
  have smooth' : ContMDiff (closedModel n) (closedModel n) ∞ φ.symm := fun b => by
    refine (ContMDiffAt.iff_comp_isImmersionAtOfComplement
      (β.isSmoothEmbedding.isImmersion.isImmersionOfComplement_complement (φ.symm b))).2
      ⟨φ.symm.continuous.continuousAt, ?_⟩
    rw [show (β : B → V) ∘ φ.symm = β₁ from funext h']
    exact β₁.isSmoothEmbedding.isImmersion.contMDiff b
  exact ⟨⟨φ.toEquiv, smooth, smooth'⟩, h⟩

theorem exists_connected_bordant {n k : ℕ} (hk : 1 ≤ k) (h : 2 * k ≤ n + 1) (hn : 1 ≤ n)
    {B : CompactManifold.{u} (closedModel n)} [Nonempty B]
    {V : CompactManifold.{u} (manifoldModel (n + 1))} (β : BoundaryParametrization B V)
    (hV : IsParallelizable V) :
    ∃ (V' : CompactManifold.{u} (manifoldModel (n + 1))) (c : RelativeCobordism V V' B),
      c.boundary₀ = β ∧ IsParallelizable V' ∧ OddSurgery.IsConnectedBelow k V' ∧
        ∃ (η : ProjectionBundle c.total) (s : ℕ), η.amb = 0 ∧ η.rank = 0 ∧
          Nonempty (StableFraming (cobordismModel (n + 1)) η s) := by
  let ξ := nullBundle PUnit.{u + 1}
  obtain ⟨F₀⟩ := exists_stableFraming_of_isParallelizable V hV
    (ξ.pullback (ContinuousMap.const V PUnit.unit)) rfl rfl
  let P : NormalMap.{u} ξ (n + 1) := ⟨V, ContinuousMap.const V PUnit.unit, 0, F₀⟩
  obtain ⟨P', ⟨B₁, c, ⟨G⟩⟩, hconn⟩ :=
    WallSurgery.Normal.exists_normalBordant_isConnectedMap P (d := k) h
  have connected : OddSurgery.IsConnectedBelow k P'.manifold :=
    isConnectedBelow_of_isConnectedMap P'.map hk hconn
  obtain ⟨φ, hφ⟩ := exists_diffeomorph_of_boundaryParametrization β c.boundary₀
  let β' : BoundaryParametrization B P'.manifold :=
    { toFun := c.boundary₁ ∘ φ
      isSmoothEmbedding := SmoothCobordism.isSmoothEmbedding_comp_diffeomorph φ
        c.boundary₁.isSmoothEmbedding
      range_eq := by
        rw [← c.boundary₁.range_eq]
        exact φ.surjective.range_comp _ }
  have : PathConnectedSpace P'.manifold := connected.1
  have parallel : IsParallelizable P'.manifold :=
    isParallelizable_of_stableFraming hn β' (ξ.pullback P'.map) rfl rfl P'.framing
  let Φ := φ.prodCongr (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞)
  let c' : RelativeCobordism V P'.manifold B :=
    { boundary₀ := β
      boundary₁ := β'
      total := c.total
      lower := c.lower
      upper := c.upper
      side := c.side ∘ Φ
      lower_isSmoothEmbedding := c.lower_isSmoothEmbedding
      upper_isSmoothEmbedding := c.upper_isSmoothEmbedding
      side_isSmoothEmbedding := SmoothCobordism.isSmoothEmbedding_comp_diffeomorph Φ
        c.side_isSmoothEmbedding
      disjoint_lower_upper := c.disjoint_lower_upper
      side_zero := fun b => (c.side_zero (φ b)).trans (congrArg c.lower (hφ b))
      side_one := fun b => c.side_one (φ b)
      eq_zero_of_side_mem_lower := fun p hp => c.eq_zero_of_side_mem_lower (Φ p) hp
      eq_one_of_side_mem_upper := fun p hp => c.eq_one_of_side_mem_upper (Φ p) hp
      boundary_total := by
        rw [c.boundary_total, show range (c.side ∘ Φ) = range c.side from
          Φ.surjective.range_comp _]
      isCorner_side_zero := fun b => c.isCorner_side_zero (φ b)
      isCorner_side_one := fun b => c.isCorner_side_one (φ b) }
  exact ⟨P'.manifold, c', rfl, parallel, connected, ξ.pullback G.map, G.stab, rfl, rfl,
    ⟨G.framing⟩⟩

end Novikov.HomotopySphere.EvenSurgery.Closing
