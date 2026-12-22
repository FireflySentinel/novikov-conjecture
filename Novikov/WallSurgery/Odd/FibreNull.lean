module

public import Novikov.WallSurgery.Odd.RelativeInjective
public import Novikov.WallSurgery.Odd.SphereObstruction
public import Novikov.Fibering.Whitehead.Connected

@[expose] public section

noncomputable section

open Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains OAI.Topology.HomotopyGroup
open scoped unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.Serre Novikov.Fibering.Whitehead
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover sphereClass)

universe u v

variable {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) (e₀ : B)

theorem boundary_null_fibre (w₀ : HFibre f e₀) (m : ℕ)
    (lift : ∀ (a : C(SimplexBoundary.boundary m, A)) (D : C(Simplex m, B)),
      (∀ s, D s.1 = f (a s)) → ∃ h : C(Simplex m, A),
        (∀ s : SimplexBoundary.boundary m, h s.1 = a s) ∧
          (f.comp h).HomotopicRel D (SimplexBoundary.boundary m)) :
    ∀ v : C(SimplexBoundary.boundary m, HFibre f e₀),
      ∃ w, v.Homotopic (ContinuousMap.const _ w) := by
  intro v
  rcases m with _ | m
  · have : IsEmpty (SimplexBoundary.boundary 0) :=
      ⟨fun s => by
        obtain ⟨i, hi⟩ := s.2
        have h : (∑ k, s.1.1 k) = 1 := s.1.2.2
        rw [Fin.fin_one_eq_zero i] at hi
        rw [Fin.sum_univ_one] at h
        exact zero_ne_one (hi.symm.trans h)⟩
    refine ⟨w₀, ?_⟩
    rw [show v = ContinuousMap.const _ w₀ from ContinuousMap.ext fun s => isEmptyElim s]
  obtain ⟨e', he'⟩ := exists_simplex_ball_homeomorph (m + 1)
  have : CompactSpace (HandleSphere (m + 1)) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have bd : ∀ z : HandleSphere (m + 1),
      e'.symm (sphereToBall z) ∈ SimplexBoundary.boundary (m + 1) := fun z => by
    rw [he', e'.apply_symm_apply]
    exact mem_sphere_zero_iff_norm.1 z.2
  let sph : C(HandleSphere (m + 1), SimplexBoundary.boundary (m + 1)) :=
    ⟨fun z => ⟨e'.symm (sphereToBall z), bd z⟩,
      (e'.symm.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩
  let P : C(SimplexBoundary.boundary (m + 1), C(I, B)) :=
    ⟨fun s => (v s).1.1.2, continuous_snd.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp v.continuous))⟩
  let a : C(SimplexBoundary.boundary (m + 1), A) :=
    ⟨fun s => (v s).1.1.1, continuous_fst.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp v.continuous))⟩
  have P0 : ∀ s, P s 0 = f (a s) := fun s => (v s).1.2
  have P1 : ∀ s, P s 1 = e₀ := fun s => (v s).2
  let par : C((PUnit.{1} × I × HandleSphere (m + 1)) × I, I) :=
    ⟨fun q => projIcc 0 1 zero_le_one (1 - (1 - (q.1.2.1 : ℝ)) * (1 - (q.2 : ℝ))),
      continuous_projIcc.comp (continuous_const.sub
        ((continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp
          (continuous_snd.comp continuous_fst)))).mul
          (continuous_const.sub (continuous_subtype_val.comp continuous_snd))))⟩
  let Γ : C(PUnit.{1} × I × HandleSphere (m + 1), C(I, B)) :=
    (⟨fun q => P (sph q.1.2.2) (par q), continuous_eval.comp
      ((P.continuous.comp (sph.continuous.comp (continuous_snd.comp
        (continuous_snd.comp continuous_fst)))).prodMk par.continuous)⟩ :
      C((PUnit.{1} × I × HandleSphere (m + 1)) × I, B)).curry
  have par1 : ∀ (z : HandleSphere (m + 1)) (t : I), par ((PUnit.unit, 1, z), t) = 1 := by
    intro z t
    change projIcc 0 1 zero_le_one (1 - (1 - ((1 : I) : ℝ)) * (1 - (t : ℝ))) = 1
    rw [Set.Icc.coe_one, sub_self, zero_mul, sub_zero, projIcc_right]
    rfl
  have par0 : ∀ (z : HandleSphere (m + 1)) (t : I), par ((PUnit.unit, 0, z), t) = t := by
    intro z t
    change projIcc 0 1 zero_le_one (1 - (1 - ((0 : I) : ℝ)) * (1 - (t : ℝ))) = t
    rw [Set.Icc.coe_zero, sub_zero, one_mul, sub_sub_cancel, projIcc_val]
  have parend : ∀ (z : HandleSphere (m + 1)) (r : I), par ((PUnit.unit, r, z), 1) = 1 := by
    intro z r
    change projIcc 0 1 zero_le_one (1 - (1 - (r : ℝ)) * (1 - ((1 : I) : ℝ))) = 1
    rw [Set.Icc.coe_one, sub_self, mul_zero, sub_zero, projIcc_right]
    rfl
  obtain ⟨J₀, hJ₀⟩ := exists_cone (m := m) Γ (fun _ z z' => ContinuousMap.ext fun t => by
    change P (sph z) (par ((PUnit.unit, 1, z), t)) = P (sph z') (par ((PUnit.unit, 1, z'), t))
    rw [par1, par1, P1, P1])
  let J : C(closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, C(I, B)) :=
    J₀.comp ((ContinuousMap.const _ PUnit.unit).prodMk (ContinuousMap.id _))
  have cone : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      ∃ (r : I) (z : HandleSphere (m + 1)), ∀ t, J x t = P (sph z) (par ((PUnit.unit, r, z), t)) := by
    intro x
    have hx : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
    obtain ⟨z, hz⟩ : ∃ z : HandleSphere (m + 1), x.1 = ‖x.1‖ • z.1 := by
      by_cases h0 : x.1 = 0
      · exact ⟨basePoint m, by rw [h0, norm_zero, zero_smul]⟩
      · refine ⟨⟨‖x.1‖⁻¹ • x.1, ?_⟩, (smul_inv_smul₀ (norm_ne_zero_iff.2 h0) _).symm⟩
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
    let r : I := ⟨1 - ‖x.1‖, by linarith, by linarith [norm_nonneg x.1]⟩
    have hr : (1 - (r : ℝ)) • z.1 = x.1 := by
      change (1 - (1 - ‖x.1‖)) • z.1 = x.1
      rw [sub_sub_cancel, ← hz]
    have hb : (1 - (r : ℝ)) • z.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
      hr ▸ x.2
    have ex : x = ⟨(1 - (r : ℝ)) • z.1, hb⟩ := Subtype.ext hr.symm
    refine ⟨r, z, fun t => ?_⟩
    change J₀ (PUnit.unit, x) t = _
    rw [ex, hJ₀ PUnit.unit r z hb]
    rfl
  have Jend : ∀ x, J x 1 = e₀ := fun x => by
    obtain ⟨r, z, h⟩ := cone x
    rw [h, parend, P1]
  have Jbd : ∀ s : SimplexBoundary.boundary (m + 1), J (e' s.1) = P s := by
    intro s
    have hz : (e' s.1).1 ∈ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
      mem_sphere_zero_iff_norm.2 ((he' s.1).1 s.2)
    let z : HandleSphere (m + 1) := ⟨_, hz⟩
    have hs : sph z = s := Subtype.ext (by
      change e'.symm (sphereToBall z) = s.1
      rw [show sphereToBall z = e' s.1 from Subtype.ext rfl, e'.symm_apply_apply])
    have hb : (1 - ((0 : I) : ℝ)) • z.1 ∈
        closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
      rw [Set.Icc.coe_zero, sub_zero, one_smul]
      exact (e' s.1).2
    have ex : e' s.1 = ⟨(1 - ((0 : I) : ℝ)) • z.1, hb⟩ := Subtype.ext (by
      change z.1 = (1 - ((0 : I) : ℝ)) • z.1
      rw [Set.Icc.coe_zero, sub_zero, one_smul])
    refine ContinuousMap.ext fun t => ?_
    change J₀ (PUnit.unit, e' s.1) t = _
    rw [ex, hJ₀ PUnit.unit 0 z hb]
    change P (sph z) (par ((PUnit.unit, 0, z), t)) = _
    rw [par0, hs]
  let D : C(Simplex (m + 1), B) :=
    ⟨fun x => J (e' x) 0, (continuous_eval_const 0).comp (J.continuous.comp e'.continuous)⟩
  have hD : ∀ s : SimplexBoundary.boundary (m + 1), D s.1 = f (a s) := fun s => by
    change J (e' s.1) 0 = _
    rw [Jbd, P0]
  obtain ⟨k, hk, ⟨K⟩⟩ := lift a D hD
  let kk : C(Simplex (m + 1) × I, B) :=
    ⟨fun q => K (q.2, q.1), K.continuous.comp (continuous_snd.prodMk continuous_fst)⟩
  let jj : C(Simplex (m + 1) × I, B) :=
    (J.comp (e' : C(Simplex (m + 1), closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))).uncurry
  have hkj : ∀ x, kk (x, 1) = jj (x, 0) := fun x => K.apply_one x
  let Q := (glue kk jj hkj).curry
  have Q0 : ∀ x, Q x 0 = f (k x) := fun x =>
    (glue_zero (h := hkj) x).trans (K.apply_zero x)
  have Q1 : ∀ x, Q x 1 = e₀ := fun x => (glue_one (h := hkj) x).trans (Jend _)
  let W : C(Simplex (m + 1), HFibre (f) e₀) :=
    ⟨fun x => ⟨⟨(k x, Q x), Q0 x⟩, Q1 x⟩,
      ((k.continuous.prodMk Q.continuous).subtype_mk _).subtype_mk _⟩
  let incl : C(SimplexBoundary.boundary (m + 1), Simplex (m + 1)) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  have first : v.Homotopic (W.comp incl) := by
    let θ : C((I × SimplexBoundary.boundary (m + 1)) × I, I) :=
      ⟨fun y => projIcc 0 1 zero_le_one
        ((1 - (y.1.1 : ℝ)) * y.2 + y.1.1 * (2 * (y.2 : ℝ) - 1)), by
        have h₁ : Continuous fun y : (I × SimplexBoundary.boundary (m + 1)) × I => (y.1.1 : ℝ) :=
          continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
        have h₂ : Continuous fun y : (I × SimplexBoundary.boundary (m + 1)) × I => (y.2 : ℝ) :=
          continuous_subtype_val.comp continuous_snd
        exact continuous_projIcc.comp (((continuous_const.sub h₁).mul h₂).add
          (h₁.mul ((continuous_const.mul h₂).sub continuous_const)))⟩
    let R := (⟨fun y => P y.1.2 (θ y), continuous_eval.comp
      ((P.continuous.comp (continuous_snd.comp continuous_fst)).prodMk θ.continuous)⟩ :
        C((I × SimplexBoundary.boundary (m + 1)) × I, B)).curry
    have θ0 : ∀ y, θ (y, 0) = 0 := fun y => by
      change projIcc 0 1 zero_le_one
        ((1 - (y.1 : ℝ)) * ((0 : I) : ℝ) + y.1 * (2 * ((0 : I) : ℝ) - 1)) = 0
      rw [projIcc_of_le_left zero_le_one]
      · rfl
      · rw [Set.Icc.coe_zero]
        linarith [y.1.2.1]
    have θ1 : ∀ y, θ (y, 1) = 1 := fun y => by
      change projIcc 0 1 zero_le_one
        ((1 - (y.1 : ℝ)) * ((1 : I) : ℝ) + y.1 * (2 * ((1 : I) : ℝ) - 1)) = 1
      rw [Set.Icc.coe_one, show (1 - (y.1 : ℝ)) * 1 + y.1 * (2 * 1 - 1) = 1 by ring,
        projIcc_right]
      rfl
    have R0 : ∀ y, R y 0 = f (a y.2) := fun y => by
      change P y.2 (θ (y, 0)) = _
      rw [θ0, P0]
    have R1 : ∀ y, R y 1 = e₀ := fun y => by
      change P y.2 (θ (y, 1)) = _
      rw [θ1, P1]
    refine ⟨⟨⟨fun y => ⟨⟨(a y.2, R y), R0 y⟩, R1 y⟩,
      (((a.continuous.comp continuous_snd).prodMk R.continuous).subtype_mk _).subtype_mk _⟩,
      fun s => ?_, fun s => ?_⟩⟩
    · refine Subtype.ext (Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => ?_)))
      change P s (θ ((0, s), t)) = P s t
      refine congrArg (P s) ?_
      change projIcc 0 1 zero_le_one
        ((1 - ((0 : I) : ℝ)) * (t : ℝ) + ((0 : I) : ℝ) * (2 * (t : ℝ) - 1)) = t
      rw [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero, projIcc_val]
    · refine Subtype.ext (Subtype.ext (Prod.ext (hk s).symm (ContinuousMap.ext fun t => ?_)))
      change P s (θ ((1, s), t)) = glue kk jj hkj (s.1, t)
      have hθ : θ ((1, s), t) = projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1) := by
        change projIcc 0 1 zero_le_one
          ((1 - ((1 : I) : ℝ)) * (t : ℝ) + ((1 : I) : ℝ) * (2 * (t : ℝ) - 1)) = _
        rw [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
      rw [hθ]
      by_cases ht : (t : ℝ) ≤ 1 / 2
      · rw [glue_of_le _ t ht, projIcc_of_le_left zero_le_one (by linarith)]
        change P s 0 = K (_, s.1)
        rw [K.eq_fst _ s.2, P0]
        exact congrArg f (hk s).symm
      · rw [glue_of_lt _ t ht]
        change P s _ = J (e' s.1) _
        rw [Jbd]
  have second : (W.comp incl).Homotopic (ContinuousMap.const _ (W (vertex 0))) := by
    refine ⟨⟨⟨fun y => W (mixSimplex y.2.1 (vertex 0) y.1), W.continuous.comp
      (continuous_mixSimplex (continuous_subtype_val.comp continuous_snd) continuous_const
        continuous_fst)⟩, fun s => ?_, fun s => ?_⟩⟩
    · change W (mixSimplex s.1 (vertex 0) 0) = W s.1
      rw [mixSimplex_zero]
    · change W (mixSimplex s.1 (vertex 0) 1) = W (vertex 0)
      rw [mixSimplex_one]
  exact ⟨_, first.trans second⟩

end Novikov.WallSurgery.Odd
