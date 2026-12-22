module

public import Novikov.WallSurgery.Odd.RelativeInjective
public import Novikov.WallSurgery.Odd.Sections
public import Novikov.WallSurgery.Even.Defs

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

theorem exists_section_over_ball {A B K : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [PathConnectedSpace B] (f : C(A, B)) (e : C(A, K → I)) (e₀ : B) (j : ℕ)
    (a : C(HandleSphere (j + 1 + 1), A))
    (D : C(closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1, B))
    (hD : ∀ z, D (sphereToBall z) = f (a z)) :
    ∃ (τ : C(closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1, B × (K → I)))
      (p : C(closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1 × I, B)),
      (∀ z, τ (sphereToBall z) = (f.prodMk e) (a z)) ∧ (∀ x, p (x, 0) = (τ x).1) ∧
        (∀ x, p (x, 1) = e₀) ∧ (∀ x x' (u : I), 1 / 2 ≤ (u : ℝ) → p (x, u) = p (x', u)) ∧
        ∀ (x : closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1) (t : I)
          (hb : (1 - (t : ℝ)) • x.1 ∈
            closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1),
          p (x, projIcc 0 1 zero_le_one ((t : ℝ) / 2)) = D ⟨(1 - (t : ℝ)) • x.1, hb⟩ := by
  let Γ : C(PUnit.{1} × I × HandleSphere (j + 1 + 1), K → I) :=
    ⟨fun q k => ⟨(1 - (q.2.1 : ℝ)) * (e (a q.2.2) k : ℝ), by
      have h₁ : 0 ≤ 1 - (q.2.1 : ℝ) := by linarith [q.2.1.2.2]
      refine ⟨mul_nonneg h₁ (e (a q.2.2) k).2.1, ?_⟩
      nlinarith [q.2.1.2.1, (e (a q.2.2) k).2.1, (e (a q.2.2) k).2.2]⟩,
      continuous_pi fun k => Continuous.subtype_mk ((continuous_const.sub
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).mul
        (continuous_subtype_val.comp ((continuous_apply k).comp (e.continuous.comp
          (a.continuous.comp (continuous_snd.comp continuous_snd)))))) _⟩
  obtain ⟨E, hE⟩ := exists_cone (m := j + 1) Γ (fun _ z z' => funext fun k =>
    Subtype.ext (by
      change (1 - ((1 : I) : ℝ)) * _ = (1 - ((1 : I) : ℝ)) * _
      rw [Set.Icc.coe_one, sub_self, zero_mul, zero_mul]))
  let τ : C(closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1,
      B × (K → I)) :=
    (D).prodMk (E.comp ((ContinuousMap.const _ PUnit.unit).prodMk
      (ContinuousMap.id _)))
  let γ₀ : Path (D ⟨0, mem_closedBall_self zero_le_one⟩) e₀ :=
    (PathConnectedSpace.joined _ _).somePath
  have hsc : ∀ q : closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1 × I,
      (1 - (q.2 : ℝ)) • q.1.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1 := by
    intro q
    have h₁ : 0 ≤ 1 - (q.2 : ℝ) := by linarith [q.2.2.2]
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg h₁]
    nlinarith [q.2.2.1, norm_nonneg q.1.1, mem_closedBall_zero_iff.1 q.1.2]
  have hcont : Continuous fun q : closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1 × I =>
      (1 - (q.2 : ℝ)) • q.1.1 :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
      (continuous_subtype_val.comp continuous_fst)
  let sc : C(closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1 × I,
      closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1) :=
    ⟨fun q => ⟨(1 - (q.2 : ℝ)) • q.1.1, hsc q⟩, hcont.subtype_mk hsc⟩
  let rad : C(closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1 × I, B) := D.comp sc
  have hjoin : ∀ x, rad (x, 1) =
      (γ₀.toContinuousMap.comp ⟨Prod.snd, continuous_snd⟩ :
        C(closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1 × I, B)) (x, 0) := by
    intro x
    have h : (1 - ((1 : I) : ℝ)) • x.1 = 0 := by rw [Set.Icc.coe_one, sub_self, zero_smul]
    have e : (⟨(1 - ((1 : I) : ℝ)) • x.1, h.symm ▸ mem_closedBall_self zero_le_one⟩ :
        closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1) =
        ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext h
    have q := congrArg D e
    exact q.trans γ₀.source.symm
  refine ⟨τ, glue rad _ hjoin, fun z => ?_, fun x => ?_, fun x => ?_,
    fun x x' u hu => ?_, fun x t hb => ?_⟩
  · refine Prod.ext (hD z) (funext fun k => Subtype.ext ?_)
    have hb : (1 - ((0 : I) : ℝ)) • z.1 ∈
        closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1 := by
      rw [Set.Icc.coe_zero, sub_zero, one_smul]
      exact (sphereToBall z).2
    have hz : sphereToBall z = ⟨(1 - ((0 : I) : ℝ)) • z.1, hb⟩ := Subtype.ext (by
      change z.1 = (1 - ((0 : I) : ℝ)) • z.1
      rw [Set.Icc.coe_zero, sub_zero, one_smul])
    change (E (PUnit.unit, sphereToBall z) k : ℝ) = (e (a z) k : ℝ)
    rw [hz, hE PUnit.unit 0 z hb]
    change (1 - ((0 : I) : ℝ)) * (e (a z) k : ℝ) = _
    rw [Set.Icc.coe_zero, sub_zero, one_mul]
  · have h : (1 - ((0 : I) : ℝ)) • x.1 = x.1 := by
      rw [Set.Icc.coe_zero, sub_zero, one_smul]
    have e : (⟨(1 - ((0 : I) : ℝ)) • x.1, h.symm ▸ x.2⟩ :
        closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1) = x := Subtype.ext h
    have q := congrArg D e
    exact (glue_zero (h := hjoin) x).trans q
  · rw [glue_one]
    exact γ₀.target
  · by_cases h : (u : ℝ) ≤ 1 / 2
    · have hu' : projIcc (0 : ℝ) 1 zero_le_one (2 * (u : ℝ)) = 1 := by
        rw [le_antisymm h hu, show (2 : ℝ) * (1 / 2) = 1 by norm_num, projIcc_right]
        rfl
      rw [glue_of_le _ u h, glue_of_le _ u h, hu', hjoin, hjoin]
      rfl
    · rw [glue_of_lt _ u h, glue_of_lt _ u h]
      rfl
  · have ht : ((projIcc (0 : ℝ) 1 zero_le_one ((t : ℝ) / 2) : I) : ℝ) = (t : ℝ) / 2 := by
      rw [projIcc_of_mem zero_le_one ⟨by linarith [t.2.1], by linarith [t.2.2]⟩]
    have h₁ : projIcc (0 : ℝ) 1 zero_le_one (2 * ((t : ℝ) / 2)) = t := by
      rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), projIcc_val]
    rw [glue_of_le _ _ (by rw [ht]; linarith [t.2.2]), ht, h₁]
    rfl

theorem sphereDatum_homotopic_of_paths {π : Type} [Group π] {M : Type u} {Y : Type v}
    [TopologicalSpace M] [TopologicalSpace Y] (U : UniversalCover π Y) (φ : C(M, Y)) {j : ℕ}
    (β γ : SphereDatum φ (j + 1 + 1)) (As : C(HandleSphere (j + 1 + 1) × I, Cover U φ))
    (Hs : C((HandleSphere (j + 1 + 1) × I) × I, U.space))
    (start : ∀ z l, Hs ((z, 0), l) = Cover.map U φ (As (z, l)))
    (finish : ∀ z z' l, Hs ((z, 1), l) = Hs ((z', 1), l))
    (h₀ : ∀ z, (As (z, 0)).1.1 = β.sphere z) (h₁ : ∀ z, (As (z, 1)).1.1 = γ.sphere z)
    (d₀ : ∀ (z : HandleSphere (j + 1 + 1)) (t : I) (hb : (1 - (t : ℝ)) • z.1 ∈
        closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1),
      U.proj (Hs ((z, t), 0)) = β.disc ⟨(1 - (t : ℝ)) • z.1, hb⟩)
    (d₁ : ∀ (z : HandleSphere (j + 1 + 1)) (t : I) (hb : (1 - (t : ℝ)) • z.1 ∈
        closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1),
      U.proj (Hs ((z, t), 1)) = γ.disc ⟨(1 - (t : ℝ)) • z.1, hb⟩) : β.Homotopic γ := by
  let S := HandleSphere (j + 1 + 1)
  have : CompactSpace (HandleSphere (j + 1 + 1)) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  let Γ : C(I × I × S, Y) :=
    ⟨fun q => U.proj (Hs ((q.2.2, q.2.1), q.1)), U.proj.continuous.comp (Hs.continuous.comp
      (((continuous_snd.comp continuous_snd).prodMk
        (continuous_fst.comp continuous_snd)).prodMk continuous_fst))⟩
  obtain ⟨E, hE⟩ := exists_cone (m := j + 1) Γ (fun l z z' =>
    congrArg U.proj (finish z z' l))
  have ends : ∀ (l : I) (δ : SphereDatum φ (j + 1 + 1)),
      (∀ (z : S) (t : I) (hb : (1 - (t : ℝ)) • z.1 ∈
          closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1),
        U.proj (Hs ((z, t), l)) = δ.disc ⟨(1 - (t : ℝ)) • z.1, hb⟩) →
      ∀ x, E (l, x) = δ.disc x := by
    intro l δ hH x
    have hx : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
    obtain ⟨z, hz⟩ : ∃ z : S, x.1 = ‖x.1‖ • z.1 := by
      by_cases h0 : x.1 = 0
      · exact ⟨basePoint (j + 1), by rw [h0, norm_zero, zero_smul]⟩
      · refine ⟨⟨‖x.1‖⁻¹ • x.1, ?_⟩, (smul_inv_smul₀ (norm_ne_zero_iff.2 h0) _).symm⟩
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
    let t : I := ⟨1 - ‖x.1‖, by linarith, by linarith [norm_nonneg x.1]⟩
    have ht : (1 - (t : ℝ)) • z.1 = x.1 := by
      change (1 - (1 - ‖x.1‖)) • z.1 = x.1
      rw [sub_sub_cancel, ← hz]
    have hb : (1 - (t : ℝ)) • z.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1 :=
      ht ▸ x.2
    have ex : x = ⟨(1 - (t : ℝ)) • z.1, hb⟩ := Subtype.ext ht.symm
    rw [ex, hE l t z hb]
    exact hH z t hb
  let base : C(I × S, M) :=
    (Cover.base U φ).comp (As.comp ⟨fun q => (q.2, q.1),
      continuous_snd.prodMk continuous_fst⟩)
  refine ⟨base, E, fun z => h₀ z, fun z => h₁ z, ends 0 β d₀, ends 1 γ d₁, fun l z => ?_⟩
  have hb : (1 - ((0 : I) : ℝ)) • z.1 ∈
      closedBall (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1 := by
    rw [Set.Icc.coe_zero, sub_zero, one_smul]
    exact (sphereToBall z).2
  have ex : sphereToBall z = ⟨(1 - ((0 : I) : ℝ)) • z.1, hb⟩ := Subtype.ext (by
    change z.1 = (1 - ((0 : I) : ℝ)) • z.1
    rw [Set.Icc.coe_zero, sub_zero, one_smul])
  rw [ex, hE l 0 z hb]
  change U.proj (Hs ((z, 0), l)) = φ (As (z, l)).1.1
  rw [start]
  exact (As (z, l)).2.symm

end Novikov.WallSurgery.Odd
