module

public import Novikov.WallSurgery.Normal.BelowMiddle.SphereCycle
public import Novikov.Fibering.Whitehead.Transgression
public import Novikov.WallSurgery.Odd.RelativeInjective

@[expose] public section

noncomputable section

open Set Function Metric Topology CategoryTheory
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains OAI.Topology.HomotopyGroup
open Novikov.Serre Novikov.Fibering.Whitehead
open scoped unitInterval Topology.Homotopy

namespace Novikov.WallSurgery.Normal

open Novikov.SmoothCobordism (HandleSphere)

universe u

def sphereInclusion (q : ℕ) : C(HandleSphere q, closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) :=
  ⟨sphereToBall, continuous_subtype_val.subtype_mk _⟩

theorem exists_sphereDatum_of_coneCycle {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [SimplyConnectedSpace A] [SimplyConnectedSpace B] (f : C(A, B)) (n : ℕ)
    (inj : ∀ k < n, ∀ w : NChains ℤ A (k + 1), boundary ℤ A k w = 0 →
      ∀ b, pushChains f (k + 1) w = boundary ℤ B (k + 1) b → ∃ c, boundary ℤ A (k + 1) c = w)
    (surj : ∀ k < n, ∀ y : NChains ℤ B (k + 2), boundary ℤ B (k + 1) y = 0 →
      ∃ x e, boundary ℤ A (k + 1) x = 0 ∧ boundary ℤ B (k + 2) e = y - pushChains f (k + 2) x)
    (m : NChains ℤ A (n + 1)) (z : NChains ℤ B (n + 2)) (hm : boundary ℤ A n m = 0)
    (hz : pushChains f (n + 1) m + boundary ℤ B (n + 1) z = 0) :
    ∃ (α : SphereDatum f (n + 2)) (κ : NChains ℤ (HandleSphere (n + 2)) (n + 1))
      (c : NChains ℤ (closedBall (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) (n + 2)),
      boundary ℤ _ n κ = 0 ∧
      boundary ℤ _ (n + 1) c = pushChains (sphereInclusion (n + 2)) (n + 1) κ ∧
      (m - pushChains α.sphere (n + 1) κ, z + pushChains α.disc (n + 2) c) ∈
        coneBoundaries f n := by
  obtain ⟨a₀⟩ : Nonempty A := inferInstance
  let E := MappingPathSpace f
  let p : C(E, B) := pathEnd f
  let s : C(A, E) := pathSection f
  let ρ : C(E, A) := pathRetraction f
  let x₀ : E := s a₀
  have total : ContinuousMap.HomotopyEquiv E A :=
    { toFun := ρ
      invFun := s
      left_inv := ⟨pathShrink f⟩
      right_inv := by
        rw [pathRetraction_comp_pathSection] }
  have : SimplyConnectedSpace E := total.simplyConnectedSpace
  have hp : IsSerreFibration p := isSerreFibration_pathEnd f
  have := subsingleton_pi_one_of_simplyConnected B (p x₀)
  have := subsingleton_pi_one_of_simplyConnected E x₀
  have : PathConnectedSpace (Fibre p x₀) := pathConnectedSpace_fibre hp
  have hpath : ∀ e, p e = p x₀ → ∃ γ : Path e x₀, ∀ t, p (γ t) = p x₀ := by
    intro e he
    let γ := PathConnectedSpace.somePath (⟨e, he⟩ : Fibre p x₀) (fibreBase _ x₀)
    exact ⟨γ.map continuous_subtype_val, fun t => (γ t).2⟩
  have push : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (g : C(X, Y)) (k : ℕ)
      (c : NChains ℤ X (k + 1)),
      boundary ℤ Y k (pushChains g (k + 1) c) = pushChains g k (boundary ℤ X k c) :=
    fun g k c => LinearMap.congr_fun (boundary_pushChains g k) c
  have comp : ∀ {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
      (g : C(Y, Z)) (h : C(X, Y)) (k : ℕ) (c : NChains ℤ X k),
      pushChains g k (pushChains h k c) = pushChains (g.comp h) k c :=
    fun g h k c => (LinearMap.congr_fun (pushChains_comp g h k) c).symm
  have ps : p.comp s = f := ContinuousMap.ext fun _ => rfl
  have ρs : ρ.comp s = ContinuousMap.id A := pathRetraction_comp_pathSection f
  have idp : ∀ (k : ℕ) (c : NChains ℤ A k), pushChains (ContinuousMap.id A) k c = c :=
    fun k c => LinearMap.congr_fun (pushChains_id k) c
  let H : C(I × E, B) := p.comp (pathShrink f).toContinuousMap
  let H' : C(I × E, E) := (pathShrink f).toContinuousMap
  have H0 : homotopyStart H = f.comp ρ := ContinuousMap.ext fun e =>
    (congrArg p ((pathShrink f).map_zero_left e)).trans rfl
  have H1 : homotopyEnd H = p := ContinuousMap.ext fun e =>
    congrArg p ((pathShrink f).map_one_left e)
  have H'0 : homotopyStart H' = s.comp ρ := ContinuousMap.ext fun e =>
    (pathShrink f).map_zero_left e
  have H'1 : homotopyEnd H' = ContinuousMap.id E := ContinuousMap.ext fun e =>
    (pathShrink f).map_one_left e
  have injp : ∀ k < n, ∀ w : NChains ℤ E (k + 1), boundary ℤ E k w = 0 →
      pushChains p (k + 1) w = 0 → ∃ c, boundary ℤ E (k + 1) c = w := by
    intro k hk w dw pw
    obtain ⟨b₁, h₁⟩ := exists_boundary_of_homotopy H k w dw
    rw [H0, H1, pw, sub_zero, ← comp] at h₁
    obtain ⟨c, hc⟩ := inj k hk (pushChains ρ (k + 1) w) (by rw [push, dw, map_zero]) b₁ h₁
    obtain ⟨b₂, h₂⟩ := exists_boundary_of_homotopy H' k w dw
    rw [H'0, H'1, ← comp] at h₂
    have i : pushChains (ContinuousMap.id E) (k + 1) w = w :=
      LinearMap.congr_fun (pushChains_id (k + 1)) w
    rw [i, ← hc, ← push] at h₂
    refine ⟨pushChains s (k + 2) c - b₂, ?_⟩
    rw [map_sub, ← h₂]
    abel
  have surjp : ∀ k < n, ∀ y : NChains ℤ B (k + 1 + 1), boundary ℤ B (k + 1) y = 0 →
      ∃ z b, boundary ℤ E (k + 1) z = 0 ∧
        boundary ℤ B (k + 1 + 1) b = y - pushChains p (k + 1 + 1) z := by
    intro k hk y dy
    obtain ⟨x, e, dx, he⟩ := surj k hk y dy
    refine ⟨pushChains s (k + 2) x, e, by rw [push, dx, map_zero], ?_⟩
    rw [he, comp, ps]
  have acy : FibreAcyclicity ℤ p x₀ n := fibreAcyclicity_of_homology hp hpath n injp surjp
  have cyc : ∀ k < n, ∀ w : NChains ℤ (Fibre p x₀) (k + 1), boundary ℤ (Fibre p x₀) k w = 0 →
      ∃ v, boundary ℤ (Fibre p x₀) (k + 1) v = w := fun k hk w dw =>
    exists_boundary_of_fibreAcyclicity k (fun q hq => acy q (by omega)) w dw
  have sc : 1 ≤ n → SimplyConnectedSpace (Fibre p x₀) := by
    intro hn
    have comm : ∀ a b : FundamentalGroup (Fibre p x₀) (fibreBase _ x₀), a * b = b * a := by
      intro a b
      let μ := HomotopyGroup.pi1MulEquivFundamentalGroup (X := Fibre p x₀) (x := fibreBase p x₀)
      refine μ.symm.injective ?_
      rw [map_mul, map_mul]
      exact fibre_mul_comm hp _ _
    exact simplyConnectedSpace_of_firstHomology (fibreBase _ x₀) comm (cyc 0 hn)
  obtain ⟨d, df, dd, a', b', ha', hb'⟩ := exists_transgression hp hpath n acy
    (pushChains s (n + 1) m) z (by rw [push, hm, map_zero]) (by rw [comp, ps]; exact hz)
  let ι := fibreInclusion p x₀
  have onto : fiberChains p x₀ ℤ (n + 1) ≤ LinearMap.range (pushChains (R := ℤ) ι (n + 1)) := by
    refine fiberChains_induction fun w hw => ?_
    let w' : Cube (Fibre p x₀) (n + 1) := ⟨fun y => ⟨w y, hw.2 y⟩, w.continuous.subtype_mk _⟩
    exact ⟨cube w', pushChains_cube _ _⟩
  obtain ⟨d', rfl⟩ := onto df
  have dd' : boundary ℤ (Fibre p x₀) n d' = 0 := by
    cases n with
    | zero =>
      refine pushChains_subtype_injective (fun e => p e = p x₀) 0 ?_
      change pushChains ι 0 _ = pushChains ι 0 _
      rw [← push, dd, map_zero]
    | succ n =>
      refine pushChains_subtype_injective (fun e => p e = p x₀) (n + 1) ?_
      change pushChains ι (n + 1) _ = pushChains ι (n + 1) _
      rw [← push, dd, map_zero]
  obtain ⟨G, κ, e, hκ, he⟩ := exists_sphere_cycle n (fibreBase p x₀) sc cyc d' dd'
  have pι : p.comp ι = ContinuousMap.const _ (p x₀) := ContinuousMap.ext fun w => w.2
  let a'' := a' - pushChains ι (n + 2) e
  have hsm : pushChains s (n + 1) m =
      pushChains (ι.comp G) (n + 1) κ - boundary ℤ E (n + 1) a'' := by
    rw [ha', he, map_add, comp, ← push, map_sub]
    abel
  have hzp : z = pushChains p (n + 2) a'' + boundary ℤ B (n + 2) b' := by
    rw [map_sub, comp p ι, pι, pushChains_const, sub_zero]
    exact hb'
  let Γ : C(PUnit × I × HandleSphere (n + 2), B) :=
    ⟨fun q => (G q.2.2).1.1.2 q.2.1, continuous_eval.comp
      ((continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp
        (G.continuous.comp (continuous_snd.comp continuous_snd))))).prodMk
          (continuous_fst.comp continuous_snd))⟩
  have Γ1 : ∀ w, Γ (PUnit.unit, 1, w) = p x₀ := fun w => (G w).2
  obtain ⟨D₀, hD₀⟩ := Novikov.WallSurgery.Odd.exists_cone (m := n + 1) Γ fun _ z z' =>
    (Γ1 z).trans (Γ1 z').symm
  let D : C(closedBall (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, B) :=
    D₀.comp ⟨fun v => (PUnit.unit, v), continuous_const.prodMk continuous_id⟩
  have ball : ∀ (t : I) (w : HandleSphere (n + 2)),
      (1 - (t : ℝ)) • w.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 := fun t w => by
    rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 w.2, mul_one,
      Real.norm_of_nonneg (by linarith [t.2.2])]
    linarith [t.2.1]
  have Dv : ∀ (t : I) (w : HandleSphere (n + 2)),
      D ⟨(1 - (t : ℝ)) • w.1, ball t w⟩ = (G w).1.1.2 t := fun t w => hD₀ PUnit.unit t w _
  have Ds : ∀ w, D (sphereToBall w) = (G w).1.1.2 0 := fun w => by
    refine (congrArg D (Subtype.ext ?_)).trans (Dv 0 w)
    change w.1 = (1 - ((0 : I) : ℝ)) • w.1
    rw [Set.Icc.coe_zero, sub_zero, one_smul]
  let α : SphereDatum f (n + 2) :=
    { sphere := ρ.comp (ι.comp G)
      disc := D
      disc_sphere := fun w => (Ds w).trans (G w).1.2 }
  let K : C(I × HandleSphere (n + 2), E) :=
    H'.comp ((ContinuousMap.id I).prodMap (ι.comp G))
  have hS : ∀ q : I × closedBall (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
      (1 - (q.1 : ℝ)) • q.2.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 := fun q => by
    have h₁ : ‖q.2.1‖ ≤ 1 := mem_closedBall_zero_iff.1 q.2.2
    rw [mem_closedBall_zero_iff, norm_smul,
      Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 - q.1 by linarith [q.1.2.2])]
    calc (1 - (q.1 : ℝ)) * ‖q.2.1‖ ≤ 1 * 1 :=
          mul_le_mul (by linarith [q.1.2.1]) h₁ (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have cS : Continuous fun q : I × closedBall (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 =>
      (1 - (q.1 : ℝ)) • q.2.1 :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)
  let Sh : C(I × closedBall (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
      closedBall (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :=
    ⟨fun q => ⟨_, hS q⟩, cS.subtype_mk hS⟩
  let L : C(I × closedBall (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, B) := D.comp Sh
  have KL : ∀ t w, p (K (t, w)) = L (t, sphereInclusion (n + 2) w) := by
    intro t w
    have e : L (t, sphereInclusion (n + 2) w) = (G w).1.1.2 t :=
      (congrArg D (Subtype.ext rfl)).trans (Dv t w)
    refine Eq.trans ?_ e.symm
    change (G w).1.1.2 (t * 1) = _
    rw [mul_one]
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have κb : boundary ℤ _ n (pushChains (sphereInclusion (n + 2)) (n + 1) κ) = 0 := by
    rw [push, hκ, map_zero]
  obtain ⟨c, hc⟩ := cubeFunctor_acyclic (R := ℤ)
    (TopCat.of (closedBall (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) n _
    ((cubeFunctor_d _ _ _).trans κb)
  replace hc : boundary ℤ (closedBall (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) (n + 1) c =
      pushChains (sphereInclusion (n + 2)) (n + 1) κ := (cubeFunctor_d _ _ _).symm.trans hc
  have X := coneBoundaries_of_homotopy (sphereInclusion (n + 2)) p κ c hκ hc K L KL
  have K0 : homotopyStart K = s.comp α.sphere := ContinuousMap.ext fun w =>
    (pathShrink f).map_zero_left (ι (G w))
  have K1 : homotopyEnd K = ι.comp G := ContinuousMap.ext fun w =>
    (pathShrink f).map_one_left (ι (G w))
  have L0 : homotopyStart L = α.disc := by
    refine ContinuousMap.ext fun v => congrArg D (Subtype.ext ?_)
    change (1 - ((0 : I) : ℝ)) • v.1 = v.1
    rw [Set.Icc.coe_zero, sub_zero, one_smul]
  have L1 : homotopyEnd L =
      ContinuousMap.const _ (D ⟨0, mem_closedBall_self zero_le_one⟩) := by
    refine ContinuousMap.ext fun v => congrArg D (Subtype.ext ?_)
    change (1 - ((1 : I) : ℝ)) • v.1 = 0
    rw [Set.Icc.coe_one, sub_self, zero_smul]
  have z₀ : pushChains (homotopyEnd L) (n + 2) c = 0 := by
    rw [L1]
    exact pushChains_const _ (n + 1) c
  rw [K0, K1, L0, z₀, add_zero] at X
  have Y : (-boundary ℤ E (n + 1) a'',
      pushChains p (n + 2) a'' + boundary ℤ B (n + 2) b') ∈ coneBoundaries p n :=
    mem_coneBoundaries.2 ⟨a'', b', rfl, rfl⟩
  have Z : (pushChains s (n + 1) (m - pushChains α.sphere (n + 1) κ),
      z + pushChains α.disc (n + 2) c) ∈ coneBoundaries p n := by
    have h := (coneBoundaries p n).sub_mem Y X
    have e₁ : pushChains s (n + 1) (m - pushChains α.sphere (n + 1) κ) =
        -boundary ℤ E (n + 1) a'' - (pushChains (s.comp α.sphere) (n + 1) κ -
          pushChains (ι.comp G) (n + 1) κ) := by
      rw [map_sub, comp s, hsm]
      abel
    have e₂ : z + pushChains α.disc (n + 2) c =
        pushChains p (n + 2) a'' + boundary ℤ B (n + 2) b' - -pushChains α.disc (n + 2) c := by
      rw [sub_neg_eq_add, ← hzp]
    rw [e₁, e₂]
    exact h
  refine ⟨α, κ, c, hκ, hc, ?_⟩
  obtain ⟨u, v, h₁, h₂⟩ := mem_coneBoundaries.1 Z
  let m₀ := m - pushChains α.sphere (n + 1) κ
  let z₀ := z + pushChains α.disc (n + 2) c
  let a := pushChains ρ (n + 2) u
  have ha : -boundary ℤ A (n + 1) a = m₀ := by
    rw [push, ← map_neg, h₁, comp, ρs, idp]
  let w := u - pushChains s (n + 2) a
  have dw : boundary ℤ E (n + 1) w = 0 := by
    have du : boundary ℤ E (n + 1) u = -pushChains s (n + 1) m₀ := by
      rw [← h₁, neg_neg]
    have da : boundary ℤ A (n + 1) a = -m₀ := by
      rw [← ha, neg_neg]
    rw [map_sub, push, da, map_neg, du, sub_self]
  obtain ⟨b₁, hb₁⟩ := exists_boundary_of_homotopy H (n + 1) w dw
  have fw : pushChains (f.comp ρ) (n + 2) w = 0 := by
    have e : pushChains ρ (n + 2) w = 0 := by
      rw [map_sub, comp ρ s, ρs, idp, sub_self]
    rw [← comp, e, map_zero]
  rw [H0, H1, fw, zero_sub] at hb₁
  refine mem_coneBoundaries.2 ⟨a, v - b₁, ha, ?_⟩
  have pw : pushChains p (n + 2) w = pushChains p (n + 2) u - pushChains f (n + 2) a := by
    rw [map_sub, comp p s, ps]
  have eb : boundary ℤ B (n + 2) b₁ = -(pushChains p (n + 2) u - pushChains f (n + 2) a) := by
    rw [← pw]
    exact hb₁.symm
  refine Eq.trans ?_ h₂
  rw [map_sub, eb]
  abel

end Novikov.WallSurgery.Normal
