module

public import Mathlib

@[expose] public section

noncomputable section

open Set Function
open scoped unitInterval Topology Topology.Homotopy

namespace Novikov.Serre

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y]

def cubeRadius (y : Fin (n+1) → I) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => |2 * (y i : ℝ) - 1|

theorem continuous_cubeRadius : Continuous (cubeRadius (n := n)) :=
  Continuous.finset_sup'_apply _ fun i _ =>
    ((continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub
      continuous_const).abs

theorem abs_coordinate_le (t : I) : |2 * (t : ℝ) - 1| ≤ 1 :=
  abs_le.mpr ⟨by linarith [t.2.1],by linarith [t.2.2]⟩

theorem cubeRadius_le_one (y : Fin (n+1) → I) : cubeRadius y ≤ 1 :=
  Finset.sup'_le _ _ fun i _ => abs_coordinate_le (y i)

theorem cubeRadius_boundary {y : Fin (n+1) → I} (hy : y ∈ Cube.boundary (Fin (n+1))) :
    cubeRadius y = 1 := by
  refine le_antisymm (cubeRadius_le_one y) ?_
  obtain ⟨i,h | h⟩ := hy
  · refine Finset.le_sup'_of_le _ (Finset.mem_univ i) ?_
    rw [h]
    simp
  · refine Finset.le_sup'_of_le _ (Finset.mem_univ i) ?_
    rw [h]
    norm_num

def cubeScale (ρ : ℝ) (y : Fin (n+1) → I) : Fin (n+1) → I := fun i =>
  projIcc 0 1 zero_le_one (((2 * (y i : ℝ) - 1) / ρ + 1) / 2)

theorem cubeScale_one (y : Fin (n+1) → I) : cubeScale 1 y = y := by
  funext i
  have e : ((2 * (y i : ℝ) - 1) / 1 + 1) / 2 = y i := by ring
  rw [cubeScale,e,projIcc_val]

theorem cubeScale_boundary {ρ : ℝ} (hρ : 0 < ρ) {y : Fin (n+1) → I} (h : cubeRadius y = ρ) :
    cubeScale ρ y ∈ Cube.boundary (Fin (n+1)) := by
  obtain ⟨i,-,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun i => |2 * (y i : ℝ) - 1|
  have a : |2 * (y i : ℝ) - 1| = ρ := hi.symm.trans h
  refine ⟨i,?_⟩
  rcases (abs_eq hρ.le).mp a with e | e
  · refine Or.inr ?_
    have v : ((2 * (y i : ℝ) - 1) / ρ + 1) / 2 = 1 := by
      rw [e,div_self hρ.ne']
      norm_num
    rw [cubeScale,v,projIcc_right]
    rfl
  · refine Or.inl ?_
    have v : ((2 * (y i : ℝ) - 1) / ρ + 1) / 2 = 0 := by
      rw [e,neg_div,div_self hρ.ne']
      norm_num
    rw [cubeScale,v,projIcc_left]
    rfl

theorem genLoop_homotopic_const_of_free {x : Y} (h : Ω^ (Fin (n+1)) Y x)
    (H : C(I × (Fin (n+1) → I), Y)) (h0 : ∀ y, H (0,y) = h y)
    (side : ∀ t, ∀ y ∈ Cube.boundary (Fin (n+1)), ∀ y' ∈ Cube.boundary (Fin (n+1)),
      H (t,y) = H (t,y'))
    (w : Y) (h1 : ∀ y, H (1,y) = w) : GenLoop.Homotopic h GenLoop.const := by
  let z : Fin (n+1) → I := fun _ => 0
  have zb : z ∈ Cube.boundary (Fin (n+1)) := ⟨0,Or.inl rfl⟩
  have base : H (0,z) = x := (h0 z).trans (h.2 z zb)
  let β : ℝ → Y := fun u => H (projIcc 0 1 zero_le_one u,z)
  have βc : Continuous β := H.continuous.comp (continuous_projIcc.prodMk continuous_const)
  have β0 : β 0 = x := by
    change H (projIcc 0 1 zero_le_one 0,z) = x
    rw [projIcc_left]
    exact base
  have βv : ∀ s : I, β s = H (s,z) := fun s => by
    change H (projIcc 0 1 zero_le_one (s : ℝ),z) = _
    rw [projIcc_val]
  have pos : ∀ s : I, (0:ℝ) < 1 - (s:ℝ)/2 := fun s => by linarith [s.2.2]
  let K : I × (Fin (n+1) → I) → Y := fun p =>
    if cubeRadius p.2 ≤ 1 - (p.1:ℝ)/2 then H (p.1,cubeScale (1 - (p.1:ℝ)/2) p.2)
    else β (2 * (1 - cubeRadius p.2))
  have Kc : Continuous K := by
    have r : Continuous fun p : I × (Fin (n+1) → I) => cubeRadius p.2 :=
      continuous_cubeRadius.comp continuous_snd
    have ρ : Continuous fun p : I × (Fin (n+1) → I) => 1 - (p.1:ℝ)/2 :=
      continuous_const.sub ((continuous_subtype_val.comp continuous_fst).div_const 2)
    refine Continuous.if_le (H.continuous.comp (continuous_fst.prodMk ?_))
      (βc.comp (continuous_const.mul (continuous_const.sub r))) r ρ fun p hp => ?_
    · refine continuous_pi fun i => continuous_projIcc.comp ?_
      exact ((((continuous_const.mul (continuous_subtype_val.comp
        ((continuous_apply i).comp continuous_snd))).sub continuous_const).div ρ
          fun p => (pos p.1).ne').add continuous_const).div_const 2
    · have b := cubeScale_boundary (pos p.1) hp
      have e : 2 * (1 - cubeRadius p.2) = p.1 := by
        rw [hp]
        ring
      rw [e,βv]
      exact side _ _ b _ zb
  have K0 : ∀ y, K (0,y) = h y := fun y => by
    have c : cubeRadius y ≤ 1 - ((0:I):ℝ)/2 := by
      simpa using cubeRadius_le_one y
    change ite _ _ _ = _
    rw [ite_eq_left c]
    have e : (1:ℝ) - ((0:I):ℝ)/2 = 1 := by simp
    rw [e,cubeScale_one]
    exact h0 y
  have Kb : ∀ s, ∀ y ∈ Cube.boundary (Fin (n+1)), K (s,y) = x := by
    intro s y hy
    have r := cubeRadius_boundary hy
    change ite _ _ _ = _
    split_ifs with c
    · have s0 : s = 0 := by
        refine Subtype.ext (le_antisymm ?_ s.2.1)
        change (s:ℝ) ≤ 0
        simp only at c
        linarith
      subst s0
      have e : (1:ℝ) - ((0:I):ℝ)/2 = 1 := by simp
      rw [e,cubeScale_one,h0]
      exact h.2 y hy
    · change β (2 * (1 - cubeRadius y)) = x
      rw [r,sub_self,mul_zero,β0]
  have K1 : ∀ y, K (1,y) = β (2 * (1 - cubeRadius y)) := fun y => by
    change ite _ _ _ = _
    split_ifs with c
    · have e : ((1:I):ℝ) = 1 := rfl
      simp only [e] at c
      have big : 1 ≤ 2 * (1 - cubeRadius y) := by linarith
      change H (1,_) = H (projIcc 0 1 zero_le_one (2 * (1 - cubeRadius y)),z)
      rw [projIcc_of_right_le zero_le_one big,h1]
      exact (h1 z).symm
    · rfl
  let L : C(Fin (n+1) → I, Y) :=
    ⟨fun y => β (2 * (1 - cubeRadius y)),
      βc.comp (continuous_const.mul (continuous_const.sub continuous_cubeRadius))⟩
  have Lb : ∀ y ∈ Cube.boundary (Fin (n+1)), L y = x := fun y hy => by
    change β (2 * (1 - cubeRadius y)) = x
    rw [cubeRadius_boundary hy,sub_self,mul_zero,β0]
  have first : GenLoop.Homotopic h ⟨L,Lb⟩ :=
    ⟨{ toContinuousMap := ⟨K,Kc⟩
       map_zero_left := K0
       map_one_left := K1
       prop' := fun s y hy => (Kb s y hy).trans (h.2 y hy).symm }⟩
  let M : C(I × (Fin (n+1) → I), Y) :=
    ⟨fun p => β ((1 - (p.1:ℝ)) * projIcc 0 1 zero_le_one (2 * (1 - cubeRadius p.2))),
      βc.comp ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp (continuous_projIcc.comp (continuous_const.mul
          (continuous_const.sub (continuous_cubeRadius.comp continuous_snd))))))⟩
  have βp : ∀ u, β (projIcc 0 1 zero_le_one u) = β u := fun u => by
    change H (projIcc 0 1 zero_le_one (projIcc 0 1 zero_le_one u : ℝ),z) = _
    rw [projIcc_val]
  have second : GenLoop.Homotopic (⟨L,Lb⟩ : Ω^ (Fin (n+1)) Y x) GenLoop.const := by
    refine ⟨{ toContinuousMap := M
              map_zero_left := fun y => ?_
              map_one_left := fun y => ?_
              prop' := fun s y hy => ?_ }⟩
    · change β ((1 - ((0:I):ℝ)) * _) = β (2 * (1 - cubeRadius y))
      rw [show ((0:I):ℝ) = 0 from rfl,sub_zero,one_mul,βp]
    · change β ((1 - ((1:I):ℝ)) * _) = x
      rw [show ((1:I):ℝ) = 1 from rfl,sub_self,zero_mul,β0]
    · change β ((1 - (s:ℝ)) * projIcc 0 1 zero_le_one (2 * (1 - cubeRadius y))) = L y
      rw [Lb y hy,cubeRadius_boundary hy,sub_self,mul_zero,projIcc_left]
      change β ((1 - (s:ℝ)) * 0) = x
      rw [mul_zero,β0]
  exact first.trans second

end Novikov.Serre
