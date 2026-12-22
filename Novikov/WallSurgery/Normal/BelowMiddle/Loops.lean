module

public import Novikov.Fibering.Whitehead.Fibre

@[expose] public section

noncomputable section

open Set Function Metric Topology CategoryTheory
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains OAI.Topology.HomotopyGroup
open Novikov.Serre Novikov.Fibering.Whitehead
open scoped unitInterval Topology.Homotopy

namespace Novikov.WallSurgery.Normal

universe u

def pathCube {F : Type u} [TopologicalSpace F] {x y : F} (p : Path x y) : Cube F 1 :=
  p.toContinuousMap.comp ⟨fun v => v 0, continuous_apply 0⟩

theorem pushChains_const {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (y : Y) (n : ℕ)
    (c : NChains ℤ X (n + 1)) : pushChains (ContinuousMap.const X y) (n + 1) c = 0 := by
  have h : (pushChains (R := ℤ) (ContinuousMap.const X y) (n + 1)) = 0 := by
    refine NChains.hom_ext fun w => ?_
    rw [pushChains_cube, LinearMap.zero_apply]
    exact cube_degenerate ⟨ContinuousMap.const _ y, ContinuousMap.ext fun _ => rfl⟩
  rw [h, LinearMap.zero_apply]

theorem exists_loop_homologous {F : Type u} [TopologicalSpace F] [PathConnectedSpace F] (x : F)
    (z : NChains ℤ F 1) (hz : boundary ℤ F 0 z = 0) :
    ∃ l : Path x x, ∃ e : NChains ℤ F 2, z = cube (pathCube l) + boundary ℤ F 1 e := by
  let Q := NChains ℤ F 1 ⧸ LinearMap.range (boundary ℤ F 1)
  let q : NChains ℤ F 1 →ₗ[ℤ] Q := (LinearMap.range (boundary ℤ F 1)).mkQ
  let cls : ∀ {a b : F}, Path a b → Q := fun p => q (cube (pathCube p))
  have qb : ∀ e, q (boundary ℤ F 1 e) = 0 := fun e =>
    (Submodule.Quotient.mk_eq_zero _).2 ⟨e, rfl⟩
  have square : ∀ S : Cube F 2, q (cube (face 0 false S)) - q (cube (face 0 true S)) -
      (q (cube (face 1 false S)) - q (cube (face 1 true S))) = 0 := by
    intro S
    have h := qb (cube S)
    rw [boundary_cube, cubeBoundary_eq_sum, Fin.sum_univ_two] at h
    simpa only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, map_add,
      map_neg, map_sub, ← sub_eq_add_neg] using h
  have cconst : ∀ w : Cube F 1, (∀ v, w v = w 0) → (cube w : NChains ℤ F 1) = 0 := by
    intro w hw
    refine cube_degenerate ⟨ContinuousMap.const _ (w 0), ContinuousMap.ext fun v => ?_⟩
    exact hw v
  let sq : (I → I → F) → (Fin 2 → I) → F := fun g v => g (v 0) (v 1)
  have face0 : ∀ (S : Cube F 2) (g : I → I → F), (∀ v, S v = g (v 0) (v 1)) → ∀ ε v,
      face 0 ε S v = g (endPoint ε) (v 0) := by
    intro S g hS ε v
    change S (faceInclusion 0 ε v) = _
    rw [hS, faceInclusion_apply, Fin.insertNth_zero']
    rfl
  have face1 : ∀ (S : Cube F 2) (g : I → I → F), (∀ v, S v = g (v 0) (v 1)) → ∀ ε v,
      face 1 ε S v = g (v 0) (endPoint ε) := by
    intro S g hS ε v
    change S (faceInclusion 1 ε v) = _
    rw [hS, faceInclusion_apply]
    have h₀ : Fin.insertNth (α := fun _ => I) 1 (endPoint ε) v 0 = v 0 :=
      Fin.insertNth_apply_succAbove (α := fun _ => I) 1 (endPoint ε) v 0
    rw [h₀, Fin.insertNth_apply_same]
  have homotopic : ∀ {a b : F} (p p' : Path a b), p.Homotopic p' → cls p = cls p' := by
    intro a b p p' ⟨H⟩
    let S : Cube F 2 := H.toContinuousMap.comp
      ⟨fun v => (v 0, v 1), (continuous_apply 0).prodMk (continuous_apply 1)⟩
    have h := square S
    have e₀ : face 0 false S = pathCube p := ContinuousMap.ext fun v =>
      (face0 S (fun s t => H (s, t)) (fun _ => rfl) false v).trans (H.apply_zero (v 0))
    have e₁ : face 0 true S = pathCube p' := ContinuousMap.ext fun v =>
      (face0 S (fun s t => H (s, t)) (fun _ => rfl) true v).trans (H.apply_one (v 0))
    have c₀ : (cube (face 1 false S) : NChains ℤ F 1) = 0 := by
      have e : ∀ v, face 1 false S v = a := fun v =>
        (face1 S (fun s t => H (s, t)) (fun _ => rfl) false v).trans (H.source (v 0))
      exact cconst _ fun v => (e v).trans (e 0).symm
    have c₁ : (cube (face 1 true S) : NChains ℤ F 1) = 0 := by
      have e : ∀ v, face 1 true S v = b := fun v =>
        (face1 S (fun s t => H (s, t)) (fun _ => rfl) true v).trans (H.target (v 0))
      exact cconst _ fun v => (e v).trans (e 0).symm
    rw [e₀, e₁, c₀, c₁, map_zero, sub_zero, sub_zero] at h
    exact sub_eq_zero.1 h
  have refl : ∀ a : F, cls (Path.refl a) = 0 := fun a =>
    (congrArg q (cconst _ fun _ => rfl)).trans (map_zero q)
  have trans : ∀ {a b d : F} (p : Path a b) (p' : Path b d), cls (p.trans p') = cls p + cls p' := by
    intro a b d p p'
    have half : ∀ s t : I, ((s : ℝ) * ((1 + (t : ℝ)) / 2)) ∈ I := fun s t =>
      unitInterval.mul_mem s.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    let φ : C(Fin 2 → I, I) := ⟨fun v => ⟨_, half (v 0) (v 1)⟩, by
      refine Continuous.subtype_mk ?_ _
      exact (continuous_subtype_val.comp (continuous_apply 0)).mul
        ((continuous_const.add (continuous_subtype_val.comp (continuous_apply 1))).div_const 2)⟩
    let S : Cube F 2 := (p.trans p').toContinuousMap.comp φ
    let g : I → I → F := fun s t => (p.trans p') ⟨_, half s t⟩
    have h := square S
    have e₀ : (cube (face 0 false S) : NChains ℤ F 1) = 0 := by
      have e : ∀ v, face 0 false S v = a := fun v => by
        rw [face0 S g (fun _ => rfl)]
        refine (congrArg (p.trans p') (Subtype.ext ?_)).trans (p.trans p').source
        change (0 : ℝ) * _ = 0
        rw [zero_mul]
      exact cconst _ fun v => (e v).trans (e 0).symm
    have e₁ : face 0 true S = pathCube p' := by
      refine ContinuousMap.ext fun v => ?_
      rw [face0 S g (fun _ => rfl)]
      change (p.trans p') ⟨(1 : ℝ) * ((1 + (v 0 : ℝ)) / 2), _⟩ = p' (v 0)
      rw [Path.trans_apply]
      split_ifs with hc
      · have h0 : (v 0 : ℝ) = 0 := by
          change (1 : ℝ) * ((1 + (v 0 : ℝ)) / 2) ≤ 1 / 2 at hc
          linarith [(v 0).2.1]
        have h0' : v 0 = 0 := Subtype.ext h0
        refine (congrArg p (Subtype.ext ?_)).trans
          (p.target.trans (p'.source.symm.trans (congrArg p' h0'.symm)))
        change 2 * ((1 : ℝ) * ((1 + (v 0 : ℝ)) / 2)) = 1
        rw [h0]
        ring
      · refine congrArg p' (Subtype.ext ?_)
        change 2 * ((1 : ℝ) * ((1 + (v 0 : ℝ)) / 2)) - 1 = v 0
        ring
    have e₂ : face 1 false S = pathCube p := by
      refine ContinuousMap.ext fun v => ?_
      rw [face1 S g (fun _ => rfl)]
      change (p.trans p') ⟨(v 0 : ℝ) * ((1 + 0) / 2), _⟩ = p (v 0)
      rw [Path.trans_apply]
      split_ifs with hc
      · refine congrArg p (Subtype.ext ?_)
        change 2 * ((v 0 : ℝ) * ((1 + 0) / 2)) = v 0
        ring
      · change ¬(v 0 : ℝ) * ((1 + 0) / 2) ≤ 1 / 2 at hc
        exact absurd (by linarith [(v 0).2.2]) hc
    have e₃ : face 1 true S = pathCube (p.trans p') := by
      refine ContinuousMap.ext fun v => ?_
      rw [face1 S g (fun _ => rfl)]
      refine congrArg (p.trans p') (Subtype.ext ?_)
      change (v 0 : ℝ) * ((1 + 1) / 2) = v 0
      ring
    rw [e₀, e₁, e₂, e₃, map_zero, zero_sub] at h
    change -cls p' - (cls p - cls (p.trans p')) = 0 at h
    rw [← sub_eq_zero, ← h]
    abel
  have symm : ∀ {a b : F} (p : Path a b), cls p.symm = -cls p := by
    intro a b p
    have h := trans p p.symm
    rw [homotopic (p.trans p.symm) (Path.refl a) (Path.Homotopic.symm ⟨Path.Homotopy.reflTransSymm p⟩),
      refl] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  let c : ∀ y : F, Path x y := fun y => PathConnectedSpace.somePath x y
  let γ : NChains ℤ F 0 →ₗ[ℤ] Q := NChains.lift (fun v => cls (c (v 0))) fun _ h => h.elim
  have key : ∀ w : NChains ℤ F 1, ∃ l : Path x x, cls l = q w + γ (boundary ℤ F 0 w) := by
    let T : Submodule ℤ Q :=
      { carrier := range fun l : Path x x => cls l
        add_mem' := by
          rintro _ _ ⟨l, rfl⟩ ⟨l', rfl⟩
          exact ⟨l.trans l', trans l l'⟩
        zero_mem' := ⟨Path.refl x, refl x⟩
        smul_mem' := by
          rintro k _ ⟨l, rfl⟩
          have neg : ∀ y ∈ range fun l : Path x x => cls l, -y ∈ range fun l : Path x x => cls l := by
            rintro _ ⟨l, rfl⟩
            exact ⟨l.symm, symm l⟩
          have nat : ∀ m : ℕ, (m : ℤ) • cls l ∈ range fun l : Path x x => cls l := by
            intro m
            induction m with
            | zero => exact ⟨Path.refl x, (refl x).trans (zero_smul ℤ _).symm⟩
            | succ m ih =>
              obtain ⟨l', h'⟩ := ih
              refine ⟨l'.trans l, ?_⟩
              change cls (l'.trans l) = _
              change cls l' = _ at h'
              rw [trans, h', Nat.cast_succ, add_smul, one_smul]
          obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
          · exact nat m
          · rw [neg_smul]
            exact neg _ (nat m) }
    have all : ∀ w : NChains ℤ F 1, q w + γ (boundary ℤ F 0 w) ∈ T := by
      have h : LinearMap.range (q + γ.comp (boundary ℤ F 0)) ≤ T := by
        rintro _ ⟨w, rfl⟩
        induction w using Submodule.Quotient.induction_on with
        | H w =>
          induction w using Finsupp.induction_linear with
          | zero => rw [Submodule.Quotient.mk_zero, map_zero]; exact T.zero_mem
          | add a b ha hb =>
            rw [Submodule.Quotient.mk_add, map_add]
            exact T.add_mem ha hb
          | single w r =>
            have e : (Submodule.Quotient.mk (Finsupp.single w r) : NChains ℤ F 1) = r • cube w := by
              change _ = Submodule.Quotient.mk (r • Finsupp.single w 1)
              rw [Finsupp.smul_single, smul_eq_mul, mul_one]
            rw [e, map_smul]
            refine T.smul_mem r ?_
            let p : Path (w fun _ => 0) (w fun _ => 1) := edgeOfCube w
            refine ⟨(c (w fun _ => 0)).trans (p.trans (c (w fun _ => 1)).symm), ?_⟩
            change cls _ = q (cube w) + γ (boundary ℤ F 0 (cube w))
            have ew : pathCube p = w := ContinuousMap.ext fun v => by
              change w (fun _ => v 0) = w v
              exact congrArg w (funext fun i => by rw [Fin.fin_one_eq_zero i])
            have f₀ : (fun v => face 0 false w v) = fun _ => w fun _ => 0 := by
              funext v
              refine congrArg w (funext fun i => ?_)
              rw [Fin.fin_one_eq_zero i, faceInclusion_apply, Fin.insertNth_apply_same]
              rfl
            have f₁ : (fun v => face 0 true w v) = fun _ => w fun _ => 1 := by
              funext v
              refine congrArg w (funext fun i => ?_)
              rw [Fin.fin_one_eq_zero i, faceInclusion_apply, Fin.insertNth_apply_same]
              rfl
            have g : γ (boundary ℤ F 0 (cube w)) =
                cls (c (w fun _ => 0)) - cls (c (w fun _ => 1)) := by
              rw [boundary_cube, cubeBoundary_eq_sum, Fin.sum_univ_one, Fin.val_zero, pow_zero,
                one_smul, map_sub]
              simp only [γ, NChains.lift_cube]
              rw [congrFun f₀ 0, congrFun f₁ 0]
            rw [trans, trans, symm, g]
            change cls (c _) + (q (cube (pathCube p)) + -cls (c _)) = _
            rw [ew]
            abel
      exact fun w => h ⟨w, rfl⟩
    exact fun w => all w
  obtain ⟨l, hl⟩ := key z
  rw [hz, map_zero, add_zero] at hl
  obtain ⟨e, he⟩ := (Submodule.Quotient.eq _).1 hl.symm
  exact ⟨l, e, by rw [he]; abel⟩

end Novikov.WallSurgery.Normal
