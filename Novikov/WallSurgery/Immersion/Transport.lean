module

public import Novikov.WallSurgery.Immersion.Basepoint
public import Novikov.WallSurgery.Immersion.Connected
public import Novikov.WallSurgery.Immersion.Smale.Statements

@[expose] public section

noncomputable section

open Set Function Metric Topology Novikov.Serre Novikov.WallSurgery.Smale
open scoped unitInterval Topology.Homotopy

namespace Novikov.WallSurgery

section Weak

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem componentsMap_comp (g : C(Y, Z)) (f : C(X, Y)) :
    componentsMap (g.comp f) = componentsMap g ∘ componentsMap f := by
  funext a
  induction a using Quotient.inductionOn
  rfl

theorem homotopyGroupMapFun_comp {N : Type*} (g : C(Y, Z)) (f : C(X, Y)) (x : X) :
    (homotopyGroupMapFun (g.comp f) x : HomotopyGroup N X x → HomotopyGroup N Z (g (f x))) =
      homotopyGroupMapFun g (f x) ∘ homotopyGroupMapFun f x := by
  funext a
  induction a using Quotient.inductionOn
  rfl

theorem isWeakHomotopyEquivalence_homeomorph (h : X ≃ₜ Y) :
    IsWeakHomotopyEquivalence (h : C(X, Y)) := by
  refine ⟨?_, fun m x => ?_⟩
  · refine bijective_iff_has_inverse.2 ⟨componentsMap (h.symm : C(Y, X)), fun a => ?_, fun a => ?_⟩
    · induction a using Quotient.inductionOn with
      | h a => exact congrArg (fun z => (⟦z⟧ : ZerothHomotopy X)) (h.symm_apply_apply a)
    · induction a using Quotient.inductionOn with
      | h a => exact congrArg (fun z => (⟦z⟧ : ZerothHomotopy Y)) (h.apply_symm_apply a)
  · refine ⟨fun a b hab => ?_, fun b => ?_⟩
    · induction a, b using Quotient.inductionOn₂ with
      | h a b =>
        obtain ⟨H⟩ := Quotient.exact hab
        refine Quotient.sound ⟨{ toFun := fun w => h.symm (H w)
                                 continuous_toFun := h.symm.continuous.comp H.continuous
                                 map_zero_left := fun c => ?_
                                 map_one_left := fun c => ?_
                                 prop' := fun s c hc => ?_ }⟩
        · exact (congrArg h.symm (H.apply_zero c)).trans (h.symm_apply_apply _)
        · exact (congrArg h.symm (H.apply_one c)).trans (h.symm_apply_apply _)
        · exact (congrArg h.symm (H.eq_fst s hc)).trans (h.symm_apply_apply _)
    · induction b using Quotient.inductionOn with
      | h b =>
        refine ⟨⟦⟨(h.symm : C(Y, X)).comp b.1, fun c hc =>
          (congrArg h.symm (b.2 c hc)).trans (h.symm_apply_apply x)⟩⟧,
          congrArg (fun z => (⟦z⟧ : π_ (m + 1) Y (h x)))
            (Subtype.ext (ContinuousMap.ext fun c => h.apply_symm_apply _))⟩

theorem Smale.IsWeakHomotopyEquivalence.comp {g : C(Y, Z)} {f : C(X, Y)}
    (hg : IsWeakHomotopyEquivalence g) (hf : IsWeakHomotopyEquivalence f) :
    IsWeakHomotopyEquivalence (g.comp f) := by
  refine ⟨?_, fun m x => ?_⟩
  · rw [componentsMap_comp]
    exact hg.bijective_components.comp hf.bijective_components
  · rw [homotopyGroupMapFun_comp]
    exact (hg.bijective_homotopyGroup m (f x)).comp (hf.bijective_homotopyGroup m x)

theorem Smale.IsWeakHomotopyEquivalence.of_comp_left {g : C(Y, Z)} {f : C(X, Y)}
    (hg : IsWeakHomotopyEquivalence g) (h : IsWeakHomotopyEquivalence (g.comp f)) :
    IsWeakHomotopyEquivalence f := by
  refine ⟨?_, fun m x => ?_⟩
  · have := h.bijective_components
    rw [componentsMap_comp] at this
    exact (hg.bijective_components.of_comp_iff' _).1 this
  · have := h.bijective_homotopyGroup m x
    change Bijective (homotopyGroupMapFun (g.comp f) x :
      π_ (m + 1) X x → π_ (m + 1) Z (g (f x))) at this
    rw [homotopyGroupMapFun_comp] at this
    exact ((hg.bijective_homotopyGroup m (f x)).of_comp_iff' _).1 this

theorem Smale.IsWeakHomotopyEquivalence.of_comp_right {g : C(Y, Z)} {f : C(X, Y)}
    (hf : IsWeakHomotopyEquivalence f) (h : IsWeakHomotopyEquivalence (g.comp f)) :
    IsWeakHomotopyEquivalence g := by
  refine ⟨?_, fun m y => ?_⟩
  · have := h.bijective_components
    rw [componentsMap_comp] at this
    exact (hf.bijective_components.of_comp_iff _).1 this
  · obtain ⟨a, ha⟩ := hf.bijective_components.2 ⟦y⟧
    induction a using Quotient.inductionOn with
    | h x =>
      refine bijective_homotopyGroup_of_joined g (Quotient.exact ha) ?_
      have := h.bijective_homotopyGroup m x
      change Bijective (homotopyGroupMapFun (g.comp f) x :
        π_ (m + 1) X x → π_ (m + 1) Z (g (f x))) at this
      rw [homotopyGroupMapFun_comp] at this
      exact ((hf.bijective_homotopyGroup m x).of_comp_iff _).1 this

theorem isWeakHomotopyEquivalence_fibreIncl {q : C(X, I)} (hq : IsSerreFibration q) (t : I) :
    IsWeakHomotopyEquivalence (fibreIncl q t) := by
  refine ⟨⟨fun a b hab => ?_, fun b => ?_⟩, fun m x =>
    ⟨injective_homotopyGroup_fibreIncl hq m x, surjective_homotopyGroup_fibreIncl hq m x⟩⟩
  · induction a, b using Quotient.inductionOn₂ with
    | h a b => exact Quotient.sound (joined_fibre_of_joined hq (Quotient.exact hab))
  · induction b using Quotient.inductionOn with
    | h e =>
      obtain ⟨x, hx⟩ := exists_joined_fibre (t := t) hq e
      exact ⟨⟦x⟧, Quotient.sound hx⟩

end Weak

section Fibres

variable {E E' B B' : Type*} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace B]
  [TopologicalSpace B'] {p : C(E, B)} {p' : C(E', B')} {F : C(E, E')} {φ : C(B, B')}

def fibreMap (h : ∀ e, p' (F e) = φ (p e)) (b : B) :
    C({e : E // p e = b}, {e : E' // p' e = φ b}) :=
  ⟨fun e => ⟨F e.1, (h e.1).trans (congrArg φ e.2)⟩,
    (F.continuous.comp continuous_subtype_val).subtype_mk _⟩

def pullbackFibreHomeomorph (p : C(E, B)) (γ : C(I, B)) (t : I) :
    {e : E // p e = γ t} ≃ₜ {x : {x : I × E // p x.2 = γ x.1} // pathPullbackProj p γ x = t} where
  toFun e := ⟨⟨(t, e.1), e.2⟩, rfl⟩
  invFun x := ⟨x.1.1.2, x.1.2.trans (congrArg γ x.2)⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext (Subtype.ext (Prod.ext x.2.symm rfl))
  continuous_toFun := ((continuous_const.prodMk continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun :=
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

theorem isWeakHomotopyEquivalence_fibreMap_of_joined (hp : IsSerreFibration p)
    (hp' : IsSerreFibration p') (h : ∀ e, p' (F e) = φ (p e)) {b₀ b₁ : B} (hb : Joined b₀ b₁)
    (h₀ : IsWeakHomotopyEquivalence (fibreMap h b₀)) :
    IsWeakHomotopyEquivalence (fibreMap h b₁) := by
  obtain ⟨γ⟩ := hb
  set γ' : C(I, B') := φ.comp γ.toContinuousMap with hγ'
  set Fγ : C({x : I × E // p x.2 = γ.toContinuousMap x.1},
      {x : I × E' // p' x.2 = γ' x.1}) :=
    ⟨fun x => ⟨(x.1.1, F x.1.2), (h x.1.2).trans (congrArg φ x.2)⟩,
      ((continuous_fst.comp continuous_subtype_val).prodMk
        (F.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩ with hFγ
  have hj : ∀ t : I, IsWeakHomotopyEquivalence
      ((fibreIncl (pathPullbackProj p γ.toContinuousMap) t).comp
        ⟨pullbackFibreHomeomorph p γ.toContinuousMap t, Homeomorph.continuous _⟩) := fun t =>
    (isWeakHomotopyEquivalence_fibreIncl (isSerreFibration_pathPullbackProj hp _) t).comp
      (isWeakHomotopyEquivalence_homeomorph _)
  have hj' : ∀ t : I, IsWeakHomotopyEquivalence
      ((fibreIncl (pathPullbackProj p' γ') t).comp
        ⟨pullbackFibreHomeomorph p' γ' t, Homeomorph.continuous _⟩) := fun t =>
    (isWeakHomotopyEquivalence_fibreIncl (isSerreFibration_pathPullbackProj hp' _) t).comp
      (isWeakHomotopyEquivalence_homeomorph _)
  have h0 : IsWeakHomotopyEquivalence (fibreMap h (γ 0)) := by
    rw [γ.source]
    exact h₀
  have hFγw : IsWeakHomotopyEquivalence Fγ := by
    refine (hj 0).of_comp_right ?_
    exact (hj' 0).comp h0
  have h1 : IsWeakHomotopyEquivalence (fibreMap h (γ 1)) := by
    refine (hj' 1).of_comp_left ?_
    exact hFγw.comp (hj 1)
  rw [γ.target] at h1
  exact h1

end Fibres

section Frames

variable {k n : ℕ}

abbrev FrameDisk (k n : ℕ) := {φ : C(Disk k, 𝔼 k →L[ℝ] 𝔼 n) // ∀ x, Injective (φ x)}

abbrev FrameSphere (k n : ℕ) := {ψ : C(Sphere k, 𝔼 k →L[ℝ] 𝔼 n) // ∀ x, Injective (ψ x)}

def sphereToDisk : C(Sphere k, Disk k) :=
  ⟨fun x => ⟨x, sphere_subset_closedBall x.2⟩, continuous_subtype_val.subtype_mk _⟩

def frameRestriction : C(FrameDisk k n, FrameSphere k n) :=
  ⟨fun φ => ⟨φ.1.comp sphereToDisk, fun _ => φ.2 _⟩,
    ((ContinuousMap.continuous_precomp sphereToDisk).comp continuous_subtype_val).subtype_mk _⟩

theorem exists_cylinderRetraction :
    ∃ r : C(I × Disk k, I × Disk k),
      (∀ z, (r z).1 = 0 ∨ ((r z).2 : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1) ∧
      ∀ z : I × Disk k, z.1 = 0 ∨ (z.2 : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1 → r z = z := by
  classical
  set τ : I × Disk k → ℝ := fun w => ‖(w.2 : 𝔼 k)‖ + (w.1 : ℝ) / 2 with hτ
  have ht : Continuous fun w : I × Disk k => (w.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  have hx : Continuous fun w : I × Disk k => (w.2 : 𝔼 k) := continuous_subtype_val.comp continuous_snd
  have hτc : Continuous τ := (continuous_norm.comp hx).add (ht.div_const 2)
  have hden : ∀ w : I × Disk k, 0 < 1 - (w.1 : ℝ) / 2 := fun w => by linarith [w.1.2.2]
  have hnorm : ∀ w : I × Disk k, ‖(w.2 : 𝔼 k)‖ ≤ 1 := fun w => mem_closedBall_zero_iff.1 w.2.2
  have hinner : ∀ w, τ w ≤ 1 → (1 - (w.1 : ℝ) / 2)⁻¹ • (w.2 : 𝔼 k) ∈ closedBall (0 : 𝔼 k) 1 := by
    intro w hw
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (hden w).le,
      inv_mul_le_iff₀ (hden w), mul_one]
    simp only [hτ] at hw
    linarith
  have hpos : ∀ w : I × Disk k, 1 ≤ τ w → (w.2 : 𝔼 k) ≠ 0 := by
    intro w hw h0
    simp only [hτ, h0, norm_zero, zero_add] at hw
    linarith [w.1.2.2]
  have hsph : ∀ w : I × Disk k, (w.2 : 𝔼 k) ≠ 0 →
      retraction (w.2 : 𝔼 k) ∈ closedBall (0 : 𝔼 k) 1 := fun w hw =>
    mem_closedBall_zero_iff.2 (norm_retraction hw).le
  set A : I × Disk k → I × Disk k := fun w =>
    if hw : τ w ≤ 1 then (0, ⟨_, hinner w hw⟩) else w with hA
  set B : I × Disk k → I × Disk k := fun w =>
    if hw : (w.2 : 𝔼 k) ≠ 0 then
      (projIcc 0 1 zero_le_one (2 - (2 - (w.1 : ℝ)) / ‖(w.2 : 𝔼 k)‖), ⟨_, hsph w hw⟩) else w with hB
  have hAc : ContinuousOn A {w | τ w ≤ 1} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun w : {w : I × Disk k | τ w ≤ 1} =>
        ((0 : I), (⟨_, hinner w.1 w.2⟩ : Disk k)) :=
      continuous_const.prodMk ((((continuous_const.sub (ht.div_const 2)).inv₀ fun w =>
        (hden w).ne').smul hx |>.comp continuous_subtype_val).subtype_mk _)
    refine hc.congr fun w => ?_
    change _ = A w.1
    simp only [hA, dite_eq_left (show τ w.1 ≤ 1 from w.2)]
  have hBc : ContinuousOn B {w | 1 ≤ τ w} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hn : Continuous fun w : {w : I × Disk k | 1 ≤ τ w} => ‖(w.1.2 : 𝔼 k)‖ :=
      continuous_norm.comp (hx.comp continuous_subtype_val)
    have hn0 : ∀ w : {w : I × Disk k | 1 ≤ τ w}, ‖(w.1.2 : 𝔼 k)‖ ≠ 0 := fun w =>
      norm_ne_zero_iff.2 (hpos w.1 w.2)
    have hsc : Continuous fun w : {w : I × Disk k | 1 ≤ τ w} =>
        projIcc (0 : ℝ) 1 zero_le_one (2 - (2 - (w.1.1 : ℝ)) / ‖(w.1.2 : 𝔼 k)‖) :=
      continuous_projIcc.comp (continuous_const.sub
        ((continuous_const.sub (ht.comp continuous_subtype_val)).div hn hn0))
    have hrc : Continuous fun w : {w : I × Disk k | 1 ≤ τ w} => retraction (w.1.2 : 𝔼 k) := by
      unfold retraction
      exact (hn.inv₀ hn0).smul (hx.comp continuous_subtype_val)
    have hc : Continuous fun w : {w : I × Disk k | 1 ≤ τ w} =>
        (projIcc (0 : ℝ) 1 zero_le_one (2 - (2 - (w.1.1 : ℝ)) / ‖(w.1.2 : 𝔼 k)‖),
          (⟨_, hsph w.1 (hpos w.1 w.2)⟩ : Disk k)) :=
      hsc.prodMk (hrc.subtype_mk _)
    refine hc.congr fun w => ?_
    change _ = B w.1
    simp only [hB, dite_eq_left (hpos w.1 w.2)]
  have hagree : ∀ w, τ w = 1 → A w = B w := by
    intro w hw
    have h0 := hpos w hw.ge
    have hn : ‖(w.2 : 𝔼 k)‖ = 1 - (w.1 : ℝ) / 2 := by
      simp only [hτ] at hw
      linarith
    have hs0 : projIcc (0 : ℝ) 1 zero_le_one (2 - (2 - (w.1 : ℝ)) / ‖(w.2 : 𝔼 k)‖) = 0 := by
      have : 2 - (2 - (w.1 : ℝ)) / ‖(w.2 : 𝔼 k)‖ = 0 := by
        rw [hn, show 2 - (w.1 : ℝ) = 2 * (1 - (w.1 : ℝ) / 2) by ring,
          mul_div_cancel_right₀ _ (hden w).ne', sub_self]
      rw [this]
      exact projIcc_left _
    simp only [hA, hB, dite_eq_left hw.le, dite_eq_left h0, hs0]
    refine Prod.ext rfl (Subtype.ext ?_)
    change (1 - (w.1 : ℝ) / 2)⁻¹ • (w.2 : 𝔼 k) = retraction (w.2 : 𝔼 k)
    rw [retraction, hn]
  refine ⟨⟨fun w => if τ w ≤ 1 then A w else B w,
    continuous_if_le hτc continuous_const hAc hBc hagree⟩, fun w => ?_, fun w hw => ?_⟩
  · change (if τ w ≤ 1 then A w else B w).1 = 0 ∨
      ((if τ w ≤ 1 then A w else B w).2 : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1
    by_cases h : τ w ≤ 1
    · simp only [ite_eq_left h, hA, dite_eq_left h, true_or]
    · have h0 := hpos w (le_of_lt (not_le.1 h))
      simp only [ite_eq_right h, hB, dite_eq_left h0]
      exact Or.inr (mem_sphere_zero_iff_norm.2 (norm_retraction h0))
  · change (if τ w ≤ 1 then A w else B w) = w
    by_cases h : τ w ≤ 1
    · have ht0 : w.1 = 0 := by
        rcases hw with hw | hw
        · exact hw
        refine le_antisymm ?_ w.1.2.1
        change (w.1 : ℝ) ≤ 0
        simp only [hτ, mem_sphere_zero_iff_norm.1 hw] at h
        linarith
      simp only [ite_eq_left h, hA, dite_eq_left h]
      refine Prod.ext ht0.symm (Subtype.ext ?_)
      change (1 - (w.1 : ℝ) / 2)⁻¹ • (w.2 : 𝔼 k) = w.2
      rw [ht0, Set.Icc.coe_zero, zero_div, sub_zero, inv_one, one_smul]
    · have h0 := hpos w (le_of_lt (not_le.1 h))
      have hs : (w.2 : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1 := by
        rcases hw with hw | hw
        · refine absurd ?_ h
          simp only [hτ, hw, Set.Icc.coe_zero, zero_div, add_zero]
          exact hnorm w
        · exact hw
      simp only [ite_eq_right h, hB, dite_eq_left h0]
      refine Prod.ext ?_ (Subtype.ext (retraction_of_mem hs))
      change projIcc (0 : ℝ) 1 zero_le_one (2 - (2 - (w.1 : ℝ)) / ‖(w.2 : 𝔼 k)‖) = w.1
      rw [mem_sphere_zero_iff_norm.1 hs, div_one, show 2 - (2 - (w.1 : ℝ)) = w.1 by ring]
      exact projIcc_val _ _

theorem exists_glue_cylinder {W Z : Type*} [TopologicalSpace W] [TopologicalSpace Z]
    (r : C(I × Disk k, I × Disk k))
    (hr : ∀ z, (r z).1 = 0 ∨ ((r z).2 : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1)
    (hfix : ∀ z : I × Disk k, z.1 = 0 ∨ (z.2 : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1 → r z = z)
    (a : C(Z × Disk k, W)) (b : C(Z × I × Sphere k, W))
    (hab : ∀ z x, b (z, 0, x) = a (z, sphereToDisk x)) (Q : Z → I × Disk k → W → Prop)
    (ha : ∀ z x, Q z (0, x) (a (z, x)))
    (hb : ∀ z t x, Q z (t, sphereToDisk x) (b (z, t, x))) :
    ∃ G : C(Z × I × Disk k, W), (∀ z p, Q z (r p) (G (z, p))) ∧ (∀ z x, G (z, 0, x) = a (z, x)) ∧
      ∀ z t x, G (z, t, sphereToDisk x) = b (z, t, x) := by
  classical
  set ρ : Z × I × Disk k → Z × I × Disk k := fun w => (w.1, r w.2) with hρ
  have hρc : Continuous ρ := continuous_fst.prodMk (r.continuous.comp continuous_snd)
  set D₀ : Set (Z × I × Disk k) := {w | w.2.1 = 0} with hD₀
  set D₁ : Set (Z × I × Disk k) := {w | (w.2.2 : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1} with hD₁
  have hρm : ∀ w, ρ w ∈ D₀ ∪ D₁ := fun w => hr w.2
  have h0c : IsClosed D₀ := isClosed_eq (continuous_fst.comp continuous_snd) continuous_const
  have h1c : IsClosed D₁ := isClosed_sphere.preimage
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  set P : Z × I × Disk k → W := fun w =>
    if hw : (w.2.2 : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1 then b (w.1, w.2.1, ⟨_, hw⟩) else a (w.1, w.2.2)
    with hP
  have hP1 : ∀ w, ∀ hw : (w.2.2 : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1, P w = b (w.1, w.2.1, ⟨_, hw⟩) :=
    fun w hw => dite_eq_left hw
  have hP0 : ∀ w, w.2.1 = 0 → P w = a (w.1, w.2.2) := by
    intro w hw
    by_cases hs : (w.2.2 : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1
    · rw [hP1 w hs, hw, hab]
      rfl
    · exact dite_eq_right hs
  have hPc : ContinuousOn P (D₀ ∪ D₁) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ h0c h1c
    · exact (a.continuous.comp (continuous_fst.prodMk
        (continuous_snd.comp continuous_snd))).continuousOn.congr fun w hw => hP0 w hw
    · rw [continuousOn_iff_continuous_domRestrict]
      have hc : Continuous fun w : D₁ => b (w.1.1, w.1.2.1, ⟨_, w.2⟩) :=
        b.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
          (((continuous_fst.comp continuous_snd).comp continuous_subtype_val).prodMk
            ((continuous_subtype_val.comp ((continuous_snd.comp continuous_snd).comp
              continuous_subtype_val)).subtype_mk _)))
      exact hc.congr fun w => (hP1 w.1 w.2).symm
  have hPQ : ∀ w ∈ D₀ ∪ D₁, Q w.1 w.2 (P w) := by
    rintro ⟨z, t, x⟩ hw
    by_cases hs : (x : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1
    · rw [hP1 (z, t, x) hs]
      exact hb z t ⟨_, hs⟩
    · have ht : t = 0 := hw.resolve_right hs
      rw [hP0 (z, t, x) ht, ht]
      exact ha z x
  refine ⟨⟨fun w => P (ρ w), hPc.comp_continuous hρc hρm⟩, fun z p => hPQ (ρ (z, p)) (hρm (z, p)),
    fun z x => ?_, fun z t x => ?_⟩
  · change P (z, r (0, x)) = a (z, x)
    rw [hfix (0, x) (Or.inl rfl)]
    exact hP0 (z, 0, x) rfl
  · change P (z, r (t, sphereToDisk x)) = b (z, t, x)
    rw [hfix (t, sphereToDisk x) (Or.inr x.2)]
    exact hP1 (z, t, sphereToDisk x) x.2

theorem isSerreFibration_frameRestriction :
    IsSerreFibration (frameRestriction (k := k) (n := n)) := by
  intro m g H h
  have ha : Continuous fun w : (Fin m → I) × Disk k => (g w.1).1 w.2 :=
    (continuous_subtype_val.comp (g.continuous.comp continuous_fst)).eval continuous_snd
  have hb : Continuous fun w : (Fin m → I) × I × Sphere k => (H (w.1, w.2.1)).1 w.2.2 :=
    (continuous_subtype_val.comp (H.continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).eval
        (continuous_snd.comp continuous_snd)
  obtain ⟨r, hr, hfix⟩ := exists_cylinderRetraction (k := k)
  obtain ⟨G, hGi, hG0, hG1⟩ := exists_glue_cylinder r hr hfix ⟨_, ha⟩ ⟨_, hb⟩ (fun c x => by
    change (H (c, 0)).1 x = (g c).1 (sphereToDisk x)
    rw [h c]
    rfl) (fun _ _ (A : 𝔼 k →L[ℝ] 𝔼 n) => Injective A) (fun c x => (g c).2 x)
    (fun c t x => (H (c, t)).2 x)
  let Gc : C((Fin m → I) × I, C(Disk k, 𝔼 k →L[ℝ] 𝔼 n)) :=
    ContinuousMap.curry ⟨fun w => G (w.1.1, w.1.2, w.2), G.continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩
  refine ⟨⟨fun z => ⟨Gc z, fun x => hGi z.1 (z.2, x)⟩, Gc.continuous.subtype_mk _⟩,
    fun z => ?_, fun c => ?_⟩
  · exact Subtype.ext (ContinuousMap.ext fun x => hG1 z.1 z.2 x)
  · exact Subtype.ext (ContinuousMap.ext fun x => hG0 c x)

def boundaryDerivative (b : BoundaryData k n) (x : Sphere k) : 𝔼 k →L[ℝ] 𝔼 n :=
  (fderiv ℝ (radial b.g) x).comp (ContinuousLinearMap.id ℝ (𝔼 k) -
    (innerSL ℝ (x : 𝔼 k)).smulRight (x : 𝔼 k)) + (innerSL ℝ (x : 𝔼 k)).smulRight (b.g' x)

theorem boundaryDerivative_apply (b : BoundaryData k n) (x : Sphere k) (v : 𝔼 k) :
    boundaryDerivative b x v = fderiv ℝ (radial b.g) x (v - inner ℝ (x : 𝔼 k) v • (x : 𝔼 k)) +
      inner ℝ (x : 𝔼 k) v • b.g' x :=
  rfl

theorem injective_boundaryDerivative (b : BoundaryData k n) (x : Sphere k) :
    Injective (boundaryDerivative b x) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [boundaryDerivative_apply] at hv
  have hc : inner ℝ (x : 𝔼 k) v = 0 := by
    by_contra hc
    refine b.transversal x ⟨(-(inner ℝ (x : 𝔼 k) v)⁻¹) • (v - inner ℝ (x : 𝔼 k) v • (x : 𝔼 k)), ?_⟩
    rw [map_smul, eq_neg_of_add_eq_zero_left hv, smul_neg, neg_smul, neg_neg,
      inv_smul_smul₀ hc]
  rw [hc, zero_smul, sub_zero, zero_smul, add_zero] at hv
  obtain ⟨a, ha⟩ := b.immersion x v hv
  have h1 : inner ℝ (x : 𝔼 k) x = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 x.2, one_pow]
  rw [ha, real_inner_smul_right, h1, mul_one] at hc
  rw [ha, hc, zero_smul]

theorem continuous_boundaryDerivative :
    Continuous fun q : BoundaryData k n × Sphere k => boundaryDerivative q.1 q.2 := by
  have h : SmoothFamily (fun b : BoundaryData k n => radial b.g) ({0}ᶜ : Set (𝔼 k)) ∧
      SmoothFamily (fun b : BoundaryData k n => radial b.g') ({0}ᶜ : Set (𝔼 k)) :=
    smoothFamily_boundary (H := id) continuous_id
  have hmem : ∀ q : BoundaryData k n × Sphere k,
      (q.1, (q.2 : 𝔼 k)) ∈ (univ : Set (BoundaryData k n)) ×ˢ ({0}ᶜ : Set (𝔼 k)) :=
    fun q => ⟨mem_univ _, Sphere.ne_zero q.2⟩
  have hp : Continuous fun q : BoundaryData k n × Sphere k => (q.1, (q.2 : 𝔼 k)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hx : Continuous fun q : BoundaryData k n × Sphere k => (q.2 : 𝔼 k) :=
    continuous_subtype_val.comp continuous_snd
  have hD : Continuous fun q : BoundaryData k n × Sphere k =>
      fderiv ℝ (radial q.1.g) (q.2 : 𝔼 k) :=
    h.1.fderiv.continuousOn_eval.comp_continuous hp hmem
  have hg' : Continuous fun q : BoundaryData k n × Sphere k => q.1.g' q.2 := by
    have := h.2.continuousOn_eval.comp_continuous hp hmem
    refine this.congr fun q => ?_
    change radial q.1.g' (q.2 : 𝔼 k) = q.1.g' q.2
    rw [radial, ← retraction, retraction_of_mem q.2.2]
    exact Subtype.val_injective.extend_apply _ _ _
  have hi : Continuous fun q : BoundaryData k n × Sphere k => innerSL ℝ (q.2 : 𝔼 k) :=
    (innerSL ℝ).continuous.comp hx
  have hR : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
      {w : BoundaryData k n × Sphere k → W}, Continuous w →
      Continuous fun q => (innerSL ℝ (q.2 : 𝔼 k)).smulRight (w q) := fun {W _ _ w} hw =>
    ((ContinuousLinearMap.smulRightL ℝ (𝔼 k) W).continuous.comp hi).clm_apply hw
  exact (hD.clm_comp (continuous_const.sub (hR hx))).add (hR hg')

def frameOfBoundary : C(BoundaryData k n, FrameSphere k n) :=
  ⟨fun b => ⟨⟨boundaryDerivative b, continuous_boundaryDerivative.comp (Continuous.prodMk_right b)⟩,
    injective_boundaryDerivative b⟩,
    (ContinuousMap.continuous_of_continuous_uncurry
      (fun b : BoundaryData k n => (⟨boundaryDerivative b,
        continuous_boundaryDerivative.comp (Continuous.prodMk_right b)⟩ :
          C(Sphere k, 𝔼 k →L[ℝ] 𝔼 n)))
      continuous_boundaryDerivative).subtype_mk _⟩

def frameOfDisk : C(DiskImm k n, FrameDisk k n) :=
  ⟨fun h => ⟨⟨h.deriv, DiskImm.continuous_deriv.comp (Continuous.prodMk_right h)⟩,
    h.injective_deriv⟩,
    (ContinuousMap.continuous_of_continuous_uncurry
      (fun h : DiskImm k n => (⟨h.deriv,
        DiskImm.continuous_deriv.comp (Continuous.prodMk_right h)⟩ :
          C(Disk k, 𝔼 k →L[ℝ] 𝔼 n)))
      DiskImm.continuous_deriv).subtype_mk _⟩

theorem boundaryDerivative_boundaryData (h : DiskImm k n) (x : Sphere k) :
    boundaryDerivative h.boundaryData x = h.deriv (sphereToDisk x) := by
  ext1 v
  rw [boundaryDerivative_apply]
  change fderiv ℝ (radial h.boundaryValue) x (v - inner ℝ (x : 𝔼 k) v • (x : 𝔼 k)) +
    inner ℝ (x : 𝔼 k) v • fderiv ℝ h.ext x x = fderiv ℝ h.ext x v
  have h1 : inner ℝ (x : 𝔼 k) x = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 x.2, one_pow]
  rw [DiskImm.fderiv_radial_boundaryValue, inner_sub_right, real_inner_smul_right, h1, mul_one,
    sub_self, zero_smul, sub_zero, map_sub, map_smul, sub_add_cancel]

theorem frameRestriction_frameOfDisk (h : DiskImm k n) :
    frameRestriction (frameOfDisk h) = frameOfBoundary (boundaryMap k n h) :=
  Subtype.ext (ContinuousMap.ext fun x => (boundaryDerivative_boundaryData h x).symm)

theorem boundaryData_eq_iff (f h : DiskImm k n) :
    boundaryMap k n h = boundaryMap k n f ↔ ∀ x : Disk k, (x : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1 →
      h x = f x ∧ h.deriv x = f.deriv x := by
  constructor
  · intro he x hx
    have he' : h.boundaryData = f.boundaryData := he
    have h1 : boundaryDerivative h.boundaryData ⟨x, hx⟩ = h.deriv x :=
      boundaryDerivative_boundaryData h ⟨x, hx⟩
    have h2 : boundaryDerivative f.boundaryData ⟨x, hx⟩ = f.deriv x :=
      boundaryDerivative_boundaryData f ⟨x, hx⟩
    rw [he', h2] at h1
    have h3 : h.boundaryValue = f.boundaryValue := congrArg BoundaryData.g he'
    exact ⟨congrFun h3 ⟨x, hx⟩, h1.symm⟩
  · intro he
    have hg : h.boundaryValue = f.boundaryValue :=
      funext fun x => (he ⟨x, sphere_subset_closedBall x.2⟩ x.2).1
    have hg' : h.radialDerivative = f.radialDerivative := funext fun x =>
      DFunLike.congr_fun (he ⟨x, sphere_subset_closedBall x.2⟩ x.2).2 (x : 𝔼 k)
    change h.boundaryData = f.boundaryData
    simp only [DiskImm.boundaryData, hg, hg']

def relativeImmHomeomorph (f : DiskImm k n) :
    RelativeImm f ≃ₜ {h : DiskImm k n // boundaryMap k n h = boundaryMap k n f} :=
  (Homeomorph.refl _).subtype fun h => (boundaryData_eq_iff f h).symm

def relativeFrameHomeomorph (f : DiskImm k n) :
    {φ : FrameDisk k n // frameRestriction φ = frameOfBoundary (boundaryMap k n f)} ≃ₜ
      RelativeFrame f where
  toFun φ := ⟨φ.1.1, φ.1.2, fun x hx => by
    have h := congrArg (fun ψ : FrameSphere k n => ψ.1 ⟨x, hx⟩) φ.2
    exact h.trans (boundaryDerivative_boundaryData f ⟨x, hx⟩)⟩
  invFun φ := ⟨⟨φ.1, φ.2.1⟩, Subtype.ext (ContinuousMap.ext fun x =>
    (φ.2.2 (sphereToDisk x) x.2).trans (boundaryDerivative_boundaryData f x).symm)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

theorem isWeakHomotopyEquivalence_derivativeMap (hkn : k < n) (f : DiskImm k n) :
    IsWeakHomotopyEquivalence (derivativeMap f) := by
  set F : C(DiskImm k n, FrameDisk k n) := frameOfDisk with hF
  have hcomm : ∀ h, frameRestriction (F h) = frameOfBoundary (boundaryMap k n h) :=
    frameRestriction_frameOfDisk
  have hfactor : ∀ g : DiskImm k n, derivativeMap g =
      (⟨relativeFrameHomeomorph g, Homeomorph.continuous _⟩ : C(_, _)).comp
        ((fibreMap hcomm (boundaryMap k n g)).comp
          ⟨relativeImmHomeomorph g, Homeomorph.continuous _⟩) := fun g => rfl
  have hfibre : ∀ g : DiskImm k n, IsWeakHomotopyEquivalence (derivativeMap g) →
      IsWeakHomotopyEquivalence (fibreMap hcomm (boundaryMap k n g)) := by
    intro g hg
    rw [hfactor] at hg
    exact (isWeakHomotopyEquivalence_homeomorph (relativeImmHomeomorph g)).of_comp_right
      ((isWeakHomotopyEquivalence_homeomorph (relativeFrameHomeomorph g)).of_comp_left hg)
  have hhemi := hfibre _ (isWeakHomotopyEquivalence_derivativeMap_hemisphere hkn)
  have hjoin : Joined (boundaryMap k n (hemisphereImm hkn)) (boundaryMap k n f) :=
    (joined_diskImm hkn (hemisphereImm hkn) f).map (boundaryMap k n).continuous
  have hf := isWeakHomotopyEquivalence_fibreMap_of_joined
    (isSerreFibration_boundaryMap hkn) isSerreFibration_frameRestriction hcomm hjoin hhemi
  rw [hfactor]
  exact (isWeakHomotopyEquivalence_homeomorph _).comp
    (hf.comp (isWeakHomotopyEquivalence_homeomorph _))

end Frames

end Novikov.WallSurgery
