module

public import Novikov.WallSurgery.Normal.Germ
public import Novikov.WallSurgery.Realization.FramingHomotopy

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module Bundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Normal

universe u v

open SmoothCobordism (closedModel cobordismModel CompactManifold RelativeCobordism SurgeryTube
  Surgery HandleSphere openUnitBall handlePoint norm_le_of_mem_openUnitBall
  contMDiffAt_of_comp_isLocalDiffeomorphAt)

section Lift

variable {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {k q m s j t : ℕ}
  {W : CompactManifold.{u} (cobordismModel (k + 1))} {ψ : C(W, X)}
  (G : StableFraming (cobordismModel (k + 1)) (ξ.pullback ψ) t) (h : t + 1 ≤ s + j)

local notation "𝔼" => (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)
local notation "𝔸" => EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))

def traceMap (p : W) :
    (𝔼 × (Fin ξ.amb → ℝ) × (Fin t → ℝ)) →L[ℝ] 𝔼 × (Fin ξ.rank → ℝ) × (Fin t → ℝ) :=
  G.toFun p

def snocL (t : ℕ) : ((Fin t → ℝ) × ℝ) →L[ℝ] (Fin (t + 1) → ℝ) :=
  ContinuousLinearMap.pi fun l => Fin.lastCases
    (motive := fun _ => ((Fin t → ℝ) × ℝ) →L[ℝ] ℝ) (ContinuousLinearMap.snd ℝ (Fin t → ℝ) ℝ)
    (fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin t → ℝ) ℝ)) l

theorem snocL_apply (t : ℕ) (a : Fin t → ℝ) (b : ℝ) :
    snocL t (a, b) = Fin.snoc (α := fun _ => ℝ) a b := by
  funext l
  induction l using Fin.lastCases with
  | last =>
    rw [snocL, ContinuousLinearMap.pi_apply, Fin.lastCases_last, Fin.snoc_last]
    rfl
  | cast i =>
    rw [snocL, ContinuousLinearMap.pi_apply, Fin.lastCases_castSucc, Fin.snoc_castSucc]
    rfl

def stretchL (s j t : ℕ) :
    ((Fin (s + j) → ℝ) × (Fin t → ℝ) × ℝ) →L[ℝ] (Fin (s + j) → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    if hi : (i : ℕ) < t + 1 then
      (ContinuousLinearMap.proj (⟨i, hi⟩ : Fin (t + 1))).comp ((snocL t).comp
        (ContinuousLinearMap.snd ℝ (Fin (s + j) → ℝ) ((Fin t → ℝ) × ℝ)))
    else (ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.fst ℝ (Fin (s + j) → ℝ) ((Fin t → ℝ) × ℝ))

theorem stretchL_apply (s j t : ℕ) (c : Fin (s + j) → ℝ) (a : Fin t → ℝ)
    (b : ℝ) : stretchL s j t (c, a, b) = fun i : Fin (s + j) =>
      if hi : (i : ℕ) < t + 1 then Fin.snoc (α := fun _ => ℝ) a b ⟨i, hi⟩ else c i := by
  funext i
  rw [stretchL, ContinuousLinearMap.pi_apply]
  split_ifs with hi
  · exact congrFun (snocL_apply t a b) ⟨i, hi⟩
  · rfl

def liftOut (s j t : ℕ) :
    ((𝔼 × (Fin ξ.rank → ℝ) × (Fin t → ℝ)) × (Fin (s + j) → ℝ) × ℝ) →L[ℝ]
      (Fin (k + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (s + 1 + j) → ℝ) :=
  let Z := 𝔼 × (Fin ξ.rank → ℝ) × (Fin t → ℝ)
  let zP : (Z × (Fin (s + j) → ℝ) × ℝ) →L[ℝ] Z := ContinuousLinearMap.fst ℝ _ _
  let cP : (Z × (Fin (s + j) → ℝ) × ℝ) →L[ℝ] (Fin (s + j) → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let ρP : (Z × (Fin (s + j) → ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let zE : (Z × (Fin (s + j) → ℝ) × ℝ) →L[ℝ] 𝔼 := (ContinuousLinearMap.fst ℝ _ _).comp zP
  let z1 : (Z × (Fin (s + j) → ℝ) × ℝ) →L[ℝ] (Fin (k + 1) → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).comp zE
  let z0 : (Z × (Fin (s + j) → ℝ) × ℝ) →L[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 1)).comp
    ((ContinuousLinearMap.snd ℝ (Fin (k + 1) → ℝ) (EuclideanSpace ℝ (Fin 1))).comp zE)
  let zr : (Z × (Fin (s + j) → ℝ) × ℝ) →L[ℝ] (Fin ξ.rank → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp zP)
  let zs : (Z × (Fin (s + j) → ℝ) × ℝ) →L[ℝ] (Fin t → ℝ) :=
    (ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp zP)
  (insertStab (k + 1) ξ.rank s j).toContinuousLinearMap.comp
    ((z1.prod (zr.prod ((stretchL s j t).comp (cP.prod (zs.prod z0))))).prod ρP)

theorem liftOut_apply (s j t : ℕ)
    (z : 𝔼 × (Fin ξ.rank → ℝ) × (Fin t → ℝ)) (c : Fin (s + j) → ℝ) (ρ : ℝ) :
    liftOut (ξ := ξ) (k := k) s j t (z, c, ρ) =
      insertStab (k + 1) ξ.rank s j ((z.1.1, z.2.1, fun i : Fin (s + j) =>
        if hi : (i : ℕ) < t + 1 then Fin.snoc (α := fun _ => ℝ) z.2.2 (z.1.2 0) ⟨i, hi⟩
        else c i), ρ) :=
  congrArg (fun w => insertStab (k + 1) ξ.rank s j ((z.1.1, z.2.1, w), ρ))
    (stretchL_apply s j t c z.2.2 (z.1.2 0))

def liftIn (p : W) (N : (𝔸 × ℝ) →L[ℝ] 𝔼 × ℝ) :
    (𝔸 × (Fin ξ.amb → ℝ) × (Fin (s + j) → ℝ)) →L[ℝ]
      (𝔼 × (Fin ξ.rank → ℝ) × (Fin t → ℝ)) × (Fin (s + j) → ℝ) × ℝ :=
  let B := (Fin ξ.amb → ℝ) × (Fin (s + j) → ℝ)
  let wP : (𝔸 × B) →L[ℝ] (Fin ξ.amb → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ 𝔸 B)
  let cP : (𝔸 × B) →L[ℝ] (Fin (s + j) → ℝ) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ 𝔸 B)
  let ct : (𝔸 × B) →L[ℝ] ℝ := (ContinuousLinearMap.proj (Fin.castLE h (Fin.last t))).comp cP
  let ci : (𝔸 × B) →L[ℝ] (Fin t → ℝ) := ContinuousLinearMap.pi fun i =>
    (ContinuousLinearMap.proj (Fin.castLE h i.castSucc)).comp cP
  let uρ : (𝔸 × B) →L[ℝ] 𝔼 × ℝ := N.comp ((ContinuousLinearMap.fst ℝ 𝔸 B).prod ct)
  ((traceMap G p).comp (((ContinuousLinearMap.fst ℝ 𝔼 ℝ).comp uρ).prod (wP.prod ci))).prod
    (cP.prod ((ContinuousLinearMap.snd ℝ 𝔼 ℝ).comp uρ))

theorem liftIn_apply (p : W) (N : (𝔸 × ℝ) →L[ℝ] 𝔼 × ℝ) (a : 𝔸) (w : Fin ξ.amb → ℝ)
    (c : Fin (s + j) → ℝ) :
    liftIn (s := s) (j := j) G h p N (a, w, c) =
      (traceMap G p ((N (a, c (Fin.castLE h (Fin.last t)))).1, w,
        fun i => c (Fin.castLE h i.castSucc)), c, (N (a, c (Fin.castLE h (Fin.last t)))).2) := rfl

def liftGerm (p : W) (N : (𝔸 × ℝ) →L[ℝ] 𝔼 × ℝ) : GermMap ξ (k + 1) q m s j :=
  (liftOut s j t).comp (liftIn G h p N)

theorem liftGerm_apply (p : W) (N : (𝔸 × ℝ) →L[ℝ] 𝔼 × ℝ) (a : 𝔸) (w : Fin ξ.amb → ℝ)
    (c : Fin (s + j) → ℝ) (u : 𝔼) (ρ : ℝ) (hN : N (a, c (Fin.castLE h (Fin.last t))) = (u, ρ))
    (z : 𝔼 × (Fin ξ.rank → ℝ) × (Fin t → ℝ))
    (hz : traceMap G p (u, w, fun i => c (Fin.castLE h i.castSucc)) = z) :
    liftGerm G h p N (a, w, c) = insertStab (k + 1) ξ.rank s j ((z.1.1, z.2.1, fun i =>
      if hi : (i : ℕ) < t + 1 then Fin.snoc (α := fun _ => ℝ) z.2.2 (z.1.2 0) ⟨i, hi⟩ else c i),
        ρ) := by
  change liftOut s j t (liftIn G h p N (a, w, c)) = _
  rw [liftIn_apply, hN]
  dsimp only
  rw [hz]
  exact liftOut_apply s j t z c ρ

theorem isGoodGerm_liftGerm (p : W) {N : (𝔸 × ℝ) →L[ℝ] 𝔼 × ℝ} (hN : Bijective N) :
    IsGoodGerm (ψ p) (liftGerm (q := q) (m := m) (s := s) (j := j) G h p N) := by
  obtain ⟨Gp, hGp⟩ : ∃ Gp : (𝔼 × (Fin ξ.amb → ℝ) × (Fin t → ℝ)) →L[ℝ]
      𝔼 × (Fin ξ.rank → ℝ) × (Fin t → ℝ), Gp = traceMap G p := ⟨_, rfl⟩
  have happ : ∀ (a : 𝔸) (w : Fin ξ.amb → ℝ) (c : Fin (s + j) → ℝ),
      liftGerm G h p N (a, w, c) = insertStab (k + 1) ξ.rank s j
        (((Gp ((N (a, c (Fin.castLE h (Fin.last t)))).1, w,
            fun i => c (Fin.castLE h i.castSucc))).1.1,
          (Gp ((N (a, c (Fin.castLE h (Fin.last t)))).1, w,
            fun i => c (Fin.castLE h i.castSucc))).2.1, fun i =>
          if hi : (i : ℕ) < t + 1 then Fin.snoc (α := fun _ => ℝ)
            (Gp ((N (a, c (Fin.castLE h (Fin.last t)))).1, w,
              fun i => c (Fin.castLE h i.castSucc))).2.2
            ((Gp ((N (a, c (Fin.castLE h (Fin.last t)))).1, w,
              fun i => c (Fin.castLE h i.castSucc))).1.2 0) ⟨i, hi⟩ else c i),
          (N (a, c (Fin.castLE h (Fin.last t)))).2) := fun a w c =>
    liftGerm_apply G h p N a w c (N (a, c (Fin.castLE h (Fin.last t)))).1
      (N (a, c (Fin.castLE h (Fin.last t)))).2 rfl (Gp ((N (a, c (Fin.castLE h (Fin.last t)))).1, w,
        fun i => c (Fin.castLE h i.castSucc))) (by rw [hGp])
  have hfix : ∀ (u : 𝔼) (w : Fin ξ.amb → ℝ) (c : Fin t → ℝ),
      Gp (u, ξ.proj (ψ p) w, c) = Gp (u, w, c) := fun u w c => by
    rw [hGp]
    exact G.apply_proj p u w c
  have hbij : BijOn Gp {a | ξ.proj (ψ p) a.2.1 = a.2.1} univ := by
    rw [hGp]
    exact G.bijOn p
  refine ⟨fun a w c => ?_, fun _ _ => mem_univ _, fun x hx y hy e => ?_, fun y _ => ?_⟩
  · rw [happ, happ, hfix]
  · obtain ⟨a, w, c⟩ := x
    obtain ⟨a', w', c'⟩ := y
    rw [happ, happ] at e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 ((insertStab (k + 1) ξ.rank s j).injective e)
    obtain ⟨e₃, e₄⟩ := Prod.ext_iff.1 e₁
    obtain ⟨e₅, e₆⟩ := Prod.ext_iff.1 e₄
    have e₇ : ∀ l : Fin (t + 1), Fin.snoc (α := fun _ => ℝ)
        (Gp ((N (a, c (Fin.castLE h (Fin.last t)))).1, w,
          fun i => c (Fin.castLE h i.castSucc))).2.2
        ((Gp ((N (a, c (Fin.castLE h (Fin.last t)))).1, w,
          fun i => c (Fin.castLE h i.castSucc))).1.2 0) l =
        Fin.snoc (α := fun _ => ℝ)
        (Gp ((N (a', c' (Fin.castLE h (Fin.last t)))).1, w',
          fun i => c' (Fin.castLE h i.castSucc))).2.2
        ((Gp ((N (a', c' (Fin.castLE h (Fin.last t)))).1, w',
          fun i => c' (Fin.castLE h i.castSucc))).1.2 0) l := fun l => by
      have h₂ := congrFun e₆ (Fin.castLE h l)
      dsimp only at h₂
      have hl : ((Fin.castLE h l : Fin (s + j)) : ℕ) < t + 1 := l.2
      rw [dite_eq_left hl, dite_eq_left hl] at h₂
      exact h₂
    have e₈ : Gp ((N (a, c (Fin.castLE h (Fin.last t)))).1, w,
          fun i => c (Fin.castLE h i.castSucc)) =
        Gp ((N (a', c' (Fin.castLE h (Fin.last t)))).1, w',
          fun i => c' (Fin.castLE h i.castSucc)) := by
      refine Prod.ext (Prod.ext e₃ (PiLp.ext fun i => ?_)) (Prod.ext e₅ (funext fun i => ?_))
      · rw [Subsingleton.elim i 0]
        have h₂ := e₇ (Fin.last t)
        rwa [Fin.snoc_last, Fin.snoc_last] at h₂
      · have h₂ := e₇ i.castSucc
        rwa [Fin.snoc_castSucc, Fin.snoc_castSucc] at h₂
    have e₉ := hbij.injOn (x₁ := ((N (a, c (Fin.castLE h (Fin.last t)))).1, w,
        fun i => c (Fin.castLE h i.castSucc))) hx
      (x₂ := ((N (a', c' (Fin.castLE h (Fin.last t)))).1, w',
        fun i => c' (Fin.castLE h i.castSucc))) hy e₈
    obtain ⟨f₁, f₂⟩ := Prod.ext_iff.1 e₉
    obtain ⟨f₃, f₄⟩ := Prod.ext_iff.1 f₂
    have f₅ := hN.injective (a₁ := (a, c (Fin.castLE h (Fin.last t))))
      (a₂ := (a', c' (Fin.castLE h (Fin.last t)))) (Prod.ext f₁ e₂)
    obtain ⟨f₆, f₇⟩ := Prod.ext_iff.1 f₅
    refine Prod.ext f₆ (Prod.ext f₃ (funext fun i => ?_))
    by_cases hi : (i : ℕ) < t + 1
    · have hi' : i = Fin.castLE h ⟨i, hi⟩ := rfl
      have key : ∀ l : Fin (t + 1), c (Fin.castLE h l) = c' (Fin.castLE h l) := fun l => by
        induction l using Fin.lastCases with
        | last => exact f₇
        | cast l => exact congrFun f₄ l
      change c i = c' i
      rw [hi']
      exact key _
    · have h₂ := congrFun e₆ i
      dsimp only at h₂
      rwa [dite_eq_right hi, dite_eq_right hi] at h₂
  · obtain ⟨⟨⟨y₁, y₂, y₃⟩, ρ⟩, hy⟩ := (insertStab (k + 1) ξ.rank s j).surjective y
    obtain ⟨⟨u, w, ci⟩, ha, hb⟩ := hbij.surjOn (mem_univ
      (((y₁, EuclideanSpace.single (0 : Fin 1) (y₃ (Fin.castLE h (Fin.last t)))), y₂,
        fun i => y₃ (Fin.castLE h i.castSucc)) : 𝔼 × (Fin ξ.rank → ℝ) × (Fin t → ℝ)))
    obtain ⟨⟨a, ct⟩, hN'⟩ := hN.surjective (u, ρ)
    set c : Fin (s + j) → ℝ := fun i =>
      if hi : (i : ℕ) < t + 1 then Fin.snoc (α := fun _ => ℝ) ci ct ⟨i, hi⟩ else y₃ i with hc
    have hcl : ∀ l : Fin (t + 1), c (Fin.castLE h l) = Fin.snoc (α := fun _ => ℝ) ci ct l :=
      fun l => dite_eq_left (show ((Fin.castLE h l : Fin (s + j)) : ℕ) < t + 1 from l.2)
    have hct : c (Fin.castLE h (Fin.last t)) = ct := by rw [hcl, Fin.snoc_last]
    have hci : (fun i : Fin t => c (Fin.castLE h i.castSucc)) = ci :=
      funext fun i => by rw [hcl, Fin.snoc_castSucc]
    refine ⟨(a, w, c), ha, ?_⟩
    rw [happ, hct, hci, hN']
    dsimp only
    rw [hb]
    dsimp only
    refine Eq.trans (congrArg (fun z => insertStab (k + 1) ξ.rank s j ((y₁, y₂, z), ρ))
      (funext fun i => ?_)) hy
    by_cases hi : (i : ℕ) < t + 1
    · rw [dite_eq_left hi]
      have hi' : i = Fin.castLE h ⟨i, hi⟩ := rfl
      have key : ∀ l : Fin (t + 1), Fin.snoc (α := fun _ => ℝ)
          (fun i => y₃ (Fin.castLE h i.castSucc))
          ((EuclideanSpace.single (0 : Fin 1) (y₃ (Fin.castLE h (Fin.last t)))) 0) l =
            y₃ (Fin.castLE h l) := fun l => by
        induction l using Fin.lastCases with
        | last => rw [Fin.snoc_last, PiLp.single_apply, ite_eq_left rfl]
        | cast l => rw [Fin.snoc_castSucc]
      exact (key ⟨i, hi⟩).trans (congrArg y₃ hi'.symm)
    · rw [dite_eq_right hi, hc]
      exact dite_eq_right hi

theorem continuous_liftGerm {Z : Type*} [TopologicalSpace Z] {p : Z → W}
    {N : Z → (𝔸 × ℝ) →L[ℝ] 𝔼 × ℝ}
    (h₁ : ∀ x, Continuous fun z => (⟨p z, (N z x).1⟩ : TangentBundle (cobordismModel (k + 1)) W))
    (h₂ : ∀ x, Continuous fun z => (N z x).2) :
    Continuous fun z => liftGerm (s := s) (j := j) G h (p z) (N z) := by
  refine continuous_clm_apply.2 fun x => ?_
  obtain ⟨a, w, c⟩ := x
  have h₃ : Continuous fun z => (traceMap G (p z))
        ((N z (a, c (Fin.castLE h (Fin.last t)))).1, w, fun i => c (Fin.castLE h i.castSucc)) :=
    G.continuous.comp ((h₁ (a, c (Fin.castLE h (Fin.last t)))).prodMk continuous_const)
  have e : (fun z => liftGerm G h (p z) (N z) (a, w, c)) = fun z =>
      insertStab (k + 1) ξ.rank s j
        ((((traceMap G (p z))
          ((N z (a, c (Fin.castLE h (Fin.last t)))).1, w,
            fun i => c (Fin.castLE h i.castSucc))).1.1,
        ((traceMap G (p z))
          ((N z (a, c (Fin.castLE h (Fin.last t)))).1, w,
            fun i => c (Fin.castLE h i.castSucc))).2.1, fun i =>
        if hi : (i : ℕ) < t + 1 then Fin.snoc (α := fun _ => ℝ)
          ((traceMap G (p z))
            ((N z (a, c (Fin.castLE h (Fin.last t)))).1, w,
              fun i => c (Fin.castLE h i.castSucc))).2.2
          (((traceMap G (p z))
            ((N z (a, c (Fin.castLE h (Fin.last t)))).1, w,
              fun i => c (Fin.castLE h i.castSucc))).1.2 0) ⟨i, hi⟩ else c i),
        (N z (a, c (Fin.castLE h (Fin.last t)))).2) :=
    funext fun z => liftGerm_apply G h (p z) (N z) a w c _ _ rfl _ rfl
  rw [e]
  refine (insertStab (k + 1) ξ.rank s j).continuous.comp
    (((h₃.fst.fst.prodMk (h₃.snd.fst.prodMk (continuous_pi fun i => ?_))).prodMk (h₂ _)))
  by_cases hi : (i : ℕ) < t + 1
  · simp only [dite_eq_left hi]
    have key : ∀ l : Fin (t + 1), Continuous fun z => Fin.snoc (α := fun _ => ℝ)
        ((traceMap G (p z))
          ((N z (a, c (Fin.castLE h (Fin.last t)))).1, w,
            fun i => c (Fin.castLE h i.castSucc))).2.2
        (((traceMap G (p z))
          ((N z (a, c (Fin.castLE h (Fin.last t)))).1, w,
            fun i => c (Fin.castLE h i.castSucc))).1.2 0) l := fun l => by
      induction l using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last]
        exact (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp h₃.fst.snd
      | cast l =>
        simp only [Fin.snoc_castSucc]
        exact (continuous_apply l).comp h₃.snd.snd
    exact key ⟨i, hi⟩
  · simp only [dite_eq_right hi]
    exact continuous_const

theorem liftGerm_eq_frameGerm {V : CompactManifold.{u} (manifoldModel (k + 1))} {φ : C(V, X)}
    (F : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) (t + 1)) (x : V) (p : W)
    (L : (Fin (k + 1) → ℝ) →L[ℝ] 𝔼) (ν : 𝔼)
    (hr : ∀ (v : Fin (k + 1) → ℝ) (w : Fin ξ.amb → ℝ) (c : Fin (t + 1) → ℝ),
      let y := (traceMap G p)
          (L v + c (Fin.last t) • ν, w, fun i => c i.castSucc)
      (show ((Fin (k + 1) → ℝ) × (Fin ξ.amb → ℝ) × (Fin (t + 1) → ℝ)) →L[ℝ]
          (Fin (k + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (t + 1) → ℝ) from F.toFun x) (v, w, c) =
        (y.1.1, y.2.1, Fin.snoc (α := fun _ => ℝ) y.2.2 (y.1.2 0)))
    (A : 𝔸 →L[ℝ] (Fin (k + 1) → ℝ) × ℝ) (N : (𝔸 × ℝ) →L[ℝ] 𝔼 × ℝ)
    (hN : ∀ a c, N (a, c) = (L (A a).1 + c • ν, (A a).2)) :
    liftGerm G h p N = frameGerm (F.extendTo (s + j) h) x A := by
  refine ContinuousLinearMap.ext fun y => ?_
  obtain ⟨a, w, c⟩ := y
  rw [liftGerm_apply G h p N a w c _ _ (hN _ _) _ rfl, frameGerm_apply]
  refine congrArg (fun z => insertStab (k + 1) ξ.rank s j (z, (A a).2)) ?_
  have h₁ := StableFraming.extendTo_apply F h x (A a).1 w c
  have h₂ := hr (A a).1 w (c ∘ Fin.castLE h)
  dsimp only at h₂
  refine Eq.trans ?_ h₁.symm
  have h₃ : (show (Fin (k + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (t + 1) → ℝ) from
      F.toFun x ((A a).1, w, c ∘ Fin.castLE h)) = _ := h₂
  change _ = ((show (Fin (k + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (t + 1) → ℝ) from
      F.toFun x ((A a).1, w, c ∘ Fin.castLE h)).1,
    (show (Fin (k + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (t + 1) → ℝ) from
      F.toFun x ((A a).1, w, c ∘ Fin.castLE h)).2.1, fun i : Fin (s + j) =>
      if hi : (i : ℕ) < t + 1 then (show (Fin (k + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (t + 1) → ℝ)
        from F.toFun x ((A a).1, w, c ∘ Fin.castLE h)).2.2 ⟨i, hi⟩ else c i)
  rw [h₃]
  rfl

end Lift

section Forward

variable {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {k q m : ℕ}

theorem continuous_unitTau_section :
    Continuous fun t : unitInterval => (⟨t, unitTau t⟩ : TangentBundle (𝓡∂ 1) unitInterval) := by
  have htm : ContinuousOn (tangentMapWithin 𝓘(ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one)
      (Icc (0 : ℝ) 1)) (Bundle.TotalSpace.proj ⁻¹' Icc (0 : ℝ) 1) :=
    (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)).continuousOn_tangentMapWithin (by simp)
      (uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn
  have h₀ : Continuous fun t : unitInterval =>
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).symm ((t : ℝ), (1 : ℝ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).symm.continuous.comp
      (continuous_subtype_val.prodMk continuous_const)
  refine (htm.comp_continuous h₀ fun t => t.2).congr fun t => ?_
  change (⟨projIcc (0 : ℝ) 1 zero_le_one (t : ℝ), mfderivWithin 𝓘(ℝ) (𝓡∂ 1)
    (projIcc (0 : ℝ) 1 zero_le_one) (Icc (0 : ℝ) 1) (t : ℝ) (show ℝ from 1)⟩ :
      TangentBundle (𝓡∂ 1) unitInterval) = ⟨t, unitTau t⟩
  have h : ∀ a : unitInterval, a = t → ∀ u : EuclideanSpace ℝ (Fin 1), u = unitTau t →
      (⟨a, u⟩ : TangentBundle (𝓡∂ 1) unitInterval) = ⟨t, unitTau t⟩ := fun a ha u hu => by
    subst ha hu
    rfl
  exact h _ (projIcc_val zero_le_one t) _ (mfderivWithin_projIcc_eq t)

def mixN (A : (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ]
      (Fin (k + 1) → ℝ) × ℝ)
    (D : ((Fin (k + 1) → ℝ) × ℝ) →L[ℝ] (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1))
    (α β γ δ : ℝ) :
    ((EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) × ℝ) →L[ℝ]
      ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × ℝ :=
  let P := EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))
  let u : (P × ℝ) →L[ℝ] (Fin (k + 1) → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (A.comp (ContinuousLinearMap.fst ℝ P ℝ))
  let ρ : (P × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ _ _).comp (A.comp (ContinuousLinearMap.fst ℝ P ℝ))
  let c : (P × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ P ℝ
  (D.comp (u.prod (α • c + β • ρ))).prod (γ • c + δ • ρ)

theorem mixN_apply (A : (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ]
      (Fin (k + 1) → ℝ) × ℝ)
    (D : ((Fin (k + 1) → ℝ) × ℝ) →L[ℝ] (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1))
    (α β γ δ : ℝ) (a : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) (c : ℝ) :
    mixN A D α β γ δ (a, c) = (D ((A a).1, α * c + β * (A a).2), γ * c + δ * (A a).2) := rfl

theorem bijective_mixN {A : (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ]
      (Fin (k + 1) → ℝ) × ℝ}
    {D : ((Fin (k + 1) → ℝ) × ℝ) →L[ℝ] (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)}
    (hA : Bijective A) (hD : Bijective D) {α β γ δ : ℝ} (h : α * δ - β * γ ≠ 0) :
    Bijective (mixN A D α β γ δ) := by
  refine ⟨fun x y e => ?_, fun y => ?_⟩
  · obtain ⟨a, c⟩ := x
    obtain ⟨a', c'⟩ := y
    rw [mixN_apply, mixN_apply] at e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    obtain ⟨e₃, e₄⟩ := Prod.ext_iff.1 (hD.injective e₁)
    dsimp only at e₂ e₃ e₄
    have hρ : (A a).2 = (A a').2 := by
      refine sub_eq_zero.1 ((mul_eq_zero.1 (?_ : (α * δ - β * γ) * ((A a).2 - (A a').2) = 0)
        ).resolve_left h)
      linear_combination α * e₂ - γ * e₄
    have hc : c = c' := by
      refine sub_eq_zero.1 ((mul_eq_zero.1 (?_ : (α * δ - β * γ) * (c - c') = 0)).resolve_left h)
      linear_combination δ * e₄ - β * e₂
    exact Prod.ext (hA.injective (Prod.ext e₃ hρ)) hc
  · obtain ⟨⟨u, s⟩, hs⟩ := hD.surjective y.1
    set ρ := (α * y.2 - γ * s) / (α * δ - β * γ) with hρ
    set c := (δ * s - β * y.2) / (α * δ - β * γ) with hc
    obtain ⟨a, ha⟩ := hA.surjective (u, ρ)
    have h₁ : α * c + β * ρ = s := by
      rw [hρ, hc, mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff h]
      ring
    have h₂ : γ * c + δ * ρ = y.2 := by
      rw [hρ, hc, mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff h]
      ring
    refine ⟨(a, c), ?_⟩
    rw [mixN_apply, ha]
    dsimp only
    rw [h₁, h₂]
    exact Prod.ext hs rfl

variable {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {T : SurgeryTube V q m} {S : Surgery T V'}
  {c : RelativeCobordism V V' B}

def collarD (e0 : V × unitInterval → c.total) (x : V) (t : unitInterval) :
    ((Fin (k + 1) → ℝ) × ℝ) →L[ℝ] (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
  let D : ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
    mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) e0 (x, t)
  D.comp ((ContinuousLinearMap.fst ℝ (Fin (k + 1) → ℝ) ℝ).prod
    ((ContinuousLinearMap.snd ℝ (Fin (k + 1) → ℝ) ℝ).smulRight (unitTau t)))

theorem collarD_apply (e0 : V × unitInterval → c.total) (x : V) (t : unitInterval)
    (u : Fin (k + 1) → ℝ) (σ : ℝ) :
    collarD e0 x t (u, σ) = (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
      mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) e0 (x, t) (u, σ • unitTau t)) :=
  rfl

theorem bijective_collarD {e0 : V × unitInterval → c.total} {x : V} {t : unitInterval}
    (h : Injective (show ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) e0 (x, t))) :
    Bijective (collarD e0 x t) := by
  have hi : Injective (collarD e0 x t) := by
    intro a b e
    obtain ⟨u, σ⟩ := a
    obtain ⟨u', σ'⟩ := b
    rw [collarD_apply, collarD_apply] at e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (h e)
    have e₃ := congrArg (dtau t) e₂
    dsimp only at e₃
    rw [map_smul, map_smul, dtau_unitTau, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at e₃
    exact Prod.ext e₁ e₃
  refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (collarD e0 x t).toLinearMap) ?_).1 hi⟩
  rw [Module.finrank_prod, Module.finrank_prod, finrank_euclideanSpace_fin, finrank_self]

theorem continuous_collarD (τ : SurgeryTrace T S c) {e0 : V × unitInterval → c.total}
    (he0s : ∀ a : V × unitInterval, (show (cylinder V).carrier from a) ∈ τ.tube.complement →
      ContMDiffAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ e0 a)
    {Z : Type*} [TopologicalSpace Z] {x : Z → V} {t : Z → unitInterval}
    (hm : ∀ z, (show (cylinder V).carrier from (x z, t z)) ∈ τ.tube.complement)
    {u : Z → Fin (k + 1) → ℝ}
    (hu : Continuous fun z => (⟨x z, u z⟩ : TangentBundle (manifoldModel (k + 1)) V))
    (ht : Continuous t) {σ : Z → ℝ} (hσ : Continuous σ) :
    Continuous fun z => (⟨e0 (x z, t z), collarD e0 (x z) (t z) (u z, σ z)⟩ :
      TangentBundle (cobordismModel (k + 1)) c.total) := by
  set I1 := cobordismModel (k + 1) with hI1
  set O : Set (V × unitInterval) :=
    {a | (show (cylinder V).carrier from a) ∈ τ.tube.complement} with hO
  have hOo : IsOpen O := τ.tube.complement.isOpen
  have htm : ContinuousOn (tangentMapWithin I1 I1 e0 O) (Bundle.TotalSpace.proj ⁻¹' O) :=
    (show ContMDiffOn I1 I1 ∞ e0 O from
      fun a ha => (he0s a ha).contMDiffWithinAt).continuousOn_tangentMapWithin (by simp)
        hOo.uniqueMDiffOn
  have htau : Continuous fun z => (⟨t z, σ z • unitTau (t z)⟩ :
      TangentBundle (𝓡∂ 1) unitInterval) :=
    continuous_smul_tangent (J := 𝓡∂ 1) (p := t) (w := fun z => unitTau (t z))
      (continuous_unitTau_section.comp ht) hσ
  have h₀ : Continuous fun z => (equivTangentBundleProd (manifoldModel (k + 1)) V (𝓡∂ 1)
      unitInterval).symm (⟨x z, u z⟩, ⟨t z, σ z • unitTau (t z)⟩) :=
    (contMDiff_equivTangentBundleProd_symm (I := manifoldModel (k + 1)) (M := V) (I' := 𝓡∂ 1)
      (M' := unitInterval) (n := ∞)).continuous.comp (hu.prodMk htau)
  refine (htm.comp_continuous h₀ fun z => hm z).congr fun z => ?_
  change (⟨e0 (x z, t z), mfderivWithin I1 I1 e0 O (x z, t z) _⟩ : TangentBundle I1 c.total) = _
  rw [mfderivWithin_of_isOpen hOo (hm z)]
  rfl

theorem pos_time_of_inward (τ : SurgeryTrace T S c) {e0 : V × unitInterval → c.total}
    (he0 : ∀ a : τ.tube.complement, e0 a.1 = τ.handle.old a)
    (he0s : ∀ a : V × unitInterval, (show (cylinder V).carrier from a) ∈ τ.tube.complement →
      ContMDiffAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ e0 a)
    (x : V) (hx : (show (cylinder V).carrier from (x, (0 : unitInterval))) ∈ τ.tube.complement)
    (ν : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1))
    (hcone : ν ∈ posTangentConeAt (range (cobordismModel (k + 1)))
      (extChartAt (cobordismModel (k + 1)) (e0 (x, 0)) (e0 (x, 0))))
    (hrange : ∀ v, collarD e0 x 0 (v, 0) ≠ ν) (u : Fin (k + 1) → ℝ) (σ : ℝ)
    (h : collarD e0 x 0 (u, σ) = ν) : 0 < σ := by
  set I1 := cobordismModel (k + 1) with hI1
  set O : Set (V × unitInterval) :=
    {a | (show (cylinder V).carrier from a) ∈ τ.tube.complement} with hO
  have hOo : IsOpen O := τ.tube.complement.isOpen
  have hold := τ.handle.old_isSmoothOpenEmbedding
  classical
  set f : c.total → ℝ := fun y =>
    if h : y ∈ range τ.handle.old then ((h.choose.1 : V × unitInterval).2 : ℝ) else 0 with hf
  have hfold : ∀ a : τ.tube.complement,
      f (τ.handle.old a) = ((a.1 : V × unitInterval).2 : ℝ) := fun a => by
    have hm : τ.handle.old a ∈ range τ.handle.old := mem_range_self a
    change dite _ _ _ = _
    rw [dite_eq_left hm, hold.isOpenEmbedding.injective hm.choose_spec]
  have hfe : ∀ a ∈ O, f (e0 a) = ((a : V × unitInterval).2 : ℝ) := fun a ha => by
    rw [he0 ⟨a, ha⟩]
    exact hfold ⟨a, ha⟩
  have hf0 : ∀ y, 0 ≤ f y := fun y => by
    rw [hf]
    dsimp only
    split_ifs
    · exact unitInterval.nonneg _
    · exact le_rfl
  have hfx : f (e0 (x, 0)) = 0 := by
    rw [hfe _ hx]
    rfl
  have hfs : ContMDiffAt I1 𝓘(ℝ) ∞ f (e0 (x, 0)) := by
    rw [he0 ⟨(x, 0), hx⟩]
    refine contMDiffAt_of_comp_isLocalDiffeomorphAt (hold.isLocalDiffeomorph ⟨(x, 0), hx⟩) ?_
    rw [show f ∘ τ.handle.old = fun a : τ.tube.complement => ((a.1 : V × unitInterval).2 : ℝ)
      from funext hfold]
    exact ((contMDiff_subtypeVal_Icc (n := ∞)).comp (contMDiff_snd.comp
      (contMDiff_subtype_val (n := ∞) (M := (cylinder V).carrier)
        (U := τ.tube.complement)))).contMDiffAt
  have hfd := (hfs.mdifferentiableAt (by simp)).hasMFDerivAt.2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    CompTriple.comp_eq] at hfd
  have hmin : IsLocalMinOn (f ∘ (extChartAt I1 (e0 (x, 0))).symm) (range I1)
      (extChartAt I1 (e0 (x, 0)) (e0 (x, 0))) := by
    refine Eventually.of_forall fun z => ?_
    change f ((extChartAt I1 (e0 (x, 0))).symm
      (extChartAt I1 (e0 (x, 0)) (e0 (x, 0)))) ≤ f ((extChartAt I1 (e0 (x, 0))).symm z)
    rw [extChartAt_to_inv, hfx]
    exact hf0 _
  have hnn := hmin.hasFDerivWithinAt_nonneg hfd hcone
  have hcomp : (show ℝ from mfderiv I1 𝓘(ℝ) f (e0 (x, 0)) ν) = σ := by
    have h₁ := mfderiv_comp (I := I1) (I' := I1) (I'' := 𝓘(ℝ)) ((x, 0) : V × unitInterval)
      (g := f) (f := e0) (hfs.mdifferentiableAt (by simp))
      ((he0s _ hx).mdifferentiableAt (by simp))
    have h₂ : f ∘ e0 =ᶠ[𝓝 ((x, 0) : V × unitInterval)]
        (Subtype.val : unitInterval → ℝ) ∘ (Prod.snd : V × unitInterval → unitInterval) := by
      filter_upwards [hOo.mem_nhds hx] with a ha
      exact hfe a ha
    have h₃ := mfderiv_comp (I := I1) (I' := 𝓡∂ 1) (I'' := 𝓘(ℝ)) ((x, 0) : V × unitInterval)
      (g := (Subtype.val : unitInterval → ℝ)) (f := (Prod.snd : V × unitInterval → unitInterval))
      ((contMDiff_subtypeVal_Icc (n := ∞)).contMDiffAt.mdifferentiableAt (by simp))
      mdifferentiableAt_snd
    have h₄ := DFunLike.congr_fun (h₁.symm.trans (h₂.mfderiv_eq.trans h₃))
      (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from (u, σ • unitTau 0))
    rw [← h, collarD_apply]
    refine h₄.trans ?_
    change dtau 0 (show EuclideanSpace ℝ (Fin 1) from
      mfderiv I1 (𝓡∂ 1) Prod.snd ((x, 0) : V × unitInterval)
        (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from (u, σ • unitTau 0))) = σ
    rw [mfderiv_snd]
    change dtau 0 (σ • unitTau 0) = σ
    rw [map_smul, dtau_unitTau, smul_eq_mul, mul_one]
  refine lt_of_le_of_ne (hnn.trans_eq hcomp) fun h0 => hrange u ?_
  rw [h0, h]

theorem mfderiv_disc_eq (τ : SurgeryTrace T S c) {e0 : V × unitInterval → c.total}
    (he0 : ∀ a : τ.tube.complement, e0 a.1 = τ.handle.old a)
    (he0s : ∀ a : V × unitInterval, (show (cylinder V).carrier from a) ∈ τ.tube.complement →
      ContMDiffAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ e0 a)
    (η : ProjectionBundle V) {t : ℕ} (F : StableFraming (manifoldModel (k + 1)) η t)
    (s : HandleSphere q) (y : openUnitBall q × openUnitBall (m + 1))
    (hy₁ : (y.1 : EuclideanSpace ℝ (Fin q)) = (1 / 2 : ℝ) • (s : EuclideanSpace ℝ (Fin q)))
    (hy₂ : (y.2 : EuclideanSpace ℝ (Fin (m + 1))) = 0)
    (τ₀ : unitInterval) (hτ₀ : (τ₀ : ℝ) = 5 / 6)
    (ζ : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)))
    (h0 : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)))
    (hζ : handleTwist (y.1 : EuclideanSpace ℝ (Fin q)) (y.2 : EuclideanSpace ℝ (Fin (m + 1)))
      ((show EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) from
        mfderiv ((𝓡 q).prod (𝓡 (m + 1)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)))
          (fun d : openUnitBall q × openUnitBall (m + 1) => (d.1.1, d.2.1)) y ζ)) = h0) :
    (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv ((𝓡 q).prod (𝓡 (m + 1))) (cobordismModel (k + 1)) τ.handle.disc y ζ) =
      collarD e0 (T.toFun (s, 0)) τ₀ ((tubeNormal T.toFun s h0).1, -(tubeNormal T.toFun s h0).2) := by
  set I1 := cobordismModel (k + 1) with hI1
  set I := (𝓡 q).prod (𝓡 (m + 1)) with hI
  have h : q + m = k + 1 := T.dim_eq
  set ρ : openUnitBall q × openUnitBall (m + 1) →
      EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) := fun d => (d.1.1, d.2.1) with hρ
  have hρs : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) ∞ ρ :=
    (contMDiff_subtype_val.comp contMDiff_fst).prodMk_space
      (contMDiff_subtype_val.comp contMDiff_snd)
  have hnorm : ‖(y.1 : EuclideanSpace ℝ (Fin q))‖ = 1 / 2 := by
    rw [hy₁, norm_smul, norm_coe_handleSphere, mul_one,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  let Y' : Opens (openUnitBall q × openUnitBall (m + 1)) :=
    ⟨{d | 1 / 4 < ‖(ρ d).1‖}, isOpen_lt continuous_const hρs.continuous.fst.norm⟩
  set y₀ : Y' := ⟨y, show 1 / 4 < ‖(y.1 : EuclideanSpace ℝ (Fin q))‖ by
    rw [hnorm]; norm_num⟩ with hy₀
  have hval : ContMDiff I I ∞ (Subtype.val : Y' → openUnitBall q × openUnitBall (m + 1)) :=
    contMDiff_subtype_val
  set ρ' : Y' → EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) := fun d => ρ d.1 with hρ'
  have hρ's : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) ∞ ρ' :=
    hρs.comp hval
  have hheight : ∀ d : Y', 0 < sigmaHeight (ρ' d).2 := fun d => by
    have hz : ‖(ρ' d).2‖ < 1 := mem_ball_zero_iff.1 d.1.2.2
    refine div_pos ?_ (one_add_norm_sq_pos _)
    nlinarith [norm_nonneg (ρ' d).2]
  have hrpos : ∀ d : Y', 0 < ‖(ρ' d).1‖ * sigmaHeight (ρ' d).2 := fun d => by
    have h4 : 1 / 4 < ‖(ρ' d).1‖ := d.2
    exact mul_pos (by linarith) (hheight d)
  set τf : Y' → unitInterval := fun d =>
    collarTime (‖(ρ' d).1‖ * sigmaHeight (ρ' d).2) (hrpos d).le with hτf
  have hτs : ContMDiff I (𝓡∂ 1) ∞ τf := fun d => by
    refine contMDiffAt_interval ?_
    have h4 : 1 / 4 < ‖(ρ' d).1‖ := d.2
    have hx0 : (ρ' d).1 ≠ 0 := norm_ne_zero_iff.1 (by linarith : (0 : ℝ) < ‖(ρ' d).1‖).ne'
    have hv : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) =>
        ‖p.1‖ * sigmaHeight p.2) (ρ' d) := by
      refine (contDiffAt_fst.norm ℝ hx0).mul ?_
      have h₁ : ContDiff ℝ ∞ (sigmaHeight : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :=
        (contDiff_const.sub (contDiff_norm_sq ℝ)).div
          (contDiff_const.add (contDiff_norm_sq ℝ)) fun z => (one_add_norm_sq_pos z).ne'
      exact h₁.contDiffAt.comp (ρ' d) contDiffAt_snd
    have h₂ : ContDiffAt ℝ ∞ (fun v : ℝ => 1 - v / (2 * (1 + v)))
        (‖(ρ' d).1‖ * sigmaHeight (ρ' d).2) := by
      have h0 := (hrpos d).le
      exact contDiffAt_const.sub (contDiffAt_id.div
        (contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id))
        (show (2 : ℝ) * (1 + ‖(ρ' d).1‖ * sigmaHeight (ρ' d).2) ≠ 0 by positivity))
    have h₃ := ((h₂.comp (ρ' d) hv).contMDiffAt (n := ∞)).comp d
      (show ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) ∞
        ρ' d from hρ's.contMDiffAt)
    exact h₃
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) =
      finrank ℝ ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) := by
    rw [Module.finrank_prod, Module.finrank_prod, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, Module.finrank_fin_fun]
    omega
  let J := ContinuousLinearEquiv.ofFinrankEq hfin
  let Φ0 : closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 →
      (((EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) × (Fin η.amb → ℝ) ×
        (Fin t → ℝ)) →L[ℝ]
        ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.rank → ℝ) × (Fin t → ℝ)) :=
    fun _ => (J.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ _ _)).prod 0
  have hx : 1 / 2 ≤ ‖(ρ' y₀).1‖ := hnorm.ge
  have hx1 : ‖(ρ' y₀).1‖ < 1 := hnorm.trans_lt (by norm_num)
  have main := tubeFrame_eq_ballFrame (η := η) F T Φ0 (I := I) (Y := Y')
    (ρ := ρ') hρ's (fun d => (mem_ball_zero_iff.1 d.1.2.2).le) s hτs (fun _ => rfl) (y := y₀)
    hx hx1
  obtain ⟨hκs, hrad, hfr⟩ := main
  set κ : Y' → (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) × unitInterval := fun d =>
    ((normalizeTo s (ρ' d).1, ‖(ρ' d).1‖ • sigmaFlat (ρ' d).2), τf d) with hκ
  have hs0 : normalizeTo s (ρ' y₀).1 = s := by
    change normalizeTo s (y.1 : EuclideanSpace ℝ (Fin q)) = s
    rw [hy₁]
    exact normalizeTo_smul s s (by norm_num : (0 : ℝ) < 1 / 2)
  have hf0 : sigmaFlat (ρ' y₀).2 = 0 := by
    change sigmaFlat (y.2 : EuclideanSpace ℝ (Fin (m + 1))) = 0
    rw [hy₂, sigmaFlat, smul_zero]
  have hh0 : sigmaHeight (ρ' y₀).2 = 1 := by
    change sigmaHeight (y.2 : EuclideanSpace ℝ (Fin (m + 1))) = 1
    rw [hy₂, sigmaHeight, norm_zero]
    norm_num
  have hτ0 : τf y₀ = τ₀ := by
    refine Subtype.ext ?_
    change 1 - (‖(ρ' y₀).1‖ * sigmaHeight (ρ' y₀).2) /
      (2 * (1 + ‖(ρ' y₀).1‖ * sigmaHeight (ρ' y₀).2)) = τ₀.1
    rw [hh0, show ‖(ρ' y₀).1‖ = 1 / 2 from hnorm, hτ₀]
    norm_num
  have hκ0 : κ y₀ = ((s, 0), τ₀) := by
    change ((normalizeTo s (ρ' y₀).1, ‖(ρ' y₀).1‖ • sigmaFlat (ρ' y₀).2), τf y₀) = _
    rw [hs0, hf0, smul_zero, hτ0]
  have hlt : ∀ d, ((τf d : unitInterval) : ℝ) < 1 := fun d => by
    change 1 - (‖(ρ' d).1‖ * sigmaHeight (ρ' d).2) /
      (2 * (1 + ‖(ρ' d).1‖ * sigmaHeight (ρ' d).2)) < 1
    have h1 := hrpos d
    have h2 : 0 < (‖(ρ' d).1‖ * sigmaHeight (ρ' d).2) /
        (2 * (1 + ‖(ρ' d).1‖ * sigmaHeight (ρ' d).2)) := div_pos h1 (by linarith)
    linarith
  have htp : ∀ d : Y', τ.handle.disc d.1 =
      e0 (Prod.map T.toFun (id : unitInterval → unitInterval) (κ d)) := fun d => by
    have h4 : 1 / 4 < ‖(ρ' d).1‖ := d.2
    have hr0 : (0 : ℝ) < ‖(ρ' d).1‖ := by linarith
    have hx0 : (ρ' d).1 ≠ 0 := norm_ne_zero_iff.1 hr0.ne'
    have hz : ‖(d.1.2 : EuclideanSpace ℝ (Fin (m + 1)))‖ ≤ 1 :=
      norm_le_of_mem_openUnitBall d.1.2
    have hm : (show (cylinder V).carrier from
        Prod.map T.toFun (id : unitInterval → unitInterval) (κ d)) ∈ τ.tube.complement :=
      τ.mem_complement _ _ (hlt d)
    rw [he0 ⟨_, hm⟩]
    refine ((τ.handle.old_eq_disc ⟨_, hm⟩ d.1.1 d.1.2).2 ⟨hx0, normalizeTo s (ρ' d).1,
      (norm_smul_normalizeTo s _).symm, ?_⟩).symm
    change (T.toFun (normalizeTo s (ρ' d).1, ‖(ρ' d).1‖ • sigmaFlat (ρ' d).2), τf d) =
      τ.tube.toFun (normalizeTo s (ρ' d).1,
        handlePoint ‖(d.1.1 : EuclideanSpace ℝ (Fin q))‖ (norm_nonneg _)
          (d.1.2 : EuclideanSpace ℝ (Fin (m + 1))) hz)
    rw [τ.tube_apply]
    refine Prod.ext (congrArg T.toFun (Prod.ext rfl (PiLp.ext fun i => ?_))) rfl
    change ‖(ρ' d).1‖ * (2 / (1 + ‖(ρ' d).2‖ ^ 2) * (ρ' d).2 i) =
      ‖(ρ' d).1‖ * (2 * (ρ' d).2 i / (1 + ‖(ρ' d).2‖ ^ 2))
    ring
  have hv : MDifferentiableAt I I (Subtype.val : Y' → openUnitBall q × openUnitBall (m + 1)) y₀ :=
    hval.contMDiffAt.mdifferentiableAt (by simp)
  obtain ⟨ζ', hζ'⟩ := (bijective_mfderiv_val (I := I) Y' y₀).surjective ζ
  have hρd : (show EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) from
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) ρ' y₀ ζ') =
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) ρ y ζ := by
    have h₂ := mfderiv_comp (I := I) (I' := I)
      (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)))) y₀
      (g := ρ) (f := (Subtype.val : Y' → openUnitBall q × openUnitBall (m + 1)))
      (hρs.contMDiffAt.mdifferentiableAt (by simp)) hv
    refine (DFunLike.congr_fun h₂ ζ').trans ?_
    exact congrArg (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin q) ×
      EuclideanSpace ℝ (Fin (m + 1))) ρ y) hζ'
  set dκ : (EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) ×
      EuclideanSpace ℝ (Fin 1) := mfderiv I ((tubeModel q m).prod (𝓡∂ 1)) κ y₀ ζ' with hdκ
  have htwist : shellTurn (m := m) (κ y₀).1.1 (κ y₀).2 dκ = h0 := by
    have h1 := hfr ζ' 0 0
    have hr1 : tubeRadius (κ y₀) ≤ 1 := hrad.trans_le hx1.le
    rw [tubeFrame, ite_eq_left hr1] at h1
    have h2 := J.injective (congrArg Prod.fst h1)
    refine h2.trans ?_
    change handleTwist (ρ' y₀).1 (ρ' y₀).2 _ = h0
    rw [hρd]
    exact hζ
  have hsplit : (show EuclideanSpace ℝ (Fin q) from
        coreDerivative (κ y₀).1.1 dκ.1.1 - (dtau (κ y₀).2 dκ.2) • ((κ y₀).1.1 :
          EuclideanSpace ℝ (Fin q))) = h0.1 ∧ dκ.1.2 = h0.2 :=
    ⟨congrArg Prod.fst htwist, congrArg Prod.snd htwist⟩
  have hs1 : (κ y₀).1.1 = s := congrArg (fun z => z.1.1) hκ0
  have hτ1 : (κ y₀).2 = τ₀ := congrArg Prod.snd hκ0
  have hA : (sphereEquiv s).symm h0.1 = (dκ.1.1, -(dtau τ₀ dκ.2)) := by
    rw [ContinuousLinearEquiv.symm_apply_eq, sphereEquiv_apply, ← hsplit.1, hs1, hτ1]
    dsimp only
    rw [neg_smul, ← sub_eq_add_neg]
  have hN : tubeNormal T.toFun s h0 =
      ((show Fin (k + 1) → ℝ from mfderiv (tubeModel q m) (manifoldModel (k + 1)) T.toFun (s, 0)
        (dκ.1.1, dκ.1.2)), -(dtau τ₀ dκ.2)) := by
    rw [tubeNormal_apply, hA, ← hsplit.2]
    rfl
  rw [hN, collarD_apply]
  dsimp only
  rw [neg_neg]
  have ha : (dtau τ₀ dκ.2) • unitTau τ₀ = dκ.2 := by
    refine (dtau_bijective τ₀).injective ?_
    rw [map_smul, dtau_unitTau, smul_eq_mul, mul_one]
  rw [ha]
  have hΦs : ContMDiff ((tubeModel q m).prod (𝓡∂ 1)) I1 ∞
      (Prod.map T.toFun (id : unitInterval → unitInterval)) :=
    T.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff.prodMap contMDiff_id
  have hmem : (show (cylinder V).carrier from (T.toFun (s, 0), τ₀)) ∈ τ.tube.complement :=
    τ.mem_complement _ _ (by rw [hτ₀]; norm_num)
  have hpt : Prod.map T.toFun (id : unitInterval → unitInterval) (κ y₀) = (T.toFun (s, 0), τ₀) := by
    rw [hκ0]
    rfl
  have h₁ := mfderiv_comp (I := I) (I' := I) (I'' := I1) y₀ (g := τ.handle.disc)
    (f := (Subtype.val : Y' → openUnitBall q × openUnitBall (m + 1)))
    ((τ.handle.disc_isSmoothOpenEmbedding.isLocalDiffeomorph _).contMDiffAt.mdifferentiableAt
      (by simp)) hv
  have h₂ := mfderiv_comp (I := I) (I' := (tubeModel q m).prod (𝓡∂ 1)) (I'' := I1) y₀
    (g := Prod.map T.toFun (id : unitInterval → unitInterval)) (f := κ)
    (hΦs.contMDiffAt.mdifferentiableAt (by simp)) (hκs.mdifferentiableAt (by simp))
  have h₃ := mfderiv_comp (I := I) (I' := I1) (I'' := I1) y₀ (g := e0)
    (f := Prod.map T.toFun (id : unitInterval → unitInterval) ∘ κ)
    (show MDifferentiableAt I1 I1 e0 (Prod.map T.toFun id (κ y₀)) by
      rw [hpt]
      exact (he0s _ hmem).mdifferentiableAt (by simp))
    (hΦs.contMDiffAt.comp y₀ hκs |>.mdifferentiableAt (by simp))
  have e : (τ.handle.disc ∘ (Subtype.val : Y' → openUnitBall q × openUnitBall (m + 1))) =
      e0 ∘ (Prod.map T.toFun (id : unitInterval → unitInterval) ∘ κ) := funext htp
  have h₄ : (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
      mfderiv I I1 τ.handle.disc y ζ) =
      mfderiv I I1 (τ.handle.disc ∘ (Subtype.val : Y' → openUnitBall q × openUnitBall (m + 1)))
        y₀ ζ' := by
    refine Eq.trans ?_ (DFunLike.congr_fun h₁ ζ').symm
    exact (congrArg (mfderiv I I1 τ.handle.disc y) hζ').symm
  refine h₄.trans ?_
  rw [e]
  refine (DFunLike.congr_fun h₃ ζ').trans ?_
  have h₅ : (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
      mfderiv I I1 (Prod.map T.toFun (id : unitInterval → unitInterval) ∘ κ) y₀ ζ') =
      ((show Fin (k + 1) → ℝ from mfderiv (tubeModel q m) (manifoldModel (k + 1)) T.toFun (s, 0)
        (dκ.1.1, dκ.1.2)), dκ.2) := by
    refine (DFunLike.congr_fun h₂ ζ').trans ?_
    change mfderiv ((tubeModel q m).prod (𝓡∂ 1)) I1
      (Prod.map T.toFun (id : unitInterval → unitInterval)) (κ y₀) dκ = _
    rw [show mfderiv ((tubeModel q m).prod (𝓡∂ 1)) I1
          (Prod.map T.toFun (id : unitInterval → unitInterval)) (κ y₀) = _ from
        mfderiv_prodMap (T.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff.contMDiffAt
          |>.mdifferentiableAt (by simp)) mdifferentiableAt_id, mfderiv_id]
    have e₁ : (κ y₀).1 = (s, 0) := congrArg Prod.fst hκ0
    have e₂ : ∀ p : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)), p = (s, 0) →
        ∀ u : EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1)),
          (show Fin (k + 1) → ℝ from
            mfderiv (tubeModel q m) (manifoldModel (k + 1)) T.toFun p u) =
            mfderiv (tubeModel q m) (manifoldModel (k + 1)) T.toFun (s, 0) u := fun p hp u => by
      subst hp
      rfl
    exact Prod.ext (e₂ _ e₁ _) rfl
  refine (congrArg (mfderiv I1 I1 e0 (Prod.map T.toFun id (κ y₀))) h₅).trans ?_
  have e₃ : ∀ a : V × unitInterval, a = (T.toFun (s, 0), τ₀) →
      ∀ u : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1),
        (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from mfderiv I1 I1 e0 a u) =
          mfderiv I1 I1 e0 (T.toFun (s, 0), τ₀) u := fun a ha u => by
    subst ha
    rfl
  exact e₃ _ hpt _

end Forward

end Novikov.WallSurgery.Normal
