module

public import Novikov.HomotopySphere.CollaredPair
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

@[expose] public section

noncomputable section

open Set Function Topology
open scoped unitInterval NNReal

namespace Novikov.WallSurgery.Tori

open ContinuousMap (Homotopy)

variable {A B X P : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
  [TopologicalSpace P]

def HasHEP (i : C(A, X)) : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z] (f : C(X, Z)) (h : C(A × I, Z)), (∀ a, h (a, 0) = f (i a)) →
    ∃ F : C(X × I, Z), (∀ x, F (x, 0) = f x) ∧ ∀ a t, F (i a, t) = h (a, t)

theorem HasHEP.prod {i : C(A, X)} (hi : HasHEP i) :
    HasHEP (i.prodMap (ContinuousMap.id I)) := by
  intro Z _ f h h0
  let h' : C((A × I) × I, Z) :=
    ⟨fun p => h ((p.1.1, p.2), p.1.2), by fun_prop⟩
  obtain ⟨F, hF0, hFi⟩ := hi C(I, Z) f.curry h'.curry fun a => ContinuousMap.ext fun s => h0 (a, s)
  refine ⟨⟨fun p => F (p.1.1, p.2) p.1.2, by fun_prop⟩, fun x => ?_, fun a t => ?_⟩
  · exact DFunLike.congr_fun (hF0 x.1) x.2
  · exact DFunLike.congr_fun (hFi a.1 t) a.2

theorem hasHEP_of_collar [CompactSpace A] [T2Space X] (i : C(A, X)) (κ : A × ℝ≥0 → X)
    (hκ : IsOpenEmbedding κ) (hκ0 : ∀ a, κ (a, 0) = i a) : HasHEP i :=
  fun Z _ f h h0 => Novikov.HomotopySphere.hasHomotopyExtension_of_collar i κ hκ hκ0 Z f h h0

structure IsGluing (i : C(A, X)) (h : C(A, B)) (j : C(X, P)) (k : C(B, P)) : Prop where
  comm : j.comp i = k.comp h
  surj : ∀ p, (∃ x, j x = p) ∨ ∃ b, k b = p
  desc : ∀ (Z : Type) [TopologicalSpace Z] (u : C(X, Z)) (v : C(B, Z)), u.comp i = v.comp h →
    ∃ w : C(P, Z), w.comp j = u ∧ w.comp k = v

theorem exists_isGluing (i : C(A, X)) (h : C(A, B)) :
    ∃ (P : Type) (_ : TopologicalSpace P) (j : C(X, P)) (k : C(B, P)), IsGluing i h j k := by
  let r : X ⊕ B → X ⊕ B → Prop := fun s t => ∃ a, s = Sum.inl (i a) ∧ t = Sum.inr (h a)
  refine ⟨Quot r, inferInstance, ⟨fun x => Quot.mk r (Sum.inl x), by fun_prop⟩,
    ⟨fun b => Quot.mk r (Sum.inr b), by fun_prop⟩,
    ⟨ContinuousMap.ext fun a => Quot.sound ⟨a, rfl, rfl⟩, ?_, ?_⟩⟩
  · rintro ⟨x | b⟩
    exacts [Or.inl ⟨x, rfl⟩, Or.inr ⟨b, rfl⟩]
  · intro Z _ u v huv
    have c : ∀ s t, r s t → Sum.elim u v s = Sum.elim u v t := by
      rintro s t ⟨a, rfl, rfl⟩
      exact DFunLike.congr_fun huv a
    exact ⟨⟨Quot.lift (Sum.elim u v) c,
      continuous_quot_lift c (u.continuous.sumElim v.continuous)⟩, rfl, rfl⟩

namespace IsGluing

variable {i : C(A, X)} {h : C(A, B)} {j : C(X, P)} {k : C(B, P)}

theorem hom_ext (hP : IsGluing i h j k) {Z : Type} {w w' : P → Z} (hj : ∀ x, w (j x) = w' (j x))
    (hk : ∀ b, w (k b) = w' (k b)) : w = w' := by
  funext p
  rcases hP.surj p with ⟨x, rfl⟩ | ⟨b, rfl⟩
  exacts [hj x, hk b]

theorem exists_homotopy (hP : IsGluing i h j k) {Z : Type} [TopologicalSpace Z] {w w' : C(P, Z)}
    (F : Homotopy (w.comp j) (w'.comp j)) (G : Homotopy (w.comp k) (w'.comp k))
    (c : ∀ t a, F (t, i a) = G (t, h a)) :
    ∃ W : Homotopy w w', (∀ t x, W (t, j x) = F (t, x)) ∧ ∀ t b, W (t, k b) = G (t, b) := by
  let F' : C(X × I, Z) := ⟨fun p => F (p.2, p.1), by fun_prop⟩
  let G' : C(B × I, Z) := ⟨fun p => G (p.2, p.1), by fun_prop⟩
  obtain ⟨V, hj, hk⟩ := hP.desc C(I, Z) F'.curry G'.curry
    (ContinuousMap.ext fun a => ContinuousMap.ext fun t => c t a)
  have ej : ∀ t x, V (j x) t = F (t, x) := fun t x =>
    DFunLike.congr_fun (DFunLike.congr_fun hj x) t
  have ek : ∀ t b, V (k b) t = G (t, b) := fun t b =>
    DFunLike.congr_fun (DFunLike.congr_fun hk b) t
  have e0 : (fun p => V p 0) = w :=
    hP.hom_ext (fun x => (ej 0 x).trans (F.apply_zero x))
      fun b => (ek 0 b).trans (G.apply_zero b)
  have e1 : (fun p => V p 1) = w' :=
    hP.hom_ext (fun x => (ej 1 x).trans (F.apply_one x))
      fun b => (ek 1 b).trans (G.apply_one b)
  exact ⟨⟨⟨fun p => V p.2 p.1, by fun_prop⟩, congrFun e0, congrFun e1⟩, ej, ek⟩

theorem hasHEP (hP : IsGluing i h j k) (hi : HasHEP i) : HasHEP k := by
  intro Z _ f H H0
  obtain ⟨G, G0, Gi⟩ := hi Z (f.comp j) (H.comp (h.prodMap (ContinuousMap.id I))) fun a =>
    (H0 (h a)).trans (congrArg f (DFunLike.congr_fun hP.comm a).symm)
  obtain ⟨V, hj, hk⟩ := hP.desc C(I, Z) G.curry H.curry
    (ContinuousMap.ext fun a => ContinuousMap.ext fun t => Gi a t)
  have ej : ∀ x t, V (j x) t = G (x, t) := fun x t =>
    DFunLike.congr_fun (DFunLike.congr_fun hj x) t
  have ek : ∀ b t, V (k b) t = H (b, t) := fun b t =>
    DFunLike.congr_fun (DFunLike.congr_fun hk b) t
  have e0 : (fun p => V p 0) = f :=
    hP.hom_ext (fun x => (ej x 0).trans (G0 x)) fun b => (ek b 0).trans (H0 b)
  exact ⟨⟨fun p => V p.1 p.2, by fun_prop⟩, congrFun e0, ek⟩

theorem of_comp {E R : Type} [TopologicalSpace E] [TopologicalSpace R] (hP : IsGluing i h j k)
    {g : C(B, E)} {u : C(X, R)} {v : C(E, R)} (hR : IsGluing i (g.comp h) u v) (w : C(P, R))
    (wj : w.comp j = u) (wk : w.comp k = v.comp g) : IsGluing k g w v := by
  refine ⟨wk, fun r => ?_, fun Z _ a b ab => ?_⟩
  · rcases hR.surj r with ⟨x, rfl⟩ | ⟨e, rfl⟩
    exacts [Or.inl ⟨j x, DFunLike.congr_fun wj x⟩, Or.inr ⟨e, rfl⟩]
  · obtain ⟨c, cu, cv⟩ := hR.desc Z (a.comp j) b (by
      rw [ContinuousMap.comp_assoc, hP.comm, ← ContinuousMap.comp_assoc, ab,
        ContinuousMap.comp_assoc])
    refine ⟨c, DFunLike.coe_injective (hP.hom_ext (fun x => ?_) fun y => ?_), cv⟩
    · change c (w (j x)) = a (j x)
      rw [show w (j x) = u x from DFunLike.congr_fun wj x]
      exact DFunLike.congr_fun cu x
    · change c (w (k y)) = a (k y)
      rw [show w (k y) = v (g y) from DFunLike.congr_fun wk y]
      exact (DFunLike.congr_fun cv (g y)).trans (DFunLike.congr_fun ab y).symm

end IsGluing

theorem quotient_trans_right_cancel {M : Type*} [TopologicalSpace M] {x y z : M}
    {a b : Path.Homotopic.Quotient x y} {r : Path.Homotopic.Quotient y z}
    (h : a.trans r = b.trans r) : a = b := by
  have c := congrArg (fun t => t.trans r.symm) h
  simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl] using c

theorem exists_coherent_homotopyInverse [CompactSpace A] [T2Space A] [CompactSpace B]
    [T2Space B] (e : ContinuousMap.HomotopyEquiv A B) :
    ∃ (g : C(B, A)) (H : Homotopy (g.comp e.toFun) (ContinuousMap.id A))
      (K : Homotopy (e.toFun.comp g) (ContinuousMap.id B)) (Γ : C((A × I) × I, B)),
      (∀ a t, Γ ((a, t), 0) = e (H (t, a))) ∧ (∀ a t, Γ ((a, t), 1) = K (t, e a)) ∧
      (∀ a s, Γ ((a, 0), s) = e (g (e a))) ∧ ∀ a s, Γ ((a, 1), s) = e a := by
  obtain ⟨H⟩ := e.left_inv
  obtain ⟨K⟩ := e.right_inv
  set f := e.toFun with hf
  set g := e.invFun with hg
  let p : Path (g.comp f) (ContinuousMap.id A) :=
    ⟨H.curry, ContinuousMap.ext H.apply_zero, ContinuousMap.ext H.apply_one⟩
  let q : Path (f.comp g) (ContinuousMap.id B) :=
    ⟨K.curry, ContinuousMap.ext K.apply_zero, ContinuousMap.ext K.apply_one⟩
  let Φ : Homotopy (⟨(g.comp f).comp, ContinuousMap.continuous_postcomp _⟩ : C(C(A, A), C(A, A)))
      (ContinuousMap.id C(A, A)) :=
    { toFun := fun z => (p z.1).comp z.2
      continuous_toFun := ContinuousMap.continuous_comp'.comp
        (continuous_snd.prodMk (p.continuous.comp continuous_fst))
      map_zero_left := fun u => by
        change (p 0).comp u = (g.comp f).comp u
        rw [p.source]
      map_one_left := fun u => by
        change (p 1).comp u = u
        rw [p.target, ContinuousMap.id_comp] }
  let Ψ : Homotopy (⟨(f.comp g).comp, ContinuousMap.continuous_postcomp _⟩ : C(C(A, B), C(A, B)))
      (ContinuousMap.id C(A, B)) :=
    { toFun := fun z => (q z.1).comp z.2
      continuous_toFun := ContinuousMap.continuous_comp'.comp
        (continuous_snd.prodMk (q.continuous.comp continuous_fst))
      map_zero_left := fun u => by
        change (q 0).comp u = (f.comp g).comp u
        rw [q.source]
      map_one_left := fun u => by
        change (q 1).comp u = u
        rw [q.target, ContinuousMap.id_comp] }
  let pgf : Path ((g.comp f).comp (g.comp f)) (g.comp f) :=
    ⟨⟨fun t => (p t).comp (g.comp f), (ContinuousMap.continuous_precomp _).comp p.continuous⟩,
      congrArg (·.comp (g.comp f)) p.source,
      (congrArg (·.comp (g.comp f)) p.target).trans (ContinuousMap.id_comp _)⟩
  have comm : Path.Homotopic.Quotient.mk
      (p.map (ContinuousMap.continuous_postcomp (X := A) (g.comp f))) =
      Path.Homotopic.Quotient.mk pgf := by
    have n := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt Φ p)
    have e1 : Φ.evalAt (ContinuousMap.id A) = p := by
      ext t a
      rfl
    have e2 : Φ.evalAt (g.comp f) = pgf := by
      ext t a
      rfl
    have e3 : p.map (map_continuous (ContinuousMap.id C(A, A))) = p := by
      ext t a
      rfl
    rw [e1, e2, e3] at n
    exact quotient_trans_right_cancel (r := Path.Homotopic.Quotient.mk p) n
  set f3 := f.comp (g.comp f) with hf3
  set f5 := (f.comp g).comp f3 with hf5
  let r : Path f3 f :=
    ⟨⟨fun t => f.comp (p t), (ContinuousMap.continuous_postcomp f).comp p.continuous⟩,
      congrArg f.comp p.source, congrArg f.comp p.target⟩
  let Kf : Path f3 f :=
    ⟨⟨fun t => (q t).comp f, (ContinuousMap.continuous_precomp f).comp q.continuous⟩,
      congrArg (·.comp f) q.source, congrArg (·.comp f) q.target⟩
  let Kfgf : Path f5 f3 :=
    ⟨⟨fun t => (q t).comp f3, (ContinuousMap.continuous_precomp f3).comp q.continuous⟩,
      congrArg (·.comp f3) q.source, congrArg (·.comp f3) q.target⟩
  let M : Path f5 f3 :=
    ⟨⟨fun t => f.comp ((p t).comp (g.comp f)), (ContinuousMap.continuous_postcomp f).comp
        ((ContinuousMap.continuous_precomp _).comp p.continuous)⟩,
      congrArg (fun u => f.comp (u.comp (g.comp f))) p.source,
      congrArg (fun u => f.comp (u.comp (g.comp f))) p.target⟩
  let N : Path f5 f3 :=
    ⟨⟨fun t => (f.comp g).comp (r t), (ContinuousMap.continuous_postcomp _).comp r.continuous⟩,
      congrArg (f.comp g).comp r.source, congrArg (f.comp g).comp r.target⟩
  have natural : Path.Homotopic.Quotient.mk (N.trans Kf) =
      Path.Homotopic.Quotient.mk (Kfgf.trans r) := by
    have n := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt Ψ r)
    have n1 : Ψ.evalAt f = Kf := by
      ext t a
      rfl
    have n2 : Ψ.evalAt f3 = Kfgf := by
      ext t a
      rfl
    have n3 : r.map (map_continuous (ContinuousMap.id C(A, B))) = r := by
      ext t a
      rfl
    rw [n1, n2, n3] at n
    exact n
  have m2 : Path.Homotopic.Quotient.mk M = Path.Homotopic.Quotient.mk N := by
    have c := (Path.Homotopic.Quotient.eq.1 comm).map
      (⟨f.comp, ContinuousMap.continuous_postcomp (X := A) f⟩ : C(C(A, A), C(A, B)))
    have e1 : M = (pgf.map (ContinuousMap.continuous_postcomp f)).cast rfl rfl := by
      ext t a
      rfl
    have e2 : N = ((p.map (ContinuousMap.continuous_postcomp (X := A) (g.comp f))).map
        (ContinuousMap.continuous_postcomp f)).cast rfl rfl := by
      ext t a
      rfl
    rw [e1, e2]
    exact (Path.Homotopic.Quotient.eq.2 (c.symm.pathCast rfl rfl))
  let Khh : Path ((f.comp g).comp (f.comp g)) (f.comp g) :=
    ⟨⟨fun t => (q t).comp (f.comp g), (ContinuousMap.continuous_precomp _).comp q.continuous⟩,
      congrArg (·.comp (f.comp g)) q.source, congrArg (·.comp (f.comp g)) q.target⟩
  let Mb : Path ((f.comp g).comp (f.comp g)) (f.comp g) :=
    ⟨⟨fun t => f.comp ((p t).comp g), (ContinuousMap.continuous_postcomp f).comp
        ((ContinuousMap.continuous_precomp g).comp p.continuous)⟩,
      congrArg (fun u => f.comp (u.comp g)) p.source,
      congrArg (fun u => f.comp (u.comp g)) p.target⟩
  let K' : Path (f.comp g) (ContinuousMap.id B) := Khh.symm.trans (Mb.trans q)
  let K'f : Path f3 f := (K'.map (ContinuousMap.continuous_precomp f)).cast rfl rfl
  have split : K'f = Kfgf.symm.trans (M.trans Kf) := by
    ext t a
    change K' t (f a) = (Kfgf.symm.trans (M.trans Kf)) t a
    simp only [K', Path.trans_apply]
    split_ifs <;> rfl
  have key : Path.Homotopic.Quotient.mk r = Path.Homotopic.Quotient.mk K'f := by
    rw [split, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, m2, ← Path.Homotopic.Quotient.mk_trans N, natural,
      Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  obtain ⟨Γ⟩ := Path.Homotopic.Quotient.eq.1 key
  let K'' : Homotopy (f.comp g) (ContinuousMap.id B) :=
    { toContinuousMap := K'.toContinuousMap.uncurry
      map_zero_left := fun b => DFunLike.congr_fun K'.source b
      map_one_left := fun b => DFunLike.congr_fun K'.target b }
  let G : C((I × I) × A, B) := Γ.toContinuousMap.uncurry
  refine ⟨g, H, K'', ⟨fun z => G ((z.2, z.1.2), z.1.1), by fun_prop⟩, fun a t => ?_,
    fun a t => ?_, fun a s => ?_, fun a s => ?_⟩
  · exact DFunLike.congr_fun (Γ.apply_zero t) a
  · exact DFunLike.congr_fun (Γ.apply_one t) a
  · exact DFunLike.congr_fun (Γ.source s) a
  · exact DFunLike.congr_fun (Γ.target s) a

theorem exists_homotopyInverse_under_of_hasHEP {A X Y : Type} [TopologicalSpace A]
    [TopologicalSpace X] [TopologicalSpace Y] (i : C(A, X)) (j : C(A, Y))
    (hi : HasHEP i) (hj : HasHEP j) (f : C(X, Y)) (hf : ∀ a, f (i a) = j a) (g₀ : C(Y, X))
    (h₀ : (g₀.comp f).Homotopic (ContinuousMap.id X)) :
    ∃ g : C(Y, X), (∀ a, g (j a) = i a) ∧ g.Homotopic g₀ ∧ ∃ H : C(X × I, X),
      (∀ x, H (x, 0) = g (f x)) ∧ (∀ x, H (x, 1) = x) ∧ ∀ a t, H (i a, t) = i a := by
  obtain ⟨h⟩ := h₀
  have start : ∀ a, h (0, i a) = g₀ (j a) := fun a => by
    rw [h.apply_zero, ContinuousMap.comp_apply, hf]
  obtain ⟨G, hG0, hGj⟩ := hj X g₀
    ⟨fun p => h (p.2, i p.1), by fun_prop⟩ start
  set g : C(Y, X) := ⟨fun y => G (y, 1), by fun_prop⟩ with hg
  have hgj : ∀ a, g (j a) = i a := fun a => by
    change G (j a, 1) = i a
    rw [hGj]
    change h (1, i a) = i a
    rw [h.apply_one]
    rfl
  have hgg : g₀.Homotopic g := ⟨{
    toFun := fun p => G (p.2, p.1)
    continuous_toFun := by fun_prop
    map_zero_left := hG0
    map_one_left := fun _ => rfl }⟩
  set k : C(X × I, X) := ⟨fun p =>
    if (p.2 : ℝ) ≤ 1 / 2 then G (f p.1, projIcc 0 1 zero_le_one (1 - 2 * (p.2 : ℝ)))
    else h (projIcc 0 1 zero_le_one (2 * (p.2 : ℝ) - 1), p.1), by
      refine continuous_if_le (by fun_prop) continuous_const (by fun_prop) (by fun_prop)
        fun p hp => ?_
      have e₀ : projIcc (0 : ℝ) 1 zero_le_one (1 - 2 * (p.2 : ℝ)) = 0 := by
        rw [hp, show (1 : ℝ) - 2 * (1 / 2) = 0 by norm_num, projIcc_left]
        rfl
      have e₁ : projIcc (0 : ℝ) 1 zero_le_one (2 * (p.2 : ℝ) - 1) = 0 := by
        rw [hp, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, projIcc_left]
        rfl
      rw [e₀, e₁, hG0, h.apply_zero]
      rfl⟩ with hk
  set K : C((A × I) × I, X) := ⟨fun p =>
    h (projIcc 0 1 zero_le_one (max |2 * (p.1.2 : ℝ) - 1| (p.2 : ℝ)), i p.1.1),
    by fun_prop⟩ with hK
  have hK0 : ∀ a : A × I, K (a, 0) = k (i a.1, a.2) := by
    rintro ⟨a, s⟩
    change h (projIcc 0 1 zero_le_one (max |2 * (s : ℝ) - 1| ((0 : I) : ℝ)), i a) =
      if (s : ℝ) ≤ 1 / 2 then G (f (i a), projIcc 0 1 zero_le_one (1 - 2 * (s : ℝ)))
      else h (projIcc 0 1 zero_le_one (2 * (s : ℝ) - 1), i a)
    rw [Set.Icc.coe_zero, max_eq_left (abs_nonneg _)]
    split_ifs with hs
    · rw [hf, hGj]
      change _ = h (projIcc 0 1 zero_le_one (1 - 2 * (s : ℝ)), i a)
      rw [abs_of_nonpos (by linarith), neg_sub]
    · rw [abs_of_nonneg (by linarith [not_le.1 hs])]
  obtain ⟨F, hF0, hFi⟩ := hi.prod X k K hK0
  set P : X × I → (X × I) × I := fun p =>
    ((p.1, projIcc 0 1 zero_le_one (3 * (p.2 : ℝ) - 1)),
      projIcc 0 1 zero_le_one (min (3 * (p.2 : ℝ)) (3 - 3 * p.2))) with hP
  have hPc : Continuous P := by fun_prop
  have hP0 : ∀ x, F (P (x, 0)) = g (f x) := fun x => by
    have e : P (x, 0) = ((x, 0), 0) := by
      simp only [hP, Set.Icc.coe_zero]
      norm_num [projIcc_of_le_left]
    rw [e, hF0]
    change (if ((0 : I) : ℝ) ≤ 1 / 2 then
      G (f x, projIcc 0 1 zero_le_one (1 - 2 * ((0 : I) : ℝ)))
      else h (projIcc 0 1 zero_le_one (2 * ((0 : I) : ℝ) - 1), x)) = G (f x, 1)
    rw [ite_eq_left (by norm_num), Set.Icc.coe_zero, mul_zero, sub_zero, projIcc_right]
    rfl
  have hP1 : ∀ x, F (P (x, 1)) = x := fun x => by
    have e : P (x, 1) = ((x, 1), 0) := by
      simp only [hP, Set.Icc.coe_one]
      norm_num [projIcc_of_le_left, projIcc_of_right_le]
    rw [e, hF0]
    change (if ((1 : I) : ℝ) ≤ 1 / 2 then
      G (f x, projIcc 0 1 zero_le_one (1 - 2 * ((1 : I) : ℝ)))
      else h (projIcc 0 1 zero_le_one (2 * ((1 : I) : ℝ) - 1), x)) = x
    rw [ite_eq_right (by norm_num), Set.Icc.coe_one, mul_one,
      show (2 : ℝ) - 1 = 1 by norm_num, projIcc_right]
    exact h.apply_one x
  have hFa : ∀ (a : A) (s u : I), (1 : ℝ) ≤ max |2 * (s : ℝ) - 1| (u : ℝ) →
      F ((i a, s), u) = i a := fun a s u hu => by
    rw [show F ((i a, s), u) = K ((a, s), u) from hFi (a, s) u]
    change h (projIcc 0 1 zero_le_one (max |2 * (s : ℝ) - 1| (u : ℝ)), i a) = i a
    rw [projIcc_of_right_le _ hu]
    exact h.apply_one (i a)
  have hPa : ∀ (a : A) (t : I), F (P (i a, t)) = i a := fun a t => by
    refine hFa a _ _ ?_
    have ht := t.2
    rcases le_or_gt (t : ℝ) (1 / 3) with h₁ | h₁
    · refine le_max_of_le_left ?_
      rw [projIcc_of_le_left _ (by linarith)]
      simp
    · rcases le_or_gt (t : ℝ) (2 / 3) with h₂ | h₂
      · refine le_max_of_le_right ?_
        rw [projIcc_of_right_le _ (le_min (by linarith) (by linarith))]
      · refine le_max_of_le_left ?_
        rw [projIcc_of_right_le _ (show (1 : ℝ) ≤ 3 * t - 1 by linarith)]
        norm_num
  exact ⟨g, hgj, hgg.symm, ⟨F ∘ P, F.continuous.comp hPc⟩, hP0, hP1, hPa⟩

theorem exists_homotopyEquivRel_of_hasHEP {A X Y : Type} [TopologicalSpace A]
    [TopologicalSpace X] [TopologicalSpace Y] (i : C(A, X)) (j : C(A, Y))
    (hi : HasHEP i) (hj : HasHEP j)
    (e : ContinuousMap.HomotopyEquiv X Y) (hf : ∀ a, e (i a) = j a) :
    ∃ g : C(Y, X), (∀ a, g (j a) = i a) ∧
      (∃ H : C(X × I, X), (∀ x, H (x, 0) = g (e x)) ∧ (∀ x, H (x, 1) = x) ∧
        ∀ a t, H (i a, t) = i a) ∧
      ∃ K : C(Y × I, Y), (∀ y, K (y, 0) = e (g y)) ∧ (∀ y, K (y, 1) = y) ∧
        ∀ a t, K (j a, t) = j a := by
  obtain ⟨g, hgj, hg, H, hH0, hH1, hHa⟩ := exists_homotopyInverse_under_of_hasHEP i j hi hj
    e.toFun hf e.invFun e.left_inv
  have hfg : (e.toFun.comp g).Homotopic (ContinuousMap.id Y) :=
    ((ContinuousMap.Homotopic.refl e.toFun).comp hg).trans e.right_inv
  obtain ⟨f', hf'i, -, L, hL0, hL1, hLa⟩ := exists_homotopyInverse_under_of_hasHEP j i hj hi
    g hgj e.toFun hfg
  refine ⟨g, hgj, ⟨H, hH0, hH1, hHa⟩, ?_⟩
  let F₁ : ContinuousMap.HomotopyRel (e.toFun.comp g) ((f'.comp g).comp (e.toFun.comp g))
      (range j) :=
    { toFun := fun p => L (e (g p.2), σ p.1)
      continuous_toFun := by fun_prop
      map_zero_left := fun y => by
        rw [unitInterval.symm_zero, hL1]
        rfl
      map_one_left := fun y => by
        rw [unitInterval.symm_one, hL0]
        rfl
      prop' := by
        rintro t _ ⟨a, rfl⟩
        change L (e (g (j a)), σ t) = e (g (j a))
        rw [hgj, hf, hLa] }
  let F₂ : ContinuousMap.HomotopyRel ((f'.comp g).comp (e.toFun.comp g)) (f'.comp g)
      (range j) :=
    { toFun := fun p => f' (H (g p.2, p.1))
      continuous_toFun := by fun_prop
      map_zero_left := fun y => by
        rw [hH0]
        rfl
      map_one_left := fun y => by
        rw [hH1]
        rfl
      prop' := by
        rintro t _ ⟨a, rfl⟩
        change f' (H (g (j a), t)) = f' (g (e (g (j a))))
        rw [hgj, hHa, hf, hgj] }
  let F₃ : ContinuousMap.HomotopyRel (f'.comp g) (ContinuousMap.id Y) (range j) :=
    { toFun := fun p => L (p.2, p.1)
      continuous_toFun := by fun_prop
      map_zero_left := hL0
      map_one_left := hL1
      prop' := by
        rintro t _ ⟨a, rfl⟩
        change L (j a, t) = f' (g (j a))
        rw [hLa, hgj, hf'i] }
  let F := (F₁.trans F₂).trans F₃
  refine ⟨⟨fun p => F (p.2, p.1), by fun_prop⟩, fun y => F.apply_zero y, fun y => F.apply_one y,
    fun a t => ?_⟩
  refine (F.prop' t (j a) ⟨a, rfl⟩).trans ?_
  change e (g (j a)) = j a
  rw [hgj, hf]


theorem homotopy_trans_congr {M N Z : Type} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace Z] {f₀ f₁ f₂ : C(M, Z)} {g₀ g₁ g₂ : C(N, Z)}
    {F : Homotopy f₀ f₁} {G : Homotopy f₁ f₂} {F' : Homotopy g₀ g₁} {G' : Homotopy g₁ g₂}
    {x : M} {y : N} (hF : ∀ t, F (t, x) = F' (t, y)) (hG : ∀ t, G (t, x) = G' (t, y)) (t : I) :
    F.trans G (t, x) = F'.trans G' (t, y) := by
  simp only [Homotopy.trans_apply]
  split_ifs
  exacts [hF _, hG _]

theorem IsGluing.exists_homotopyEquiv [CompactSpace A] [T2Space A] [CompactSpace B] [T2Space B]
    {i : C(A, X)} {j : C(X, P)} {k : C(B, P)} (e : ContinuousMap.HomotopyEquiv A B)
    (hP : IsGluing i e.toFun j k) (hi : HasHEP i) :
    ∃ E : ContinuousMap.HomotopyEquiv X P, E.toFun = j := by
  obtain ⟨g, H, K, Γ, Γ0, Γ1, Γs, Γt⟩ := exists_coherent_homotopyInverse e
  obtain ⟨G, G0, Gi⟩ := hi X (ContinuousMap.id X) ⟨fun z => i (H (σ z.2, z.1)), by fun_prop⟩
    fun a => by
      change i (H (σ 0, a)) = i a
      rw [unitInterval.symm_zero, H.apply_one]
      rfl
  set φX : C(X, X) := ⟨fun x => G (x, 1), by fun_prop⟩ with hφX
  have φi : φX.comp i = (i.comp g).comp e.toFun := ContinuousMap.ext fun a => by
    change G (i a, 1) = i (g (e a))
    rw [Gi]
    change i (H (σ 1, a)) = _
    rw [unitInterval.symm_one, H.apply_zero]
    rfl
  obtain ⟨φ, φj, φk⟩ := hP.desc X φX (i.comp g) φi
  let G' : Homotopy (ContinuousMap.id X) φX :=
    { toFun := fun z => G (z.2, z.1)
      continuous_toFun := by fun_prop
      map_zero_left := G0
      map_one_left := fun _ => rfl }
  set W : C(X × I, P) := ⟨fun z => j (G (z.1, σ z.2)), by fun_prop⟩ with hW
  have Wi : ∀ a t, W (i a, t) = k (e (H (t, a))) := fun a t => by
    change j (G (i a, σ t)) = _
    rw [Gi]
    change j (i (H (σ (σ t), a))) = _
    rw [unitInterval.symm_symm]
    exact DFunLike.congr_fun hP.comm _
  obtain ⟨Z, Z0, Zi⟩ := hi.prod P W (k.comp Γ) fun a => by
    change k (Γ (a, 0)) = W (i a.1, a.2)
    rw [Wi]
    exact congrArg k (Γ0 a.1 a.2)
  have Zi' : ∀ a t s, Z ((i a, t), s) = k (Γ ((a, t), s)) := fun a t s => Zi (a, t) s
  let m₀ : C(X, P) := ⟨fun x => Z ((x, 0), 1), by fun_prop⟩
  let m₁ : C(X, P) := ⟨fun x => Z ((x, 1), 1), by fun_prop⟩
  let F₀ : Homotopy (j.comp φX) m₀ :=
    { toFun := fun z => Z ((z.2, 0), z.1)
      continuous_toFun := by fun_prop
      map_zero_left := fun x => by
        rw [Z0]
        change j (G (x, σ 0)) = _
        rw [unitInterval.symm_zero]
        rfl
      map_one_left := fun _ => rfl }
  let F₁ : Homotopy m₀ m₁ :=
    { toFun := fun z => Z ((z.2, z.1), 1)
      continuous_toFun := by fun_prop
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }
  let F₂ : Homotopy j m₁ :=
    { toFun := fun z => Z ((z.2, 1), z.1)
      continuous_toFun := by fun_prop
      map_zero_left := fun x => by
        rw [Z0]
        change j (G (x, σ 1)) = _
        rw [unitInterval.symm_one, G0]
        rfl
      map_one_left := fun _ => rfl }
  have eφj : j.comp φX = (j.comp φ).comp j := by
    rw [ContinuousMap.comp_assoc, φj]
  have eφk : k.comp (e.toFun.comp g) = (j.comp φ).comp k := by
    rw [ContinuousMap.comp_assoc, φk, ← ContinuousMap.comp_assoc, ← hP.comm,
      ContinuousMap.comp_assoc]
  let FX : Homotopy ((j.comp φ).comp j) ((ContinuousMap.id P).comp j) :=
    (F₀.trans (F₁.trans F₂.symm)).cast eφj rfl
  let FB : Homotopy ((j.comp φ).comp k) ((ContinuousMap.id P).comp k) :=
    (((Homotopy.refl (k.comp (e.toFun.comp g))).trans
      (((Homotopy.refl k).comp K).trans (Homotopy.refl k)))).cast eφk rfl
  have agree : ∀ t a, FX (t, i a) = FB (t, e.toFun a) := by
    refine fun t a => homotopy_trans_congr (fun t => ?_)
      (fun t => homotopy_trans_congr (fun t => ?_) (fun t => ?_) t) t
    · exact (Zi' a 0 t).trans (congrArg k (Γs a t))
    · exact (Zi' a t 1).trans (congrArg k (Γ1 a t))
    · exact (Zi' a 1 (σ t)).trans (congrArg k (Γt a (σ t)))
  obtain ⟨Ψ, -, -⟩ := hP.exists_homotopy FX FB agree
  exact ⟨⟨j, φ, by
    rw [φj]
    exact ⟨G'.symm⟩, ⟨Ψ⟩⟩, rfl⟩

theorem exists_homotopyEquiv_of_isGluing {V Y Q D E S : Type} [TopologicalSpace V]
    [TopologicalSpace Y] [TopologicalSpace Q] [TopologicalSpace D] [TopologicalSpace E]
    [TopologicalSpace S] [CompactSpace A] [T2Space A] [CompactSpace B] [T2Space B]
    [CompactSpace Y] [T2Space Y] [CompactSpace E] [T2Space E]
    {i : C(A, V)} {p : C(A, Y)} {q : C(V, Q)} {m : C(Y, Q)}
    {i' : C(B, D)} {p' : C(B, E)} {q' : C(D, S)} {m' : C(E, S)}
    (hQ : IsGluing i p q m) (hS : IsGluing i' p' q' m') (hi : HasHEP i) (hi' : HasHEP i')
    (h : ContinuousMap.HomotopyEquiv A B) (R : ContinuousMap.HomotopyEquiv V D)
    (g : ContinuousMap.HomotopyEquiv Y E) (hR : ∀ a, R (i a) = i' (h a))
    (hg : ∀ a, g (p a) = p' (h a)) (F : C(Q, S)) (Fq : ∀ v, F (q v) = q' (R v))
    (Fm : ∀ y, F (m y) = m' (g y)) : ∃ e : ContinuousMap.HomotopyEquiv Q S, e.toFun = F := by
  have hgp : g.toFun.comp p = p'.comp h.toFun := ContinuousMap.ext hg
  obtain ⟨W, _, u, v, hW⟩ := exists_isGluing i (p'.comp h.toFun)
  obtain ⟨w, wq, wm⟩ := hQ.desc W u (v.comp g.toFun) (by
    rw [hW.comm, ContinuousMap.comp_assoc, hgp])
  obtain ⟨E₁, hE₁⟩ := IsGluing.exists_homotopyEquiv g
    (hQ.of_comp (hgp ▸ hW) w wq wm) (hQ.hasHEP hi)
  obtain ⟨V', _, u₀, v₀, hV⟩ := exists_isGluing i h.toFun
  obtain ⟨E₀, hE₀⟩ := IsGluing.exists_homotopyEquiv h hV hi
  obtain ⟨R', R'u, R'v⟩ := hV.desc D R.toFun i' (ContinuousMap.ext hR)
  set E' := E₀.symm.trans R with hE'
  have near : R'.Homotopic E'.toFun := by
    have c := (ContinuousMap.Homotopic.refl R').comp E₀.right_inv
    rw [hE₀] at c
    change R'.Homotopic (R.toFun.comp E₀.invFun)
    rw [← R'u]
    exact c.symm
  let ER : ContinuousMap.HomotopyEquiv V' D :=
    ⟨R', E'.invFun, ((ContinuousMap.Homotopic.refl _).comp near).trans E'.left_inv,
      (near.comp (ContinuousMap.Homotopic.refl _)).trans E'.right_inv⟩
  have R'v' : ∀ b, ER (v₀ b) = i' b := DFunLike.congr_fun R'v
  obtain ⟨k', k'i, ⟨H, H0, H1, Ha⟩, K, K0, K1, Ka⟩ :=
    exists_homotopyEquivRel_of_hasHEP v₀ i' (hV.hasHEP hi) hi' ER R'v'
  obtain ⟨w₀, w₀u, w₀v⟩ := hV.desc W u (v.comp p') (by rw [hW.comm, ContinuousMap.comp_assoc])
  have hW' : IsGluing v₀ p' w₀ v := hV.of_comp hW w₀ w₀u w₀v
  obtain ⟨z, zw, zv⟩ := hW'.desc S (q'.comp R') m' (by
    rw [ContinuousMap.comp_assoc, R'v, hS.comm])
  have k'i' : k'.comp i' = v₀ := ContinuousMap.ext k'i
  obtain ⟨z', z'q, z'm⟩ := hS.desc W (w₀.comp k') v (by
    rw [ContinuousMap.comp_assoc, k'i', hW'.comm])
  have zE : ∀ x, z (w₀ x) = q' (R' x) := DFunLike.congr_fun zw
  have zvE : ∀ y, z (v y) = m' y := DFunLike.congr_fun zv
  have z'qE : ∀ d, z' (q' d) = w₀ (k' d) := DFunLike.congr_fun z'q
  have z'mE : ∀ y, z' (m' y) = v y := DFunLike.congr_fun z'm
  obtain ⟨L, -, -⟩ := hW'.exists_homotopy (w := z'.comp z) (w' := ContinuousMap.id W)
    { toFun := fun t => w₀ (H (t.2, t.1))
      continuous_toFun := by fun_prop
      map_zero_left := fun x => by
        change w₀ (H (x, 0)) = z' (z (w₀ x))
        rw [H0]
        change w₀ (k' (R' x)) = _
        rw [zE, z'qE]
      map_one_left := fun x => by
        change w₀ (H (x, 1)) = w₀ x
        rw [H1] }
    ((Homotopy.refl v).cast (ContinuousMap.ext fun y => by
      change v y = z' (z (v y))
      rw [zvE, z'mE]) rfl)
    fun t b => by
      change w₀ (H (v₀ b, t)) = v (p' b)
      rw [Ha]
      exact DFunLike.congr_fun hW'.comm b
  obtain ⟨M, -, -⟩ := hS.exists_homotopy (w := z.comp z') (w' := ContinuousMap.id S)
    { toFun := fun t => q' (K (t.2, t.1))
      continuous_toFun := by fun_prop
      map_zero_left := fun d => by
        change q' (K (d, 0)) = z (z' (q' d))
        rw [K0]
        rw [z'qE, zE]
      map_one_left := fun d => by
        change q' (K (d, 1)) = q' d
        rw [K1] }
    ((Homotopy.refl m').cast (ContinuousMap.ext fun y => by
      change m' y = z (z' (m' y))
      rw [z'mE, zvE]) rfl)
    fun t b => by
      change q' (K (i' b, t)) = m' (p' b)
      rw [Ka]
      exact DFunLike.congr_fun hS.comm b
  let E₂ : ContinuousMap.HomotopyEquiv W S := ⟨z, z', ⟨L⟩, ⟨M⟩⟩
  refine ⟨E₁.trans E₂, ContinuousMap.ext fun x => ?_⟩
  change z (E₁.toFun x) = F x
  rw [hE₁]
  have all : (fun x => z (w x)) = F := by
    refine hQ.hom_ext (fun v' => ?_) fun y => ?_
    · rw [show w (q v') = u v' from DFunLike.congr_fun wq v', Fq,
        show u v' = w₀ (u₀ v') from (DFunLike.congr_fun w₀u v').symm, zE]
      exact congrArg q' (DFunLike.congr_fun R'u v')
    · rw [show w (m y) = v (g y) from DFunLike.congr_fun wm y, Fm]
      exact zvE (g y)
  exact congrFun all x

end Novikov.WallSurgery.Tori
