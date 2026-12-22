module

public import Novikov.Fibering.Finiteness.Homology

@[expose] public section

noncomputable section

open Function LinearMap

namespace Novikov.Fibering.Finiteness

universe u

namespace Cx

variable {Λ : Type u} [Ring Λ] {C D : Cx Λ}

instance [∀ n, Module.Projective Λ (C.X n)] : ∀ n, Module.Projective Λ (shiftX C n)
  | 0 => inferInstanceAs (Module.Projective Λ PUnit.{u + 1})
  | n + 1 => inferInstanceAs (Module.Projective Λ (C.X n))

instance (h : Hom C D) [∀ n, Module.Projective Λ (C.X n)] [∀ n, Module.Projective Λ (D.X n)]
    (n : ℕ) : Module.Projective Λ ((cone h).X n) :=
  inferInstanceAs (Module.Projective Λ (shiftX C n × D.X n))

def Hom.id (C : Cx Λ) : Hom C C := ⟨fun _ => LinearMap.id, fun _ _ => rfl⟩

theorem isQuasiIso_of_bijective (a : Hom C D) (ha : ∀ n, Bijective (a.f n)) : IsQuasiIso a := by
  refine ⟨fun n y hy => ?_, fun n x _ ⟨w, hw⟩ => ?_⟩
  · obtain ⟨x, rfl⟩ := (ha n).2 y
    refine ⟨x, ?_, 0, by rw [map_zero, sub_self]⟩
    cases n with
    | zero => trivial
    | succ n =>
      refine (ha n).1 ?_
      rw [a.comm, map_zero]
      exact hy
  · obtain ⟨v, rfl⟩ := (ha (n + 1)).2 w
    exact ⟨v, (ha n).1 (by rw [a.comm, hw])⟩

theorem IsDominated.of_retract [∀ n, Module.Projective Λ (C.X n)] (hD : IsDominated D) (i : Hom C D)
    (r : Hom D C) (P : ∀ n, C.X n →ₗ[Λ] C.X (n + 1))
    (P₀ : ∀ x, x = r.f 0 (i.f 0 x) + C.d 0 (P 0 x))
    (P₁ : ∀ n x, x = r.f (n + 1) (i.f (n + 1) x) + C.d (n + 1) (P (n + 1) x) + P n (C.d n x)) :
    IsDominated C := by
  obtain ⟨F, hF, hF', hN, h, p, H, H₀, H₁⟩ := hD.exists_domination
  refine ⟨F, hF, hF', hN, h.comp i, r.comp p, fun n => P n + r.f (n + 1) ∘ₗ H n ∘ₗ i.f n,
    fun x => ?_, fun n x => ?_⟩
  · change x = r.f 0 (p.f 0 (h.f 0 (i.f 0 x))) + C.d 0 (P 0 x + r.f 1 (H 0 (i.f 0 x)))
    conv_lhs => rw [P₀ x, H₀ (i.f 0 x)]
    rw [map_add (r.f 0), r.comm, map_add (C.d 0)]
    abel
  · change x = r.f (n + 1) (p.f (n + 1) (h.f (n + 1) (i.f (n + 1) x))) +
      C.d (n + 1) (P (n + 1) x + r.f (n + 2) (H (n + 1) (i.f (n + 1) x))) +
        (P n (C.d n x) + r.f (n + 1) (H n (i.f n (C.d n x))))
    conv_lhs => rw [P₁ n x, H₁ n (i.f (n + 1) x), ← i.comm]
    rw [map_add (r.f (n + 1)), map_add (r.f (n + 1)), r.comm, map_add (C.d (n + 1))]
    abel

theorem IsDominated.of_quasiIso_left [∀ n, Module.Projective Λ (C.X n)]
    [∀ n, Module.Projective Λ (D.X n)] (a : Hom C D) (ha : IsQuasiIso a) (hC : IsDominated C) :
    IsDominated D := by
  obtain ⟨h, H, H₀, H₁⟩ := exists_lift ha (Hom.id D)
  exact hC.of_retract h a H H₀ H₁

theorem IsDominated.of_quasiIso_right [∀ n, Module.Projective Λ (C.X n)]
    [∀ n, Module.Projective Λ (D.X n)] (a : Hom C D) (ha : IsQuasiIso a) (hD : IsDominated D) :
    IsDominated C := by
  obtain ⟨h, H, H₀, H₁⟩ := exists_lift ha (Hom.id D)
  have hh : IsQuasiIso h := by
    have hsurj (n : ℕ) (x : D.X n) (hx : x ∈ D.cyc n) :
        x - a.f n (h.f n x) ∈ range (D.d n) := by
      cases n with
      | zero => exact ⟨H 0 x, (sub_eq_iff_eq_add'.2 (H₀ x)).symm⟩
      | succ n =>
        have e := H₁ n x
        change x = _ at e
        rw [show D.d n x = 0 from hx, map_zero, add_zero] at e
        exact ⟨H (n + 1) x, (sub_eq_iff_eq_add'.2 e).symm⟩
    refine ⟨fun n y hy => ?_, fun n x hx ⟨w, hw⟩ => ?_⟩
    · refine ⟨a.f n y, a.map_cyc hy, ?_⟩
      have h1 : a.f n (y - h.f n (a.f n y)) ∈ range (D.d n) := by
        rw [map_sub]
        exact hsurj n (a.f n y) (a.map_cyc hy)
      exact ha.inj n _ (Submodule.sub_mem _ hy (h.map_cyc (a.map_cyc hy))) h1
    · obtain ⟨u, hu⟩ := hsurj n x hx
      refine ⟨u + a.f (n + 1) w, ?_⟩
      rw [map_add, hu, ← a.comm, hw, sub_add_cancel]
  exact IsDominated.of_quasiIso_left h hh hD

theorem isDominated_cone (i : Hom C D) (hC : IsDominated C) (hD : IsDominated D) :
    IsDominated (cone i) := by
  obtain ⟨F, hF, hF', ⟨M, hM⟩, h, r, H, H₀, H₁⟩ := hC.exists_domination
  obtain ⟨G, hG, hG', ⟨N, hN⟩, h', r', H', H₀', H₁'⟩ := hD.exists_domination
  let f : Hom F G := h'.comp (i.comp r)
  let uf : ∀ n, shiftX C n × D.X n →ₗ[Λ] shiftX F n × G.X n := fun
    | 0 => (LinearMap.id : PUnit.{u + 1} →ₗ[Λ] PUnit.{u + 1}).prodMap (h'.f 0)
    | n + 1 => (h.f n ∘ₗ fst Λ (C.X n) (D.X (n + 1))).prod
        ((h'.f (n + 1) ∘ₗ i.f (n + 1) ∘ₗ H n).coprod (h'.f (n + 1)))
  let vf : ∀ n, shiftX F n × G.X n →ₗ[Λ] shiftX C n × D.X n := fun
    | 0 => (LinearMap.id : PUnit.{u + 1} →ₗ[Λ] PUnit.{u + 1}).prodMap (r'.f 0)
    | n + 1 => (r.f n ∘ₗ fst Λ (F.X n) (G.X (n + 1))).prod
        ((-(H' n ∘ₗ i.f n ∘ₗ r.f n)).coprod (r'.f (n + 1)))
  let S : ∀ n, shiftX C n × D.X n →ₗ[Λ] shiftX C (n + 1) × D.X (n + 1) := fun
    | 0 => ((0 : PUnit.{u + 1} →ₗ[Λ] C.X 0)).prodMap (H' 0)
    | n + 1 => ((-H n) ∘ₗ fst Λ (C.X n) (D.X (n + 1))).prod
        ((H' (n + 1) ∘ₗ i.f (n + 1) ∘ₗ H n).coprod (H' (n + 1)))
  have ucomm : ∀ n (z : shiftX C (n + 1) × D.X (n + 1)),
      uf n (coneD i n z) = coneD f n (uf (n + 1) z) := by
    intro n z
    cases n with
    | zero =>
      obtain ⟨x, y⟩ := z
      change C.X 0 at x
      change D.X 1 at y
      refine Prod.ext (Subsingleton.elim (α := PUnit.{u + 1}) _ _) ?_
      change h'.f 0 (i.f 0 x + D.d 0 y) =
        h'.f 0 (i.f 0 (r.f 0 (h.f 0 x))) + G.d 0 (h'.f 1 (i.f 1 (H 0 x)) + h'.f 1 y)
      conv_lhs => rw [H₀ x]
      rw [map_add (i.f 0), i.comm 0 (H 0 x), map_add (h'.f 0), map_add (h'.f 0), h'.comm, h'.comm,
        map_add (G.d 0), add_assoc]
    | succ n =>
      obtain ⟨x, y⟩ := z
      change C.X (n + 1) at x
      change D.X (n + 2) at y
      refine Prod.ext ?_ ?_
      · change h.f n (-C.d n x) = -F.d n (h.f (n + 1) x)
        rw [map_neg, h.comm]
      · change h'.f (n + 1) (i.f (n + 1) (H n (-C.d n x))) +
            h'.f (n + 1) (i.f (n + 1) x + D.d (n + 1) y) =
          h'.f (n + 1) (i.f (n + 1) (r.f (n + 1) (h.f (n + 1) x))) +
            G.d (n + 1) (h'.f (n + 2) (i.f (n + 2) (H (n + 1) x)) + h'.f (n + 2) y)
        have e : x - H n (C.d n x) = r.f (n + 1) (h.f (n + 1) x) + C.d (n + 1) (H (n + 1) x) :=
          sub_eq_iff_eq_add.2 (H₁ n x)
        have key : h'.f (n + 1) (i.f (n + 1) x) - h'.f (n + 1) (i.f (n + 1) (H n (C.d n x))) =
            h'.f (n + 1) (i.f (n + 1) (r.f (n + 1) (h.f (n + 1) x))) +
              G.d (n + 1) (h'.f (n + 2) (i.f (n + 2) (H (n + 1) x))) := by
          rw [← map_sub, ← map_sub, e, map_add, map_add, i.comm (n + 1), h'.comm]
        rw [map_neg (H n), map_neg (i.f (n + 1)), map_neg (h'.f (n + 1)),
          map_add (h'.f (n + 1)), h'.comm (n + 1) y, map_add (G.d (n + 1)), ← add_assoc,
          ← add_assoc, neg_add_eq_sub, key]
  have vcomm : ∀ n (z : shiftX F (n + 1) × G.X (n + 1)),
      vf n (coneD f n z) = coneD i n (vf (n + 1) z) := by
    intro n z
    cases n with
    | zero =>
      obtain ⟨x, y⟩ := z
      change F.X 0 at x
      change G.X 1 at y
      refine Prod.ext (Subsingleton.elim (α := PUnit.{u + 1}) _ _) ?_
      change r'.f 0 (h'.f 0 (i.f 0 (r.f 0 x)) + G.d 0 y) =
        i.f 0 (r.f 0 x) + D.d 0 (-H' 0 (i.f 0 (r.f 0 x)) + r'.f 1 y)
      have e : r'.f 0 (h'.f 0 (i.f 0 (r.f 0 x))) =
          i.f 0 (r.f 0 x) - D.d 0 (H' 0 (i.f 0 (r.f 0 x))) :=
        eq_sub_of_add_eq (H₀' _).symm
      rw [map_add (r'.f 0), e, r'.comm, map_add (D.d 0), map_neg (D.d 0), ← add_assoc,
        ← sub_eq_add_neg]
    | succ n =>
      obtain ⟨x, y⟩ := z
      change F.X (n + 1) at x
      change G.X (n + 2) at y
      refine Prod.ext ?_ ?_
      · change r.f n (-F.d n x) = -C.d n (r.f (n + 1) x)
        rw [map_neg, r.comm]
      · change -H' n (i.f n (r.f n (-F.d n x))) +
            r'.f (n + 1) (h'.f (n + 1) (i.f (n + 1) (r.f (n + 1) x)) + G.d (n + 1) y) =
          i.f (n + 1) (r.f (n + 1) x) +
            D.d (n + 1) (-H' (n + 1) (i.f (n + 1) (r.f (n + 1) x)) + r'.f (n + 2) y)
        set w := i.f (n + 1) (r.f (n + 1) x) with hw
        have hdw : D.d n w = i.f n (r.f n (F.d n x)) := by rw [hw, ← i.comm, ← r.comm]
        have e : r'.f (n + 1) (h'.f (n + 1) w) =
            w - D.d (n + 1) (H' (n + 1) w) - H' n (D.d n w) := by
          conv_rhs => arg 1; arg 1; rw [H₁' n w]
          abel
        rw [map_neg (r.f n), map_neg (i.f n), map_neg (H' n), neg_neg, map_add (r'.f (n + 1)), e,
          hdw, r'.comm, map_add (D.d (n + 1)), map_neg (D.d (n + 1))]
        abel
  have free : ∀ n, Module.Free Λ (shiftX F n) := fun
    | 0 => inferInstanceAs (Module.Free Λ PUnit.{u + 1})
    | n + 1 => hF n
  have fin : ∀ n, Module.Finite Λ (shiftX F n) := fun
    | 0 => inferInstanceAs (Module.Finite Λ PUnit.{u + 1})
    | n + 1 => hF' n
  refine ⟨cone f, fun n => inferInstanceAs (Module.Free Λ (shiftX F n × G.X n)),
    fun n => inferInstanceAs (Module.Finite Λ (shiftX F n × G.X n)),
    ⟨max (M + 1) N, fun n hn => ?_⟩, ⟨uf, ucomm⟩, ⟨vf, vcomm⟩, S, fun z => ?_, fun n z => ?_⟩
  · have h₁ : Subsingleton (shiftX F n) := by
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact hM n (by omega)
    have h₂ := hN n (by omega)
    exact inferInstanceAs (Subsingleton (shiftX F n × G.X n))
  · change shiftX C 0 × D.X 0 at z
    obtain ⟨x, y⟩ := z
    change D.X 0 at y
    refine Prod.ext (Subsingleton.elim (α := PUnit.{u + 1}) _ _) ?_
    change y = r'.f 0 (h'.f 0 y) + (i.f 0 (0 : C.X 0) + D.d 0 (H' 0 y))
    rw [map_zero, zero_add]
    exact H₀' y
  · change C.X n × D.X (n + 1) at z
    obtain ⟨x, y⟩ := z
    have hy := H₁' n y
    cases n with
    | zero =>
      refine Prod.ext ?_ ?_
      · change x = r.f 0 (h.f 0 x) + -C.d 0 (-H 0 x) + 0
        rw [map_neg, neg_neg, add_zero]
        exact H₀ x
      · change y = (-H' 0 (i.f 0 (r.f 0 (h.f 0 x))) +
              r'.f 1 (h'.f 1 (i.f 1 (H 0 x)) + h'.f 1 y)) +
            (i.f 1 (-H 0 x) + D.d 1 (H' 1 (i.f 1 (H 0 x)) + H' 1 y)) +
              H' 0 (i.f 0 x + D.d 0 y)
        set w := i.f 1 (H 0 x) with hw
        have e : r'.f 1 (h'.f 1 w) = w - D.d 1 (H' 1 w) - H' 0 (D.d 0 w) := by
          conv_rhs => arg 1; arg 1; rw [H₁' 0 w]
          abel
        have hdw : D.d 0 w = i.f 0 x - i.f 0 (r.f 0 (h.f 0 x)) := by
          rw [hw, ← i.comm, ← map_sub]
          exact congrArg (i.f 0) (eq_sub_of_add_eq' (H₀ x).symm)
        conv_lhs => rw [hy]
        rw [map_add (r'.f 1), e, hdw, map_neg (i.f 1), ← hw, map_add (D.d 1), map_add (H' 0),
          map_sub (H' 0)]
        abel
    | succ n =>
      refine Prod.ext ?_ ?_
      · change x = r.f (n + 1) (h.f (n + 1) x) + -C.d (n + 1) (-H (n + 1) x) +
          -H n (-C.d n x)
        rw [map_neg, neg_neg, map_neg, neg_neg]
        exact H₁ n x
      · change y = (-H' (n + 1) (i.f (n + 1) (r.f (n + 1) (h.f (n + 1) x))) +
              r'.f (n + 2) (h'.f (n + 2) (i.f (n + 2) (H (n + 1) x)) + h'.f (n + 2) y)) +
            (i.f (n + 2) (-H (n + 1) x) +
              D.d (n + 2) (H' (n + 2) (i.f (n + 2) (H (n + 1) x)) + H' (n + 2) y)) +
              (H' (n + 1) (i.f (n + 1) (H n (-C.d n x))) +
                H' (n + 1) (i.f (n + 1) x + D.d (n + 1) y))
        set w := i.f (n + 2) (H (n + 1) x) with hw
        have e : r'.f (n + 2) (h'.f (n + 2) w) =
            w - D.d (n + 2) (H' (n + 2) w) - H' (n + 1) (D.d (n + 1) w) := by
          conv_rhs => arg 1; arg 1; rw [H₁' (n + 1) w]
          abel
        have hdw : D.d (n + 1) w = i.f (n + 1) x -
            i.f (n + 1) (r.f (n + 1) (h.f (n + 1) x)) - i.f (n + 1) (H n (C.d n x)) := by
          rw [hw, ← i.comm, ← map_sub, ← map_sub]
          refine congrArg (i.f (n + 1)) ?_
          conv_rhs => arg 1; arg 1; rw [H₁ n x]
          abel
        conv_lhs => rw [hy]
        rw [map_add (r'.f (n + 2)), e, hdw, map_neg (i.f (n + 2)), ← hw, map_add (D.d (n + 2)),
          map_neg (H n), map_neg (i.f (n + 1)), map_neg (H' (n + 1)), map_add (H' (n + 1)),
          map_sub (H' (n + 1)), map_sub (H' (n + 1))]
        abel

end Cx

end Novikov.Fibering.Finiteness
