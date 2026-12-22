module

public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

noncomputable section

namespace Novikov.Serre

universe u v

variable {R : Type u} [CommRing R]

theorem fg_of_fg_ker_range {M N P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [AddCommGroup P] [Module R P] [IsNoetherianRing R] (g : M →ₗ[R] N)
    (f : M →ₗ[R] P) {A B : Submodule R N} {E : Submodule R P} (hE : E.FG)
    (hf : LinearMap.range f ≤ E) (hB : B.FG) (hBA : B ≤ LinearMap.range g)
    (hA : A = LinearMap.range g) (h : ∀ x, f x = 0 → g x ∈ B) : A.FG := by
  subst hA
  have rf : (LinearMap.range f).FG := by
    have : Module.Finite R E := Module.Finite.iff_fg.mpr hE
    have : IsNoetherian R E := isNoetherian_of_isNoetherianRing_of_finite R E
    have e : LinearMap.range f = (LinearMap.range (f.codRestrict E fun x => hf ⟨x, rfl⟩)).map
        E.subtype := by
      rw [← LinearMap.range_comp, LinearMap.subtype_comp_codRestrict]
    rw [e]
    exact (IsNoetherian.noetherian _).map _
  have : Module.Finite R (LinearMap.range f) := Module.Finite.iff_fg.mpr rf
  have q : (LinearMap.range (B.mkQ ∘ₗ g)).FG := by
    have le : LinearMap.ker f ≤ LinearMap.ker (B.mkQ ∘ₗ g) := fun x hx => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact h x hx
    let φ := (LinearMap.ker f).liftQ (B.mkQ ∘ₗ g) le ∘ₗ f.quotKerEquivRange.symm.toLinearMap
    have e : LinearMap.range (B.mkQ ∘ₗ g) = LinearMap.range φ := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨x, rfl⟩
        refine ⟨⟨f x, x, rfl⟩, ?_⟩
        have : f.quotKerEquivRange.symm ⟨f x, x, rfl⟩ = Submodule.Quotient.mk x :=
          f.quotKerEquivRange.symm_apply_eq.mpr rfl
        change (LinearMap.ker f).liftQ (B.mkQ ∘ₗ g) le (f.quotKerEquivRange.symm _) = _
        rw [this]
        rfl
      · rintro _ ⟨y, rfl⟩
        obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (f.quotKerEquivRange.symm y)
        refine ⟨x, ?_⟩
        change _ = (LinearMap.ker f).liftQ (B.mkQ ∘ₗ g) le (f.quotKerEquivRange.symm y)
        rw [← hx]
        rfl
    rw [e, LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map _
  refine Submodule.fg_of_fg_map_of_fg_inf_ker B.mkQ (s := LinearMap.range g) ?_ ?_
  · rwa [← LinearMap.range_comp]
  · rw [Submodule.ker_mkQ, inf_eq_right.mpr hBA]
    exact hB

structure Filtered (R : Type u) [CommRing R] where
  C : ℕ → Type v
  [addCommGroup : ∀ n, AddCommGroup (C n)]
  [module : ∀ n, Module R (C n)]
  d : ∀ n, C (n + 1) →ₗ[R] C n
  d_d : ∀ n x, d n (d (n + 1) x) = 0
  G : ℕ → ∀ n, Submodule R (C n)
  zero : ∀ n, G 0 n = ⊥
  mono : ∀ n, Monotone fun k => G k n
  top : ∀ n, G (n + 1) n = ⊤
  d_mem : ∀ k n x, x ∈ G k (n + 1) → d n x ∈ G k n

namespace Filtered

attribute [instance] Filtered.addCommGroup Filtered.module

variable (K : Filtered.{u, v} R)

def dd : ∀ n, K.C n →ₗ[R] K.C (n - 1)
  | 0 => 0
  | n + 1 => K.d n

def cyclesAt (r k n : ℕ) : Submodule R (K.C n) :=
  K.G (k + 1) n ⊓ (K.G (k + 1 - r) (n - 1)).comap (K.dd n)

def denominator (k n : ℕ) : Submodule R (K.C n) :=
  K.G k n ⊔ (K.cyclesAt 1 (k + 1) (n + 1)).map (K.d n)

def PageFG (k n : ℕ) : Prop := ((K.cyclesAt 2 k n).map (K.denominator k n).mkQ).FG

def cycles (n : ℕ) : Submodule R (K.C n) := LinearMap.ker (K.dd n)

def boundaries (n : ℕ) : Submodule R (K.C n) := LinearMap.range (K.d n)

def HomologyFG (n : ℕ) : Prop := ((K.cycles n).map (K.boundaries n).mkQ).FG

theorem cycles_le_cyclesAt (r k n : ℕ) : K.G (k + 1) n ⊓ K.cycles n ≤ K.cyclesAt r k n := by
  rintro x ⟨hx, hd⟩
  refine ⟨hx, ?_⟩
  change K.dd n x ∈ K.G (k + 1 - r) (n - 1)
  rw [LinearMap.mem_ker.mp hd]
  exact Submodule.zero_mem _

theorem pageFG_bottom [IsNoetherianRing R] (p : ℕ) (hH : K.HomologyFG (p + 1))
    (h : ∀ k < p, K.PageFG k p) : K.PageFG (p + 1) (p + 1) := by
  let D := K.denominator (p + 1) (p + 1)
  have bd : K.boundaries (p + 1) ≤ D := by
    rintro _ ⟨y, rfl⟩
    refine Submodule.mem_sup_right ⟨y, ⟨?_, ?_⟩, rfl⟩
    · rw [K.top]
      exact Submodule.mem_top
    · change K.d (p + 1) y ∈ K.G (p + 1 + 1 + 1 - 1) (p + 1)
      rw [show p + 1 + 1 + 1 - 1 = p + 1 + 1 by omega, K.top]
      exact Submodule.mem_top
  have key : ∀ j ≤ p, ((K.cyclesAt (p + 2 - j) (p + 1) (p + 1)).map D.mkQ).FG := by
    intro j
    induction j with
    | zero =>
      intro _
      have e : (K.cyclesAt (p + 2 - 0) (p + 1) (p + 1)).map D.mkQ =
          ((K.cycles (p + 1)).map (K.boundaries (p + 1)).mkQ).map
            ((K.boundaries (p + 1)).liftQ D.mkQ (by rwa [Submodule.ker_mkQ])) := by
        have c : K.cyclesAt (p + 2 - 0) (p + 1) (p + 1) = K.cycles (p + 1) := by
          rw [cyclesAt, show p + 1 + 1 - (p + 2 - 0) = 0 by omega, K.zero, K.top, top_inf_eq]
          rfl
        rw [c, ← Submodule.map_comp, Submodule.liftQ_mkQ]
      rw [e]
      exact hH.map _
    | succ j ih =>
      intro hj
      let r := p + 2 - (j + 1)
      let S := K.cyclesAt r (p + 1) (p + 1)
      have hr : r = p - j + 1 := by omega
      have r1 : p + 2 - j = r + 1 := by omega
      have ih' := ih (by omega)
      rw [r1] at ih'
      have le : K.cyclesAt (r + 1) (p + 1) (p + 1) ≤ S := fun x hx =>
        ⟨hx.1, K.mono _ (by omega) hx.2⟩
      let f : S →ₗ[R] K.C p ⧸ K.denominator j p :=
        (K.denominator j p).mkQ ∘ₗ K.d p ∘ₗ S.subtype
      refine fg_of_fg_ker_range (D.mkQ ∘ₗ S.subtype) f (h j (by omega)) ?_ ih' ?_ ?_ ?_
      · rintro _ ⟨x, rfl⟩
        refine ⟨K.d p x.1, ⟨?_, ?_⟩, rfl⟩
        · have m : K.d p x.1 ∈ K.G (p + 1 + 1 - r) p := x.2.2
          rwa [show p + 1 + 1 - r = j + 1 by omega] at m
        · change K.dd p (K.d p x.1) ∈ K.G (j + 1 - 2) (p - 1)
          have z : K.dd p (K.d p x.1) = 0 := by
            cases p with
            | zero => rfl
            | succ p => exact K.d_d p x.1
          rw [z]
          exact Submodule.zero_mem _
      · rw [LinearMap.range_comp, Submodule.range_subtype]
        exact Submodule.map_mono le
      · rw [LinearMap.range_comp, Submodule.range_subtype]
      · intro x hx
        change (K.denominator j p).mkQ (K.d p x.1) = 0 at hx
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
        obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.mp hx
        obtain ⟨y, hy, rfl⟩ := hb
        have yG : y ∈ K.G (p + 1) (p + 1) := K.mono _ (by omega : j + 1 + 1 ≤ p + 1) hy.1
        refine ⟨x.1 - y, ⟨?_, ?_⟩, ?_⟩
        · exact Submodule.sub_mem _ x.2.1 (K.mono _ (by omega : p + 1 ≤ p + 1 + 1) yG)
        · change K.d p (x.1 - y) ∈ K.G (p + 1 + 1 - (r + 1)) p
          have e' : K.d p (x.1 - y) = a := by
            rw [map_sub, ← e, add_sub_cancel_right]
          rw [e', show p + 1 + 1 - (r + 1) = j by omega]
          exact ha
        · change D.mkQ (x.1 - y) = D.mkQ x.1
          rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
            sub_sub_cancel_left]
          exact D.neg_mem (Submodule.mem_sup_left yG)
  have h' := key p le_rfl
  rwa [show p + 2 - p = 2 by omega] at h'

theorem pageFG_column [IsNoetherianRing R] (q : ℕ) (hH : K.HomologyFG q)
    (h : ∀ r, 2 ≤ r → r ≤ q + 1 → K.PageFG r (q + 1)) : K.PageFG 0 q := by
  let D := K.denominator 0 q
  let Z := fun r => K.cyclesAt r r (q + 1)
  have key : ∀ r, 1 ≤ r → r ≤ q + 1 → (((Z r).map (K.d q)).map D.mkQ).FG := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base =>
      intro _
      have z : ((Z 1).map (K.d q)).map D.mkQ = ⊥ := by
        refine eq_bot_iff.mpr ?_
        rintro _ ⟨c, hc, rfl⟩
        rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.mem_sup_right hc
      rw [z]
      exact Submodule.fg_bot
    | succ r hr ih =>
      intro hq
      have ih' := ih (by omega)
      let S := Z (r + 1)
      let f : S →ₗ[R] K.C (q + 1) ⧸ K.denominator (r + 1) (q + 1) :=
        (K.denominator (r + 1) (q + 1)).mkQ ∘ₗ S.subtype
      refine fg_of_fg_ker_range (D.mkQ ∘ₗ K.d q ∘ₗ S.subtype) f
        (h (r + 1) (by omega) hq) ?_ ih' ?_ ?_ ?_
      · rintro _ ⟨x, rfl⟩
        refine ⟨x.1, ⟨x.2.1, ?_⟩, rfl⟩
        have m : K.dd (q + 1) x.1 ∈ K.G (r + 1 + 1 - (r + 1)) q := x.2.2
        exact K.mono _ (by omega) m
      · rw [LinearMap.range_comp, LinearMap.range_comp, Submodule.range_subtype]
        refine Submodule.map_mono ?_
        rintro _ ⟨y, hy, rfl⟩
        refine ⟨y, ⟨K.mono _ (by omega : r + 1 ≤ r + 1 + 1) hy.1, ?_⟩, rfl⟩
        have m : K.dd (q + 1) y ∈ K.G (r + 1 - r) q := hy.2
        change K.dd (q + 1) y ∈ K.G (r + 1 + 1 - (r + 1)) q
        rw [show r + 1 - r = 1 by omega] at m
        rwa [show r + 1 + 1 - (r + 1) = 1 by omega]
      · rw [LinearMap.range_comp, LinearMap.range_comp, Submodule.range_subtype]
      · intro x hx
        change (K.denominator (r + 1) (q + 1)).mkQ x.1 = 0 at hx
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
        obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.mp hx
        obtain ⟨z, -, rfl⟩ := hb
        have da : K.d q a = K.d q x.1 := by
          rw [← e, map_add, K.d_d, add_zero]
        have m : K.dd (q + 1) x.1 ∈ K.G 1 q := by
          have m : K.dd (q + 1) x.1 ∈ K.G (r + 1 + 1 - (r + 1)) q := x.2.2
          rwa [show r + 1 + 1 - (r + 1) = 1 by omega] at m
        refine ⟨K.d q a, ⟨a, ⟨ha, ?_⟩, rfl⟩, congrArg D.mkQ da⟩
        change K.d q a ∈ K.G (r + 1 - r) q
        rw [da, show r + 1 - r = 1 by omega]
        exact m
  have total : ((K.boundaries q ⊓ K.G 1 q).map D.mkQ).FG := by
    have e : K.boundaries q ⊓ K.G 1 q = (Z (q + 1)).map (K.d q) := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨⟨y, rfl⟩, hy⟩
        refine ⟨y, ⟨?_, ?_⟩, rfl⟩
        · rw [show q + 1 + 1 = (q + 1) + 1 from rfl, K.top]
          exact Submodule.mem_top
        · change K.d q y ∈ K.G (q + 1 + 1 - (q + 1)) q
          rwa [show q + 1 + 1 - (q + 1) = 1 by omega]
      · rintro _ ⟨y, hy, rfl⟩
        refine ⟨⟨y, rfl⟩, ?_⟩
        have m : K.dd (q + 1) y ∈ K.G (q + 1 + 1 - (q + 1)) q := hy.2
        rwa [show q + 1 + 1 - (q + 1) = 1 by omega] at m
    rw [e]
    exact key (q + 1) (by omega) le_rfl
  let S := K.G 1 q ⊓ K.cycles q
  have le : K.boundaries q ≤ (⊤ : Submodule R _) := le_top
  have img : (K.cyclesAt 2 0 q).map D.mkQ = S.map D.mkQ := by
    refine le_antisymm (Submodule.map_mono fun c hc => ⟨hc.1, ?_⟩)
      (Submodule.map_mono (K.cycles_le_cyclesAt 2 0 q))
    have m : K.dd q c ∈ K.G (0 + 1 - 2) (q - 1) := hc.2
    rw [show 0 + 1 - 2 = 0 from rfl, K.zero, Submodule.mem_bot] at m
    exact m
  change ((K.cyclesAt 2 0 q).map D.mkQ).FG
  rw [img]
  refine fg_of_fg_ker_range (D.mkQ ∘ₗ S.subtype) ((K.boundaries q).mkQ ∘ₗ S.subtype)
    (E := (K.cycles q).map (K.boundaries q).mkQ) (B := (K.boundaries q ⊓ K.G 1 q).map D.mkQ)
    hH ?_ total ?_ (by rw [LinearMap.range_comp, Submodule.range_subtype]) fun x hx => ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨x.1, x.2.2, rfl⟩
  · rw [LinearMap.range_comp, Submodule.range_subtype]
    refine Submodule.map_mono fun c hc => ⟨hc.2, ?_⟩
    obtain ⟨y, rfl⟩ := hc.1
    change K.dd q (K.d q y) = 0
    cases q with
    | zero => rfl
    | succ q => exact K.d_d q y
  · change (K.boundaries q).mkQ x.1 = 0 at hx
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    exact ⟨x.1, ⟨hx, x.2.1⟩, rfl⟩

end Filtered

end Novikov.Serre
