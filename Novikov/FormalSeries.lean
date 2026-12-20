module

public import NovikovDefinitions.FormalSolution

public import NovikovDefinitions.FormalSeries
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.Congruence.Hom
public import Mathlib.Tactic.NoncommRing

@[expose] public section

noncomputable section

namespace Novikov.Formal

instance : Fintype Letter where
  elems := {.h,.y,.o}
  complete := by intro l; cases l <;> simp

namespace Word

@[simp] theorem par_gen_h : par (gen .h) = -gen .h := by
  simp [par, gen, parGen]

@[simp] theorem par_gen_y : par (gen .y) = gen .y := by
  simp [par, gen, parGen]

@[simp] theorem par_gen_o : par (gen .o) = gen .o := by
  simp [par, gen, parGen]

theorem par_par (a : Word) : par (par a) = a := by
  have : par.comp par = AlgHom.id ℝ Word := by
    ext l
    cases l <;> simp [par, parGen]
  exact congrArg (fun φ : Word →ₐ[ℝ] Word => φ a) this

theorem ext_leibniz (τ : Word →+* Word) {D₁ D₂ : Word →ₗ[ℝ] Word}
    (h₁ : ∀ a b, D₁ (a * b) = D₁ a * b + τ a * D₁ b)
    (h₂ : ∀ a b, D₂ (a * b) = D₂ a * b + τ a * D₂ b)
    (hg : ∀ l, D₁ (gen l) = D₂ (gen l)) : D₁ = D₂ := by
  have hone : ∀ D : Word →ₗ[ℝ] Word, (∀ a b, D (a * b) = D a * b + τ a * D b) → D 1 = 0 := by
    intro D hD
    have := hD 1 1
    simp only [mul_one, map_one, one_mul] at this
    have h2 : D 1 + D 1 - D 1 = D 1 - D 1 := by rw [← this]
    simpa using h2
  ext a
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, hone D₁ h₁, hone D₂ h₂]
  | grade1 l => exact hg l
  | mul a b ha hb => rw [h₁, h₂, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

theorem twist_entries (v : Letter → Word) (a : Word) :
    twist v a 0 0 = par a ∧ twist v a 1 0 = 0 ∧ twist v a 1 1 = a := by
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes]
    simp [Matrix.algebraMap_matrix_apply]
  | grade1 l =>
    simp [twist, twistGen, gen]
  | mul a b ha hb =>
    simp only [map_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]
    simp
  | add a b ha hb =>
    simp only [map_add, Matrix.add_apply]
    rw [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]
    simp

theorem der_mul (v : Letter → Word) (a b : Word) :
    der v (a * b) = der v a * b + par a * der v b := by
  change twist v (a * b) 0 1 = twist v a 0 1 * b + par a * twist v b 0 1
  rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, (twist_entries v a).1,
    (twist_entries v b).2.2]
  abel

theorem der_gen (v : Letter → Word) (l : Letter) : der v (gen l) = v l := by
  change twist v (gen l) 0 1 = v l
  simp [twist, twistGen, gen]

theorem d₀_mul (a b : Word) : d₀ (a * b) = d₀ a * b + par a * d₀ b := der_mul _ a b

theorem d₁_mul (a b : Word) : d₁ (a * b) = d₁ a * b + par a * d₁ b := der_mul _ a b

@[simp] theorem d₀_h : d₀ (gen .h) = gen .y := der_gen _ _
@[simp] theorem d₀_y : d₀ (gen .y) = gen .o * gen .h - gen .h * gen .o := der_gen _ _
@[simp] theorem d₀_o : d₀ (gen .o) = 0 := der_gen _ _
@[simp] theorem d₁_h : d₁ (gen .h) = -1 := der_gen _ _
@[simp] theorem d₁_y : d₁ (gen .y) = 0 := der_gen _ _
@[simp] theorem d₁_o : d₁ (gen .o) = 0 := der_gen _ _

theorem der_one (v : Letter → Word) : der v 1 = 0 := by
  have := der_mul v 1 1
  simp only [mul_one, map_one, one_mul] at this
  have h2 : der v 1 + der v 1 - der v 1 = der v 1 - der v 1 := by rw [← this]
  simpa using h2

@[simp] theorem d₀_one : d₀ 1 = 0 := der_one _

@[simp] theorem d₁_one : d₁ 1 = 0 := der_one _

def parHom : Word →ₗ[ℝ] Word := par.toLinearMap

theorem parHom_apply (a : Word) : parHom a = par a := rfl

def conj (D : Word →ₗ[ℝ] Word) : Word →ₗ[ℝ] Word := parHom.comp (D.comp parHom)

theorem conj_apply (D : Word →ₗ[ℝ] Word) (a : Word) : conj D a = par (D (par a)) := rfl

theorem conj_mul (v : Letter → Word) (a b : Word) :
    conj (der v) (a * b) = conj (der v) a * b + par a * conj (der v) b := by
  simp only [conj_apply, map_mul, der_mul, map_add, par_par]

theorem neg_der_mul (v : Letter → Word) (a b : Word) :
    (-der v) (a * b) = (-der v) a * b + par a * (-der v) b := by
  simp only [LinearMap.neg_apply, der_mul, neg_add, mul_neg, neg_mul]

theorem der_par_of (v : Letter → Word) (hv : ∀ l, par (der v (par (gen l))) = -v l) (a : Word) :
    der v (par a) = -par (der v a) := by
  have h := ext_leibniz (par : Word →+* Word) (D₁ := conj (der v)) (D₂ := -der v)
    (conj_mul v) (neg_der_mul v) (fun l => by rw [conj_apply, hv l, LinearMap.neg_apply, der_gen])
  have h' := congrArg (fun f : Word →ₗ[ℝ] Word => f a) h
  simp only [conj_apply, LinearMap.neg_apply] at h'
  calc der v (par a) = par (par (der v (par a))) := (par_par _).symm
    _ = par (-der v a) := by rw [h']
    _ = -par (der v a) := map_neg _ _

theorem d₀_par (a : Word) : d₀ (par a) = -par (d₀ a) := by
  refine der_par_of d₀Gen (fun l => ?_) a
  cases l
  · simp only [par_gen_h, map_neg, d₀_h, par_gen_y]; rfl
  · simp only [par_gen_y, d₀_y, map_sub, map_mul, par_gen_o, par_gen_h]
    simp only [d₀Gen]; noncomm_ring
  · simp [d₀Gen]

theorem d₁_par (a : Word) : d₁ (par a) = -par (d₁ a) := by
  refine der_par_of d₁Gen (fun l => ?_) a
  cases l
  · simp [d₁Gen]
  · simp [d₁Gen]
  · simp [d₁Gen]

def adO : Word →ₗ[ℝ] Word where
  toFun a := gen .o * a - a * gen .o
  map_add' a b := by noncomm_ring
  map_smul' r a := by simp [smul_sub]

theorem adO_apply (a : Word) : adO a = gen .o * a - a * gen .o := rfl

theorem adO_mul (a b : Word) : adO (a * b) = adO a * b + RingHom.id Word a * adO b := by
  simp only [adO_apply, RingHom.id_apply]
  noncomm_ring

theorem d₀_d₀ (a : Word) : d₀ (d₀ a) = gen .o * a - a * gen .o := by
  have h := ext_leibniz (RingHom.id Word) (D₁ := d₀.comp d₀) (D₂ := adO)
    (fun a b => by
      simp only [LinearMap.comp_apply, d₀_mul, map_add, d₀_par, par_par, RingHom.id_apply]
      noncomm_ring)
    adO_mul
    (fun l => by
      cases l
      · simp only [LinearMap.comp_apply, d₀_h, d₀_y, adO_apply]
      · simp only [LinearMap.comp_apply, d₀_y, map_sub, d₀_mul, d₀_o, d₀_h, par_gen_o,
          par_gen_h, adO_apply]
        noncomm_ring
      · simp only [LinearMap.comp_apply, d₀_o, map_zero, adO_apply, sub_self])
  exact congrArg (fun f : Word →ₗ[ℝ] Word => f a) h

theorem d₁_d₁ (a : Word) : d₁ (d₁ a) = 0 := by
  have h := ext_leibniz (RingHom.id Word) (D₁ := d₁.comp d₁) (D₂ := 0)
    (fun a b => by
      simp only [LinearMap.comp_apply, d₁_mul, map_add, d₁_par, par_par, RingHom.id_apply]
      noncomm_ring)
    (fun a b => by simp)
    (fun l => by
      cases l
      · simp only [LinearMap.comp_apply, d₁_h, map_neg, d₁_one, neg_zero,
          LinearMap.zero_apply]
      · simp only [LinearMap.comp_apply, d₁_y, map_zero, LinearMap.zero_apply]
      · simp only [LinearMap.comp_apply, d₁_o, map_zero, LinearMap.zero_apply])
  exact congrArg (fun f : Word →ₗ[ℝ] Word => f a) h

theorem d₀_d₁ (a : Word) : d₀ (d₁ a) + d₁ (d₀ a) = 0 := by
  have h := ext_leibniz (RingHom.id Word) (D₁ := d₀.comp d₁ + d₁.comp d₀) (D₂ := 0)
    (fun a b => by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, d₀_mul, d₁_mul, map_add,
        d₀_par, d₁_par, par_par, RingHom.id_apply]
      noncomm_ring)
    (fun a b => by simp)
    (fun l => by
      cases l
      · simp only [LinearMap.add_apply, LinearMap.comp_apply, d₁_h, map_neg, d₀_one,
          neg_zero, d₀_h, d₁_y, add_zero, LinearMap.zero_apply]
      · simp only [LinearMap.add_apply, LinearMap.comp_apply, d₁_y, map_zero, d₀_y,
          map_sub, d₁_mul, d₁_o, d₁_h, par_gen_o, par_gen_h, LinearMap.zero_apply]
        noncomm_ring
      · simp only [LinearMap.add_apply, LinearMap.comp_apply, d₁_o, map_zero, d₀_o,
          add_zero, LinearMap.zero_apply])
  exact congrArg (fun f : Word →ₗ[ℝ] Word => f a) h

theorem der_scalar (v : Letter → Word) (r : ℝ) : der v (algebraMap ℝ Word r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, der_one, smul_zero]

theorem par_star (a : Word) : par (star a) = star (par a) := by
  induction a using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 l => cases l <;> simp [gen, par, parGen]
  | mul a b ha hb => simp [star_mul, map_mul, ha, hb]
  | add a b ha hb => simp [star_add, map_add, ha, hb]

theorem d₀_star (a : Word) : star (d₀ a) = -d₀ (par (star a)) := by
  induction a using FreeAlgebra.induction with
  | grade0 r => simp [der_scalar]
  | grade1 l => cases l <;> simp [gen, d₀Gen, d₀, der_gen, par, parGen]
  | mul a b ha hb =>
    simp only [d₀_mul, star_add, star_mul, par_star, map_mul, ha, hb, par_par]
    noncomm_ring
  | add a b ha hb => simp only [map_add, star_add, ha, hb]; abel

theorem d₁_star (a : Word) : star (d₁ a) = -d₁ (par (star a)) := by
  induction a using FreeAlgebra.induction with
  | grade0 r => simp [der_scalar]
  | grade1 l => cases l <;> simp [gen, d₁Gen, d₁, der_gen, par, parGen]
  | mul a b ha hb =>
    simp only [d₁_mul, star_add, star_mul, par_star, map_mul, ha, hb, par_par]
    noncomm_ring
  | add a b ha hb => simp only [map_add, star_add, ha, hb]; abel

end Word

open PowerSeries Word

namespace Ser

theorem coeff_D (a : Ser) (n : ℕ) :
    coeff n (D a) = d₀ (coeff n a) + d₁ (coeff (n + 1) a) := coeff_mk _ _

theorem coeff_E (a : Ser) (n : ℕ) : coeff n (E a) = par (coeff n a) := coeff_map _ _ _

def Good (a : Ser) : Prop := d₁ (coeff 0 a) = 0

theorem D_add (a b : Ser) : D (a + b) = D a + D b := by
  ext n; simp only [coeff_D, map_add]; abel

theorem D_neg (a : Ser) : D (-a) = -D a := by
  ext n; simp only [coeff_D, map_neg]; abel

theorem D_sub (a b : Ser) : D (a - b) = D a - D b := by
  rw [sub_eq_add_neg, D_add, D_neg, ← sub_eq_add_neg]

theorem D_mul {a b : Ser} (ha : Good a) (hb : Good b) : D (a * b) = D a * b + E a * D b := by
  ext n
  simp only [coeff_D, map_add, coeff_mul, coeff_E, map_sum, d₀_mul, d₁_mul,
    Finset.sum_add_distrib, add_mul, mul_add]
  rw [Finset.Nat.sum_antidiagonal_succ (f := fun p => d₁ (coeff p.1 a) * coeff p.2 b),
    Finset.Nat.sum_antidiagonal_succ' (f := fun p => par (coeff p.1 a) * d₁ (coeff p.2 b))]
  simp only [Good] at ha hb
  rw [ha, hb, zero_mul, mul_zero, zero_add, zero_add]
  abel

theorem E_D (a : Ser) : E (D a) = -D (E a) := by
  ext n
  simp only [coeff_E, coeff_D, map_add, map_neg, d₀_par, d₁_par]
  abel

theorem D_D (a : Ser) : D (D a) = C (gen .o) * a - a * C (gen .o) := by
  ext n
  simp only [coeff_D, map_add, map_sub, coeff_C_mul, coeff_mul_C]
  have h₁ := d₀_d₁ (coeff (n + 1) a)
  rw [d₀_d₀, d₁_d₁]
  calc gen .o * coeff n a - coeff n a * gen .o + d₀ (d₁ (coeff (n + 1) a)) +
        (d₁ (d₀ (coeff (n + 1) a)) + 0)
      = gen .o * coeff n a - coeff n a * gen .o + (d₀ (d₁ (coeff (n + 1) a)) +
        d₁ (d₀ (coeff (n + 1) a))) := by abel
    _ = gen .o * coeff n a - coeff n a * gen .o := by rw [h₁, add_zero]

theorem D_C (u : Word) : D (C u) = C (d₀ u) := by
  ext n
  rw [coeff_D, coeff_C, coeff_C, coeff_C]
  rcases n with _ | n
  · simp
  · simp

theorem coeff_zero_mul' (a b : Ser) : coeff 0 (a * b) = coeff 0 a * coeff 0 b := by
  simp [coeff_mul]

theorem good_mul {a b : Ser} (ha : Good a) (hb : Good b) : Good (a * b) := by
  simp only [Good, coeff_zero_mul', d₁_mul] at *
  rw [ha, hb, zero_mul, mul_zero, add_zero]

theorem good_add {a b : Ser} (ha : Good a) (hb : Good b) : Good (a + b) := by
  simp only [Good, map_add] at *
  rw [ha, hb, add_zero]

theorem good_neg {a : Ser} (ha : Good a) : Good (-a) := by
  simp only [Good, map_neg] at *
  rw [ha, neg_zero]

theorem good_sub {a b : Ser} (ha : Good a) (hb : Good b) : Good (a - b) := by
  rw [sub_eq_add_neg]; exact good_add ha (good_neg hb)

theorem good_D {a : Ser} (ha : Good a) : Good (D a) := by
  simp only [Good, coeff_D, map_add, d₁_d₁, add_zero] at *
  have h := d₀_d₁ (coeff 0 a)
  rw [ha, map_zero, zero_add] at h
  exact h

theorem good_C {u : Word} (hu : d₁ u = 0) : Good (C u) := by
  simp [Good, hu]

theorem good_X_mul (a : Ser) : Good (X * a) := by
  simp [Good]

theorem good_hh : Good hh := good_X_mul _

theorem good_yy : Good yy := good_X_mul _

theorem good_oo : Good oo := good_C (by simp)

theorem good_one : Good 1 := by simp [Good]

theorem coeff_X_C (u : Word) (n : ℕ) : coeff n (X * C u) = if n = 1 then u else 0 := by
  rcases n with _ | n
  · simp
  · rw [coeff_succ_X_mul, coeff_C]; simp

theorem D_hh : D hh = yy - 1 := by
  ext n
  rw [coeff_D, hh, yy, coeff_X_C, coeff_X_C, map_sub, coeff_X_C, coeff_one]
  rcases n with _ | _ | n <;> simp

theorem D_yy : D yy = oo * hh - hh * oo := by
  ext n
  rw [coeff_D, yy, coeff_X_C, coeff_X_C, map_sub, oo, coeff_C_mul, coeff_mul_C, hh, coeff_X_C]
  rcases n with _ | _ | n <;> simp

theorem D_oo : D oo = 0 := by
  rw [oo, D_C, d₀_o, map_zero]

theorem D_one : D 1 = 0 := by
  have h1 : (1 : Ser) = C 1 := (map_one C).symm
  rw [h1, D_C, d₀_one, map_zero]

theorem E_hh : E hh = -hh := by
  simp [hh, E, map_mul]

theorem E_yy : E yy = yy := by
  simp [yy, E, map_mul]

theorem E_oo : E oo = oo := by
  simp [oo, E]

@[simp] theorem coeff_rev (a : Ser) (n : ℕ) : coeff n (rev a) = star (coeff n a) := coeff_mk _ _

theorem rev_add (a b : Ser) : rev (a + b) = rev a + rev b := by ext n; simp

theorem rev_neg (a : Ser) : rev (-a) = -rev a := by ext n; simp

theorem rev_sub (a b : Ser) : rev (a - b) = rev a - rev b := by ext n; simp

theorem rev_smul (r : ℝ) (a : Ser) : rev (r • a) = r • rev a := by
  ext n
  rw [coeff_rev, PowerSeries.coeff_smul (R := ℝ), PowerSeries.coeff_smul (R := ℝ), coeff_rev]
  simp only [Algebra.smul_def, star_mul, FreeAlgebra.star_algebraMap]
  exact (Algebra.commutes r (star (coeff n a))).symm

theorem rev_mul (a b : Ser) : rev (a * b) = rev b * rev a := by
  ext n
  simp only [coeff_rev, coeff_mul, star_sum, star_mul]
  exact Finset.Nat.sum_antidiagonal_swap (f := fun p => star (coeff p.1 b) * star (coeff p.2 a))

theorem rev_rev (a : Ser) : rev (rev a) = a := by ext n; simp

theorem rev_E (a : Ser) : rev (E a) = E (rev a) := by ext n; simp [coeff_E, par_star]

theorem rev_D (a : Ser) : rev (D a) = -D (E (rev a)) := by
  ext n; simp only [coeff_rev, coeff_D, star_add, d₀_star, d₁_star, map_neg, coeff_E]; abel

theorem E_E (a : Ser) : E (E a) = a := by ext n; simp [coeff_E, par_par]

theorem D_smul (r : ℝ) (a : Ser) : D (r • a) = r • D a := by
  ext n; simp [coeff_D, smul_add]

theorem E_smul (r : ℝ) (a : Ser) : E (r • a) = r • E a := by
  ext n; simp [coeff_E]

theorem good_smul (r : ℝ) {a : Ser} (ha : Good a) : Good (r • a) := by
  unfold Good at *
  simp only [coeff_smul, map_smul, ha, smul_zero]

@[simp] theorem good_zero : Good 0 := by simp [Good]
@[simp] theorem D_zero : D 0 = 0 := by ext n; simp [coeff_D]
@[simp] theorem rev_zero : rev 0 = 0 := by ext n; simp
@[simp] theorem rev_one : rev 1 = 1 := by ext n; simp [coeff_one, apply_ite]
@[simp] theorem rev_hh : rev hh = hh := by ext n; simp only [coeff_rev, hh, coeff_X_C]; split_ifs <;> simp [gen]
@[simp] theorem rev_yy : rev yy = yy := by ext n; simp only [coeff_rev, yy, coeff_X_C]; split_ifs <;> simp [gen]
@[simp] theorem rev_oo : rev oo = oo := by ext n; simp only [coeff_rev, oo, coeff_C]; split_ifs <;> simp [gen]

abbrev even (a : Ser) : Prop := E a = a

theorem ord_zero (m : ℕ) : ord m 0 := by simp [ord]

theorem ord_of_le {m n : ℕ} {a : Ser} (h : ord n a) (hm : m ≤ n) : ord m a := by
  intro i hi; exact h i (hi.trans_le hm)

theorem ord_add {m : ℕ} {a b : Ser} (ha : ord m a) (hb : ord m b) : ord m (a + b) := by
  intro i hi; simp [ha i hi, hb i hi]

theorem ord_sub {m : ℕ} {a b : Ser} (ha : ord m a) (hb : ord m b) : ord m (a - b) := by
  intro i hi; simp [ha i hi, hb i hi]

theorem ord_smul (r : ℝ) {m : ℕ} {a : Ser} (ha : ord m a) : ord m (r • a) := by
  intro i hi; simp [ha i hi]

theorem ord_mul {m n : ℕ} {a b : Ser} (ha : ord m a) (hb : ord n b) : ord (m + n) (a * b) := by
  intro i hi
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  by_cases h : p.1 < m
  · simp [ha _ h]
  · rw [hb p.2 (by omega), mul_zero]

theorem ord_any (a : Ser) : ord 0 a := by simp [ord]

theorem ord_hh : ord 1 hh := by
  intro i hi
  have : i = 0 := by omega
  simp [this, hh]

theorem ord_yy : ord 1 yy := by
  intro i hi
  have : i = 0 := by omega
  simp [this, yy]

theorem ord_D {m : ℕ} {a : Ser} (ha : ord (m + 1) a) : ord m (D a) := by
  intro i hi; simp [coeff_D, ha i (by omega), ha (i + 1) (by omega)]

theorem ord_good {a : Ser} (ha : ord 1 a) : Good a := by simp [Good, ha 0 (by decide)]

theorem curvature_good {w : Ser} (hw : Good w) : Good (curvature w) :=
  good_add (good_add good_oo (good_D hw)) (good_mul hw hw)

theorem curvature_even {w : Ser} (hw : odd w) : even (curvature w) := by
  unfold odd at hw
  unfold even curvature
  simp [map_add, map_mul, E_oo, E_D, hw, D_neg]

theorem curvature_sa {w : Ser} (hw : odd w) (hs : sa w) : sa (curvature w) := by
  unfold odd at hw
  unfold sa at hs
  unfold sa curvature
  simp [rev_add, rev_mul, rev_D, hs, hw, D_neg]

theorem bianchi {w : Ser} (hw : Good w) (ho : odd w) :
    D (curvature w) + w * curvature w - curvature w * w = 0 := by
  unfold odd at ho
  unfold curvature
  rw [D_add, D_add, D_oo, D_D, D_mul hw hw, ho]
  rw [← oo]
  noncomm_ring

theorem update_curvature {w : Ser} (hw : Good w) (ho : odd w) :
    curvature (w + correction w) =
      (1/2 : ℝ) • (upsilon w * curvature w + curvature w * upsilon w) + correction w * correction w := by
  have hf := curvature_good hw
  have he := curvature_even ho
  unfold even at he
  have hb := bianchi hw ho
  have hf' : D (curvature w) = curvature w * w - w * curvature w := by
    exact eq_sub_of_add_eq (sub_eq_zero.mp hb)
  calc curvature (w + correction w) = curvature w + D (correction w) +
        w * correction w + correction w * w + correction w * correction w := by
          unfold curvature at ⊢
          rw [D_add]
          noncomm_ring
    _ = _ := by
      unfold correction symH upsilon
      rw [D_smul, D_add, D_mul good_hh hf, D_mul hf good_hh, D_hh, E_hh, he, hf']
      simp only [smul_add, smul_sub, mul_smul_comm, smul_mul_assoc, add_mul, mul_add,
        sub_mul, mul_sub, one_mul, mul_one, mul_assoc, neg_mul]
      module

theorem odd_add {a b : Ser} (ha : odd a) (hb : odd b) : odd (a+b) := by
  unfold odd at *; simp [ha, hb, add_comm]

theorem sa_add {a b : Ser} (ha : sa a) (hb : sa b) : sa (a+b) := by
  unfold sa at *; simp [rev_add, ha, hb]

theorem symH_odd {f : Ser} (hf : even f) : odd (symH f) := by
  unfold odd even at *
  simp [symH, E_smul, map_add, map_mul, E_hh, hf, smul_neg, add_comm]

theorem symH_sa {f : Ser} (hf : sa f) : sa (symH f) := by
  unfold sa at *
  simp [symH, rev_smul, rev_add, rev_mul, hf, add_comm]

theorem ord_symH {m : ℕ} {f : Ser} (hf : ord m f) : ord (m+1) (symH f) := by
  apply ord_smul
  apply ord_add
  · rw [add_comm m 1]; exact ord_mul ord_hh hf
  · exact ord_mul hf ord_hh

theorem ord_upsilon {w : Ser} (hw : ord 1 w) : ord 1 (upsilon w) :=
  ord_add (ord_add ord_yy (ord_of_le (ord_mul hw ord_hh) (by omega)))
    (ord_of_le (ord_mul ord_hh hw) (by omega))

theorem iterate_invariants (j : ℕ) :
    odd (iterate j) ∧ sa (iterate j) ∧ ord 1 (iterate j) ∧ ord j (curvature (iterate j)) := by
  induction j with
  | zero => simp [iterate, odd, sa, ord_any, ord_zero]
  | succ j ih =>
    obtain ⟨ho, hs, hw, hf⟩ := ih
    rw [iterate]
    refine ⟨odd_add ho (symH_odd (curvature_even ho)),
      sa_add hs (symH_sa (curvature_sa ho hs)),
      ord_add hw (ord_of_le (ord_symH hf) (by omega)), ?_⟩
    rw [update_curvature (ord_good hw) ho]
    apply ord_add
    · apply ord_smul; apply ord_add
      · rw [add_comm j 1]; exact ord_mul (ord_upsilon hw) hf
      · exact ord_mul hf (ord_upsilon hw)
    · exact ord_of_le (ord_mul (ord_symH hf) (ord_symH hf)) (by omega)

def stable (a : ℕ → Ser) : Prop := ∀ n j : ℕ, n < j → coeff n (a (j+1)) = coeff n (a j)

theorem coeff_sLimit (a : ℕ → Ser) (n : ℕ) : coeff n (sLimit a) = coeff n (a (n+1)) := coeff_mk _ _

theorem limit_coeff {a : ℕ → Ser} (ha : stable a) {n j : ℕ} (hj : n < j) :
    coeff n (sLimit a) = coeff n (a j) := by
  rw [coeff_sLimit]
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with he | hl
    · rw [he]
    · rw [ha n j hl, ih hl]

theorem stable_iterate : stable iterate := by
  intro n j hj
  rw [iterate, correction, map_add, ord_symH (iterate_invariants j).2.2.2 n (by omega), add_zero]

theorem W_odd : odd W := by
  unfold odd
  ext n
  simp only [coeff_E, W, coeff_sLimit, map_neg]
  simpa [coeff_E] using congrArg (coeff n) (iterate_invariants (n+1)).1

theorem W_sa : sa W := by
  unfold sa
  ext n
  simp only [coeff_rev, W, coeff_sLimit]
  simpa using congrArg (coeff n) (iterate_invariants (n+1)).2.1

theorem W_ord : ord 1 W := by
  intro n hn; rw [W, coeff_sLimit]; exact (iterate_invariants (n+1)).2.2.1 n hn

theorem W_good : Good W := ord_good W_ord

theorem curvature_W : curvature W = 0 := by
  ext n
  have hf := (iterate_invariants (n+2)).2.2.2 n (by omega)
  unfold curvature at hf ⊢
  simp only [map_add, coeff_D, coeff_mul, map_zero] at hf ⊢
  rw [show coeff n W = coeff n (iterate (n+2)) from limit_coeff stable_iterate (by omega),
      show coeff (n+1) W = coeff (n+1) (iterate (n+2)) from limit_coeff stable_iterate (by omega)]
  rw [← hf]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [show coeff p.1 W = coeff p.1 (iterate (n+2)) from limit_coeff stable_iterate (by omega),
      show coeff p.2 W = coeff p.2 (iterate (n+2)) from limit_coeff stable_iterate (by omega)]

def nabla (a : Ser) : Ser := D a + W*a - E a*W

theorem nabla_add (a b : Ser) : nabla (a+b) = nabla a + nabla b := by
  simp only [nabla, D_add, map_add, add_mul, mul_add]; abel

theorem nabla_sub (a b : Ser) : nabla (a-b) = nabla a - nabla b := by
  simp only [nabla, D_sub, map_sub, sub_mul, mul_sub]; abel

theorem nabla_smul (r : ℝ) (a : Ser) : nabla (r • a) = r • nabla a := by
  simp [nabla, D_smul, E_smul, smul_add, smul_sub]

theorem nabla_mul {a b : Ser} (ha : Good a) (hb : Good b) :
    nabla (a*b) = nabla a*b + E a*nabla b := by
  simp only [nabla, D_mul ha hb, map_mul]
  noncomm_ring

theorem nabla_one : nabla 1 = 0 := by simp [nabla,D_one]

theorem nabla_nabla {a : Ser} (ha : Good a) (hea : Good (E a)) : nabla (nabla a) = 0 := by
  have h := curvature_W
  unfold curvature at h
  have hw : D W = -oo - W*W := by
    calc D W = D W - (oo + D W + W*W) := by rw [h, sub_zero]
      _ = -oo - W*W := by abel
  simp only [nabla, D_sub, D_add, D_D, D_mul W_good ha, D_mul hea W_good, E_D, map_add,
    map_sub, map_mul, W_odd, E_E, hw]
  rw [← oo]
  noncomm_ring

theorem U_even : even U := by
  unfold even U upsilon
  simp [map_add, map_mul, E_yy, E_hh, W_odd]

theorem U_sa : sa U := by
  unfold sa U upsilon
  simp only [rev_add, rev_mul, rev_yy, rev_hh, W_sa]
  abel

theorem U_ord : ord 1 U := ord_upsilon W_ord

theorem U_good : Good U := ord_good U_ord

theorem nabla_hh : nabla hh = U - 1 := by
  simp only [nabla, D_hh, E_hh, U, upsilon, neg_mul, sub_neg_eq_add]; abel

theorem good_E {a : Ser} (ha : Good a) : Good (E a) := by
  unfold Good at *
  rw [coeff_E, d₁_par, ha, map_zero, neg_zero]

theorem nabla_U : nabla U = 0 := by
  have h := nabla_nabla good_hh (good_E good_hh)
  rw [nabla_hh, nabla_sub, nabla_one, sub_zero] at h
  exact h

theorem ord_pow {u : Ser} (hu : ord 1 u) (n : ℕ) : ord n (u^n) := by
  induction n with
  | zero => exact ord_any _
  | succ n ih => rw [pow_succ]; exact ord_mul ih hu

theorem stable_geom {u : Ser} (hu : ord 1 u) : stable (geom u) := by
  intro n j hj
  rw [geom, Finset.sum_range_succ, map_add, ord_pow hu j n hj, add_zero]
  rfl

theorem good_pow {a : Ser} (ha : Good a) (n : ℕ) : Good (a^n) := by
  induction n with
  | zero => simpa using good_one
  | succ n ih => rw [pow_succ]; exact good_mul ih ha

theorem geom_good (j : ℕ) : Good (geom U j) := by
  induction j with
  | zero => simp [geom]
  | succ j ih =>
    rw [geom, Finset.sum_range_succ]
    exact good_add ih (good_pow U_good j)

theorem V_good : Good V := by
  unfold Good V
  rw [coeff_sLimit]
  exact geom_good 1

theorem V_even : even V := by
  unfold even
  ext n
  simp only [V, coeff_E, coeff_sLimit]
  have he : E (geom U (n+1)) = geom U (n+1) := by simp [geom, map_sum, map_pow, U_even]
  simpa [coeff_E] using congrArg (coeff n) he

theorem rev_pow (u : Ser) (n : ℕ) : rev (u^n) = (rev u)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, rev_mul, ih, pow_succ']

theorem rev_sum {ι : Type*} (s : Finset ι) (f : ι → Ser) : rev (∑ i ∈ s, f i) = ∑ i ∈ s, rev (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, rev_add, ih, Finset.sum_insert ha]

theorem V_sa : sa V := by
  unfold sa
  ext n
  simp only [V, coeff_rev, coeff_sLimit]
  have h : rev (geom U (n+1)) = geom U (n+1) := by simp [geom, rev_sum, rev_pow, U_sa]
  simpa using congrArg (coeff n) h

theorem V_fixed : V = 1 + U*V := by
  ext n
  have hg : geom U (n+2) = 1 + U*geom U (n+1) := by
    unfold geom
    rw [Finset.sum_range_succ']
    simp only [pow_succ', pow_zero, Finset.mul_sum]
    abel
  have hs := congrArg (coeff n) hg
  rw [← limit_coeff (stable_geom U_ord) (show n < n+2 by omega)] at hs
  change coeff n V = _ at hs
  rw [map_add, coeff_mul] at hs ⊢
  rw [hs]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [V, limit_coeff (stable_geom U_ord) (show p.2 < n+1 by omega)]

theorem V_fixed_right : V = 1 + V*U := by
  have h := congrArg rev V_fixed
  simpa [rev_add, rev_mul, V_sa, U_sa] using h

theorem nabla_V : nabla V = 0 := by
  have h := congrArg nabla V_fixed
  rw [nabla_add, nabla_one, nabla_mul U_good V_good, nabla_U, zero_mul, zero_add, zero_add, U_even] at h
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [h, coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rcases Nat.eq_zero_or_pos p.1 with he | hl
    · rw [he, U_ord 0 (by decide), zero_mul]
    · rw [ih p.2 (by omega), map_zero, mul_zero]

theorem k_odd : odd k := by
  unfold k odd
  have h := symH_odd V_even
  unfold odd at h
  simp [h]

theorem k_sa : sa k := by
  unfold k sa
  have h := symH_sa V_sa
  unfold sa at h
  simp [rev_neg, h]

theorem k_ord : ord 1 k := by
  intro n hn
  rw [k, map_neg, ord_symH (ord_any V) n (by omega), neg_zero]

theorem nabla_k : nabla k = 1 := by
  unfold k symH
  rw [← neg_smul]
  rw [nabla_smul, nabla_add, nabla_mul good_hh V_good, nabla_mul V_good good_hh,
      nabla_V, nabla_hh, E_hh, V_even, mul_zero, zero_mul, add_zero, zero_add]
  have h1 : (U-1)*V = -1 := by
    rw [sub_mul, one_mul]
    have h := V_fixed
    calc U*V - V = U*V - (1 + U*V) := by nth_rw 2 [h]
      _ = -1 := by abel
  have h2 : V*(U-1) = -1 := by
    rw [mul_sub, mul_one]
    have h := V_fixed_right
    calc V*U - V = V*U - (1 + V*U) := by nth_rw 2 [h]
      _ = -1 := by abel
  rw [h1,h2]
  module

theorem correction_identities : oo + D W + W*W = 0 ∧ D k + W*k + k*W = 1 := by
  refine ⟨curvature_W, ?_⟩
  simpa [nabla, k_odd, neg_mul, sub_neg_eq_add] using nabla_k

theorem cnt_mul (l : Letter) (u v : FreeMonoid Letter) : cnt l (u*v) = cnt l u + cnt l v := by
  simp [cnt, FreeMonoid.toList_mul, List.count_append]

theorem len_mul (u v : FreeMonoid Letter) : len (u*v) = len u + len v := by
  simp [len, cnt_mul]; omega

theorem weight_mul (u v : FreeMonoid Letter) : weight (u*v) = weight u + weight v := by
  simp [weight, cnt_mul]; omega

theorem grade_mul {d e : ℤ} {u v : FreeMonoid Letter} (hu : grade d u) (hv : grade e v) :
    grade (d+e) (u*v) := by
  unfold grade at *
  rw [weight_mul, len_mul]; push_cast; omega

def wordOf (u : FreeMonoid Letter) : Word := (u.toList.map gen).prod

theorem wordOf_mul (u v : FreeMonoid Letter) : wordOf (u*v) = wordOf u * wordOf v := by
  simp [wordOf, FreeMonoid.toList_mul, List.map_append, List.prod_append]

theorem wordOf_one : wordOf 1 = 1 := by simp [wordOf]

theorem wordOf_of (l : Letter) : wordOf (FreeMonoid.of l) = gen l := by simp [wordOf]

def term (u : FreeMonoid Letter) : Ser := C (wordOf u) * X ^ len u

theorem term_mul (u v : FreeMonoid Letter) : term (u*v) = term u * term v := by
  unfold term
  rw [wordOf_mul, map_mul, len_mul, pow_add]
  have h := (commute_X_pow (C (wordOf v)) (len u)).eq
  calc (C (wordOf u) * C (wordOf v)) * (X ^ len u * X ^ len v) =
      C (wordOf u) * (C (wordOf v) * X ^ len u) * X ^ len v := by noncomm_ring
    _ = _ := by rw [h]; noncomm_ring

theorem coeff_term (u : FreeMonoid Letter) (n : ℕ) : coeff n (term u) = if n = len u then wordOf u else 0 := by
  exact coeff_C_mul_X_pow _ _ _

abbrev Terms := List (ℝ × FreeMonoid Letter)

def evalTerms (L : Terms) : Ser := (L.map fun q => q.1 • term q.2).sum

def costTerm (q : ℝ × FreeMonoid Letter) : ℝ := |q.1| * (1/16 : ℝ)^len q.2

def cost (L : Terms) : ℝ := (L.map costTerm).sum

theorem costTerm_nonneg (q : ℝ × FreeMonoid Letter) : 0 ≤ costTerm q := by unfold costTerm; positivity

theorem cost_nonneg (L : Terms) : 0 ≤ cost L := by
  induction L with
  | nil => simp [cost]
  | cons q L ih => exact add_nonneg (costTerm_nonneg q) ih

def Expands (a : Ser) (B : ℝ) (d : ℤ) : Prop :=
  ∃ L : Terms, a = evalTerms L ∧ cost L ≤ B ∧ ∀ q ∈ L, grade d q.2

namespace Expands

theorem mono {a : Ser} {B B' : ℝ} {d d' : ℤ} (h : Expands a B d) (hb : B ≤ B') (hd : d ≤ d') :
    Expands a B' d' := by
  obtain ⟨L, ha, hc, hg⟩ := h
  exact ⟨L, ha, hc.trans hb, fun q hq => by have := hg q hq; unfold grade at *; omega⟩

theorem zero (d : ℤ) : Expands 0 0 d := ⟨[], by simp [evalTerms], by simp [cost], by simp⟩

theorem one : Expands 1 1 0 := by
  refine ⟨[(1,1)], ?_, ?_, ?_⟩
  · simp [evalTerms, term, len, cnt, wordOf]
  · simp [cost, costTerm, len, cnt]
  · simp [grade, weight, len, cnt]

theorem gen_h : Expands hh (1/16) (-1) := by
  refine ⟨[(1, FreeMonoid.of .h)], ?_, ?_, ?_⟩
  · simp [evalTerms, term, hh, wordOf, len, cnt, X_mul]
  · simp [cost, costTerm, len, cnt]
  · simp [grade, weight, len, cnt]

theorem gen_y : Expands yy (1/16) 0 := by
  refine ⟨[(1, FreeMonoid.of .y)], ?_, ?_, ?_⟩
  · simp [evalTerms, term, yy, wordOf, len, cnt, X_mul]
  · simp [cost, costTerm, len, cnt]
  · simp [grade, weight, len, cnt]

theorem gen_o : Expands oo 1 2 := by
  refine ⟨[(1, FreeMonoid.of .o)], ?_, ?_, ?_⟩
  · simp [evalTerms, term, oo, wordOf, len, cnt]
  · simp [cost, costTerm, len, cnt]
  · simp [grade, weight, len, cnt]

theorem add {a b : Ser} {A B : ℝ} {d : ℤ} (ha : Expands a A d) (hb : Expands b B d) :
    Expands (a+b) (A+B) d := by
  obtain ⟨L, rfl, hL, hdL⟩ := ha
  obtain ⟨M, rfl, hM, hdM⟩ := hb
  refine ⟨L++M, by simp [evalTerms], ?_, ?_⟩
  · simp only [cost, List.map_append, List.sum_append] at *
    exact add_le_add hL hM
  · intro q hq; rcases List.mem_append.mp hq with h|h
    · exact hdL _ h
    · exact hdM _ h

theorem smul {a : Ser} {A : ℝ} {d : ℤ} (r : ℝ) (ha : Expands a A d) : Expands (r • a) (|r| * A) d := by
  obtain ⟨L, rfl, hL, hdL⟩ := ha
  refine ⟨L.map fun q => (r*q.1,q.2), ?_, ?_, ?_⟩
  · clear hL hdL
    induction L with
    | nil => simp [evalTerms]
    | cons q L ih =>
      simp only [evalTerms,List.map_cons,List.sum_cons,smul_add, mul_smul]
      congr 1
  · have he : cost (L.map fun q => (r*q.1,q.2)) = |r| * cost L := by
      clear hL hdL
      induction L with
      | nil => simp [cost]
      | cons q L ih =>
        simp only [cost,List.map_cons,List.sum_cons,costTerm,abs_mul,mul_assoc,mul_add] at *
        rw [ih]
    rw [he]; exact mul_le_mul_of_nonneg_left hL (abs_nonneg r)
  · intro q hq; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
    exact hdL t ht

def product (L M : Terms) : Terms := L.flatMap fun q => M.map fun r => (q.1*r.1,q.2*r.2)

theorem eval_row (q : ℝ × FreeMonoid Letter) (M : Terms) :
    evalTerms (M.map fun r => (q.1*r.1,q.2*r.2)) = (q.1 • term q.2) * evalTerms M := by
  induction M with
  | nil => simp [evalTerms]
  | cons r M ih =>
    simp only [evalTerms, List.map_cons, List.sum_cons,term_mul, smul_mul_smul_comm,mul_add] at *
    rw [ih]

theorem eval_product (L M : Terms) : evalTerms (product L M) = evalTerms L * evalTerms M := by
  induction L with
  | nil => simp [evalTerms, product]
  | cons q L ih =>
    simp only [product, List.flatMap_cons, evalTerms, List.map_append,List.sum_append,List.map_cons,List.sum_cons,add_mul] at *
    rw [ih]
    have he := eval_row q M
    exact congrArg (fun z => z + (L.map fun q => q.1 • term q.2).sum * (M.map fun q => q.1 • term q.2).sum) he

theorem cost_row (q : ℝ × FreeMonoid Letter) (M : Terms) :
    cost (M.map fun r => (q.1*r.1,q.2*r.2)) = costTerm q * cost M := by
  induction M with
  | nil => simp [cost]
  | cons r M ih =>
    simp only [cost,List.map_cons,List.sum_cons,costTerm,abs_mul,len_mul,pow_add,mul_add] at *
    rw [ih]; ring

theorem cost_product (L M : Terms) : cost (product L M) = cost L * cost M := by
  induction L with
  | nil => simp [cost,product]
  | cons q L ih =>
    simp only [product,List.flatMap_cons,cost,List.map_append,List.sum_append,List.map_cons,List.sum_cons,add_mul] at *
    rw [ih]
    have he := cost_row q M
    exact congrArg (fun z => z + (L.map costTerm).sum * (M.map costTerm).sum) he

theorem mul {a b : Ser} {A B : ℝ} {d e : ℤ} (ha : Expands a A d) (hb : Expands b B e) :
    Expands (a*b) (A*B) (d+e) := by
  obtain ⟨L, rfl, hL, hdL⟩ := ha
  obtain ⟨M, rfl, hM, hdM⟩ := hb
  refine ⟨product L M, (eval_product L M).symm, ?_, ?_⟩
  · rw [cost_product]
    exact mul_le_mul hL hM (cost_nonneg M) ((cost_nonneg L).trans hL)
  · intro r hr; obtain ⟨q,hq,hr'⟩ := List.mem_flatMap.mp hr
    obtain ⟨q',hq',rfl⟩ := List.mem_map.mp hr'
    exact grade_mul (hdL _ hq) (hdM _ hq')

theorem bound_nonneg {a : Ser} {B : ℝ} {d : ℤ} (ha : Expands a B d) : 0 ≤ B := by
  obtain ⟨L,_,hL,_⟩ := ha; exact (cost_nonneg L).trans hL

end Expands

theorem expand_symH {f : Ser} {B : ℝ} {d : ℤ} (hf : Expands f B d) :
    Expands (symH f) (B/16) (d-1) := by
  have h1 := Expands.gen_h.mul hf
  have h2 := hf.mul Expands.gen_h
  have h1' := h1.mono (B' := (1/16)*B) (d' := d-1) le_rfl (by omega)
  have h2' := h2.mono (B' := B*(1/16)) (d' := d-1) le_rfl (by omega)
  unfold symH
  refine ((h1'.add h2').smul (1/2)).mono ?_ le_rfl
  rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  ring_nf; rfl

theorem expand_U {w : Ser} {B : ℝ} (hw : Expands w B 1) :
    Expands (upsilon w) ((1+2*B)/16) 0 := by
  unfold upsilon
  have h1 := hw.mul Expands.gen_h
  have h2 := Expands.gen_h.mul hw
  have h1' := h1.mono (d' := 0) le_rfl (by decide)
  have h2' := h2.mono (d' := 0) le_rfl (by decide)
  refine ((Expands.gen_y.add h1').add h2').mono ?_ le_rfl
  ring_nf; rfl

theorem expand_iterate (n : ℕ) :
    Expands (iterate n) (1-(1/2:ℝ)^n) 1 ∧ Expands (curvature (iterate n)) ((1/2:ℝ)^n) 2 := by
  induction n with
  | zero =>
    simp only [iterate, pow_zero, sub_self]
    constructor
    · exact Expands.zero 1
    · simpa [curvature] using Expands.gen_o
  | succ n ih =>
    obtain ⟨hw,hf⟩ := ih
    have hb : 0 ≤ (1/2:ℝ)^n := by positivity
    have hb' : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hΔ := expand_symH hf
    have hΔ' := hΔ.mono (d' := 1) le_rfl (by decide)
    have hu := expand_U hw
    rw [iterate]
    constructor
    · unfold correction
      refine (hw.add hΔ').mono ?_ le_rfl
      rw [pow_succ]; linarith
    · rw [update_curvature (ord_good (iterate_invariants n).2.2.1) (iterate_invariants n).1]
      unfold correction
      have h1 := (hu.mul hf).mono (d' := 2) le_rfl (by decide)
      have h2 := (hf.mul hu).mono (d' := 2) le_rfl (by decide)
      have h3 := (hΔ'.mul hΔ').mono (d' := 2) le_rfl (by decide)
      refine (((h1.add h2).smul (1/2)).add h3).mono ?_ le_rfl
      rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2), pow_succ]
      nlinarith [sq_nonneg ((1/2:ℝ)^n)]

theorem coeff_flatMap (a : Ser) (n : ℕ) : coeff n (flatMap a) = flatWord (coeff n a) := coeff_map _ _ _

@[simp] theorem flat_hh : flatMap hh = hh := by simp [flatMap, hh, flatWord]
@[simp] theorem flat_yy : flatMap yy = 0 := by simp [flatMap, yy, flatWord]
@[simp] theorem flat_oo : flatMap oo = 0 := by simp [flatMap, oo, flatWord]

theorem flat_smul (r : ℝ) (a : Ser) : flatMap (r • a) = r • flatMap a := by
  ext n; simp only [coeff_flatMap, PowerSeries.coeff_smul (R := ℝ), map_smul]

theorem flat_iterate (j : ℕ) : flatMap (iterate j) = 0 ∧ flatMap (curvature (iterate j)) = 0 := by
  induction j with
  | zero => simp [iterate, curvature]
  | succ j ih =>
    obtain ⟨hw,hf⟩ := ih
    rw [iterate]
    constructor
    · simp [correction, symH, flat_smul, map_add, map_mul, hw,hf]
    · rw [update_curvature (ord_good (iterate_invariants j).2.2.1) (iterate_invariants j).1]
      simp [correction,symH,flat_smul,map_add,map_mul,hf]

theorem flat_W : flatMap W = 0 := by
  ext n; simp only [coeff_flatMap, W, coeff_sLimit]
  simpa [coeff_flatMap] using congrArg (coeff n) (flat_iterate (n+1)).1

theorem flat_U : flatMap U = 0 := by simp [U, upsilon, flat_W]

theorem flat_V : flatMap V = 1 := by
  have h := congrArg flatMap V_fixed
  simpa [flat_U] using h

theorem flat_k : flatMap k = -hh := by
  unfold k symH
  rw [map_neg, flat_smul, map_add, map_mul, map_mul, flat_V, flat_hh, mul_one, one_mul]
  module

def Matches (n : ℕ) (a b : Ser) : Prop := ∀ i ≤ n, coeff i a = coeff i b

namespace Matches

theorem refl (n : ℕ) (a : Ser) : Matches n a a := by intro i hi; rfl

theorem add {n : ℕ} {a b c d : Ser} (h : Matches n a b) (h' : Matches n c d) : Matches n (a+c) (b+d) := by
  intro i hi; simp [h i hi, h' i hi]

theorem neg {n : ℕ} {a b : Ser} (h : Matches n a b) : Matches n (-a) (-b) := by
  intro i hi; simp [h i hi]

theorem smul {n : ℕ} {a b : Ser} (r : ℝ) (h : Matches n a b) : Matches n (r • a) (r • b) := by
  intro i hi; simp [h i hi]

theorem mul {n : ℕ} {a b c d : Ser} (h : Matches n a b) (h' : Matches n c d) : Matches n (a*c) (b*d) := by
  intro i hi; rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [h p.1 (by omega), h' p.2 (by omega)]

theorem pow {n : ℕ} {a b : Ser} (h : Matches n a b) (m : ℕ) : Matches n (a^m) (b^m) := by
  induction m with
  | zero => simp [Matches]
  | succ m ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem geom {n : ℕ} {a b : Ser} (h : Matches n a b) (m : ℕ) : Matches n (Ser.geom a m) (Ser.geom b m) := by
  induction m with
  | zero => simp [Ser.geom, Matches]
  | succ m ih => simp only [Ser.geom, Finset.sum_range_succ]; exact ih.add (h.pow m)

theorem symH {n : ℕ} {a b : Ser} (h : Matches n a b) : Matches n (Ser.symH a) (Ser.symH b) :=
  ((refl n hh).mul h |>.add (h.mul (refl n hh))).smul (1/2)

theorem upsilon {n : ℕ} {a b : Ser} (h : Matches n a b) : Matches n (Ser.upsilon a) (Ser.upsilon b) :=
  ((refl n yy).add (h.mul (refl n hh))).add ((refl n hh).mul h)

end Matches

theorem W_matches (n : ℕ) : Matches n W (iterate (n+1)) := by
  intro i hi; exact limit_coeff stable_iterate (by omega)

theorem V_matches (n : ℕ) : Matches n V (geom (upsilon (iterate (n+1))) (n+1)) := by
  intro i hi
  rw [V, limit_coeff (stable_geom U_ord) (show i < n+1 by omega)]
  exact ((W_matches n).upsilon.geom (n+1)) i hi

theorem k_matches (n : ℕ) : Matches n k (-symH (geom (upsilon (iterate (n+1))) (n+1))) :=
  (V_matches n).symH.neg

theorem expand_geom {u : Ser} (hu : Expands u (3/16) 0) (j : ℕ) : Expands (geom u j) 2 0 := by
  induction j with
  | zero => simpa [geom] using (Expands.zero 0).mono (B' := 2) (by norm_num) le_rfl
  | succ j ih =>
    have h : geom u (j+1) = 1 + u*geom u j := by
      unfold geom; rw [Finset.sum_range_succ']; simp only [pow_zero,pow_succ',Finset.mul_sum]; abel
    rw [h]
    exact (Expands.one.add ((hu.mul ih).mono (d' := 0) le_rfl (by decide))).mono (by norm_num) le_rfl

theorem expand_k_approx (n : ℕ) : Expands (-symH (geom (upsilon (iterate (n+1))) (n+1))) (1/8) (-1) := by
  have hu := expand_U (expand_iterate (n+1)).1
  have hu' := hu.mono (B' := 3/16) (by nlinarith [show 0 ≤ (1/2:ℝ)^(n+1) by positivity]) le_rfl
  have h := expand_symH (expand_geom hu' (n+1))
  have hn := h.smul (-1)
  refine (show Expands (-symH (geom (upsilon (iterate (n+1))) (n+1))) (|(-1:ℝ)| * (2/16)) (-1) by
    simpa using hn).mono (by norm_num) le_rfl

theorem equiv_wordOf (u : FreeMonoid Letter) : FreeAlgebra.equivMonoidAlgebraFreeMonoid (wordOf u) =
    MonoidAlgebra.single u (1 : ℝ) := by
  refine FreeMonoid.inductionOn' u ?_ ?_
  · rw [wordOf_one,map_one]; rfl
  · intro l u ih
    rw [wordOf_mul,wordOf_of,map_mul,ih]
    simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid,gen,MonoidAlgebra.single_mul_single]

theorem mass_nonneg (f : FreeMonoid Letter →₀ ℝ) : 0 ≤ mass f := by
  unfold mass Finsupp.sum; positivity

theorem mass_zero : mass 0 = 0 := by simp [mass]

theorem mass_single (u : FreeMonoid Letter) (c : ℝ) : mass (Finsupp.single u c) = |c| := by
  simp [mass,Finsupp.sum_single_index]

theorem mass_add (f g : FreeMonoid Letter →₀ ℝ) : mass (f+g) ≤ mass f + mass g := by
  classical
  unfold mass
  rw [Finsupp.sum_of_support_subset (s:=f.support∪g.support) (hs:=Finsupp.support_add) (h:=by simp),
      Finsupp.sum_of_support_subset (s:=f.support∪g.support) (hs:=Finset.subset_union_left) (h:=by simp),
      Finsupp.sum_of_support_subset (s:=f.support∪g.support) (hs:=Finset.subset_union_right) (h:=by simp),
      ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun u _ => abs_add_le (f u) (g u)

theorem layer_add (a b : Ser) (n : ℕ) : layer (a+b) n = layer a n + layer b n := by
  simp [layer]

theorem layer_zero (n : ℕ) : layer 0 n = 0 := by simp [layer]

theorem layer_term (n : ℕ) (q : ℝ × FreeMonoid Letter) :
    layer (q.1 • term q.2) n = if n = len q.2 then Finsupp.single q.2 q.1 else 0 := by
  simp only [layer, PowerSeries.coeff_smul (R:=ℝ), coeff_term]
  split_ifs <;> simp [equiv_wordOf,MonoidAlgebra.coeff_single]

theorem layer_eval_mass (L : Terms) (n : ℕ) : mass (layer (evalTerms L) n) * (1/16:ℝ)^n ≤ cost L := by
  induction L with
  | nil => simp [evalTerms,cost,layer_zero,mass_zero]
  | cons q L ih =>
    change mass (layer (q.1 • term q.2 + evalTerms L) n) * _ ≤ costTerm q + cost L
    rw [layer_add]
    have h : mass (layer (q.1 • term q.2) n) * (1/16:ℝ)^n ≤ costTerm q := by
      rw [layer_term]
      split_ifs with he
      · simp [mass_single,costTerm,he]
      · simpa [mass_zero] using costTerm_nonneg q
    calc mass (layer (q.1 • term q.2) n + layer (evalTerms L) n) * (1/16:ℝ)^n
        ≤ (mass (layer (q.1 • term q.2) n) + mass (layer (evalTerms L) n)) * (1/16:ℝ)^n :=
          mul_le_mul_of_nonneg_right (mass_add _ _) (by positivity)
      _ ≤ _ := by rw [add_mul]; exact add_le_add h ih

theorem layer_eval_shape {L : Terms} {d : ℤ} (h : ∀ q ∈ L, grade d q.2) (n : ℕ)
    (u : FreeMonoid Letter) (hu : u ∈ (layer (evalTerms L) n).support) : len u = n ∧ grade d u := by
  classical
  induction L with
  | nil => simp [evalTerms,layer_zero] at hu
  | cons q L ih =>
    change u ∈ (layer (q.1 • term q.2 + evalTerms L) n).support at hu
    rw [layer_add] at hu
    rcases Finset.mem_union.mp (Finsupp.support_add hu) with hu|hu
    · rw [layer_term] at hu
      split_ifs at hu with he
      · have hq : u = q.2 := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
        subst u; exact ⟨he.symm,h q (List.mem_cons_self ..)⟩
      · simp at hu
    · exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) hu

theorem Expands.layer_bound {a : Ser} {B : ℝ} {d : ℤ} (h : Expands a B d) (hB : B ≤ 1) (n : ℕ) :
    mass (layer a n) ≤ (16:ℝ)^n ∧ ∀ u ∈ (layer a n).support, len u = n ∧ grade d u := by
  obtain ⟨L,rfl,hL,hg⟩ := h
  have hm := (layer_eval_mass L n).trans (hL.trans hB)
  constructor
  · rw [one_div_pow] at hm
    have hp : 0 < (16:ℝ)^n := by positivity
    rwa [mul_one_div, div_le_iff₀ hp, one_mul] at hm
  · exact layer_eval_shape hg n

theorem W_bound : SeriesBound W 1 := by
  intro n
  have h := ((expand_iterate (n+1)).1).layer_bound (by linarith [show 0 ≤ (1/2:ℝ)^(n+1) by positivity]) n
  unfold layer at h ⊢
  rw [W_matches n n le_rfl]
  exact h

theorem k_bound : SeriesBound k (-1) := by
  intro n
  have h := (expand_k_approx n).layer_bound (by norm_num) n
  unfold layer at h ⊢
  rw [k_matches n n le_rfl]
  exact h

theorem list_length_counts (u : List Letter) : u.length = u.count .h + u.count .y + u.count .o := by
  induction u with
  | nil => simp
  | cons l u ih => cases l <;> simp [ih] <;> omega

theorem word_length_bound {u : FreeMonoid Letter} (h : grade 2 u) : u.toList.length ≤ 2*len u+2 := by
  have hl := list_length_counts u.toList
  unfold grade weight len cnt at *
  omega

theorem support_card_bound {a : Ser} {d : ℤ} (ha : SeriesBound a d) (hd : d ≤ 2) (n : ℕ) :
    (layer a n).support.card ≤ 4^(2*n+2) := by
  classical
  let S := (layer a n).support
  let enc : FreeMonoid Letter → Fin (2*n+2) → Option Letter := fun u i => u.toList[i.val]?
  have hL (u : FreeMonoid Letter) (hu : u ∈ S) : u.toList.length ≤ 2*n+2 := by
    obtain ⟨hl,hg⟩ := (ha n).2 u hu
    have hg' : grade 2 u := by unfold grade at *; omega
    simpa [hl] using word_length_bound hg'
  have hi : Set.InjOn enc S := by
    intro u hu v hv he
    have h1 := hL u hu
    have h2 := hL v hv
    change u.toList = v.toList
    apply List.ext_getElem?'
    intro i hi
    have hi' : i < 2*n+2 := by omega
    exact congrFun he ⟨i,hi'⟩
  have h := Finset.card_le_card_of_injOn enc (t := Finset.univ) (fun _ _ => Finset.mem_univ _) hi
  simpa [S, Fintype.card_pi, Fintype.card_option, Fintype.card_fin, show Fintype.card Letter = 3 by decide] using h

def ApproxBound (a : Ser) (B : ℝ) (d : ℤ) : Prop := ∀ n, ∃ b, Matches n a b ∧ Expands b B d

theorem approx_W : ApproxBound W 1 1 := by
  intro n
  exact ⟨iterate (n+1), W_matches n, (expand_iterate (n+1)).1.mono (by linarith [show 0≤(1/2:ℝ)^(n+1) by positivity]) le_rfl⟩

theorem approx_k : ApproxBound k (1/8) (-1) := by
  intro n
  exact ⟨_,k_matches n,expand_k_approx n⟩

theorem ApproxBound.add {a b : Ser} {B C : ℝ} {d : ℤ} (ha : ApproxBound a B d) (hb : ApproxBound b C d) :
    ApproxBound (a+b) (B+C) d := by
  intro n
  obtain ⟨a',ha',hA⟩ := ha n
  obtain ⟨b',hb',hB⟩ := hb n
  exact ⟨a'+b',ha'.add hb',hA.add hB⟩

theorem ApproxBound.mul {a b : Ser} {B C : ℝ} {d e : ℤ} (ha : ApproxBound a B d) (hb : ApproxBound b C e) :
    ApproxBound (a*b) (B*C) (d+e) := by
  intro n
  obtain ⟨a',ha',hA⟩ := ha n
  obtain ⟨b',hb',hB⟩ := hb n
  exact ⟨a'*b',ha'.mul hb',hA.mul hB⟩

theorem ApproxBound.bound {a : Ser} {B : ℝ} {d : ℤ} (h : ApproxBound a B d) (hB : B ≤ 1) : SeriesBound a d := by
  intro n
  obtain ⟨b,hb,hb'⟩ := h n
  have he : layer a n = layer b n := by unfold layer; rw [hb n le_rfl]
  rw [he]
  exact hb'.layer_bound hB n

theorem W_mul_W_bound : SeriesBound (W*W) 2 := by simpa using (approx_W.mul approx_W).bound (by norm_num)

theorem W_mul_k_bound : SeriesBound (W*k) 0 := by simpa using (approx_W.mul approx_k).bound (by norm_num)

theorem k_mul_W_bound : SeriesBound (k*W) 0 := by simpa using (approx_k.mul approx_W).bound (by norm_num)

theorem Wk_kW_bound : SeriesBound (W*k+k*W) 0 := by
  have h1 : ApproxBound (W*k) (1/8) 0 := by simpa using approx_W.mul approx_k
  have h2 : ApproxBound (k*W) (1/8) 0 := by simpa using approx_k.mul approx_W
  exact (h1.add h2).bound (by norm_num)

theorem bound_neg {a : Ser} {d : ℤ} (h : SeriesBound a d) : SeriesBound (-a) d := by
  intro n
  have he : layer (-a) n = -layer a n := by simp [layer]
  rw [he]
  have hmass : mass (-layer a n) = mass (layer a n) := by simp [mass,Finsupp.sum_neg_index]
  rw [hmass,Finsupp.support_neg]
  exact h n

theorem bound_const_one : SeriesBound 1 0 := Expands.one.layer_bound le_rfl

theorem bound_const_oo : SeriesBound oo 2 := Expands.gen_o.layer_bound le_rfl

theorem DW_bound : SeriesBound (D W) 2 := by
  intro n
  have he : D W = -oo - W*W := by
    calc _ = D W - curvature W := by rw [curvature_W,sub_zero]
      _ = _ := by unfold curvature; abel
  rcases n with _ | n
  · have h0 : layer (D W) 0 = layer (-oo) 0 := by
      unfold layer; rw [he,map_sub,ord_mul W_ord W_ord 0 (by decide),sub_zero,map_neg]
    rw [h0]; exact (bound_neg bound_const_oo) 0
  · have h0 : layer (D W) (n+1) = layer (-(W*W)) (n+1) := by
      unfold layer; rw [he,map_sub,map_neg,oo,coeff_C]; simp
    rw [h0]; exact (bound_neg W_mul_W_bound) (n+1)

theorem Dk_bound : SeriesBound (D k) 0 := by
  intro n
  have he : D k = 1 - (W*k+k*W) := by
    calc D k = D k - (D k+W*k+k*W) + 1 := by rw [correction_identities.2]; abel
      _ = _ := by abel
  rcases n with _ | n
  · have h0 : layer (D k) 0 = layer 1 0 := by
      unfold layer; rw [he,map_sub,ord_add (ord_mul W_ord k_ord) (ord_mul k_ord W_ord) 0 (by decide),sub_zero]
    rw [h0]; exact bound_const_one 0
  · have h0 : layer (D k) (n+1) = layer (-(W*k+k*W)) (n+1) := by
      unfold layer; rw [he,map_sub,map_neg,coeff_one]; simp
    rw [h0]; exact (bound_neg Wk_kW_bound) (n+1)

end Ser

section DefectAlgebra

open Ser

variable {A : Type*} [Ring A]

def multiplicationError (ev : Ser →+ A) (u v : Ser) : A := ev u * ev v - ev (u*v)

def oddCommutationError (ev : Ser →+ A) (d : A) (u : Ser) : A := d*ev u + ev u*d - ev (D u)

theorem defectIdentities (ev : Ser →+ A) (d P : A) (hO : ev oo = d*d) (hP : ev 1 = P) :
    (d+ev W)*(d+ev W) = oddCommutationError ev d W + multiplicationError ev W W ∧
    (d+ev W)*ev k + ev k*(d+ev W)-P =
      oddCommutationError ev d k + multiplicationError ev W k + multiplicationError ev k W := by
  have hW := congrArg ev correction_identities.1
  have hk := congrArg ev correction_identities.2
  simp only [map_add,map_zero,hO] at hW
  simp only [map_add,hP] at hk
  unfold oddCommutationError multiplicationError
  constructor
  · calc (d+ev W)*(d+ev W) = d*d + d*ev W + ev W*d + ev W*ev W := by noncomm_ring
      _ = d*d + d*ev W + ev W*d + ev W*ev W - (d*d + ev (D W) + ev (W*W)) := by rw [hW,sub_zero]
      _ = _ := by noncomm_ring
  · calc (d+ev W)*ev k+ev k*(d+ev W)-P = d*ev k + ev k*d + ev W*ev k + ev k*ev W - P := by noncomm_ring
      _ = _ := by rw [← hk]; noncomm_ring

theorem defect_decomposition (ev : Ser →+ A) (d P : A) (Ix Iy : TwoSidedIdeal A)
    (hO : ev oo = d*d) (hP : ev 1 = P)
    (hWW : multiplicationError ev W W ∈ Ix ⊔ Iy)
    (hWk : multiplicationError ev W k ∈ Ix ⊔ Iy)
    (hkW : multiplicationError ev k W ∈ Ix ⊔ Iy)
    (hWd : oddCommutationError ev d W ∈ Ix ⊔ Iy)
    (hkd : oddCommutationError ev d k ∈ Ix ⊔ Iy) :
    (∃ ex ∈ Ix, ∃ ey ∈ Iy, ex+ey = (d+ev W)*(d+ev W)) ∧
    (∃ ex ∈ Ix, ∃ ey ∈ Iy, ex+ey = (d+ev W)*ev k + ev k*(d+ev W)-P) := by
  obtain ⟨h1,h2⟩ := defectIdentities ev d P hO hP
  constructor
  · rw [h1,← TwoSidedIdeal.mem_sup]
    exact (Ix⊔Iy).add_mem hWd hWW
  · rw [h2,← TwoSidedIdeal.mem_sup]
    exact (Ix⊔Iy).add_mem ((Ix⊔Iy).add_mem hkd hWk) hkW

end DefectAlgebra

section AlgebraicContraction

variable {A : Type*} [Ring A]

theorem normalizeContraction (d h : A) (hd : d*d = 0) (hc : d*h+h*d = 1) :
    d*h*d = d ∧ d*h*h*d = 0 ∧ (d+h*d*h)*(d+h*d*h) = 1 := by
  have h1 : d*h*d = d := by
    calc d*h*d = (d*h+h*d)*d - h*(d*d) := by noncomm_ring
      _ = d := by rw [hc,hd]; simp
  have h2 : d*h*h*d = 0 := by
    calc d*h*h*d = (d*h+h*d)*(h*d) - h*(d*h*d) := by noncomm_ring
      _ = 0 := by rw [hc,h1]; simp
  refine ⟨h1,h2,?_⟩
  calc (d+h*d*h)*(d+h*d*h) = d*d + (d*h*d)*h + h*(d*h*d) + h*(d*h*h*d)*h := by noncomm_ring
    _ = 1 := by rw [hd,h1,h2]; simpa using hc

theorem normalizeContractionCorner (d h e : A) (hd : d*d = 0) (hc : d*h+h*d = e)
    (hed : e*d = d) (heh : e*h = h) :
    d*h*d = d ∧ d*h*h*d = 0 ∧ (d+h*d*h)*(d+h*d*h) = e := by
  have h1 : d*h*d = d := by
    calc d*h*d = (d*h+h*d)*d - h*(d*d) := by noncomm_ring
      _ = d := by rw [hc,hd,hed]; simp
  have h2 : d*h*h*d = 0 := by
    calc d*h*h*d = (d*h+h*d)*(h*d) - h*(d*h*d) := by noncomm_ring
      _ = 0 := by rw [hc,h1,← mul_assoc,heh]; simp
  refine ⟨h1,h2,?_⟩
  calc (d+h*d*h)*(d+h*d*h) = d*d + (d*h*d)*h + h*(d*h*d) + h*(d*h*h*d)*h := by noncomm_ring
    _ = e := by rw [hd,h1,h2]; simpa using hc

theorem flatContraction [Algebra ℝ A] (d hx hy Rx Ry R P : A)
    (hd : d*d = 0) (hP : P*P = P) (hR : R = Ry*Rx) (hR2 : R*R = R)
    (hdP : d*P = d) (hPd : P*d = d) (hPR : P*R = R) (hRP : R*P = R)
    (hdR : d*R = 0) (hRd : R*d = 0)
    (hx' : d*hx+hx*d = P-Rx) (hy' : d*hy+hy*d = P-Ry)
    (hRx : Rx*d = d*Rx) (hRy : Ry*d = d*Ry) (hRyP : Ry*P = Ry) (hPRx : P*Rx = Rx) :
    let H := (P-R)*((1/2:ℝ) • (hx+hy+Ry*hx+hy*Rx))*(P-R)
    let Q := d+H*d*H
    d*H+H*d = P-R ∧ H*R = 0 ∧ R*H = 0 ∧ Q*Q = P-R ∧ Q*R = 0 := by
  dsimp
  let e := P-R
  let a := hy+Ry*hx
  let b := hx+hy*Rx
  let M := (1/2:ℝ) • (a+b)
  let H := e*M*e
  have hM : M = (1/2:ℝ) • (hx+hy+Ry*hx+hy*Rx) := by unfold M a b; congr 1; abel
  rw [← hM]
  change d*H+H*d = e ∧ H*R = 0 ∧ R*H = 0 ∧ (d+H*d*H)*(d+H*d*H) = e ∧ (d+H*d*H)*R = 0
  have hA : d*a+a*d = e := by
    unfold a e
    calc _ = (d*hy+hy*d) + (d*Ry)*hx + Ry*(hx*d) := by noncomm_ring
      _ = (d*hy+hy*d) + Ry*(d*hx+hx*d) := by rw [← hRy]; noncomm_ring
      _ = P-R := by rw [hy',hx',mul_sub,hRyP,← hR]; noncomm_ring
  have hB : d*b+b*d = e := by
    unfold b e
    calc _ = (d*hx+hx*d)+(d*hy)*Rx+hy*(Rx*d) := by noncomm_ring
      _ = (d*hx+hx*d)+(d*hy+hy*d)*Rx := by rw [hRx]; noncomm_ring
      _ = P-R := by rw [hx',hy',sub_mul,hPRx,← hR]; noncomm_ring
  have hC : d*M+M*d = e := by
    unfold M
    calc _ = (1/2:ℝ) • ((d*a+a*d)+(d*b+b*d)) := by
          simp only [mul_smul_comm,smul_mul_assoc,smul_add,add_mul,mul_add]; abel
      _ = e := by rw [hA,hB]; module
  have hE : e*e = e := by unfold e; rw [sub_mul,mul_sub,mul_sub,hP,hPR,hRP,hR2]; noncomm_ring
  have hde : d*e = d := by unfold e; rw [mul_sub,hdP,hdR,sub_zero]
  have hed : e*d = d := by unfold e; rw [sub_mul,hPd,hRd,sub_zero]
  have heR : e*R = 0 := by unfold e; rw [sub_mul,hPR,hR2,sub_self]
  have hRe : R*e = 0 := by unfold e; rw [mul_sub,hRP,hR2,sub_self]
  have hHR : H*R = 0 := by unfold H; rw [mul_assoc,heR,mul_zero]
  have hRH : R*H = 0 := by unfold H; rw [← mul_assoc,← mul_assoc,hRe,zero_mul,zero_mul]
  have heH : e*H = H := by unfold H; rw [← mul_assoc,← mul_assoc,hE]
  have hc : d*H+H*d = e := by
    unfold H
    calc _ = (d*e)*M*e + e*M*(e*d) := by noncomm_ring
      _ = (e*d)*M*e + e*M*(d*e) := by rw [hde,hed]
      _ = e*(d*M+M*d)*e := by noncomm_ring
      _ = e := by rw [hC,hE,hE]
  refine ⟨hc,hHR,hRH,(normalizeContractionCorner d H e hd hc hed heH).2.2,?_⟩
  rw [add_mul,hdR,mul_assoc (H*d),hHR,mul_zero,add_zero]

theorem contractionModuloTimeIdeal [Algebra ℝ A] (I : TwoSidedIdeal A) (d hStar hx hy Rx Ry P : A)
    (hdI : d*d ∈ I) (hhI : d*hStar+hStar*d-P ∈ I) (hRx : Rx ∈ I) (hRy : Ry ∈ I)
    (hPd : P*d=d) (hPh : P*hStar=hStar) (hhP : hStar*P=hStar) :
    let R := Ry*Rx
    let h := (P-R)*(hStar+(1/2:ℝ) • (Ry*hx+hy*Rx))*(P-R)
    let Q := d+h*d*h
    P-Q*Q ∈ I := by
  let φ := I.ringCon.mkₐ ℝ
  have hmem (a : A) : a ∈ I ↔ φ a = 0 := by
    change a ∈ I ↔ I.ringCon.mk' a = 0
    rw [← TwoSidedIdeal.mem_ker,TwoSidedIdeal.ker_ringCon_mk']
  have hd := (hmem _).mp hdI
  have hh := (hmem _).mp hhI
  have hRx' := (hmem _).mp hRx
  have hRy' := (hmem _).mp hRy
  have hPd' := congrArg φ hPd
  have hPh' := congrArg φ hPh
  have hhP' := congrArg φ hhP
  simp only [map_mul,map_add,map_sub] at hd hh hPd' hPh' hhP'
  have h := normalizeContractionCorner (φ d) (φ hStar) (φ P) hd (sub_eq_zero.mp hh) hPd' hPh'
  dsimp
  apply (hmem _).mpr
  simp only [map_mul,map_add,map_sub,map_smul,hRx',hRy',zero_mul,mul_zero,sub_zero,add_zero,smul_zero,hPh',hhP',h.2.2,sub_self]

end AlgebraicContraction

section Cutoff

open MeasureTheory Filter Set
open scoped Topology Interval

theorem cutoff_smooth : ContDiff ℝ (⊤ : ℕ∞) cutoff := by
  unfold cutoff
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem sideCutoff_smooth : ContDiff ℝ (⊤ : ℕ∞) sideCutoff := by
  unfold sideCutoff
  exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem cutoff_one {t : ℝ} (ht : t ≤ 6) : cutoff t = 1 := Real.smoothTransition.one_of_one_le (by linarith)

theorem cutoff_zero {t : ℝ} (ht : 7 ≤ t) : cutoff t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)

theorem sideCutoff_zero {t : ℝ} (ht : t ≤ 2) : sideCutoff t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)

theorem sideCutoff_one {t : ℝ} (ht : 4 ≤ t) : sideCutoff t = 1 := Real.smoothTransition.one_of_one_le (by linarith)

theorem cutoff_deriv_zero_of_lt {t : ℝ} (ht : t < 6) : deriv cutoff t = 0 := by
  have h : cutoff =ᶠ[𝓝 t] (fun _ => (1:ℝ)) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact cutoff_one hs.le
  rw [h.deriv_eq,deriv_const]

theorem cutoff_deriv_zero_of_gt {t : ℝ} (ht : 7 < t) : deriv cutoff t = 0 := by
  have h : cutoff =ᶠ[𝓝 t] (fun _ => (0:ℝ)) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact cutoff_zero hs.le
  rw [h.deriv_eq,deriv_const]

def productRemainder (t s : ℝ) : ℝ := cutoff t * cutoff s - cutoff (t+s)

theorem productRemainder_lower {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (h : t+s < 6) : productRemainder t s = 0 := by
  unfold productRemainder
  rw [cutoff_one (by linarith : t ≤ 6), cutoff_one (by linarith : s ≤ 6), cutoff_one h.le]
  norm_num

theorem productRemainder_upper {t s : ℝ} (h : 14 < t+s) : productRemainder t s = 0 := by
  unfold productRemainder
  rw [cutoff_zero (by linarith : 7 ≤ t+s), sub_zero]
  by_cases ht : t ≥ 7
  · rw [cutoff_zero ht,zero_mul]
  · rw [cutoff_zero (by linarith : 7 ≤ s),mul_zero]

theorem time_split (f : ℝ → ℝ → ℝ) (hf : ∀ t s, t+s < 6 → f t s = 0) :
    ∃ fx fy : ℝ → ℝ → ℝ,
      (∀ t s, f t s = fx t s + fy t s) ∧
      (∀ t s, t < 2 → fx t s = 0) ∧ (∀ t s, s < 2 → fy t s = 0) := by
  refine ⟨fun t s => sideCutoff t * f t s, fun t s => (1-sideCutoff t)*f t s, ?_, ?_, ?_⟩
  · intro t s; ring
  · intro t s ht; change sideCutoff t * f t s = 0; rw [sideCutoff_zero ht.le,zero_mul]
  · intro t s hs
    change (1-sideCutoff t) * f t s = 0
    by_cases ht : 4 ≤ t
    · rw [sideCutoff_one ht,sub_self,zero_mul]
    · rw [hf t s (by linarith),mul_zero]

theorem derivative_time_split : ∃ fx fy : ℝ → ℝ → ℝ,
    (∀ t s, deriv cutoff (t+s) = fx t s + fy t s) ∧
    (∀ t s, t < 2 → fx t s = 0) ∧ (∀ t s, s < 2 → fy t s = 0) :=
  time_split (fun t s => deriv cutoff (t+s)) (fun _ _ h => cutoff_deriv_zero_of_lt h)

theorem product_time_split (tx ty sx sy : ℝ) (htx : 0 ≤ tx) (hty : 0 ≤ ty) (hsx : 0 ≤ sx) (hsy : 0 ≤ sy) :
    let r := productRemainder (tx+ty) (sx+sy)
    let rx := sideCutoff (tx+sx)*r
    let ry := (1-sideCutoff (tx+sx))*r
    r = rx+ry ∧ (tx+sx < 2 → rx = 0) ∧ (ty+sy < 2 → ry = 0) := by
  dsimp
  refine ⟨by ring, ?_, ?_⟩
  · intro hx; rw [sideCutoff_zero hx.le,zero_mul]
  · intro hy
    by_cases hx : 4 ≤ tx+sx
    · rw [sideCutoff_one hx,sub_self,zero_mul]
    · rw [productRemainder_lower (by linarith) (by linarith) (by linarith),mul_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem cutoff_integration_by_parts (f : ℝ → E) (hf : ContDiff ℝ 1 f) (s : ℝ) (hs : 0 ≤ s) :
    (∫ u in (0:ℝ)..7, cutoff (s+u) • deriv f u) =
      -(cutoff s • f 0) - ∫ u in (0:ℝ)..7, deriv cutoff (s+u) • f u := by
  have hu (u : ℝ) : HasDerivAt (fun v => cutoff (s+v)) (deriv cutoff (s+u)) u := by
    have h := ((cutoff_smooth.differentiable (by simp)) (s+u)).hasDerivAt.comp u ((hasDerivAt_id u).const_add s)
    simpa [Function.comp_def] using h
  have hv (u : ℝ) : HasDerivAt f (deriv f u) u := ((hf.differentiable (by simp)) u).hasDerivAt
  have hdu : Continuous (fun u => deriv cutoff (s+u)) := by
    exact (cutoff_smooth.continuous_deriv (by simp)).comp (continuous_const.add continuous_id)
  have hdv : Continuous (deriv f) := hf.continuous_deriv (by simp)
  rw [intervalIntegral.integral_smul_deriv_eq_deriv_smul (fun u _ => hu u) (fun u _ => hv u)
    (hdu.intervalIntegrable _ _) (hdv.intervalIntegrable _ _), cutoff_zero (by linarith : 7 ≤ s+7), zero_smul, add_zero, zero_sub]

end Cutoff

end Novikov.Formal
