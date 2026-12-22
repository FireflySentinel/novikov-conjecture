module

public import Novikov.WallSurgery.Tori.Laurent.LagrangianSplit

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori.EvenResidue

open _root_.Novikov.Wall
open Matrix
open scoped Matrix

variable {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

local notation "A" => LaurentCoeff n

local notation "R" => LaurentCoeff (n + 1)

def tr (N : ℤ) (x : ι → R) : ι → R := fun i => truncGE n N (x i)

omit [Fintype ι] in
theorem coef_tr (N j : ℤ) (x : ι → R) (i : ι) :
    coef n j (tr N x i) = if N ≤ j then coef n j (x i) else 0 :=
  coef_truncGE N j (x i)

omit [Fintype ι] in
theorem degGE_tr (N : ℤ) (x : ι → R) : HasDegreeGE N (tr N x) := fun i j hj => by
  rw [coef_tr, ite_eq_right (by omega)]

omit [Fintype ι] in
theorem degLT_sub_tr (N : ℤ) (x : ι → R) : HasDegreeLT N (x - tr N x) := fun i j hj => by
  rw [Pi.sub_apply, map_sub, coef_tr, ite_eq_left hj, sub_self]

omit [Fintype ι] in
theorem tr_of_degGE {N : ℤ} {x : ι → R} (h : HasDegreeGE N x) : tr N x = x :=
  funext fun i => laurent_ext fun j => by
    rw [coef_tr]
    split_ifs with hj
    · rfl
    · exact (h i j (by omega)).symm

omit [Fintype ι] in
theorem tr_of_degLT {N : ℤ} {x : ι → R} (h : HasDegreeLT N x) : tr N x = 0 :=
  funext fun i => laurent_ext fun j => by
    rw [coef_tr, Pi.zero_apply, map_zero]
    split_ifs with hj
    · exact h i j hj
    · rfl

omit [Fintype ι] in
theorem tr_add (N : ℤ) (x y : ι → R) : tr N (x + y) = tr N x + tr N y :=
  funext fun i => map_add (truncGE n N) (x i) (y i)

omit [Fintype ι] in
theorem tr_sub (N : ℤ) (x y : ι → R) : tr N (x - y) = tr N x - tr N y :=
  funext fun i => map_sub (truncGE n N) (x i) (y i)

omit [Fintype ι] in
theorem tr_smul (N : ℤ) (c : A) (x : ι → R) : tr N (incl n c • x) = incl n c • tr N x :=
  funext fun i => laurent_ext fun j => by
    rw [coef_tr, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, coef_incl_mul,
      coef_incl_mul, coef_tr]
    split_ifs
    · rfl
    · rw [mul_zero]

omit [Fintype ι] in
theorem degGE_add {N : ℤ} {x y : ι → R} (hx : HasDegreeGE N x) (hy : HasDegreeGE N y) :
    HasDegreeGE N (x + y) := fun i j hj => by
  rw [Pi.add_apply, map_add, hx i j hj, hy i j hj, add_zero]

omit [Fintype ι] in
theorem degGE_sub {N : ℤ} {x y : ι → R} (hx : HasDegreeGE N x) (hy : HasDegreeGE N y) :
    HasDegreeGE N (x - y) := fun i j hj => by
  rw [Pi.sub_apply, map_sub, hx i j hj, hy i j hj, sub_zero]

omit [Fintype ι] in
theorem degLT_add {N : ℤ} {x y : ι → R} (hx : HasDegreeLT N x) (hy : HasDegreeLT N y) :
    HasDegreeLT N (x + y) := fun i j hj => by
  rw [Pi.add_apply, map_add, hx i j hj, hy i j hj, add_zero]

omit [Fintype ι] in
theorem degLT_sub {N : ℤ} {x y : ι → R} (hx : HasDegreeLT N x) (hy : HasDegreeLT N y) :
    HasDegreeLT N (x - y) := fun i j hj => by
  rw [Pi.sub_apply, map_sub, hx i j hj, hy i j hj, sub_zero]

omit [Fintype ι] in
theorem degGE_mono {M N : ℤ} {x : ι → R} (h : HasDegreeGE N x) (hMN : M ≤ N) :
    HasDegreeGE M x := fun i j hj => h i j (by omega)

omit [Fintype ι] in
theorem degLT_mono {M N : ℤ} {x : ι → R} (h : HasDegreeLT N x) (hMN : N ≤ M) :
    HasDegreeLT M x := fun i j hj => h i j (by omega)

omit [Fintype ι] in
theorem degGE_smul {N : ℤ} {x : ι → R} (h : HasDegreeGE N x) (c : A) :
    HasDegreeGE N (incl n c • x) := fun i j hj => by
  rw [Pi.smul_apply, smul_eq_mul, coef_incl_mul, h i j hj, mul_zero]

omit [Fintype ι] in
theorem degLT_smul {N : ℤ} {x : ι → R} (h : HasDegreeLT N x) (c : A) :
    HasDegreeLT N (incl n c • x) := fun i j hj => by
  rw [Pi.smul_apply, smul_eq_mul, coef_incl_mul, h i j hj, mul_zero]

omit [Fintype ι] in
theorem degGE_zMon_smul {N : ℤ} {x : ι → R} (h : HasDegreeGE N x) (m : ℤ) :
    HasDegreeGE (N + m) (zMon n m • x) := fun i j hj => by
  rw [Pi.smul_apply, smul_eq_mul, coef_zMon_mul]
  exact h i _ (by omega)

omit [Fintype ι] in
theorem degLT_zMon_smul {N : ℤ} {x : ι → R} (h : HasDegreeLT N x) (m : ℤ) :
    HasDegreeLT (N + m) (zMon n m • x) := fun i j hj => by
  rw [Pi.smul_apply, smul_eq_mul, coef_zMon_mul]
  exact h i _ (by omega)

def Bounded (m : ℤ) {α β : Type*} (M : Matrix α β (LaurentCoeff (n + 1))) : Prop :=
  ∀ i j d, coef n d (M i j) ≠ 0 → -m ≤ d ∧ d ≤ m

omit [Fintype ι] [Fintype κ] in
theorem Bounded.mono {m m' : ℤ} {M : Matrix ι κ R} (h : Bounded m M) (hm : m ≤ m') :
    Bounded m' M := fun i j d hd => by
  have := h i j d hd
  omega

omit [Fintype ι] [Fintype κ] in
theorem Bounded.conjTranspose {m : ℤ} {M : Matrix ι κ R} (h : Bounded m M) : Bounded m Mᴴ := by
  intro i j d hd
  rw [conjTranspose_apply, coef_star] at hd
  have := h j i (-d) fun e => hd (by rw [e, star_zero])
  omega

theorem exists_bounded (M : Matrix ι κ R) : ∃ m : ℕ, Bounded (m : ℤ) M := by
  classical
  refine ⟨Finset.univ.sup fun p : ι × κ => (zSupport (M p.1 p.2)).sup Int.natAbs,
    fun i j d hd => ?_⟩
  have h₁ : d.natAbs ≤ (zSupport (M i j)).sup Int.natAbs :=
    Finset.le_sup (f := Int.natAbs) (mem_zSupport_of_coef_ne_zero hd)
  have h₂ := Finset.le_sup (f := fun p : ι × κ => (zSupport (M p.1 p.2)).sup Int.natAbs)
    (Finset.mem_univ (i, j))
  dsimp only at h₂
  omega

omit [Fintype ι] in
theorem coef_mulVec_eq_zero {M : Matrix ι κ R} {x : κ → R} {d : ℤ} {i : ι}
    (h : ∀ j e, coef n (d - e) (M i j) ≠ 0 → coef n e (x j) = 0) :
    coef n d ((M *ᵥ x) i) = 0 := by
  change coef n d (∑ j, M i j * x j) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [coef_mul d (M i j) (x j) subset_rfl]
  refine Finset.sum_eq_zero fun e _ => ?_
  by_cases he : coef n (d - e) (M i j) = 0
  · rw [he, zero_mul]
  · rw [h j e he, mul_zero]

omit [Fintype ι] in
theorem degGE_mulVec {m a : ℤ} {M : Matrix ι κ R} {x : κ → R} (hM : Bounded m M)
    (hx : HasDegreeGE a x) {b : ℤ} (hb : b + m ≤ a) : HasDegreeGE b (M *ᵥ x) := fun i d hd =>
  coef_mulVec_eq_zero fun j e he => hx j e (by
    have := hM i j _ he
    omega)

omit [Fintype ι] in
theorem degLT_mulVec {m a : ℤ} {M : Matrix ι κ R} {x : κ → R} (hM : Bounded m M)
    (hx : HasDegreeLT a x) {b : ℤ} (hb : a + m ≤ b) : HasDegreeLT b (M *ᵥ x) := fun i d hd =>
  coef_mulVec_eq_zero fun j e he => hx j e (by
    have := hM i j _ he
    omega)

theorem coef_zero_dot_eq_zero {a : ℤ} {u v : ι → R}
    (h : (HasDegreeLT a u ∧ HasDegreeGE a v) ∨ (HasDegreeGE a u ∧ HasDegreeLT a v)) :
    coef n 0 (star u ⬝ᵥ v) = 0 := by
  change coef n 0 (∑ i, star (u i) * v i) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [coef_mul 0 (star (u i)) (v i) subset_rfl]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [coef_star, zero_sub, neg_neg]
  rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · by_cases he : a ≤ e
    · rw [hu i e he, star_zero, zero_mul]
    · rw [hv i e (by omega), mul_zero]
  · by_cases he : a ≤ e
    · rw [hv i e he, mul_zero]
    · rw [hu i e (by omega), star_zero, zero_mul]

def poly (N : ℕ) (a : ι × Fin N → A) : ι → R := fun i =>
  ∑ j : Fin N, zMon n (j : ℤ) * incl n (a (i, j))

def coords (N : ℕ) (x : ι → R) : ι × Fin N → A := fun p => coef n (p.2 : ℤ) (x p.1)

omit [Fintype ι] in
theorem coords_add (N : ℕ) (x y : ι → R) : coords N (x + y) = coords N x + coords N y :=
  funext fun p => map_add (coef n _) (x p.1) (y p.1)

omit [Fintype ι] in
theorem coords_sub (N : ℕ) (x y : ι → R) : coords N (x - y) = coords N x - coords N y :=
  funext fun p => map_sub (coef n _) (x p.1) (y p.1)

omit [Fintype ι] in
theorem coords_zero (N : ℕ) : coords N (0 : ι → R) = 0 :=
  funext fun _ => map_zero (coef n _)

omit [Fintype ι] in
theorem coords_smul (N : ℕ) (c : A) (x : ι → R) : coords N (incl n c • x) = c • coords N x :=
  funext fun p => coef_incl_mul _ c (x p.1)

omit [Fintype ι] in
theorem poly_add (N : ℕ) (a b : ι × Fin N → A) : poly N (a + b) = poly N a + poly N b :=
  funext fun i => by
    simp only [poly, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]

omit [Fintype ι] in
theorem poly_smul (N : ℕ) (c : A) (a : ι × Fin N → A) : poly N (c • a) = incl n c • poly N a :=
  funext fun i => by
    simp only [poly, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_left_comm]

omit [Fintype ι] in
theorem coef_poly (N : ℕ) (a : ι × Fin N → A) (i : ι) (d : ℤ) :
    coef n d (poly N a i) = ∑ j : Fin N, if d = (j : ℤ) then a (i, j) else 0 := by
  rw [poly, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coef_zMon_mul, coef_incl]
  exact if_congr sub_eq_zero rfl rfl

omit [Fintype ι] in
theorem degGE_poly (N : ℕ) (a : ι × Fin N → A) : HasDegreeGE 0 (poly N a) := fun i d hd => by
  rw [coef_poly]
  exact Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)

omit [Fintype ι] in
theorem degLT_poly (N : ℕ) (a : ι × Fin N → A) : HasDegreeLT (N : ℤ) (poly N a) :=
  fun i d hd => by
    rw [coef_poly]
    refine Finset.sum_eq_zero fun j _ => ite_eq_right ?_
    have := j.isLt
    omega

omit [Fintype ι] in
theorem coords_poly (N : ℕ) (a : ι × Fin N → A) : coords N (poly N a) = a := by
  funext p
  rw [coords, coef_poly, Finset.sum_eq_single p.2]
  · rw [ite_eq_left rfl]
  · intro j _ hj
    exact ite_eq_right fun e => hj (Fin.ext (by omega))
  · exact fun h => absurd (Finset.mem_univ _) h

omit [Fintype ι] in
theorem poly_coords (N : ℕ) (x : ι → R) : poly N (coords N x) = tr 0 x - tr (N : ℤ) x := by
  funext i
  refine laurent_ext fun d => ?_
  rw [Pi.sub_apply, map_sub, coef_tr, coef_tr, coef_poly]
  by_cases h : 0 ≤ d ∧ d < (N : ℤ)
  · rw [ite_eq_left h.1, ite_eq_right (by omega), sub_zero,
      Finset.sum_eq_single (⟨d.toNat, by omega⟩ : Fin N)]
    · rw [ite_eq_left (by simp; omega)]
      change coef n ((d.toNat : ℕ) : ℤ) (x i) = _
      rw [Int.toNat_of_nonneg h.1]
    · intro j _ hj
      refine ite_eq_right fun e => hj (Fin.ext ?_)
      simp
      omega
    · exact fun h => absurd (Finset.mem_univ _) h
  · have h0 : ∑ j : Fin N, (if d = (j : ℤ) then coords N x (i, j) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => ite_eq_right fun e => by
        have := j.isLt
        omega
    rw [h0]
    by_cases h1 : 0 ≤ d
    · rw [ite_eq_left h1, ite_eq_left (by omega), sub_self]
    · rw [ite_eq_right h1, ite_eq_right (by omega), sub_zero]

omit [Fintype ι] in
theorem poly_coords_of_deg {N : ℕ} {x : ι → R} (h0 : HasDegreeGE 0 x)
    (hN : HasDegreeLT (N : ℤ) x) : poly N (coords N x) = x := by
  rw [poly_coords, tr_of_degGE h0, tr_of_degLT hN, sub_zero]

omit [Fintype ι] in
theorem coords_eq_of_degGE {N : ℕ} {x y : ι → R} (h : HasDegreeGE (N : ℤ) (x - y)) :
    coords N x = coords N y := by
  refine sub_eq_zero.1 ?_
  rw [← coords_sub]
  funext p
  exact h p.1 _ (by have := p.2.isLt; omega)

theorem dot_coords (N : ℕ) (a : ι × Fin N → A) (x : ι → R) :
    star a ⬝ᵥ coords N x = coef n 0 (star (poly N a) ⬝ᵥ x) := by
  change ∑ p : ι × Fin N, star (a p) * coef n (p.2 : ℤ) (x p.1) =
    coef n 0 (∑ i, star (poly N a i) * x i)
  rw [Fintype.sum_prod_type, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [poly, star_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [star_mul', star_zMon, ← incl_star, mul_assoc, coef_zMon_mul, zero_sub, neg_neg,
    coef_incl_mul]

theorem coords_dot (N : ℕ) (x : ι → R) (b : ι × Fin N → A) :
    star (coords N x) ⬝ᵥ b = coef n 0 (star x ⬝ᵥ poly N b) := by
  have h₁ : star (coords N x) ⬝ᵥ b = star (star b ⬝ᵥ coords N x) := star_dotProduct _ _
  have h₂ : star x ⬝ᵥ poly N b = star (star (poly N b) ⬝ᵥ x) := star_dotProduct _ _
  rw [h₁, dot_coords, h₂, coef_star, neg_zero]

end Novikov.WallSurgery.Tori.EvenResidue
