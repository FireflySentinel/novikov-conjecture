module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.Tactic.LinearCombination
public import Novikov.QuadraticForms.Indefinite

@[expose] public section

namespace Novikov.HomotopySphere.EvenSurgery

open Submodule Module

universe u

variable {H : Type u} [AddCommGroup H]

structure HyperbolicBasis (B : LinearMap.BilinForm ℤ H) (ι : Type*) [DecidableEq ι] where
  lam : ι → H
  mu : ι → H
  lam_lam : ∀ i j, B (lam i) (lam j) = 0
  lam_mu : ∀ i j, B (lam i) (mu j) = if i = j then 1 else 0
  span_eq_top : span ℤ (Set.range lam ∪ Set.range mu) = ⊤

structure SymplecticBasis (B : LinearMap.BilinForm ℤ H) (ι : Type*) [DecidableEq ι]
    extends HyperbolicBasis B ι where
  mu_mu : ∀ i j, B (mu i) (mu j) = 0

structure IsotropicSplitting (B : LinearMap.BilinForm ℤ H) (ε : ℤ) where
  lam : H
  mu : H
  lam_lam : B lam lam = 0
  lam_mu : B lam mu = 1
  mu_lam : B mu lam = ε

namespace IsotropicSplitting

variable {B : LinearMap.BilinForm ℤ H} {ε : ℤ} (s : IsotropicSplitting B ε)

def rest : Submodule ℤ H :=
  LinearMap.ker (B s.lam) ⊓ LinearMap.ker (B s.mu)

def restForm : LinearMap.BilinForm ℤ s.rest :=
  B.compl₁₂ s.rest.subtype s.rest.subtype

def proj : H →ₗ[ℤ] H :=
  LinearMap.id - (ε • (B s.mu - B s.mu s.mu • B s.lam)).smulRight s.lam
    - (B s.lam).smulRight s.mu

theorem proj_apply (x : H) :
    s.proj x = x - (ε * (B s.mu x - B s.mu s.mu * B s.lam x)) • s.lam - B s.lam x • s.mu := rfl

theorem proj_mem (hε : ε * ε = 1) (x : H) : s.proj x ∈ s.rest := by
  refine ⟨?_, ?_⟩
  · change B s.lam (s.proj x) = 0
    simp [proj_apply, s.lam_lam, s.lam_mu]
  · change B s.mu (s.proj x) = 0
    simp only [proj_apply, map_sub, map_smul, s.mu_lam, smul_eq_mul]
    linear_combination (B s.mu s.mu * B s.lam x - B s.mu x) * hε

theorem proj_of_mem {x : H} (hx : x ∈ s.rest) : s.proj x = x := by
  have h₁ : B s.lam x = 0 := hx.1
  have h₂ : B s.mu x = 0 := hx.2
  simp [proj_apply, h₁, h₂]

theorem decomposition (x : H) :
    x = s.proj x + (ε * (B s.mu x - B s.mu s.mu * B s.lam x)) • s.lam + B s.lam x • s.mu := by
  rw [proj_apply]
  abel

theorem proj_lam (hε : ε * ε = 1) : s.proj s.lam = 0 := by
  simp [proj_apply, s.lam_lam, s.mu_lam, hε]

theorem proj_mu : s.proj s.mu = 0 := by
  simp [proj_apply, s.lam_mu]

theorem pairing_rest (hB : ∀ x y, B y x = ε * B x y) {x : H} (hx : x ∈ s.rest) :
    B x s.lam = 0 ∧ B x s.mu = 0 := by
  have h₁ : B s.lam x = 0 := hx.1
  have h₂ : B s.mu x = 0 := hx.2
  exact ⟨by rw [hB s.lam x, h₁, mul_zero], by rw [hB s.mu x, h₂, mul_zero]⟩

theorem bijective_restForm (hε : ε * ε = 1) (hB : ∀ x y, B y x = ε * B x y)
    (hu : Function.Bijective B) : Function.Bijective s.restForm := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
    have hz' : B z = 0 := by
      refine LinearMap.ext fun x => ?_
      have h : B z (s.proj x) = 0 := LinearMap.congr_fun hz ⟨s.proj x, s.proj_mem hε x⟩
      have hp := s.pairing_rest hB z.2
      rw [s.decomposition x]
      simp [h, hp.1, hp.2]
    exact Subtype.ext (hu.1 (hz'.trans (map_zero B).symm))
  · intro f
    obtain ⟨z, hz⟩ := hu.2 (f.comp (s.proj.codRestrict s.rest (s.proj_mem hε)))
    have h : ∀ x, B z x = f ⟨s.proj x, s.proj_mem hε x⟩ := fun x => LinearMap.congr_fun hz x
    have hzero : ∀ x, s.proj x = 0 → B x z = 0 := by
      intro x hx
      have e : (⟨s.proj x, s.proj_mem hε x⟩ : s.rest) = 0 := Subtype.ext hx
      rw [hB z x, h x, e, map_zero, mul_zero]
    refine ⟨⟨z, hzero _ (s.proj_lam hε), hzero _ (s.proj_mu)⟩, LinearMap.ext fun x => ?_⟩
    change B z x = f x
    rw [h]
    exact congrArg f (Subtype.ext (s.proj_of_mem x.2))

theorem finrank_rest [Module.Free ℤ H] [Module.Finite ℤ H] (hε : ε * ε = 1) :
    finrank ℤ s.rest + 2 = finrank ℤ H := by
  let f : H →ₗ[ℤ] s.rest × ℤ × ℤ :=
    (s.proj.codRestrict s.rest (s.proj_mem hε)).prod
      ((ε • (B s.mu - B s.mu s.mu • B s.lam)).prod (B s.lam))
  let g : s.rest × ℤ × ℤ →ₗ[ℤ] H :=
    s.rest.subtype.coprod
      (((LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight s.lam).coprod
        ((LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight s.mu))
  have hgf : g ∘ₗ f = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    change s.proj x + ((ε * (B s.mu x - B s.mu s.mu * B s.lam x)) • s.lam + B s.lam x • s.mu) = x
    rw [← add_assoc]
    exact (s.decomposition x).symm
  have hfg : f ∘ₗ g = LinearMap.id := by
    refine LinearMap.ext fun ⟨w, a, b⟩ => ?_
    have h₁ : B s.lam w = 0 := w.2.1
    have h₂ : B s.mu w = 0 := w.2.2
    have e₁ : B s.lam (g (w, a, b)) = b := by
      simp [g, h₁, s.lam_lam, s.lam_mu]
    have e₂ : ε * (B s.mu (g (w, a, b)) - B s.mu s.mu * B s.lam (g (w, a, b))) = a := by
      rw [e₁]
      simp only [g, LinearMap.coprod_apply, coe_subtype, LinearMap.smulRight_apply,
        LinearMap.id_coe, id_eq, map_add, map_smul, smul_eq_mul, h₂, s.mu_lam]
      linear_combination a * hε
    refine Prod.ext (Subtype.ext ?_) (Prod.ext e₂ e₁)
    change s.proj (g (w, a, b)) = w
    change s.proj (w + (a • s.lam + b • s.mu)) = w
    rw [map_add, map_add, map_smul, map_smul, s.proj_of_mem w.2, s.proj_lam hε, s.proj_mu,
      smul_zero, smul_zero, add_zero, add_zero]
  have h := (LinearEquiv.ofLinearMap f g hfg hgf).finrank_eq
  rw [finrank_prod, finrank_prod, finrank_self] at h
  omega

def extend {n : ℕ} (hε : ε * ε = 1) (hB : ∀ x y, B y x = ε * B x y)
    (b : HyperbolicBasis s.restForm (Fin n)) : HyperbolicBasis B (Fin (n + 1)) where
  lam := Fin.cons s.lam fun i => (b.lam i : H)
  mu := Fin.cons s.mu fun i => (b.mu i : H)
  lam_lam i j := by
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simpa using s.lam_lam
      | succ j => simpa using (b.lam j).2.1
    | succ i =>
      induction j using Fin.cases with
      | zero => simpa using (s.pairing_rest hB (b.lam i).2).1
      | succ j => simpa [restForm] using b.lam_lam i j
  lam_mu i j := by
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simpa using s.lam_mu
      | succ j => simpa [(Fin.succ_ne_zero j).symm] using (b.mu j).2.1
    | succ i =>
      induction j using Fin.cases with
      | zero => simpa [Fin.succ_ne_zero] using (s.pairing_rest hB (b.lam i).2).2
      | succ j => simpa [restForm] using b.lam_mu i j
  span_eq_top := by
    set S := span ℤ (Set.range (Fin.cons s.lam (fun i => (b.lam i : H)) : Fin (n + 1) → H) ∪
      Set.range (Fin.cons s.mu (fun i => (b.mu i : H)) : Fin (n + 1) → H)) with hS
    have hl : s.lam ∈ S := subset_span (Or.inl ⟨0, rfl⟩)
    have hm : s.mu ∈ S := subset_span (Or.inr ⟨0, rfl⟩)
    have hr : s.rest ≤ S := by
      have h : (span ℤ (Set.range b.lam ∪ Set.range b.mu)).map s.rest.subtype ≤ S := by
        rw [map_span, span_le]
        rintro _ ⟨y, ⟨i, rfl⟩ | ⟨i, rfl⟩, rfl⟩
        · exact subset_span (Or.inl ⟨i.succ, by simp⟩)
        · exact subset_span (Or.inr ⟨i.succ, by simp⟩)
      rwa [b.span_eq_top, Submodule.map_top, range_subtype] at h
    refine eq_top_iff.mpr fun x _ => ?_
    rw [s.decomposition x]
    exact add_mem (add_mem (hr (s.proj_mem hε x)) (S.smul_mem _ hl)) (S.smul_mem _ hm)

end IsotropicSplitting

theorem exists_primitive_of_isotropic [Module.Free ℤ H] [Module.Finite ℤ H]
    {B : LinearMap.BilinForm ℤ H} {x : H} (hx : x ≠ 0) (h : B x x = 0) :
    ∃ y : H, B y y = 0 ∧ ∃ f : H →ₗ[ℤ] ℤ, f y = 1 := by
  let e := Module.Free.chooseBasis ℤ H
  let I : Ideal ℤ := Ideal.span (Set.range fun i => e.repr x i)
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal I).principal
  have hc : ∀ i, d ∣ e.repr x i := by
    intro i
    have hi : e.repr x i ∈ I := Ideal.subset_span ⟨i, rfl⟩
    rw [hd] at hi
    exact Ideal.mem_span_singleton.mp hi
  choose k hk using hc
  set y := ∑ i, k i • e i with hy
  have hxy : x = d • y := by
    rw [hy, Finset.smul_sum]
    conv_lhs => rw [← e.sum_repr x]
    exact Finset.sum_congr rfl fun i _ => by rw [hk i, mul_smul]
  have hd0 : d ≠ 0 := fun h0 => hx (by rw [hxy, h0, zero_smul])
  have hdI : d ∈ I := hd ▸ mem_span_singleton_self d
  obtain ⟨a, ha⟩ := mem_span_range_iff_exists_fun ℤ |>.mp hdI
  refine ⟨y, ?_, ∑ i, a i • e.coord i, ?_⟩
  · rw [hxy] at h
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd0)).resolve_left hd0
  · have hcoord : ∀ i, e.coord i y = k i := by
      intro i
      rw [Basis.coord_apply, hy, Basis.repr_sum_self]
    have hsum : d * ∑ i, a i * k i = d * 1 := by
      rw [mul_one, Finset.mul_sum]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans ha
      rw [hk i, smul_eq_mul, mul_left_comm]
    rw [LinearMap.sum_apply]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (mul_left_cancel₀ hd0 hsum)
    rw [LinearMap.smul_apply, hcoord, smul_eq_mul]

theorem nonempty_isotropicSplitting [Module.Free ℤ H] [Module.Finite ℤ H]
    {B : LinearMap.BilinForm ℤ H} {ε : ℤ} (hε : ε * ε = 1) (hB : ∀ x y, B y x = ε * B x y)
    (hu : Function.Bijective B) {x : H} (hx : x ≠ 0) (h : B x x = 0) :
    Nonempty (IsotropicSplitting B ε) := by
  obtain ⟨y, hy, f, hf⟩ := exists_primitive_of_isotropic hx h
  obtain ⟨z, hz⟩ := hu.2 f
  have hzy : B z y = 1 := by rw [hz, hf]
  have hyz : B y z = ε := by rw [hB z y, hzy, mul_one]
  refine ⟨⟨y, ε • z, hy, ?_, ?_⟩⟩
  · rw [map_smul, hyz, smul_eq_mul, hε]
  · rw [map_smul, LinearMap.smul_apply, hzy, smul_eq_mul, mul_one]

def hyperbolicBasisOfSubsingleton [Subsingleton H] (B : LinearMap.BilinForm ℤ H) :
    HyperbolicBasis B (Fin 0) where
  lam := Fin.elim0
  mu := Fin.elim0
  lam_lam i := i.elim0
  lam_mu i := i.elim0
  span_eq_top := Subsingleton.elim _ _

theorem exists_symplecticBasis [Module.Free ℤ H] [Module.Finite ℤ H]
    (B : LinearMap.BilinForm ℤ H) (hB : B.IsAlt) (hu : Function.Bijective B) :
    ∃ n, Nonempty (SymplecticBasis B (Fin n)) := by
  induction hr : finrank ℤ H using Nat.strong_induction_on generalizing H with
  | _ r ih =>
    cases subsingleton_or_nontrivial H
    · exact ⟨0, ⟨{ hyperbolicBasisOfSubsingleton B with mu_mu := fun i => i.elim0 }⟩⟩
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have hskew : ∀ x y, B y x = (-1) * B x y := fun x y => by
      rw [neg_one_mul, hB.neg_eq]
    have hε : (-1 : ℤ) * -1 = 1 := by norm_num
    obtain ⟨s⟩ := nonempty_isotropicSplitting hε hskew hu hx (hB x)
    have hlt : finrank ℤ s.rest < r := by
      have := s.finrank_rest hε
      omega
    obtain ⟨n, ⟨b⟩⟩ := ih _ hlt s.restForm (fun x => hB x.1)
      (s.bijective_restForm hε hskew hu) rfl
    refine ⟨n + 1, ⟨{ s.extend hε hskew b.toHyperbolicBasis with mu_mu := fun i j => ?_ }⟩⟩
    have hmu : B s.mu s.mu = 0 := hB _
    change B ((Fin.cons s.mu fun i => (b.mu i : H) : Fin (n + 1) → H) i)
      ((Fin.cons s.mu fun i => (b.mu i : H) : Fin (n + 1) → H) j) = 0
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simpa using hmu
      | succ j => simpa using (b.mu j).2.2
    | succ i =>
      induction j using Fin.cases with
      | zero => simpa using (s.pairing_rest hskew (b.mu i).2).2
      | succ j => simpa [IsotropicSplitting.restForm] using b.mu_mu i j

theorem sigNeg_eq_sigPos_neg [Module.Finite ℤ H] (Q : QuadraticForm ℤ H) :
    sigNeg Q = sigPos (-Q) :=
  (sigNeg_isGreatest Q).unique (sigPos_isGreatest (-Q))

namespace IsotropicSplitting

variable {B : LinearMap.BilinForm ℤ H} {ε : ℤ} (s : IsotropicSplitting B ε)

theorem sigPos_restForm_add_one [Module.Free ℤ H] [Module.Finite ℤ H] (s : IsotropicSplitting B 1)
    (hB : ∀ x y, B y x = 1 * B x y) :
    sigPos s.restForm.toQuadraticMap + 1 = sigPos B.toQuadraticMap := by
  have hε : (1 : ℤ) * 1 = 1 := one_mul 1
  have symm : ∀ x y, B y x = B x y := fun x y => by rw [hB x y, one_mul]
  apply le_antisymm
  · obtain ⟨P, hP, hPpos⟩ :=
      exists_finrank_eq_sigPos_and_posDef (Q := s.restForm.toQuadraticMap)
    let v : H := (1 + |B s.mu s.mu|) • s.lam + s.mu
    have hv : 0 < B v v := by
      have e : B v v = 2 * (1 + |B s.mu s.mu|) + B s.mu s.mu := by
        simp only [v, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          s.lam_lam, s.lam_mu, s.mu_lam]
        ring
      have h₁ := neg_abs_le (B s.mu s.mu)
      have h₂ := abs_nonneg (B s.mu s.mu)
      omega
    have hvw : ∀ w ∈ s.rest, B w v = 0 := by
      intro w hw
      have h := s.pairing_rest hB hw
      simp [v, h.1, h.2]
    let f : P × ℤ →ₗ[ℤ] H :=
      (s.rest.subtype ∘ₗ P.subtype).coprod ((LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight v)
    have hf : ∀ p : P × ℤ, B (f p) (f p) = B (p.1 : s.rest) (p.1 : s.rest) + p.2 * p.2 * B v v := by
      intro p
      have h₁ := hvw (p.1 : s.rest) (p.1 : s.rest).2
      have h₂ : B v (p.1 : s.rest) = 0 := (symm _ _).trans h₁
      change B (((p.1 : s.rest) : H) + p.2 • v) (((p.1 : s.rest) : H) + p.2 • v) = _
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h₁, h₂]
      ring
    have hpos : ∀ p : P × ℤ, p ≠ 0 → 0 < B (f p) (f p) := by
      rintro ⟨p, a⟩ hp
      have h₁ : 0 ≤ B (p : s.rest) (p : s.rest) := by
        by_cases h : p = 0
        · simp [h]
        · exact (hPpos p h).le
      rw [hf]
      by_cases ha : a = 0
      · have h : p ≠ 0 := fun h => hp (by rw [h, ha]; rfl)
        exact add_pos_of_pos_of_nonneg (hPpos p h) (by simp [ha])
      · exact add_pos_of_nonneg_of_pos h₁ (mul_pos (mul_self_pos.mpr ha) hv)
    have hinj : Function.Injective f := by
      refine (injective_iff_map_eq_zero _).mpr fun p hp => by_contra fun h => ?_
      have := hpos p h
      simp [hp] at this
    have hle : finrank ℤ (LinearMap.range f) ≤ sigPos B.toQuadraticMap := by
      refine le_sigPos_of_posDef _ fun x hx => ?_
      obtain ⟨p, hp⟩ := x.2
      change 0 < B (x : H) x
      rw [← hp]
      refine hpos p fun h => hx (Subtype.ext ?_)
      rw [← hp, h, map_zero]
      rfl
    rwa [LinearMap.finrank_range_of_inj hinj, finrank_prod, finrank_self, hP] at hle
  · obtain ⟨P, hP, hPpos⟩ :=
      exists_finrank_eq_sigPos_and_posDef (Q := B.toQuadraticMap)
    let c : P →ₗ[ℤ] ℤ := B s.lam ∘ₗ P.subtype
    let g : LinearMap.ker c →ₗ[ℤ] s.rest :=
      (s.proj.codRestrict s.rest (s.proj_mem hε)) ∘ₗ P.subtype ∘ₗ (LinearMap.ker c).subtype
    have hg : ∀ x : LinearMap.ker c, B (g x : H) (g x : H) = B (x.1 : H) (x.1 : H) := by
      intro x
      have hx : B s.lam (x.1 : H) = 0 := x.2
      have hp := s.pairing_rest hB (g x).2
      have e := s.decomposition (x.1 : H)
      rw [hx, zero_smul, add_zero] at e
      conv_rhs => rw [e]
      change B (g x : H) (g x : H) = B ((g x : H) + _ • s.lam) ((g x : H) + _ • s.lam)
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hp.1,
        symm (g x : H) s.lam, s.lam_lam, mul_zero, add_zero]
    have hpos : ∀ x : LinearMap.ker c, x ≠ 0 → 0 < B (g x : H) (g x : H) := by
      intro x hx
      rw [hg]
      exact hPpos x.1 fun h => hx (Subtype.ext h)
    have hinj : Function.Injective g := by
      refine (injective_iff_map_eq_zero _).mpr fun x hx => by_contra fun h => ?_
      have := hpos x h
      simp [hx] at this
    have hle : finrank ℤ (LinearMap.range g) ≤ sigPos s.restForm.toQuadraticMap := by
      refine le_sigPos_of_posDef _ fun y hy => ?_
      obtain ⟨x, hx⟩ := y.2
      change 0 < B ((y : s.rest) : H) ((y : s.rest) : H)
      rw [← hx]
      refine hpos x fun h => hy (Subtype.ext ?_)
      rw [← hx, h, map_zero]
      rfl
    have hker : finrank ℤ P ≤ finrank ℤ (LinearMap.ker c) + 1 := by
      have h₁ := Submodule.finrank_quotient_add_finrank (LinearMap.ker c)
      have h₂ := c.quotKerEquivRange.finrank_eq
      have h₃ := Submodule.finrank_le (LinearMap.range c)
      rw [finrank_self] at h₃
      omega
    rw [LinearMap.finrank_range_of_inj hinj] at hle
    omega

def neg (s : IsotropicSplitting B 1) : IsotropicSplitting (-B) 1 where
  lam := s.lam
  mu := -s.mu
  lam_lam := by simp [s.lam_lam]
  lam_mu := by simp [s.lam_mu]
  mu_lam := by simp [s.mu_lam]

theorem rest_neg (s : IsotropicSplitting B 1) : s.neg.rest = s.rest := by
  ext x
  simp [rest, neg]

theorem sigNeg_restForm_add_one [Module.Free ℤ H] [Module.Finite ℤ H] (s : IsotropicSplitting B 1)
    (hB : ∀ x y, B y x = 1 * B x y) :
    sigNeg s.restForm.toQuadraticMap + 1 = sigNeg B.toQuadraticMap := by
  have h := s.neg.sigPos_restForm_add_one fun x y => by simp [hB x y]
  have e : sigPos s.neg.restForm.toQuadraticMap = sigPos (-s.restForm.toQuadraticMap) := by
    refine QuadraticMap.Equivalent.sigPos_eq ⟨⟨LinearEquiv.ofEq _ _ s.rest_neg, fun x => ?_⟩⟩
    rfl
  rw [e] at h
  have e' : sigPos (-B).toQuadraticMap = sigPos (-B.toQuadraticMap) := rfl
  rw [sigNeg_eq_sigPos_neg, sigNeg_eq_sigPos_neg, ← e']
  exact h

end IsotropicSplitting

theorem exists_hyperbolicBasis_of_signature_zero [Module.Free ℤ H] [Module.Finite ℤ H]
    (B : LinearMap.BilinForm ℤ H) (hB : B.IsSymm) (hu : Function.Bijective B)
    (hσ : sigPos B.toQuadraticMap = sigNeg B.toQuadraticMap) :
    ∃ n, Nonempty (HyperbolicBasis B (Fin n)) := by
  induction hr : finrank ℤ H using Nat.strong_induction_on generalizing H with
  | _ r ih =>
    cases subsingleton_or_nontrivial H
    · exact ⟨0, ⟨hyperbolicBasisOfSubsingleton B⟩⟩
    have hsymm : ∀ x y, B y x = 1 * B x y := fun x y => by rw [one_mul, hB.eq]
    have hε : (1 : ℤ) * 1 = 1 := one_mul 1
    obtain ⟨x, hx, hxx⟩ : ∃ x : H, x ≠ 0 ∧ B x x = 0 := by
      obtain h0 | h0 := Nat.eq_zero_or_pos (sigPos B.toQuadraticMap)
      · obtain ⟨x, hx⟩ := exists_ne (0 : H)
        have one : ∀ Q : QuadraticForm ℤ H, sigPos Q = 0 → Q x ≤ 0 := by
          intro Q hQ
          by_contra! hc
          have hle : finrank ℤ (span ℤ {x}) ≤ sigPos Q := by
            refine le_sigPos_of_posDef _ fun y hy => ?_
            obtain ⟨a, ha⟩ := mem_span_singleton.mp y.2
            have ha0 : a ≠ 0 := fun h => hy (Subtype.ext (by rw [← ha, h, zero_smul]; rfl))
            change 0 < Q (y : H)
            rw [← ha, QuadraticMap.map_smul]
            exact mul_pos (mul_self_pos.mpr ha0) hc
          have hpos : 0 < finrank ℤ (span ℤ {x}) :=
            Module.finrank_pos_iff_exists_ne_zero.mpr
              ⟨⟨x, mem_span_singleton_self x⟩, fun h => hx (congrArg Subtype.val h)⟩
          omega
        have h₁ : B x x ≤ 0 := one _ h0
        have h₂ : -(B x x) ≤ 0 := one (-B.toQuadraticMap) ((sigNeg_eq_sigPos_neg _).symm.trans (hσ.symm.trans h0))
        exact ⟨x, hx, by omega⟩
      · exact Novikov.QuadraticForms.exists_isotropic_of_indefinite_unimodular B hB hu h0
          (hσ ▸ h0)
    obtain ⟨s⟩ := nonempty_isotropicSplitting hε hsymm hu hx hxx
    have hlt : finrank ℤ s.rest < r := by
      have := s.finrank_rest hε
      omega
    have h₁ := s.sigPos_restForm_add_one hsymm
    have h₂ := s.sigNeg_restForm_add_one hsymm
    obtain ⟨n, ⟨b⟩⟩ := ih _ hlt s.restForm ⟨fun x y => hB.eq x.1 y.1⟩
      (s.bijective_restForm hε hsymm hu) (by omega) rfl
    exact ⟨n + 1, ⟨s.extend hε hsymm b⟩⟩

end Novikov.HomotopySphere.EvenSurgery
