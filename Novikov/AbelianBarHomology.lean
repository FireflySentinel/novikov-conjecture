module

public import Mathlib.RepresentationTheory.Homological.GroupHomology.Shapiro
public import Mathlib.RepresentationTheory.Homological.GroupHomology.LongExactSequence
public import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.Order.Hom.PowersetCard
public import Mathlib.LinearAlgebra.TensorProduct.Lift

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace Novikov

universe u v

def barBd (V : Type u) [Add V] (p : ℕ) : ((Fin (p+1) → V) →₀ ℚ) →ₗ[ℚ] ((Fin p → V) →₀ ℚ) :=
  Finsupp.linearCombination ℚ (fun g => Finsupp.single (fun i => g i.succ) 1 +
    ∑ j : Fin (p+1), (-1:ℚ)^(j.val+1) • Finsupp.single (Fin.contractNth j (·+·) g) 1)

theorem barBd_single {V : Type u} [Add V] (p : ℕ) (g : Fin (p+1) → V) :
    barBd V p (Finsupp.single g 1) = Finsupp.single (fun i => g i.succ) 1 +
      ∑ j : Fin (p+1), (-1:ℚ)^(j.val+1) • Finsupp.single (Fin.contractNth j (·+·) g) 1 := by
  rw [barBd,Finsupp.linearCombination_single,one_smul]

def tupleMap {V : Type u} {W : Type v} [AddZeroClass V] [AddZeroClass W] (φ : V →+ W) (p : ℕ) :
    ((Fin p → V) →₀ ℚ) →ₗ[ℚ] ((Fin p → W) →₀ ℚ) :=
  Finsupp.lmapDomain ℚ ℚ (fun g i => φ (g i))

theorem tupleMap_single {V : Type u} {W : Type v} [AddZeroClass V] [AddZeroClass W] (φ : V →+ W)
    (p : ℕ) (g : Fin p → V) (a : ℚ) :
    tupleMap φ p (Finsupp.single g a) = Finsupp.single (fun i => φ (g i)) a := by
  rw [tupleMap,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]

theorem barBd_tupleMap {V : Type u} {W : Type v} [AddZeroClass V] [AddZeroClass W] (φ : V →+ W)
    (p : ℕ) (z : (Fin (p+1) → V) →₀ ℚ) :
    barBd W p (tupleMap φ (p+1) z) = tupleMap φ p (barBd V p z) := by
  have h : (barBd W p).comp (tupleMap φ (p+1)) = (tupleMap φ p).comp (barBd V p) := by
    refine Finsupp.lhom_ext' (fun g => LinearMap.ext_ring ?_)
    change barBd W p (tupleMap φ (p+1) (Finsupp.single g 1)) =
      tupleMap φ p (barBd V p (Finsupp.single g 1))
    have e : ∀ j : Fin (p+1), Fin.contractNth j (·+·) (fun i => φ (g i)) =
        fun i => φ (Fin.contractNth j (·+·) g i) := by
      intro j
      funext k
      unfold Fin.contractNth
      split_ifs
      · rfl
      · exact (map_add φ _ _).symm
      · rfl
    rw [tupleMap_single,barBd_single,barBd_single,map_add,map_sum,tupleMap_single]
    refine congrArg _ (Finset.sum_congr rfl (fun j _ => ?_))
    rw [map_smul,tupleMap_single,e]
  exact LinearMap.congr_fun h z

theorem tele_sum {W : Type v} [AddCommGroup W] {p : ℕ} (F : Fin (p+1) → W) :
    F 0 + ∑ j : Fin p, (-1:ℤ)^(j.val+1) • (F j.succ + F j.castSucc) +
      (-1:ℤ)^(p+1) • F (Fin.last p) = 0 := by
  have h1 := Fin.sum_univ_succ (fun i : Fin (p+1) => (-1:ℤ)^i.val • F i)
  have h2 := Fin.sum_univ_castSucc (fun i : Fin (p+1) => (-1:ℤ)^i.val • F i)
  have h3 := h1.symm.trans h2
  simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_succ,Fin.val_castSucc,Fin.val_last] at h3
  have e3 : ∑ j : Fin p, (-1:ℤ)^(j.val+1) • (F j.succ + F j.castSucc) =
      (∑ j : Fin p, (-1:ℤ)^(j.val+1) • F j.succ) - ∑ j : Fin p, (-1:ℤ)^j.val • F j.castSucc := by
    rw [sub_eq_add_neg,← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [smul_add,pow_succ (-1:ℤ) j.val,mul_neg_one,neg_smul,neg_smul]
  rw [e3,pow_succ (-1:ℤ) p,mul_neg_one,neg_smul,add_sub,h3]
  abel

theorem contractNth_last {V : Type u} [Add V] {p : ℕ} (g : Fin (p+1) → V) :
    Fin.contractNth (Fin.last p) (·+·) g = fun k => g k.castSucc :=
  funext fun k => Fin.contractNth_apply_of_lt _ _ _ _ (by simp)

theorem contract_sum {V : Type u} {W : Type v} [AddCommGroup V] [AddCommGroup W] {p : ℕ}
    (M : MultilinearMap ℤ (fun _ : Fin p => V) W) (g : Fin (p+1) → V) :
    M (fun i => g i.succ) +
      ∑ j : Fin (p+1), (-1:ℤ)^(j.val+1) • M (Fin.contractNth j (·+·) g) = 0 := by
  let F : Fin (p+1) → W := fun i => M (fun k => g (i.succAbove k))
  have h0 : M (fun i => g i.succ) = F 0 := by
    refine congrArg M (funext fun k => ?_)
    rw [Fin.zero_succAbove]
  have hl : M (Fin.contractNth (Fin.last p) (·+·) g) = F (Fin.last p) := by
    rw [contractNth_last]
    refine congrArg M (funext fun k => ?_)
    rw [Fin.succAbove_last]
  have hs : ∀ j : Fin p, M (Fin.contractNth j.castSucc (·+·) g) = F j.succ + F j.castSucc := by
    intro j
    let x : Fin p → V := fun k => g (j.succ.succAbove k)
    have e0 : Fin.contractNth j.castSucc (·+·) g = Function.update x j (g j.castSucc + g j.succ) := by
      funext k
      rcases lt_trichotomy k j with h | rfl | h
      · rw [Function.update_of_ne h.ne,Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using h)]
        simp only [x]
        rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr h.le)]
      · rw [Function.update_self,Fin.contractNth_apply_of_eq _ _ _ _ (by simp)]
      · rw [Function.update_of_ne h.ne',Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using h)]
        simp only [x]
        rw [Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr h)]
    have e1 : Function.update x j (g j.castSucc) = x := by
      refine Function.update_eq_self_iff.mpr ?_
      simp only [x]
      rw [Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ]
    have e2 : Function.update x j (g j.succ) = fun k => g (j.castSucc.succAbove k) := by
      funext k
      rcases lt_trichotomy k j with h | rfl | h
      · rw [Function.update_of_ne h.ne]
        simp only [x]
        rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr h.le),
          Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr h)]
      · rw [Function.update_self,Fin.succAbove_of_le_castSucc _ _ le_rfl]
      · rw [Function.update_of_ne h.ne']
        simp only [x]
        rw [Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr h),
          Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr h.le)]
    rw [e0,M.map_update_add,e1,e2]
  rw [h0,Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc,Fin.val_last,hs,hl]
  rw [← add_assoc]
  exact tele_sum F

theorem single_off {ι : Type*} {V : Type u} [DecidableEq ι] [Zero V] {i j : ι} (h : j ≠ i)
    (x : V) : (Pi.single i x : ι → V) j = 0 :=
  Pi.single_eq_of_ne (M := fun _ => V) h x

theorem single_on {ι : Type*} {V : Type u} [DecidableEq ι] [Zero V] (i : ι) (x : V) :
    (Pi.single i x : ι → V) i = x :=
  Pi.single_eq_same (M := fun _ => V) i x

def redElt {V : Type u} [AddCommGroup V] {p : ℕ} (g : Fin p → V) :
    AddMonoidAlgebra ℚ (Fin p → V) :=
  ∏ j : Fin p, (AddMonoidAlgebra.single (Pi.single j (g j)) 1 - 1)

def red (V : Type u) [AddCommGroup V] (p : ℕ) : ((Fin p → V) →₀ ℚ) →ₗ[ℚ] ((Fin p → V) →₀ ℚ) :=
  Finsupp.linearCombination ℚ (fun g => (redElt g).coeff)

theorem red_single {V : Type u} [AddCommGroup V] {p : ℕ} (g : Fin p → V) :
    red V p (Finsupp.single g 1) = (redElt g).coeff := by
  rw [red,Finsupp.linearCombination_single,one_smul]

theorem map_redElt {V : Type u} {W : Type v} [AddCommGroup V] [AddCommGroup W] {p q : ℕ}
    (φ : (Fin p → V) →+ (Fin q → W)) (g : Fin p → V) :
    AddMonoidAlgebra.mapDomainAlgHom ℚ ℚ φ (redElt g) =
      ∏ j : Fin p, (AddMonoidAlgebra.single (φ (Pi.single j (g j))) 1 - 1) := by
  rw [redElt,map_prod]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [map_sub,map_one]
  exact congrArg (fun a => a - 1) AddMonoidAlgebra.mapDomain_single

theorem map_redElt_eq_zero {V : Type u} {W : Type v} [AddCommGroup V] [AddCommGroup W] {p q : ℕ}
    (φ : (Fin p → V) →+ (Fin q → W)) (g : Fin p → V) (j : Fin p)
    (h : φ (Pi.single j (g j)) = 0) : AddMonoidAlgebra.mapDomainAlgHom ℚ ℚ φ (redElt g) = 0 := by
  rw [map_redElt]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  rw [h,← AddMonoidAlgebra.one_def,sub_self]

theorem red_tupleMap {V : Type u} {W : Type v} [AddCommGroup V] [AddCommGroup W] (ψ : V →+ W) (p : ℕ)
    (x : (Fin p → V) →₀ ℚ) : red W p (tupleMap ψ p x) = tupleMap ψ p (red V p x) := by
  have h : (red W p).comp (tupleMap ψ p) = (tupleMap ψ p).comp (red V p) := by
    refine Finsupp.lhom_ext' (fun g => LinearMap.ext_ring ?_)
    change red W p (tupleMap ψ p (Finsupp.single g 1)) = tupleMap ψ p (red V p (Finsupp.single g 1))
    rw [tupleMap_single,red_single,red_single]
    have e : AddMonoidAlgebra.mapDomainAlgHom ℚ ℚ (ψ.compLeft (Fin p)) (redElt g) =
        redElt (fun i => ψ (g i)) := by
      rw [map_redElt,redElt]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      have e' : ψ.compLeft (Fin p) (Pi.single j (g j)) = Pi.single j (ψ (g j)) := by
        funext k
        exact Pi.apply_single (fun _ => ψ) (fun _ => map_zero ψ) j (g j) k
      rw [e']
    exact (congrArg AddMonoidAlgebra.coeff e).symm
  exact LinearMap.congr_fun h x

theorem barBd_red {V : Type u} [AddCommGroup V] (p : ℕ) (x : (Fin (p+1) → V) →₀ ℚ) :
    barBd V p (red V (p+1) x) = red V p (barBd V p x) := by
  let first : (Fin (p+1) → V) →+ (Fin p → V) :=
    { toFun := fun h i => h i.succ
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let merge : Fin (p+1) → (Fin (p+1) → V) →+ (Fin p → V) := fun j =>
    { toFun := fun h => Fin.contractNth j (·+·) h
      map_zero' := by
        funext k
        unfold Fin.contractNth
        split_ifs <;> simp
      map_add' := fun a b => by
        funext k
        rw [Pi.add_apply]
        unfold Fin.contractNth
        split_ifs
        · rfl
        · exact add_add_add_comm _ _ _ _
        · rfl }
  let D : ((Fin (p+1) → V) →+ (Fin p → V)) → ((Fin (p+1) → V) →₀ ℚ) →ₗ[ℚ] ((Fin p → V) →₀ ℚ) :=
    fun φ => Finsupp.lmapDomain ℚ ℚ φ
  have hD : ∀ y, barBd V p y = D first y + ∑ j : Fin (p+1), (-1:ℚ)^(j.val+1) • D (merge j) y := by
    intro y
    have h : barBd V p = D first + ∑ j : Fin (p+1), (-1:ℚ)^(j.val+1) • D (merge j) := by
      refine Finsupp.lhom_ext' (fun g => LinearMap.ext_ring ?_)
      change barBd V p (Finsupp.single g 1) = (D first + ∑ j : Fin (p+1),
        (-1:ℚ)^(j.val+1) • D (merge j)) (Finsupp.single g 1)
      rw [barBd_single,LinearMap.add_apply,LinearMap.sum_apply]
      simp only [D,LinearMap.smul_apply,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
      rfl
    rw [h,LinearMap.add_apply,LinearMap.sum_apply]
    rfl
  have h : (barBd V p).comp (red V (p+1)) = (red V p).comp (barBd V p) := by
    refine Finsupp.lhom_ext' (fun g => LinearMap.ext_ring ?_)
    change barBd V p (red V (p+1) (Finsupp.single g 1)) =
      red V p (barBd V p (Finsupp.single g 1))
    let F : Fin (p+1) → ((Fin p → V) →₀ ℚ) := fun i =>
      (redElt (fun k => g (i.succAbove k))).coeff
    have hfirst : D first (redElt g).coeff = 0 := by
      have e := map_redElt_eq_zero first g 0 (by
        funext k
        exact single_off (Fin.succ_ne_zero k) (g 0))
      exact congrArg AddMonoidAlgebra.coeff e
    have hlast : D (merge (Fin.last p)) (redElt g).coeff = 0 := by
      have e := map_redElt_eq_zero (merge (Fin.last p)) g (Fin.last p) (by
        change Fin.contractNth (Fin.last p) (·+·) (Pi.single (Fin.last p) (g (Fin.last p))) = 0
        rw [contractNth_last]
        funext k
        exact single_off (Fin.castSucc_lt_last k).ne (g (Fin.last p)))
      exact congrArg AddMonoidAlgebra.coeff e
    have hmid : ∀ j : Fin p, D (merge j.castSucc) (redElt g).coeff =
        (redElt (Fin.contractNth j.castSucc (·+·) g)).coeff - F j.succ - F j.castSucc := by
      intro j
      let u : Fin p → V → AddMonoidAlgebra ℚ (Fin p → V) := fun k a =>
        AddMonoidAlgebra.single (Pi.single k a) 1 - 1
      let R : AddMonoidAlgebra ℚ (Fin p → V) :=
        ∏ k ∈ Finset.univ.erase j, u k (g (j.castSucc.succAbove k))
      have hsplit : ∀ a : Fin p → V, (∀ k, k ≠ j → a k = g (j.castSucc.succAbove k)) →
          redElt a = u j (a j) * R := by
        intro a ha
        rw [redElt,← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        refine congrArg _ (Finset.prod_congr rfl (fun k hk => ?_))
        rw [ha k (Finset.ne_of_mem_erase hk)]
      have hother : ∀ k, k ≠ j → j.succ.succAbove k = j.castSucc.succAbove k := by
        intro k hk
        rcases lt_or_gt_of_ne hk with h | h
        · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr h.le),
            Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr h)]
        · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr h),
            Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr h.le)]
      have hself1 : j.succ.succAbove j = j.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ
      have hself2 : j.castSucc.succAbove j = j.succ := Fin.succAbove_of_le_castSucc _ _ le_rfl
      have hm : redElt (Fin.contractNth j.castSucc (·+·) g) = u j (g j.castSucc + g j.succ) * R := by
        rw [hsplit (Fin.contractNth j.castSucc (·+·) g) (fun k hk => ?_),
          Fin.contractNth_apply_of_eq _ _ _ _ (by simp)]
        rcases lt_or_gt_of_ne hk with h | h
        · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using h),
            Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr h)]
        · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using h),
            Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr h.le)]
      have h1 : redElt (fun k => g (j.succ.succAbove k)) = u j (g j.castSucc) * R := by
        rw [hsplit (fun k => g (j.succ.succAbove k))
          (fun k hk => congrArg g (hother k hk)),hself1]
      have h2 : redElt (fun k => g (j.castSucc.succAbove k)) = u j (g j.succ) * R := by
        rw [hsplit (fun k => g (j.castSucc.succAbove k)) (fun _ _ => rfl),hself2]
      have hsingle : ∀ i : Fin (p+1), ∀ k : Fin p, (i = j.castSucc.succAbove k) → k ≠ j →
          merge j.castSucc (Pi.single i (g i)) = Pi.single k (g i) := by
        intro i k hi hk
        funext l
        change Fin.contractNth j.castSucc (·+·) (Pi.single i (g i) : Fin (p+1) → V) l =
          (Pi.single k (g i) : Fin p → V) l
        rcases lt_trichotomy l j with hl | rfl | hl
        · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using hl)]
          have e : j.castSucc.succAbove l = l.castSucc :=
            Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hl)
          rw [← e,hi]
          simp only [Pi.single_apply,Fin.succAbove_right_inj]
        · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simp),single_off hk.symm _]
          have e1 : l.castSucc ≠ i := by
            rw [hi]
            exact (Fin.succAbove_ne _ _).symm
          have e2 : l.succ ≠ i := by
            rw [hi,← hself2]
            exact fun e => hk (Fin.succAbove_right_injective e).symm
          rw [single_off e1,single_off e2,add_zero]
        · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using hl)]
          have e : j.castSucc.succAbove l = l.succ :=
            Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hl.le)
          rw [← e,hi]
          simp only [Pi.single_apply,Fin.succAbove_right_inj]
      have hj1 : merge j.castSucc (Pi.single j.castSucc (g j.castSucc)) =
          Pi.single j (g j.castSucc) := by
        funext l
        change Fin.contractNth j.castSucc (·+·)
            (Pi.single j.castSucc (g j.castSucc) : Fin (p+1) → V) l =
          (Pi.single j (g j.castSucc) : Fin p → V) l
        rcases lt_trichotomy l j with hl | rfl | hl
        · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using hl),
            single_off (Fin.castSucc_lt_castSucc_iff.mpr hl).ne,single_off hl.ne]
        · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simp),single_on _ _,single_on _ _,
            single_off Fin.castSucc_lt_succ.ne',add_zero]
        · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using hl),
            single_off (Fin.castSucc_lt_succ_iff.mpr hl.le).ne',single_off hl.ne']
      have hj2 : merge j.castSucc (Pi.single j.succ (g j.succ)) = Pi.single j (g j.succ) := by
        funext l
        change Fin.contractNth j.castSucc (·+·) (Pi.single j.succ (g j.succ) : Fin (p+1) → V) l =
          (Pi.single j (g j.succ) : Fin p → V) l
        rcases lt_trichotomy l j with hl | rfl | hl
        · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using hl),
            single_off (Fin.castSucc_lt_succ_iff.mpr hl.le).ne,single_off hl.ne]
        · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simp),single_on _ _,single_on _ _,
            single_off Fin.castSucc_lt_succ.ne,zero_add]
        · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using hl),
            single_off (fun e => hl.ne' (Fin.succ_injective _ e)),
            single_off hl.ne']
      have hmap : AddMonoidAlgebra.mapDomainAlgHom ℚ ℚ (merge j.castSucc) (redElt g) =
          u j (g j.castSucc) * u j (g j.succ) * R := by
        rw [map_redElt,Fin.prod_univ_succAbove _ j.castSucc,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),← mul_assoc,hself2,hj1,hj2]
        refine congrArg _ (Finset.prod_congr rfl (fun k hk => ?_))
        rw [hsingle _ k rfl (Finset.ne_of_mem_erase hk)]
      have hmul : u j (g j.castSucc) * u j (g j.succ) =
          u j (g j.castSucc + g j.succ) - u j (g j.castSucc) - u j (g j.succ) := by
        have e : AddMonoidAlgebra.single
              (Pi.single j (g j.castSucc + g j.succ) : Fin p → V) (1:ℚ) =
            AddMonoidAlgebra.single (Pi.single j (g j.castSucc) : Fin p → V) 1 *
              AddMonoidAlgebra.single (Pi.single j (g j.succ) : Fin p → V) 1 := by
          rw [AddMonoidAlgebra.single_mul_single,mul_one,← Pi.single_add]
        simp only [u,e]
        ring
      have e : AddMonoidAlgebra.mapDomainAlgHom ℚ ℚ (merge j.castSucc) (redElt g) =
          redElt (Fin.contractNth j.castSucc (·+·) g) -
            redElt (fun k => g (j.succ.succAbove k)) -
            redElt (fun k => g (j.castSucc.succAbove k)) := by
        rw [hmap,hm,h1,h2,hmul,sub_mul,sub_mul]
      exact congrArg AddMonoidAlgebra.coeff e
    have h0 : (redElt (fun i => g i.succ)).coeff = F 0 := by
      refine congrArg (fun a => (redElt a).coeff) (funext fun k => ?_)
      rw [Fin.zero_succAbove]
    have hl : (redElt (Fin.contractNth (Fin.last p) (·+·) g)).coeff = F (Fin.last p) := by
      rw [contractNth_last]
      refine congrArg (fun a => (redElt a).coeff) (funext fun k => ?_)
      rw [Fin.succAbove_last]
    have hz : ∀ (n : ℕ) (y : (Fin p → V) →₀ ℚ), (-1:ℚ)^n • y = (-1:ℤ)^n • y := by
      intro n y
      rw [← Int.cast_smul_eq_zsmul ℚ,Int.cast_pow,Int.cast_neg,Int.cast_one]
    have hr : red V p (barBd V p (Finsupp.single g 1)) = F 0 +
        ∑ j : Fin p, (-1:ℤ)^(j.val+1) •
          (redElt (Fin.contractNth j.castSucc (·+·) g)).coeff +
        (-1:ℤ)^(p+1) • F (Fin.last p) := by
      rw [barBd_single,map_add,map_sum,red_single,h0,Fin.sum_univ_castSucc,← add_assoc]
      simp only [map_smul,red_single,Fin.val_castSucc,Fin.val_last]
      simp only [hz,hl]
    have hb : barBd V p (red V (p+1) (Finsupp.single g 1)) =
        ∑ j : Fin p, (-1:ℤ)^(j.val+1) •
          ((redElt (Fin.contractNth j.castSucc (·+·) g)).coeff - F j.succ - F j.castSucc) := by
      rw [red_single,hD,hfirst,zero_add,Fin.sum_univ_castSucc,hlast,smul_zero,add_zero]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Fin.val_castSucc,hmid,hz]
    have e : ∑ j : Fin p, (-1:ℤ)^(j.val+1) •
          ((redElt (Fin.contractNth j.castSucc (·+·) g)).coeff - F j.succ - F j.castSucc) =
        (∑ j : Fin p, (-1:ℤ)^(j.val+1) •
          (redElt (Fin.contractNth j.castSucc (·+·) g)).coeff) -
        ∑ j : Fin p, (-1:ℤ)^(j.val+1) • (F j.succ + F j.castSucc) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [sub_sub,smul_sub]
    have t := tele_sum F
    have t' : ∑ j : Fin p, (-1:ℤ)^(j.val+1) • (F j.succ + F j.castSucc) =
        -(F 0 + (-1:ℤ)^(p+1) • F (Fin.last p)) := by
      refine eq_neg_of_add_eq_zero_left ?_
      rw [← t]
      abel
    rw [hb,hr,e,t']
    abel
  exact LinearMap.congr_fun h x

def keep {V : Type u} [AddCommGroup V] {p : ℕ} (S : Finset (Fin p)) : (Fin p → V) →+ (Fin p → V) where
  toFun h j := if j ∈ S then h j else 0
  map_zero' := funext fun _ => ite_self _
  map_add' a b := by
    funext j
    change (if j ∈ S then a j + b j else 0) = (if j ∈ S then a j else 0) +
      (if j ∈ S then b j else 0)
    split_ifs
    · rfl
    · exact (add_zero 0).symm

theorem red_eq_sum {V : Type u} [AddCommGroup V] {p : ℕ} (x : (Fin p → V) →₀ ℚ) :
    red V p x = ∑ S ∈ (Finset.univ : Finset (Fin p)).powerset,
      (-1:ℚ)^(Finset.univ \ S).card • Finsupp.lmapDomain ℚ ℚ (keep (V := V) S) x := by
  have h : red V p = ∑ S ∈ (Finset.univ : Finset (Fin p)).powerset,
      (-1:ℚ)^(Finset.univ \ S).card • Finsupp.lmapDomain ℚ ℚ (keep (V := V) S) := by
    refine Finsupp.lhom_ext' (fun g => LinearMap.ext_ring ?_)
    change red V p (Finsupp.single g 1) = (∑ S ∈ (Finset.univ : Finset (Fin p)).powerset,
      (-1:ℚ)^(Finset.univ \ S).card • Finsupp.lmapDomain ℚ ℚ (keep (V := V) S))
        (Finsupp.single g 1)
    have e : redElt g = ∑ S ∈ (Finset.univ : Finset (Fin p)).powerset,
        (-1:ℚ)^(Finset.univ \ S).card • AddMonoidAlgebra.single (keep S g) (1:ℚ) := by
      rw [redElt]
      simp only [sub_eq_add_neg]
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl (fun S _ => ?_)
      have e1 : ∏ j ∈ S, AddMonoidAlgebra.single (Pi.single j (g j)) (1:ℚ) =
          AddMonoidAlgebra.single (keep S g) 1 := by
        rw [AddMonoidAlgebra.prod_single,Finset.prod_const_one]
        refine congrArg (fun a => AddMonoidAlgebra.single a (1:ℚ)) (funext fun k => ?_)
        rw [Finset.sum_apply,Finset.sum_pi_single]
        rfl
      rw [e1,Finset.prod_const,Algebra.smul_def,map_pow,map_neg,map_one,mul_comm]
    rw [red_single,e,LinearMap.sum_apply]
    refine (map_sum (AddMonoidAlgebra.coeffLinearEquiv ℚ) _ _).trans
      (Finset.sum_congr rfl (fun S _ => ?_))
    rw [LinearMap.smul_apply,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,map_smul]
    rfl
  rw [h,LinearMap.sum_apply]
  rfl

theorem lmapDomain_keep_red {V : Type u} [AddCommGroup V] {p : ℕ} (j : Fin p)
    (x : (Fin p → V) →₀ ℚ) :
    Finsupp.lmapDomain ℚ ℚ (keep (V := V) (Finset.univ.erase j)) (red V p x) = 0 := by
  have h : (Finsupp.lmapDomain ℚ ℚ (keep (V := V) (Finset.univ.erase j))).comp (red V p) = 0 := by
    refine Finsupp.lhom_ext' (fun g => LinearMap.ext_ring ?_)
    change Finsupp.lmapDomain ℚ ℚ (keep (V := V) (Finset.univ.erase j))
      (red V p (Finsupp.single g 1)) = 0
    rw [red_single]
    have e := map_redElt_eq_zero (keep (V := V) (Finset.univ.erase j)) g j (by
      funext k
      change (if k ∈ Finset.univ.erase j then (Pi.single j (g j) : Fin p → V) k else 0) = 0
      split_ifs with hk
      · exact single_off (Finset.ne_of_mem_erase hk) _
      · rfl)
    exact congrArg AddMonoidAlgebra.coeff e
  exact LinearMap.congr_fun h x

theorem red_of_killed {V : Type u} [AddCommGroup V] {p : ℕ} (x : (Fin p → V) →₀ ℚ)
    (h : ∀ j : Fin p, Finsupp.lmapDomain ℚ ℚ (keep (V := V) (Finset.univ.erase j)) x = 0) :
    red V p x = x := by
  rw [red_eq_sum,Finset.sum_eq_single_of_mem Finset.univ (Finset.mem_powerset_self _)]
  · have e : (keep (V := V) (Finset.univ : Finset (Fin p)) : (Fin p → V) → (Fin p → V)) = id :=
      funext fun g => funext fun j => ite_eq_left (Finset.mem_univ j)
    rw [Finset.sdiff_self,Finset.card_empty,pow_zero,one_smul,e,Finsupp.lmapDomain_id,
      LinearMap.id_apply]
  · intro S _ hS
    obtain ⟨j,hj⟩ : ∃ j, j ∉ S := by
      by_contra hc
      push Not at hc
      exact hS (Finset.eq_univ_of_forall hc)
    have e : (keep (V := V) S : (Fin p → V) → (Fin p → V)) =
        keep S ∘ keep (Finset.univ.erase j) := by
      funext g k
      change (if k ∈ S then g k else 0) =
        if k ∈ S then (if k ∈ Finset.univ.erase j then g k else 0) else 0
      split_ifs with h1 h2
      · rfl
      · exact (h2 (Finset.mem_erase.mpr ⟨fun e => hj (e ▸ h1),Finset.mem_univ k⟩)).elim
      · rfl
    rw [e,Finsupp.lmapDomain_comp,LinearMap.comp_apply,h j,map_zero,smul_zero]

theorem red_red {V : Type u} [AddCommGroup V] {p : ℕ} (x : (Fin p → V) →₀ ℚ) :
    red V p (red V p x) = red V p x :=
  red_of_killed _ (fun j => lmapDomain_keep_red j x)

theorem barBd_zero {V : Type u} [Add V] (x : (Fin 1 → V) →₀ ℚ) : barBd V 0 x = 0 := by
  have h : barBd V 0 = 0 := by
    refine Finsupp.lhom_ext' (fun g => LinearMap.ext_ring ?_)
    change barBd V 0 (Finsupp.single g 1) = 0
    have e : Fin.contractNth 0 (·+·) g = fun i => g i.succ := Subsingleton.elim _ _
    rw [barBd_single,Fin.sum_univ_one,e,Fin.val_zero,zero_add,pow_one,neg_one_smul,
      add_neg_cancel]
  rw [h,LinearMap.zero_apply]

theorem red_keep {V : Type u} [AddCommGroup V] {p : ℕ} (T : Finset (Fin p)) (hT : T ≠ Finset.univ)
    (x : (Fin p → V) →₀ ℚ) : red V p (Finsupp.lmapDomain ℚ ℚ (keep (V := V) T) x) = 0 := by
  obtain ⟨j,hj⟩ : ∃ j, j ∉ T := by
    by_contra hc
    push Not at hc
    exact hT (Finset.eq_univ_of_forall hc)
  have h : (red V p).comp (Finsupp.lmapDomain ℚ ℚ (keep (V := V) T)) = 0 := by
    refine Finsupp.lhom_ext' (fun g => LinearMap.ext_ring ?_)
    change red V p (Finsupp.lmapDomain ℚ ℚ (keep (V := V) T) (Finsupp.single g 1)) = 0
    rw [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,red_single]
    have e : redElt (keep T g) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      have e : (Pi.single j (keep T g j) : Fin p → V) = 0 := by
        have e : keep T g j = 0 := ite_eq_right hj
        rw [e,Pi.single_zero]
      rw [e,← AddMonoidAlgebra.one_def,sub_self]
    rw [e]
    rfl
  exact LinearMap.congr_fun h x

theorem sub_red {V : Type u} [AddCommGroup V] {p : ℕ} (x : (Fin p → V) →₀ ℚ) :
    x - red V p x = ∑ S ∈ (Finset.univ : Finset (Fin p)).powerset.erase Finset.univ,
      (-(-1:ℚ)^(Finset.univ \ S).card) • Finsupp.lmapDomain ℚ ℚ (keep (V := V) S) x := by
  rw [red_eq_sum,← Finset.sum_erase_add _ _ (Finset.mem_powerset_self _)]
  have e : (keep (V := V) (Finset.univ : Finset (Fin p)) : (Fin p → V) → (Fin p → V)) = id :=
    funext fun g => funext fun j => ite_eq_left (Finset.mem_univ j)
  rw [Finset.sdiff_self,Finset.card_empty,pow_zero,one_smul,e,Finsupp.lmapDomain_id,
    LinearMap.id_apply]
  simp only [neg_smul,Finset.sum_neg_distrib]
  abel

theorem red_of_subsingleton {V : Type u} [AddCommGroup V] [Subsingleton V] {p : ℕ}
    (x : (Fin (p+1) → V) →₀ ℚ) : red V (p+1) x = 0 := by
  have h : red V (p+1) = 0 := by
    refine Finsupp.lhom_ext' (fun g => LinearMap.ext_ring ?_)
    change red V (p+1) (Finsupp.single g 1) = 0
    rw [red_single]
    have e : redElt g = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (p+1))) ?_
      have e : (Pi.single 0 (g 0) : Fin (p+1) → V) = 0 := Subsingleton.elim _ _
      rw [e,← AddMonoidAlgebra.one_def,sub_self]
    rw [e]
    rfl
  rw [h,LinearMap.zero_apply]

abbrev BarTensor (V : Type u) [AddCommGroup V] (p : ℕ) : Type u := ⨂[ℚ] _ : Fin p, ℚ ⊗[ℤ] V

def tensorCell (V : Type u) [AddCommGroup V] (p : ℕ) :
    MultilinearMap ℤ (fun _ : Fin p => V) (BarTensor V p) :=
  ((PiTensorProduct.tprod ℚ (s := fun _ : Fin p => ℚ ⊗[ℤ] V)).restrictScalars ℤ).compLinearMap
    (fun _ => TensorProduct.mk ℤ ℚ V 1)

theorem tensorCell_apply {V : Type u} [AddCommGroup V] {p : ℕ} (g : Fin p → V) :
    tensorCell V p g = PiTensorProduct.tprod ℚ (fun i => (1:ℚ) ⊗ₜ[ℤ] g i) := rfl

def altCell (V : Type u) [AddCommGroup V] (p : ℕ) :
    MultilinearMap ℤ (fun _ : Fin p => V) (BarTensor V p) :=
  ∑ σ : Equiv.Perm (Fin p), (Equiv.Perm.sign σ : ℤ) • (tensorCell V p).domDomCongr σ

theorem altCell_apply {V : Type u} [AddCommGroup V] {p : ℕ} (g : Fin p → V) :
    altCell V p g = ∑ σ : Equiv.Perm (Fin p),
      (Equiv.Perm.sign σ : ℤ) • tensorCell V p (fun i => g (σ i)) := by
  rw [altCell,sum_apply]
  rfl

def altSum (V : Type u) [AddCommGroup V] (p : ℕ) : ((Fin p → V) →₀ ℚ) →ₗ[ℚ] BarTensor V p :=
  Finsupp.linearCombination ℚ (fun g => altCell V p g)

theorem altSum_single {V : Type u} [AddCommGroup V] {p : ℕ} (g : Fin p → V) (a : ℚ) :
    altSum V p (Finsupp.single g a) = a • altCell V p g := by
  rw [altSum,Finsupp.linearCombination_single]

theorem altSum_barBd {V : Type u} [AddCommGroup V] (p : ℕ) (z : (Fin (p+1) → V) →₀ ℚ) :
    altSum V p (barBd V p z) = 0 := by
  have h : (altSum V p).comp (barBd V p) = 0 := by
    refine Finsupp.lhom_ext' (fun g => LinearMap.ext_ring ?_)
    change altSum V p (barBd V p (Finsupp.single g 1)) = 0
    rw [barBd_single,map_add,map_sum,altSum_single,one_smul]
    refine Eq.trans (congrArg _ (Finset.sum_congr rfl (fun j _ => ?_)))
      (contract_sum (altCell V p) g)
    rw [map_smul,altSum_single,one_smul,← Int.cast_smul_eq_zsmul ℚ,Int.cast_pow,Int.cast_neg,
      Int.cast_one]
  exact LinearMap.congr_fun h z

theorem inhomogeneous_d_eq (V : Type) [AddCommGroup V] (n : ℕ)
    (x : (Fin (n+1) → V) →₀ ℚ) :
    (groupHomology.inhomogeneousChains.d (Rep.trivial ℚ (Multiplicative V) ℚ) n).hom x =
      barBd V n x := by
  have h : ((groupHomology.inhomogeneousChains.d (Rep.trivial ℚ (Multiplicative V) ℚ) n).hom :
      ((Fin (n+1) → V) →₀ ℚ) →ₗ[ℚ] ((Fin n → V) →₀ ℚ)) = barBd V n := by
    refine Finsupp.lhom_ext (fun (g : Fin (n+1) → V) (a : ℚ) => ?_)
    have h1 := groupHomology.inhomogeneousChains.d_single
      (A := Rep.trivial ℚ (Multiplicative V) ℚ) n g a
    refine h1.trans ?_
    change Finsupp.single (fun i : Fin n => g i.succ) a + ∑ j : Fin (n+1),
        (-1:ℚ)^(j.val+1) • Finsupp.single (Fin.contractNth j (·+·) g) a =
      barBd V n (Finsupp.single g a)
    have e : Finsupp.single g a = a • Finsupp.single g (1:ℚ) := by
      rw [Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [e,map_smul,barBd_single,smul_add,Finset.smul_sum,Finsupp.smul_single,smul_eq_mul,mul_one]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl (fun j _ => ?_))
    rw [smul_comm,Finsupp.smul_single a,smul_eq_mul,mul_one]
  exact LinearMap.congr_fun h x

theorem barBd_barBd {V : Type u} [AddCommGroup V] (p : ℕ) (z : (Fin (p+2) → V) →₀ ℚ) :
    barBd V p (barBd V (p+1) z) = 0 := by
  have h : (barBd V p).comp (barBd V (p+1)) = 0 := by
    refine Finsupp.lhom_ext' (fun g => LinearMap.ext_ring ?_)
    change barBd V p (barBd V (p+1) (Finsupp.single g 1)) = 0
    let φ : (Fin (p+2) → ℤ) →+ V :=
      (Fintype.linearCombination ℤ g).toAddMonoidHom
    let e : Fin (p+2) → (Fin (p+2) → ℤ) := fun i => Pi.single i 1
    have he : tupleMap φ (p+2) (Finsupp.single e 1) = Finsupp.single g 1 := by
      rw [tupleMap_single]
      refine congrArg (fun g => Finsupp.single g (1:ℚ)) (funext fun i => ?_)
      change Fintype.linearCombination ℤ g (Pi.single i 1) = g i
      rw [Fintype.linearCombination_apply_single,one_smul]
    have h0 : barBd (Fin (p+2) → ℤ) p (barBd (Fin (p+2) → ℤ) (p+1) (Finsupp.single e 1)) = 0 := by
      let G := Multiplicative (Fin (p+2) → ℤ)
      let A := Rep.trivial ℚ G ℚ
      have hd : ∀ (n : ℕ) (x : (Fin (n+1) → Fin (p+2) → ℤ) →₀ ℚ),
          (groupHomology.inhomogeneousChains.d A n).hom x = barBd (Fin (p+2) → ℤ) n x :=
        fun n x => inhomogeneous_d_eq (Fin (p+2) → ℤ) n x
      have hc := (groupHomology.inhomogeneousChains A).d_comp_d (p+2) (p+1) p
      rw [groupHomology.inhomogeneousChains.d_def,groupHomology.inhomogeneousChains.d_def] at hc
      have hc' := congrArg (fun f => f.hom (Finsupp.single e 1)) hc
      change (groupHomology.inhomogeneousChains.d A p).hom
        ((groupHomology.inhomogeneousChains.d A (p+1)).hom (Finsupp.single e 1)) = 0 at hc'
      exact (hd p _).symm.trans ((congrArg
        (fun y => (groupHomology.inhomogeneousChains.d A p).hom y) (hd (p+1) _).symm).trans hc')
    rw [← he,barBd_tupleMap,barBd_tupleMap,h0,map_zero]
  exact LinearMap.congr_fun h z

theorem sum_sign_mul_right {p : ℕ} {M : Type*} [AddCommGroup M] [Module ℚ M]
    (f : Equiv.Perm (Fin p) → M) (τ : Equiv.Perm (Fin p)) :
    ∑ σ : Equiv.Perm (Fin p), ((Equiv.Perm.sign σ : ℤ) : ℚ) • f (σ*τ) =
      ((Equiv.Perm.sign τ : ℤ) : ℚ) • ∑ σ : Equiv.Perm (Fin p),
        ((Equiv.Perm.sign σ : ℤ) : ℚ) • f σ := by
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ (fun σ => ?_)
  rw [Equiv.coe_mulRight,smul_smul,Equiv.Perm.sign_mul,Units.val_mul,Int.cast_mul,mul_left_comm,
    ← Int.cast_mul,← Units.val_mul,Int.units_mul_self,Units.val_one,Int.cast_one,mul_one]

theorem sum_sign_mul_left {p : ℕ} {M : Type*} [AddCommGroup M] [Module ℚ M]
    (f : Equiv.Perm (Fin p) → M) (τ : Equiv.Perm (Fin p)) :
    ∑ σ : Equiv.Perm (Fin p), ((Equiv.Perm.sign σ : ℤ) : ℚ) • f (τ*σ) =
      ((Equiv.Perm.sign τ : ℤ) : ℚ) • ∑ σ : Equiv.Perm (Fin p),
        ((Equiv.Perm.sign σ : ℤ) : ℚ) • f σ := by
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun σ => ?_)
  rw [Equiv.coe_mulLeft,smul_smul,Equiv.Perm.sign_mul,Units.val_mul,Int.cast_mul,← mul_assoc,
    ← Int.cast_mul,← Units.val_mul,Int.units_mul_self,Units.val_one,Int.cast_one,one_mul]

theorem sign_sq (p : ℕ) (σ : Equiv.Perm (Fin p)) :
    ((Equiv.Perm.sign σ : ℤ) : ℚ) * ((Equiv.Perm.sign σ : ℤ) : ℚ) = 1 := by
  rw [← Int.cast_mul,← Units.val_mul,Int.units_mul_self,Units.val_one,Int.cast_one]

theorem altCell_comp {V : Type u} [AddCommGroup V] {p : ℕ} (g : Fin p → V)
    (τ : Equiv.Perm (Fin p)) :
    altCell V p (fun i => g (τ i)) = ((Equiv.Perm.sign τ : ℤ) : ℚ) • altCell V p g := by
  rw [altCell_apply,altCell_apply]
  simp only [← Int.cast_smul_eq_zsmul ℚ]
  exact sum_sign_mul_left (fun σ => tensorCell V p (fun i => g (σ i))) τ

def antisym {V : Type u} {p : ℕ} (g : Fin p → V) : (Fin p → V) →₀ ℚ :=
  ∑ σ : Equiv.Perm (Fin p), ((Equiv.Perm.sign σ : ℤ) : ℚ) • Finsupp.single (fun i => g (σ i)) 1

theorem altSum_antisym {V : Type u} [AddCommGroup V] {p : ℕ} (g : Fin p → V) :
    altSum V p (antisym g) = (p.factorial : ℚ) • altCell V p g := by
  have h : ∀ σ : Equiv.Perm (Fin p), altSum V p (((Equiv.Perm.sign σ : ℤ) : ℚ) •
      Finsupp.single (fun i => g (σ i)) 1) = altCell V p g := by
    intro σ
    rw [map_smul,altSum_single,one_smul,altCell_comp,smul_smul,sign_sq,one_smul]
  rw [antisym,map_sum,Finset.sum_congr rfl (fun σ _ => h σ),Finset.sum_const,Finset.card_univ,
    Fintype.card_perm,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℚ]

theorem barBd_antisym {V : Type u} [AddCommGroup V] {p : ℕ} (g : Fin (p+1) → V) :
    barBd V p (antisym g) = 0 := by
  have h : barBd V p (antisym g) =
      (∑ σ : Equiv.Perm (Fin (p+1)), ((Equiv.Perm.sign σ : ℤ) : ℚ) •
        Finsupp.single (fun i : Fin p => g (σ i.succ)) (1:ℚ)) +
      ∑ j : Fin (p+1), (-1:ℚ)^(j.val+1) • ∑ σ : Equiv.Perm (Fin (p+1)),
        ((Equiv.Perm.sign σ : ℤ) : ℚ) •
          Finsupp.single (Fin.contractNth j (·+·) (fun i => g (σ i))) (1:ℚ) := by
    rw [antisym,map_sum]
    simp only [map_smul,barBd_single,smul_add,Finset.smul_sum]
    rw [Finset.sum_add_distrib,Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun σ _ => ?_)))
    rw [smul_comm]
  have inner : ∀ j : Fin p, ∑ σ : Equiv.Perm (Fin (p+1)), ((Equiv.Perm.sign σ : ℤ) : ℚ) •
      Finsupp.single (Fin.contractNth j.castSucc (·+·) (fun i => g (σ i))) (1:ℚ) = 0 := by
    intro j
    let τ : Equiv.Perm (Fin (p+1)) := Equiv.swap j.castSucc j.succ
    have e : ∀ σ : Equiv.Perm (Fin (p+1)),
        Fin.contractNth j.castSucc (·+·) (fun i => g ((σ*τ) i)) =
          Fin.contractNth j.castSucc (·+·) (fun i => g (σ i)) := by
      intro σ
      funext k
      simp only [Equiv.Perm.mul_apply,τ]
      rcases lt_trichotomy k j with h | rfl | h
      · have hk : (k.val : ℕ) < j.castSucc.val := by simpa using h
        rw [Fin.contractNth_apply_of_lt _ _ _ _ hk,Fin.contractNth_apply_of_lt _ _ _ _ hk,
          Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_castSucc_iff.mpr h).ne
            (Fin.castSucc_lt_succ_iff.mpr h.le).ne]
      · have hk : (k.val : ℕ) = k.castSucc.val := by simp
        rw [Fin.contractNth_apply_of_eq _ _ _ _ hk,Fin.contractNth_apply_of_eq _ _ _ _ hk,
          Equiv.swap_apply_left,Equiv.swap_apply_right]
        exact add_comm _ _
      · have hk : j.castSucc.val < (k.val : ℕ) := by simpa using h
        rw [Fin.contractNth_apply_of_gt _ _ _ _ hk,Fin.contractNth_apply_of_gt _ _ _ _ hk,
          Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_succ_iff.mpr h.le).ne'
            (fun e => h.ne' (Fin.succ_injective _ e))]
    have h1 := sum_sign_mul_right (fun σ : Equiv.Perm (Fin (p+1)) =>
      Finsupp.single (Fin.contractNth j.castSucc (·+·) (fun i => g (σ i))) (1:ℚ)) τ
    simp only [e] at h1
    have hs : ((Equiv.Perm.sign τ : ℤ) : ℚ) = -1 := by
      rw [Equiv.Perm.sign_swap Fin.castSucc_lt_succ.ne]
      simp
    rw [hs,neg_one_smul] at h1
    have h2 := eq_neg_iff_add_eq_zero.mp h1
    rw [← two_smul ℚ] at h2
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have last : ∑ σ : Equiv.Perm (Fin (p+1)), ((Equiv.Perm.sign σ : ℤ) : ℚ) •
        Finsupp.single (fun i : Fin p => g (σ i.succ)) (1:ℚ) =
      (-1:ℚ)^p • ∑ σ : Equiv.Perm (Fin (p+1)), ((Equiv.Perm.sign σ : ℤ) : ℚ) •
        Finsupp.single (fun i : Fin p => g (σ i.castSucc)) (1:ℚ) := by
    have e : ∀ i : Fin p, finRotate (p+1) i.castSucc = i.succ := by
      intro i
      refine Fin.ext ?_
      rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last i).ne,Fin.val_castSucc,Fin.val_succ]
    have h1 := sum_sign_mul_right (fun σ : Equiv.Perm (Fin (p+1)) =>
      Finsupp.single (fun i : Fin p => g (σ i.castSucc)) (1:ℚ)) (finRotate (p+1))
    simp only [Equiv.Perm.mul_apply,e,sign_finRotate] at h1
    simpa using h1
  have hl : ∀ σ : Equiv.Perm (Fin (p+1)),
      Fin.contractNth (Fin.last p) (·+·) (fun i => g (σ i)) = fun i => g (σ i.castSucc) := by
    intro σ
    funext k
    rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp)]
  rw [h,Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc,Fin.val_last,inner,smul_zero,Finset.sum_const_zero,zero_add,hl]
  rw [last,pow_succ,mul_neg_one,neg_smul,add_neg_cancel]

def barHomotopy (V : Type u) [AddCommGroup V] [Fintype V] (p : ℕ) :
    ((Fin p → V) →₀ ℚ) →ₗ[ℚ] ((Fin (p+1) → V) →₀ ℚ) :=
  Finsupp.linearCombination ℚ (fun g => (Fintype.card V : ℚ)⁻¹ •
    ∑ x : V, Finsupp.single (Fin.cons x g) 1)

theorem barHomotopy_single {V : Type u} [AddCommGroup V] [Fintype V] {p : ℕ} (g : Fin p → V) :
    barHomotopy V p (Finsupp.single g 1) =
      (Fintype.card V : ℚ)⁻¹ • ∑ x : V, Finsupp.single (Fin.cons x g) 1 := by
  rw [barHomotopy,Finsupp.linearCombination_single,one_smul]

theorem barHomotopy_spec {V : Type u} [AddCommGroup V] [Fintype V] (p : ℕ)
    (z : (Fin (p+1) → V) →₀ ℚ) :
    barBd V (p+1) (barHomotopy V (p+1) z) + barHomotopy V p (barBd V p z) = z := by
  have h : (barBd V (p+1)).comp (barHomotopy V (p+1)) + (barHomotopy V p).comp (barBd V p) =
      LinearMap.id := by
    refine Finsupp.lhom_ext' (fun g => LinearMap.ext_ring ?_)
    change barBd V (p+1) (barHomotopy V (p+1) (Finsupp.single g 1)) +
      barHomotopy V p (barBd V p (Finsupp.single g 1)) = Finsupp.single g 1
    have c0 : ∀ x : V, Fin.contractNth (0 : Fin (p+2)) (·+·) (Fin.cons x g) =
        Fin.cons (x + g 0) (fun i : Fin p => g i.succ) := by
      intro x
      funext k
      induction k using Fin.cases with
      | zero => rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simp),Fin.cons_zero,Fin.castSucc_zero,
          Fin.cons_zero,Fin.cons_succ]
      | succ k =>
        rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp),Fin.cons_succ,Fin.cons_succ]
    have cs : ∀ (x : V) (j : Fin (p+1)), Fin.contractNth j.succ (·+·) (Fin.cons x g) =
        Fin.cons x (Fin.contractNth j (·+·) g) := by
      intro x j
      funext k
      induction k using Fin.cases with
      | zero => rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp),Fin.castSucc_zero,Fin.cons_zero,
          Fin.cons_zero]
      | succ k =>
        rw [Fin.cons_succ]
        rcases lt_trichotomy (k.val) j.val with h | h | h
        · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using h),
            Fin.contractNth_apply_of_lt _ _ _ _ h,← Fin.succ_castSucc,Fin.cons_succ]
        · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simpa using h),
            Fin.contractNth_apply_of_eq _ _ _ _ h,← Fin.succ_castSucc,Fin.cons_succ,Fin.cons_succ]
        · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using h),
            Fin.contractNth_apply_of_gt _ _ _ _ h,Fin.cons_succ]
    have hc : (Fintype.card V : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hx : ∀ x : V, barBd V (p+1) (Finsupp.single (Fin.cons x g) 1) =
        Finsupp.single g 1 -
          Finsupp.single (Fin.cons (x + g 0) (fun i : Fin p => g i.succ)) 1 -
        ∑ j : Fin (p+1), (-1:ℚ)^(j.val+1) •
          Finsupp.single (Fin.cons x (Fin.contractNth j (·+·) g)) 1 := by
      intro x
      have e : (fun i : Fin (p+1) => (Fin.cons x g : Fin (p+2) → V) i.succ) = g :=
        funext fun i => Fin.cons_succ _ _ _
      have e2 : ∀ j : Fin (p+1), (-1:ℚ)^(j.succ.val+1) •
            Finsupp.single (Fin.contractNth j.succ (·+·) (Fin.cons x g : Fin (p+2) → V)) (1:ℚ) =
          -((-1:ℚ)^(j.val+1) •
            Finsupp.single (Fin.cons x (Fin.contractNth j (·+·) g) : Fin (p+1) → V) 1) := by
        intro j
        rw [cs,Fin.val_succ,pow_succ (-1:ℚ) (j.val+1),mul_neg_one,neg_smul]
      rw [barBd_single,Fin.sum_univ_succ,e,c0,Fin.val_zero,zero_add,pow_one,neg_one_smul]
      simp only [e2,Finset.sum_neg_distrib]
      abel
    have hr : ∑ x : V, Finsupp.single
          (Fin.cons (x + g 0) (fun i : Fin p => g i.succ) : Fin (p+1) → V) (1:ℚ) =
        ∑ x : V, Finsupp.single (Fin.cons x (fun i : Fin p => g i.succ) : Fin (p+1) → V) (1:ℚ) :=
      Equiv.sum_comp (Equiv.addRight (g 0))
        (fun x : V => Finsupp.single (Fin.cons x (fun i : Fin p => g i.succ) : Fin (p+1) → V) (1:ℚ))
    have hb : barHomotopy V p (barBd V p (Finsupp.single g 1)) =
        (Fintype.card V : ℚ)⁻¹ •
          (∑ x : V, Finsupp.single (Fin.cons x (fun i : Fin p => g i.succ)) (1:ℚ) +
          ∑ x : V, ∑ j : Fin (p+1), (-1:ℚ)^(j.val+1) •
            Finsupp.single (Fin.cons x (Fin.contractNth j (·+·) g)) (1:ℚ)) := by
      rw [barBd_single,map_add,map_sum,barHomotopy_single,smul_add,Finset.sum_comm]
      refine congrArg _ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [map_smul,barHomotopy_single,smul_comm,Finset.smul_sum]
    rw [barHomotopy_single,map_smul,map_sum,hb,← smul_add,Finset.sum_congr rfl (fun x _ => hx x),
      Finset.sum_sub_distrib,Finset.sum_sub_distrib,hr]
    have e : ∀ a b c : (Fin (p+1) → V) →₀ ℚ, a - b - c + (b + c) = a := fun a b c => by abel
    rw [e,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℚ,smul_smul,
      inv_mul_cancel₀ hc,one_smul]
  exact LinearMap.congr_fun h z

theorem barBd_exact_of_finite {V : Type u} [AddCommGroup V] [Finite V] (p : ℕ)
    (z : (Fin (p+1) → V) →₀ ℚ) (hz : barBd V p z = 0) : ∃ y, barBd V (p+1) y = z := by
  cases nonempty_fintype V
  refine ⟨barHomotopy V (p+1) z,?_⟩
  have h := barHomotopy_spec p z
  rwa [hz,map_zero,add_zero] at h

abbrev BarHom (V : Type u) [AddCommGroup V] (p : ℕ) : Type u :=
  LinearMap.ker (barBd V p) ⧸
    (LinearMap.range (barBd V (p+1))).comap (LinearMap.ker (barBd V p)).subtype

def barClass {V : Type u} [AddCommGroup V] (p : ℕ) (z : (Fin (p+1) → V) →₀ ℚ)
    (hz : barBd V p z = 0) : BarHom V p :=
  Submodule.Quotient.mk ⟨z,hz⟩

theorem barClass_eq_zero {V : Type u} [AddCommGroup V] (p : ℕ) (z : (Fin (p+1) → V) →₀ ℚ)
    (hz : barBd V p z = 0) : barClass p z hz = 0 ↔ ∃ y, barBd V (p+1) y = z := by
  rw [barClass,Submodule.Quotient.mk_eq_zero]
  rfl

def barHomMap {V : Type u} {W : Type v} [AddCommGroup V] [AddCommGroup W] (φ : V →+ W) (p : ℕ) :
    BarHom V p →ₗ[ℚ] BarHom W p :=
  Submodule.mapQ _ _ ((tupleMap φ (p+1)).restrict (p := LinearMap.ker (barBd V p))
    (q := LinearMap.ker (barBd W p)) (fun z hz => by
      rw [LinearMap.mem_ker] at hz ⊢
      rw [barBd_tupleMap,hz,map_zero])) (by
    rintro ⟨z,hz⟩ ⟨y,hy⟩
    refine ⟨tupleMap φ (p+2) y,?_⟩
    change barBd W (p+1) (tupleMap φ (p+2) y) = tupleMap φ (p+1) z
    rw [barBd_tupleMap]
    exact congrArg _ hy)

theorem rank_barHom_le {V W : Type u} [AddCommGroup V] [AddCommGroup W] (e : V ≃+ W) (p : ℕ) :
    Module.rank ℚ (BarHom V p) ≤ Module.rank ℚ (BarHom W p) := by
  refine LinearMap.rank_le_of_surjective (barHomMap e.symm.toAddMonoidHom p) (fun x => ?_)
  refine ⟨barHomMap e.toAddMonoidHom p x,?_⟩
  obtain ⟨⟨z,hz⟩,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change tupleMap e.symm.toAddMonoidHom (p+1) (tupleMap e.toAddMonoidHom (p+1) z) = z
  have h : (tupleMap e.symm.toAddMonoidHom (p+1)).comp (tupleMap e.toAddMonoidHom (p+1)) =
      LinearMap.id := by
    refine Finsupp.lhom_ext (fun g a => ?_)
    rw [LinearMap.comp_apply,tupleMap_single,tupleMap_single,LinearMap.id_apply]
    exact congrArg (fun g => Finsupp.single g a) (funext fun i => e.symm_apply_apply (g i))
  exact LinearMap.congr_fun h z

def barHomEquiv (V : Type) [AddCommGroup V] (p : ℕ) :
    groupHomology (Rep.trivial ℚ (Multiplicative V) ℚ) (p+1) ≃ₗ[ℚ] BarHom V p := by
  let K := groupHomology.inhomogeneousChains (Rep.trivial ℚ (Multiplicative V) ℚ)
  let S := K.sc' (p+2) (p+1) p
  have hf : ∀ x : (Fin (p+2) → V) →₀ ℚ, S.f.hom x = barBd V (p+1) x := by
    intro x
    change (K.d (p+2) (p+1)).hom x = _
    rw [groupHomology.inhomogeneousChains.d_def]
    exact inhomogeneous_d_eq V (p+1) x
  have hg : ∀ x : (Fin (p+1) → V) →₀ ℚ, S.g.hom x = barBd V p x := by
    intro x
    change (K.d (p+1) p).hom x = _
    rw [groupHomology.inhomogeneousChains.d_def]
    exact inhomogeneous_d_eq V p x
  have hk : LinearMap.ker S.g.hom =
      (LinearMap.ker (barBd V p) : Submodule ℚ ((Fin (p+1) → V) →₀ ℚ)) := by
    ext x
    exact Eq.congr_left (hg x)
  let e : LinearMap.ker S.g.hom ≃ₗ[ℚ] LinearMap.ker (barBd V p) :=
    LinearEquiv.ofEq _ _ hk
  refine (K.homologyIsoSc' (p+2) (p+1) p (by simp) (by simp) ≪≫
    S.moduleCatHomologyIso).toLinearEquiv ≪≫ₗ ?_
  refine Submodule.Quotient.equiv (LinearMap.range S.moduleCatToCycles) _ e ?_
  ext x
  constructor
  · rintro ⟨_,⟨y,rfl⟩,rfl⟩
    exact ⟨y,(hf y).symm⟩
  · rintro ⟨y,hy⟩
    exact ⟨S.moduleCatToCycles y,⟨y,rfl⟩,Subtype.ext ((hf y).trans hy)⟩

abbrev trivialRank (V : Type) [AddCommGroup V] (n : ℕ) : Cardinal :=
  Module.rank ℚ (groupHomology (Rep.trivial ℚ (Multiplicative V) ℚ) n)

theorem trivialRank_le (V : Type) [AddCommGroup V] (k : ℕ)
    (h : ∀ p, Module.rank ℚ (BarHom V p) ≤ k.choose (p+1)) (n : ℕ) :
    trivialRank V n ≤ k.choose n := by
  cases n with
  | zero =>
    refine le_of_eq ?_
    refine (groupHomology.H0IsoOfIsTrivial
      (Rep.trivial ℚ (Multiplicative V) ℚ)).toLinearEquiv.rank_eq.trans ?_
    rw [Nat.choose_zero_right,Nat.cast_one]
    exact Module.rank_self ℚ
  | succ p => exact (barHomEquiv V p).rank_eq.trans_le (h p)

section Step

variable (V : Type) [AddCommGroup V]

def stepHom : Multiplicative (V × ℤ) →* Multiplicative ℤ := (AddMonoidHom.snd V ℤ).toMultiplicative

abbrev stepSub : Subgroup (Multiplicative (V × ℤ)) := (stepHom V).ker

def stepElt (n : ℤ) : Multiplicative (V × ℤ) := Multiplicative.ofAdd (0,n)

abbrev stepInd : Rep ℚ (Multiplicative (V × ℤ)) :=
  Rep.ind (stepSub V).subtype (Rep.trivial ℚ (stepSub V) ℚ)

def stepShift : Representation ℚ (Multiplicative (V × ℤ)) (ℤ →₀ ℚ) where
  toFun h := Finsupp.lmapDomain ℚ ℚ (fun n => n + (Multiplicative.toAdd h).2)
  map_one' := by
    refine Finsupp.lhom_ext (fun n a => ?_)
    rw [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,Module.End.one_apply,toAdd_one,
      Prod.snd_zero,add_zero]
  map_mul' g h := by
    refine Finsupp.lhom_ext (fun n a => ?_)
    rw [Module.End.mul_apply,Finsupp.lmapDomain_apply,Finsupp.lmapDomain_apply,
      Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,Finsupp.mapDomain_single,
      Finsupp.mapDomain_single,toAdd_mul,Prod.snd_add,add_comm (Multiplicative.toAdd g).2,add_assoc]

def stepStart : Rep.trivial ℚ (stepSub V) ℚ ⟶
    Rep.res (stepSub V).subtype (Rep.of (stepShift V)) :=
  Rep.ofHom ⟨(Finsupp.lsingle 0 : ℚ →ₗ[ℚ] (ℤ →₀ ℚ)), fun s => by
    refine LinearMap.ext_ring ?_
    change Finsupp.single (0:ℤ) (1:ℚ) =
      Finsupp.lmapDomain ℚ ℚ (fun n => n + (Multiplicative.toAdd s.val).2) (Finsupp.single 0 1)
    have h : (Multiplicative.toAdd s.val).2 = 0 := s.property
    rw [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,h,add_zero]⟩

def stepProj : stepInd V ⟶ Rep.of (stepShift V) :=
  (Rep.indResHomEquiv (stepSub V).subtype _ _).symm (stepStart V)

def stepAug : stepInd V ⟶ Rep.trivial ℚ (Multiplicative (V × ℤ)) ℚ :=
  (Rep.indResHomEquiv (stepSub V).subtype _ _).symm
    (Rep.ofHom ⟨(LinearMap.id : ℚ →ₗ[ℚ] ℚ), fun _ => rfl⟩)

def stepMk (h : Multiplicative (V × ℤ)) : stepInd V :=
  Representation.IndV.mk (stepSub V).subtype (Rep.trivial ℚ (stepSub V) ℚ).ρ h (1:ℚ)

theorem indRes_symm_mk {G H : Type} [Group G] [Group H] (φ : G →* H) (A : Rep ℚ G)
    (B : Rep ℚ H) (f : A ⟶ Rep.res φ B) (h : H) (a : A) :
    ((Rep.indResHomEquiv φ A B).symm f).hom (Representation.IndV.mk φ A.ρ h a) =
      B.ρ h⁻¹ (f.hom a) := by
  simp [Rep.indResHomEquiv,Representation.IndV.mk]

theorem stepProj_mk (h : Multiplicative (V × ℤ)) :
    (stepProj V).hom (stepMk V h) = Finsupp.single (-(Multiplicative.toAdd h).2) 1 := by
  rw [stepProj,stepMk,indRes_symm_mk]
  change Finsupp.mapDomain (fun n : ℤ => n + (Multiplicative.toAdd h⁻¹).2)
    (Finsupp.single (0:ℤ) (1:ℚ)) = Finsupp.single (-(Multiplicative.toAdd h).2) 1
  rw [Finsupp.mapDomain_single,toAdd_inv,Prod.snd_neg,zero_add]

theorem stepAug_mk (h : Multiplicative (V × ℤ)) : (stepAug V).hom (stepMk V h) = (1:ℚ) := by
  rw [stepAug,stepMk,indRes_symm_mk]
  rfl

def stepIncl : (ℤ →₀ ℚ) →ₗ[ℚ] stepInd V :=
  Finsupp.linearCombination ℚ (fun n => stepMk V (stepElt V (-n)))

theorem stepIncl_single (n : ℤ) : stepIncl V (Finsupp.single n 1) = stepMk V (stepElt V (-n)) := by
  rw [stepIncl,Finsupp.linearCombination_single,one_smul]

theorem stepProj_incl (f : ℤ →₀ ℚ) : (stepProj V).hom (stepIncl V f) = f := by
  have h : (stepProj V).hom.toLinearMap.comp (stepIncl V) = LinearMap.id := by
    refine Finsupp.lhom_ext' (fun n => LinearMap.ext_ring ?_)
    change (stepProj V).hom (stepIncl V (Finsupp.single n 1)) = Finsupp.single n 1
    rw [stepIncl_single,stepProj_mk]
    exact congrArg (fun m => Finsupp.single m (1:ℚ)) (neg_neg n)
  exact LinearMap.congr_fun h f

theorem stepMk_sub (s : stepSub V) (h : Multiplicative (V × ℤ)) :
    stepMk V (s.val * h) = stepMk V h := by
  have e := Representation.Coinvariants.mk_self_apply
    (Representation.tprod ((Representation.leftRegular ℚ (Multiplicative (V × ℤ))).comp
      (stepSub V).subtype) (Rep.trivial ℚ (stepSub V) ℚ).ρ) s
    (MonoidAlgebra.single h 1 ⊗ₜ[ℚ] (1:ℚ))
  refine Eq.trans ?_ e
  rw [Representation.tprod_apply,TensorProduct.map_tmul,MonoidHom.comp_apply,
    Representation.ofMulAction_single]
  rfl

theorem stepIncl_surjective : Function.Surjective (stepIncl V) := by
  intro x
  have h : (stepIncl V).comp (stepProj V).hom.toLinearMap = LinearMap.id := by
    refine Representation.IndV.hom_ext (stepSub V).subtype _ (fun h => LinearMap.ext_ring ?_)
    change stepIncl V ((stepProj V).hom (stepMk V h)) = stepMk V h
    rw [stepProj_mk,stepIncl_single,neg_neg]
    let s : stepSub V := ⟨Multiplicative.ofAdd ((Multiplicative.toAdd h).1,0),rfl⟩
    have e : s.val * stepElt V (Multiplicative.toAdd h).2 = h := by
      refine Multiplicative.toAdd.injective (Prod.ext ?_ ?_)
      · exact add_zero _
      · exact zero_add _
    exact (stepMk_sub V s _).symm.trans (congrArg (stepMk V) e)
  exact ⟨(stepProj V).hom x,LinearMap.congr_fun h x⟩

def stepDiff : stepInd V ⟶ stepInd V :=
  Rep.ofHom ⟨(stepInd V).ρ (stepElt V 1) - LinearMap.id, fun h => by
    have e : (stepInd V).ρ (stepElt V 1) * (stepInd V).ρ h =
        (stepInd V).ρ h * (stepInd V).ρ (stepElt V 1) := by
      rw [← map_mul,← map_mul,mul_comm]
    refine LinearMap.ext (fun x => ?_)
    have e' := LinearMap.congr_fun e x
    rw [Module.End.mul_apply,Module.End.mul_apply] at e'
    rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.sub_apply,
      map_sub,LinearMap.id_apply,LinearMap.id_apply,e']⟩

def shiftDiff : (ℤ →₀ ℚ) →ₗ[ℚ] (ℤ →₀ ℚ) := Finsupp.lmapDomain ℚ ℚ (fun n => n+1) - LinearMap.id

theorem shiftDiff_single (n : ℤ) :
    shiftDiff (Finsupp.single n 1) = Finsupp.single (n+1) 1 - Finsupp.single n 1 := by
  rw [shiftDiff,LinearMap.sub_apply,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,
    LinearMap.id_apply]

theorem stepDiff_incl (f : ℤ →₀ ℚ) :
    (stepDiff V).hom (stepIncl V f) = stepIncl V (shiftDiff f) := by
  have h : (stepDiff V).hom.toLinearMap.comp (stepIncl V) = (stepIncl V).comp shiftDiff := by
    refine Finsupp.lhom_ext' (fun n => LinearMap.ext_ring ?_)
    change (stepInd V).ρ (stepElt V 1) (stepIncl V (Finsupp.single n 1)) -
      stepIncl V (Finsupp.single n 1) = stepIncl V (shiftDiff (Finsupp.single n 1))
    rw [shiftDiff_single,map_sub,stepIncl_single,stepIncl_single]
    refine congrArg (fun a => a - stepMk V (stepElt V (-n))) ?_
    refine (Representation.ind_mk (stepSub V).subtype _ _ _ _).trans ?_
    refine congrArg (stepMk V) (Multiplicative.toAdd.injective (Prod.ext ?_ ?_))
    · change (0:V) + -0 = 0
      rw [neg_zero,add_zero]
    · change -n + -(1:ℤ) = -(n+1)
      ring
  exact LinearMap.congr_fun h f

theorem shiftDiff_injective (f : ℤ →₀ ℚ) (hf : shiftDiff f = 0) : f = 0 := by
  by_contra h
  have hne : f.support.Nonempty := Finsupp.support_nonempty_iff.mpr h
  let m := f.support.max' hne
  have h1 := DFunLike.congr_fun hf (m+1)
  have h2 : f (m+1) = 0 := by
    refine Finsupp.notMem_support_iff.mp (fun hm => ?_)
    have := f.support.le_max' (m+1) hm
    change m+1 ≤ m at this
    omega
  have h3 : (Finsupp.lmapDomain ℚ ℚ (fun n : ℤ => n+1) f) (m+1) = f m := by
    rw [Finsupp.lmapDomain_apply]
    exact Finsupp.mapDomain_apply_of_injective (add_left_injective (1:ℤ)) f m
  rw [shiftDiff,LinearMap.sub_apply,Finsupp.sub_apply,h3,LinearMap.id_apply,h2,sub_zero,
    Finsupp.zero_apply] at h1
  exact Finsupp.mem_support_iff.mp (f.support.max'_mem hne) h1

def shiftAug : (ℤ →₀ ℚ) →ₗ[ℚ] ℚ := Finsupp.linearCombination ℚ (fun _ => (1:ℚ))

theorem shift_exact (f : ℤ →₀ ℚ) (hf : shiftAug f = 0) : ∃ g, shiftDiff g = f := by
  have hbase : ∀ n : ℤ, Finsupp.single n (1:ℚ) - Finsupp.single 0 1 ∈ LinearMap.range shiftDiff := by
    intro n
    have hs : ∀ m : ℤ, Finsupp.single (m+1) (1:ℚ) - Finsupp.single m 1 ∈
        LinearMap.range shiftDiff := fun m => ⟨Finsupp.single m 1,shiftDiff_single m⟩
    induction n using Int.induction_on with
    | zero => rw [sub_self]; exact zero_mem _
    | succ i ih =>
      have h := add_mem (hs i) ih
      rwa [sub_add_sub_cancel] at h
    | pred i ih =>
      have h := sub_mem ih (hs (-(i:ℤ)-1))
      rw [sub_add_cancel] at h
      rwa [sub_sub_sub_cancel_left] at h
  have h : LinearMap.id - shiftAug.smulRight (Finsupp.single (0:ℤ) (1:ℚ)) =
      (LinearMap.range shiftDiff).subtype.comp (Finsupp.linearCombination ℚ
        (fun n => ⟨Finsupp.single n (1:ℚ) - Finsupp.single 0 1,hbase n⟩)) := by
    refine Finsupp.lhom_ext' (fun n => LinearMap.ext_ring ?_)
    change Finsupp.single n 1 - shiftAug (Finsupp.single n 1) • Finsupp.single 0 1 =
      (LinearMap.range shiftDiff).subtype (Finsupp.linearCombination ℚ _ (Finsupp.single n 1))
    rw [shiftAug,Finsupp.linearCombination_single,Finsupp.linearCombination_single,one_smul,
      one_smul,one_smul]
    rfl
  have h1 := LinearMap.congr_fun h f
  rw [LinearMap.sub_apply,LinearMap.smulRight_apply,hf,zero_smul,sub_zero,LinearMap.id_apply] at h1
  have h2 : f ∈ LinearMap.range shiftDiff := h1 ▸ Submodule.coe_mem _
  exact h2

def stepComplex : ShortComplex (Rep ℚ (Multiplicative (V × ℤ))) :=
  ShortComplex.mk (stepDiff V) (stepAug V) (by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x => ?_))
    obtain ⟨f,rfl⟩ := stepIncl_surjective V x
    change (stepAug V).hom ((stepDiff V).hom (stepIncl V f)) = 0
    rw [stepDiff_incl]
    have h : (stepAug V).hom.toLinearMap.comp ((stepIncl V).comp shiftDiff) = 0 := by
      refine Finsupp.lhom_ext' (fun n => LinearMap.ext_ring ?_)
      change (stepAug V).hom (stepIncl V (shiftDiff (Finsupp.single n 1))) = 0
      rw [shiftDiff_single,map_sub,map_sub,stepIncl_single,stepIncl_single,stepAug_mk,stepAug_mk,
        sub_self]
    exact LinearMap.congr_fun h f)

theorem stepAug_incl (f : ℤ →₀ ℚ) : (stepAug V).hom (stepIncl V f) = shiftAug f := by
  have h : (stepAug V).hom.toLinearMap.comp (stepIncl V) = shiftAug := by
    refine Finsupp.lhom_ext' (fun n => LinearMap.ext_ring ?_)
    change (stepAug V).hom (stepIncl V (Finsupp.single n 1)) = shiftAug (Finsupp.single n 1)
    rw [stepIncl_single,stepAug_mk,shiftAug,Finsupp.linearCombination_single,one_smul]
  exact LinearMap.congr_fun h f

theorem stepComplex_shortExact : (stepComplex V).ShortExact where
  exact := by
    refine (ShortComplex.exact_map_iff_of_faithful (stepComplex V)
      (forget₂ (Rep ℚ (Multiplicative (V × ℤ))) (ModuleCat ℚ))).mp ?_
    refine (ShortComplex.moduleCat_exact_iff _).mpr (fun x hx => ?_)
    obtain ⟨f,rfl⟩ := stepIncl_surjective V x
    change (stepAug V).hom (stepIncl V f) = 0 at hx
    rw [stepAug_incl] at hx
    obtain ⟨g,hg⟩ := shift_exact f hx
    refine ⟨stepIncl V g,?_⟩
    change (stepDiff V).hom (stepIncl V g) = stepIncl V f
    rw [stepDiff_incl,hg]
  mono_f := by
    refine (Rep.mono_iff_injective _).mpr ((injective_iff_map_eq_zero (stepDiff V).hom).mpr
      (fun x hx => ?_))
    obtain ⟨f,rfl⟩ := stepIncl_surjective V x
    rw [stepDiff_incl] at hx
    have h := congrArg (stepProj V).hom hx
    rw [stepProj_incl,map_zero] at h
    rw [shiftDiff_injective f h,map_zero]
  epi_g := by
    refine (Rep.epi_iff_surjective _).mpr (fun a => ?_)
    refine ⟨stepIncl V (Finsupp.single 0 a),?_⟩
    change (stepAug V).hom (stepIncl V (Finsupp.single 0 a)) = a
    rw [stepAug_incl]
    exact (Finsupp.linearCombination_single _ _ _).trans (mul_one (show ℚ from a))

def stepSubEquiv : Additive (stepSub V) ≃+ V where
  toFun s := (Multiplicative.toAdd s.toMul.val).1
  invFun v := Additive.ofMul ⟨Multiplicative.ofAdd (v,0),rfl⟩
  left_inv s := by
    refine Additive.toMul.injective (Subtype.ext (Multiplicative.toAdd.injective
      (Prod.ext rfl ?_)))
    exact (show (Multiplicative.toAdd s.toMul.val).2 = 0 from s.toMul.property).symm
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem rank_barHom_step (k : ℕ) (h : ∀ p, Module.rank ℚ (BarHom V p) ≤ k.choose (p+1)) (p : ℕ) :
    Module.rank ℚ (BarHom (V × ℤ) p) ≤ (k+1).choose (p+1) := by
  classical
  have hsub : ∀ n, Module.rank ℚ (groupHomology (stepInd V) n) ≤ k.choose n := by
    intro n
    refine (groupHomology.indIso (stepSub V) (Rep.trivial ℚ (stepSub V) ℚ)
      n).toLinearEquiv.rank_eq.trans_le ?_
    exact trivialRank_le (Additive (stepSub V)) k
      (fun q => (rank_barHom_le (stepSubEquiv V) q).trans (h q)) n
  have hX := stepComplex_shortExact V
  let δ := groupHomology.mapShortComplex₃ hX (i := p+1) (j := p) rfl
  have hex : LinearMap.range δ.f.hom = LinearMap.ker δ.g.hom :=
    (ShortComplex.moduleCat_exact_iff_range_eq_ker δ).mp
      (groupHomology.mapShortComplex₃_exact hX rfl)
  have h1 := δ.g.hom.rank_range_add_rank_ker
  rw [← hex] at h1
  have h2 : Module.rank ℚ (LinearMap.range δ.g.hom) ≤ k.choose p :=
    (Submodule.rank_le _).trans (hsub p)
  have h3 : Module.rank ℚ (LinearMap.range δ.f.hom) ≤ k.choose (p+1) :=
    (rank_range_le δ.f.hom).trans (hsub (p+1))
  have h4 : trivialRank (V × ℤ) (p+1) ≤ k.choose p + k.choose (p+1) :=
    h1.symm.trans_le (add_le_add h2 h3)
  refine ((barHomEquiv (V × ℤ) p).rank_eq.symm.trans_le h4).trans (le_of_eq ?_)
  rw [Nat.choose_succ_succ',Nat.cast_add]

end Step

def freeSucc (k : ℕ) (T : Type) [AddCommGroup T] :
    ((Fin (k+1) → ℤ) × T) ≃+ (((Fin k → ℤ) × T) × ℤ) where
  toFun x := ((Fin.init x.1,x.2),x.1 (Fin.last k))
  invFun y := (Fin.snoc y.1.1 y.2,y.1.2)
  left_inv x := Prod.ext (Fin.snoc_init_self x.1) rfl
  right_inv y := by
    refine Prod.ext (Prod.ext ?_ rfl) ?_
    · exact Fin.init_snoc (α := fun _ => ℤ) y.2 y.1.1
    · exact Fin.snoc_last (α := fun _ => ℤ) y.2 y.1.1
  map_add' _ _ := rfl

theorem rank_barHom_free (T : Type) [AddCommGroup T] [Finite T] (k p : ℕ) :
    Module.rank ℚ (BarHom ((Fin k → ℤ) × T) p) ≤ k.choose (p+1) := by
  induction k generalizing p with
  | zero =>
    have : Subsingleton (BarHom T p) := by
      refine subsingleton_of_forall_eq 0 (fun x => ?_)
      obtain ⟨⟨z,hz⟩,rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact (barClass_eq_zero p z hz).mpr (barBd_exact_of_finite p z hz)
    refine (rank_barHom_le (AddEquiv.uniqueProd (N := Fin 0 → ℤ) (M := T)) p).trans ?_
    rw [rank_subsingleton']
    exact zero_le
  | succ k ih => exact (rank_barHom_le (freeSucc k T) p).trans (rank_barHom_step _ k ih p)

def freeGen {k p : ℕ} (T : Type) [AddCommGroup T] (S : Set.powersetCard (Fin k) p) (j : Fin p) :
    (Fin k → ℤ) × T :=
  (Pi.single (Set.powersetCard.ofFinEmbEquiv.symm S j) 1,0)

def freeCoord {k : ℕ} (T : Type) [AddCommGroup T] (i : Fin k) :
    ℚ ⊗[ℤ] ((Fin k → ℤ) × T) →ₗ[ℚ] ℚ :=
  LinearMap.liftBaseChangeEquiv ℚ
    (((Int.castAddHom ℚ).comp ((Pi.evalAddMonoidHom (fun _ : Fin k => ℤ) i).comp
      (AddMonoidHom.fst (Fin k → ℤ) T))).toIntLinearMap)

theorem freeCoord_tmul {k : ℕ} (T : Type) [AddCommGroup T] (i : Fin k) (x : (Fin k → ℤ) × T) :
    freeCoord T i ((1:ℚ) ⊗ₜ x) = (x.1 i : ℚ) := by
  exact LinearMap.liftBaseChange_one_tmul (A := ℚ) _ _

def freeDet {k p : ℕ} (T : Type) [AddCommGroup T] (S : Set.powersetCard (Fin k) p) :
    BarTensor ((Fin k → ℤ) × T) p →ₗ[ℚ] ℚ :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℚ (Fin p) ℚ).compLinearMap
    (fun j => freeCoord T (Set.powersetCard.ofFinEmbEquiv.symm S j)))

theorem freeDet_altCell {k p : ℕ} (T : Type) [AddCommGroup T]
    (S R : Set.powersetCard (Fin k) p) :
    freeDet T S (altCell _ p (freeGen T R)) = if S = R then 1 else 0 := by
  let s := Set.powersetCard.ofFinEmbEquiv.symm S
  let r := Set.powersetCard.ofFinEmbEquiv.symm R
  have h : ∀ σ : Equiv.Perm (Fin p), freeDet T S ((Equiv.Perm.sign σ : ℤ) •
      tensorCell _ p (fun i => freeGen T R (σ i))) =
      (Equiv.Perm.sign σ : ℤ) • if (∀ j, s j = r (σ j)) then (1:ℚ) else 0 := by
    intro σ
    rw [map_zsmul,tensorCell_apply,freeDet,PiTensorProduct.lift.tprod,
      MultilinearMap.compLinearMap_apply,MultilinearMap.mkPiAlgebra_apply]
    refine congrArg _ ?_
    have e : ∀ j, freeCoord T (s j) ((1:ℚ) ⊗ₜ freeGen T R (σ j)) =
        if s j = r (σ j) then (1:ℚ) else 0 := by
      intro j
      rw [freeCoord_tmul]
      change (((Pi.single (r (σ j)) 1 : Fin k → ℤ) (s j) : ℤ) : ℚ) = _
      rw [Pi.single_apply]
      split_ifs <;> simp
    rw [Finset.prod_congr rfl (fun j _ => e j),Finset.prod_boole]
    simp
  rw [altCell_apply,map_sum,Finset.sum_congr rfl (fun σ _ => h σ)]
  have key : ∀ σ : Equiv.Perm (Fin p), (∀ j, s j = r (σ j)) → S = R ∧ σ = 1 := by
    intro σ hσ
    have hsub : S.val ⊆ R.val := by
      intro x hx
      obtain ⟨j,hj⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S x).mpr hx
      refine (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem R x).mp ⟨σ j,?_⟩
      exact (hσ j).symm.trans hj
    have hSR : S = R := Subtype.ext (Finset.eq_of_subset_of_card_le hsub
      (le_of_eq (R.property.trans S.property.symm)))
    refine ⟨hSR,Equiv.ext (fun j => ?_)⟩
    have hsr : s = r := congrArg Set.powersetCard.ofFinEmbEquiv.symm hSR
    exact (r.injective (by
      rw [← hσ j,hsr]
      rfl)).symm
  by_cases hSR : S = R
  · rw [ite_eq_left hSR,Fintype.sum_eq_single (1 : Equiv.Perm (Fin p))]
    · have h1 : ∀ j, s j = r ((1 : Equiv.Perm (Fin p)) j) := fun j =>
        DFunLike.congr_fun (congrArg Set.powersetCard.ofFinEmbEquiv.symm hSR) j
      rw [ite_eq_left h1,Equiv.Perm.sign_one,Units.val_one,one_smul]
    · intro σ hσ
      rw [ite_eq_right (fun h => hσ (key σ h).2),smul_zero]
  · rw [ite_eq_right hSR]
    refine Finset.sum_eq_zero (fun σ _ => ?_)
    rw [ite_eq_right (fun h => hSR (key σ h).1),smul_zero]

theorem barBd_exact_free (T : Type) [AddCommGroup T] [Finite T] (k p : ℕ)
    (z : (Fin (p+1) → (Fin k → ℤ) × T) →₀ ℚ) (hz : barBd _ p z = 0)
    (ha : altSum _ (p+1) z = 0) : ∃ y, barBd _ (p+1) y = z := by
  classical
  let ξ : Set.powersetCard (Fin k) (p+1) → BarHom ((Fin k → ℤ) × T) p := fun S =>
    barClass p (antisym (freeGen T S)) (barBd_antisym _)
  have hlift : ∀ c : Set.powersetCard (Fin k) (p+1) → ℚ,
      ∑ S, c S • ξ S = barClass p (∑ S, c S • antisym (freeGen T S)) (by
        rw [map_sum]
        exact Finset.sum_eq_zero (fun S _ => by rw [map_smul,barBd_antisym,smul_zero])) := by
    intro c
    have e : (⟨∑ S, c S • antisym (freeGen T S),by
          rw [LinearMap.mem_ker,map_sum]
          exact Finset.sum_eq_zero (fun S _ => by rw [map_smul,barBd_antisym,smul_zero])⟩ :
          LinearMap.ker (barBd ((Fin k → ℤ) × T) p)) =
        ∑ S, c S • ⟨antisym (freeGen T S),barBd_antisym _⟩ := by
      refine Subtype.ext ?_
      rw [Submodule.coe_sum]
      rfl
    refine Eq.symm ((congrArg Submodule.Quotient.mk e).trans ?_)
    rw [← Submodule.mkQ_apply,map_sum]
    rfl
  have hcoef : ∀ (c : Set.powersetCard (Fin k) (p+1) → ℚ),
      altSum _ (p+1) (∑ S, c S • antisym (freeGen T S)) = 0 → ∀ R, c R = 0 := by
    intro c hc R
    have h := congrArg (freeDet T R) hc
    rw [map_sum,map_sum,map_zero] at h
    have e : ∀ S, freeDet T R (altSum _ (p+1) (c S • antisym (freeGen T S))) =
        if R = S then c S * ((p+1).factorial : ℚ) else 0 := by
      intro S
      rw [map_smul,map_smul,altSum_antisym,map_smul,freeDet_altCell,smul_eq_mul,smul_eq_mul]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun S _ => e S),Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_univ R)] at h
    exact (mul_eq_zero.mp h).resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hind : LinearIndependent ℚ ξ := by
    refine Fintype.linearIndependent_iff.mpr (fun c hc => ?_)
    rw [hlift,barClass_eq_zero] at hc
    obtain ⟨y,hy⟩ := hc
    refine hcoef c ?_
    rw [← hy,altSum_barBd]
  have hcard : Fintype.card (Set.powersetCard (Fin k) (p+1)) = k.choose (p+1) := by
    rw [← Nat.card_eq_fintype_card,Set.powersetCard.card,Nat.card_eq_fintype_card,Fintype.card_fin]
  have hfin : Module.Finite ℚ (BarHom ((Fin k → ℤ) × T) p) :=
    Module.rank_lt_aleph0_iff.mp
      ((rank_barHom_free T k p).trans_lt (Cardinal.natCast_lt_aleph0))
  have hspan : Submodule.span ℚ (Set.range ξ) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
    rw [finrank_span_eq_card hind,hcard]
    exact Module.finrank_le_of_rank_le (rank_barHom_free T k p)
  have hmem : barClass p z hz ∈ Submodule.span ℚ (Set.range ξ) := hspan ▸ Submodule.mem_top
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hmem
  rw [hlift] at hc
  have h0 := (Submodule.Quotient.eq _).mp hc
  obtain ⟨y,hy⟩ := h0
  change barBd _ (p+1) y = (∑ S, c S • antisym (freeGen T S)) - z at hy
  have hc0 : ∀ R, c R = 0 := by
    refine hcoef c ?_
    have h := congrArg (altSum _ (p+1)) hy
    rw [altSum_barBd,map_sub,ha,sub_zero] at h
    exact h.symm
  refine ⟨-y,?_⟩
  rw [map_neg,hy,Finset.sum_eq_zero (fun S _ => by rw [hc0 S,zero_smul]),zero_sub,neg_neg]

theorem tupleMap_injective {V : Type u} {W : Type v} [AddZeroClass V] [AddZeroClass W] (φ : V →+ W)
    (hφ : Function.Injective φ) (p : ℕ) : Function.Injective (tupleMap φ p) :=
  Finsupp.mapDomain_injective (M := ℚ) (fun _ _ h => funext fun i => hφ (congrFun h i))

theorem altSum_tupleMap {V : Type u} {W : Type v} [AddCommGroup V] [AddCommGroup W] (φ : V →+ W) (p : ℕ)
    (z : (Fin p → V) →₀ ℚ) :
    altSum W p (tupleMap φ p z) =
      PiTensorProduct.map (fun _ : Fin p => φ.toIntLinearMap.baseChange ℚ) (altSum V p z) := by
  have h : (altSum W p).comp (tupleMap φ p) =
      (PiTensorProduct.map (fun _ : Fin p => φ.toIntLinearMap.baseChange ℚ)).comp (altSum V p) := by
    refine Finsupp.lhom_ext' (fun g => LinearMap.ext_ring ?_)
    change altSum W p (tupleMap φ p (Finsupp.single g 1)) =
      PiTensorProduct.map (fun _ : Fin p => φ.toIntLinearMap.baseChange ℚ)
        (altSum V p (Finsupp.single g 1))
    rw [tupleMap_single,altSum_single,altSum_single,one_smul,one_smul,altCell_apply,altCell_apply,
      map_sum]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [map_zsmul,tensorCell_apply,tensorCell_apply,PiTensorProduct.map_tprod]
    rfl
  exact LinearMap.congr_fun h z

theorem barBd_exact {V : Type u} [AddCommGroup V] (p : ℕ) (z : (Fin (p+1) → V) →₀ ℚ)
    (hz : barBd V p z = 0) (ha : altSum V (p+1) z = 0) : ∃ y, barBd V (p+1) y = z := by
  classical
  let E : Finset V := z.support.biUnion (fun g => Finset.univ.image g)
  let U : AddSubgroup V := AddSubgroup.closure (E : Set V)
  have hfg : AddGroup.FG U := (AddSubgroup.fg_iff U).mpr ⟨E,rfl,E.finite_toSet⟩
  let i : U →+ V := U.subtype
  have hi : Function.Injective i := Subtype.val_injective
  have hrange : (z.support : Set (Fin (p+1) → V)) ⊆
      Set.range (fun (g : Fin (p+1) → U) j => i (g j)) := by
    intro g hg
    refine ⟨fun j => ⟨g j,AddSubgroup.subset_closure ?_⟩,rfl⟩
    exact Finset.mem_biUnion.mpr ⟨g,hg,Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  have hinj : Function.Injective (fun (g : Fin (p+1) → U) j => i (g j)) :=
    fun _ _ h => funext fun j => hi (congrFun h j)
  let z' : (Fin (p+1) → U) →₀ ℚ := z.comapDomain _ hinj.injOn
  have hz' : tupleMap i (p+1) z' = z := Finsupp.mapDomain_comapDomain _ hinj z hrange
  have hd : barBd U p z' = 0 := by
    refine tupleMap_injective i hi p ?_
    rw [← barBd_tupleMap,hz',hz,map_zero]
  have halt : altSum U (p+1) z' = 0 := by
    have hflat : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
    have h1 : Function.Injective (i.toIntLinearMap.baseChange ℚ) :=
      Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ) i.toIntLinearMap hi
    obtain ⟨r,hr⟩ := (i.toIntLinearMap.baseChange ℚ).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr h1)
    have h2 := altSum_tupleMap i (p+1) z'
    rw [hz',ha] at h2
    have h3 := congrArg (PiTensorProduct.map (fun _ : Fin (p+1) => r)) h2.symm
    rw [map_zero,← LinearMap.comp_apply,← PiTensorProduct.map_comp] at h3
    simpa only [hr,PiTensorProduct.map_id,LinearMap.id_apply] using h3
  obtain ⟨n,ι,_,q,hq,m,⟨e⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod U
  have : ∀ j : ι, NeZero (q j ^ m j) := fun j => ⟨pow_ne_zero _ (hq j).ne_zero⟩
  have hT : Finite (DirectSum ι (fun j => ZMod (q j ^ m j))) :=
    Finite.of_equiv _ (DFinsupp.equivFunOnFintype (β := fun j => ZMod (q j ^ m j))).symm
  let f : U ≃+ (Fin n → ℤ) × DirectSum ι (fun j => ZMod (q j ^ m j)) :=
    e.trans ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)).toAddEquiv.prodCongr (AddEquiv.refl _))
  have hf : Function.Injective f.toAddMonoidHom := f.injective
  have hback : ∀ (k : ℕ) (x : (Fin k → U) →₀ ℚ),
      tupleMap f.symm.toAddMonoidHom k (tupleMap f.toAddMonoidHom k x) = x := by
    intro k x
    have h : (tupleMap f.symm.toAddMonoidHom k).comp (tupleMap f.toAddMonoidHom k) = LinearMap.id := by
      refine Finsupp.lhom_ext (fun g a => ?_)
      rw [LinearMap.comp_apply,tupleMap_single,tupleMap_single,LinearMap.id_apply]
      exact congrArg (fun g => Finsupp.single g a) (funext fun i => f.symm_apply_apply (g i))
    exact LinearMap.congr_fun h x
  obtain ⟨y,hy⟩ := barBd_exact_free _ n p (tupleMap f.toAddMonoidHom (p+1) z')
    (by rw [barBd_tupleMap,hd,map_zero]) (by rw [altSum_tupleMap,halt,map_zero])
  refine ⟨tupleMap i (p+2) (tupleMap f.symm.toAddMonoidHom (p+2) y),?_⟩
  rw [barBd_tupleMap,barBd_tupleMap,hy,hback,hz']

theorem altSum_red {V : Type u} [AddCommGroup V] {p : ℕ} (x : (Fin p → V) →₀ ℚ) :
    altSum V p (red V p x) = altSum V p x := by
  have h : ∀ S ∈ (Finset.univ : Finset (Fin p)).powerset, S ≠ Finset.univ →
      (-1:ℚ)^(Finset.univ \ S).card •
        altSum V p (Finsupp.lmapDomain ℚ ℚ (keep (V := V) S) x) = 0 := by
    intro S _ hS
    obtain ⟨j,hj⟩ : ∃ j, j ∉ S := by
      by_contra hc
      push Not at hc
      exact hS (Finset.eq_univ_of_forall hc)
    have e : (altSum V p).comp (Finsupp.lmapDomain ℚ ℚ (keep (V := V) S)) = 0 := by
      refine Finsupp.lhom_ext' (fun g => LinearMap.ext_ring ?_)
      change altSum V p (Finsupp.lmapDomain ℚ ℚ (keep (V := V) S) (Finsupp.single g 1)) = 0
      rw [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,altSum_single,one_smul]
      exact (altCell V p).map_coord_zero j (ite_eq_right hj)
    have e' := LinearMap.congr_fun e x
    rw [LinearMap.comp_apply,LinearMap.zero_apply] at e'
    rw [e',smul_zero]
  rw [red_eq_sum,map_sum]
  simp only [map_smul]
  rw [Finset.sum_eq_single_of_mem Finset.univ (Finset.mem_powerset_self _) h]
  have e : (keep (V := V) (Finset.univ : Finset (Fin p)) : (Fin p → V) → (Fin p → V)) = id :=
    funext fun g => funext fun j => ite_eq_left (Finset.mem_univ j)
  rw [Finset.sdiff_self,Finset.card_empty,pow_zero,one_smul,e,Finsupp.lmapDomain_id,
    LinearMap.id_apply]

def altProj (V : Type u) [AddCommGroup V] (p : ℕ) : BarTensor V p →ₗ[ℚ] BarTensor V p :=
  (p.factorial : ℚ)⁻¹ • ∑ σ : Equiv.Perm (Fin p), ((Equiv.Perm.sign σ : ℤ) : ℚ) •
    (PiTensorProduct.reindex ℚ (fun _ : Fin p => ℚ ⊗[ℤ] V) σ).toLinearMap

theorem altProj_tprod {V : Type u} [AddCommGroup V] {p : ℕ} (x : Fin p → ℚ ⊗[ℤ] V) :
    altProj V p (PiTensorProduct.tprod ℚ x) = (p.factorial : ℚ)⁻¹ •
      ∑ σ : Equiv.Perm (Fin p), ((Equiv.Perm.sign σ : ℤ) : ℚ) •
        PiTensorProduct.tprod ℚ (fun i => x (σ.symm i)) := by
  rw [altProj,LinearMap.smul_apply,LinearMap.sum_apply]
  refine congrArg _ (Finset.sum_congr rfl (fun σ _ => ?_))
  rw [LinearMap.smul_apply,LinearEquiv.coe_coe,PiTensorProduct.reindex_tprod]

theorem altProj_tensorCell {V : Type u} [AddCommGroup V] {p : ℕ} (g : Fin p → V) :
    altProj V p (tensorCell V p g) = (p.factorial : ℚ)⁻¹ • altCell V p g := by
  rw [tensorCell_apply,altProj_tprod,altCell_apply]
  refine congrArg _ (Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin p))) _ _ (fun σ => ?_))
  rw [Equiv.inv_apply,Equiv.Perm.sign_inv,← Int.cast_smul_eq_zsmul ℚ]
  rfl

theorem altProj_altCell {V : Type u} [AddCommGroup V] {p : ℕ} (g : Fin p → V) :
    altProj V p (altCell V p g) = altCell V p g := by
  have h : ∀ σ : Equiv.Perm (Fin p), altProj V p ((Equiv.Perm.sign σ : ℤ) •
      tensorCell V p (fun i => g (σ i))) = (p.factorial : ℚ)⁻¹ • altCell V p g := by
    intro σ
    rw [map_zsmul,altProj_tensorCell,altCell_comp,← Int.cast_smul_eq_zsmul ℚ,smul_comm
      (p.factorial : ℚ)⁻¹,smul_smul,sign_sq,one_smul]
  conv_lhs => rw [altCell_apply]
  rw [map_sum,Finset.sum_congr rfl (fun σ _ => h σ),Finset.sum_const,Finset.card_univ,
    Fintype.card_perm,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℚ,smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),one_smul]

theorem altProj_altSum {V : Type u} [AddCommGroup V] {p : ℕ} (z : (Fin p → V) →₀ ℚ) :
    altProj V p (altSum V p z) = altSum V p z := by
  have h : (altProj V p).comp (altSum V p) = altSum V p := by
    refine Finsupp.lhom_ext' (fun g => LinearMap.ext_ring ?_)
    change altProj V p (altSum V p (Finsupp.single g 1)) = altSum V p (Finsupp.single g 1)
    rw [altSum_single,one_smul,altProj_altCell]
  exact LinearMap.congr_fun h z

theorem altProj_map {V W : Type u} [AddCommGroup V] [AddCommGroup W] (φ : V →+ W) (p : ℕ)
    (u : BarTensor V p) :
    altProj W p (PiTensorProduct.map (fun _ : Fin p => φ.toIntLinearMap.baseChange ℚ) u) =
      PiTensorProduct.map (fun _ : Fin p => φ.toIntLinearMap.baseChange ℚ) (altProj V p u) := by
  have h : (altProj W p).comp
        (PiTensorProduct.map (fun _ : Fin p => φ.toIntLinearMap.baseChange ℚ)) =
      (PiTensorProduct.map (fun _ : Fin p => φ.toIntLinearMap.baseChange ℚ)).comp
        (altProj V p) := by
    refine PiTensorProduct.ext (MultilinearMap.ext (fun x => ?_))
    change altProj W p (PiTensorProduct.map (fun _ : Fin p => φ.toIntLinearMap.baseChange ℚ)
        (PiTensorProduct.tprod ℚ x)) =
      PiTensorProduct.map (fun _ : Fin p => φ.toIntLinearMap.baseChange ℚ)
        (altProj V p (PiTensorProduct.tprod ℚ x))
    rw [PiTensorProduct.map_tprod,altProj_tprod,altProj_tprod,map_smul,map_sum]
    refine congrArg _ (Finset.sum_congr rfl (fun σ _ => ?_))
    rw [map_smul,PiTensorProduct.map_tprod]
  exact LinearMap.congr_fun h u

theorem exists_cycle_altProj {V : Type u} [AddCommGroup V] (p : ℕ) (u : BarTensor V (p+1)) :
    ∃ y : (Fin (p+1) → V) →₀ ℚ, barBd V p y = 0 ∧ altSum V (p+1) y = altProj V (p+1) u := by
  let S : Submodule ℚ (BarTensor V (p+1)) :=
    ((LinearMap.ker (barBd V p)).map (altSum V (p+1))).comap (altProj V (p+1))
  have hpure : ∀ x : Fin (p+1) → ℚ ⊗[ℤ] V, PiTensorProduct.tprod ℚ x ∈ S := by
    intro x
    have hgen : ∀ (s : Finset (Fin (p+1))) (x : Fin (p+1) → ℚ ⊗[ℤ] V),
        (∀ i ∉ s, ∃ v : V, x i = (1:ℚ) ⊗ₜ v) → PiTensorProduct.tprod ℚ x ∈ S := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro x hx
        choose g hg using fun i => hx i (Finset.notMem_empty i)
        have e : PiTensorProduct.tprod ℚ x = tensorCell V (p+1) g := by
          rw [tensorCell_apply]
          exact congrArg _ (funext hg)
        refine ⟨((p+1).factorial : ℚ)⁻¹ • ((p+1).factorial : ℚ)⁻¹ • antisym g,?_,?_⟩
        · rw [SetLike.mem_coe,LinearMap.mem_ker,map_smul,map_smul,barBd_antisym,smul_zero,smul_zero]
        · rw [map_smul,map_smul,altSum_antisym,e,altProj_tensorCell,
            inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
      | insert a s ha ih =>
        intro x hx
        have key : ∀ w : ℚ ⊗[ℤ] V, PiTensorProduct.tprod ℚ (Function.update x a w) ∈ S := by
          intro w
          induction w using TensorProduct.inductionOn with
          | tmul q v =>
            have e : q ⊗ₜ[ℤ] v = q • ((1:ℚ) ⊗ₜ[ℤ] v) := by
              rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
            rw [e,MultilinearMap.map_update_smul]
            refine S.smul_mem q (ih _ (fun i hi => ?_))
            by_cases hia : i = a
            · subst hia
              exact ⟨v,Function.update_self _ _ _⟩
            obtain ⟨v',hv'⟩ := hx i (fun h => (Finset.mem_insert.mp h).elim hia hi)
            exact ⟨v',(Function.update_of_ne hia _ _).trans hv'⟩
          | add a' b' ha' hb' =>
            rw [MultilinearMap.map_update_add]
            exact S.add_mem ha' hb'
        have h := key (x a)
        rwa [Function.update_eq_self] at h
    exact hgen Finset.univ x (fun i hi => (hi (Finset.mem_univ i)).elim)
  have hS : u ∈ S := by
    induction u using PiTensorProduct.induction_on with
    | smul_tprod r x => exact S.smul_mem r (hpure x)
    | add a b ha hb => exact S.add_mem ha hb
  obtain ⟨y,hy,he⟩ := hS
  exact ⟨y,hy,he⟩

end Novikov
