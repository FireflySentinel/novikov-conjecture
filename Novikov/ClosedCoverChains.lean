module

public import OAI.Topology.SingularHomology.Excision

@[expose] public section

noncomputable section

open Set Function OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.ClosedCover

universe u

variable (R : Type u) [CommRing R]

section Sum

variable {C : Complex R}

theorem quasiIso_inclusionOfLE_congr {A A' B B' : Subcomplex C} (hA : A = A') (hB : B = B')
    (h : A ≤ B) (h' : A' ≤ B') (q : (Subcomplex.inclusionOfLE h').QuasiIso) :
    (Subcomplex.inclusionOfLE h).QuasiIso := by
  subst hA hB
  exact q

theorem quasiIso_inclusionOfLE_trans {A B B' : Subcomplex C} (h₁ : A ≤ B) (h₂ : B ≤ B')
    (h : A ≤ B') (q₁ : (Subcomplex.inclusionOfLE h₁).QuasiIso)
    (q₂ : (Subcomplex.inclusionOfLE h₂).QuasiIso) : (Subcomplex.inclusionOfLE h).QuasiIso := by
  have e : Subcomplex.inclusionOfLE h =
      (Subcomplex.inclusionOfLE h₂).comp (Subcomplex.inclusionOfLE h₁) :=
    ChainMap.ext (funext fun _ => LinearMap.ext fun _ => rfl)
  rw [e]
  exact ChainMap.quasiIso_comp _ _ q₁ q₂

def directSumMap {A B A' B' : Complex R} (a : ChainMap A A') (b : ChainMap B B') :
    ChainMap (DirectSum.complex A B) (DirectSum.complex A' B') :=
  ⟨fun n => (a.f n).prodMap (b.f n), fun n x => Prod.ext (a.comm n x.1) (b.comm n x.2)⟩

theorem quasiIso_directSumMap {A B A' B' : Complex R} {a : ChainMap A A'} {b : ChainMap B B'}
    (ha : a.QuasiIso) (hb : b.QuasiIso) : (directSumMap R a b).QuasiIso := by
  intro n
  have h : ∀ x, DirectSum.homologyEquiv A' B' n ((directSumMap R a b).homologyMap n x) =
      Prod.map (a.homologyMap n) (b.homologyMap n) (DirectSum.homologyEquiv A B n x) := by
    intro x
    obtain ⟨c, hc, rfl⟩ := (DirectSum.complex A B).exists_representative n x
    rfl
  have e : (directSumMap R a b).homologyMap n =
      (DirectSum.homologyEquiv A' B' n).symm ∘
        Prod.map (a.homologyMap n) (b.homologyMap n) ∘ DirectSum.homologyEquiv A B n := by
    funext x
    exact (LinearEquiv.eq_symm_apply _).mpr (h x)
  rw [e]
  exact (DirectSum.homologyEquiv A' B' n).symm.bijective.comp
    (((ha n).prodMap (hb n)).comp (DirectSum.homologyEquiv A B n).bijective)

theorem quasiIso_sup {A B A' B' : Subcomplex C} (hA : A ≤ A') (hB : B ≤ B')
    (qa : (Subcomplex.inclusionOfLE hA).QuasiIso) (qb : (Subcomplex.inclusionOfLE hB).QuasiIso)
    (qab : (Subcomplex.inclusionOfLE (inf_le_inf hA hB)).QuasiIso) :
    (Subcomplex.inclusionOfLE (sup_le_sup hA hB)).QuasiIso :=
  ShortExact.quasiIso_right (Subcomplex.shortExact_sum A B) (Subcomplex.shortExact_sum A' B')
    (a := Subcomplex.inclusionOfLE (inf_le_inf hA hB))
    (b := directSumMap R (Subcomplex.inclusionOfLE hA) (Subcomplex.inclusionOfLE hB))
    (c := Subcomplex.inclusionOfLE (sup_le_sup hA hB))
    (ChainMap.ext rfl)
    (ChainMap.ext (funext fun n => LinearMap.ext fun x => Subtype.ext (by
      change (x.1.1 + x.2.1 : C.M n) = x.1.1 + x.2.1
      rfl))) qab (quasiIso_directSumMap R qa qb)

end Sum

end Novikov.ClosedCover
