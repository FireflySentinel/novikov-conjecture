module

public import Novikov.LFormationData

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable (d : AdditiveAdjoint C)

set_option backward.isDefEq.respectTransparency false in
theorem exists_formationRegularUpperShear {P Q : Karoubi C} (a : SplitFormation d P Q)
    (r : Q⟶P) (hr : a.differential≫r≫a.differential=a.differential) :
    ∃ c : projectiveDualObj d P⟶P, pairingTranspose d c=-c ∧
      (a.pairing+c≫a.differential)≫r≫a.differential=0 := by
  let f := a.differential
  let b := a.pairing
  let e := f≫r
  let t := b≫r
  let T : (projectiveDualObj d P⟶P) →+ (projectiveDualObj d P⟶P) :=
    { toFun := pairingTranspose d
      map_zero' := pairingTranspose_zero d P P
      map_add' := pairingTranspose_add d }
  let c := -t+T t-T t≫e
  have hI := a.inclusion_projection
  unfold formationInclusion formationProjection at hI
  rw [biprod.lift_desc] at hI
  change projectiveAdjoint d f≫b+pairingTranspose d b≫f=0 at hI
  have h₀ : projectiveAdjoint d e≫t+T t≫e=0 := by
    have h := congrArg (fun z : projectiveDualObj d Q⟶Q => projectiveAdjoint d r≫z≫r) hI
    change projectiveAdjoint d (f≫r)≫b≫r+pairingTranspose d (b≫r)≫(f≫r)=0
    rw [projectiveAdjoint_comp,pairingTranspose_comp]
    simpa only [comp_add,add_comp,comp_zero,zero_comp,Category.assoc] using h
  have h₁ : projectiveAdjoint d e≫t=-(T t≫e) := by
    calc
      _ = (projectiveAdjoint d e≫t+T t≫e)-(T t≫e) := by abel
      _ = _ := by rw [h₀,zero_sub]
  have hc : pairingTranspose d c=-c := by
    change T (-t+T t-T t≫e)=-(-t+T t-T t≫e)
    rw [map_sub,map_add,map_neg]
    change -T t+pairingTranspose d (pairingTranspose d t)-
      pairingTranspose d (pairingTranspose d t≫e)=-(-t+T t-T t≫e)
    rw [pairingTranspose_transpose,pairingTranspose_comp,pairingTranspose_transpose,h₁]
    abel
  have he : e≫f=f := by
    change (f≫r)≫f=f
    rw [Category.assoc,hr]
  have hact : b+c≫f=b-b≫r≫f := by
    change b+(-t+T t-T t≫e)≫f=b-b≫r≫f
    rw [sub_comp,add_comp,neg_comp]
    have ht : (T t≫e)≫f=T t≫f := by rw [Category.assoc,he]
    rw [ht]
    change b+(-((b≫r)≫f)+T t≫f-T t≫f)=_
    rw [Category.assoc b r f]
    abel
  refine ⟨c,hc,?_⟩
  change (b+c≫f)≫r≫f=0
  rw [hact,sub_comp]
  simp only [Category.assoc]
  rw [show f≫r≫f=f from hr,sub_self]

end Novikov.AdditiveAdjoint
