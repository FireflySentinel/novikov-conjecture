module

public import Bost.KK.Descent.Factorization.CycleAlgebraCompressionCoreQuotient

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace CategoryTheory

namespace Bost.KK.Factorization

open Analytic Statement RealCStar Criterion.Universal

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "A" => cycleAlgebra c hc
local notation "B" => compact (Matrix2.E X)
local notation "P" => evenProjection c

set_option backward.isDefEq.respectTransparency false

attribute [local instance] cycleCompressionCoreFactIsCStar cycleCompressionCoreNormedAlgebraReal
  cycleCompressionCoreStarModuleReal

def matrixUnit (i j : Fin 2) (a : X.alg.carrier) : B :=
  Matrix2.ofEntries X fun m n => if m=i ∧ n=j then a else 0

theorem entry_matrixUnit (i j m n : Fin 2) (a : X.alg.carrier) :
    Matrix2.entry X (matrixUnit (X:=X) i j a) m n = if m=i ∧ n=j then a else 0 :=
  Matrix2.entry_ofEntries X _ _ _

theorem liftMatrix_matrixUnit (i j : Fin 2) (a : X.alg.carrier) :
    liftMatrix c (matrixUnit (X:=X) i j a) = liftedEntry c i j a := by
  rw [liftMatrix_apply,Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp only [entry_matrixUnit,and_self,ite_eq_left,eq_self]
    · intro n hn hn'
      rw [entry_matrixUnit,ite_eq_right (fun h => hn' h.2),map_zero]
    · simp
  · intro m hm hm'
    apply Finset.sum_eq_zero
    intro n hn
    rw [entry_matrixUnit,ite_eq_right (fun h => hm' h.1),map_zero]
  · simp

theorem liftedEntry_left_zero (j : Fin 2) (a : X.alg.carrier) :
    P*liftedEntry c 0 j a=liftedEntry c 0 j a := by
  rw [liftedEntry_apply]
  change P * (P * repHom c a * liftedSwitch c 0 j) = P * repHom c a * liftedSwitch c 0 j
  rw [← mul_assoc,← mul_assoc,evenProjection_sq]

theorem liftedEntry_right_zero (i : Fin 2) (a : X.alg.carrier) :
    liftedEntry c i 0 a*P=liftedEntry c i 0 a := by
  fin_cases i
  · rw [liftedEntry_apply]
    change (P * repHom c a * 1) * P = P * repHom c a * 1
    rw [mul_one,mul_assoc,← evenProjection_comm,← mul_assoc,evenProjection_sq]
  · have h : (1-P)*P=0 := by rw [sub_mul,one_mul,evenProjection_sq,sub_self]
    have h' : (1-P)*(1-P)=1-P := by rw [mul_sub,h,mul_one,sub_zero]
    have hcomm : repHom c a*(1-P)=(1-P)*repHom c a := by
      rw [mul_sub,sub_mul,mul_one,one_mul,evenProjection_comm]
    rw [liftedEntry_apply]
    change ((1-P) * repHom c a * c.operator) * P = (1-P) * repHom c a * c.operator
    calc
      _ = (1-P) * repHom c a * ((1-P) * c.operator) := by
        rw [mul_assoc,operator_evenProjection]
      _ = ((1-P) * (repHom c a * (1-P))) * c.operator := by
        noncomm_ring
      _ = _ := by rw [hcomm,← mul_assoc (1-P) (1-P),h']

theorem liftedProjection_idempotent (i : Fin 2) :
    liftedProjection c i*liftedProjection c i=liftedProjection c i := by
  fin_cases i
  · exact evenProjection_sq c
  · change (1-P)*(1-P)=1-P
    have h : (1-P)*P=0 := by rw [sub_mul,one_mul,evenProjection_sq,sub_self]
    rw [mul_sub,mul_one,h,sub_zero]

theorem liftedProjection_star (i : Fin 2) : star (liftedProjection c i)=liftedProjection c i := by
  fin_cases i
  · exact evenProjection_star c
  · change star (1-P)=1-P
    rw [star_sub,star_one,evenProjection_star]

theorem liftedEntry_diag (i : Fin 2) (a : X.alg.carrier) :
    liftedEntry c i i a=liftedProjection c i*repHom c a := by
  rw [liftedEntry_apply,liftedSwitch,ite_eq_left rfl,mul_one]

theorem diagRep_mul (i : Fin 2) (a b : X.alg.carrier) :
    liftedEntry c i i (a*b)=liftedEntry c i i a*liftedEntry c i i b := by
  let p := liftedProjection c i
  have h : p*repHom c a=repHom c a*p := by
    fin_cases i
    · exact evenProjection_comm c a
    · change (1-P)*repHom c a=repHom c a*(1-P)
      rw [sub_mul,mul_sub,one_mul,mul_one,evenProjection_comm]
  simp only [liftedEntry_diag,map_mul]
  change p*(repHom c a*repHom c b)=p*repHom c a*(p*repHom c b)
  rw [← mul_assoc (p*repHom c a),mul_assoc p (repHom c a) p,← h,← mul_assoc p p,liftedProjection_idempotent,mul_assoc]

theorem diagRep_star (i : Fin 2) (a : X.alg.carrier) :
    liftedEntry c i i (star a)=star (liftedEntry c i i a) := by
  rw [liftedEntry_diag,liftedEntry_diag,star_mul,liftedProjection_star,← map_star (repHom c) a]
  fin_cases i
  · exact evenProjection_comm c _
  · change (1-P)*repHom c (star a)=repHom c (star a)*(1-P)
    rw [sub_mul,mul_sub,one_mul,mul_one,evenProjection_comm]

end Bost.KK.Factorization
