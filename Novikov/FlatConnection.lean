module

public import Novikov.Projection
public import Mathlib.Algebra.Star.Module
public import Mathlib.Basic.Real.Star
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Star
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace Novikov.FlatConnection

variable {A : Type*} [Ring A]

theorem normalizeInCorner (P D h : A)
    (hD : D*D=0) (hDh : D*h+h*D=P)
    (hPD : P*D=D) (hPh : P*h=h) :
    D*h*D=D ∧ D*h*h*D=0 ∧ (D+h*D*h)*(D+h*D*h)=P := by
  have hDHD : D*h*D=D := by
    calc
      _ = (D*h+h*D)*D := by rw [add_mul,mul_assoc h D D,hD,mul_zero,add_zero]
      _ = D := by rw [hDh,hPD]
  have hDh' : D*(h*D)=D := by rw [← mul_assoc,hDHD]
  have hDh2 : D*h*h*D=0 := by
    calc
      _ = (P-h*D)*(h*D) := by
        rw [← hDh]
        noncomm_ring
      _ = 0 := by
        rw [sub_mul]
        have hh : P*(h*D)=h*D := by rw [← mul_assoc,hPh]
        rw [hh, mul_assoc h D (h*D),hDh',sub_self]
  refine ⟨hDHD,hDh2,?_⟩
  calc
    _ = D*D+(D*h*D)*h+h*(D*h*D)+h*(D*h*h*D)*h := by noncomm_ring
    _ = P := by rw [hD,hDHD,hDh2,mul_zero,zero_mul,add_zero,zero_add,hDh]

variable [Algebra ℝ A]

noncomputable def homotopyAtFlat (P Rx Ry hx hy : A) : A :=
  let R := Ry*Rx
  (P-R)*((1/2:ℝ) • (hx+hy)+(1/2:ℝ) • (Ry*hx+hy*Rx))*(P-R)

noncomputable def QAtFlat (P D Rx Ry hx hy : A) : A :=
  let h := homotopyAtFlat P Rx Ry hx hy
  D+h*D*h

omit [Algebra ℝ A] in
theorem commutesOfContraction (P D h R : A) (hD : D*D=0)
    (hPD : P*D=D) (hDP : D*P=D) (hcon : D*h+h*D=P-R) :
    D*R=R*D := by
  have hr : R=P-(D*h+h*D) := by rw [hcon,sub_sub_cancel]
  rw [hr]
  simp only [mul_sub,sub_mul,hPD,hDP,mul_add,add_mul]
  have h1 : D*(D*h)=0 := by rw [← mul_assoc,hD,zero_mul]
  have h2 : h*D*D=0 := by rw [mul_assoc,hD,mul_zero]
  rw [h1,h2,zero_add,add_zero,mul_assoc]

theorem flatContraction (P D Rx Ry hx hy : A)
    (hP : P*P=P) (hD : D*D=0)
    (hPD : P*D=D) (hDP : D*P=D)
    (hPRy : P*Ry=Ry) (hRyP : Ry*P=Ry)
    (hPRx : P*Rx=Rx) (hRxP : Rx*P=Rx)
    (hcx : D*hx+hx*D=P-Rx) (hcy : D*hy+hy*D=P-Ry)
    (hRR : (Ry*Rx)*(Ry*Rx)=Ry*Rx)
    (hDR : D*(Ry*Rx)=0) (hRD : (Ry*Rx)*D=0) :
    let R := Ry*Rx
    let h := homotopyAtFlat P Rx Ry hx hy
    let Q := QAtFlat P D Rx Ry hx hy
    D*h+h*D=P-R ∧ h*R=0 ∧ R*h=0 ∧ Q*Q=P-R ∧ Q*R=0 := by
  let R := Ry*Rx
  let E := P-R
  let k := (1/2:ℝ) • (hx+hy)+(1/2:ℝ) • (Ry*hx+hy*Rx)
  let h := homotopyAtFlat P Rx Ry hx hy
  have hxD := commutesOfContraction P D hx Rx hD hPD hDP hcx
  have hyD := commutesOfContraction P D hy Ry hD hPD hDP hcy
  have hPR : P*R=R := by unfold R; rw [← mul_assoc,hPRy]
  have hRP : R*P=R := by unfold R; rw [mul_assoc,hRxP]
  change R*R=R at hRR
  change D*R=0 at hDR
  change R*D=0 at hRD
  have hE : E*E=E := by unfold E; rw [sub_mul,mul_sub, mul_sub, hP,hPR,hRP,hRR,sub_self,sub_zero]
  have hER : E*R=0 := by unfold E; rw [sub_mul,hPR,hRR,sub_self]
  have hRE : R*E=0 := by unfold E; rw [mul_sub,hRP,hRR,sub_self]
  have hDE : D*E=D := by unfold E; rw [mul_sub,hDP,hDR,sub_zero]
  have hED : E*D=D := by unfold E; rw [sub_mul,hPD,hRD,sub_zero]
  have hk₁ : D*(Ry*hx)+(Ry*hx)*D=Ry-R := by
    rw [← mul_assoc D Ry,hyD,mul_assoc Ry D hx,mul_assoc Ry hx D,← mul_add,hcx,mul_sub,hRyP]
  have hk₂ : D*(hy*Rx)+(hy*Rx)*D=Rx-R := by
    rw [← mul_assoc D hy,mul_assoc hy Rx D,← hxD,← mul_assoc hy D Rx,
      ← add_mul,hcy,sub_mul,hPRx]
  have hk : D*k+k*D=E := by
    unfold k E
    simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,smul_add]
    calc
      _ = (1/2:ℝ) • ((D*hx+hx*D)+(D*hy+hy*D)+(D*(Ry*hx)+(Ry*hx)*D)+(D*(hy*Rx)+(hy*Rx)*D)) := by module
      _ = _ := by rw [hcx,hcy,hk₁,hk₂]; module
  have hh : h=E*k*E := rfl
  have hDh : D*h+h*D=E := by
    rw [hh]
    calc
      _ = (D*E)*k*E+E*k*(E*D) := by noncomm_ring
      _ = D*k*E+E*k*D := by rw [hDE,hED]
      _ = (E*D)*k*E+E*k*(D*E) := by rw [hED,hDE]
      _ = E*(D*k+k*D)*E := by noncomm_ring
      _ = E := by rw [hk,hE,hE]
  have hEh : E*h=h := by rw [hh,← mul_assoc,← mul_assoc E E,hE]
  have hhR : h*R=0 := by rw [hh,mul_assoc,hER,mul_zero]
  have hRh : R*h=0 := by rw [hh,← mul_assoc,← mul_assoc R E,hRE,zero_mul,zero_mul]
  have hnorm := (normalizeInCorner E D h hD hDh hED hEh).2.2
  refine ⟨hDh,hhR,hRh,hnorm,?_⟩
  change (D+h*D*h)*R=0
  rw [add_mul,hDR,mul_assoc,hhR,mul_zero,add_zero]

section Sums

variable {G B : Type*} [Group G] [NormedRing B] [CompleteSpace B]

noncomputable def flatCoefficient (a : G → B) (g : G) : B :=
  (∑' k, a k)*a g⁻¹

theorem flatCoefficient_sum (a : G → B) (ha : Summable (fun g => ‖a g‖))
    (hp : (∑' g, a g)*(∑' g, a g)=∑' g, a g) :
    (∑' g, flatCoefficient a g)=∑' g, a g := by
  unfold flatCoefficient
  have hs : Summable (fun g : G => a g⁻¹) := (Equiv.inv G).summable_iff.mpr ha.of_norm
  rw [hs.tsum_mul_left]
  have hei : (∑' g : G, a g⁻¹)=∑' g, a g := (Equiv.inv G).tsum_eq a
  rw [hei]
  exact hp

end Sums

end Novikov.FlatConnection
