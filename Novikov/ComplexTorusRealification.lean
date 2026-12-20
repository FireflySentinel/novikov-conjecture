module

public import Novikov.PontryaginTorusComparison

@[expose] public section

noncomputable section

namespace Novikov.PontryaginDef

def complexPlaneCoordinates (n : ℕ) : Fin n × Fin 2 ≃ Fin (2*n) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))

def complexTorusRealCoordinates {n : ℕ} (v : Fin n → ℂ) : Fiber (2*n) :=
  fun k =>
    let i := (complexPlaneCoordinates n).symm k
    if i.2=0 then (v i.1).re else (v i.1).im

theorem complexTorusRealCoordinates_apply {n : ℕ} (v : Fin n → ℂ)
    (i : Fin n) (a : Fin 2) :
    complexTorusRealCoordinates v (realCoordinate i a) =
      if a=0 then (v i).re else (v i).im := by
  change complexTorusRealCoordinates v (complexPlaneCoordinates n (i,a)) = _
  simp only [complexTorusRealCoordinates,Equiv.symm_apply_apply]

theorem complexTorusRealCoordinates_left {n : ℕ} (v : Fin n → ℂ) (i : Fin n) :
    planeComplexVector (complexTorusRealCoordinates v) i=v i := by
  unfold planeComplexVector
  rw [complexTorusRealCoordinates_apply,complexTorusRealCoordinates_apply]
  simp only [ite_eq_right (by decide : (1 : Fin 2)≠0)]
  exact Complex.re_add_im (v i)

def complexTorusRealHomeomorph (n : ℕ) : (Fin n → ℂ) ≃ₜ Fiber (2*n) where
  toFun := complexTorusRealCoordinates
  invFun v := fun i => planeComplexVector v i
  left_inv v := funext (complexTorusRealCoordinates_left v)
  right_inv v := planeComplexVector_injective n (funext (complexTorusRealCoordinates_left _))
  continuous_toFun := by
    apply continuous_pi
    intro k
    obtain ⟨⟨i,a⟩,rfl⟩ := (complexPlaneCoordinates n).surjective k
    change Continuous (fun v => complexTorusRealCoordinates v (realCoordinate i a))
    simp only [complexTorusRealCoordinates_apply]
    split_ifs
    · exact Complex.continuous_re.comp (continuous_apply i)
    · exact Complex.continuous_im.comp (continuous_apply i)
  continuous_invFun := by
    apply continuous_pi
    intro i
    exact (Complex.continuous_ofReal.comp (continuous_apply (realCoordinate i 0))).add
      ((Complex.continuous_ofReal.comp (continuous_apply (realCoordinate i 1))).mul continuous_const)

theorem complexTorusRealHomeomorph_zero (n : ℕ) : complexTorusRealHomeomorph n 0=0 := by
  apply planeComplexVector_injective n
  funext i
  change planeComplexVector (complexTorusRealCoordinates 0) i=planeComplexVector 0 i
  rw [complexTorusRealCoordinates_left]
  simp [planeComplexVector]

theorem complexTorusRealHomeomorph_smul {n : ℕ} (z : Circle) (v : Fin n → ℂ) :
    complexTorusRealHomeomorph n ((z : ℂ) • v) =
      torusRotation (fun _ => realCircleHomeomorph.symm z) (complexTorusRealHomeomorph n v) := by
  apply planeComplexVector_injective n
  funext i
  change planeComplexVector (complexTorusRealCoordinates ((z : ℂ) • v)) i =
    planeComplexVector (torusRotation (fun _ => realCircleHomeomorph.symm z)
      (complexTorusRealCoordinates v)) i
  simp only [planeComplexVector_torusRotation,complexTorusRealCoordinates_left,
    realCircleHomeomorph.apply_symm_apply,Pi.smul_apply,smul_eq_mul]

end Novikov.PontryaginDef
