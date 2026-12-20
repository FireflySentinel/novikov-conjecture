module

public import Novikov.PathConvergence

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open scoped BigOperators

theorem growth_weight_bound (d m c k : ℕ) (hk : k ≤ m+c) :
    (1+(k:ℝ))^((3/4:ℝ)*k)  ≤ 
      ((1+(c:ℝ))^(c+1))^(d+m+1) * (1+(d:ℝ)+m)^c * (1+(m:ℝ))^((3/4:ℝ)*m) := by
  let A : ℝ := 1+c
  let M : ℝ := 1+m
  let N : ℝ := 1+(d:ℝ)+m
  have hA : 1 ≤ A := by unfold A; linarith [Nat.cast_nonneg (α:=ℝ) c]
  have hM : 1 ≤ M := by unfold M; linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hN : 1 ≤ N := by unfold N; linarith [Nat.cast_nonneg (α:=ℝ) d,Nat.cast_nonneg (α:=ℝ) m]
  have hAM : 1 ≤ A*M := by nlinarith
  have hk' : (k:ℝ) ≤ (m:ℝ)+c := by exact_mod_cast hk
  have hbase : 1+(k:ℝ) ≤ A*M := by unfold A M; nlinarith
  have he : (3/4:ℝ)*(k:ℝ) ≤ (3/4:ℝ)*((m:ℝ)+c) := by linarith
  calc
    _  ≤  (A*M)^((3/4:ℝ)*(k:ℝ)) := Real.rpow_le_rpow (by positivity) hbase (by positivity)
    _  ≤  (A*M)^((3/4:ℝ)*((m:ℝ)+c)) := Real.rpow_le_rpow_of_exponent_le hAM he
    _ = A^((3/4:ℝ)*((m:ℝ)+c)) * (M^((3/4:ℝ)*m)*M^((3/4:ℝ)*c)) := by
      rw [Real.mul_rpow (by positivity) (by positivity),mul_add,← Real.rpow_add (by positivity : 0<M)]
    _  ≤  A^((m+c:ℕ):ℝ) * (M^((3/4:ℝ)*m)*M^(c:ℝ)) := by
      gcongr <;> (push_cast; linarith)
    _ = A^(m+c) * (M^((3/4:ℝ)*m)*M^c) := by rw [Real.rpow_natCast,Real.rpow_natCast]
    _  ≤  (A^(c+1))^(d+m+1) * (M^((3/4:ℝ)*m)*N^c) := by
      rw [← pow_mul]
      gcongr
      · have : m+c ≤ (c+1)*(d+m+1) := by nlinarith
        exact this
      · unfold M N; linarith
    _ = _ := by unfold A M N; ring

theorem pair_fixed_majorant_arithmetic (nx ny mx my kx ky lx ly c m : ℕ) (C D : ℝ)
    (hC : 1 ≤ C) (hD : 1 ≤ D) (hm : mx+my=m) (hk : kx+ky ≤ m+c)
    (hlx : lx ≤ 3*m+c+1) (hly : ly ≤ 3*m+c+1) :
    ((2:ℝ)^(nx+2*mx)*D^(lx+kx)*(1+(kx:ℝ))^((3/4:ℝ)*kx)*(1+(nx:ℝ)+mx)*C^(nx+mx+1))*
    ((2:ℝ)^(ny+2*my)*D^(ly+ky)*(1+(ky:ℝ))^((3/4:ℝ)*ky)*(1+(ny:ℝ)+my)*C^(ny+my+1))  ≤ 
    fixedCoefficientMajorant (4*C^2*D^(9+3*c)*(1+(c:ℝ))^(c+1)) (nx+ny) (c+2) m := by
  let d := nx+ny
  let k := kx+ky
  let N : ℝ := 1+(d:ℝ)+m
  have hN : 1 ≤ N := by unfold N; linarith [Nat.cast_nonneg (α:=ℝ) d,Nat.cast_nonneg (α:=ℝ) m]
  have hKx : (1+(kx:ℝ))^((3/4:ℝ)*kx)  ≤  (1+(k:ℝ))^((3/4:ℝ)*kx) := by
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    unfold k; push_cast; linarith
  have hKy : (1+(ky:ℝ))^((3/4:ℝ)*ky)  ≤  (1+(k:ℝ))^((3/4:ℝ)*ky) := by
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    unfold k; push_cast; linarith
  have hpolyx : 1+(nx:ℝ)+mx ≤ N := by unfold N d; push_cast; exact_mod_cast show 1+nx+mx ≤ 1+(nx+ny)+m by omega
  have hpolyy : 1+(ny:ℝ)+my ≤ N := by unfold N d; push_cast; exact_mod_cast show 1+ny+my ≤ 1+(nx+ny)+m by omega
  have hDexp : lx+kx+ly+ky ≤ (9+3*c)*(d+m+1) := by
    have h : lx+kx+ly+ky ≤ 7*m+3*c+2 := by omega
    unfold d; nlinarith
  calc
    _  ≤  ((2:ℝ)^(nx+2*mx)*D^(lx+kx)*(1+(k:ℝ))^((3/4:ℝ)*kx)*N*C^(nx+mx+1))*
        ((2:ℝ)^(ny+2*my)*D^(ly+ky)*(1+(k:ℝ))^((3/4:ℝ)*ky)*N*C^(ny+my+1)) := by gcongr
    _ = (2:ℝ)^(d+2*m)*D^(lx+kx+ly+ky)*(1+(k:ℝ))^((3/4:ℝ)*k)*N^2*C^(d+m+2) := by
      have h₂ : (2:ℝ)^(nx+2*mx)*2^(ny+2*my)=(2:ℝ)^(d+2*m) := by rw [← pow_add]; congr 1; unfold d; omega
      have hD' : D^(lx+kx)*D^(ly+ky)=D^(lx+kx+ly+ky) := by rw [← pow_add]; congr 1; omega
      have hC' : C^(nx+mx+1)*C^(ny+my+1)=C^(d+m+2) := by rw [← pow_add]; congr 1; unfold d; omega
      have hW : (1+(k:ℝ))^((3/4:ℝ)*kx)*(1+(k:ℝ))^((3/4:ℝ)*ky)=(1+(k:ℝ))^((3/4:ℝ)*k) := by
        rw [← Real.rpow_add (by positivity : 0<1+(k:ℝ))]
        congr 1
        unfold k; push_cast; ring
      calc
        _ = ((2:ℝ)^(nx+2*mx)*2^(ny+2*my))*(D^(lx+kx)*D^(ly+ky))*
            ((1+(k:ℝ))^((3/4:ℝ)*kx)*(1+(k:ℝ))^((3/4:ℝ)*ky))*N^2*(C^(nx+mx+1)*C^(ny+my+1)) := by ring
        _ = _ := by rw [h₂,hD',hW,hC']
    _  ≤  (4:ℝ)^(d+m+1)*(D^(9+3*c))^(d+m+1)*
        (((1+(c:ℝ))^(c+1))^(d+m+1)*N^c*(1+(m:ℝ))^((3/4:ℝ)*m))*N^2*(C^2)^(d+m+1) := by
      have h₂ : (2:ℝ)^(d+2*m) ≤ (4:ℝ)^(d+m+1) := by
        rw [show (4:ℝ)=2^2 by norm_num,← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hC' : C^(d+m+2) ≤ (C^2)^(d+m+1) := by rw [← pow_mul]; exact pow_le_pow_right₀ hC (by omega)
      have hD' : D^(lx+kx+ly+ky) ≤ (D^(9+3*c))^(d+m+1) := by rw [← pow_mul]; exact pow_le_pow_right₀ hD hDexp
      have hW := growth_weight_bound d m c k hk
      gcongr
    _ = _ := by
      unfold fixedCoefficientMajorant
      change _=(4*C^2*D^(9+3*c)*(1+(c:ℝ))^(c+1))^(d+m+1)*N^(c+2)*(1+(m:ℝ))^((3/4:ℝ)*m)
      rw [pow_add N c 2,mul_pow,mul_pow,mul_pow]
      ring

end Novikov.PathCalculus
