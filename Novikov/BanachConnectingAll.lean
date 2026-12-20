module

public import Novikov.BanachConnectingNaturality

@[expose] public section

noncomputable section

namespace Novikov.Banach

section Degree

variable (X : ℤ → Type*) [∀ n, AddCommGroup (X n)]

def degreeAddEquiv {n m : ℤ} (h : n=m) : X n ≃+ X m := by
  subst m
  exact AddEquiv.refl _

@[simp]
theorem degreeAddEquiv_rfl (n : ℤ) : degreeAddEquiv X (rfl : n=n)=AddEquiv.refl _ := rfl

variable {X} {Y : ℤ → Type*} [∀ n, AddCommGroup (Y n)]

theorem degreeAddEquiv_natural (f : ∀ n, X n→+Y n) {n m : ℤ} (h : n=m) (x : X n) :
    f m (degreeAddEquiv X h x)=degreeAddEquiv Y h (f n x) := by subst m; rfl

end Degree

section Parity

variable {B K : ℤ → Type*} [∀ n, AddCommGroup (B n)] [∀ n, AddCommGroup (K n)]
  (δ₀ : ∀ k : ℤ, B (2*k) →+ K (1+2*(k-1)))
  (δ₁ : ∀ k : ℤ, B (1+2*k) →+ K (2*k))

def parityConnecting (n : ℤ) : B n→+K (n-1) :=
  if h : n%2=0 then
    transportedAddMap (degreeAddEquiv B (show 2*(n/2)=n by omega))
      (degreeAddEquiv K (show 1+2*(n/2-1)=n-1 by omega)) (δ₀ (n/2))
  else
    transportedAddMap (degreeAddEquiv B (show 1+2*(n/2)=n by omega))
      (degreeAddEquiv K (show 2*(n/2)=n-1 by omega)) (δ₁ (n/2))

private theorem transportedConnecting_reindex {a b : ℤ → ℤ}
    (δ : ∀ j, B (a j) →+ K (b j)) {j k n : ℤ} (h : j=k)
    (ha : a j=a k) (hb : b j=n) (hb' : b k=n) :
    transportedAddMap (degreeAddEquiv B ha) (degreeAddEquiv K hb) (δ j) =
      (degreeAddEquiv K hb').toAddMonoidHom.comp (δ k) := by
  subst j
  simp [transportedAddMap]

theorem parityConnecting_even (k : ℤ) :
    parityConnecting δ₀ δ₁ (2*k)=
      (degreeAddEquiv K (show 1+2*(k-1)=2*k-1 by omega)).toAddMonoidHom.comp (δ₀ k) := by
  have h₀ : (2*k)%2=0 := by omega
  have h₁ : (2*k)/2=k := by omega
  unfold parityConnecting
  rw [dite_eq_left h₀]
  exact transportedConnecting_reindex (a:=fun j => 2*j) (b:=fun j => 1+2*(j-1)) δ₀ h₁
    (by omega) (by omega) (by omega)

theorem parityConnecting_odd (k : ℤ) :
    parityConnecting δ₀ δ₁ (1+2*k)=
      (degreeAddEquiv K (show 2*k=1+2*k-1 by omega)).toAddMonoidHom.comp (δ₁ k) := by
  have h₀ : (1+2*k)%2≠0 := by omega
  have h₁ : (1+2*k)/2=k := by omega
  unfold parityConnecting
  rw [dite_eq_right h₀]
  exact transportedConnecting_reindex (a:=fun j => 1+2*j) (b:=fun j => 2*j) δ₁ h₁
    (by omega) (by omega) (by omega)

variable {B' K' : ℤ → Type*} [∀ n, AddCommGroup (B' n)] [∀ n, AddCommGroup (K' n)]
  (δ₀' : ∀ k : ℤ, B' (2*k) →+ K' (1+2*(k-1)))
  (δ₁' : ∀ k : ℤ, B' (1+2*k) →+ K' (2*k))
  (b : ∀ n, B n →+ B' n) (r : ∀ n, K n →+ K' n)
  (h₀ : ∀ k x, r (1+2*(k-1)) (δ₀ k x)=δ₀' k (b (2*k) x))
  (h₁ : ∀ k x, r (2*k) (δ₁ k x)=δ₁' k (b (1+2*k) x))

include h₀ h₁ in
theorem parityConnecting_natural (n : ℤ) (x : B n) :
    r (n-1) (parityConnecting δ₀ δ₁ n x)=parityConnecting δ₀' δ₁' n (b n x) := by
  by_cases h : n%2=0
  · obtain ⟨k,rfl⟩ : ∃ k : ℤ, n=2*k := ⟨n/2,by omega⟩
    rw [parityConnecting_even,parityConnecting_even,
      AddMonoidHom.comp_apply,AddMonoidHom.comp_apply]
    change r (2*k-1) (degreeAddEquiv K _ (δ₀ k x))=degreeAddEquiv K' _ (δ₀' k (b (2*k) x))
    rw [degreeAddEquiv_natural,h₀]
  · obtain ⟨k,rfl⟩ : ∃ k : ℤ, n=1+2*k := ⟨n/2,by omega⟩
    rw [parityConnecting_odd,parityConnecting_odd,
      AddMonoidHom.comp_apply,AddMonoidHom.comp_apply]
    change r (1+2*k-1) (degreeAddEquiv K _ (δ₁ k x))=degreeAddEquiv K' _ (δ₁' k (b (1+2*k) x))
    rw [degreeAddEquiv_natural,h₁]

end Parity

section Exact

variable {A B K : ℤ→Type*} [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
  [∀ n, AddCommGroup (K n)]
  (q : ∀ n, A n→+B n) (i : ∀ n, K n→+A n)
  (δ₀ : ∀ k : ℤ, B (2*k) →+ K (1+2*(k-1)))
  (δ₁ : ∀ k : ℤ, B (1+2*k) →+ K (2*k))
  (h₀ : ∀ k, Function.Exact (q (2*k)) (δ₀ k))
  (h₁ : ∀ k, Function.Exact (δ₀ k) (i (1+2*(k-1))))
  (h₂ : ∀ k, Function.Exact (q (1+2*k)) (δ₁ k))
  (h₃ : ∀ k, Function.Exact (δ₁ k) (i (2*k)))

theorem exactConnecting_transport {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    (a : U→+V) {m n : ℤ} (h : m=n) (δ : V→+K m)
    (hq : Function.Exact a δ) (hi : Function.Exact δ (i m)) :
    Function.Exact a ((degreeAddEquiv K h).toAddMonoidHom.comp δ) ∧
      Function.Exact ((degreeAddEquiv K h).toAddMonoidHom.comp δ) (i n) := by
  subst n
  simpa [degreeAddEquiv] using And.intro hq hi

include h₀ h₁ h₂ h₃ in
theorem parityConnecting_exact (n : ℤ) :
    Function.Exact (q n) (parityConnecting δ₀ δ₁ n) ∧
      Function.Exact (parityConnecting δ₀ δ₁ n) (i (n-1)) := by
  by_cases h : n%2=0
  · obtain ⟨k,rfl⟩ : ∃ k : ℤ, n=2*k := ⟨n/2,by omega⟩
    rw [parityConnecting_even]
    exact exactConnecting_transport i (q (2*k)) (show 1+2*(k-1)=2*k-1 by omega)
      (δ₀ k) (h₀ k) (h₁ k)
  · obtain ⟨k,rfl⟩ : ∃ k : ℤ, n=1+2*k := ⟨n/2,by omega⟩
    rw [parityConnecting_odd]
    exact exactConnecting_transport i (q (1+2*k)) (show 2*k=1+2*k-1 by omega)
      (δ₁ k) (h₂ k) (h₃ k)

end Exact

end Novikov.Banach
