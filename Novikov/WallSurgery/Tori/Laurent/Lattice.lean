module

public import Novikov.WallSurgery.Tori.Laurent.ProjectiveForm

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.Wall
open Matrix
open scoped Matrix

variable {n k : ℕ} {J J' I I' : Type} [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J']
  [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']

local notation "A" => LaurentCoeff n
local notation "Λ" => LaurentCoeff (n + 1)

theorem projClass_congr {ψ ψ' e : Matrix I I A} (he : e * e = e)
    (h : IsNonsingularProjective k ψ e) (hq : QEquiv k ψ' ψ) :
    projClass k ψ e = projClass k ψ' e :=
  projClass_iso he h e e he he he he (hq.conj e)

omit [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J'] [Fintype I] [DecidableEq I]
  [Fintype I'] [DecidableEq I'] in
theorem coefZero_conjTranspose {J I : Type*} (X : Matrix J I Λ) :
    Xᴴ.map (coef n 0) = (X.map (coef n 0))ᴴ := by
  refine Matrix.ext fun i j => ?_
  change coef n 0 (star (X j i)) = star (coef n 0 (X j i))
  rw [coef_star, neg_zero]

omit [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J'] [DecidableEq I]
  [Fintype I'] [DecidableEq I'] [Fintype I] in
theorem QEquiv.coefZero {a b : Matrix I I Λ} (h : QEquiv k a b) :
    QEquiv k (a.map (coef n 0)) (b.map (coef n 0)) := by
  obtain ⟨χ, rfl⟩ := h
  refine ⟨χ.map (coef n 0), ?_⟩
  rw [Matrix.map_add _ (_root_.map_add _), Matrix.map_sub _ (_root_.map_sub _),
    Matrix.map_smul _ _ (map_zsmul _ _), coefZero_conjTranspose]

omit [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J'] [Fintype I] [DecidableEq I]
  [Fintype I'] [DecidableEq I'] in
theorem map_incl_conjTranspose {J I : Type*} (X : Matrix J I A) : (X.map (incl n))ᴴ = Xᴴ.map (incl n) :=
  ((untwisted (freeIncl n)).map_conjTranspose X).symm

omit [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J'] [DecidableEq I] [DecidableEq I'] in
theorem coefZero_incl_mul_mul_incl (X : Matrix J I A) (Y : Matrix I I' Λ) (Z : Matrix I' J' A) :
    (X.map (incl n) * Y * Z.map (incl n)).map (coef n 0) = X * Y.map (coef n 0) * Z := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, Matrix.mul_apply, _root_.map_sum, coef_mul_incl, coef_incl_mul]

omit [DecidableEq J] [Fintype J'] [DecidableEq J'] [Fintype I] [DecidableEq I] [Fintype I']
  [DecidableEq I'] in
theorem coefZero_conj_incl (X : Matrix J J Λ) (C : Matrix J I A) :
    ((C.map (incl n))ᴴ * X * C.map (incl n)).map (coef n 0) = Cᴴ * X.map (coef n 0) * C := by
  rw [map_incl_conjTranspose, coefZero_incl_mul_mul_incl]

structure LatticeModel (P : (J → Λ) → Prop) where
  I : Type
  [fintype : Fintype I]
  [decEq : DecidableEq I]
  g : Matrix J I Λ
  e : Matrix I I A
  idem : e * e = e
  g_mul : g * e.map (incl n) = g
  mem : ∀ v : I → A, P (g *ᵥ (incl n ∘ v))
  surj : ∀ x, P x → ∃ v : I → A, g *ᵥ (incl n ∘ v) = x
  ker : ∀ v : I → A, g *ᵥ (incl n ∘ v) = 0 → e *ᵥ v = 0

attribute [instance] LatticeModel.fintype LatticeModel.decEq

namespace LatticeModel

variable {P : (J → LaurentCoeff (n + 1)) → Prop} {P' : (J' → LaurentCoeff (n + 1)) → Prop}

def psi (m : LatticeModel P) (Ψ : Matrix J J Λ) : Matrix m.I m.I A :=
  (m.gᴴ * Ψ * m.g).map (coef n 0)

def Nonsingular (m : LatticeModel P) (k : ℕ) (Ψ : Matrix J J Λ) : Prop :=
  IsNonsingularProjective k (m.psi Ψ) m.e

def cls (m : LatticeModel P) (k : ℕ) (Ψ : Matrix J J Λ) :
    EvenLGroup (1 : FreeAbelian n →* ℤˣ) k :=
  projClass k (m.psi Ψ) m.e

omit [DecidableEq J] in
theorem e_psi_e (m : LatticeModel P) (Ψ : Matrix J J Λ) :
    m.eᴴ * m.psi Ψ * m.e = m.psi Ψ := by
  change m.eᴴ * (m.gᴴ * Ψ * m.g).map (coef n 0) * m.e = (m.gᴴ * Ψ * m.g).map (coef n 0)
  rw [← coefZero_conj_incl]
  congr 1
  calc (m.e.map (incl n))ᴴ * (m.gᴴ * Ψ * m.g) * m.e.map (incl n)
      = (m.g * m.e.map (incl n))ᴴ * Ψ * (m.g * m.e.map (incl n)) := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = m.gᴴ * Ψ * m.g := by rw [m.g_mul]

omit [DecidableEq J] [DecidableEq J'] in
theorem cls_eq_of_isometry (m : LatticeModel P) (m' : LatticeModel P') {Ψ : Matrix J J Λ}
    {Ψ' : Matrix J' J' Λ} (h : m.Nonsingular k Ψ) (T : Matrix J' J Λ)
    (hT : QEquiv k (Tᴴ * Ψ' * T) Ψ) (hinj : ∀ x, P x → T *ᵥ x = 0 → x = 0)
    (hrange : ∀ y, P' y ↔ ∃ x, P x ∧ T *ᵥ x = y)
    (hP : ∀ x y, P x → P y → P (x - y)) :
    m'.Nonsingular k Ψ' ∧ m.cls k Ψ = m'.cls k Ψ' := by
  have hF (c : m.I) : ∃ v : m'.I → A, m'.g *ᵥ (incl n ∘ v) =
      T *ᵥ (m.g *ᵥ (incl n ∘ Pi.single c 1)) :=
    m'.surj _ ((hrange _).2 ⟨_, m.mem _, rfl⟩)
  have hG (c : m'.I) : ∃ v : m.I → A, T *ᵥ (m.g *ᵥ (incl n ∘ v)) =
      m'.g *ᵥ (incl n ∘ Pi.single c 1) := by
    obtain ⟨x, hx, e⟩ := (hrange _).1 (m'.mem (Pi.single c 1))
    obtain ⟨v, rfl⟩ := m.surj x hx
    exact ⟨v, e⟩
  choose f hf using hF
  choose h' hh using hG
  set C : Matrix m'.I m.I A := Matrix.of fun i c => f c i with hC
  set D : Matrix m.I m'.I A := Matrix.of fun i c => h' c i with hD
  set F := m'.e * C with hFdef
  set G := m.e * D with hGdef
  have lin {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] (X : Matrix β α Λ)
      (w : α → A) : X *ᵥ (incl n ∘ w) = ∑ c, incl n (w c) • (X *ᵥ (incl n ∘ Pi.single c 1)) := by
    conv_lhs => rw [show incl n ∘ w = ∑ c, incl n (w c) • (incl n ∘ Pi.single c (1 : A)) from by
      refine funext fun i => ?_
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro c _ hc
        simp [Pi.single_eq_of_ne hc.symm]
      · simp]
    rw [mulVec_sum]
    exact Finset.sum_congr rfl fun c _ => mulVec_smul _ _ _
  have hincl {α β γ : Type} [Fintype α] [Fintype β] (X : Matrix γ α Λ) (Y : Matrix α β A)
      (w : β → A) : (X * Y.map (incl n)) *ᵥ (incl n ∘ w) = X *ᵥ (incl n ∘ (Y *ᵥ w)) := by
    rw [← mulVec_mulVec]
    congr 1
    exact funext fun i => (RingHom.map_mulVec (incl n) Y w i).symm
  have ge (w : m.I → A) : m.g *ᵥ (incl n ∘ (m.e *ᵥ w)) = m.g *ᵥ (incl n ∘ w) := by
    rw [← hincl, m.g_mul]
  have ge' (w : m'.I → A) : m'.g *ᵥ (incl n ∘ (m'.e *ᵥ w)) = m'.g *ᵥ (incl n ∘ w) := by
    rw [← hincl, m'.g_mul]
  have gC (w : m.I → A) : m'.g *ᵥ (incl n ∘ (C *ᵥ w)) = T *ᵥ (m.g *ᵥ (incl n ∘ w)) := by
    rw [← hincl, lin (m'.g * C.map (incl n)), lin m.g, mulVec_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mulVec_smul, hincl, ← hf c, hC]
    congr 3
    exact funext fun i => by
      rw [mulVec_single_one]
      rfl
  have gD (w : m'.I → A) : T *ᵥ (m.g *ᵥ (incl n ∘ (D *ᵥ w))) = m'.g *ᵥ (incl n ∘ w) := by
    rw [← hincl, lin (m.g * D.map (incl n)), lin m'.g, mulVec_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mulVec_smul, hincl, ← hh c, hD]
    congr 4
    exact funext fun i => by
      rw [mulVec_single_one]
      rfl
  have gF (w : m.I → A) : m'.g *ᵥ (incl n ∘ (F *ᵥ w)) = T *ᵥ (m.g *ᵥ (incl n ∘ w)) := by
    rw [hFdef, ← mulVec_mulVec, ge', gC]
  have gG (w : m'.I → A) : T *ᵥ (m.g *ᵥ (incl n ∘ (G *ᵥ w))) = m'.g *ᵥ (incl n ∘ w) := by
    rw [hGdef, ← mulVec_mulVec, ge, gD]
  have ext_mat {α β : Type} [Fintype β] [DecidableEq β] {X Y : Matrix α β A}
      (h : ∀ w, X *ᵥ w = Y *ᵥ w) : X = Y :=
    Matrix.ext fun i j => by
      have := congrFun (h (Pi.single j 1)) i
      rwa [mulVec_single_one, mulVec_single_one] at this
  have inj (w w' : m.I → A) (e : m.g *ᵥ (incl n ∘ w) = m.g *ᵥ (incl n ∘ w')) :
      m.e *ᵥ w = m.e *ᵥ w' := by
    have : m.g *ᵥ (incl n ∘ (w - w')) = 0 := by
      rw [show incl n ∘ (w - w') = incl n ∘ w - incl n ∘ w' from
        funext fun i => _root_.map_sub (incl n) _ _, mulVec_sub, e, sub_self]
    have := m.ker _ this
    rwa [mulVec_sub, sub_eq_zero] at this
  have inj' (w w' : m'.I → A) (e : m'.g *ᵥ (incl n ∘ w) = m'.g *ᵥ (incl n ∘ w')) :
      m'.e *ᵥ w = m'.e *ᵥ w' := by
    have : m'.g *ᵥ (incl n ∘ (w - w')) = 0 := by
      rw [show incl n ∘ (w - w') = incl n ∘ w - incl n ∘ w' from
        funext fun i => _root_.map_sub (incl n) _ _, mulVec_sub, e, sub_self]
    have := m'.ker _ this
    rwa [mulVec_sub, sub_eq_zero] at this
  have Tinj (x y : J → Λ) (hx : P x) (hy : P y) (e : T *ᵥ x = T *ᵥ y) : x = y := by
    refine sub_eq_zero.1 (hinj _ (hP _ _ hx hy) ?_)
    rw [mulVec_sub, e, sub_self]
  have eF : m'.e * F = F := by rw [hFdef, ← Matrix.mul_assoc, m'.idem]
  have eG : m.e * G = G := by rw [hGdef, ← Matrix.mul_assoc, m.idem]
  have hGF : G * F = m.e := by
    refine ext_mat fun w => ?_
    have h1 : m.g *ᵥ (incl n ∘ ((G * F) *ᵥ w)) = m.g *ᵥ (incl n ∘ w) := by
      refine Tinj _ _ (m.mem _) (m.mem _) ?_
      rw [← mulVec_mulVec, gG, gF]
    have := inj _ _ h1
    rwa [mulVec_mulVec, ← Matrix.mul_assoc, eG] at this
  have hFG : F * G = m'.e := by
    refine ext_mat fun w => ?_
    have h1 : m'.g *ᵥ (incl n ∘ ((F * G) *ᵥ w)) = m'.g *ᵥ (incl n ∘ w) := by
      rw [← mulVec_mulVec, gF, gG]
    have := inj' _ _ h1
    rwa [mulVec_mulVec, ← Matrix.mul_assoc, eF] at this
  have hFe : F * m.e = F := by
    refine ext_mat fun w => ?_
    have h1 : m'.g *ᵥ (incl n ∘ ((F * m.e) *ᵥ w)) = m'.g *ᵥ (incl n ∘ (F *ᵥ w)) := by
      rw [← mulVec_mulVec, gF, gF, ge]
    have := inj' _ _ h1
    rwa [mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, eF] at this
  have hGe : G * m'.e = G := by
    refine ext_mat fun w => ?_
    have h1 : m.g *ᵥ (incl n ∘ ((G * m'.e) *ᵥ w)) = m.g *ᵥ (incl n ∘ (G *ᵥ w)) := by
      refine Tinj _ _ (m.mem _) (m.mem _) ?_
      rw [← mulVec_mulVec, gG, gG, ge']
    have := inj _ _ h1
    rwa [mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, eG] at this
  have gFm : m'.g * F.map (incl n) = T * m.g := by
    refine Matrix.ext fun i c => ?_
    have h1 : (m'.g * F.map (incl n)) *ᵥ (incl n ∘ Pi.single c 1) =
        (T * m.g) *ᵥ (incl n ∘ Pi.single c 1) := by
      rw [hincl, gF, mulVec_mulVec]
    have h2 : incl n ∘ (Pi.single c (1 : A)) = Pi.single c 1 :=
      funext fun j => by
        rcases eq_or_ne j c with rfl | hj
        · simp
        · simp [Pi.single_eq_of_ne hj]
    rw [h2, mulVec_single_one, mulVec_single_one] at h1
    exact congrFun h1 i
  have hq : QEquiv k (Fᴴ * m'.psi Ψ' * F) (m.eᴴ * m.psi Ψ * m.e) := by
    have e1 : Fᴴ * m'.psi Ψ' * F = (m.gᴴ * (Tᴴ * Ψ' * T) * m.g).map (coef n 0) := by
      change Fᴴ * (m'.gᴴ * Ψ' * m'.g).map (coef n 0) * F = _
      rw [← coefZero_conj_incl]
      congr 1
      calc (F.map (incl n))ᴴ * (m'.gᴴ * Ψ' * m'.g) * F.map (incl n)
          = (m'.g * F.map (incl n))ᴴ * Ψ' * (m'.g * F.map (incl n)) := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = m.gᴴ * (Tᴴ * Ψ' * T) * m.g := by
            rw [gFm]
            simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [e1, e_psi_e]
    exact (hT.conj m.g).coefZero
  exact ⟨IsNonsingularProjective.of_iso h F G hGF hFG hFe hq,
    projClass_iso m.idem h F G hGF hFG hFe hGe hq⟩

theorem cls_sum {J₁ J₂ : Type} [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂]
    {P₁ : (J₁ → Λ) → Prop} {P₂ : (J₂ → Λ) → Prop} {P : (J → Λ) → Prop} (m₁ : LatticeModel P₁)
    (m₂ : LatticeModel P₂) (m : LatticeModel P) {Ψ : Matrix J J Λ} {Ψ₁ : Matrix J₁ J₁ Λ}
    {Ψ₂ : Matrix J₂ J₂ Λ} (h₁ : m₁.Nonsingular k Ψ₁) (h₂ : m₂.Nonsingular k Ψ₂)
    (T₁ : Matrix J J₁ Λ) (T₂ : Matrix J J₂ Λ) (hT₁ : QEquiv k (T₁ᴴ * Ψ * T₁) Ψ₁)
    (hT₂ : QEquiv k (T₂ᴴ * Ψ * T₂) Ψ₂)
    (hperp : ∀ x y, P₁ x → P₂ y → coef n 0 (star (T₁ *ᵥ x) ⬝ᵥ symm k Ψ *ᵥ (T₂ *ᵥ y)) = 0)
    (hrange : ∀ z, P z ↔ ∃ x y, P₁ x ∧ P₂ y ∧ T₁ *ᵥ x + T₂ *ᵥ y = z)
    (hinj : ∀ x y, P₁ x → P₂ y → T₁ *ᵥ x + T₂ *ᵥ y = 0 → x = 0 ∧ y = 0) :
    m.Nonsingular k Ψ ∧ m.cls k Ψ = m₁.cls k Ψ₁ + m₂.cls k Ψ₂ := by
  set g : Matrix J (m₁.I ⊕ m₂.I) Λ := fromCols (T₁ * m₁.g) (T₂ * m₂.g) with hg
  set e : Matrix (m₁.I ⊕ m₂.I) (m₁.I ⊕ m₂.I) A := Matrix.fromBlocks m₁.e 0 0 m₂.e with he
  have gv (v : m₁.I ⊕ m₂.I → A) : g *ᵥ (incl n ∘ v) =
      T₁ *ᵥ (m₁.g *ᵥ (incl n ∘ (v ∘ Sum.inl))) +
        T₂ *ᵥ (m₂.g *ᵥ (incl n ∘ (v ∘ Sum.inr))) := by
    rw [hg, fromCols_mulVec, mulVec_mulVec, mulVec_mulVec]
    rfl
  have idem : e * e = e := by
    simp only [he, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      m₁.idem, m₂.idem]
  have g_mul : g * e.map (incl n) = g := by
    rw [hg, he, fromBlocks_map, Matrix.map_zero _ (map_zero _),
      Matrix.map_zero _ (map_zero _), fromCols_mul_fromBlocks]
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_assoc, m₁.g_mul, m₂.g_mul]
  set mm : LatticeModel P :=
    { I := m₁.I ⊕ m₂.I
      g := g
      e := e
      idem := idem
      g_mul := g_mul
      mem := fun v => (hrange _).2 ⟨_, _, m₁.mem _, m₂.mem _, (gv v).symm⟩
      surj := fun z hz => by
        obtain ⟨x, y, hx, hy, rfl⟩ := (hrange z).1 hz
        obtain ⟨a, rfl⟩ := m₁.surj x hx
        obtain ⟨b, rfl⟩ := m₂.surj y hy
        exact ⟨Sum.elim a b, gv _⟩
      ker := fun v hv => by
        rw [gv] at hv
        obtain ⟨h1, h2⟩ := hinj _ _ (m₁.mem _) (m₂.mem _) hv
        rw [he, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add,
          m₁.ker _ h1, m₂.ker _ h2]
        exact Sum.elim_zero_zero }
  have block : mm.psi Ψ = Matrix.fromBlocks
      ((m₁.gᴴ * (T₁ᴴ * Ψ * T₁) * m₁.g).map (coef n 0))
      ((m₁.gᴴ * (T₁ᴴ * Ψ * T₂) * m₂.g).map (coef n 0))
      ((m₂.gᴴ * (T₂ᴴ * Ψ * T₁) * m₁.g).map (coef n 0))
      ((m₂.gᴴ * (T₂ᴴ * Ψ * T₂) * m₂.g).map (coef n 0)) := by
    change (gᴴ * Ψ * g).map (coef n 0) = _
    rw [← fromBlocks_map, hg, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul,
      fromRows_mul_fromCols]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  have off : (m₁.gᴴ * (T₁ᴴ * Ψ * T₂) * m₂.g).map (coef n 0) +
      sign k • ((m₂.gᴴ * (T₂ᴴ * Ψ * T₁) * m₁.g).map (coef n 0))ᴴ = 0 := by
    rw [← coefZero_conjTranspose, ← Matrix.map_smul (coef n 0) _ (map_zsmul _ _),
      ← Matrix.map_add _ (_root_.map_add _)]
    have e1 : m₁.gᴴ * (T₁ᴴ * Ψ * T₂) * m₂.g +
        sign k • (m₂.gᴴ * (T₂ᴴ * Ψ * T₁) * m₁.g)ᴴ =
        (T₁ * m₁.g)ᴴ * symm k Ψ * (T₂ * m₂.g) := by
      simp only [symm, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_add,
        Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [e1]
    refine Matrix.ext fun a b => ?_
    have h2 (c : m₂.I) : incl n ∘ (Pi.single c (1 : A)) = Pi.single c 1 :=
      funext fun j => by
        rcases eq_or_ne j c with rfl | hj
        · simp
        · simp [Pi.single_eq_of_ne hj]
    have h1 (c : m₁.I) : incl n ∘ (Pi.single c (1 : A)) = Pi.single c 1 :=
      funext fun j => by
        rcases eq_or_ne j c with rfl | hj
        · simp
        · simp [Pi.single_eq_of_ne hj]
    have := hperp _ _ (m₁.mem (Pi.single a 1)) (m₂.mem (Pi.single b 1))
    rw [h1, h2, mulVec_mulVec, mulVec_mulVec, mulVec_single_one, mulVec_single_one] at this
    rw [Matrix.map_apply, Matrix.zero_apply, Matrix.mul_assoc]
    refine Eq.trans (congrArg (coef n 0) ?_) this
    rw [← Matrix.mul_assoc (symm k Ψ)]
    rfl
  have hq : QEquiv k (mm.psi Ψ) (Matrix.fromBlocks (m₁.psi Ψ₁) 0 0 (m₂.psi Ψ₂)) := by
    rw [block]
    refine (qEquiv_fromBlocks_offDiagonal _ _ _ _).trans ?_
    rw [off]
    exact QEquiv.fromBlocks (hT₁.conj m₁.g).coefZero (hT₂.conj m₂.g).coefZero
  have hsum : IsNonsingularProjective k
      (Matrix.fromBlocks (m₁.psi Ψ₁) 0 0 (m₂.psi Ψ₂)) e := IsNonsingularProjective.sum h₁ h₂
  have hmm : mm.Nonsingular k Ψ := by
    refine IsNonsingularProjective.of_iso hsum e e idem idem idem ?_
    exact hq.conj e
  have hcls : mm.cls k Ψ = m₁.cls k Ψ₁ + m₂.cls k Ψ₂ := by
    change projClass k (mm.psi Ψ) e = _
    rw [projClass_congr idem hmm hq.symm']
    exact projClass_sum m₁.idem m₂.idem h₁ h₂
  have one : QEquiv k ((1 : Matrix J J Λ)ᴴ * Ψ * 1) Ψ :=
    QEquiv.of_eq (by rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one])
  obtain ⟨hm, hc⟩ := cls_eq_of_isometry mm m hmm 1 one (fun x _ h => by rwa [one_mulVec] at h)
    (fun y => ⟨fun hy => ⟨y, hy, one_mulVec _⟩, fun ⟨x, hx, e⟩ => by
      rw [one_mulVec] at e
      exact e ▸ hx⟩)
    (fun x y hx hy => by
      obtain ⟨a, b, ha, hb, rfl⟩ := (hrange x).1 hx
      obtain ⟨c, d, hc, hd, rfl⟩ := (hrange y).1 hy
      obtain ⟨u, rfl⟩ := m₁.surj a ha
      obtain ⟨v, rfl⟩ := m₂.surj b hb
      obtain ⟨u', rfl⟩ := m₁.surj c hc
      obtain ⟨v', rfl⟩ := m₂.surj d hd
      refine (hrange _).2 ⟨_, _, m₁.mem (u - u'), m₂.mem (v - v'), ?_⟩
      rw [show incl n ∘ (u - u') = incl n ∘ u - incl n ∘ u' from
          funext fun i => _root_.map_sub (incl n) _ _,
        show incl n ∘ (v - v') = incl n ∘ v - incl n ∘ v' from
          funext fun i => _root_.map_sub (incl n) _ _]
      simp only [mulVec_sub]
      abel)
  exact ⟨hm, hc ▸ hcls⟩

end LatticeModel

end Novikov.WallSurgery.Tori
