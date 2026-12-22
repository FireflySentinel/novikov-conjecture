module

public import Novikov.SerreClass.VectorK

@[expose] public section

noncomputable section

open Matrix Set Function Topology
open scoped ComplexOrder

namespace Novikov.Serre.VectorK

variable {X Y Z A B : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace A] [TopologicalSpace B]

def Bundle.pull (f : C(Y,X)) (p : Bundle X) : Bundle Y where
  n := p.n
  proj := p.proj.comp f
  idem y := p.idem (f y)
  herm y := p.herm (f y)

theorem Equivalent.pull (f : C(Y,X)) {p q : Bundle X} (h : Equivalent p q) :
    Equivalent (p.pull f) (q.pull f) := by
  obtain ⟨v,hv⟩ := h
  exact ⟨v.comp f,fun y => hv (f y)⟩

def classPull (f : C(Y,X)) : Classes X →+ Classes Y where
  toFun := Quotient.map (Bundle.pull f) fun _ _ h => Equivalent.pull f h
  map_zero' := rfl
  map_add' a b := by
    induction a, b using Quotient.inductionOn₂ with
    | h p q => rfl

def pull (f : C(Y,X)) : K X →+ K Y :=
  Algebra.GrothendieckAddGroup.lift
    ((Algebra.GrothendieckAddGroup.of (M := Classes Y)).comp (classPull f))

theorem pull_cls (f : C(Y,X)) (p : Bundle X) : pull f (cls p) = cls (p.pull f) :=
  DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply
    ((Algebra.GrothendieckAddGroup.of (M := Classes Y)).comp (classPull f))) (Quotient.mk _ p)

def constantBundle (X : Type) [TopologicalSpace X] (m : ℕ) : Bundle X where
  n := m
  proj := ContinuousMap.const X 1
  idem _ := Matrix.one_mul 1
  herm _ := Matrix.conjTranspose_one

theorem cls_eq_cls_iff (p q : Bundle X) :
    cls p = cls q ↔ ∃ r : Bundle X, Equivalent (p.add r) (q.add r) := by
  unfold cls
  refine ((AddLocalization.addMonoidOf (⊤ : AddSubmonoid (Classes X))).eq_iff_exists).trans ?_
  constructor
  · rintro ⟨⟨c,_⟩,h⟩
    change c + (Quotient.mk (bundleSetoid X) p : Classes X) =
      c + Quotient.mk (bundleSetoid X) q at h
    induction c using Quotient.inductionOn with
    | h r =>
      refine ⟨r,Quotient.exact (s := bundleSetoid X) ?_⟩
      change (Quotient.mk (bundleSetoid X) p : Classes X) + Quotient.mk (bundleSetoid X) r =
        Quotient.mk (bundleSetoid X) q + Quotient.mk (bundleSetoid X) r
      rw [add_comm,add_comm (Quotient.mk (bundleSetoid X) q : Classes X)]
      exact h
  · rintro ⟨r,h⟩
    refine ⟨⟨(Quotient.mk (bundleSetoid X) r : Classes X),AddSubmonoid.mem_top _⟩,?_⟩
    change (Quotient.mk (bundleSetoid X) r : Classes X) + Quotient.mk (bundleSetoid X) p =
      Quotient.mk (bundleSetoid X) r + Quotient.mk (bundleSetoid X) q
    rw [add_comm,add_comm (Quotient.mk (bundleSetoid X) r : Classes X)]
    exact Quotient.sound (s := bundleSetoid X) h

theorem exists_complement (p : Bundle X) :
    ∃ q : Bundle X, Equivalent (p.add q) (constantBundle X p.n) := by
  let q : Bundle X :=
    { n := p.n
      proj := ⟨fun x => 1 - p.proj x,continuous_const.sub p.proj.continuous⟩
      idem := fun x => by
        change (1 - p.proj x) * (1 - p.proj x) = 1 - p.proj x
        rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
          Matrix.one_mul,p.idem,sub_self,sub_zero]
      herm := fun x => by
        change (1 - p.proj x)ᴴ = 1 - p.proj x
        rw [conjTranspose_sub,conjTranspose_one,p.herm] }
  refine ⟨q,?_⟩
  let row : X → Matrix (Fin p.n) (Fin (p.n+p.n)) ℂ := fun x =>
    (fromCols (p.proj x) (1 - p.proj x)).submatrix id finSumFinEquiv.symm
  have crow : Continuous row := by
    refine Continuous.matrix_submatrix (continuous_matrix fun i j => ?_) _ _
    cases j with
    | inl j => exact p.proj.continuous.matrix_elem i j
    | inr j => exact (continuous_const.sub p.proj.continuous).matrix_elem i j
  refine ⟨⟨row,crow⟩,fun x => ?_⟩
  have idem := p.idem x
  have herm := p.herm x
  have comp : (1 - p.proj x) * (1 - p.proj x) = 1 - p.proj x := q.idem x
  have z1 : p.proj x * (1 - p.proj x) = 0 := by
    rw [Matrix.mul_sub,Matrix.mul_one,idem,sub_self]
  have z2 : (1 - p.proj x) * p.proj x = 0 := by
    rw [Matrix.sub_mul,Matrix.one_mul,idem,sub_self]
  have ct : (row x)ᴴ = (fromRows (p.proj x) (1 - p.proj x)).submatrix finSumFinEquiv.symm id := by
    change ((fromCols (p.proj x) (1 - p.proj x)).submatrix id finSumFinEquiv.symm)ᴴ = _
    rw [conjTranspose_submatrix,conjTranspose_fromCols_eq_fromRows_conjTranspose,herm,
      show (1 - p.proj x)ᴴ = 1 - p.proj x from q.herm x]
  constructor
  · change (row x)ᴴ * row x = blockMat (p.proj x) (1 - p.proj x)
    rw [ct]
    change (fromRows (p.proj x) (1 - p.proj x)).submatrix finSumFinEquiv.symm (Equiv.refl _) *
      (fromCols (p.proj x) (1 - p.proj x)).submatrix (Equiv.refl _) finSumFinEquiv.symm = _
    rw [submatrix_mul_equiv,fromRows_mul_fromCols,idem,z1,z2,comp]
    rfl
  · change row x * (row x)ᴴ = 1
    rw [ct]
    change (fromCols (p.proj x) (1 - p.proj x)).submatrix (Equiv.refl _) finSumFinEquiv.symm *
      (fromRows (p.proj x) (1 - p.proj x)).submatrix finSumFinEquiv.symm (Equiv.refl _) = 1
    rw [submatrix_mul_equiv,fromCols_mul_fromRows,idem,comp,add_sub_cancel]
    exact submatrix_one_equiv _

theorem exists_trivial_of_cls_eq {p : Bundle X} {m : ℕ} (h : cls p = cls (constantBundle X m)) :
    ∃ c : ℕ, Equivalent (p.add (constantBundle X c)) (constantBundle X (m+c)) := by
  obtain ⟨r,hr⟩ := (cls_eq_cls_iff _ _).mp h
  obtain ⟨s,hs⟩ := exists_complement r
  have sum : Equivalent (constantBundle X (m + r.n))
      ((constantBundle X m).add (constantBundle X r.n)) := by
    refine equivalent_of_reindex (finCongr rfl) fun x => ?_
    change blockMat (1 : Matrix (Fin m) (Fin m) ℂ) (1 : Matrix (Fin r.n) (Fin r.n) ℂ) =
      reindex (finCongr rfl) (finCongr rfl) (1 : Matrix (Fin (m+r.n)) (Fin (m+r.n)) ℂ)
    rw [finCongr_refl,reindex_refl_refl]
    unfold blockMat
    rw [fromBlocks_one,reindex_apply,submatrix_one_equiv]
  refine ⟨r.n,?_⟩
  have e : (Quotient.mk _ p + Quotient.mk _ (constantBundle X r.n) : Classes X) =
      Quotient.mk _ (constantBundle X (m+r.n)) := by
    have h1 : (Quotient.mk _ (constantBundle X r.n) : Classes X) =
        Quotient.mk _ r + Quotient.mk _ s := (Quotient.sound (s := bundleSetoid X) hs).symm
    have h2 : (Quotient.mk _ p + Quotient.mk _ r : Classes X) =
        Quotient.mk _ (constantBundle X m) + Quotient.mk _ r :=
      Quotient.sound (s := bundleSetoid X) hr
    rw [h1,← add_assoc,h2,add_assoc,← h1]
    exact (Quotient.sound (s := bundleSetoid X) sum).symm
  exact Quotient.exact (s := bundleSetoid X) e

structure Collapse (q : C(A × B, Z)) (a₀ : A) (b₀ : B) : Prop where
  quotient : IsQuotientMap q
  wedge : ∀ a b, a = a₀ ∨ b = b₀ → q (a,b) = q (a₀,b₀)
  fibre : ∀ x y, q x = q y → x = y ∨ (x.1 = a₀ ∨ x.2 = b₀) ∧ (y.1 = a₀ ∨ y.2 = b₀)

theorem Collapse.descend {q : C(A × B, Z)} {a₀ : A} {b₀ : B} (hq : Collapse q a₀ b₀)
    {W : Type*} [TopologicalSpace W] (f : C(A × B, W))
    (hf : ∀ a b, a = a₀ ∨ b = b₀ → f (a,b) = f (a₀,b₀)) :
    ∃ g : C(Z, W), ∀ x, g (q x) = f x := by
  have compat : ∀ x y, q x = q y → f x = f y := by
    intro x y h
    rcases hq.fibre x y h with rfl | ⟨hx,hy⟩
    · rfl
    · exact (hf x.1 x.2 hx).trans (hf y.1 y.2 hy).symm
  have surj := hq.quotient.surjective
  refine ⟨hq.quotient.lift f (fun x y h => compat x y h),fun x => ?_⟩
  exact DFunLike.congr_fun (hq.quotient.lift_comp f (fun x y h => compat x y h)) x

theorem trivial_of_pull_trivial {q : C(A × B, Z)} {a₀ : A} {b₀ : B} (hq : Collapse q a₀ b₀)
    (p : Bundle Z) (m : ℕ) (h : Equivalent (p.pull q) (constantBundle (A × B) m)) :
    Equivalent p (constantBundle Z m) := by
  obtain ⟨v0,hv⟩ := h
  let v : C(A × B, Matrix (Fin m) (Fin p.n) ℂ) := v0
  set v₀ := v (a₀,b₀) with hv₀
  set P₀ := p.proj (q (a₀,b₀)) with hP₀
  have v1 : ∀ x, (v x)ᴴ * v x = p.proj (q x) := fun x => (hv x).1
  have v2 : ∀ x, v x * (v x)ᴴ = (1 : Matrix (Fin m) (Fin m) ℂ) := fun x => (hv x).2
  have vw : ∀ a b, a = a₀ ∨ b = b₀ → (v (a,b))ᴴ * v (a,b) = P₀ := by
    intro a b hab
    rw [v1,hq.wedge a b hab]
  have v₀P : v₀ * P₀ = v₀ :=
    isometry_mul_proj (v1 (a₀,b₀)) (p.idem _) (p.herm _)
  let u : C(A, Matrix (Fin m) (Fin m) ℂ) :=
    ⟨fun a => v₀ * (v (a,b₀))ᴴ,continuous_const.matrix_mul
      (v.continuous.comp (continuous_id.prodMk continuous_const)).matrix_conjTranspose⟩
  let w : C(B, Matrix (Fin m) (Fin m) ℂ) :=
    ⟨fun b => v₀ * (v (a₀,b))ᴴ,continuous_const.matrix_mul
      (v.continuous.comp (continuous_const.prodMk continuous_id)).matrix_conjTranspose⟩
  have unit : ∀ y : Matrix (Fin m) (Fin p.n) ℂ, yᴴ * y = P₀ → y * yᴴ = 1 →
      (v₀ * yᴴ) * (v₀ * yᴴ)ᴴ = 1 ∧ (v₀ * yᴴ)ᴴ * (v₀ * yᴴ) = 1 := by
    intro y h1 h2
    have a : (v₀ * yᴴ) * (v₀ * yᴴ)ᴴ = 1 := by
      rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc yᴴ,h1,
        ← Matrix.mul_assoc,v₀P]
      exact v2 (a₀,b₀)
    exact ⟨a,mul_eq_one_comm.mp a⟩
  have uu : ∀ a, u a * (u a)ᴴ = 1 ∧ (u a)ᴴ * u a = 1 := fun a =>
    unit _ (vw a b₀ (Or.inr rfl)) (v2 _)
  have ww : ∀ b, w b * (w b)ᴴ = 1 ∧ (w b)ᴴ * w b = 1 := fun b =>
    unit _ (vw a₀ b (Or.inl rfl)) (v2 _)
  have u₀ : u a₀ = 1 := v2 (a₀,b₀)
  have w₀ : w b₀ = 1 := v2 (a₀,b₀)
  let v' : C(A × B, Matrix (Fin m) (Fin p.n) ℂ) :=
    ⟨fun x => u x.1 * w x.2 * v x,
      ((u.continuous.comp continuous_fst).matrix_mul
        (w.continuous.comp continuous_snd)).matrix_mul v.continuous⟩
  have const : ∀ a b, a = a₀ ∨ b = b₀ → v' (a,b) = v' (a₀,b₀) := by
    have at0 : v' (a₀,b₀) = v₀ := by
      change u a₀ * w b₀ * v (a₀,b₀) = v₀
      rw [u₀,w₀,Matrix.one_mul,Matrix.one_mul]
    have left : ∀ a, v' (a,b₀) = v₀ := by
      intro a
      change u a * w b₀ * v (a,b₀) = v₀
      rw [w₀,Matrix.mul_one]
      change v₀ * (v (a,b₀))ᴴ * v (a,b₀) = v₀
      rw [Matrix.mul_assoc,vw a b₀ (Or.inr rfl),v₀P]
    have right : ∀ b, v' (a₀,b) = v₀ := by
      intro b
      change u a₀ * w b * v (a₀,b) = v₀
      rw [u₀,Matrix.one_mul]
      change v₀ * (v (a₀,b))ᴴ * v (a₀,b) = v₀
      rw [Matrix.mul_assoc,vw a₀ b (Or.inl rfl),v₀P]
    rintro a b (rfl | rfl)
    · rw [at0]
      exact right b
    · rw [at0]
      exact left a
  obtain ⟨V,hV⟩ := hq.descend v' const
  have key : ∀ x : A × B, (v' x)ᴴ * v' x = p.proj (q x) ∧
      v' x * (v' x)ᴴ = (1 : Matrix (Fin m) (Fin m) ℂ) := by
    intro x
    change (u x.1 * w x.2 * v x)ᴴ * (u x.1 * w x.2 * v x) = p.proj (q x) ∧
      u x.1 * w x.2 * v x * (u x.1 * w x.2 * v x)ᴴ = 1
    have U : (u x.1 * w x.2)ᴴ * (u x.1 * w x.2) = 1 := by
      rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (u x.1)ᴴ,(uu x.1).2,Matrix.one_mul,
        (ww x.2).2]
    constructor
    · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (u x.1 * w x.2)ᴴ,U,Matrix.one_mul]
      exact v1 x
    · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (v x),v2,Matrix.one_mul]
      exact mul_eq_one_comm.mp U
  refine ⟨V,fun z => ?_⟩
  obtain ⟨x,rfl⟩ := hq.quotient.surjective z
  have h := key x
  rw [← hV x] at h
  exact h

end Novikov.Serre.VectorK
