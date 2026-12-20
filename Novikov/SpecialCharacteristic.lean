module

public import Novikov.SpecialClassifying
public import Novikov.SmoothPontryagin

@[expose] public section

noncomputable section

namespace Novikov.PontryaginDef

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex Matrix Convexity
open scoped Simplicial ComplexConjugate

theorem torusDiagonalClassifying_natural {A : Type} [TopologicalSpace A] [Monoid A] [ContinuousMul A] {r r' : ℕ}
    (θ : (Fin r → RealCircle) →+ (Fin r' → RealCircle)) (hθ : Continuous θ) (f : UnitaryMatrices r →ₜ* A)
    (f' : UnitaryMatrices r' →ₜ* A)
    (h : ∀ t, f' (torusUnitaryDiagonal r' (θ t))=f (torusUnitaryDiagonal r t)) :
    additiveBarMap θ hθ ≫ torusDiagonalClassifying r' ≫ monoidClassifyingMap f'=
      torusDiagonalClassifying r ≫ monoidClassifyingMap f := by
  apply NatTrans.ext
  funext q
  apply ConcreteCategory.hom_ext
  intro p
  let p' : AdditiveBarSimplex (Fin r → RealCircle) q.unop := p
  refine singleObj_functor_ext (fun i j u => ?_)
  refine ContinuousMap.ext fun x => ?_
  change f' (torusUnitaryDiagonal r' (θ (p'.vertices j x)-θ (p'.vertices i x)))=
    f (torusUnitaryDiagonal r (p'.vertices j x-p'.vertices i x))
  rw [←map_sub]
  exact h _

def specialRealificationLinear (r : ℕ) : (Fin r → ℂ) ≃ₗ[ℝ] Fiber (2*r) :=
  { (complexTorusRealHomeomorph r).toEquiv with
    map_add' := fun v w => by
      funext k
      change complexTorusRealCoordinates (v+w) k=complexTorusRealCoordinates v k+complexTorusRealCoordinates w k
      unfold complexTorusRealCoordinates
      dsimp only
      split_ifs
      · exact Complex.add_re _ _
      · exact Complex.add_im _ _
    map_smul' := fun c v => by
      funext k
      change complexTorusRealCoordinates (c • v) k=c*complexTorusRealCoordinates v k
      unfold complexTorusRealCoordinates
      dsimp only
      split_ifs
      · exact Complex.smul_re c _
      · exact Complex.smul_im c _ }

theorem unitaryRealification_det {r : ℕ} (a : UnitaryMatrices r) :
    (unitaryRealificationMatrix r a).val.det=1 := by
  have h : Matrix.toLin' (unitaryRealificationMatrix r a).val=
      (specialRealificationLinear r).toLinearMap ∘ₗ (a.val.mulVecLin.restrictScalars ℝ) ∘ₗ
        (specialRealificationLinear r).symm.toLinearMap := by
    refine LinearMap.ext fun v => ?_
    exact unitaryRealificationMatrix_mulVec r a v
  rw [←LinearMap.det_toLin',h,LinearMap.det_conj,LinearMap.det_restrictScalars,Algebra.norm_complex_apply,
    ←Matrix.toLin'_apply',LinearMap.det_toLin']
  have h₁ := Matrix.det_of_mem_unitary a.property
  have h₂ : a.val.det*conj a.val.det=1 := (Unitary.mem_iff.mp h₁).2
  rw [Complex.mul_conj] at h₂
  exact_mod_cast h₂

def specialRealification (r : ℕ) : UnitaryMatrices r →ₜ* specialMatrices (2*r) where
  toFun a := ⟨unitaryRealificationHom r a,(mem_specialMatrices _).mpr (unitaryRealification_det a)⟩
  map_one' := Subtype.ext (map_one (unitaryRealificationHom r))
  map_mul' a b := Subtype.ext (map_mul (unitaryRealificationHom r) a b)
  continuous_toFun := (unitaryRealificationHom r).continuous.subtype_mk _

theorem orthogonalCongr_det {N M : ℕ} (h : N=M) (a : OrthogonalMatrices N) :
    (orthogonalCongr h a).val.det=a.val.det := by
  subst h
  rfl

theorem orthogonalInclude_det {d N : ℕ} (h : d≤N) (a : OrthogonalMatrices d) :
    (orthogonalInclude d N h a).val.det=a.val.det := by
  change (orthogonalCongr (Nat.add_sub_cancel' h) (matrixBlockSum d (N-d) (a,1))).val.det=_
  rw [orthogonalCongr_det,matrixBlockSum_det,
    show (1 : OrthogonalMatrices (N-d)).val=1 from rfl,det_one,mul_one]

def specialInclude {d N : ℕ} (h : d≤N) : specialMatrices d →ₜ* specialMatrices N where
  toFun g := ⟨orthogonalInclude d N h g.val,(mem_specialMatrices _).mpr (by
    rw [orthogonalInclude_det,specialMatrices_det])⟩
  map_one' := Subtype.ext (map_one (orthogonalInclude d N h))
  map_mul' a b := Subtype.ext (map_mul (orthogonalInclude d N h) a.val b.val)
  continuous_toFun := ((orthogonalInclude d N h).continuous.comp continuous_subtype_val).subtype_mk _

theorem specialInclude_val {d N : ℕ} (h : d≤N) (g : specialMatrices d) (i j : Fin N) :
    (specialInclude h g).val.val i j=
      if hij : i.val<d ∧ j.val<d then g.val.val ⟨i.val,hij.1⟩ ⟨j.val,hij.2⟩ else if i=j then 1 else 0 :=
  (orthogonalInclude_val h g.val i j).trans
    (dite_congr rfl (fun _ => rfl) fun _ => if_congr Fin.ext_iff.symm rfl rfl)

theorem specialMatrices_ext {d : ℕ} {a b : specialMatrices d} (h : ∀ i j, a.val.val i j=b.val.val i j) : a=b :=
  Subtype.ext (Subtype.ext (Matrix.ext h))

theorem specialInclude_comp {d e N : ℕ} (h₁ : d≤e) (h₂ : e≤N) :
    (specialInclude h₂).comp (specialInclude h₁)=specialInclude (h₁.trans h₂) := by
  refine ContinuousMonoidHom.ext fun g => specialMatrices_ext fun i j => ?_
  change (specialInclude h₂ (specialInclude h₁ g)).val.val i j=(specialInclude (h₁.trans h₂) g).val.val i j
  simp only [specialInclude_val]
  by_cases h : i.val<d ∧ j.val<d
  · rw [dite_eq_left h,dite_eq_left (show i.val<e ∧ j.val<e by omega),dite_eq_left h]
  · rw [dite_eq_right h]
    by_cases h' : i.val<e ∧ j.val<e
    · rw [dite_eq_left h',dite_eq_right h]
      exact if_congr (by simp only [Fin.ext_iff]) rfl rfl
    · rw [dite_eq_right h']

theorem specialInclude_self (d : ℕ) :
    specialInclude (le_refl d)=ContinuousMonoidHom.id (specialMatrices d) := by
  refine ContinuousMonoidHom.ext fun g => specialMatrices_ext fun i j => ?_
  change (specialInclude (le_refl d) g).val.val i j=g.val.val i j
  rw [specialInclude_val,dite_eq_left ⟨i.isLt,j.isLt⟩]

theorem specialInclude_succ (d : ℕ) : specialInclude (Nat.le_succ d)=specialStabilize d := by
  refine ContinuousMonoidHom.ext fun g => specialMatrices_ext fun i j => ?_
  rw [specialInclude_val,specialStabilize_val]
  cases i using Fin.lastCases with
  | last =>
    rw [dite_eq_right (fun h => lt_irrefl d h.1)]
    cases j using Fin.lastCases with
    | last => rw [ite_eq_left rfl,blockOne_last_column,one_apply_eq]
    | cast j => rw [ite_eq_right (Fin.castSucc_lt_last j).ne',blockOne_last_castSucc]
  | cast i =>
    cases j using Fin.lastCases with
    | last =>
      rw [dite_eq_right (fun h => lt_irrefl d h.2),ite_eq_right (Fin.castSucc_lt_last i).ne,
        blockOne_last_column,one_apply_ne (Fin.castSucc_lt_last i).ne]
    | cast j =>
      rw [dite_eq_left ⟨i.isLt,j.isLt⟩,blockOne_castSucc]
      rfl

theorem specialInclude_homology_bijective {k N : ℕ} (h : k≤N) (n : ℕ) (hn : n<k) :
    Function.Bijective (freeHomologyMap (monoidClassifyingMap (specialInclude h)) n) := by
  induction N, h using Nat.le_induction with
  | base =>
    rw [specialInclude_self,monoidClassifyingMap_id]
    refine ⟨fun a b e => ?_,fun a => ⟨a,freeHomologyMap_id_apply _ _ _⟩⟩
    rwa [freeHomologyMap_id_apply,freeHomologyMap_id_apply] at e
  | succ N h ih =>
    have he : specialInclude (h.trans (Nat.le_succ N))=(specialStabilize N).comp (specialInclude h) := by
      rw [←specialInclude_succ,specialInclude_comp]
    have h₁ : ⇑(freeHomologyMap (monoidClassifyingMap (specialInclude (h.trans (Nat.le_succ N)))) n)=
        freeHomologyMap (monoidClassifyingMap (specialStabilize N)) n ∘
          freeHomologyMap (monoidClassifyingMap (specialInclude h)) n := by
      funext x
      rw [he,monoidClassifyingMap_comp,freeHomologyMap_comp_apply]
      rfl
    rw [h₁]
    exact (specialStabilize_homology_bijective N n (by omega)).comp ih

def torusSpecialClassifying (r N : ℕ) (h : 2*r≤N) :
    torusClassifyingSimplicialSet r ⟶ monoidClassifying (specialMatrices N) :=
  torusDiagonalClassifying r ≫ monoidClassifyingMap ((specialInclude h).comp (specialRealification r))

def specialConjugate {N : ℕ} {A : Type} [TopologicalSpace A] [Monoid A] (b : specialMatrices N)
    (f : A →ₜ* specialMatrices N) : A →ₜ* specialMatrices N where
  toFun a := b*f a*b⁻¹
  map_one' := by rw [map_one,mul_one,mul_inv_cancel]
  map_mul' x y := by
    rw [map_mul]
    simp only [mul_assoc,inv_mul_cancel_left]
  continuous_toFun := (continuous_const.mul f.continuous).mul continuous_const

theorem specialConjugate_homology {N : ℕ} {A : Type} [TopologicalSpace A] [Monoid A] [ContinuousMul A]
    (b : specialMatrices N) (f g : A →ₜ* specialMatrices N) (h : ∀ a, g a=b*f a*b⁻¹) (n : ℕ)
    (x : (freeSimplicialComplex (monoidClassifying A)).homology n) :
    freeHomologyMap (monoidClassifyingMap f) n x=freeHomologyMap (monoidClassifyingMap g) n x :=
  ConcreteCategory.congr_hom (freeSimplicialHomologyMap_homotopy
    (conjugationHomotopy f g b b⁻¹ (mul_inv_cancel b) (inv_mul_cancel b) h) n) x

theorem torusSpecial_conjugate {r r' N : ℕ} (θ : (Fin r → RealCircle) →+ (Fin r' → RealCircle))
    (hθ : Continuous θ) (hr : 2*r≤N) (hr' : 2*r'≤N) (b : specialMatrices N)
    (h : ∀ t, specialInclude hr' (specialRealification r' (torusUnitaryDiagonal r' (θ t)))=
      b*specialInclude hr (specialRealification r (torusUnitaryDiagonal r t))*b⁻¹)
    (n : ℕ) (x : (freeSimplicialComplex (torusClassifyingSimplicialSet r)).homology n) :
    freeHomologyMap (torusSpecialClassifying r' N hr') n (freeHomologyMap (additiveBarMap θ hθ) n x)=
      freeHomologyMap (torusSpecialClassifying r N hr) n x := by
  let F := specialConjugate b ((specialInclude hr).comp (specialRealification r))
  have h₁ : additiveBarMap θ hθ ≫ torusSpecialClassifying r' N hr'=
      torusDiagonalClassifying r ≫ monoidClassifyingMap F :=
    torusDiagonalClassifying_natural θ hθ F _ h
  have h₂ (G : UnitaryMatrices r →ₜ* specialMatrices N) :
      freeHomologyMap (torusDiagonalClassifying r ≫ monoidClassifyingMap G) n x=
        freeHomologyMap (monoidClassifyingMap G) n (freeHomologyMap (torusDiagonalClassifying r) n x) :=
    freeHomologyMap_comp_apply _ _ _ _
  refine (freeHomologyMap_comp_apply (additiveBarMap θ hθ) (torusSpecialClassifying r' N hr') n x).symm.trans ?_
  rw [h₁]
  exact (h₂ F).trans ((specialConjugate_homology b _ F (fun _ => rfl) n _).symm.trans (h₂ _).symm)

def permutationUnitary {r : ℕ} (σ : Fin r ≃ Fin r) : UnitaryMatrices r :=
  ⟨(1 : Matrix (Fin r) (Fin r) ℂ).submatrix σ id,by
    rw [Matrix.mem_unitaryGroup_iff,star_eq_conjTranspose,conjTranspose_submatrix,conjTranspose_one]
    rw [←Equiv.coe_refl,submatrix_mul_equiv,Matrix.one_mul,submatrix_one_equiv]⟩

theorem permutationUnitary_conjugate {r : ℕ} (σ : Fin r ≃ Fin r) (M : Matrix (Fin r) (Fin r) ℂ) :
    (1 : Matrix (Fin r) (Fin r) ℂ).submatrix σ id*M*star ((1 : Matrix (Fin r) (Fin r) ℂ).submatrix σ id)=
      M.submatrix σ σ := by
  have h₁ : (1 : Matrix (Fin r) (Fin r) ℂ).submatrix σ id*M=M.submatrix σ id := by
    have h := submatrix_mul_equiv (1 : Matrix (Fin r) (Fin r) ℂ) M σ (Equiv.refl (Fin r)) id
    rw [Matrix.one_mul] at h
    exact h
  have h₂ : M.submatrix σ id*(1 : Matrix (Fin r) (Fin r) ℂ).submatrix id σ=M.submatrix σ σ := by
    have h := submatrix_mul_equiv M (1 : Matrix (Fin r) (Fin r) ℂ) σ (Equiv.refl (Fin r)) σ
    rw [Matrix.mul_one] at h
    exact h
  rw [star_eq_conjTranspose,conjTranspose_submatrix,conjTranspose_one,h₁,h₂]

theorem torusUnitaryDiagonal_permutation {r : ℕ} (σ : Fin r ≃ Fin r) (s : Fin r → RealCircle) :
    torusUnitaryDiagonal r (fun i => s (σ i))=
      permutationUnitary σ*torusUnitaryDiagonal r s*(permutationUnitary σ)⁻¹ := by
  refine Subtype.ext ?_
  change Matrix.diagonal (fun i => (realCircleHomeomorph (s (σ i)) : ℂ))=
    (1 : Matrix (Fin r) (Fin r) ℂ).submatrix σ id*
      Matrix.diagonal (fun i => (realCircleHomeomorph (s i) : ℂ))*
        star ((1 : Matrix (Fin r) (Fin r) ℂ).submatrix σ id)
  rw [permutationUnitary_conjugate]
  exact (submatrix_diagonal_equiv (fun i => (realCircleHomeomorph (s i) : ℂ)) σ).symm

theorem specialInclude_mulVec {d N : ℕ} (h : d≤N) (g : specialMatrices d) (v : Fin N → ℝ) (k : Fin N) :
    ((specialInclude h g).val.val *ᵥ v) k=
      if hk : k.val<d then (g.val.val *ᵥ fun l => v (Fin.castLE h l)) ⟨k.val,hk⟩ else v k := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  change ∑ j,(specialInclude h g).val.val k j*v j=_
  rw [Fin.sum_univ_add]
  split_ifs with hk
  · have h₂ (j : Fin m) : (specialInclude h g).val.val k (Fin.natAdd d j)=0 := by
      rw [specialInclude_val,dite_eq_right (fun e => by simp only [Fin.val_natAdd] at e; omega),
        ite_eq_right]
      intro e
      rw [e,Fin.val_natAdd] at hk
      omega
    simp only [h₂,zero_mul,Finset.sum_const_zero,add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [specialInclude_val,dite_eq_left (show k.val<d ∧ (Fin.castAdd m j).val<d from ⟨hk,j.isLt⟩)]
    rfl
  · have h₁ (j : Fin d) : (specialInclude h g).val.val k (Fin.castAdd m j)=0 := by
      rw [specialInclude_val,dite_eq_right (fun e => hk e.1),ite_eq_right]
      intro e
      exact hk (by rw [e]; exact j.isLt)
    have h₂ (j : Fin m) : (specialInclude h g).val.val k (Fin.natAdd d j)*v (Fin.natAdd d j)=
        if k=Fin.natAdd d j then v k else 0 := by
      rw [specialInclude_val,dite_eq_right (fun e => hk e.1),ite_mul,one_mul,zero_mul]
      split_ifs with e
      · rw [e]
      · rfl
    simp only [h₁,zero_mul,Finset.sum_const_zero,zero_add,h₂]
    have hkm : k.val - d < m := by omega
    rw [Finset.sum_eq_single (⟨k.val-d,hkm⟩ : Fin m)]
    · rw [ite_eq_left]
      refine Fin.ext ?_
      rw [Fin.val_natAdd]
      change k.val=d+(k.val-d)
      omega
    · intro j _ hj
      rw [ite_eq_right]
      intro e
      refine hj (Fin.ext ?_)
      have h₃ := congrArg Fin.val e
      rw [Fin.val_natAdd] at h₃
      change j.val = k.val - d
      omega
    · intro e
      exact absurd (Finset.mem_univ _) e

theorem torusSpecial_mulVec {r N : ℕ} (h : 2*r≤N) (t : Fin r → RealCircle) (v : Fin N → ℝ) (k : Fin N) :
    ((specialInclude h (specialRealification r (torusUnitaryDiagonal r t))).val.val *ᵥ v) k=
      if hk : k.val<2*r then torusRotation t (fun l => v (Fin.castLE h l)) ⟨k.val,hk⟩ else v k := by
  rw [specialInclude_mulVec]
  split_ifs with hk
  · change ((unitaryRealificationMatrix r (torusUnitaryDiagonal r t)).val *ᵥ fun l => v (Fin.castLE h l))
      ⟨k.val,hk⟩=_
    rw [unitaryRealificationMatrix_mulVec,unitaryRealifiedAction_diagonal]
  · rfl

theorem realCoordinate_val {r : ℕ} (j : Fin r) (a : Fin 2) : (realCoordinate j a).val=a.val+2*j.val := rfl

theorem exists_realCoordinate {r : ℕ} (k : Fin (2*r)) : ∃ (j : Fin r) (a : Fin 2), realCoordinate j a=k := by
  obtain ⟨⟨j,a⟩,h⟩ := finProdFinEquiv.surjective (Fin.cast (Nat.mul_comm 2 r) k)
  refine ⟨j,a,Fin.ext ?_⟩
  change (finProdFinEquiv (j,a)).val=k.val
  rw [h]
  rfl

theorem torusRotation_coordinate {r : ℕ} (t : Fin r → RealCircle) (v : Fiber (2*r)) (j : Fin r) (a : Fin 2) :
    torusRotation t v (realCoordinate j a)=
      if a=0 then ((realCircleHomeomorph (t j) : ℂ)*planeComplexVector v j).re
      else ((realCircleHomeomorph (t j) : ℂ)*planeComplexVector v j).im := by
  have h : (finProdFinEquiv (m:=r) (n:=2)).symm (Fin.cast (Nat.mul_comm 2 r) (realCoordinate j a))=(j,a) := by
    rw [Equiv.symm_apply_eq]
    exact Fin.ext rfl
  unfold torusRotation
  dsimp only
  rw [h]
  rfl

theorem planeComplexVector_re {r : ℕ} (v : Fiber (2*r)) (j : Fin r) :
    (planeComplexVector v j).re=v (realCoordinate j 0) := by
  simp [planeComplexVector]

theorem planeComplexVector_im {r : ℕ} (v : Fiber (2*r)) (j : Fin r) :
    (planeComplexVector v j).im=v (realCoordinate j 1) := by
  simp [planeComplexVector]

theorem torusSpecial_snoc {r N : ℕ} (h : 2*r≤N) (h' : 2*(r+1)≤N) (t : Fin r → RealCircle) :
    specialInclude h' (specialRealification (r+1) (torusUnitaryDiagonal (r+1) (Fin.snoc t 0)))=
      specialInclude h (specialRealification r (torusUnitaryDiagonal r t)) := by
  have hv (v : Fin N → ℝ) :
      (specialInclude h' (specialRealification (r+1) (torusUnitaryDiagonal (r+1) (Fin.snoc t 0)))).val.val *ᵥ v=
        (specialInclude h (specialRealification r (torusUnitaryDiagonal r t))).val.val *ᵥ v := by
    funext k
    rw [torusSpecial_mulVec,torusSpecial_mulVec]
    by_cases hk : k.val<2*r
    · rw [dite_eq_left hk,dite_eq_left (show k.val<2*(r+1) by omega)]
      obtain ⟨j,a,e⟩ := exists_realCoordinate (⟨k.val,hk⟩ : Fin (2*r))
      have e' : (⟨k.val,by omega⟩ : Fin (2*(r+1)))=realCoordinate j.castSucc a := by
        refine Fin.ext ?_
        have h₁ := congrArg Fin.val e
        rw [realCoordinate_val] at h₁
        rw [realCoordinate_val,Fin.val_castSucc]
        exact h₁.symm
      rw [←e,e',torusRotation_coordinate,torusRotation_coordinate,Fin.snoc_castSucc]
      rfl
    · rw [dite_eq_right hk]
      by_cases hk' : k.val<2*(r+1)
      · rw [dite_eq_left hk']
        obtain ⟨j,a,e⟩ := exists_realCoordinate (⟨k.val,hk'⟩ : Fin (2*(r+1)))
        have hj : j=Fin.last r := by
          have h₁ := congrArg Fin.val e
          rw [realCoordinate_val] at h₁
          change a.val+2*j.val=k.val at h₁
          have := a.isLt
          have := j.isLt
          exact Fin.ext (by rw [Fin.val_last]; omega)
        have hka : Fin.castLE h' (realCoordinate j a)=k := by
          rw [e]
          exact Fin.ext rfl
        rw [←e,torusRotation_coordinate,hj,Fin.snoc_last,realCircleHomeomorph_zero,Circle.coe_one,one_mul,
          planeComplexVector_re,planeComplexVector_im,←hj]
        split_ifs with ha
        · rw [←ha]
          exact congrArg v hka
        · have ha1 : a=1 := by omega
          rw [←ha1]
          exact congrArg v hka
      · rw [dite_eq_right hk']
  exact Subtype.ext (Subtype.ext (Matrix.ext_of_mulVec_single fun l => hv _))

def torusCycle (r : ℕ) (i : Fin (r+1)) : Fin (r+1) ≃ Fin (r+1) :=
  (finSuccEquiv' i).trans (finSuccEquiv' (Fin.last r)).symm

theorem torusCycle_snoc (r : ℕ) (i : Fin (r+1)) (t : Fin r → RealCircle) :
    (fun k => (Fin.snoc t 0 : Fin (r+1) → RealCircle) (torusCycle r i k))=
      (Fin.insertNth i 0 t : Fin (r+1) → RealCircle) := by
  funext k
  cases k using Fin.succAboveCases i with
  | x =>
    rw [Fin.insertNth_apply_same,torusCycle,Equiv.trans_apply,finSuccEquiv'_at,finSuccEquiv'_symm_none,
      Fin.snoc_last]
  | p k =>
    rw [Fin.insertNth_apply_succAbove,torusCycle,Equiv.trans_apply,finSuccEquiv'_succAbove,
      finSuccEquiv'_symm_some,Fin.succAbove_last,Fin.snoc_castSucc]

theorem torusSpecial_insert {r N : ℕ} (i : Fin (r+1)) (h : 2*r≤N) (h' : 2*(r+1)≤N) (n : ℕ)
    (x : (freeSimplicialComplex (torusClassifyingSimplicialSet r)).homology n) :
    freeHomologyMap (torusSpecialClassifying (r+1) N h') n (freeHomologyMap (torusInsert r i) n x)=
      freeHomologyMap (torusSpecialClassifying r N h) n x := by
  refine torusSpecial_conjugate (torusInsertHom r i) _ h h'
    (specialInclude h' (specialRealification (r+1) (permutationUnitary (torusCycle r i)))) (fun t => ?_) n x
  change specialInclude h' (specialRealification (r+1)
    (torusUnitaryDiagonal (r+1) (Fin.insertNth i 0 t)))=_
  rw [←torusCycle_snoc,torusUnitaryDiagonal_permutation,map_mul,map_mul,map_inv,map_mul,map_mul,map_inv,
    torusSpecial_snoc h h']

def signMatrices {N : ℕ} (a c : Fin N) (h : a≠c) : specialMatrices N :=
  let d : Fin N → ℝ := fun k => if k=a ∨ k=c then -1 else 1
  have hd : Matrix.diagonal d*Matrix.diagonal d=1 := by
    rw [diagonal_mul_diagonal,←diagonal_one]
    refine congrArg _ (funext fun k => ?_)
    simp only [d]
    split_ifs <;> norm_num
  ⟨⟨Matrix.diagonal d,(mem_orthogonalGroup_iff (Fin N) ℝ).mpr (by rw [diagonal_transpose,hd])⟩,
    (mem_specialMatrices _).mpr (by
      change (Matrix.diagonal d).det=1
      rw [det_diagonal,Fintype.prod_eq_mul a c h fun k hk => ite_eq_right (not_or.mpr hk)]
      simp only [true_or,or_true,ite_true]
      norm_num)⟩

theorem signMatrices_val {N : ℕ} (a c : Fin N) (h : a≠c) :
    (signMatrices a c h).val.val=Matrix.diagonal fun k => if k=a ∨ k=c then -1 else 1 := rfl

def torusNegHom {r : ℕ} (j : Fin r) : (Fin r → RealCircle) →+ (Fin r → RealCircle) where
  toFun t k := if k=j then -t k else t k
  map_zero' := funext fun k => by
    change (if k=j then -(0:RealCircle) else 0)=0
    rw [neg_zero,ite_self]
  map_add' s t := funext fun k => by
    change (if k=j then -(s k+t k) else s k+t k)=(if k=j then -s k else s k)+(if k=j then -t k else t k)
    split_ifs
    · exact neg_add _ _
    · rfl

theorem torusNegHom_continuous {r : ℕ} (j : Fin r) : Continuous (torusNegHom j) := by
  refine continuous_pi fun k => ?_
  change Continuous fun t : Fin r → RealCircle => if k=j then -t k else t k
  split_ifs
  · exact (continuous_apply k).neg
  · exact continuous_apply k

theorem torusSpecial_neg {r N : ℕ} (j : Fin r) (h : 2*r≤N) (hN : 2*r<N) (n : ℕ)
    (x : (freeSimplicialComplex (torusClassifyingSimplicialSet r)).homology n) :
    freeHomologyMap (torusSpecialClassifying r N h) n
        (freeHomologyMap (additiveBarMap (torusNegHom j) (torusNegHom_continuous j)) n x)=
      freeHomologyMap (torusSpecialClassifying r N h) n x := by
  let a : Fin N := Fin.castLE h (realCoordinate j 1)
  let c : Fin N := ⟨2*r,hN⟩
  have hac : a≠c := fun e => by
    have h₁ := congrArg Fin.val e
    change (realCoordinate j 1).val=2*r at h₁
    exact (realCoordinate j 1).isLt.ne h₁
  refine torusSpecial_conjugate (torusNegHom j) _ h h (signMatrices a c hac) (fun t => ?_) n x
  let d : Fin N → ℝ := fun k => if k=a ∨ k=c then -1 else 1
  have hdd (k) : d k*d k=1 := by
    simp only [d]
    split_ifs <;> norm_num
  let M := specialInclude h (specialRealification r (torusUnitaryDiagonal r t))
  have hv (v : Fin N → ℝ) :
      (specialInclude h (specialRealification r (torusUnitaryDiagonal r (torusNegHom j t)))).val.val *ᵥ v=
        (signMatrices a c hac*M*(signMatrices a c hac)⁻¹).val.val *ᵥ v := by
    have h₁ : (signMatrices a c hac*M*(signMatrices a c hac)⁻¹).val.val=
        Matrix.diagonal d*M.val.val*Matrix.diagonal d := by
      change Matrix.diagonal d*M.val.val*(Matrix.diagonal d)ᵀ=_
      rw [diagonal_transpose]
    rw [h₁,←mulVec_mulVec,←mulVec_mulVec]
    have h₂ : Matrix.diagonal d *ᵥ v=fun k => d k*v k := funext fun k => mulVec_diagonal _ _ _
    rw [h₂]
    funext k
    rw [mulVec_diagonal]
    simp only [M]
    rw [torusSpecial_mulVec,torusSpecial_mulVec]
    by_cases hk : k.val<2*r
    · rw [dite_eq_left hk,dite_eq_left hk]
      obtain ⟨i,b,e⟩ := exists_realCoordinate (⟨k.val,hk⟩ : Fin (2*r))
      have hke : k=Fin.castLE h (realCoordinate i b) := by
        rw [e]
        exact Fin.ext rfl
      have hcoord (i' : Fin r) (b' : Fin 2) :
          d (Fin.castLE h (realCoordinate i' b'))=if i'=j ∧ b'=1 then -1 else 1 := by
        have h₃ : Fin.castLE h (realCoordinate i' b')≠c := fun e => by
          have h₄ := congrArg Fin.val e
          change (realCoordinate i' b').val=2*r at h₄
          exact (realCoordinate i' b').isLt.ne h₄
        have h₄ : Fin.castLE h (realCoordinate i' b')=a ↔ i'=j ∧ b'=1 := by
          constructor
          · intro e
            have h₅ := congrArg Fin.val e
            change b'.val+2*i'.val=(1 : Fin 2).val+2*j.val at h₅
            have := b'.isLt
            rw [Fin.val_one] at h₅
            exact ⟨Fin.ext (by omega),Fin.ext (by rw [Fin.val_one]; omega)⟩
          · rintro ⟨rfl,rfl⟩
            rfl
        simp only [d,h₃,or_false,h₄]
      have hz (i' : Fin r) : planeComplexVector (fun l => d (Fin.castLE h l)*v (Fin.castLE h l)) i'=
          if i'=j then conj (planeComplexVector (fun l => v (Fin.castLE h l)) i')
          else planeComplexVector (fun l => v (Fin.castLE h l)) i' := by
        have h₀ : d (Fin.castLE h (realCoordinate i' 0))=1 := by
          rw [hcoord,ite_eq_right]
          exact fun e => zero_ne_one e.2
        split_ifs with hi
        · have h₁ : d (Fin.castLE h (realCoordinate i' 1))=-1 := by rw [hcoord,ite_eq_left ⟨hi,rfl⟩]
          refine Complex.ext ?_ ?_
          · rw [planeComplexVector_re,Complex.conj_re,planeComplexVector_re,h₀,one_mul]
          · rw [planeComplexVector_im,Complex.conj_im,planeComplexVector_im,h₁,neg_one_mul]
        · have h₁ : d (Fin.castLE h (realCoordinate i' 1))=1 := by
            rw [hcoord,ite_eq_right]
            exact fun e => hi e.1
          refine Complex.ext ?_ ?_
          · rw [planeComplexVector_re,planeComplexVector_re,h₀,one_mul]
          · rw [planeComplexVector_im,planeComplexVector_im,h₁,one_mul]
      rw [←e,torusRotation_coordinate,torusRotation_coordinate,hz,hke,hcoord]
      have hn : (realCircleHomeomorph (torusNegHom j t i) : ℂ)=
          if i=j then conj (realCircleHomeomorph (t i) : ℂ) else (realCircleHomeomorph (t i) : ℂ) := by
        change (realCircleHomeomorph (if i=j then -t i else t i) : ℂ)=_
        split_ifs
        · have h₃ : realCircleHomeomorph (-t i)*realCircleHomeomorph (t i)=1 := by
            rw [←realCircleHomeomorph_add,neg_add_cancel,realCircleHomeomorph_zero]
          rw [eq_inv_of_mul_eq_one_left h₃,Circle.coe_inv_eq_conj]
        · rfl
      rw [hn]
      by_cases hi : i=j
      · rw [ite_eq_left hi,ite_eq_left hi]
        by_cases hb : b=0
        · rw [ite_eq_left hb,ite_eq_left hb,ite_eq_right (fun e => zero_ne_one (hb.symm.trans e.2)),one_mul]
          simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
          ring
        · have hb1 : b=1 := by omega
          rw [ite_eq_right hb,ite_eq_right hb,ite_eq_left ⟨hi,hb1⟩]
          simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im]
          ring
      · rw [ite_eq_right hi,ite_eq_right hi,ite_eq_right (fun e : i=j ∧ b=1 => hi e.1),one_mul]
    · rw [dite_eq_right hk,dite_eq_right hk,←mul_assoc,hdd,one_mul]
  exact Subtype.ext (Subtype.ext (Matrix.ext_of_mulVec_single fun l => hv _))

theorem torusHomology_ext {r d : ℕ}
    {x y : (freeSimplicialComplex (torusClassifyingSimplicialSet r)).homology (2*d)}
    (h : ∀ e : torusMonomialIndex r d, torusMonomialClass r d e x=torusMonomialClass r d e y) : x=y := by
  refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff ℚ _).mp fun L => ?_)
  induction torusMonomial_span r d L using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨e,rfl⟩ := hz
    rw [map_sub,h e,sub_self]
  | zero => rfl
  | add a b _ _ ha hb => rw [LinearMap.add_apply,ha,hb,add_zero]
  | smul c a _ ha => rw [LinearMap.smul_apply,ha,smul_zero]

theorem torusReindex_root {m n : ℕ} (f : Fin n → Fin m) (i : Fin n) :
    simplicialEvenPullback (torusReindex f) (torusChernRingRoot n i)=torusChernRingRoot m (f i) := by
  unfold torusChernRingRoot
  rw [←RingHom.comp_apply,simplicialEvenPullback_comp,torusReindex_projection]

def torusMonomialPermute {r d : ℕ} (σ : Fin r ≃ Fin r) (e : torusMonomialIndex r d) : torusMonomialIndex r d :=
  ⟨fun k => e.val (σ k),(Equiv.sum_comp σ e.val).trans e.property⟩

theorem torusPermutation_detecting {r d : ℕ} (σ : Fin r ≃ Fin r) (f : torusMonomialIndex r d) :
    freeHomologyMap (torusReindex σ) (2*d) (torusDetecting r d f)=
      torusDetecting r d (torusMonomialPermute σ f) := by
  classical
  refine torusHomology_ext fun e => ?_
  have h₁ : simplicialClassPullback (torusReindex σ) (2*d) (torusMonomialClass r d e)=
      torusMonomialClass r d (torusMonomialPermute σ.symm e) := by
    have h₂ := congrArg (simplicialEvenPullback (torusReindex σ))
      (torusMonomialClass_ringProduct r d e.val e.property)
    rw [map_prod,simplicialEvenPullback_of] at h₂
    simp only [map_pow,torusReindex_root] at h₂
    have h₃ : (∏ i,torusChernRingRoot r (σ i)^e.val i)=
        ∏ i,torusChernRingRoot r i^(torusMonomialPermute σ.symm e).val i := by
      refine Fintype.prod_equiv σ _ _ fun i => ?_
      change _=_^e.val (σ.symm (σ i))
      rw [σ.symm_apply_apply]
    rw [h₃,torusMonomialClass_ringProduct r d _ (torusMonomialPermute σ.symm e).property] at h₂
    exact (DirectSum.of_injective (β := simplicialEvenCohomology (torusClassifyingSimplicialSet r)) d h₂).symm
  refine (simplicialClassPullback_apply_homology (torusReindex σ) (2*d) _ _).symm.trans ?_
  rw [h₁,torusDetecting_eval,torusDetecting_eval]
  refine if_congr ⟨fun h => funext fun k => ?_,fun h => funext fun k => ?_⟩ ?_ rfl
  · have h₂ := congrFun h (σ k)
    change e.val (σ.symm (σ k))=f.val (σ k) at h₂
    rwa [σ.symm_apply_apply] at h₂
  · change e.val (σ.symm k)=f.val k
    rw [h]
    change f.val (σ (σ.symm k))=f.val k
    rw [σ.apply_symm_apply]
  · change (∏ i,((f.val i).factorial : ℚ))=∏ i,((f.val (σ i)).factorial : ℚ)
    exact (Equiv.prod_comp σ fun i => ((f.val i).factorial : ℚ)).symm

theorem torusNeg_root {r : ℕ} (j k : Fin r) :
    simplicialEvenPullback (additiveBarMap (torusNegHom j) (torusNegHom_continuous j)) (torusChernRingRoot r k)=
      (if k=j then -1 else 1)*torusChernRingRoot r k := by
  split_ifs with hk
  · have h : additiveBarMap (torusNegHom j) (torusNegHom_continuous j) ≫ torusBarProjection r k=
        torusBarProjection r k ≫ circleNegMap := by
      apply NatTrans.ext
      funext q
      apply ConcreteCategory.hom_ext
      intro p
      let p' : AdditiveBarSimplex (Fin r → RealCircle) q.unop := p
      apply AdditiveBarSimplex.extensionality
      funext l
      apply ContinuousMap.ext
      intro x
      change (if k=j then -p'.vertices l x k else p'.vertices l x k)=-p'.vertices l x k
      rw [ite_eq_left hk]
    have h₁ := congrArg (simplicialEvenPullback (torusBarProjection r k)) circleNeg_root
    rw [map_add,map_zero,←RingHom.comp_apply,simplicialEvenPullback_comp,←h,←simplicialEvenPullback_comp,
      RingHom.comp_apply] at h₁
    unfold torusChernRingRoot
    refine add_left_cancel (a:=simplicialEvenPullback (torusBarProjection r k) circleChernRingClass) (h₁.trans ?_)
    rw [←one_add_mul,add_neg_cancel,zero_mul]
  · have h : additiveBarMap (torusNegHom j) (torusNegHom_continuous j) ≫ torusBarProjection r k=
        torusBarProjection r k := by
      apply NatTrans.ext
      funext q
      apply ConcreteCategory.hom_ext
      intro p
      let p' : AdditiveBarSimplex (Fin r → RealCircle) q.unop := p
      apply AdditiveBarSimplex.extensionality
      funext l
      apply ContinuousMap.ext
      intro x
      change (if k=j then -p'.vertices l x k else p'.vertices l x k)=p'.vertices l x k
      rw [ite_eq_right hk]
    rw [one_mul]
    unfold torusChernRingRoot
    rw [←RingHom.comp_apply,simplicialEvenPullback_comp,h]

theorem torusNeg_detecting {r d : ℕ} (j : Fin r) (f : torusMonomialIndex r d) :
    freeHomologyMap (additiveBarMap (torusNegHom j) (torusNegHom_continuous j)) (2*d) (torusDetecting r d f)=
      ((-1 : ℚ)^f.val j) • torusDetecting r d f := by
  classical
  refine torusHomology_ext fun e => ?_
  let θ := additiveBarMap (torusNegHom j) (torusNegHom_continuous j)
  have h₁ : simplicialClassPullback θ (2*d) (torusMonomialClass r d e)=
      ((-1 : ℚ)^e.val j) • torusMonomialClass r d e := by
    have h₂ := congrArg (simplicialEvenPullback θ) (torusMonomialClass_ringProduct r d e.val e.property)
    rw [map_prod,simplicialEvenPullback_of] at h₂
    simp only [map_pow,θ,torusNeg_root,mul_pow] at h₂
    have h₃ : (∏ i,(if i=j then (-1 : simplicialEvenCohomologyRing (torusClassifyingSimplicialSet r)) else 1)^e.val i)=
        (-1)^e.val j := by
      rw [Finset.prod_eq_single j (fun i _ hi => by rw [ite_eq_right hi,one_pow])
        (fun h => absurd (Finset.mem_univ j) h),ite_eq_left rfl]
    rw [Finset.prod_mul_distrib,h₃,torusMonomialClass_ringProduct r d e.val e.property] at h₂
    refine (DirectSum.of_injective (β := simplicialEvenCohomology (torusClassifyingSimplicialSet r)) d ?_)
    refine h₂.symm.trans ?_
    have h₄ (n : ℕ) : (-1 : simplicialEvenCohomologyRing (torusClassifyingSimplicialSet r))^n*
          DirectSum.of (simplicialEvenCohomology (torusClassifyingSimplicialSet r)) d (torusMonomialClass r d e)=
        DirectSum.of (simplicialEvenCohomology (torusClassifyingSimplicialSet r)) d
          (((-1 : ℚ)^n) • torusMonomialClass r d e) := by
      induction n with
      | zero => rw [pow_zero,one_mul,pow_zero,one_smul]
      | succ n ih =>
        rw [pow_succ (-1 : ℚ),mul_neg_one,neg_smul,map_neg,←ih,pow_succ']
        exact eq_neg_of_add_eq_zero_left (by rw [mul_assoc,←add_one_mul,neg_add_cancel,zero_mul])
    exact h₄ _
  refine (simplicialClassPullback_apply_homology θ (2*d) _ _).symm.trans ?_
  rw [h₁,LinearMap.smul_apply,map_smul,torusDetecting_eval]
  by_cases h : e.val=f.val
  · rw [ite_eq_left h,h]
  · rw [ite_eq_right h,smul_zero,smul_zero]

def specialParity (d : ℕ) : OrthogonalMatrices d →ₜ* specialMatrices (d+1) :=
  let δ : OrthogonalMatrices d →ₜ* OrthogonalMatrices 1 :=
    { toFun := fun a => ⟨Matrix.diagonal fun _ => a.val.det,(mem_orthogonalGroup_iff (Fin 1) ℝ).mpr (by
        have h : a.val.det*a.val.det=1 := by
          have h₁ := congrArg Matrix.det (orthogonal_transpose_mul a)
          rwa [det_mul,det_transpose,det_one] at h₁
        rw [diagonal_transpose,diagonal_mul_diagonal,h,diagonal_one])⟩
      map_one' := Subtype.ext (by
        change Matrix.diagonal (fun _ : Fin 1 => (1 : Matrix (Fin d) (Fin d) ℝ).det)=1
        rw [det_one,diagonal_one])
      map_mul' := fun a b => Subtype.ext (by
        change Matrix.diagonal (fun _ : Fin 1 => (a.val*b.val).det)=
          Matrix.diagonal (fun _ => a.val.det)*Matrix.diagonal (fun _ => b.val.det)
        rw [det_mul,diagonal_mul_diagonal])
      continuous_toFun := (Continuous.matrix_diagonal
        (continuous_pi fun _ => continuous_subtype_val.matrix_det)).subtype_mk _ }
  { toFun := fun a => ⟨matrixBlockSum d 1 (a,δ a),(mem_specialMatrices _).mpr (by
      rw [matrixBlockSum_det]
      change a.val.det*(Matrix.diagonal fun _ : Fin 1 => a.val.det).det=1
      rw [det_diagonal,Fin.prod_univ_one]
      have h₁ := congrArg Matrix.det (orthogonal_transpose_mul a)
      rwa [det_mul,det_transpose,det_one] at h₁)⟩
    map_one' := Subtype.ext (by
      change matrixBlockSum d 1 (1,δ 1)=1
      rw [map_one δ]
      exact map_one (matrixBlockSum d 1))
    map_mul' := fun a b => Subtype.ext (by
      change matrixBlockSum d 1 (a*b,δ (a*b))=matrixBlockSum d 1 (a,δ a)*matrixBlockSum d 1 (b,δ b)
      rw [map_mul δ,←map_mul (matrixBlockSum d 1)]
      rfl)
    continuous_toFun := ((matrixBlockSum d 1).continuous.comp
      (continuous_id.prodMk δ.continuous)).subtype_mk _ }

theorem specialParity_val {d : ℕ} (a : OrthogonalMatrices d) (i j : Fin (d+1)) :
    (specialParity d a).val.val i j=
      if h : i.val<d ∧ j.val<d then a.val ⟨i.val,h.1⟩ ⟨j.val,h.2⟩
      else if i=j then a.val.det else 0 := by
  change (matrixBlockSum d 1 (a,_)).val i j=_
  rw [matrixBlockSum_val]
  by_cases h₁ : i.val<d ∧ j.val<d
  · rw [dite_eq_left h₁,dite_eq_left h₁]
  · rw [dite_eq_right h₁,dite_eq_right h₁]
    by_cases h₂ : d ≤ i.val ∧ d ≤ j.val
    · have h₃ : i=j := by
        have := i.isLt
        have := j.isLt
        exact Fin.ext (by omega)
      rw [dite_eq_left h₂,ite_eq_left h₃]
      change (Matrix.diagonal fun _ : Fin 1 => a.val.det) _ _=_
      rw [diagonal_apply,ite_eq_left]
      exact Subsingleton.elim _ _
    · rw [dite_eq_right h₂,ite_eq_right]
      intro e
      subst e
      omega

theorem specialParity_include_val {d N : ℕ} (h : d+1≤N) (a : OrthogonalMatrices d) (i j : Fin N) :
    (specialInclude h (specialParity d a)).val.val i j=
      if h : i.val<d ∧ j.val<d then a.val ⟨i.val,h.1⟩ ⟨j.val,h.2⟩
      else if i=j then (if i.val=d then a.val.det else 1) else 0 := by
  rw [specialInclude_val]
  by_cases h₁ : i.val<d+1 ∧ j.val<d+1
  · rw [dite_eq_left h₁,specialParity_val]
    by_cases h₂ : i.val<d ∧ j.val<d
    · rw [dite_eq_left h₂,dite_eq_left h₂]
    · rw [dite_eq_right h₂,dite_eq_right h₂]
      refine if_ctx_congr (by simp only [Fin.ext_iff]) (fun e => ?_) fun _ => rfl
      have h₃ : i.val=d := by
        subst e
        omega
      rw [ite_eq_left h₃]
  · rw [dite_eq_right h₁,dite_eq_right (fun h₂ => h₁ ⟨by omega,by omega⟩)]
    refine if_ctx_congr Iff.rfl (fun e => ?_) fun _ => rfl
    have h₃ : i.val≠d := by
      subst e
      omega
    rw [ite_eq_right h₃]

theorem specialParity_exchange {d M : ℕ} (h₁ : d+1+1≤M) (h₂ : d+1≤M) (hM : d+1+1<M) :
    ∃ b : specialMatrices M, ∀ a : OrthogonalMatrices d,
      specialInclude h₁ (specialParity (d+1) (orthogonalStabilize d a))=
        b*specialInclude h₂ (specialParity d a)*b⁻¹ := by
  let i₀ : Fin M := ⟨d,by omega⟩
  let i₁ : Fin M := ⟨d+1,by omega⟩
  let σ : Equiv.Perm (Fin M) := Equiv.swap i₀ i₁
  have hi : i₀≠i₁ := fun e => by
    have := congrArg Fin.val e
    change d=d+1 at this
    omega
  let e : Fin M → ℝ := Function.update (fun _ => 1) i₀ (-1)
  let P : Matrix (Fin M) (Fin M) ℝ := (1 : Matrix (Fin M) (Fin M) ℝ).submatrix σ id
  have hee : Matrix.diagonal e*Matrix.diagonal e=1 := by
    rw [diagonal_mul_diagonal,←diagonal_one]
    refine congrArg _ (funext fun k => ?_)
    by_cases h : k=i₀
    · simp only [e,h,Function.update_self]
      norm_num
    · simp only [e,Function.update_of_ne h,mul_one]
  have hPM (X : Matrix (Fin M) (Fin M) ℝ) : P*X*Pᵀ=X.submatrix σ σ := by
    have h₃ : P*X=X.submatrix σ id := by
      have h := submatrix_mul_equiv (1 : Matrix (Fin M) (Fin M) ℝ) X σ (Equiv.refl (Fin M)) id
      rw [Matrix.one_mul] at h
      exact h
    have h₄ : X.submatrix σ id*Pᵀ=X.submatrix σ σ := by
      have h := submatrix_mul_equiv X (1 : Matrix (Fin M) (Fin M) ℝ) σ (Equiv.refl (Fin M)) σ
      rw [Matrix.mul_one] at h
      rw [show Pᵀ=(1 : Matrix (Fin M) (Fin M) ℝ).submatrix id σ by
        rw [transpose_submatrix,transpose_one]]
      exact h
    rw [h₃,h₄]
  have hP : P*Pᵀ=1 := by
    have h := hPM 1
    rw [Matrix.mul_one] at h
    rw [h,submatrix_one_equiv]
  have horth : (P*Matrix.diagonal e)*(P*Matrix.diagonal e)ᵀ=1 := by
    rw [transpose_mul,diagonal_transpose,Matrix.mul_assoc,←Matrix.mul_assoc (Matrix.diagonal e),hee,
      Matrix.one_mul,hP]
  have hdet : (P*Matrix.diagonal e).det=1 := by
    have h₃ : P.det=-1 := by
      have h := det_permute σ (1 : Matrix (Fin M) (Fin M) ℝ)
      rw [det_one,mul_one,Equiv.Perm.sign_swap hi] at h
      exact h.trans (by norm_num)
    have h₄ : (Matrix.diagonal e).det=-1 := by
      rw [det_diagonal,Finset.prod_update_of_mem (Finset.mem_univ _),Finset.prod_const_one,mul_one]
    rw [det_mul,h₃,h₄]
    norm_num
  let B : specialMatrices M := ⟨⟨P*Matrix.diagonal e,(mem_orthogonalGroup_iff (Fin M) ℝ).mpr horth⟩,
    (mem_specialMatrices _).mpr hdet⟩
  refine ⟨B,fun a => specialMatrices_ext fun i j => ?_⟩
  let X := (specialInclude h₂ (specialParity d a)).val.val
  have hX : Matrix.diagonal e*X*Matrix.diagonal e=X := by
    ext x y
    rw [mul_diagonal,diagonal_mul]
    have h₀ (y : Fin M) (hy : y≠i₀) : X i₀ y=0 ∧ X y i₀=0 := by
      have h₅ : ¬(i₀.val<d ∧ y.val<d) := fun h => lt_irrefl d h.1
      have h₆ : ¬(y.val<d ∧ i₀.val<d) := fun h => lt_irrefl d h.2
      constructor
      · simp only [X,specialParity_include_val,dite_eq_right h₅,ite_eq_right hy.symm]
      · simp only [X,specialParity_include_val,dite_eq_right h₆,ite_eq_right hy]
    by_cases hx : x=i₀
    · by_cases hy : y=i₀
      · simp only [e,hx,hy,Function.update_self]
        ring
      · rw [hx,(h₀ y hy).1,mul_zero,zero_mul]
    · by_cases hy : y=i₀
      · rw [hy,(h₀ x hx).2,mul_zero,zero_mul]
      · simp only [e,Function.update_of_ne hx,Function.update_of_ne hy,one_mul,mul_one]
  have hconj : (B*specialInclude h₂ (specialParity d a)*B⁻¹).val.val=X.submatrix σ σ := by
    change P*Matrix.diagonal e*X*(P*Matrix.diagonal e)ᵀ=_
    rw [transpose_mul,diagonal_transpose]
    have h₃ : P*Matrix.diagonal e*X*(Matrix.diagonal e*Pᵀ)=P*(Matrix.diagonal e*X*Matrix.diagonal e)*Pᵀ := by
      simp only [Matrix.mul_assoc]
    rw [h₃,hX,hPM]
  rw [hconj,submatrix_apply]
  have hcases (k : Fin M) : (k.val=d ∧ (σ k).val=d+1) ∨ (k.val=d+1 ∧ (σ k).val=d) ∨
      (k.val≠d ∧ k.val≠d+1 ∧ σ k=k) := by
    by_cases h₃ : k=i₀
    · refine Or.inl ⟨by rw [h₃],?_⟩
      rw [h₃,show σ i₀=i₁ from Equiv.swap_apply_left _ _]
    by_cases h₄ : k=i₁
    · refine Or.inr (Or.inl ⟨by rw [h₄],?_⟩)
      rw [h₄,show σ i₁=i₀ from Equiv.swap_apply_right _ _]
    exact Or.inr (Or.inr ⟨fun h => h₃ (Fin.ext h),fun h => h₄ (Fin.ext h),Equiv.swap_apply_of_ne_of_ne h₃ h₄⟩)
  have hlt (k : Fin M) : (σ k).val<d ↔ k.val<d := by
    rcases hcases k with h | h | h
    · omega
    · omega
    · rw [h.2.2]
  have hfix (k : Fin M) (hk : k.val<d) : (σ k).val=k.val := by
    rcases hcases k with h | h | h
    · omega
    · omega
    · rw [h.2.2]
  have hd1 (k : Fin M) : (σ k).val=d ↔ k.val=d+1 := by
    rcases hcases k with h | h | h
    · omega
    · omega
    · rw [h.2.2]
      omega
  have hst (x y : Fin (d+1)) : (orthogonalStabilize d a).val x y=
      if h : x.val<d ∧ y.val<d then a.val ⟨x.val,h.1⟩ ⟨y.val,h.2⟩ else if x=y then 1 else 0 := by
    change (matrixBlockSum d 1 (a,1)).val x y=_
    rw [matrixBlockSum_val]
    by_cases h₃ : x.val<d ∧ y.val<d
    · rw [dite_eq_left h₃,dite_eq_left h₃]
    · rw [dite_eq_right h₃,dite_eq_right h₃]
      by_cases h₄ : d ≤ x.val ∧ d ≤ y.val
      · have h₅ : x=y := by
          have := x.isLt
          have := y.isLt
          exact Fin.ext (by omega)
        rw [dite_eq_left h₄,ite_eq_left h₅]
        change (1 : Matrix (Fin 1) (Fin 1) ℝ) _ _=_
        rw [one_apply,ite_eq_left]
        exact Subsingleton.elim _ _
      · rw [dite_eq_right h₄,ite_eq_right]
        intro h
        subst h
        omega
  have hdetst : (orthogonalStabilize d a).val.det=a.val.det := by
    change (matrixBlockSum d 1 (a,1)).val.det=_
    rw [matrixBlockSum_det,show (1 : OrthogonalMatrices 1).val=1 from rfl,det_one,mul_one]
  have hR : X (σ i) (σ j)=
      if h : i.val<d ∧ j.val<d then a.val ⟨i.val,h.1⟩ ⟨j.val,h.2⟩
      else if i=j then (if i.val=d+1 then a.val.det else 1) else 0 := by
    simp only [X,specialParity_include_val]
    by_cases h : i.val<d ∧ j.val<d
    · have h' : (σ i).val<d ∧ (σ j).val<d := ⟨(hlt i).mpr h.1,(hlt j).mpr h.2⟩
      rw [dite_eq_left h',dite_eq_left h]
      exact congrArg₂ a.val (Fin.ext (hfix i h.1)) (Fin.ext (hfix j h.2))
    · have h' : ¬((σ i).val<d ∧ (σ j).val<d) := fun e => h ⟨(hlt i).mp e.1,(hlt j).mp e.2⟩
      rw [dite_eq_right h',dite_eq_right h]
      exact if_congr σ.apply_eq_iff_eq (if_congr (hd1 i) rfl rfl) rfl
  rw [hR,specialParity_include_val]
  by_cases h : i.val<d ∧ j.val<d
  · rw [dite_eq_left h,dite_eq_left (show i.val<d+1 ∧ j.val<d+1 by omega),hst,dite_eq_left h]
  · rw [dite_eq_right h]
    by_cases h' : i.val<d+1 ∧ j.val<d+1
    · rw [dite_eq_left h',hst,dite_eq_right h]
      refine if_ctx_congr (by simp only [Fin.ext_iff]) (fun _ => ?_) fun _ => rfl
      rw [ite_eq_right (show i.val≠d+1 by omega)]
    · rw [dite_eq_right h',hdetst]

def specialForget (d : ℕ) : specialMatrices d →ₜ* OrthogonalMatrices d where
  toFun g := g.val
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_subtype_val

def specialShift (k d : ℕ) : OrthogonalMatrices d →ₜ* specialMatrices (d+k+1) :=
  (specialInclude (show d+1≤d+k+1 by omega)).comp (specialParity d)

theorem specialShift_stabilize (k d : ℕ) (h₂ : d+1≤d+k+1+1) :
    (specialStabilize (d+k+1)).comp (specialShift k d)=(specialInclude h₂).comp (specialParity d) := by
  refine ContinuousMonoidHom.ext fun a => ?_
  change specialStabilize (d+k+1) (specialInclude _ (specialParity d a))=specialInclude h₂ (specialParity d a)
  rw [←specialInclude_succ]
  exact DFunLike.congr_fun (specialInclude_comp (show d+1≤d+k+1 by omega) (Nat.le_succ _)) (specialParity d a)

theorem specialShift_compatible (k n d : ℕ) (hk0 : 0<k)
    (β : ∀ N, k≤N → simplicialFreeCohomology (monoidClassifying (specialMatrices N)) n)
    (hstab : ∀ (N : ℕ) (hN : k≤N) (y : (freeSimplicialComplex (monoidClassifying (specialMatrices N))).homology n),
      β (N+1) (hN.trans (Nat.le_succ N)) (freeHomologyMap (monoidClassifyingMap (specialStabilize N)) n y)=
        β N hN y)
    (M : ℕ) (hM : M=d+k+1+1) (hk : k≤M) (h₁ : d+1+1≤M)
    (y : (freeSimplicialComplex (monoidClassifying (OrthogonalMatrices d))).homology n) :
    β M hk (freeHomologyMap (monoidClassifyingMap ((specialInclude h₁).comp (specialParity (d+1)))) n
        (freeHomologyMap (monoidClassifyingMap (orthogonalStabilize d)) n y))=
      β (d+k+1) (by omega) (freeHomologyMap (monoidClassifyingMap (specialShift k d)) n y) := by
  subst hM
  have h₂ : d+1≤d+k+1+1 := by omega
  refine Eq.trans (congrArg _ ?_) (hstab (d+k+1) (by omega) _)
  obtain ⟨b,hb⟩ := specialParity_exchange h₁ h₂ (show d+1+1<d+k+1+1 by omega)
  rw [←freeHomologyMap_comp_apply,←freeHomologyMap_comp_apply,←monoidClassifyingMap_comp,
    ←monoidClassifyingMap_comp,specialShift_stabilize k d h₂]
  exact (specialConjugate_homology b _ _ hb n y).symm

theorem specialShift_realification (k r : ℕ) (h : 2*r≤2*r+k+1) :
    (specialShift k (2*r)).comp (unitaryRealificationHom r)=(specialInclude h).comp (specialRealification r) := by
  refine ContinuousMonoidHom.ext fun a => ?_
  have h₂ : specialParity (2*r) (unitaryRealificationHom r a)=
      specialStabilize (2*r) (specialRealification r a) := by
    refine specialMatrices_ext fun i j => ?_
    rw [←specialInclude_succ,specialParity_val,specialInclude_val]
    have h₃ : (unitaryRealificationHom r a).val.det=1 := unitaryRealification_det a
    rw [h₃]
    rfl
  change specialInclude _ (specialParity (2*r) (unitaryRealificationHom r a))=
    specialInclude h (specialRealification r a)
  rw [h₂,←specialInclude_succ]
  exact DFunLike.congr_fun (specialInclude_comp (Nat.le_succ (2*r)) (show 2*r+1≤2*r+k+1 by omega))
    (specialRealification r a)

theorem specialShift_forget (k : ℕ) (h : k≤k+k+1) :
    (specialShift k k).comp (specialForget k)=specialInclude h := by
  refine ContinuousMonoidHom.ext fun a => ?_
  have h₂ : specialParity k a.val=specialStabilize k a := by
    refine specialMatrices_ext fun i j => ?_
    rw [←specialInclude_succ,specialParity_val,specialInclude_val,specialMatrices_det]
  change specialInclude _ (specialParity k a.val)=specialInclude h a
  rw [h₂,←specialInclude_succ]
  exact DFunLike.congr_fun (specialInclude_comp (Nat.le_succ k) (show k+1≤k+k+1 by omega)) a

theorem specialShift_rotation (k r : ℕ) (h : 2*r≤2*r+k+1) :
    torusRotationClassifying r ≫ monoidClassifyingMap (specialShift k (2*r))=
      torusSpecialClassifying r (2*r+k+1) h := by
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg (fun f => torusDiagonalClassifying r ≫ f)
    ((monoidClassifyingMap_comp _ _).symm.trans (congrArg monoidClassifyingMap (specialShift_realification k r h)))

theorem special_cohomology_detection (k m : ℕ) (hm : m+1<k)
    (α : simplicialFreeCohomology (monoidClassifying (specialMatrices k)) (m+1))
    (h : ∀ (N r : ℕ) (hr : 2*r≤N) (hN : k≤N), 2*r<N →
      ∀ β : simplicialFreeCohomology (monoidClassifying (specialMatrices N)) (m+1),
        simplicialClassPullback (monoidClassifyingMap (specialInclude hN)) (m+1) β=α →
          simplicialClassPullback (torusSpecialClassifying r N hr) (m+1) β=0) :
    α=0 := by
  let E (N : ℕ) (hN : k≤N) :=
    LinearEquiv.ofBijective _ (specialInclude_homology_bijective hN (m+1) hm)
  let β (N : ℕ) (hN : k≤N) : simplicialFreeCohomology (monoidClassifying (specialMatrices N)) (m+1) :=
    α ∘ₗ (E N hN).symm.toLinearMap
  have hE (N : ℕ) (hN : k≤N) (x : (freeSimplicialComplex (monoidClassifying (specialMatrices k))).homology (m+1)) :
      β N hN (freeHomologyMap (monoidClassifyingMap (specialInclude hN)) (m+1) x)=α x :=
    congrArg α ((E N hN).symm_apply_apply x)
  have hβ (N : ℕ) (hN : k≤N) :
      simplicialClassPullback (monoidClassifyingMap (specialInclude hN)) (m+1) (β N hN)=α :=
    LinearMap.ext fun x => (simplicialClassPullback_apply_homology _ _ _ _).trans (hE N hN x)
  have hstab (N : ℕ) (hN : k≤N) (y : (freeSimplicialComplex (monoidClassifying (specialMatrices N))).homology (m+1)) :
      β (N+1) (hN.trans (Nat.le_succ N)) (freeHomologyMap (monoidClassifyingMap (specialStabilize N)) (m+1) y)=
        β N hN y := by
    obtain ⟨x,hx⟩ := (specialInclude_homology_bijective hN (m+1) hm).surjective y
    rw [←hx,←freeHomologyMap_comp_apply,←monoidClassifyingMap_comp,←specialInclude_succ,specialInclude_comp]
    exact (hE _ _ x).trans (hE N hN x).symm
  let Q (d : ℕ) : simplicialFreeCohomology (monoidClassifying (OrthogonalMatrices d)) (m+1) :=
    simplicialClassPullback (monoidClassifyingMap (specialShift k d)) (m+1) (β (d+k+1) (by omega))
  have hQv (d : ℕ) (y : (freeSimplicialComplex (monoidClassifying (OrthogonalMatrices d))).homology (m+1)) :
      Q d y=β (d+k+1) (by omega) (freeHomologyMap (monoidClassifyingMap (specialShift k d)) (m+1) y) :=
    simplicialClassPullback_apply_homology _ _ _ _
  have hQ (d : ℕ) : simplicialClassPullback (monoidClassifyingMap (orthogonalStabilize d)) (m+1) (Q (d+1))=Q d := by
    refine LinearMap.ext fun x => ?_
    refine (simplicialClassPullback_apply_homology _ _ _ _).trans ?_
    rw [hQv,hQv]
    exact specialShift_compatible k (m+1) d (by omega) β hstab (d+1+k+1) (by omega) (by omega) (by omega) x
  have ht (r : ℕ) : simplicialClassPullback (torusRotationClassifying r) (m+1) (Q (2*r))=0 := by
    have h₅ := h (2*r+k+1) r (by omega) (by omega) (by omega) (β _ (by omega)) (hβ _ _)
    refine LinearMap.ext fun x => ?_
    refine (simplicialClassPullback_apply_homology _ _ _ _).trans ?_
    rw [hQv]
    refine (congrArg (β (2*r+k+1) (by omega)) ((freeHomologyMap_comp_apply (torusRotationClassifying r)
      (monoidClassifyingMap (specialShift k (2*r))) (m+1) x).symm)).trans ?_
    rw [specialShift_rotation k r (by omega)]
    exact (simplicialClassPullback_apply_homology _ _ _ _).symm.trans (LinearMap.congr_fun h₅ x)
  have h₀ := orthogonalMatrix_torus_detection m Q hQ ht
  refine LinearMap.ext fun x => ?_
  have h₁ := hE (k+k+1) (by omega) x
  rw [←specialShift_forget k (by omega),monoidClassifyingMap_comp,freeHomologyMap_comp_apply,←hQv,h₀ k] at h₁
  exact h₁.symm

theorem special_cohomology_odd (k n : ℕ) (hn : n<k) (hodd : Odd n)
    (α : simplicialFreeCohomology (monoidClassifying (specialMatrices k)) n) : α=0 := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by
    have := hodd.pos
    omega⟩
  refine special_cohomology_detection k m hn α fun N r hr _ _ β _ => LinearMap.ext fun x => ?_
  have := ModuleCat.subsingleton_of_isZero (torus_odd_vanishing r (m+1) hodd)
  rw [Subsingleton.elim x 0,map_zero,map_zero]

theorem special_cohomology_torus (k d : ℕ) (hd : 0<d) (hk : 2*d<k)
    (α : simplicialFreeCohomology (monoidClassifying (specialMatrices k)) (2*d))
    (hα : ∀ e : torusMonomialIndex d d,
      α (freeHomologyMap (torusSpecialClassifying d k hk.le) (2*d) (torusDetecting d d e))=0) : α=0 := by
  obtain ⟨m,hm⟩ : ∃ m, 2*d=m+1 := ⟨2*d-1,by omega⟩
  have main (N r : ℕ) (hr : 2*r≤N) (hN : k≤N)
      (β : simplicialFreeCohomology (monoidClassifying (specialMatrices N)) (2*d))
      (hβ : ∀ x, β (freeHomologyMap (monoidClassifyingMap (specialInclude hN)) (2*d) x)=α x)
      (x : (freeSimplicialComplex (torusClassifyingSimplicialSet r)).homology (2*d)) :
      β (freeHomologyMap (torusSpecialClassifying r N hr) (2*d) x)=0 := by
    have hd' : 2*d≤N := by omega
    have base (y : (freeSimplicialComplex (torusClassifyingSimplicialSet d)).homology (2*d)) :
        β (freeHomologyMap (torusSpecialClassifying d N hd') (2*d) y)=0 := by
      have h₁ : torusSpecialClassifying d N hd'=
          torusSpecialClassifying d k hk.le ≫ monoidClassifyingMap (specialInclude hN) := by
        unfold torusSpecialClassifying
        refine Eq.trans ?_ (Category.assoc _ _ _).symm
        refine congrArg (fun f => torusDiagonalClassifying d ≫ f) ?_
        refine Eq.trans ?_ (monoidClassifyingMap_comp _ _)
        refine congrArg monoidClassifyingMap ?_
        rw [←specialInclude_comp hk.le hN]
        rfl
      rw [h₁,freeHomologyMap_comp_apply,hβ]
      have h₂ : α ∘ₗ freeHomologyMap (torusSpecialClassifying d k hk.le) (2*d)=0 := by
        refine torusDetecting_ext fun e => ?_
        exact hα e
      exact LinearMap.congr_fun h₂ y
    rcases le_or_gt r d with hrd | hrd
    · obtain ⟨j,hj⟩ : ∃ j, r+j=d := ⟨d-r,by omega⟩
      induction j generalizing r with
      | zero =>
        have h₁ : r=d := by omega
        subst h₁
        exact base x
      | succ j ih =>
        have h₁ : 2*(r+1)≤N := by omega
        rw [←torusSpecial_insert (Fin.last r) hr h₁]
        exact ih (r+1) h₁ _ (by omega) (by omega)
    · have h₁ : d≤r := hrd.le
      clear hrd
      induction r, h₁ using Nat.le_induction with
      | base => exact base x
      | succ r h₁ ih =>
        have h₂ : 2*r≤N := by omega
        have h₃ : β ∘ₗ freeHomologyMap (torusSpecialClassifying (r+1) N hr) (2*d)=0 := by
          refine torusDetecting_ext fun e => ?_
          obtain ⟨i,hi⟩ := torusMonomialIndex_zero_entry (Nat.lt_succ_of_le h₁) e
          obtain ⟨a,ha⟩ := torusMonomialInsert_remove e i hi
          change β (freeHomologyMap (torusSpecialClassifying (r+1) N hr) (2*d) (torusDetecting (r+1) d e))=0
          rw [←ha,←torusInsert_detecting,torusSpecial_insert i h₂ hr]
          exact ih h₂ _
        exact LinearMap.congr_fun h₃ x
  have key : ∀ γ : simplicialFreeCohomology (monoidClassifying (specialMatrices k)) (m+1),
      (∀ (N r : ℕ) (hr : 2*r≤N) (hN : k≤N), 2*r<N →
        ∀ β : simplicialFreeCohomology (monoidClassifying (specialMatrices N)) (m+1),
          simplicialClassPullback (monoidClassifyingMap (specialInclude hN)) (m+1) β=γ →
            simplicialClassPullback (torusSpecialClassifying r N hr) (m+1) β=0) → γ=0 :=
    fun γ h => special_cohomology_detection k m (by omega) γ h
  rw [←hm] at key
  refine key α fun N r hr hN _ β hβ => LinearMap.ext fun x => ?_
  refine (simplicialClassPullback_apply_homology _ _ _ _).trans ?_
  exact main N r hr hN β (fun y => (simplicialClassPullback_apply_homology _ _ _ _).symm.trans
    (LinearMap.congr_fun hβ y)) x

theorem exists_odd_entry {r d : ℕ} (hd : Odd d) (e : torusMonomialIndex r d) : ∃ j, Odd (e.val j) := by
  by_contra h
  have h₁ : Even (∑ j,e.val j) :=
    Finset.even_sum _ fun j _ => Nat.not_odd_iff_even.mp fun hj => h ⟨j,hj⟩
  rw [e.property] at h₁
  exact Nat.not_even_iff_odd.mpr hd h₁

theorem special_torus_odd_entry (k d : ℕ) (hk : 2*d<k)
    (α : simplicialFreeCohomology (monoidClassifying (specialMatrices k)) (2*d))
    (e : torusMonomialIndex d d) (j : Fin d) (hj : Odd (e.val j)) :
    α (freeHomologyMap (torusSpecialClassifying d k hk.le) (2*d) (torusDetecting d d e))=0 := by
  have h₁ := torusSpecial_neg j hk.le hk (2*d) (torusDetecting d d e)
  rw [torusNeg_detecting,hj.neg_one_pow,neg_one_smul,map_neg] at h₁
  have h₂ := congrArg α h₁
  rw [map_neg] at h₂
  exact eq_zero_of_neg_eq h₂

theorem special_torus_permutation (k d : ℕ) (hk : 2*d≤k)
    (α : simplicialFreeCohomology (monoidClassifying (specialMatrices k)) (2*d))
    (σ : Fin d ≃ Fin d) (e : torusMonomialIndex d d) :
    α (freeHomologyMap (torusSpecialClassifying d k hk) (2*d) (torusDetecting d d (torusMonomialPermute σ e)))=
      α (freeHomologyMap (torusSpecialClassifying d k hk) (2*d) (torusDetecting d d e)) := by
  rw [←torusPermutation_detecting]
  refine congrArg α ?_
  refine torusSpecial_conjugate (torusReindexHom σ) _ hk hk
    (specialInclude hk (specialRealification d (permutationUnitary σ))) (fun t => ?_) (2*d) _
  change specialInclude hk (specialRealification d (torusUnitaryDiagonal d fun i => t (σ i)))=_
  rw [torusUnitaryDiagonal_permutation,map_mul,map_mul,map_inv,map_mul,map_mul,map_inv]

theorem exists_permutation_of_parts {d : ℕ} (a b : Fin d → ℕ)
    (h : (Finset.univ.val.map a).filter (· ≠ 0)=(Finset.univ.val.map b).filter (· ≠ 0)) :
    ∃ σ : Fin d ≃ Fin d, ∀ j, b (σ j)=a j := by
  have hz (c : Fin d → ℕ) : (Finset.univ.val.map c).filter (fun x => ¬x ≠ 0)=
      Multiset.replicate (d-((Finset.univ.val.map c).filter (· ≠ 0)).card) 0 := by
    have h₁ := congrArg Multiset.card (Multiset.filter_add_not (· ≠ 0) (Finset.univ.val.map c))
    rw [Multiset.card_add,Multiset.card_map,Finset.card_val,Finset.card_univ,Fintype.card_fin] at h₁
    refine Multiset.eq_replicate.mpr ⟨by omega,fun x hx => ?_⟩
    exact not_not.mp (Multiset.mem_filter.mp hx).2
  have hm : Finset.univ.val.map a=Finset.univ.val.map b := by
    rw [←Multiset.filter_add_not (· ≠ 0) (Finset.univ.val.map a),
      ←Multiset.filter_add_not (· ≠ 0) (Finset.univ.val.map b),hz,hz,h]
  have hc (c : Fin d → ℕ) (x : ℕ) : Fintype.card {j // c j=x}=(Finset.univ.val.map c).count x := by
    rw [Fintype.card_subtype,Multiset.count_map,Finset.card_def,Finset.filter_val]
    exact congrArg Multiset.card (Multiset.filter_congr fun j _ => eq_comm)
  let E (x : ℕ) : {j // a j=x} ≃ {j // b j=x} := Fintype.equivOfCardEq (by rw [hc,hc,hm])
  exact ⟨Equiv.ofFiberEquiv E,fun j => Equiv.ofFiberEquiv_map E j⟩

theorem special_cohomology_finrank (k i : ℕ) (hi : 0 < i) (hk : 4*i<k) :
    Module.Finite ℚ (simplicialFreeCohomology (monoidClassifying (specialMatrices k)) (2*(2*i))) ∧
      Module.finrank ℚ (simplicialFreeCohomology (monoidClassifying (specialMatrices k)) (2*(2*i)))≤
        Fintype.card (Nat.Partition i) := by
  classical
  have hk' : 2*(2*i)<k := by omega
  let Φ : simplicialFreeCohomology (monoidClassifying (specialMatrices k)) (2*(2*i)) →ₗ[ℚ]
      torusMonomialIndex (2*i) (2*i) → ℚ :=
    { toFun := fun α e => α (freeHomologyMap (torusSpecialClassifying (2*i) k hk'.le) (2*(2*i))
        (torusDetecting (2*i) (2*i) e))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let P (e : torusMonomialIndex (2*i) (2*i)) (p : Nat.Partition i) : Prop :=
    (∀ j, Even (e.val j)) ∧ (Finset.univ.val.map fun j => e.val j/2).filter (· ≠ 0)=p.parts
  let Ψ : (torusMonomialIndex (2*i) (2*i) → ℚ) →ₗ[ℚ] Nat.Partition i → ℚ :=
    { toFun := fun f p => if h : ∃ e, P e p then f h.choose else 0
      map_add' := fun f g => funext fun p => by
        by_cases h : ∃ e, P e p
        · simp only [Pi.add_apply,dite_eq_left h]
        · simp only [Pi.add_apply,dite_eq_right h,add_zero]
      map_smul' := fun c f => funext fun p => by
        by_cases h : ∃ e, P e p
        · simp only [Pi.smul_apply,dite_eq_left h,RingHom.id_apply]
        · simp only [Pi.smul_apply,dite_eq_right h,smul_zero] }
  have hinj : Function.Injective (Ψ ∘ₗ Φ) := by
    refine (injective_iff_map_eq_zero _).mpr fun α hα => ?_
    refine special_cohomology_torus k (2*i) (by omega) hk' α fun e => ?_
    by_cases hodd : ∃ j, Odd (e.val j)
    · obtain ⟨j,hj⟩ := hodd
      exact special_torus_odd_entry k (2*i) hk' α e j hj
    have heven (j) : Even (e.val j) := Nat.not_odd_iff_even.mp fun hj => hodd ⟨j,hj⟩
    have hsum : ∑ j,e.val j/2=i := by
      have h₁ : ∑ j,e.val j=2*∑ j,e.val j/2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => (Nat.two_mul_div_two_of_even (heven j)).symm
      rw [e.property] at h₁
      omega
    let p : Nat.Partition i :=
      { parts := (Finset.univ.val.map fun j => e.val j/2).filter (· ≠ 0)
        parts_pos := fun hx => Nat.pos_of_ne_zero (Multiset.mem_filter.mp hx).2
        parts_sum := by
          have h₁ := congrArg Multiset.sum
            (Multiset.filter_add_not (· ≠ 0) (Finset.univ.val.map fun j => e.val j/2))
          rw [Multiset.sum_add] at h₁
          have h₂ : ((Finset.univ.val.map fun j => e.val j/2).filter (fun x => ¬x ≠ 0)).sum=0 :=
            Multiset.sum_eq_zero fun x hx => not_not.mp (Multiset.mem_filter.mp hx).2
          rw [h₂,add_zero] at h₁
          exact h₁.trans hsum }
    have hex : ∃ e', P e' p := ⟨e,heven,rfl⟩
    have h₀ := congrFun hα p
    change (if h : ∃ e, P e p then Φ α h.choose else 0)=0 at h₀
    rw [dite_eq_left hex] at h₀
    obtain ⟨σ,hσ⟩ := exists_permutation_of_parts (fun j => e.val j/2) (fun j => hex.choose.val j/2)
      (hex.choose_spec.2).symm
    have h₁ : e=torusMonomialPermute σ hex.choose := by
      refine Subtype.ext (funext fun j => ?_)
      change e.val j=hex.choose.val (σ j)
      rw [←Nat.two_mul_div_two_of_even (heven j),←Nat.two_mul_div_two_of_even (hex.choose_spec.1 (σ j)),hσ]
    change Φ α e=0
    rw [h₁]
    exact (special_torus_permutation k (2*i) hk'.le α σ hex.choose).trans h₀
  have hfin : Module.Finite ℚ (simplicialFreeCohomology (monoidClassifying (specialMatrices k)) (2*(2*i))) :=
    Module.Finite.of_injective _ hinj
  refine ⟨hfin,?_⟩
  exact (LinearMap.finrank_le_finrank_of_injective hinj).trans_eq (Module.finrank_pi ℚ)

theorem special_homology_zero (k : ℕ) :
    Module.Finite ℚ ((freeSimplicialComplex (monoidClassifying (specialMatrices k))).homology 0) ∧
      Module.finrank ℚ ((freeSimplicialComplex (monoidClassifying (specialMatrices k))).homology 0)≤1 := by
  let S := monoidClassifying (specialMatrices k)
  have : Subsingleton (S _⦋0⦌) := by
    refine ⟨fun a b => ?_⟩
    refine singleObj_functor_ext (fun i j u => ?_)
    have hi : i=j := Subsingleton.elim (α := Fin 1) _ _
    subst hi
    rw [show u=𝟙 i from Subsingleton.elim _ _]
    exact (CategoryTheory.Functor.map_id (asClassifyingSimplex a) i).trans
      (CategoryTheory.Functor.map_id (asClassifyingSimplex b) i).symm
  let K := freeSimplicialComplex S
  let v₀ : S _⦋0⦌ := trivialClassifyingSimplex (specialMatrices k) ⦋0⦌
  let v : freeSimplicialChain S 0 := Finsupp.single v₀ 1
  have hsing (c : freeSimplicialChain S 0) : c=c v₀ • v := by
    refine Finsupp.ext fun x => ?_
    rw [Subsingleton.elim x v₀,Finsupp.smul_apply,smul_eq_mul]
    change c v₀=c v₀*(Finsupp.single v₀ (1:ℚ)) v₀
    rw [Finsupp.single_eq_same,mul_one]
  have hv : v∈simplicialCycles S 0 := by
    change (freeSimplicialComplex S).d 0 0 _=0
    rw [(freeSimplicialComplex S).shape _ _ (by simp)]
    rfl
  let g := chainClass K 0 ⟨v,hv⟩
  have hg (w : K.homology 0) : ∃ s : ℚ, s • g=w := by
    obtain ⟨c,rfl⟩ := chainClass_surjective K 0 w
    let c' : freeSimplicialChain S 0 := c.1
    refine ⟨c' v₀,?_⟩
    refine Eq.trans (map_smul (chainClass K 0) _ _).symm ?_
    exact congrArg (chainClass K 0) (Subtype.ext (hsing c').symm)
  refine ⟨?_,finrank_le_one g hg⟩
  exact Module.Finite.of_surjective (LinearMap.toSpanSingleton ℚ (K.homology 0) g) hg

theorem special_homology_finrank (k i : ℕ) (hk : 4*i<k) :
    Module.Finite ℚ ((freeSimplicialComplex (monoidClassifying (specialMatrices k))).homology (4*i)) ∧
      Module.finrank ℚ ((freeSimplicialComplex (monoidClassifying (specialMatrices k))).homology (4*i))≤
        Fintype.card (Nat.Partition i) := by
  rcases Nat.eq_zero_or_pos i with rfl | (hi : 0 < i)
  · obtain ⟨h₁,h₂⟩ := special_homology_zero k
    exact ⟨h₁,h₂.trans (Fintype.card_pos_iff.mpr inferInstance)⟩
  rw [show 4*i=2*(2*i) by omega]
  obtain ⟨h₁,h₂⟩ := special_cohomology_finrank k i hi hk
  let V := (freeSimplicialComplex (monoidClassifying (specialMatrices k))).homology (2*(2*i))
  have : Module.Finite ℚ (Module.Dual ℚ V) := h₁
  have hV : Module.Finite ℚ V := Module.Finite.of_injective (Module.Dual.eval ℚ V) (Module.eval_apply_injective ℚ)
  exact ⟨hV,(Subspace.dual_finrank_eq (K := ℚ) (V := V)).symm.trans_le h₂⟩

theorem special_homology_vanishing (k n : ℕ) (hn : n<k) (h4 : ¬4∣n)
    (x : (freeSimplicialComplex (monoidClassifying (specialMatrices k))).homology n) : x=0 := by
  refine (Module.forall_dual_apply_eq_zero_iff ℚ x).mp fun α => ?_
  suffices h : α=0 by rw [h,LinearMap.zero_apply]
  rcases Nat.even_or_odd n with ⟨d,hd⟩ | hodd
  · have hd' : n=2*d := by omega
    subst hd'
    have hdo : Odd d := Nat.not_even_iff_odd.mp fun ⟨c,hc⟩ => h4 ⟨c,by omega⟩
    refine special_cohomology_torus k d hdo.pos hn α fun e => ?_
    obtain ⟨j,hj⟩ := exists_odd_entry hdo e
    exact special_torus_odd_entry k d hn α e j hj
  · exact special_cohomology_odd k n hn hodd α

theorem orientedPlane_homology_vanishing (q k n : ℕ) (hk : n<k) (hq : n+k<q) (h4 : ¬4∣n)
    (x : rationalHomology (TopCat.of (OrientedPlane q k)) n) : x=0 := by
  obtain ⟨E⟩ := orientedPlane_special_homology q k n (by omega) hq
  let F := (freeSingularHomologyIso (TopCat.of (OrientedPlane q k)) n).toLinearEquiv
  have h : E (F.symm x)=0 := special_homology_vanishing k n hk h4 _
  have h' : F.symm x=0 := E.injective (h.trans (map_zero E).symm)
  have h'' := congrArg F h'
  rwa [F.apply_symm_apply,map_zero] at h''

theorem orientedPlane_homology_finrank (q k i : ℕ) (hk : 4*i<k) (hq : 4*i+k<q) :
    Module.Finite ℚ (rationalHomology (TopCat.of (OrientedPlane q k)) (4*i)) ∧
      Module.finrank ℚ (rationalHomology (TopCat.of (OrientedPlane q k)) (4*i))≤Fintype.card (Nat.Partition i) := by
  obtain ⟨E⟩ := orientedPlane_special_homology q k (4*i) (by omega) hq
  let F := (freeSingularHomologyIso (TopCat.of (OrientedPlane q k)) (4*i)).toLinearEquiv
  let G := F.symm.trans E
  obtain ⟨h₁,h₂⟩ := special_homology_finrank k i hk
  exact ⟨Module.Finite.equiv G.symm,G.finrank_eq.trans_le h₂⟩

end Novikov.PontryaginDef
