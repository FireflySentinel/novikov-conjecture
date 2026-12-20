module

public import Novikov.ProductSignatureBasis
public import Novikov.CupGradedCommutative
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

@[expose] public section

noncomputable section

open CategoryTheory Novikov.AdditiveAdjoint
open scoped Simplicial Classical

namespace Novikov

variable {l : ℕ} (N : ClosedOrientedManifold.{0} (4*l))

abbrev bettiRank (n : ℕ) : ℕ := Module.finrank ℚ (rationalCohomology N.space n)

abbrev SignatureBlock := (Σ m : Fin (2*l), Fin (bettiRank N m.val)) ⊕ Fin (bettiRank N (2*l))

abbrev signatureBlockType (b : SignatureBlock N) : Type := Sum.elim (fun _ => Bool) (fun _ => Unit) b

instance signatureBlockTypeFintype (b : SignatureBlock N) : Fintype (signatureBlockType N b) :=
  match b with
  | .inl _ => inferInstanceAs (Fintype Bool)
  | .inr _ => inferInstanceAs (Fintype Unit)

abbrev SignatureIndex := Σ b : SignatureBlock N, signatureBlockType N b

def signatureDegree (i : SignatureIndex N) : ℕ :=
  match i with
  | ⟨.inl x, false⟩ => 4*l-x.1.val
  | ⟨.inl x, true⟩ => x.1.val
  | ⟨.inr _, _⟩ => 2*l

def signaturePartner (i : SignatureIndex N) : SignatureIndex N :=
  match i with
  | ⟨.inl x, false⟩ => ⟨.inl x, true⟩
  | ⟨.inl x, true⟩ => ⟨.inl x, false⟩
  | ⟨.inr k, u⟩ => ⟨.inr k, u⟩

theorem signaturePartner_involutive : Function.Involutive (signaturePartner N) := by
  rintro ⟨x|k,t⟩
  · cases t <;> rfl
  · rfl

theorem signatureDegree_add (i : SignatureIndex N) :
    signatureDegree N i+signatureDegree N (signaturePartner N i)=4*l := by
  obtain ⟨x|k,t⟩ := i
  · have hx := x.1.isLt
    cases t
    · change (4*l-x.1.val)+x.1.val=4*l
      omega
    · change x.1.val+(4*l-x.1.val)=4*l
      omega
  · change 2*l+2*l=4*l
    omega

def middleForm : LinearMap.BilinForm ℚ (rationalCohomology N.space (2*l)) :=
  rationalIntersectionForm N (2*l) (by omega)

theorem middleBasis_exists : ∃ v : Module.Basis (Fin (bettiRank N (2*l))) ℚ (rationalCohomology N.space (2*l)),
    (middleForm N).iIsOrtho v := by
  have := N.rationalCohomology_finiteDimensional (2*l)
  have : Invertible (2:ℚ) := invertibleOfNonzero two_ne_zero
  exact LinearMap.BilinForm.exists_orthogonal_basis (B := middleForm N)
    ⟨fun x y => (rationalIntersectionForm_symmetric N).eq x y⟩

def middleBasis : Module.Basis (Fin (bettiRank N (2*l))) ℚ (rationalCohomology N.space (2*l)) :=
  (middleBasis_exists N).choose

def lowBasis (n : ℕ) : Module.Basis (Fin (bettiRank N n)) ℚ (rationalCohomology N.space n) := by
  have := N.rationalCohomology_finiteDimensional n
  exact Module.finBasis ℚ _

def signatureVector (i : SignatureIndex N) : rationalCohomology N.space (signatureDegree N i) :=
  match i with
  | ⟨.inl x, false⟩ => (rationalManifoldPairingEquiv N (4*l-x.1.val) x.1.val
      (by have := x.1.isLt; omega)).symm ((lowBasis N x.1.val).dualBasis x.2)
  | ⟨.inl x, true⟩ => lowBasis N x.1.val x.2
  | ⟨.inr k, _⟩ => middleBasis N k

def signatureWeight (i : SignatureIndex N) : ℚ :=
  match i with
  | ⟨.inl _, false⟩ => 1
  | ⟨.inl x, true⟩ => (-1)^x.1.val
  | ⟨.inr k, _⟩ => middleForm N (middleBasis N k) (middleBasis N k)

theorem signatureWeight_ne (i : SignatureIndex N) : signatureWeight N i≠0 := by
  obtain ⟨x|k,t⟩ := i
  · cases t
    · exact one_ne_zero
    · exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  · exact (middleBasis_exists N).choose_spec.not_isOrtho_basis_self_of_nondegenerate
      (rationalIntersectionForm_nondegenerate N (2*l) (by omega)) k

theorem signatureWeight_symm (i : SignatureIndex N) :
    signatureWeight N i =
      (orientationSign ((signatureDegree N i:ℤ)*(signatureDegree N (signaturePartner N i):ℤ)) : ℚ) *
        signatureWeight N (signaturePartner N i) := by
  obtain ⟨x|k,t⟩ := i
  · have hx := x.1.isLt
    have hs : (orientationSign ((x.1.val:ℤ)*((4*l-x.1.val : ℕ):ℤ)) : ℚ) = (-1)^x.1.val := by
      have hp : Even ((x.1.val:ℤ)*((4*l-x.1.val : ℕ):ℤ)) ↔ Even x.1.val := by
        rw [Int.even_mul,Int.even_coe_nat,Int.even_coe_nat,
          Nat.even_sub (show x.1.val≤4*l by omega)]
        have h4 : Even (4*l) := ⟨2*l,by omega⟩
        tauto
      unfold orientationSign
      rcases Nat.even_or_odd x.1.val with h|h
      · rw [ite_eq_left (hp.mpr h),h.neg_one_pow,Int.cast_one]
      · rw [ite_eq_right (fun e => Nat.not_even_iff_odd.mpr h (hp.mp e)),h.neg_one_pow,Int.cast_neg,Int.cast_one]
    cases t
    · change (1:ℚ) = (orientationSign (((4*l-x.1.val : ℕ):ℤ)*(x.1.val:ℤ)) : ℚ) * (-1)^x.1.val
      rw [mul_comm ((4*l-x.1.val : ℕ):ℤ),hs,←mul_pow,neg_one_mul,neg_neg,one_pow]
    · change (-1:ℚ)^x.1.val = (orientationSign ((x.1.val:ℤ)*((4*l-x.1.val : ℕ):ℤ)) : ℚ) * 1
      rw [hs,mul_one]
  · have h : Even (((2*l : ℕ):ℤ)*((2*l : ℕ):ℤ)) := by
      rw [Int.even_mul,Int.even_coe_nat]
      exact Or.inl (even_two_mul l)
    change middleForm N (middleBasis N k) (middleBasis N k) =
      (orientationSign (((2*l : ℕ):ℤ)*((2*l : ℕ):ℤ)) : ℚ) * middleForm N (middleBasis N k) (middleBasis N k)
    rw [orientationSign,ite_eq_left h,Int.cast_one,one_mul]

theorem signaturePairing (i j : SignatureIndex N) (h : signatureDegree N i+signatureDegree N j=4*l) :
    rationalManifoldPairing N (signatureDegree N i) (signatureDegree N j) h
        (signatureVector N i) (signatureVector N j) =
      if j=signaturePartner N i then signatureWeight N i else 0 := by
  have hdual (m : Fin (2*l)) (a b : Fin (bettiRank N m.val)) (hm : (4*l-m.val)+m.val=4*l) :
      rationalManifoldPairing N (4*l-m.val) m.val hm
        ((rationalManifoldPairingEquiv N (4*l-m.val) m.val hm).symm ((lowBasis N m.val).dualBasis a))
        (lowBasis N m.val b) = if b=a then 1 else 0 := by
    have e := LinearEquiv.apply_symm_apply (rationalManifoldPairingEquiv N (4*l-m.val) m.val hm)
      ((lowBasis N m.val).dualBasis a)
    refine (LinearMap.congr_fun e (lowBasis N m.val b)).trans ?_
    exact Module.Basis.dualBasis_apply_self _ _ _
  obtain ⟨x|k,t⟩ := i <;> obtain ⟨y|k',u⟩ := j
  · obtain ⟨m,a⟩ := x
    obtain ⟨m',b⟩ := y
    have hm := m.isLt
    have hm' := m'.isLt
    cases t <;> cases u
    · change (4*l-m.val)+(4*l-m'.val)=4*l at h
      omega
    · change (4*l-m.val)+m'.val=4*l at h
      obtain rfl : m=m' := Fin.ext (by omega)
      refine (hdual m a b h).trans ?_
      by_cases e : b=a
      · subst e
        rw [ite_eq_left rfl,ite_eq_left (show (⟨.inl ⟨m,b⟩,true⟩ : SignatureIndex N) =
          signaturePartner N ⟨.inl ⟨m,b⟩,false⟩ from rfl)]
        rfl
      · rw [ite_eq_right e,ite_eq_right]
        intro q
        change (⟨.inl ⟨m,b⟩,true⟩ : SignatureIndex N) = ⟨.inl ⟨m,a⟩,true⟩ at q
        cases q
        exact e rfl
    · change m.val+(4*l-m'.val)=4*l at h
      obtain rfl : m=m' := Fin.ext (by omega)
      change rationalCupProduct N.space m.val (4*l-m.val) (4*l) h (lowBasis N m.val a)
          ((rationalManifoldPairingEquiv N (4*l-m.val) m.val (by omega)).symm ((lowBasis N m.val).dualBasis b))
          N.rationalFundamentalClass = _
      rw [rationalCupProduct_gradedComm,LinearMap.smul_apply,←rationalManifoldPairing_apply,hdual]
      have hs : (-1:ℚ)^(m.val*(4*l-m.val)) = (-1)^m.val := by
        have hp : Even (m.val*(4*l-m.val)) ↔ Even m.val := by
          rw [Nat.even_mul,Nat.even_sub (show m.val≤4*l by omega)]
          have h4 : Even (4*l) := ⟨2*l,by omega⟩
          tauto
        rcases Nat.even_or_odd m.val with q|q
        · rw [q.neg_one_pow,(hp.mpr q).neg_one_pow]
        · rw [q.neg_one_pow,(Nat.not_even_iff_odd.mp (fun e => Nat.not_even_iff_odd.mpr q (hp.mp e))).neg_one_pow]
      rw [hs,smul_eq_mul]
      by_cases e : a=b
      · subst e
        rw [ite_eq_left rfl,ite_eq_left (show (⟨.inl ⟨m,a⟩,false⟩ : SignatureIndex N) =
          signaturePartner N ⟨.inl ⟨m,a⟩,true⟩ from rfl),mul_one]
        rfl
      · rw [ite_eq_right e,ite_eq_right,mul_zero]
        intro q
        change (⟨.inl ⟨m,b⟩,false⟩ : SignatureIndex N) = ⟨.inl ⟨m,a⟩,false⟩ at q
        cases q
        exact e rfl
    · change m.val+m'.val=4*l at h
      omega
  · have hx := x.1.isLt
    cases t
    · change (4*l-x.1.val)+2*l=4*l at h
      omega
    · change x.1.val+2*l=4*l at h
      omega
  · have hy := y.1.isLt
    cases u
    · change 2*l+(4*l-y.1.val)=4*l at h
      omega
    · change 2*l+y.1.val=4*l at h
      omega
  · change middleForm N (middleBasis N k) (middleBasis N k') = _
    by_cases e : k=k'
    · subst e
      rw [ite_eq_left (show (⟨.inr k,u⟩ : SignatureIndex N) = signaturePartner N ⟨.inr k,t⟩ from rfl)]
      rfl
    · rw [ite_eq_right]
      · exact (middleBasis_exists N).choose_spec e
      · intro q
        change (⟨.inr k',u⟩ : SignatureIndex N) = ⟨.inr k,t⟩ at q
        cases q
        exact e rfl

def signatureFamily (n : ℕ) (i : {i : SignatureIndex N // signatureDegree N i=n}) :
    rationalCohomology N.space n := i.2 ▸ signatureVector N i.1

theorem signatureFamily_independent (n : ℕ) : LinearIndependent ℚ (signatureFamily N n) := by
  refine Fintype.linearIndependent_iff.mpr fun g hg i₀ => ?_
  let k := signaturePartner N i₀.1
  have hk : n+signatureDegree N k=4*l := by
    have e := signatureDegree_add N i₀.1
    rwa [i₀.2] at e
  have hp (i : {i : SignatureIndex N // signatureDegree N i=n}) :
      rationalManifoldPairing N n (signatureDegree N k) hk (signatureFamily N n i) (signatureVector N k) =
        if i=i₀ then signatureWeight N i₀.1 else 0 := by
    have e : rationalManifoldPairing N n (signatureDegree N k) hk (signatureFamily N n i) (signatureVector N k) =
        if k=signaturePartner N i.1 then signatureWeight N i.1 else 0 := by
      obtain ⟨i,rfl⟩ := i
      exact signaturePairing N i k hk
    rw [e]
    by_cases q : i=i₀
    · subst q
      rw [ite_eq_left rfl,ite_eq_left rfl]
    · rw [ite_eq_right q,ite_eq_right]
      intro r
      exact q (Subtype.ext ((signaturePartner_involutive N).injective r).symm)
  have hz := congrArg (fun a => rationalManifoldPairing N n (signatureDegree N k) hk a (signatureVector N k)) hg
  simp only [map_sum,map_smul,map_zero,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.zero_apply,hp,
    smul_ite,smul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hz
  exact (mul_eq_zero.mp hz).resolve_right (signatureWeight_ne N i₀.1)

theorem signatureFamily_card (n : ℕ) :
    Fintype.card {i : SignatureIndex N // signatureDegree N i=n} = bettiRank N n := by
  have := N.rationalCohomology_finiteDimensional n
  refine le_antisymm (signatureFamily_independent N n).fintype_card_le_finrank ?_
  suffices h : ∃ f : Fin (bettiRank N n) → {i : SignatureIndex N // signatureDegree N i=n},
      Function.Injective f by
    obtain ⟨f,hf⟩ := h
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
  rcases lt_trichotomy n (2*l) with h|h|h
  · refine ⟨fun j => ⟨⟨.inl ⟨⟨n,h⟩,j⟩,true⟩,rfl⟩,fun a b e => ?_⟩
    have q := congrArg Subtype.val e
    cases q
    rfl
  · subst h
    refine ⟨fun j => ⟨⟨.inr j,()⟩,rfl⟩,fun a b e => ?_⟩
    have q := congrArg Subtype.val e
    cases q
    rfl
  · by_cases h4 : n≤4*l
    · have hm : 4*l-n<2*l := by omega
      have hr : bettiRank N n = bettiRank N (4*l-n) := by
        have := N.rationalCohomology_finiteDimensional (4*l-n)
        exact (rationalManifoldPairingEquiv N n (4*l-n) (by omega)).finrank_eq.trans Subspace.dual_finrank_eq
      refine ⟨fun j => ⟨⟨.inl ⟨⟨4*l-n,hm⟩,finCongr hr j⟩,false⟩,by change 4*l-(4*l-n)=n; omega⟩,
        fun a b e => ?_⟩
      exact (finCongr hr).injective
        (eq_of_heq (Sigma.mk.inj (Sum.inl.inj (Sigma.mk.inj (congrArg Subtype.val e)).1)).2)
    · have hs : Subsingleton (rationalHomology N.space n) := N.compactPoincareDuality.2.1 n (by omega)
      have h0 : bettiRank N n=0 := Module.finrank_zero_of_subsingleton
      exact ⟨fun j => absurd j.isLt (by omega),fun a => absurd a.isLt (by omega)⟩

def signatureBasis (n : ℕ) :
    Module.Basis {i : SignatureIndex N // signatureDegree N i=n} ℚ (rationalCohomology N.space n) := by
  have := N.rationalCohomology_finiteDimensional n
  exact Module.Basis.mk (signatureFamily_independent N n)
    ((signatureFamily_independent N n).span_eq_top_of_card_eq_finrank' (signatureFamily_card N n)).ge

theorem signatureBasis_apply (i : SignatureIndex N) :
    signatureBasis N (signatureDegree N i) ⟨i,rfl⟩ = signatureVector N i := by
  simp only [signatureBasis,Module.Basis.coe_mk]
  rfl

def signatureChainBasis : ChainHomologyBasis (TopCat.toSSet.obj N.space) (SignatureIndex N) :=
  cohomologyChainBasis N (signatureDegree N) (signatureBasis N)

theorem cupChainEval_signature (i j : SignatureIndex N)
    (h : signatureDegree N i+signatureDegree N j=4*l) :
    cupChainEval (TopCat.toSSet.obj N.space) (signatureDegree N i) (signatureDegree N j)
        ((signatureChainBasis N).coord i (signatureDegree N i))
        ((signatureChainBasis N).coord j (signatureDegree N j)) (4*l) N.fundamentalFreeCycle =
      if j=signaturePartner N i then signatureWeight N i else 0 := by
  refine (cupChainEval_coord N (signatureDegree N) (signatureBasis N) i j h).trans ?_
  rw [signatureBasis_apply,signatureBasis_apply]
  exact signaturePairing N i j h

theorem sum_sign_signatureWeight :
    ∑ k, realSignInteger (middleForm N (middleBasis N k) (middleBasis N k) : ℝ) = ordinarySignature N := by
  have := N.rationalCohomology_finiteDimensional (2*l)
  have h := rationalBilinSignature_orthogonal (middleForm N)
    (rationalIntersectionForm_nondegenerate N (2*l) (by omega)) (rationalIntersectionForm_symmetric N)
    (middleBasis N) (middleBasis_exists N).choose_spec
  exact h.symm.trans rfl

end Novikov
