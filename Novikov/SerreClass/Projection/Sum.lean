module

public import Novikov.SerreClass.PlaneStable
public import Novikov.SerreClass.Projection.Stabilize

@[expose] public section

noncomputable section

open Matrix Set Function Module Novikov.PontryaginDef
open scoped Topology unitInterval

namespace Novikov.Serre

variable {q k q' k' : ℕ}

theorem realBlock_ll {a b c d : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin c) (Fin d) ℝ)
    (i : Fin a) (j : Fin b) : realBlock A B (Fin.castAdd c i) (Fin.castAdd d j) = A i j := by
  simp [realBlock]

theorem realBlock_lr {a b c d : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin c) (Fin d) ℝ)
    (i : Fin a) (j : Fin d) : realBlock A B (Fin.castAdd c i) (Fin.natAdd b j) = 0 := by
  simp [realBlock]

theorem realBlock_rl {a b c d : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin c) (Fin d) ℝ)
    (i : Fin c) (j : Fin b) : realBlock A B (Fin.natAdd a i) (Fin.castAdd d j) = 0 := by
  simp [realBlock]

theorem realBlock_rr {a b c d : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin c) (Fin d) ℝ)
    (i : Fin c) (j : Fin d) : realBlock A B (Fin.natAdd a i) (Fin.natAdd b j) = B i j := by
  simp [realBlock]

theorem blockFrame_cc (C : Matrix (Fin q) (Fin k) ℝ) (i : Fin q) (j : Fin k) :
    blockFrame C i.castSucc j.castSucc = C i j := by
  simp [blockFrame]

theorem blockFrame_cl (C : Matrix (Fin q) (Fin k) ℝ) (i : Fin q) :
    blockFrame C i.castSucc (Fin.last k) = 0 := by
  simp [blockFrame]

theorem blockFrame_lc (C : Matrix (Fin q) (Fin k) ℝ) (j : Fin k) :
    blockFrame C (Fin.last q) j.castSucc = 0 := by
  simp [blockFrame]

theorem blockFrame_ll (C : Matrix (Fin q) (Fin k) ℝ) :
    blockFrame C (Fin.last q) (Fin.last k) = 1 := by
  simp [blockFrame]

theorem zeroRow_c (C : Matrix (Fin q) (Fin k) ℝ) (i : Fin q) (j : Fin k) :
    zeroRow C i.castSucc j = C i j := by
  simp [zeroRow]

theorem zeroRow_l (C : Matrix (Fin q) (Fin k) ℝ) (j : Fin k) : zeroRow C (Fin.last q) j = 0 := by
  simp [zeroRow]

def identityFrame (m : ℕ) : Frame m m :=
  ⟨1,by rw [transpose_one,Matrix.one_mul]⟩

def padFrame (N : ℕ) : Frame N 0 :=
  ⟨0,Matrix.ext fun i => i.elim0⟩

def stdFrame (k : ℕ) : (e : ℕ) → Frame (k+e) k
  | 0 => identityFrame k
  | e+1 => zeroRowFrame (stdFrame k e)

theorem stdFrame_apply (k e : ℕ) (i : Fin (k+e)) (j : Fin k) :
    (stdFrame k e).1 i j = if (i:ℕ) = j then 1 else 0 := by
  induction e with
  | zero =>
    change (1 : Matrix (Fin k) (Fin k) ℝ) i j = _
    rw [one_apply]
    exact if_congr Fin.ext_iff rfl rfl
  | succ e ih =>
    have key : ∀ i : Fin (k+e+1), zeroRow (stdFrame k e).1 i j =
        if (i:ℕ) = j then 1 else 0 := by
      intro i
      induction i using Fin.lastCases with
      | last =>
        rw [zeroRow_l,ite_eq_right]
        rw [Fin.val_last]
        have := j.isLt
        omega
      | cast i =>
        rw [zeroRow_c,ih]
        rfl
    exact key i

def sumRight (q k : ℕ) (B : Frame q' k') : C(OrientedPlane q k, OrientedPlane (q+q') (k+k')) :=
  (planeSum q k q' k').comp
    ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (Quotient.mk (frameSetoid q' k') B)))

theorem sumRight_mk (B : Frame q' k') (A : Frame q k) :
    sumRight q k B (Quotient.mk (frameSetoid q k) A) = Quotient.mk _ (frameSum A B) :=
  rfl

theorem sumRight_eq (B : Frame q' k') (T : C(OrientedPlane q k, OrientedPlane (q+q') (k+k')))
    (h : ∀ A : Frame q k, ∀ C : Frame (q+q') (k+k'),
      C.1 = realBlock A.1 B.1 → T (Quotient.mk _ A) = Quotient.mk _ C) : sumRight q k B = T := by
  refine ContinuousMap.ext fun P => ?_
  obtain ⟨A,rfl⟩ := Quotient.mk_surjective P
  exact (h A (frameSum A B) rfl).symm

theorem sumRight_identity_zero (q k : ℕ) :
    sumRight q k (identityFrame 0) = ContinuousMap.id (OrientedPlane q k) := by
  refine sumRight_eq (q' := 0) (k' := 0) (identityFrame 0) (ContinuousMap.id _) fun A C h => ?_
  refine congrArg (Quotient.mk (frameSetoid q k)) (Subtype.ext (Matrix.ext fun i j => ?_))
  exact ((congrFun₂ h i j).trans (realBlock_ll A.1 (1 : Matrix (Fin 0) (Fin 0) ℝ) i j)).symm

theorem sumRight_pad_zero (q k : ℕ) :
    sumRight q k (padFrame 0) = ContinuousMap.id (OrientedPlane q k) := by
  have e : padFrame 0 = identityFrame 0 := Subtype.ext (Matrix.ext fun i => i.elim0)
  rw [e,sumRight_identity_zero]

theorem realBlock_identity {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (m : ℕ) :
    realBlock A (1 : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) =
      blockFrame (realBlock A (1 : Matrix (Fin m) (Fin m) ℝ)) := by
  refine Matrix.ext fun i j => ?_
  change realBlock A (1 : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) i j =
    blockFrame (realBlock A (1 : Matrix (Fin m) (Fin m) ℝ))
      (show Fin ((a+m)+1) from i) (show Fin ((b+m)+1) from j)
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      rw [realBlock_ll]
      change _ = blockFrame _ (Fin.castAdd m i).castSucc (Fin.castAdd m j).castSucc
      rw [blockFrame_cc,realBlock_ll]
    | right j =>
      rw [realBlock_lr]
      induction j using Fin.lastCases with
      | last =>
        change _ = blockFrame _ (Fin.castAdd m i).castSucc (Fin.last (b+m))
        rw [blockFrame_cl]
      | cast j =>
        change _ = blockFrame _ (Fin.castAdd m i).castSucc (Fin.natAdd b j).castSucc
        rw [blockFrame_cc,realBlock_lr]
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      rw [realBlock_rl]
      induction i using Fin.lastCases with
      | last =>
        change _ = blockFrame _ (Fin.last (a+m)) (Fin.castAdd m j).castSucc
        rw [blockFrame_lc]
      | cast i =>
        change _ = blockFrame _ (Fin.natAdd a i).castSucc (Fin.castAdd m j).castSucc
        rw [blockFrame_cc,realBlock_rl]
    | right j =>
      rw [realBlock_rr]
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last =>
          change _ = blockFrame _ (Fin.last (a+m)) (Fin.last (b+m))
          rw [blockFrame_ll,one_apply_eq]
        | cast j =>
          change _ = blockFrame _ (Fin.last (a+m)) (Fin.natAdd b j).castSucc
          rw [blockFrame_lc,one_apply_ne (Fin.castSucc_lt_last j).ne']
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          change _ = blockFrame _ (Fin.natAdd a i).castSucc (Fin.last (b+m))
          rw [blockFrame_cl,one_apply_ne (Fin.castSucc_lt_last i).ne]
        | cast j =>
          change _ = blockFrame _ (Fin.natAdd a i).castSucc (Fin.natAdd b j).castSucc
          rw [blockFrame_cc,realBlock_rr]
          simp only [one_apply,Fin.castSucc_inj]

theorem sumRight_identity_succ (q k m : ℕ) :
    sumRight q k (identityFrame (m+1)) =
      (planeSuspend (q+m) (k+m)).comp (sumRight q k (identityFrame m)) := by
  refine sumRight_eq _ _ fun A C h => ?_
  refine congrArg (Quotient.mk (frameSetoid ((q+m)+1) ((k+m)+1))) (Subtype.ext ?_)
  exact (realBlock_identity A.1 m).symm.trans h.symm

theorem realBlock_zeroRow {a b c d : ℕ} (A : Matrix (Fin a) (Fin b) ℝ)
    (B : Matrix (Fin c) (Fin d) ℝ) : realBlock A (zeroRow B) = zeroRow (realBlock A B) := by
  refine Matrix.ext fun i j => ?_
  change realBlock A (zeroRow B) i j =
    zeroRow (realBlock A B) (show Fin ((a+c)+1) from i) j
  induction i using Fin.addCases with
  | left i =>
    change _ = zeroRow (realBlock A B) (Fin.castAdd c i).castSucc j
    rw [zeroRow_c]
    induction j using Fin.addCases with
    | left j => rw [realBlock_ll,realBlock_ll]
    | right j => rw [realBlock_lr,realBlock_lr]
  | right i =>
    induction i using Fin.lastCases with
    | last =>
      change _ = zeroRow (realBlock A B) (Fin.last (a+c)) j
      rw [zeroRow_l]
      induction j using Fin.addCases with
      | left j => rw [realBlock_rl]
      | right j => rw [realBlock_rr,zeroRow_l]
    | cast i =>
      change _ = zeroRow (realBlock A B) (Fin.natAdd a i).castSucc j
      rw [zeroRow_c]
      induction j using Fin.addCases with
      | left j => rw [realBlock_rl,realBlock_rl]
      | right j => rw [realBlock_rr,realBlock_rr,zeroRow_c]

theorem sumRight_zeroRow (q k : ℕ) (B : Frame q' k') :
    sumRight q k (zeroRowFrame B) = (planeExtend (q+q') (k+k')).comp (sumRight q k B) := by
  refine sumRight_eq _ _ fun A C h => ?_
  refine congrArg (Quotient.mk (frameSetoid ((q+q')+1) (k+k'))) (Subtype.ext ?_)
  exact (realBlock_zeroRow A.1 B.1).symm.trans h.symm

variable {S : Type} [TopologicalSpace S] [T2Space S] {n : ℕ}

theorem detects_sumRight_identity (hk : n+1 < k) (hq : n+2 < q) (c : SphereModel n S) (m : ℕ) :
    Detects S (sumRight q k (identityFrame m)) := by
  induction m with
  | zero =>
    rw [sumRight_identity_zero]
    exact Detects.id
  | succ m ih =>
    rw [sumRight_identity_succ]
    exact (detects_planeSuspend (by omega) (by omega) c).comp ih

theorem detects_sumRight_pad (hk : n+k+1 < q) (hq : n+2 < q) (c : SphereModel n S) (N : ℕ) :
    Detects S (sumRight q k (padFrame N)) := by
  induction N with
  | zero =>
    rw [sumRight_pad_zero]
    exact Detects.id
  | succ N ih =>
    have e : padFrame (N+1) = zeroRowFrame (padFrame N) := by
      refine Subtype.ext (Matrix.ext fun _ j => j.elim0)
    rw [e,sumRight_zeroRow]
    exact (detects_planeExtend (q := q+N) (k := k+0) (by omega) (by omega) c).comp ih

theorem detects_sumRight_std (hk : n+1 < k) (hd : n+k+1 < q) (hq : n+2 < q)
    (c : SphereModel n S) (m e : ℕ) : Detects S (sumRight q k (stdFrame m e)) := by
  induction e with
  | zero => exact detects_sumRight_identity hk hq c m
  | succ e ih =>
    change Detects S (sumRight q k (zeroRowFrame (stdFrame m e)))
    rw [sumRight_zeroRow]
    exact (detects_planeExtend (q := q+(m+e)) (k := k+m) (by omega) (by omega) c).comp ih

theorem lifts_sumRight_std {r : ℕ} (hk : r+1 < k) (hd : r+k+1 < q) (hq : r+2 < q)
    (c : SphereModel (r+1) S) (m e : ℕ) : Lifts S (sumRight q k (stdFrame m e)) := by
  induction e with
  | zero =>
    change Lifts S (sumRight q k (identityFrame m))
    induction m with
    | zero =>
      rw [sumRight_identity_zero]
      exact Lifts.id
    | succ m ih =>
      rw [sumRight_identity_succ]
      exact (lifts_planeSuspend (by omega) (by omega) c).comp ih
  | succ e ih =>
    change Lifts S (sumRight q k (zeroRowFrame (stdFrame m e)))
    rw [sumRight_zeroRow]
    exact (lifts_planeExtend (q := q+(m+e)) (k := k+m) (by omega) (by omega) c).comp ih

theorem exists_rotation_stdFrame (k e : ℕ) (B : Frame (k+e+1) k) :
    ∃ R : SO (k+e+1), rotateFrame R (stdFrame k (e+1)) = B := by
  let E := EuclideanSpace ℝ (Fin (k+e+1))
  let v : Fin (k+e+1) → E := fun i =>
    if h : (i:ℕ) < k then WithLp.toLp 2 (fun a => B.1 a ⟨i,h⟩) else 0
  let s : Set (Fin (k+e+1)) := {i | (i:ℕ) < k}
  have val : ∀ i : s, v i = WithLp.toLp 2 (fun a => B.1 a ⟨(i:Fin (k+e+1)),i.2⟩) := fun i =>
    dite_eq_left i.2
  have orth : Orthonormal ℝ (s.domRestrict v) := by
    refine orthonormal_iff_ite.mpr fun i j => ?_
    have h := congrFun₂ B.2 (⟨(i:Fin (k+e+1)),i.2⟩ : Fin k) ⟨(j:Fin (k+e+1)),j.2⟩
    rw [mul_apply,one_apply] at h
    change inner ℝ (v i) (v j) = _
    rw [val,val,PiLp.inner_apply]
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (h.trans (if_congr ?_ rfl rfl))
    · exact mul_comm _ _
    · rw [Fin.ext_iff,Subtype.ext_iff,Fin.ext_iff]
  obtain ⟨b,hb⟩ := orth.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace_fin,Fintype.card_fin])
  let M : Matrix (Fin (k+e+1)) (Fin (k+e+1)) ℝ := of fun a i => b i a
  have MM : Mᵀ * M = 1 := by
    refine Matrix.ext fun i j => ?_
    have h := orthonormal_iff_ite.mp b.orthonormal i j
    rw [PiLp.inner_apply] at h
    rw [mul_apply,one_apply,← h]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have dd : M.det * M.det = 1 := by
    have h := congrArg det MM
    rwa [det_mul,det_transpose,det_one] at h
  let d : Fin (k+e+1) → ℝ := fun i => if i = Fin.last (k+e) then M.det else 1
  have dsq : diagonal d * diagonal d = 1 := by
    rw [diagonal_mul_diagonal]
    refine Eq.trans (congrArg diagonal (funext fun i => ?_)) diagonal_one
    simp only [d]
    split_ifs
    · exact dd
    · exact one_mul 1
  have dprod : (diagonal d).det = M.det := by
    rw [det_diagonal]
    simp only [d]
    rw [Finset.prod_ite_eq' Finset.univ (Fin.last (k+e)) fun _ => M.det,
      ite_eq_left (Finset.mem_univ _)]
  let R : SO (k+e+1) := ⟨M * diagonal d,mem_specialOrthogonalGroup_iff.mpr
    ⟨(mem_orthogonalGroup_iff' (Fin (k+e+1)) ℝ).mpr (by
      change (M * diagonal d)ᵀ * (M * diagonal d) = 1
      rw [transpose_mul,diagonal_transpose,Matrix.mul_assoc,← Matrix.mul_assoc Mᵀ,MM,
        Matrix.one_mul,dsq]),by rw [det_mul,dprod,dd]⟩⟩
  refine ⟨R,Subtype.ext (Matrix.ext fun a j => ?_)⟩
  let j' : Fin (k+e+1) := ⟨j,by have := j.isLt; omega⟩
  have jl : j' ≠ Fin.last (k+e) := fun h => by
    have := congrArg Fin.val h
    simp only [j',Fin.val_last] at this
    have := j.isLt
    omega
  change ((M * diagonal d) * (stdFrame k (e+1)).1 :
    Matrix (Fin (k+e+1)) (Fin k) ℝ) a j = B.1 a j
  rw [mul_apply]
  have col : ∀ i : Fin (k+e+1), (stdFrame k (e+1)).1 i j = if i = j' then 1 else 0 := by
    intro i
    refine (stdFrame_apply k (e+1) i j).trans (if_congr ?_ rfl rfl)
    rw [Fin.ext_iff]
  refine (Finset.sum_congr rfl fun i _ => congrArg _ (col i)).trans ?_
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [mul_diagonal]
  change b j' a * d j' = B.1 a j
  have dj : d j' = 1 := ite_eq_right jl
  have mem : j' ∈ s := j.isLt
  rw [dj,mul_one,hb j' mem,val ⟨j',mem⟩]

theorem detects_sumRight_frame (hk : n+1 < k) (hd : n+k+1 < q) (hq : n+2 < q)
    (c : SphereModel n S) (B : Frame q' k') (h : k' < q') : Detects S (sumRight q k B) := by
  obtain ⟨e,rfl⟩ : ∃ e, q' = k'+e+1 := ⟨q'-k'-1,by omega⟩
  obtain ⟨R,hR⟩ := exists_rotation_stdFrame k' e B
  have := pathConnectedSpace_specialOrthogonal (k'+e+1)
  let γ := PathConnectedSpace.somePath (1 : SO (k'+e+1)) R
  refine (detects_sumRight_std hk hd hq c k' (e+1)).of_homotopic ?_
  let P : OrientedPlane (k'+e+1) k' := Quotient.mk _ (stdFrame k' (e+1))
  refine ⟨{ toContinuousMap := (planeSum q k (k'+e+1) k').comp
              (ContinuousMap.snd.prodMk ((rotatePlane (k'+e) k').comp
                ((γ.toContinuousMap.comp ContinuousMap.fst).prodMk
                  (ContinuousMap.const _ P))))
            map_zero_left := fun w => ?_
            map_one_left := fun w => ?_ }⟩
  · change planeSum q k (k'+e+1) k' (w,rotatePlane (k'+e) k' (γ 0,P)) =
      planeSum q k (k'+e+1) k' (w,P)
    rw [γ.source,rotatePlane_one]
  · change planeSum q k (k'+e+1) k' (w,rotatePlane (k'+e) k' (γ 1,P)) =
      planeSum q k (k'+e+1) k' (w,Quotient.mk _ B)
    rw [γ.target,← hR]
    rfl

end Novikov.Serre
