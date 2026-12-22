module

public import Novikov.PositiveDeterminantPath
public import Novikov.WallSurgery.Tori.CobordismNormal
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter
open scoped unitInterval

namespace Novikov.WallSurgery.Tori

section Iso

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

structure PIso (P : C(X, V →L[ℝ] V)) (Q : C(X, W →L[ℝ] W)) where
  hom : C(X, V →L[ℝ] W)
  inv : C(X, W →L[ℝ] V)
  inv_hom : ∀ x v, inv x (hom x v) = P x v
  hom_inv : ∀ x w, hom x (inv x w) = Q x w
  hom_proj : ∀ x v, hom x (P x v) = hom x v
  inv_proj : ∀ x w, inv x (Q x w) = inv x w

namespace PIso

variable {P : C(X, V →L[ℝ] V)} {Q : C(X, W →L[ℝ] W)} {R : C(X, U →L[ℝ] U)}

theorem proj_hom (e : PIso P Q) (x : X) (v : V) : Q x (e.hom x v) = e.hom x v := by
  rw [← e.hom_inv, e.inv_hom, e.hom_proj]

theorem proj_inv (e : PIso P Q) (x : X) (w : W) : P x (e.inv x w) = e.inv x w := by
  rw [← e.inv_hom, e.hom_inv, e.inv_proj]

def symm (e : PIso P Q) : PIso Q P where
  hom := e.inv
  inv := e.hom
  inv_hom := e.hom_inv
  hom_inv := e.inv_hom
  hom_proj := e.inv_proj
  inv_proj := e.hom_proj

def trans (e : PIso P Q) (f : PIso Q R) : PIso P R where
  hom := ⟨fun x => (f.hom x).comp (e.hom x), f.hom.continuous.clm_comp e.hom.continuous⟩
  inv := ⟨fun x => (e.inv x).comp (f.inv x), e.inv.continuous.clm_comp f.inv.continuous⟩
  inv_hom x v := by
    change e.inv x (f.inv x (f.hom x (e.hom x v))) = _
    rw [f.inv_hom, e.proj_hom, e.inv_hom]
  hom_inv x w := by
    change f.hom x (e.hom x (e.inv x (f.inv x w))) = _
    rw [e.hom_inv, f.proj_inv, f.hom_inv]
  hom_proj x v := congrArg (f.hom x) (e.hom_proj x v)
  inv_proj x w := congrArg (e.inv x) (f.inv_proj x w)

def comp (e : PIso P Q) (g : C(Y, X)) : PIso (P.comp g) (Q.comp g) where
  hom := e.hom.comp g
  inv := e.inv.comp g
  inv_hom y := e.inv_hom (g y)
  hom_inv y := e.hom_inv (g y)
  hom_proj y := e.hom_proj (g y)
  inv_proj y := e.inv_proj (g y)

def copy (e : PIso P Q) (P' : C(X, V →L[ℝ] V)) (Q' : C(X, W →L[ℝ] W)) (hP : ∀ x, P' x = P x)
    (hQ : ∀ x, Q' x = Q x) : PIso P' Q' where
  hom := e.hom
  inv := e.inv
  inv_hom x v := by rw [hP]; exact e.inv_hom x v
  hom_inv x w := by rw [hQ]; exact e.hom_inv x w
  hom_proj x v := by rw [hP]; exact e.hom_proj x v
  inv_proj x w := by rw [hQ]; exact e.inv_proj x w

theorem inv_unique {P' : C(Y, V →L[ℝ] V)} {Q' : C(Y, W →L[ℝ] W)} (e : PIso P Q) (e' : PIso P' Q')
    {x : X} {y : Y} (hP : P x = P' y) (hQ : Q x = Q' y) (h : e.hom x = e'.hom y) :
    e.inv x = e'.inv y := by
  refine ContinuousLinearMap.ext fun w => ?_
  rw [← e.inv_proj, hQ, ← e'.hom_inv, ← h, e.inv_hom, hP, e'.proj_inv]

def ofUnit (u v : C(X, V →L[ℝ] V)) (huv : ∀ x z, u x (v x z) = z) (hvu : ∀ x z, v x (u x z) = z)
    (hP : ∀ x z, P x (P x z) = P x z) (hc : ∀ x z, u x (P x z) = P x (u x z)) : PIso P P where
  hom := ⟨fun x => (u x).comp (P x), u.continuous.clm_comp P.continuous⟩
  inv := ⟨fun x => (v x).comp (P x), v.continuous.clm_comp P.continuous⟩
  inv_hom x z := by
    have h : P x (u x (P x z)) = u x (P x z) := by rw [← hc, hP]
    change v x (P x (u x (P x z))) = _
    rw [h, hvu]
  hom_inv x z := by
    have hc' : v x (P x z) = P x (v x z) := by
      conv_lhs => rw [← huv x z, ← hc, hvu]
    have h : P x (v x (P x z)) = v x (P x z) := by rw [hc', hP]
    change u x (P x (v x (P x z))) = _
    rw [h, huv]
  hom_proj x z := congrArg (u x) (hP x z)
  inv_proj x z := congrArg (v x) (hP x z)

theorem bijOn (e : PIso P Q) (x : X) : BijOn (e.hom x) {v | P x v = v} {w | Q x w = w} :=
  InvOn.bijOn (f' := e.inv x) ⟨fun v hv => (e.inv_hom x v).trans hv,
    fun w hw => (e.hom_inv x w).trans hw⟩ (fun v _ => e.proj_hom x v) fun w _ => e.proj_inv x w

end PIso

end Iso

section Transport

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem exists_pIso_transport (P : C(unitInterval × X, V →L[ℝ] V)) (hP : ∀ p v, P p (P p v) = P p v) :
    ∃ τ : PIso (P.comp (⟨fun p => (0, p.2), continuous_const.prodMk continuous_snd⟩ :
      C(unitInterval × X, unitInterval × X))) P,
      ∀ x v, τ.hom (0, x) v = P (0, x) v ∧ τ.inv (0, x) v = P (0, x) v := by
  let c : C(unitInterval × unitInterval × X, V →L[ℝ] V) :=
    P.comp ⟨fun q => (q.1 * q.2.1, q.2.2), by
      refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (continuous_snd.comp continuous_snd)
      exact (continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))⟩
  have hpid : ∀ t, c.curry t * c.curry t = c.curry t := fun t =>
    ContinuousMap.ext fun q => ContinuousLinearMap.ext fun v => hP _ v
  obtain ⟨u, hu, -⟩ := exists_unit_intertwine.{_, 0} (R := C(unitInterval × X, V →L[ℝ] V)) c.curry hpid
  let j : C(unitInterval × X, unitInterval × X) :=
    ⟨fun p => (0, p.2), continuous_const.prodMk continuous_snd⟩
  set p₀ := P.comp j with hp₀
  have h0 : c.curry 0 = p₀ := ContinuousMap.ext fun q => by
    change P (0 * q.1, q.2) = P (0, q.2)
    rw [zero_mul]
  have h1 : c.curry 1 = P := ContinuousMap.ext fun q => by
    change P (1 * q.1, q.2) = P q
    rw [one_mul]
  rw [h0, h1] at hu
  set b : (C(unitInterval × X, V →L[ℝ] V))ˣ :=
    Units.map (ContinuousMap.compMonoidHom' j) u with hb
  have hbp : (b : C(unitInterval × X, V →L[ℝ] V)) * p₀ = p₀ * b :=
    congrArg (ContinuousMap.compMonoidHom' j) hu
  let a : C(unitInterval × X, V →L[ℝ] V) := u.val
  let ai : C(unitInterval × X, V →L[ℝ] V) := u.inv
  let bv : C(unitInterval × X, V →L[ℝ] V) := b.val
  let bi : C(unitInterval × X, V →L[ℝ] V) := b.inv
  have app : ∀ (F G : C(unitInterval × X, V →L[ℝ] V)), F = G → ∀ q v, F q v = G q v :=
    fun F G h q v => DFunLike.congr_fun (DFunLike.congr_fun h q) v
  have aai : ∀ q v, a q (ai q v) = v := fun q v => app _ _ u.val_inv q v
  have aia : ∀ q v, ai q (a q v) = v := fun q v => app _ _ u.inv_val q v
  have bbi : ∀ q v, bv q (bi q v) = v := fun q v => app _ _ b.val_inv q v
  have bib : ∀ q v, bi q (bv q v) = v := fun q v => app _ _ b.inv_val q v
  have hbp' : ∀ q v, bv q (p₀ q v) = p₀ q (bv q v) := fun q v => app _ _ hbp q v
  have hap : ∀ q v, a q (p₀ q v) = P q (a q v) := fun q v => app _ _ hu q v
  have hpp : ∀ q v, p₀ q (p₀ q v) = p₀ q v := fun q v => hP _ v
  have hbip : ∀ q v, bi q (p₀ q v) = p₀ q (bi q v) := fun q v =>
    calc bi q (p₀ q v) = bi q (p₀ q (bv q (bi q v))) := by rw [bbi]
      _ = bi q (bv q (p₀ q (bi q v))) := by rw [hbp']
      _ = p₀ q (bi q v) := by rw [bib]
  let T : C(unitInterval × X, V →L[ℝ] V) :=
    ⟨fun q => (a q).comp ((bi q).comp (p₀ q)),
      a.continuous.clm_comp (bi.continuous.clm_comp p₀.continuous)⟩
  let S : C(unitInterval × X, V →L[ℝ] V) :=
    ⟨fun q => (bv q).comp ((ai q).comp (P q)),
      bv.continuous.clm_comp (ai.continuous.clm_comp P.continuous)⟩
  have hTv : ∀ q v, T q v = a q (bi q (p₀ q v)) := fun _ _ => rfl
  have hSv : ∀ q v, S q v = bv q (ai q (P q v)) := fun _ _ => rfl
  have hST : ∀ q v, S q (T q v) = p₀ q v := fun q v => by
    have h₁ : P q (a q (bi q (p₀ q v))) = a q (bi q (p₀ q v)) := by
      rw [← hap, ← hbip, hpp]
    rw [hSv, hTv, h₁, aia, bbi]
  have hTS : ∀ q v, T q (S q v) = P q v := fun q v => by
    rw [hTv, hSv, ← hbp', bib, hap, aai, hP]
  have hTp : ∀ q v, T q (p₀ q v) = T q v := fun q v => by rw [hTv, hTv, hpp]
  have hSP : ∀ q v, S q (P q v) = S q v := fun q v => by rw [hSv, hSv, hP]
  refine ⟨⟨T, S, hST, hTS, hTp, hSP⟩, fun x v => ?_⟩
  have hab : a (0, x) = bv (0, x) := rfl
  constructor
  · change a (0, x) (bi (0, x) (p₀ (0, x) v)) = P (0, x) v
    rw [hab, bbi]
    rfl
  · change bv (0, x) (ai (0, x) (P (0, x) v)) = P (0, x) v
    have h : ∀ w, ai (0, x) w = bi (0, x) w := fun w => by
      have h₁ := aia (0, x) (bi (0, x) w)
      rw [hab, bbi] at h₁
      exact h₁
    rw [h, bbi]

end Transport

section Lift

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [CompactSpace Y] [CompactSpace Z]
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  (f : C(Y, Z)) (g : C(Z, Y))
  (H : ContinuousMap.Homotopy (ContinuousMap.id Z) (f.comp g))
  (K : ContinuousMap.Homotopy (g.comp f) (ContinuousMap.id Y))

structure LiftData (P : C(Z, V →L[ℝ] V)) where
  T : PIso P (P.comp (f.comp g))
  S : PIso (P.comp (f.comp ContinuousMap.snd)) (P.comp (f.comp K.toContinuousMap))
  S_one : ∀ y v, S.hom (1, y) v = P (f y) v

include H in
theorem nonempty_liftData (P : C(Z, V →L[ℝ] V)) (hP : ∀ z v, P z (P z v) = P z v) :
    Nonempty (LiftData f g K P) := by
  obtain ⟨τ, -⟩ := exists_pIso_transport (P.comp H.toContinuousMap) fun p v => hP _ v
  let j : C(Z, unitInterval × Z) := ⟨fun z => (1, z), continuous_const.prodMk continuous_id⟩
  let G : C(unitInterval × Y, Z) := ⟨fun p => f (K (unitInterval.symm p.1, p.2)),
    f.continuous.comp (K.continuous.comp ((unitInterval.continuous_symm.comp
      continuous_fst).prodMk continuous_snd))⟩
  obtain ⟨τ₂, hτ₂⟩ := exists_pIso_transport (P.comp G) fun p v => hP _ v
  let s : C(unitInterval × Y, unitInterval × Y) := ⟨fun p => (unitInterval.symm p.1, p.2),
    (unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd⟩
  refine ⟨⟨(τ.comp j).copy _ _ (fun z => ?_) (fun z => ?_),
    (τ₂.comp s).copy _ _ (fun p => ?_) (fun p => ?_), fun y v => ?_⟩⟩
  · exact congrArg P (H.apply_zero z).symm
  · exact congrArg P (H.apply_one z).symm
  · change P (f p.2) = P (f (K (unitInterval.symm 0, p.2)))
    rw [unitInterval.symm_zero, K.apply_one]
    rfl
  · change P (f (K p)) = P (f (K (unitInterval.symm (unitInterval.symm p.1), p.2)))
    rw [unitInterval.symm_symm]
  · change τ₂.hom (unitInterval.symm 1, y) v = P (f y) v
    rw [unitInterval.symm_one, (hτ₂ y v).1]
    change P (f (K (unitInterval.symm 0, y))) v = _
    rw [unitInterval.symm_zero, K.apply_one]
    rfl

variable {f g K}
variable {P : C(Z, V →L[ℝ] V)} {Q : C(Z, W →L[ℝ] W)}

def LiftData.atZero (D : LiftData f g K P) : PIso (P.comp f) (P.comp (f.comp (g.comp f))) :=
  (D.S.comp ⟨fun y => (0, y), continuous_const.prodMk continuous_id⟩).copy _ _ (fun _ => rfl)
    fun y => congrArg (fun y' => P (f y')) (K.apply_zero y).symm

def LiftData.twist (D : LiftData f g K P) : PIso (P.comp f) (P.comp f) :=
  ((D.T.comp f).copy (P.comp f) (P.comp (f.comp (g.comp f))) (fun _ => rfl) fun _ => rfl).trans
    D.atZero.symm

def LiftData.core (D : LiftData f g K P) (E : LiftData f g K Q) (χ : PIso (P.comp f) (Q.comp f)) :
    PIso (P.comp f) (Q.comp f) :=
  D.twist.symm.trans (χ.trans E.twist)

def LiftData.lift (D : LiftData f g K P) (E : LiftData f g K Q) (χ : PIso (P.comp f) (Q.comp f)) :
    PIso P Q :=
  D.T.trans ((((D.core E χ).comp g).copy (P.comp (f.comp g)) (Q.comp (f.comp g)) (fun _ => rfl)
    fun _ => rfl).trans E.T.symm)

def LiftData.homotopy (D : LiftData f g K P) (E : LiftData f g K Q)
    (χ : PIso (P.comp f) (Q.comp f)) :
    PIso (P.comp (f.comp (ContinuousMap.snd : C(unitInterval × Y, Y))))
      (Q.comp (f.comp ContinuousMap.snd)) :=
  ((D.twist.comp ContinuousMap.snd).copy (P.comp (f.comp ContinuousMap.snd))
      (P.comp (f.comp ContinuousMap.snd)) (fun _ => rfl) fun _ => rfl).trans
    (D.S.trans ((((D.core E χ).comp K.toContinuousMap).copy (P.comp (f.comp K.toContinuousMap))
        (Q.comp (f.comp K.toContinuousMap)) (fun _ => rfl) fun _ => rfl).trans
      (E.S.symm.trans
        ((E.twist.symm.comp ContinuousMap.snd).copy (Q.comp (f.comp ContinuousMap.snd))
          (Q.comp (f.comp ContinuousMap.snd)) (fun _ => rfl) fun _ => rfl))))

omit [CompactSpace Y] [CompactSpace Z] [CompleteSpace V] [CompleteSpace W] in
theorem LiftData.homotopy_hom (D : LiftData f g K P) (E : LiftData f g K Q)
    (χ : PIso (P.comp f) (Q.comp f)) (s : unitInterval) (y : Y) (v : V) :
    (D.homotopy E χ).hom (s, y) v = E.twist.inv y (E.S.inv (s, y)
      ((D.core E χ).hom (K (s, y)) (D.S.hom (s, y) (D.twist.hom y v)))) := rfl

omit [CompactSpace Y] [CompactSpace Z] [CompleteSpace V] [CompleteSpace W] in
theorem LiftData.homotopy_zero (D : LiftData f g K P) (E : LiftData f g K Q)
    (χ : PIso (P.comp f) (Q.comp f)) (y : Y) :
    (D.homotopy E χ).hom (0, y) = (D.lift E χ).hom (f y) := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [D.homotopy_hom]
  have e : ∀ (c : PIso (P.comp f) (Q.comp f)) (y' : Y) (h : y' = g (f y)),
      c.hom y' = c.hom (g (f y)) := fun c y' h => by rw [h]
  rw [e (D.core E χ) _ (K.apply_zero y)]
  have h₁ : D.S.hom (0, y) (D.twist.hom y v) = D.T.hom (f y) v := by
    change D.atZero.hom y (D.atZero.inv y (D.T.hom (f y) v)) = _
    rw [D.atZero.hom_inv]
    exact D.T.proj_hom (f y) v
  have h₂ : ∀ w : W, E.twist.inv y (E.S.inv (0, y) w) =
      E.T.inv (f y) (Q (f (g (f y))) w) := fun w => by
    change E.T.inv (f y) (E.atZero.hom y (E.atZero.inv y w)) = _
    rw [E.atZero.hom_inv]
    rfl
  rw [h₁, h₂]
  have h₃ : Q (f (g (f y))) ((D.core E χ).hom (g (f y)) (D.T.hom (f y) v)) =
      (D.core E χ).hom (g (f y)) (D.T.hom (f y) v) := (D.core E χ).proj_hom _ _
  rw [h₃]
  rfl

omit [CompactSpace Y] [CompactSpace Z] [CompleteSpace V] [CompleteSpace W] in
theorem LiftData.homotopy_one (D : LiftData f g K P) (E : LiftData f g K Q)
    (χ : PIso (P.comp f) (Q.comp f)) (y : Y) : (D.homotopy E χ).hom (1, y) = χ.hom y := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [D.homotopy_hom]
  have e : ∀ (c : PIso (P.comp f) (Q.comp f)) (y' : Y) (h : y' = y), c.hom y' = c.hom y :=
    fun c y' h => by rw [h]
  rw [e (D.core E χ) _ (K.apply_one y), D.S_one]
  have h₁ : (D.core E χ).hom y (P (f y) (D.twist.hom y v)) =
      (D.core E χ).hom y (D.twist.hom y v) := (D.core E χ).hom_proj y _
  have h₂ : ∀ w, E.S.inv (1, y) (E.S.hom (1, y) w) = Q (f y) w := fun w => E.S.inv_hom (1, y) w
  have h₃ : ∀ w, Q (f y) w = w → E.S.inv (1, y) w = w := fun w hw => by
    have h := h₂ w
    rw [E.S_one, hw] at h
    exact h
  rw [h₁, h₃ _ ((D.core E χ).proj_hom y _)]
  change E.twist.inv y (E.twist.hom y (χ.hom y (D.twist.inv y (D.twist.hom y v)))) = _
  rw [E.twist.inv_hom, D.twist.inv_hom]
  change Q (f y) (χ.hom y (P (f y) v)) = _
  have h₄ : χ.hom y (P (f y) v) = χ.hom y v := χ.hom_proj y v
  have h₅ : Q (f y) (χ.hom y v) = χ.hom y v := χ.proj_hom y v
  rw [h₄, h₅]

omit [CompactSpace Y] [CompactSpace Z] [CompleteSpace V] in
theorem LiftData.core_self (D : LiftData f g K P) (χ : PIso (P.comp f) (P.comp f)) {y : Y}
    (hχ : χ.hom y = P (f y)) : (D.core D χ).hom y = P (f y) := by
  refine ContinuousLinearMap.ext fun v => ?_
  change D.twist.hom y (χ.hom y (D.twist.inv y v)) = P (f y) v
  have h : P (f y) (D.twist.inv y v) = D.twist.inv y v := D.twist.proj_inv y v
  rw [hχ, h]
  exact D.twist.hom_inv y v

omit [CompactSpace Y] [CompactSpace Z] [CompleteSpace V] in
theorem LiftData.lift_self (D : LiftData f g K P) (χ : PIso (P.comp f) (P.comp f)) {z : Z}
    (hχ : χ.hom (g z) = P (f (g z))) : (D.lift D χ).hom z = P z := by
  refine ContinuousLinearMap.ext fun v => ?_
  change D.T.inv z ((D.core D χ).hom (g z) (D.T.hom z v)) = P z v
  rw [D.core_self χ hχ]
  have h : P (f (g z)) (D.T.hom z v) = D.T.hom z v := D.T.proj_hom z v
  rw [h]
  exact D.T.inv_hom z v

omit [CompactSpace Y] [CompactSpace Z] [CompleteSpace V] in
theorem LiftData.homotopy_self (D : LiftData f g K P) (χ : PIso (P.comp f) (P.comp f))
    {s : unitInterval} {y : Y} (hχ : χ.hom (K (s, y)) = P (f (K (s, y)))) :
    (D.homotopy D χ).hom (s, y) = P (f y) := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [D.homotopy_hom, D.core_self χ hχ]
  have h₁ : P (f (K (s, y))) (D.S.hom (s, y) (D.twist.hom y v)) =
      D.S.hom (s, y) (D.twist.hom y v) := D.S.proj_hom (s, y) _
  have h₂ : D.S.inv (s, y) (D.S.hom (s, y) (D.twist.hom y v)) =
      P (f y) (D.twist.hom y v) := D.S.inv_hom (s, y) _
  have h₃ : P (f y) (D.twist.hom y v) = D.twist.hom y v := D.twist.proj_hom y v
  rw [h₁, h₂, h₃]
  exact D.twist.inv_hom y v

end Lift

section Extension

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem exists_unit_extension (A : Set X) (hA : IsClosed A) (E : C(X, V →L[ℝ] V))
    (hE : ∀ x v, E x (E x v) = E x v) (a b : C(unitInterval × A, V →L[ℝ] V))
    (hab : ∀ p v, a p (b p v) = v) (hba : ∀ p v, b p (a p v) = v) (h0 : ∀ x v, a (0, x) v = v)
    (hc : ∀ p v, a p (E (p.2 : X) v) = E (p.2 : X) (a p v)) :
    ∃ u w : C(unitInterval × X, V →L[ℝ] V), (∀ p v, u p (w p v) = v) ∧ (∀ p v, w p (u p v) = v) ∧
      (∀ x v, u (0, x) v = v) ∧ (∀ p v, u p (E p.2 v) = E p.2 (u p v)) ∧
      ∀ (x : A) v, u (1, (x : X)) v = a (1, x) v := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  set aa : C(unitInterval, C(A, V →L[ℝ] V)) := a.curry with haa
  obtain ⟨C, hC⟩ := (isCompact_range b.continuous).isBounded.exists_norm_le
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  set ε := 1 / (2 * (max C 0 + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have huni : UniformContinuous aa := CompactSpace.uniformContinuous_of_continuous (map_continuous aa)
  obtain ⟨δ, hδ0, hδ⟩ := (Metric.uniformContinuous_iff (α := unitInterval) (β := C(A, V →L[ℝ] V))
    (f := aa)).1 huni ε hε0
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ0
  set t : ℕ → unitInterval := fun i => projIcc 0 1 zero_le_one ((i : ℝ) / (m + 1)) with ht
  have hstep : ∀ i x, ‖a (t (i + 1), x) - a (t i, x)‖ ≤ ε := by
    intro i x
    have h₁ : dist (t (i + 1)) (t i) < δ := by
      refine lt_of_le_of_lt ?_ hm
      refine ((LipschitzWith.projIcc zero_le_one).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Nat.cast_succ, ← sub_div, add_sub_cancel_left,
        abs_of_nonneg (by positivity)]
    have h₂ := (ContinuousMap.dist_apply_le_dist (f := aa (t (i + 1))) (g := aa (t i)) x).trans
      (hδ h₁).le
    rwa [dist_eq_norm] at h₂
  have key : ∀ i, ∃ u : (C(unitInterval × X, V →L[ℝ] V))ˣ,
      (∀ x v, u.val (0, x) v = v) ∧ (∀ p v, u.val p (E p.2 v) = E p.2 (u.val p v)) ∧
        ∀ (x : A) v, u.val (1, (x : X)) v = a (t i, x) v := by
    intro i
    induction i with
    | zero =>
      refine ⟨1, fun _ _ => rfl, fun _ _ => rfl, fun x v => ?_⟩
      have e₀ : t 0 = 0 := by
        rw [ht]
        simp only [Nat.cast_zero, zero_div]
        exact projIcc_left zero_le_one
      rw [e₀, h0]
      rfl
    | succ i ih =>
      obtain ⟨u, hu0, huc, hu1⟩ := ih
      let γ : C(A, V →L[ℝ] V) :=
        ⟨fun x => (a (t (i + 1), x)).comp (b (t i, x)) - ContinuousLinearMap.id ℝ V,
          ((a.continuous.comp (Continuous.prodMk_right _)).clm_comp
            (b.continuous.comp (Continuous.prodMk_right _))).sub continuous_const⟩
      have hγ : ∀ x, ‖γ x‖ < 1 / 2 := by
        intro x
        have e : γ x = (a (t (i + 1), x) - a (t i, x)).comp (b (t i, x)) := by
          refine ContinuousLinearMap.ext fun v => ?_
          change a (t (i + 1), x) (b (t i, x) v) - v =
            a (t (i + 1), x) (b (t i, x) v) - a (t i, x) (b (t i, x) v)
          rw [hab]
        have hb : ‖b (t i, x)‖ ≤ max C 0 := (hC _ (mem_range_self _)).trans (le_max_left _ _)
        rw [e]
        refine lt_of_le_of_lt ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hstep i x) hb (norm_nonneg _) hε0.le)) ?_
        rw [hε, div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)]
        linarith
      obtain ⟨g, hg⟩ := γ.exists_restrict_eq hA
      have hgx : ∀ x : A, g x = γ x := fun x => DFunLike.congr_fun hg x
      let π : C(X, V →L[ℝ] V) :=
        ⟨fun x => (E x).comp ((g x).comp (E x)) + (ContinuousLinearMap.id ℝ V - E x).comp
            ((g x).comp (ContinuousLinearMap.id ℝ V - E x)),
          (E.continuous.clm_comp (g.continuous.clm_comp E.continuous)).add
            ((continuous_const.sub E.continuous).clm_comp
              (g.continuous.clm_comp (continuous_const.sub E.continuous)))⟩
      have hπv : ∀ x v, π x v = E x (g x (E x v)) + (g x (v - E x v) - E x (g x (v - E x v))) :=
        fun _ _ => rfl
      have hπc : ∀ x v, π x (E x v) = E x (π x v) := by
        intro x v
        rw [hπv, hπv, hE, sub_self, map_zero, map_zero, sub_zero, add_zero, map_add, map_sub,
          hE, hE, sub_self, add_zero]
      have hπA : ∀ x : A, π x = γ x := by
        intro x
        have hcomm : ∀ v, γ x (E x v) = E x (γ x v) := by
          intro v
          have hbE : b (t i, x) (E x v) = E x (b (t i, x) v) := by
            have h := hc (t i, x) (b (t i, x) v)
            rw [hab] at h
            rw [← h, hba]
          change a (t (i + 1), x) (b (t i, x) (E x v)) - E x v =
            E x (a (t (i + 1), x) (b (t i, x) v) - v)
          rw [hbE, hc (t (i + 1), x), map_sub]
        refine ContinuousLinearMap.ext fun v => ?_
        rw [hπv, hgx, hcomm, hE, map_sub (γ x), hcomm, map_sub (E x), hE, sub_self, sub_zero]
        abel
      let d : C(X, V →L[ℝ] V) :=
        ⟨fun x => (max 1 (2 * ‖π x‖))⁻¹ • π x,
          ((continuous_const.max (continuous_const.mul π.continuous.norm)).inv₀ fun x =>
            (lt_of_lt_of_le one_pos (le_max_left _ _)).ne').smul π.continuous⟩
      have hd : ∀ x, ‖d x‖ ≤ 1 / 2 := by
        intro x
        have hM : 0 < max 1 (2 * ‖π x‖) := lt_of_lt_of_le one_pos (le_max_left _ _)
        change ‖(max 1 (2 * ‖π x‖))⁻¹ • π x‖ ≤ 1 / 2
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hM.le), inv_mul_le_iff₀ hM]
        linarith [le_max_right 1 (2 * ‖π x‖)]
      let e : C(unitInterval × X, V →L[ℝ] V) :=
        ⟨fun p => (p.1 : ℝ) • d p.2,
          (continuous_subtype_val.comp continuous_fst).smul (d.continuous.comp continuous_snd)⟩
      have he : ‖-e‖ < 1 := by
        refine lt_of_le_of_lt ((ContinuousMap.norm_le (-e) (by norm_num : (0 : ℝ) ≤ 1 / 2)).2
          fun p => ?_) (by norm_num)
        change ‖-((p.1 : ℝ) • d p.2)‖ ≤ 1 / 2
        rw [norm_neg, norm_smul, Real.norm_of_nonneg p.1.2.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) p.1.2.2).trans (hd _)
      set w : (C(unitInterval × X, V →L[ℝ] V))ˣ := Units.oneSub (-e) he with hw
      have hwv : ∀ p v, (w * u).val p v = u.val p v + (p.1 : ℝ) • d p.2 (u.val p v) := by
        intro p v
        have h : (w * u).val = (1 - -e) * u.val := rfl
        rw [h]
        change u.val p v - -((p.1 : ℝ) • d p.2 (u.val p v)) = _
        rw [sub_neg_eq_add]
      refine ⟨w * u, fun x v => ?_, fun p v => ?_, fun x v => ?_⟩
      · rw [hwv]
        change u.val (0, x) v + (0 : ℝ) • d x (u.val (0, x) v) = v
        rw [zero_smul, add_zero, hu0]
      · have hdc : ∀ z, d p.2 (E p.2 z) = E p.2 (d p.2 z) := by
          intro z
          change (max 1 (2 * ‖π p.2‖))⁻¹ • π p.2 (E p.2 z) =
            E p.2 ((max 1 (2 * ‖π p.2‖))⁻¹ • π p.2 z)
          rw [hπc, map_smul]
        rw [hwv, hwv, huc, hdc, map_add, map_smul]
      · have hdx : d x = γ x := by
          change (max 1 (2 * ‖π x‖))⁻¹ • π x = γ x
          rw [hπA, max_eq_left (by linarith [hγ x]), inv_one, one_smul]
        rw [hwv, hu1]
        change a (t i, x) v + (1 : ℝ) • d x (a (t i, x) v) = a (t (i + 1), x) v
        rw [one_smul, hdx]
        change a (t i, x) v + (a (t (i + 1), x) (b (t i, x) (a (t i, x) v)) - a (t i, x) v) = _
        rw [hba, add_sub_cancel]
  obtain ⟨u, hu0, huc, hu1⟩ := key (m + 1)
  have e₁ : t (m + 1) = 1 := by
    rw [ht]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [div_self (by positivity)]
    exact projIcc_right zero_le_one
  refine ⟨u.val, u.inv, fun p v => ?_, fun p v => ?_, hu0, huc, fun x v => ?_⟩
  · exact DFunLike.congr_fun (DFunLike.congr_fun u.val_inv p) v
  · exact DFunLike.congr_fun (DFunLike.congr_fun u.inv_val p) v
  · rw [hu1, e₁]

end Extension

section Relative

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [CompactSpace Y] [CompactSpace Z]
  [T2Space Z]
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

theorem exists_relative_lift (f : C(Y, Z)) (g : C(Z, Y))
    (H : ContinuousMap.Homotopy (ContinuousMap.id Z) (f.comp g))
    (K : ContinuousMap.Homotopy (g.comp f) (ContinuousMap.id Y))
    (P : C(Z, V →L[ℝ] V)) (Q : C(Z, W →L[ℝ] W)) (hP : ∀ z v, P z (P z v) = P z v)
    (hQ : ∀ z v, Q z (Q z v) = Q z v) (A : Set Z) (hA : IsClosed A) (Y₁ : Set Y) (m : C(A, Y))
    (ρ : C(unitInterval × A, A)) (hρ0 : ∀ z, ρ (0, z) = z)
    (hρ1 : ∀ z, (ρ (1, z) : Z) = f (m z)) (hm : ∀ z, m z ∈ Y₁) (hfY : ∀ y ∈ Y₁, f y ∈ A)
    (hgA : ∀ z ∈ A, g z ∈ Y₁) (hK : ∀ s, ∀ y ∈ Y₁, K (s, y) ∈ Y₁)
    (τ : PIso (P.restrict A) (Q.restrict A)) (ψ : PIso (P.comp f) (Q.comp f))
    (hψ : ∀ y (hy : y ∈ Y₁), ψ.hom y = τ.hom ⟨f y, hfY y hy⟩) :
    ∃ (Ψ : PIso P Q) (h : PIso (P.comp (f.comp (ContinuousMap.snd : C(unitInterval × Y, Y))))
        (Q.comp (f.comp ContinuousMap.snd))),
      (∀ z : A, Ψ.hom z = τ.hom z) ∧ (∀ y, h.hom (0, y) = Ψ.hom (f y)) ∧
        (∀ y, h.hom (1, y) = ψ.hom y) ∧ ∀ s, ∀ y ∈ Y₁, h.hom (s, y) = ψ.hom y := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  obtain ⟨D⟩ := nonempty_liftData f g H K P hP
  obtain ⟨E⟩ := nonempty_liftData f g H K Q hQ
  set Ψ₀ := D.lift E ψ with hΨ₀
  set H₀ := D.homotopy E ψ with hH₀
  have H00 : ∀ y, H₀.hom (0, y) = Ψ₀.hom (f y) := D.homotopy_zero E ψ
  have H01 : ∀ y, H₀.hom (1, y) = ψ.hom y := D.homotopy_one E ψ
  set ι : C(A, Z) := ⟨Subtype.val, continuous_subtype_val⟩ with hι
  set β : PIso (P.restrict A) (P.restrict A) :=
    τ.trans ((Ψ₀.comp ι).copy (P.restrict A) (Q.restrict A) (fun _ => rfl) fun _ => rfl).symm
    with hβ
  have hβv : ∀ (z : A) v, β.hom z v = Ψ₀.inv z (τ.hom z v) := fun _ _ => rfl
  obtain ⟨R, hR⟩ := exists_pIso_transport (X := A) (P.comp (ι.comp ρ)) fun p v => hP _ v
  set one : C(unitInterval × A, unitInterval × A) :=
    ⟨fun p => (1, p.2), continuous_const.prodMk continuous_snd⟩ with hone
  set B : C(unitInterval × A, V →L[ℝ] V) := P.comp (ι.comp ContinuousMap.snd) with hB
  set R' : PIso B (P.comp (ι.comp ρ)) :=
    R.copy B (P.comp (ι.comp ρ))
      (fun p => congrArg (fun z : A => P z) (hρ0 p.2).symm) fun _ => rfl with hR'
  set γ₁ : PIso B B := R'.trans (((β.comp ρ).copy (P.comp (ι.comp ρ)) (P.comp (ι.comp ρ))
    (fun _ => rfl) fun _ => rfl).trans R'.symm) with hγ₁
  set R₁ : PIso B (P.comp (ι.comp (ρ.comp one))) :=
    (R'.comp one).copy B (P.comp (ι.comp (ρ.comp one))) (fun _ => rfl) fun _ => rfl with hR₁
  set mm : C(unitInterval × A, unitInterval × Y) :=
    ⟨fun p => (p.1, m p.2), continuous_fst.prodMk (m.continuous.comp continuous_snd)⟩ with hmm
  set τ₁ : PIso (P.comp (ι.comp (ρ.comp one))) (Q.comp (ι.comp (ρ.comp one))) :=
    (τ.comp (ρ.comp one)).copy _ _ (fun _ => rfl) fun _ => rfl with hτ₁
  set H₁ : PIso (P.comp (ι.comp (ρ.comp one))) (Q.comp (ι.comp (ρ.comp one))) :=
    (H₀.comp mm).copy _ _ (fun p => congrArg P (hρ1 p.2)) fun p => congrArg Q (hρ1 p.2) with hH₁
  set γ₂ : PIso B B := R₁.trans ((τ₁.trans H₁.symm).trans R₁.symm) with hγ₂
  set γ : PIso B B := γ₁.trans ((γ₁.comp one).symm.trans γ₂) with hγ
  have hγv : ∀ p v, γ.hom p v = γ₂.hom p (γ₁.inv (1, p.2) (γ₁.hom p v)) := fun _ _ => rfl
  have h10 : ∀ z : A, γ₁.hom (0, z) = β.hom z := by
    intro z
    refine ContinuousLinearMap.ext fun v => ?_
    change R.inv (0, z) (β.hom (ρ (0, z)) (R.hom (0, z) v)) = β.hom z v
    rw [(hR z v).1, (hR z _).2]
    change P (ρ (0, z) : Z) (β.hom (ρ (0, z)) (P (ρ (0, z) : Z) v)) = β.hom z v
    rw [hρ0]
    have h₁ : β.hom z (P z v) = β.hom z v := β.hom_proj z v
    have h₂ : P z (β.hom z v) = β.hom z v := β.proj_hom z v
    rw [h₁, h₂]
  have h20 : ∀ z : A, γ₂.hom (0, z) = γ₁.hom (1, z) := by
    intro z
    refine ContinuousLinearMap.ext fun v => ?_
    change R.inv (1, z) (H₀.inv (0, m z) (τ.hom (ρ (1, z)) (R.hom (1, z) v))) =
      R.inv (1, z) (Ψ₀.inv (ρ (1, z)) (τ.hom (ρ (1, z)) (R.hom (1, z) v)))
    have h : H₀.inv (0, m z) = Ψ₀.inv (ρ (1, z)) :=
      H₀.inv_unique Ψ₀ (congrArg P (hρ1 z).symm) (congrArg Q (hρ1 z).symm)
        ((H00 _).trans (congrArg Ψ₀.hom (hρ1 z).symm))
    rw [h]
  have h21 : ∀ (z : A) v, γ₂.hom (1, z) v = P z v := by
    intro z v
    have h : H₀.inv (1, m z) = τ.inv (ρ (1, z)) := by
      have e : (⟨f (m z), hfY _ (hm z)⟩ : A) = ρ (1, z) := Subtype.ext (hρ1 z).symm
      refine H₀.inv_unique τ (congrArg P (hρ1 z).symm) (congrArg Q (hρ1 z).symm) ?_
      rw [H01, hψ _ (hm z), e]
    change R.inv (1, z) (H₀.inv (1, m z) (τ.hom (ρ (1, z)) (R.hom (1, z) v))) = P z v
    have h₁ : P (ρ (1, z) : Z) (R.hom (1, z) v) = R.hom (1, z) v := R.proj_hom (1, z) v
    have h₂ : τ.inv (ρ (1, z)) (τ.hom (ρ (1, z)) (R.hom (1, z) v)) =
        P (ρ (1, z) : Z) (R.hom (1, z) v) := τ.inv_hom _ _
    rw [h, h₂, h₁]
    have h₃ : R.inv (1, z) (R.hom (1, z) v) = P (ρ (0, z) : Z) v := R.inv_hom (1, z) v
    rw [h₃, hρ0]
  have hγ0 : ∀ (z : A) v, γ.hom (0, z) v = β.hom z v := by
    intro z v
    rw [hγv, h20, h10]
    have h₁ : γ₁.hom (1, z) (γ₁.inv (1, z) (β.hom z v)) = P z (β.hom z v) := γ₁.hom_inv _ _
    exact h₁.trans (β.proj_hom z v)
  have hγ1 : ∀ (z : A) v, γ.hom (1, z) v = P z v := by
    intro z v
    have h₁ : γ₁.inv (1, z) (γ₁.hom (1, z) v) = P z v := γ₁.inv_hom _ _
    rw [hγv, h₁, h21, hP]
  set rev : C(unitInterval × A, unitInterval × A) :=
    ⟨fun p => (unitInterval.symm p.1, p.2),
      (unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd⟩ with hrev
  set a : C(unitInterval × A, V →L[ℝ] V) :=
    ⟨fun p => γ.hom (rev p) + (ContinuousLinearMap.id ℝ V - P (p.2 : Z)),
      (γ.hom.continuous.comp rev.continuous).add (continuous_const.sub
        (P.continuous.comp (continuous_subtype_val.comp continuous_snd)))⟩ with ha
  set b : C(unitInterval × A, V →L[ℝ] V) :=
    ⟨fun p => γ.inv (rev p) + (ContinuousLinearMap.id ℝ V - P (p.2 : Z)),
      (γ.inv.continuous.comp rev.continuous).add (continuous_const.sub
        (P.continuous.comp (continuous_subtype_val.comp continuous_snd)))⟩ with hb
  have hav : ∀ p v, a p v = γ.hom (rev p) v + (v - P (p.2 : Z) v) := fun _ _ => rfl
  have hbv : ∀ p v, b p v = γ.inv (rev p) v + (v - P (p.2 : Z) v) := fun _ _ => rfl
  have gP : ∀ (p : unitInterval × A) v, γ.hom p (P (p.2 : Z) v) = γ.hom p v :=
    fun p v => γ.hom_proj p v
  have Pg : ∀ (p : unitInterval × A) v, P (p.2 : Z) (γ.hom p v) = γ.hom p v :=
    fun p v => γ.proj_hom p v
  have iP : ∀ (p : unitInterval × A) v, γ.inv p (P (p.2 : Z) v) = γ.inv p v :=
    fun p v => γ.inv_proj p v
  have Pi : ∀ (p : unitInterval × A) v, P (p.2 : Z) (γ.inv p v) = γ.inv p v :=
    fun p v => γ.proj_inv p v
  have gi : ∀ (p : unitInterval × A) v, γ.hom p (γ.inv p v) = P (p.2 : Z) v :=
    fun p v => γ.hom_inv p v
  have ig : ∀ (p : unitInterval × A) v, γ.inv p (γ.hom p v) = P (p.2 : Z) v :=
    fun p v => γ.inv_hom p v
  have compl : ∀ (z : Z) v, P z (v - P z v) = 0 := fun z v => by rw [map_sub, hP, sub_self]
  have gz : ∀ (p : unitInterval × A) v, γ.hom p (v - P (p.2 : Z) v) = 0 := fun p v => by
    rw [map_sub, gP, sub_self]
  have iz : ∀ (p : unitInterval × A) v, γ.inv p (v - P (p.2 : Z) v) = 0 := fun p v => by
    rw [map_sub, iP, sub_self]
  have hab : ∀ p v, a p (b p v) = v := by
    intro p v
    have h₁ : P (p.2 : Z) (b p v) = γ.inv (rev p) v := by
      rw [hbv, map_add, compl, add_zero]
      exact Pi (rev p) v
    have h₂ : γ.hom (rev p) (b p v) = P (p.2 : Z) v := by
      rw [hbv, map_add]
      have h₃ : γ.hom (rev p) (v - P (p.2 : Z) v) = 0 := gz (rev p) v
      have h₄ : γ.hom (rev p) (γ.inv (rev p) v) = P (p.2 : Z) v := gi (rev p) v
      rw [h₃, h₄, add_zero]
    rw [hav, h₂, h₁, hbv, add_sub_cancel_left, add_sub_cancel]
  have hba : ∀ p v, b p (a p v) = v := by
    intro p v
    have h₁ : P (p.2 : Z) (a p v) = γ.hom (rev p) v := by
      rw [hav, map_add, compl, add_zero]
      exact Pg (rev p) v
    have h₂ : γ.inv (rev p) (a p v) = P (p.2 : Z) v := by
      rw [hav, map_add]
      have h₃ : γ.inv (rev p) (v - P (p.2 : Z) v) = 0 := iz (rev p) v
      have h₄ : γ.inv (rev p) (γ.hom (rev p) v) = P (p.2 : Z) v := ig (rev p) v
      rw [h₃, h₄, add_zero]
    rw [hbv, h₂, h₁, hav, add_sub_cancel_left, add_sub_cancel]
  have h0 : ∀ z v, a (0, z) v = v := by
    intro z v
    rw [hav]
    change γ.hom (unitInterval.symm 0, z) v + (v - P z v) = v
    rw [unitInterval.symm_zero, hγ1, add_sub_cancel]
  have hc : ∀ p v, a p (P (p.2 : Z) v) = P (p.2 : Z) (a p v) := by
    intro p v
    have h₁ : γ.hom (rev p) (P (p.2 : Z) v) = γ.hom (rev p) v := gP (rev p) v
    have h₂ : P (p.2 : Z) (γ.hom (rev p) v) = γ.hom (rev p) v := Pg (rev p) v
    rw [hav, hav, h₁, hP, sub_self, add_zero, map_add, compl, add_zero, h₂]
  obtain ⟨u, w, huw, hwu, -, huc, hu1⟩ := exists_unit_extension A hA P hP a b hab hba h0 hc
  set at1 : C(Z, unitInterval × Z) := ⟨fun z => (1, z), continuous_const.prodMk continuous_id⟩
  set βt : PIso P P := PIso.ofUnit (u.comp at1) (w.comp at1) (fun z v => huw (1, z) v)
    (fun z v => hwu (1, z) v) hP (fun z v => huc (1, z) v) with hβt
  set Ψ₁ : PIso P Q := βt.trans Ψ₀ with hΨ₁
  have hΨ₁A : ∀ z : A, Ψ₁.hom z = τ.hom z := by
    intro z
    refine ContinuousLinearMap.ext fun v => ?_
    change Ψ₀.hom z (u (1, (z : Z)) (P z v)) = τ.hom z v
    have h₁ : a (1, z) (P z v) = β.hom z v := by
      rw [hav, hP, sub_self, add_zero]
      change γ.hom (unitInterval.symm 1, z) (P z v) = β.hom z v
      rw [unitInterval.symm_one, hγ0]
      exact β.hom_proj z v
    have h₂ : Ψ₀.hom z (Ψ₀.inv z (τ.hom z v)) = Q z (τ.hom z v) := Ψ₀.hom_inv _ _
    rw [hu1, h₁, hβv, h₂]
    exact τ.proj_hom z v
  set γ' : PIso (P.comp f) (P.comp f) :=
    ψ.trans ((Ψ₁.comp f).copy (P.comp f) (Q.comp f) (fun _ => rfl) fun _ => rfl).symm with hγ'
  have hγ'1 : ∀ y ∈ Y₁, γ'.hom y = P (f y) := by
    intro y hy
    refine ContinuousLinearMap.ext fun v => ?_
    change Ψ₁.inv (f y) (ψ.hom y v) = P (f y) v
    have h : ψ.hom y = Ψ₁.hom (f y) := (hψ y hy).trans (hΨ₁A ⟨f y, hfY y hy⟩).symm
    rw [h]
    exact Ψ₁.inv_hom _ _
  set δ := D.lift D γ' with hδ
  set Hδ := D.homotopy D γ' with hHδ
  set h := Hδ.trans ((Ψ₁.comp (f.comp ContinuousMap.snd)).copy
    (P.comp (f.comp (ContinuousMap.snd : C(unitInterval × Y, Y))))
    (Q.comp (f.comp ContinuousMap.snd)) (fun _ => rfl) fun _ => rfl) with hh
  have hhv : ∀ s y v, h.hom (s, y) v = Ψ₁.hom (f y) (Hδ.hom (s, y) v) := fun _ _ _ => rfl
  refine ⟨δ.trans Ψ₁, h, fun z => ?_, fun y => ?_, fun y => ?_, fun s y hy => ?_⟩
  · refine ContinuousLinearMap.ext fun v => ?_
    change Ψ₁.hom z (δ.hom z v) = τ.hom z v
    have e : δ.hom (z : Z) = P z := D.lift_self γ' (hγ'1 _ (hgA _ z.2))
    rw [e, Ψ₁.hom_proj, hΨ₁A]
  · refine ContinuousLinearMap.ext fun v => ?_
    have e : Hδ.hom (0, y) = δ.hom (f y) := D.homotopy_zero D γ' y
    rw [hhv, e]
    rfl
  · refine ContinuousLinearMap.ext fun v => ?_
    have e : Hδ.hom (1, y) = γ'.hom y := D.homotopy_one D γ' y
    rw [hhv, e]
    change Ψ₁.hom (f y) (Ψ₁.inv (f y) (ψ.hom y v)) = ψ.hom y v
    have h₁ : Ψ₁.hom (f y) (Ψ₁.inv (f y) (ψ.hom y v)) = Q (f y) (ψ.hom y v) := Ψ₁.hom_inv _ _
    exact h₁.trans (ψ.proj_hom y v)
  · refine ContinuousLinearMap.ext fun v => ?_
    have e : Hδ.hom (s, y) = P (f y) := D.homotopy_self γ' (hγ'1 _ (hK s y hy))
    rw [hhv, e, Ψ₁.hom_proj, hψ y hy, hΨ₁A ⟨f y, hfY y hy⟩]

end Relative

end Novikov.WallSurgery.Tori
