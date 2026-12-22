module

public import Novikov.SerreClass.Filtration

@[expose] public section

noncomputable section

namespace Novikov.Serre

variable {R : Type} [CommRing R]

universe u v

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]

variable (p : C(E, B)) (x : E)

def Filt (k : ℕ) {n : ℕ} (u : Cube E n) : Prop :=
  ∀ z z' : Fin n → unitInterval, (∀ j : Fin n, (j : ℕ) < k → z j = z' j) → p (u z) = p (u z')

def Good (k : ℕ) {n : ℕ} (u : Cube E n) : Prop := IsBased x u ∧ Filt p k u

def baseCube (k q : ℕ) (u : Cube E (k + q)) : Cube B k :=
  ⟨fun a => p (u (Fin.append a 0)),
    p.continuous.comp (u.continuous.comp
      ((continuous_append k q).comp (continuous_id.prodMk continuous_const)))⟩

def fibCube (k q : ℕ) (u : Cube E (k + q)) : Cube E q :=
  ⟨fun y => u (Fin.append 0 y),
    u.continuous.comp ((continuous_append k q).comp (continuous_const.prodMk continuous_id))⟩

variable {p x}

theorem exists_vertexPoint_append {k q : ℕ} (σ : Fin k → Bool) (τ : Fin q → Bool) :
    ∃ ρ : Fin (k + q) → Bool, Fin.append (vertexPoint σ) (vertexPoint τ) = vertexPoint ρ := by
  refine ⟨Fin.append σ τ, funext fun i => ?_⟩
  induction i using Fin.addCases with
  | left i => simp only [vertexPoint, Fin.append_left]
  | right i => simp only [vertexPoint, Fin.append_right]

theorem IsBased.apply_append {k q : ℕ} {u : Cube E (k + q)} (h : IsBased x u) (σ : Fin k → Bool)
    (τ : Fin q → Bool) : u (Fin.append (vertexPoint σ) (vertexPoint τ)) = x := by
  obtain ⟨ρ, e⟩ := exists_vertexPoint_append σ τ
  rw [e]
  exact h ρ

theorem Good.isBased_baseCube {k q : ℕ} {u : Cube E (k + q)} (h : Good p x k u) :
    IsBased (p x) (baseCube p k q u) := fun σ =>
  congrArg p (h.1.apply_append σ fun _ => false)

theorem Good.isFib_fibCube {k q : ℕ} {u : Cube E (k + q)} (h : Good p x k u) :
    IsFib p x (fibCube k q u) := by
  refine ⟨fun τ => h.1.apply_append (fun _ => false) τ, fun y => ?_⟩
  change p (u (Fin.append 0 y)) = p x
  rw [h.2 (Fin.append 0 y) (Fin.append 0 0) fun j hj => by
    rw [append_apply_of_lt _ _ _ hj, append_apply_of_lt _ _ _ hj]]
  exact congrArg p (h.1.apply_append (fun _ => false) fun _ => false)

theorem Filt.face_high {k q : ℕ} {u : Cube E (k + q + 1)} (h : Filt p k u) (j : Fin (q + 1))
    (ε : Bool) : Filt p k (face (n := k + q) (Fin.natAdd k j) ε u) := by
  intro z z' hz
  obtain ⟨a, y, rfl⟩ := exists_append z
  obtain ⟨a', y', rfl⟩ := exists_append z'
  have e : a = a' := funext fun t => by
    have h := hz (Fin.castAdd q t) t.isLt
    rwa [Fin.append_left, Fin.append_left] at h
  rw [face_natAdd_append, face_natAdd_append]
  refine h _ _ fun m hm => ?_
  rw [append_apply_of_lt _ _ _ hm, append_apply_of_lt _ _ _ hm, e]

theorem Filt.face_low {k n : ℕ} {u : Cube E (n + 1)} (h : Filt p (k + 1) u) (i : Fin (n + 1))
    (hi : (i : ℕ) < k + 1) (ε : Bool) : Filt p k (face i ε u) := by
  intro z z' hz
  refine h _ _ fun m hm => ?_
  simp only [faceInclusion_apply]
  induction m using Fin.succAboveCases i with
  | x => rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
  | p t =>
    rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    refine hz t ?_
    by_contra hc
    have hik : (i : ℕ) ≤ k := by omega
    have : i ≤ t.castSucc := by
      change (i : ℕ) ≤ t
      omega
    rw [Fin.succAbove_of_le_castSucc i t this, Fin.val_succ] at hm
    omega

theorem Good.face_high {k q : ℕ} {u : Cube E (k + q + 1)} (h : Good p x k u) (j : Fin (q + 1))
    (ε : Bool) : Good p x k (face (n := k + q) (Fin.natAdd k j) ε u) :=
  ⟨h.1.face _ _, h.2.face_high j ε⟩

theorem Filt.degen {k n : ℕ} {u : Cube E n} (h : Filt p k u) : Filt p k (degen u) :=
  fun _ _ hz => h _ _ fun j hj => hz j.castSucc hj

theorem Good.degen {k n : ℕ} {u : Cube E n} (h : Good p x k u) : Good p x k (degen u) :=
  ⟨h.1.degen, h.2.degen⟩

theorem baseCube_face_high {k q : ℕ} {u : Cube E (k + q + 1)} (h : Filt p k u) (j : Fin (q + 1))
    (ε : Bool) : baseCube p k q (face (n := k + q) (Fin.natAdd k j) ε u) =
      baseCube p k (q + 1) u := by
  refine ContinuousMap.ext fun a => ?_
  change p (face (n := k + q) (Fin.natAdd k j) ε u (Fin.append a 0)) =
    p (u (Fin.append (m := k) (n := q + 1) a 0))
  rw [face_natAdd_append]
  refine h _ _ fun m hm => ?_
  rw [append_apply_of_lt _ _ _ hm, append_apply_of_lt _ _ _ hm]

theorem fibCube_face_high {k q : ℕ} (u : Cube E (k + q + 1)) (j : Fin (q + 1)) (ε : Bool) :
    fibCube k q (face (n := k + q) (Fin.natAdd k j) ε u) = face j ε (fibCube k (q + 1) u) := by
  refine ContinuousMap.ext fun y => ?_
  exact face_natAdd_append j ε u 0 y

theorem init_cons {n : ℕ} (s : unitInterval) (y : Fin (n + 1) → unitInterval) :
    Fin.init (α := fun _ : Fin (n + 2) => unitInterval) (Fin.cons s y) = Fin.cons s (Fin.init y) := by
  funext i
  induction i using Fin.cases with
  | zero => rfl
  | succ i => rfl

theorem baseCube_degen {k q : ℕ} (u : Cube E (k + q)) :
    baseCube p k (q + 1) (degen (n := k + q) u) = baseCube p k q u := by
  refine ContinuousMap.ext fun a => ?_
  change p (degen (n := k + q) u (Fin.append (m := k) (n := q + 1) a 0)) =
    p (u (Fin.append a 0))
  rw [degen_append]
  rfl

theorem fibCube_degen {k q : ℕ} (u : Cube E (k + q)) :
    fibCube k (q + 1) (degen (n := k + q) u) = degen (fibCube k q u) := by
  refine ContinuousMap.ext fun y => ?_
  exact degen_append u 0 y

structure Lifting (p : C(E, B)) (x : E) (k : ℕ) where
  K : ∀ v : Cube B k, IsBased (p x) v → ∀ (q : ℕ) (w : Cube E q), IsFib p x w → KLift p x v w
  compat : ∀ (v : Cube B k) (hv : IsBased (p x) v) (q : ℕ) (w : Cube E (q + 1))
    (hw : IsFib p x w) (j : Fin (q + 1)) (ε : Bool),
    face (n := k + q) (Fin.natAdd k j) ε (K v hv (q + 1) w hw).cube =
      (K v hv q (face j ε w) (hw.face j ε)).cube
  degenerate : ∀ (v : Cube B k) (hv : IsBased (p x) v) (q : ℕ) (w : Cube E q) (hw : IsFib p x w),
    (K v hv (q + 1) (Novikov.Serre.degen w) hw.degen).cube =
      Novikov.Serre.degen (n := k + q) (K v hv q w hw).cube

theorem exists_lifting (hp : IsSerreFibration p)
    (hF : ∀ e, p e = p x → ∃ γ : Path e x, ∀ t, p (γ t) = p x) (k : ℕ) :
    Nonempty (Lifting p x k) := by
  have h := fun (v : Cube B k) (hv : IsBased (p x) v) => exists_kLifts hp hF v hv
  choose K h1 h2 using h
  exact ⟨⟨K, h1, h2⟩⟩

theorem Lifting.congr {k q : ℕ} (L : Lifting p x k) {v v' : Cube B k} {w w' : Cube E q}
    (ev : v = v') (ew : w = w') (hv : IsBased (p x) v) (hv' : IsBased (p x) v')
    (hw : IsFib p x w) (hw' : IsFib p x w') :
    (L.K v hv q w hw).cube = (L.K v' hv' q w' hw').cube := by
  subst ev
  subst ew
  rfl

def Lifting.top {k q : ℕ} (L : Lifting p x k) (u : Cube E (k + q)) (hu : Good p x k u) :
    Cube E (k + q) :=
  (L.K (baseCube p k q u) hu.isBased_baseCube q (fibCube k q u) hu.isFib_fibCube).cube

structure SLift {k q : ℕ} (L : Lifting p x k) (u : Cube E (k + q)) (hu : Good p x k u) where
  cube : Cube E (k + (q + 1))
  proj : ∀ a s y, p (cube (Fin.append a (Fin.cons s y))) = baseCube p k q u a
  fib : ∀ s y, cube (Fin.append 0 (Fin.cons s y)) = u (Fin.append 0 y)
  zero : ∀ a y, cube (Fin.append a (Fin.cons 0 y)) = u (Fin.append a y)
  one : ∀ a y, cube (Fin.append a (Fin.cons 1 y)) = L.top u hu (Fin.append a y)

variable {k : ℕ} (L : Lifting p x k)

theorem Lifting.top_face {q : ℕ} (u : Cube E (k + q + 1)) (hu : Good p x k u) (j : Fin (q + 1))
    (ε : Bool) :
    face (n := k + q) (Fin.natAdd k j) ε (L.top (q := q + 1) u hu) =
      L.top (face (n := k + q) (Fin.natAdd k j) ε u) (hu.face_high j ε) := by
  unfold Lifting.top
  rw [L.compat]
  exact L.congr (baseCube_face_high hu.2 j ε).symm (fibCube_face_high u j ε).symm _ _ _ _

theorem Lifting.top_degen {q : ℕ} (u : Cube E (k + q)) (hu : Good p x k u) :
    L.top (q := q + 1) (degen (n := k + q) u) hu.degen = degen (n := k + q) (L.top u hu) := by
  unfold Lifting.top
  refine Eq.trans ?_ (L.degenerate (baseCube p k q u) hu.isBased_baseCube q (fibCube k q u)
    hu.isFib_fibCube)
  exact L.congr (baseCube_degen u) (fibCube_degen u) _ _ _ _

theorem exists_sLift_step (hp : IsSerreFibration p) {q : ℕ}
    (low : ∀ (u : Cube E (k + q)) (hu : Good p x k u), SLift L u hu)
    (cons : ∀ (u : Cube E (k + q + 1)) (hu : Good p x k u) (j i : Fin q), j ≤ i →
      ∀ (ε ε' : Bool) (a : Fin k → unitInterval) (y : Fin q → unitInterval),
      (low _ (hu.face_high j.castSucc ε)).cube (Fin.append a (faceInclusion i.succ ε' y)) =
        (low _ (hu.face_high i.succ ε')).cube (Fin.append a (faceInclusion j.succ ε y)))
    (deg : ∀ (u : Cube E (k + q + 1)) (hu : Good p x k u) (u' : Cube E (k + q))
      (hu' : Good p x k u'), u = degen u' → ∀ (j : Fin (q + 1)) (ε : Bool),
      face (n := k + q + 1) (Fin.natAdd k j.succ) ε (degen (n := k + q + 1) (low u' hu').cube) =
        (low _ (hu.face_high j ε)).cube) :
    ∃ high : ∀ (u : Cube E (k + q + 1)) (hu : Good p x k u), SLift L (q := q + 1) u hu,
      (∀ (u : Cube E (k + q + 1)) (hu : Good p x k u) (j : Fin (q + 1)) (ε : Bool),
        face (n := k + q + 1) (Fin.natAdd k j.succ) ε (high u hu).cube =
          (low _ (hu.face_high j ε)).cube) ∧
      (∀ (u : Cube E (k + q)) (hu : Good p x k u),
        (high (degen (n := k + q) u) hu.degen).cube = degen (n := k + q + 1) (low u hu).cube) := by
  classical
  have key : ∀ (u : Cube E (k + q + 1)) (hu : Good p x k u), ∃ S : SLift L (q := q + 1) u hu,
      (∀ (j : Fin (q + 1)) (ε : Bool), face (n := k + q + 1) (Fin.natAdd k j.succ) ε S.cube =
        (low _ (hu.face_high j ε)).cube) ∧
      (∀ (u' : Cube E (k + q)) (hu' : Good p x k u'), u = degen u' →
        S.cube = degen (n := k + q + 1) (low u' hu').cube) := by
    intro u hu
    by_cases hd : ∃ u' : Cube E (k + q), u = degen u'
    · obtain ⟨u', e⟩ := hd
      have hu' : Good p x k u' := by
        have h := hu.face_high (Fin.last q) false
        have l : (Fin.natAdd k (Fin.last q) : Fin (k + q + 1)) = Fin.last (k + q) := Fin.ext rfl
        rw [l, e, face_last_degen] at h
        exact h
      subst e
      let S := low u' hu'
      refine ⟨⟨degen (n := k + q + 1) S.cube, fun a s y => ?_, fun s y => ?_, fun a y => ?_,
        fun a y => ?_⟩, fun j ε => deg _ hu u' hu' rfl j ε, fun u'' hu'' e'' => ?_⟩
      · rw [degen_append (q := q + 1), baseCube_degen]
        have c : Fin.init (α := fun _ : Fin (q + 2) => unitInterval) (Fin.cons s y) =
            Fin.cons s (Fin.init y) := init_cons s y
        rw [c]
        exact S.proj _ _ _
      · rw [degen_append (q := q + 1)]
        have c : Fin.init (α := fun _ : Fin (q + 2) => unitInterval) (Fin.cons s y) =
            Fin.cons s (Fin.init y) := init_cons s y
        rw [c, S.fib, degen_append]
      · rw [degen_append (q := q + 1)]
        have c : Fin.init (α := fun _ : Fin (q + 2) => unitInterval) (Fin.cons 0 y) =
            Fin.cons 0 (Fin.init y) := init_cons 0 y
        rw [c, S.zero, degen_append]
      · rw [degen_append (q := q + 1), L.top_degen u' hu', degen_append]
        have c : Fin.init (α := fun _ : Fin (q + 2) => unitInterval) (Fin.cons 1 y) =
            Fin.cons 1 (Fin.init y) := init_cons 1 y
        rw [c, S.one]
      · have : u' = u'' := by
          have := congrArg (Novikov.Serre.face (Fin.last (k + q)) false) e''
          rwa [face_last_degen, face_last_degen] at this
        subst this
        rfl
    · let w : Cube E (q + 2) := ⟨fun t => u (Fin.append (m := k) (n := q + 1) 0 (Fin.tail t)),
        u.continuous.comp ((continuous_append k (q + 1)).comp (continuous_const.prodMk
          (continuous_pi fun i => continuous_apply i.succ)))⟩
      let ap : C((Fin k → unitInterval) × (Fin (q + 1) → unitInterval),
          Fin (k + (q + 1)) → unitInterval) :=
        ⟨fun z => Fin.append z.1 z.2, continuous_append k (q + 1)⟩
      let G : Fin (q + 2) → Bool →
          C((Fin k → unitInterval) × (Fin (q + 1) → unitInterval), E) :=
        Fin.cons (α := fun _ => Bool → C((Fin k → unitInterval) × (Fin (q + 1) → unitInterval), E))
          (fun ε => cond ε ((L.top (q := q + 1) u hu).comp ap) (u.comp ap))
          (fun j ε => (low _ (hu.face_high j ε)).cube.comp ap)
      have G0f : ∀ a y, G 0 false (a, y) = u (Fin.append (m := k) (n := q + 1) a y) := fun _ _ => rfl
      have G0t : ∀ a y, G 0 true (a, y) =
          L.top (q := q + 1) u hu (Fin.append (m := k) (n := q + 1) a y) :=
        fun _ _ => rfl
      have Gs : ∀ (j : Fin (q + 1)) ε a y, G j.succ ε (a, y) =
          (low _ (hu.face_high j ε)).cube (Fin.append (m := k) (n := q + 1) a y) := fun _ _ _ _ => rfl
      have wc : ∀ s (y : Fin (q + 1) → unitInterval),
          w (Fin.cons s y) = u (Fin.append (m := k) (n := q + 1) 0 y) :=
        fun s y => by
          rfl
      have topfib : ∀ y : Fin (q + 1) → unitInterval,
          L.top (q := q + 1) u hu (Fin.append (m := k) (n := q + 1) 0 y) =
            u (Fin.append (m := k) (n := q + 1) 0 y) := fun y =>
        (L.K (baseCube p k (q + 1) u) hu.isBased_baseCube (q + 1) (fibCube k (q + 1) u)
          hu.isFib_fibCube).fib y
      have G0 : ∀ j ε y, G j ε (0, y) = face j ε w y := by
        intro j ε y
        induction j using Fin.cases with
        | zero =>
          change _ = w (faceInclusion 0 ε y)
          rw [faceInclusion_zero_cons, wc]
          cases ε
          · rfl
          · exact topfib y
        | succ j =>
          obtain ⟨s, t, rfl⟩ : ∃ s t, y = Fin.cons s t := ⟨y 0, Fin.tail y, (Fin.cons_self_tail y).symm⟩
          change _ = w (faceInclusion j.succ ε (Fin.cons s t))
          rw [faceInclusion_succ_cons, wc, Gs, (low _ (hu.face_high j ε)).fib]
          exact face_natAdd_append j ε u 0 t
      have Gc : ∀ (j j' : Fin (q + 2)) (ε ε' : Bool) (a : Fin k → unitInterval)
          (y : Fin (q + 2) → unitInterval), y j = endPoint ε → y j' = endPoint ε' →
          G j ε (a, j.removeNth y) = G j' ε' (a, j'.removeNth y) := by
        intro j j' ε ε' a y h h'
        refine face_consistent (fun j ε y => G j ε (a, y)) (fun j i hji ε ε' t => ?_)
          j j' ε ε' y h h'
        induction j using Fin.cases with
        | zero =>
          rw [Fin.castSucc_zero, faceInclusion_zero_cons, Gs]
          cases ε
          · refine Eq.trans ?_ ((low _ (hu.face_high i ε')).zero a t).symm
            exact (face_natAdd_append i ε' u a t).symm
          · refine Eq.trans ?_ ((low _ (hu.face_high i ε')).one a t).symm
            refine Eq.trans ?_ (congrArg (fun c : Cube E (k + q) => c (Fin.append a t))
              (L.top_face u hu i ε'))
            exact (face_natAdd_append i ε' (L.top (q := q + 1) u hu) a t).symm
        | succ j =>
          induction i using Fin.cases with
          | zero => exact absurd hji (by simp)
          | succ i =>
            rw [Fin.castSucc_succ, Gs, Gs]
            exact cons u hu j i (Fin.succ_le_succ_iff.mp hji) ε ε' a t
      obtain ⟨h, h1, h2, h3⟩ := hp.lift_faces (p := k) (q := q + 1)
        ((baseCube p k (q + 1) u).comp ContinuousMap.fst) w G G0 Gc
        (fun t => by
          change p (u (Fin.append (m := k) (n := q + 1) 0 (Fin.tail t))) =
            p (u (Fin.append (m := k) (n := q + 1) 0 0))
          exact hu.2 _ _ fun m hm => by
            rw [append_apply_of_lt _ _ _ hm, append_apply_of_lt _ _ _ hm])
        (fun j ε a y => by
          change p (G j ε (a, y)) = baseCube p k (q + 1) u a
          induction j using Fin.cases with
          | zero =>
            cases ε
            · change p (u (Fin.append (m := k) (n := q + 1) a y)) =
                p (u (Fin.append (m := k) (n := q + 1) a 0))
              exact hu.2 _ _ fun m hm => by
                rw [append_apply_of_lt _ _ _ hm, append_apply_of_lt _ _ _ hm]
            · exact (L.K (baseCube p k (q + 1) u) hu.isBased_baseCube (q + 1)
                (fibCube k (q + 1) u) hu.isFib_fibCube).proj a y
          | succ j =>
            obtain ⟨s, t, rfl⟩ : ∃ s t, y = Fin.cons s t :=
              ⟨y 0, Fin.tail y, (Fin.cons_self_tail y).symm⟩
            rw [Gs, (low _ (hu.face_high j ε)).proj, baseCube_face_high hu.2])
      let S : Cube E (k + (q + 2)) := h.comp
        ⟨(appendHomeomorph k (q + 2)).symm, (appendHomeomorph k (q + 2)).symm.continuous⟩
      have Sa : ∀ a y, S (Fin.append a y) = h (a, y) := fun a y =>
        congrArg h ((appendHomeomorph k (q + 2)).symm_apply_apply (a, y))
      refine ⟨⟨S, fun a s y => ?_, fun s y => ?_, fun a y => ?_, fun a y => ?_⟩,
        fun j ε => ?_, fun u' _ e => absurd ⟨u', e⟩ hd⟩
      · rw [Sa, h1]
        rfl
      · rw [Sa, h2, wc]
      · rw [Sa, show Fin.cons 0 y = faceInclusion 0 false y from
          (faceInclusion_zero_cons false y).symm, h3, G0f]
      · rw [Sa, show Fin.cons 1 y = faceInclusion 0 true y from
          (faceInclusion_zero_cons true y).symm, h3, G0t]
      · refine cube_append_ext (X := E) (k := k) (q := q + 1) fun a y => ?_
        refine (face_natAdd_append (q := q + 1) j.succ ε S a y).trans ?_
        rw [Sa, h3, Gs]
  choose high h1 h2 using key
  exact ⟨high, h1, fun u hu => h2 _ _ u hu rfl⟩

structure SStage (q : ℕ) where
  low : ∀ (u : Cube E (k + q)) (hu : Good p x k u), SLift L u hu
  high : ∀ (u : Cube E (k + q + 1)) (hu : Good p x k u), SLift L (q := q + 1) u hu
  compat : ∀ (u : Cube E (k + q + 1)) (hu : Good p x k u) (j : Fin (q + 1)) (ε : Bool),
    face (n := k + q + 1) (Fin.natAdd k j.succ) ε (high u hu).cube =
      (low _ (hu.face_high j ε)).cube
  degenerate : ∀ (u : Cube E (k + q)) (hu : Good p x k u),
    (high (degen (n := k + q) u) hu.degen).cube = degen (n := k + q + 1) (low u hu).cube

variable {L}

theorem SStage.low_congr {q : ℕ} (S : SStage L q) {u u' : Cube E (k + q)} (e : u = u')
    (hu : Good p x k u) (hu' : Good p x k u') : (S.low u hu).cube = (S.low u' hu').cube := by
  subst e
  rfl

theorem SStage.high_congr {q : ℕ} (S : SStage L q) {u u' : Cube E (k + q + 1)} (e : u = u')
    (hu : Good p x k u) (hu' : Good p x k u') : (S.high u hu).cube = (S.high u' hu').cube := by
  subst e
  rfl

theorem SStage.exists_succ (hp : IsSerreFibration p) {q : ℕ} (S : SStage L q) :
    ∃ T : SStage L (q + 1), T.low = S.high := by
  obtain ⟨high, h1, h2⟩ := exists_sLift_step L hp (q := q + 1) S.high
    (fun u hu j i hji ε ε' a y => by
      rw [← face_natAdd_append (q := q + 1), ← face_natAdd_append (q := q + 1), S.compat,
        S.compat]
      refine congrArg (fun c : Cube E (k + (q + 1)) => c (Fin.append a y))
        (S.low_congr ?_ _ _)
      have l1 : (Fin.natAdd k j.castSucc : Fin (k + q + 1 + 1)) =
          (Fin.natAdd k j : Fin (k + q + 1)).castSucc := Fin.ext rfl
      have l2 : (Fin.natAdd k i.succ : Fin (k + q + 1 + 1)) =
          (Fin.natAdd k i : Fin (k + q + 1)).succ := Fin.ext rfl
      have l3 : (Fin.natAdd k i : Fin (k + q + 1)) ≥ Fin.natAdd k j := by
        change k + (j : ℕ) ≤ k + i
        have : (j : ℕ) ≤ i := hji
        omega
      have f := face_face (n := k + q) l3 ε ε' u
      rw [← l1, ← l2] at f
      exact f.symm)
    (fun u hu u' hu' e j ε => by
      subst e
      induction j using Fin.lastCases with
      | last =>
        have l : (Fin.natAdd k (Fin.last (q + 1)).succ : Fin (k + (q + 1) + 1 + 1)) =
          Fin.last (k + q + 1 + 1) := Fin.ext rfl
        rw [l]
        refine (face_last_degen (n := k + q + 1 + 1) ε _).trans (S.high_congr ?_ _ _)
        have l' : (Fin.natAdd k (Fin.last (q + 1)) : Fin (k + q + 1 + 1)) =
          Fin.last (k + q + 1) := Fin.ext rfl
        rw [l']
        exact (face_last_degen ε u').symm
      | cast j =>
        have l : (Fin.natAdd k j.castSucc.succ : Fin (k + (q + 1) + 1 + 1)) =
          (Fin.natAdd k j.succ : Fin (k + q + 1 + 1)).castSucc := Fin.ext rfl
        have l' : (Fin.natAdd k j.castSucc : Fin (k + q + 1 + 1)) =
          (Fin.natAdd k j : Fin (k + q + 1)).castSucc := Fin.ext rfl
        rw [l]
        refine (face_castSucc_degen (n := k + q + 1) _ ε (S.high u' hu').cube).trans ?_
        rw [S.compat u' hu' j ε]
        refine (S.degenerate _ (hu'.face_high j ε)).symm.trans (S.high_congr ?_ _ _)
        rw [l']
        exact (face_castSucc_degen (n := k + q) _ ε u').symm)
  exact ⟨⟨S.high, high, h1, h2⟩, rfl⟩

theorem exists_sStage_zero (hp : IsSerreFibration p) : Nonempty (SStage L 0) := by
  classical
  have base : ∀ (u : Cube E (k + 0)) (hu : Good p x k u), Nonempty (SLift L (q := 0) u hu) := by
    intro u hu
    let w : Cube E 1 := ⟨fun _ => u (Fin.append 0 0), continuous_const⟩
    let ap : C((Fin k → unitInterval) × (Fin 0 → unitInterval), Fin (k + 0) → unitInterval) :=
      ⟨fun z => Fin.append z.1 z.2, continuous_append k 0⟩
    have topfib : ∀ y : Fin 0 → unitInterval, L.top (q := 0) u hu (Fin.append 0 y) =
        u (Fin.append 0 y) := fun y =>
      (L.K (baseCube p k 0 u) hu.isBased_baseCube 0 (fibCube k 0 u) hu.isFib_fibCube).fib y
    let G : Fin 1 → Bool → C((Fin k → unitInterval) × (Fin 0 → unitInterval), E) :=
      fun _ ε => cond ε ((L.top (q := 0) u hu).comp ap) (u.comp ap)
    have y0 : ∀ y : Fin 0 → unitInterval, y = 0 := fun y => funext fun i => i.elim0
    obtain ⟨h, h1, h2, h3⟩ := hp.lift_faces (p := k) (q := 0)
      ((baseCube p k 0 u).comp ContinuousMap.fst) w G
      (fun j ε y => by
        rw [y0 y]
        change _ = u (Fin.append 0 0)
        cases ε
        · rfl
        · exact topfib 0)
      (fun j j' ε ε' a y e e' => by
        obtain rfl : j = j' := Fin.ext (by omega)
        obtain rfl : ε = ε' := endPoint_injective (e.symm.trans e')
        rfl)
      (fun _ => rfl)
      (fun j ε a y => by
        change p (G j ε (a, y)) = baseCube p k 0 u a
        rw [y0 y]
        cases ε
        · rfl
        · exact (L.K (baseCube p k 0 u) hu.isBased_baseCube 0 (fibCube k 0 u)
            hu.isFib_fibCube).proj a 0)
    let S : Cube E (k + 1) := h.comp
      ⟨(appendHomeomorph k 1).symm, (appendHomeomorph k 1).symm.continuous⟩
    have Sa : ∀ a y, S (Fin.append a y) = h (a, y) := fun a y =>
      congrArg h ((appendHomeomorph k 1).symm_apply_apply (a, y))
    refine ⟨⟨S, fun a s y => ?_, fun s y => ?_, fun a y => ?_, fun a y => ?_⟩⟩
    · rw [Sa, h1]
      rfl
    · rw [Sa, h2, y0 y]
      rfl
    · rw [Sa, show Fin.cons 0 y = faceInclusion 0 false y from
        (faceInclusion_zero_cons false y).symm, h3]
      rfl
    · rw [Sa, show Fin.cons 1 y = faceInclusion 0 true y from
        (faceInclusion_zero_cons true y).symm, h3]
      rfl
  let low : ∀ (u : Cube E (k + 0)) (hu : Good p x k u), SLift L (q := 0) u hu := fun u hu =>
    Classical.choice (base u hu)
  obtain ⟨high, h1, h2⟩ := exists_sLift_step L hp (q := 0) low
    (fun u hu j => j.elim0)
    (fun u hu u' hu' e j ε => by
      subst e
      obtain rfl : j = Fin.last 0 := Fin.ext (by omega)
      have l : (Fin.natAdd k (Fin.last 0).succ : Fin (k + 0 + 1 + 1)) = Fin.last (k + 0 + 1) :=
        Fin.ext rfl
      rw [l]
      refine (face_last_degen (n := k + 0 + 1) ε _).trans ?_
      have l' : (Fin.natAdd k (Fin.last 0) : Fin (k + 0 + 1)) = Fin.last (k + 0) := Fin.ext rfl
      have e : u' = Novikov.Serre.face (n := k + 0) (Fin.natAdd k (Fin.last 0)) ε (degen u') := by
        rw [l']
        exact (face_last_degen ε u').symm
      have congr : ∀ (a b : Cube E (k + 0)) (_ : a = b) (ha : Good p x k a) (hb : Good p x k b),
          (low a ha).cube = (low b hb).cube := by
        intro a b h ha hb
        subst h
        rfl
      exact congr _ _ e _ _)
  exact ⟨⟨low, high, h1, h2⟩⟩

structure Homotopies (L : Lifting p x k) where
  S : ∀ (q : ℕ) (u : Cube E (k + q)) (hu : Good p x k u), SLift L u hu
  compat : ∀ (q : ℕ) (u : Cube E (k + q + 1)) (hu : Good p x k u) (j : Fin (q + 1)) (ε : Bool),
    face (n := k + q + 1) (Fin.natAdd k j.succ) ε (S (q + 1) u hu).cube =
      (S q _ (hu.face_high j ε)).cube
  degenerate : ∀ (q : ℕ) (u : Cube E (k + q)) (hu : Good p x k u),
    (S (q + 1) (degen (n := k + q) u) hu.degen).cube = degen (n := k + q + 1) (S q u hu).cube

theorem exists_homotopies (hp : IsSerreFibration p) (L : Lifting p x k) :
    Nonempty (Homotopies L) := by
  obtain ⟨S0⟩ := exists_sStage_zero (L := L) hp
  let seq : (q : ℕ) → SStage L q := fun q =>
    Nat.rec S0 (fun q S => (S.exists_succ hp).choose) q
  have low_succ : ∀ q, (seq (q + 1)).low = (seq q).high := fun q =>
    ((seq q).exists_succ hp).choose_spec
  refine ⟨⟨fun q => (seq q).low, fun q u hu j ε => ?_, fun q u hu => ?_⟩⟩
  · rw [low_succ]
    exact (seq q).compat u hu j ε
  · rw [low_succ]
    exact (seq q).degenerate u hu

end Novikov.Serre
