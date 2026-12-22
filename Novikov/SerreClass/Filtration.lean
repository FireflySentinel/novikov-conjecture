module

public import Novikov.SerreClass.BoxLift

@[expose] public section

noncomputable section

namespace Novikov.Serre

variable {R : Type} [CommRing R]

universe u v

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]

theorem continuous_append (k q : ℕ) :
    Continuous fun z : (Fin k → unitInterval) × (Fin q → unitInterval) => Fin.append z.1 z.2 :=
  (appendHomeomorph k q).continuous

theorem exists_append {k q : ℕ} (z : Fin (k + q) → unitInterval) :
    ∃ (a : Fin k → unitInterval) (y : Fin q → unitInterval), z = Fin.append a y :=
  ⟨((appendHomeomorph k q).symm z).1, ((appendHomeomorph k q).symm z).2,
    ((appendHomeomorph k q).apply_symm_apply z).symm⟩

theorem cube_append_ext {X : Type*} [TopologicalSpace X] {k q : ℕ} {u w : Cube X (k + q)}
    (h : ∀ a y, u (Fin.append a y) = w (Fin.append a y)) : u = w := by
  refine ContinuousMap.ext fun z => ?_
  obtain ⟨a, y, rfl⟩ := exists_append z
  exact h a y

theorem append_apply_of_lt {k q : ℕ} (a : Fin k → unitInterval) (y : Fin q → unitInterval)
    (j : Fin (k + q)) (h : (j : ℕ) < k) : Fin.append a y j = a ⟨j, h⟩ := by
  have e : j = Fin.castAdd q ⟨j, h⟩ := Fin.ext rfl
  conv_lhs => rw [e]
  exact Fin.append_left _ _ _

theorem faceInclusion_natAdd {k q : ℕ} (j : Fin (q + 1)) (ε : Bool) (a : Fin k → unitInterval)
    (y : Fin q → unitInterval) :
    faceInclusion (n := k + q) (Fin.natAdd k j) ε (Fin.append a y) =
      Fin.append a (faceInclusion j ε y) := by
  rw [faceInclusion_apply]
  refine Fin.insertNth_eq_iff.mpr ⟨?_, ?_⟩
  · rw [Fin.append_right, faceInclusion_apply, Fin.insertNth_apply_same]
  · funext t
    change Fin.append a y t =
      Fin.append a (faceInclusion j ε y) ((Fin.natAdd k j : Fin (k + q + 1)).succAbove t)
    induction t using Fin.addCases with
    | left t =>
      have e : (Fin.natAdd k j : Fin (k + q + 1)).succAbove (Fin.castAdd q t) =
          Fin.castAdd (q + 1) t := by
        rw [Fin.succAbove_of_castSucc_lt]
        · rfl
        · change (t : ℕ) < k + j
          omega
      rw [e, Fin.append_left, Fin.append_left]
    | right t =>
      have e : (Fin.natAdd k j : Fin (k + q + 1)).succAbove (Fin.natAdd k t) =
          Fin.natAdd k (j.succAbove t) := by
        by_cases h : t.castSucc < j
        · rw [Fin.succAbove_of_castSucc_lt j t h, Fin.succAbove_of_castSucc_lt]
          · rfl
          · change k + (t : ℕ) < k + j
            have : (t : ℕ) < j := h
            omega
        · rw [Fin.succAbove_of_le_castSucc j t (not_lt.mp h), Fin.succAbove_of_le_castSucc]
          · rfl
          · change k + (j : ℕ) ≤ k + t
            have : (j : ℕ) ≤ t := not_lt.mp h
            omega
      rw [e, Fin.append_right, Fin.append_right, faceInclusion_apply,
        Fin.insertNth_apply_succAbove]

theorem init_append {k q : ℕ} (a : Fin k → unitInterval) (y : Fin (q + 1) → unitInterval) :
    Fin.init (α := fun _ : Fin (k + q + 1) => unitInterval)
        (Fin.append (m := k) (n := q + 1) a y) = Fin.append a (Fin.init y) := by
  funext t
  change Fin.append a y (Fin.castSucc (n := k + q) t) = Fin.append a (Fin.init y) t
  induction t using Fin.addCases with
  | left t =>
    have e : (Fin.castAdd q t).castSucc = Fin.castAdd (q + 1) t := Fin.ext rfl
    rw [e, Fin.append_left, Fin.append_left]
  | right t =>
    have e : (Fin.natAdd k t).castSucc = Fin.natAdd k t.castSucc := Fin.ext rfl
    rw [e, Fin.append_right, Fin.append_right]
    rfl

theorem degen_append {X : Type*} [TopologicalSpace X] {k q : ℕ} (u : Cube X (k + q))
    (a : Fin k → unitInterval) (y : Fin (q + 1) → unitInterval) :
    degen (n := k + q) u (Fin.append (m := k) (n := q + 1) a y) =
      u (Fin.append (m := k) (n := q) a (Fin.init y)) :=
  congrArg u (init_append a y)

theorem face_natAdd_append {X : Type*} [TopologicalSpace X] {k q : ℕ} (j : Fin (q + 1)) (ε : Bool)
    (u : Cube X (k + q + 1)) (a : Fin k → unitInterval) (y : Fin q → unitInterval) :
    face (n := k + q) (Fin.natAdd k j) ε u (Fin.append a y) =
      u (Fin.append (m := k) (n := q + 1) a (faceInclusion j ε y)) :=
  congrArg u (faceInclusion_natAdd j ε a y)

variable (p : C(E, B)) (x : E)

def IsFib {n : ℕ} (w : Cube E n) : Prop := IsBased x w ∧ ∀ y, p (w y) = p x

variable {p x}

theorem IsFib.face {n : ℕ} {w : Cube E (n + 1)} (h : IsFib p x w) (i : Fin (n + 1)) (ε : Bool) :
    IsFib p x (face i ε w) :=
  ⟨h.1.face i ε, fun y => h.2 (faceInclusion i ε y)⟩

theorem IsFib.degen {n : ℕ} {w : Cube E n} (h : IsFib p x w) : IsFib p x (degen w) :=
  ⟨h.1.degen, fun y => h.2 (Fin.init y)⟩

theorem IsFib.of_degen {n : ℕ} {w : Cube E n} (h : IsFib p x (Novikov.Serre.degen w)) :
    IsFib p x w := by
  have := h.face (Fin.last n) false
  rwa [face_last_degen] at this

variable (p x)

structure KLift {k : ℕ} (v : Cube B k) {q : ℕ} (w : Cube E q) where
  cube : Cube E (k + q)
  proj : ∀ a y, p (cube (Fin.append a y)) = v a
  fib : ∀ y, cube (Fin.append 0 y) = w y
  based : IsBased x cube

structure KStage {k : ℕ} (v : Cube B k) (q : ℕ) where
  low : ∀ w : Cube E q, IsFib p x w → KLift p x v w
  high : ∀ w : Cube E (q + 1), IsFib p x w → KLift p x v w
  compat : ∀ (w : Cube E (q + 1)) (hw : IsFib p x w) (j : Fin (q + 1)) (ε : Bool),
    face (n := k + q) (Fin.natAdd k j) ε (high w hw).cube =
      (low (face j ε w) (hw.face j ε)).cube
  degenerate : ∀ (w : Cube E q) (hw : IsFib p x w),
    (high (degen w) hw.degen).cube = degen (low w hw).cube

variable {p x}

theorem KStage.low_congr {k q : ℕ} {v : Cube B k} (S : KStage p x v q) {w w' : Cube E q}
    (e : w = w') (hw : IsFib p x w) (hw' : IsFib p x w') :
    (S.low w hw).cube = (S.low w' hw').cube := by
  subst e
  rfl

theorem KStage.high_congr {k q : ℕ} {v : Cube B k} (S : KStage p x v q) {w w' : Cube E (q + 1)}
    (e : w = w') (hw : IsFib p x w) (hw' : IsFib p x w') :
    (S.high w hw).cube = (S.high w' hw').cube := by
  subst e
  rfl

theorem exists_kLift_zero (hp : IsSerreFibration p)
    (hF : ∀ e, p e = p x → ∃ γ : Path e x, ∀ t, p (γ t) = p x) {k : ℕ} (v : Cube B k)
    (hv : IsBased (p x) v) :
    ∃ K : Cube E k, (∀ a, p (K a) = v a) ∧ IsBased x K := by
  classical
  have v0 : v 0 = p x := hv fun _ => false
  obtain ⟨w', hw1, hw2⟩ := hp.lift_box k 0 (v.comp ContinuousMap.fst) (fun _ => x)
    continuousOn_const (fun z hz => by
      rcases hz with h | ⟨j, _⟩
      · change p x = v z.1
        rw [h, v0]
      · exact j.elim0)
  let w0 : Cube E k := w'.comp ⟨fun a => (a, 0), continuous_id.prodMk continuous_const⟩
  have pw : ∀ a, p (w0 a) = v a := fun a => hw1 (a, 0)
  have hγ : ∀ σ : Fin k → Bool, ∃ γ : Path (w0 (vertexPoint σ)) x, ∀ t, p (γ t) = p x :=
    fun σ => hF _ (by rw [pw, hv σ])
  choose γ γp using hγ
  let g : (Fin k → unitInterval) × (Fin 1 → unitInterval) → E := fun z =>
    if h : ∃ σ : Fin k → Bool, z.1 = vertexPoint σ then γ h.choose (z.2 0) else w0 z.1
  have vinj : ∀ σ τ : Fin k → Bool, vertexPoint σ = vertexPoint τ → σ = τ :=
    fun σ τ h => funext fun i => endPoint_injective (congrFun h i)
  have gv : ∀ z σ, z.1 = vertexPoint σ → g z = γ σ (z.2 0) := by
    intro z σ h
    have hex : ∃ σ : Fin k → Bool, z.1 = vertexPoint σ := ⟨σ, h⟩
    have e : hex.choose = σ := vinj _ _ (hex.choose_spec.symm.trans h)
    simp only [g, dite_eq_left hex]
    rw [e]
  have g0 : ∀ z, z.2 0 = 0 → g z = w0 z.1 := by
    intro z h
    by_cases hex : ∃ σ : Fin k → Bool, z.1 = vertexPoint σ
    · obtain ⟨σ, hσ⟩ := hex
      rw [gv z σ hσ, h, hσ]
      exact (γ σ).source
    · simp only [g, dite_eq_right hex]
  have gc : ContinuousOn g (vertexSet k) := by
    let S : Option (Fin k → Bool) → Set ((Fin k → unitInterval) × (Fin 1 → unitInterval))
      | none => {z | z.2 0 = 0}
      | some σ => {z | z.1 = vertexPoint σ}
    have Sc : ∀ s, IsClosed (S s) := by
      rintro (_ | σ)
      · exact isClosed_eq ((continuous_apply 0).comp continuous_snd) continuous_const
      · exact isClosed_eq continuous_fst continuous_const
    have gS : ∀ s, ContinuousOn g (S s) := by
      rintro (_ | σ)
      · exact (w0.continuous.comp continuous_fst).continuousOn.congr fun z hz => g0 z hz
      · have c : Continuous fun z : (Fin k → unitInterval) × (Fin 1 → unitInterval) =>
            γ σ (z.2 0) := (γ σ).continuous.comp ((continuous_apply 0).comp continuous_snd)
        exact c.continuousOn.congr fun z hz => gv z σ hz
    have sub : vertexSet k ⊆ ⋃ s, S s := by
      rintro z (h | h)
      · exact Set.mem_iUnion.mpr ⟨none, h⟩
      · have : ∀ i, ∃ b : Bool, z.1 i = endPoint b := fun i => by
          rcases h i with e | e
          · exact ⟨false, e⟩
          · exact ⟨true, e⟩
        choose σ hσ using this
        exact Set.mem_iUnion.mpr ⟨some σ, funext hσ⟩
    exact ((locallyFinite_of_finite S).continuousOn_iUnion Sc gS).mono sub
  have gp : ∀ z ∈ vertexSet k, p (g z) = (v.comp ContinuousMap.fst) z := by
    intro z _
    change p (g z) = v z.1
    by_cases hex : ∃ σ : Fin k → Bool, z.1 = vertexPoint σ
    · obtain ⟨σ, hσ⟩ := hex
      rw [gv z σ hσ, γp, hσ, hv σ]
    · simp only [g, dite_eq_right hex]
      exact pw _
  obtain ⟨h, h1, h2⟩ := hp.lift_vertex k (v.comp ContinuousMap.fst) g gc gp
  refine ⟨h.comp ⟨fun a => (a, fun _ => 1), continuous_id.prodMk continuous_const⟩,
    fun a => h1 _, fun σ => ?_⟩
  change h (vertexPoint σ, fun _ => 1) = x
  have mem : (vertexPoint σ, fun _ : Fin 1 => (1 : unitInterval)) ∈ vertexSet k := by
    refine Or.inr fun i => ?_
    change endPoint (σ i) = 0 ∨ endPoint (σ i) = 1
    cases σ i
    · exact Or.inl rfl
    · exact Or.inr rfl
  rw [h2 _ mem, gv _ σ rfl]
  exact (γ σ).target

theorem exists_kStage_step (hp : IsSerreFibration p) {k q : ℕ} {v : Cube B k}
    (hv : IsBased (p x) v) (low : ∀ w : Cube E q, IsFib p x w → KLift p x v w)
    (cons : ∀ (w : Cube E (q + 1)) (hw : IsFib p x w) (j j' : Fin (q + 1)) (ε ε' : Bool)
      (a : Fin k → unitInterval) (y : Fin (q + 1) → unitInterval),
      y j = endPoint ε → y j' = endPoint ε' →
      (low (face j ε w) (hw.face j ε)).cube (Fin.append a (j.removeNth y)) =
        (low (face j' ε' w) (hw.face j' ε')).cube (Fin.append a (j'.removeNth y)))
    (deg : ∀ (w : Cube E (q + 1)) (hw : IsFib p x w) (w' : Cube E q) (hw' : IsFib p x w'),
      w = degen w' → ∀ (j : Fin (q + 1)) (ε : Bool),
        face (n := k + q) (Fin.natAdd k j) ε (degen (n := k + q) (low w' hw').cube) =
          (low (face j ε w) (hw.face j ε)).cube) :
    ∃ high : ∀ w : Cube E (q + 1), IsFib p x w → KLift p x v w,
      (∀ (w : Cube E (q + 1)) (hw : IsFib p x w) (j : Fin (q + 1)) (ε : Bool),
        face (n := k + q) (Fin.natAdd k j) ε (high w hw).cube =
          (low (face j ε w) (hw.face j ε)).cube) ∧
      (∀ (w : Cube E q) (hw : IsFib p x w),
        (high (degen w) hw.degen).cube = degen (low w hw).cube) := by
  classical
  have key : ∀ (w : Cube E (q + 1)) (hw : IsFib p x w), ∃ K : KLift p x v w,
      (∀ (j : Fin (q + 1)) (ε : Bool), face (n := k + q) (Fin.natAdd k j) ε K.cube =
        (low (face j ε w) (hw.face j ε)).cube) ∧
      (∀ (w' : Cube E q) (hw' : IsFib p x w'), w = degen w' →
        K.cube = degen (n := k + q) (low w' hw').cube) := by
    intro w hw
    by_cases hd : ∃ w' : Cube E q, w = degen w'
    · obtain ⟨w', e⟩ := hd
      have hw' : IsFib p x w' := IsFib.of_degen (e ▸ hw)
      let L := low w' hw'
      refine ⟨⟨degen (n := k + q) L.cube, fun a y => ?_, fun y => ?_, L.based.degen⟩,
        fun j ε => deg w hw w' hw' e j ε, fun w'' hw'' e'' => ?_⟩
      · rw [degen_append]
        exact L.proj _ _
      · rw [degen_append]
        exact (L.fib _).trans (congrArg (fun c : Cube E (q + 1) => c y) e).symm
      · have : w' = w'' := by
          have := congrArg (Novikov.Serre.face (Fin.last q) false) (e.symm.trans e'')
          rwa [face_last_degen, face_last_degen] at this
        subst this
        rfl
    · obtain ⟨h, h1, h2, h3⟩ := hp.lift_faces (p := k) (q := q)
        (v.comp ContinuousMap.fst) w
        (fun j ε => (low (face j ε w) (hw.face j ε)).cube.comp
          ⟨fun z => Fin.append z.1 z.2, continuous_append k q⟩)
        (fun j ε y => (low _ (hw.face j ε)).fib y)
        (fun j j' ε ε' a y h h' => cons w hw j j' ε ε' a y h h')
        (fun y => by
          change p (w y) = v 0
          rw [hw.2]
          exact (hv fun _ => false).symm)
        (fun j ε a y => (low _ (hw.face j ε)).proj a y)
      let K : Cube E (k + (q + 1)) := h.comp
        ⟨(appendHomeomorph k (q + 1)).symm, (appendHomeomorph k (q + 1)).symm.continuous⟩
      have Ka : ∀ a y, K (Fin.append a y) = h (a, y) := fun a y =>
        congrArg h ((appendHomeomorph k (q + 1)).symm_apply_apply (a, y))
      have Kf : ∀ (j : Fin (q + 1)) (ε : Bool), face (n := k + q) (Fin.natAdd k j) ε K =
          (low (face j ε w) (hw.face j ε)).cube := by
        intro j ε
        refine cube_append_ext fun a y => ?_
        rw [face_natAdd_append]
        exact (Ka _ _).trans (h3 j ε a y)
      refine ⟨⟨K, fun a y => by rw [Ka]; exact h1 _, fun y => by rw [Ka]; exact h2 y,
        fun σ => ?_⟩, Kf, fun w' _ e => absurd ⟨w', e⟩ hd⟩
      have e : vertexPoint σ = faceInclusion (n := k + q) (Fin.natAdd k (0 : Fin (q + 1)))
          (σ (Fin.natAdd k (0 : Fin (q + 1))))
          (vertexPoint ((Fin.natAdd k (0 : Fin (q + 1)) : Fin (k + q + 1)).removeNth σ)) := by
        rw [faceInclusion_vertexPoint]
        exact congrArg vertexPoint (Fin.insertNth_self_removeNth _ σ).symm
      rw [e]
      change face (n := k + q) (Fin.natAdd k (0 : Fin (q + 1))) _ K _ = x
      rw [Kf]
      exact (low _ (hw.face _ _)).based _
  choose high h1 h2 using key
  exact ⟨high, h1, fun w hw => h2 _ _ w hw rfl⟩

theorem KStage.exists_succ (hp : IsSerreFibration p) {k q : ℕ} {v : Cube B k}
    (hv : IsBased (p x) v) (S : KStage p x v q) :
    ∃ T : KStage p x v (q + 1), T.low = S.high := by
  obtain ⟨high, h1, h2⟩ := exists_kStage_step hp hv S.high
    (fun w hw j j' ε ε' a y h h' => by
      refine face_consistent
        (fun j ε y => (S.high (face j ε w) (hw.face j ε)).cube (Fin.append a y))
        (fun j i hji ε ε' y => ?_) j j' ε ε' y h h'
      rw [← face_natAdd_append, ← face_natAdd_append, S.compat, S.compat]
      exact congrArg (fun c : Cube E (k + q) => c (Fin.append a y))
        (S.low_congr (face_face hji ε ε' w).symm _ _))
    (fun w hw w' hw' e j ε => by
      subst e
      induction j using Fin.lastCases with
      | last =>
        have l : (Fin.natAdd k (Fin.last (q + 1)) : Fin (k + q + 1 + 1)) =
          Fin.last (k + q + 1) := Fin.ext rfl
        rw [l]
        exact (face_last_degen (n := k + q + 1) ε _).trans
          (S.high_congr (face_last_degen ε w').symm _ _)
      | cast j =>
        have l : (Fin.natAdd k j.castSucc : Fin (k + q + 1 + 1)) =
          (Fin.natAdd k j : Fin (k + q + 1)).castSucc := Fin.ext rfl
        have s := S.compat w' hw' j ε
        rw [l]
        refine (face_castSucc_degen (n := k + q) _ ε (S.high w' hw').cube).trans ?_
        rw [s]
        refine (S.degenerate _ (hw'.face j ε)).symm.trans ?_
        exact S.high_congr (face_castSucc_degen j ε w').symm _ _)
  exact ⟨⟨S.high, high, h1, h2⟩, rfl⟩

theorem exists_kLifts (hp : IsSerreFibration p)
    (hF : ∀ e, p e = p x → ∃ γ : Path e x, ∀ t, p (γ t) = p x) {k : ℕ} (v : Cube B k)
    (hv : IsBased (p x) v) :
    ∃ K : ∀ (q : ℕ) (w : Cube E q), IsFib p x w → KLift p x v w,
      (∀ (q : ℕ) (w : Cube E (q + 1)) (hw : IsFib p x w) (j : Fin (q + 1)) (ε : Bool),
        face (n := k + q) (Fin.natAdd k j) ε (K (q + 1) w hw).cube =
          (K q (face j ε w) (hw.face j ε)).cube) ∧
      (∀ (q : ℕ) (w : Cube E q) (hw : IsFib p x w),
        (K (q + 1) (degen w) hw.degen).cube = degen (n := k + q) (K q w hw).cube) := by
  obtain ⟨K0, K0p, K0b⟩ := exists_kLift_zero hp hF v hv
  let low : ∀ w : Cube E 0, IsFib p x w → KLift p x v w := fun w hw =>
    { cube := K0
      proj := fun a y => by
        have : Fin.append a y = a := by
          funext i
          exact append_apply_of_lt a y i i.isLt
        rw [this]
        exact K0p a
      fib := fun y => by
        have : Fin.append (0 : Fin k → unitInterval) y = vertexPoint fun _ => false := by
          funext i
          exact append_apply_of_lt 0 y i i.isLt
        rw [this]
        refine (K0b _).trans ?_
        have ey : y = vertexPoint fun i => i.elim0 := funext fun i => i.elim0
        rw [ey]
        exact (hw.1 _).symm
      based := K0b }
  have base : ∃ S : KStage p x v 0, True := by
    obtain ⟨high, h1, h2⟩ := exists_kStage_step hp hv low
      (fun w hw j j' ε ε' a y h h' => by
        obtain rfl : j = j' := Fin.ext (by omega)
        obtain rfl : ε = ε' := endPoint_injective (h.symm.trans h')
        rfl)
      (fun w hw w' hw' e j ε => by
        obtain rfl : j = Fin.last 0 := Fin.ext (by omega)
        have l : (Fin.natAdd k (Fin.last 0) : Fin (k + 0 + 1)) = Fin.last (k + 0) := Fin.ext rfl
        rw [l, face_last_degen])
    exact ⟨⟨low, high, h1, h2⟩, trivial⟩
  obtain ⟨S0, -⟩ := base
  let seq : (q : ℕ) → KStage p x v q := fun q =>
    Nat.rec S0 (fun q S => (S.exists_succ hp hv).choose) q
  have low_succ : ∀ q, (seq (q + 1)).low = (seq q).high := fun q =>
    ((seq q).exists_succ hp hv).choose_spec
  refine ⟨fun q => (seq q).low, fun q w hw j ε => ?_, fun q w hw => ?_⟩
  · change face (n := k + q) (Fin.natAdd k j) ε ((seq (q + 1)).low w hw).cube =
      ((seq q).low _ (hw.face j ε)).cube
    rw [low_succ]
    exact (seq q).compat w hw j ε
  · change ((seq (q + 1)).low (degen w) hw.degen).cube =
      degen (n := k + q) ((seq q).low w hw).cube
    rw [low_succ]
    exact (seq q).degenerate w hw

end Novikov.Serre
