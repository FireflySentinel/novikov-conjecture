module

public import Novikov.HomotopySphere.Framed.GrassmannHomotopy
public import Novikov.WallSurgery.Immersion.Basepoint

@[expose] public section

noncomputable section

open Set Function Topology Novikov.WallSurgery
open scoped unitInterval Topology.Homotopy

namespace Novikov.HomotopySphere

variable {X : Type*} [TopologicalSpace X] {n m : ℕ}

theorem cubeCollapse_cubeEmbedding (y : Fin n → ℝ) :
    cubeCollapse n (cubeEmbedding n y) = (y : OnePoint (Fin n → ℝ)) := by
  change extend (cubeEmbedding n) (fun x => (x : OnePoint (Fin n → ℝ))) (fun _ => OnePoint.infty)
    (cubeEmbedding n y) = y
  exact (isOpenEmbedding_cubeEmbedding n).injective.extend_apply _ _ y

theorem mem_range_cubeEmbedding_or_mem_boundary (c : Fin n → I) :
    c ∈ range (cubeEmbedding n) ∨ c ∈ Cube.boundary (Fin n) := by
  by_cases h : c ∈ Cube.boundary (Fin n)
  · exact Or.inr h
  refine Or.inl ?_
  have h' : ∀ i, c i ∈ range unitInterval.sigmoid := by
    intro i
    rw [unitInterval.range_sigmoid]
    refine ⟨lt_of_le_of_ne unitInterval.nonneg' fun e => h ⟨i, Or.inl e.symm⟩,
      lt_of_le_of_ne unitInterval.le_one' fun e => h ⟨i, Or.inr e⟩⟩
  choose y hy using h'
  exact ⟨y, funext hy⟩

theorem surjective_cubeCollapse [NeZero n] : Surjective (cubeCollapse n) := by
  intro z
  induction z using OnePoint.rec with
  | infty => exact ⟨fun _ => 0, cubeCollapse_boundary ⟨⟨0, NeZero.pos n⟩, Or.inl rfl⟩⟩
  | coe y => exact ⟨cubeEmbedding n y, cubeCollapse_cubeEmbedding y⟩

theorem eq_or_mem_boundary_of_cubeCollapse_eq {c c' : Fin n → I}
    (h : cubeCollapse n c = cubeCollapse n c') :
    c = c' ∨ c ∈ Cube.boundary (Fin n) ∧ c' ∈ Cube.boundary (Fin n) := by
  have hinf : ∀ d : Fin n → I, cubeCollapse n d = OnePoint.infty → d ∈ Cube.boundary (Fin n) := by
    intro d hd
    rcases mem_range_cubeEmbedding_or_mem_boundary d with ⟨y, rfl⟩ | h
    · rw [cubeCollapse_cubeEmbedding] at hd
      exact absurd hd (OnePoint.coe_ne_infty y)
    · exact h
  rcases mem_range_cubeEmbedding_or_mem_boundary c with ⟨y, rfl⟩ | hc
  · rcases mem_range_cubeEmbedding_or_mem_boundary c' with ⟨y', rfl⟩ | hc'
    · rw [cubeCollapse_cubeEmbedding, cubeCollapse_cubeEmbedding] at h
      exact Or.inl (congrArg _ (OnePoint.coe_injective h))
    · rw [cubeCollapse_cubeEmbedding, cubeCollapse_boundary hc'] at h
      exact absurd h (OnePoint.coe_ne_infty y)
  · exact Or.inr ⟨hc, hinf c' (h.symm.trans (cubeCollapse_boundary hc))⟩

theorem exists_sphereMap_of_cube [NeZero n] {T : Type*} [TopologicalSpace T]
    (H : C(T × (Fin n → I), X)) (ρ : T → X) (hρ : ∀ t, ∀ c ∈ Cube.boundary (Fin n), H (t, c) = ρ t) :
    ∃ F : C(T × OnePoint (Fin n → ℝ), X), ∀ t c, F (t, cubeCollapse n c) = H (t, c) := by
  set q : C(T × (Fin n → I), T × OnePoint (Fin n → ℝ)) :=
    (ContinuousMap.id T).prodMap (cubeCollapse n) with hq
  have hqs : Surjective q := surjective_id.prodMap surjective_cubeCollapse
  have hqc : IsProperMap (Prod.map (id : T → T) (cubeCollapse n)) :=
    isProperMap_id.prodMap (cubeCollapse n).continuous.isProperMap
  have hqm : IsQuotientMap q := hqc.isClosedMap.isQuotientMap q.continuous hqs
  have hfib : Function.FactorsThrough H q := by
    rintro ⟨t, c⟩ ⟨t', c'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    change t = t' at h1
    subst h1
    rcases eq_or_mem_boundary_of_cubeCollapse_eq h2 with rfl | ⟨hc, hc'⟩
    · rfl
    · rw [hρ t c hc, hρ t c' hc']
  refine ⟨hqm.lift H hfib, fun t c => ?_⟩
  exact DFunLike.congr_fun (hqm.lift_comp H hfib) (t, c)

def sphereLoop (f : C(OnePoint (Fin n → ℝ), X)) : GenLoop (Fin n) X (f OnePoint.infty) :=
  ⟨f.comp (cubeCollapse n), fun _ hy => congrArg f (cubeCollapse_boundary hy)⟩

def basedLoop (f : C(OnePoint (Fin n → ℝ), X)) {x : X} (h : f OnePoint.infty = x) :
    GenLoop (Fin n) X x :=
  ⟨f.comp (cubeCollapse n), fun _ hy => (congrArg f (cubeCollapse_boundary hy)).trans h⟩

theorem exists_basedMap_loop [NeZero n] {x : X} (β : GenLoop (Fin n) X x) :
    ∃ (g : C(OnePoint (Fin n → ℝ), X)) (h : g OnePoint.infty = x), basedLoop g h = β := by
  obtain ⟨F, hF⟩ := exists_sphereMap_of_cube (T := Unit)
    ⟨fun p => β.1 p.2, β.1.continuous.comp continuous_snd⟩ (fun _ => x) fun _ c hc => β.2 c hc
  set g : C(OnePoint (Fin n → ℝ), X) := F.comp ⟨fun y => ((), y), by fun_prop⟩ with hg
  have h : g OnePoint.infty = x := by
    have e : cubeCollapse n (fun _ => 0) = OnePoint.infty :=
      cubeCollapse_boundary ⟨⟨0, NeZero.pos n⟩, Or.inl rfl⟩
    change F ((), OnePoint.infty) = x
    rw [← e, hF]
    exact β.2 _ ⟨⟨0, NeZero.pos n⟩, Or.inl rfl⟩
  exact ⟨g, h, GenLoop.ext _ _ fun c => hF () c⟩

theorem genLoop_homotopic_of_nullPath {x : X} {γ : Path x x} {α β : GenLoop (Fin (m + 1)) X x}
    (h : Transports γ α β) (e : γ.Homotopic (Path.refl x)) : GenLoop.Homotopic α β := by
  classical
  obtain ⟨H, h0, h1, hb⟩ := h
  obtain ⟨K⟩ := e
  obtain ⟨ρ, r1, r2⟩ := Novikov.Serre.exists_boxRetraction 1 (m + 2)
  have htail : Continuous fun z : (Fin 1 → I) × (Fin (m + 2) → I) => Fin.tail z.2 :=
    continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd
  have hs : Continuous fun z : (Fin 1 → I) × (Fin (m + 2) → I) => z.2 0 :=
    (continuous_apply 0).comp continuous_snd
  have hu : Continuous fun z : (Fin 1 → I) × (Fin (m + 2) → I) => z.1 0 :=
    (continuous_apply 0).comp continuous_fst
  set g : (Fin 1 → I) × (Fin (m + 2) → I) → X := fun z =>
    if z.1 = 0 then H (z.2 0, Fin.tail z.2)
    else if z.2 0 = 0 then α.1 (Fin.tail z.2)
    else if z.2 0 = 1 then β.1 (Fin.tail z.2) else K (z.1 0, z.2 0) with hg
  set A : Set ((Fin 1 → I) × (Fin (m + 2) → I)) := {z | z.1 = 0} with hA
  set B : Set ((Fin 1 → I) × (Fin (m + 2) → I)) := {z | z.2 0 = 0} with hB
  set C' : Set ((Fin 1 → I) × (Fin (m + 2) → I)) := {z | z.2 0 = 1} with hC
  set D : Set ((Fin 1 → I) × (Fin (m + 2) → I)) :=
    {z | Fin.tail z.2 ∈ Cube.boundary (Fin (m + 1))} with hD
  have hAc : IsClosed A := isClosed_eq continuous_fst continuous_const
  have hBc : IsClosed B := isClosed_eq hs continuous_const
  have hCc : IsClosed C' := isClosed_eq hs continuous_const
  have hDc : IsClosed D := by
    have e : D = ⋃ j : Fin (m + 1), ({z | Fin.tail z.2 j = 0} ∪ {z | Fin.tail z.2 j = 1}) := by
      ext z
      simp [hD, Cube.boundary, mem_iUnion]
    rw [e]
    exact isClosed_iUnion_of_finite fun j =>
      (isClosed_eq ((continuous_apply j).comp htail) continuous_const).union
        (isClosed_eq ((continuous_apply j).comp htail) continuous_const)
  have hK0 : ∀ u, K (0, u) = γ u := fun u => K.apply_zero u
  have hKs : ∀ s, K (s, 0) = x := fun s => (K.eq_fst s (Or.inl rfl)).trans γ.source
  have hKt : ∀ s, K (s, 1) = x := fun s => (K.eq_fst s (Or.inr rfl)).trans γ.target
  have gA : EqOn g (fun z => H (z.2 0, Fin.tail z.2)) A := fun z hz => ite_eq_left hz
  have gB : EqOn g (fun z => α.1 (Fin.tail z.2)) B := by
    intro z hz
    have hz' : z.2 0 = 0 := hz
    by_cases h : z.1 = 0
    · simp only [hg, ite_eq_left h, hz']
      exact h0 _
    · simp only [hg, ite_eq_right h, ite_eq_left hz']
  have gC : EqOn g (fun z => β.1 (Fin.tail z.2)) C' := by
    intro z hz
    have hz' : z.2 0 = 1 := hz
    have hne : z.2 0 ≠ 0 := by
      rw [hz']
      exact one_ne_zero
    by_cases h : z.1 = 0
    · simp only [hg, ite_eq_left h, hz']
      exact h1 _
    · simp only [hg, ite_eq_right h, ite_eq_right hne, ite_eq_left hz']
  have gD : EqOn g (fun z => K (z.1 0, z.2 0)) D := by
    intro z hz
    have hz' : Fin.tail z.2 ∈ Cube.boundary (Fin (m + 1)) := hz
    by_cases h : z.1 = 0
    · simp only [hg, ite_eq_left h]
      rw [hb _ _ hz', h, Pi.zero_apply, hK0]
    · simp only [hg, ite_eq_right h]
      split_ifs with a b
      · rw [α.2 _ hz', a, hKs]
      · rw [β.2 _ hz', b, hKt]
      · rfl
  have cA : ContinuousOn g A := (H.continuous.comp (hs.prodMk htail)).continuousOn.congr gA
  have cB : ContinuousOn g B := (α.1.continuous.comp htail).continuousOn.congr gB
  have cC : ContinuousOn g C' := (β.1.continuous.comp htail).continuousOn.congr gC
  have cD : ContinuousOn g D := (K.continuous.comp (hu.prodMk hs)).continuousOn.congr gD
  have hbox : Novikov.Serre.boxSet 1 (m + 2) ⊆ A ∪ (B ∪ C' ∪ D) := by
    rintro z (hz | ⟨j, hj⟩)
    · exact Or.inl hz
    refine Or.inr ?_
    induction j using Fin.cases with
    | zero =>
      rcases hj with hj | hj
      · exact Or.inl (Or.inl hj)
      · exact Or.inl (Or.inr hj)
    | succ i => exact Or.inr ⟨i, hj⟩
  have hgc : ContinuousOn g (Novikov.Serre.boxSet 1 (m + 2)) :=
    (cA.union_of_isClosed (((cB.union_of_isClosed cC hBc hCc).union_of_isClosed cD
      (hBc.union hCc) hDc)) hAc ((hBc.union hCc).union hDc)).mono hbox
  set G : C((Fin 1 → I) × (Fin (m + 2) → I), X) :=
    ⟨fun z => g (ρ z), hgc.comp_continuous ρ.continuous r1⟩ with hG
  have hGg : ∀ z ∈ Novikov.Serre.boxSet 1 (m + 2), G z = g z := fun z hz => by
    change g (ρ z) = g z
    rw [r2 z hz]
  have hcons : Continuous fun w : I × (Fin (m + 1) → I) =>
      (Fin.cons w.1 w.2 : Fin (m + 2) → I) := by
    refine continuous_pi fun i => ?_
    induction i using Fin.cases with
    | zero => exact continuous_fst
    | succ i => exact (continuous_apply i).comp continuous_snd
  have hmem : ∀ (s : I) (c : Fin (m + 1) → I), (s = 0 ∨ s = 1 ∨ c ∈ Cube.boundary (Fin (m + 1))) →
      ((fun _ : Fin 1 => (1 : I)), (Fin.cons s c : Fin (m + 2) → I)) ∈
        Novikov.Serre.boxSet 1 (m + 2) := by
    rintro s c (h | h | ⟨j, hj⟩)
    · exact Or.inr ⟨0, Or.inl h⟩
    · exact Or.inr ⟨0, Or.inr h⟩
    · exact Or.inr ⟨j.succ, by simpa using hj⟩
  have h10 : (fun _ : Fin 1 => (1 : I)) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  refine ⟨{ toFun := fun w => G (fun _ => 1, Fin.cons w.1 w.2)
            continuous_toFun := G.continuous.comp (continuous_const.prodMk hcons)
            map_zero_left := fun c => ?_
            map_one_left := fun c => ?_
            prop' := fun s c hc => ?_ }⟩
  · change G (fun _ => 1, Fin.cons 0 c) = α.1 c
    rw [hGg _ (hmem 0 c (Or.inl rfl)), gB (show ((fun _ => 1, Fin.cons 0 c) :
      (Fin 1 → I) × (Fin (m + 2) → I)) ∈ B from Fin.cons_zero (α := fun _ => I) 0 c)]
    change α.1 (Fin.tail (Fin.cons (0 : I) c : Fin (m + 2) → I)) = α.1 c
    rw [Fin.tail_cons]
  · change G (fun _ => 1, Fin.cons 1 c) = β.1 c
    rw [hGg _ (hmem 1 c (Or.inr (Or.inl rfl))), gC (show ((fun _ => 1, Fin.cons 1 c) :
      (Fin 1 → I) × (Fin (m + 2) → I)) ∈ C' from Fin.cons_zero (α := fun _ => I) 1 c)]
    change β.1 (Fin.tail (Fin.cons (1 : I) c : Fin (m + 2) → I)) = β.1 c
    rw [Fin.tail_cons]
  · change G (fun _ => 1, Fin.cons s c) = α.1 c
    have hcD : ((fun _ : Fin 1 => (1 : I)), (Fin.cons s c : Fin (m + 2) → I)) ∈ D := by
      change Fin.tail (Fin.cons s c : Fin (m + 2) → I) ∈ Cube.boundary (Fin (m + 1))
      rwa [Fin.tail_cons]
    rw [hGg _ (hmem s c (Or.inr (Or.inr hc))), gD hcD, α.2 c hc]
    change K (1, (Fin.cons s c : Fin (m + 2) → I) 0) = x
    rw [K.apply_one]
    rfl

theorem basedClass_eq_of_homotopic [NeZero n] [SimplyConnectedSpace X] {x : X}
    {g g' : C(OnePoint (Fin n → ℝ), X)} (h : g OnePoint.infty = x) (h' : g' OnePoint.infty = x)
    (e : ContinuousMap.Homotopic g g') :
    (Quotient.mk _ (basedLoop g h) : HomotopyGroup (Fin n) X x) =
      Quotient.mk _ (basedLoop g' h') := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := NeZero.pos n; omega⟩
  obtain ⟨F⟩ := e
  set γ : Path x x :=
    { toFun := fun t => F (t, OnePoint.infty)
      continuous_toFun := F.continuous.comp (continuous_id.prodMk continuous_const)
      source' := (F.apply_zero _).trans h
      target' := (F.apply_one _).trans h' } with hγ
  refine Quotient.sound (genLoop_homotopic_of_nullPath (γ := γ) ?_
    (SimplyConnectedSpace.paths_homotopic γ (Path.refl x)))
  refine ⟨⟨fun p => F (p.1, cubeCollapse (m + 1) p.2), F.continuous.comp
    (continuous_fst.prodMk ((cubeCollapse (m + 1)).continuous.comp continuous_snd))⟩,
    fun c => F.apply_zero _, fun c => F.apply_one _, fun t c hc => ?_⟩
  change F (t, cubeCollapse (m + 1) c) = γ t
  rw [cubeCollapse_boundary hc]
  rfl

theorem exists_basedMap_homotopic [NeZero n] [PathConnectedSpace X]
    (f : C(OnePoint (Fin n → ℝ), X)) (x : X) :
    ∃ g : C(OnePoint (Fin n → ℝ), X), g OnePoint.infty = x ∧ ContinuousMap.Homotopic f g := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := NeZero.pos n; omega⟩
  obtain ⟨p⟩ := PathConnectedSpace.joined (f OnePoint.infty) x
  obtain ⟨β, H, h0, h1, hb⟩ := exists_transports p (sphereLoop f)
  obtain ⟨F, hF⟩ := exists_sphereMap_of_cube H p hb
  obtain ⟨g, hg, hgβ⟩ := exists_basedMap_loop β
  refine ⟨g, hg, ⟨⟨F, fun y => ?_, fun y => ?_⟩⟩⟩
  · obtain ⟨c, rfl⟩ := surjective_cubeCollapse y
    exact (hF 0 c).trans (h0 c)
  · obtain ⟨c, rfl⟩ := surjective_cubeCollapse y
    refine (hF 1 c).trans ((h1 c).trans ?_)
    rw [← hgβ]
    rfl

def freeClass [NeZero n] [SimplyConnectedSpace X] (x : X) (f : C(OnePoint (Fin n → ℝ), X)) :
    HomotopyGroup (Fin n) X x :=
  Quotient.mk _ (basedLoop (exists_basedMap_homotopic f x).choose
    (exists_basedMap_homotopic f x).choose_spec.1)

theorem freeClass_eq [NeZero n] [SimplyConnectedSpace X] {x : X}
    {f g : C(OnePoint (Fin n → ℝ), X)} (hg : g OnePoint.infty = x)
    (e : ContinuousMap.Homotopic f g) : freeClass x f = Quotient.mk _ (basedLoop g hg) :=
  basedClass_eq_of_homotopic _ hg
    ((exists_basedMap_homotopic f x).choose_spec.2.symm.trans e)

theorem freeClass_eq_of_homotopic [NeZero n] [SimplyConnectedSpace X] {x : X}
    {f f' : C(OnePoint (Fin n → ℝ), X)} (e : ContinuousMap.Homotopic f f') :
    freeClass x f = freeClass x f' := by
  obtain ⟨g, hg, h⟩ := exists_basedMap_homotopic f' x
  rw [freeClass_eq hg (e.trans h), freeClass_eq hg h]

theorem homotopic_const_of_freeClass_eq_one [NeZero n] [SimplyConnectedSpace X] {x : X}
    {f : C(OnePoint (Fin n → ℝ), X)} (h : freeClass x f = 1) :
    ContinuousMap.Homotopic f (ContinuousMap.const _ x) := by
  obtain ⟨g, hg, e⟩ := exists_basedMap_homotopic f x
  rw [freeClass_eq hg e, HomotopyGroup.one_def] at h
  obtain ⟨K⟩ := Quotient.exact h
  obtain ⟨F, hF⟩ := exists_sphereMap_of_cube (T := I)
    ⟨fun p => K p, K.continuous⟩ (fun _ => x)
    fun t c hc => (K.eq_fst t hc).trans ((basedLoop g hg).2 c hc)
  refine e.trans ⟨⟨F, fun y => ?_, fun y => ?_⟩⟩
  · obtain ⟨c, rfl⟩ := surjective_cubeCollapse y
    exact (hF 0 c).trans (K.apply_zero c)
  · obtain ⟨c, rfl⟩ := surjective_cubeCollapse y
    exact (hF 1 c).trans (K.apply_one c)

theorem isOfFinOrder_freeClass [NeZero n] [SimplyConnectedSpace X] (x : X)
    (f : C(OnePoint (Fin n → ℝ), X)) (h : IsOfFinOrder (sphereClass f)) :
    IsOfFinOrder (freeClass x f) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := NeZero.pos n; omega⟩
  obtain ⟨p⟩ := PathConnectedSpace.joined (f OnePoint.infty) x
  have hex : ∀ α : GenLoop (Fin (m + 1)) X (f OnePoint.infty),
      ∃ β, Transports p α β := fun α => exists_transports p α
  choose T hT using hex
  set τ : π_ (m + 1) X (f OnePoint.infty) → π_ (m + 1) X x :=
    Quotient.map T fun a b hab => (hT a).homotopic (hT b) hab with hτ
  have hτmk : ∀ α β, Transports p α β → τ (Quotient.mk _ α) = Quotient.mk _ β := fun α β h =>
    Quotient.sound ((hT α).homotopic h (GenLoop.Homotopic.refl α))
  have hmul : ∀ a b, τ (a * b) = τ a * τ b := by
    intro a b
    induction a, b using Quotient.inductionOn₂ with
    | h α β =>
      have htr : Transports p (GenLoop.transAt 0 β α) (GenLoop.transAt 0 (T β) (T α)) := by
        obtain ⟨H, h0, h1, hb⟩ := hT α
        obtain ⟨H', h0', h1', hb'⟩ := hT β
        have hc : Continuous fun q : I × (Fin (m + 1) → I) =>
            if (q.2 0 : ℝ) ≤ 1 / 2 then
              H' (q.1, Function.update q.2 0 (Set.projIcc 0 1 zero_le_one (2 * q.2 0)))
            else H (q.1, Function.update q.2 0 (Set.projIcc 0 1 zero_le_one (2 * q.2 0 - 1))) := by
          have hz : Continuous fun q : I × (Fin (m + 1) → I) => (q.2 0 : ℝ) :=
            continuous_subtype_val.comp ((continuous_apply 0).comp continuous_snd)
          have hup : ∀ φ : ℝ → ℝ, Continuous φ → Continuous fun q : I × (Fin (m + 1) → I) =>
              (q.1, Function.update q.2 0 (Set.projIcc 0 1 zero_le_one (φ (q.2 0)))) :=
            fun φ hφ => continuous_fst.prodMk (continuous_snd.update 0
              (continuous_projIcc.comp (hφ.comp hz)))
          refine continuous_if_le hz continuous_const
            (H'.continuous.comp (hup (fun r => 2 * r) (by fun_prop))).continuousOn
            (H.continuous.comp (hup (fun r => 2 * r - 1) (by fun_prop))).continuousOn
            fun q hq => ?_
          have e1 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * q.2 0) = 1 := by
            rw [hq]
            norm_num
          have e0 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * q.2 0 - 1) = 0 := by
            rw [hq]
            norm_num
          rw [e1, e0]
          have hb1 : Function.update q.2 0 1 ∈ Cube.boundary (Fin (m + 1)) :=
            ⟨0, Or.inr (by simp)⟩
          have hb0 : Function.update q.2 0 0 ∈ Cube.boundary (Fin (m + 1)) :=
            ⟨0, Or.inl (by simp)⟩
          rw [hb' _ _ hb1, hb _ _ hb0]
        refine ⟨⟨_, hc⟩, fun c => ?_, fun c => ?_, fun u c hcb => ?_⟩
        · change (if (c 0 : ℝ) ≤ 1 / 2 then H' (0, _) else H (0, _)) = _
          rw [h0', h0]
          rfl
        · change (if (c 0 : ℝ) ≤ 1 / 2 then H' (1, _) else H (1, _)) = _
          rw [h1', h1]
          rfl
        · have key : ∀ s : I, (c 0 : ℝ) ≤ 1 / 2 ∨ ¬ (c 0 : ℝ) ≤ 1 / 2 := fun _ => em _
          have hmem : ∀ r : ℝ, (c 0 = 0 → r = 0) → (c 0 = 1 → r = 1) →
              (∀ i : Fin (m + 1), i ≠ 0 → (c i = 0 ∨ c i = 1) → True) →
              (∃ i, i ≠ 0 ∧ (c i = 0 ∨ c i = 1)) →
              Function.update c 0 (Set.projIcc 0 1 zero_le_one r) ∈ Cube.boundary (Fin (m + 1)) := by
            rintro r - - - ⟨i, hi, h⟩
            exact ⟨i, by rwa [Function.update_of_ne hi]⟩
          change (if (c 0 : ℝ) ≤ 1 / 2 then H' (u, _) else H (u, _)) = p u
          obtain ⟨i, hi⟩ := hcb
          by_cases h0i : i = 0
          · subst h0i
            split_ifs with hle
            · refine hb' _ _ ⟨0, ?_⟩
              rcases hi with hi | hi
              · refine Or.inl ?_
                rw [Function.update_self, show (u, c).2 0 = c 0 from rfl, hi]
                norm_num
              · rw [hi] at hle
                norm_num at hle
            · refine hb _ _ ⟨0, ?_⟩
              rcases hi with hi | hi
              · rw [hi] at hle
                norm_num at hle
              · refine Or.inr ?_
                rw [Function.update_self, show (u, c).2 0 = c 0 from rfl, hi]
                norm_num
          · split_ifs
            · exact hb' _ _ ⟨i, by rwa [Function.update_of_ne h0i]⟩
            · exact hb _ _ ⟨i, by rwa [Function.update_of_ne h0i]⟩
      refine (congrArg τ (HomotopyGroup.mul_spec (i := (0 : Fin (m + 1))))).trans
        ((hτmk _ _ htr).trans ?_)
      exact (HomotopyGroup.mul_spec (i := (0 : Fin (m + 1)))).symm
  set τh : π_ (m + 1) X (f OnePoint.infty) →* π_ (m + 1) X x := MonoidHom.mk' τ hmul with hτh
  have himg : τ (sphereClass f) = freeClass x f := by
    change τ (Quotient.mk _ (sphereLoop f)) = _
    rw [hτmk _ _ (hT (sphereLoop f))]
    obtain ⟨H, h0, h1, hb⟩ := hT (sphereLoop f)
    obtain ⟨F, hF⟩ := exists_sphereMap_of_cube H p hb
    obtain ⟨g, hg, hgβ⟩ := exists_basedMap_loop (T (sphereLoop f))
    have e : ContinuousMap.Homotopic f g := by
      refine ⟨⟨F, fun y => ?_, fun y => ?_⟩⟩
      · obtain ⟨c, rfl⟩ := surjective_cubeCollapse y
        exact (hF 0 c).trans (h0 c)
      · obtain ⟨c, rfl⟩ := surjective_cubeCollapse y
        refine (hF 1 c).trans ((h1 c).trans ?_)
        rw [← hgβ]
        rfl
    rw [freeClass_eq hg e, hgβ]
  rw [← himg]
  exact τh.isOfFinOrder h

end Novikov.HomotopySphere
