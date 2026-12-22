module

public import Novikov.WallSurgery.Immersion.Transport
public import Novikov.WallSurgery.Immersion.Smale.Normal

@[expose] public section

noncomputable section

open Set Function Metric Topology Novikov.Serre Novikov.WallSurgery.Smale
open scoped unitInterval Topology.Homotopy

namespace Novikov.WallSurgery

section Pullback

variable {E B B' : Type*} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace B']
  {p : C(E, B')} {Φ : C(B, B')}

abbrev MapPullback (Φ : C(B, B')) (p : C(E, B')) := {x : B × E // Φ x.1 = p x.2}

def pullbackSnd (Φ : C(B, B')) (p : C(E, B')) : C(MapPullback Φ p, E) :=
  ⟨fun x => x.1.2, continuous_snd.comp continuous_subtype_val⟩

theorem exists_lift_rel (hp : IsSerreFibration p) {m : ℕ}
    (α : C(Fin m → I, E)) (Q : C(I × (Fin m → I), B')) (h0 : ∀ c, Q (0, c) = p (α c))
    (hbd : ∀ u, ∀ c ∈ Cube.boundary (Fin m), Q (u, c) = p (α c)) :
    ∃ G : C(I × (Fin m → I), E), (∀ z, p (G z) = Q z) ∧ (∀ c, G (0, c) = α c) ∧
      ∀ u, ∀ c ∈ Cube.boundary (Fin m), G (u, c) = α c := by
  have hc0 : Continuous fun z : (Fin 1 → I) × (Fin m → I) => (z.1 0, z.2) :=
    ((continuous_apply 0).comp continuous_fst).prodMk continuous_snd
  obtain ⟨h, h1, h2⟩ := hp.lift_box 1 m (Q.comp ⟨_, hc0⟩) (fun z => α z.2)
    (α.continuous.comp continuous_snd).continuousOn
    (by
      rintro z (hz | hz)
      · change p (α z.2) = Q (z.1 0, z.2)
        rw [hz, Pi.zero_apply, h0]
      · exact (hbd _ _ hz).symm)
  have hc1 : Continuous fun w : I × (Fin m → I) => ((fun _ : Fin 1 => w.1), w.2) :=
    (continuous_pi fun _ => continuous_fst).prodMk continuous_snd
  refine ⟨h.comp ⟨_, hc1⟩, fun z => h1 _, fun c => h2 (fun _ => 0, c) (Or.inl rfl),
    fun u c hc => h2 (fun _ => u, c) (Or.inr hc)⟩

def genLoopOver {X Y N : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {x : X}
    {y : Y} (h : f x = y) : C(GenLoop N X x, GenLoop N Y y) :=
  ⟨fun g => ⟨f.comp g.1, fun c hc => (congrArg f (g.2 c hc)).trans h⟩,
    ((ContinuousMap.continuous_postcomp f).comp continuous_subtype_val).subtype_mk _⟩

def loopOfCube {X : Type*} [TopologicalSpace X] {z : X} {m : ℕ}
    (g : GenLoop (Fin (m + 2)) X z) :
    Path (GenLoop.const : GenLoop (Fin (m + 1)) X z) GenLoop.const := by
  have hc : Continuous fun w : I × (Fin (m + 1) → I) => (Fin.cons w.1 w.2 : Fin (m + 2) → I) := by
    refine continuous_pi fun i => ?_
    induction i using Fin.cases with
    | zero => exact continuous_fst
    | succ i => exact (continuous_apply i).comp continuous_snd
  refine
    { toFun := fun s => ⟨⟨fun c => g.1 (Fin.cons s c),
        g.1.continuous.comp (hc.comp (Continuous.prodMk_right s))⟩, fun c ⟨j, hj⟩ =>
          g.2 _ ⟨j.succ, by simpa using hj⟩⟩
      continuous_toFun :=
        (ContinuousMap.curry (g.1.comp ⟨_, hc⟩)).continuous.subtype_mk _
      source' := Subtype.ext (ContinuousMap.ext fun c => g.2 _ ⟨0, Or.inl rfl⟩)
      target' := Subtype.ext (ContinuousMap.ext fun c => g.2 _ ⟨0, Or.inr rfl⟩) }

def cubeOfLoop {X : Type*} [TopologicalSpace X] {z : X} {m : ℕ}
    (γ : Path (GenLoop.const : GenLoop (Fin (m + 1)) X z) GenLoop.const) :
    GenLoop (Fin (m + 2)) X z := by
  have hu : Continuous fun q : I × (Fin (m + 1) → I) => (γ q.1).1 q.2 :=
    ContinuousMap.continuous_uncurry_of_continuous
      ⟨fun s => (γ s).1, continuous_subtype_val.comp γ.continuous⟩
  have htail : Continuous fun c : Fin (m + 2) → I => (c 0, Fin.tail c) :=
    (continuous_apply 0).prodMk (continuous_pi fun i => continuous_apply (Fin.succ i))
  let G : C(Fin (m + 2) → I, X) := ⟨fun c => (γ (c 0)).1 (Fin.tail c), hu.comp htail⟩
  refine ⟨G, fun c ⟨j, hj⟩ => ?_⟩
  induction j using Fin.cases with
  | zero =>
    change (γ (c 0)).1 (Fin.tail c) = z
    rcases hj with hj | hj
    · rw [hj, γ.source]
      rfl
    · rw [hj, γ.target]
      rfl
  | succ i => exact (γ (c 0)).2 _ ⟨i, hj⟩

theorem homotopic_loopOfCube {X : Type*} [TopologicalSpace X] {z : X} {m : ℕ}
    {g : GenLoop (Fin (m + 2)) X z}
    {γ : Path (GenLoop.const : GenLoop (Fin (m + 1)) X z) GenLoop.const}
    (h : GenLoop.Homotopic g (cubeOfLoop γ)) : (loopOfCube g).Homotopic γ := by
  obtain ⟨H⟩ := h
  have hc : Continuous fun w : (I × I) × (Fin (m + 1) → I) =>
      (w.1.1, (Fin.cons w.1.2 w.2 : Fin (m + 2) → I)) := by
    refine (continuous_fst.comp continuous_fst).prodMk (continuous_pi fun i => ?_)
    induction i using Fin.cases with
    | zero => exact continuous_snd.comp continuous_fst
    | succ i => exact (continuous_apply i).comp continuous_snd
  have hmem : ∀ (w : I × I), ∀ c ∈ Cube.boundary (Fin (m + 1)),
      H (w.1, Fin.cons w.2 c) = z := fun w c ⟨j, hj⟩ => by
    have hb : (Fin.cons w.2 c : Fin (m + 2) → I) ∈ Cube.boundary (Fin (m + 2)) :=
      ⟨j.succ, by simpa using hj⟩
    exact (H.eq_fst w.1 hb).trans (g.2 _ hb)
  refine ⟨{ toFun := fun w => ⟨⟨fun c => H (w.1, Fin.cons w.2 c),
              H.continuous.comp (hc.comp (Continuous.prodMk_right w))⟩, hmem w⟩
            continuous_toFun :=
              (ContinuousMap.curry (H.toContinuousMap.comp ⟨_, hc⟩)).continuous.subtype_mk _
            map_zero_left := fun s => Subtype.ext (ContinuousMap.ext fun c => H.apply_zero _)
            map_one_left := fun s => Subtype.ext (ContinuousMap.ext fun c => ?_)
            prop' := fun u s hs => Subtype.ext (ContinuousMap.ext fun c => ?_) }⟩
  · change H (1, Fin.cons s c) = (γ s).1 c
    rw [H.apply_one]
    change (γ ((Fin.cons s c : Fin (m + 2) → I) 0)).1 (Fin.tail (Fin.cons s c : Fin (m + 2) → I)) = _
    rw [Fin.cons_zero, Fin.tail_cons]
  · have hb : (Fin.cons s c : Fin (m + 2) → I) ∈ Cube.boundary (Fin (m + 2)) := by
      refine ⟨0, ?_⟩
      rcases hs with hs | hs
      · exact Or.inl (by simpa using hs)
      · exact Or.inr (by simpa using hs)
    exact H.eq_fst u hb

theorem isWeakHomotopyEquivalence_pullbackSnd (hp : IsSerreFibration p)
    (hΦ : IsWeakHomotopyEquivalence Φ) : IsWeakHomotopyEquivalence (pullbackSnd Φ p) := by
  have hπ0 : Surjective (componentsMap (pullbackSnd Φ p)) := by
    intro a
    induction a using Quotient.inductionOn with
    | h e =>
      obtain ⟨b, hb⟩ := hΦ.bijective_components.2 ⟦p e⟧
      induction b using Quotient.inductionOn with
      | h b =>
        have hj : Joined (p e) (Φ b) := (Quotient.exact hb).symm
        obtain ⟨γ⟩ := hj
        let α : C(Fin 0 → I, E) := ContinuousMap.const _ e
        let Q : C(I × (Fin 0 → I), B') := γ.toContinuousMap.comp ContinuousMap.fst
        obtain ⟨G, hG, hG0, -⟩ := exists_lift_rel hp α Q (fun _ => γ.source)
          (fun _ _ ⟨j, _⟩ => j.elim0)
        have h1 : Φ b = p (G (1, default)) := γ.target.symm.trans (hG (1, default)).symm
        refine ⟨⟦⟨(b, G (1, default)), h1⟩⟧, Quotient.sound (Joined.symm ⟨⟨⟨fun u => G (u, default),
          G.continuous.comp (continuous_id.prodMk continuous_const)⟩, hG0 _, rfl⟩⟩)⟩
  have hπm : ∀ m (x : MapPullback Φ p), Surjective (homotopyGroupMapFun (pullbackSnd Φ p) x :
      π_ (m + 1) (MapPullback Φ p) x → π_ (m + 1) E x.1.2) := by
    intro m x a
    induction a using Quotient.inductionOn with
    | h α =>
      have hx : Φ x.1.1 = p x.1.2 := x.2
      have hα : (p.comp α.1) ∈ GenLoop (Fin (m + 1)) B' (Φ x.1.1) := fun c hc =>
        (congrArg p (α.2 c hc)).trans hx.symm
      obtain ⟨b, hb⟩ := (hΦ.bijective_homotopyGroup m x.1.1).2 ⟦⟨_, hα⟩⟧
      induction b using Quotient.inductionOn with
      | h β =>
        obtain ⟨H⟩ := (show GenLoop.Homotopic ⟨_, hα⟩ (genLoopMap Φ x.1.1 β) from
          (Quotient.exact hb).symm)
        obtain ⟨G, hG, hG0, hGb⟩ := exists_lift_rel hp α.1 H.toContinuousMap
          (fun c => H.apply_zero c) (fun u c hc => H.eq_fst u hc)
        have hq : ∀ c, Φ (β.1 c) = p (G (1, c)) := fun c =>
          ((hG (1, c)).trans (H.apply_one c)).symm
        let δ : C(Fin (m + 1) → I, MapPullback Φ p) :=
          ⟨fun c => ⟨(β.1 c, G (1, c)), hq c⟩, (β.1.continuous.prodMk
            (G.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
        have hδ : δ ∈ GenLoop (Fin (m + 1)) (MapPullback Φ p) x := fun c hc =>
          Subtype.ext (Prod.ext (β.2 c hc) ((hGb 1 c hc).trans (α.2 c hc)))
        refine ⟨⟦⟨δ, hδ⟩⟧, Quotient.sound (GenLoop.Homotopic.symm ⟨{
          toFun := fun w => G (w.1, w.2)
          continuous_toFun := G.continuous
          map_zero_left := fun c => hG0 c
          map_one_left := fun _ => rfl
          prop' := fun u c hc => hGb u c hc }⟩)⟩
  have hi0 : Injective (componentsMap (pullbackSnd Φ p)) := by
    intro a b hab
    induction a, b using Quotient.inductionOn₂ with
    | h x y =>
      obtain ⟨k⟩ := (Quotient.exact hab : Joined x.1.2 y.1.2)
      have hxy : Joined x.1.1 y.1.1 := by
        have h : Joined (Φ x.1.1) (Φ y.1.1) :=
          ⟨(k.map p.continuous).cast x.2 y.2⟩
        exact Quotient.exact (hΦ.bijective_components.1 (a₁ := ⟦x.1.1⟧) (a₂ := ⟦y.1.1⟧)
          (Quotient.sound h))
      obtain ⟨l₀⟩ := hxy
      set κ : Path (Φ x.1.1) (Φ y.1.1) := (k.map p.continuous).cast x.2 y.2 with hκ
      set δ : Path (Φ y.1.1) (Φ y.1.1) := (l₀.map Φ.continuous).symm.trans κ with hδ
      let toLoop : ∀ {X : Type _} [TopologicalSpace X] {z : X}, Path z z →
          GenLoop (Fin 1) X z := fun {X _ z} γ =>
        ⟨⟨fun c => γ (c 0), γ.continuous.comp (continuous_apply 0)⟩, fun c ⟨j, hj⟩ => by
          rw [Subsingleton.elim j 0] at hj
          rcases hj with hj | hj
          · exact (congrArg γ hj).trans γ.source
          · exact (congrArg γ hj).trans γ.target⟩
      obtain ⟨g, hg⟩ := (hΦ.bijective_homotopyGroup 0 y.1.1).2 ⟦toLoop δ⟧
      induction g using Quotient.inductionOn with
      | h g =>
        obtain ⟨H⟩ := (show GenLoop.Homotopic (genLoopMap Φ y.1.1 g) (toLoop δ) from
          Quotient.exact hg)
        set γ : Path y.1.1 y.1.1 :=
          { toFun := fun u => g.1 fun _ => u
            continuous_toFun := g.1.continuous.comp (continuous_pi fun _ => continuous_id)
            source' := g.2 _ ⟨0, Or.inl rfl⟩
            target' := g.2 _ ⟨0, Or.inr rfl⟩ } with hγ
        have hγδ : (γ.map Φ.continuous).Homotopic δ := by
          refine ⟨{ toFun := fun w => H (w.1, fun _ => w.2)
                    continuous_toFun := H.continuous.comp
                      (continuous_fst.prodMk (continuous_pi fun _ => continuous_snd))
                    map_zero_left := fun u => H.apply_zero _
                    map_one_left := fun u => H.apply_one _
                    prop' := fun s u hu => ?_ }⟩
          refine H.eq_fst s ⟨0, ?_⟩
          rcases hu with hu | hu
          · exact Or.inl hu
          · exact Or.inr hu
        have hl : ((l₀.trans γ).map Φ.continuous).Homotopic κ := by
          rw [Path.map_trans, ← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_trans,
            Path.Homotopic.Quotient.eq.2 hγδ, hδ, Path.Homotopic.Quotient.mk_trans,
            Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.trans_assoc,
            Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
        obtain ⟨H'⟩ := hl.symm
        have hc1 : Continuous fun w : (Fin 1 → I) × (Fin 1 → I) => (w.1 0, w.2 0) :=
          ((continuous_apply 0).comp continuous_fst).prodMk
            ((continuous_apply 0).comp continuous_snd)
        have hks : Continuous fun c : Fin 1 → I => k (c 0) := k.continuous.comp (continuous_apply 0)
        obtain ⟨h, h1, h2⟩ := hp.lift_box 1 1 (H'.toContinuousMap.comp ⟨_, hc1⟩)
          (fun z => if z.1 = 0 then k (z.2 0) else if z.2 0 = 0 then x.1.2 else y.1.2)
          (by
            refine (hks.comp continuous_snd).continuousOn.congr fun z hz => ?_
            by_cases h0 : z.1 = 0
            · exact ite_eq_left h0
            rcases hz with hz | ⟨j, hj⟩
            · exact absurd hz h0
            rw [Subsingleton.elim j 0] at hj
            change _ = k (z.2 0)
            rcases hj with hj | hj
            · simp only [ite_eq_right h0, ite_eq_left hj]
              rw [hj, k.source]
              rfl
            · have hne : z.2 0 ≠ 0 := by
                rw [hj]
                exact one_ne_zero
              simp only [ite_eq_right h0, ite_eq_right hne]
              rw [hj, k.target]
              rfl)
          (by
            intro z hz
            by_cases h0 : z.1 = 0
            · simp only [ite_eq_left h0]
              change p (k (z.2 0)) = H' (z.1 0, z.2 0)
              rw [h0, Pi.zero_apply, H'.apply_zero]
              rfl
            rcases hz with hz | ⟨j, hj⟩
            · exact absurd hz h0
            rw [Subsingleton.elim j 0] at hj
            change _ = H' (z.1 0, z.2 0)
            rcases hj with hj | hj
            · simp only [ite_eq_right h0, ite_eq_left hj]
              rw [hj, Path.Homotopy.source]
              exact x.2.symm
            · have hne : z.2 0 ≠ 0 := by
                rw [hj]
                exact one_ne_zero
              simp only [ite_eq_right h0, ite_eq_right hne]
              rw [hj, Path.Homotopy.target]
              exact y.2.symm)
        have hmem : ∀ s : I, Φ ((l₀.trans γ) s) = p (h (fun _ => 1, fun _ => s)) := fun s =>
          ((h1 _).trans (H'.apply_one s)).symm
        have h10 : (fun _ : Fin 1 => (1 : I)) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
        refine Quotient.sound ⟨⟨⟨fun s => ⟨((l₀.trans γ) s, h (fun _ => 1, fun _ => s)), hmem s⟩,
          ((l₀.trans γ).continuous.prodMk (h.continuous.comp (continuous_const.prodMk
            (continuous_pi fun _ => continuous_id)))).subtype_mk _⟩, ?_, ?_⟩⟩
        · refine Subtype.ext (Prod.ext (l₀.trans γ).source ?_)
          change h (fun _ => 1, fun _ => 0) = x.1.2
          rw [h2 _ (Or.inr ⟨0, Or.inl rfl⟩)]
          simp only [ite_eq_right h10, ite_true]
        · refine Subtype.ext (Prod.ext (l₀.trans γ).target ?_)
          change h (fun _ => 1, fun _ => 1) = y.1.2
          rw [h2 _ (Or.inr ⟨0, Or.inr rfl⟩)]
          simp only [ite_eq_right h10, ite_eq_right (one_ne_zero : (1 : I) ≠ 0)]
  refine ⟨⟨hi0, hπ0⟩, fun m x => ⟨?_, hπm m x⟩⟩
  change Injective (homotopyGroupMap (pullbackSnd Φ p) x m)
  refine (injective_iff_map_eq_one _).2 fun a ha => ?_
  induction a using Quotient.inductionOn with
  | h α =>
    set b := x.1.1 with hb
    set e := x.1.2 with he
    have hx : p e = Φ b := x.2.symm
    have hfst : Continuous fun c => (α.1 c).1.1 :=
      continuous_fst.comp (continuous_subtype_val.comp α.1.continuous)
    have hsnd : Continuous fun c => (α.1 c).1.2 :=
      continuous_snd.comp (continuous_subtype_val.comp α.1.continuous)
    let β : GenLoop (Fin (m + 1)) B b :=
      ⟨⟨_, hfst⟩, fun c hc => congrArg (fun y : MapPullback Φ p => y.1.1) (α.2 c hc)⟩
    let α' : GenLoop (Fin (m + 1)) E e :=
      ⟨⟨_, hsnd⟩, fun c hc => congrArg (fun y : MapPullback Φ p => y.1.2) (α.2 c hc)⟩
    have hαα : ∀ c, Φ (β.1 c) = p (α'.1 c) := fun c => (α.1 c).2
    have hK : GenLoop.Homotopic α' GenLoop.const := Quotient.exact ha
    obtain ⟨K⟩ := hK
    have hKj : Joined α' (GenLoop.const : GenLoop (Fin (m + 1)) E e) := by
      refine ⟨⟨⟨fun s => ⟨⟨fun c => K (s, c), K.continuous.comp (Continuous.prodMk_right s)⟩,
        fun c hc => (K.eq_fst s hc).trans (α'.2 c hc)⟩,
        (ContinuousMap.curry K.toContinuousMap).continuous.subtype_mk _⟩,
        Subtype.ext (ContinuousMap.ext fun c => K.apply_zero c),
        Subtype.ext (ContinuousMap.ext fun c => K.apply_one c)⟩⟩
    obtain ⟨κ⟩ := hKj
    let pE : C(GenLoop (Fin (m + 1)) E e, GenLoop (Fin (m + 1)) B' (Φ b)) := genLoopOver p hx
    let ΦB : C(GenLoop (Fin (m + 1)) B b, GenLoop (Fin (m + 1)) B' (Φ b)) := genLoopOver Φ rfl
    have hstart : ΦB β = pE α' := Subtype.ext (ContinuousMap.ext hαα)
    have hpconst : pE GenLoop.const = GenLoop.const :=
      Subtype.ext (ContinuousMap.ext fun _ => hx)
    have hΦconst : ΦB GenLoop.const = GenLoop.const := rfl
    set pK : Path (ΦB β) GenLoop.const := (κ.map pE.continuous).cast hstart hpconst.symm with hpK
    have hβ1 : (⟦β⟧ : π_ (m + 1) B b) = ⟦GenLoop.const⟧ := by
      refine (hΦ.bijective_homotopyGroup m b).1 (Quotient.sound ?_)
      have h : Joined (ΦB β) GenLoop.const := ⟨pK⟩
      obtain ⟨γ⟩ := h
      have hu : Continuous fun q : I × (Fin (m + 1) → I) => (γ q.1).1 q.2 :=
        ContinuousMap.continuous_uncurry_of_continuous
          ⟨fun s => (γ s).1, continuous_subtype_val.comp γ.continuous⟩
      refine ⟨{ toFun := fun q => (γ q.1).1 q.2
                continuous_toFun := hu
                map_zero_left := fun c => by
                  change (γ 0).1 c = Φ (β.1 c)
                  rw [γ.source]
                  rfl
                map_one_left := fun c => by
                  change (γ 1).1 c = Φ b
                  rw [γ.target]
                  rfl
                prop' := fun s c hc => ?_ }⟩
      exact ((γ s).2 c hc).trans ((congrArg Φ (β.2 c hc)).symm)
    have hL : Joined β (GenLoop.const : GenLoop (Fin (m + 1)) B b) := by
      obtain ⟨L⟩ := (Quotient.exact hβ1 : GenLoop.Homotopic β GenLoop.const)
      exact ⟨⟨⟨fun s => ⟨⟨fun c => L (s, c), L.continuous.comp (Continuous.prodMk_right s)⟩,
        fun c hc => (L.eq_fst s hc).trans (β.2 c hc)⟩,
        (ContinuousMap.curry L.toContinuousMap).continuous.subtype_mk _⟩,
        Subtype.ext (ContinuousMap.ext fun c => L.apply_zero c),
        Subtype.ext (ContinuousMap.ext fun c => L.apply_one c)⟩⟩
    obtain ⟨L⟩ := hL
    set ΦL : Path (ΦB β) GenLoop.const := (L.map ΦB.continuous).cast rfl hΦconst.symm with hΦL
    set δ : Path (GenLoop.const : GenLoop (Fin (m + 1)) B' (Φ b)) GenLoop.const :=
      ΦL.symm.trans pK with hδ
    obtain ⟨g, hg⟩ := (hΦ.bijective_homotopyGroup (m + 1) b).2 ⟦cubeOfLoop δ⟧
    induction g using Quotient.inductionOn with
    | h g =>
      have hgδ : GenLoop.Homotopic (genLoopMap Φ b g) (cubeOfLoop δ) := Quotient.exact hg
      set γ : Path (GenLoop.const : GenLoop (Fin (m + 1)) B b) GenLoop.const := loopOfCube g
        with hγ
      set Φγ : Path (GenLoop.const : GenLoop (Fin (m + 1)) B' (Φ b)) GenLoop.const :=
        loopOfCube (genLoopMap Φ b g) with hΦγ
      have hΦγδ : Φγ.Homotopic δ := homotopic_loopOfCube hgδ
      set L' : Path β GenLoop.const := L.trans γ with hL'
      set ΦL' : Path (ΦB β) GenLoop.const := (L'.map ΦB.continuous).cast rfl hΦconst.symm with hΦL'
      have hsplit : ΦL' = ΦL.trans Φγ := by
        refine Path.ext (funext fun s => ?_)
        change ΦB (L' s) = (ΦL.trans Φγ) s
        rw [hL', Path.trans_apply, Path.trans_apply]
        split_ifs <;> rfl
      have hhom : pK.Homotopic ΦL' := by
        rw [hsplit, ← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_trans,
          Path.Homotopic.Quotient.eq.2 hΦγδ, hδ, Path.Homotopic.Quotient.mk_trans,
          Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.trans_assoc,
          Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
      obtain ⟨Q⟩ := hhom
      have hQu : Continuous fun w : (I × I) × (Fin (m + 1) → I) => (Q w.1).1 w.2 :=
        ContinuousMap.continuous_uncurry_of_continuous
          ⟨fun w => (Q w).1, continuous_subtype_val.comp Q.continuous⟩
      have hκu : Continuous fun w : I × (Fin (m + 1) → I) => (κ w.1).1 w.2 :=
        ContinuousMap.continuous_uncurry_of_continuous
          ⟨fun s => (κ s).1, continuous_subtype_val.comp κ.continuous⟩
      have htail : Continuous fun c : Fin (m + 2) → I => Fin.tail c :=
        continuous_pi fun i => continuous_apply i.succ
      let α₀ : C(Fin (m + 2) → I, E) :=
        ⟨fun c => (κ (c 0)).1 (Fin.tail c), hκu.comp ((continuous_apply 0).prodMk htail)⟩
      let Qc : C(I × (Fin (m + 2) → I), B') :=
        ⟨fun w => (Q (w.1, w.2 0)).1 (Fin.tail w.2), hQu.comp
          ((continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd)).prodMk
            (htail.comp continuous_snd))⟩
      have hQ0 : ∀ c, Qc (0, c) = p (α₀ c) := fun c =>
        congrArg (fun y : GenLoop (Fin (m + 1)) B' (Φ b) => y.1 (Fin.tail c)) (Q.apply_zero (c 0))
      have hQb : ∀ u, ∀ c ∈ Cube.boundary (Fin (m + 2)), Qc (u, c) = p (α₀ c) := by
        rintro u c ⟨j, hj⟩
        refine Eq.trans ?_ (hQ0 c)
        change (Q (u, c 0)).1 (Fin.tail c) = (Q (0, c 0)).1 (Fin.tail c)
        induction j using Fin.cases with
        | zero =>
          have h : ∀ v : I, Q (v, c 0) = pK (c 0) := fun v => Q.eq_fst v hj
          rw [h u, h 0]
        | succ i =>
          have hb : Fin.tail c ∈ Cube.boundary (Fin (m + 1)) := ⟨i, hj⟩
          rw [(Q (u, c 0)).2 _ hb, (Q (0, c 0)).2 _ hb]
      obtain ⟨G, hG, -, hGb⟩ := exists_lift_rel hp α₀ Qc hQ0 hQb
      have hcons : Continuous fun w : I × (Fin (m + 1) → I) =>
          (Fin.cons w.1 w.2 : Fin (m + 2) → I) := by
        refine continuous_pi fun i => ?_
        induction i using Fin.cases with
        | zero => exact continuous_fst
        | succ i => exact (continuous_apply i).comp continuous_snd
      have hL'u : Continuous fun w : I × (Fin (m + 1) → I) => (L' w.1).1 w.2 :=
        ContinuousMap.continuous_uncurry_of_continuous
          ⟨fun s => (L' s).1, continuous_subtype_val.comp L'.continuous⟩
      have hpair : ∀ (s : I) (c : Fin (m + 1) → I),
          Φ ((L' s).1 c) = p (G (1, Fin.cons s c)) := by
        intro s c
        refine Eq.trans ?_ (hG (1, Fin.cons s c)).symm
        change _ = (Q (1, (Fin.cons s c : Fin (m + 2) → I) 0)).1
          (Fin.tail (Fin.cons s c : Fin (m + 2) → I))
        rw [Fin.cons_zero, Fin.tail_cons, Q.apply_one]
        rfl
      have hbd : ∀ (s : I) (c : Fin (m + 1) → I), (s = 0 ∨ s = 1 ∨ c ∈ Cube.boundary (Fin (m + 1))) →
          (Fin.cons s c : Fin (m + 2) → I) ∈ Cube.boundary (Fin (m + 2)) := by
        rintro s c (h | h | ⟨j, hj⟩)
        · exact ⟨0, Or.inl h⟩
        · exact ⟨0, Or.inr h⟩
        · exact ⟨j.succ, by simpa using hj⟩
      have hGα : ∀ (s : I) (c : Fin (m + 1) → I), (s = 0 ∨ s = 1 ∨ c ∈ Cube.boundary (Fin (m + 1))) →
          G (1, Fin.cons s c) = (κ s).1 c := by
        intro s c h
        rw [hGb 1 _ (hbd s c h)]
        change (κ ((Fin.cons s c : Fin (m + 2) → I) 0)).1
          (Fin.tail (Fin.cons s c : Fin (m + 2) → I)) = _
        rw [Fin.cons_zero, Fin.tail_cons]
      refine Quotient.sound ⟨{
        toFun := fun w => ⟨((L' w.1).1 w.2, G (1, Fin.cons w.1 w.2)), hpair w.1 w.2⟩
        continuous_toFun := (hL'u.prodMk (G.continuous.comp
          (continuous_const.prodMk hcons))).subtype_mk _
        map_zero_left := fun c => Subtype.ext (Prod.ext ?_ ?_)
        map_one_left := fun c => Subtype.ext (Prod.ext ?_ ?_)
        prop' := fun s c hc => Subtype.ext (Prod.ext ?_ ?_) }⟩
      · change (L' 0).1 c = (α.1 c).1.1
        rw [L'.source]
        rfl
      · change G (1, Fin.cons 0 c) = (α.1 c).1.2
        rw [hGα 0 c (Or.inl rfl), κ.source]
        rfl
      · change (L' 1).1 c = b
        rw [L'.target]
        rfl
      · change G (1, Fin.cons 1 c) = e
        rw [hGα 1 c (Or.inr (Or.inl rfl)), κ.target]
        rfl
      · change (L' s).1 c = (α.1 c).1.1
        rw [(L' s).2 c hc]
        exact (β.2 c hc).symm
      · change G (1, Fin.cons s c) = (α.1 c).1.2
        rw [hGα s c (Or.inr (Or.inr hc)), (κ s).2 c hc]
        exact (α'.2 c hc).symm

end Pullback

section Stiefel

variable {k q n : ℕ}

def pseudoInverse (A : 𝔼 k →L[ℝ] 𝔼 n) : 𝔼 n →L[ℝ] 𝔼 k :=
  Ring.inverse (ContinuousLinearMap.adjoint A ∘L A) ∘L ContinuousLinearMap.adjoint A

theorem pseudoInverse_comp {A : 𝔼 k →L[ℝ] 𝔼 n} (hA : Injective A) :
    pseudoInverse A ∘L A = ContinuousLinearMap.id ℝ (𝔼 k) :=
  Ring.inverse_mul_cancel _ (Smale.isUnit_adjoint_comp hA)

def transvect (A A' : 𝔼 k →L[ℝ] 𝔼 n) : 𝔼 n →L[ℝ] 𝔼 n :=
  A' ∘L pseudoInverse A + (ContinuousLinearMap.id ℝ (𝔼 n) - A' ∘L pseudoInverse A') ∘L
    (ContinuousLinearMap.id ℝ (𝔼 n) - A ∘L pseudoInverse A)

theorem transvect_comp {A A' : 𝔼 k →L[ℝ] 𝔼 n} (hA : Injective A) :
    transvect A A' ∘L A = A' := by
  ext1 v
  have h : pseudoInverse A (A v) = v := DFunLike.congr_fun (pseudoInverse_comp hA) v
  simp only [transvect, ContinuousLinearMap.comp_apply, add_apply, sub_apply,
    ContinuousLinearMap.id_apply, h, sub_self, map_zero, add_zero]

theorem transvect_self {A : 𝔼 k →L[ℝ] 𝔼 n} (hA : Injective A) :
    transvect A A = ContinuousLinearMap.id ℝ (𝔼 n) := by
  ext1 v
  have h : pseudoInverse A (A (pseudoInverse A v)) = pseudoInverse A v :=
    DFunLike.congr_fun (pseudoInverse_comp hA) (pseudoInverse A v)
  simp only [transvect, ContinuousLinearMap.comp_apply, add_apply, sub_apply,
    ContinuousLinearMap.id_apply, map_sub, h, sub_self, sub_zero, add_sub_cancel]

theorem continuous_transvect {Z : Type*} [TopologicalSpace Z] {A A' : Z → 𝔼 k →L[ℝ] 𝔼 n}
    (hA : Continuous A) (hA' : Continuous A') (hi : ∀ z, Injective (A z))
    (hi' : ∀ z, Injective (A' z)) : Continuous fun z => transvect (A z) (A' z) := by
  have hadj : Continuous fun L : 𝔼 k →L[ℝ] 𝔼 n => ContinuousLinearMap.adjoint L :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := 𝔼 k) (F := 𝔼 n)).continuous
  have hp : ∀ {B : Z → 𝔼 k →L[ℝ] 𝔼 n}, Continuous B → (∀ z, Injective (B z)) →
      Continuous fun z => pseudoInverse (B z) := by
    intro B hB hBi
    have hc : Continuous fun z => ContinuousLinearMap.adjoint (B z) ∘L B z :=
      (hadj.comp hB).clm_comp hB
    have hinv : Continuous fun z => Ring.inverse (ContinuousLinearMap.adjoint (B z) ∘L B z) := by
      refine continuous_iff_continuousAt.2 fun z => ?_
      obtain ⟨u, hu⟩ := Smale.isUnit_adjoint_comp (hBi z)
      have h := NormedRing.inverse_continuousAt u
      rw [hu] at h
      exact h.comp_of_eq hc.continuousAt rfl
    exact hinv.clm_comp (hadj.comp hB)
  exact (hA'.clm_comp (hp hA hi)).add ((continuous_const.sub (hA'.clm_comp (hp hA' hi'))).clm_comp
    (continuous_const.sub (hA.clm_comp (hp hA hi))))

abbrev ExtendedFrame (φ₀ : C(Disk k, 𝔼 q →L[ℝ] 𝔼 n)) :=
  {φ : C(Disk k, 𝔼 q →L[ℝ] 𝔼 n) // (∀ x, Injective (φ x)) ∧
    ∀ x : Disk k, (x : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1 → φ x = φ₀ x}

def columnRestriction (hkq : k < q) {f₀ : DiskImm k n} {φ₀ : C(Disk k, 𝔼 q →L[ℝ] 𝔼 n)}
    (h₀ : ∀ x : Disk k, (x : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1 →
      φ₀ x ∘L coordinateInclusion k q = f₀.deriv x) :
    C(ExtendedFrame φ₀, RelativeFrame f₀) :=
  ⟨fun φ => ⟨⟨fun x => φ.1 x ∘L coordinateInclusion k q, φ.1.continuous.clm_comp
      continuous_const⟩, fun x => (φ.2.1 x).comp (coordinateInclusion_injective hkq),
      fun x hx => by
        change φ.1 x ∘L coordinateInclusion k q = f₀.deriv x
        rw [φ.2.2 x hx]
        exact h₀ x hx⟩,
    (ContinuousMap.continuous_of_continuous_uncurry
      (fun φ : ExtendedFrame φ₀ => (⟨fun x => φ.1 x ∘L coordinateInclusion k q,
        φ.1.continuous.clm_comp continuous_const⟩ : C(Disk k, 𝔼 k →L[ℝ] 𝔼 n)))
      (((continuous_subtype_val.comp continuous_fst).eval continuous_snd).clm_comp
        continuous_const)).subtype_mk _⟩

theorem exists_frameTransport {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (A : Z × I → 𝔼 k →L[ℝ] 𝔼 n) (hA : Continuous A) (hi : ∀ w, Injective (A w)) :
    ∃ U : Z × I → 𝔼 n →L[ℝ] 𝔼 n, Continuous U ∧ (∀ w, Injective (U w)) ∧
      (∀ z s, U (z, s) ∘L A (z, 0) = A (z, s)) ∧
      (∀ z, U (z, 0) = ContinuousLinearMap.id ℝ (𝔼 n)) ∧
      ∀ z s, (∀ a, A (z, a) = A (z, 0)) → U (z, s) = ContinuousLinearMap.id ℝ (𝔼 n) := by
  set T : Z × I × I → 𝔼 n →L[ℝ] 𝔼 n := fun w =>
    transvect (A (w.1, w.2.1)) (A (w.1, w.2.2)) with hT
  have hTc : Continuous T :=
    continuous_transvect (hA.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
      (hA.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
      (fun _ => hi _) fun _ => hi _
  have hdiag : ∀ z a, T (z, a, a) = ContinuousLinearMap.id ℝ (𝔼 n) := fun z a =>
    transvect_self (hi _)
  obtain ⟨δ, hδ, hunit⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ w : Z × I × I,
      dist w.2.1 w.2.2 < δ → Injective (T w) := by
    set S : Set (Z × I × I) := {w | IsUnit (T w)} with hS
    have hSo : IsOpen S := Units.isOpen.preimage hTc
    have hSc : IsCompact Sᶜ := hSo.isClosed_compl.isCompact
    have hd : Continuous fun w : Z × I × I => dist w.2.1 w.2.2 :=
      (continuous_fst.comp continuous_snd).dist (continuous_snd.comp continuous_snd)
    obtain ⟨δ, hδ, hle⟩ := hSc.exists_forall_le' (a := 0) hd.continuousOn fun w hw => by
      refine dist_pos.2 fun he => hw ?_
      have : w = (w.1, w.2.1, w.2.1) := Prod.ext rfl (Prod.ext rfl he.symm)
      change IsUnit (T w)
      rw [this, hdiag]
      exact isUnit_one
    refine ⟨δ, hδ, fun w hw => ?_⟩
    have hu : IsUnit (T w) := by_contra fun h => not_lt.2 (hle w h) hw
    exact (ContinuousLinearMap.isUnit_iff_bijective.1 hu).injective
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  have hM0 : (0 : ℝ) < M := lt_trans (one_div_pos.2 hδ) hM
  have hstep : (M : ℝ)⁻¹ < δ := by
    rw [inv_lt_comm₀ hM0 hδ, ← one_div]
    exact hM
  set τ : ℕ → I → I := fun i t => min t (projIcc 0 1 zero_le_one ((i : ℝ) / M)) with hτ
  have hτc : ∀ i, Continuous (τ i) := fun i => continuous_id.min continuous_const
  have hτd : ∀ i t, dist (τ i t) (τ (i + 1) t) < δ := by
    intro i t
    refine lt_of_le_of_lt ?_ hstep
    have h1 : dist (projIcc (0 : ℝ) 1 zero_le_one ((i : ℝ) / M))
        (projIcc 0 1 zero_le_one (((i + 1 : ℕ) : ℝ) / M)) ≤ (M : ℝ)⁻¹ := by
      refine (LipschitzWith.projIcc zero_le_one |>.dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hM0,
        div_le_iff₀ hM0, inv_mul_cancel₀ hM0.ne']
      push_cast
      rw [sub_add_cancel_left, abs_neg, abs_one]
    refine le_trans ?_ h1
    change |((τ i t : I) : ℝ) - (τ (i + 1) t : I)| ≤
      |((projIcc (0 : ℝ) 1 zero_le_one ((i : ℝ) / M) : I) : ℝ) -
        (projIcc 0 1 zero_le_one (((i + 1 : ℕ) : ℝ) / M) : I)|
    refine (abs_min_sub_min_le_max _ _ _ _).trans_eq ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  set G : ℕ → Z × I → 𝔼 n →L[ℝ] 𝔼 n := fun i => Nat.rec
    (fun _ => ContinuousLinearMap.id ℝ (𝔼 n))
    (fun i G w => T (w.1, τ i w.2, τ (i + 1) w.2) ∘L G w) i with hG
  have hGs : ∀ i w, G (i + 1) w = T (w.1, τ i w.2, τ (i + 1) w.2) ∘L G i w := fun _ _ => rfl
  have hτ0 : ∀ t, τ 0 t = 0 := by
    intro t
    have : projIcc (0 : ℝ) 1 zero_le_one (((0 : ℕ) : ℝ) / M) = 0 := by
      rw [Nat.cast_zero, zero_div]
      exact projIcc_left _
    change min t (projIcc 0 1 zero_le_one (((0 : ℕ) : ℝ) / M)) = 0
    rw [this]
    exact min_eq_right t.2.1
  have hτM : ∀ t, τ M t = t := by
    intro t
    have : projIcc (0 : ℝ) 1 zero_le_one ((M : ℝ) / M) = 1 := by
      rw [div_self hM0.ne']
      exact projIcc_right _
    change min t (projIcc 0 1 zero_le_one ((M : ℝ) / M)) = t
    rw [this]
    exact min_eq_left t.2.2
  have hGc : ∀ i, Continuous (G i) := by
    intro i
    induction i with
    | zero => exact continuous_const
    | succ i ih =>
      have hc : Continuous fun w : Z × I => T (w.1, τ i w.2, τ (i + 1) w.2) :=
        hTc.comp (continuous_fst.prodMk (((hτc i).comp continuous_snd).prodMk
          ((hτc (i + 1)).comp continuous_snd)))
      exact hc.clm_comp ih
  have hGA : ∀ i z s, G i (z, s) ∘L A (z, 0) = A (z, τ i s) := by
    intro i z s
    induction i with
    | zero =>
      rw [hτ0]
      exact ContinuousLinearMap.id_comp _
    | succ i ih =>
      rw [hGs, ContinuousLinearMap.comp_assoc, ih]
      exact transvect_comp (hi _)
  have hGi : ∀ i w, Injective (G i w) := by
    intro i
    induction i with
    | zero => exact fun _ => injective_id
    | succ i ih =>
      intro w
      rw [hGs]
      exact (hunit (w.1, τ i w.2, τ (i + 1) w.2) (hτd i w.2)).comp (ih w)
  have hG0 : ∀ i z, G i (z, 0) = ContinuousLinearMap.id ℝ (𝔼 n) := by
    intro i z
    induction i with
    | zero => rfl
    | succ i ih =>
      have h0 : ∀ j, τ j 0 = 0 := fun j => min_eq_left (projIcc 0 1 zero_le_one ((j : ℝ) / M)).2.1
      rw [hGs, ih, ContinuousLinearMap.comp_id]
      change T (z, τ i 0, τ (i + 1) 0) = _
      rw [h0, h0, hdiag]
  have hGconst : ∀ i z s, (∀ a, A (z, a) = A (z, 0)) →
      G i (z, s) = ContinuousLinearMap.id ℝ (𝔼 n) := by
    intro i z s hz
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [hGs, ih, ContinuousLinearMap.comp_id]
      change transvect (A (z, τ i s)) (A (z, τ (i + 1) s)) = _
      rw [hz, hz (τ (i + 1) s)]
      exact transvect_self (hi _)
  exact ⟨G M, hGc M, hGi M, fun z s => by rw [hGA, hτM], hG0 M, hGconst M⟩

theorem isSerreFibration_columnRestriction (hkq : k < q) {f₀ : DiskImm k n}
    {φ₀ : C(Disk k, 𝔼 q →L[ℝ] 𝔼 n)}
    (h₀ : ∀ x : Disk k, (x : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1 →
      φ₀ x ∘L coordinateInclusion k q = f₀.deriv x) :
    IsSerreFibration (columnRestriction hkq h₀) := by
  intro m g H h
  set A : ((Fin m → I) × Disk k) × I → 𝔼 k →L[ℝ] 𝔼 n := fun w => (H (w.1.1, w.2)).1 w.1.2 with hA
  have hAc : Continuous A :=
    (continuous_subtype_val.comp (H.continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).eval
        (continuous_snd.comp continuous_fst)
  obtain ⟨U, hUc, hUi, hUA, hU0, hUconst⟩ :=
    exists_frameTransport A hAc fun w => (H (w.1.1, w.2)).2.1 _
  set G : ((Fin m → I) × I) × Disk k → 𝔼 q →L[ℝ] 𝔼 n := fun w =>
    U ((w.1.1, w.2), w.1.2) ∘L (g w.1.1).1 w.2 with hG
  have hGc : Continuous G := by
    refine Continuous.clm_comp (hUc.comp (((continuous_fst.comp continuous_fst).prodMk
      continuous_snd).prodMk (continuous_snd.comp continuous_fst))) ?_
    exact (continuous_subtype_val.comp (g.continuous.comp
      (continuous_fst.comp continuous_fst))).eval continuous_snd
  have hgA : ∀ (c : Fin m → I) (x : Disk k),
      (g c).1 x ∘L coordinateInclusion k q = A ((c, x), 0) := fun c x => by
    change _ = (H (c, 0)).1 x
    rw [h c]
    rfl
  let Gc : C((Fin m → I) × I, C(Disk k, 𝔼 q →L[ℝ] 𝔼 n)) := ContinuousMap.curry ⟨G, hGc⟩
  refine ⟨⟨fun z => ⟨Gc z, fun x => (hUi _).comp ((g z.1).2.1 x), fun x hx => ?_⟩,
    Gc.continuous.subtype_mk _⟩, fun z => ?_, fun c => ?_⟩
  · have he : U ((z.1, x), z.2) = ContinuousLinearMap.id ℝ (𝔼 n) := by
      refine hUconst _ _ fun a => ?_
      exact ((H (z.1, a)).2.2 x hx).trans ((H (z.1, 0)).2.2 x hx).symm
    change U ((z.1, x), z.2) ∘L (g z.1).1 x = φ₀ x
    rw [he, ContinuousLinearMap.id_comp]
    exact (g z.1).2.2 x hx
  · refine Subtype.ext (ContinuousMap.ext fun x => ?_)
    change (U ((z.1, x), z.2) ∘L (g z.1).1 x) ∘L coordinateInclusion k q = A ((z.1, x), z.2)
    rw [ContinuousLinearMap.comp_assoc, hgA, hUA]
  · refine Subtype.ext (ContinuousMap.ext fun x => ?_)
    change U ((c, x), 0) ∘L (g c).1 x = (g c).1 x
    rw [hU0, ContinuousLinearMap.id_comp]

theorem isWeakHomotopyEquivalence_transversal (hkn : k < n) (hkq : k < q)
    {f₀ : DiskImm k n} {φ₀ : C(Disk k, 𝔼 q →L[ℝ] 𝔼 n)}
    (h₀ : ∀ x : Disk k, (x : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1 →
      φ₀ x ∘L coordinateInclusion k q = f₀.deriv x) :
    IsWeakHomotopyEquivalence (pullbackSnd (derivativeMap f₀) (columnRestriction hkq h₀)) :=
  isWeakHomotopyEquivalence_pullbackSnd (isSerreFibration_columnRestriction hkq h₀)
    (isWeakHomotopyEquivalence_derivativeMap hkn f₀)

end Stiefel

section Boundary

variable {k q n : ℕ}

abbrev QFrameDisk (k q n : ℕ) := {φ : C(Disk k, 𝔼 q →L[ℝ] 𝔼 n) // ∀ x, Injective (φ x)}

abbrev QFrameSphere (k q n : ℕ) := {ψ : C(Sphere k, 𝔼 q →L[ℝ] 𝔼 n) // ∀ x, Injective (ψ x)}

abbrev TransversalDisk (k q n : ℕ) := {y : DiskImm k n × QFrameDisk k q n //
  ∀ x : Disk k, y.2.1 x ∘L coordinateInclusion k q = y.1.deriv x}

abbrev TransversalSphere (k q n : ℕ) := {y : BoundaryData k n × QFrameSphere k q n //
  ∀ x : Sphere k, y.2.1 x ∘L coordinateInclusion k q = boundaryDerivative y.1 x}

def transversalRestriction : C(TransversalDisk k q n, TransversalSphere k q n) := by
  refine ⟨fun y => ⟨(boundaryMap k n y.1.1,
    ⟨y.1.2.1.comp sphereToDisk, fun _ => y.1.2.2 _⟩), fun x => ?_⟩, ?_⟩
  · change y.1.2.1 (sphereToDisk x) ∘L coordinateInclusion k q =
      boundaryDerivative y.1.1.boundaryData x
    rw [y.2, boundaryDerivative_boundaryData]
  · refine Continuous.subtype_mk (((boundaryMap k n).continuous.comp
      (continuous_fst.comp continuous_subtype_val)).prodMk (Continuous.subtype_mk ?_ _)) _
    exact (ContinuousMap.continuous_precomp sphereToDisk).comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))

theorem isSerreFibration_transversalRestriction (hkn : k < n) :
    IsSerreFibration (transversalRestriction (k := k) (q := q) (n := n)) := by
  intro m g H h
  have hH1 : Continuous fun z => (H z).1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp H.continuous)
  have hg1 : Continuous fun c => (g c).1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp g.continuous)
  obtain ⟨K, hK, hK0⟩ := isSerreFibration_boundaryMap hkn m ⟨_, hg1⟩ ⟨_, hH1⟩ fun c => by
    change (H (c, 0)).1.1 = _
    rw [h c]
    rfl
  set D : (Fin m → I) × I × Disk k → 𝔼 k →L[ℝ] 𝔼 n := fun w => (K (w.1, w.2.1)).deriv w.2.2
    with hD
  have hDc : Continuous D :=
    DiskImm.continuous_deriv.comp ((K.continuous.comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd))
  have hDi : ∀ w, Injective (D w) := fun w => (K (w.1, w.2.1)).injective_deriv _
  have ha : Continuous fun w : (Fin m → I) × Disk k => (g w.1).1.2.1 w.2 :=
    (continuous_subtype_val.comp (continuous_snd.comp
      (continuous_subtype_val.comp (g.continuous.comp continuous_fst)))).eval continuous_snd
  have hb : Continuous fun w : (Fin m → I) × I × Sphere k => (H (w.1, w.2.1)).1.2.1 w.2.2 :=
    (continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp
      (H.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))))).eval
        (continuous_snd.comp continuous_snd)
  obtain ⟨r, hr, hfix⟩ := exists_cylinderRetraction (k := k)
  obtain ⟨G, hGQ, hG0, hG1⟩ := exists_glue_cylinder r hr hfix ⟨_, ha⟩ ⟨_, hb⟩
    (fun c x => by
      change (H (c, 0)).1.2.1 x = (g c).1.2.1 (sphereToDisk x)
      rw [h c]
      rfl)
    (fun c p (A : 𝔼 q →L[ℝ] 𝔼 n) => Injective A ∧ A ∘L coordinateInclusion k q = D (c, p))
    (fun c x => ⟨(g c).1.2.2 x, by
      change (g c).1.2.1 x ∘L coordinateInclusion k q = (K (c, 0)).deriv x
      rw [hK0 c]
      exact (g c).2 x⟩)
    (fun c t x => ⟨(H (c, t)).1.2.2 x, by
      change (H (c, t)).1.2.1 x ∘L coordinateInclusion k q = (K (c, t)).deriv (sphereToDisk x)
      have h1 : (K (c, t)).boundaryData = (H (c, t)).1.1 := hK (c, t)
      rw [(H (c, t)).2 x, ← boundaryDerivative_boundaryData, h1]⟩)
  set P : (((Fin m → I) × I × Disk k) × I) → I × Disk k := fun w =>
    (segment (r w.1.2).1 w.1.2.1 w.2,
      ⟨(1 - (w.2 : ℝ)) • ((r w.1.2).2 : 𝔼 k) + (w.2 : ℝ) • (w.1.2.2 : 𝔼 k),
        convex_closedBall (0 : 𝔼 k) 1 (r w.1.2).2.2 w.1.2.2.2 (sub_nonneg.2 w.2.2.2) w.2.2.1
          (sub_add_cancel 1 _)⟩) with hP
  have hrc : Continuous fun w : (((Fin m → I) × I × Disk k) × I) => r w.1.2 :=
    r.continuous.comp (continuous_snd.comp continuous_fst)
  have hPc : Continuous P := by
    have hs : Continuous fun w : (((Fin m → I) × I × Disk k) × I) => (w.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    refine (continuous_segment.comp ((continuous_fst.comp hrc).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
        continuous_snd))).prodMk (Continuous.subtype_mk ?_ _)
    exact ((continuous_const.sub hs).smul (continuous_subtype_val.comp
      (continuous_snd.comp hrc))).add (hs.smul (continuous_subtype_val.comp
        (continuous_snd.comp (continuous_snd.comp continuous_fst))))
  have hP0 : ∀ w, P (w, 0) = r w.2 := by
    intro w
    refine Prod.ext (segment_zero _ _) (Subtype.ext ?_)
    change (1 - ((0 : I) : ℝ)) • ((r w.2).2 : 𝔼 k) + ((0 : I) : ℝ) • (w.2.2 : 𝔼 k) = (r w.2).2
    rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
  have hP1 : ∀ w, P (w, 1) = w.2 := by
    intro w
    refine Prod.ext (segment_one _ _) (Subtype.ext ?_)
    change (1 - ((1 : I) : ℝ)) • ((r w.2).2 : 𝔼 k) + ((1 : I) : ℝ) • (w.2.2 : 𝔼 k) = w.2.2
    rw [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
  have hPfix : ∀ w, r w.2 = w.2 → ∀ s, P (w, s) = w.2 := by
    intro w hw s
    refine Prod.ext ?_ (Subtype.ext ?_)
    · change segment (r w.2).1 w.2.1 s = w.2.1
      rw [hw, segment_self]
    · change (1 - (s : ℝ)) • ((r w.2).2 : 𝔼 k) + (s : ℝ) • (w.2.2 : 𝔼 k) = w.2.2
      rw [hw, ← add_smul, sub_add_cancel, one_smul]
  obtain ⟨U, hUc, hUi, hUA, -, hUconst⟩ := exists_frameTransport
    (fun w : ((Fin m → I) × I × Disk k) × I => D (w.1.1, P w))
    (hDc.comp ((continuous_fst.comp continuous_fst).prodMk hPc)) fun _ => hDi _
  set F : (Fin m → I) × I × Disk k → 𝔼 q →L[ℝ] 𝔼 n := fun w => U (w, 1) ∘L G w with hF
  have hFc : Continuous F :=
    (hUc.comp (continuous_id.prodMk continuous_const)).clm_comp G.continuous
  have hFι : ∀ w, F w ∘L coordinateInclusion k q = D w := by
    intro w
    change (U (w, 1) ∘L G w) ∘L coordinateInclusion k q = D w
    have h2 : G w ∘L coordinateInclusion k q = D (w.1, P (w, 0)) := by
      rw [hP0]
      exact (hGQ w.1 w.2).2
    rw [ContinuousLinearMap.comp_assoc, h2, hUA, hP1]
  have hFi : ∀ w, Injective (F w) := fun w => (hUi _).comp (hGQ w.1 w.2).1
  have hFfix : ∀ w : (Fin m → I) × I × Disk k, r w.2 = w.2 → F w = G w := by
    intro w hw
    have hU1 : U (w, 1) = ContinuousLinearMap.id ℝ (𝔼 n) := by
      refine hUconst w 1 fun a => ?_
      change D (w.1, P (w, a)) = D (w.1, P (w, 0))
      rw [hPfix w hw, hPfix w hw]
    change U (w, 1) ∘L G w = G w
    rw [hU1, ContinuousLinearMap.id_comp]
  let Fc : C((Fin m → I) × I, C(Disk k, 𝔼 q →L[ℝ] 𝔼 n)) :=
    ContinuousMap.curry ⟨fun w => F (w.1.1, w.1.2, w.2), hFc.comp
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩
  refine ⟨⟨fun z => ⟨(K z, ⟨Fc z, fun x => hFi (z.1, z.2, x)⟩), fun x => hFι (z.1, z.2, x)⟩,
    Continuous.subtype_mk (K.continuous.prodMk (Fc.continuous.subtype_mk _)) _⟩,
    fun z => ?_, fun c => ?_⟩
  · refine Subtype.ext (Prod.ext (hK z) (Subtype.ext (ContinuousMap.ext fun x => ?_)))
    change F (z.1, z.2, sphereToDisk x) = (H z).1.2.1 x
    rw [hFfix (z.1, z.2, sphereToDisk x) (hfix _ (Or.inr x.2))]
    exact hG1 z.1 z.2 x
  · refine Subtype.ext (Prod.ext (hK0 c) (Subtype.ext (ContinuousMap.ext fun x => ?_)))
    change F (c, 0, x) = (g c).1.2.1 x
    rw [hFfix (c, 0, x) (hfix _ (Or.inl rfl))]
    exact hG0 c x

end Boundary

end Novikov.WallSurgery
