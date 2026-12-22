module

public import Novikov.SerreClass.Fibration
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Basic

@[expose] public section

noncomputable section

namespace Novikov.Serre

variable {R : Type} [CommRing R]

universe u v

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]

def vertexPoint {n : ℕ} (σ : Fin n → Bool) : Fin n → unitInterval := fun i => endPoint (σ i)

def IsBased (x : X) {n : ℕ} (u : Cube X n) : Prop := ∀ σ : Fin n → Bool, u (vertexPoint σ) = x

theorem faceInclusion_vertexPoint {n : ℕ} (i : Fin (n + 1)) (ε : Bool) (σ : Fin n → Bool) :
    faceInclusion i ε (vertexPoint σ) = vertexPoint (Fin.insertNth (α := fun _ => Bool) i ε σ) := by
  funext k
  rw [faceInclusion_apply]
  induction k using Fin.succAboveCases i with
  | x => simp [vertexPoint]
  | p k => simp [vertexPoint]

theorem IsBased.face {x : X} {n : ℕ} {u : Cube X (n + 1)} (h : IsBased x u) (i : Fin (n + 1))
    (ε : Bool) : IsBased x (face i ε u) := by
  intro σ
  change u (faceInclusion i ε (vertexPoint σ)) = x
  rw [faceInclusion_vertexPoint]
  exact h _

theorem IsBased.degen {x : X} {n : ℕ} {u : Cube X n} (h : IsBased x u) : IsBased x (degen u) :=
  fun σ => h fun i => σ i.castSucc

theorem isBased_const (x : X) (n : ℕ) : IsBased x (ContinuousMap.const (Fin n → unitInterval) x) :=
  fun _ => rfl

theorem IsBased.comp {x : X} {n : ℕ} {u : Cube X n} (h : IsBased x u) (f : C(X, Y)) :
    IsBased (f x) (f.comp u) :=
  fun σ => congrArg f (h σ)

def basedChains (R : Type) [CommRing R] (x : X) (n : ℕ) : Submodule R (NChains R X n) :=
  Submodule.span R (cube '' {u : Cube X n | IsBased x u})

theorem cube_mem_basedChains {x : X} {n : ℕ} {u : Cube X n} (h : IsBased x u) :
    cube u ∈ basedChains R x n :=
  Submodule.subset_span ⟨u, h, rfl⟩

theorem basedChains_induction {x : X} {n : ℕ} {M : Submodule R (NChains R X n)}
    (h : ∀ u : Cube X n, IsBased x u → cube u ∈ M) : basedChains R x n ≤ M :=
  Submodule.span_le.mpr fun _ ⟨u, hu, e⟩ => e ▸ h u hu

theorem boundary_mem_basedChains {x : X} {n : ℕ} {c : NChains R X (n + 1)}
    (h : c ∈ basedChains R x (n + 1)) : boundary R X n c ∈ basedChains R x n := by
  refine basedChains_induction (M := (basedChains R x n).comap (boundary R X n)) (fun u hu => ?_) h
  rw [Submodule.mem_comap, boundary_cube, cubeBoundary_eq_sum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.sub_mem _ (cube_mem_basedChains (hu.face _ _))
      (cube_mem_basedChains (hu.face _ _)))

theorem pushChains_mem_basedChains {x : X} {n : ℕ} (f : C(X, Y)) {c : NChains R X n}
    (h : c ∈ basedChains R x n) : pushChains f n c ∈ basedChains R (f x) n := by
  refine basedChains_induction (M := (basedChains R (f x) n).comap (pushChains f n))
    (fun u hu => ?_) h
  rw [Submodule.mem_comap, pushChains_cube]
  exact cube_mem_basedChains (hu.comp f)

def topCube {n : ℕ} (H : C((Fin n → unitInterval) × (Fin 1 → unitInterval), X)) : Cube X n :=
  H.comp ⟨fun a => (a, fun _ => 1), continuous_id.prodMk continuous_const⟩

structure Reduction (X : Type u) [TopologicalSpace X] where
  P : ∀ n, Cube X n → Prop
  face : ∀ {n : ℕ} {u : Cube X (n + 1)}, P (n + 1) u → ∀ i ε, P n (Novikov.Serre.face i ε u)
  degen : ∀ {n : ℕ} {u : Cube X n}, P n u → P (n + 1) (Novikov.Serre.degen u)
  point : ∀ u : Cube X 0, ∃ H : C((Fin 0 → unitInterval) × (Fin 1 → unitInterval), X),
    (∀ a, H (a, fun _ => 0) = u a) ∧ P 0 (topCube H)
  compress : ∀ {n : ℕ} (H : C((Fin (n + 1) → unitInterval) × (Fin 1 → unitInterval), X)),
    (∀ i ε, P n (Novikov.Serre.face i ε (topCube H))) →
    ∃ H' : C((Fin (n + 1) → unitInterval) × (Fin 1 → unitInterval), X),
      (∀ a, H' (a, fun _ => 0) = H (a, fun _ => 0)) ∧
      (∀ i ε a t, H' (faceInclusion i ε a, t) = H (faceInclusion i ε a, t)) ∧
      P (n + 1) (topCube H')

structure Deformation (Rd : Reduction X) {n : ℕ} (u : Cube X n) where
  map : C((Fin n → unitInterval) × (Fin 1 → unitInterval), X)
  zero : ∀ a, map (a, fun _ => 0) = u a
  good : Rd.P n (topCube map)

def Deformation.final {Rd : Reduction X} {n : ℕ} {u : Cube X n} (D : Deformation Rd u) : Cube X n :=
  topCube D.map

def Deformation.face {Rd : Reduction X} {n : ℕ} {u : Cube X (n + 1)} (D : Deformation Rd u)
    (i : Fin (n + 1)) (ε : Bool) : Deformation Rd (face i ε u) where
  map := D.map.comp ((faceInclusion i ε).prodMap (ContinuousMap.id _))
  zero a := D.zero (faceInclusion i ε a)
  good := Rd.face D.good i ε

def Deformation.degen {Rd : Reduction X} {n : ℕ} {u : Cube X n} (D : Deformation Rd u) :
    Deformation Rd (degen u) where
  map := D.map.comp ((initMap n).prodMap (ContinuousMap.id _))
  zero a := D.zero (Fin.init a)
  good := Rd.degen D.good

def Deformation.constant (Rd : Reduction X) {n : ℕ} {u : Cube X n} (h : Rd.P n u) :
    Deformation Rd u where
  map := u.comp ContinuousMap.fst
  zero _ := rfl
  good := h

theorem faceInclusion_removeNth {n : ℕ} (j : Fin (n + 1)) (ε : Bool) (a : Fin (n + 1) → unitInterval)
    (h : a j = endPoint ε) : faceInclusion j ε (j.removeNth a) = a := by
  rw [faceInclusion_apply, ← h]
  exact Fin.insertNth_self_removeNth j a

theorem removeNth_faceInclusion {n : ℕ} (j : Fin (n + 1)) (ε : Bool) (a : Fin n → unitInterval) :
    j.removeNth (faceInclusion j ε a) = a :=
  Fin.removeNth_insertNth _ _ _

theorem endPoint_injective : Function.Injective endPoint := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd (congrArg Subtype.val h) (by norm_num [endPoint])

structure DeformationStage (Rd : Reduction X) (n : ℕ) where
  low : ∀ u : Cube X n, Deformation Rd u
  high : ∀ u : Cube X (n + 1), Deformation Rd u
  compat : ∀ (u : Cube X (n + 1)) (i : Fin (n + 1)) (ε : Bool),
    ((high u).face i ε).map = (low (face i ε u)).map
  fixed : ∀ u : Cube X (n + 1), Rd.P (n + 1) u → (high u).map = u.comp ContinuousMap.fst
  degenerate : ∀ v : Cube X n, (high (degen v)).map = (low v).degen.map

theorem exists_boxExtension {n : ℕ} (u : Cube X (n + 1))
    (G : Fin (n + 1) → Bool → C((Fin n → unitInterval) × (Fin 1 → unitInterval), X))
    (G0 : ∀ j ε a, G j ε (a, fun _ => 0) = face j ε u a)
    (Gc : ∀ (j j' : Fin (n + 1)) (ε ε' : Bool) (a : Fin (n + 1) → unitInterval)
      (t : Fin 1 → unitInterval), a j = endPoint ε → a j' = endPoint ε' →
      G j ε (j.removeNth a, t) = G j' ε' (j'.removeNth a, t)) :
    ∃ H : C((Fin (n + 1) → unitInterval) × (Fin 1 → unitInterval), X),
      (∀ a, H (a, fun _ => 0) = u a) ∧
      ∀ j ε a t, H (faceInclusion j ε a, t) = G j ε (a, t) := by
  classical
  let g : (Fin 1 → unitInterval) × (Fin (n + 1) → unitInterval) → X := fun z =>
    if h : ∃ q : Fin (n + 1) × Bool, z.2 q.1 = endPoint q.2 then
      G h.choose.1 h.choose.2 (h.choose.1.removeNth z.2, z.1)
    else u z.2
  have gface : ∀ (z) (j : Fin (n + 1)) (ε : Bool), z.2 j = endPoint ε →
      g z = G j ε (j.removeNth z.2, z.1) := by
    intro z j ε h
    have hex : ∃ q : Fin (n + 1) × Bool, z.2 q.1 = endPoint q.2 := ⟨(j, ε), h⟩
    simp only [g, dite_eq_left hex]
    exact Gc _ _ _ _ _ _ hex.choose_spec h
  have g0 : ∀ z, z.1 = 0 → g z = u z.2 := by
    intro z hz
    by_cases hex : ∃ q : Fin (n + 1) × Bool, z.2 q.1 = endPoint q.2
    · obtain ⟨⟨j, ε⟩, h⟩ := hex
      rw [gface z j ε h, hz]
      refine (G0 j ε _).trans ?_
      exact congrArg u (faceInclusion_removeNth j ε z.2 h)
    · simp only [g, dite_eq_right hex]
  have gc : ContinuousOn g (boxSet 1 (n + 1)) := by
    let S : Option (Fin (n + 1) × Bool) → Set ((Fin 1 → unitInterval) × (Fin (n + 1) → unitInterval))
      | none => {z | z.1 = 0}
      | some q => {z | z.2 q.1 = endPoint q.2}
    have Sc : ∀ q, IsClosed (S q) := by
      rintro (_ | q)
      · exact isClosed_eq continuous_fst continuous_const
      · exact isClosed_eq ((continuous_apply q.1).comp continuous_snd) continuous_const
    have gS : ∀ q, ContinuousOn g (S q) := by
      rintro (_ | ⟨j, ε⟩)
      · exact (u.continuous.comp continuous_snd).continuousOn.congr fun z hz => g0 z hz
      · have c : Continuous fun z : (Fin 1 → unitInterval) × (Fin (n + 1) → unitInterval) =>
            G j ε (j.removeNth z.2, z.1) :=
          (G j ε).continuous.comp ((continuous_pi fun k =>
            (continuous_apply (j.succAbove k)).comp continuous_snd).prodMk continuous_fst)
        exact c.continuousOn.congr fun z hz => gface z j ε hz
    have sub : boxSet 1 (n + 1) ⊆ ⋃ q, S q := by
      rintro z (h | ⟨j, h | h⟩)
      · exact Set.mem_iUnion.mpr ⟨none, h⟩
      · exact Set.mem_iUnion.mpr ⟨some (j, false), h⟩
      · exact Set.mem_iUnion.mpr ⟨some (j, true), h⟩
    exact ((locallyFinite_of_finite S).continuousOn_iUnion Sc gS).mono sub
  obtain ⟨ρ, h1, h2⟩ := exists_boxRetraction 1 (n + 1)
  let H0 : C((Fin 1 → unitInterval) × (Fin (n + 1) → unitInterval), X) :=
    ⟨fun z => g (ρ z), gc.comp_continuous ρ.continuous h1⟩
  refine ⟨H0.comp ContinuousMap.prodSwap, fun a => ?_, fun j ε a t => ?_⟩
  · change g (ρ (fun _ => 0, a)) = u a
    rw [h2 _ (show (_ : Fin 1 → unitInterval) = 0 ∨ _ from Or.inl rfl)]
    exact g0 _ rfl
  · change g (ρ (t, faceInclusion j ε a)) = G j ε (a, t)
    have hf : faceInclusion j ε a j = endPoint ε := by
      rw [faceInclusion_apply, Fin.insertNth_apply_same]
    have mem : (t, faceInclusion j ε a) ∈ boxSet 1 (n + 1) := by
      refine Or.inr ⟨j, ?_⟩
      cases ε
      · exact Or.inl hf
      · exact Or.inr hf
    rw [h2 _ mem, gface _ j ε hf, removeNth_faceInclusion]

theorem exists_deformationStage_zero (Rd : Reduction X) : Nonempty (DeformationStage Rd 0) := by
  classical
  have low : ∀ u : Cube X 0, ∃ D : Deformation Rd u,
      Rd.P 0 u → D.map = u.comp ContinuousMap.fst := by
    intro u
    by_cases h : Rd.P 0 u
    · exact ⟨Deformation.constant Rd h, fun _ => rfl⟩
    · obtain ⟨H, H0, HP⟩ := Rd.point u
      exact ⟨⟨H, H0, HP⟩, fun h' => absurd h' h⟩
  choose D0 D0b using low
  have high : ∀ u : Cube X 1, ∃ D : Deformation Rd u,
      (∀ (i : Fin 1) (ε : Bool), (D.face i ε).map = (D0 (face i ε u)).map) ∧
      (Rd.P 1 u → D.map = u.comp ContinuousMap.fst) ∧
      (∀ v : Cube X 0, u = degen v → D.map = (D0 v).degen.map) := by
    intro u
    by_cases hb : Rd.P 1 u
    · refine ⟨Deformation.constant Rd hb, fun i ε => ?_, fun _ => rfl, fun v e => ?_⟩
      · rw [D0b _ (Rd.face hb i ε)]
        rfl
      · subst e
        have hv : Rd.P 0 v := by
          have := Rd.face hb (Fin.last 0) false
          rwa [face_last_degen] at this
        change (degen v).comp ContinuousMap.fst = (D0 v).map.comp _
        rw [D0b v hv]
        rfl
    by_cases hd : u = degen (face (Fin.last 0) false u)
    · generalize hv : face (Fin.last 0) false u = v at hd
      subst hd
      refine ⟨(D0 v).degen, fun i ε => ?_, fun h => absurd h hb, fun v' e => ?_⟩
      · obtain rfl : i = Fin.last 0 := Subsingleton.elim _ _
        refine Eq.trans ?_ (congrArg (fun q => (D0 q).map) (face_last_degen ε v)).symm
        refine ContinuousMap.ext fun z => ?_
        change (D0 v).map (Fin.init (faceInclusion (Fin.last 0) ε z.1), z.2) = (D0 v).map z
        refine congrArg (D0 v).map (Prod.ext (Subsingleton.elim _ _) rfl)
      · have : v = v' := by
          have := congrArg (face (Fin.last 0) false) e
          rwa [face_last_degen, face_last_degen] at this
        rw [this]
    · obtain ⟨H, H0, Hf⟩ := exists_boxExtension u (fun j ε => (D0 (face j ε u)).map)
        (fun j ε a => (D0 _).zero a) (fun j j' ε ε' a t h h' => by
          obtain rfl : j = j' := Fin.ext (by omega)
          obtain rfl : ε = ε' := endPoint_injective (h.symm.trans h')
          rfl)
      have topface : ∀ (i : Fin 1) (ε : Bool), Novikov.Serre.face i ε (topCube H) =
          topCube (D0 (face i ε u)).map := fun i ε =>
        ContinuousMap.ext fun a => Hf i ε a _
      obtain ⟨H', H'0, H'f, H'P⟩ := Rd.compress H fun i ε => by
        rw [topface]
        exact (D0 _).good
      refine ⟨⟨H', fun a => (H'0 a).trans (H0 a), H'P⟩,
        fun i ε => ContinuousMap.ext fun z => (H'f i ε z.1 z.2).trans (Hf i ε z.1 z.2),
        fun h => absurd h hb, fun v e => absurd ?_ hd⟩
      subst e
      rw [face_last_degen]
  choose D1 h1 h2 h3 using high
  exact ⟨⟨D0, D1, h1, h2, fun v => h3 _ v rfl⟩⟩

theorem exists_deformationStage_succ (Rd : Reduction X) {n : ℕ} (S : DeformationStage Rd n) :
    ∃ T : DeformationStage Rd (n + 1), T.low = S.high := by
  classical
  have high : ∀ u : Cube X (n + 2), ∃ D : Deformation Rd u,
      (∀ (i : Fin (n + 2)) (ε : Bool), (D.face i ε).map = (S.high (face i ε u)).map) ∧
      (Rd.P (n + 2) u → D.map = u.comp ContinuousMap.fst) ∧
      (∀ v : Cube X (n + 1), u = degen v → D.map = (S.high v).degen.map) := by
    intro u
    by_cases hb : Rd.P (n + 2) u
    · refine ⟨Deformation.constant Rd hb, fun i ε => ?_, fun _ => rfl, fun v e => ?_⟩
      · rw [S.fixed _ (Rd.face hb i ε)]
        rfl
      · subst e
        have hv : Rd.P (n + 1) v := by
          have := Rd.face hb (Fin.last (n + 1)) false
          rwa [face_last_degen] at this
        change (degen v).comp ContinuousMap.fst = (S.high v).map.comp _
        rw [S.fixed v hv]
        rfl
    by_cases hd : u = degen (face (Fin.last (n + 1)) false u)
    · generalize hv : face (Fin.last (n + 1)) false u = v at hd
      subst hd
      refine ⟨(S.high v).degen, fun i ε => ?_, fun h => absurd h hb, fun v' e => ?_⟩
      · induction i using Fin.lastCases with
        | last =>
          refine Eq.trans ?_ (congrArg (fun q => (S.high q).map)
            (face_last_degen ε v)).symm
          refine ContinuousMap.ext fun z => ?_
          change (S.high v).map (Fin.init (faceInclusion (Fin.last (n + 1)) ε z.1), z.2) =
            (S.high v).map z
          have e : Fin.init (faceInclusion (Fin.last (n + 1)) ε z.1) = z.1 := by
            rw [faceInclusion_apply, Fin.insertNth_last', Fin.init_snoc]
          rw [e]
        | cast i =>
          refine Eq.trans ?_ ((congrArg (fun q => (S.high q).map)
            (face_castSucc_degen i ε v)).trans (S.degenerate (face i ε v))).symm
          refine ContinuousMap.ext fun z => ?_
          have e : Fin.init (faceInclusion i.castSucc ε z.1) = faceInclusion i ε (Fin.init z.1) :=
            congrArg (fun w : Cube (Fin (n + 1) → unitInterval) (n + 1) => w z.1)
              (face_castSucc_degen i ε (ContinuousMap.id (Fin (n + 1) → unitInterval)))
          change (S.high v).map (Fin.init (faceInclusion i.castSucc ε z.1), z.2) =
            (S.low (face i ε v)).map (Fin.init z.1, z.2)
          rw [e, ← S.compat]
          rfl
      · have : v = v' := by
          have := congrArg (face (Fin.last (n + 1)) false) e
          rwa [face_last_degen, face_last_degen] at this
        rw [this]
    · obtain ⟨H, H0, Hf⟩ := exists_boxExtension u (fun j ε => (S.high (face j ε u)).map)
        (fun j ε a => (S.high _).zero a) (by
          have key : ∀ (j i : Fin (n + 1)), j ≤ i → ∀ (ε ε' : Bool)
              (a : Fin (n + 2) → unitInterval) (t : Fin 1 → unitInterval),
              a j.castSucc = endPoint ε → a i.succ = endPoint ε' →
              (S.high (face j.castSucc ε u)).map (j.castSucc.removeNth a, t) =
                (S.high (face i.succ ε' u)).map (i.succ.removeNth a, t) := by
            intro j i hji ε ε' a t h h'
            let w : Fin n → unitInterval := j.removeNth (i.succ.removeNth a)
            have r1 : (i.succ.removeNth a) j = endPoint ε := by
              have : i.succ.succAbove j = j.castSucc :=
                Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr hji)
              change a (i.succ.succAbove j) = _
              rw [this, h]
            have e1 : i.succ.removeNth a = faceInclusion j ε w :=
              (faceInclusion_removeNth j ε _ r1).symm
            have e2 : a = faceInclusion i.succ ε' (faceInclusion j ε w) := by
              rw [← e1]
              exact (faceInclusion_removeNth i.succ ε' a h').symm
            have e3 : j.castSucc.removeNth a = faceInclusion i ε' w := by
              conv_lhs => rw [e2, faceInclusion_comm hji ε ε' w]
              exact removeNth_faceInclusion _ _ _
            rw [e1, e3]
            have c1 := congrArg (fun q => q (w, t)) (S.compat (face j.castSucc ε u) i ε')
            have c2 := congrArg (fun q => q (w, t)) (S.compat (face i.succ ε' u) j ε)
            change (S.high (face j.castSucc ε u)).map (faceInclusion i ε' w, t) =
              (S.low (face i ε' (face j.castSucc ε u))).map (w, t) at c1
            change (S.high (face i.succ ε' u)).map (faceInclusion j ε w, t) =
              (S.low (face j ε (face i.succ ε' u))).map (w, t) at c2
            rw [c1, c2, face_face hji]
          have lt : ∀ (j j' : Fin (n + 2)), j < j' → ∀ (ε ε' : Bool)
              (a : Fin (n + 2) → unitInterval) (t : Fin 1 → unitInterval),
              a j = endPoint ε → a j' = endPoint ε' →
              (S.high (face j ε u)).map (j.removeNth a, t) =
                (S.high (face j' ε' u)).map (j'.removeNth a, t) := by
            intro j j' hjj ε ε' a t h h'
            have hj : (j : ℕ) < n + 1 := by
              have := j'.isLt
              have : (j : ℕ) < j' := hjj
              omega
            have hj' : (j' : ℕ) - 1 < n + 1 := by have := j'.isLt; omega
            have e1 : (⟨j, hj⟩ : Fin (n + 1)).castSucc = j := Fin.ext rfl
            have e2 : (⟨j' - 1, hj'⟩ : Fin (n + 1)).succ = j' := by
              refine Fin.ext ?_
              have : (j : ℕ) < j' := hjj
              simp
              omega
            have hle : (⟨j, hj⟩ : Fin (n + 1)) ≤ ⟨j' - 1, hj'⟩ := by
              have : (j : ℕ) < j' := hjj
              change (j : ℕ) ≤ (j' : ℕ) - 1
              omega
            have := key _ _ hle ε ε' a t (by rw [e1]; exact h) (by rw [e2]; exact h')
            rwa [e1, e2] at this
          intro j j' ε ε' a t h h'
          rcases lt_trichotomy j j' with c | rfl | c
          · exact lt j j' c ε ε' a t h h'
          · obtain rfl : ε = ε' := endPoint_injective (h.symm.trans h')
            rfl
          · exact (lt j' j c ε' ε a t h' h).symm)
      have topface : ∀ (i : Fin (n + 2)) (ε : Bool), Novikov.Serre.face i ε (topCube H) =
          topCube (S.high (face i ε u)).map := fun i ε =>
        ContinuousMap.ext fun a => Hf i ε a _
      obtain ⟨H', H'0, H'f, H'P⟩ := Rd.compress H fun i ε => by
        rw [topface]
        exact (S.high _).good
      refine ⟨⟨H', fun a => (H'0 a).trans (H0 a), H'P⟩,
        fun i ε => ContinuousMap.ext fun z => (H'f i ε z.1 z.2).trans (Hf i ε z.1 z.2),
        fun h => absurd h hb, fun v e => absurd ?_ hd⟩
      subst e
      rw [face_last_degen]
  choose D h1 h2 h3 using high
  exact ⟨⟨S.high, D, h1, h2, fun v => h3 _ v rfl⟩, rfl⟩

theorem exists_deformations (Rd : Reduction X) :
    ∃ D : ∀ (n : ℕ) (u : Cube X n), Deformation Rd u,
      (∀ (n : ℕ) (u : Cube X (n + 1)) (i : Fin (n + 1)) (ε : Bool),
        ((D (n + 1) u).face i ε).map = (D n (face i ε u)).map) ∧
      (∀ (n : ℕ) (u : Cube X n), Rd.P n u → (D n u).map = u.comp ContinuousMap.fst) ∧
      (∀ (n : ℕ) (v : Cube X n), (D (n + 1) (degen v)).map = (D n v).degen.map) := by
  obtain ⟨S0⟩ := exists_deformationStage_zero Rd
  let seq : (n : ℕ) → DeformationStage Rd n := fun n =>
    Nat.rec S0 (fun n S => (exists_deformationStage_succ Rd S).choose) n
  have low_succ : ∀ n, (seq (n + 1)).low = (seq n).high := fun n =>
    (exists_deformationStage_succ Rd (seq n)).choose_spec
  refine ⟨fun n => (seq n).low, fun n u i ε => ?_, fun n u h => ?_, fun n v => ?_⟩
  · change (((seq (n + 1)).low u).face i ε).map = ((seq n).low (face i ε u)).map
    rw [low_succ]
    exact (seq n).compat u i ε
  · cases n with
    | zero =>
      refine ContinuousMap.ext fun z => ?_
      have c := congrArg (fun q => q (fun i => i.elim0, z.2))
        ((seq 0).compat (degen u) (Fin.last 0) false)
      have b := (seq 0).fixed (degen u) (Rd.degen h)
      change ((seq 0).high (degen u)).map (faceInclusion (Fin.last 0) false (fun i => i.elim0), z.2) =
        ((seq 0).low (face (Fin.last 0) false (degen u))).map (fun i => i.elim0, z.2) at c
      rw [face_last_degen, b] at c
      have e : z = (fun i => i.elim0, z.2) := Prod.ext (funext fun i => i.elim0) rfl
      rw [e]
      refine c.symm.trans ?_
      change u (Fin.init (faceInclusion (Fin.last 0) false fun i => i.elim0)) = u fun i => i.elim0
      exact congrArg u (funext fun i => i.elim0)
    | succ n =>
      change ((seq (n + 1)).low u).map = _
      rw [low_succ]
      exact (seq n).fixed u h
  · change ((seq (n + 1)).low (degen v)).map = ((seq n).low v).degen.map
    rw [low_succ]
    exact (seq n).degenerate v

def prismCube {Rd : Reduction X} {n : ℕ} {u : Cube X n} (D : Deformation Rd u) : Cube X (n + 1) :=
  D.map.comp ⟨fun t => (Fin.tail t, fun _ => t 0),
    (continuous_pi fun i => continuous_apply i.succ).prodMk
      (continuous_pi fun _ => continuous_apply 0)⟩

theorem face_zero_prismCube {Rd : Reduction X} {n : ℕ} {u : Cube X n} (D : Deformation Rd u) (ε : Bool)
    (a : Fin n → unitInterval) : face 0 ε (prismCube D) a = D.map (a, fun _ => endPoint ε) := by
  change D.map (Fin.tail (faceInclusion 0 ε a), fun _ => faceInclusion 0 ε a 0) = _
  rw [faceInclusion_apply, Fin.insertNth_zero', Fin.tail_cons, Fin.cons_zero]

theorem face_succ_prismCube {Rd : Reduction X} {n : ℕ} {u : Cube X (n + 1)} (D : Deformation Rd u)
    (i : Fin (n + 1)) (ε : Bool) : face i.succ ε (prismCube D) = prismCube (D.face i ε) := by
  refine ContinuousMap.ext fun t => ?_
  change D.map (Fin.tail (faceInclusion i.succ ε t), fun _ => faceInclusion i.succ ε t 0) =
    D.map (faceInclusion i ε (Fin.tail t), fun _ => t 0)
  have h : faceInclusion i.succ ε t = Fin.cons (t 0) (faceInclusion i ε (Fin.tail t)) := by
    conv_lhs => rw [← Fin.cons_self_tail t]
    rw [faceInclusion_apply, faceInclusion_apply, Fin.insertNth_succ_cons]
  rw [h, Fin.cons_zero, Fin.tail_cons]

def Reduction.chains (R : Type) [CommRing R] (Rd : Reduction X) (n : ℕ) : Submodule R (NChains R X n) :=
  Submodule.span R (cube '' {u : Cube X n | Rd.P n u})

theorem Reduction.cube_mem (Rd : Reduction X) {n : ℕ} {u : Cube X n} (h : Rd.P n u) :
    (cube u : NChains R X n) ∈ Rd.chains R n :=
  Submodule.subset_span ⟨u, h, rfl⟩

theorem Reduction.exists_retraction (Rd : Reduction X) :
    ∃ (r : ∀ n, NChains R X n →ₗ[R] NChains R X n) (P : ∀ n, NChains R X n →ₗ[R] NChains R X (n + 1)),
      (∀ n c, r n c ∈ Rd.chains R n) ∧ (∀ n, ∀ c ∈ Rd.chains R n, r n c = c) ∧
      (∀ c, boundary R X 0 (P 0 c) = c - r 0 c) ∧
      (∀ n c, boundary R X (n + 1) (P (n + 1) c) = c - r (n + 1) c - P n (boundary R X n c)) := by
  obtain ⟨D, compat, fixed, degenerate⟩ := exists_deformations Rd
  have finalDegen : ∀ (n : ℕ) (u : Cube X n), Degenerate u → Degenerate (D n u).final := by
    intro n u hu
    cases n with
    | zero => exact hu.elim
    | succ n =>
      obtain ⟨v, rfl⟩ := hu
      refine ⟨(D n v).final, ContinuousMap.ext fun a => ?_⟩
      exact congrArg (fun q => q (a, fun _ => 1)) (degenerate n v)
  have prismDegen : ∀ (n : ℕ) (u : Cube X n), Degenerate u → Degenerate (prismCube (D n u)) := by
    intro n u hu
    cases n with
    | zero => exact hu.elim
    | succ n =>
      obtain ⟨v, rfl⟩ := hu
      refine ⟨prismCube (D n v), ContinuousMap.ext fun t => ?_⟩
      exact congrArg (fun q => q (Fin.tail t, fun _ => t 0)) (degenerate n v)
  let r : ∀ n, NChains R X n →ₗ[R] NChains R X n := fun n =>
    NChains.lift (fun u => cube (D n u).final) fun u hu => cube_degenerate (finalDegen n u hu)
  let P : ∀ n, NChains R X n →ₗ[R] NChains R X (n + 1) := fun n =>
    NChains.lift (fun u => cube (prismCube (D n u))) fun u hu => cube_degenerate (prismDegen n u hu)
  have f0 : ∀ (n : ℕ) (u : Cube X n), Novikov.Serre.face 0 false (prismCube (D n u)) = u := by
    intro n u
    refine ContinuousMap.ext fun a => ?_
    rw [face_zero_prismCube]
    exact (D n u).zero a
  have f1 : ∀ (n : ℕ) (u : Cube X n), Novikov.Serre.face 0 true (prismCube (D n u)) = (D n u).final := by
    intro n u
    refine ContinuousMap.ext fun a => ?_
    rw [face_zero_prismCube]
    rfl
  refine ⟨r, P, fun n c => ?_, fun n c hc => ?_, fun c => ?_, fun n c => ?_⟩
  · have : (⊤ : Submodule R (NChains R X n)) ≤ (Rd.chains R n).comap (r n) := by
      intro c _
      have h : (Rd.chains R n).mkQ.comp (r n) = 0 := by
        refine NChains.hom_ext fun u => ?_
        rw [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        simp only [r, NChains.lift_cube]
        exact Rd.cube_mem (D n u).good
      exact (Submodule.Quotient.mk_eq_zero (Rd.chains R n)).mp (LinearMap.congr_fun h c)
    exact this Submodule.mem_top
  · have key : Rd.chains R n ≤ LinearMap.eqLocus (r n) LinearMap.id := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨u, hu, rfl⟩
      change r n (cube u) = cube u
      simp only [r, NChains.lift_cube]
      refine congrArg cube (ContinuousMap.ext fun a => ?_)
      exact congrArg (fun q => q (a, fun _ => 1)) (fixed n u hu)
    exact key hc
  · have h : (boundary R X 0).comp (P 0) = LinearMap.id - r 0 := by
      refine NChains.hom_ext fun u => ?_
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, P, r,
        NChains.lift_cube, boundary_cube]
      rw [cubeBoundary_eq_sum, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul, f0, f1]
    exact LinearMap.congr_fun h c
  · have h : (boundary R X (n + 1)).comp (P (n + 1)) =
        LinearMap.id - r (n + 1) - (P n).comp (boundary R X n) := by
      refine NChains.hom_ext fun u => ?_
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, P, r,
        NChains.lift_cube, boundary_cube]
      rw [cubeBoundary_eq_sum, cubeBoundary_eq_sum, Fin.sum_univ_succ, Fin.val_zero, pow_zero,
        one_smul, f0, f1, map_sum, sub_eq_add_neg (cube u - _), ← Finset.sum_neg_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      have e : ∀ ε, Novikov.Serre.face i.succ ε (prismCube (D (n + 1) u)) = prismCube (D n (Novikov.Serre.face i ε u)) := by
        intro ε
        rw [face_succ_prismCube]
        refine ContinuousMap.ext fun t => ?_
        exact congrArg (fun q => q (Fin.tail t, fun _ => t 0)) (compat n u i ε)
      rw [e, e, map_smul, map_sub, NChains.lift_cube, NChains.lift_cube, Fin.val_succ, pow_succ,
        mul_neg_one, neg_smul]
    exact LinearMap.congr_fun h c

def basedReduction [PathConnectedSpace X] (x : X) : Reduction X where
  P _ u := IsBased x u
  face h i ε := h.face i ε
  degen h := h.degen
  point u := by
    let γ := PathConnectedSpace.somePath (u fun i => i.elim0) x
    refine ⟨γ.toContinuousMap.comp ⟨fun z => z.2 0, (continuous_apply 0).comp continuous_snd⟩,
      fun a => γ.source.trans (congrArg u (funext fun i => i.elim0)), fun _ => γ.target⟩
  compress {n} H h := by
    refine ⟨H, fun _ => rfl, fun _ _ _ _ => rfl, fun σ => ?_⟩
    have e : vertexPoint σ =
        faceInclusion 0 (σ 0) (vertexPoint fun i : Fin n => σ i.succ) := by
      rw [faceInclusion_vertexPoint]
      refine congrArg vertexPoint ?_
      rw [Fin.insertNth_zero']
      exact (Fin.cons_self_tail σ).symm
    rw [e]
    exact h 0 (σ 0) _

theorem exists_basedRetraction [PathConnectedSpace X] (x : X) :
    ∃ (r : ∀ n, NChains R X n →ₗ[R] NChains R X n) (P : ∀ n, NChains R X n →ₗ[R] NChains R X (n + 1)),
      (∀ n c, r n c ∈ basedChains R x n) ∧ (∀ n, ∀ c ∈ basedChains R x n, r n c = c) ∧
      (∀ c, boundary R X 0 (P 0 c) = c - r 0 c) ∧
      (∀ n c, boundary R X (n + 1) (P (n + 1) c) = c - r (n + 1) c - P n (boundary R X n c)) :=
  (basedReduction x).exists_retraction

theorem exists_based_cycle [PathConnectedSpace X] (x : X) (n : ℕ) (c : NChains R X (n + 1))
    (hc : boundary R X n c = 0) :
    ∃ c' ∈ basedChains R x (n + 1), boundary R X n c' = 0 ∧
      ∃ b : NChains R X (n + 2), c - c' = boundary R X (n + 1) b := by
  obtain ⟨r, P, h1, _, _, h4⟩ := exists_basedRetraction (R := R) x
  have e : c - r (n + 1) c = boundary R X (n + 1) (P (n + 1) c) := by
    rw [h4, hc, map_zero, sub_zero]
  refine ⟨r (n + 1) c, h1 _ _, ?_, P (n + 1) c, e⟩
  have := congrArg (boundary R X n) e
  rw [map_sub, hc, zero_sub] at this
  have z : boundary R X n (boundary R X (n + 1) (P (n + 1) c)) = 0 :=
    LinearMap.congr_fun (boundary_boundary n) _
  rw [z, neg_eq_zero] at this
  exact this

theorem exists_based_boundary [PathConnectedSpace X] (x : X) (n : ℕ) (c : NChains R X n)
    (hc : c ∈ basedChains R x n) (b : NChains R X (n + 1)) (hb : boundary R X n b = c) :
    ∃ b' ∈ basedChains R x (n + 1), boundary R X n b' = c := by
  obtain ⟨r, P, h1, h2, h3, h4⟩ := exists_basedRetraction (R := R) x
  have comm : ∀ b : NChains R X (n + 1), boundary R X n (r (n + 1) b) = r n (boundary R X n b) := by
    intro b
    have zz : ∀ y, boundary R X n (boundary R X (n + 1) y) = 0 := fun y =>
      LinearMap.congr_fun (boundary_boundary n) y
    have e1 : r (n + 1) b = b - P n (boundary R X n b) - boundary R X (n + 1) (P (n + 1) b) := by
      rw [h4]
      abel
    rw [e1, map_sub, map_sub, zz, sub_zero]
    cases n with
    | zero => rw [h3, sub_sub_cancel]
    | succ n =>
      rw [h4]
      have : boundary R X n (boundary R X (n + 1) b) = 0 :=
        LinearMap.congr_fun (boundary_boundary n) b
      rw [this, map_zero, sub_zero, sub_sub_cancel]
  refine ⟨r (n + 1) b, h1 _ _, ?_⟩
  rw [comm, hb, h2 n c hc]

end Novikov.Serre
