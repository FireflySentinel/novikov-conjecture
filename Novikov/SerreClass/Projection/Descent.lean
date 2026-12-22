module

public import Novikov.SerreClass.Projection.Free

@[expose] public section

noncomputable section

open Set Function
open scoped unitInterval Topology Topology.Homotopy

namespace Novikov.Serre

structure SphereModel (n : ℕ) (S : Type*) [TopologicalSpace S] where
  map : C(Fin (n+1) → I, S)
  surj : Surjective map
  fib : ∀ y y', map y = map y' →
    y = y' ∨ y ∈ Cube.boundary (Fin (n+1)) ∧ y' ∈ Cube.boundary (Fin (n+1))
  collapse : ∀ y ∈ Cube.boundary (Fin (n+1)), ∀ y' ∈ Cube.boundary (Fin (n+1)), map y = map y'

namespace SphereModel

variable {n : ℕ} {S Y Z : Type*} [TopologicalSpace S] [T2Space S]
  [TopologicalSpace Y] [TopologicalSpace Z] (c : SphereModel n S)

def corner (n : ℕ) : Fin (n+1) → I := fun _ => 0

theorem corner_mem (n : ℕ) : corner n ∈ Cube.boundary (Fin (n+1)) :=
  ⟨0,Or.inl rfl⟩

def base : S := c.map (corner n)

omit [T2Space S] in
theorem map_boundary {y : Fin (n+1) → I} (hy : y ∈ Cube.boundary (Fin (n+1))) :
    c.map y = c.base :=
  c.collapse y hy _ (corner_mem n)

theorem isQuotientMap : Topology.IsQuotientMap c.map :=
  c.map.continuous.isClosedMap.isQuotientMap c.map.continuous c.surj

omit [T2Space S] in
theorem factors (g : C(Fin (n+1) → I, Y))
    (hg : ∀ y ∈ Cube.boundary (Fin (n+1)), ∀ y' ∈ Cube.boundary (Fin (n+1)), g y = g y') :
    FactorsThrough g c.map := by
  intro y y' e
  rcases c.fib y y' e with rfl | ⟨b,b'⟩
  · rfl
  · exact hg y b y' b'

def desc (g : C(Fin (n+1) → I, Y))
    (hg : ∀ y ∈ Cube.boundary (Fin (n+1)), ∀ y' ∈ Cube.boundary (Fin (n+1)), g y = g y') :
    C(S, Y) :=
  c.isQuotientMap.lift g (c.factors g hg)

theorem desc_map (g : C(Fin (n+1) → I, Y))
    (hg : ∀ y ∈ Cube.boundary (Fin (n+1)), ∀ y' ∈ Cube.boundary (Fin (n+1)), g y = g y')
    (y : Fin (n+1) → I) : c.desc g hg (c.map y) = g y :=
  DFunLike.congr_fun (c.isQuotientMap.lift_comp g (c.factors g hg)) y

def descLoop {y : Y} (a : Ω^ (Fin (n+1)) Y y) : C(S, Y) :=
  c.desc a.1 fun t ht t' ht' => (a.2 t ht).trans (a.2 t' ht').symm

theorem descLoop_map {y : Y} (a : Ω^ (Fin (n+1)) Y y) (t : Fin (n+1) → I) :
    c.descLoop a (c.map t) = a t :=
  c.desc_map _ _ t

def loop (F : C(S, Y)) : Ω^ (Fin (n+1)) Y (F c.base) :=
  ⟨F.comp c.map,fun _ ht => congrArg F (c.map_boundary ht)⟩

theorem homotopic_of_genLoop {y : Y} {a b : Ω^ (Fin (n+1)) Y y} (h : GenLoop.Homotopic a b)
    (F G : C(S, Y)) (hF : ∀ t, F (c.map t) = a t) (hG : ∀ t, G (c.map t) = b t) :
    F.Homotopic G := by
  obtain ⟨K⟩ := h
  let Φ : C(I × (Fin (n+1) → I), I × S) := (ContinuousMap.id I).prodMap c.map
  have quot : Topology.IsQuotientMap Φ :=
    Φ.continuous.isClosedMap.isQuotientMap Φ.continuous (surjective_id.prodMap c.surj)
  have factor : FactorsThrough K.toContinuousMap Φ := by
    rintro ⟨t,u⟩ ⟨t',u'⟩ e
    obtain ⟨rfl,e⟩ := Prod.ext_iff.mp e
    rcases c.fib u u' e with rfl | ⟨b₁,b₂⟩
    · rfl
    change K (t,u) = K (t,u')
    rw [K.eq_fst t b₁,K.eq_fst t b₂]
    exact (a.2 u b₁).trans (a.2 u' b₂).symm
  have val : ∀ t u, quot.lift K.toContinuousMap factor (t,c.map u) = K (t,u) := fun t u =>
    DFunLike.congr_fun (quot.lift_comp K.toContinuousMap factor) (t,u)
  refine ⟨{ toContinuousMap := quot.lift K.toContinuousMap factor
            map_zero_left := fun s => ?_
            map_one_left := fun s => ?_ }⟩
  · obtain ⟨u,rfl⟩ := c.surj s
    exact (val 0 u).trans ((K.apply_zero u).trans (hF u).symm)
  · obtain ⟨u,rfl⟩ := c.surj s
    exact (val 1 u).trans ((K.apply_one u).trans (hG u).symm)

omit [T2Space S] in
theorem loop_homotopic_const {F : C(S, Y)} (h : F.Nullhomotopic) :
    GenLoop.Homotopic (c.loop F) GenLoop.const := by
  obtain ⟨w,⟨K⟩⟩ := h
  refine genLoop_homotopic_const_of_free (c.loop F)
    (K.toContinuousMap.comp ((ContinuousMap.id I).prodMap c.map))
    (fun u => K.apply_zero _) (fun t u hu u' hu' => ?_) w fun u => K.apply_one _
  exact congrArg (fun s => K (t,s)) (c.collapse u hu u' hu')

omit [T2Space S] in
theorem genLoop_homotopic_const {y : Y} (a : Ω^ (Fin (n+1)) Y y) (F : C(S, Y))
    (hF : ∀ t, F (c.map t) = a t) (h : F.Nullhomotopic) : GenLoop.Homotopic a GenLoop.const := by
  have e : F c.base = y := (hF _).trans (a.2 _ (corner_mem n))
  subst e
  have l : a = c.loop F := GenLoop.ext _ _ fun t => (hF t).symm
  rw [l]
  exact c.loop_homotopic_const h

theorem nullhomotopic_of_loop {F : C(S, Y)}
    (h : GenLoop.Homotopic (c.loop F) GenLoop.const) : F.Nullhomotopic :=
  ⟨F c.base,c.homotopic_of_genLoop h F (ContinuousMap.const S (F c.base))
    (fun _ => rfl) fun _ => rfl⟩

include c in
omit [T2Space S] in
theorem connectedSpace : ConnectedSpace S :=
  c.surj.connectedSpace c.map.continuous

end SphereModel

def Detects (S : Type*) {Y Z : Type*} [TopologicalSpace S] [TopologicalSpace Y]
    [TopologicalSpace Z] (φ : C(Y, Z)) : Prop :=
  ∀ F : C(S, Y), (φ.comp F).Nullhomotopic → F.Nullhomotopic

def Lifts (S : Type*) {Y Z : Type*} [TopologicalSpace S] [TopologicalSpace Y]
    [TopologicalSpace Z] (φ : C(Y, Z)) : Prop :=
  ∀ F : C(S, Z), ∃ G : C(S, Y), F.Homotopic (φ.comp G)

variable {S Y Z W : Type*} [TopologicalSpace S] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace W]

theorem Detects.comp {φ : C(Y, Z)} {ψ : C(Z, W)} (hψ : Detects S ψ) (hφ : Detects S φ) :
    Detects S (ψ.comp φ) :=
  fun F h => hφ F (hψ (φ.comp F) h)

theorem Detects.of_homotopic {φ ψ : C(Y, Z)} (h : Detects S φ) (e : φ.Homotopic ψ) :
    Detects S ψ := fun F n => by
  obtain ⟨z,hz⟩ := n
  exact h F ⟨z,(e.comp (ContinuousMap.Homotopic.refl F)).trans hz⟩

theorem Lifts.comp {φ : C(Y, Z)} {ψ : C(Z, W)} (hψ : Lifts S ψ) (hφ : Lifts S φ) :
    Lifts S (ψ.comp φ) := fun F => by
  obtain ⟨G,hG⟩ := hψ F
  obtain ⟨H,hH⟩ := hφ G
  exact ⟨H,hG.trans ((ContinuousMap.Homotopic.refl ψ).comp hH)⟩

theorem Detects.id : Detects S (ContinuousMap.id Y) :=
  fun _ h => h

theorem Lifts.id : Lifts S (ContinuousMap.id Y) :=
  fun F => ⟨F,ContinuousMap.Homotopic.refl F⟩

end Novikov.Serre
