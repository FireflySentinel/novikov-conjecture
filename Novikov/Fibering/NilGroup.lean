module

public import Novikov.WhiteheadGroup.BassHellerSwan
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

noncomputable section

namespace Novikov.Fibering

open CategoryTheory

universe u

variable {R : Type u} [CommRing R] {σ : R →+* R}

structure NilObject (σ : R →+* R) where
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module R carrier]
  [finite : Module.Finite R carrier]
  [projective : Module.Projective R carrier]
  endo : carrier →ₛₗ[σ] carrier
  nilpotent : ∃ n, ∀ x, endo^[n] x = 0

attribute [instance] NilObject.addCommGroup NilObject.module NilObject.finite NilObject.projective

def prodEndo {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₛₗ[σ] M) (g : N →ₛₗ[σ] N) : M × N →ₛₗ[σ] M × N where
  toFun x := (f x.1, g x.2)
  map_add' x y := by simp
  map_smul' r x := by simp

theorem iterate_prodEndo {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (f : M →ₛₗ[σ] M) (g : N →ₛₗ[σ] N) (n : ℕ) (x : M × N) :
    (prodEndo f g)^[n] x = (f^[n] x.1, g^[n] x.2) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    rfl

theorem iterate_eq_zero_of_le {M : Type u} [AddCommGroup M] [Module R M] (f : M →ₛₗ[σ] M)
    {n m : ℕ} (h : ∀ x, f^[n] x = 0) (hm : n ≤ m) (x : M) : f^[m] x = 0 := by
  rw [show m = n + (m - n) by omega, Function.iterate_add_apply, h]

abbrev Gr {M : Type u} [AddCommGroup M] [Module R M] (K : ℕ → Submodule R M) (i : ℕ) : Type u :=
  K (i + 1) ⧸ (K i).comap (K (i + 1)).subtype

namespace NilObject

@[reducible]
def prod (X Y : NilObject σ) : NilObject σ where
  carrier := X.carrier × Y.carrier
  endo := prodEndo X.endo Y.endo
  nilpotent := by
    obtain ⟨n, hn⟩ := X.nilpotent
    obtain ⟨m, hm⟩ := Y.nilpotent
    refine ⟨n + m, fun x => ?_⟩
    rw [iterate_prodEndo, iterate_eq_zero_of_le _ hn (by omega),
      iterate_eq_zero_of_le _ hm (by omega)]
    rfl

@[reducible]
def trivial (P : Type u) [AddCommGroup P] [Module R P] [Module.Finite R P]
    [Module.Projective R P] : NilObject σ where
  carrier := P
  endo := 0
  nilpotent := ⟨1, fun _ => rfl⟩

def zero : NilObject σ := trivial PUnit.{u + 1}

inductive Step : NilObject σ → NilObject σ → Prop
  | iso (X Y : NilObject σ) (e : X.carrier ≃ₗ[R] Y.carrier)
      (h : ∀ x, e (X.endo x) = Y.endo (e x)) : Step X Y
  | stabilize (X : NilObject σ) (F : Type u) [AddCommGroup F] [Module R F] [Module.Finite R F]
      [Module.Free R F] : Step X (X.prod (trivial F))
  | exact (X₂ X₁ X₀ : NilObject σ) (i : X₂.carrier →ₗ[R] X₁.carrier)
      (p : X₁.carrier →ₗ[R] X₀.carrier) (hi : Function.Injective i) (hp : Function.Surjective p)
      (hip : Function.Exact i p) (h₂ : ∀ x, X₁.endo (i x) = i (X₂.endo x))
      (h₀ : ∀ x, p (X₁.endo x) = X₀.endo (p x)) : Step X₁ (X₂.prod X₀)

local notation:50 X " ∼ " Y => Relation.EqvGen Step X Y

theorem iso_rel {X Y : NilObject σ} (e : X.carrier ≃ₗ[R] Y.carrier)
    (h : ∀ x, e (X.endo x) = Y.endo (e x)) : X ∼ Y :=
  .rel _ _ (.iso X Y e h)

theorem prod_congr_left {X Y : NilObject σ} (h : X ∼ Y) (Z : NilObject σ) :
    X.prod Z ∼ Y.prod Z := by
  induction h with
  | refl X => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  | rel X Y h =>
    cases h with
    | iso X Y e h =>
      exact iso_rel (e.prodCongr (LinearEquiv.refl R Z.carrier)) fun x =>
        Prod.ext (h x.1) rfl
    | stabilize X F =>
      refine .trans _ _ _ (.rel _ _ (.stabilize (X.prod Z) F)) (iso_rel
        ((LinearEquiv.prodAssoc R X.carrier Z.carrier F).trans
          (((LinearEquiv.refl R X.carrier).prodCongr
            (LinearEquiv.prodComm R Z.carrier F)).trans
              (LinearEquiv.prodAssoc R X.carrier F Z.carrier).symm)) fun x => rfl)
    | exact X₂ _ X₀ i p hi hp hip h₂ h₀ =>
      refine .trans _ _ _ (.rel _ _ (.exact X₂ (X.prod Z) (X₀.prod Z)
        (LinearMap.inl R X.carrier Z.carrier ∘ₗ i) (p.prodMap LinearMap.id)
        (fun x y h => hi (congrArg Prod.fst h)) (hp.prodMap Function.surjective_id) (fun x => ?_)
        (fun x => Prod.ext (h₂ x) (map_zero Z.endo))
        (fun x => Prod.ext (h₀ x.1) rfl)))
        (iso_rel (LinearEquiv.prodAssoc R X₂.carrier X₀.carrier Z.carrier).symm fun x => rfl)
      constructor
      · intro hx
        obtain ⟨y, hy⟩ := (hip x.1).1 (congrArg Prod.fst hx)
        exact ⟨y, Prod.ext hy (congrArg Prod.snd hx).symm⟩
      · rintro ⟨y, rfl⟩
        exact Prod.ext (hip.apply_apply_eq_zero y) rfl

theorem zero_prod_rel (X : NilObject σ) : zero.prod X ∼ X :=
  iso_rel (LinearEquiv.uniqueProd (R := R) (M := X.carrier) (M₂ := PUnit.{u + 1}))
    fun _ => rfl

theorem free_rel (F : Type u) [AddCommGroup F] [Module R F] [Module.Finite R F]
    [Module.Free R F] : (trivial F : NilObject σ) ∼ zero :=
  .symm _ _ (.trans _ _ _ (.rel _ _ (.stabilize zero F)) (zero_prod_rel _))

theorem trivial_rel (hsf : StablyFreeProjectives R) (P : Type u) [AddCommGroup P] [Module R P]
    [Module.Finite R P] [Module.Projective R P] : (trivial P : NilObject σ) ∼ zero := by
  have := hsf P
  obtain ⟨N, _, _, _, _, _⟩ := Module.IsStablyFree.exist_free_prod R P
  refine .trans _ _ _ (.rel _ _ (.stabilize (trivial P) N)) (.trans _ _ _ ?_ (free_rel (P × N)))
  exact iso_rel (X := (trivial P).prod (trivial N)) (Y := trivial (P × N))
    (LinearEquiv.refl R (P × N)) fun _ => rfl

theorem rel_zero_of_filtration (hsf : StablyFreeProjectives R) (n : ℕ) :
    ∀ (X : NilObject σ) (K : ℕ → Submodule R X.carrier), Monotone K → K 0 = ⊥ → K n = ⊤ →
      (∀ i x, x ∈ K (i + 1) → X.endo x ∈ K i) →
      (∀ i < n, Module.Projective R (Gr K i)) →
      [IsNoetherianRing R] → X ∼ zero := by
  induction n with
  | zero =>
    intro X K _ h0 hn _ _ _
    have : Subsingleton X.carrier := by
      refine ⟨fun x y => ?_⟩
      have h (z : X.carrier) : z = 0 := by
        have : z ∈ K 0 := hn ▸ Submodule.mem_top
        rwa [h0, Submodule.mem_bot] at this
      rw [h x, h y]
    exact iso_rel (LinearEquiv.ofSubsingleton X.carrier PUnit.{u + 1}) fun _ => rfl
  | succ n ih =>
    intro X K hK h0 hn hf hq _
    let S := K n
    have hSf (x : X.carrier) : X.endo x ∈ S :=
      hf n x (hn ▸ Submodule.mem_top)
    have hS (x : S) : X.endo x.1 ∈ S := hSf x.1
    have : Module.Projective R (X.carrier ⧸ S) := by
      have := hq n (Nat.lt_succ_self n)
      let e : Gr K n ≃ₗ[R] X.carrier ⧸ S :=
        Submodule.Quotient.equiv _ _ ((LinearEquiv.ofEq _ _ hn).trans Submodule.topEquiv) (by
          refine Submodule.ext fun x => ⟨?_, fun hx => ?_⟩
          · rintro ⟨y, hy, rfl⟩
            exact hy
          · exact ⟨⟨x, hn ▸ Submodule.mem_top⟩, hx, rfl⟩)
      exact Module.Projective.of_equiv e
    obtain ⟨s, hs⟩ := Module.projective_lifting_property S.mkQ LinearMap.id
      (Submodule.mkQ_surjective S)
    have hsq (q : X.carrier ⧸ S) : S.mkQ (s q) = q := LinearMap.congr_fun hs q
    let r : X.carrier →ₗ[R] S := (LinearMap.id - s ∘ₗ S.mkQ).codRestrict S fun x => by
      refine (Submodule.Quotient.mk_eq_zero S).1 ?_
      change S.mkQ (x - s (S.mkQ x)) = 0
      rw [map_sub, hsq, sub_self]
    have hr (x : S) : r x.1 = x := Subtype.ext <| by
      change x.1 - s (S.mkQ x.1) = x.1
      rw [show S.mkQ x.1 = 0 from (Submodule.Quotient.mk_eq_zero S).2 x.2, map_zero, sub_zero]
    have : Module.Finite R S := Module.Finite.of_surjective r fun x => ⟨x.1, hr x⟩
    have : Module.Projective R S := Module.Projective.of_split S.subtype r (LinearMap.ext hr)
    let fS : S →ₛₗ[σ] S :=
      { toFun := fun x => ⟨X.endo x.1, hS x⟩
        map_add' := fun x y => Subtype.ext (map_add X.endo x.1 y.1)
        map_smul' := fun a x => Subtype.ext (X.endo.map_smulₛₗ a x.1) }
    have hfS (m : ℕ) (x : S) : (fS^[m] x).1 = X.endo^[m] x.1 := by
      induction m generalizing x with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]; rfl
    let Y : NilObject σ :=
      { carrier := S
        endo := fS
        nilpotent := by
          obtain ⟨m, hm⟩ := X.nilpotent
          exact ⟨m, fun x => Subtype.ext ((hfS m x).trans (hm _))⟩ }
    have hY : Y ∼ zero := by
      refine ih Y (fun i => (K i).comap S.subtype) (fun i j h => Submodule.comap_mono (hK h))
        (by
          change (K 0).comap S.subtype = ⊥
          rw [h0, Submodule.comap_bot, Submodule.ker_subtype])
        (Submodule.comap_subtype_self S) (fun i x hx => hf i x.1 hx) (fun i hi => ?_)
      have hle : K (i + 1) ≤ S := hK (by omega)
      have := hq i (by omega)
      let e : Gr K i ≃ₗ[R] Gr (fun i => (K i).comap S.subtype) i :=
        Submodule.Quotient.equiv _ _ (Submodule.comapSubtypeEquivOfLe hle).symm (by
          refine Submodule.ext fun x => ⟨?_, fun hx => ?_⟩
          · rintro ⟨y, hy, rfl⟩
            exact hy
          · exact ⟨Submodule.comapSubtypeEquivOfLe hle x, hx,
              (Submodule.comapSubtypeEquivOfLe hle).symm_apply_apply x⟩)
      exact Module.Projective.of_equiv e
    let Z : NilObject σ := trivial (X.carrier ⧸ S)
    have hZ : Z ∼ zero := trivial_rel hsf _
    have h1 : X ∼ Y.prod Z :=
      .rel _ _ (.exact Y X Z S.subtype S.mkQ Subtype.val_injective (Submodule.mkQ_surjective S)
        (LinearMap.exact_subtype_mkQ S) (fun _ => rfl)
        (fun x => (Submodule.Quotient.mk_eq_zero S).2 (hSf x)))
    exact .trans _ _ _ h1 (.trans _ _ _ (prod_congr_left hY Z) (.trans _ _ _ (zero_prod_rel Z) hZ))

theorem exists_triangular_cover [IsNoetherianRing R] (K : Type u) [AddCommGroup K] [Module R K]
    [Module.Finite R K] (k : K →ₛₗ[σ] K) (V : ℕ → Submodule R K) (n : ℕ) (h0 : V 0 = ⊥) (hk : ∀ i x, x ∈ V (i + 1) → k x ∈ V i) :
    ∃ (m : Fin n → ℕ) (q : ∀ j, (Fin (m j) → R) →ₗ[R] K)
      (f : (∀ j, Fin (m j) → R) →ₛₗ[σ] (∀ j, Fin (m j) → R)),
      (∀ (j : Fin n) x, q j x ∈ V (j + 1)) ∧ (∀ j : Fin n, ∀ y ∈ V (j + 1), ∃ x, y - q j x ∈ V j) ∧
        (∀ (v : ∀ j, Fin (m j) → R), k (∑ j, q j (v j)) = ∑ j, q j (f v j)) ∧
        ∀ (i : ℕ) (v : ∀ j, Fin (m j) → R), (∀ j : Fin n, i + 1 ≤ j → v j = 0) →
          ∀ j : Fin n, i ≤ j → f v j = 0 := by
  choose m q₀ hq₀ using fun j : Fin n => Module.Finite.exists_fin' R (V (j + 1))
  let q (j : Fin n) : (Fin (m j) → R) →ₗ[R] K := (V (j + 1)).subtype ∘ₗ q₀ j
  have hqV (j : Fin n) (x) : q j x ∈ V (j + 1) := (q₀ j x).2
  have hqs (j : Fin n) (y) (hy : y ∈ V (j + 1)) : ∃ x, q j x = y := by
    obtain ⟨x, hx⟩ := hq₀ j ⟨y, hy⟩
    exact ⟨x, congrArg Subtype.val hx⟩
  have cover (i : ℕ) (hi : i ≤ n) : ∀ y ∈ V i, ∃ v : ∀ j, Fin (m j) → R,
      (∀ j : Fin n, i ≤ j → v j = 0) ∧ ∑ j, q j (v j) = y := by
    intro y hy
    cases i with
    | zero =>
      rw [h0, Submodule.mem_bot] at hy
      exact ⟨0, fun _ _ => rfl, by simp [hy]⟩
    | succ i =>
      obtain ⟨x, hx⟩ := hqs ⟨i, by omega⟩ y hy
      refine ⟨Pi.single ⟨i, by omega⟩ x, fun j hj => Pi.single_eq_of_ne
        (fun h => by subst h; simp at hj) _, ?_⟩
      rw [Finset.sum_eq_single (⟨i, by omega⟩ : Fin n) (fun b _ hb => by
        rw [Pi.single_eq_of_ne hb, map_zero]) (by simp), Pi.single_eq_same, hx]
  have lift (j : Fin n) (a : Fin (m j)) : ∃ v : ∀ i, Fin (m i) → R,
      (∀ i : Fin n, (j : ℕ) ≤ i → v i = 0) ∧ ∑ i, q i (v i) = k (q j (Pi.single a 1)) :=
    cover j (le_of_lt j.2) _ (hk j _ (hqV j _))
  choose y hy0 hyp using lift
  let f : (∀ j, Fin (m j) → R) →ₛₗ[σ] (∀ j, Fin (m j) → R) :=
    { toFun := fun v => ∑ j, ∑ a, σ (v j a) • y j a
      map_add' := fun v w => by
        simp only [Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_smul, Finset.smul_sum] }
  have hf (v : ∀ j, Fin (m j) → R) : f v = ∑ j, ∑ a, σ (v j a) • y j a := rfl
  refine ⟨m, q, f, hqV, fun j z hz => ?_, fun v => ?_, fun i v hv j hj => ?_⟩
  · obtain ⟨x, hx⟩ := hqs j z hz
    exact ⟨x, by rw [hx, sub_self]; exact zero_mem _⟩
  · have hp (u : ∀ j, Fin (m j) → R) : ∑ j, q j (u j) =
        (∑ j, q j ∘ₗ LinearMap.proj j : (∀ j, Fin (m j) → R) →ₗ[R] K) u := by
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    have hq (j : Fin n) : q j (v j) = ∑ a, v j a • q j (Pi.single a 1) := by
      conv_lhs => rw [pi_eq_sum_univ' (v j)]
      simp only [map_sum, map_smul]
    rw [hp (f v), hf, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [k.map_smulₛₗ, map_smul, ← hp, hyp]
  · rw [hf, Finset.sum_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Pi.smul_apply]
    by_cases hl : (l : ℕ) ≤ i
    · rw [hy0 l a j (by omega), smul_zero]
    · rw [hv l (by omega), Pi.zero_apply, map_zero, zero_smul]

theorem rel_zero_of_dimension [IsNoetherianRing R] (hsf : StablyFreeProjectives R) (d : ℕ) :
    ∀ (X : NilObject σ) (V : ℕ → Submodule R X.carrier) (n : ℕ), Monotone V → V 0 = ⊥ →
      V n = ⊤ → (∀ i x, x ∈ V (i + 1) → X.endo x ∈ V i) →
      (∀ i < n, HasProjectiveDimensionLT
        (ModuleCat.of R (Gr V i)) (d + 1)) →
        X ∼ zero := by
  induction d with
  | zero =>
    intro X V n hV h0 hn hf hd
    refine rel_zero_of_filtration hsf n X V hV h0 hn hf fun i hi => ?_
    have := projective_iff_hasProjectiveDimensionLT_one.2 (hd i hi)
    exact (IsProjective.iff_projective (R := R) _).2 this
  | succ d ih =>
    intro X V n hV h0 hn hf hd
    obtain ⟨m, q, f, hqV, hqs, hkp, hff⟩ :=
      exists_triangular_cover (σ := σ) X.carrier X.endo V n h0 hf
    let F := ∀ j, Fin (m j) → R
    let p : F →ₗ[R] X.carrier := ∑ j, q j ∘ₗ LinearMap.proj j
    have hp (v : F) : p v = ∑ j, q j (v j) := by
      simp only [p, LinearMap.sum_apply, LinearMap.comp_apply]
      rfl
    let W (i : ℕ) : Submodule R F :=
      { carrier := {v | ∀ j : Fin n, i ≤ j → v j = 0}
        add_mem' := fun hv hw j hj => by rw [Pi.add_apply, hv j hj, hw j hj, add_zero]
        zero_mem' := fun _ _ => rfl
        smul_mem' := fun r v hv j hj => by rw [Pi.smul_apply, hv j hj, smul_zero] }
    have hW : Monotone W := fun i j h v hv l hl => hv l (h.trans hl)
    have hW0 : W 0 = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun v hv => funext fun j => hv j (Nat.zero_le _)
    have hWn : W n = ⊤ := eq_top_iff.2 fun v _ j hj => absurd j.2 (not_lt.2 hj)
    have hfW (i : ℕ) (v : F) (hv : v ∈ W (i + 1)) : f v ∈ W i := hff i v hv
    have hfn : ∃ l, ∀ v : F, f^[l] v = 0 := by
      have h (l : ℕ) : ∀ i (v : F), v ∈ W (i + l) → f^[l] v ∈ W i := by
        induction l with
        | zero => exact fun i v hv => hv
        | succ l ih =>
          intro i v hv
          rw [Function.iterate_succ_apply']
          exact hfW i _ (ih (i + 1) v (by rwa [show i + 1 + l = i + (l + 1) by omega]))
      refine ⟨n, fun v => ?_⟩
      have := h n 0 v (by rw [Nat.zero_add, hWn]; trivial)
      rwa [hW0, Submodule.mem_bot] at this
    have hpV (i : ℕ) (hi : i ≤ n) : ∀ y ∈ V i, ∃ v ∈ W i, p v = y := by
      induction i with
      | zero =>
        intro y hy
        rw [h0, Submodule.mem_bot] at hy
        exact ⟨0, zero_mem _, by rw [map_zero, hy]⟩
      | succ i ih =>
        intro y hy
        obtain ⟨x, hx⟩ := hqs ⟨i, by omega⟩ y hy
        obtain ⟨w, hw, hwp⟩ := ih (by omega) _ hx
        refine ⟨w + Pi.single ⟨i, by omega⟩ x, add_mem (hW (Nat.le_succ i) hw)
          (fun j hj => Pi.single_eq_of_ne (fun h => by subst h; simp at hj) _), ?_⟩
        have hs : p (Pi.single ⟨i, by omega⟩ x) = q ⟨i, by omega⟩ x := by
          rw [hp, Finset.sum_eq_single (⟨i, by omega⟩ : Fin n) (fun b _ hb => by
            rw [Pi.single_eq_of_ne hb, map_zero]) (by simp), Pi.single_eq_same]
        rw [map_add, hwp, hs, sub_add_cancel]
    have hps : Function.Surjective p := fun y => by
      obtain ⟨v, _, hv⟩ := hpV n le_rfl y (hn ▸ Submodule.mem_top)
      exact ⟨v, hv⟩
    have hpf (v : F) : p (f v) = X.endo (p v) := by
      rw [hp, hp, hkp]
    let L := LinearMap.ker p
    obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hps
    have hps' (x : X.carrier) : p (s x) = x := LinearMap.congr_fun hs x
    let r : F →ₗ[R] L := (LinearMap.id - s ∘ₗ p).codRestrict L fun v => by
      change p (v - s (p v)) = 0
      rw [map_sub, hps', sub_self]
    have hr (v : L) : r v.1 = v := Subtype.ext <| by
      change v.1 - s (p v.1) = v.1
      rw [LinearMap.mem_ker.1 v.2, map_zero, sub_zero]
    have : Module.Finite R L := Module.Finite.of_surjective r fun v => ⟨v.1, hr v⟩
    have : Module.Projective R L := Module.Projective.of_split L.subtype r (LinearMap.ext hr)
    have hfL (v : L) : f v.1 ∈ L := by
      change p (f v.1) = 0
      rw [hpf, LinearMap.mem_ker.1 v.2, map_zero]
    let fL : L →ₛₗ[σ] L :=
      { toFun := fun v => ⟨f v.1, hfL v⟩
        map_add' := fun x y => Subtype.ext (map_add f x.1 y.1)
        map_smul' := fun a x => Subtype.ext (f.map_smulₛₗ a x.1) }
    have hfLi (l : ℕ) (v : L) : (fL^[l] v).1 = f^[l] v.1 := by
      induction l generalizing v with
      | zero => rfl
      | succ l ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]; rfl
    let FX : NilObject σ := { carrier := F, endo := f, nilpotent := hfn }
    let LX : NilObject σ :=
      { carrier := L
        endo := fL
        nilpotent := by
          obtain ⟨l, hl⟩ := hfn
          exact ⟨l, fun v => Subtype.ext ((hfLi l v).trans (hl _))⟩ }
    have hFX : FX ∼ zero := by
      refine rel_zero_of_filtration hsf n FX W hW hW0 hWn hfW fun i hi => ?_
      let c : W (i + 1) →ₗ[R] (Fin (m ⟨i, hi⟩) → R) :=
        LinearMap.proj (⟨i, hi⟩ : Fin n) ∘ₗ (W (i + 1)).subtype
      have hc : Function.Surjective c := fun x =>
        ⟨⟨Pi.single ⟨i, hi⟩ x,
          fun j hj => Pi.single_eq_of_ne (fun h => by subst h; simp at hj) _⟩,
          Pi.single_eq_same (M := fun j => Fin (m j) → R) _ _⟩
      have hker : LinearMap.ker c = (W i).comap (W (i + 1)).subtype := by
        refine Submodule.ext fun v => ⟨fun hv j hj => ?_, fun hv => hv ⟨i, hi⟩ le_rfl⟩
        rcases eq_or_lt_of_le hj with h | h
        · rw [show j = ⟨i, hi⟩ from Fin.ext h.symm]
          exact hv
        · exact v.2 j h
      exact Module.Projective.of_equiv
        ((LinearMap.quotKerEquivOfSurjective c hc).symm.trans (Submodule.quotEquivOfEq _ _ hker))
    have hLX : LX ∼ zero := by
      refine ih LX (fun i => (W i).comap L.subtype) n (fun i j h => Submodule.comap_mono (hW h))
        (by
          change (W 0).comap L.subtype = ⊥
          rw [hW0, Submodule.comap_bot, Submodule.ker_subtype])
        (by
          change (W n).comap L.subtype = ⊤
          rw [hWn, Submodule.comap_top])
        (fun i v hv => hfW i v.1 hv) fun i hi => ?_
      let qb : (Fin (m ⟨i, hi⟩) → R) →ₗ[R] Gr V i :=
        ((V i).comap (V (i + 1)).subtype).mkQ ∘ₗ
          (q ⟨i, hi⟩).codRestrict (V (i + 1)) fun x => hqV ⟨i, hi⟩ x
      have hqb : Function.Surjective qb := fun z => by
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
        obtain ⟨x, hx⟩ := hqs ⟨i, hi⟩ y.1 y.2
        refine ⟨x, (Submodule.Quotient.eq _).2 ?_⟩
        change q ⟨i, hi⟩ x - y.1 ∈ V i
        rw [← neg_mem_iff, neg_sub]
        exact hx
      let c : (W (i + 1)).comap L.subtype →ₗ[R] LinearMap.ker qb :=
        (LinearMap.proj (⟨i, hi⟩ : Fin n) ∘ₗ L.subtype ∘ₗ
          ((W (i + 1)).comap L.subtype).subtype).codRestrict _ fun v => by
          refine (Submodule.Quotient.mk_eq_zero _).2 ?_
          change q ⟨i, hi⟩ (v.1.1 ⟨i, hi⟩) ∈ V i
          have hsum : ∑ j, q j (v.1.1 j) = 0 := by
            rw [← hp]
            exact LinearMap.mem_ker.1 v.1.2
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨i, hi⟩ : Fin n))] at hsum
          rw [eq_neg_of_add_eq_zero_right hsum]
          refine neg_mem (Submodule.sum_mem _ fun j hj => ?_)
          rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with h | h
          · exact hV (Nat.succ_le_of_lt h) (hqV j _)
          · rw [show v.1.1 j = 0 from v.2 j (Nat.succ_le_of_lt h), map_zero]
            exact zero_mem _
      have hc : Function.Surjective c := fun x => by
        have hx : q ⟨i, hi⟩ x.1 ∈ V i := by
          have h := (Submodule.Quotient.mk_eq_zero ((V i).comap (V (i + 1)).subtype)).1
            (LinearMap.mem_ker.1 x.2)
          exact h
        obtain ⟨w, hw, hwp⟩ := hpV i (by omega) _ (neg_mem hx)
        have hs : p (Pi.single ⟨i, hi⟩ x.1) = q ⟨i, hi⟩ x.1 := by
          rw [hp, Finset.sum_eq_single (⟨i, hi⟩ : Fin n) (fun b _ hb => by
            rw [Pi.single_eq_of_ne hb, map_zero]) (by simp), Pi.single_eq_same]
        have hL : w + Pi.single ⟨i, hi⟩ x.1 ∈ L := by
          change p (w + Pi.single ⟨i, hi⟩ x.1) = 0
          rw [map_add, hwp, hs, neg_add_cancel]
        have hW' : w + Pi.single ⟨i, hi⟩ x.1 ∈ W (i + 1) :=
          add_mem (hW (Nat.le_succ i) hw)
            (fun j hj => Pi.single_eq_of_ne (fun h => by subst h; simp at hj) _)
        refine ⟨⟨⟨_, hL⟩, hW'⟩, Subtype.ext ?_⟩
        change w ⟨i, hi⟩ + (Pi.single (M := fun j => Fin (m j) → R) ⟨i, hi⟩ x.1) ⟨i, hi⟩ = x.1
        rw [hw ⟨i, hi⟩ le_rfl, Pi.single_eq_same, zero_add]
      have hker : LinearMap.ker c =
          ((W i).comap L.subtype).comap ((W (i + 1)).comap L.subtype).subtype := by
        refine Submodule.ext fun v => ⟨fun hv j hj => ?_, fun hv => Subtype.ext (hv ⟨i, hi⟩ le_rfl)⟩
        rcases eq_or_lt_of_le hj with h | h
        · rw [show j = ⟨i, hi⟩ from Fin.ext h.symm]
          exact congrArg Subtype.val hv
        · exact v.2 j h
      let e : Gr (fun i => (W i).comap L.subtype) i ≃ₗ[R] LinearMap.ker qb :=
        (Submodule.quotEquivOfEq _ _ hker.symm).trans (c.quotKerEquivOfSurjective hc)
      have hS := qb.shortExact_shortComplexKer hqb
      have : Projective qb.shortComplexKer.X₂ :=
        (IsProjective.iff_projective (R := R) (Fin (m ⟨i, hi⟩) → R)).1 inferInstance
      have : HasProjectiveDimensionLT (ModuleCat.of R (LinearMap.ker qb)) (d + 1) :=
        (hS.hasProjectiveDimensionLT_X₃_iff d this).1 (hd i hi)
      exact hasProjectiveDimensionLT_of_iso e.symm.toModuleIso (d + 1)
    have h1 : FX ∼ LX.prod X :=
      .rel _ _ (.exact LX FX X L.subtype p Subtype.val_injective hps
        (LinearMap.exact_subtype_ker_map p) (fun _ => rfl) hpf)
    exact .trans _ _ _ (.symm _ _ (zero_prod_rel X))
      (.trans _ _ _ (.symm _ _ (prod_congr_left hLX X)) (.trans _ _ _ (.symm _ _ h1) hFX))

theorem exists_image_filtration [RingHomSurjective σ] (X : NilObject σ) :
    ∃ (V : ℕ → Submodule R X.carrier) (n : ℕ), Monotone V ∧ V 0 = ⊥ ∧ V n = ⊤ ∧
      ∀ i x, x ∈ V (i + 1) → X.endo x ∈ V i := by
  obtain ⟨n, hn⟩ := X.nilpotent
  let I (j : ℕ) : Submodule R X.carrier :=
    Nat.rec ⊤ (fun _ W => W.map X.endo) j
  have hIs (j : ℕ) : I (j + 1) = (I j).map X.endo := rfl
  have hI (j : ℕ) : I (j + 1) ≤ I j := by
    induction j with
    | zero => exact le_top
    | succ j ih =>
      rw [hIs (j + 1), hIs j]
      exact Submodule.map_mono ih
  have hIanti : Antitone I := antitone_nat_of_succ_le hI
  have hIit (j : ℕ) : ∀ x ∈ I j, ∃ y, X.endo^[j] y = x := by
    induction j with
    | zero => exact fun x _ => ⟨x, rfl⟩
    | succ j ih =>
      intro x hx
      rw [hIs] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      obtain ⟨y, hy⟩ := ih z hz
      exact ⟨y, by rw [Function.iterate_succ_apply', hy]⟩
  refine ⟨fun i => I (n - i), n, fun i j h => hIanti (by omega), ?_, ?_, fun i x hx => ?_⟩
  · refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    obtain ⟨y, hy⟩ := hIit _ x hx
    rw [← hy, Nat.sub_zero, hn]
  · change I (n - n) = ⊤
    rw [Nat.sub_self]
    rfl
  · by_cases h : i < n
    · change X.endo x ∈ I (n - i)
      rw [show n - i = n - (i + 1) + 1 by omega, hIs]
      exact ⟨x, hx, rfl⟩
    · change X.endo x ∈ I (n - i)
      rw [show n - i = 0 by omega]
      trivial

theorem rel_zero [IsNoetherianRing R] [RingHomSurjective σ] (hsf : StablyFreeProjectives R)
    (hpd : ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
      ∃ n, HasProjectiveDimensionLT (ModuleCat.of R M) n) (X : NilObject σ) : X ∼ zero := by
  obtain ⟨V, n, hV, h0, hVn, hf⟩ := exists_image_filtration X
  have hex (i : Fin n) : ∃ k, HasProjectiveDimensionLT (ModuleCat.of R (Gr V i)) k :=
    hpd (Gr V i)
  choose k hk using hex
  refine rel_zero_of_dimension hsf (Finset.univ.sup k) X V n hV h0 hVn hf fun i hi => ?_
  have h1 := hk ⟨i, hi⟩
  have h2 := Finset.le_sup (f := k) (Finset.mem_univ (⟨i, hi⟩ : Fin n))
  exact hasProjectiveDimensionLT_of_ge _ (k ⟨i, hi⟩) _ (by omega)

end NilObject

end Novikov.Fibering
