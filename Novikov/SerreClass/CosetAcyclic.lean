module

public import Novikov.SerreClass.CosetTower
public import Novikov.StableSmoothing.CosetHomotopy

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

namespace Novikov.Serre.Coset

open Novikov.PontryaginDef

variable {G : SimplexCategoryᵒᵖ ⥤ GrpCat.{0}} {K L M : SubS G}

theorem acy_transfer {X Y : SSet.{0}} (p : X ⟶ Y) {n N : ℕ} (hN : N ≠ 0)
    (fib : ∀ m, Y _⦋m⦌ → Finset (X _⦋m⦌))
    (mem : ∀ m y x, x ∈ fib m y ↔ p.app _ x = y)
    (card : ∀ m y, (fib m y).card = N)
    (inj : ∀ m (i : Fin (m + 2)) (y : Y _⦋m + 1⦌), Set.InjOn (X.δ i) (fib (m + 1) y))
    (h : Acy n X) : Acy n Y := by
  classical
  let τ : ∀ m, freeSimplicialChain Y m →ₗ[ℚ] freeSimplicialChain X m := fun m =>
    Finsupp.linearCombination ℚ fun y => ∑ x ∈ fib m y, Finsupp.single x 1
  have τs : ∀ m y, τ m (Finsupp.single y 1) = ∑ x ∈ fib m y, Finsupp.single x 1 := by
    intro m y
    simp only [τ, Finsupp.linearCombination_single, one_smul]
  have face : ∀ m (i : Fin (m + 2)) (y : Y _⦋m + 1⦌),
      (fib (m + 1) y).image (X.δ i) = fib m (Y.δ i y) := by
    intro m i y
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
      rw [mem] at hx' ⊢
      rw [← hx']
      exact ConcreteCategory.congr_hom (p.naturality (SimplexCategory.δ i).op) x'
    · rw [Finset.card_image_of_injOn (inj m i y), card, card]
  have comm : ∀ m, (freeSimplicialBoundary X m).comp (τ (m + 1)) =
      (τ m).comp (freeSimplicialBoundary Y m) := by
    intro m
    refine Finsupp.lhom_ext fun y a => ?_
    have e : Finsupp.single y a = a • Finsupp.single y (1 : ℚ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e, map_smul, map_smul]
    refine congrArg (a • ·) ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, τs, map_sum,
      freeSimplicialBoundary_single]
    simp only [freeSimplicialBoundary_single, map_sum, map_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.smul_sum, τs, ← face m i y, Finset.sum_image (inj m i y)]
  have push : ∀ m, (freeSimplicialMap p m).comp (τ m) = (N : ℚ) • LinearMap.id := by
    intro m
    refine Finsupp.lhom_ext fun y a => ?_
    have e : Finsupp.single y a = a • Finsupp.single y (1 : ℚ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e, map_smul, map_smul]
    refine congrArg (a • ·) ?_
    rw [LinearMap.comp_apply, τs, map_sum, LinearMap.smul_apply, LinearMap.id_apply]
    have each : ∀ x ∈ fib m y, freeSimplicialMap p m (Finsupp.single x 1) =
        Finsupp.single y 1 := by
      intro x hx
      rw [freeSimplicialMap_single, (mem m y x).mp hx]
    rw [Finset.sum_congr rfl each, Finset.sum_const, card, ← Nat.cast_smul_eq_nsmul ℚ]
  intro j hj z hz
  have cyc : freeSimplicialBoundary X j (τ (j + 1) z) = 0 := by
    have e := LinearMap.congr_fun (comm j) z
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hz, map_zero] at e
    exact e
  obtain ⟨b, hb⟩ := h j hj _ cyc
  refine ⟨(N : ℚ)⁻¹ • freeSimplicialMap p (j + 2) b, ?_⟩
  have e := LinearMap.congr_fun (push (j + 1)) z
  rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, ← hb,
    ← freeSimplicialMap_boundary] at e
  rw [map_smul, e, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN), one_smul]

def extendLast {a b : ℕ} (f : ⦋a⦌ ⟶ ⦋b⦌) : ⦋a + 1⦌ ⟶ ⦋b + 1⦌ :=
  SimplexCategory.mkHom
    { toFun := fun i => Fin.lastCases (motive := fun _ => Fin (b + 2)) (Fin.last (b + 1))
        (fun i => (f.toOrderHom i : Fin (b + 1)).castSucc) i
      monotone' := by
        intro x y h
        induction y using Fin.lastCases with
        | last =>
          simp only [Fin.lastCases_last]
          exact Fin.le_last _
        | cast y =>
          induction x using Fin.lastCases with
          | last => exact absurd h (not_le.mpr (Fin.castSucc_lt_last y))
          | cast x =>
            simp only [Fin.lastCases_castSucc]
            exact Fin.castSucc_le_castSucc_iff.mpr
              (f.toOrderHom.monotone (Fin.castSucc_le_castSucc_iff.mp h)) }

theorem extendLast_last {a b : ℕ} (f : ⦋a⦌ ⟶ ⦋b⦌) :
    (extendLast f).toOrderHom (Fin.last (a + 1)) = Fin.last (b + 1) := by
  change Fin.lastCases (motive := fun _ => Fin (b + 2)) (Fin.last (b + 1)) _
    (Fin.last (a + 1)) = _
  exact Fin.lastCases_last

theorem extendLast_castSucc {a b : ℕ} (f : ⦋a⦌ ⟶ ⦋b⦌) (i : Fin (a + 1)) :
    (extendLast f).toOrderHom i.castSucc = (f.toOrderHom i : Fin (b + 1)).castSucc := by
  change Fin.lastCases (motive := fun _ => Fin (b + 2)) (Fin.last (b + 1)) _ i.castSucc = _
  exact Fin.lastCases_castSucc i

theorem simplexHom_ext {a b : ℕ} {f g : ⦋a⦌ ⟶ ⦋b⦌}
    (h : ∀ i : Fin (a + 1), f.toOrderHom i = g.toOrderHom i) : f = g :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h))

theorem extendLast_id (a : ℕ) : extendLast (𝟙 ⦋a⦌) = 𝟙 ⦋a + 1⦌ := by
  refine simplexHom_ext fun i => ?_
  induction i using Fin.lastCases with
  | last => exact extendLast_last _
  | cast i => exact extendLast_castSucc _ i

theorem extendLast_comp {a b c : ℕ} (f : ⦋a⦌ ⟶ ⦋b⦌) (g : ⦋b⦌ ⟶ ⦋c⦌) :
    extendLast (f ≫ g) = extendLast f ≫ extendLast g := by
  refine simplexHom_ext fun i => ?_
  induction i using Fin.lastCases with
  | last =>
    refine (extendLast_last _).trans ?_
    change Fin.last (c + 1) = (extendLast g).toOrderHom ((extendLast f).toOrderHom (Fin.last _))
    rw [extendLast_last, extendLast_last]
  | cast i =>
    refine (extendLast_castSucc _ i).trans ?_
    change ((f ≫ g).toOrderHom i).castSucc =
      (extendLast g).toOrderHom ((extendLast f).toOrderHom i.castSucc)
    rw [extendLast_castSucc, extendLast_castSucc]
    rfl

theorem extendLast_δ {m : ℕ} (i : Fin (m + 2)) :
    extendLast (SimplexCategory.δ i) = SimplexCategory.δ i.castSucc := by
  refine simplexHom_ext fun t => ?_
  induction t using Fin.lastCases with
  | last =>
    refine (extendLast_last _).trans ?_
    change Fin.last (m + 2) = i.castSucc.succAbove (Fin.last (m + 1))
    rw [Fin.succAbove_of_le_castSucc, Fin.succ_last]
    rw [Fin.castSucc_le_castSucc_iff]
    exact Fin.le_last i
  | cast t =>
    refine (extendLast_castSucc _ t).trans ?_
    change (i.succAbove t).castSucc = i.castSucc.succAbove t.castSucc
    rw [Fin.castSucc_succAbove_castSucc]

theorem δ_last_extendLast {a b : ℕ} (f : ⦋a⦌ ⟶ ⦋b⦌) :
    SimplexCategory.δ (Fin.last (a + 1)) ≫ extendLast f =
      f ≫ SimplexCategory.δ (Fin.last (b + 1)) := by
  refine simplexHom_ext fun t => ?_
  change (extendLast f).toOrderHom ((Fin.last (a + 1)).succAbove t) =
    (Fin.last (b + 1)).succAbove (f.toOrderHom t)
  rw [Fin.succAbove_last, Fin.succAbove_last, extendLast_castSucc]

def decFunctor : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ where
  obj n := op ⦋n.unop.len + 1⦌
  map θ := (extendLast θ.unop).op
  map_id n := congrArg Quiver.Hom.op (extendLast_id n.unop.len)
  map_comp θ φ := congrArg Quiver.Hom.op (extendLast_comp φ.unop θ.unop)

def Dec (G : SimplexCategoryᵒᵖ ⥤ GrpCat.{0}) : SimplexCategoryᵒᵖ ⥤ GrpCat.{0} := decFunctor ⋙ G

def lastVertex (n : ℕ) : ⦋0⦌ ⟶ ⦋n⦌ := SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)

theorem lastVertex_extendLast {a b : ℕ} (f : ⦋a⦌ ⟶ ⦋b⦌) :
    lastVertex (a + 1) ≫ extendLast f = lastVertex (b + 1) :=
  simplexHom_ext fun _ => extendLast_last f

def decK (K L : SubS G) : SubS (Dec G) where
  S n := K.S (n + 1) ⊓ (L.S 0).comap (pull (G := G) (lastVertex (n + 1)))
  closed {a b} f x hx := by
    let y : G.obj (op ⦋b + 1⦌) := x
    have h : y ∈ K.S (b + 1) ∧ pull (G := G) (lastVertex (b + 1)) y ∈ L.S 0 := hx
    change pull (G := G) (extendLast f) y ∈ K.S (a + 1) ∧
      pull (G := G) (lastVertex (a + 1)) (pull (G := G) (extendLast f) y) ∈ L.S 0
    refine ⟨K.closed _ _ h.1, ?_⟩
    rw [pull_pull, lastVertex_extendLast]
    exact h.2

def decL (K L : SubS G) : SubS (Dec G) where
  S n := (decK K L).S n ⊓ L.S (n + 1)
  closed f x hx := ⟨(decK K L).closed f x hx.1, L.closed (extendLast f) x hx.2⟩

def decM (K L : SubS G) : SubS (Dec G) where
  S n := (decK K L).S n ⊓ (L.S n).comap (pull (G := G) (SimplexCategory.δ (Fin.last (n + 1))))
  closed {a b} f x hx := by
    let y : G.obj (op ⦋b + 1⦌) := x
    have h : pull (G := G) (SimplexCategory.δ (Fin.last (b + 1))) y ∈ L.S b := hx.2
    refine ⟨(decK K L).closed f x hx.1, ?_⟩
    change pull (G := G) (SimplexCategory.δ (Fin.last (a + 1)))
      (pull (G := G) (extendLast f) y) ∈ L.S a
    rw [pull_pull, δ_last_extendLast, ← pull_pull]
    exact L.closed f _ h

theorem decL_le_decM : decL K L ≤ decM K L := fun _ _ h =>
  ⟨h.1, L.closed _ _ h.2⟩

theorem decM_le_decK : decM K L ≤ decK K L := fun _ _ h => h.1

def decFace (K L : SubS G) (m : ℕ) (g : (decK K L).S m) : K.S m :=
  ⟨d (G := G) (Fin.last (m + 1)) (show G.obj (op ⦋m + 1⦌) from g.1),
    K.closed _ _ (show g.1 ∈ (decK K L).S m from g.2).1⟩

theorem decFace_rel (m : ℕ) (x y : (decK K L).S m)
    (r : x⁻¹ * y ∈ ((decM K L).S m).subgroupOf ((decK K L).S m)) :
    (decFace K L m x)⁻¹ * decFace K L m y ∈ (L.S m).subgroupOf (K.S m) := by
  let x' : G.obj (op ⦋m + 1⦌) := x.1
  let y' : G.obj (op ⦋m + 1⦌) := y.1
  have h : d (G := G) (Fin.last (m + 1)) (x'⁻¹ * y') ∈ L.S m := r.2
  rw [map_mul, map_inv] at h
  exact h

def decBase (K L : SubS G) : cos (decK K L) (decM K L) ⟶ cos K L where
  app n := TypeCat.ofHom (Quotient.map' (decFace K L n.unop.len) fun x y r => by
    rw [QuotientGroup.leftRel_apply] at r ⊢
    exact decFace_rel _ x y r)
  naturality n m θ := by
    apply ConcreteCategory.hom_ext
    intro x
    induction x using Quotient.inductionOn' with
    | h a =>
      refine congrArg QuotientGroup.mk (Subtype.ext ?_)
      let a' : G.obj (op ⦋n.unop.len + 1⦌) := a.1
      change pull (G := G) (SimplexCategory.δ (Fin.last (m.unop.len + 1)))
          (pull (G := G) (extendLast θ.unop) a') =
        pull (G := G) θ.unop (pull (G := G) (SimplexCategory.δ (Fin.last (n.unop.len + 1))) a')
      rw [pull_pull, pull_pull, δ_last_extendLast]

theorem decBase_mk (m : ℕ) (g : (Dec G).obj (op ⦋m⦌)) (hg : g ∈ (decK K L).S m) :
    (decBase K L).app (op ⦋m⦌) (mk (decK K L) (decM K L) g hg) =
      mk K L (decFace K L m ⟨g, hg⟩).1 (decFace K L m ⟨g, hg⟩).2 :=
  rfl

theorem bijective_decBase (conn : TrivPi K L 0) (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((decBase K L).app n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = op ⦋m⦌ := ⟨n.unop.len, rfl⟩
  constructor
  · intro a b h
    obtain ⟨g, hg, rfl⟩ := mk_surjective (K := decK K L) (L := decM K L) (n := m) a
    obtain ⟨g', hg', rfl⟩ := mk_surjective (K := decK K L) (L := decM K L) (n := m) b
    rw [decBase_mk, decBase_mk, mk_eq_mk] at h
    have p : g⁻¹ * g' ∈ (decK K L).S m := mul_mem (inv_mem hg) hg'
    refine (mk_eq_mk hg hg').mpr ⟨p, ?_⟩
    let g1 : G.obj (op ⦋m + 1⦌) := g
    let g2 : G.obj (op ⦋m + 1⦌) := g'
    change d (G := G) (Fin.last (m + 1)) (g1⁻¹ * g2) ∈ L.S m
    rw [map_mul, map_inv]
    exact h
  · intro b
    obtain ⟨x, hx, rfl⟩ := mk_surjective (K := K) (L := L) (n := m) b
    set c : G.obj (op ⦋0⦌) := pull (lastVertex m) x with hc
    have cK : c ∈ K.S 0 := K.closed _ _ hx
    obtain ⟨w, hw, low, top⟩ := conn c ⟨cK, fun a ha => absurd ha (Nat.not_lt_zero a)⟩
    have m0 : d 0 w ∈ L.S 0 := low 0 (by decide)
    have top' : d 1 w = c := top
    let e : G.obj (op ⦋1⦌) := w * (s 0 c)⁻¹
    have e1 : d 1 e = 1 := by
      change d 1 (w * (s 0 c)⁻¹) = 1
      rw [map_mul, map_inv, top', show d 1 (s 0 c) = c from d_s_succ (0 : Fin 1) c,
        mul_inv_cancel]
    have e0 : d 0 e = d 0 w * c⁻¹ := by
      change d 0 (w * (s 0 c)⁻¹) = _
      rw [map_mul, map_inv, show d 0 (s 0 c) = c from d_s_self (0 : Fin 1) c]
    have eK : e ∈ K.S 1 := mul_mem hw (inv_mem (K.closed _ _ cK))
    let r : ⦋m + 1⦌ ⟶ ⦋1⦌ := SimplexCategory.mkHom
      { toFun := fun i => if i = Fin.last (m + 1) then 1 else 0
        monotone' := by
          intro a b h
          change (if a = Fin.last (m + 1) then (1 : Fin 2) else 0) ≤
            if b = Fin.last (m + 1) then 1 else 0
          by_cases hb : b = Fin.last (m + 1)
          · rw [ite_eq_left hb]
            exact Fin.le_last _
          have ha : a ≠ Fin.last (m + 1) := fun e => hb (le_antisymm (Fin.le_last _) (e ▸ h))
          rw [ite_eq_right ha, ite_eq_right hb] }
    have r_last : lastVertex (m + 1) ≫ r = SimplexCategory.δ 0 := by
      refine simplexHom_ext fun t => ?_
      obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) _ _
      change (if Fin.last (m + 1) = Fin.last (m + 1) then (1 : Fin 2) else 0) =
        (0 : Fin 2).succAbove 0
      rw [ite_eq_left rfl]
      rfl
    have r_face : SimplexCategory.δ (Fin.last (m + 1)) ≫ r =
        SimplexCategory.const ⦋m⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ 1 := by
      refine simplexHom_ext fun t => ?_
      change (if (Fin.last (m + 1)).succAbove t = Fin.last (m + 1) then (1 : Fin 2) else 0) =
        (1 : Fin 2).succAbove 0
      rw [Fin.succAbove_last, ite_eq_right (Fin.castSucc_lt_last t).ne]
      rfl
    let g : G.obj (op ⦋m + 1⦌) := pull r e * s (Fin.last m) x
    have face_g : d (Fin.last (m + 1)) g = x := by
      change d (Fin.last (m + 1)) (pull r e * s (Fin.last m) x) = x
      rw [map_mul, show d (Fin.last (m + 1)) (s (Fin.last m) x) = x from by
        rw [← Fin.succ_last]
        exact d_s_succ (Fin.last m) x,
        show d (Fin.last (m + 1)) (pull r e) = 1 from by
          rw [pull_pull, r_face, ← pull_pull]
          change pull _ (d 1 e) = 1
          rw [e1, map_one], one_mul]
    have vert_g : pull (lastVertex (m + 1)) g = d 0 w := by
      change pull (lastVertex (m + 1)) (pull r e * s (Fin.last m) x) = d 0 w
      have v : pull (lastVertex (m + 1)) (s (Fin.last m) x) = c := by
        rw [pull_pull, hc]
        refine congrArg (fun f => pull f x) (simplexHom_ext fun t => ?_)
        change (Fin.last m).predAbove (Fin.last (m + 1)) = Fin.last m
        rw [Fin.predAbove_last_apply]
        simp
      rw [map_mul, v, pull_pull, r_last]
      change d 0 e * c = d 0 w
      rw [e0, inv_mul_cancel_right]
    have gK : g ∈ (decK K L).S m := by
      refine ⟨mul_mem (K.closed _ _ eK) (K.closed _ _ hx), ?_⟩
      change pull (lastVertex (m + 1)) g ∈ L.S 0
      rw [vert_g]
      exact m0
    let g' : (Dec G).obj (op ⦋m⦌) := g
    refine ⟨mk (decK K L) (decM K L) (n := m) g' gK, (decBase_mk m g' gK).trans ?_⟩
    refine (mk_eq_mk _ _).mpr ?_
    change (d (G := G) (Fin.last (m + 1)) g)⁻¹ * x ∈ L.S m
    rw [face_g, inv_mul_cancel]
    exact one_mem _

def decS (m : ℕ) (g : (Dec G).obj (op ⦋m⦌)) : (Dec G).obj (op ⦋m + 1⦌) :=
  s (G := G) (Fin.last (m + 1)) (show G.obj (op ⦋m + 1⦌) from g)

theorem dec_contractible (N : ℕ) : Acy N (cos (decK K L) (decL K L)) := by
  have mem : ∀ (m : ℕ) (g : (Dec G).obj (op ⦋m⦌)), g ∈ (decK K L).S m →
      decS m g ∈ (decK K L).S (m + 1) := by
    intro m g hg
    let y : G.obj (op ⦋m + 1⦌) := g
    have h : y ∈ K.S (m + 1) ∧ pull (G := G) (lastVertex (m + 1)) y ∈ L.S 0 := hg
    change s (G := G) (Fin.last (m + 1)) y ∈ K.S (m + 2) ∧
      pull (G := G) (lastVertex (m + 2)) (s (G := G) (Fin.last (m + 1)) y) ∈ L.S 0
    refine ⟨K.closed _ _ h.1, ?_⟩
    have e : pull (G := G) (lastVertex (m + 2)) (s (G := G) (Fin.last (m + 1)) y) =
        pull (G := G) (lastVertex (m + 1)) y := by
      rw [pull_pull]
      refine congrArg (fun f => pull (G := G) f y) (simplexHom_ext fun t => ?_)
      change (Fin.last (m + 1)).predAbove (Fin.last (m + 2)) = Fin.last (m + 1)
      rw [Fin.predAbove_last_apply]
      simp
    rw [e]
    exact h.2
  have step : ∀ m, ∃ f : (cos (decK K L) (decL K L)) _⦋m⦌ →
      (cos (decK K L) (decL K L)) _⦋m + 1⦌,
      ∀ (g : (Dec G).obj (op ⦋m⦌)) (hg : g ∈ (decK K L).S m),
        f (mk (decK K L) (decL K L) (n := m) g hg) =
          mk (decK K L) (decL K L) (n := m + 1) (decS m g) (mem m g hg) := by
    intro m
    let φ : (decK K L).S m → (decK K L).S (m + 1) := fun g => ⟨decS m g.1, mem m g.1 g.2⟩
    refine ⟨Quotient.map' φ fun x y r => ?_, fun _ _ => rfl⟩
    rw [QuotientGroup.leftRel_apply] at r ⊢
    let x' : G.obj (op ⦋m + 1⦌) := x.1
    let y' : G.obj (op ⦋m + 1⦌) := y.1
    have hr : x'⁻¹ * y' ∈ L.S (m + 1) := r.2
    have p : (φ x).1⁻¹ * (φ y).1 ∈ (decK K L).S (m + 1) := mul_mem (inv_mem (φ x).2) (φ y).2
    refine ⟨p, ?_⟩
    change (s (G := G) (Fin.last (m + 1)) x')⁻¹ * s (G := G) (Fin.last (m + 1)) y' ∈ L.S (m + 2)
    rw [← map_inv, ← map_mul]
    exact L.closed _ _ hr
  choose f hf using step
  refine acy_of_top_cone f (fun m x => ?_) (fun m x i => ?_) N
  · obtain ⟨g, hg, rfl⟩ := mk_surjective x
    refine (congrArg _ (hf m g hg)).trans ((δ_mk ..).trans ?_)
    refine congrArg QuotientGroup.mk (Subtype.ext ?_)
    let y : G.obj (op ⦋m + 1⦌) := g
    change pull (G := G) (extendLast (SimplexCategory.δ (Fin.last (m + 1))))
      (s (G := G) (Fin.last (m + 1)) y) = y
    rw [extendLast_δ]
    exact d_s_self (Fin.last (m + 1)) y
  · obtain ⟨g, hg, rfl⟩ := mk_surjective x
    refine (congrArg _ (hf (m + 1) g hg)).trans ((δ_mk ..).trans ?_)
    refine Eq.trans ?_ (congrArg (f m) (δ_mk ..)).symm
    refine Eq.trans ?_ (hf m _ _).symm
    refine congrArg QuotientGroup.mk (Subtype.ext ?_)
    let y : G.obj (op ⦋m + 2⦌) := g
    change pull (G := G) (extendLast (SimplexCategory.δ i.castSucc))
        (s (G := G) (Fin.last (m + 2)) y) =
      s (G := G) (Fin.last (m + 1)) (pull (G := G) (extendLast (SimplexCategory.δ i)) y)
    rw [extendLast_δ, extendLast_δ]
    have h := d_s_of_le (G := G) (m := m + 1) (i := i.castSucc) (j := Fin.last (m + 1))
      (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i)) y
    rwa [Fin.succ_last] at h

theorem dec_faces {k : ℕ} (g : G.obj (op ⦋k + 1⦌)) (hg : g ∈ (E (decM K L) (decL K L) k).S k)
    (i : Fin (k + 2)) : d i g ∈ L.S k := by
  have gM : g ∈ (decM K L).S k := hg.1
  induction i using Fin.lastCases with
  | last => exact gM.2
  | cast i =>
    cases k with
    | zero =>
      obtain rfl : i = 0 := Fin.ext (by omega)
      have e : SimplexCategory.δ (Fin.castSucc (0 : Fin 1)) = lastVertex 1 := by
        refine simplexHom_ext fun t => ?_
        obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) _ _
        rfl
      change pull (SimplexCategory.δ (Fin.castSucc (0 : Fin 1))) g ∈ L.S 0
      rw [e]
      exact gM.1.2
    | succ k =>
      have h := hg.2 k (Nat.lt_succ_self k) (SimplexCategory.δ i)
      change pull (G := G) (extendLast (SimplexCategory.δ i)) g ∈
        (decL K L).S k at h
      rw [extendLast_δ] at h
      exact h.2

theorem dec_sphere {k : ℕ} (g : G.obj (op ⦋k + 1⦌))
    (hg : g ∈ (E (decM K L) (decL K L) k).S k) : g ∈ (E K L (k + 1)).S (k + 1) := by
  have gM : g ∈ (decM K L).S k := hg.1
  refine ⟨gM.1.1, fun a ha f => ?_⟩
  obtain ⟨i, hi⟩ := exists_miss f ha
  exact pull_mem_of_miss i (dec_faces g hg i) f hi

theorem dec_null {k : ℕ} (g : G.obj (op ⦋k + 1⦌))
    (hg : g ∈ (E (decM K L) (decL K L) k).S k) (hn : g ∈ Null K L (k + 1)) :
    g ∈ Null (decM K L) (decL K L) k := by
  obtain ⟨w, hw, low, top⟩ := hn
  have gM : g ∈ (decM K L).S k := hg.1
  have gf := dec_faces g hg
  let j : Fin (k + 2) := Fin.last (k + 1)
  have jc : j.castSucc ≠ Fin.last (k + 2) := (Fin.castSucc_lt_last _).ne
  have js : j.succ = Fin.last (k + 2) := Fin.succ_last _
  obtain ⟨v, vK, vother, vb, va⟩ := swap_faces (G := G) (K := K) (L := L) hw j
    (fun i _ h2 => low i (fun e => h2 (e.trans js.symm))) j.succ j.castSucc (Or.inr rfl)
    (Or.inl rfl)
  rw [js, top] at vb
  rw [js] at va
  have vlast : d (Fin.last (k + 2)) v ∈ L.S (k + 1) := by
    rw [va]
    exact low _ jc
  have vvert : pull (lastVertex (k + 2)) v ∈ L.S 0 := by
    have z1 : (0 : Fin (k + 3)) ≠ j.castSucc := fun e => by
      have := congrArg Fin.val e
      simp [j] at this
    have z2 : (0 : Fin (k + 3)) ≠ j.succ := fun e => by
      have := congrArg Fin.val e
      simp [j] at this
    refine pull_mem_of_miss (0 : Fin (k + 3)) (vother 0 z1 z2) _ fun _ => ?_
    exact Fin.last_pos.ne'
  have vM : v ∈ (decM K L).S (k + 1) := ⟨⟨vK, vvert⟩, vlast⟩
  refine ⟨v, vM, fun i hi => ?_, ?_⟩
  · have ic : i.castSucc ≠ j.castSucc := fun e => hi (Fin.castSucc_injective _ e)
    have is : i.castSucc ≠ j.succ := fun e => (Fin.castSucc_lt_last i).ne (e.trans js)
    have mem : d i.castSucc v ∈ L.S (k + 1) := vother _ ic is
    change pull (G := G) (extendLast (SimplexCategory.δ i)) v ∈ (decL K L).S k
    rw [extendLast_δ]
    refine ⟨?_, mem⟩
    have h := (decK K L).closed (SimplexCategory.δ i) v vM.1
    change pull (G := G) (extendLast (SimplexCategory.δ i)) v ∈ (decK K L).S k at h
    rwa [extendLast_δ] at h
  · change pull (G := G) (extendLast (SimplexCategory.δ (Fin.last (k + 1)))) v = g
    rw [extendLast_δ]
    exact vb

theorem acy_of_iso {X Y : SSet.{0}} (f : X ⟶ Y) (h : ∀ n, Function.Bijective (f.app n))
    {N : ℕ} (hX : Acy N X) : Acy N Y := by
  have : ∀ n, IsIso (f.app n) := fun n => (isIso_iff_bijective _).mpr (h n)
  have : IsIso f := NatIso.isIso_of_isIso_app f
  refine (acy_of_bijective f fun j _ => ⟨fun a b e => ?_, fun z => ?_⟩).1 hX
  · have e' := congrArg (freeHomologyMap (inv f) j) e
    rwa [← freeHomologyMap_comp_apply, ← freeHomologyMap_comp_apply, IsIso.hom_inv_id,
      freeHomologyMap_id_apply, freeHomologyMap_id_apply] at e'
  · refine ⟨freeHomologyMap (inv f) j z, ?_⟩
    rw [← freeHomologyMap_comp_apply, IsIso.inv_hom_id, freeHomologyMap_id_apply]

theorem vertex_equiv {n : ℕ} (μ : (Dec G).obj (op ⦋n⦌)) (hμ : μ ∈ (decM K L).S n)
    (i j : Fin (n + 1)) :
    (pull (G := Dec G) (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) μ)⁻¹ *
      pull (G := Dec G) (SimplexCategory.const ⦋0⦌ ⦋n⦌ j) μ ∈ Null (decM K L) (decL K L) 0 := by
  have le : ∀ i j : Fin (n + 1), i ≤ j →
      (pull (G := Dec G) (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) μ)⁻¹ *
        pull (G := Dec G) (SimplexCategory.const ⦋0⦌ ⦋n⦌ j) μ ∈
          Null (decM K L) (decL K L) 0 := by
    intro i j h
    let e : (Dec G).obj (op ⦋1⦌) := pull (G := Dec G) (SimplexCategory.mkOfLe i j h) μ
    have eM : e ∈ (decM K L).S 1 := (decM K L).closed _ _ hμ
    set vi := pull (G := Dec G) (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) μ with hvi
    set vj := pull (G := Dec G) (SimplexCategory.const ⦋0⦌ ⦋n⦌ j) μ with hvj
    have viM : vi ∈ (decM K L).S 0 := (decM K L).closed _ _ hμ
    have e1 : d (G := Dec G) 1 e = vi := by
      rw [hvi]
      change pull (G := Dec G) (SimplexCategory.δ 1)
        (pull (G := Dec G) (SimplexCategory.mkOfLe i j h) μ) = _
      rw [pull_pull]
      refine congrArg (fun f => pull (G := Dec G) f μ) (simplexHom_ext fun t => ?_)
      obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl
    have e0 : d (G := Dec G) 0 e = vj := by
      rw [hvj]
      change pull (G := Dec G) (SimplexCategory.δ 0)
        (pull (G := Dec G) (SimplexCategory.mkOfLe i j h) μ) = _
      rw [pull_pull]
      refine congrArg (fun f => pull (G := Dec G) f μ) (simplexHom_ext fun t => ?_)
      obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl
    let w : (Dec G).obj (op ⦋1⦌) := (s (G := Dec G) 0 vi)⁻¹ * e
    have wM : w ∈ (decM K L).S 1 := mul_mem (inv_mem ((decM K L).closed _ _ viM)) eM
    have w1 : d (G := Dec G) 1 w = 1 := by
      change d (G := Dec G) 1 ((s (G := Dec G) 0 vi)⁻¹ * e) = 1
      rw [map_mul, map_inv, e1,
        show d (G := Dec G) 1 (s (G := Dec G) 0 vi) = vi from d_s_succ (0 : Fin 1) vi,
        inv_mul_cancel]
    have w0 : d (G := Dec G) 0 w = vi⁻¹ * vj := by
      change d (G := Dec G) 0 ((s (G := Dec G) 0 vi)⁻¹ * e) = _
      rw [map_mul, map_inv, e0,
        show d (G := Dec G) 0 (s (G := Dec G) 0 vi) = vi from d_s_self (0 : Fin 1) vi]
    obtain ⟨v, vM, _, vb, va⟩ := swap_faces (G := Dec G) (K := decM K L) (L := decL K L) wM
      (0 : Fin 1) (fun k h1 h2 => by
        revert h1 h2
        fin_cases k <;> simp) 0 1 (Or.inl rfl) (Or.inr rfl)
    refine ⟨v, vM, fun k hk => ?_, ?_⟩
    · obtain rfl : k = 0 := by
        revert hk
        fin_cases k <;> simp
      rw [va, w1]
      exact one_mem _
    · change d (G := Dec G) 1 v = vi⁻¹ * vj
      rw [vb, w0]
  rcases le_total i j with h | h
  · exact le i j h
  · have := inv_mem (le j i h)
    rwa [mul_inv_rev, inv_inv] at this

theorem decM_transfer {N n : ℕ}
    (fin : FinPi (decM K L) (decL K L) 0)
    (h : Acy n (cos (decK K L) (T (decM K L) (decL K L) 0))) (hn : N = n) :
    Acy N (cos (decK K L) (decM K L)) := by
  classical
  subst hn
  set D := decK K L with hD
  set M := decM K L with hM
  set LD := decL K L with hLD
  set N0 := Null M LD 0 with hN0
  have M0M : T M LD 0 ≤ M := fun m g hg => by
    have := T_le_E (K := M) (L := LD) 0 m hg
    rwa [E_zero] at this
  have MD : M ≤ D := decM_le_decK
  have fin' : Finite (M.S 0 ⧸ N0.subgroupOf (M.S 0)) := by
    have := fin
    rw [FinPi, E_zero] at this
    exact this
  have card0 : Nat.card (M.S 0 ⧸ N0.subgroupOf (M.S 0)) ≠ 0 := Nat.card_pos.ne'
  have fibre : ∀ (m : ℕ) (y : (cos D M) _⦋m⦌),
      ∃ Φ : M.S 0 ⧸ N0.subgroupOf (M.S 0) → (cos D (T M LD 0)) _⦋m⦌,
        Function.Injective Φ ∧ ∀ x, (∃ q, Φ q = x) ↔ (cosetProj M0M).app _ x = y := by
    intro m y
    obtain ⟨u, hu, rfl⟩ := mk_surjective y
    let constant : M.S 0 → (Dec G).obj (op ⦋m⦌) := fun v =>
      pull (G := Dec G) (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0) v.1
    have cM : ∀ v, constant v ∈ M.S m := fun v => M.closed _ _ v.2
    have vert : ∀ (v : M.S 0) (j : Fin (m + 1)),
        pull (G := Dec G) (SimplexCategory.const ⦋0⦌ ⦋m⦌ j) (constant v) = v.1 := by
      intro v j
      change pull (G := Dec G) _ (pull (G := Dec G) _ v.1) = v.1
      rw [pull_pull]
      have e : SimplexCategory.const ⦋0⦌ ⦋m⦌ j ≫ SimplexCategory.const ⦋m⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ :=
        simplexHom_ext fun t => by
          have : Subsingleton (Fin (⦋0⦌.len + 1)) := by
            change Subsingleton (Fin 1)
            infer_instance
          exact Subsingleton.elim _ _
      rw [e, pull_id]
    have mem0 : ∀ μ : (Dec G).obj (op ⦋m⦌), μ ∈ M.S m →
        (∀ j : Fin (m + 1), pull (G := Dec G) (SimplexCategory.const ⦋0⦌ ⦋m⦌ j) μ ∈ N0) →
        μ ∈ (T M LD 0).S m := by
      intro μ hμ hv
      refine ⟨⟨hμ, fun a ha => absurd ha (Nat.not_lt_zero a)⟩, fun f => ?_⟩
      have e : f = SimplexCategory.const ⦋0⦌ ⦋m⦌ (f.toOrderHom (0 : Fin 1)) :=
        simplexHom_ext fun t => by
          obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) _ _
          rfl
      rw [e]
      exact hv _
    have allv : ∀ μ : (Dec G).obj (op ⦋m⦌), μ ∈ M.S m → ∀ k : Fin (m + 1),
        pull (G := Dec G) (SimplexCategory.const ⦋0⦌ ⦋m⦌ k) μ ∈ N0 →
        ∀ j : Fin (m + 1), pull (G := Dec G) (SimplexCategory.const ⦋0⦌ ⦋m⦌ j) μ ∈ N0 := by
      intro μ hμ k hk j
      have h := mul_mem hk (vertex_equiv (K := K) (L := L) μ hμ k j)
      rwa [mul_inv_cancel_left] at h
    let Φ : M.S 0 ⧸ N0.subgroupOf (M.S 0) → (cos D (T M LD 0)) _⦋m⦌ := fun q =>
      mk D (T M LD 0) (n := m) (u * constant q.out) (mul_mem hu (MD m (cM _)))
    refine ⟨Φ, fun q q' e => ?_, fun x => ⟨?_, fun hx => ?_⟩⟩
    · have e' := (mk_eq_mk _ _).mp e
      change (u * constant q.out)⁻¹ * (u * constant q'.out) ∈ (T M LD 0).S m at e'
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left] at e'
      have v := e'.2 (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0)
      rw [map_mul, map_inv, vert, vert] at v
      rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
      exact QuotientGroup.eq.mpr v
    · rintro ⟨q, rfl⟩
      change mk D M (n := m) (u * constant q.out) _ = mk D M u hu
      rw [mk_eq_mk, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      exact inv_mem (cM _)
    · obtain ⟨g, hg, rfl⟩ := mk_surjective x
      change mk D M g hg = mk D M u hu at hx
      have hμ : u⁻¹ * g ∈ M.S m := by
        have h := inv_mem ((mk_eq_mk _ _).mp hx)
        rwa [mul_inv_rev, inv_inv] at h
      set μ := u⁻¹ * g with hμdef
      let v : M.S 0 := ⟨pull (G := Dec G) (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0) μ, M.closed _ _ hμ⟩
      let q : M.S 0 ⧸ N0.subgroupOf (M.S 0) := QuotientGroup.mk v
      have qv : q.out.1⁻¹ * v.1 ∈ N0 := by
        have e : (QuotientGroup.mk q.out : M.S 0 ⧸ N0.subgroupOf (M.S 0)) =
            QuotientGroup.mk v := QuotientGroup.out_eq' q
        have e' := QuotientGroup.eq.mp e
        exact e'
      refine ⟨q, (mk_eq_mk _ _).mpr ?_⟩
      have e : (u * constant q.out)⁻¹ * g = (constant q.out)⁻¹ * μ := by
        rw [hμdef]
        group
      rw [e]
      refine mem0 _ (mul_mem (inv_mem (cM _)) hμ) fun j => ?_
      rw [map_mul, map_inv, vert]
      have h := mul_mem qv (vertex_equiv (K := K) (L := L) μ hμ 0 j)
      change q.out.1⁻¹ * v.1 * (v.1⁻¹ * _) ∈ N0 at h
      rwa [mul_assoc, mul_inv_cancel_left] at h
  choose Φ Φinj Φmem using fibre
  have : Fintype (M.S 0 ⧸ N0.subgroupOf (M.S 0)) := Fintype.ofFinite _
  let fib : ∀ m, (cos D M) _⦋m⦌ → Finset ((cos D (T M LD 0)) _⦋m⦌) := fun m y =>
    Finset.univ.image (Φ m y)
  refine acy_transfer (cosetProj M0M) card0 fib (fun m y x => ?_) (fun m y => ?_)
    (fun m i y x1 h1 x2 h2 e => ?_) h
  · simp only [fib, Finset.mem_image, Finset.mem_univ, true_and]
    exact Φmem m y x
  · rw [Finset.card_image_of_injective _ (Φinj m y), Finset.card_univ, Nat.card_eq_fintype_card]
  · have p1 : (cosetProj M0M).app _ x1 = y := by
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp h1
      exact (Φmem _ _ _).mp ⟨q, rfl⟩
    have p2 : (cosetProj M0M).app _ x2 = y := by
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp h2
      exact (Φmem _ _ _).mp ⟨q, rfl⟩
    obtain ⟨g1, hg1, rfl⟩ := mk_surjective x1
    obtain ⟨g2, hg2, rfl⟩ := mk_surjective x2
    have p12 : mk D M g1 hg1 = mk D M g2 hg2 := p1.trans p2.symm
    have hμ : g1⁻¹ * g2 ∈ M.S (m + 1) := (mk_eq_mk _ _).mp p12
    rw [δ_mk, δ_mk, mk_eq_mk] at e
    have e' : d (G := Dec G) i (g1⁻¹ * g2) ∈ (T M LD 0).S m := by
      rw [map_mul, map_inv]
      exact e
    have v := e'.2 (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0)
    change pull (G := Dec G) (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0)
      (pull (G := Dec G) (SimplexCategory.δ i) (g1⁻¹ * g2)) ∈ N0 at v
    rw [pull_pull] at v
    have c : SimplexCategory.const ⦋0⦌ ⦋m⦌ 0 ≫ SimplexCategory.δ i =
        SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (i.succAbove 0) :=
      simplexHom_ext fun _ => rfl
    rw [c] at v
    have allv : ∀ j : Fin (m + 2),
        pull (G := Dec G) (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ j) (g1⁻¹ * g2) ∈ N0 := by
      intro j
      have h := mul_mem v (vertex_equiv (K := K) (L := L) (g1⁻¹ * g2) hμ (i.succAbove 0) j)
      rwa [mul_inv_cancel_left] at h
    rw [mk_eq_mk]
    refine ⟨⟨hμ, fun a ha => absurd ha (Nat.not_lt_zero a)⟩, fun f => ?_⟩
    have ef : f = SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (f.toOrderHom (0 : Fin 1)) :=
      simplexHom_ext fun t => by
        obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) _ _
        rfl
    rw [ef]
    exact allv _

theorem acy_of_one_homotopyGroup (n : ℕ) :
    ∀ (G : SimplexCategoryᵒᵖ ⥤ GrpCat.{0}) (K L : SubS G), L ≤ K →
      (∀ k, k ≠ n + 1 → TrivPi K L k) → FinPi K L (n + 1) → ∀ N, Acy N (cos K L) := by
  induction n with
  | zero =>
    intro G K L hL triv fin N
    have conn : TrivPi K L 0 := triv 0 (by omega)
    set D := decK K L with hD
    set M := decM K L with hM
    set LD := decL K L with hLD
    have LM : LD ≤ M := decL_le_decM
    have MD : M ≤ D := decM_le_decK
    have trivM : ∀ k, 1 ≤ k → TrivPi M LD k := fun k hk g hg =>
      dec_null g hg (triv (k + 1) (by omega) g (dec_sphere g hg))
    have finM : FinPi M LD 0 := by
      have : Finite ((E K L 1).S 1 ⧸ (Null K L 1).subgroupOf ((E K L 1).S 1)) := fin
      exact finite_quotient_of_le (N := Null K L 1) (fun g hg => dec_sphere g hg)
        (fun g hg hn => dec_null g hg hn)
    have M0M : T M LD 0 ≤ M := fun m g hg => by
      have := T_le_E (K := M) (L := LD) 0 m hg
      rwa [E_zero] at this
    have LM0 : LD ≤ T M LD 0 := le_T LM 0
    have t0 : TrivPi (T M LD 0) LD 0 := by
      intro g hg
      have gT : g ∈ (T M LD 0).S 0 := hg.1
      have gn : g ∈ Null M LD 0 := by
        have := gT.2 (𝟙 ⦋0⦌)
        rwa [pull_id] at this
      obtain ⟨w, hw, low, top⟩ := gn
      refine ⟨w, ⟨⟨hw, fun a ha => absurd ha (Nat.not_lt_zero a)⟩, fun f => ?_⟩, low, top⟩
      by_cases c : ∀ t, f.toOrderHom t ≠ (0 : Fin 2)
      · obtain ⟨u, hu⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' f 0 c
        rw [hu, ← pull_pull]
        have : u = 𝟙 ⦋0⦌ := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
          (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))
        rw [this, pull_id]
        exact null_of_mem LM (low 0 (by decide))
      · obtain ⟨t, ht⟩ := not_forall.mp c
        have c1 : ∀ t, f.toOrderHom t ≠ (1 : Fin 2) := by
          intro u e
          have : u = t := by
            have : Subsingleton (Fin (⦋0⦌.len + 1)) := by
              change Subsingleton (Fin 1)
              infer_instance
            exact Subsingleton.elim _ _
          rw [this, not_not.mp ht] at e
          exact absurd e (by decide)
        obtain ⟨u, hu⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' f 1 c1
        rw [hu, ← pull_pull]
        have : u = 𝟙 ⦋0⦌ := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
          (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))
        rw [this, pull_id]
        change d (Fin.last 1) w ∈ Null M LD 0
        rw [top]
        have := gT.2 (𝟙 ⦋0⦌)
        rwa [pull_id] at this
    have tpos : ∀ k, TrivPi (T M LD 0) LD (k + 1) := by
      intro k g hg
      have gM : g ∈ (E M LD (k + 1)).S (k + 1) := ⟨M0M _ hg.1, hg.2⟩
      obtain ⟨w, hw, low, top⟩ := trivM (k + 1) (by omega) g gM
      refine ⟨w, ⟨⟨hw, fun a ha => absurd ha (Nat.not_lt_zero a)⟩, fun f => ?_⟩, low, top⟩
      have : ∃ i : Fin (k + 3), i ≠ Fin.last (k + 2) ∧ ∀ t, f.toOrderHom t ≠ i := by
        have hf : ∀ t, f.toOrderHom t = f.toOrderHom (0 : Fin 1) := fun t => by
          obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) _ _
          rfl
        by_cases z : f.toOrderHom (0 : Fin 1) = (0 : Fin (k + 3))
        · refine ⟨1, fun e => ?_, fun t e => ?_⟩
          · have := congrArg Fin.val e
            simp at this
          · rw [hf, z] at e
            exact absurd (congrArg Fin.val e) (by simp)
        · refine ⟨0, fun e => ?_, fun t e => z ?_⟩
          · have := congrArg Fin.val e
            simp at this
          · exact (hf t).symm.trans e
      obtain ⟨i, hi, miss⟩ := this
      exact null_of_mem LM (pull_mem_of_miss i (low i hi) f miss)
    have triv0 : ∀ k, TrivPi (T M LD 0) LD k := by
      intro k
      cases k with
      | zero => exact t0
      | succ k => exact tpos k
    have a0 : Acy N (cos (T M LD 0) LD) := acy_of_trivPi LM0 triv0 N
    have c0 : Conn (cos (T M LD 0) LD) := conn_cos t0
    have aD : Acy N (cos D (T M LD 0)) :=
      acy_base LM0 (fun m g hg => MD m (M0M m hg)) a0 c0 (dec_contractible N)
    have aDM : Acy N (cos D M) := decM_transfer finM aD rfl
    exact acy_of_iso (decBase K L) (bijective_decBase conn) aDM
  | succ n ih =>
    intro G K L hL triv fin N
    have conn : TrivPi K L 0 := triv 0 (by omega)
    have LM : decL K L ≤ decM K L := decL_le_decM
    have trivM : ∀ k, k ≠ n + 1 → TrivPi (decM K L) (decL K L) k := fun k hk g hg =>
      dec_null g hg (triv (k + 1) (by omega) g (dec_sphere g hg))
    have finM : FinPi (decM K L) (decL K L) (n + 1) := by
      have : Finite ((E K L (n + 2)).S (n + 2) ⧸
          (Null K L (n + 2)).subgroupOf ((E K L (n + 2)).S (n + 2))) := fin
      exact finite_quotient_of_le (N := Null K L (n + 2)) (fun g hg => dec_sphere g hg)
        (fun g hg hn => dec_null g hg hn)
    have aF := ih (Dec G) (decM K L) (decL K L) LM trivM finM N
    have cF : Conn (cos (decM K L) (decL K L)) := conn_cos (trivM 0 (by omega))
    have aDM : Acy N (cos (decK K L) (decM K L)) :=
      acy_base LM decM_le_decK aF cF (dec_contractible N)
    exact acy_of_iso (decBase K L) (bijective_decBase conn) aDM

theorem acy_of_finite (hL : L ≤ K) (h0 : TrivPi K L 0) (hfin : ∀ k, FinPi K L k) (N : ℕ) :
    Acy N (cos K L) := by
  refine core hL N fun n _ => ?_
  cases n with
  | zero =>
    refine acy_of_le (fun m g hg => ?_) N
    refine ⟨hg, fun f => h0 _ ?_⟩
    exact ⟨K.closed f g hg.1, fun a ha => absurd ha (Nat.not_lt_zero a)⟩
  | succ n =>
    have LT : T K L (n + 1) ≤ E K L (n + 1) := T_le_E (n + 1)
    refine acy_of_one_homotopyGroup n G (E K L (n + 1)) (T K L (n + 1)) LT (fun k hk => ?_) ?_ N
    · intro g hg
      rcases Nat.lt_or_gt_of_ne hk with h | h
      · exact null_of_mem LT (le_T hL (n + 1) k (mem_of_mem_E h hg.1))
      · refine null_of_mem LT ⟨hg.1, fun f => ?_⟩
        have h' := (hg.2 (n + 1) h f).2 (𝟙 ⦋n + 1⦌)
        rwa [pull_id] at h'
    · have : Finite ((E K L (n + 1)).S (n + 1) ⧸
          (Null K L (n + 1)).subgroupOf ((E K L (n + 1)).S (n + 1))) := hfin (n + 1)
      refine finite_quotient_of_le (S := (E K L (n + 1)).S (n + 1))
        (N := Null K L (n + 1)) (fun g hg => ?_) (fun g hg hn => ?_)
      · refine ⟨hg.1.1, fun a ha f => ?_⟩
        exact mem_of_mem_E ha (T_le_E (n + 1) a (hg.2 a ha f))
      · obtain ⟨w, hw, low, top⟩ := hn
        have wE : w ∈ (E K L (n + 1)).S (n + 2) := by
          refine ⟨hw, fun a ha f => ?_⟩
          have miss2 : ∃ i : Fin (n + 3), i ≠ Fin.last (n + 2) ∧ ∀ t, f.toOrderHom t ≠ i := by
            by_contra c
            have cover : ∀ i : Fin (n + 2), ∃ t, f.toOrderHom t = i.castSucc := by
              intro i
              by_contra hi
              exact c ⟨i.castSucc, (Fin.castSucc_lt_last i).ne, fun t e => hi ⟨t, e⟩⟩
            choose r hr using cover
            have inj : Function.Injective r := fun a b e => by
              have h := hr a
              rw [e, hr b] at h
              exact (Fin.castSucc_injective _ h).symm
            have := Fintype.card_le_of_injective r inj
            simp at this
            omega
          obtain ⟨i, hi, miss⟩ := miss2
          exact pull_mem_of_miss i (low i hi) f miss
        exact ⟨w, wE, fun i hi => le_T hL (n + 1) (n + 1) (low i hi), top⟩

end Novikov.Serre.Coset

namespace Novikov.StableSmoothing

open Novikov.Serre.Coset Novikov.PontryaginDef

variable {G H : SimplexCategoryᵒᵖ ⥤ GrpCat.{0}} (ι : H ⟶ G)

theorem rationallyAcyclic_cosetSpace_of_finite_homotopy
    (hfin : ∀ k, Finite (CosetHomotopyGroup ι k))
    (h0 : Subsingleton (CosetHomotopyGroup ι 0)) : RationallyAcyclic (cosetSpace ι) := by
  let K : SubS G := ⟨fun _ => ⊤, fun _ _ _ => trivial⟩
  let R : SubS G := ⟨fun n => (ι.app (op ⦋n⦌)).hom.range, fun {a b} f x hx => by
    obtain ⟨h, rfl⟩ := hx
    exact ⟨(H.map f.op).hom h, (groupHom_naturality (ι := ι) f.op h).symm⟩⟩
  have RK : R ≤ K := fun _ _ _ => trivial
  have sphere : ∀ (k : ℕ) (g : G.obj (op ⦋k⦌)), g ∈ (E K R k).S k ↔
      ∀ (m : ℕ) (f : ⦋m⦌ ⟶ ⦋k⦌), m < k → (G.map f.op).hom g ∈ (ι.app (op ⦋m⦌)).hom.range :=
    fun k g => ⟨fun h m f hm => h.2 m hm f, fun h => ⟨trivial, fun a ha f => h a f ha⟩⟩
  have rel : ∀ (k : ℕ) (x y : CosetSphere ι k), CosetHomotopic ι x y →
      x.val⁻¹ * y.val ∈ Null K R k := by
    rintro k x y ⟨w, low, h1, h2⟩
    have xs : x.val ∈ (E K R k).S k := (sphere k _).mpr x.2
    set l1 := (d (Fin.last k).castSucc w)⁻¹ * x.val with hl1
    have l1R : l1 ∈ R.S k := by
      have h := inv_mem h1
      rwa [mul_inv_rev, inv_inv] at h
    set l2 := y.val⁻¹ * d (Fin.last (k + 1)) w with hl2
    have l2R : l2 ∈ R.S k := h2
    let w1 := w * s (Fin.last k) l1
    let w2 := (s (Fin.last k) x.val)⁻¹ * w1
    let w3 := w2 * s (Fin.last k) (l2 * l1)⁻¹
    have self : ∀ z : G.obj (op ⦋k⦌), d (Fin.last k).castSucc (s (Fin.last k) z) = z :=
      fun z => d_s_self (Fin.last k) z
    have succ : ∀ z : G.obj (op ⦋k⦌), d (Fin.last (k + 1)) (s (Fin.last k) z) = z := by
      intro z
      rw [← Fin.succ_last]
      exact d_s_succ (Fin.last k) z
    have other : ∀ (i : Fin (k + 2)), i.val < k → ∀ z : G.obj (op ⦋k⦌),
        (∀ (m : ℕ) (f : ⦋m⦌ ⟶ ⦋k⦌), m < k → pull f z ∈ R.S m) →
        d i (s (Fin.last k) z) ∈ R.S k := by
      intro i hi z hz
      cases k with
      | zero => omega
      | succ k =>
        let i' : Fin (k + 2) := ⟨i.val, by omega⟩
        have e : i'.castSucc = i := Fin.ext rfl
        have le : i' ≤ (Fin.last (k + 1) : Fin (k + 2)) := Fin.le_last _
        have h := d_s_of_le (m := k) (i := i') (j := Fin.last k) (by
          change i.val ≤ k
          omega) z
        rw [e, Fin.succ_last] at h
        rw [h]
        exact R.closed _ _ (hz k (SimplexCategory.δ i') (Nat.lt_succ_self k))
    have other' : ∀ (i : Fin (k + 2)), i.val < k → ∀ z ∈ R.S k,
        d i (s (Fin.last k) z) ∈ R.S k :=
      fun i hi z hz => R.closed _ _ (R.closed _ _ hz)
    refine ⟨w3, trivial, fun i hi => ?_, ?_⟩
    · have iv : i.val < k + 1 := by
        have h1 := i.isLt
        have h2 : i.val ≠ k + 1 := fun e => hi (Fin.ext e)
        omega
      rcases Nat.lt_succ_iff_lt_or_eq.mp iv with c | c
      · change d i ((s (Fin.last k) x.val)⁻¹ * (w * s (Fin.last k) l1) *
          s (Fin.last k) (l2 * l1)⁻¹) ∈ R.S k
        rw [map_mul, map_mul, map_mul, map_inv]
        exact mul_mem (mul_mem (inv_mem (other i c _ fun m f hm => x.2 m f hm))
          (mul_mem (low i c) (other' i c _ l1R)))
          (other' i c _ (inv_mem (mul_mem l2R l1R)))
      · have e : i = (Fin.last k).castSucc := Fin.ext c
        subst e
        change d (Fin.last k).castSucc ((s (Fin.last k) x.val)⁻¹ * (w * s (Fin.last k) l1) *
          s (Fin.last k) (l2 * l1)⁻¹) ∈ R.S k
        rw [map_mul, map_mul, map_mul, map_inv, self, self, self, hl1,
          mul_inv_cancel_left, inv_mul_cancel, one_mul]
        exact inv_mem (mul_mem l2R l1R)
    · change d (Fin.last (k + 1)) ((s (Fin.last k) x.val)⁻¹ * (w * s (Fin.last k) l1) *
        s (Fin.last k) (l2 * l1)⁻¹) = x.val⁻¹ * y.val
      rw [map_mul, map_mul, map_mul, map_inv, succ, succ, succ]
      have e : d (Fin.last (k + 1)) w = y.val * l2 := by
        rw [hl2, mul_inv_cancel_left]
      rw [e]
      group
  have one : ∀ k, ∀ z : G.obj (op ⦋k⦌), z = 1 → ∀ (m : ℕ) (f : ⦋m⦌ ⟶ ⦋k⦌), m < k →
      (G.map f.op).hom z ∈ (ι.app (op ⦋m⦌)).hom.range := by
    intro k z hz m f _
    rw [hz, map_one]
    exact one_mem _
  have triv0 : TrivPi K R 0 := by
    intro g hg
    let x : CosetSphere ι 0 := ⟨g, (sphere 0 g).mp hg⟩
    let u : CosetSphere ι 0 := ⟨1, one 0 1 rfl⟩
    have e : Relation.EqvGen (CosetHomotopic ι (k := 0)) u x :=
      Quot.eqvGen_exact (h0.elim _ _)
    have key : ∀ a b : CosetSphere ι 0, Relation.EqvGen (CosetHomotopic ι (k := 0)) a b →
        a.val⁻¹ * b.val ∈ Null K R 0 := by
      intro a b h
      induction h with
      | rel a b h => exact rel 0 a b h
      | refl a =>
        rw [inv_mul_cancel]
        exact one_mem _
      | symm a b _ ih =>
        have := inv_mem ih
        rwa [mul_inv_rev, inv_inv] at this
      | trans a b c _ _ ih1 ih2 =>
        have := mul_mem ih1 ih2
        rwa [mul_assoc, mul_inv_cancel_left] at this
    have h := key u x e
    change (1 : G.obj (op ⦋0⦌))⁻¹ * g ∈ Null K R 0 at h
    rwa [inv_one, one_mul] at h
  have fin : ∀ k, FinPi K R k := by
    intro k
    let φ : CosetHomotopyGroup ι k → (E K R k).S k ⧸ (Null K R k).subgroupOf ((E K R k).S k) :=
      Quot.lift (fun x => QuotientGroup.mk ⟨x.val, (sphere k _).mpr x.2⟩) fun x y h =>
        QuotientGroup.eq.mpr (rel k x y h)
    have : Finite (CosetHomotopyGroup ι k) := hfin k
    refine Finite.of_surjective φ fun q => ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨Quot.mk _ ⟨g.1, (sphere k _).mp g.2⟩, rfl⟩
  have acy := acy_of_finite RK triv0 fin
  have source : RationallyAcyclic (cos K R) := by
    refine ⟨⟨pt K R 0⟩, fun a b => ?_, fun j => ?_⟩
    · obtain ⟨c, hc⟩ := conn_cos triv0 a b
      exact ⟨c, (d_apply _ 0 c).trans hc⟩
    · exact (acy_iff (j + 2) _).mp (acy (j + 2)) j (Nat.lt_succ_self _)
  let e : cos K R ⟶ cosetSpace ι :=
    { app := fun n => TypeCat.ofHom (Quotient.map' (fun g => g.1) fun x y r => by
        rw [QuotientGroup.leftRel_apply] at r ⊢
        exact r)
      naturality := fun n m θ => by
        apply ConcreteCategory.hom_ext
        intro x
        induction x using Quotient.inductionOn' with
        | h a => rfl }
  refine rationallyAcyclic_of_bijective e (fun n => ⟨fun a b h => ?_, fun c => ?_⟩) source
  · induction a using Quotient.inductionOn' with
    | h a =>
      induction b using Quotient.inductionOn' with
      | h b =>
        refine QuotientGroup.eq.mpr ?_
        have h' : (QuotientGroup.mk a.1 : G.obj n ⧸ (ι.app n).hom.range) =
            QuotientGroup.mk b.1 := h
        have h'' := QuotientGroup.eq.mp h'
        exact h''
  · obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective
      (cosetPoint ι c : G.obj n ⧸ (ι.app n).hom.range)
    exact ⟨QuotientGroup.mk ⟨g, trivial⟩, hg⟩

end Novikov.StableSmoothing
