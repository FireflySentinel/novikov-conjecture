module

public import Novikov.SpaceReducedKan
public import OAI.Topology.HomotopyGroup.HomotopyExtension

@[expose] public section

noncomputable section

open CategoryTheory Opposite Function Set
open OAI.Topology.SingularHomology OAI.Topology.HomotopyGroup
open scoped Classical Simplicial unitInterval

namespace Novikov.DeltaComparison

universe u v w w'

variable {X : Type u} [TopologicalSpace X]

def BoundaryExtensions (E : SemiSimplexCategoryᵒᵖ ⥤ Type v)
    (π : ∀ n, E.obj (op ⦋n⦌ₛ) → C(Simplex n, X)) : Prop :=
  ∀ (n : ℕ) (τ : C(Simplex n, X))
    (y : ∀ m (_ : Fin (m+1) ↪o Fin (n+1)), m < n → E.obj (op ⦋m⦌ₛ)),
    (∀ (l m : ℕ) (a : Fin (l+1) ↪o Fin (m+1)) (e : Fin (m+1) ↪o Fin (n+1)) (hl : l < n)
      (hm : m < n), y l (a.trans e) hl = sface E a (y m e hm)) →
    (∀ m e hm, π m (y m e hm) = τ.comp (orderSimplexMap e)) →
    ∃ x : E.obj (op ⦋n⦌ₛ), (∀ m e hm, sface E e x = y m e hm) ∧
      τ.HomotopicRel (π n x) (SimplexBoundary.boundary n)

def chainEmb {n : ℕ} {β : Type*} [PartialOrder β] (f : Fin n → β) (h : StrictMono f) : Fin n ↪o β where
  toFun := f
  inj' := h.injective
  map_rel_iff' := h.le_iff_le

theorem chainEmb_apply {n : ℕ} {β : Type*} [PartialOrder β] (f : Fin n → β) (h : StrictMono f)
    (a : Fin n) : chainEmb f h a = f a :=
  rfl

theorem eq_refl_of_self {n : ℕ} (a : Fin (n+1) ↪o Fin (n+1)) : a = RelEmbedding.refl _ := by
  have h : (Finset.univ : Finset (Fin (n+1))).card = n+1 := Finset.card_fin _
  exact (Finset.orderEmbOfFin_unique' h (f := a) (fun _ => Finset.mem_univ _)).trans
    (Finset.orderEmbOfFin_unique' h (f := RelEmbedding.refl _) (fun _ => Finset.mem_univ _)).symm

theorem exists_face_factor {m k : ℕ} (e : Fin (m+1) ↪o Fin (k+2)) (h : m < k+1) :
    ∃ (i : Fin (k+2)) (e' : Fin (m+1) ↪o Fin (k+1)), e'.trans (cofaceEmb i) = e := by
  obtain ⟨i,hi⟩ : ∃ i, ∀ a, e a ≠ i := by
    by_contra hc
    push Not at hc
    have h2 := Fintype.card_le_of_surjective (fun a => e a) hc
    simp only [Fintype.card_fin] at h2
    omega
  obtain ⟨e',he⟩ := exists_emb_factor (cofaceEmb i) e (fun a => Fin.exists_succAbove_eq (hi a))
  exact ⟨i,e',he⟩

theorem orderSimplexMap_mem_boundary {m n : ℕ} (e : Fin (m+1) ↪o Fin (n+1)) (h : m < n)
    (s : Simplex m) : orderSimplexMap e s ∈ SimplexBoundary.boundary n := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
  obtain ⟨i,e',rfl⟩ := exists_face_factor e h
  rw [orderSimplexMap_trans,orderSimplexMap_coface]
  exact SimplexBoundary.facet_mem_boundary i _

theorem boundary_zero_false (s : Simplex 0) : s ∉ SimplexBoundary.boundary 0 := by
  rintro ⟨i,hi⟩
  have h := OAI.Analysis.FunctionSimplex.stdSimplex.sum_eq_one s
  rw [Fin.sum_univ_one,← Fin.fin_one_eq_zero i,hi] at h
  exact zero_ne_one h

theorem exists_boundary_map {n : ℕ}
    (H : ∀ m (_ : Fin (m+1) ↪o Fin (n+1)), m < n → C(I × Simplex m, X))
    (hH : ∀ (l m : ℕ) (a : Fin (l+1) ↪o Fin (m+1)) (e : Fin (m+1) ↪o Fin (n+1)) (hl : l < n)
      (hm : m < n) (t : I) (s : Simplex l),
      H l (a.trans e) hl (t,s) = H m e hm (t,orderSimplexMap a s)) :
    ∃ G : C(I × SimplexBoundary.boundary n, X), ∀ m e (hm : m < n) t s
      (hs : orderSimplexMap e s ∈ SimplexBoundary.boundary n),
      G (t,⟨orderSimplexMap e s,hs⟩) = H m e hm (t,s) := by
  rcases n with _ | k
  · have : IsEmpty (SimplexBoundary.boundary 0) := ⟨fun x => boundary_zero_false x.1 x.2⟩
    exact ⟨⟨fun p => isEmptyElim p.2,continuous_iff_continuousAt.mpr fun p => isEmptyElim p.2⟩,
      fun m e hm => absurd hm (Nat.not_lt_zero m)⟩
  have hk : k < k+1 := Nat.lt_succ_self k
  have key : ∀ i j : Fin (k+2), i < j → ∀ (z : I) (p q : Simplex k),
      facet i p = facet j q → H k (cofaceEmb i) hk (z,p) = H k (cofaceEmb j) hk (z,q) := by
    intro i j hij z p q hpq
    rcases k with _ | k'
    · exact absurd (SimplexBoundary.mem_boundary_of_overlap (ne_of_lt hij) hpq)
        (boundary_zero_false p)
    obtain ⟨i0,rfl⟩ := Fin.eq_castSucc_of_ne_last (x := i) (fun t =>
      not_lt.mpr (Fin.le_last j) (t ▸ hij))
    obtain ⟨j0,rfl⟩ := Fin.eq_succ_of_ne_zero (i := j) (fun t =>
      not_lt.mpr (Fin.zero_le i0.castSucc) (t ▸ hij))
    have h0 : i0 ≤ j0 := by
      change i0.val < j0.val+1 at hij
      change i0.val ≤ j0.val
      omega
    obtain ⟨a,rfl,rfl⟩ := SimplexBoundary.exists_common_face h0 hpq
    have e : (cofaceEmb j0).trans (cofaceEmb i0.castSucc) =
        (cofaceEmb i0).trans (cofaceEmb j0.succ) := by
      refine DFunLike.ext _ _ (fun l => ?_)
      change i0.castSucc.succAbove (j0.succAbove l) = j0.succ.succAbove (i0.succAbove l)
      have h1 : i0.val ≤ j0.val := h0
      refine Fin.ext ?_
      simp only [Fin.succAbove,Fin.lt_def,apply_ite Fin.val,Fin.val_castSucc,Fin.val_succ]
      split_ifs <;> omega
    have hl : k' < k'+1+1 := by omega
    have h1 := hH _ _ (cofaceEmb j0) (cofaceEmb i0.castSucc) hl hk z a
    have h2 := hH _ _ (cofaceEmb i0) (cofaceEmb j0.succ) hl hk z a
    rw [orderSimplexMap_coface] at h1 h2
    rw [← h1,← h2]
    exact DFunLike.congr_fun (congrArg (fun f => H k' f hl) e) (z,a)
  have hcons : ∀ i ∈ (univ : Set (Fin (k+2))), ∀ j ∈ (univ : Set (Fin (k+2))), ∀ (z : I)
      (p q : Simplex k), facet i p = facet j q →
      H k (cofaceEmb i) hk (z,p) = H k (cofaceEmb j) hk (z,q) := by
    intro i _ j _ z p q hpq
    rcases lt_trichotomy i j with h | h | h
    · exact key i j h z p q hpq
    · subst h
      rw [(SimplexBoundary.isClosedEmbedding_facet i).injective hpq]
    · exact (key j i h z q p hpq.symm).symm
  obtain ⟨g,hg⟩ := FaceGluing.glue_family univ (fun i => H k (cofaceEmb i) hk) hcons
  have hmem : ∀ x : SimplexBoundary.boundary (k+1), x.1 ∈ SimplexBoundary.faceUnion univ :=
    fun x => by rw [SimplexBoundary.faceUnion_univ]; exact x.2
  refine ⟨g.comp ⟨fun p => (p.1,⟨p.2.1,hmem p.2⟩),by fun_prop⟩,fun m e hm t s hs => ?_⟩
  obtain ⟨i,e',rfl⟩ := exists_face_factor e hm
  have hm' : m < k+1 := hm
  refine Eq.trans ?_ (hH _ _ e' (cofaceEmb i) hm' hk t s).symm
  have ep : orderSimplexMap (e'.trans (cofaceEmb i)) s = facet i (orderSimplexMap e' s) := by
    rw [orderSimplexMap_trans,orderSimplexMap_coface]
    rfl
  change g (t,⟨orderSimplexMap (e'.trans (cofaceEmb i)) s,hmem ⟨_,hs⟩⟩) = _
  have eq : (⟨orderSimplexMap (e'.trans (cofaceEmb i)) s,hmem ⟨_,hs⟩⟩ : SimplexBoundary.faceUnion univ) =
      ⟨facet i (orderSimplexMap e' s),SimplexBoundary.facet_mem_faceUnion i (mem_univ i) _⟩ :=
    Subtype.ext ep
  rw [eq]
  exact hg t i (mem_univ i) (orderSimplexMap e' s)

def speedUp : C(I × I, I) :=
  ⟨fun p => ⟨(1-(p.1:ℝ)) * min (2*(p.2:ℝ)) 1 + (p.1:ℝ) * (p.2:ℝ), by
    have h1 := p.1.2.1
    have h2 := p.1.2.2
    have h3 := p.2.2.1
    have h4 := p.2.2.2
    have h5 : 0 ≤ min (2*(p.2:ℝ)) 1 := le_min (by linarith) zero_le_one
    have h6 : min (2*(p.2:ℝ)) 1 ≤ 1 := min_le_right _ _
    constructor
    · exact add_nonneg (mul_nonneg (by linarith) h5) (mul_nonneg h1 h3)
    · nlinarith⟩,by fun_prop⟩

theorem speedUp_zero (t : I) : (speedUp (0,t) : ℝ) = min (2*(t:ℝ)) 1 := by
  change (1-((0:I):ℝ)) * min (2*(t:ℝ)) 1 + ((0:I):ℝ) * (t:ℝ) = _
  simp

theorem speedUp_one (t : I) : speedUp (1,t) = t := by
  apply Subtype.ext
  change (1-((1:I):ℝ)) * min (2*(t:ℝ)) 1 + ((1:I):ℝ) * (t:ℝ) = (t:ℝ)
  simp

theorem speedUp_endpoint (u t : I) (h : t ∈ RadialPair.endpoints) : speedUp (u,t) = t := by
  apply Subtype.ext
  change (1-(u:ℝ)) * min (2*(t:ℝ)) 1 + (u:ℝ) * (t:ℝ) = (t:ℝ)
  rcases h with rfl | rfl
  · simp
  · norm_num

theorem exists_cell {E : SemiSimplexCategoryᵒᵖ ⥤ Type v}
    {π : ∀ n, E.obj (op ⦋n⦌ₛ) → C(Simplex n, X)} (hE : BoundaryExtensions E π)
    {n : ℕ} (τ₀ : C(Simplex n, X))
    (x : ∀ m (_ : Fin (m+1) ↪o Fin (n+1)), m < n → E.obj (op ⦋m⦌ₛ))
    (H : ∀ m (_ : Fin (m+1) ↪o Fin (n+1)), m < n → C(I × Simplex m, X))
    (hx : ∀ (l m : ℕ) (a : Fin (l+1) ↪o Fin (m+1)) (e : Fin (m+1) ↪o Fin (n+1)) (hl : l < n)
      (hm : m < n), x l (a.trans e) hl = sface E a (x m e hm))
    (hH : ∀ (l m : ℕ) (a : Fin (l+1) ↪o Fin (m+1)) (e : Fin (m+1) ↪o Fin (n+1)) (hl : l < n)
      (hm : m < n) (t : I) (s : Simplex l),
      H l (a.trans e) hl (t,s) = H m e hm (t,orderSimplexMap a s))
    (h0 : ∀ m e hm s, H m e hm (0,s) = τ₀ (orderSimplexMap e s))
    (h1 : ∀ m e hm s, H m e hm (1,s) = π m (x m e hm) s) :
    ∃ (d : E.obj (op ⦋n⦌ₛ)) (K : C(I × Simplex n, X)),
      (∀ m e hm, sface E e d = x m e hm ∧ ∀ t s, K (t,orderSimplexMap e s) = H m e hm (t,s)) ∧
      (∀ s, K (0,s) = τ₀ s) ∧ (∀ s, K (1,s) = π n d s) := by
  obtain ⟨G,hG⟩ := exists_boundary_map H hH
  have hG0 : ∀ b : SimplexBoundary.boundary n, τ₀ b.1 = G (0,b) := by
    rintro ⟨b,hb⟩
    rcases n with _ | k
    · exact absurd hb (boundary_zero_false b)
    obtain ⟨i,hi⟩ := hb
    obtain ⟨s,rfl⟩ := (SimplexBoundary.mem_range_facet b i).mpr hi
    have hk : k < k+1 := Nat.lt_succ_self k
    have h := hG k (cofaceEmb i) hk 0 s (SimplexBoundary.facet_mem_boundary i s)
    rw [h0] at h
    exact h.symm
  obtain ⟨H',hH'0,hH'b⟩ := (RadialPair.Simplex.boundaryPair n).extend_homotopy τ₀ G hG0
  let τ : C(Simplex n, X) := H'.comp ⟨fun s => (1,s),by fun_prop⟩
  have hface : ∀ m e (hm : m < n) t s, H' (t,orderSimplexMap e s) = H m e hm (t,s) := by
    intro m e hm t s
    have hs := orderSimplexMap_mem_boundary e hm s
    exact (hH'b (t,⟨_,hs⟩)).trans (hG m e hm t s hs)
  have hτ : ∀ m e hm, π m (x m e hm) = τ.comp (orderSimplexMap e) := by
    intro m e hm
    refine ContinuousMap.ext (fun s => ?_)
    exact ((hface m e hm 1 s).trans (h1 m e hm s)).symm
  obtain ⟨d,hd,⟨R⟩⟩ := hE n τ x hx hτ
  let F₁ : ContinuousMap.Homotopy τ₀ τ := ⟨H',hH'0,fun _ => rfl⟩
  let F : ContinuousMap.Homotopy τ₀ (π n d) := F₁.trans R.toHomotopy
  have hFb : ∀ (t : I) (s : Simplex n) (hs : s ∈ SimplexBoundary.boundary n),
      F (t,s) = G (speedUp (0,t),⟨s,hs⟩) := by
    intro t s hs
    have hH'G : ∀ r : I, H' (r,s) = G (r,⟨s,hs⟩) := fun r => hH'b (r,⟨s,hs⟩)
    change (F₁.trans R.toHomotopy) (t,s) = _
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs with h
    · refine (hH'G _).trans (congrArg (fun r => G (r,⟨s,hs⟩)) (Subtype.ext ?_))
      rw [speedUp_zero]
      exact (min_eq_left (by linarith)).symm
    · change R (_,s) = _
      rw [R.eq_fst _ hs]
      change H' (1,s) = _
      refine (hH'G 1).trans (congrArg (fun r => G (r,⟨s,hs⟩)) (Subtype.ext ?_))
      rw [speedUp_zero]
      have h' : ¬(t:ℝ) ≤ 1/2 := h
      exact (min_eq_right (show (1:ℝ) ≤ 2*(t:ℝ) by linarith [not_le.mp h'])).symm
  let B : Set (I × Simplex n) :=
    RadialPair.endpoints ×ˢ univ ∪ univ ×ˢ SimplexBoundary.boundary n
  have hUV : ∀ (t : I) (s : Simplex n), t ∈ RadialPair.endpoints →
      ∀ hs : s ∈ SimplexBoundary.boundary n, F (t,s) = G (t,⟨s,hs⟩) := by
    intro t s ht hs
    rw [hFb t s hs]
    refine congrArg (fun r => G (r,⟨s,hs⟩)) (Subtype.ext ?_)
    rw [speedUp_zero]
    rcases ht with rfl | rfl <;> norm_num
  let U : Set (I × B) := {p | p.2.1.2 ∈ SimplexBoundary.boundary n}
  let V : Set (I × B) := {p | p.2.1.1 ∈ RadialPair.endpoints}
  have hUc : IsClosed U :=
    (RadialPair.isClosed (RadialPair.Simplex.boundaryPair n)).preimage
      (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
  have hVc : IsClosed V :=
    (RadialPair.isClosed RadialPair.intervalPair).preimage
      (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
  have hcov : U ∪ V = univ := by
    refine eq_univ_of_forall (fun p => ?_)
    rcases p.2.2 with h | h
    · exact Or.inr h.1
    · exact Or.inl h.2
  let fU : C(U, X) := G.comp ⟨fun p => (speedUp (p.1.1,p.1.2.1.1),⟨p.1.2.1.2,p.2⟩),by fun_prop⟩
  let fV : C(V, X) := (F : C(I × Simplex n, X)).comp ⟨fun p => p.1.2.1,by fun_prop⟩
  obtain ⟨Γ,hΓU,hΓV⟩ := glue_closed hUc hVc hcov fU fV (fun p a b => by
    change G (speedUp (p.1,p.2.1.1),⟨p.2.1.2,a⟩) = F (p.2.1.1,p.2.1.2)
    rw [speedUp_endpoint _ _ b]
    exact (hUV _ _ b a).symm)
  have hΓ0 : ∀ b : B, F b.1 = Γ (0,b) := by
    intro b
    rcases b.2 with h | h
    · exact (hΓV ⟨(0,b),h.1⟩).symm
    · exact (hFb b.1.1 b.1.2 h.2).trans (hΓU ⟨(0,b),h.2⟩).symm
  obtain ⟨W,_,hWb⟩ := (RadialPair.intervalPair.productPair
    (RadialPair.Simplex.boundaryPair n)).extend_homotopy (F : C(I × Simplex n, X)) Γ hΓ0
  let K : C(I × Simplex n, X) := W.comp ⟨fun a => (1,a),by fun_prop⟩
  have hKB : ∀ b : B, K b.1 = Γ (1,b) := fun b => hWb (1,b)
  have hKend : ∀ (t : I) (_ : t ∈ RadialPair.endpoints) (s : Simplex n), K (t,s) = F (t,s) := by
    intro t ht s
    have hb : (t,s) ∈ B := Or.inl ⟨ht,mem_univ _⟩
    exact (hKB ⟨_,hb⟩).trans (hΓV ⟨(1,⟨_,hb⟩),ht⟩)
  refine ⟨d,K,fun m e hm => ⟨hd m e hm,fun t s => ?_⟩,fun s => ?_,fun s => ?_⟩
  · have hs := orderSimplexMap_mem_boundary e hm s
    have hb : (t,orderSimplexMap e s) ∈ B := Or.inr ⟨mem_univ _,hs⟩
    refine (hKB ⟨_,hb⟩).trans ((hΓU ⟨(1,⟨_,hb⟩),hs⟩).trans ?_)
    change G (speedUp (1,t),⟨orderSimplexMap e s,hs⟩) = _
    rw [speedUp_one]
    exact hG m e hm t s hs
  · exact (hKend 0 (Or.inl rfl) s).trans (F.apply_zero s)
  · exact (hKend 1 (Or.inr rfl) s).trans (F.apply_one s)

section Lift

variable (E : SemiSimplexCategoryᵒᵖ ⥤ Type v) (π : ∀ n, E.obj (op ⦋n⦌ₛ) → C(Simplex n, X))
  (K : SemiSimplexCategoryᵒᵖ ⥤ Type w) (f : ∀ n, K.obj (op ⦋n⦌ₛ) → C(Simplex n, X))
  (L : SemiSimplexCategoryᵒᵖ ⥤ Type w') (ι : ∀ n, L.obj (op ⦋n⦌ₛ) → K.obj (op ⦋n⦌ₛ))
  (g : ∀ n, L.obj (op ⦋n⦌ₛ) → E.obj (op ⦋n⦌ₛ))

abbrev Cell (n : ℕ) : Type max u v := E.obj (op ⦋n⦌ₛ) × C(I × Simplex n, X)

def Good (n : ℕ) (k : K.obj (op ⦋n⦌ₛ)) (d : Cell (X := X) E n)
    (low : ∀ m (_ : Fin (m+1) ↪o Fin (n+1)), m < n → Cell (X := X) E m) : Prop :=
  (∀ m e hm, sface E e d.1 = (low m e hm).1 ∧
      ∀ t s, d.2 (t,orderSimplexMap e s) = (low m e hm).2 (t,s)) ∧
    (∀ s, d.2 (0,s) = f n k s) ∧ (∀ s, d.2 (1,s) = π n d.1 s) ∧
    ∀ l, ι n l = k → d.1 = g n l ∧ ∀ t s, d.2 (t,s) = f n k s

def Stage (N : ℕ) : Type max u v w :=
  {D : ∀ m, m < N → K.obj (op ⦋m⦌ₛ) → Cell (X := X) E m //
    ∀ n (h : n < N) (k : K.obj (op ⦋n⦌ₛ)),
      Good E π K f L ι g n k (D n h k) (fun m e hm => D m (hm.trans h) (sface K e k))}

variable (hE : BoundaryExtensions E π)
  (hf : ∀ (n m : ℕ) (e : Fin (m+1) ↪o Fin (n+1)) (k : K.obj (op ⦋n⦌ₛ)),
    f m (sface K e k) = (f n k).comp (orderSimplexMap e))
  (hι : ∀ (n m : ℕ) (e : Fin (m+1) ↪o Fin (n+1)) (l : L.obj (op ⦋n⦌ₛ)),
    ι m (sface L e l) = sface K e (ι n l))
  (hιi : ∀ n, Injective (ι n))
  (hg : ∀ (n m : ℕ) (e : Fin (m+1) ↪o Fin (n+1)) (l : L.obj (op ⦋n⦌ₛ)),
    g m (sface L e l) = sface E e (g n l))
  (hfg : ∀ n l, f n (ι n l) = π n (g n l))

include hE hf hι hιi hg hfg in
theorem exists_good (N : ℕ) (S : Stage E π K f L ι g N) (k : K.obj (op ⦋N⦌ₛ)) :
    ∃ d, Good E π K f L ι g N k d (fun m e hm => S.1 m hm (sface K e k)) := by
  by_cases hk : ∃ l, ι N l = k
  · obtain ⟨l,rfl⟩ := hk
    let d : Cell (X := X) E N := (g N l,(f N (ι N l)).comp ContinuousMap.snd)
    refine ⟨d,fun m e hm => ?_,fun _ => rfl,fun s => ?_,fun l' hl' => ?_⟩
    · have h := (S.2 m hm (sface K e (ι N l))).2.2.2 (sface L e l) (hι N m e l)
      refine ⟨?_,fun t s => ?_⟩
      · rw [h.1,hg]
      · rw [h.2,hf]
        rfl
    · exact DFunLike.congr_fun (hfg N l) s
    · rw [hιi N hl']
      exact ⟨rfl,fun _ _ => rfl⟩
  · have hnat : ∀ (l m : ℕ) (a : Fin (l+1) ↪o Fin (m+1)) (e : Fin (m+1) ↪o Fin (N+1))
        (hl : l < N) (hm : m < N),
        (S.1 l hl (sface K (a.trans e) k)).1 = sface E a (S.1 m hm (sface K e k)).1 ∧
        ∀ t s, (S.1 l hl (sface K (a.trans e) k)).2 (t,s) =
          (S.1 m hm (sface K e k)).2 (t,orderSimplexMap a s) := by
      intro l m a e hl hm
      rw [← sface_sface]
      rcases lt_trichotomy l m with h | h | h
      · have h2 := (S.2 m hm (sface K e k)).1 l a h
        exact ⟨h2.1.symm,fun t s => (h2.2 t s).symm⟩
      · subst h
        have ha : a = RelEmbedding.refl _ := eq_refl_of_self a
        subst ha
        rw [sface_refl,sface_refl,orderSimplexMap_refl]
        exact ⟨rfl,fun _ _ => rfl⟩
      · have h2 := Fintype.card_le_of_embedding a.toEmbedding
        simp only [Fintype.card_fin] at h2
        omega
    obtain ⟨d,Kd,hfaces,h0,h1⟩ := exists_cell hE (f N k)
      (fun m e hm => (S.1 m hm (sface K e k)).1) (fun m e hm => (S.1 m hm (sface K e k)).2)
      (fun l m a e hl hm => (hnat l m a e hl hm).1)
      (fun l m a e hl hm => (hnat l m a e hl hm).2)
      (fun m e hm s => by
        rw [(S.2 m hm (sface K e k)).2.1 s,hf]
        rfl)
      (fun m e hm s => (S.2 m hm (sface K e k)).2.2.1 s)
    exact ⟨(d,Kd),hfaces,h0,h1,fun l hl => absurd ⟨l,hl⟩ hk⟩

def extendData (N : ℕ) (S : Stage E π K f L ι g N)
    (c : K.obj (op ⦋N⦌ₛ) → Cell (X := X) E N) :
    ∀ m, m < N+1 → K.obj (op ⦋m⦌ₛ) → Cell (X := X) E m := fun m _ k =>
  if hm : m < N then S.1 m hm k else by
    have e : N = m := by omega
    subst e
    exact c k

theorem extendData_lt (N : ℕ) (S : Stage E π K f L ι g N)
    (c : K.obj (op ⦋N⦌ₛ) → Cell (X := X) E N) (m : ℕ) (h : m < N+1) (hm : m < N)
    (k : K.obj (op ⦋m⦌ₛ)) : extendData E π K f L ι g N S c m h k = S.1 m hm k :=
  dite_eq_left hm

theorem extendData_self (N : ℕ) (S : Stage E π K f L ι g N)
    (c : K.obj (op ⦋N⦌ₛ) → Cell (X := X) E N) (h : N < N+1) (k : K.obj (op ⦋N⦌ₛ)) :
    extendData E π K f L ι g N S c N h k = c k :=
  dite_eq_right (lt_irrefl N)

def nextStage (N : ℕ) (S : Stage E π K f L ι g N) : Stage E π K f L ι g (N+1) := by
  choose c hc using exists_good E π K f L ι g hE hf hι hιi hg hfg N S
  refine ⟨extendData E π K f L ι g N S c,fun n h k => ?_⟩
  have hlow : ∀ (hn : n ≤ N), (fun m (e : Fin (m+1) ↪o Fin (n+1)) (hm : m < n) =>
      extendData E π K f L ι g N S c m (hm.trans h) (sface K e k)) =
      fun m e hm => S.1 m (lt_of_lt_of_le hm hn) (sface K e k) := by
    intro hn
    funext m e hm
    exact extendData_lt E π K f L ι g N S c _ _ _ _
  by_cases hn : n < N
  · rw [hlow hn.le,extendData_lt E π K f L ι g N S c n h hn]
    exact S.2 n hn k
  · have e : N = n := by omega
    subst e
    rw [hlow le_rfl,extendData_self]
    exact hc k

def stages (N : ℕ) : Stage E π K f L ι g N :=
  Nat.rec (motive := fun N => Stage E π K f L ι g N)
    ⟨fun m h => absurd h (Nat.not_lt_zero m),fun n h => absurd h (Nat.not_lt_zero n)⟩
    (fun N S => nextStage E π K f L ι g hE hf hι hιi hg hfg N S) N

theorem stages_agree (N m : ℕ) (h : m < N) (k : K.obj (op ⦋m⦌ₛ)) :
    (stages E π K f L ι g hE hf hι hιi hg hfg N).1 m h k =
      (stages E π K f L ι g hE hf hι hιi hg hfg (m+1)).1 m (Nat.lt_succ_self m) k := by
  induction N with
  | zero => exact absurd h (Nat.not_lt_zero m)
  | succ N ih =>
    by_cases hm : m < N
    · refine Eq.trans ?_ (ih hm)
      exact extendData_lt E π K f L ι g _ _ _ _ _ _ _
    · have e : N = m := by omega
      subst e
      rfl

include hE hf hι hιi hg hfg in
theorem exists_lift :
    ∃ (r : ∀ n, K.obj (op ⦋n⦌ₛ) → E.obj (op ⦋n⦌ₛ))
      (H : ∀ n, K.obj (op ⦋n⦌ₛ) → C(I × Simplex n, X)),
      (∀ (n m : ℕ) (e : Fin (m+1) ↪o Fin (n+1)) (k : K.obj (op ⦋n⦌ₛ)),
        r m (sface K e k) = sface E e (r n k)) ∧
      (∀ (n m : ℕ) (e : Fin (m+1) ↪o Fin (n+1)) (k : K.obj (op ⦋n⦌ₛ)) (t : I) (s : Simplex m),
        H m (sface K e k) (t,s) = H n k (t,orderSimplexMap e s)) ∧
      (∀ n k s, H n k (0,s) = f n k s) ∧ (∀ n k s, H n k (1,s) = π n (r n k) s) ∧
      ∀ n l, r n (ι n l) = g n l := by
  let D (n : ℕ) (k : K.obj (op ⦋n⦌ₛ)) : Cell (X := X) E n :=
    (stages E π K f L ι g hE hf hι hιi hg hfg (n+1)).1 n (Nat.lt_succ_self n) k
  have hD : ∀ n k, Good E π K f L ι g n k (D n k) (fun m e _ => D m (sface K e k)) := by
    intro n k
    have h := (stages E π K f L ι g hE hf hι hιi hg hfg (n+1)).2 n (Nat.lt_succ_self n) k
    have e : (fun m (e : Fin (m+1) ↪o Fin (n+1)) (hm : m < n) =>
        (stages E π K f L ι g hE hf hι hιi hg hfg (n+1)).1 m (hm.trans (Nat.lt_succ_self n))
          (sface K e k)) = fun m e _ => D m (sface K e k) := by
      funext m e hm
      exact stages_agree E π K f L ι g hE hf hι hιi hg hfg _ _ _ _
    rw [e] at h
    exact h
  have hnat : ∀ (n m : ℕ) (e : Fin (m+1) ↪o Fin (n+1)) (k : K.obj (op ⦋n⦌ₛ)),
      (D m (sface K e k)).1 = sface E e (D n k).1 ∧
      ∀ t s, (D m (sface K e k)).2 (t,s) = (D n k).2 (t,orderSimplexMap e s) := by
    intro n m e k
    rcases lt_trichotomy m n with h | h | h
    · have h2 := (hD n k).1 m e h
      exact ⟨h2.1.symm,fun t s => (h2.2 t s).symm⟩
    · subst h
      have ha : e = RelEmbedding.refl _ := eq_refl_of_self e
      subst ha
      rw [sface_refl,sface_refl,orderSimplexMap_refl]
      exact ⟨rfl,fun _ _ => rfl⟩
    · have h2 := Fintype.card_le_of_embedding e.toEmbedding
      simp only [Fintype.card_fin] at h2
      omega
  exact ⟨fun n k => (D n k).1,fun n k => (D n k).2,fun n m e k => (hnat n m e k).1,
    fun n m e k => (hnat n m e k).2,fun n k => (hD n k).2.1,fun n k => (hD n k).2.2.1,
    fun n l => ((hD n (ι n l)).2.2.2 l rfl).1⟩

end Lift

section Chains

theorem mapDomain_chainBd {A : SemiSimplexCategoryᵒᵖ ⥤ Type w} {B : SemiSimplexCategoryᵒᵖ ⥤ Type w'}
    (φ : ∀ n : ℕ, A.obj (op ⦋n⦌ₛ) → B.obj (op ⦋n⦌ₛ))
    (hφ : ∀ (n m : ℕ) (e : Fin (m+1) ↪o Fin (n+1)) (a : A.obj (op ⦋n⦌ₛ)),
      φ m (sface A e a) = sface B e (φ n a))
    (n : ℕ) (z : A.obj (op ⦋n+1⦌ₛ) →₀ ℚ) :
    chainBd B n (Finsupp.lmapDomain ℚ ℚ (φ (n+1)) z) =
      Finsupp.lmapDomain ℚ ℚ (φ n) (chainBd A n z) := by
  have h : (chainBd B n).comp (Finsupp.lmapDomain ℚ ℚ (φ (n+1))) =
      (Finsupp.lmapDomain ℚ ℚ (φ n)).comp (chainBd A n) := by
    refine Finsupp.lhom_ext' (fun a => LinearMap.ext_ring ?_)
    simp only [LinearMap.comp_apply,Finsupp.lsingle_apply,Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single,chainBd_single,Finsupp.mapDomain_finsetSum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Int.cast_smul_eq_zsmul ℚ,← Int.cast_smul_eq_zsmul ℚ,Finsupp.mapDomain_smul,
      Finsupp.mapDomain_single,hφ]
  exact LinearMap.congr_fun h z

theorem chainBd_single_rat {A : SemiSimplexCategoryᵒᵖ ⥤ Type w} (n : ℕ) (a : A.obj (op ⦋n+1⦌ₛ)) :
    chainBd A n (Finsupp.single a 1) =
      ∑ i : Fin (n+2), (-1:ℚ)^i.val • Finsupp.single (sface A (cofaceEmb i) a) 1 := by
  rw [chainBd_single]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Int.cast_smul_eq_zsmul ℚ]
  push_cast
  rfl

variable (X)

def singularDelta : SemiSimplexCategoryᵒᵖ ⥤ Type u where
  obj n := C(Simplex n.unop.len, X)
  map g := TypeCat.ofHom fun f => f.comp (orderSimplexMap (SemiSimplexCategory.homEquiv g.unop))
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ (fun f => ?_)
    change f.comp (orderSimplexMap (RelEmbedding.refl _)) = f
    rw [orderSimplexMap_refl,ContinuousMap.comp_id]
  map_comp g h := by
    refine ConcreteCategory.hom_ext _ _ (fun f => ?_)
    change f.comp (orderSimplexMap ((SemiSimplexCategory.homEquiv h.unop).trans
      (SemiSimplexCategory.homEquiv g.unop))) =
      (f.comp (orderSimplexMap (SemiSimplexCategory.homEquiv g.unop))).comp
        (orderSimplexMap (SemiSimplexCategory.homEquiv h.unop))
    rw [orderSimplexMap_trans,ContinuousMap.comp_assoc]

variable {X}

theorem sface_singularDelta {m n : ℕ} (e : Fin (m+1) ↪o Fin (n+1)) (f : C(Simplex n, X)) :
    sface (singularDelta X) e f = f.comp (orderSimplexMap e) := by
  change f.comp (orderSimplexMap (SemiSimplexCategory.homEquiv (SemiSimplexCategory.homEquiv.symm e))) = _
  rw [Equiv.apply_symm_apply]

theorem chainBd_singularDelta (n : ℕ) (z : Chains ℚ X (n+1)) :
    chainBd (singularDelta X) n z = Chains.boundary ℚ n z := by
  have key : ∀ f : C(Simplex (n+1), X),
      chainBd (singularDelta X) n (Finsupp.single (α := C(Simplex (n+1), X)) f 1) =
        Chains.boundary ℚ n (Chains.generator f) := by
    intro f
    refine (chainBd_single_rat (A := singularDelta X) n f).trans
      (Eq.trans ?_ (Chains.boundary_generator ℚ f).symm)
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [sface_singularDelta,orderSimplexMap_coface]
    rfl
  have h : chainBd (singularDelta X) n = Chains.boundary (X := X) ℚ n :=
    Finsupp.lhom_ext' (fun f => LinearMap.ext_ring (key f))
  exact LinearMap.congr_fun h z

def prismCoface (n : ℕ) (i : Fin (n+2)) : C(I × Simplex n, I × Simplex (n+1)) :=
  ContinuousMap.prodMk .fst ((facet i).comp .snd)

def prismUniversal (n : ℕ) : Chains ℚ (I × Simplex n) (n+1) :=
  Prism.contractions.homotopyChains (Prism.sliceChains ℚ 1) (Prism.sliceChains ℚ 0) n

theorem boundary_prismUniversal_zero :
    Chains.boundary ℚ 0 (prismUniversal 0) =
      Chains.generator (Prism.slice 1 0) - Chains.generator (Prism.slice 0 0) :=
  Prism.contractions.boundary_homotopyChains_zero _ _ (by
    rw [Prism.augment_slice,Prism.augment_slice])

theorem boundary_prismUniversal_succ (n : ℕ) :
    Chains.boundary ℚ (n+1) (prismUniversal (n+1)) =
      Chains.generator (Prism.slice 1 (n+1)) - Chains.generator (Prism.slice 0 (n+1)) -
        ∑ i : Fin (n+2), (-1:ℚ)^i.val •
          Chains.push ℚ (prismCoface n i) (n+1) (prismUniversal n) := by
  have h := Prism.contractions.boundary_homotopyChains_succ
    (Prism.sliceChains ℚ 1) (Prism.sliceChains ℚ 0) (by
      rw [Prism.augment_slice,Prism.augment_slice]) n
  rw [CosemisimplicialSpace.coboundary_apply] at h
  exact h

variable {K : SemiSimplexCategoryᵒᵖ ⥤ Type w} (H : ∀ n, K.obj (op ⦋n⦌ₛ) → C(I × Simplex n, X))

def prismOperator (n : ℕ) : (K.obj (op ⦋n⦌ₛ) →₀ ℚ) →ₗ[ℚ] Chains ℚ X (n+1) :=
  Finsupp.linearCombination ℚ fun k => Chains.push ℚ (H n k) (n+1) (prismUniversal n)

theorem prismOperator_single (n : ℕ) (k : K.obj (op ⦋n⦌ₛ)) :
    prismOperator H n (Finsupp.single k 1) = Chains.push ℚ (H n k) (n+1) (prismUniversal n) := by
  rw [prismOperator,Finsupp.linearCombination_single,one_smul]

variable (f₀ f₁ : ∀ n, K.obj (op ⦋n⦌ₛ) → C(Simplex n, X))
  (h₀ : ∀ n k s, H n k (0,s) = f₀ n k s) (h₁ : ∀ n k s, H n k (1,s) = f₁ n k s)

include h₀ h₁ in
theorem push_slices (n : ℕ) (k : K.obj (op ⦋n⦌ₛ)) :
    Chains.push ℚ (H n k) n
        (Chains.generator (Prism.slice 1 n) - Chains.generator (Prism.slice 0 n)) =
      Finsupp.single (f₁ n k) 1 - Finsupp.single (f₀ n k) 1 := by
  have e0 : (H n k).comp (Prism.slice 0 n) = f₀ n k := ContinuousMap.ext (h₀ n k)
  have e1 : (H n k).comp (Prism.slice 1 n) = f₁ n k := ContinuousMap.ext (h₁ n k)
  rw [map_sub,Chains.push_generator,Chains.push_generator,e0,e1]
  rfl

include h₀ h₁ in
theorem prismOperator_zero (z : K.obj (op ⦋0⦌ₛ) →₀ ℚ) :
    Chains.boundary ℚ 0 (prismOperator H 0 z) =
      Finsupp.lmapDomain ℚ ℚ (f₁ 0) z - Finsupp.lmapDomain ℚ ℚ (f₀ 0) z := by
  have h : (Chains.boundary ℚ 0).comp (prismOperator H 0) =
      Finsupp.lmapDomain ℚ ℚ (f₁ 0) - Finsupp.lmapDomain ℚ ℚ (f₀ 0) := by
    refine Finsupp.lhom_ext' (fun k => LinearMap.ext_ring ?_)
    simp only [LinearMap.comp_apply,Finsupp.lsingle_apply,LinearMap.sub_apply,
      Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,prismOperator_single]
    rw [← Chains.push_boundary,boundary_prismUniversal_zero]
    exact push_slices H f₀ f₁ h₀ h₁ 0 k
  exact LinearMap.congr_fun h z

variable (hH : ∀ (n m : ℕ) (e : Fin (m+1) ↪o Fin (n+1)) (k : K.obj (op ⦋n⦌ₛ)) (t : I) (s : Simplex m),
  H m (sface K e k) (t,s) = H n k (t,orderSimplexMap e s))

include h₀ h₁ hH in
theorem prismOperator_succ (n : ℕ) (z : K.obj (op ⦋n+1⦌ₛ) →₀ ℚ) :
    Chains.boundary ℚ (n+1) (prismOperator H (n+1) z) + prismOperator H n (chainBd K n z) =
      Finsupp.lmapDomain ℚ ℚ (f₁ (n+1)) z - Finsupp.lmapDomain ℚ ℚ (f₀ (n+1)) z := by
  have h : (Chains.boundary ℚ (n+1)).comp (prismOperator H (n+1)) +
      (prismOperator H n).comp (chainBd K n) =
      Finsupp.lmapDomain ℚ ℚ (f₁ (n+1)) - Finsupp.lmapDomain ℚ ℚ (f₀ (n+1)) := by
    refine Finsupp.lhom_ext' (fun k => LinearMap.ext_ring ?_)
    simp only [LinearMap.comp_apply,Finsupp.lsingle_apply,LinearMap.add_apply,LinearMap.sub_apply,
      Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,prismOperator_single,chainBd_single_rat,
      map_sum,map_smul]
    have e : ∀ i : Fin (n+2),
        Chains.push ℚ (H n (sface K (cofaceEmb i) k)) (n+1) (prismUniversal n) =
          Chains.push ℚ (H (n+1) k) (n+1)
            (Chains.push ℚ (prismCoface n i) (n+1) (prismUniversal n)) := by
      intro i
      have hc : (H (n+1) k).comp (prismCoface n i) = H n (sface K (cofaceEmb i) k) := by
        refine ContinuousMap.ext (fun p => ?_)
        have hp := hH (n+1) n (cofaceEmb i) k p.1 p.2
        rw [orderSimplexMap_coface] at hp
        exact hp.symm
      rw [OAI.Topology.SingularHomology.push_comp,hc]
    rw [← Chains.push_boundary,boundary_prismUniversal_succ,map_sub,map_sum,
      push_slices H f₀ f₁ h₀ h₁]
    simp only [map_smul,e]
    exact sub_add_cancel _ _
  exact LinearMap.congr_fun h z

end Chains

section Cylinder

def monoMap {m n : ℕ} (g : Fin (m+1) → Fin (n+1)) : C(Simplex m, Simplex n) :=
  ⟨_,OAI.Analysis.FunctionSimplex.stdSimplex.continuous_map g⟩

theorem monoMap_comp {l m n : ℕ} (g : Fin (m+1) → Fin (n+1)) (h : Fin (l+1) → Fin (m+1)) :
    monoMap (g ∘ h) = (monoMap g).comp (monoMap h) :=
  ContinuousMap.ext fun s => (OAI.Analysis.FunctionSimplex.stdSimplex.map_comp_apply h g s).symm

theorem orderSimplexMap_eq_monoMap {m n : ℕ} (e : Fin (m+1) ↪o Fin (n+1)) : orderSimplexMap e = monoMap e :=
  rfl

variable (E : SemiSimplexCategoryᵒᵖ ⥤ Type v) (π : ∀ n, E.obj (op ⦋n⦌ₛ) → C(Simplex n, X))

structure CylCell (n : ℕ) : Type v where
  p : ℕ
  y : E.obj (op ⦋p⦌ₛ)
  c : Fin (n+1) ↪o Fin (p+1) × Fin 2
  surj : ∀ a, ∃ i, (c i).1 = a
  low : (c 0).2 = 0

variable {E}

def IsFace {n m : ℕ} (δ : Fin (m+1) ↪o Fin (n+1)) (a : CylCell E n) (b : CylCell E m) : Prop :=
  ∃ ι : Fin (b.p+1) ↪o Fin (a.p+1), b.y = sface E ι a.y ∧
    ∀ i, a.c (δ i) = (ι (b.c i).1,(b.c i).2)

theorem IsFace.unique {n m : ℕ} {δ : Fin (m+1) ↪o Fin (n+1)} {a : CylCell E n}
    {b b' : CylCell E m} (h : IsFace δ a b) (h' : IsFace δ a b') : b = b' := by
  obtain ⟨p,y,c,hs,hl⟩ := b
  obtain ⟨p',y',c',hs',hl'⟩ := b'
  obtain ⟨ι,hy,hc⟩ := h
  obtain ⟨ι',hy',hc'⟩ := h'
  dsimp only at ι hy hc ι' hy' hc'
  have hr : Finset.univ.map ι.toEmbedding = Finset.univ.map ι'.toEmbedding := by
    ext x
    simp only [Finset.mem_map,Finset.mem_univ,true_and,RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨z,rfl⟩
      obtain ⟨i,hi⟩ := hs z
      refine ⟨(c' i).1,?_⟩
      rw [← hi]
      exact (congrArg Prod.fst ((hc' i).symm.trans (hc i)))
    · rintro ⟨z,rfl⟩
      obtain ⟨i,hi⟩ := hs' z
      refine ⟨(c i).1,?_⟩
      rw [← hi]
      exact (congrArg Prod.fst ((hc i).symm.trans (hc' i)))
  have hp : p = p' := by
    have h2 := congrArg Finset.card hr
    simp only [Finset.card_map,Finset.card_univ,Fintype.card_fin] at h2
    omega
  subst hp
  have hcard : (Finset.univ.map ι.toEmbedding).card = p+1 := by
    rw [Finset.card_map,Finset.card_univ,Fintype.card_fin]
  have hι : ι = ι' :=
    (Finset.orderEmbOfFin_unique' hcard (f := ι)
      (fun x => Finset.mem_map_of_mem _ (Finset.mem_univ x))).trans
    (Finset.orderEmbOfFin_unique' hcard (f := ι')
      (fun x => hr ▸ Finset.mem_map_of_mem _ (Finset.mem_univ x))).symm
  subst hι
  have hcc : c = c' := by
    refine DFunLike.ext _ _ (fun i => ?_)
    have h2 := (hc i).symm.trans (hc' i)
    exact Prod.ext (ι.injective (Prod.mk.inj h2).1) (Prod.mk.inj h2).2
  rw [CylCell.mk.injEq]
  exact ⟨rfl,heq_of_eq (hy.trans hy'.symm),heq_of_eq hcc⟩

theorem exists_face {n m : ℕ} (δ : Fin (m+1) ↪o Fin (n+1)) (a : CylCell E n)
    (h : (a.c (δ 0)).2 = 0) : ∃ b : CylCell E m, IsFace δ a b := by
  let A : Finset (Fin (a.p+1)) := Finset.univ.image (fun i => (a.c (δ i)).1)
  have hA : A.Nonempty := Finset.univ_nonempty.image _
  obtain ⟨p,hp⟩ : ∃ p, A.card = p+1 := ⟨A.card-1,by
    have := hA.card_pos
    omega⟩
  let ι : Fin (p+1) ↪o Fin (a.p+1) := A.orderEmbOfFin hp
  have hr : ∀ i, ∃ b, ι b = (a.c (δ i)).1 := by
    intro i
    have : (a.c (δ i)).1 ∈ Set.range ι := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    exact this
  choose b hb using hr
  have hmono : StrictMono (fun i => (b i,(a.c (δ i)).2)) := by
    intro i j hij
    have h2 : a.c (δ i) < a.c (δ j) := a.c.strictMono (δ.strictMono hij)
    have e : ∀ k, a.c (δ k) = (ι (b k),(a.c (δ k)).2) := fun k => Prod.ext (hb k).symm rfl
    rw [e i,e j] at h2
    simpa only [Prod.lt_iff,ι.lt_iff_lt,ι.le_iff_le] using h2
  refine ⟨⟨p,sface E ι a.y,chainEmb _ hmono,fun z => ?_,h⟩,ι,rfl,fun i => ?_⟩
  · have hz : ι z ∈ A := A.orderEmbOfFin_mem hp z
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hz
    refine ⟨i,?_⟩
    rw [chainEmb_apply]
    exact ι.injective ((hb i).trans hi)
  · have e : (chainEmb _ hmono) i = (b i,(a.c (δ i)).2) := by
      rw [chainEmb_apply]
    change a.c (δ i) = (ι ((chainEmb _ hmono) i).1,
      ((chainEmb _ hmono) i).2)
    rw [e]
    exact Prod.ext (hb i).symm rfl

theorem level_mono {n p : ℕ} (c : Fin (n+1) ↪o Fin (p+1) × Fin 2) {i j : Fin (n+1)} (h : i ≤ j) :
    (c i).2 ≤ (c j).2 :=
  (c.monotone h).2

theorem strictMono_fst_of_level {n m p : ℕ} (δ : Fin (m+1) ↪o Fin (n+1))
    (c : Fin (n+1) ↪o Fin (p+1) × Fin 2) (h : (c (δ 0)).2 ≠ 0) :
    StrictMono (fun i => (c (δ i)).1) := by
  have h1 : ∀ i, (c (δ i)).2 = 1 := by
    intro i
    have h2 := level_mono c (δ.monotone (Fin.zero_le i))
    omega
  intro i j hij
  have h2 : c (δ i) < c (δ j) := c.strictMono (δ.strictMono hij)
  rcases Prod.lt_iff.mp h2 with h3 | h3
  · exact h3.1
  · rw [h1 i,h1 j] at h3
    exact absurd h3.2 (lt_irrefl _)

def cylMap {n m : ℕ} (δ : Fin (m+1) ↪o Fin (n+1)) :
    CylCell E n ⊕ C(Simplex n, X) → CylCell E m ⊕ C(Simplex m, X) :=
  Sum.elim
    (fun a => if h : (a.c (δ 0)).2 = 0 then Sum.inl (exists_face δ a h).choose
      else Sum.inr (π m (sface E
        (chainEmb _ (strictMono_fst_of_level δ a.c h)) a.y)))
    (fun f => Sum.inr (f.comp (orderSimplexMap δ)))

theorem cylMap_inl_zero {n m : ℕ} {δ : Fin (m+1) ↪o Fin (n+1)} {a : CylCell E n}
    {b : CylCell E m} (h : (a.c (δ 0)).2 = 0) (hb : IsFace δ a b) :
    cylMap π δ (.inl a) = .inl b := by
  change dite _ _ _ = _
  rw [dite_eq_left h]
  exact congrArg Sum.inl ((exists_face δ a h).choose_spec.unique hb)

theorem cylMap_inl_one {n m : ℕ} {δ : Fin (m+1) ↪o Fin (n+1)} {a : CylCell E n}
    (h : (a.c (δ 0)).2 ≠ 0) (ε : Fin (m+1) ↪o Fin (a.p+1)) (hε : ∀ i, ε i = (a.c (δ i)).1) :
    cylMap π δ (.inl a) = .inr (π m (sface E ε a.y)) := by
  change dite _ _ _ = _
  rw [dite_eq_right h]
  have e : chainEmb _ (strictMono_fst_of_level δ a.c h) = ε := by
    exact DFunLike.ext _ _ (fun i => (hε i).symm)
  rw [e]

theorem cylMap_refl (n : ℕ) (z : CylCell E n ⊕ C(Simplex n, X)) :
    cylMap π (RelEmbedding.refl _) z = z := by
  rcases z with a | f
  · exact cylMap_inl_zero π a.low ⟨RelEmbedding.refl _,(sface_refl E _).symm,fun _ => rfl⟩
  · change Sum.inr (f.comp (orderSimplexMap (RelEmbedding.refl _))) = _
    rw [orderSimplexMap_refl,ContinuousMap.comp_id]

variable (hπ : ∀ (n m : ℕ) (e : Fin (m+1) ↪o Fin (n+1)) (y : E.obj (op ⦋n⦌ₛ)),
  π m (sface E e y) = (π n y).comp (orderSimplexMap e))

include hπ in
theorem cylMap_trans {l m n : ℕ} (δ₂ : Fin (l+1) ↪o Fin (m+1)) (δ₁ : Fin (m+1) ↪o Fin (n+1))
    (z : CylCell E n ⊕ C(Simplex n, X)) :
    cylMap π (δ₂.trans δ₁) z = cylMap π δ₂ (cylMap π δ₁ z) := by
  rcases z with a | f
  swap
  · change Sum.inr (f.comp (orderSimplexMap (δ₂.trans δ₁))) =
      Sum.inr ((f.comp (orderSimplexMap δ₁)).comp (orderSimplexMap δ₂))
    rw [orderSimplexMap_trans,ContinuousMap.comp_assoc]
  by_cases h1 : (a.c (δ₁ 0)).2 = 0
  · obtain ⟨b,hb⟩ := exists_face δ₁ a h1
    have hb' := hb
    obtain ⟨ι,hy,hc⟩ := hb'
    rw [cylMap_inl_zero π h1 hb]
    have hlev : (b.c (δ₂ 0)).2 = (a.c (δ₁ (δ₂ 0))).2 := (congrArg Prod.snd (hc (δ₂ 0))).symm
    by_cases h2 : (b.c (δ₂ 0)).2 = 0
    · obtain ⟨d,hd⟩ := exists_face δ₂ b h2
      rw [cylMap_inl_zero π h2 hd]
      refine cylMap_inl_zero π (hlev.symm.trans h2) ?_
      obtain ⟨ι',hy',hc'⟩ := hd
      refine ⟨ι'.trans ι,?_,fun i => ?_⟩
      · rw [hy',hy,sface_sface]
      · change a.c (δ₁ (δ₂ i)) = _
        rw [hc,hc']
        rfl
    · let ε : Fin (l+1) ↪o Fin (b.p+1) :=
        chainEmb _ (strictMono_fst_of_level δ₂ b.c h2)
      have hε : ∀ i, ε i = (b.c (δ₂ i)).1 := fun i => by
        rw [chainEmb_apply]
      rw [cylMap_inl_one π h2 ε hε,cylMap_inl_one π (fun h => h2 (hlev.trans h)) (ε.trans ι)
        (fun i => ?_),hy,sface_sface]
      change ι (ε i) = (a.c (δ₁ (δ₂ i))).1
      rw [hε,hc]
  · let ε : Fin (m+1) ↪o Fin (a.p+1) :=
      chainEmb _ (strictMono_fst_of_level δ₁ a.c h1)
    have hε : ∀ i, ε i = (a.c (δ₁ i)).1 := fun i => by rw [chainEmb_apply]
    have h2 : (a.c ((δ₂.trans δ₁) 0)).2 ≠ 0 := by
      intro h
      have h3 := level_mono a.c (δ₁.monotone (Fin.zero_le (δ₂ 0)))
      change (a.c (δ₁ (δ₂ 0))).2 = 0 at h
      omega
    rw [cylMap_inl_one π h1 ε hε,cylMap_inl_one π h2 (δ₂.trans ε) (fun i => hε (δ₂ i))]
    change Sum.inr _ = Sum.inr ((π m (sface E ε a.y)).comp (orderSimplexMap δ₂))
    rw [← hπ,sface_sface]

def cylinder : SemiSimplexCategoryᵒᵖ ⥤ Type (max u v) where
  obj n := CylCell E n.unop.len ⊕ C(Simplex n.unop.len, X)
  map g := TypeCat.ofHom (cylMap π (SemiSimplexCategory.homEquiv g.unop))
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ (fun z => ?_)
    change cylMap π (RelEmbedding.refl _) z = z
    exact cylMap_refl π _ z
  map_comp g h := by
    refine ConcreteCategory.hom_ext _ _ (fun z => ?_)
    change cylMap π ((SemiSimplexCategory.homEquiv h.unop).trans
        (SemiSimplexCategory.homEquiv g.unop)) z =
      cylMap π (SemiSimplexCategory.homEquiv h.unop)
        (cylMap π (SemiSimplexCategory.homEquiv g.unop) z)
    exact cylMap_trans π hπ _ _ z

theorem sface_cylinder {m n : ℕ} (e : Fin (m+1) ↪o Fin (n+1))
    (z : CylCell E n ⊕ C(Simplex n, X)) :
    sface (cylinder π hπ) e z = cylMap π e z := by
  change cylMap π (SemiSimplexCategory.homEquiv (SemiSimplexCategory.homEquiv.symm e)) z = _
  rw [Equiv.apply_symm_apply]

def cylProjection (n : ℕ) : CylCell E n ⊕ C(Simplex n, X) → C(Simplex n, X) :=
  Sum.elim (fun a => (π a.p a.y).comp (monoMap fun i => (a.c i).1)) (fun f => f)

include hπ in
theorem cylProjection_cylMap {n m : ℕ} (e : Fin (m+1) ↪o Fin (n+1))
    (z : CylCell E n ⊕ C(Simplex n, X)) :
    cylProjection π m (cylMap π e z) = (cylProjection π n z).comp (orderSimplexMap e) := by
  rcases z with a | f
  swap
  · rfl
  have key : ∀ ε : Fin (m+1) → Fin (a.p+1), (∀ i, ε i = (a.c (e i)).1) →
      (π a.p a.y).comp (monoMap ε) =
        ((π a.p a.y).comp (monoMap fun i => (a.c i).1)).comp (orderSimplexMap e) := by
    intro ε hε
    rw [orderSimplexMap_eq_monoMap,ContinuousMap.comp_assoc,← monoMap_comp]
    congr 2
    exact funext hε
  by_cases h : (a.c (e 0)).2 = 0
  · obtain ⟨b,hb⟩ := exists_face e a h
    rw [cylMap_inl_zero π h hb]
    obtain ⟨ι,hy,hc⟩ := hb
    change (π b.p b.y).comp (monoMap fun i => (b.c i).1) = _
    rw [hy,hπ,ContinuousMap.comp_assoc,orderSimplexMap_eq_monoMap,← monoMap_comp]
    exact key _ (fun i => (congrArg Prod.fst (hc i)).symm)
  · let ε : Fin (m+1) ↪o Fin (a.p+1) :=
      chainEmb _ (strictMono_fst_of_level e a.c h)
    have hε : ∀ i, ε i = (a.c (e i)).1 := fun i => by rw [chainEmb_apply]
    rw [cylMap_inl_one π h ε hε]
    change π m (sface E ε a.y) = _
    rw [hπ,orderSimplexMap_eq_monoMap ε]
    exact key _ hε

def bottomEmb (n : ℕ) : Fin (n+1) ↪o Fin (n+1) × Fin 2 :=
  chainEmb (fun i => (i,0)) fun _ _ h => Prod.lt_iff.mpr (Or.inl ⟨h,le_rfl⟩)

theorem bottomEmb_apply (n : ℕ) (i : Fin (n+1)) : bottomEmb n i = (i,0) :=
  rfl

def bottomCell (n : ℕ) (y : E.obj (op ⦋n⦌ₛ)) : CylCell E n where
  p := n
  y := y
  c := bottomEmb n
  surj a := ⟨a,congrArg Prod.fst (bottomEmb_apply n a)⟩
  low := congrArg Prod.snd (bottomEmb_apply n 0)

theorem bottomCell_c (n : ℕ) (y : E.obj (op ⦋n⦌ₛ)) (i : Fin (n+1)) :
    ((bottomCell n y).c i : Fin (n+1) × Fin 2) = (i,0) :=
  bottomEmb_apply n i

theorem bottomCell_injective (n : ℕ) : Injective (bottomCell (E := E) n) := by
  intro y y' h
  exact eq_of_heq (CylCell.mk.inj h).2.1

theorem cylMap_bottom {n m : ℕ} (e : Fin (m+1) ↪o Fin (n+1)) (y : E.obj (op ⦋n⦌ₛ)) :
    cylMap π e (.inl (bottomCell n y)) = .inl (bottomCell m (sface E e y)) := by
  refine cylMap_inl_zero π (by rw [bottomCell_c]) ⟨e,rfl,fun i => ?_⟩
  rw [bottomCell_c]
  change _ = (e ((bottomCell m (sface E e y)).c i).1,((bottomCell m (sface E e y)).c i).2)
  rw [bottomCell_c]

theorem val_predAbove {n : ℕ} (t : Fin (n+1)) (k : Fin (n+2)) :
    (t.predAbove k).val = if t.val < k.val then k.val-1 else k.val := by
  unfold Fin.predAbove
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rfl

def prismEmb {n : ℕ} (t : Fin (n+1)) : Fin (n+2) ↪o Fin (n+1) × Fin 2 :=
  chainEmb (fun i => (t.predAbove i,if t.castSucc < i then 1 else 0)) <| by
    intro i j h
    have h' : i.val < j.val := h
    refine Prod.lt_iff.mpr ?_
    simp only [Fin.lt_def,Fin.le_def,val_predAbove,Fin.val_castSucc]
    split_ifs <;> simp <;> omega

theorem prismEmb_apply {n : ℕ} (t : Fin (n+1)) (i : Fin (n+2)) :
    prismEmb t i = (t.predAbove i,if t.castSucc < i then 1 else 0) :=
  rfl

def prismCell {n : ℕ} (y : E.obj (op ⦋n⦌ₛ)) (t : Fin (n+1)) : CylCell E (n+1) where
  p := n
  y := y
  c := prismEmb t
  surj a := by
    by_cases h : a ≤ t
    · exact ⟨a.castSucc,(congrArg Prod.fst (prismEmb_apply t _)).trans
        (Fin.predAbove_castSucc_of_le t a h)⟩
    · exact ⟨a.succ,(congrArg Prod.fst (prismEmb_apply t _)).trans
        (Fin.predAbove_succ_of_le t a (not_le.mp h).le)⟩
  low := by
    change (if t.castSucc < (0 : Fin (n+2)) then (1 : Fin 2) else 0) = 0
    exact ite_eq_right (Fin.not_lt_zero _)

theorem prismCell_c {n : ℕ} (y : E.obj (op ⦋n⦌ₛ)) (t : Fin (n+1)) (i : Fin (n+2)) :
    ((prismCell y t).c i : Fin (n+1) × Fin 2) =
      (t.predAbove i,if t.castSucc < i then 1 else 0) :=
  prismEmb_apply t i

theorem val_cofaceEmb {n : ℕ} (s : Fin (n+2)) (i : Fin (n+1)) :
    (cofaceEmb s i).val = if i.val < s.val then i.val else i.val+1 := by
  change (s.succAbove i).val = _
  unfold Fin.succAbove
  simp only [apply_ite Fin.val,Fin.val_castSucc,Fin.val_succ,Fin.lt_def]

theorem cylMap_congr {n m p : ℕ} (y : E.obj (op ⦋p⦌ₛ)) (c c' : Fin (m+1) ↪o Fin (p+1) × Fin 2)
    (hs : ∀ a, ∃ i, (c i).1 = a) (hl : (c 0).2 = 0) (hs' : ∀ a, ∃ i, (c' i).1 = a)
    (hl' : (c' 0).2 = 0) (e e' : Fin (n+1) ↪o Fin (m+1)) (h : ∀ i, c (e i) = c' (e' i)) :
    cylMap π e (.inl ⟨p,y,c,hs,hl⟩) = cylMap π e' (.inl ⟨p,y,c',hs',hl'⟩) := by
  by_cases h0 : (c (e 0)).2 = 0
  · obtain ⟨b,hb⟩ := exists_face e (⟨p,y,c,hs,hl⟩ : CylCell E m) h0
    rw [cylMap_inl_zero π (a := ⟨p,y,c,hs,hl⟩) h0 hb]
    obtain ⟨ι,hy,hc⟩ := hb
    exact (cylMap_inl_zero π (a := ⟨p,y,c',hs',hl'⟩)
      (show (c' (e' 0)).2 = 0 from h 0 ▸ h0)
      ⟨ι,hy,fun i => (h i).symm.trans (hc i)⟩).symm
  · let ε : Fin (n+1) ↪o Fin (p+1) := chainEmb _ (strictMono_fst_of_level e c h0)
    have h0' : (c' (e' 0)).2 ≠ 0 := h 0 ▸ h0
    rw [cylMap_inl_one π (a := ⟨p,y,c,hs,hl⟩) h0 ε (fun _ => rfl)]
    exact (cylMap_inl_one π (a := ⟨p,y,c',hs',hl'⟩) h0' ε
      (fun i => congrArg Prod.fst (h i))).symm

theorem face_middle {n : ℕ} (y : E.obj (op ⦋n+1⦌ₛ)) (t : Fin (n+1)) :
    cylMap π (cofaceEmb t.succ.castSucc) (.inl (prismCell y t.succ)) =
      cylMap π (cofaceEmb t.castSucc.succ) (.inl (prismCell y t.castSucc)) := by
  refine cylMap_congr π y (prismEmb t.succ) (prismEmb t.castSucc) (prismCell y t.succ).surj
    (prismCell y t.succ).low (prismCell y t.castSucc).surj (prismCell y t.castSucc).low _ _
    (fun i => ?_)
  rw [prismEmb_apply,prismEmb_apply]
  refine Prod.ext (Fin.ext ?_) ?_
  · simp only [val_predAbove,val_cofaceEmb,Fin.val_succ,Fin.val_castSucc]
    split_ifs <;> omega
  · simp only [Fin.lt_def,val_cofaceEmb,Fin.val_succ,Fin.val_castSucc]
    split_ifs <;> first | rfl | omega

theorem face_top {n : ℕ} (y : E.obj (op ⦋n⦌ₛ)) :
    cylMap π (cofaceEmb (0 : Fin (n+1)).castSucc) (.inl (prismCell y 0)) = .inr (π n y) := by
  have hc : ∀ i, (prismCell y 0).c (cofaceEmb (0 : Fin (n+1)).castSucc i) = (i,1) := by
    intro i
    have hv : (cofaceEmb (0 : Fin (n+1)).castSucc i).val = i.val+1 := by
      rw [val_cofaceEmb]
      exact ite_eq_right (Nat.not_lt_zero _)
    rw [prismCell_c]
    refine Prod.ext (Fin.ext ?_) ?_
    · change ((0 : Fin (n+1)).predAbove (cofaceEmb (0 : Fin (n+1)).castSucc i)).val = i.val
      rw [val_predAbove,hv]
      exact ite_eq_left (Nat.succ_pos _)
    · change (if (0 : Fin (n+1)).castSucc < cofaceEmb (0 : Fin (n+1)).castSucc i
          then (1 : Fin 2) else 0) = 1
      refine ite_eq_left (Fin.lt_def.mpr ?_)
      rw [hv]
      exact Nat.succ_pos _
  have h0 : ((prismCell y 0).c (cofaceEmb (0 : Fin (n+1)).castSucc 0)).2 ≠ 0 := by
    rw [hc]
    exact one_ne_zero
  rw [cylMap_inl_one π h0 (RelEmbedding.refl _) (fun i => (congrArg Prod.fst (hc i)).symm)]
  exact congrArg (fun z => Sum.inr (π n z)) (sface_refl E y)

theorem face_bottom {n : ℕ} (y : E.obj (op ⦋n⦌ₛ)) :
    cylMap π (cofaceEmb (Fin.last n).succ) (.inl (prismCell y (Fin.last n))) =
      .inl (bottomCell n y) := by
  have hc : ∀ i, (prismCell y (Fin.last n)).c (cofaceEmb (Fin.last n).succ i) = (i,0) := by
    intro i
    have hi := i.isLt
    have hv : (cofaceEmb (Fin.last n).succ i).val = i.val := by
      rw [val_cofaceEmb]
      refine ite_eq_left ?_
      rw [Fin.val_succ,Fin.val_last]
      omega
    rw [prismCell_c]
    refine Prod.ext (Fin.ext ?_) ?_
    · change ((Fin.last n).predAbove (cofaceEmb (Fin.last n).succ i)).val = i.val
      rw [val_predAbove,hv,Fin.val_last]
      exact ite_eq_right (by omega)
    · change (if (Fin.last n).castSucc < cofaceEmb (Fin.last n).succ i then (1 : Fin 2) else 0) = 0
      refine ite_eq_right (fun h => ?_)
      rw [Fin.lt_def,hv,Fin.val_castSucc,Fin.val_last] at h
      omega
  refine cylMap_inl_zero π (by rw [hc]) ⟨RelEmbedding.refl _,(sface_refl E y).symm,fun i => ?_⟩
  exact (hc i).trans (congrArg (fun q : Fin (n+1) × Fin 2 => (RelEmbedding.refl (α := Fin (n+1)) (· ≤ ·) q.1,q.2))
    (bottomCell_c n y i)).symm

theorem face_low {n : ℕ} (y : E.obj (op ⦋n+1⦌ₛ)) (t : Fin (n+1)) (s : Fin (n+2))
    (h : s.val ≤ t.val) :
    cylMap π (cofaceEmb s.castSucc) (.inl (prismCell y t.succ)) =
      .inl (prismCell (sface E (cofaceEmb s) y) t) := by
  have ht := t.isLt
  have hc : ∀ i, (prismCell y t.succ).c (cofaceEmb s.castSucc i) =
      (cofaceEmb s ((prismCell (sface E (cofaceEmb s) y) t).c i).1,
        ((prismCell (sface E (cofaceEmb s) y) t).c i).2) := by
    intro i
    have hi := i.isLt
    rw [prismCell_c,prismCell_c]
    refine Prod.ext (Fin.ext ?_) ?_
    · simp only [val_predAbove,val_cofaceEmb,Fin.val_succ,Fin.val_castSucc]
      split_ifs <;> omega
    · simp only [Fin.lt_def,val_cofaceEmb,Fin.val_succ,Fin.val_castSucc]
      split_ifs <;> first | rfl | omega
  refine cylMap_inl_zero π ?_ ⟨cofaceEmb s,rfl,hc⟩
  rw [hc]
  exact (prismCell (sface E (cofaceEmb s) y) t).low

theorem face_high {n : ℕ} (y : E.obj (op ⦋n+1⦌ₛ)) (t : Fin (n+1)) (s : Fin (n+2))
    (h : t.val < s.val) :
    cylMap π (cofaceEmb s.succ) (.inl (prismCell y t.castSucc)) =
      .inl (prismCell (sface E (cofaceEmb s) y) t) := by
  have hs := s.isLt
  have hc : ∀ i, (prismCell y t.castSucc).c (cofaceEmb s.succ i) =
      (cofaceEmb s ((prismCell (sface E (cofaceEmb s) y) t).c i).1,
        ((prismCell (sface E (cofaceEmb s) y) t).c i).2) := by
    intro i
    have hi := i.isLt
    rw [prismCell_c,prismCell_c]
    refine Prod.ext (Fin.ext ?_) ?_
    · simp only [val_predAbove,val_cofaceEmb,Fin.val_succ,Fin.val_castSucc]
      split_ifs <;> omega
    · simp only [Fin.lt_def,val_cofaceEmb,Fin.val_succ,Fin.val_castSucc]
      split_ifs <;> first | rfl | omega
  refine cylMap_inl_zero π ?_ ⟨cofaceEmb s,rfl,hc⟩
  rw [hc]
  exact (prismCell (sface E (cofaceEmb s) y) t).low

def cylOperator (n : ℕ) :
    (E.obj (op ⦋n⦌ₛ) →₀ ℚ) →ₗ[ℚ] ((cylinder π hπ).obj (op ⦋n+1⦌ₛ) →₀ ℚ) :=
  Finsupp.linearCombination ℚ fun y => ∑ t : Fin (n+1), (-1:ℚ)^t.val •
    Finsupp.single (α := CylCell E (n+1) ⊕ C(Simplex (n+1), X)) (.inl (prismCell y t)) 1

def faceTerm {n : ℕ} (y : E.obj (op ⦋n⦌ₛ)) (t : Fin (n+1)) (s : Fin (n+2)) :
    (cylinder π hπ).obj (op ⦋n⦌ₛ) →₀ ℚ :=
  (-1:ℚ)^(t.val+s.val) •
    Finsupp.single (α := CylCell E n ⊕ C(Simplex n, X))
      (cylMap π (cofaceEmb s) (.inl (prismCell y t))) 1

theorem chainBd_cylOperator_single (n : ℕ) (y : E.obj (op ⦋n⦌ₛ)) :
    chainBd (cylinder π hπ) n (cylOperator π hπ n (Finsupp.single y 1)) =
      ∑ p : Fin (n+1) × Fin (n+2), faceTerm π hπ y p.1 p.2 := by
  rw [cylOperator,Finsupp.linearCombination_single,one_smul,map_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  refine (map_smul (chainBd (cylinder π hπ) n) _ _).trans ?_
  refine (congrArg _ (chainBd_single_rat (A := cylinder π hπ) n _)).trans ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [smul_smul,← pow_add,sface_cylinder]
  rfl

theorem sum_end_terms (n : ℕ) (y : E.obj (op ⦋n⦌ₛ)) :
    ∑ t : Fin (n+1), (faceTerm π hπ y t t.castSucc + faceTerm π hπ y t t.succ) =
      Finsupp.single (α := CylCell E n ⊕ C(Simplex n, X)) (.inr (π n y)) 1 -
        Finsupp.single (α := CylCell E n ⊕ C(Simplex n, X)) (.inl (bottomCell n y)) 1 := by
  let A (t : Fin (n+1)) : (cylinder π hπ).obj (op ⦋n⦌ₛ) →₀ ℚ :=
    Finsupp.single (α := CylCell E n ⊕ C(Simplex n, X))
      (cylMap π (cofaceEmb t.castSucc) (.inl (prismCell y t))) 1
  let B (t : Fin (n+1)) : (cylinder π hπ).obj (op ⦋n⦌ₛ) →₀ ℚ :=
    Finsupp.single (α := CylCell E n ⊕ C(Simplex n, X))
      (cylMap π (cofaceEmb t.succ) (.inl (prismCell y t))) 1
  have e : ∀ t : Fin (n+1),
      faceTerm π hπ y t t.castSucc + faceTerm π hπ y t t.succ = A t - B t := by
    intro t
    have e1 : (-1:ℚ)^(t.val+t.castSucc.val) = 1 := by
      rw [Fin.val_castSucc]
      exact Even.neg_one_pow ⟨t.val,rfl⟩
    have e2 : (-1:ℚ)^(t.val+t.succ.val) = -1 := by
      rw [Fin.val_succ]
      exact Odd.neg_one_pow ⟨t.val,by ring⟩
    rw [faceTerm,faceTerm,e1,e2]
    exact (congrArg₂ (· + ·) (one_smul ℚ _) (neg_one_smul ℚ _)).trans (sub_eq_add_neg _ _).symm
  rw [Finset.sum_congr rfl (fun t _ => e t),Finset.sum_sub_distrib]
  have hmid : ∑ t : Fin n, A t.succ = ∑ t : Fin n, B t.castSucc := by
    refine Finset.sum_congr rfl (fun t _ => ?_)
    obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by have := t.isLt; omega⟩
    exact congrArg (fun z => Finsupp.single (α := CylCell E (k+1) ⊕ C(Simplex (k+1), X)) z (1:ℚ))
      (face_middle π y t)
  have h0 : A 0 = Finsupp.single (α := CylCell E n ⊕ C(Simplex n, X)) (.inr (π n y)) 1 :=
    congrArg (fun z => Finsupp.single (α := CylCell E n ⊕ C(Simplex n, X)) z (1:ℚ))
      (face_top π y)
  have h1 : B (Fin.last n) =
      Finsupp.single (α := CylCell E n ⊕ C(Simplex n, X)) (.inl (bottomCell n y)) 1 :=
    congrArg (fun z => Finsupp.single (α := CylCell E n ⊕ C(Simplex n, X)) z (1:ℚ))
      (face_bottom π y)
  rw [Fin.sum_univ_succ A,Fin.sum_univ_castSucc B,hmid,h0,h1]
  abel

def sideIndex (n : ℕ) :
    (Fin (n+1) × Fin (n+2)) ⊕ (Fin (n+2) ⊕ Fin (n+2)) → Fin (n+2) × Fin (n+3) :=
  Sum.elim
    (fun p => if p.2.val ≤ p.1.val then (p.1.succ,p.2.castSucc) else (p.1.castSucc,p.2.succ))
    (Sum.elim (fun t => (t,t.castSucc)) (fun t => (t,t.succ)))

theorem sideIndex_bijective (n : ℕ) : Bijective (sideIndex n) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
  swap
  · simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    ring
  have hv : ∀ x, ((sideIndex n x).1.val,(sideIndex n x).2.val) =
      Sum.elim (fun p => if p.2.val ≤ p.1.val then (p.1.val+1,p.2.val) else (p.1.val,p.2.val+1))
        (Sum.elim (fun t => (t.val,t.val)) (fun t => (t.val,t.val+1))) x := by
    rintro (p | t | t)
    · simp only [sideIndex,Sum.elim_inl]
      split_ifs <;> rfl
    · rfl
    · rfl
  intro x y h
  have h2 : ((sideIndex n x).1.val,(sideIndex n x).2.val) =
      ((sideIndex n y).1.val,(sideIndex n y).2.val) := by rw [h]
  rw [hv,hv] at h2
  rcases x with p | t | t <;> rcases y with q | u | u <;>
    simp only [Sum.elim_inl,Sum.elim_inr] at h2
  · have key : p.1.val = q.1.val ∧ p.2.val = q.2.val := by
      split_ifs at h2 <;> simp only [Prod.mk.injEq] at h2 <;> omega
    exact congrArg Sum.inl (Prod.ext (Fin.ext key.1) (Fin.ext key.2))
  · exfalso
    split_ifs at h2 <;> simp only [Prod.mk.injEq] at h2 <;> omega
  · exfalso
    split_ifs at h2 <;> simp only [Prod.mk.injEq] at h2 <;> omega
  · exfalso
    split_ifs at h2 <;> simp only [Prod.mk.injEq] at h2 <;> omega
  · simp only [Prod.mk.injEq] at h2
    rw [Fin.ext h2.1]
  · simp only [Prod.mk.injEq] at h2
    omega
  · exfalso
    split_ifs at h2 <;> simp only [Prod.mk.injEq] at h2 <;> omega
  · simp only [Prod.mk.injEq] at h2
    omega
  · simp only [Prod.mk.injEq] at h2
    rw [Fin.ext h2.1]

theorem faceTerm_side (n : ℕ) (y : E.obj (op ⦋n+1⦌ₛ)) (t : Fin (n+1)) (s : Fin (n+2)) :
    faceTerm π hπ y (sideIndex n (.inl (t,s))).1 (sideIndex n (.inl (t,s))).2 =
      -((-1:ℚ)^(t.val+s.val) • Finsupp.single (α := CylCell E (n+1) ⊕ C(Simplex (n+1), X))
        (.inl (prismCell (sface E (cofaceEmb s) y) t)) 1) := by
  by_cases h : s.val ≤ t.val
  · have e : sideIndex n (.inl (t,s)) = (t.succ,s.castSucc) := ite_eq_left h
    have es : (-1:ℚ)^(t.succ.val+s.castSucc.val) = -(-1:ℚ)^(t.val+s.val) := by
      rw [Fin.val_succ,Fin.val_castSucc,show t.val+1+s.val = (t.val+s.val)+1 by omega,pow_succ,
        mul_neg_one]
    rw [e,faceTerm,es,face_low π y t s h]
    exact neg_smul _ _
  · have e : sideIndex n (.inl (t,s)) = (t.castSucc,s.succ) := ite_eq_right h
    have es : (-1:ℚ)^(t.castSucc.val+s.succ.val) = -(-1:ℚ)^(t.val+s.val) := by
      rw [Fin.val_succ,Fin.val_castSucc,← add_assoc,pow_succ,mul_neg_one]
    rw [e,faceTerm,es,face_high π y t s (not_le.mp h)]
    exact neg_smul _ _

theorem cylOperator_zero (z : E.obj (op ⦋0⦌ₛ) →₀ ℚ) :
    chainBd (cylinder π hπ) 0 (cylOperator π hπ 0 z) =
      Finsupp.lmapDomain ℚ ℚ (fun y => (.inr (π 0 y) : CylCell E 0 ⊕ C(Simplex 0, X))) z -
        Finsupp.lmapDomain ℚ ℚ (fun y => (.inl (bottomCell 0 y) : CylCell E 0 ⊕ C(Simplex 0, X))) z := by
  have h : (chainBd (cylinder π hπ) 0).comp (cylOperator π hπ 0) =
      (Finsupp.lmapDomain ℚ ℚ (fun y => (.inr (π 0 y) : CylCell E 0 ⊕ C(Simplex 0, X))) -
        Finsupp.lmapDomain ℚ ℚ (fun y => (.inl (bottomCell 0 y) : CylCell E 0 ⊕ C(Simplex 0, X))) :
        (E.obj (op ⦋0⦌ₛ) →₀ ℚ) →ₗ[ℚ] (CylCell E 0 ⊕ C(Simplex 0, X) →₀ ℚ)) := by
    refine Finsupp.lhom_ext' (fun y => LinearMap.ext_ring ?_)
    refine (chainBd_cylOperator_single π hπ 0 y).trans (Eq.trans ?_
      ((sum_end_terms π hπ 0 y).trans ?_))
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      have ht : t = 0 := Subsingleton.elim (α := Fin 1) _ _
      subst ht
      exact Fin.sum_univ_two _
    · exact congrArg₂ (· - ·)
        (Finsupp.mapDomain_single (f := fun y : E.obj (op ⦋0⦌ₛ) =>
          (.inr (π 0 y) : CylCell E 0 ⊕ C(Simplex 0, X)))).symm
        (Finsupp.mapDomain_single (f := fun y : E.obj (op ⦋0⦌ₛ) =>
          (.inl (bottomCell 0 y) : CylCell E 0 ⊕ C(Simplex 0, X)))).symm
  exact LinearMap.congr_fun h z

theorem cylOperator_succ (n : ℕ) (z : E.obj (op ⦋n+1⦌ₛ) →₀ ℚ) :
    chainBd (cylinder π hπ) (n+1) (cylOperator π hπ (n+1) z) +
        cylOperator π hπ n (chainBd E n z) =
      Finsupp.lmapDomain ℚ ℚ
          (fun y => (.inr (π (n+1) y) : CylCell E (n+1) ⊕ C(Simplex (n+1), X))) z -
        Finsupp.lmapDomain ℚ ℚ
          (fun y => (.inl (bottomCell (n+1) y) : CylCell E (n+1) ⊕ C(Simplex (n+1), X))) z := by
  have h : (chainBd (cylinder π hπ) (n+1)).comp (cylOperator π hπ (n+1)) +
      (cylOperator π hπ n).comp (chainBd E n) =
      (Finsupp.lmapDomain ℚ ℚ
          (fun y => (.inr (π (n+1) y) : CylCell E (n+1) ⊕ C(Simplex (n+1), X))) -
        Finsupp.lmapDomain ℚ ℚ
          (fun y => (.inl (bottomCell (n+1) y) : CylCell E (n+1) ⊕ C(Simplex (n+1), X))) :
        (E.obj (op ⦋n+1⦌ₛ) →₀ ℚ) →ₗ[ℚ] (CylCell E (n+1) ⊕ C(Simplex (n+1), X) →₀ ℚ)) := by
    refine Finsupp.lhom_ext' (fun y => LinearMap.ext_ring ?_)
    have hQ : cylOperator π hπ n (chainBd E n (Finsupp.single y 1)) =
        -∑ p : Fin (n+1) × Fin (n+2), faceTerm π hπ y (sideIndex n (.inl p)).1
          (sideIndex n (.inl p)).2 := by
      rw [chainBd_single_rat,map_sum,Fintype.sum_prod_type_right,← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [map_smul,cylOperator,Finsupp.linearCombination_single,one_smul,Finset.smul_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [faceTerm_side,neg_neg]
      refine (smul_smul _ _ _).trans ?_
      rw [← pow_add,add_comm s.val]
      rfl
    have hsum : ∑ p : Fin (n+2) × Fin (n+3), faceTerm π hπ y p.1 p.2 =
        ∑ p : Fin (n+1) × Fin (n+2), faceTerm π hπ y (sideIndex n (.inl p)).1
          (sideIndex n (.inl p)).2 +
        ∑ t : Fin (n+2), (faceTerm π hπ y t t.castSucc + faceTerm π hπ y t t.succ) := by
      rw [← (Equiv.ofBijective _ (sideIndex_bijective n)).sum_comp
        (fun p => faceTerm π hπ y p.1 p.2),Fintype.sum_sum_type,Fintype.sum_sum_type,
        Finset.sum_add_distrib]
      rfl
    change chainBd (cylinder π hπ) (n+1) (cylOperator π hπ (n+1) (Finsupp.single y 1)) +
      cylOperator π hπ n (chainBd E n (Finsupp.single y 1)) = _
    rw [chainBd_cylOperator_single,hQ,hsum,sum_end_terms]
    refine Eq.trans (b := Finsupp.single (α := CylCell E (n+1) ⊕ C(Simplex (n+1), X))
        (.inr (π (n+1) y)) 1 - Finsupp.single (α := CylCell E (n+1) ⊕ C(Simplex (n+1), X))
        (.inl (bottomCell (n+1) y)) 1) (by abel)
      (congrArg₂ (· - ·)
        (Finsupp.mapDomain_single (f := fun y : E.obj (op ⦋n+1⦌ₛ) =>
          (.inr (π (n+1) y) : CylCell E (n+1) ⊕ C(Simplex (n+1), X)))).symm
        (Finsupp.mapDomain_single (f := fun y : E.obj (op ⦋n+1⦌ₛ) =>
          (.inl (bottomCell (n+1) y) : CylCell E (n+1) ⊕ C(Simplex (n+1), X)))).symm)
  exact LinearMap.congr_fun h z

end Cylinder

section Comparison

variable {E : SemiSimplexCategoryᵒᵖ ⥤ Type v} {π : ∀ n, E.obj (op ⦋n⦌ₛ) → C(Simplex n, X)}
  (hπ : ∀ (n m : ℕ) (e : Fin (m+1) ↪o Fin (n+1)) (y : E.obj (op ⦋n⦌ₛ)),
    π m (sface E e y) = (π n y).comp (orderSimplexMap e))

include hπ in
theorem boundary_lmapDomain (n : ℕ) (w : E.obj (op ⦋n+1⦌ₛ) →₀ ℚ) :
    Chains.boundary ℚ n (Finsupp.lmapDomain ℚ ℚ (π (n+1)) w) =
      Finsupp.lmapDomain ℚ ℚ (π n) (chainBd E n w) := by
  rw [← chainBd_singularDelta]
  exact mapDomain_chainBd (A := E) (B := singularDelta X) π
    (fun n m e y => (hπ n m e y).trans (sface_singularDelta e _).symm) n w

structure Retraction where
  g : ∀ n, C(Simplex n, X) → E.obj (op ⦋n⦌ₛ)
  natural : ∀ (n m : ℕ) (e : Fin (m+1) ↪o Fin (n+1)) (f : C(Simplex n, X)),
    g m (f.comp (orderSimplexMap e)) = sface E e (g n f)
  homotopy : ∀ n, C(Simplex n, X) → C(I × Simplex n, X)
  homotopy_natural : ∀ (n m : ℕ) (e : Fin (m+1) ↪o Fin (n+1)) (f : C(Simplex n, X)) (t : I)
    (s : Simplex m), homotopy m (f.comp (orderSimplexMap e)) (t,s) = homotopy n f (t,orderSimplexMap e s)
  homotopy_zero : ∀ n f s, homotopy n f (0,s) = f s
  homotopy_one : ∀ n f s, homotopy n f (1,s) = π n (g n f) s
  inverse : ∀ (n : ℕ) (w : E.obj (op ⦋n⦌ₛ) →₀ ℚ) (c : Chains ℚ X (n+1)),
    (∀ m (h : n = m+1), chainBd E m (h ▸ w) = 0) →
    Finsupp.lmapDomain ℚ ℚ (π n) w = Chains.boundary ℚ n c →
    ∃ c' : E.obj (op ⦋n+1⦌ₛ) →₀ ℚ, w = chainBd E n c'

include hπ in
theorem exists_retraction (hE : BoundaryExtensions E π) : Nonempty (Retraction (π := π)) := by
  obtain ⟨r,H,hr,hH,h0,h1,hb⟩ := exists_lift E π (cylinder π hπ) (cylProjection π) E
    (fun n y => .inl (bottomCell n y)) (fun _ y => y) hE
    (fun n m e k => (congrArg (cylProjection π m) (sface_cylinder π hπ e k)).trans
      (cylProjection_cylMap π hπ e k))
    (fun n m e y => (cylMap_bottom π e y).symm.trans (sface_cylinder π hπ e _).symm)
    (fun n y y' h => bottomCell_injective n (Sum.inl.inj h))
    (fun _ _ _ _ => rfl)
    (fun n y => by
      change (π n y).comp (monoMap fun i => ((bottomCell n y).c i).1) = π n y
      have e : (fun i => ((bottomCell n y).c i).1) = id :=
        funext fun i => by rw [bottomCell_c]; rfl
      rw [e]
      exact ContinuousMap.ext fun s => congrArg (π n y)
        (OAI.Analysis.FunctionSimplex.stdSimplex.map_id_apply s))
  let g (n : ℕ) (f : C(Simplex n, X)) : E.obj (op ⦋n⦌ₛ) := r n (.inr f)
  have hg : ∀ (n m : ℕ) (e : Fin (m+1) ↪o Fin (n+1)) (f : C(Simplex n, X)),
      g m (f.comp (orderSimplexMap e)) = sface E e (g n f) := by
    intro n m e f
    exact (congrArg (r m) (sface_cylinder π hπ e (.inr f))).symm.trans (hr n m e (.inr f))
  refine ⟨⟨g,hg,fun n f => H n (.inr f),fun n m e f t s => ?_,fun n f s => h0 n (.inr f) s,
    fun n f s => h1 n (.inr f) s,fun n w c hw hc => ?_⟩⟩
  · exact (congrArg (fun k => H m k (t,s)) (sface_cylinder π hπ e (.inr f))).symm.trans
      (hH n m e (.inr f) t s)
  have rB : ∀ (m : ℕ) (z : (cylinder π hπ).obj (op ⦋m+1⦌ₛ) →₀ ℚ),
      Finsupp.lmapDomain ℚ ℚ (r m) (chainBd (cylinder π hπ) m z) =
        chainBd E m (Finsupp.lmapDomain ℚ ℚ (r (m+1)) z) :=
    fun m z => (mapDomain_chainBd (A := cylinder π hπ) (B := E) r hr m z).symm
  have gB : ∀ (m : ℕ) (z : Chains ℚ X (m+1)),
      Finsupp.lmapDomain ℚ ℚ (g m) (Chains.boundary ℚ m z) =
        chainBd E m (Finsupp.lmapDomain ℚ ℚ (g (m+1)) z) := by
    intro m z
    rw [← chainBd_singularDelta]
    exact (mapDomain_chainBd (A := singularDelta X) (B := E) g
      (fun n m e f => (congrArg (g m) (sface_singularDelta e f)).trans (hg n m e f)) m z).symm
  have rtop : ∀ (m : ℕ) (z : E.obj (op ⦋m⦌ₛ) →₀ ℚ),
      Finsupp.lmapDomain ℚ ℚ (r m)
          (Finsupp.lmapDomain ℚ ℚ (fun y => (.inr (π m y) : CylCell E m ⊕ C(Simplex m, X))) z) =
        Finsupp.lmapDomain ℚ ℚ (g m) (Finsupp.lmapDomain ℚ ℚ (π m) z) := by
    intro m z
    simp only [Finsupp.lmapDomain_apply]
    exact (Finsupp.mapDomain_comp).symm.trans (Finsupp.mapDomain_comp (f := π m) (g := g m))
  have rbot : ∀ (m : ℕ) (z : E.obj (op ⦋m⦌ₛ) →₀ ℚ),
      Finsupp.lmapDomain ℚ ℚ (r m)
          (Finsupp.lmapDomain ℚ ℚ
            (fun y => (.inl (bottomCell m y) : CylCell E m ⊕ C(Simplex m, X))) z) = z := by
    intro m z
    simp only [Finsupp.lmapDomain_apply]
    refine (Finsupp.mapDomain_comp).symm.trans ?_
    have e : (r m ∘ fun y => (.inl (bottomCell m y) : CylCell E m ⊕ C(Simplex m, X))) = id :=
      funext fun y => hb m y
    rw [e]
    exact Finsupp.mapDomain_id
  have key : ∀ (m : ℕ) (z : E.obj (op ⦋m⦌ₛ) →₀ ℚ),
      Finsupp.lmapDomain ℚ ℚ (r m)
          (Finsupp.lmapDomain ℚ ℚ (fun y => (.inr (π m y) : CylCell E m ⊕ C(Simplex m, X))) z -
            Finsupp.lmapDomain ℚ ℚ
              (fun y => (.inl (bottomCell m y) : CylCell E m ⊕ C(Simplex m, X))) z) =
        Finsupp.lmapDomain ℚ ℚ (g m) (Finsupp.lmapDomain ℚ ℚ (π m) z) - z :=
    fun m z => (map_sub _ _ _).trans (congrArg₂ (· - ·) (rtop m z) (rbot m z))
  refine ⟨Finsupp.lmapDomain ℚ ℚ (g (n+1)) c -
    Finsupp.lmapDomain ℚ ℚ (r (n+1)) (cylOperator π hπ n w),?_⟩
  refine Eq.trans ?_ (map_sub (chainBd E n) _ _).symm
  rw [← gB,← hc,← rB]
  rcases n with _ | n
  · rw [cylOperator_zero]
    exact (sub_sub_cancel _ _).symm.trans (congrArg _ (key 0 w).symm)
  · have e := cylOperator_succ π hπ n w
    rw [hw n rfl,map_zero,add_zero] at e
    rw [e]
    exact (sub_sub_cancel _ _).symm.trans (congrArg _ (key (n+1) w).symm)

include hπ in
theorem injective_zero (hE : BoundaryExtensions E π) (w : E.obj (op ⦋0⦌ₛ) →₀ ℚ)
    (c : Chains ℚ X 1) (h : Finsupp.lmapDomain ℚ ℚ (π 0) w = Chains.boundary ℚ 0 c) :
    ∃ c' : E.obj (op ⦋1⦌ₛ) →₀ ℚ, w = chainBd E 0 c' := by
  obtain ⟨R⟩ := exists_retraction hπ hE
  exact R.inverse 0 w c (fun m hm => absurd hm (by omega)) h

include hπ in
theorem injective_succ (hE : BoundaryExtensions E π) (n : ℕ) (w : E.obj (op ⦋n+1⦌ₛ) →₀ ℚ)
    (hw : chainBd E n w = 0) (c : Chains ℚ X (n+2))
    (h : Finsupp.lmapDomain ℚ ℚ (π (n+1)) w = Chains.boundary ℚ (n+1) c) :
    ∃ c' : E.obj (op ⦋n+2⦌ₛ) →₀ ℚ, w = chainBd E (n+1) c' := by
  obtain ⟨R⟩ := exists_retraction hπ hE
  refine R.inverse (n+1) w c (fun m hm => ?_) h
  obtain rfl : n = m := by omega
  exact hw

include hπ in
theorem surjective_zero (hE : BoundaryExtensions E π) (z : Chains ℚ X 0) :
    ∃ (w : E.obj (op ⦋0⦌ₛ) →₀ ℚ) (c : Chains ℚ X 1),
      Finsupp.lmapDomain ℚ ℚ (π 0) w - z = Chains.boundary ℚ 0 c := by
  obtain ⟨R⟩ := exists_retraction hπ hE
  refine ⟨Finsupp.lmapDomain ℚ ℚ (R.g 0) z,prismOperator (K := singularDelta X) R.homotopy 0
    (show (singularDelta X).obj (op ⦋0⦌ₛ) →₀ ℚ from z),?_⟩
  refine Eq.trans ?_ (prismOperator_zero (K := singularDelta X) R.homotopy (fun _ f => f)
    (fun n f => π n (R.g n f)) R.homotopy_zero R.homotopy_one z).symm
  simp only [Finsupp.lmapDomain_apply]
  exact congrArg₂ (· - ·) (Finsupp.mapDomain_comp (f := R.g 0) (g := π 0)).symm
    Finsupp.mapDomain_id.symm

include hπ in
theorem surjective_succ (hE : BoundaryExtensions E π) (n : ℕ) (z : Chains ℚ X (n+1))
    (hz : Chains.boundary ℚ n z = 0) :
    ∃ w : E.obj (op ⦋n+1⦌ₛ) →₀ ℚ, chainBd E n w = 0 ∧ ∃ c : Chains ℚ X (n+2),
      Finsupp.lmapDomain ℚ ℚ (π (n+1)) w - z = Chains.boundary ℚ (n+1) c := by
  obtain ⟨R⟩ := exists_retraction hπ hE
  have hg : ∀ (n m : ℕ) (e : Fin (m+1) ↪o Fin (n+1)) (f : (singularDelta X).obj (op ⦋n⦌ₛ)),
      R.g m (sface (singularDelta X) e f) = sface E e (R.g n f) :=
    fun n m e f => (congrArg (R.g m) (sface_singularDelta e f)).trans (R.natural n m e f)
  have hbd : chainBd (singularDelta X) n z = 0 := (chainBd_singularDelta n z).trans hz
  refine ⟨Finsupp.lmapDomain ℚ ℚ (R.g (n+1)) z,?_,prismOperator (K := singularDelta X) R.homotopy (n+1)
    (show (singularDelta X).obj (op ⦋n+1⦌ₛ) →₀ ℚ from z),?_⟩
  · refine (mapDomain_chainBd (A := singularDelta X) (B := E) R.g hg n z).trans ?_
    rw [hbd,map_zero]
  have h := prismOperator_succ (K := singularDelta X) R.homotopy (fun _ f => f)
    (fun n f => π n (R.g n f)) R.homotopy_zero R.homotopy_one
    (fun n m e f t s => (congrArg (fun k => R.homotopy m k (t,s)) (sface_singularDelta e f)).trans
      (R.homotopy_natural n m e f t s)) n z
  rw [hbd,map_zero,add_zero] at h
  refine Eq.trans ?_ h.symm
  simp only [Finsupp.lmapDomain_apply]
  exact congrArg₂ (· - ·) (Finsupp.mapDomain_comp (f := R.g (n+1)) (g := π (n+1))).symm
    Finsupp.mapDomain_id.symm

end Comparison

end Novikov.DeltaComparison
