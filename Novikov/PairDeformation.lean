module

public import OAI.Topology.HomotopyGroup.Hurewicz

@[expose] public section

noncomputable section

open Set Function
open OAI.Topology.SingularHomology OAI.Topology.HomotopyGroup
open scoped unitInterval

namespace Novikov

variable {X : Type} [TopologicalSpace X] (A : Set X)

def Compressible (n : ℕ) : Prop :=
  ∀ f : SingularSimplex X n, (∀ s ∈ SimplexBoundary.boundary n, f s ∈ A) →
    ∃ g : SingularSimplex X n, (∀ s, g s ∈ A) ∧ f.HomotopicRel g (SimplexBoundary.boundary n)

structure PairHomotopies (m : ℕ) where
  homotopy : ∀ n : ℕ, SingularSimplex X n → C(I × Simplex n, X)
  at_zero (n : ℕ) (v : n ≤ m) (f : SingularSimplex X n) (s) : homotopy n f (0,s) = f s
  at_one (n : ℕ) (v : n ≤ m) (f : SingularSimplex X n) (s) : homotopy n f (1,s) ∈ A
  fixes (n : ℕ) (v : n ≤ m) (f : SingularSimplex X n) (h : ∀ s, f s ∈ A) (τ s) :
    homotopy n f (τ,s) = f s
  on_facet (n : ℕ) (v : n+1 ≤ m) (f : SingularSimplex X (n+1)) (τ : I) (s : Simplex n) (i) :
    homotopy (n+1) f (τ,facet i s) = homotopy n (f.comp (facet i)) (τ,s)

variable {A}

theorem exists_pairExtension {n : ℕ} (f : SingularSimplex X n) (hc : Compressible A n)
    (L : C(I × SimplexBoundary.boundary n, X))
    (h₀ : ∀ s : SimplexBoundary.boundary n, f s.val = L (0,s))
    (h₁ : ∀ s : SimplexBoundary.boundary n, L (1,s) ∈ A) :
    ∃ H : C(I × Simplex n, X), (∀ s, H (0,s) = f s) ∧
      (∀ (τ : I) (s : SimplexBoundary.boundary n), H (τ,s.val) = L (τ,s)) ∧ ∀ s, H (1,s) ∈ A := by
  let z := RadialPair.Simplex.boundaryPair n
  obtain ⟨g,hg₀,hg⟩ := z.extend_homotopy f L h₀
  let e : SingularSimplex X n := Hurewicz.endpoint g
  obtain ⟨e',he',⟨H⟩⟩ := hc e fun s hs => by
    change g (1,s) ∈ A
    rw [hg (1,⟨s,hs⟩)]
    exact h₁ _
  obtain ⟨G,l,q,a⟩ := z.extend_endpoint_homotopy g e' H.toHomotopy.toContinuousMap
    (fun s => H.map_zero_left s) (fun s => H.map_one_left s) (fun t s hs => H.eq_fst t hs)
  refine ⟨G,fun s => (l 0 rfl s).trans (hg₀ s),fun τ s => (q τ s s.2).trans (hg (τ,s)),fun s => ?_⟩
  rw [a s]
  exact he' s

namespace PairHomotopies

theorem exists_zero (hc : Compressible A 0) : Nonempty (PairHomotopies A 0) := by
  classical
  have v (f : SingularSimplex X 0) : ∃ H : C(I × Simplex 0, X), (∀ s, H (0,s) = f s) ∧
      (∀ s, H (1,s) ∈ A) ∧ ((∀ s, f s ∈ A) → ∀ τ s, H (τ,s) = f s) := by
    by_cases h : ∀ s, f s ∈ A
    · exact ⟨f.comp .snd,fun _ => rfl,h,fun _ _ _ => rfl⟩
    have he : IsEmpty (SimplexBoundary.boundary 0) := by
      rw [Hurewicz.boundary_zero]
      infer_instance
    obtain ⟨H,h0,-,h1⟩ := exists_pairExtension f hc
      ⟨fun p => isEmptyElim p.2,continuous_iff_continuousAt.mpr fun p => isEmptyElim p.2⟩ (fun s => isEmptyElim s)
      (fun s => isEmptyElim s)
    exact ⟨H,h0,h1,fun h' => (h h').elim⟩
  choose G a b c using v
  let F : ∀ n, SingularSimplex X n → C(I × Simplex n, X) :=
    Function.update (fun n (f : SingularSimplex X n) => f.comp .snd) 0 G
  have e : F 0 = G := update_self ..
  refine ⟨⟨F,?_,?_,?_,fun n h => by omega⟩⟩
  · intro n h f s
    obtain rfl := Nat.eq_zero_of_le_zero h
    rw [e]
    exact a f s
  · intro n h f s
    obtain rfl := Nat.eq_zero_of_le_zero h
    rw [e]
    exact b f s
  · intro n h f hf τ s
    obtain rfl := Nat.eq_zero_of_le_zero h
    rw [e]
    exact c f hf τ s

variable {m : ℕ} (t : PairHomotopies A m)

theorem faces_agree {n : ℕ} (hn : n ≤ m) (f : SingularSimplex X (n+1)) {i j : Fin (n+2)}
    {a b : Simplex n} (h : facet i a = facet j b) (τ : I) :
    t.homotopy n (f.comp (facet i)) (τ,a) = t.homotopy n (f.comp (facet j)) (τ,b) := by
  cases n with
  | zero =>
    by_cases hij : i = j
    · subst hij
      rw [(SimplexBoundary.isClosedEmbedding_facet i).injective h]
    · exact (Hurewicz.boundary_zero ▸ (SimplexBoundary.mem_boundary_of_overlap hij h)).elim
  | succ n =>
    let H (i : Fin (n+3)) : C(Simplex (n+1), X) :=
      (t.homotopy (n+1) (f.comp (facet i))).comp (ContinuousMap.prodMk (.const _ τ) (.id _))
    refine SimplexBoundary.agree_of_face_identities (f := H) (V := univ) ?_ i j _ (mem_univ _)
      (mem_univ _) _ h
    intro i j l _ _
    refine ContinuousMap.ext fun z => ?_
    change t.homotopy (n+1) (f.comp (facet i.castSucc)) (τ,facet j z) =
      t.homotopy (n+1) (f.comp (facet j.succ)) (τ,facet i z)
    rw [t.on_facet n hn,t.on_facet n hn,ContinuousMap.comp_assoc,ContinuousMap.comp_assoc,
      facet_facet l]

include t in
theorem exists_succ (hc : Compressible A (m+1)) : Nonempty (PairHomotopies A (m+1)) := by
  classical
  have v (f : SingularSimplex X (m+1)) : ∃ H : C(I × Simplex (m+1), X), (∀ s, H (0,s) = f s) ∧
      (∀ i τ s, H (τ,facet i s) = t.homotopy m (f.comp (facet i)) (τ,s)) ∧ (∀ s, H (1,s) ∈ A) ∧
      ((∀ s, f s ∈ A) → ∀ τ s, H (τ,s) = f s) := by
    by_cases h : ∀ s, f s ∈ A
    · refine ⟨f.comp .snd,fun _ => rfl,fun i τ s => ?_,h,fun _ _ _ => rfl⟩
      exact (t.fixes m le_rfl (f.comp (facet i)) (fun s => h _) τ s).symm
    obtain ⟨L,hL⟩ := FaceGluing.glue_family (Y := I) univ
      (fun i => t.homotopy m (f.comp (facet i)))
      (fun i _ j _ τ a b hab => t.faces_agree le_rfl f hab τ)
    let L' : C(I × SimplexBoundary.boundary (m+1), X) := L.comp (ContinuousMap.prodMk .fst
      ⟨fun p => ⟨p.2.val,(Set.ext_iff.mp (SimplexBoundary.faceUnion_univ (n := m+1)) _).2 p.2.prop⟩,
        by fun_prop⟩)
    have hL' (i : Fin (m+2)) (τ : I) (s : Simplex m) :
        L' (τ,⟨facet i s,SimplexBoundary.facet_mem_boundary i s⟩) =
          t.homotopy m (f.comp (facet i)) (τ,s) := hL τ i (mem_univ i) s
    obtain ⟨H,h0,hb,h1⟩ := exists_pairExtension f hc L' (by
      rintro ⟨y,i,hi⟩
      obtain ⟨y,rfl⟩ := (SimplexBoundary.mem_range_facet y i).2 hi
      exact ((hL' i 0 y).trans (t.at_zero m le_rfl _ _)).symm) (by
      rintro ⟨y,i,hi⟩
      obtain ⟨y,rfl⟩ := (SimplexBoundary.mem_range_facet y i).2 hi
      rw [hL']
      exact t.at_one m le_rfl _ _)
    exact ⟨H,h0,fun i τ s => (hb τ ⟨_,SimplexBoundary.facet_mem_boundary i s⟩).trans (hL' i τ s),
      h1,fun h' => (h h').elim⟩
  choose G a b c d using v
  let F : ∀ n, SingularSimplex X n → C(I × Simplex n, X) := Function.update t.homotopy (m+1) G
  have e : F (m+1) = G := update_self ..
  have r (i : ℕ) (h : i ≤ m) : F i = t.homotopy i := update_of_ne (by omega : i ≠ m+1) ..
  refine ⟨⟨F,?_,?_,?_,?_⟩⟩
  · intro i h f s
    by_cases l : i = m+1
    · subst l
      rw [e]
      exact a f s
    · rw [r i (by omega),t.at_zero i (by omega)]
  · intro i h f s
    by_cases l : i = m+1
    · subst l
      rw [e]
      exact c f s
    · rw [r i (by omega)]
      exact t.at_one i (by omega) f s
  · intro i h f hf τ s
    by_cases l : i = m+1
    · subst l
      rw [e]
      exact d f hf τ s
    · rw [r i (by omega),t.fixes i (by omega) f hf]
  · intro i h f τ s j
    by_cases l : i = m
    · subst l
      rw [e,b f j τ s,r i le_rfl]
    · rw [r (i+1) (by omega),r i (by omega)]
      exact t.on_facet i (by omega) f τ s j

theorem exists_of_compressible (m : ℕ) (hc : ∀ n ≤ m, Compressible A n) :
    Nonempty (PairHomotopies A m) := by
  induction m with
  | zero => exact exists_zero (hc 0 le_rfl)
  | succ m ih => exact (ih fun n hn => hc n (by omega)).some.exists_succ (hc _ le_rfl)

def action (n : ℕ) (f : SingularSimplex X n) : C(Prism.prism.X n, X) := t.homotopy n f

def evaluate (n k : ℕ) (c : Prism.prism.chains ℤ n k) : Chains ℤ X n →ₗ[ℤ] Chains ℤ X k :=
  Chains.linearExtend fun f => Chains.push ℤ (t.action n f) k c

theorem evaluate_generator (n k : ℕ) (c : Prism.prism.chains ℤ n k) (f : SingularSimplex X n) :
    t.evaluate n k c (Chains.generator f) = Chains.push ℤ (t.action n f) k c :=
  Chains.linearExtend_generator _ _

theorem evaluate_coboundary {n k : ℕ} (hn : n+1 ≤ m) (f : SingularSimplex X (n+1))
    (c : Prism.prism.chains ℤ n k) :
    Chains.push ℤ (t.action (n+1) f) k (Prism.prism.coboundary ℤ n k c) =
      t.evaluate n k c (Chains.boundary ℤ n (Chains.generator f)) := by
  have h (i : Fin (n+2)) :
      (t.action (n+1) f).comp (Prism.prism.coface i) = t.action n (f.comp (facet i)) :=
    ContinuousMap.ext fun w => t.on_facet n hn f w.1 w.2 i
  rw [Chains.boundary_generator,CosemisimplicialSpace.coboundary_apply,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul,evaluate_generator,OAI.Topology.SingularHomology.push_comp,h]

theorem evaluate_supported {n k : ℕ} (hn : n ≤ m) (c : Prism.prism.chains ℤ n k)
    {w : Chains ℤ X n} (hw : w ∈ Chains.supportedIn ℤ A n) :
    t.evaluate n k c w ∈ Chains.supportedIn ℤ A k := by
  refine (Chains.supported_le (R := ℤ) (S := Chains.simplicesIn A n)
    (M := (Chains.supportedIn ℤ A k).comap (t.evaluate n k c)) fun f hf => ?_) hw
  change t.evaluate n k c (Chains.generator f) ∈ Chains.supportedIn ℤ A k
  rw [evaluate_generator]
  have h : Chains.push ℤ (t.action n f) k c ∈ Chains.supportedIn ℤ A k := by
    refine Chains.push_supportedIn ℤ (A := univ) (t.action n f) (fun p _ => ?_) k
      (Chains.mem_supportedIn_univ c)
    change t.homotopy n f (p.1,p.2) ∈ A
    rw [t.fixes n hn f hf]
    exact hf _
  exact h

include t in
theorem exists_deform {n : ℕ} (hn : n+1 ≤ m) (z : Chains ℤ X (n+1))
    (hz : Chains.boundary ℤ n z ∈ Chains.supportedIn ℤ A n) :
    ∃ (u : Chains ℤ X (n+2)) (b : Chains ℤ X (n+1)), b ∈ Chains.supportedIn ℤ A (n+1) ∧
      z = Chains.boundary ℤ (n+1) u + b := by
  have e : Chains.augment ℤ ((Prism.sliceChains ℤ 1).x 0) =
      Chains.augment ℤ ((Prism.sliceChains ℤ 0).x 0) := by
    rw [Prism.augment_slice,Prism.augment_slice]
  let h (j : ℕ) := Prism.contractions.homotopyChains (Prism.sliceChains ℤ 1) (Prism.sliceChains ℤ 0) j
  have key : t.evaluate (n+1) (n+1) ((Prism.sliceChains ℤ 1).x (n+1)) -
      t.evaluate (n+1) (n+1) ((Prism.sliceChains ℤ 0).x (n+1)) =
      (Chains.boundary ℤ (n+1)).comp (t.evaluate (n+1) (n+2) (h (n+1))) +
      (t.evaluate n (n+1) (h n)).comp (Chains.boundary ℤ n) := by
    refine Chains.hom_ext fun f => ?_
    rw [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,
      ← t.evaluate_coboundary hn,evaluate_generator,evaluate_generator,evaluate_generator,
      ← Chains.push_boundary,Prism.contractions.boundary_homotopyChains_succ _ _ e n,map_sub,
      map_sub,sub_add_cancel]
  have slice (τ : I) (f : SingularSimplex X (n+1)) :
      t.evaluate (n+1) (n+1) ((Prism.sliceChains ℤ τ).x (n+1)) (Chains.generator f) =
        Chains.generator ((t.homotopy (n+1) f).comp (Prism.slice τ (n+1))) := by
    rw [evaluate_generator]
    exact Chains.push_generator ℤ _ _
  have h0 : t.evaluate (n+1) (n+1) ((Prism.sliceChains ℤ 0).x (n+1)) z = z := by
    have h : t.evaluate (n+1) (n+1) ((Prism.sliceChains ℤ 0).x (n+1)) = LinearMap.id := by
      refine Chains.hom_ext fun f => ?_
      rw [slice,LinearMap.id_apply]
      exact congrArg Chains.generator (ContinuousMap.ext fun s => t.at_zero (n+1) hn f s)
    exact DFunLike.congr_fun h z
  have h1 : t.evaluate (n+1) (n+1) ((Prism.sliceChains ℤ 1).x (n+1)) z ∈
      Chains.supportedIn ℤ A (n+1) := by
    have hall (w : Chains ℤ X (n+1)) :
        t.evaluate (n+1) (n+1) ((Prism.sliceChains ℤ 1).x (n+1)) w ∈
          Chains.supportedIn ℤ A (n+1) := by
      induction w using Chains.induction with
      | z =>
        rw [map_zero]
        exact zero_mem _
      | add a b ha hb =>
        rw [map_add]
        exact add_mem ha hb
      | unit f r =>
        rw [map_smul,slice]
        exact Submodule.smul_mem _ r
          (Chains.generator_mem_supported fun s => t.at_one (n+1) hn f s)
    exact hall z
  have h2 := DFunLike.congr_fun key z
  rw [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,h0] at h2
  refine ⟨-t.evaluate (n+1) (n+2) (h (n+1)) z,
    t.evaluate (n+1) (n+1) ((Prism.sliceChains ℤ 1).x (n+1)) z -
      t.evaluate n (n+1) (h n) (Chains.boundary ℤ n z),
    Submodule.sub_mem _ h1 (t.evaluate_supported (by omega) _ hz),?_⟩
  rw [map_neg,sub_eq_iff_eq_add.mp h2]
  abel

end PairHomotopies

end Novikov
