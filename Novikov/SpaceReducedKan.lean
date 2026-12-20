module

public import Novikov.KanStableHurewicz
public import Novikov.SphereSum

@[expose] public section

noncomputable section

open CategoryTheory Opposite Function Set
open OAI.Topology.SingularHomology OAI.Topology.HomotopyGroup
open scoped Classical Simplicial unitInterval TensorProduct

namespace Novikov

def orderSimplexMap {m n : ℕ} (f : Fin (m+1) ↪o Fin (n+1)) : C(Simplex m, Simplex n) :=
  ⟨_, OAI.Analysis.FunctionSimplex.stdSimplex.continuous_map f⟩

theorem orderSimplexMap_refl (n : ℕ) :
    orderSimplexMap (RelEmbedding.refl _ : Fin (n+1) ↪o Fin (n+1)) = ContinuousMap.id _ :=
  ContinuousMap.ext fun s => OAI.Analysis.FunctionSimplex.stdSimplex.map_id_apply s

theorem orderSimplexMap_trans {l m n : ℕ} (f : Fin (l+1) ↪o Fin (m+1)) (g : Fin (m+1) ↪o Fin (n+1)) :
    orderSimplexMap (f.trans g) = (orderSimplexMap g).comp (orderSimplexMap f) :=
  ContinuousMap.ext fun s => (OAI.Analysis.FunctionSimplex.stdSimplex.map_comp_apply f g s).symm

theorem orderSimplexMap_coface {n : ℕ} (i : Fin (n+2)) : orderSimplexMap (cofaceEmb i) = facet i := rfl

variable {X : Type} [TopologicalSpace X] (x : X) (r : ℕ)

def LowConst {n : ℕ} (f : SingularSimplex X n) : Prop :=
  ∀ m < r, ∀ e : Fin (m+1) ↪o Fin (n+1), f.comp (orderSimplexMap e) = ContinuousMap.const _ x

theorem LowConst.comp {m n : ℕ} {f : SingularSimplex X n} (h : LowConst x r f)
    (e : Fin (m+1) ↪o Fin (n+1)) : LowConst x r (f.comp (orderSimplexMap e)) := fun k hk e' => by
  rw [ContinuousMap.comp_assoc,← orderSimplexMap_trans]
  exact h k hk _

def reducedSet : SemiSimplexCategoryᵒᵖ ⥤ Type where
  obj n := {f : SingularSimplex X n.unop.len // LowConst x r f}
  map g := TypeCat.ofHom fun f =>
    ⟨f.1.comp (orderSimplexMap (SemiSimplexCategory.homEquiv g.unop)),f.2.comp x r _⟩
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ (fun f => Subtype.ext ?_)
    change f.1.comp (orderSimplexMap (RelEmbedding.refl _)) = f.1
    rw [orderSimplexMap_refl,ContinuousMap.comp_id]
  map_comp g h := by
    refine ConcreteCategory.hom_ext _ _ (fun f => Subtype.ext ?_)
    change f.1.comp (orderSimplexMap ((SemiSimplexCategory.homEquiv h.unop).trans
      (SemiSimplexCategory.homEquiv g.unop))) =
      (f.1.comp (orderSimplexMap (SemiSimplexCategory.homEquiv g.unop))).comp
        (orderSimplexMap (SemiSimplexCategory.homEquiv h.unop))
    rw [orderSimplexMap_trans,ContinuousMap.comp_assoc]

theorem sface_reducedSet {m n : ℕ} (e : Fin (m+1) ↪o Fin (n+1))
    (f : (reducedSet x r).obj (op ⦋n⦌ₛ)) :
    (sface (reducedSet x r) e f).1 = f.1.comp (orderSimplexMap e) := by
  change f.1.comp (orderSimplexMap (SemiSimplexCategory.homEquiv (SemiSimplexCategory.homEquiv.symm e))) = _
  rw [Equiv.apply_symm_apply]

def reducedBasepoint (n : ℕ) : (reducedSet x r).obj (op ⦋n⦌ₛ) :=
  ⟨ContinuousMap.const _ x,fun _ _ _ => rfl⟩

theorem reducedBasepoint_sface {m n : ℕ} (e : Fin (m+1) ↪o Fin (n+1)) :
    sface (reducedSet x r) e (reducedBasepoint x r n) = reducedBasepoint x r m := by
  refine Subtype.ext ?_
  rw [sface_reducedSet]
  rfl

theorem reducedSet_eq_point {n : ℕ} (h : n < r) (f : (reducedSet x r).obj (op ⦋n⦌ₛ)) :
    f = reducedBasepoint x r n := by
  refine Subtype.ext ?_
  have h' := f.2 n h (RelEmbedding.refl _)
  rwa [orderSimplexMap_refl,ContinuousMap.comp_id] at h'

theorem horn_compatible (n : ℕ) (i : Fin (n+2)) (y : Fin (n+2) → (reducedSet x r).obj (op ⦋n⦌ₛ))
    (h : ∀ j l, j ≠ i → l ≠ i → ∀ (m : ℕ) (f g : Fin (m+1) ↪o Fin (n+1)),
      f.trans (cofaceEmb j) = g.trans (cofaceEmb l) →
        sface (reducedSet x r) f (y j) = sface (reducedSet x r) g (y l))
    (j l : Fin (n+2)) (hj : j ≠ i) (hl : l ≠ i) (p q : Simplex n) (hpq : facet j p = facet l q) :
    (y j).1 p = (y l).1 q := by
  rcases eq_or_ne j l with rfl | hjl
  · rw [(SimplexBoundary.isClosedEmbedding_facet j).injective hpq]
  rcases n with _|m
  · obtain ⟨a,ha⟩ := SimplexBoundary.mem_boundary_of_overlap hjl hpq
    exact absurd (show p ∈ SimplexBoundary.boundary 0 from ⟨a,ha⟩)
      (Hurewicz.boundary_zero ▸ Set.notMem_empty p)
  have key : ∀ j l : Fin (m+3), j ≠ i → l ≠ i → j < l → ∀ p q : Simplex (m+1),
      facet j p = facet l q → (y j).1 p = (y l).1 q := by
    intro j l hj hl hjl p q hpq
    obtain ⟨a,rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hjl)
    obtain ⟨b,rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hjl)
    have hab : a ≤ b := Fin.castSucc_lt_succ_iff.mp hjl
    obtain ⟨z,hz,hz'⟩ := SimplexBoundary.exists_common_face hab hpq
    have e := congrArg (fun s => s.1 z)
      (h _ _ hj hl m (cofaceEmb b) (cofaceEmb a) (coface_comm a b hab).symm)
    simp only [sface_reducedSet,ContinuousMap.comp_apply,orderSimplexMap_coface] at e
    rwa [hz,hz'] at e
  rcases lt_or_gt_of_ne hjl with hlt | hlt
  · exact key j l hj hl hlt p q hpq
  · exact (key l j hl hj hlt q p hpq.symm).symm

def reducedKan : PointedKan (reducedSet x r) where
  pt := reducedBasepoint x r
  sface_pt _ _ f := reducedBasepoint_sface x r f
  kan n i y h := by
    by_cases hn : n < r
    · refine ⟨reducedBasepoint x r (n+1),fun j _ => ?_⟩
      rw [reducedBasepoint_sface,reducedSet_eq_point x r hn (y j)]
    obtain ⟨g,hg⟩ := SimplexBoundary.exists_horn_filler i (fun j => (y j).1)
      (horn_compatible x r n i y h)
    have low : LowConst x r g := fun m hm e => by
      obtain ⟨j,hj,he⟩ := exists_missed_ne e (by omega) i
      obtain ⟨e',rfl⟩ := exists_coface_factor e j he
      rw [orderSimplexMap_trans,← ContinuousMap.comp_assoc,orderSimplexMap_coface,hg j hj]
      exact (y j).2 m hm e'
    let W : (reducedSet x r).obj (op ⦋n+1⦌ₛ) := ⟨g,low⟩
    exact ⟨W,fun j hj => Subtype.ext ((sface_reducedSet x r (cofaceEmb j) W).trans (hg j hj))⟩

section Retraction

variable {x} {r} {N : ℕ} (t : Hurewicz.SimplexHomotopies x (fun i => i < r) N)

theorem homotopy_face {m n : ℕ} (e : Fin (m+1) ↪o Fin (n+1)) (hn : n ≤ N) (f : SingularSimplex X n)
    (τ : I) (s : Simplex m) :
    t.homotopy n f (τ,orderSimplexMap e s) = t.homotopy m (f.comp (orderSimplexMap e)) (τ,s) := by
  induction n generalizing m with
  | zero =>
    have hm : m = 0 := by
      have := Fintype.card_le_of_injective e e.injective
      simp only [Fintype.card_fin] at this
      omega
    subst hm
    rw [emb_self e,orderSimplexMap_refl]
    rfl
  | succ n ih =>
    by_cases hm : m = n+1
    · subst hm
      rw [emb_self e,orderSimplexMap_refl]
      rfl
    obtain ⟨j,hj⟩ : ∃ j, ∀ a, e a ≠ j := by
      by_contra hc
      push Not at hc
      have h1 := Fintype.card_le_of_surjective e hc
      have h2 := Fintype.card_le_of_injective e e.injective
      simp only [Fintype.card_fin] at h1 h2
      omega
    obtain ⟨e',rfl⟩ := exists_coface_factor e j hj
    rw [orderSimplexMap_trans,orderSimplexMap_coface]
    exact (t.on_facet n hn f τ (orderSimplexMap e' s) j).trans (ih e' (by omega) (f.comp (facet j)) s)

def retractSimplex {n : ℕ} (hn : n ≤ N) (f : SingularSimplex X n) :
    (reducedSet x r).obj (op ⦋n⦌ₛ) :=
  ⟨Hurewicz.SimplexHomotopies.endpoint t f,fun m hm e => by
    have hmn : m ≤ n := by
      have := Fintype.card_le_of_injective e e.injective
      simp only [Fintype.card_fin] at this
      omega
    refine ContinuousMap.ext fun s => ?_
    exact (homotopy_face t e hn f 1 s).trans (t.at_one m (by omega) hm (f.comp (orderSimplexMap e)) s)⟩

theorem retractSimplex_sface {m n : ℕ} (hm : m ≤ N) (hn : n ≤ N) (e : Fin (m+1) ↪o Fin (n+1))
    (f : SingularSimplex X n) :
    sface (reducedSet x r) e (retractSimplex t hn f) = retractSimplex t hm (f.comp (orderSimplexMap e)) := by
  refine Subtype.ext ?_
  rw [sface_reducedSet]
  exact ContinuousMap.ext fun s => homotopy_face t e hn f 1 s

theorem retractSimplex_point {n : ℕ} (hn : n ≤ N) :
    retractSimplex t hn (ContinuousMap.const _ x) = reducedBasepoint x r n :=
  Subtype.ext (ContinuousMap.ext fun s => t.fixes_const n hn (1,s))

def retractChain {n : ℕ} (hn : n ≤ N) :
    Chains ℚ X n →ₗ[ℚ] ((reducedSet x r).obj (op ⦋n⦌ₛ) →₀ ℚ) :=
  Finsupp.lmapDomain ℚ ℚ (retractSimplex t hn)

theorem retractChain_generator {n : ℕ} (hn : n ≤ N) (f : SingularSimplex X n) :
    retractChain t hn (Chains.generator f) = Finsupp.single (retractSimplex t hn f) 1 :=
  Finsupp.mapDomain_single

theorem retractChain_boundary {n : ℕ} (hn : n+1 ≤ N) (c : Chains ℚ X (n+1)) :
    chainBd (reducedSet x r) n (retractChain t hn c) =
      retractChain t (by omega) (Chains.boundary ℚ n c) := by
  have h : (chainBd (reducedSet x r) n).comp (retractChain t hn) =
      (retractChain t (by omega : n ≤ N)).comp (Chains.boundary ℚ n) := by
    refine Finsupp.lhom_ext' fun f => LinearMap.ext_ring ?_
    change chainBd (reducedSet x r) n (retractChain t hn (Chains.generator f)) =
      retractChain t (by omega : n ≤ N) (Chains.boundary ℚ n (Chains.generator f))
    rw [retractChain_generator,chainBd_single,Chains.boundary_generator,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,retractChain_generator,retractSimplex_sface t (by omega : n ≤ N) hn,
      orderSimplexMap_coface,← Int.cast_smul_eq_zsmul ℚ]
    push_cast
    rfl
  exact DFunLike.congr_fun h c

theorem retract_sphere {n : ℕ} (hn : n ≤ N) (f : BasedSimplex x n) :
    ∀ s ∈ SimplexBoundary.boundary n, (retractSimplex t hn f.simplex).1 s = x ∧
      ∀ τ : I, t.homotopy n f.simplex (τ,s) = x := by
  intro s hs
  have h : ∀ τ : I, t.homotopy n f.simplex (τ,s) = x := by
    intro τ
    rcases n with _|n
    · rw [Hurewicz.boundary_zero] at hs
      exact hs.elim
    obtain ⟨i,hi⟩ := hs
    obtain ⟨s',rfl⟩ := (SimplexBoundary.mem_range_facet s i).2 hi
    have hc : f.simplex.comp (facet i) = ContinuousMap.const _ x :=
      ContinuousMap.ext fun z => f.boundary_eq _ (SimplexBoundary.facet_mem_boundary i z)
    rw [t.on_facet n hn f.simplex τ s' i,hc]
    exact t.fixes_const n (by omega) (τ,s')
  exact ⟨h 1,h⟩

def retractSphere {n : ℕ} (hn : n ≤ N) (f : BasedSimplex x n) : BasedSimplex x n :=
  ⟨(retractSimplex t hn f.simplex).1,fun s hs => (retract_sphere t hn f s hs).1⟩

theorem retractSphere_class {n : ℕ} (hn : n ≤ N) (f : BasedSimplex x n) :
    (retractSphere t hn f).homotopyClass = f.homotopyClass := by
  refine (BasedSimplex.homotopyClass_eq_iff.mpr ⟨?_⟩).symm
  exact
    { toContinuousMap := t.homotopy n f.simplex
      map_zero_left := t.at_zero n hn f.simplex
      map_one_left := fun _ => rfl
      prop' := fun τ s hs => ((retract_sphere t hn f s hs).2 τ).trans (f.boundary_eq s hs).symm }

end Retraction

def simplexClass {n : ℕ} (a : (reducedSet x r).obj (op ⦋n⦌ₛ)) : BasedSimplex.HomotopyClasses x n :=
  if h : ∀ s ∈ SimplexBoundary.boundary n, a.1 s = x then
    BasedSimplex.homotopyClass ⟨a.1,h⟩
  else (BasedSimplex.const x n).homotopyClass

theorem simplexClass_eq {n : ℕ} (a : (reducedSet x r).obj (op ⦋n⦌ₛ)) (f : BasedSimplex x n)
    (h : a.1 = f.simplex) : simplexClass x r a = f.homotopyClass := by
  have hb : ∀ s ∈ SimplexBoundary.boundary n, a.1 s = x := fun s hs => h ▸ f.boundary_eq s hs
  have e : (⟨a.1,hb⟩ : BasedSimplex x n) = f := BasedSimplex.ext h
  unfold simplexClass
  rw [dite_eq_left hb,e]

theorem boundary_of_lowConst {n : ℕ} {f : SingularSimplex X n} (h : LowConst x n f) :
    ∀ s ∈ SimplexBoundary.boundary n, f s = x := by
  intro s hs
  rcases n with _|n
  · rw [Hurewicz.boundary_zero] at hs
    exact hs.elim
  obtain ⟨i,hi⟩ := hs
  obtain ⟨s',rfl⟩ := (SimplexBoundary.mem_range_facet s i).2 hi
  exact DFunLike.congr_fun (h n (by omega) (cofaceEmb i)) s'

theorem simplexClass_boundary {n : ℕ} (W : (reducedSet x r).obj (op ⦋n+3⦌ₛ))
    (hW : LowConst x (n+2) W.1) :
    ∑ i : Fin (n+4), (-1:ℤ)^i.val • simplexClass x r (sface (reducedSet x r) (cofaceEmb i) W) = 0 := by
  have hf : ∀ i : Fin (n+4), ∀ s ∈ SimplexBoundary.boundary (n+2), W.1.comp (facet i) s = x :=
    fun i => boundary_of_lowConst x (hW.comp x (n+2) (cofaceEmb i))
  have h := BasedSimplex.alternating_sum_eq_zero x (n+2) (by omega)
    (fun i => ⟨W.1.comp (facet i),hf i⟩) ⟨W.1,fun _ => rfl⟩
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  refine congrArg (fun z => (-1:ℤ)^i.val • z) (simplexClass_eq x r _ ⟨W.1.comp (facet i),hf i⟩ ?_)
  rw [sface_reducedSet,orderSimplexMap_coface]

def classChain (n : ℕ) : ((reducedSet x r).obj (op ⦋n+2⦌ₛ) →₀ ℚ) →ₗ[ℚ]
    ℚ ⊗[ℤ] BasedSimplex.HomotopyClasses x (n+2) :=
  Finsupp.linearCombination ℚ fun a => (1:ℚ) ⊗ₜ[ℤ] simplexClass x r a

theorem classChain_single (n : ℕ) (a : (reducedSet x r).obj (op ⦋n+2⦌ₛ)) (c : ℚ) :
    classChain x r n (Finsupp.single a c) = c • ((1:ℚ) ⊗ₜ[ℤ] simplexClass x r a) :=
  Finsupp.linearCombination_single ℚ c a

theorem classChain_boundary (n : ℕ) (y : (reducedSet x r).obj (op ⦋n+3⦌ₛ) →₀ ℚ)
    (hy : ∀ W ∈ y.support, LowConst x (n+2) W.1) :
    classChain x r n (chainBd (reducedSet x r) (n+2) y) = 0 := by
  have h : ∀ W ∈ y.support,
      classChain x r n (chainBd (reducedSet x r) (n+2) (Finsupp.single W (y W))) = 0 := by
    intro W hW
    have h1 : classChain x r n (chainBd (reducedSet x r) (n+2) (Finsupp.single W 1)) = 0 := by
      rw [chainBd_single,map_sum]
      simp only [map_zsmul,classChain_single,one_smul,← TensorProduct.tmul_smul]
      rw [← TensorProduct.tmul_sum,simplexClass_boundary x r W (hy W hW),TensorProduct.tmul_zero]
    rw [← Finsupp.smul_single_one,map_smul,map_smul,h1,smul_zero]
  conv_lhs => rw [← Finsupp.sum_single y]
  rw [map_finsuppSum,map_finsuppSum]
  exact Finset.sum_eq_zero h

theorem exists_reduced_boundary (hv : ∀ i < r, Hurewicz.Vanishes x i) (n : ℕ)
    (f : BasedSimplex x (n+2)) (w : Chains ℚ X (n+3))
    (hw : Chains.boundary ℚ (n+2) w =
      Chains.generator f.simplex - Chains.generator (BasedSimplex.const x (n+2)).simplex) :
    ∃ (g : (reducedSet x r).obj (op ⦋n+2⦌ₛ)) (y : (reducedSet x r).obj (op ⦋n+3⦌ₛ) →₀ ℚ),
      chainBd (reducedSet x r) (n+2) y =
        Finsupp.single g 1 - Finsupp.single (reducedBasepoint x r (n+2)) 1 ∧
      (∀ s ∈ SimplexBoundary.boundary (n+2), g.1 s = x) ∧
      simplexClass x r g = f.homotopyClass := by
  obtain ⟨t⟩ := Hurewicz.SimplexHomotopies.exists_of_vanishes (x := x) (p := fun i => i < r)
    (n := n+3) (fun i _ hi => hv i hi) (fun i _ hi => by omega)
  have h2 : n+2 ≤ n+3 := by omega
  refine ⟨retractSimplex t h2 f.simplex,retractChain t le_rfl w,?_,
    (retractSphere t h2 f).boundary_eq,?_⟩
  · rw [retractChain_boundary,hw,map_sub,retractChain_generator,retractChain_generator]
    exact congrArg (fun z => Finsupp.single (retractSimplex t h2 f.simplex) 1 - Finsupp.single z 1)
      (retractSimplex_point t h2)
  · exact (simplexClass_eq x r _ (retractSphere t h2 f) rfl).trans (retractSphere_class t h2 f)

theorem lowConst_of_boundary {n : ℕ} {f : SingularSimplex X n}
    (h : ∀ s ∈ SimplexBoundary.boundary n, f s = x) : LowConst x n f := by
  intro m hm e
  obtain ⟨j,hj⟩ : ∃ j, ∀ a, e a ≠ j := by
    by_contra hc
    push Not at hc
    have h1 := Fintype.card_le_of_surjective e hc
    simp only [Fintype.card_fin] at h1
    omega
  rcases n with _|n
  · omega
  obtain ⟨e',rfl⟩ := exists_coface_factor e j hj
  refine ContinuousMap.ext fun s => h _ ?_
  rw [orderSimplexMap_trans,orderSimplexMap_coface]
  exact SimplexBoundary.facet_mem_boundary j _

theorem sphere_torsion_of_boundary (hEM : StableExactness.{0}) (hr : 2 ≤ r)
    (hv : ∀ i < r, Hurewicz.Vanishes x i) (n : ℕ) (hn : n+3 < 2*r) (f : BasedSimplex x (n+2))
    (w : Chains ℚ X (n+3))
    (hw : Chains.boundary ℚ (n+2) w =
      Chains.generator f.simplex - Chains.generator (BasedSimplex.const x (n+2)).simplex) :
    ∃ k : ℤ, k ≠ 0 ∧ k • f.homotopyClass = 0 := by
  obtain ⟨g,y,hy,hg,hcl⟩ := exists_reduced_boundary x r hv n f w hw
  have hlow : LowConst x (n+2) g.1 := lowConst_of_boundary x hg
  have hgV : Vanishes (reducedKan x r) (n+2) (n+2) g := fun m hm e => by
    refine Subtype.ext ?_
    rw [sface_reducedSet]
    exact hlow m hm e
  obtain ⟨y',hy',u,hu⟩ := stable_iterate hEM (reducedKan x r) (n+2) (n+2) (by omega) r hr
    (by omega) y (fun W _ m hm e => by
      refine Subtype.ext ?_
      rw [sface_reducedSet]
      exact W.2 m hm e) (by
      rw [hy]
      exact Submodule.sub_mem _ (Finsupp.single_mem_supported ℚ 1 hgV)
        (Finsupp.single_mem_supported ℚ 1 (vanishes_pt (reducedKan x r) (n+2) (n+2))))
  have hbd : chainBd (reducedSet x r) (n+2) y' = chainBd (reducedSet x r) (n+2) y := by
    have h := congrArg (chainBd (reducedSet x r) (n+2)) hu
    rw [map_sub,chainBd_chainBd,sub_eq_zero] at h
    exact h.symm
  have hzero : classChain x r n (chainBd (reducedSet x r) (n+2) y') = 0 := by
    refine classChain_boundary x r n y' fun W hW => ?_
    intro m hm e
    have h := hy' hW m hm e
    have h' := congrArg Subtype.val h
    rw [sface_reducedSet] at h'
    exact h'
  have hpt : simplexClass x r (reducedBasepoint x r (n+2)) = 0 :=
    simplexClass_eq x r _ (BasedSimplex.const x (n+2)) rfl
  rw [hbd,hy,map_sub,classChain_single,classChain_single,one_smul,one_smul,hpt,
    TensorProduct.tmul_zero,sub_zero,hcl] at hzero
  have : IsLocalization (nonZeroDivisors ℤ) ℚ := Rat.isFractionRing
  let ι := TensorProduct.mk ℤ ℚ (BasedSimplex.HomotopyClasses x (n+2)) 1
  have : IsLocalizedModule (nonZeroDivisors ℤ) ι :=
    IsLocalization.tensorProduct_isLocalizedModule (nonZeroDivisors ℤ) ℚ
  obtain ⟨k,hk⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ) ι).mp
    (show ι f.homotopyClass = 0 from hzero)
  exact ⟨k,nonZeroDivisors.coe_ne_zero k,hk⟩

end Novikov
