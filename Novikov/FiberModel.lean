module

public import Novikov.FiberInjective

@[expose] public section

noncomputable section

open Set Function Matrix Module Metric
open OAI.Topology.SingularHomology
open scoped unitInterval

namespace Novikov

variable {R : Type} [CommRing R]

theorem chains_push_supported {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {A : Set X} {B : Set Y} (h : MapsTo f A B) {n : ℕ} {c : Chains R X n}
    (hc : c ∈ Chains.supportedIn R A n) : Chains.push R f n c ∈ Chains.supportedIn R B n :=
  Chains.push_supportedIn R f (A := A) (U := B) (fun _ hx => h hx) n hc

theorem chains_supportedIn_mono {X : Type} [TopologicalSpace X] {A B : Set X} (h : A ⊆ B) {n : ℕ}
    {c : Chains R X n} (hc : c ∈ Chains.supportedIn R A n) : c ∈ Chains.supportedIn R B n :=
  Finsupp.supported_mono (show Chains.simplicesIn A n ⊆ Chains.simplicesIn B n from
    fun _ hσ t => h (hσ t)) hc

theorem exists_relative_prism {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (H : ContinuousMap.Homotopy f g) (A : Set X) (B : Set Y)
    (hH : ∀ t, ∀ x ∈ A, H (t,x) ∈ B) {n : ℕ} (z : Chains R X (n+1))
    (hz : Chains.boundary R n z ∈ Chains.supportedIn R A n) :
    ∃ w, Chains.push R g (n+1) z - Chains.push R f (n+1) z - Chains.boundary R (n+1) w ∈
      Chains.supportedIn R B (n+1) := by
  have h := Prism.chainHomotopy R H
  have hsupp (c : Chains R X n) (hc : c ∈ Chains.supportedIn R A n) :
      (Prism.chainHomotopy R H).h n c ∈ Chains.supportedIn R B (n+1) := by
    refine (Chains.supported_le (R := R) (S := Chains.simplicesIn A n)
      (M := (Chains.supportedIn R B (n+1)).comap ((Prism.chainHomotopy R H).h n))
      fun σ₀ hσ => ?_) hc
    change (Prism.realization H).evaluate (Prism.contractions.homotopyChains (Prism.sliceChains R 0)
      (Prism.sliceChains R 1) n) (Chains.generator σ₀) ∈ Chains.supportedIn R B (n+1)
    rw [CosemisimplicialSpace.Realization.evaluate_generator]
    refine chains_push_supported _ (A := {p | p.2 ∈ univ}) (fun p _ => ?_)
      (Chains.mem_supportedIn_univ _)
    exact hH p.1 _ (hσ p.2)
  have e := (Prism.chainHomotopy R H).comm_succ n z
  have e0 : ((Prism.realization H).chainMap (Prism.sliceChains R 0)).f (n+1) z =
      Chains.push R f (n+1) z := by
    rw [Prism.chainMap_zero]
    rfl
  have e1 : ((Prism.realization H).chainMap (Prism.sliceChains R 1)).f (n+1) z =
      Chains.push R g (n+1) z := by
    rw [Prism.chainMap_one]
    rfl
  rw [e0,e1] at e
  let D : Chains R Y (n+1+1) := (Prism.chainHomotopy R H).h (n+1) z
  let E : Chains R Y (n+1) := (Prism.chainHomotopy R H).h n (Chains.boundary R n z)
  have e' : Chains.push R f (n+1) z - Chains.push R g (n+1) z =
      Chains.boundary R (n+1) D + E := e
  refine ⟨-D,?_⟩
  have e'' : Chains.push R g (n+1) z - Chains.push R f (n+1) z -
      Chains.boundary R (n+1) (-D) = -E := by
    rw [map_neg,← neg_sub (Chains.push R f (n+1) z),e']
    abel
  rw [e'']
  exact Submodule.neg_mem _ (hsupp _ hz)

def framePlane {B : Type} [TopologicalSpace B] {q k : ℕ} (A : C(B, Frame q k)) :
    C(B, OrientedPlane q k) :=
  ⟨fun b => Quotient.mk _ (A b),continuous_quotient_mk'.comp A.continuous⟩

theorem frameProjection_transpose {q k : ℕ} {A : Matrix (Fin q) (Fin k) ℝ}
    (hA : A.transpose * A = 1) (c : EuclideanSpace ℝ (Fin k)) :
    frameMap A.transpose (frameMap A c) = c := by
  rw [← ContinuousLinearMap.comp_apply,← frameMap_mul,hA,frameMap_one]
  rfl

theorem norm_frameMap_transpose {q k : ℕ} {A : Matrix (Fin q) (Fin k) ℝ}
    (hA : A.transpose * A = 1) {v : EuclideanSpace ℝ (Fin q)} (hv : frameProjection A v = v) :
    ‖frameMap A.transpose v‖ = ‖v‖ := by
  rw [← norm_frameMap hA]
  exact congrArg _ hv

def frameCoords {B : Type} [TopologicalSpace B] {q k : ℕ} (A : C(B, Frame q k)) :
    C(PlaneDisk (framePlane A), B × UnitDisk k) :=
  ⟨fun p => (p.1.1,⟨frameMap (A p.1.1).1.transpose p.1.2,
      (norm_frameMap_transpose (A p.1.1).2 p.2.1).trans_lt p.2.2⟩),by
    refine (continuous_fst.comp continuous_subtype_val).prodMk (Continuous.subtype_mk ?_ _)
    have h : Continuous fun b => frameMap (A b).1.transpose :=
      continuous_frameMap.comp ((continuous_subtype_val.comp A.continuous).matrix_transpose)
    exact (h.comp (continuous_fst.comp continuous_subtype_val)).clm_apply
      (continuous_snd.comp continuous_subtype_val)⟩

def frameEmbed {B : Type} [TopologicalSpace B] {q k : ℕ} (A : C(B, Frame q k)) :
    C(B × UnitDisk k, PlaneDisk (framePlane A)) :=
  ⟨fun p => ⟨(p.1,frameMap (A p.1).1 p.2.1),by
      change frameProjection (A p.1).1 (frameMap (A p.1).1 p.2.1) = frameMap (A p.1).1 p.2.1
      exact congrArg (frameMap (A p.1).1) (frameProjection_transpose (A p.1).2 p.2.1),
      (norm_frameMap (A p.1).2 _).trans_lt p.2.2⟩,by
    refine Continuous.subtype_mk (continuous_fst.prodMk ?_) _
    have h : Continuous fun b => frameMap (A b).1 :=
      continuous_frameMap.comp (continuous_subtype_val.comp A.continuous)
    exact (h.comp continuous_fst).clm_apply (continuous_subtype_val.comp continuous_snd)⟩

theorem frameEmbed_coords {B : Type} [TopologicalSpace B] {q k : ℕ} (A : C(B, Frame q k)) :
    (frameEmbed A).comp (frameCoords A) = .id _ :=
  ContinuousMap.ext fun p => Subtype.ext (Prod.ext rfl p.2.1)

theorem frameCoords_embed {B : Type} [TopologicalSpace B] {q k : ℕ} (A : C(B, Frame q k)) :
    (frameCoords A).comp (frameEmbed A) = .id _ :=
  ContinuousMap.ext fun p => Prod.ext rfl (Subtype.ext (frameProjection_transpose (A p.1).2 p.2.1))

def diskPunctured (B : Type) (k : ℕ) : Set (B × UnitDisk k) := {p | p.2 ∈ UnitDisk.punctured k}

theorem frameCoords_punctured {B : Type} [TopologicalSpace B] {q k : ℕ} (A : C(B, Frame q k)) :
    MapsTo (frameCoords A) (PlaneDisk.punctured _) (diskPunctured B k) := by
  intro p hp h
  refine hp ?_
  have e : (frameEmbed A (frameCoords A p)).1.2 = p.1.2 :=
    congrArg (fun m : PlaneDisk (framePlane A) => m.1.2)
      (DFunLike.congr_fun (frameEmbed_coords A) p)
  rw [← e]
  change frameMap (A _).1 (frameCoords A p).2.1 = 0
  rw [show (frameCoords A p).2.1 = 0 from h,map_zero]

variable {r : ℕ} (γ : Chains ℤ (UnitDisk (r+2)) (r+2)) {q : ℕ}

def fiberModelChain {B : Type} [TopologicalSpace B] (A : C(B, Frame q (r+2))) (n : ℕ) :
    Chains ℤ B n →ₗ[ℤ] Chains ℤ (B × UnitDisk (r+2)) (r+2+n) :=
  (Chains.push ℤ (frameCoords A) (r+2+n)).comp
    (transferAt n (fiberChains γ n) (framePlane A))

theorem fiberModelChain_push {B B' : Type} [TopologicalSpace B] [TopologicalSpace B']
    (A : C(B, Frame q (r+2))) (g : C(B', B)) (n : ℕ) (c : Chains ℤ B' n) :
    Chains.push ℤ (g.prodMap (.id _)) (r+2+n) (fiberModelChain γ (A.comp g) n c) =
      fiberModelChain γ A n (Chains.push ℤ g n c) := by
  have h1 := OAI.Topology.SingularHomology.push_comp ℤ (frameCoords (A.comp g))
    (g.prodMap (.id (UnitDisk (r+2)))) (r+2+n)
    (transferAt n (fiberChains γ n) (framePlane (A.comp g)) c)
  have h2 := congrArg (Chains.push ℤ (frameCoords A) (r+2+n))
    (transferAt_push n (fiberChains γ n) (framePlane A) g c)
  have h3 := OAI.Topology.SingularHomology.push_comp ℤ (PlaneDisk.lift (framePlane A) g)
    (frameCoords A) (r+2+n) (transferAt n (fiberChains γ n) ((framePlane A).comp g) c)
  exact h1.trans (h3.symm.trans h2)

theorem fiberModelChain_boundary {B : Type} [TopologicalSpace B] (A : C(B, Frame q (r+2)))
    (hγ : Chains.boundary ℤ (r+1) γ ∈ Chains.supportedIn ℤ (UnitDisk.punctured (r+2)) (r+1))
    (n : ℕ) (c : Chains ℤ B (n+1)) :
    Chains.boundary ℤ (r+2+n) (fiberModelChain γ A (n+1) c) -
      fiberModelChain γ A n (Chains.boundary ℤ n c) ∈
      Chains.supportedIn ℤ (diskPunctured B (r+2)) (r+2+n) := by
  have h := chains_push_supported (frameCoords A) (frameCoords_punctured A)
    (transfer_boundary_of_fiber (fiberBoundary (q := q) hγ n) (framePlane A) c)
  rwa [map_sub,Chains.push_boundary] at h

theorem fiberModelChain_supported {B : Type} [TopologicalSpace B] (A : C(B, Frame q (r+2))) (S : Set B)
    (n : ℕ) (c : Chains ℤ B n) (hc : c ∈ Chains.supportedIn ℤ S n) :
    fiberModelChain γ A n c ∈ Chains.supportedIn ℤ {p | p.1 ∈ S} (r+2+n) := by
  refine (Chains.supported_le (R := ℤ) (S := Chains.simplicesIn S n)
    (M := (Chains.supportedIn ℤ {p : B × UnitDisk (r+2) | p.1 ∈ S} (r+2+n)).comap
      (fiberModelChain γ A n)) fun σ₀ hσ => ?_) hc
  rw [Submodule.mem_comap]
  change Chains.push ℤ (frameCoords A) (r+2+n)
    (transferAt n (fiberChains γ n) (framePlane A) (Chains.generator σ₀)) ∈ _
  rw [transferAt_generator,OAI.Topology.SingularHomology.push_comp]
  exact chains_push_supported _ (A := univ) (fun p _ => hσ p.1.1) (Chains.mem_supportedIn_univ _)

theorem fiberModelChain_homotopy {B : Type} [TopologicalSpace B] (H : C(I × B, Frame q (r+2)))
    (hγ : Chains.boundary ℤ (r+1) γ ∈ Chains.supportedIn ℤ (UnitDisk.punctured (r+2)) (r+1))
    (S : Set B) (n : ℕ) (z : Chains ℤ B (n+1))
    (hz : Chains.boundary ℤ n z ∈ Chains.supportedIn ℤ S n) :
    ∃ w, fiberModelChain γ (H.comp (.prodMk (.const _ 1) (.id _))) (n+1) z -
      fiberModelChain γ (H.comp (.prodMk (.const _ 0) (.id _))) (n+1) z -
      Chains.boundary ℤ (r+2+(n+1)) w ∈
      Chains.supportedIn ℤ (diskPunctured B (r+2) ∪ {p | p.1 ∈ S}) (r+2+(n+1)) := by
  let i (t : I) : C(B, I × B) := .prodMk (.const _ t) (.id _)
  let G : ContinuousMap.Homotopy (i 0) (i 1) :=
    ⟨.id _,fun _ => rfl,fun _ => rfl⟩
  obtain ⟨w,hw⟩ := exists_relative_prism G S {p | p.2 ∈ S} (fun _ _ hx => hx) z hz
  set v := Chains.push ℤ (i 1) (n+1) z - Chains.push ℤ (i 0) (n+1) z -
    Chains.boundary ℤ (n+1) w with hv
  let π : C((I × B) × UnitDisk (r+2), B × UnitDisk (r+2)) :=
    ContinuousMap.snd.prodMap (.id _)
  have hi (t : I) : Chains.push ℤ π (r+2+(n+1))
      (fiberModelChain γ H (n+1) (Chains.push ℤ (i t) (n+1) z)) =
      fiberModelChain γ (H.comp (i t)) (n+1) z := by
    rw [← fiberModelChain_push,OAI.Topology.SingularHomology.push_comp]
    exact OAI.Topology.SingularHomology.push_id ..
  have hb := fiberModelChain_boundary γ H hγ (n+1) w
  have hs := fiberModelChain_supported γ H {p : I × B | p.2 ∈ S} (n+1) v hw
  refine ⟨Chains.push ℤ π (r+2+(n+1)+1) (fiberModelChain γ H (n+1+1) w),?_⟩
  change fiberModelChain γ (H.comp (i 1)) (n+1) z - fiberModelChain γ (H.comp (i 0)) (n+1) z -
    Chains.boundary ℤ (r+2+(n+1)) (Chains.push ℤ π (r+2+(n+1)+1) (fiberModelChain γ H (n+1+1) w)) ∈ _
  have e : fiberModelChain γ (H.comp (i 1)) (n+1) z - fiberModelChain γ (H.comp (i 0)) (n+1) z -
      Chains.boundary ℤ (r+2+(n+1)) (Chains.push ℤ π (r+2+(n+1)+1) (fiberModelChain γ H (n+1+1) w)) =
      Chains.push ℤ π (r+2+(n+1)) (fiberModelChain γ H (n+1) v) -
        Chains.push ℤ π (r+2+(n+1)) (Chains.boundary ℤ (r+2+(n+1)) (fiberModelChain γ H (n+1+1) w) -
          fiberModelChain γ H (n+1) (Chains.boundary ℤ (n+1) w)) := by
    rw [hv,map_sub (fiberModelChain γ H (n+1)),map_sub (fiberModelChain γ H (n+1)),
      map_sub (Chains.push ℤ π (r+2+(n+1))),map_sub (Chains.push ℤ π (r+2+(n+1))),
      map_sub (Chains.push ℤ π (r+2+(n+1))),hi,hi,Chains.push_boundary]
    abel
  rw [e]
  refine Submodule.sub_mem _ (chains_push_supported π (fun p hp => Or.inr hp) hs)
    (chains_push_supported π (fun p hp => Or.inl hp) hb)

structure LocalCycle (m : ℕ) where
  chain : Chains ℤ (UnitDisk (m+1)) (m+1)
  boundary_mem : Chains.boundary ℤ m chain ∈
    Chains.supportedIn ℤ (UnitDisk.punctured (m+1)) m
  eval : Chains ℚ (UnitDisk (m+1)) (m+1) →ₗ[ℚ] ℚ
  eval_punctured : ∀ c ∈ Chains.supportedIn ℚ (UnitDisk.punctured (m+1)) (m+1), eval c = 0
  eval_boundary : ∀ c, eval (Chains.boundary ℚ (m+1) c) = 0
  eval_chain : eval (rationalChains _ _ chain) = 1

theorem nonempty_localCycle_zero : Nonempty (LocalCycle 0) := by
  let pos : Set (UnitDisk (0+1)) := {c | 0 < c.1 0}
  have hmem (t : ℝ) (ht : ‖t‖ < 1) : ‖EuclideanSpace.single (0 : Fin (0+1)) t‖ < 1 := by
    rwa [PiLp.norm_single]
  let a : C(Simplex 1, UnitDisk (0+1)) :=
    ⟨fun s => ⟨EuclideanSpace.single 0 ((s.1 1 - s.1 0)/2),by
      refine hmem _ ?_
      have h0 : 0 ≤ s.1 0 := OAI.Analysis.FunctionSimplex.stdSimplex.zero_le s 0
      have h1 : 0 ≤ s.1 1 := OAI.Analysis.FunctionSimplex.stdSimplex.zero_le s 1
      have hs : ∑ i, s.1 i = 1 := OAI.Analysis.FunctionSimplex.stdSimplex.sum_eq_one s
      rw [Fin.sum_univ_two] at hs
      rw [Real.norm_eq_abs,abs_lt]
      constructor <;> linarith⟩,by
      refine Continuous.subtype_mk (((PiLp.continuous_toLp 2 _).comp
        (continuous_single (A := fun _ : Fin (0+1) => ℝ) 0)).comp ?_) _
      exact ((continuous_apply 1).comp continuous_subtype_val |>.sub
        ((continuous_apply 0).comp continuous_subtype_val)).div_const 2⟩
  let φ : Chains ℚ (UnitDisk (0+1)) 0 →ₗ[ℚ] ℚ :=
    Chains.linearExtend fun σ₀ => open Classical in if σ₀ (vertex 0) ∈ pos then 1 else 0
  have hφ (σ₀ : SingularSimplex (UnitDisk (0+1)) 0) :
      φ (Chains.generator σ₀) = open Classical in if σ₀ (vertex 0) ∈ pos then 1 else 0 :=
    Chains.linearExtend_generator _ _
  have hface (σ₀ : SingularSimplex (UnitDisk (0+1)) 1) :
      φ (Chains.boundary ℚ 0 (Chains.generator σ₀)) =
        (open Classical in if (σ₀.comp (facet 0)) (vertex 0) ∈ pos then 1 else 0) -
          open Classical in if (σ₀.comp (facet 1)) (vertex 0) ∈ pos then 1 else 0 := by
    rw [Chains.boundary_generator,Fin.sum_univ_two,map_add,map_smul,map_smul,hφ,hφ]
    simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_one,pow_one,neg_smul,sub_eq_add_neg]
  refine ⟨⟨Chains.generator a,?_,φ.comp (Chains.boundary ℚ 0),fun c hc => ?_,fun c => ?_,?_⟩⟩
  · rw [Chains.boundary_generator]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Chains.generator_mem_supported fun s => ?_)
    have hs : s = vertex 0 := by
      have : Subsingleton (Simplex 0) :=
        inferInstanceAs (Subsingleton ↥(OAI.Analysis.FunctionSimplex.stdSimplex ℝ (Fin 1)))
      exact Subsingleton.elim _ _
    change (a (facet i s)).1 ≠ 0
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (0+1)) => v 0) h
    change EuclideanSpace.single (0 : Fin (0+1))
      (((facet i s).1 1 - (facet i s).1 0)/2) 0 = 0 at h0
    rw [PiLp.single_eq_same,hs] at h0
    have e : facet (n := 0) i s = vertex (i.succAbove 0) := by
      rw [hs]
      exact facet_vertex i 0
    rw [← hs,e] at h0
    fin_cases i <;> simp at h0
  · refine (Chains.supported_le (R := ℚ)
      (S := Chains.simplicesIn (UnitDisk.punctured (0+1)) (0+1))
      (M := LinearMap.ker (φ.comp (Chains.boundary ℚ 0))) fun σ₀ hσ => ?_) hc
    rw [LinearMap.mem_ker,LinearMap.comp_apply,hface,sub_eq_zero]
    have hne (s : Simplex (0+1)) : (σ₀ s).1 0 ≠ 0 := by
      intro h
      refine hσ s (PiLp.ext fun j => ?_)
      fin_cases j
      exact h
    have hc : Continuous fun s => (σ₀ s).1 0 :=
      (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp σ₀.continuous)
    have : ContractibleSpace (Simplex (0+1)) :=
      (OAI.Analysis.FunctionSimplex.convex_stdSimplex ℝ (Fin (0+1+1))).contractibleSpace
        ⟨_,(vertex (0 : Fin (0+1+1))).2⟩
    have hsame (s t : Simplex (0+1)) : 0 < (σ₀ s).1 0 → 0 < (σ₀ t).1 0 := by
      intro hs
      rcases (hne t).lt_or_gt with ht | ht
      · obtain ⟨u,hu⟩ := intermediate_value_univ t s hc ⟨ht.le,hs.le⟩
        exact (hne u hu).elim
      · exact ht
    exact if_congr ⟨hsame _ _,hsame _ _⟩ rfl rfl
  · change φ (Chains.boundary ℚ 0 (Chains.boundary ℚ 1 c)) = 0
    rw [boundary_square,map_zero]
  · change φ (Chains.boundary ℚ 0 (rationalChains _ _ (Chains.generator a))) = 1
    rw [rationalChains_generator,hface]
    have h (i : Fin 2) : ((a.comp (facet (n := 0) i)) (vertex 0)).1 0 =
        ((vertex (i.succAbove 0) : Simplex 1).1 1 -
          (vertex (i.succAbove 0) : Simplex 1).1 0)/2 := by
      change EuclideanSpace.single (0 : Fin (0+1))
        (((facet i (vertex 0)).1 1 - (facet i (vertex 0)).1 0)/2) 0 = _
      rw [PiLp.single_eq_same,facet_vertex]
    have h0 : (a.comp (facet (n := 0) 0)) (vertex 0) ∈ pos := by
      change 0 < _
      rw [h 0]
      simp
    have h1 : (a.comp (facet (n := 0) 1)) (vertex 0) ∉ pos := by
      change ¬ 0 < _
      rw [h 1]
      simp
    rw [ite_eq_left h0,ite_eq_right h1,sub_zero]

theorem nonempty_localCycle (m : ℕ) : Nonempty (LocalCycle m) := by
  cases m with
  | zero => exact nonempty_localCycle_zero
  | succ r =>
    obtain ⟨F⟩ := nonempty_fiberClass r
    exact ⟨⟨F.chain,F.boundary_mem,F.eval,F.eval_punctured,F.eval_boundary,F.eval_chain⟩⟩

def constFrame (B : Type) [TopologicalSpace B] {q k : ℕ} (A : Frame q k) : C(B, Frame q k) :=
  .const _ A

def constTrivialization (B : Type) [TopologicalSpace B] {q k : ℕ} (A : Frame q k) :
    PlaneDisk.Trivialization (framePlane (constFrame B A)) where
  frame := .const _ (frameMap A.1)
  injective _ := fun c d h => by
    have e := congrArg (frameMap A.1.transpose) h
    rwa [ContinuousMap.const_apply,frameProjection_transpose A.2,
      frameProjection_transpose A.2] at e
  mem _ c := congrArg (frameMap A.1) (frameProjection_transpose A.2 c)
  positive _ A' h := by
    obtain ⟨g,hg,e⟩ := Quotient.exact (h.symm : Quotient.mk (frameSetoid q k) A =
      Quotient.mk _ A')
    have hg' := mem_specialOrthogonalGroup_iff.mp hg
    have h : (frameMap A'.1.transpose).comp (frameMap A.1) = frameMap g.transpose := by
      rw [← frameMap_mul]
      refine congrArg frameMap ?_
      change A'.1 = A.1 * g at e
      rw [e,transpose_mul,Matrix.mul_assoc,A.2,Matrix.mul_one]
    change 0 < ((frameMap A'.1.transpose).comp (frameMap A.1)).det
    rw [h]
    have hd : (frameMap g.transpose).det = g.transpose.det := by
      change LinearMap.det (Matrix.toEuclideanLin g.transpose) = g.transpose.det
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,LinearMap.det_toLin]
    rw [hd,det_transpose,hg'.2]
    exact one_pos

theorem fiberModelChain_nonzero {m : ℕ} (F : FiberClass r) (ζ : LocalCycle m) (A : Frame q (r+2))
    (k : ℤ) (hk : k ≠ 0) (w : Chains ℤ (UnitDisk (m+1) × UnitDisk (r+2)) (r+2+(m+1)+1)) :
    k • fiberModelChain F.chain (constFrame _ A) (m+1) ζ.chain -
      Chains.boundary ℤ (r+2+(m+1)) w ∉
      Chains.supportedIn ℤ {p | p.1.1 = 0 ∧ p.2.1 = 0}ᶜ (r+2+(m+1)) := by
  intro h
  let U : Set (UnitDisk (m+1) × UnitDisk (r+2)) := diskPunctured _ (r+2)
  let V : Set (UnitDisk (m+1) × UnitDisk (r+2)) := {p | p.1 ∈ UnitDisk.punctured (m+1)}
  have hopen (j : ℕ) : IsOpen (UnitDisk.punctured j) :=
    isOpen_ne.preimage continuous_subtype_val
  have hU : IsOpen U := (hopen (r+2)).preimage continuous_snd
  have hV : IsOpen V := (hopen (m+1)).preimage continuous_fst
  have hUV : ({p : UnitDisk (m+1) × UnitDisk (r+2) | p.1.1 = 0 ∧ p.2.1 = 0}ᶜ) ⊆ U ∪ V := by
    intro p hp
    by_cases h2 : p.2.1 = 0
    · exact Or.inr fun h1 => hp ⟨h1,h2⟩
    · exact Or.inl h2
  set c := k • fiberModelChain F.chain (constFrame _ A) (m+1) ζ.chain -
    Chains.boundary ℤ (r+2+(m+1)) w with hc
  have hcun : c ∈ Excision.unionChains ℤ U V (r+2+(m+1)) := chains_supportedIn_mono hUV h
  have hbd : Chains.boundary ℤ (r+2+m) c ∈ Excision.smallChains ℤ U V (r+2+m) := by
    have e : Chains.boundary ℤ (r+2+m) c = k • (
        (Chains.boundary ℤ (r+2+m) (fiberModelChain F.chain (constFrame _ A) (m+1) ζ.chain) -
          fiberModelChain F.chain (constFrame _ A) m (Chains.boundary ℤ m ζ.chain)) +
        fiberModelChain F.chain (constFrame _ A) m (Chains.boundary ℤ m ζ.chain)) := by
      have h0 : Chains.boundary ℤ (r+2+m) (Chains.boundary ℤ (r+2+(m+1)) w) = 0 :=
        boundary_square w
      rw [hc,map_sub,map_zsmul,h0,sub_zero,sub_add_cancel]
    rw [e,Excision.smallChains_eq_sup]
    refine Submodule.smul_of_tower_mem _ k (Submodule.add_mem_sup
      (fiberModelChain_boundary _ _ F.boundary_mem m ζ.chain) ?_)
    exact fiberModelChain_supported _ _ _ m _ ζ.boundary_mem
  obtain ⟨y,-,hy⟩ := Excision.exists_small_representative (R := ℤ) hU hV c hcun (by
    refine (Subcomplex.projection_mem_cycles _).mpr ?_
    exact hbd)
  rw [Excision.smallChains_eq_sup] at hy
  obtain ⟨p,hp,a,ha,hpa⟩ := Submodule.mem_sup.mp hy
  let T := constTrivialization (UnitDisk (m+1)) A
  let E := frameEmbed (constFrame (UnitDisk (m+1)) A)
  have hE : E.comp (frameCoords (constFrame (UnitDisk (m+1)) A)) = .id _ := frameEmbed_coords _
  have hEm : Chains.push ℤ E (r+2+(m+1))
      (fiberModelChain F.chain (constFrame _ A) (m+1) ζ.chain) =
      transferAt (m+1) (fiberChains F.chain (m+1)) (framePlane (constFrame _ A)) ζ.chain := by
    change Chains.push ℤ E _ (Chains.push ℤ (frameCoords _) _ _) = _
    rw [OAI.Topology.SingularHomology.push_comp,hE]
    exact OAI.Topology.SingularHomology.push_id ..
  have hEp : MapsTo E U (PlaneDisk.punctured _) := by
    intro x hx h0
    refine hx ?_
    have e := congrArg (frameMap A.1.transpose) h0
    change frameMap A.1.transpose (frameMap A.1 x.2.1) = frameMap A.1.transpose 0 at e
    rwa [frameProjection_transpose A.2,map_zero] at e
  have key : k • transferAt (m+1) (fiberChains F.chain (m+1)) (framePlane (constFrame _ A))
        ζ.chain =
      Chains.boundary ℤ (r+2+(m+1)) (Chains.push ℤ E (r+2+(m+1)+1) (w+y)) +
        Chains.push ℤ E (r+2+(m+1)) p + Chains.push ℤ E (r+2+(m+1)) a := by
    have e : k • fiberModelChain F.chain (constFrame _ A) (m+1) ζ.chain =
        Chains.boundary ℤ (r+2+(m+1)) (w+y) + p + a := by
      have e1 : c = Chains.boundary ℤ (r+2+(m+1)) y + (p + a) := by
        rw [hpa]
        abel
      rw [map_add]
      rw [hc,sub_eq_iff_eq_add] at e1
      rw [e1]
      abel
    have e2 := congrArg (Chains.push ℤ E (r+2+(m+1))) e
    rwa [map_zsmul,map_add,map_add,hEm,Chains.push_boundary] at e2
  have hr := congrArg (rationalChains _ _) key
  rw [map_zsmul,map_add,map_add,rationalChains_boundary,F.rationalChains_transferAt] at hr
  have hkq : (k : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hz : Chains.boundary ℚ m (rationalChains _ _ ζ.chain) ∈
      Chains.supportedIn ℚ (UnitDisk.punctured (m+1)) m := by
    rw [← rationalChains_boundary]
    exact rationalChains_supported _ _ ζ.boundary_mem
  have main : transferAt (m+1) (F.fiber q (m+1)) (framePlane (constFrame _ A))
        (rationalChains _ _ ζ.chain) =
      Chains.boundary ℚ (r+2+(m+1))
        ((k : ℚ)⁻¹ • rationalChains _ _ (Chains.push ℤ E (r+2+(m+1)+1) (w+y))) +
      (k : ℚ)⁻¹ • rationalChains _ _ (Chains.push ℤ E (r+2+(m+1)) p) +
      (k : ℚ)⁻¹ • rationalChains _ _ (Chains.push ℤ E (r+2+(m+1)) a) := by
    rw [map_smul,← smul_add,← smul_add,← hr,← Int.cast_smul_eq_zsmul ℚ,inv_smul_smul₀ hkq]
  obtain ⟨u,hu⟩ := F.exists_of_transfer T m (UnitDisk.punctured (m+1))
    (rationalChains _ _ ζ.chain) hz _ _ _
    (Submodule.smul_mem _ _ (rationalChains_supported _ _ (chains_push_supported E hEp hp)))
    (Submodule.smul_mem _ _ (rationalChains_supported _ _ (chains_push_supported E
      (A := V) (B := {e | e.1.1 ∈ UnitDisk.punctured (m+1)}) (fun _ hx => hx) ha))) main
  have h1 := ζ.eval_punctured _ hu
  rw [map_sub,ζ.eval_boundary,sub_zero,ζ.eval_chain] at h1
  exact one_ne_zero h1

end Novikov
