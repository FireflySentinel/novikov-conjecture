module

public import Novikov.ClosedCoverChains
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

@[expose] public section

noncomputable section

open Set Function Filter CategoryTheory OAI.Topology.SingularHomology
  OAI.Topology.SingularHomology.Chains OAI.Topology.SingularHomology.BarycentricSubdivision
open scoped Classical

namespace Novikov.LocalChains

instance (n : ℕ) : ContractibleSpace (Simplex n) :=
  (OAI.Analysis.FunctionSimplex.convex_stdSimplex ℝ _).contractibleSpace
    ⟨_, (vertex (0 : Fin (n+1))).2⟩

instance : ContractibleSpace unitInterval :=
  (convex_Icc (𝕜 := ℝ) 0 (1 : ℝ)).contractibleSpace (nonempty_Icc.mpr zero_le_one)

variable {R : Type} [CommRing R] {Z : Type} [TopologicalSpace Z]
  (F : FundamentalGroupoid Z ⥤ ModuleCat.{0} R)

section Transport

variable {W : Type} [TopologicalSpace W] [SimplyConnectedSpace W] {W' : Type}
  [TopologicalSpace W'] [SimplyConnectedSpace W']

def homOf (a b : W) : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b :=
  Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath a b)

omit [CommRing R] in
theorem hom_eq {a b : W} (γ δ : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b) : γ = δ :=
  Subsingleton.elim (α := Path.Homotopic.Quotient a b) γ δ

def tr (σ : C(W, Z)) (a b : W) : F.obj ⟨σ a⟩ →ₗ[R] F.obj ⟨σ b⟩ :=
  (F.map ((FundamentalGroupoid.map σ).map (homOf a b))).hom

theorem tr_self (σ : C(W, Z)) (a : W) (c : F.obj ⟨σ a⟩) : tr F σ a a c = c := by
  have h : homOf a a = 𝟙 (FundamentalGroupoid.mk a) := hom_eq _ _
  rw [tr, h, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

theorem tr_trans (σ : C(W, Z)) (a b d : W) (c : F.obj ⟨σ a⟩) :
    tr F σ b d (tr F σ a b c) = tr F σ a d c := by
  have h : homOf a b ≫ homOf b d = homOf a d := hom_eq _ _
  rw [tr, tr, tr, ← h, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  rfl

theorem tr_comp (σ : C(W, Z)) (θ : C(W', W)) (a b : W') (c : F.obj ⟨σ (θ a)⟩) :
    tr F (σ.comp θ) a b c = tr F σ (θ a) (θ b) c := by
  have h : homOf (θ a) (θ b) = (FundamentalGroupoid.map θ).map (homOf a b) := hom_eq _ _
  have h' : (FundamentalGroupoid.map (σ.comp θ)).map (homOf a b) =
      (FundamentalGroupoid.map σ).map ((FundamentalGroupoid.map θ).map (homOf a b)) :=
    Path.Homotopic.Quotient.ind (motive := fun γ : Path.Homotopic.Quotient a b =>
      (FundamentalGroupoid.map (σ.comp θ)).map (X := ⟨a⟩) (Y := ⟨b⟩) γ =
        (FundamentalGroupoid.map σ).map ((FundamentalGroupoid.map θ).map (X := ⟨a⟩) (Y := ⟨b⟩) γ))
      (fun _ => rfl) (homOf a b)
  unfold tr
  rw [h, h']
  rfl

end Transport

abbrev Chain (p : ℕ) : Type :=
  Π₀ σ : C(Simplex p, Z), F.obj ⟨σ (vertex 0)⟩

def single {p : ℕ} (σ : C(Simplex p, Z)) (c : F.obj ⟨σ (vertex 0)⟩) : Chain F p :=
  DFinsupp.single σ c

def transport {W : Type} [TopologicalSpace W] [SimplyConnectedSpace W] (σ : C(W, Z)) (w : W)
    (k : ℕ) : Chains R W k →ₗ[R] (F.obj ⟨σ w⟩ →ₗ[R] Chain F k) :=
  Chains.linearExtend fun τ =>
    (DFinsupp.lsingle (σ.comp τ)).comp (tr F σ w (τ (vertex 0)))

theorem transport_generator {W : Type} [TopologicalSpace W] [SimplyConnectedSpace W]
    (σ : C(W, Z)) (w : W) (k : ℕ) (τ : C(Simplex k, W)) (c : F.obj ⟨σ w⟩) :
    transport F σ w k (generator τ) c = single F (σ.comp τ) (tr F σ w (τ (vertex 0)) c) := by
  rw [transport, linearExtend_generator]
  rfl

theorem transport_id {p : ℕ} (σ : C(Simplex p, Z)) (c : F.obj ⟨σ (vertex 0)⟩) :
    transport F σ (vertex 0) p (generator (ContinuousMap.id _)) c = single F σ c := by
  rw [transport_generator]
  change single F σ (tr F σ (vertex 0) (vertex 0) c) = single F σ c
  rw [tr_self]

theorem transport_push {W : Type} [TopologicalSpace W] [SimplyConnectedSpace W] {W' : Type}
    [TopologicalSpace W'] [SimplyConnectedSpace W'] (σ : C(W, Z)) (w : W) (θ : C(W', W))
    (w' : W') (k : ℕ) (u : Chains R W' k) (c : F.obj ⟨σ w⟩) :
    transport F σ w k (push R θ k u) c =
      transport F (σ.comp θ) w' k u (tr F σ w (θ w') c) := by
  refine LinearMap.congr_fun (show ((transport F σ w k).flip c).comp (push R θ k) =
    (transport F (σ.comp θ) w' k).flip (tr F σ w (θ w') c) from
      Chains.hom_ext fun τ => ?_) u
  change transport F σ w k (push R θ k (generator τ)) c =
    transport F (σ.comp θ) w' k (generator τ) (tr F σ w (θ w') c)
  rw [push_generator, transport_generator, transport_generator]
  change single F (σ.comp (θ.comp τ)) (tr F σ w (θ (τ (vertex 0))) c) =
    single F (σ.comp (θ.comp τ)) (tr F (σ.comp θ) w' (τ (vertex 0)) (tr F σ w (θ w') c))
  rw [tr_comp F σ θ, tr_trans]

def lift {p k : ℕ} (u : Chains R (Simplex p) k) : Chain F p →ₗ[R] Chain F k :=
  DFinsupp.lsum ℕ fun σ => transport F σ (vertex 0) k u

theorem lift_single {p k : ℕ} (u : Chains R (Simplex p) k) (σ : C(Simplex p, Z))
    (c : F.obj ⟨σ (vertex 0)⟩) :
    lift F u (single F σ c) = transport F σ (vertex 0) k u c :=
  DFinsupp.lsum_single ..

def d (p : ℕ) : Chain F (p+1) →ₗ[R] Chain F p :=
  DFinsupp.lsum ℕ fun σ => transport F σ (vertex 0) p
    (boundary R p (generator (ContinuousMap.id (Simplex (p+1)))))

theorem d_transport {W : Type} [TopologicalSpace W] [SimplyConnectedSpace W] (σ : C(W, Z))
    (w : W) (p : ℕ) (u : Chains R W (p+1)) (c : F.obj ⟨σ w⟩) :
    d F p (transport F σ w (p+1) u c) = transport F σ w p (boundary R p u) c := by
  refine LinearMap.congr_fun (show (d F p).comp ((transport F σ w (p+1)).flip c) =
    ((transport F σ w p).flip c).comp (boundary R p) from Chains.hom_ext fun τ => ?_) u
  change d F p (transport F σ w (p+1) (generator τ) c) =
    transport F σ w p (boundary R p (generator τ)) c
  rw [transport_generator]
  refine (DFinsupp.lsum_single ..).trans ?_
  have h : boundary R p (generator τ) =
      push R τ p (boundary R p (generator (ContinuousMap.id (Simplex (p+1))))) := by
    rw [push_boundary, push_generator, ContinuousMap.comp_id]
  rw [h, transport_push F σ w τ (vertex 0)]

theorem d_single (p : ℕ) (σ : C(Simplex (p+1), Z)) (c : F.obj ⟨σ (vertex 0)⟩) :
    d F p (single F σ c) = transport F σ (vertex 0) p
      (boundary R p (generator (ContinuousMap.id (Simplex (p+1))))) c :=
  DFinsupp.lsum_single ..

theorem d_single_sum (p : ℕ) (σ : C(Simplex (p+1), Z)) (c : F.obj ⟨σ (vertex 0)⟩) :
    d F p (single F σ c) = ∑ i : Fin (p+2), (-1 : R)^i.val •
      single F (σ.comp (facet i)) (tr F σ (vertex 0) (facet i (vertex 0)) c) := by
  rw [d_single, boundary_generator, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply, ContinuousMap.id_comp, transport_generator]

theorem d_sq (p : ℕ) (x : Chain F (p+2)) : d F p (d F (p+1) x) = 0 := by
  refine LinearMap.congr_fun (show (d F p).comp (d F (p+1)) = 0 from
    DFinsupp.lhom_ext fun σ c => ?_) x
  change d F p (d F (p+1) (single F σ c)) = 0
  rw [d_single, d_transport,
    show boundary R p (boundary R (p+1) (generator (ContinuousMap.id (Simplex (p+2))))) = 0 from
      (singularComplex R (Simplex (p+2))).d_sq p _, map_zero, LinearMap.zero_apply]

def complex : Complex R where
  M := Chain F
  d := d F
  d_sq := d_sq F

def Mem (𝒜 : Set (Set Z)) {p : ℕ} (σ : C(Simplex p, Z)) : Prop :=
  ∃ X ∈ 𝒜, range σ ⊆ X

theorem Mem.comp {𝒜 : Set (Set Z)} {p k : ℕ} {σ : C(Simplex p, Z)} (h : Mem 𝒜 σ)
    (τ : C(Simplex k, Simplex p)) : Mem 𝒜 (σ.comp τ) :=
  let ⟨X, hX, hσ⟩ := h
  ⟨X, hX, (range_comp_subset_range τ σ).trans hσ⟩

def suppChains (𝒜 : Set (Set Z)) (p : ℕ) : Submodule R (Chain F p) where
  carrier := {x | ∀ σ, ¬Mem 𝒜 σ → x σ = 0}
  zero_mem' _ _ := rfl
  add_mem' hx hy σ hσ := by rw [DFinsupp.add_apply, hx σ hσ, hy σ hσ, add_zero]
  smul_mem' r x hx σ hσ := by rw [DFinsupp.smul_apply, hx σ hσ, smul_zero]

theorem single_mem {𝒜 : Set (Set Z)} {p : ℕ} {σ : C(Simplex p, Z)} (h : Mem 𝒜 σ)
    (c : F.obj ⟨σ (vertex 0)⟩) : single F σ c ∈ suppChains F 𝒜 p := fun τ hτ =>
  DFinsupp.single_eq_of_ne fun e : τ = σ => hτ (e ▸ h)

theorem suppChains_le {𝒜 : Set (Set Z)} {p : ℕ} {M : Submodule R (Chain F p)}
    (h : ∀ σ : C(Simplex p, Z), Mem 𝒜 σ → ∀ c, single F σ c ∈ M) : suppChains F 𝒜 p ≤ M := by
  intro x hx
  rw [← DFinsupp.sum_single (f := x)]
  refine Submodule.sum_mem _ fun σ hσ => h σ (by_contra fun hn => ?_) _
  exact DFinsupp.mem_support_iff.mp hσ (hx σ hn)

theorem transport_mem {W : Type} [TopologicalSpace W] [SimplyConnectedSpace W] (σ : C(W, Z))
    (w : W) (k : ℕ) {𝒜 : Set (Set Z)} {S : Set C(Simplex k, W)}
    (h : ∀ τ ∈ S, Mem 𝒜 (σ.comp τ)) {u : Chains R W k} (hu : u ∈ supported R S)
    (c : F.obj ⟨σ w⟩) : transport F σ w k u c ∈ suppChains F 𝒜 k := by
  refine supported_le (M := (suppChains F 𝒜 k).comap ((transport F σ w k).flip c))
    (fun τ hτ => ?_) hu
  change transport F σ w k (generator τ) c ∈ suppChains F 𝒜 k
  rw [transport_generator]
  exact single_mem F (h τ hτ) _

theorem lift_mem {𝒜 : Set (Set Z)} {p k : ℕ} (u : Chains R (Simplex p) k) {x : Chain F p}
    (hx : x ∈ suppChains F 𝒜 p) : lift F u x ∈ suppChains F 𝒜 k := by
  refine suppChains_le F (M := (suppChains F 𝒜 k).comap (lift F u)) (fun σ hσ c => ?_) hx
  change lift F u (single F σ c) ∈ suppChains F 𝒜 k
  rw [lift_single]
  exact transport_mem F σ _ k (S := univ) (fun τ _ => hσ.comp τ)
    (by simp [supported]) c

theorem suppChains_induction {𝒜 : Set (Set Z)} {p : ℕ}
    (P : suppChains F 𝒜 p → Prop) (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a+b))
    (hs : ∀ (σ : C(Simplex p, Z)) (hσ : Mem 𝒜 σ) c, P ⟨single F σ c, single_mem F hσ c⟩)
    (x : suppChains F 𝒜 p) : P x := by
  have h : ∀ s : Finset C(Simplex p, Z), (∀ σ ∈ s, Mem 𝒜 σ) →
      ∀ g : ∀ σ : C(Simplex p, Z), F.obj ⟨σ (vertex 0)⟩,
        ∃ hm : (∑ σ ∈ s, single F σ (g σ)) ∈ suppChains F 𝒜 p, P ⟨_, hm⟩ := by
    intro s
    induction s using Finset.induction with
    | empty => exact fun _ _ => ⟨zero_mem _, h0⟩
    | @insert a s ha ih =>
      intro hm g
      obtain ⟨m, hp⟩ := ih (fun σ hσ => hm σ (Finset.mem_insert_of_mem hσ)) g
      have hma := hm a (Finset.mem_insert_self _ _)
      rw [Finset.sum_insert ha]
      exact ⟨add_mem (single_mem F hma _) m, hadd _ _ (hs a hma (g a)) hp⟩
  obtain ⟨hm, hp⟩ := h x.1.support (fun σ hσ => by_contra fun hn =>
    DFinsupp.mem_support_iff.mp hσ (x.2 σ hn)) fun σ => x.1 σ
  have e : (⟨_, hm⟩ : suppChains F 𝒜 p) = x := Subtype.ext DFinsupp.sum_single
  exact e ▸ hp

def supp (𝒜 : Set (Set Z)) : Subcomplex (complex F) where
  chains := suppChains F 𝒜
  d_mem n _ hx := by
    refine suppChains_le F (M := (suppChains F 𝒜 n).comap (d F n)) (fun σ hσ c => ?_) hx
    change d F n (single F σ c) ∈ suppChains F 𝒜 n
    rw [d_single_sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (single_mem F (hσ.comp _) _)

theorem supp_mono {𝒜 ℬ : Set (Set Z)} (h : ∀ X ∈ 𝒜, ∃ Y ∈ ℬ, X ⊆ Y) : supp F 𝒜 ≤ supp F ℬ :=
  fun _ _ hx σ hσ => hx σ fun ⟨X, hX, hr⟩ =>
    let ⟨Y, hY, hXY⟩ := h X hX
    hσ ⟨Y, hY, hr.trans hXY⟩

theorem supp_union (𝒜 ℬ : Set (Set Z)) : supp F (𝒜 ∪ ℬ) = supp F 𝒜 ⊔ supp F ℬ := by
  refine le_antisymm (fun n (x : Chain F n) hx => ?_)
    (sup_le (supp_mono F fun X hX => ⟨X, Or.inl hX, le_rfl⟩)
      (supp_mono F fun X hX => ⟨X, Or.inr hX, le_rfl⟩))
  refine Submodule.mem_sup.mpr ⟨x.filter fun σ => Mem 𝒜 σ, fun σ hσ => ?_,
    x.filter fun σ => ¬Mem 𝒜 σ, fun σ hσ => ?_,
    DFinsupp.filter_add_filter_not x fun σ => Mem 𝒜 σ⟩
  · rw [DFinsupp.filter_apply, ite_eq_right hσ]
  · rw [DFinsupp.filter_apply]
    split_ifs with h
    · rfl
    · refine hx σ fun ⟨X, hX, hr⟩ => ?_
      rcases hX with hX | hX
      · exact h ⟨X, hX, hr⟩
      · exact hσ ⟨X, hX, hr⟩

theorem supp_inter (𝒜 ℬ : Set (Set Z)) : supp F 𝒜 ⊓ supp F ℬ = supp F (image2 (· ∩ ·) 𝒜 ℬ) := by
  refine le_antisymm (fun n (x : Chain F n) hx σ hσ => ?_)
    (le_inf (supp_mono F fun _ ⟨X, hX, _, _, e⟩ => ⟨X, hX, e ▸ inter_subset_left⟩)
      (supp_mono F fun _ ⟨_, _, Y, hY, e⟩ => ⟨Y, hY, e ▸ inter_subset_right⟩))
  by_cases h : Mem 𝒜 σ
  · obtain ⟨X, hX, hr⟩ := h
    exact hx.2 σ fun ⟨Y, hY, hr'⟩ =>
      hσ ⟨X ∩ Y, mem_image2_of_mem hX hY, subset_inter hr hr'⟩
  · exact hx.1 σ h

def IsCycle : ∀ n, Chain F n → Prop
  | 0, _ => True
  | n+1, x => d F n x = 0

theorem isCycle_iff (A : Subcomplex (complex F)) (n : ℕ) (x : A.complex.M n) :
    x ∈ A.complex.cycles n ↔ IsCycle F n x.1 := by
  cases n with
  | zero => exact iff_of_true Submodule.mem_top trivial
  | succ n => exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

theorem exists_cycle_of_quasiIso {𝒜 ℬ : Set (Set Z)} (le : supp F 𝒜 ≤ supp F ℬ)
    (q : (Subcomplex.inclusionOfLE le).QuasiIso) {n : ℕ} {w : Chain F n}
    (hw : w ∈ suppChains F ℬ n) (hc : IsCycle F n w) :
    ∃ x ∈ suppChains F 𝒜 n, IsCycle F n x ∧ ∃ b ∈ suppChains F ℬ (n+1), d F n b = x - w := by
  let w' : (supp F ℬ).complex.M n := ⟨w, hw⟩
  have hw' : w' ∈ (supp F ℬ).complex.cycles n := (isCycle_iff F _ n w').mpr hc
  obtain ⟨c, hcw⟩ := (q n).2 ((supp F ℬ).complex.cycleClass w' hw')
  obtain ⟨x, hx, rfl⟩ := (supp F 𝒜).complex.exists_representative n c
  rw [ChainMap.homologyMap_cycleClass, Complex.cycleClass_eq_iff] at hcw
  obtain ⟨b, hb⟩ := hcw
  exact ⟨x.1, x.2, (isCycle_iff F _ n x).mp hx, b.1, b.2, congrArg Subtype.val hb⟩

theorem exists_boundary_of_quasiIso {𝒜 ℬ : Set (Set Z)} (le : supp F 𝒜 ≤ supp F ℬ)
    (q : (Subcomplex.inclusionOfLE le).QuasiIso) {n : ℕ} {x : Chain F n}
    (hx : x ∈ suppChains F 𝒜 n) (hc : IsCycle F n x) {b : Chain F (n+1)}
    (hb : b ∈ suppChains F ℬ (n+1)) (h : d F n b = x) :
    ∃ c ∈ suppChains F 𝒜 (n+1), d F n c = x := by
  let x' : (supp F 𝒜).complex.M n := ⟨x, hx⟩
  have hx' : x' ∈ (supp F 𝒜).complex.cycles n := (isCycle_iff F _ n x').mpr hc
  have hbd : (Subcomplex.inclusionOfLE le).f n x' ∈ (supp F ℬ).complex.boundaries n :=
    ⟨⟨b, hb⟩, Subtype.ext h⟩
  obtain ⟨c, hcx⟩ := (ChainMap.injective_iff _ n).mp (q n).1 x' hx' hbd
  exact ⟨c.1, c.2, congrArg Subtype.val hcx⟩

def homotopyUniversal (n : ℕ) : Chains R (Simplex n) (n+1) :=
  BarycentricSubdivision.contractions.homotopyChains (identityChains R) (subdividedChains R) n

theorem homotopyOp_generator {W : Type} [TopologicalSpace W] (n : ℕ) (τ : C(Simplex n, W)) :
    homotopyOp R n (generator τ) = push R τ (n+1) (homotopyUniversal n) :=
  (BarycentricSubdivision.realization (X := W)).evaluate_generator (homotopyUniversal n) τ

def sd (n : ℕ) : Chain F n →ₗ[R] Chain F n := lift F (subdividedSimplex R n)

def htp (n : ℕ) : Chain F n →ₗ[R] Chain F (n+1) := lift F (homotopyUniversal n)

theorem sd_transport {W : Type} [TopologicalSpace W] [SimplyConnectedSpace W] (σ : C(W, Z))
    (w : W) (k : ℕ) (u : Chains R W k) (c : F.obj ⟨σ w⟩) :
    sd F k (transport F σ w k u c) = transport F σ w k (subdivide R k u) c := by
  refine LinearMap.congr_fun (show (sd F k).comp ((transport F σ w k).flip c) =
    ((transport F σ w k).flip c).comp (subdivide R k) from Chains.hom_ext fun τ => ?_) u
  change sd F k (transport F σ w k (generator τ) c) =
    transport F σ w k (subdivide R k (generator τ)) c
  rw [transport_generator, sd, lift_single, subdivide_generator,
    transport_push F σ w τ (vertex 0)]

theorem htp_transport {W : Type} [TopologicalSpace W] [SimplyConnectedSpace W] (σ : C(W, Z))
    (w : W) (k : ℕ) (u : Chains R W k) (c : F.obj ⟨σ w⟩) :
    htp F k (transport F σ w k u c) = transport F σ w (k+1) (homotopyOp R k u) c := by
  refine LinearMap.congr_fun (show (htp F k).comp ((transport F σ w k).flip c) =
    ((transport F σ w (k+1)).flip c).comp (homotopyOp R k) from Chains.hom_ext fun τ => ?_) u
  change htp F k (transport F σ w k (generator τ) c) =
    transport F σ w (k+1) (homotopyOp R k (generator τ)) c
  rw [transport_generator, htp, lift_single, homotopyOp_generator,
    transport_push F σ w τ (vertex 0)]

theorem d_sd (n : ℕ) (x : Chain F (n+1)) : d F n (sd F (n+1) x) = sd F n (d F n x) := by
  refine LinearMap.congr_fun (show (d F n).comp (sd F (n+1)) = (sd F n).comp (d F n) from
    DFinsupp.lhom_ext fun σ c => ?_) x
  change d F n (sd F (n+1) (single F σ c)) = sd F n (d F n (single F σ c))
  rw [← transport_id F σ c, sd_transport, d_transport, d_transport, sd_transport,
    show boundary R n (subdivide R (n+1) (generator (ContinuousMap.id (Simplex (n+1))))) =
      subdivide R n (boundary R n (generator (ContinuousMap.id (Simplex (n+1))))) from
      ((BarycentricSubdivision.chainMap R).comm n _).symm]

theorem sub_sd_zero (x : Chain F 0) : x - sd F 0 x = d F 0 (htp F 0 x) := by
  refine LinearMap.congr_fun (show LinearMap.id - sd F 0 = (d F 0).comp (htp F 0) from
    DFinsupp.lhom_ext fun σ c => ?_) x
  change single F σ c - sd F 0 (single F σ c) = d F 0 (htp F 0 (single F σ c))
  rw [← transport_id F σ c, sd_transport, htp_transport, d_transport, ← LinearMap.sub_apply,
    ← map_sub, homotopy_zero]

theorem sub_sd_succ (n : ℕ) (x : Chain F (n+1)) :
    x - sd F (n+1) x = d F (n+1) (htp F (n+1) x) + htp F n (d F n x) := by
  refine LinearMap.congr_fun (show LinearMap.id - sd F (n+1) =
    (d F (n+1)).comp (htp F (n+1)) + (htp F n).comp (d F n) from
      DFinsupp.lhom_ext fun σ c => ?_) x
  change single F σ c - sd F (n+1) (single F σ c) =
    d F (n+1) (htp F (n+1) (single F σ c)) + htp F n (d F n (single F σ c))
  have h := congrArg (fun u => transport F σ (vertex 0) (n+1) u c)
    (homotopy_succ R (generator (ContinuousMap.id (Simplex (n+1)))))
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at h
  rw [← transport_id F σ c, sd_transport, htp_transport, d_transport, d_transport, htp_transport]
  exact h

def iterHtp (n k : ℕ) : Chain F n →ₗ[R] Chain F (n+1) :=
  ∑ j ∈ Finset.range k, (htp F n).comp (sd F n ^ j)

theorem iterHtp_succ (n k : ℕ) (x : Chain F n) :
    iterHtp F n (k+1) x = iterHtp F n k x + htp F n ((sd F n ^ k) x) := by
  rw [iterHtp, iterHtp, Finset.sum_range_succ]
  rfl

theorem sd_pow_succ (n k : ℕ) (x : Chain F n) : (sd F n ^ (k+1)) x = sd F n ((sd F n ^ k) x) := by
  rw [pow_succ']
  rfl

theorem d_sd_pow (n k : ℕ) (x : Chain F (n+1)) :
    d F n ((sd F (n+1) ^ k) x) = (sd F n ^ k) (d F n x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sd_pow_succ, sd_pow_succ, d_sd, ih]

theorem sub_sd_pow_zero (k : ℕ) (x : Chain F 0) :
    x - (sd F 0 ^ k) x = d F 0 (iterHtp F 0 k x) := by
  induction k with
  | zero => simp [iterHtp]
  | succ k ih =>
    rw [iterHtp_succ, map_add, ← ih, ← sub_sd_zero, sd_pow_succ]
    abel

theorem sub_sd_pow_succ (n k : ℕ) (x : Chain F (n+1)) :
    x - (sd F (n+1) ^ k) x = d F (n+1) (iterHtp F (n+1) k x) + iterHtp F n k (d F n x) := by
  induction k with
  | zero => simp [iterHtp]
  | succ k ih =>
    have h := sub_sd_succ F n ((sd F (n+1) ^ k) x)
    rw [d_sd_pow, ← sd_pow_succ] at h
    rw [iterHtp_succ, iterHtp_succ, map_add, add_add_add_comm, ← ih, ← h]
    abel

theorem sd_pow_mem {𝒜 : Set (Set Z)} {n : ℕ} (k : ℕ) {x : Chain F n}
    (hx : x ∈ suppChains F 𝒜 n) : (sd F n ^ k) x ∈ suppChains F 𝒜 n := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [sd_pow_succ]
    exact lift_mem F _ ih

theorem iterHtp_mem {𝒜 : Set (Set Z)} {n : ℕ} (k : ℕ) {x : Chain F n}
    (hx : x ∈ suppChains F 𝒜 n) : iterHtp F n k x ∈ suppChains F 𝒜 (n+1) := by
  rw [iterHtp, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun j _ => lift_mem F _ (sd_pow_mem F j hx)

theorem sd_pow_transport {p : ℕ} (σ : C(Simplex p, Z)) (k n : ℕ) (u : Chains R (Simplex p) n)
    (c : F.obj ⟨σ (vertex 0)⟩) :
    (sd F n ^ k) (transport F σ (vertex 0) n u c) =
      transport F σ (vertex 0) n (BarycentricSubdivision.iterate R k n u) c := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sd_pow_succ, ih, sd_transport, BarycentricSubdivision.iterate_succ]

theorem eventually_small (B : Set Z) {O O' : Set Z} (hO : IsOpen O) (hO' : IsOpen O') {n : ℕ}
    {x : Chain F n} (hx : x ∈ suppChains F {B ∩ (O ∪ O')} n) :
    ∀ᶠ k in atTop, (sd F n ^ k) x ∈ suppChains F ({B ∩ O} ∪ {B ∩ O'}) n := by
  let M : Submodule R (Chain F n) :=
    { carrier := {x | ∀ᶠ k in atTop, (sd F n ^ k) x ∈ suppChains F ({B ∩ O} ∪ {B ∩ O'}) n}
      zero_mem' := by simp
      add_mem' := fun a b => by
        filter_upwards [a, b] with k u v
        rw [map_add]
        exact add_mem u v
      smul_mem' := fun r _ a => by
        filter_upwards [a] with k u
        rw [map_smul]
        exact Submodule.smul_mem _ r u }
  refine suppChains_le F (M := M) (fun σ ⟨X, hX, hσ⟩ c => ?_) hx
  rw [mem_singleton_iff] at hX
  subst hX
  have hB : ∀ t, σ t ∈ B := fun t => (hσ ⟨t, rfl⟩).1
  have h : generator (R := R) (ContinuousMap.id (Simplex n)) ∈
      Excision.unionChains R (σ ⁻¹' O) (σ ⁻¹' O') n :=
    generator_mem_supported fun t => (hσ ⟨t, rfl⟩).2
  have he := Excision.eventually_mem_smallChains R (hO.preimage σ.continuous)
    (hO'.preimage σ.continuous) _ h
  change ∀ᶠ k in atTop, (sd F n ^ k) (single F σ c) ∈ _
  filter_upwards [he] with k hk
  rw [← transport_id F σ c, sd_pow_transport]
  rw [Excision.smallChains_eq_supported] at hk
  refine transport_mem F σ _ n (fun τ hτ => ?_) hk c
  rcases hτ with hτ | hτ
  · exact ⟨B ∩ O, Or.inl rfl, range_subset_iff.mpr fun t => ⟨hB _, hτ t⟩⟩
  · exact ⟨B ∩ O', Or.inr rfl, range_subset_iff.mpr fun t => ⟨hB _, hτ t⟩⟩

theorem quasiIso_open_pair (B : Set Z) {O O' : Set Z} (hO : IsOpen O) (hO' : IsOpen O')
    (h : supp F ({B ∩ O} ∪ {B ∩ O'}) ≤ supp F {B ∩ (O ∪ O')}) :
    (Subcomplex.inclusionOfLE h).QuasiIso := by
  refine Subcomplex.quasiIso_inclusion h fun n (x : Chain F n) hx hc => ?_
  obtain ⟨k, hk⟩ := (eventually_small F B hO hO' hx).exists
  refine ⟨iterHtp F n k x, iterHtp_mem F k hx, ?_⟩
  cases n with
  | zero =>
    change x - d F 0 (iterHtp F 0 k x) ∈ suppChains F _ 0
    rw [← sub_sd_pow_zero, sub_sub_cancel]
    exact hk
  | succ n =>
    have hd : d F n x ∈ suppChains F ({B ∩ O} ∪ {B ∩ O'}) n :=
      (Subcomplex.projection_mem_cycles _).mp hc
    change x - d F (n+1) (iterHtp F (n+1) k x) ∈ suppChains F _ (n+1)
    have e : x - d F (n+1) (iterHtp F (n+1) k x) =
        (sd F (n+1) ^ k) x + iterHtp F n k (d F n x) := by
      have h := sub_sd_pow_succ F n k x
      rw [sub_eq_iff_eq_add] at h
      conv_lhs => arg 1; rw [h]
      abel
    rw [e]
    exact add_mem hk (iterHtp_mem F k hd)

def coefficientCast {n : ℕ} {G : C(unitInterval × Simplex n, Z)} {σ : C(Simplex n, Z)}
    (h : G.comp (Prism.slice 1 n) = σ) (a : Simplex n) : F.obj ⟨σ a⟩ →ₗ[R] F.obj ⟨G (1, a)⟩ :=
  (F.map (eqToHom (congrArg FundamentalGroupoid.mk (DFunLike.congr_fun h a).symm))).hom

theorem coefficientCast_rfl {n : ℕ} (G : C(unitInterval × Simplex n, Z)) (a : Simplex n)
    (c : F.obj ⟨(G.comp (Prism.slice 1 n)) a⟩) : coefficientCast F rfl a c = c := by
  change (F.map (𝟙 (FundamentalGroupoid.mk (G (1, a))))).hom c = c
  rw [CategoryTheory.Functor.map_id]
  rfl

theorem single_slice_one {n : ℕ} {G : C(unitInterval × Simplex n, Z)} {σ : C(Simplex n, Z)}
    (h : G.comp (Prism.slice 1 n) = σ) (c : F.obj ⟨σ (vertex 0)⟩) :
    transport F G (1, vertex 0) n (generator (Prism.slice 1 n))
      (coefficientCast F h (vertex 0) c) = single F σ c := by
  subst h
  rw [coefficientCast_rfl]
  exact (transport_generator F G (1, vertex 0) n (Prism.slice 1 n) c).trans
    (congrArg _ (tr_self F G _ c))

theorem tr_coefficientCast {n : ℕ} {G : C(unitInterval × Simplex n, Z)} {σ : C(Simplex n, Z)}
    (h : G.comp (Prism.slice 1 n) = σ) (a b : Simplex n) (c : F.obj ⟨σ a⟩) :
    tr F G (1, a) (1, b) (coefficientCast F h a c) = coefficientCast F h b (tr F σ a b c) := by
  subst h
  rw [coefficientCast_rfl, coefficientCast_rfl, tr_comp]
  rfl

theorem single_slice_zero {n : ℕ} {G : C(unitInterval × Simplex n, Z)} {σ : C(Simplex n, Z)}
    (hG : G = σ.comp ContinuousMap.snd) (h : G.comp (Prism.slice 1 n) = σ)
    (c : F.obj ⟨σ (vertex 0)⟩) :
    transport F G (1, vertex 0) n (generator (Prism.slice 0 n))
      (coefficientCast F h (vertex 0) c) = single F σ c := by
  subst hG
  rw [transport_generator]
  change single F σ (tr F (σ.comp ContinuousMap.snd) (1, vertex 0) (0, vertex 0)
    (coefficientCast F h (vertex 0) c)) = single F σ c
  have hc : coefficientCast F h (vertex 0) c = c := by
    exact coefficientCast_rfl F (σ.comp ContinuousMap.snd) (vertex 0) c
  rw [hc]
  exact congrArg (single F σ)
    ((tr_comp F σ ContinuousMap.snd (1, vertex 0) (0, vertex 0) c).trans
      (tr_self F σ (vertex 0) c))

instance (n : ℕ) : SimplyConnectedSpace (Prism.prism.X n) :=
  inferInstanceAs (SimplyConnectedSpace (unitInterval × Simplex n))

def prismCoface {n : ℕ} (i : Fin (n+2)) :
    C(unitInterval × Simplex n, unitInterval × Simplex (n+1)) :=
  Prism.prism.coface i

def prismUniversal (n : ℕ) : Chains R (unitInterval × Simplex n) (n+1) :=
  Prism.contractions.homotopyChains (Prism.sliceChains R 0) (Prism.sliceChains R 1) n

theorem boundary_prismUniversal_zero :
    boundary R 0 (prismUniversal (R := R) 0) =
      generator (Prism.slice 0 0) - generator (Prism.slice 1 0) :=
  Prism.contractions.boundary_homotopyChains_zero _ _
    (by rw [Prism.augment_slice, Prism.augment_slice])

theorem boundary_prismUniversal_succ (n : ℕ) :
    boundary R (n+1) (prismUniversal (R := R) (n+1)) =
      generator (Prism.slice 0 (n+1)) - generator (Prism.slice 1 (n+1)) -
        ∑ i : Fin (n+2), (-1 : R)^i.val •
          push R (prismCoface i) (n+1) (prismUniversal n) := by
  refine (Prism.contractions.boundary_homotopyChains_succ _ _
    (by rw [Prism.augment_slice, Prism.augment_slice]) n).trans ?_
  rw [CosemisimplicialSpace.coboundary_apply]
  rfl

theorem quasiIso_retract {A U : Set Z} (hAU : A ⊆ U) (H : C(unitInterval × U, Z))
    (h₁ : ∀ u, H (1, u) = u.1) (h₀ : ∀ u, H (0, u) ∈ A) (hU : ∀ t u, H (t, u) ∈ U)
    (hA : ∀ t (u : U), u.1 ∈ A → H (t, u) = u.1) (h : supp F {A} ≤ supp F {U}) :
    (Subcomplex.inclusionOfLE h).QuasiIso := by
  have hrange : ∀ {X : Set Z} {n : ℕ} {σ : C(Simplex n, Z)}, Mem {X} σ → ∀ x, σ x ∈ X :=
    fun ⟨Y, hY, hr⟩ x => (mem_singleton_iff.mp hY) ▸ hr ⟨x, rfl⟩
  let G : ∀ {n : ℕ} (σ : C(Simplex n, Z)), (∀ x, σ x ∈ U) → C(unitInterval × Simplex n, Z) :=
    fun σ hσ => H.comp ((ContinuousMap.id unitInterval).prodMap
      ⟨fun x => ⟨σ x, hσ x⟩, σ.continuous.subtype_mk _⟩)
  have hG : ∀ {n : ℕ} (σ : C(Simplex n, Z)) (hσ : ∀ x, σ x ∈ U),
      (G σ hσ).comp (Prism.slice 1 n) = σ := fun σ hσ =>
    ContinuousMap.ext fun x => h₁ ⟨σ x, hσ x⟩
  let part : ∀ (n k : ℕ), Chains R (unitInterval × Simplex n) k → Chain F n →ₗ[R] Chain F k :=
    fun n k u => DFinsupp.lsum ℕ fun σ => if hσ : ∀ x, σ x ∈ U then
      (transport F (G σ hσ) (1, vertex 0) k u).comp (coefficientCast F (hG σ hσ) (vertex 0))
    else 0
  have part_single : ∀ (n k : ℕ) (u : Chains R (unitInterval × Simplex n) k) (σ : C(Simplex n, Z))
      (hσ : ∀ x, σ x ∈ U) (c : F.obj ⟨σ (vertex 0)⟩), part n k u (single F σ c) =
        transport F (G σ hσ) (1, vertex 0) k u (coefficientCast F (hG σ hσ) (vertex 0) c) := by
    intro n k u σ hσ c
    refine (DFinsupp.lsum_single ..).trans ?_
    rw [dite_eq_left hσ]
    rfl
  let r : ∀ n, Chain F n →ₗ[R] Chain F n := fun n => part n n (generator (Prism.slice 0 n))
  let k : ∀ n, Chain F n →ₗ[R] Chain F (n+1) := fun n => part n (n+1) (prismUniversal n)
  have hk : ∀ n x, x ∈ suppChains F {U} n → k n x ∈ suppChains F {U} (n+1) := by
    intro n x hx
    refine suppChains_le F (M := (suppChains F {U} (n+1)).comap (k n)) (fun σ hσ c => ?_) hx
    change k n (single F σ c) ∈ suppChains F {U} (n+1)
    rw [show k n (single F σ c) = _ from part_single n (n+1) _ σ (hrange hσ) c]
    refine transport_mem F _ _ _ (S := univ) (fun τ _ => ?_) (by simp [supported]) _
    exact ⟨U, rfl, range_subset_iff.mpr fun t => hU _ _⟩
  have hr : ∀ n x, x ∈ suppChains F {U} n → r n x ∈ suppChains F {A} n := by
    intro n x hx
    refine suppChains_le F (M := (suppChains F {A} n).comap (r n)) (fun σ hσ c => ?_) hx
    change r n (single F σ c) ∈ suppChains F {A} n
    rw [show r n (single F σ c) = _ from part_single n n _ σ (hrange hσ) c,
      transport_generator]
    refine single_mem F ?_ _
    exact ⟨A, rfl, range_subset_iff.mpr fun t => h₀ _⟩
  have hz : ∀ x ∈ suppChains F {U} 0, r 0 x - x = d F 0 (k 0 x) := by
    intro x hx
    have := suppChains_le F (M := LinearMap.eqLocus (r 0 - LinearMap.id) ((d F 0).comp (k 0)))
      (fun σ hσ c => ?_) hx
    · exact this
    change r 0 (single F σ c) - single F σ c = d F 0 (k 0 (single F σ c))
    rw [show r 0 (single F σ c) = _ from part_single 0 0 _ σ (hrange hσ) c,
      show k 0 (single F σ c) = _ from part_single 0 1 _ σ (hrange hσ) c, d_transport,
      boundary_prismUniversal_zero, map_sub, LinearMap.sub_apply, single_slice_one F]
  have hs : ∀ n, ∀ x ∈ suppChains F {U} (n+1),
      r (n+1) x - x = d F (n+1) (k (n+1) x) + k n (d F n x) := by
    intro n x hx
    have := suppChains_le F (M := LinearMap.eqLocus (r (n+1) - LinearMap.id)
      ((d F (n+1)).comp (k (n+1)) + (k n).comp (d F n))) (fun σ hσ c => ?_) hx
    · exact this
    change r (n+1) (single F σ c) - single F σ c =
      d F (n+1) (k (n+1) (single F σ c)) + k n (d F n (single F σ c))
    have hσ' := hrange hσ
    have e : k n (d F n (single F σ c)) = ∑ i : Fin (n+2), (-1 : R)^i.val •
        transport F (G σ hσ') (1, vertex 0) (n+1)
          (push R (prismCoface i) (n+1) (prismUniversal n))
          (coefficientCast F (hG σ hσ') (vertex 0) c) := by
      rw [d_single_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      refine congrArg _ ?_
      rw [show k n _ = _ from part_single n (n+1) _ (σ.comp (facet i)) (fun x => hσ' _) _,
        transport_push F (G σ hσ') (1, vertex 0) (prismCoface i) (1, vertex 0)]
      change _ = transport F (G (σ.comp (facet i)) fun x => hσ' _) (1, vertex 0) (n+1)
        (prismUniversal n) (tr F (G σ hσ') (1, vertex 0) (1, facet i (vertex 0))
          (coefficientCast F (hG σ hσ') (vertex 0) c))
      rw [tr_coefficientCast F]
      rfl
    rw [show r (n+1) (single F σ c) = _ from part_single (n+1) (n+1) _ σ hσ' c,
      show k (n+1) (single F σ c) = _ from part_single (n+1) (n+2) _ σ hσ' c, d_transport,
      boundary_prismUniversal_succ, e, map_sub, map_sub, LinearMap.sub_apply,
      LinearMap.sub_apply, single_slice_one F, map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply]
    abel
  have hcomm : ∀ n x, x ∈ suppChains F {U} (n+1) → r n (d F n x) = d F n (r (n+1) x) := by
    intro n x hx
    have hdx : d F n x ∈ suppChains F {U} n := (supp F {U}).d_mem hx
    have a := congrArg (d F n) (hs n x hx)
    rw [map_sub, map_add, d_sq, zero_add] at a
    have b : r n (d F n x) - d F n x = d F n (k n (d F n x)) := by
      cases n with
      | zero => exact hz _ hdx
      | succ n =>
        have := hs n _ hdx
        rw [d_sq, map_zero, add_zero] at this
        exact this
    rw [← b] at a
    exact (sub_left_inj.mp a).symm
  let ρ : ChainMap (supp F {U}).complex (supp F {A}).complex :=
    ⟨fun n => LinearMap.restrict (p := suppChains F {U} n) (q := suppChains F {A} n) (r n) (hr n),
      fun n x => Subtype.ext (hcomm n x.1 x.2)⟩
  have hρ : ρ.comp (Subcomplex.inclusionOfLE h) = ChainMap.id (supp F {A}).complex := by
    refine ChainMap.ext (funext fun n => LinearMap.ext fun x => Subtype.ext ?_)
    have := suppChains_le F (𝒜 := {A}) (M := LinearMap.eqLocus (r n) LinearMap.id)
      (fun σ hσ c => ?_) x.2
    · exact this
    have hσA := hrange hσ
    change r n (single F σ c) = single F σ c
    rw [show r n (single F σ c) = _ from part_single n n _ σ (fun x => hAU (hσA x)) c]
    exact single_slice_zero F (ContinuousMap.ext fun z => hA z.1 ⟨σ z.2, _⟩ (hσA z.2)) _ c
  have htpy : ChainMap.Homotopy ((Subcomplex.inclusionOfLE h).comp ρ)
      (ChainMap.id (supp F {U}).complex) :=
    { h := fun n => LinearMap.restrict (p := suppChains F {U} n) (q := suppChains F {U} (n+1))
        (k n) (hk n)
      comm_zero := fun x => Subtype.ext (hz x.1 x.2)
      comm_succ := fun n x => Subtype.ext (hs n x.1 x.2) }
  intro n
  have a := congrArg (fun φ => ChainMap.homologyMap φ n) hρ
  have b := ChainMap.homologyMap_eq_of_homotopy _ _ htpy n
  simp only [ChainMap.homologyMap_comp, ChainMap.homologyMap_id] at a b
  exact ⟨LeftInverse.injective (g := ρ.homologyMap n) fun x => LinearMap.congr_fun a x,
    RightInverse.surjective (g := ρ.homologyMap n) fun x => LinearMap.congr_fun b x⟩

variable {ι : Type}

theorem quasiIso_images [DecidableEq ι] (s : Finset ι) (A U : ι → Set Z) (hA : ∀ i, A i ⊆ U i)
    (q : ∀ J ⊆ s, J.Nonempty → ∀ h : supp F {⋂ i ∈ J, A i} ≤ supp F {⋂ i ∈ J, U i},
      (Subcomplex.inclusionOfLE h).QuasiIso)
    (h : supp F (A '' s) ≤ supp F (U '' s)) : (Subcomplex.inclusionOfLE h).QuasiIso := by
  induction s using Finset.induction generalizing A U with
  | empty =>
    have e : supp F (U '' ((∅ : Finset ι) : Set ι)) = supp F (A '' ((∅ : Finset ι) : Set ι)) := by
      simp
    exact ClosedCover.quasiIso_inclusionOfLE_congr R rfl e h le_rfl
      ((Subcomplex.inclusionOfLE le_rfl).quasiIso_of_bijective fun n =>
        ⟨fun _ _ e => Subtype.ext (congrArg Subtype.val e :), fun x => ⟨x, Subtype.ext rfl⟩⟩)
  | @insert a s _ ih =>
    have mono : ∀ {B C : ι → Set Z}, (∀ i, B i ⊆ C i) → supp F (B '' s) ≤ supp F (C '' s) :=
      fun hBC => supp_mono F fun _ ⟨i, hi, e⟩ => ⟨_, ⟨i, hi, rfl⟩, e ▸ hBC i⟩
    have one : ∀ {X Y : Set Z}, X ⊆ Y → supp F {X} ≤ supp F {Y} := fun hXY =>
      supp_mono F fun _ e => ⟨_, rfl, (mem_singleton_iff.mp e) ▸ hXY⟩
    have hAa : ∀ i, A i ∩ A a ⊆ U i ∩ U a := fun i => inter_subset_inter (hA i) (hA a)
    have qa := ih A U hA (fun unitInterval hI hne => q unitInterval (hI.trans (Finset.subset_insert _ _)) hne) (mono hA)
    have qb : (Subcomplex.inclusionOfLE (one (hA a))).QuasiIso := by
      have e : ∀ B : ι → Set Z, supp F {B a} = supp F {⋂ i ∈ ({a} : Finset ι), B i} := fun B => by
        rw [Finset.set_biInter_singleton]
      exact ClosedCover.quasiIso_inclusionOfLE_congr R (e A) (e U) _
        (one (iInter₂_mono fun i _ => hA i))
        (q {a} (by simp) (Finset.singleton_nonempty a) _)
    have qab : (Subcomplex.inclusionOfLE (mono hAa)).QuasiIso := by
      refine ih _ _ hAa (fun J hI hne => ?_) (mono hAa)
      have e : ∀ B : ι → Set Z, supp F {⋂ i ∈ J, B i ∩ B a} = supp F {⋂ i ∈ insert a J, B i} := by
        intro B
        have e' : ⋂ i ∈ J, B i ∩ B a = ⋂ i ∈ insert a J, B i := by
          obtain ⟨j, hj⟩ := hne
          rw [Finset.set_biInter_insert]
          ext x
          simp only [mem_iInter, mem_inter_iff]
          exact ⟨fun hx => ⟨(hx j hj).2, fun i hi => (hx i hi).1⟩,
            fun hx i hi => ⟨hx.2 i hi, hx.1⟩⟩
        rw [e']
      intro h'
      exact ClosedCover.quasiIso_inclusionOfLE_congr R (e A) (e U) h'
        (one (iInter₂_mono fun i _ => hA i))
        (q (insert a J) (Finset.insert_subset_insert _ hI) (Finset.insert_nonempty _ _) _)
    have ei : ∀ B : ι → Set Z, supp F (B '' (insert a s : Finset ι)) =
        supp F (B '' s) ⊔ supp F {B a} := fun B => by
      rw [Finset.coe_insert, image_insert_eq, insert_eq, union_comm, supp_union]
    have ea : ∀ B : ι → Set Z, supp F (B '' s) ⊓ supp F {B a} =
        supp F ((fun i => B i ∩ B a) '' s) := fun B => by
      rw [supp_inter, image2_singleton_right, image_image]
    exact ClosedCover.quasiIso_inclusionOfLE_congr R (ei A) (ei U) h
      (sup_le_sup (mono hA) (one (hA a)))
      (ClosedCover.quasiIso_sup R (mono hA) (one (hA a)) qa qb
        (ClosedCover.quasiIso_inclusionOfLE_congr R (ea A) (ea U) _ (mono hAa) qab))

theorem quasiIso_cover [DecidableEq ι] (s : Finset ι) (B : Set Z) (O : ι → Set Z)
    (hO : ∀ i, IsOpen (O i))
    (h : supp F ((fun i => B ∩ O i) '' s) ≤ supp F {B ∩ ⋃ i ∈ s, O i}) :
    (Subcomplex.inclusionOfLE h).QuasiIso := by
  have one : ∀ {X Y : Set Z}, X ⊆ Y → supp F {X} ≤ supp F {Y} := fun hXY =>
    supp_mono F fun _ e => ⟨_, rfl, (mem_singleton_iff.mp e) ▸ hXY⟩
  have le : ∀ (t : Finset ι) (P : ι → Set Z),
      supp F ((fun i => B ∩ P i) '' t) ≤ supp F {B ∩ ⋃ i ∈ t, P i} := fun t P =>
    supp_mono F fun _ ⟨i, hi, e⟩ => ⟨_, rfl, e ▸ inter_subset_inter_right B
      (subset_biUnion_of_mem (u := P) hi)⟩
  have qid : ∀ 𝒜 : Set (Set Z), (Subcomplex.inclusionOfLE (le_refl (supp F 𝒜))).QuasiIso :=
    fun _ => (Subcomplex.inclusionOfLE le_rfl).quasiIso_of_bijective fun n =>
      ⟨fun _ _ e => Subtype.ext (congrArg Subtype.val e :), fun x => ⟨x, Subtype.ext rfl⟩⟩
  induction s using Finset.induction generalizing O with
  | empty =>
    have e : supp F {B ∩ ⋃ i ∈ (∅ : Finset ι), O i} =
        supp F ((fun i => B ∩ O i) '' ((∅ : Finset ι) : Set ι)) := by
      refine le_antisymm (fun n x hx σ _ => hx σ fun ⟨X, hX, hr⟩ => ?_)
        (supp_mono F fun X hX => by simp at hX)
      rw [mem_singleton_iff] at hX
      have := (hX ▸ hr) ⟨vertex 0, rfl⟩
      simp at this
    exact ClosedCover.quasiIso_inclusionOfLE_congr R rfl e h le_rfl (qid _)
  | @insert a s _ ih =>
    let V := ⋃ i ∈ s, O i
    have hV : IsOpen V := isOpen_biUnion fun i _ => hO i
    have eab : supp F {B ∩ V} ⊓ supp F {B ∩ O a} = supp F {B ∩ ⋃ i ∈ s, O i ∩ O a} := by
      rw [supp_inter, image2_singleton, ← inter_inter_distrib_left, iUnion₂_inter]
    have eab' : supp F ((fun i => B ∩ O i) '' s) ⊓ supp F {B ∩ O a} =
        supp F ((fun i => B ∩ (O i ∩ O a)) '' s) := by
      rw [supp_inter, image2_singleton_right, image_image]
      simp only [← inter_inter_distrib_left]
    have qab := ClosedCover.quasiIso_inclusionOfLE_congr R eab' eab
      (inf_le_inf (le s O) le_rfl) (le s fun i => O i ∩ O a)
      (ih (fun i => O i ∩ O a) (fun i => (hO i).inter (hO a)) (le s fun i => O i ∩ O a))
    have q₁ := ClosedCover.quasiIso_sup R (le s O) le_rfl (ih O hO (le s O)) (qid _) qab
    have hp : supp F ({B ∩ V} ∪ {B ∩ O a}) ≤ supp F {B ∩ (V ∪ O a)} :=
      supp_mono F fun X hX => ⟨_, rfl, by
        rcases hX with rfl | rfl
        · exact inter_subset_inter_right B subset_union_left
        · exact inter_subset_inter_right B subset_union_right⟩
    have q₂ := ClosedCover.quasiIso_inclusionOfLE_congr R (supp_union F _ _).symm rfl
      ((supp_union F _ _).ge.trans hp) hp (quasiIso_open_pair F B hV (hO a) hp)
    have q := ChainMap.quasiIso_comp _ _ q₁ q₂
    have ei : supp F ((fun i => B ∩ O i) '' (insert a s : Finset ι)) =
        supp F ((fun i => B ∩ O i) '' s) ⊔ supp F {B ∩ O a} := by
      rw [Finset.coe_insert, image_insert_eq, insert_eq, union_comm, supp_union]
    have e : supp F {B ∩ ⋃ i ∈ insert a s, O i} = supp F {B ∩ (V ∪ O a)} := by
      rw [Finset.set_biUnion_insert, union_comm]
    exact ClosedCover.quasiIso_inclusionOfLE_congr R ei e h
      ((sup_le_sup (le s O) le_rfl).trans ((supp_union F _ _).ge.trans hp)) q

end Novikov.LocalChains
