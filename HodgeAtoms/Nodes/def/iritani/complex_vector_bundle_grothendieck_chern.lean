module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.Defs
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import SymplecticGeometry.Topology.VectorBundle.ProjectiveBundle.Tautological
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Models
public import TauCeti.CategoryTheory.Discrete.Basic
public import TauCeti.GroupTheory.Finiteness
public import TauCeti.RingTheory.GradedAlgebra.FiniteType
import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern.leray_hirsch_directed_open_union
import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern.projectivization_hyperplane_power_coefficients
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring.api
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.naturality
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_naturality
import SymplecticGeometry.Topology.VectorBundle.Complex.ChernClass.Basic
import SymplecticGeometry.Topology.ComplexProjectiveSpace.Cohomology
import SymplecticGeometry.Topology.ComplexProjectiveSpace.Homeomorph
import SymplecticGeometry.Topology.Category.TopCat.Trivialization
import SymplecticGeometry.AlgebraicTopology.Cohomology.LerayHirsch.Bundle
import SymplecticGeometry.LinearAlgebra.LinearIndependent
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp
import TauCeti.CategoryTheory.Linear.Int
import TauCeti.Algebra.DirectSum.Pow
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient

public noncomputable section

open Bundle CategoryTheory
open scoped BigOperators Classical

namespace HodgeAtoms

open MonoidalCategory AlgebraicTopology
open scoped DirectSum

/-- Write the degree-`2r` Leray–Hirsch expansion with coefficients in order of
increasing degree on the base. The index `j` corresponds to the power `r - (j+1)`. -/
theorem chernExpansion {k : Type} [CommRing k] {X B : TopCat.{0}}
    (f : X ⟶ B) (r : ℕ)
    (u : X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) 2) :
    let H (Y : TopCat.{0}) (n : ℕ) : Type :=
      Y.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n
    let p : ⨁ n, H X n := DirectSum.of (H X) 2 u
    let pull : (⨁ n, H B n) →+ (⨁ n, H X n) := DirectSum.map (fun n =>
      (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
        (M := ModuleCat.of k k) f n).hom.toAddMonoidHom)
    let I (d : ℕ) := {i : Fin r // 2 * i.val = d}
    let e (d : ℕ) (i : I d) := (p ^ i.val.val) d
    Function.Bijective (TopCat.lerayHirsch (k := k) f (2 * r) e) →
      ∃! a : (j : Fin r) → H B (2 * j.succ.val),
        ∑ j : Fin r, pull (DirectSum.of (H B) (2 * j.succ.val) (a j)) * p ^ (r - j.succ.val) =
          -(p ^ r) := by
  intro H p pull I e h
  let J := Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = 2 * r}, I pq.val.1
  let M (i : J) := H B i.1.val.2
  let t (j : Fin r) : J :=
    ⟨⟨(2 * (r - j.succ.val), 2 * j.succ.val), by
        dsimp only
        rw [← Nat.mul_add, Nat.sub_add_cancel (show j.succ.val ≤ r from j.isLt)]⟩,
      ⟨j.rev, rfl⟩⟩
  have ht : Function.Bijective t := by
    constructor
    · intro j l heq
      have he := congrArg (fun i : J => i.1.val.2) heq
      dsimp [t] at he
      omega
    · rintro ⟨⟨⟨d, q⟩, hdq⟩, ⟨i, hi⟩⟩
      change d + q = 2 * r at hdq
      change 2 * i.val = d at hi
      obtain ⟨j, rfl⟩ : ∃ j : Fin r, j.rev = i := ⟨i.rev, i.rev_rev⟩
      subst d
      have hq : q = 2 * j.succ.val := by
        apply Nat.add_left_cancel (n := 2 * j.rev.val)
        rw [hdq, Fin.val_rev, Fin.val_succ, ← Nat.mul_add, Nat.sub_add_cancel j.isLt]
      subst q
      exact ⟨j, rfl⟩
  let pack (a : ∀ j, M (t j)) : ⨁ i, M i :=
    ∑ j : Fin r, DirectSum.lof k J M (t j) (a j)
  have hp (a : ∀ j, M (t j)) (j : Fin r) : pack a (t j) = a j := by
    unfold pack
    rw [DirectSum.sum_apply, Finset.sum_eq_single j, DirectSum.lof_apply]
    · intro l _ hne
      rw [DirectSum.lof_eq_of]
      exact DirectSum.of_eq_of_ne _ _ _ (fun he => hne (ht.1 he.symm))
    · simp
  have hb : Function.Bijective pack := by
    constructor
    · intro a b he
      funext j
      rw [← hp a j, he, hp]
    · intro x
      refine ⟨fun j => x (t j), DirectSum.ext fun i => ?_⟩
      obtain ⟨j, rfl⟩ := ht.2 i
      exact hp _ j
  have pow (i : ℕ) : p ^ i = DirectSum.of (H X) (2 * i) ((p ^ i) (2 * i)) := by
    have hi : i • (2 : ℕ) = 2 * i := (smul_eq_mul i (2 : ℕ)).trans (mul_comm i 2)
    have hpow := DirectSum.of_pow_eq_of_apply (A := H X) (i := 2) u i
    rw [hi] at hpow
    exact hpow
  have cup {q d n : ℕ} (hqd : q + d = n) (a : H X q) (b : H X d) :
      DirectSum.of (H X) n (X.singularCup k (λ_ _).inv (λ_ _).hom q d n hqd a b) =
        DirectSum.of (H X) q a * DirectSum.of (H X) d b := by
    subst n
    rw [DirectSum.of_mul_of, singularCohomology_gMul_eq]
  let L := TopCat.lerayHirsch (k := k) f (2 * r) e
  have term (j : Fin r) (a : M (t j)) :
      DirectSum.of (H X) (2 * r) (L (DirectSum.lof k J M (t j) a)) =
        pull (DirectSum.of (H B) (2 * j.succ.val) a) * p ^ (r - j.succ.val) := by
    have hj := TopCat.lerayHirsch_lof (k := k) f (2 * r) e
      (2 * (r - j.succ.val)) (2 * j.succ.val) (t j).1.property (t j).2 a
    refine (congrArg (DirectSum.of (H X) (2 * r)) hj).trans ?_
    refine (cup (q := 2 * j.succ.val) (d := 2 * (r - j.succ.val))
      (by rw [add_comm]; exact (t j).1.property)
      ((TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
        (M := ModuleCat.of k k) f (2 * j.succ.val)).hom a) (e _ (t j).2)).trans ?_
    unfold pull
    rw [DirectSum.map_of]
    exact congrArg (fun z => DirectSum.of (H X) (2 * j.succ.val)
      ((TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
        (M := ModuleCat.of k k) f (2 * j.succ.val)).hom a) * z) (pow (r - j.succ.val)).symm
  have eq (a : ∀ j, M (t j)) :
      (∑ j : Fin r, pull (DirectSum.of (H B) (2 * j.succ.val) (a j)) * p ^ (r - j.succ.val)) =
        -(p ^ r) ↔ L (pack a) = -((p ^ r) (2 * r)) := by
    rw [← (DirectSum.of_injective (β := H X) (2 * r)).eq_iff, map_neg,
      ← pow r]
    unfold pack
    rw [map_sum, map_sum]
    simp only [term]
  have bij : Function.Bijective (L ∘ pack) := h.comp hb
  obtain ⟨a, ha⟩ := bij.2 (-((p ^ r) (2 * r)))
  exact ⟨a, (eq a).2 ha, fun b h' => bij.1 (((eq b).1 h').trans ha.symm)⟩

/-- An equality of lifted integral classes after pullback is unchanged when
the integer linear structure is read as the module category's own structure. -/
private theorem chernIntegralTransport {X Y : TopCat.{0}} (g : X ⟶ Y) (n : ℕ)
    (a : Y.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n)
    (b : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n)
    (hab : TopCat.singularCohomologyMap g n a = b) :
    @TopCat.singularCohomologyMap _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _
      ModuleCat.instLinear (ModuleCat.of ℤ (ULift.{0} ℤ)) X Y g n a = b := by
  -- The integral Chern class uses the preadditive linear structure. The change
  -- of coefficients is polymorphic in the source ring and uses ModuleCat's.
  let U := ModuleCat.of ℤ (ULift.{0} ℤ)
  have transport (L : Linear ℤ (ModuleCat.{0} ℤ)) (hL : L = ModuleCat.instLinear)
      (x : @TopCat.singularCohomology _ _ _ _ U ℤ _ L U Y n)
      (y : @TopCat.singularCohomology _ _ _ _ U ℤ _ L U X n)
      (x' : @TopCat.singularCohomology _ _ _ _ U ℤ _ ModuleCat.instLinear U Y n)
      (y' : @TopCat.singularCohomology _ _ _ _ U ℤ _ ModuleCat.instLinear U X n)
      (hx : HEq x x') (hy : HEq y y')
      (h : @TopCat.singularCohomologyMap _ _ _ _ U ℤ _ L U X Y g n x = y) :
      @TopCat.singularCohomologyMap _ _ _ _ U ℤ _ ModuleCat.instLinear U X Y g n x' = y' := by
    subst L
    rw [← eq_of_heq hx, ← eq_of_heq hy]
    exact h
  exact transport Linear.preadditiveIntLinear (Subsingleton.elim _ _)
    a b a b HEq.rfl HEq.rfl hab

/-- Transport of a degree-two class along a coefficient map to the ordinary cohomology ring commutes
with restriction, including restriction to a projective fibre. -/
private theorem chernPullbackTwo {R k : Type} [CommRing R] [CommRing k] (φ : R →+* k)
    {X Y : TopCat.{0}} (g : X ⟶ Y)
    (a : Y.singularCohomology (ModuleCat.of R (ULift.{0} R)) R
      (ModuleCat.of R (ULift.{0} R)) 2)
    (b : X.singularCohomology (ModuleCat.of R (ULift.{0} R)) R
      (ModuleCat.of R (ULift.{0} R)) 2)
    (hab : TopCat.singularCohomologyMap g 2 a = b) :
    let H (Z : TopCat.{0}) (n : ℕ) : Type :=
      Z.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n
    let u (Z : TopCat.{0}) := (HomologicalComplex.homologyFunctor (ModuleCat.{0} k)
      (ComplexShape.up ℕ) 2).mapIso (singularCochainULiftIso k Z).1
    let v (Z : TopCat.{0}) := (singularCoefficientChange φ Z).1.2 2
    ordinaryCohomologyPullback k g.hom (DirectSum.of (H Y) 2 ((u Y).hom.hom ((v Y).hom a))) =
      DirectSum.of (H X) 2 ((u X).hom.hom ((v X).hom b)) := by
  intro H u v
  have hc := ConcreteCategory.congr_hom
    ((singularCoefficientChange_naturality φ g).2 2) a
  have hu := ConcreteCategory.congr_hom ((singularCochainULiftIso_naturality k g).2 2)
    ((v Y).hom a)
  simp only [ModuleCat.comp_apply, ModuleCat.restrictScalars.map_apply] at hc hu
  have he : TopCat.singularCohomologyMap g 2 ((u Y).hom.hom ((v Y).hom a)) =
      (u X).hom.hom ((v X).hom b) :=
    hu.symm.trans (congrArg (u X).hom.hom
      (hc.symm.trans (congrArg (v X).hom hab)))
  change (ordinaryCohomologyPullback k g.hom).toLinearMap
    (DirectSum.of (H Y) 2 ((u Y).hom.hom ((v Y).hom a))) = _
  rw [ordinaryCohomologyPullback_toLinearMap, DirectSum.lmap_of]
  exact congrArg (DirectSum.of (H X) 2) he

/-- Leray–Hirsch for a bundle with finite degreewise bases, using the directed
system of finite unions of its preferred charts. -/
private theorem chernBundleComparison {k : Type} [CommRing k]
    {T D : Type} [TopologicalSpace T] [TopologicalSpace D] {Z : T → Type}
    [TopologicalSpace (TotalSpace D Z)] [∀ x, TopologicalSpace (Z x)] [FiberBundle D Z]
    {I : ℕ → Type} [∀ d, DecidableEq (I d)] [∀ d, Finite (I d)]
    [∀ d, Projective (((singularHomologyFunctor (ModuleCat.{0} k) d).obj
      (𝟙_ (ModuleCat.{0} k))).obj (TopCat.of D))]
    (c : ∀ d, I d → (TopCat.of (TotalSpace D Z)).singularCohomology (ModuleCat.of k k)
      k (ModuleCat.of k k) d)
    (hf : ∀ d, Module.Finite k (((singularHomologyFunctor (ModuleCat.{0} k) d).obj
      (𝟙_ (ModuleCat.{0} k))).obj (TopCat.of D)))
    (hb : ∀ (x : T) (d : ℕ),
      let v := fun i => TopCat.singularCohomologyMap
        (TopCat.ofHom ((trivializationAt D Z x).fiberInclusionMap
          (mem_baseSet_trivializationAt D Z x))) d (c d i)
      LinearIndependent k v ∧ ⊤ ≤ Submodule.span k (Set.range v)) (n : ℕ) :
    Function.Bijective (TopCat.lerayHirsch (k := k)
      (TopCat.ofHom ⟨π D Z, FiberBundle.continuous_proj D Z⟩) n c) := by
  let f : TopCat.of (TotalSpace D Z) ⟶ TopCat.of T :=
    TopCat.ofHom ⟨π D Z, FiberBundle.continuous_proj D Z⟩
  let W (x : T) := (trivializationAt D Z x).baseSet
  let U (s : Finset T) := ⋃ x ∈ s, W x
  have hW (x : T) : IsOpen (W x) := (trivializationAt D Z x).open_baseSet
  have mono : Monotone U := fun _ _ h => Set.biUnion_subset_biUnion_left h
  have dir : Directed (· ⊆ ·) U :=
    fun s t => ⟨s ∪ t, mono Finset.subset_union_left, mono Finset.subset_union_right⟩
  have cover : ⋃ s, U s = Set.univ :=
    Set.iUnion_eq_univ_iff.2 fun x => ⟨{x}, Set.mem_iUnion₂.2
      ⟨x, Finset.mem_singleton_self x, mem_baseSet_trivializationAt D Z x⟩⟩
  refine lerayHirsch_of_directed_open_union (k := k) f c U
    (fun _ => isOpen_biUnion fun x _ => hW x) dir cover ?_ n
  intro s m
  refine TopCat.lerayHirschRestrict_biUnion_bijective (k := k) (F := TopCat.of D) f s
    (W := W) (fun x _ => hW x) m c (fun d _ => hf d) ?_
  intro y _
  let t := trivializationAt D Z y
  refine ⟨t, Set.Subset.rfl, ?_⟩
  intro x hx d _
  let t' := trivializationAt D Z x
  have hx' := mem_baseSet_trivializationAt D Z x
  let φ : TopCat.of D ≅ TopCat.of D := TopCat.isoOfHomeo (t.coordChangeHomeomorph t' hx hx')
  have hφ : TopCat.ofHom (t.fiberInclusionMap hx) =
      φ.hom ≫ TopCat.ofHom (t'.fiberInclusionMap hx') :=
    TopCat.ext (congrFun (t.coe_fiberInclusionMap_eq_comp_coordChange t' hx hx'))
  let L := ((TauCeti.singularCohomologyFunctor (ModuleCat.of k k) k (ModuleCat.of k k) d).mapIso
    φ.op).toLinearEquiv
  rw [← Trivialization.ofHom_fiberInclusionMap (F := TopCat.of D) (p := f), hφ]
  simp only [TopCat.singularCohomologyMap_comp_apply]
  exact (L.linearIndependent_comp_and_top_le_span_iff
    (fun i => TopCat.singularCohomologyMap (TopCat.ofHom (t'.fiberInclusionMap hx')) d
      (c d i))).2 (hb x d)

/-- The fibre has finite homology over any coefficient ring. Its cohomology in
degrees not indexed by the hyperplane powers vanishes. -/
theorem chernFibreGroups
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (k : Type) [CommRing k] {m : ℕ} (hm : Module.finrank ℂ F = m + 1) (d : ℕ) :
    let X := TopCat.of (Projectivization ℂ F)
    Module.Finite k (((singularHomologyFunctor (ModuleCat.{0} k) d).obj
      (ModuleCat.of k k)).obj X) ∧
    (¬ (∃ i : Fin (Module.finrank ℂ F), 2 * i.val = d) →
      Subsingleton (X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) d)) := by
  intro X
  let R := ModuleCat.of k k
  let H := (singularHomologyFunctor (ModuleCat.{0} k) d).obj R
  let A := TopCat.of (TauCeti.ComplexProjectiveSpace m)
  let φ : A ≅ X := TopCat.isoOfHomeo (Projectivization.complexProjectiveSpaceHomeomorph hm)
  by_cases hd : ∃ i : Fin (Module.finrank ℂ F), 2 * i.val = d
  · refine ⟨?_, fun h => (h hd).elim⟩
    obtain ⟨i, rfl⟩ := hd
    have hi : i.val ≤ m := by omega
    exact Module.Finite.equiv
      ((TauCeti.ComplexProjectiveSpace.singularHomologyIso R hi).symm ≪≫
        ((singularHomologyFunctor (ModuleCat.{0} k) (2 * i.val)).obj R).mapIso φ).toLinearEquiv
  have hz : Limits.IsZero (H.obj A) := by
    rcases Nat.even_or_odd d with ⟨j, hj⟩ | hodd
    · apply TauCeti.ComplexProjectiveSpace.isZero_singularHomology_of_lt R
      by_contra h
      exact hd ⟨⟨j, by omega⟩, by dsimp; omega⟩
    · exact TauCeti.ComplexProjectiveSpace.isZero_singularHomology_of_odd R hodd
  have hz' : Limits.IsZero (H.obj X) := hz.of_iso (H.mapIso φ).symm
  have := ModuleCat.subsingleton_of_isZero hz'
  have := Projectivization.projective_singularHomology (V := F) R hm
  refine ⟨Module.Finite.of_finite, fun _ => ⟨fun a b => ?_⟩⟩
  exact (X.singularKronecker_bijective_of_projective_homology R R d).1
    (hz'.eq_of_src _ _)

/-- Grothendieck's projective bundle characterization of the `k`-valued Chern classes of an
arbitrary finite-rank complex topological vector bundle `E → T` over a topological space `T`,
for any commutative coefficient ring `k`: there exist unique classes `c_0 = 1, c_1, …, c_r ∈ H^*(T; k)` with
`c_i ∈ H^{2i}(T; k)` such that `∑_{i=0}^r π^*(c_i) p^{r - i} = 0` in `H^*(ℙ(E); k)`, where
`r = dim_ℂ F` and `p ∈ H^2(ℙ(E); k)` is Tau Ceti's class of the tautological line
`O_{ℙ(E)}(-1)`. Tau Ceti's Euler class is minus the first Chern class of the exponential sequence,
so `p = c_1(O_{ℙ(E)}(1))` and the `c_i` are the standard Chern classes. -/
@[blueprint "complex_vector_bundle_grothendieck_chern"]
theorem complexVectorBundleGrothendieckChern_exists_unique
    (T : Type) [TopologicalSpace T]
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (E : T → Type) [∀ t, AddCommGroup (E t)] [∀ t, Module ℂ (E t)]
    [∀ t, TopologicalSpace (E t)] [TopologicalSpace (Bundle.TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℂ F E]
    (k : Type) [CommRing k] :
    let r := Module.finrank ℂ F
    let P := SymplecticGeometry.Bundle.ProjectiveBundle ℂ F E
    let πTop : TopCat.of P ⟶ TopCat.of T :=
      TopCat.ofHom (SymplecticGeometry.Bundle.ProjectiveBundle.projection ℂ F E)
    let c1TautInt : (TopCat.of P).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 :=
      TauCeti.lineFirstChernClass ℂ
        (SymplecticGeometry.Bundle.ProjectiveBundle.Tautological ℂ F E) (Module.finrank_self ℂ)
    let unliftK := (HomologicalComplex.homologyFunctor (ModuleCat.{0} k)
      (ComplexShape.up ℕ) 2).mapIso (singularCochainULiftIso k (TopCat.of P)).1
    let pK : (TopCat.of P).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) 2 :=
      unliftK.hom.hom
        (((singularCoefficientChange.{0} (Int.castRingHom k) (TopCat.of P)).1.2 2).hom
          c1TautInt)
    let p : OrdinaryCohomologyRing P k :=
      DirectSum.of (fun n : ℕ => ((TopCat.of P).singularCohomology
        (ModuleCat.of k k) k (ModuleCat.of k k) n : Type)) 2 pK
    let πStar : OrdinaryCohomologyRing T k →+ OrdinaryCohomologyRing P k :=
      DirectSum.map (fun n =>
        (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
          πTop n).hom.toAddMonoidHom)
    ∃! c : Fin (r + 1) → OrdinaryCohomologyRing T k,
      c 0 = 1 ∧
      (∀ i : Fin (r + 1), ∃ α : (TopCat.of T).singularCohomology
          (ModuleCat.of k k) k (ModuleCat.of k k) (2 * i.1),
        c i = DirectSum.of (fun n : ℕ => ((TopCat.of T).singularCohomology
          (ModuleCat.of k k) k (ModuleCat.of k k) n : Type)) (2 * i.1) α) ∧
      ∑ i : Fin (r + 1), πStar (c i) * p ^ (r - i.1) = 0 := by
  intro r P πTop c1TautInt unliftK pK p πStar
  let H (Y : TopCat.{0}) (n : ℕ) : Type :=
    Y.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n
  let I (d : ℕ) := {i : Fin r // 2 * i.val = d}
  let e (d : ℕ) (i : I d) : H (TopCat.of P) d := (p ^ i.val.val) d
  have lh : Function.Bijective (TopCat.lerayHirsch (k := k) πTop (2 * r) e) := by
    rcases Nat.eq_zero_or_pos r with hr | hr
    · have : IsEmpty P :=
        SymplecticGeometry.Bundle.ProjectiveBundle.isEmpty_of_finrank_eq_zero (E := E) hr
      have := ModuleCat.subsingleton_of_isZero
        (TauCeti.isZero_singularCohomology_of_isEmpty (ModuleCat.of k k) k (ModuleCat.of k k)
          (TopCat.of P) (2 * r))
      have : IsEmpty (Fin r) := ⟨fun i => by have := i.isLt; omega⟩
      exact ⟨fun _ _ _ => DirectSum.ext fun j => isEmptyElim j.2.val,
        fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
    obtain ⟨m, hm⟩ : ∃ m, Module.finrank ℂ F = m + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos hr).symm⟩
    let D := Projectivization ℂ F
    let Z (x : T) := Projectivization ℂ (E x)
    let X := TopCat.of D
    have := Projectivization.projective_singularHomology (V := F) (ModuleCat.of k k) hm
    refine chernBundleComparison (k := k) (D := D) (Z := Z) e
      (fun d => (chernFibreGroups F k hm d).1) ?_ (2 * r)
    intro x d v
    by_cases hd : ∃ i : Fin r, 2 * i.val = d
    · obtain ⟨i, rfl⟩ := hd
      let g : X ⟶ TopCat.of P := TopCat.ofHom
        ((trivializationAt D Z x).fiberInclusionMap (mem_baseSet_trivializationAt D Z x))
      let h := (X.uliftIntegralCohomologyIso 2).inv (Projectivization.hyperplaneClass F)
      have hg : TopCat.singularCohomologyMap g 2 (-c1TautInt) = h := by
        let : ∀ x, Module ℝ (E x) := fun x => Module.restrictScalars ℝ ℂ (E x)
        let : ∀ x, IsScalarTower ℝ ℂ (E x) :=
          fun x => IsScalarTower.restrictScalars ℝ ℂ (E x)
        apply (X.uliftIntegralCohomologyIso 2).toLinearEquiv.injective
        change (X.uliftIntegralCohomologyIso 2).hom _ = (X.uliftIntegralCohomologyIso 2).hom _
        unfold h
        rw [Iso.inv_hom_id_apply, TopCat.uliftIntegralCohomologyIso_naturality_apply]
        have he : ((TopCat.of P).uliftIntegralCohomologyIso 2).hom (-c1TautInt) =
            SymplecticGeometry.Bundle.projectiveBundleClass F E := by
          unfold c1TautInt
          rw [map_neg, TauCeti.lineFirstChernClass_def,
            SymplecticGeometry.Bundle.projectiveBundleClass_def]
        rw [he]
        exact SymplecticGeometry.Bundle.singularCohomologyMap_fiberInclusionMap_projectiveBundleClass
          F E x
      have hg' : TopCat.singularCohomologyMap g 2 c1TautInt = -h := by
        rw [← hg, map_neg, neg_neg]
      let u := (HomologicalComplex.homologyFunctor (ModuleCat.{0} k)
        (ComplexShape.up ℕ) 2).mapIso (singularCochainULiftIso k X).1
      let y := DirectSum.of (H X) 2
        (u.hom.hom (((singularCoefficientChange (Int.castRingHom k) X).1.2 2).hom h))
      have hp : ordinaryCohomologyPullback k g.hom p = -y := by
        refine (chernPullbackTwo (Int.castRingHom k) g c1TautInt (-h)
          (chernIntegralTransport g 2 _ _ hg')).trans ?_
        let Q := ((singularCoefficientChange (Int.castRingHom k) X).1.2 2).hom
        exact (congrArg (fun t => DirectSum.of (H X) 2 (u.hom.hom t)) (map_neg Q h)).trans
          ((congrArg (DirectSum.of (H X) 2) (map_neg u.hom.hom (Q h))).trans
            (map_neg (DirectSum.of (H X) 2) (u.hom.hom (Q h))))
      let : Unique (I (2 * i.val)) :=
        { default := ⟨i, rfl⟩
          uniq := fun j => Subtype.ext (Fin.ext (Nat.eq_of_mul_eq_mul_left two_pos j.property)) }
      have hyi : ((-y) ^ i.val) (2 * i.val) = (-1 : k) ^ i.val • (y ^ i.val) (2 * i.val) := by
        rcases neg_one_pow_eq_or k i.val with hs | hs
        · rcases Nat.even_or_odd i.val with he | ho
          · rw [he.neg_pow, hs, one_smul]
          · have h1 : (-1 : k) = 1 := by rw [← ho.neg_one_pow, hs]
            rw [ho.neg_pow, hs, one_smul]
            change -((y ^ i.val) (2 * i.val)) = _
            rw [← neg_one_smul k, h1, one_smul]
        · rcases Nat.even_or_odd i.val with he | ho
          · have h1 : (-1 : k) = 1 := by rw [← hs, he.neg_one_pow]
            rw [he.neg_pow, hs, h1, one_smul]
          · rw [ho.neg_pow, hs, neg_one_smul]
            rfl
      have hbij : Function.Bijective
          (LinearMap.toSpanSingleton k _ (((-y) ^ i.val) (2 * i.val))) := by
        have h0 := projectivization_hyperplanePower_bijective F k i
        have hsq : ((-1 : k) ^ i.val) * (-1 : k) ^ i.val = 1 := by
          rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
        have hinv : Function.Involutive fun t : k => t * (-1 : k) ^ i.val := fun t => by
          dsimp only
          rw [mul_assoc, hsq, mul_one]
        have hf : ⇑(LinearMap.toSpanSingleton k _ (((-y) ^ i.val) (2 * i.val))) =
            ⇑(LinearMap.toSpanSingleton k _ ((y ^ i.val) (2 * i.val))) ∘
              fun t : k => t * (-1 : k) ^ i.val := by
          funext t
          rw [Function.comp_apply, LinearMap.toSpanSingleton_apply,
            LinearMap.toSpanSingleton_apply, hyi, smul_smul]
        rw [hf]
        exact h0.comp hinv.bijective
      let L := LinearEquiv.ofBijective
        (LinearMap.toSpanSingleton k _ (((-y) ^ i.val) (2 * i.val))) hbij
      let b := (Module.Basis.singleton (I (2 * i.val)) k).map L
      have heq : ⇑b = v := by
        funext j
        rw [Unique.eq_default j]
        change ((Module.Basis.singleton (I (2 * i.val)) k).map L) _ =
          TopCat.singularCohomologyMap g (2 * i.val) ((p ^ i.val) (2 * i.val))
        rw [← Stack.ordinaryCohomologyPullback_apply k g, map_pow, hp,
          Module.Basis.map_apply, Module.Basis.singleton_apply]
        exact (LinearMap.toSpanSingleton_apply k _ _ _).trans (one_smul k _)
      rw [← heq]
      exact ⟨b.linearIndependent, b.span_eq.ge⟩
    · have : IsEmpty (I d) := ⟨fun i => hd ⟨i.val, i.property⟩⟩
      have := (chernFibreGroups F k hm d).2 hd
      exact ⟨linearIndependent_empty_type, fun z _ => by
        rw [Subsingleton.elim z 0]
        exact Submodule.zero_mem _⟩
  obtain ⟨a, ha, hunique⟩ := chernExpansion (k := k) πTop r pK lh
  let c : Fin (r + 1) → OrdinaryCohomologyRing T k :=
    Fin.cons 1 (fun j => DirectSum.of (H (TopCat.of T)) (2 * j.succ.val) (a j))
  have unit : πStar 1 = 1 := by
    have h1 (Y : TopCat.{0}) : DirectSum.of (H Y) 0
        (Y.singularCohomologyZeroOne (k := k)) = 1 := by
      rw [← singularCohomology_gOne_eq]
      exact DirectSum.of_zero_one (H Y)
    rw [← h1 (TopCat.of T), ← h1 (TopCat.of P)]
    unfold πStar
    rw [DirectSum.map_of]
    exact congrArg (DirectSum.of (H (TopCat.of P)) 0)
      (TauCeti.singularCohomologyMap_singularCohomologyZeroOne (k := k) πTop)
  have relation (b : Fin (r + 1) → OrdinaryCohomologyRing T k) (hb : b 0 = 1) :
      (∑ i, πStar (b i) * p ^ (r - i.val)) = 0 ↔
        ∑ j : Fin r, πStar (b j.succ) * p ^ (r - j.succ.val) = -(p ^ r) := by
    rw [Fin.sum_univ_succ, hb, unit, one_mul, Fin.val_zero, Nat.sub_zero,
      add_eq_zero_iff_eq_neg']
  have hc : c 0 = 1 := Fin.cons_zero _ _
  refine ⟨c, ⟨hc, ?_, (relation c hc).2 ?_⟩, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨_, hc.trans (DirectSum.of_zero_one (H (TopCat.of T))).symm⟩
    | succ j => exact ⟨a j, Fin.cons_succ _ _ _⟩
  · simp only [c, Fin.cons_succ]
    exact ha
  · rintro b ⟨hb, hdeg, hr⟩
    choose z hz using hdeg
    have hz' := (relation b hb).1 hr
    simp only [hz] at hz'
    have he := hunique (fun j => z j.succ) hz'
    funext i
    cases i using Fin.cases with
    | zero => exact hb.trans hc.symm
    | succ j =>
      rw [hz, show z j.succ = a j from congrFun he j]
      simp only [c, Fin.cons_succ]
      rfl



end HodgeAtoms
