module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import SymplecticGeometry.Topology.VectorBundle.ProjectiveBundle.Tautological
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern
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

public noncomputable section

open Bundle CategoryTheory
open scoped BigOperators Classical

namespace HodgeAtoms


/-- For a topological space `B`, a finite-dimensional complex normed vector space `F`, a locally
trivial complex topological vector bundle `E` over `B` with model fiber `F`, and a commutative
coefficient ring `k`, the tuple of `k`-valued Chern classes `c_i(E) ∈ H^{2i}(B; k)`
(`0 ≤ i ≤ dim_ℂ F`) uniquely characterized by Grothendieck's projective bundle relation
`∑ π^*(c_i) p^{r-i} = 0` on `π : ℙ(E) → B` with `p = c_1(O(1))`. These are the standard Chern
classes: `c_1` of a line bundle is the class of the exponential sequence. -/
def masterNormalChernClass
    (B : Type) [TopologicalSpace B]
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (E : B → Type) [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, TopologicalSpace (E b)] [TopologicalSpace (Bundle.TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℂ F E]
    (k : Type) [CommRing k] :
    Fin (Module.finrank ℂ F + 1) → OrdinaryCohomologyRing B k :=
  Classical.choose (complexVectorBundleGrothendieckChern_exists_unique B F E k).exists

/-- The chosen Chern classes satisfy Grothendieck's projective bundle characterization. -/
theorem masterNormalChernClass_spec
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
    let c := masterNormalChernClass T F E k
    c 0 = 1 ∧
    (∀ i : Fin (r + 1), ∃ α : (TopCat.of T).singularCohomology
        (ModuleCat.of k k) k (ModuleCat.of k k) (2 * i.1),
      c i = DirectSum.of (fun n : ℕ => ((TopCat.of T).singularCohomology
        (ModuleCat.of k k) k (ModuleCat.of k k) n : Type)) (2 * i.1) α) ∧
    ∑ i : Fin (r + 1), πStar (c i) * p ^ (r - i.1) = 0 :=
  Classical.choose_spec (complexVectorBundleGrothendieckChern_exists_unique T F E k).exists

end HodgeAtoms
