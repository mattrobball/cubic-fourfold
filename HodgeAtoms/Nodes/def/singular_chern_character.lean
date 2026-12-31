module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Algebra.Rat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.cohomology_koszul
import TauCeti.RingTheory.PowerSeries.ChernCharacter
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern_public.masterNormalChernClass
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineScheme
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.GrothendieckAbelian
import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.Data.Int.Range
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.MvPolynomial
import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Topology.VectorBundle.Constructions
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.AlgebraicTopology.TopologicalSimplex
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import TauCeti.Topology.Algebra.ProperAction.Basic
public import TauCeti.Topology.FiberBundle.Proper
public import TauCeti.Topology.FiberBundle.Separation

public noncomputable section

open CategoryTheory
open scoped IsMulCommutative

namespace HodgeAtoms

/-- The geometrically normalized Chern classes `c_i(E) ∈ H^{2i}(B; k)` (first component) and the
Chern character classes `ch_l(E) ∈ H^{2l}(B; k)` (second component) of a complex topological
vector bundle `E` of rank `r = dim_ℂ F` over `B`, for a commutative `ℚ`-algebra `k`.

* `c_i(E)` for `i ≤ r` is the degree-`2i` part of the `i`-th class of `masterNormalChernClass`,
  and `c_i(E) = 0` for `i > r`.
* `ch_l(E)` is the degree-`2l` class `P_{l,r}(c_1(E), …, c_r(E))`, where `P_{l,r}` is the Chern
  character polynomial `TauCeti.chernCharacterPolynomial r l`, with variable `i : Fin r` sent to
  `c_{i+1}(E)`. The `c_i(E)` have even degree, so they commute, and the polynomial is evaluated in
  the commutative subalgebra of `H^*(B; k)` that they generate. -/
@[blueprint "def.singular_chern_character"]
def singularChernCharacter
    (B : Type) [TopologicalSpace B]
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (E : B → Type) [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, TopologicalSpace (E b)] [TopologicalSpace (Bundle.TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℂ F E]
    (k : Type) [CommRing k] [Algebra ℚ k] :
    (∀ i : ℕ, (TopCat.of B).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) (2 * i)) ×
    (∀ l : ℕ, (TopCat.of B).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) (2 * l)) :=
  let r := Module.finrank ℂ F
  let H : ℕ → Type := fun n =>
    (TopCat.of B).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n
  let c : ∀ i : ℕ, H (2 * i) := fun i =>
    if hi : i < r + 1 then (masterNormalChernClass B F E k ⟨i, hi⟩) (2 * i) else 0
  let cTot : Fin r → OrdinaryCohomologyRing B k := fun i =>
    DirectSum.of H (2 * (i.1 + 1)) (c (i.1 + 1))
  have : IsMulCommutative (Algebra.adjoin k (Set.range cTot)) :=
    Algebra.isMulCommutative_adjoin k <| by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
      refine (singularCohomology_of_mul_of_koszul (TopCat.of B) k _ _).trans ?_
      rw [ite_eq_right (by simp), one_smul]
  (c, fun l =>
    ((MvPolynomial.aeval (fun i : Fin r =>
        (⟨cTot i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin k (Set.range cTot)))
      ((TauCeti.chernCharacterPolynomial r l).map (algebraMap ℚ k)) :
        Algebra.adjoin k (Set.range cTot)) : OrdinaryCohomologyRing B k) (2 * l))

end HodgeAtoms
