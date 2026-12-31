module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_finite_dimensional
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_coefficient_comparison
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexPointULiftToBetti
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.ModelTheory.Basic
import Mathlib.Topology.Instances.ENat
import TauCeti.RingTheory.TensorProduct.IsDomain

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- The total complex singular cohomology of a smooth projective complex variety has a finite
basis indexed by `Fin (L + 1)` for some natural number `L`. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_fails_property.total_cohomology_basis"]
theorem exists_total_cohomology_basis (Y : SmoothProjectiveComplexVariety) :
    ∃ L : ℕ, Nonempty (Module.Basis (Fin (L + 1)) ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)) := by
  have hne : Nonempty Y.over.left := by
    change Nonempty Y.scheme
    infer_instance
  have hQ := finiteDimensional_smoothProjectiveTotalRationalBetti Y.over hne
  let e := (smoothProjectiveTotalBettiCoefficientComparison Y.over).1
  have hC : FiniteDimensional ℂ (⨁ r : ℕ, ↥((TauCeti.singularCohomologyFunctor
      (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ (ModuleCat.of ℂ (ULift.{0} ℂ)) r).obj
        (Opposite.op (TopCat.of (ComplexPoint Y.over))))) := Module.Finite.equiv e
  let t := complexPointULiftToBetti Y.over
  have hX : FiniteDimensional ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) :=
    Module.Finite.equiv t
  obtain ⟨x, -, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hodgeClassSpaces Y).2.2.2.2.1
  have : Nontrivial (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) :=
    ⟨⟨t x, 0, fun h => hx (t.map_eq_zero_iff.1 h)⟩⟩
  obtain ⟨L, hL⟩ := Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := ℂ)
    (M := ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)).ne'
  exact ⟨L, ⟨Module.finBasisOfFinrankEq ℂ _ hL⟩⟩

end HodgeAtoms
