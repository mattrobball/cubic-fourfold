module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.scalar_matrix_entries
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_fails_property.total_cohomology_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexPointULiftToBetti
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

/-- The ordinary cohomology ring of a smooth projective complex variety has a finite
homogeneous complex basis. -/
theorem exists_homogeneous_basis_ordinaryCohomologyRing (Y : SmoothProjectiveComplexVariety) :
    ∃ (N : ℕ) (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
      (deg : Fin N → ℕ), ∀ a, ∃ x, b a = DirectSum.of _ (deg a) x := by
  classical
  obtain ⟨L, ⟨b0⟩⟩ := exists_total_cohomology_basis Y
  haveI : Module.Finite ℂ (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) :=
    Module.Finite.of_basis b0
  haveI : Nontrivial (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) :=
    ⟨b0 0, 0, b0.ne_zero 0⟩
  let e1 : (⨁ n : ℕ, ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) n).obj (Opposite.op (TopCat.of (ComplexPoint Y.over))))) ≃ₗ[ℂ]
      (⨁ n : ℕ, ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj
          (Opposite.op (TopCat.of (ComplexPoint Y.over))))) :=
    DirectSum.congrLinearEquiv fun n =>
      (actualComplexPointSingularCohomologyULiftIso Y.over ℂ n).symm.toLinearEquiv
  let e := e1.trans (complexPointULiftToBetti Y.over)
  haveI : Module.Finite ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :=
    Module.Finite.equiv e.symm
  haveI : Nontrivial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :=
    ⟨e.symm (b0 0), 0, fun h => b0.ne_zero 0 ((e.symm).injective (h.trans (map_zero e.symm).symm))⟩
  obtain ⟨L', e', deg, -, -, hdeg, -⟩ :=
    existsHomogeneousBasisExtending (k := ℂ)
      (H := fun n => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n))
      (J := Fin 0) (fun j => Fin.elim0 j) linearIndependent_empty_type (fun j => Fin.elim0 j)
      (fun j => Fin.elim0 j)
  exact ⟨L' + 1, e', deg, hdeg⟩

end HodgeAtoms
