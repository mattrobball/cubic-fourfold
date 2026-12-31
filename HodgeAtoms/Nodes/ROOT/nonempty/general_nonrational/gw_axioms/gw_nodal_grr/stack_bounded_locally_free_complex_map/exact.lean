module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_bounded_locally_free_complex_map.cone
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A map of bounded complexes whose small étale complex is a quasi-isomorphism has a mapping
cone whose small étale complex is exact in every degree. -/
theorem StackBoundedLocallyFreeComplex.mappingCone_etale_exact
    {X : StackInGroupoids.{u}} {K L : StackBoundedLocallyFreeComplex X}
    (f : StackBoundedLocallyFreeComplexMap K L)
    (hf : QuasiIso (StackBoundedLocallyFreeComplexMap.etaleMap f)) :
    ∀ n : ℤ,
      (StackBoundedLocallyFreeComplex.mappingCone f).etale.ExactAt n := by
  intro n
  have hacyc : (StackBoundedLocallyFreeComplex.mappingCone f).etale.Acyclic := by
    rw [StackBoundedLocallyFreeComplex.mappingCone_etale]
    exact (CochainComplex.quasiIso_iff_acyclic_mappingCone
      (StackBoundedLocallyFreeComplexMap.etaleMap f)).mp hf
  exact ((HomologicalComplex.acyclic_iff
    (K := (StackBoundedLocallyFreeComplex.mappingCone f).etale)).mp hacyc) n

end HodgeAtoms.Stack
