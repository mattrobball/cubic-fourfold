module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_object_property
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.degree_zero_contracts_all_components.degree_zero_fiber_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.degree_zero_contracts_all_components.fiber_class_zero_contracts
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack

namespace HodgeAtoms

/-- A genus-zero marked map over `Spec ℂ` to a smooth projective complex variety whose
homological degree is `0` contracts every irreducible component of its fibre. -/
@[blueprint "degree_zero_contracts_all_components"]
theorem degreeZero_contracts_all_components
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (ξ : MarkedMapObject Y.structureMap (𝟙 (Spec (CommRingCat.of ℂ))) n)
    (hdeg : (markedMapDegreeObjectProperty Y.structureMap n 0).prop
      ⟨op (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))⟩ ξ) :
    ∀ E : Set (ξ.of.obj.pullback (𝟙 (Spec (CommRingCat.of ℂ)))).curve.total,
      E ∈ irreducibleComponents (ξ.of.obj.pullback (𝟙 (Spec (CommRingCat.of ℂ)))).curve.total →
      (ξ.of.obj.pullback (𝟙 (Spec (CommRingCat.of ℂ)))).IsContractedComponent E :=
  complexFiberClass_eq_zero_contracts_all_components Y n ξ
    (degreeZero_complexFiberClass_eq_zero Y n 0 ξ hdeg)

end HodgeAtoms
