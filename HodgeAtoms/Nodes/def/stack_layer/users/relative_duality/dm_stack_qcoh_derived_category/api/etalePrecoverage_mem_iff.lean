module


public meta import HodgeAtoms.Blueprint.Attr
import all HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology

public section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Membership in the étale precoverage is the étaleness and joint-surjectivity condition. -/
@[blueprint "HodgeAtoms.Stack.etalePrecoverage_mem_iff"]
theorem etalePrecoverage_mem_iff {X : SchPseudofunctor.{u}}
    {V : AlgebraicSpaceEtaleObject X} (R : Presieve V) :
    R ∈ etalePrecoverage X V ↔
      (∀ ⦃W : AlgebraicSpaceEtaleObject X⦄ (f : W ⟶ V), R f →
        IsEtaleSpaceHom (EtaleSiteHom.φ f)) ∧
      ∀ x : Points V.V.obj, ∃ (W : AlgebraicSpaceEtaleObject X) (f : W ⟶ V),
        R f ∧ ∃ y : Points W.V.obj, Points.map (EtaleSiteHom.φ f).hom y = x := by
  rfl

end HodgeAtoms.Stack
