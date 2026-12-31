module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_etale_object_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf

/-!
# The structure ring presheaf on the scheme-chart étale site

New-layer restatement (over all schemes of a universe `u`, no base) of the old node
`…quasi_coherent_pullback.chart_realization.child1` (stated there over `Spec ℂ` at universe 0;
nothing in it uses the complex numbers).
-/

@[expose] public noncomputable section

open CategoryTheory

namespace HodgeAtoms.Stack

universe u

/-- The presheaf of commutative rings on the scheme-chart étale site of `X` obtained by forgetting
each stored chart and applying the structure presheaf `(V, v) ↦ Γ(V, O_V)` of `X_et`. -/
@[blueprint "def.stack_layer.users.obstruction_theory.chart_realization_child1"]
def chartRealizationStructureRingPresheaf (X : TauCeti.AlgebraicGeometry.SchPseudofunctor.{u}) :
    (InducedCategory (AlgebraicSpaceEtaleObject X)
      (fun A : SchemeChartEtaleObjectData X => A.object))ᵒᵖ ⥤ CommRingCat.{u + 1} :=
  (inducedFunctor (fun A : SchemeChartEtaleObjectData X => A.object)).op ⋙ structurePresheaf X

end HodgeAtoms.Stack
