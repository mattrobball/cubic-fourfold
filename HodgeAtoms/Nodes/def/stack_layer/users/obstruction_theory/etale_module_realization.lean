module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_realization_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.ulift_module_presheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.structure_ring_sheaf_public.chartRealizationStructureRingPresheaf_isSheaf

/-!
# The étale sheaf of modules realizing a quasi-coherent module on a scheme

New-layer restatement (algebraic spaces are TauCeti's `AlgSpace`, any universe `u`) of the old
`etaleModuleRealization` (stated there over `Spec ℂ` at universe 0; nothing in it uses the complex
numbers).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- For an algebraic space `X`, a scheme `Z`, a morphism `g : X ⟶ Z` and a quasi-coherent
`O_Z`-module `N`, the sheaf of modules over the structure-ring sheaf on the scheme-object étale site
of `X` whose values are the chart-realization modules (global sections of the pullbacks of `N` to
the stored charts) lifted to the universe of the site, with the lifted chart restriction maps. -/
@[blueprint "def.stack_layer.users.obstruction_theory.etale_module_realization"]
def etaleModuleRealization (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules) (hN : N.IsQuasicoherent) :
    SheafOfModules.{u + 1} ⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ := by
  refine ⟨uliftModulePresheaf.{u + 1} _ (chartRealization X Z g N hN), ?_⟩
  change Presheaf.IsSheaf _ ((chartRealization X Z g N hN).presheaf ⋙
    AddCommGrpCat.uliftFunctor.{u + 1, u})
  exact Presheaf.isSheaf_comp_of_isSheaf _ _ _ (chartRealizationSheaf X Z g N hN)

end HodgeAtoms.Stack
