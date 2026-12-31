module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_realization
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_realization_sheaf.glue_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_realization_sheaf.glue_unique
import TauCeti.Algebra.Category.Grp.IsSheafFor
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site_public.schemeObjectSite

/-!
# The chart-realization presheaf is a sheaf

New-layer restatement (all schemes of a universe `u`, no base; algebraic spaces are TauCeti's
`AlgSpace`) of the old `chartRealizationSheaf` (stated there over `Spec ℂ` at universe 0; nothing in
it uses the complex numbers).
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- For an algebraic space `X`, a scheme `Z`, a morphism `g : X ⟶ Z` and a quasi-coherent
`O_Z`-module `N`, the underlying presheaf of abelian groups of the chart-realization presheaf of
modules is a sheaf for the étale topology of the scheme-object site of `X`: compatible sections on
a covering family glue uniquely. -/
@[blueprint "def.stack_layer.users.obstruction_theory.chart_realization_sheaf"]
theorem chartRealizationSheaf (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules) (hN : N.IsQuasicoherent) :
    Presheaf.IsSheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor)
      ((PresheafOfModules.toPresheaf
        ((chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor) ⋙
          forget₂ CommRingCat RingCat)).obj
        (chartRealization X Z g N hN)) := by
  let P := ((PresheafOfModules.toPresheaf
    ((chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor) ⋙
      forget₂ CommRingCat RingCat)).obj (chartRealization X Z g N hN))
  have hP : Presheaf.IsSheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor)
      (P ⋙ forget AddCommGrpCat) := by
    rw [CategoryTheory.isSheaf_iff_isSheaf_of_type]
    exact Presieve.IsSeparated.isSheaf
      (chartRealization_glueUnique X Z g N hN)
      (by
        intro A S hS x hx
        exact chartRealization_glueExists X Z g N hN S hS x hx)
  intro E A S hS
  exact (Presieve.isSheafFor_comp_forget_addCommGrpCat_iff S.arrows P).mp
    (hP.isSheafFor S hS) (Opposite.op E)

end HodgeAtoms.Stack
