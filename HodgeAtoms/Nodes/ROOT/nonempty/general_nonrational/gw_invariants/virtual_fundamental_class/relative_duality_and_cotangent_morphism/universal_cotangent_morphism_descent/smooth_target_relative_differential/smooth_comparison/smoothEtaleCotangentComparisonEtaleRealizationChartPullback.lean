module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.child3
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The pullback of a finite locally free scheme module along a chart map is finite locally
free. -/
@[blueprint "etale_realization_chart_pullback"]
theorem etaleRealizationChartPullback_isFiniteLocallyFree
    (X : AlgSpace.{u}) (Z : Scheme.{u}) (g : X ⟶ AlgSpace.ofScheme.obj Z)
    (N : Z.Modules)
    (hNfinite : Scheme.Modules.isFiniteLocallyFree Z N)
    (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)) :
    Scheme.Modules.isFiniteLocallyFree V.U
      ((Scheme.Modules.pullback
        (schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj N) := by
  haveI := hNfinite.1
  haveI := hNfinite.2
  exact ⟨inferInstance, inferInstance⟩

end HodgeAtoms.Stack
