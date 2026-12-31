module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child3
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_realization_child1
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

/-!
# The module of a quasi-coherent pullback on a stored scheme chart

New-layer restatement (all schemes of a universe `u`, no base; algebraic spaces are TauCeti's
`AlgSpace`) of the old `chartRealizationFiber` (stated there over `Spec ℂ` at universe 0; nothing in
it uses the complex numbers).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- For an algebraic space `X`, a scheme `Z`, a morphism of algebraic spaces `g : X ⟶ Z`, a
quasi-coherent `O_Z`-module `N` and a scheme object `A` of `X_et` with stored chart scheme `A.U`,
the module assigned to `A`: the global sections of the pullback of `N` along the chart-to-base map
`A.U ⟶ Z`, a `Γ(A.U, O)`-module, with scalars transported to the chart-realization structure ring
`Γ(V, O_V)` of `A` along the stored chart isomorphism `V ≅ A.U` and evaluation
`Γ(h_{A.U}, O) ≅ Γ(A.U, O)`. -/
@[blueprint "def.stack_layer.users.obstruction_theory.fiber"]
def chartRealizationFibre (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z)
    (N : Z.Modules) (_hN : N.IsQuasicoherent)
    (A : (InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))ᵒᵖ) :
    ModuleCat
      (((chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor) ⋙
        forget₂ CommRingCat RingCat).obj A) :=
  let gT : (ofAlgSpace X).toSchPseudofunctor.StrongTrans (schemeStack Z).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom g.hom
  let Q := (Scheme.Modules.pullback (schemeChartToBase A.unop gT)).obj N
  let Sects := (Scheme.Modules.presheaf Q).obj (Opposite.op ⊤)
  let Qmodule : ModuleCat Γ(A.unop.U, ⊤) := ModuleCat.of _ Sects
  (ModuleCat.restrictScalars
    ((representedGlobalSectionsEvaluation A.unop.U).toRingHom.comp
      (globalFunctionsMap A.unop.chart.inv.hom))).obj Qmodule

end HodgeAtoms.Stack
