module

public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.fiber
import all HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.fiber

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The underlying type of a chart-realization fibre is the global-sections type of the pulled-back
module on its chart scheme. -/
theorem chartRealizationFibreCarrier (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z)
    (N : Z.Modules) (hN : N.IsQuasicoherent)
    (A : (InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))ᵒᵖ) :
    (chartRealizationFibre X Z g N hN A : Type _) =
      (((Scheme.Modules.pullback
        (schemeChartToBase A.unop
          (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj N).presheaf.obj
          (Opposite.op ⊤)) := by
  rfl

/-- Scalars on a chart-realization fibre act through the stored chart, by pulling back along its
inverse and evaluating at the top open of the chart scheme. -/
theorem chartRealizationFibre_smul (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules) (hN : N.IsQuasicoherent)
    (A : (InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))ᵒᵖ)
    (a : ((chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor) ⋙
      forget₂ CommRingCat RingCat).obj A)
    (m : ↑(chartRealizationFibre X Z g N hN A)) :
    let Q := (Scheme.Modules.pullback
      (schemeChartToBase A.unop (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj N
    letI : Module Γ(A.unop.U, ⊤) ((Scheme.Modules.presheaf Q).obj (Opposite.op ⊤)) :=
      Scheme.Modules.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensCarrierAbPresheaf
        (M := Q) (U := ⊤)
    a • m =
      representedGlobalSectionsEvaluation A.unop.U
        (globalFunctionsMap A.unop.chart.inv.hom a) •
          (show (Scheme.Modules.presheaf Q).obj (Opposite.op ⊤) from m) := by
  rfl

end HodgeAtoms.Stack
