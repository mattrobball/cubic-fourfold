module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_realization_child1
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.structure_ring_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.def.stack_layer.represented_global_sections_evaluation.api

/-!
# The chart-realization structure ring is the ring of global functions on the chart

At each object `A` of the scheme-chart étale site of an algebraic space `X`, the value of
the chart-realization structure ring presheaf is canonically isomorphic to the ring of
global functions `Γ(A.U, O)` on the stored chart scheme `A.U`.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- At a chart object `A`, the chart-realization structure ring (viewed as a ring) is
isomorphic to the ring of global functions on the chart scheme `A.U`. -/
def chartRealizationStructureRingPresheaf_equiv_globalSections
    (X : AlgSpace.{u})
    (A : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)) :
    (chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor ⋙
      forget₂ CommRingCat RingCat).obj (Opposite.op A) ≃+* Γ(A.U, ⊤) :=
  let hβbij : Function.Bijective
      (((representedGlobalSectionsEvaluation A.U).toRingHom.comp
        (globalFunctionsMap A.chart.inv.hom)) :
        (chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor ⋙
          forget₂ CommRingCat RingCat).obj (Opposite.op A) →+* Γ(A.U, ⊤)) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨fun y =>
      globalFunctionsMap A.chart.hom.hom
        ((representedGlobalSectionsEvaluation A.U).symm y), ?_, ?_⟩
    · intro r
      have h1 : (representedGlobalSectionsEvaluation A.U).symm
          ((representedGlobalSectionsEvaluation A.U)
            (globalFunctionsMap A.chart.inv.hom r)) =
          globalFunctionsMap A.chart.inv.hom r :=
        (representedGlobalSectionsEvaluation A.U).symm_apply_apply _
      show globalFunctionsMap A.chart.hom.hom
          ((representedGlobalSectionsEvaluation A.U).symm
            ((representedGlobalSectionsEvaluation A.U)
              (globalFunctionsMap A.chart.inv.hom r))) = r
      rw [h1, globalFunctionsMap_comp_apply A.chart.hom.hom A.chart.inv.hom r]
      have hcomp : A.chart.hom.hom ≫ A.chart.inv.hom = 𝟙 _ := by
        have h := congrArg (fun φ => φ.hom) A.chart.hom_inv_id
        simpa [ObjectProperty.FullSubcategory.comp_hom] using h
      rw [hcomp]
      exact globalFunctionsMap_id_apply _
    · intro y
      show (representedGlobalSectionsEvaluation A.U)
          (globalFunctionsMap A.chart.inv.hom
            (globalFunctionsMap A.chart.hom.hom
              ((representedGlobalSectionsEvaluation A.U).symm y))) = y
      rw [globalFunctionsMap_comp_apply A.chart.inv.hom A.chart.hom.hom
        ((representedGlobalSectionsEvaluation A.U).symm y)]
      have hcomp : A.chart.inv.hom ≫ A.chart.hom.hom = 𝟙 _ := by
        have h := congrArg (fun φ => φ.hom) A.chart.inv_hom_id
        simpa [ObjectProperty.FullSubcategory.comp_hom] using h
      rw [hcomp]
      exact (congrArg (representedGlobalSectionsEvaluation A.U)
        (globalFunctionsMap_id_apply
          ((representedGlobalSectionsEvaluation A.U).symm y))).trans
        (RingEquiv.apply_symm_apply _ _)
  RingEquiv.ofBijective
    (((representedGlobalSectionsEvaluation A.U).toRingHom.comp
      (globalFunctionsMap A.chart.inv.hom)) :
      (chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor ⋙
        forget₂ CommRingCat RingCat).obj (Opposite.op A) →+* Γ(A.U, ⊤))
    hβbij

/-- The equivalence of `chartRealizationStructureRingPresheaf_equiv_globalSections` acts by
pulling back through the stored chart inverse and evaluating global functions. -/
theorem chartRealizationStructureRingPresheaf_equiv_globalSections_apply
    (X : AlgSpace.{u})
    (A : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    (a : (chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor ⋙
      forget₂ CommRingCat RingCat).obj (Opposite.op A)) :
    chartRealizationStructureRingPresheaf_equiv_globalSections X A a =
      representedGlobalSectionsEvaluation A.U (globalFunctionsMap A.chart.inv.hom a) :=
  RingEquiv.ofBijective_apply _ _ _

end HodgeAtoms.Stack
