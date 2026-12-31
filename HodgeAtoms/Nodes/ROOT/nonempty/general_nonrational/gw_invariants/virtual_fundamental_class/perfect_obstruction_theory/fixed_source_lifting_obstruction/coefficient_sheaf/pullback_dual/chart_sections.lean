module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.quasi_coherent_pullback_public.quasiCoherentPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.pullback_dual.scheme_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.fiber.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction_base_compatibility
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.structure_ring_sheaf_public.chartRealizationStructureRingPresheaf_isSheaf
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api

public noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
  AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false

local notation "Charts" X => InducedCategory (AlgebraicSpaceEtaleObject
  (ofAlgSpace X).toSchPseudofunctor)
  (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)

/-- The scalar action on chart-realization sections is pullback of the scalar along the chart
isomorphism. -/
theorem quasiCoherentPullback_smul {X : AlgSpace.{u}} (Y : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Y)
    (F : Y.Modules) (hF : F.IsQuasicoherent) {W : Charts X}
    (r : ↥(((chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor) ⋙
      forget₂ CommRingCat RingCat).obj (op W)))
    (m : Γ((Scheme.Modules.pullback
      (schemeChartToBase W (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj F, ⊤)) :
    ((r • (ULift.up m : (quasiCoherentPullback X Y g F hF).val.obj (op W))).down) =
      schemeChartRingEquiv X W r • m := by
  have h1 : ((r • (ULift.up m : (quasiCoherentPullback X Y g F hF).val.obj (op W))).down)
      = (representedGlobalSectionsEvaluation W.U).toRingHom
          (globalFunctionsMap W.chart.inv.hom r) • m :=
    chartRealizationFibre_smul X Y g F hF (op W) r m
  exact h1.trans (congrArg (· • m) (schemeChartRingEquiv_apply X W r).symm)

/-- Restriction along a chart arrow of the quasi-coherent pullback is TauCeti's
`bigSectionsRestrict` along the induced morphism of chart schemes, applied to the section
transported to the pullback carrier. -/
theorem quasiCoherentPullback_val_map {X : AlgSpace.{u}} (Y : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Y)
    (F : Y.Modules) (hF : F.IsQuasicoherent)
    {V U : Charts X} (f : V ⟶ U)
    (s : (quasiCoherentPullback X Y g F hF).val.obj (op U)) :
    ((quasiCoherentPullback X Y g F hF).val.map f.op s).down =
      Scheme.Modules.bigSectionsRestrict F
        (Over.homMk (U := Over.mk (schemeChartToBase V
            (HodgeAtoms.Stack.ofPresheafHom g.hom)))
          (V := Over.mk (schemeChartToBase U
            (HodgeAtoms.Stack.ofPresheafHom g.hom)))
          (AlgSpace.ofScheme.preimage (V.chart.inv ≫ f.hom.φ ≫ U.chart.hom))
          (chartRealizationRestrictionBaseCompatibility _ Y (op U) (op V) f.op
            (HodgeAtoms.Stack.ofPresheafHom g.hom)))
        s.down := by
  have h := HodgeAtoms.Stack.chartRealizationRestrictionFormula X Y g F hF
    (op U) (op V) f.op s.down
  exact h

end HodgeAtoms.Stack
