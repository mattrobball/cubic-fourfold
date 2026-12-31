module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction_base_compatibility.dmEtaleChartMap_comp_schemeChartToBase
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map.api

/-! # Restriction in the étale realization of a module is restriction on the big site -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

/-- Restriction along a morphism of the scheme-object site, in the étale realization of a
quasi-coherent module, is restriction on the big site along the map of chart schemes. -/
theorem etaleModuleRealization_map_down_eq (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules) (hN : N.IsQuasicoherent)
    {T T' : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)}
    (f : T' ⟶ T) (m : (etaleModuleRealization X Z g N hN).val.obj (op T)) :
    ((etaleModuleRealization X Z g N hN).val.map f.op m).down =
      (Scheme.Modules.bigSectionsRestrict N
        (Over.homMk
          (U := Over.mk (schemeChartToBase T' (HodgeAtoms.Stack.ofPresheafHom g.hom)))
          (V := Over.mk (schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom g.hom)))
          (dmEtaleChartMap (Z := ofAlgSpace X) (W := T) (W' := T') f.hom)
          (dmEtaleChartMap_comp_schemeChartToBase f (HodgeAtoms.Stack.ofPresheafHom g.hom)))
        (show Γ((Scheme.Modules.pullback
          (schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj N, ⊤)
          from m.down) :) := by
  obtain ⟨eM, -, -, h1, h2⟩ := etaleModuleRealizationIdentification X Z g N hN
  have h3 : ((etaleModuleRealization X Z g N hN).val.map f.op m).down =
      (chartRealizationRestriction X Z g N hN (op T) (op T') f.op).hom m.down := by
    refine (congrArg ULift.down (h1 (op T') _)).symm.trans ((h2 f.op m).trans ?_)
    rw [h1]
    rfl
  refine h3.trans ((chartRealizationRestrictionFormula X Z g N hN (op T) (op T') f.op
    m.down).trans ?_)
  have key : ∀ (k k' : T'.U ⟶ T.U) (_ : k = k')
      (p : k ≫ schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom g.hom) =
        schemeChartToBase T' (HodgeAtoms.Stack.ofPresheafHom g.hom))
      (p' : k' ≫ schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom g.hom) =
        schemeChartToBase T' (HodgeAtoms.Stack.ofPresheafHom g.hom))
      (z : Γ((Scheme.Modules.pullback
        (schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj N, ⊤)),
      Scheme.Modules.bigSectionsRestrict N
          (Over.homMk (U := Over.mk (schemeChartToBase T' (HodgeAtoms.Stack.ofPresheafHom g.hom)))
            (V := Over.mk (schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom g.hom))) k p) z =
        Scheme.Modules.bigSectionsRestrict N
          (Over.homMk (U := Over.mk (schemeChartToBase T' (HodgeAtoms.Stack.ofPresheafHom g.hom)))
            (V := Over.mk (schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom g.hom))) k' p') z := by
    intro k k' hk p p' z
    subst hk
    rfl
  exact key _ _ (dmEtaleChartMap_def (Z := ofAlgSpace X) (W := T) (W' := T') f.hom).symm _ _ _

/-- A scalar of the chart-realization structure ring acts on a section of the étale realization
through the stored chart, by pulling back along its inverse and evaluating on the chart scheme. -/
theorem etaleModuleRealization_smul_down (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules) (hN : N.IsQuasicoherent)
    (T : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    (a : (chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor ⋙
      forget₂ CommRingCat RingCat).obj (op T))
    (m : (etaleModuleRealization X Z g N hN).val.obj (op T)) :
    ((a • m).down : Γ((Scheme.Modules.pullback
        (schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj N, ⊤)) =
      representedGlobalSectionsEvaluation T.U (globalFunctionsMap T.chart.inv.hom a) •
        (show Γ((Scheme.Modules.pullback
          (schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj N, ⊤) from m.down) :=
  congrArg ULift.down (((𝟙 (etaleModuleRealization X Z g N hN) :
    etaleModuleRealization X Z g N hN ⟶ _).val.app (op T)).hom.map_smul a m)

end HodgeAtoms
