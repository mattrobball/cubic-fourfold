module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction_base_compatibility.dmEtaleChartMap_comp_schemeChartToBase
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.fiber.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Chart restriction of a big-site section agrees with the big-site restriction up to the chart
identifications, for every morphism in the chart site. -/
@[blueprint "def.stack_layer.users.obstruction_theory.chart_realization_sheaf.glue_exists.bridge"]
theorem chartRealization_bridge (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules) (hN : N.IsQuasicoherent)
    {B' : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)} :
    let Ps := (ofAlgSpace X).toSchPseudofunctor
    let gT : Ps.StrongTrans (schemeStack Z).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom g.hom
    let arr : ∀ (D' : InducedCategory (AlgebraicSpaceEtaleObject Ps)
        (fun A : SchemeChartEtaleObjectData Ps => A.object)) (κ' : D' ⟶ B'),
        Over.mk (schemeChartToBase D' gT) ⟶ Over.mk (schemeChartToBase B' gT) :=
      fun D' κ' => Over.homMk
        (dmEtaleChartMap (Z := ofAlgSpace X) (W' := D') (W := B') κ'.hom)
        (dmEtaleChartMap_comp_schemeChartToBase (S := ofAlgSpace X) κ' gT)
    ∀ (D' : InducedCategory (AlgebraicSpaceEtaleObject Ps)
        (fun A : SchemeChartEtaleObjectData Ps => A.object))
        (κ' : D' ⟶ B')
        (s : (N.bigPresheaf.presheaf ⋙ forget AddCommGrpCat).obj
          (Opposite.op (Over.mk (schemeChartToBase B' gT)))),
      (chartRealizationRestriction X Z g N hN (Opposite.op B') (Opposite.op D')
          (Opposite.op κ')).hom (cast
            (chartRealizationFibreCarrier X Z g N hN (Opposite.op B')).symm s) =
        cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op D')).symm
          (Scheme.Modules.bigSectionsRestrict N (arr D' κ') s) := by
  intro Ps gT arr D' κ' s
  have h := chartRealizationRestrictionFormula X Z g N hN (Opposite.op B')
    (Opposite.op D') (Opposite.op κ')
    (cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op B')).symm s)
  have harr : arr D' κ' = _ :=
    dmEtaleChartMap_over_homMk_eq (S := ofAlgSpace X) κ' gT
  rw [harr, h]
  dsimp only
  apply eq_of_heq
  exact HEq.rfl.trans (cast_heq _ _).symm

end HodgeAtoms.Stack
