module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_realization
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_realization_sheaf.glue_exists.bridge
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import Mathlib.CategoryTheory.Sites.Sieves.Presieve
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.fiber.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The transported big-site amalgamation restricts along every cover arrow to the given local
section. -/
@[blueprint "def.stack_layer.users.obstruction_theory.chart_realization_sheaf.glue_exists.exists_step"]
theorem chartRealization_exists_step (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules) (hN : N.IsQuasicoherent)
    {A' B' : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)}
    (k : B' ⟶ A') (R : Presieve A')
    (y : Presieve.FamilyOfElements
      (((PresheafOfModules.toPresheaf
        ((chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor) ⋙
          forget₂ CommRingCat RingCat)).obj (chartRealization X Z g N hN)) ⋙
        forget AddCommGrpCat)
      (Sieve.pullback k (Sieve.generate R)).arrows) :
    let Ps := (ofAlgSpace X).toSchPseudofunctor
    let gT : Ps.StrongTrans (schemeStack Z).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom g.hom
    let cover := (Sieve.pullback k (Sieve.generate R)).arrows
    let arr : ∀ p : cover.category, Over.mk (schemeChartToBase p.obj.left gT) ⟶
        Over.mk (schemeChartToBase B' gT) :=
      fun p => Over.homMk (AlgSpace.ofScheme.preimage
        (p.obj.left.chart.inv ≫ p.obj.hom.hom.φ ≫ B'.chart.hom))
        (chartRealizationRestrictionBaseCompatibility Ps Z (Opposite.op B') (Opposite.op p.obj.left)
          (Opposite.op p.obj.hom) gT)
    let x : (p : cover.category) → ((N.bigPresheaf.presheaf ⋙ forget AddCommGrpCat).obj
        (Opposite.op (Over.mk (schemeChartToBase p.obj.left gT)))) :=
      fun p => cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op p.obj.left)) (y p.obj.hom p.property)
    ∀ (tt : ((N.bigPresheaf.presheaf ⋙ forget AddCommGrpCat).obj
        (Opposite.op (Over.mk (schemeChartToBase B' gT)))))
        (htt : ∀ p : cover.category, ((N.bigPresheaf.presheaf ⋙ forget AddCommGrpCat).map
          (arr p).op) tt = x p),
      ∀ (D' : InducedCategory (AlgebraicSpaceEtaleObject Ps)
          (fun A : SchemeChartEtaleObjectData Ps => A.object))
          (κ' : D' ⟶ B') (hκ' : (Sieve.pullback k (Sieve.generate R)).arrows κ'),
        (((PresheafOfModules.toPresheaf
          ((chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor) ⋙
            forget₂ CommRingCat RingCat)).obj (chartRealization X Z g N hN)) ⋙
          forget AddCommGrpCat).map (Opposite.op κ')
          (cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op B')).symm tt) =
          y κ' hκ' := by
  intro Ps gT cover arr x tt htt D' κ' hκ'
  let p := cover.categoryMk κ' hκ'
  have hunfold : (((PresheafOfModules.toPresheaf
      ((chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor) ⋙
        forget₂ CommRingCat RingCat)).obj (chartRealization X Z g N hN)) ⋙
      forget AddCommGrpCat).map (Opposite.op κ')
      (cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op B')).symm tt) =
      (chartRealizationRestriction X Z g N hN (Opposite.op B') (Opposite.op D')
        (Opposite.op κ')).hom (cast
          (chartRealizationFibreCarrier X Z g N hN (Opposite.op B')).symm tt) := rfl
  have hval : Scheme.Modules.bigSectionsRestrict N (arr p) tt =
      x p := by
    rw [← Scheme.Modules.bigPresheaf_presheaf_comp_forget_map_apply]
    exact htt p
  have hstep := chartRealization_bridge X Z g N hN D' κ' tt
  have hrestrict := congrArg (fun a => Scheme.Modules.bigSectionsRestrict N a tt)
    (dmEtaleChartMap_over_homMk_eq (S := ofAlgSpace X) κ' gT)
  exact hunfold.trans (hstep.trans (congrArg
    (cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op D')).symm)
    (hrestrict.trans hval)))

end HodgeAtoms.Stack
