module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_realization
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_realization_sheaf.glue_exists.uniqueness_step
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import Mathlib.CategoryTheory.Sites.Sieves.Presieve
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.fiber.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- An amalgamation of the transported family is unique given big-site uniqueness. -/
@[blueprint "def.stack_layer.users.obstruction_theory.chart_realization_sheaf.glue_exists.unique_step"]
theorem chartRealization_unique_step (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules) (hN : N.IsQuasicoherent)
    {A' B' : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)}
    (k : B' ⟶ A') (R : Presieve A')
    (y : Presieve.FamilyOfElements
      (((PresheafOfModules.toPresheaf
        ((chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor) ⋙
          forget₂ CommRingCat RingCat)).obj (chartRealization X Z g N hN)) ⋙
        forget AddCommGrpCat)
      (Sieve.pullback k (Sieve.generate R)).arrows)
    (t' : chartRealizationFibre X Z g N hN (Opposite.op B'))
    (ht' : Presieve.FamilyOfElements.IsAmalgamation y t') :
    let Ps := (ofAlgSpace X).toSchPseudofunctor
    let gT : Ps.StrongTrans (schemeStack Z).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom g.hom
    let ι := (Sieve.pullback k (Sieve.generate R)).arrows.category
    let arr : ∀ p : ι, Over.mk (schemeChartToBase p.obj.left gT) ⟶
        Over.mk (schemeChartToBase B' gT) :=
      fun p => Over.homMk (AlgSpace.ofScheme.preimage
        (p.obj.left.chart.inv ≫ p.obj.hom.hom.φ ≫ B'.chart.hom))
        (chartRealizationRestrictionBaseCompatibility Ps Z (Opposite.op B') (Opposite.op p.obj.left)
          (Opposite.op p.obj.hom) gT)
    let x : (p : ι) → ((N.bigPresheaf.presheaf ⋙ forget AddCommGrpCat).obj
        (Opposite.op (Over.mk (schemeChartToBase p.obj.left gT)))) :=
      fun p => cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op p.obj.left)) (y p.obj.hom p.property)
    ∀ (tt : ((N.bigPresheaf.presheaf ⋙ forget AddCommGrpCat).obj
        (Opposite.op (Over.mk (schemeChartToBase B' gT)))))
        (httu : ∀ s : ((N.bigPresheaf.presheaf ⋙ forget AddCommGrpCat).obj
          (Opposite.op (Over.mk (schemeChartToBase B' gT)))),
          (∀ p : ι, ((N.bigPresheaf.presheaf ⋙ forget AddCommGrpCat).map
            (arr p).op) s = x p) → s = tt),
      t' = cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op B')).symm tt := by
  intro Ps gT ι arr x tt httu
  dsimp only [Presieve.FamilyOfElements.IsAmalgamation] at ht'
  have huniq : cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op B')) t' = tt := by
    apply httu
    intro p
    show Scheme.Modules.bigSectionsRestrict N (arr p)
        (cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op B')) t') =
      x p
    have harr := dmEtaleChartMap_over_homMk_eq (S := ofAlgSpace X) p.obj.hom gT
    have hkey := chartRealization_uniqueness_step X Z g N hN k R y p.obj.left p.obj.hom
      p.property t' (ht' p.obj.hom p.property)
    let restrict (a : Over.mk (schemeChartToBase p.obj.left gT) ⟶
        Over.mk (schemeChartToBase B' gT)) :=
      Scheme.Modules.bigSectionsRestrict N a
        (cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op B')) t')
    exact (congrArg restrict harr).symm.trans hkey
  have h1 := congrArg (cast (chartRealizationFibreCarrier X Z g N hN
    (Opposite.op B')).symm) huniq
  have hdouble3 {t : chartRealizationFibre X Z g N hN (Opposite.op B')} :
      cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op B')).symm
        (cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op B')) t) = t := rfl
  exact hdouble3.symm.trans h1

end HodgeAtoms.Stack
