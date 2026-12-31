module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_realization
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_realization_sheaf.glue_exists.bridge
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction_base_compatibility.dmEtaleChartMap_comp_schemeChartToBase
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import Mathlib.CategoryTheory.Sites.Sieves.Presieve
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.fiber.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- One index of the uniqueness check: the big-site restriction of a chart amalgamation
transports to the given local section. -/
@[blueprint "def.stack_layer.users.obstruction_theory.chart_realization_sheaf.glue_exists.uniqueness_step"]
theorem chartRealization_uniqueness_step (X : AlgSpace.{u}) (Z : Scheme.{u})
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
    (D' : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    (κ' : D' ⟶ B') (hκ' : (Sieve.pullback k (Sieve.generate R)).arrows κ')
    (t' : chartRealizationFibre X Z g N hN (Opposite.op B'))
    (ht' : (chartRealizationRestriction X Z g N hN (Opposite.op B') (Opposite.op D')
        (Opposite.op κ')).hom t' = y κ' hκ') :
    let Ps := (ofAlgSpace X).toSchPseudofunctor
    let gT : Ps.StrongTrans (schemeStack Z).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom g.hom
    let cover := (Sieve.pullback k (Sieve.generate R)).arrows
    let arr : ∀ p : cover.category, Over.mk (schemeChartToBase p.obj.left gT) ⟶
        Over.mk (schemeChartToBase B' gT) :=
      fun p => Over.homMk
        (dmEtaleChartMap (Z := ofAlgSpace X) (W' := p.obj.left) (W := B') p.obj.hom.hom)
        (dmEtaleChartMap_comp_schemeChartToBase (S := ofAlgSpace X) p.obj.hom gT)
    let p := cover.categoryMk κ' hκ'
    Scheme.Modules.bigSectionsRestrict N (arr p)
        (cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op B')) t') =
      cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op D')) (y κ' hκ') := by
  intro Ps gT cover arr p
  have hb := chartRealization_bridge X Z g N hN D' κ'
    (cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op B')) t')
  have h1 : (chartRealizationRestriction X Z g N hN (Opposite.op B') (Opposite.op D')
        (Opposite.op κ')).hom t' =
      cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op D')).symm
        (Scheme.Modules.bigSectionsRestrict N (arr p)
          (cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op B')) t')) := hb
  have h2 := congrArg (cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op D'))) h1
  rw [ht'] at h2
  exact h2.symm

end HodgeAtoms.Stack
