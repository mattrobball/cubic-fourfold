module

public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.fiber.api
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
import all HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The restriction map on chart-realization sections is TauCeti's `bigSectionsRestrict`
for the morphism of `Z`-schemes given by the induced chart map, applied to the section
transported to the pullback carrier. -/
theorem chartRealizationRestrictionFormula (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z)
    (N : Z.Modules) (hN : N.IsQuasicoherent)
    (A B : (InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))ᵒᵖ)
    (f : A ⟶ B) :
    ∀ s : chartRealizationFibre X Z g N hN A,
      (chartRealizationRestriction X Z g N hN A B f).hom s =
        (let gT : (ofAlgSpace X).toSchPseudofunctor.StrongTrans
            (schemeStack Z).toSchPseudofunctor :=
          HodgeAtoms.Stack.ofPresheafHom g.hom
        let h : B.unop.U ⟶ A.unop.U :=
          AlgSpace.ofScheme.preimage (B.unop.chart.inv ≫ f.unop.hom.φ ≫ A.unop.chart.hom)
        let fA := schemeChartToBase A.unop gT
        let fB := schemeChartToBase B.unop gT
        let hbase : h ≫ fA = fB :=
          chartRealizationRestrictionBaseCompatibility _ Z A B f gT
        Scheme.Modules.bigSectionsRestrict N
          (Over.homMk (U := Over.mk fB) (V := Over.mk fA) h hbase)
          (cast (chartRealizationFibreCarrier X Z g N hN A) s)) := by
  intro s
  rw [Scheme.Modules.bigSectionsRestrict_apply, Scheme.Hom.pullbackSections_apply]
  simp only [chartRealizationRestriction]
  simp only [chartRealizationFibre, Scheme.Modules.presheaf,
    Scheme.Modules.pushforward, SheafOfModules.pushforward,
    PresheafOfModules.pushforward, PresheafOfModules.pushforward₀,
    PresheafOfModules.pushforward₀Obj,
    PresheafOfModules.restrictScalars, ModuleCat.restrictScalars]
  rfl

end HodgeAtoms.Stack
