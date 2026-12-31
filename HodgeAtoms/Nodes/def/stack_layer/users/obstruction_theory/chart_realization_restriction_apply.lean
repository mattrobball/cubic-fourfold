module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction_base_compatibility
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic

/-!
# Chart-realization restriction as the adjunction unit on global sections

The restriction map along a chart arrow equals the global-sections map of the unit of the
pullback-pushforward adjunction along the induced chart map, followed by the pushforward of the
canonical comparison of pullbacks.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- For every arrow `f : A ⟶ B` of the opposite of the scheme-chart étale site, the
chart-realization restriction map is the map on global sections of the unit of the
pullback-pushforward adjunction along the induced chart map `h`, followed by the pushforward of
the canonical comparison `h^* f_A^* N ≅ f_B^* N`. -/
theorem chartRealizationRestrictionApply (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules) (hN : N.IsQuasicoherent)
    (A B : (InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))ᵒᵖ)
    (f : A ⟶ B) (m : chartRealizationFibre X Z g N hN A) :
    let gT : (ofAlgSpace X).toSchPseudofunctor.StrongTrans (schemeStack Z).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom g.hom
    let h : B.unop.U ⟶ A.unop.U :=
      AlgSpace.ofScheme.preimage (B.unop.chart.inv ≫ f.unop.hom.φ ≫ A.unop.chart.hom)
    let fA := schemeChartToBase A.unop gT
    let fB := schemeChartToBase B.unop gT
    let hbase : h ≫ fA = fB := chartRealizationRestrictionBaseCompatibility _ Z A B f gT
    let QA := (Scheme.Modules.pullback fA).obj N
    let comparison : (Scheme.Modules.pullback h).obj QA ≅
        (Scheme.Modules.pullback fB).obj N :=
      (Scheme.Modules.pullbackComp h fA).app N ≪≫
        (Scheme.Modules.pullbackCongr hbase).app N
    let adjunctionMap :=
      (Scheme.Modules.pullbackPushforwardAdjunction h).unit.app QA ≫
        (Scheme.Modules.pushforward h).map comparison.hom
    (chartRealizationRestriction X Z g N hN A B f).hom m =
      ConcreteCategory.hom (adjunctionMap.val.app (Opposite.op ⊤)) m := by
  simp only [chartRealizationRestriction, chartRealizationFibre, Scheme.Modules.presheaf,
    Scheme.Modules.pushforward, SheafOfModules.pushforward,
    PresheafOfModules.pushforward, PresheafOfModules.pushforward₀,
    PresheafOfModules.pushforward₀Obj, PresheafOfModules.restrictScalars,
    ModuleCat.restrictScalars]
  rfl

end HodgeAtoms.Stack
