module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.fiber
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction_base_compatibility
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

/-!
# Restriction maps of the chart realization of a quasi-coherent pullback

New-layer restatement (all schemes of a universe `u`, no base; algebraic spaces are TauCeti's
`AlgSpace`) of the old `chartRealizationRestriction` (stated there over `Spec ℂ` at universe 0;
nothing in it uses the complex numbers).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- For every arrow `f : A ⟶ B` of the opposite of the scheme-chart étale site of an algebraic
space `X`, the restriction map on chart-realization fibres is the map on global sections induced by
the unit of the pullback-pushforward adjunction along the induced chart map `h : B.U ⟶ A.U`,
followed by the canonical comparison `h^* f_A^* N ≅ (h ≫ f_A)^* N ≅ f_B^* N`. -/
@[blueprint "def.stack_layer.users.obstruction_theory.restriction"]
def chartRealizationRestriction (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z)
    (N : Z.Modules) (hN : N.IsQuasicoherent)
    (A B : (InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))ᵒᵖ)
    (f : A ⟶ B) :
    AddCommGrpCat.of (chartRealizationFibre X Z g N hN A) ⟶
      AddCommGrpCat.of (chartRealizationFibre X Z g N hN B) := by
  let gT : (ofAlgSpace X).toSchPseudofunctor.StrongTrans (schemeStack Z).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom g.hom
  let h : B.unop.U ⟶ A.unop.U :=
    AlgSpace.ofScheme.preimage (B.unop.chart.inv ≫ f.unop.hom.φ ≫ A.unop.chart.hom)
  let fA := schemeChartToBase A.unop gT
  let fB := schemeChartToBase B.unop gT
  have hbase : h ≫ fA = fB :=
    chartRealizationRestrictionBaseCompatibility _ Z A B f gT
  let QA := (Scheme.Modules.pullback fA).obj N
  let comparison : (Scheme.Modules.pullback h).obj QA ≅ (Scheme.Modules.pullback fB).obj N :=
    (Scheme.Modules.pullbackComp h fA).app N ≪≫
      (Scheme.Modules.pullbackCongr hbase).app N
  let adjunctionMap :=
    (Scheme.Modules.pullbackPushforwardAdjunction h).unit.app QA ≫
      (Scheme.Modules.pushforward h).map comparison.hom
  refine AddCommGrpCat.ofHom ?_
  convert (ModuleCat.Hom.hom
      (adjunctionMap.val.app (Opposite.op ⊤))).toAddMonoidHom using 1
  all_goals
    simp only [chartRealizationFibre, Scheme.Modules.presheaf,
      Scheme.Modules.pushforward, SheafOfModules.pushforward,
      PresheafOfModules.pushforward, PresheafOfModules.pushforward₀,
      PresheafOfModules.pushforward₀Obj,
      PresheafOfModules.restrictScalars, ModuleCat.restrictScalars]
  all_goals rfl

end HodgeAtoms.Stack
