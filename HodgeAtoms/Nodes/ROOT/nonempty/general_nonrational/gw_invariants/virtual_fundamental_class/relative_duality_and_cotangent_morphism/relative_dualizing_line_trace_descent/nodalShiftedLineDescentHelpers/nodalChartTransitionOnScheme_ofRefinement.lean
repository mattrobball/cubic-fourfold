module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLineTests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.schemeTransition

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.schemeTransition.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.transitionPullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.related_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.common_iso.api

import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v u₁ v₁
local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => Sheaf.modulePullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


set_option allowUnsafeReducibility true in
attribute [local reducible] HodgeAtoms.dmModulePullback

variable {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}

/-- On a chart refinement the transition from the curve map to the identity equals scheme nodal line base change after the identity comparison. -/
theorem nodalChartTransitionOnScheme_ofRefinement {U V : NodalSchemeChart f}
    (r : NodalChartRefinement U V) :
    let e_r : Cell(schemeStack V.curve, X;
        (schemeStackMap r.curveMap).vcomp U.toCurve,
        (schemeStackMap (𝟙 V.curve)).vcomp V.toCurve) :=
      r.curveCell ≪≫ (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) V.toCurve).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
          (@eqToIso _ (Pseudofunctor.StrongTrans.homCategory
            (F := (schemeStack V.curve).toSchPseudofunctor)
            (G := (schemeStack V.curve).toSchPseudofunctor))
            _ _ (schemeStackMap_id_eq V.curve).symm) V.toCurve
    (nodalChartTransitionOnScheme U V V.curve r.curveMap (𝟙 V.curve) e_r).hom ≫
        (etaleModuleTwoIso
          (@eqToIso _ (Pseudofunctor.StrongTrans.homCategory
            (F := (schemeStack V.curve).toSchPseudofunctor)
            (G := (schemeStack V.curve).toSchPseudofunctor))
            _ _ (schemeStackMap_id_eq V.curve)) DM[V.curve] DM[V.curve]).hom.app V.etaleLine ≫
        (etaleModuleIdIso (schemeStack V.curve) DM[V.curve]).hom.app V.etaleLine =
      (schemeNodalEtaleLineBaseChangeIso U.prestable r.cartesian).hom := by
  intro e
  let A := nodalCommonPullbackOfCell U V V.curve r.curveMap (𝟙 V.curve) e
  let D := A.val
  have hy : D.toV ≫ V.family = D.proj ≫ V.family := by
    rw [D.sqV.w, Category.id_comp]
  have h := A.property D.curve (𝟙 D.curve)
  simp only [Category.id_comp] at h
  have he := nodalChartRelated_refinement r D.proj D.toV hy
    (@eqToIso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack V.curve).toSchPseudofunctor)
      (G := (schemeStack V.curve).toSchPseudofunctor))
      _ _ (schemeStackMap_id_eq V.curve).symm)
  have hk : D.toV ≫ r.curveMap = D.toU :=
    nodalChartRelated_unique V U _ (nodalChartRelated_symm U V _ he)
      (nodalChartRelated_symm U V _ h)
  rw [nodalChartTransitionOnScheme_def, transitionOfCommonPullback_refinement r.cartesian D hk]
  exact nodalRefinementUnit r.curveMap U.etaleLine V.etaleLine
    (schemeNodalEtaleLineBaseChangeIso U.prestable r.cartesian).hom DM[V.curve]

end HodgeAtoms
