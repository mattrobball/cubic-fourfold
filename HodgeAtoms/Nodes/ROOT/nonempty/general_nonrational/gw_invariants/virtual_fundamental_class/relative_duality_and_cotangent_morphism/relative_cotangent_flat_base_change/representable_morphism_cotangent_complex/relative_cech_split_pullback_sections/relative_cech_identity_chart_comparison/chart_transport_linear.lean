module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.etale_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_restriction_section_equiv.api
import StacksFrontier.AlgebraicGeometry.Spaces.Pushouts.ThickeningPushoutModuleCharts
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PowerPresentationSequences

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

set_option autoImplicit false

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)

set_option allowUnsafeReducibility true in
attribute [local reducible] HodgeAtoms.dmModulePullback

/-- Pullback along the identity pair of a chart is linear over the functions of the chart. -/
private theorem identityPair_smul (Z : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))
    (c : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (g : globalFunctions c.V.obj)
    (y : ↥(Z.val.obj (op c))) :
    etaleSectionPullbackPub (X' := ofAlgSpace c.V) c.v hY (algebraicSpace_isDeligneMumford c.V)
        Z c (identityChart c.V) (chartIdentityPair hY c) (chartRingSection Y c g • y) =
      chartRingSection (ofAlgSpace c.V) (identityChart c.V)
          (globalFunctionsMap (sliceMap (identityChart c.V)).hom g) •
        etaleSectionPullbackPub (X' := ofAlgSpace c.V) c.v hY (algebraicSpace_isDeligneMumford c.V)
          Z c (identityChart c.V) (chartIdentityPair hY c) y := by
  have h := etaleSectionPullbackPub_smul (X' := ofAlgSpace c.V) c.v hY
    (algebraicSpace_isDeligneMumford c.V) Z c (identityChart c.V) (chartIdentityPair hY c) g y
  rw [chartIdentityPair_fst] at h
  exact h

/-- Transport of chart sections is additive. -/
theorem chartTransport_add (aug : StackInGroupoids.Hom Y X)
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {c : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    (s : (sectionPairPresheaf aug W hX hY).obj (op c))
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (y w : ↥(((etalePullback hX hY aug).obj M).val.obj (op c))) :
    chartTransport hX hY aug s M (y + w) =
      chartTransport hX hY aug s M y + chartTransport hX hY aug s M w := by
  have h : (etaleSquareIso (P := ofAlgSpace c.V) (Q := ofAlgSpace W.V) hX hY
        (algebraicSpace_isDeligneMumford c.V) (algebraicSpace_isDeligneMumford W.V) aug c.v W.v
        (Pseudofunctor.ofPresheafMap s.1.hom) s.2.symm M).hom.val.app (op (identityChart c.V))
        (etaleSectionPullbackPub (X' := ofAlgSpace c.V) c.v hY
          (algebraicSpace_isDeligneMumford c.V) ((etalePullback hX hY aug).obj M) c
          (identityChart c.V) (chartIdentityPair hY c) (y + w)) =
      (etaleSquareIso (P := ofAlgSpace c.V) (Q := ofAlgSpace W.V) hX hY
        (algebraicSpace_isDeligneMumford c.V) (algebraicSpace_isDeligneMumford W.V) aug c.v W.v
        (Pseudofunctor.ofPresheafMap s.1.hom) s.2.symm M).hom.val.app (op (identityChart c.V))
        (etaleSectionPullbackPub (X' := ofAlgSpace c.V) c.v hY
          (algebraicSpace_isDeligneMumford c.V) ((etalePullback hX hY aug).obj M) c
          (identityChart c.V) (chartIdentityPair hY c) y) +
      (etaleSquareIso (P := ofAlgSpace c.V) (Q := ofAlgSpace W.V) hX hY
        (algebraicSpace_isDeligneMumford c.V) (algebraicSpace_isDeligneMumford W.V) aug c.v W.v
        (Pseudofunctor.ofPresheafMap s.1.hom) s.2.symm M).hom.val.app (op (identityChart c.V))
        (etaleSectionPullbackPub (X' := ofAlgSpace c.V) c.v hY
          (algebraicSpace_isDeligneMumford c.V) ((etalePullback hX hY aug).obj M) c
          (identityChart c.V) (chartIdentityPair hY c) w) := by
    rw [etaleSectionPullbackPub_add (X' := ofAlgSpace c.V) c.v hY
      (algebraicSpace_isDeligneMumford c.V) ((etalePullback hX hY aug).obj M) c
      (identityChart c.V) (chartIdentityPair hY c) y w]
    exact ((etaleSquareIso (P := ofAlgSpace c.V) (Q := ofAlgSpace W.V) hX hY
      (algebraicSpace_isDeligneMumford c.V) (algebraicSpace_isDeligneMumford W.V) aug c.v W.v
      (Pseudofunctor.ofPresheafMap s.1.hom) s.2.symm M).hom.val.app
      (op (identityChart c.V))).hom.map_add _ _
  rw [chartTransport_eq, chartTransport_eq, chartTransport_eq]
  refine (congrArg _ h).trans ?_
  exact ofEtaleSection_add _ _ _ _

/-- Transport of chart sections is linear over the global functions of the chart. -/
theorem chartTransport_smul (aug : StackInGroupoids.Hom Y X)
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {c : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    (s : (sectionPairPresheaf aug W hX hY).obj (op c))
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (g : globalFunctions c.V.obj)
    (y : ↥(((etalePullback hX hY aug).obj M).val.obj (op c))) :
    chartTransport hX hY aug s M (chartRingSection Y c g • y) =
      chartFunction c.V g • chartTransport hX hY aug s M y := by
  have h : (etaleSquareIso (P := ofAlgSpace c.V) (Q := ofAlgSpace W.V) hX hY
        (algebraicSpace_isDeligneMumford c.V) (algebraicSpace_isDeligneMumford W.V) aug c.v W.v
        (Pseudofunctor.ofPresheafMap s.1.hom) s.2.symm M).hom.val.app (op (identityChart c.V))
        (etaleSectionPullbackPub (X' := ofAlgSpace c.V) c.v hY
          (algebraicSpace_isDeligneMumford c.V) ((etalePullback hX hY aug).obj M) c
          (identityChart c.V) (chartIdentityPair hY c) (chartRingSection Y c g • y)) =
      chartRingSection (ofAlgSpace c.V) (identityChart c.V)
          (globalFunctionsMap (sliceMap (identityChart c.V)).hom g) •
        (etaleSquareIso (P := ofAlgSpace c.V) (Q := ofAlgSpace W.V) hX hY
          (algebraicSpace_isDeligneMumford c.V) (algebraicSpace_isDeligneMumford W.V) aug c.v W.v
          (Pseudofunctor.ofPresheafMap s.1.hom) s.2.symm M).hom.val.app (op (identityChart c.V))
          (etaleSectionPullbackPub (X' := ofAlgSpace c.V) c.v hY
            (algebraicSpace_isDeligneMumford c.V) ((etalePullback hX hY aug).obj M) c
            (identityChart c.V) (chartIdentityPair hY c) y) := by
    rw [identityPair_smul hY ((etalePullback hX hY aug).obj M) c g y]
    exact ((etaleSquareIso (P := ofAlgSpace c.V) (Q := ofAlgSpace W.V) hX hY
      (algebraicSpace_isDeligneMumford c.V) (algebraicSpace_isDeligneMumford W.V) aug c.v W.v
      (Pseudofunctor.ofPresheafMap s.1.hom) s.2.symm M).hom.val.app
      (op (identityChart c.V))).hom.map_smul _ _
  rw [chartTransport_eq, chartTransport_eq, chartFunction_eq]
  refine (congrArg (ofEtaleSection (A := c.V) (B := W.V) s.1 _) h).trans ?_
  exact ofEtaleSection_smul (A := c.V) (B := W.V) s.1 _ _ _

end HodgeAtoms.Stack
