module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_restriction_section_equiv
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_restriction_section_equiv

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

set_option autoImplicit false

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)

/-- The space map of the identity pair of a chart. -/
theorem chartIdentityPair_fst (c : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :
    (chartIdentityPair hY c).1 = sliceMap (identityChart c.V) := by
  rfl

/-- The 2-cell of the identity pair of a chart is, at every point, the image of an
arrow between two equal points of the chart. -/
theorem chartIdentityPair_snd_app (c : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (Q : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ) (x : (identityChart c.V).V.obj.obj Q.as) :
    ∃ δ : (ULift.up (Discrete.mk ((chartIdentityPair hY c).1.hom.app Q.as x)) :
        (ofAlgSpace c.V).toSchPseudofunctor.obj Q) ⟶
      ((identityChart c.V).v.app Q).toFunctor.obj (ULift.up (Discrete.mk x)),
    ((chartIdentityPair hY c).2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk x)) =
      (c.v.app Q).toFunctor.map δ :=
  ⟨𝟙 _, ((c.v.app Q).toFunctor.map_id _).symm⟩

/-- Pullback of sections at the identity pair of a chart is bijective. -/
theorem chartIdentityPair_pullback_bijective
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (Z : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))) :
    Function.Bijective (fun z : ↥(Z.val.obj (op W)) =>
      etaleSectionPullbackPub (X := Y) (X' := ofAlgSpace W.V) W.v hY
        (algebraicSpace_isDeligneMumford W.V) Z W (identityChart W.V)
        (chartIdentityPair hY W) z) :=
  chartIdentityPullback_bijective hY W Z

end HodgeAtoms.Stack
