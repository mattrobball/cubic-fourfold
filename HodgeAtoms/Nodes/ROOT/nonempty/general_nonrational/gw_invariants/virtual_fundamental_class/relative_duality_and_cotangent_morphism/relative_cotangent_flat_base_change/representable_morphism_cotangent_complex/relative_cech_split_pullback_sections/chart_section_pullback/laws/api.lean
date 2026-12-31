module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
public section
open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe u
attribute [local instance] CategoryTheory.uliftCategory

/-- The public section pullback used in the composition laws agrees with
the section pullback used in the étale postcomposition comparison. -/
theorem etaleSectionPullbackPub_eq_etaleSectionPullback {X X' : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (s : (sectionPairPresheaf φ V hX hX').obj (op W))
    (x : ↥(M.val.obj (op V))) :
    etaleSectionPullbackPub φ hX hX' M V W s x = etaleSectionPullback φ hX hX' M V W s x := by
  unfold etaleSectionPullbackPub
  rfl
end HodgeAtoms.Stack
