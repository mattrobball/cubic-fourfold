module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pull_composite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_restriction_section_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws.api
public section
open CategoryTheory Opposite TauCeti.AlgebraicGeometry AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Sheaf MonoidalCategory Functor.Monoidal
open scoped Pseudofunctor.StrongTrans
open scoped Bicategory

/-- Restricting the original section by a chart arrow and transporting
through its cell computes the section on the transported pair. -/
theorem bigJFixed_pull_arrow {X Y : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {f g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (α : f ≅ g)
    (M : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (V D : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (q : (sectionPairPresheaf g V hX hY).obj (op W))
    (r : (sectionPairPresheaf f D hX hY).obj (op W))
    (a : D ⟶ V)
    (ha : ((sectionPairFunctor f hX hY).map a).hom.app (op W) r =
      ⟨q.1, q.2 ≪≫ Bicategory.whiskerLeftIso W.v α.symm⟩)
    (s : M.val.obj (op V)) :
    etaleSectionPullback g hX hY M V W q s =
      ((etaleModuleTwoIso α hX hY).hom.app M).val.app (op W)
        (etaleSectionPullback f hX hY M D W r (M.val.map a.op s)) := by
  have he := etaleSectionPullbackPub_map_chart f hX hY M a W r s
  rw [ha] at he
  simp only [etaleSectionPullbackPub_eq_etaleSectionPullback] at he
  rw [he,etaleModuleTwoIso_eq]
  exact (etaleSectionPullback_twoIso hX hY α M V W q s).symm
end HodgeAtoms.Stack
