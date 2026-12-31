module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.uncut_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_comp_iso

public section
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
attribute [local instance] cechSiteHasDerivedCategory
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
/-- A triangle of Čech nerves over a single atlas identifies the two
pullbacks of the base complex on the smaller nerve. -/
theorem bigJFixed_uncut_cech
    {X Y B : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{0}}
    (p : Y ⟶ X) (g : X ⟶ B) (f : Y ⟶ B) (w : p ≫ g = f)
    (K : DerivedCategory (SheafOfModules.{1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf B)))) :
    Nonempty ((ringedToposTotalLeftPullback _ _ (Ringed p)).obj
      ((ringedToposTotalLeftPullback _ _ (Ringed g)).obj K) ≅
      (ringedToposTotalLeftPullback _ _ (Ringed f)).obj K) := by
  obtain ⟨e,_⟩ := SimplicialSpaceEtaleSite.ringedToposMorphism_comp_iso g p f w.symm
  have hg := ringedToposTotalLeftPullback_coherence.{1}.2.1 (Ringed g)
  have hp := ringedToposTotalLeftPullback_coherence.{1}.2.1 (Ringed p)
  have hf := ringedToposTotalLeftPullback_coherence.{1}.2.1 (Ringed f)
  have hc := ringedToposTotalLeftPullback_coherence.{1}.2.1 ((Ringed g).comp (Ringed p))
  let := hg.choose
  let := hp.choose
  let := hf.choose
  let := hc.choose
  let := hg.choose_spec
  let := hp.choose_spec
  let := hf.choose_spec
  let := hc.choose_spec
  exact ⟨((totalPullbackCompositionComparison (Ringed g) (Ringed p)).symm ≪≫
    (totalPullbackTwoMorphismComparison e).symm).app K⟩

end HodgeAtoms.Stack
