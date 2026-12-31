module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.CategoryTheory.Sites.Modules.ConormalSequence.Sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_space.cotangentComplexBridge
import StacksFrontier.Deformation.ToposThickening.CotangentObstructionBaseChange

public section
open CategoryTheory HodgeAtoms.Stack
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- The small-site cotangent cochain complex has conormal homology in
degree minus one for a locally surjective structure map. -/
theorem coneSpecialization_sheafConormalIso
    {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
    {A B : Sheaf J CommRingCat.{1}} (α : A ⟶ B) [ha : Presheaf.IsLocallySurjective J α.hom] :
    Nonempty ((cotangentCochainComplexOfSheafMap.{1} α).homology (-1) ≅
      Stacks.Sites.Conormal.conormalSheaf.{1,1,1,0} J A B α) := by
  have hJ := Stacks.CategoryTheory.Sheaf.wEqualsLocallyBijective_commRingCat.{1,1,1} J
  obtain ⟨r⟩ := cotangentCochainComplexOfSheafMap_iso_stacksCotangentComplex α
  let j := @Stacks.CategoryTheory.Sheaf.cotangentComplexHomologyNegOneIsoConormal.{1,1,1}
    _ _ J _ _ α ha hJ
  exact ⟨(HomologicalComplex.homologyFunctor _ _ (-1)).mapIso r ≪≫ j⟩

end HodgeAtoms
