module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.CategoryTheory.Sites.Modules.ConormalSequence.Sheaf
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.from_triangles
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmCotangentPresentationIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_etale_cotangent_complex.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.sheaf_conormal_iso
import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.cotangent_epi_neg_one.conormal_sheaf
import StacksFrontier.Deformation.ToposThickening.CotangentObstructionBaseChange

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
seal structureSheafCommRing inducedEtaleRingedToposMorphism in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Identify degree minus one of the relative cotangent presentation of a
closed immersion with the conormal module via the small étale site. -/
theorem coneSpecialization_conormalIso {S : Scheme.{0}} {W M : StackOver S}
    (hW : IsDeligneMumford W.X) (hM : IsDeligneMumford M.X)
    (w : StackOver.Hom W M) (closed : HodgeAtoms.Stack.IsClosedImmersion w.left)
    (I : RelativeDmCotangentPresentation w.left) :
    Nonempty ((DerivedCategory.homologyFunctor (DifferentialStackModules W.X) (-1)).obj
      (I.cotangentObject hW hM.isAlgebraicStack) ≅ dmConormalModule w.left hM hW) := by
  let F := DerivedCategory.homologyFunctor (DifferentialStackModules W.X) (-1)
  let α : (Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism w.left hM hW).geometric).obj
      (structureSheafCommRing M.X.toSchPseudofunctor) ⟶
      structureSheafCommRing W.X.toSchPseudofunctor := (inducedEtaleRingedToposMorphism w.left hM hW).structureMap
  let J := etaleTopology W.X.toSchPseudofunctor
  have : Presheaf.IsLocallySurjective J α.hom :=
    isLocallySurjective_structureMap_of_isClosedImmersion hM hW closed
  let c := (dmConormalModule_iso_conormalSheaf M W hM hW w.left closed).choose
  let j := (coneSpecialization_sheafConormalIso (J := J) α (ha := this)).some
  let i := dmCotangentPresentationIso hW hM w.left I
  let d := eqToIso (dmEtaleCotangentComplex_eq w.left hW hM)
  let K := cotangentCochainComplexOfSheafMap.{1} α
  let a := F.mapIso (i.symm ≪≫ d)
  let b := (DerivedCategory.homologyFunctorFactors (DifferentialStackModules W.X) (-1)).app K
  let z := j ≪≫ c.symm
  exact ⟨a ≪≫ b ≪≫ z⟩

end HodgeAtoms
