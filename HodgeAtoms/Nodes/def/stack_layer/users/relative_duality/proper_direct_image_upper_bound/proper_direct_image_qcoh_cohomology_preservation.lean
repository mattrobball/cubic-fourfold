module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe u

/-- The unbounded derived direct image along the induced étale ringed-topos morphism
of a morphism of quasi-compact Deligne–Mumford stacks as in
`proper_direct_image_upper_bound` sends objects with quasi-coherent cohomology to
objects with quasi-coherent cohomology. -/
@[blueprint "stack_proper_direct_image_qcoh_cohomology_preservation"]
theorem properStackDirectImageQcohCohomologyPreservation {X S : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (_hXqc : ∃ A : SmoothAtlas X.toSchPseudofunctor, CompactSpace A.U)
    (_hSqc : ∃ A : SmoothAtlas S.toSchPseudofunctor, CompactSpace A.U)
    (_hXqs : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal X)
    (_hSqs : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal S)
    (f : StackInGroupoids.Hom X S)
    (_hproper : IsRepresentableWith IsProperHom f)
    (_hflat : IsRepresentableWith (HoldsViaSome @Flat) f)
    (_hfp : IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) f)
    (_hScheme : ∀ (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans S.toSchPseudofunctor),
      ∃ (R : SpaceRep f t) (U : Scheme.{u}), Nonempty (R.space ≅ yoneda.obj U)) :
    letI : HasDerivedCategory (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :=
      HasDerivedCategory.standard _
    letI : HasDerivedCategory (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor))) :=
      HasDerivedCategory.standard _
    letI : (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)).Additive :=
      _root_.Child1 (inducedEtaleRingedToposMorphism f hS hX)
    ∀ (E : DerivedCategory (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))),
      (∀ j : ℤ, SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
        ((DerivedCategory.homologyFunctor
          (SheafOfModules.{u + 1}
            (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) j).obj E)) →
      ∀ j : ℤ, SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor))
        ((DerivedCategory.homologyFunctor
          (SheafOfModules.{u + 1}
            (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor))) j).obj
          ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)).obj E)) := by
  letI : HasDerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :=
    HasDerivedCategory.standard _
  letI : HasDerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor))) :=
    HasDerivedCategory.standard _
  letI : (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)).Additive :=
    _root_.Child1 (inducedEtaleRingedToposMorphism f hS hX)
  intro E hE j
  exact directImagePreservesQcOfSchemeCharts f hX hS _hproper _hScheme
    (fun g _ _ => schemeEtaleDirectImagePreservesQc g) E hE j

end HodgeAtoms.Stack
