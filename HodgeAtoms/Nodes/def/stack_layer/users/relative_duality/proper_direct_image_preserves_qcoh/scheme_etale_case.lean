module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import TauCeti.Algebra.Homology.DerivedCategory.HomologyIn
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Data.Int.Interval
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_local_truncation_reduction
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_upper_truncation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_local_stabilization
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import StacksFrontier.Algebra.Homology.DerivedCategory.Ext.HomologicalDualityAmplitude

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image (unboundedTotalDirectImage)

namespace HodgeAtoms.Stack

universe u


/-- For a quasi-compact quasi-separated morphism of schemes `g : Y ⟶ T`, the unbounded total
direct image on small étale sites sends complexes with quasi-coherent cohomology to complexes with
quasi-coherent cohomology. This is Stacks Project, Derived Categories of Spaces, Lemma 75.6.1
(Tag 08FA), applied to schemes viewed as algebraic spaces. -/
@[blueprint "def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case"]
theorem schemeEtaleDirectImagePreservesQc {Y T : Scheme.{u}} (g : Y ⟶ T)
    [QuasiCompact g] [QuasiSeparated g] :
    letI : HasDerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))) := HasDerivedCategory.standard _
    letI : HasDerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))) := HasDerivedCategory.standard _
    letI : (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).Additive := _root_.Child1 _
    ∀ M : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))),
      DerivedCategory.homologyIn (SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))) M →
      DerivedCategory.homologyIn (SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))
        ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).obj M) := by
  apply schemeEtaleDirectImagePreservesQcOfBoundedBelowAndLocalStabilization g
  · intro a N hGE hQC q
    letI : HasDerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))) := HasDerivedCategory.standard _
    letI : HasDerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))) := HasDerivedCategory.standard _
    letI : (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).Additive := _root_.Child1 _
    haveI : DerivedCategory.TStructure.t.IsGE N a := hGE
    have hKGE : DerivedCategory.TStructure.t.IsGE
        ((DerivedCategory.TStructure.t.truncLT (q + 1)).obj N) a :=
      Stacks.HomologicalDuality.isGE_truncLT N (q + 1) a
    have hKLE : DerivedCategory.TStructure.t.IsLE
        ((DerivedCategory.TStructure.t.truncLT (q + 1)).obj N) q :=
      DerivedCategory.TStructure.t.isLE_truncLT_obj N (q + 1) q
    have hKQC : ∀ i : ℤ, a ≤ i → i ≤ q →
        SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))
          ((DerivedCategory.homologyFunctor _ i).obj
            ((DerivedCategory.TStructure.t.truncLT (q + 1)).obj N)) := by
      intro i hi hiq
      haveI : IsIso ((DerivedCategory.homologyFunctor _ i).map
          ((DerivedCategory.TStructure.t.truncLTι (q + 1)).app N)) :=
        DerivedCategory.isIso_homologyFunctor_map_truncLTι_app N (show i < q + 1 by omega)
      exact (SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))).prop_of_iso
        (asIso ((DerivedCategory.homologyFunctor _ i).map
          ((DerivedCategory.TStructure.t.truncLTι (q + 1)).app N))).symm (hQC i hi)
    have hFK := schemeEtaleDirectImagePreservesQcOfFiniteInterval g a q
      ((DerivedCategory.TStructure.t.truncLT (q + 1)).obj N) hKGE hKLE hKQC
    haveI : IsIso ((DerivedCategory.homologyFunctor _ q).map
        ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).map
          ((DerivedCategory.TStructure.t.truncLTι (q + 1)).app N))) :=
      isIso_homologyFunctor_map_unboundedTotalDirectImage_truncLTι_app
        (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y)) N q
    exact (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))).prop_of_iso
      (asIso ((DerivedCategory.homologyFunctor _ q).map
        ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).map
          ((DerivedCategory.TStructure.t.truncLTι (q + 1)).app N)))) hFK
  · exact schemeEtaleDirectImagePreservesQcLocalStabilization g

end HodgeAtoms.Stack
