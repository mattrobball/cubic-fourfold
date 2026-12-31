module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.lemma_b
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_total_qc_weak_serre_aux
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.open_induction
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- **Affine case of Lemma A:** for a quasi-compact quasi-separated morphism `g : Y ⟶ T` of
schemes with `T` affine and a quasi-coherent `M`, every higher right derived functor of the
module direct image along the induced étale ringed-topos morphism at `M` is quasi-coherent.
This is the open induction (`rightDerived_in_of_affine`) at the affine opens, where the
hypothesis is Lemma B at the étale object of each affine open. -/
theorem schemeEtaleRightDerivedPreservesQcAffine {Y T : Scheme.{u}} (g : Y ⟶ T)
    [QuasiCompact g] [QuasiSeparated g] (hT : IsAffine T)
    (M : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)))
    (hM : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) M)
    (n : ℕ) :
    letI : (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).Additive :=
        _root_.Child1 _
    SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))
      (((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g)
        (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).rightDerived n).obj
        M) := by
  letI : (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g)
    (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).Additive :=
      _root_.Child1 _
  haveI : HasBinaryProducts (AlgebraicSpaceEtaleObject
      (schemeStack Y).toSchPseudofunctor) :=
    etaleSite_hasBinaryProducts _ (schemeStack_isDeligneMumford Y)
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace g
  haveI : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated g
  haveI : Stacks.CategoryTheory.ObjectProperty.IsWeakSerreClass (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))) :=
    isWeakSerreClass_isQuasicoherent_smallRing_aux (schemeStack_isDeligneMumford T)
  refine rightDerived_in_of_affine _ _ M (fun U hU => ?_) n
  exact (openDerivedIn_iff_directImageComp _ _ M U).2 (fun m =>
    schemeEtaleDirectImageCompAffinePreservesQc g hT (openEtaleObj (𝟙 Y) U)
      (openEtaleObj_isAffineEtaleObject (𝟙 Y) hU) M hM m)

end HodgeAtoms.Stack
