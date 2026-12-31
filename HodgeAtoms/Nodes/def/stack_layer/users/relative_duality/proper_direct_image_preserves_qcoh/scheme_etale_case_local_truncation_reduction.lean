module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import TauCeti.Algebra.Homology.DerivedCategory.HomologyIn
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.slice_restriction_quasicoherent
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image (unboundedTotalDirectImage)

namespace HodgeAtoms.Stack

universe u

/-- The local truncation reduction for
`def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case`:
for a quasi-compact quasi-separated morphism of schemes `g : Y ⟶ T`, the unbounded
total direct image on small étale sites preserves quasi-coherent cohomology,
assuming (1) it does so on bounded-below complexes whose cohomology is
quasi-coherent in every retained degree, and (2) for every complex `M` with
quasi-coherent cohomology, every degree `q` and every affine étale chart `U`
of `h_T`, some lower truncation `τ≥a M` induces an isomorphism on the
restriction of `H^q` of the direct image to `U`. This is the assembly step in
the proof of Stacks Project, Derived Categories of Spaces, Lemma 75.6.1
(Tag 08FA)(1). -/
@[blueprint "def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_local_truncation_reduction"]
theorem schemeEtaleDirectImagePreservesQcOfBoundedBelowAndLocalStabilization
    {Y T : Scheme.{u}} (g : Y ⟶ T) [QuasiCompact g] [QuasiSeparated g] :
    letI : HasDerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))) := HasDerivedCategory.standard _
    letI : HasDerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))) := HasDerivedCategory.standard _
    letI : (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).Additive := _root_.Child1 _
    (∀ (a : ℤ) (N : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)))),
      DerivedCategory.TStructure.t.IsGE N a →
      (∀ i : ℤ, a ≤ i → SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))
        ((DerivedCategory.homologyFunctor _ i).obj N)) →
      ∀ q : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))
        ((DerivedCategory.homologyFunctor _ q).obj
          ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).obj N))) →
    (∀ (M : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)))),
      DerivedCategory.homologyIn (SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))) M →
      ∀ (q : ℤ) (U : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor),
        IsAffineEtaleObject U →
        ∃ a : ℤ, Nonempty
          (((DerivedCategory.homologyFunctor _
              q).obj ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).obj M)).over U ≅
            ((DerivedCategory.homologyFunctor _
              q).obj ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).obj
                ((DerivedCategory.TStructure.t.truncGE a).obj M))).over U)) →
    ∀ M : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))),
      DerivedCategory.homologyIn (SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))) M →
      DerivedCategory.homologyIn (SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))
        ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).obj M) := by
  intro hb hloc M hM
  letI : HasDerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))) := HasDerivedCategory.standard _
  letI : HasDerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))) := HasDerivedCategory.standard _
  letI : (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).Additive := _root_.Child1 _
  apply (DerivedCategory.homologyIn_iff _).mpr
  intro q
  obtain ⟨I, U, hcover, haff⟩ :=
    dmAffineEtale_coversTop (schemeStack T) (schemeStack_isDeligneMumford T)
  have key : ∀ i : I,
      (((DerivedCategory.homologyFunctor _ q).obj
        ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).obj M)).over (U i)).IsQuasicoherent := by
    intro i
    obtain ⟨a, ⟨eU⟩⟩ := hloc M hM q (U i) (haff i)
    have htrunc : ∀ j : ℤ, a ≤ j →
        SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))
          ((DerivedCategory.homologyFunctor _ j).obj
            ((DerivedCategory.TStructure.t.truncGE a).obj M)) := by
      intro j hj
      haveI : IsIso ((DerivedCategory.homologyFunctor _ j).map
          ((DerivedCategory.TStructure.t.truncGEπ a).app M)) :=
        DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app M hj
      exact (SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))).prop_of_iso
        (asIso ((DerivedCategory.homologyFunctor _ j).map
          ((DerivedCategory.TStructure.t.truncGEπ a).app M)))
        ((DerivedCategory.homologyIn_iff M).mp hM j)
    have hge : DerivedCategory.TStructure.t.IsGE
        ((DerivedCategory.TStructure.t.truncGE a).obj M) a := inferInstance
    have htruncQ := hb a _ hge htrunc q
    have hslice := sliceRestriction_isQuasicoherent _ htruncQ (U i)
    exact (SheafOfModules.isQuasicoherent
      ((ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)).over (U i))).prop_of_iso
      eU.symm hslice
  haveI : ∀ i : I,
      (((DerivedCategory.homologyFunctor _ q).obj
        ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).obj M)).over (U i)).IsQuasicoherent := key
  exact SheafOfModules.IsQuasicoherent.of_coversTop
    ((DerivedCategory.homologyFunctor _ q).obj
      ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).obj M)) U hcover

end HodgeAtoms.Stack
