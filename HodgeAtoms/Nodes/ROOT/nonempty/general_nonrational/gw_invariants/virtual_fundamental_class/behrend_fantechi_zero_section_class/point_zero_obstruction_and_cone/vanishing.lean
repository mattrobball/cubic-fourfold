module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.isZero_ihom_of_isZero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.assembly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.sheaf_differentials_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.scheme_differential_pair_relative_differentials_spec_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_identity_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».scheme_etale.base_isZero
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u w

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option synthInstance.maxSize 512

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- The total left derived module pullback along a morphism of ringed topoi sends zero objects to
zero objects. -/
@[blueprint "is_zero_ringed_topos_total_left_pullback_obj"]
theorem isZero_ringedToposTotalLeftPullback_obj
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w}) (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    {E : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))} (hE : IsZero E) :
    IsZero ((ringedToposTotalLeftPullback R S φ).obj E) := by
  obtain ⟨hShift, hTri⟩ := (ringedToposTotalLeftPullback_structures R S φ).1
  let _ : (ringedToposTotalLeftPullback R S φ).CommShift ℤ := hShift
  have : (ringedToposTotalLeftPullback R S φ).IsTriangulated := hTri
  exact (ringedToposTotalLeftPullback R S φ).map_isZero hE

/-- The total right derived module direct image along a morphism of ringed topoi sends zero objects
to zero objects. -/
@[blueprint "is_zero_unbounded_total_direct_image_obj"]
theorem isZero_unboundedTotalDirectImage_obj
    {C D : Type 1} [SmallCategory.{1} C] [SmallCategory.{1} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{1}} {S : Sheaf K CommRingCat.{1}} (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf S))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R))]
    {E : DerivedCategory (SheafOfModules.{1} (ringCatSheaf S))} (hE : IsZero E) :
    IsZero ((unboundedTotalDirectImage φ).obj E) := by
  obtain ⟨hShift, hTri⟩ := unboundedTotalDirectImage_commShift_isTriangulated φ
  let _ : (unboundedTotalDirectImage φ).CommShift ℤ := hShift
  have : (unboundedTotalDirectImage φ).IsTriangulated := hTri
  exact (unboundedTotalDirectImage φ).map_isZero hE

/-- The sheaf of relative differentials of the identity of a scheme, on the small étale site of its
stack, is zero. -/
@[blueprint "is_zero_scheme_stack_identity_differentials"]
theorem isZero_schemeStackMap_id_differentials (X : Scheme.{u})
    (hX hX' : IsDeligneMumford (schemeStack X)) :
    IsZero (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap (𝟙 X)) hX hX').structureMap).1 := by
  have hid : schemeStackMap (𝟙 X) =
      Pseudofunctor.StrongTrans.id (schemeStack X).toSchPseudofunctor :=
    strongTrans_eq_of_pt (P := yoneda.obj X) (fun _ _ => by
      rw [HodgeAtoms.schemeStackMap_def, yoneda.map_id]; rfl)
  rw [hid]
  apply sheafDifferentialPair_isZero_of_isLocallySurjective
  have hcomp := (etaleRingedToposIdentityIso (schemeStack X) hX).structureMap_compat
  have : IsIso (inducedEtaleRingedToposMorphism
      (Pseudofunctor.StrongTrans.id (schemeStack X).toSchPseudofunctor) hX hX').structureMap := by
    rw [← hcomp]
    have : IsIso (RingedToposMorphism.id (Ret[schemeStack X])).structureMap := by
      dsimp only [RingedToposMorphism.id]
      infer_instance
    infer_instance
  infer_instance

/-- The algebraic tangent sheaf of `Spec R` over itself is zero. -/
@[blueprint "is_zero_dual_relative_differentials_spec_self"]
theorem isZero_dual_relativeDifferentials_spec_self (R : Type) [CommRing R] :
    letI : (Spec (CommRingCat.of R)).Over (Spec (CommRingCat.of R)) := ⟨𝟙 _⟩
    IsZero (SheafOfModules.dual ((Spec (CommRingCat.of R)).relativeDifferentials R)) := by
  let _ : (Spec (CommRingCat.of R)).Over (Spec (CommRingCat.of R)) := ⟨𝟙 _⟩
  obtain ⟨e⟩ := schemeDifferentialPair_relativeDifferentials_specIso
    (R := R) (Y := Spec (CommRingCat.of R))
  have h : FormallyUnramified (Spec (CommRingCat.of R) ↘ Spec (CommRingCat.of R)) :=
    inferInstanceAs (FormallyUnramified (𝟙 (Spec (CommRingCat.of R))))
  have h0 := (schemeDifferentialPair_isZero_of_formallyUnramified
    (Spec (CommRingCat.of R) ↘ Spec (CommRingCat.of R))).of_iso e.symm
  exact isZero_ihom_of_isZero h0 _

section Obstruction

attribute [local instance] HasDerivedCategory.standard

variable {Y U M : StackInGroupoids.{0}} (F : StackInGroupoids.Hom U Y)
  (π : StackInGroupoids.Hom U M)
  (hY : IsDeligneMumford Y) (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
  {Ω : DifferentialStackModules Y}

/-- If the coefficient sheaf `Ω` is zero, so is the derived direct image of the pulled-back
derived dual of `Ω`. -/
@[blueprint "is_zero_direct_image_pullback_tangent"]
theorem isZero_directImage_pullback_tangent (hΩ : IsZero Ω) :
    letI := (derivedSheafMonoidalClosed (Ret[Y])).some
    IsZero ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).obj
      ((dmStackDerivedPullback F hY hU).obj
        ((ihom ((DerivedCategory.singleFunctor (DifferentialStackModules Y) 0).obj Ω)).obj
          (𝟙_ Der[Y])))) := by
  let _ := (derivedSheafMonoidalClosed (Ret[Y])).some
  apply isZero_unboundedTotalDirectImage_obj
  rw [dmStackDerivedPullback_eq]
  apply isZero_ringedToposTotalLeftPullback_obj
  exact isZero_ihom_of_isZero
    ((DerivedCategory.singleFunctor (DifferentialStackModules Y) 0).map_isZero hΩ) _

/-- If the coefficient sheaf `Ω` is zero, the obstruction complex is zero. -/
@[blueprint "is_zero_relative_map_obstruction_complex"]
theorem isZero_relativeMapObstructionComplex (hΩ : IsZero Ω) :
    IsZero (relativeMapObstructionComplex F π hY hU hM Ω) := by
  rw [relativeMapObstructionComplex_eq]
  let _ := (derivedSheafMonoidalClosed (Ret[M])).some
  exact isZero_ihom_of_isZero (isZero_directImage_pullback_tangent F π hY hU hM hΩ) _

end Obstruction

end HodgeAtoms.Stack
