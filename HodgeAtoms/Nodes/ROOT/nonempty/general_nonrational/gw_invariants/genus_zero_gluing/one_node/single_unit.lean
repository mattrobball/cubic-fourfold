module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.single_unit_comparison
import HodgeAtoms.Nodes.def.stack_layer.representable_with.api
import HodgeAtoms.Nodes.def.chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.affine_base_change
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.restriction.presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.single_mate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.single_mate_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.ringed_topos_cochain_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_representable_base
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.affine_pullback_sections.affine_space_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_square
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.structure_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.piece_unit

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
local notation "Pull(" f "," hS "," hX ")" =>
  Sheaf.modulePullbackDirectImageAdjunction _ _ (inducedEtaleRingedToposMorphism f hS hX)
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)


/-- The representing spaces of a closed immersion over schemes are affine over the test. -/
theorem closedImmersionAffineTest {U P : StackInGroupoids.{0}}
    (l : StackInGroupoids.Hom P U) (hl : HodgeAtoms.Stack.IsClosedImmersion l) :
    IsRepresentableWith affineOverTest l := by
  obtain ⟨a,b,r⟩ := (isRepresentableWith_iff l).mp ((isClosedImmersion_iff_isRepresentableWith l).mp hl)
  refine (isRepresentableWith_iff l).mpr ⟨a,b,fun T t => ?_⟩
  obtain ⟨R,hR⟩ := r T t
  let g := 𝟙 (yoneda.obj T)
  have h := hR.rep.isPullback g
  have := h.isIso_fst_of_isIso (by unfold g; infer_instance)
  refine ⟨R,hR.rep.pullback g,asIso (hR.rep.fst g),?_⟩
  change IsAffineHom (yoneda.preimage (hR.rep.fst g ≫ R.toBase))
  rw [h.w, Category.comp_id, yoneda.preimage_map]
  have : AlgebraicGeometry.IsClosedImmersion (hR.rep.snd g) := hR.property_snd g
  infer_instance

open TauCeti.SheafOfModules (ringCatSheaf)
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

/-- The unit comparison for a finite locally free module whose pullback has
no higher direct images. -/
theorem singleUnitOfVanishing {C D : Type 1} [SmallCategory.{1} C] [SmallCategory.{1} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{1}} {S : Sheaf K CommRingCat.{1}}
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf S))]
    (φ : RingedToposMorphism R S) [(moduleDirectImage φ).Additive]
    (N : SheafOfModules.{1} (ringCatSheaf R))
    (hN : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) N)
    (hv : ∀ j : ℤ, j ≠ 0 → IsZero ((DerivedCategory.homologyFunctor _ j).obj
      ((unboundedTotalDirectImage φ).obj
        ((DerivedCategory.singleFunctor _ 0).obj ((modulePullback R S φ).obj N))))) :
    ∃ ε : (unboundedTotalDirectImage φ).obj ((ringedToposTotalLeftPullback R S φ).obj
        ((DerivedCategory.singleFunctor _ 0).obj N)) ≅
        (DerivedCategory.singleFunctor _ 0).obj
          ((moduleDirectImage φ).obj ((modulePullback R S φ).obj N)),
      (derivedPullbackDirectImageAdjunction R S φ).derivedAdj.unit.app _ ≫ ε.hom =
        (DerivedCategory.singleFunctor _ 0).map ((modulePullbackDirectImageAdjunction R S φ).unit.app N) := by
  have := (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  obtain ⟨ρ,hc,hρ⟩ := exists_directImageCochainUnit φ
  have hb := HodgeAtoms.isIso_directImageCochainUnit_single φ ρ hρ ((modulePullback R S φ).obj N) hv 0
  have ha := HodgeAtoms.isIso_pullbackCochainComparison_single_of_finiteLocallyFree φ N hN 0
  exact singleUnitComparison (modulePullbackDirectImageAdjunction R S φ)
    (derivedPullbackDirectImageAdjunction R S φ).derivedAdj
    (ringedToposPullbackCochainComparison R S φ) ρ hc N ha hb

/-- For a vector bundle on `U` in degree zero, the derived unit of a closed immersion is the unit of
sheaves of modules. -/
theorem exists_single_unit {U P : StackInGroupoids.{0}} (hU : IsDeligneMumford U)
    (hP : IsDeligneMumford P) (l : StackInGroupoids.Hom P U) (hl : HodgeAtoms.Stack.IsClosedImmersion l)
    (N : DifferentialStackModules U)
    (hN : SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf Ret[U]) N) :
    ∃ ε : (R*(l,hU,hP)).obj ((dmStackDerivedPullback l hU hP).obj
          ((DerivedCategory.singleFunctor (DifferentialStackModules U) 0).obj N)) ≅
        (DerivedCategory.singleFunctor (DifferentialStackModules U) 0).obj
          ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism l hU hP)).obj
            ((Sheaf.modulePullback Ret[U] Ret[P] (inducedEtaleRingedToposMorphism l hU hP)).obj N)),
      (adj(l,hU,hP)).unit.app _ ≫ ε.hom =
        (DerivedCategory.singleFunctor (DifferentialStackModules U) 0).map (Pull(l,hU,hP).unit.app N) := by
  have := (modulePullback_moduleDirectImage_additive l hU hP).2
  have hq := HodgeAtoms.Stack.modulePullback_isQuasicoherent l hU hP N
    (HodgeAtoms.isQuasicoherent_of_isFiniteLocallyFree_dm N hN)
  exact singleUnitOfVanishing (inducedEtaleRingedToposMorphism l hU hP) N hN
    (HodgeAtoms.affine_directImage_single_isZero_of_ne hP hU
      (closedImmersionAffineTest l hl) _ hq)

end HodgeAtoms.Stack
