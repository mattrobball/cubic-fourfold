module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_representable_base
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedDirectImageUnitIso.higher_vanishing
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.direct_image_upper_bound
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_upper_truncation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.representable_flat_induces_ringed_topos_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback.germ
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat

/-!
# Cohomological amplitude of direct images along affine morphisms of stacks
-/

public section

open CategoryTheory Limits Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

attribute [local instance] _root_.Child1 smallEtaleHasDerivedCategory

local notation "O(" X ")" =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

local notation "Φ(" h ", " hX ", " hY ")" => inducedEtaleRingedToposMorphism h hX hY

/-- A morphism from a scheme stack whose map of schemes is flat is representable flat. -/
theorem representableFlat_of_flat_preimage {Z S : Scheme.{u}}
    (z : StackInGroupoids.Hom (schemeStack Z) (schemeStack S))
    (hz : Flat (yoneda.preimage
      (homOfStrongTrans (X := yoneda.obj Z) (Y := yoneda.obj S) z))) :
    IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) z := by
  have h : HodgeAtoms.schemeStackMap (yoneda.preimage
      (homOfStrongTrans (X := yoneda.obj Z) (Y := yoneda.obj S) z)) = z := by
    rw [HodgeAtoms.schemeStackMap_def, yoneda.map_preimage]
    exact rcspbOfPresheafMapHomOfStrongTrans (A := AlgSpace.ofScheme.obj Z)
      (B := AlgSpace.ofScheme.obj S) z
  haveI := hz
  rw [← h]
  exact schemeStackMap_representableFlat _

/-- Pullback of modules along a representable flat morphism of Deligne–Mumford stacks is exact. -/
theorem representableFlat_modulePullback_exact {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hflat : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) g) :
    PreservesFiniteLimits (Sheaf.modulePullback.{u + 1} _ _ Φ(g, hX, hX')) ∧
      PreservesFiniteColimits (Sheaf.modulePullback.{u + 1} _ _ Φ(g, hX, hX')) := by
  let φ := Φ(g, hX, hX')
  let α := (sheafCompose _ (forget₂ CommRingCat RingCat.{u + 1})).map φ.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1} _).inv.app (ringCatSheaf
      (structureSheafCommRing X'.toSchPseudofunctor))
  let : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 _) α.hom)
  let : (SheafOfModules.pushforward α).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{u + 1}
      (F := 𝟭 _) (J := _) (K := _) α).isRightAdjoint
  exact (Sheaf.modulePullback_preserves_flat _ _ φ).2
    (representableFlat_induces_ringedToposFlat _ hX hX' hflat)

/-- The derived direct image along a morphism represented by affine schemes has no positive
cohomology on a quasi-coherent module in degree zero. -/
theorem affine_directImage_single_isZero {P Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom P Y) (hY : IsDeligneMumford Y) (hP : IsDeligneMumford P)
    (hf : IsRepresentableWith affineOverTest.{u} f)
    (N : SheafOfModules.{u + 1} (O(P))) (hN : N.IsQuasicoherent) (q : ℤ) (hq : 0 < q) :
    IsZero ((DerivedCategory.homologyFunctor (SheafOfModules.{u + 1} (O(Y))) q).obj
      ((unboundedTotalDirectImage Φ(f, hY, hP)).obj
        ((DerivedCategory.singleFunctor _ 0).obj N))) :=
  HodgeAtoms.directImage_single_homology_isZero_of_charts f hY hP
    (fun V hV => exists_affine_cartesian_chart f hY hP hf V hV) N hN q hq

/-- The derived direct image along a morphism represented by affine schemes preserves upper
bounds of quasi-coherent cohomology. -/
theorem affine_directImage_isLE {P Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom P Y) (hY : IsDeligneMumford Y) (hP : IsDeligneMumford P)
    (hf : IsRepresentableWith affineOverTest.{u} f)
    (E : DerivedCategory (SheafOfModules.{u + 1} (O(P)))) (n : ℤ)
    (hE : ∀ j : ℤ, ((DerivedCategory.homologyFunctor _ j).obj E).IsQuasicoherent)
    (hn : E.IsLE n) : ((unboundedTotalDirectImage Φ(f, hY, hP)).obj E).IsLE n :=
  HodgeAtoms.isLE_directImage_of_single_isZero f hP hY (affineRepresentable_qcSeparated f hf)
    (affineRepresentable_scheme f hf)
    (fun N hN i hi => affine_directImage_single_isZero f hY hP hf N hN i hi) E n hE hn

end HodgeAtoms.Stack
