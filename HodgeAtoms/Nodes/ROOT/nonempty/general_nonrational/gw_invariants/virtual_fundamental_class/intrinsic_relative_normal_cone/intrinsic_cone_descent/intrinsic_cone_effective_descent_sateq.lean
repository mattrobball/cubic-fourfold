module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.equivariant_cone_chart_restriction_public.EquivariantConeChartRestriction
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_poset
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_effectivity_saturated_image_closed_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_effectivity_morphism_identifies
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates.api
import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_projections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_pointwise_unit_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_pointwise_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_pointwise_assoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_pointwise_unit_public.pullbackPointwiseUnit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.points.map

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.intrinsic_cone_effective_descent_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.descent
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct
open HodgeAtoms.IntrinsicConeDescent

namespace HodgeAtoms.Stack

set_option cleanup.letToHave false in
/-- The saturated image of every chart inclusion, not only the atlas charts, is the
inverse image of the descended closed substack: check on an atlas étale cover, where
the two-chart compatibility identifies the chart pieces. -/
theorem intrinsicConeEffectiveDescentSatEqAll {Base : Scheme.{0}} {X S : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X S} {pX : StackInGroupoids.Hom X (schemeStack Base)}
    (chartModel : CotangentNormalSheafCharts p pX)
    (localInclusions : RelativeConeLocalInclusions chartModel)
    (hX : IsDeligneMumford X)
    (hOverlap :
      ∀ {W : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) X}
        (b c : RelativeConeChartLift (p := p) w),
        saturatedImage (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (localInclusions.j b.chart).φ
          (coneNormalOver chartModel.projection b)) =
        saturatedImage (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (localInclusions.j c.chart).φ
          (coneNormalOver chartModel.projection c)))
    {U0 : Scheme.{0}} (cOf : U0 → RelativeConeEmbeddingChart p)
    (Dl : ∀ ξ, ClosedSubstack (twoFibreProductStack chartModel.projection (cOf ξ).toSource))
    (hDl : ∀ ξ, (Dl ξ).objects = saturatedImage (localInclusions.j (cOf ξ)).φ)
    (Eglob : ClosedSubstack chartModel.normal)
    (hsatEq : ∀ ξ, saturatedImage (localInclusions.j (cOf ξ)).φ =
      inverseImage (TauCeti.Stack.twoFiberProduct.fst chartModel.projection (cOf ξ).toSource)
        Eglob.objects)
    (hvSurj : ∀ (T : Scheme.{0}) (x : X.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ R : Scheme.Cover.{0, 0} Scheme.etalePrecoverage T, ∀ a : R.I₀,
        ∃ ξ : U0, (saturatedImage (cOf ξ).toSource).prop ⟨op (R.X a)⟩
          (((X.toSchPseudofunctor.map (R.f a).op.toLoc).toFunctor.obj x))) :
    ∀ c : RelativeConeEmbeddingChart p,
      saturatedImage (localInclusions.j c).φ =
        inverseImage (TauCeti.Stack.twoFiberProduct.fst chartModel.projection c.toSource)
          Eglob.objects := by
  have hDcExists : ∀ c : RelativeConeEmbeddingChart p,
      ∃ D : ClosedSubstack (twoFibreProductStack chartModel.projection c.toSource),
        D.objects = saturatedImage (localInclusions.j c).φ := fun c =>
    closedSubstack_etale_descent_effectivity_saturated_image_closed_substack _
      (localInclusions.jClosedImmersion c)
  choose Dc hDc using hDcExists
  intro c
  rw [← hDc c]
  show (⟨(Dc c).objects.prop⟩ :
      (twoFibreProductStack chartModel.projection c.toSource).toSchPseudofunctor.ObjectProperty) =
    ⟨(inverseImage (TauCeti.Stack.twoFiberProduct.fst chartModel.projection c.toSource)
      Eglob.objects).prop⟩
  congr 1
  funext ⟨⟨T⟩⟩ pt
  apply propext
  obtain ⟨z, y, e⟩ := pt
  erw [inverseImage_prop_iff]
  obtain ⟨R, hR⟩ := hvSurj T ((chartModel.projection.app ⟨op T⟩).toFunctor.obj z)
  rw [(ClosedSubstack.prop_iff_of_etaleCover (Dc c) R ⟨z, y, e⟩)]
  erw [(ClosedSubstack.prop_iff_of_etaleCover Eglob R z)]
  constructor
  · intro h a
    obtain ⟨ξ, hξ⟩ := hR a
    obtain ⟨yξ, ⟨eξ⟩⟩ := (saturatedImage_prop_iff _ _ _).mp hξ
    set pt_a := ((twoFibreProductStack chartModel.projection c.toSource).toSchPseudofunctor.map
      (R.f a).op.toLoc).toFunctor.obj ⟨z, y, e⟩ with hpt_a
    set za := (chartModel.normal.toSchPseudofunctor.map (R.f a).op.toLoc).toFunctor.obj z with hza
    set τξ : (twoFibreProductStack chartModel.projection (cOf ξ).toSource).toSchPseudofunctor.obj
        ⟨op (R.X a)⟩ := ⟨za, yξ, chartModel.projection.naturalityObjIso (R.f a).op.toLoc z ≪≫ eξ.symm⟩ with hτξ
    have hfst_a : pt_a.fst = za := by
      rw [hpt_a, hza]; erw [TauCeti.Stack.twoFiberProduct.map_obj_fst']
    set ωa : (twoFibreProductStack (TauCeti.Stack.twoFiberProduct.fst chartModel.projection c.toSource)
        (TauCeti.Stack.twoFiberProduct.fst chartModel.projection (cOf ξ).toSource)).toSchPseudofunctor.obj
        ⟨op (R.X a)⟩ := ⟨pt_a, τξ, eqToIso hfst_a⟩ with hωa
    have hcompat_cξ := intrinsicConeEffectiveDescentCompat chartModel localInclusions hX
      hOverlap c (cOf ξ)
      (Dc c) (Dl ξ) (hDc c) (hDl ξ)
    have h1 : (inverseImage (TauCeti.Stack.twoFiberProduct.fst
          (TauCeti.Stack.twoFiberProduct.fst chartModel.projection c.toSource)
          (TauCeti.Stack.twoFiberProduct.fst chartModel.projection (cOf ξ).toSource)) (Dc c).objects).prop
        ⟨op (R.X a)⟩ ωa ↔ (Dl ξ).objects.prop ⟨op (R.X a)⟩ τξ := by
      erw [hcompat_cξ, inverseImage_prop_iff]
    have hDξ : (Dl ξ).objects.prop ⟨op (R.X a)⟩ τξ :=
      h1.mp (by erw [inverseImage_prop_iff]; exact h a)
    erw [hDl ξ, hsatEq ξ, inverseImage_prop_iff] at hDξ
    exact hDξ
  · intro h a
    obtain ⟨ξ, hξ⟩ := hR a
    obtain ⟨yξ, ⟨eξ⟩⟩ := (saturatedImage_prop_iff _ _ _).mp hξ
    set pt_a := ((twoFibreProductStack chartModel.projection c.toSource).toSchPseudofunctor.map
      (R.f a).op.toLoc).toFunctor.obj ⟨z, y, e⟩ with hpt_a
    set za := (chartModel.normal.toSchPseudofunctor.map (R.f a).op.toLoc).toFunctor.obj z with hza
    set τξ : (twoFibreProductStack chartModel.projection (cOf ξ).toSource).toSchPseudofunctor.obj
        ⟨op (R.X a)⟩ := ⟨za, yξ, chartModel.projection.naturalityObjIso (R.f a).op.toLoc z ≪≫ eξ.symm⟩ with hτξ
    have hfst_a : pt_a.fst = za := by
      rw [hpt_a, hza]; erw [TauCeti.Stack.twoFiberProduct.map_obj_fst']
    set ωa : (twoFibreProductStack (TauCeti.Stack.twoFiberProduct.fst chartModel.projection c.toSource)
        (TauCeti.Stack.twoFiberProduct.fst chartModel.projection (cOf ξ).toSource)).toSchPseudofunctor.obj
        ⟨op (R.X a)⟩ := ⟨pt_a, τξ, eqToIso hfst_a⟩ with hωa
    have hcompat_cξ := intrinsicConeEffectiveDescentCompat chartModel localInclusions hX
      hOverlap c (cOf ξ)
      (Dc c) (Dl ξ) (hDc c) (hDl ξ)
    have hDξ : (Dl ξ).objects.prop ⟨op (R.X a)⟩ τξ := by
      erw [hDl ξ, hsatEq ξ, inverseImage_prop_iff]
      exact h a
    have h1 : (inverseImage (TauCeti.Stack.twoFiberProduct.fst
          (TauCeti.Stack.twoFiberProduct.fst chartModel.projection c.toSource)
          (TauCeti.Stack.twoFiberProduct.fst chartModel.projection (cOf ξ).toSource)) (Dc c).objects).prop
        ⟨op (R.X a)⟩ ωa ↔ (Dl ξ).objects.prop ⟨op (R.X a)⟩ τξ := by
      erw [hcompat_cξ, inverseImage_prop_iff]
    exact h1.mpr hDξ

end HodgeAtoms.Stack
