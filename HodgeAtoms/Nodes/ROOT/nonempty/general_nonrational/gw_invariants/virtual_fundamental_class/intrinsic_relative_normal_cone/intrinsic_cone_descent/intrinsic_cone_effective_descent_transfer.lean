module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.equivariant_cone_chart_restriction_public.EquivariantConeChartRestriction
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_effectivity_saturated_image_closed_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.descent
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.FromLocalAtSource

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct
open HodgeAtoms.IntrinsicConeDescent

namespace HodgeAtoms.Stack

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Saturated-image membership for a local chart inclusion descends along an étale
surjective map of test schemes. -/
theorem intrinsicConeEffectiveDescentSatDescent {Base : Scheme.{0}} {X S : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X S} {pX : StackInGroupoids.Hom X (schemeStack Base)}
    (chartModel : CotangentNormalSheafCharts p pX)
    (localInclusions : RelativeConeLocalInclusions chartModel)
    (c : RelativeConeEmbeddingChart p) (T : Scheme.{0})
    (pt : (twoFibreProductStack chartModel.projection c.toSource).toSchPseudofunctor.obj ⟨op T⟩)
    (T' : Scheme.{0}) (e : T' ⟶ T) (heEt : Etale e) (heSurj : Surjective e) :
    (saturatedImage (localInclusions.j c).φ).prop ⟨op T'⟩
        (((twoFibreProductStack chartModel.projection c.toSource).toSchPseudofunctor.map
          e.op.toLoc).toFunctor.obj pt) →
    (saturatedImage (localInclusions.j c).φ).prop ⟨op T⟩ pt := by
  intro h
  obtain ⟨D, hD⟩ := closedSubstack_etale_descent_effectivity_saturated_image_closed_substack _
    (localInclusions.jClosedImmersion c)
  rw [← hD] at h ⊢
  let R : Scheme.Cover.{0, 0} Scheme.etalePrecoverage T :=
    { I₀ := PUnit.{1}
      X := fun _ => T'
      f := fun _ => e
      mem₀ := Stacks.AlgebraicGeometry.ofArrows_mem_etalePrecoverage_iff.mpr
        ⟨fun x => ⟨PUnit.unit, heSurj.surj x⟩, fun _ => heEt⟩ }
  exact (ClosedSubstack.prop_iff_of_etaleCover D R pt).mpr (fun _ => h)

end HodgeAtoms.Stack
