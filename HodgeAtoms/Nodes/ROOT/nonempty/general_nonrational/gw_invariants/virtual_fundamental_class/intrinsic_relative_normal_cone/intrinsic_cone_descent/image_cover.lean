module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.common_refinement_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cone_refinement_data_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_effectivity_saturated_image_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.base_change_is_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.IntrinsicConeDescent

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

variable {X S N : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (π : StackInGroupoids.Hom N X)
    {W : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) X}

private theorem normalFibreRestriction_lift_obj (b : RelativeConeChartLift (p := p) w)
    {W' : Scheme.{0}} (r : W' ⟶ W) (hr : Etale r)
    {T : Scheme.{0}} (x : (twoFibreProductStack π w).toSchPseudofunctor.obj ⟨op T⟩)
    (f : T ⟶ W') (hf : f ≫ r = x.snd.down.as) :
    let w' := Pseudofunctor.StrongTrans.vcomp (schemeStackMap r) w
    let ρ := normalFibreRestriction π w w' r (Iso.refl _)
    ∃ y, (ρ.app ⟨op T⟩).toFunctor.obj y = x := by
  intro w' ρ
  obtain ⟨z, ⟨⟨g⟩⟩, e⟩ := x
  change f ≫ r = g at hf
  subst g
  let y : (twoFibreProductStack π w').toSchPseudofunctor.obj ⟨op T⟩ := ⟨z, ⟨⟨f⟩⟩, e⟩
  refine ⟨y, ?_⟩
  have he := Iso.ext (normalFibreRestriction_iso_hom π b r hr ⟨op T⟩ y)
  exact congrArg (fun i => (⟨z, ⟨⟨f ≫ r⟩⟩, i⟩ :
    (twoFibreProductStack π w).toSchPseudofunctor.obj ⟨op T⟩)) he

/-- Equality of the two cone images can be checked on single smooth changes of
embedding chart. The common chart exists étale locally on the base of the lifts. -/
@[blueprint "HodgeAtoms.Stack.coneImageEq_of_chartChange"]
theorem coneImageEq_of_chartChange
    (Q : (c : RelativeConeEmbeddingChart p) → StackOver c.U)
    (j : ∀ c, StackInGroupoids.Hom (Q c).X (twoFibreProductStack π c.toSource))
    (hj : ∀ c, IsClosedImmersion (j c))
    (change_eq : ∀ {T : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) X}
      (b c : RelativeConeChartLift (p := p) t)
      (k : NormalSheafChartChange p coneSchemeMapComp b.chart c.chart)
      (h : b.map ≫ k.ambient.chartMap = c.map), RelativeConeLiftProjectionAgrees b c k h →
      saturatedImage (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (j b.chart) (coneNormalOver π b)) =
        saturatedImage (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (j c.chart) (coneNormalOver π c)))
    (b c : RelativeConeChartLift (p := p) w) :
    saturatedImage (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (j b.chart) (coneNormalOver π b)) =
      saturatedImage (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (j c.chart) (coneNormalOver π c)) := by
  obtain ⟨R, hR⟩ := existsCommonRefinementChart b c
  let i (a : RelativeConeChartLift (p := p) w) :=
    TauCeti.Stack.twoFiberProduct.snd.{1, 0} (j a.chart) (coneNormalOver π a)
  have cl (a : RelativeConeChartLift (p := p) w) :=
    closedSubstack_etale_descent_effectivity_saturated_image_closed_substack
      (A := twoFibreProductStack (j a.chart) (coneNormalOver π a))
      (W := twoFibreProductStack π w) (i a)
      (twoFibreProductSnd_isClosedImmersion _ _ (hj a.chart))
  obtain ⟨B, hB⟩ := cl b
  obtain ⟨C, hC⟩ := cl c
  change saturatedImage (i b) = saturatedImage (i c)
  rw [← hB, ← hC]
  apply congrArg Pseudofunctor.ObjectProperty.mk
  funext T x
  apply propext
  let f := x.snd.down.as
  let R₀ : W.Cover (Scheme.precoverage @Etale) := R
  let L := R₀.pullback₁ f
  rw [ClosedSubstack.prop_iff_of_etaleCover B L x, ClosedSubstack.prop_iff_of_etaleCover C L x]
  apply forall_congr'
  intro a
  let r := R.f a
  obtain ⟨hr, d, _, _, k₀, k₁, t₀, t₁, a₀, a₁⟩ := hR a
  let w' := Pseudofunctor.StrongTrans.vcomp (schemeStackMap r) w
  let ρ := normalFibreRestriction π w w' r (Iso.refl _)
  have heq : inverseImage ρ B.objects = inverseImage ρ C.objects := by
    rw [hB, hC]
    exact ((coneRefinementData_iff π Q j b r hr).mp
      (coneRefinementData_of_pasting π Q j b r hr)).2.trans
        (((change_eq d _ k₀ t₀ a₀).symm.trans (change_eq d _ k₁ t₁ a₁)).trans
          ((coneRefinementData_iff π Q j c r hr).mp
            (coneRefinementData_of_pasting π Q j c r hr)).2.symm)
  let z := ((twoFibreProductStack π w).toSchPseudofunctor.map (L.f a).op.toLoc).toFunctor.obj x
  obtain ⟨y, hy⟩ := normalFibreRestriction_lift_obj π b r hr z
    (R₀.pullbackHom f a) (R₀.pullbackHom_map f a)
  have hv := congrArg (fun P => P.prop ⟨op (L.X a)⟩ y) heq
  rw [inverseImage_prop_iff, inverseImage_prop_iff] at hv
  rw [hy] at hv
  exact Iff.of_eq hv

end HodgeAtoms.Stack
