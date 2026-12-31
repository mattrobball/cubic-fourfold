module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_data
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_data.atlas_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cone_refinement_data_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_effectivity_saturated_image_closed_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.closed_substack_class.mem_of_class
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.base_change_is_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api
import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

open HodgeAtoms.IntrinsicConeDescent

/-- A transition of normal fibres preserves the chart cone precisely as tested
on points of its conormal atlas, using the two supplied transition squares. -/
@[blueprint "HodgeAtoms.Stack.RelativeConeLocalInclusions.image_eq_of_atlas_transition"]
theorem RelativeConeLocalInclusions.image_eq_of_atlas_transition
    {Base : Scheme.{0}} {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {b : StackInGroupoids.Hom X (schemeStack Base)} {P : CotangentNormalSheafCharts p b}
    (loc : RelativeConeLocalInclusions P) (c d : RelativeConeEmbeddingChart p)
    (w : StackInGroupoids.Hom (twoFibreProductStack P.projection c.toSource)
      (twoFibreProductStack P.projection d.toSource))
    (g : StackInGroupoids.Hom (P.quotient c).X (P.quotient d).X)
    (sq : (P.equivariant c).φ ≫ w ≅ g ≫ (P.equivariant d).φ) :
    letI := c.isClosedImmersion
    letI := d.isClosedImmersion
    ∀ (m : ((relativeSpecSymmetricAlgebraAddGrp c.U).obj (op c.i.conormal)).X.left ⟶
          ((relativeSpecSymmetricAlgebraAddGrp d.U).obj (op d.i.conormal)).X.left),
    (P.atlas c ≫ g ≅ schemeStackMap m ≫ P.atlas d) →
    (∀ (T : Scheme.{0}) (t : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp c.U).obj (op c.i.conormal)).X.left),
      (saturatedImage (loc.j c).φ).prop ⟨op T⟩ (((P.equivariant c).φ.app ⟨op T⟩).toFunctor.obj
        (((P.atlas c).app ⟨op T⟩).toFunctor.obj ⟨⟨t⟩⟩)) ↔
      (saturatedImage (loc.j d).φ).prop ⟨op T⟩ (((P.equivariant d).φ.app ⟨op T⟩).toFunctor.obj
        (((P.atlas d).app ⟨op T⟩).toFunctor.obj ⟨⟨t ≫ m⟩⟩))) →
    saturatedImage (loc.j c).φ = inverseImage w (saturatedImage (loc.j d).φ) := by
  have := c.isClosedImmersion
  have := d.isClosedImmersion
  intro m atlas h
  let Z := twoFibreProductStack P.projection c.toSource
  let i := (loc.j d).φ
  have hi := loc.jClosedImmersion d
  obtain ⟨E, hE⟩ :=
    closedSubstack_etale_descent_effectivity_saturated_image_closed_substack _ (loc.jClosedImmersion c)
  obtain ⟨G, hG₀⟩ :=
    closedSubstack_etale_descent_effectivity_saturated_image_closed_substack _
      (twoFibreProductSnd_isClosedImmersion (loc.j d).φ w hi)
  have hG : G.objects = inverseImage w (saturatedImage i) :=
    hG₀.trans (saturatedImage_twoFiberProduct_snd i w).symm
  change saturatedImage (loc.j c).φ = inverseImage w (saturatedImage i)
  rw [← hE, ← hG]
  apply congrArg Pseudofunctor.ObjectProperty.mk
  funext V z
  apply propext
  let T := V.as.unop
  obtain ⟨R, hR, lift⟩ := P.exists_atlas_lift c T z
  have test : ∀ D : ClosedSubstack Z, D.objects.prop V z ↔
      ∀ ⦃T' : Scheme.{0}⦄ (a : T' ⟶ T), R a →
        D.objects.prop ⟨op T'⟩ ((Z.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj z) := by
    intro D
    have := D.isClosedUnderMapObj
    exact ⟨fun hz _ a _ => D.objects.map_obj hz a.op.toLoc, D.prop_of_fppf_sieve z R hR⟩
  refine (test E).trans (Iff.trans ?_ (test G).symm)
  refine forall_congr' fun T' => forall_congr' fun a => forall_congr' fun ha => ?_
  obtain ⟨t, ⟨η⟩⟩ := lift a ha
  have := E.isClosedUnderIsomorphisms
  have := G.isClosedUnderIsomorphisms
  refine ((E.objects.prop _).prop_iff_of_iso η).symm.trans
    (Iff.trans ?_ ((G.objects.prop _).prop_iff_of_iso η))
  rw [hE, hG]
  have e := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sq ⟨op T'⟩)).app
    (((P.atlas c).app ⟨op T'⟩).toFunctor.obj ⟨⟨t⟩⟩)
  have e' := ((P.equivariant d).φ.app ⟨op T'⟩).toFunctor.mapIso
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp atlas ⟨op T'⟩)).app ⟨⟨t⟩⟩)
  rw [inverseImage_prop_iff]
  have : (saturatedImage i).IsClosedUnderIsomorphisms :=
    ⟨fun T => by rw [saturatedImage_prop]; infer_instance⟩
  exact (h T' t).trans (((saturatedImage i).prop ⟨op T'⟩).prop_iff_of_iso (e ≪≫ e')).symm

end HodgeAtoms.Stack
