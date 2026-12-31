module

public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_effectivity_saturated_image_closed_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- An object locally in the image of a closed section is globally isomorphic to
the section evaluated at its projection. Only the generating arrows of the covering
sieve need be tested. -/
theorem iso_section_of_local_image {W V : StackInGroupoids.{u}}
    (z : StackInGroupoids.Hom W V) (p : StackInGroupoids.Hom V W)
    (hz : IsClosedImmersion z) (hp : z.vcomp p = Pseudofunctor.StrongTrans.id W.toSchPseudofunctor)
    {S : Scheme.{u}} (y : V.toSchPseudofunctor.obj ⟨op S⟩)
    (R : Presieve S) (hR : Sieve.generate R ∈ Scheme.fppfTopology S)
    (h : ∀ ⦃T : Scheme.{u}⦄ (f : T ⟶ S), R f →
      ∃ x : W.toSchPseudofunctor.obj ⟨op T⟩, Nonempty
        ((V.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj y ≅
          (z.app ⟨op T⟩).toFunctor.obj x)) :
    Nonempty (y ≅ (z.app ⟨op S⟩).toFunctor.obj ((p.app ⟨op S⟩).toFunctor.obj y)) := by
  obtain ⟨D, hd⟩ :=
    HodgeAtoms.IntrinsicConeDescent.closedSubstack_etale_descent_effectivity_saturated_image_closed_substack
      z hz
  let P := D.objects
  have hi : P.IsClosedUnderIsomorphisms := D.isClosedUnderIsomorphisms
  have hr : P.IsClosedUnderMapObj := D.isClosedUnderMapObj
  have hs : P.fullsubcategory.IsStack Scheme.fppfTopology := D.isStack
  have := V.isStack
  have hl := (HodgeAtoms.SmoothArtin.fullsubcategory_isStack_iff Scheme.fppfTopology
    (fun T => V.isGroupoid T.unop) P).mp hs
  have hm : D.objects.prop ⟨op S⟩ y := by
    refine hl y (Sieve.generate R) hR ?_
    rintro T _ ⟨U, l, m, hm, rfl⟩
    obtain ⟨x, ⟨e⟩⟩ := h m hm
    have hu : P.prop ⟨op U⟩ ((V.toSchPseudofunctor.map m.op.toLoc).toFunctor.obj y) := by
      change D.objects.prop _ _
      rw [hd, saturatedImage_prop_iff]
      exact ⟨x, ⟨e.symm⟩⟩
    have := hi.isClosedUnderIsomorphisms ⟨op T⟩
    exact (P.prop ⟨op T⟩).prop_of_iso
      ((Cat.Hom.toNatIso (V.toSchPseudofunctor.mapComp m.op.toLoc l.op.toLoc)).app y).symm
      (P.map_obj hu l.op.toLoc)
  rw [hd, saturatedImage_prop_iff] at hm
  obtain ⟨x, ⟨e⟩⟩ := hm
  have hx : (p.app ⟨op S⟩).toFunctor.obj ((z.app ⟨op S⟩).toFunctor.obj x) = x :=
    congrArg (fun f : StackInGroupoids.Hom W W => (f.app ⟨op S⟩).toFunctor.obj x) hp
  exact ⟨e.symm ≪≫ (z.app ⟨op S⟩).toFunctor.mapIso
    (eqToIso hx.symm ≪≫ (p.app ⟨op S⟩).toFunctor.mapIso e)⟩

end HodgeAtoms.Stack
