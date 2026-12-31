module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.determination.integral_inclusion
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_fiberwise_integral

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms

/-- An integral substack contained in a closed substack is still integral
when viewed in that closed substack. -/
theorem bigJFixed_closed_restrict {K : Type} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (C : ClosedSubstack X.X)
    (hC : IsSeparatedDMFiniteType (C.toStackOver X))
    (I : IntegralClosedSubstack X) (hi : I.W ≤ C) :
    ∃ J : IntegralClosedSubstack (C.toStackOver X),
      J.W = I.W.inverseImage (C.inclusionOver X).left := by
  let f := C.lift (I.W.inclusionOver X).left fun T x => ClosedSubstack.le_iff.mp hi T _ x.property
  let W := I.W.inverseImage (C.inclusionOver X).left
  let g := W.lift f fun T x => (ClosedSubstack.mem_inverseImage_iff _ _ T _).mpr x.property
  apply integralClosedSubstack_of_fiberwiseEquiv I hC.2.1 hC.2.2 hC.1 W g
  apply (StackInGroupoids.Hom.isFiberwiseEquiv_iff g).mpr
  intro T
  constructor
  · constructor
    intro x y a b hab
    have h : a.hom = b.hom := congrArg (fun k => k.hom.hom) hab
    exact ObjectProperty.hom_ext (I.W.objects.prop ⟨Opposite.op T⟩) h
  · constructor
    intro x y a
    exact ⟨⟨a.hom.hom⟩, rfl⟩
  · constructor
    intro x
    have hx := (ClosedSubstack.mem_inverseImage_iff I.W (C.inclusionOver X).left _ x.obj).mp x.property
    exact ⟨⟨x.obj.obj, hx⟩, ⟨Iso.refl _⟩⟩

end HodgeAtoms
