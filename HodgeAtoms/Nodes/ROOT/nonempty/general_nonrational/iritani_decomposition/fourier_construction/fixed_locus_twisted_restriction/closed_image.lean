module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.determination.integral_inclusion
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.integral_substack_dimension_eq_natCast
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms

/-- The integral image under a closed inclusion, with its precise object
predicate, dimension, comparison over the ambient stack and Chow class. -/
theorem bigJFixed_closed_image {K : Type} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (hX : IsSeparatedDMFiniteType X)
    (C : ClosedSubstack X.X) (hC : IsSeparatedDMFiniteType (C.toStackOver X))
    (hi : IsProperMorphismDMStacks hC hX (C.inclusionOver X))
    (I : IntegralClosedSubstack (C.toStackOver X)) (d : ℤ)
    (hd : I.dimension = WithBot.some (d.toNat : ℕ∞) ∧ 0 ≤ d) :
    ∃ (V : IntegralClosedSubstack X)
      (e : StackOver.Hom (I.W.toStackOver (C.toStackOver X)) (V.W.toStackOver X)),
      (∀ T x, V.W.objects.prop T x ↔ ∃ h : C.objects.prop T x, I.W.objects.prop T ⟨x,h⟩) ∧
      V.dimension = I.dimension ∧ e.left.IsFiberwiseEquiv ∧
      Nonempty ((e.left ≫ (V.W.inclusionOver X).left :
        I.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅
        (I.W.inclusionOver (C.toStackOver X)).left ≫ (C.inclusionOver X).left) ∧
      chowProperPushforward K d hC hX (C.inclusionOver X) hi
        (closedSubstackFundamentalChowClass (C.toStackOver X) hC I.W d) =
        closedSubstackFundamentalChowClass X hX V.W d := by
  obtain ⟨V, hv, e, he, ⟨c⟩, hp⟩ :=
    chowProperPushforward_closedImmersion_integralClass hC hX (C.inclusionOver X)
      C.isClosedImmersion hi I d hd
  refine ⟨V, e, ?_, hv.trans hd.1.symm, he, ⟨c⟩, hp⟩
  intro T x
  let F := (e.left.app T).toFunctor
  let E (z : I.W.toStack.toSchPseudofunctor.obj T) : (F.obj z).obj ≅ z.obj.obj :=
    ⟨(c.hom.as.app T).toNatTrans.app z, (c.inv.as.app T).toNatTrans.app z,
      congrArg (fun τ => (τ.as.app T).toNatTrans.app z) c.hom_inv_id,
      congrArg (fun τ => (τ.as.app T).toNatTrans.app z) c.inv_hom_id⟩
  constructor
  · intro hx
    haveI : F.IsEquivalence := (StackInGroupoids.Hom.isFiberwiseEquiv_iff e.left).mp he T.as.unop
    let v : V.W.toStack.toSchPseudofunctor.obj T := ⟨x,hx⟩
    let z := F.objPreimage v
    let u : z.obj.obj ≅ x := (E z).symm ≪≫ (V.W.objects.prop T).ι.mapIso (F.objObjPreimageIso v)
    haveI := C.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T
    haveI := I.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T
    refine ⟨(C.objects.prop T).prop_of_iso u z.obj.property, ?_⟩
    exact (I.W.objects.prop T).prop_of_iso ((C.objects.prop T).isoMk u) z.property
  · rintro ⟨h, hz⟩
    let z : I.W.toStack.toSchPseudofunctor.obj T := ⟨⟨x,h⟩, hz⟩
    haveI := V.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T
    exact (V.W.objects.prop T).prop_of_iso (E z) (F.obj z).property

end HodgeAtoms
