module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.substack_generic_point_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.dm_integral_substack_generic_point_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map_injective
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.two_fiber_product_pi1_fully_faithful
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public section

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Scheme witnesses of the generic point of the same integral closed substack give the same
point in its scheme-theoretic inverse image. -/
@[blueprint "dm_stack_inverse_image_witnesses_same_point"]
theorem inverseImageWitnessesSamePoint
    {B : Scheme.{u}} {X Y : StackOver B} (f : StackOver.Hom X Y)
    (V : IntegralClosedSubstack Y) (Z : IntegralClosedSubstack X)
    (A : Scheme.{u})
    (p : (schemeStack A).toSchPseudofunctor.StrongTrans
      (TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct f.left
        (V.W.inclusionOver Y).left).toSchPseudofunctor)
    (a : A)
    (hT : IsSubstackGenericPointImage X.X Z.W
      (dmFiniteTypeProperStacks.pointOfScheme X.X A
        (p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
          (V.W.inclusionOver Y).left)) a))
    (C' : Scheme.{u})
    (q : (schemeStack C').toSchPseudofunctor.StrongTrans
      (TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct f.left
        (V.W.inclusionOver Y).left).toSchPseudofunctor)
    (b : C')
    (hT' : IsSubstackGenericPointImage X.X Z.W
      (dmFiniteTypeProperStacks.pointOfScheme X.X C'
        (q.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
          (V.W.inclusionOver Y).left)) b)) :
    letI : X.X.toSchPseudofunctor.IsStack Scheme.fppfTopology := X.X.isStack
    letI : Y.X.toSchPseudofunctor.IsStack Scheme.fppfTopology := Y.X.isStack
    letI : V.W.toStack.toSchPseudofunctor.IsStack Scheme.fppfTopology := V.W.toStack.isStack
    let P : StackInGroupoids.{u} :=
      TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct
        f.left (V.W.inclusionOver Y).left
    dmFiniteTypeProperStacks.pointOfScheme P A p a =
      dmFiniteTypeProperStacks.pointOfScheme P C' q b := by
  show dmFiniteTypeProperStacks.pointOfScheme
      (TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct f.left
        (V.W.inclusionOver Y).left) A p a =
    dmFiniteTypeProperStacks.pointOfScheme
      (TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct f.left
        (V.W.inclusionOver Y).left) C' q b
  obtain ⟨T, t, x, hx, heq⟩ := hT
  obtain ⟨T', t', x', hx', heq'⟩ := hT'
  have := Z.W.isClosedUnderMapObj
  -- Local coherence: `stackPointsMap` of a scheme-witnessed point is the witness of the
  -- composite map, point by point. (Same shape as `hofScheme_vcomp`.)
  have hcoh : ∀ {Q R : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom Q R)
      (U : Scheme.{u}) (g : StackInGroupoids.Hom (schemeStack U) Q) (y : U),
      stackPointsMap φ (dmFiniteTypeProperStacks.pointOfScheme Q U g y) =
        dmFiniteTypeProperStacks.pointOfScheme R U (g.vcomp φ) y := by
    intro Q R φ U g y
    have hstk : stackPointsMap φ (dmFiniteTypeProperStacks.pointOfScheme Q U g y) =
        Quot.mk _ ⟨Spec (U.residueField y),
          ⟨U.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (φ.app (.mk (op (Spec (U.residueField y))))).toFunctor.obj
            ((Q.toSchPseudofunctor.map (U.fromSpecResidueField y).op.toLoc).toFunctor.obj
              ((g.app (.mk (op U))).toFunctor.obj ⟨⟨𝟙 U⟩⟩))⟩ :=
      stackPointsMap_mk φ _ _ _
    rw [hstk]
    refine Quot.sound ⟨Spec (U.residueField y),
      ⟨U.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (R.toSchPseudofunctor.mapId
        (.mk (op (Spec (U.residueField y)))))).app _ ≪≫
      (Cat.Hom.toNatIso (φ.naturality (U.fromSpecResidueField y).op.toLoc)).app _ ≪≫
      (Cat.Hom.toNatIso (R.toSchPseudofunctor.mapId
        (.mk (op (Spec (U.residueField y)))))).symm.app _
  -- Step A: the two X-images of the witnessed points agree.
  have hz : StackPoints.ofScheme t x = StackPoints.ofScheme t' x' :=
    integralSubstack_genericPoint_eq X Z t x hx t' x' hx'
  have step1 : stackPointsMap Z.W.objects.ι
        (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T t x) =
      stackPointsMap Z.W.objects.ι
        (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T' t' x') :=
    congrArg (stackPointsMap Z.W.objects.ι) hz
  have hιx := hcoh Z.W.objects.ι T t x
  have hιx' := hcoh Z.W.objects.ι T' t' x'
  -- Step B: push the equality to `X` and conclude with injectivity of the point map.
  set fst := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
    (V.W.inclusionOver Y).left with hfst
  have hιA := hcoh fst A p a
  have hιC := hcoh fst C' q b
  have hchain : stackPointsMap fst (dmFiniteTypeProperStacks.pointOfScheme
        (TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct f.left
          (V.W.inclusionOver Y).left) A p a) =
      stackPointsMap fst (dmFiniteTypeProperStacks.pointOfScheme
        (TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct f.left
          (V.W.inclusionOver Y).left) C' q b) :=
    hιA.trans (heq.symm.trans (hιx.symm.trans
      (step1.trans (hιx'.trans (heq'.trans hιC.symm)))))
  -- The fibre of `fst` is a first projection of a categorical pullback of the fibres, with
  -- second leg fully faithful (the full subcategory inclusion of the closed substack).
  have hφ : ∀ U : Scheme.{u}, CategoryTheory.Functor.FullyFaithful
      ((fst.app ⟨op U⟩).toFunctor) := by
    intro U
    rw [TauCeti.Stack.twoFiberProduct.fst_app_toFunctor]
    have hι : CategoryTheory.Functor.FullyFaithful
        ((V.W.inclusionOver Y).left.app ⟨op U⟩).toFunctor :=
      ObjectProperty.fullyFaithfulι (V.W.objects.prop ⟨op U⟩)
    obtain ⟨hf, htf⟩ := twoFiberProduct_pi1_fullyFaithful
      (f.left.app ⟨op U⟩).toFunctor
      ((V.W.inclusionOver Y).left.app ⟨op U⟩).toFunctor hι
    exact @CategoryTheory.Functor.FullyFaithful.ofFullyFaithful _ _ _ _ _ hf htf
  exact stackPointsMap_injective_of_fullyFaithful fst hφ hchain

end HodgeAtoms.Stack
