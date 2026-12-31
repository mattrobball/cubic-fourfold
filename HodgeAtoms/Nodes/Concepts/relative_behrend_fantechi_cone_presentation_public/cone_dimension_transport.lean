module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading_dimension_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_smooth_moduli_dimension.fiberwise_equiv_preserves_dimension_at
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_fiberwise_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry TensorProduct Bicategory Order
open Opposite TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans Classical Bicategory

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- Transport a dimension-at-a-geometric-point statement along an equivalence of the
ambient stacks: if `D` is a closed substack of `Z` whose inverse image along the
equivalence `w` is `C`, and `D` has dimension `d` at every geometric point, then `C`
has dimension `d` at every geometric point. -/
theorem inverseImage_hasDimensionAt_of_equivalence {S : Scheme.{0}} {Y Z : StackOver S}
    (w : Bicategory.Equivalence Y.X.toSchPseudofunctor Z.X.toSchPseudofunctor)
    (hw : Nonempty (w.hom ≫ Z.toBase ≅ Y.toBase))
    (D : ClosedSubstack Z.X) (C : ClosedSubstack Y.X)
    (hC : ClosedSubstack.inverseImage (X := Y.X) (Y := Z.X) D w.hom = C) {d : ℤ}
    (hD : ∀ z : GeometricPoint (D.toStackOver Z).X, HasDimensionAt (D.toStackOver Z) z d) :
    ∀ y : GeometricPoint (C.toStackOver Y).X, HasDimensionAt (C.toStackOver Y) y d := by
  subst hC
  obtain ⟨hw⟩ := hw
  let g : StackOver.Hom Y Z := StackOver.Hom.mk' w.hom (fun T x =>
    Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj S)
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hw
        (LocallyDiscrete.mk (op T)))).hom.app x))
  let C := ClosedSubstack.inverseImage (X := Y.X) (Y := Z.X) D w.hom
  haveI : C.objects.IsClosedUnderMapObj := C.isClosedUnderMapObj
  let φ : StackOver.Hom (C.toStackOver Y) Z := StackOver.Hom.mk'
    (Pseudofunctor.StrongTrans.vcomp C.objects.ι w.hom) (fun T x => g.str_app T x.obj)
  have hmem : ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : (C.toStackOver Y).X.toSchPseudofunctor.obj T),
      D.objects.prop T ((φ.left.app T).toFunctor.obj x) := fun T x =>
    (ClosedSubstack.mem_inverseImage_iff (X := Y.X) (Y := Z.X) D w.hom T x.obj).mp x.property
  have hwT : ∀ T, (w.hom.app T).toFunctor.IsEquivalence := fun T => w.isEquivalence_hom_app T
  have hr : (D.lift φ.left hmem).IsFiberwiseEquiv := by
    refine closedSubstack_lift_isFiberwiseEquiv D φ.left hmem ?_ ?_ ?_
    · intro T
      have := hwT T
      exact ⟨fun {a b} f => ⟨ObjectProperty.homMk ((w.hom.app T).toFunctor.preimage f),
        (w.hom.app T).toFunctor.map_preimage f⟩⟩
    · intro T
      have := hwT T
      exact ⟨fun {a b} f₁ f₂ h => ObjectProperty.hom_ext _ ((w.hom.app T).toFunctor.map_injective h)⟩
    · intro T x hx
      have := hwT T
      have hiso := (w.hom.app T).toFunctor.objObjPreimageIso x
      haveI := D.isClosedUnderIsomorphisms
      refine ⟨⟨(w.hom.app T).toFunctor.objPreimage x, ?_⟩, ⟨hiso⟩⟩
      refine (ClosedSubstack.mem_inverseImage_iff (X := Y.X) (Y := Z.X) D w.hom T _).mpr ?_
      exact (D.objects.prop T).prop_of_iso hiso.symm hx
  let r : StackOver.Hom (C.toStackOver Y) (D.toStackOver Z) :=
    StackOver.Hom.mk' (D.lift φ.left hmem) (fun T x => g.str_app T x.obj)
  haveI : ∀ a, (r.left.app a).toFunctor.IsEquivalence := fun a =>
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp hr a.as.unop
  refine smoothArtinEquivDimensionTransfer
    (Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence r.left) ⟨eqToIso ?_⟩ hD
  rw [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom]
  exact Over.w r

/-- If two stacks over a base `M` carry a cone-like equivalence between a stack `C` and
the closed substack `D` of a stack `Ecal`, compatible with the projections to `M`, and
`C` has dimension `d` at every geometric point, then so does `D`. -/
theorem closedSubstack_hasDimensionAt_of_cone_equivalence {S : Scheme.{0}} {M : StackOver S}
    {C Ecal : StackInGroupoids.{0}} (πC : StackInGroupoids.Hom C M.X)
    (pE : StackInGroupoids.Hom Ecal M.X) (D : ClosedSubstack Ecal)
    (e : Bicategory.Equivalence C.toSchPseudofunctor D.toStack.toSchPseudofunctor)
    (h : Nonempty ((e.hom ≫ (ClosedSubstack.inclusionOver
      (⟨Ecal, pE.vcomp M.toBase⟩ : StackOver S) D).left) ≫ pE ≅ πC)) {d : ℤ}
    (hC : ∀ x : GeometricPoint (⟨C, πC.vcomp M.toBase⟩ : StackOver S).X,
      HasDimensionAt (⟨C, πC.vcomp M.toBase⟩ : StackOver S) x d) :
    ∀ z : GeometricPoint (D.toStackOver (⟨Ecal, pE.vcomp M.toBase⟩ : StackOver S)).X,
      HasDimensionAt (D.toStackOver (⟨Ecal, pE.vcomp M.toBase⟩ : StackOver S)) z d := by
  obtain ⟨h⟩ := h
  let s : StackOver.Hom (⟨C, πC.vcomp M.toBase⟩ : StackOver S)
      (D.toStackOver (⟨Ecal, pE.vcomp M.toBase⟩ : StackOver S)) :=
    StackOver.Hom.mk' e.hom (fun T x => StacksBridge.str_eq_of_hom M
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp h
        (LocallyDiscrete.mk (op T)))).hom.app x))
  exact hasDimensionAt_of_isFiberwiseEquiv s
    ((StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr (fun T => e.isEquivalence_hom_app _)) hC

end HodgeAtoms.Stack

