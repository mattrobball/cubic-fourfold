module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.RingTheory.HopkinsLevitzki
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cartesian_square_pullback_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.coarse_open_immersion_points_dense_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_field_point_etale_coarse_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_point_image_dense_field_points
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Generic field points for the stabilizer product: for the 2-Cartesian chart
square of `q : W -> V` with `q` of dense field-point image, there are generic
field-valued points of `W` (represented by a `U_W`-point) and of `V` agreeing
over a common field after applying `q`, the pulled-back chart `aW` is again
representable etale, and the open immersions of `A`, `B` into the selected
coarse spaces have dense range on points. -/
@[blueprint "generic_field_points_cartesian"]
theorem genericFieldPoints_cartesian {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hdense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
    (U_W U_V A B : Scheme.{u})
    (h : U_W ⟶ U_V) (sW : U_W ⟶ A) (sV : U_V ⟶ B)
    (aW : StackInGroupoids.Hom (schemeStack U_W) W.W.toStack)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (haV : IsRepresentableWith (HoldsViaSome @Etale) aV)
    (hcart : IsTwoCartesian aW (HodgeAtoms.schemeStackMap h) q.left aV)
    (jA : yoneda.obj A ⟶ (selectedCoarseDenseAffineOpen S W).1.left.obj)
    (jB : yoneda.obj B ⟶ (selectedCoarseDenseAffineOpen X V).1.left.obj)
    (hjA : (@IsOpenImmersion).presheaf jA) (hjB : (@IsOpenImmersion).presheaf jB)
    (hcoW : Nonempty (Pseudofunctor.StrongTrans.Modification
      (aW.vcomp (selectedCoarseDenseAffineOpen S W).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sW ≫ jA))))
    (hcoV : Nonempty (Pseudofunctor.StrongTrans.Modification
      (aV.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV ≫ jB))))
    (hUW : IsReduced U_W) (hUV : IsReduced U_V) (hA : IsIntegral A) (hB : IsIntegral B)
    (hdsW : IsDominant sW) (hdsV : IsDominant sV) :
    ∃ (F_W F_V : Type u) (_ : Field F_W) (_ : Field F_V)
      (tW : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F_W))) (schemeStack U_W))
      (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F_V))) V.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) aW ∧
      DenseRange (Points.map jA) ∧ DenseRange (Points.map jB) ∧
      closure {StackPoints.ofScheme (tW.vcomp aW) (IsLocalRing.closedPoint F_W)} = Set.univ ∧
      closure {StackPoints.ofScheme rV (IsLocalRing.closedPoint F_V)} = Set.univ ∧
      ∃ (L : Scheme.{u}) (_ : IsSpecOfField L)
        (i : L ⟶ Spec (CommRingCat.of F_W)) (j : L ⟶ Spec (CommRingCat.of F_V)),
        Nonempty ((((tW.vcomp aW).vcomp q.left).app ⟨op L⟩).toFunctor.obj
            (ULift.up (Discrete.mk i)) ≅
          ((rV.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk j)))) := by
  have haW : IsRepresentableWith (HoldsViaSome @Etale) aW :=
    cartesianSquare_pullback_representableEtale aW (HodgeAtoms.schemeStackMap h)
      q.left aV hcart haV
  obtain ⟨F_W, hFW, tW, hgenW⟩ :=
    genericFieldPoint_etaleCoarseChart W U_W A sW aW jA hjA hA hdsW haW hcoW
  letI : Field F_W := hFW
  refine ⟨F_W, F_W, inferInstance, inferInstance, tW, (tW.vcomp aW).vcomp q.left,
    haW, coarseOpenImmersion_points_denseRange W A hA jA hjA,
    coarseOpenImmersion_points_denseRange V B hB jB hjB, hgenW, ?_, ?_⟩
  · exact genericPoint_image_denseFieldPoints W V q hdense U_W aW F_W tW hgenW
  · refine ⟨Spec (CommRingCat.of F_W), IsSpecOfField.ofSpec _ ?_, 𝟙 _, 𝟙 _,
      ⟨Iso.refl _⟩⟩
    show IsField F_W
    exact Field.toIsField F_W

end HodgeAtoms.Stack
