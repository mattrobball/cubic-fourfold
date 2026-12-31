module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import Mathlib.AlgebraicGeometry.Fiber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.Data.Int.Interval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_over_coarse_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_composite_finite_pullback_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_composite_coarse_lift_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_composite_generic_point_images
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_composite_flat_shrink

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- Finite flat pullback chart of the composite with an étale atlas:
for a proper dense-image `q : W ⟶ V` of equal-dimensional integral
closed substacks, an integral scheme `U` with a representable étale
`aU : U ⟶ W` some generic point of which maps to the generic point of
`W`, such that the composite `aU ≫ q` has finite scheme fibre of
nonzero finite fibre degree over a generic field-valued point `rV` of
`V`, and given the selected coarse clauses (a morphism `f` between the
selected coarse spaces of `W` and `V`, presheaf open immersions `jA`
into the selected coarse space of `W` and `jB` into that of `V`, an
invertible modification between the coarse map of `W` followed by `f`
and `q` followed by the coarse map of `V`, dense image on points for
`jA`, and `jB` after `g` equal to `f` after `jA`; this is not full
`HasCoarseDegree`: no affineness or nonemptiness of `A` or `B`, no dense
image for `f` or `jB`, and no function-field finrank equality) and
an étale chart `aV0` of `V` factoring through the coarse open `B`, there
are an integral scheme `H` with a representable étale `aH : H ⟶ W`
factoring through the coarse open `A`, a reduced scheme `U_W`, an
integral scheme `U_V`, a finite flat dominant `h : U_W ⟶ U_V` and a dominant
`ρ : U_W ⟶ H` such that `(ρ, h)` exhibits `U_W` as the 2-fibre product
of `aH ≫ q` and the chart `aV : U_V ⟶ V`, the coarse factorisations of
`aH`, `aW = ρ ≫ aH` and `aV` hold through `A` and `B` with
`h ≫ sV = sW ≫ g` and `ρ ≫ sU = sW`, and generic points of the charts
map to the generic points of `V` and `W`. Step of
`flatProperFiniteFlatAtlasChartOverImage`, the analogue for the
composite `aU ≫ q` of `genericFiberPullbackFiniteChart_exists` and
`genericFiberCoarseLiftChart_exists` followed by the dense-open flat
shrink of `flatProperFiniteFlatChartOverImage`. -/
@[blueprint "atlas_finite_flat_pullback_chart"]
theorem atlasFiniteFlatPullbackChart_exists {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hq : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties S W)
      (closedSubstack_inherits_stack_properties X V) q)
    (hdense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
    (hdim : W.dimension = V.dimension)
    (A B : Scheme.{u}) (g : A ⟶ B)
    (hA : AlgebraicGeometry.IsIntegral A) (hB : AlgebraicGeometry.IsIntegral B) (hdg : IsDominant g)
    (f : (selectedCoarseDenseAffineOpen S W).1 ⟶
      (selectedCoarseDenseAffineOpen X V).1)
    (jA : yoneda.obj A ⟶ (selectedCoarseDenseAffineOpen S W).1.left.obj)
    (jB : yoneda.obj B ⟶ (selectedCoarseDenseAffineOpen X V).1.left.obj)
    (hπf : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((selectedCoarseDenseAffineOpen S W).2.1.left.vcomp
        (HodgeAtoms.Stack.ofPresheafHom f.left.hom))
      (q.left.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)))
    (hjA : (@IsOpenImmersion).presheaf jA)
    (hjB : (@IsOpenImmersion).presheaf jB)
    (hjAdense : DenseRange (Points.map jA))
    (hgcomm : yoneda.map g ≫ jB = jA ≫ f.left.hom)
    (U_V0 : Scheme.{u}) (hUV0 : AlgebraicGeometry.IsIntegral U_V0) (hUV0ne : Nonempty U_V0)
    (sV0 : U_V0 ⟶ B) (hdsV0 : IsDominant sV0)
    (aV0 : StackInGroupoids.Hom (schemeStack U_V0) V.W.toStack)
    (haV0 : IsRepresentableWith (HoldsViaSome @Etale) aV0)
    (hcoarseV0 : Nonempty (Pseudofunctor.StrongTrans.Modification
      (aV0.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV0 ≫ jB))))
    (hposV0 : 0 < @Module.finrank B.functionField
          ↥((Limits.pullback sV0 (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) _ _
          (@Algebra.toModule _ _ _ _
            (((Scheme.ΓSpecIso B.functionField).inv ≫
              (Limits.pullback.snd sV0 (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra)))
    (hgenU0 : closure {StackPoints.ofScheme aV0 (genericPoint U_V0)} = Set.univ)
    (F : Type u) [Field F]
    (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V.W.toStack)
    (hgen : closure {StackPoints.ofScheme rV (IsLocalRing.closedPoint F)} = Set.univ)
    (U : Scheme.{u}) (_hU : AlgebraicGeometry.IsIntegral U)
    (aU : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (haU : IsRepresentableWith (HoldsViaSome @Etale) aU)
    (hgenU : ∃ η : U, η ∈ genericPoints U ∧
      IsSubstackGenericPointImage S.X W.W
        (dmFiniteTypeProperStacks.pointOfScheme S.X U
          (aU.vcomp (W.W.inclusionOver S).left) η))
    (hrepU : ∃ (R : SpaceRep (aU.vcomp q.left) rV) (T : Scheme.{u})
      (e : yoneda.obj T ≅ R.space),
      IsFinite (yoneda.preimage (e.hom ≫ R.toBase)))
    (hdegU : finitePointFiberDegree (aU.vcomp q.left) rV ≠ 0) :
    ∃ (H U_W U_V : Scheme.{u}) (h : U_W ⟶ U_V) (ρ : U_W ⟶ H)
      (sU : H ⟶ A) (sW : U_W ⟶ A) (sV : U_V ⟶ B)
      (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
      (aH : StackInGroupoids.Hom (schemeStack H) W.W.toStack)
      (_ : AlgebraicGeometry.IsIntegral H) (_ : AlgebraicGeometry.IsReduced U_W) (_ : AlgebraicGeometry.IsIntegral U_V)
      (_ : IsDominant ρ) (_ : IsDominant h) (_ : IsDominant sU)
      (_ : IsDominant sW) (_ : IsDominant sV),
      Nonempty U_V ∧ IsFinite h ∧ Flat h ∧
      h ≫ sV = sW ≫ g ∧ ρ ≫ sU = sW ∧
      (letI : Algebra B.functionField A.functionField :=
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra;
        Module.Finite B.functionField A.functionField) ∧
      (letI : Algebra A.functionField H.functionField :=
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap sU).hom.toAlgebra;
        Module.Finite A.functionField H.functionField) ∧
      IsRepresentableWith (HoldsViaSome @Etale) aH ∧
      IsRepresentableWith (HoldsViaSome @Etale) aV ∧
      IsRepresentableWith (HoldsViaSome @Etale)
        ((HodgeAtoms.schemeStackMap ρ).vcomp aH) ∧
      IsTwoCartesian (HodgeAtoms.schemeStackMap ρ) (HodgeAtoms.schemeStackMap h)
        (aH.vcomp q.left) aV ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (aV.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV ≫ jB))) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (((HodgeAtoms.schemeStackMap ρ).vcomp aH).vcomp
          (selectedCoarseDenseAffineOpen S W).2.1.left)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sW ≫ jA))) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (aH.vcomp (selectedCoarseDenseAffineOpen S W).2.1.left)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sU ≫ jA))) ∧
      0 < @Module.finrank B.functionField
          ↥((Limits.pullback sV (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) _ _
          (@Algebra.toModule _ _ _ _
            (((Scheme.ΓSpecIso B.functionField).inv ≫
              (Limits.pullback.snd sV (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra)) ∧
      (∀ η : U_V, η ∈ genericPoints U_V →
        IsSubstackGenericPointImage X.X V.W
          (dmFiniteTypeProperStacks.pointOfScheme X.X U_V
            (aV.vcomp (V.W.inclusionOver X).left) η)) ∧
      (∀ η : U_W, η ∈ genericPoints U_W → h η ∈ genericPoints U_V →
        IsSubstackGenericPointImage S.X W.W
          (dmFiniteTypeProperStacks.pointOfScheme S.X U_W
            (((HodgeAtoms.schemeStackMap ρ).vcomp aH).vcomp
              (W.W.inclusionOver S).left) η)) := by
  classical
  obtain ⟨H, i, sU, _hi, hHint, hHaff, hdsU, haH, hcoarseH, hfinAH, hgenH, hrepH,
    hdegH⟩ :=
    atlasOverCoarseOpen_exists W V q hq hdense hdim A B g hA hB hdg f jA jB hπf
      hjA hjB hjAdense hgcomm F rV hgen U _hU aU haU hgenU hrepU hdegU
  obtain ⟨U_W0, U_V0', h0, ρ0, sV0', aV0', hred0, hint0, hne0, hfin0, hdh0,
    hdρ0, hdsV0', haV0', hcart0, hcoarse0, hpos0, hgen0, hx0⟩ :=
    atlasCompositeFinitePullbackChart_exists W V q hq hdense hdim B hB jB hjB
      U_V0 hUV0 hUV0ne sV0 hdsV0 aV0 haV0 hcoarseV0 hposV0 hgenU0 F rV hgen H
      hHint hHaff ((HodgeAtoms.schemeStackMap i).vcomp aU) haH hgenH hrepH hdegH
  obtain ⟨U_W1, U_V1, h1, ρ1, sV1, sW1, aV1, hred1, hredV1, hint1, hne1,
    hfin1, hdh1, hdρ1, hdsV1, hdsW1, heq1, heq2, haV1, hcart1, hcoarseV1,
    hcoarseW1, hpos1, hgen1, hfinBA, _hx1⟩ :=
    atlasCompositeCoarseLiftChart_exists W V q hdense A B g hA hB hdg f jA jB
      hπf hjA hjB hjAdense hgcomm H hHint sU hdsU
      ((HodgeAtoms.schemeStackMap i).vcomp aU) haH hcoarseH U_W0 U_V0' h0 ρ0
      sV0' aV0' hred0 hint0 hne0 hfin0 hdh0 hdρ0 hdsV0' haV0' hcart0 hcoarse0
      hpos0 hgen0 hx0
  obtain ⟨U_W, U_V, h, ρ, sV, sW, aV, hred, hint, hdρ, hdh, hdsW, hdsV, hne,
    hfin, hflat, heq1', heq2', haV', hcart', hcoarseV', hcoarseW', hpos'⟩ :=
    atlasCompositeFlatShrink_exists W V q A B g hB jA jB hjA hjB H sU
      ((HodgeAtoms.schemeStackMap i).vcomp aU) haH U_W1 U_V1 h1 ρ1 sV1 sW1 aV1
      hred1 hredV1 hint1 hne1 hfin1 hdh1 hdρ1 hdsV1 hdsW1 heq1 heq2 haV1
      hcart1 hcoarseV1 hcoarseW1 hpos1 hgen1
  obtain ⟨haW, hgenV', hgenW'⟩ :=
    atlasCompositeGenericPointImages W V q hq hdense hdim H
      ((HodgeAtoms.schemeStackMap i).vcomp aU) haH U_W U_V h ρ aV hfin hred
      hint hne haV' hcart'
  exact ⟨H, U_W, U_V, h, ρ, sU, sW, sV, aV,
    ((HodgeAtoms.schemeStackMap i).vcomp aU), hHint, hred, hint, hdρ, hdh,
    hdsU, hdsW, hdsV, hne, hfin, hflat, heq1', heq2', hfinBA, hfinAH, haH,
    haV', haW, hcart', hcoarseV', hcoarseW', hcoarseH, hpos', hgenV', hgenW'⟩

end HodgeAtoms.Stack
