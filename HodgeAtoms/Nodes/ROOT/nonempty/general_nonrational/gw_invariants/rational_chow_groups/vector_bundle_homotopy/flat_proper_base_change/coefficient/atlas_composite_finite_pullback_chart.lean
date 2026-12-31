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

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_composite_chart_pullback_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_composite_chart_restriction_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_coarse_restrict_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.finite_neighborhood_scheme_packaging
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_fibre_finite_of_etale_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_rank_open_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_rank_pos_iso_precomp
import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.EtaleObject

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- Finite pullback chart of the composite with an étale atlas: for a
proper dense-image `q : W ⟶ V` of equal-dimensional integral closed
substacks, an affine integral scheme `H` with a representable étale
`aH : H ⟶ W` some generic point of which maps to the generic point of
`W`, such that the composite `aH ≫ q` has finite scheme fibre of
nonzero finite fibre degree over a generic field-valued point `rV` of
`V`, and an étale chart `aV0 : U_V0 ⟶ V` factoring through the coarse
open `B` with dominant positive-generic-rank `sV0`, after shrinking
`U_V0` around its generic point the 2-fibre product of `aH ≫ q` with
the restricted chart is a reduced scheme finite and dominant over the
shrunk target chart, with dominant projection to `H`. Affineness of
`H` is essential: the composite `aH ≫ q` is then separated and
quasi-compact, and finiteness spreads from the generic point to a
neighbourhood by compactifying the composite and removing the closed
images of the boundary and of the positive-dimensional fibre locus,
neither of which contains the generic point where the fibre is finite
(for arbitrary integral `H` the conclusion is false: doubling every
integer point of `A1_Q` gives an integral étale chart over the identity
whose pullback to every nonempty target open is nonseparated, hence
not finite). The finite generic fibre is transferred from `rV` along
a common field as in `genericFiberPullbackFiniteChart_exists`. Step of
`atlasFiniteFlatPullbackChart_exists`. -/
@[blueprint "atlas_composite_finite_pullback_chart"]
theorem atlasCompositeFinitePullbackChart_exists {K : Type u} [Field K]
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
    (B : Scheme.{u}) (hB : AlgebraicGeometry.IsIntegral B)
    (jB : yoneda.obj B ⟶ (selectedCoarseDenseAffineOpen X V).1.left.obj)
    (hjB : (@IsOpenImmersion).presheaf jB)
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
    (H : Scheme.{u}) (hHint : AlgebraicGeometry.IsIntegral H) (hHaff : IsAffine H)
    (aH : StackInGroupoids.Hom (schemeStack H) W.W.toStack)
    (haH : IsRepresentableWith (HoldsViaSome @Etale) aH)
    (hgenH : ∃ η : H, η ∈ genericPoints H ∧
      IsSubstackGenericPointImage S.X W.W
        (dmFiniteTypeProperStacks.pointOfScheme S.X H
          (aH.vcomp (W.W.inclusionOver S).left) η))
    (hrepH : ∃ (R : SpaceRep (aH.vcomp q.left) rV) (T : Scheme.{u})
      (e : yoneda.obj T ≅ R.space),
      IsFinite (yoneda.preimage (e.hom ≫ R.toBase)))
    (hdegH : finitePointFiberDegree (aH.vcomp q.left) rV ≠ 0) :
    ∃ (U_W U_V : Scheme.{u}) (h : U_W ⟶ U_V) (ρ : U_W ⟶ H) (sV : U_V ⟶ B)
      (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
      (_ : AlgebraicGeometry.IsReduced U_W) (_ : AlgebraicGeometry.IsIntegral U_V),
      Nonempty U_V ∧ IsFinite h ∧ IsDominant h ∧ IsDominant ρ ∧ IsDominant sV ∧
      IsRepresentableWith (HoldsViaSome @Etale) aV ∧
      IsTwoCartesian (HodgeAtoms.schemeStackMap ρ) (HodgeAtoms.schemeStackMap h)
        (aH.vcomp q.left) aV ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (aV.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV ≫ jB))) ∧
      0 < @Module.finrank B.functionField
          ↥((Limits.pullback sV (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) _ _
          (@Algebra.toModule _ _ _ _
            (((Scheme.ΓSpecIso B.functionField).inv ≫
              (Limits.pullback.snd sV (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra)) ∧
      closure {StackPoints.ofScheme aV (genericPoint U_V)} = Set.univ ∧
      (∃ x : U_W, h.base x = genericPoint U_V) := by
  obtain ⟨U1, hint1, i1, P, h0, ρ0, aV1, hi1, _hne1, hgen1map, haV1eq, haV1rep, hgen1,
    hPred, h0lft, h0qs, h0qc, hcart0, hgf0, xP, hxPh, hxPρ⟩ :=
    atlasCompositeChartPullbackScheme W V q hq hdense hdim U_V0 hUV0 hUV0ne aV0 haV0
      hgenU0 F rV hgen H hHint hHaff aH haH hgenH hrepH hdegH
  haveI : AlgebraicGeometry.IsIntegral U_V0 := hUV0
  haveI : AlgebraicGeometry.IsIntegral U1 := hint1
  haveI : IsOpenImmersion i1 := hi1
  haveI : AlgebraicGeometry.IsReduced P := hPred
  haveI : LocallyOfFiniteType h0 := h0lft
  haveI : QuasiSeparated h0 := h0qs
  haveI : QuasiCompact h0 := h0qc
  obtain ⟨U_W, U_V', hintU', h, iW, iU2, hWred, hUne, hfin, hdom, hiW, hiU2, _hcompat,
    hpb, hgenU2⟩ :=
    finiteNeighborhoodSchemePackaging h0 hgf0 ⟨⊤, trivial, inferInstance⟩ ⟨xP, hxPh⟩
  haveI : AlgebraicGeometry.IsIntegral U_V' := hintU'
  haveI : IsOpenImmersion iW := hiW
  haveI : IsOpenImmersion iU2 := hiU2
  have hcoarse1 : Nonempty (Pseudofunctor.StrongTrans.Modification
      (aV1.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (i1 ≫ sV0) ≫ jB))) := by
    rw [haV1eq]
    exact genericChartCoarseRestrictMap V B jB U_V0 aV0 sV0 hcoarseV0 U1 i1
  obtain ⟨aV', haV', hcart, hcoarse', hgen'⟩ :=
    atlasCompositeChartRestrictionTwoCartesian W V q B jB U1 hint1 (i1 ≫ sV0) aV1
      haV1rep hcoarse1 hgen1 H aH P h0 ρ0 hcart0 U_W U_V' h iW iU2 hpb hgenU2
  have hcoarse'' : Nonempty (Pseudofunctor.StrongTrans.Modification
      (aV'.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ((iU2 ≫ i1) ≫ sV0) ≫ jB))) := by
    rw [CategoryTheory.Category.assoc iU2 i1 sV0]
    exact hcoarse'
  have hgenfinal : (iU2 ≫ i1).base (genericPoint U_V') = genericPoint U_V0 := by
    have hcomp : (iU2 ≫ i1).base (genericPoint U_V') =
        i1.base (iU2.base (genericPoint U_V')) := rfl
    rw [hcomp, hgenU2, hgen1map]
  haveI : AlgebraicGeometry.IsIntegral B := hB
  have hfinV : IsFinite (Limits.pullback.snd sV0 (B.fromSpecStalk (genericPoint B))) :=
    genericFibreFiniteOfEtaleChart V B hB jB hjB U_V0 hUV0 aV0 sV0 haV0 hcoarseV0
  have hgenmemΩ : genericPoint U_V0 ∈ (iU2 ≫ i1).opensRange := by
    have hmem : genericPoint U_V0 ∈ Set.range ⇑(iU2 ≫ i1) :=
      ⟨genericPoint U_V', hgenfinal⟩
    rwa [← Scheme.Hom.coe_opensRange] at hmem
  haveI : Nonempty (iU2 ≫ i1).opensRange.toScheme := ⟨⟨genericPoint U_V0, hgenmemΩ⟩⟩
  have hintΩ : AlgebraicGeometry.IsIntegral (iU2 ≫ i1).opensRange.toScheme :=
    isIntegral_of_isOpenImmersion (iU2 ≫ i1).opensRange.ι
  have hposΩ := (genericRankOpenRestrict (K := B.functionField) B hB U_V0 hUV0 sV0 hdsV0
    hfinV hposV0 (iU2 ≫ i1).opensRange hgenmemΩ hintΩ
    ((iU2 ≫ i1).opensRange.ι ≫ sV0) rfl).2
  have hpos' := genericRankPosIsoPrecomp ((iU2 ≫ i1).opensRange.ι ≫ sV0)
    (iU2 ≫ i1).isoOpensRange hposΩ
  have heq : (iU2 ≫ i1).isoOpensRange.hom ≫ ((iU2 ≫ i1).opensRange.ι ≫ sV0) =
      (iU2 ≫ i1) ≫ sV0 := by
    rw [← Category.assoc, Scheme.Hom.isoOpensRange_hom_ι]
  rw [heq] at hpos'
  have hiUdom : IsDominant (iU2 ≫ i1) := by
    refine ⟨fun y => ?_⟩
    have hgenmem : (genericPoint U_V0 : U_V0) ∈ closure (Set.range ⇑(iU2 ≫ i1)) :=
      subset_closure ⟨genericPoint U_V', hgenfinal⟩
    have hycl : y ∈ closure ({(genericPoint U_V0 : U_V0)} : Set U_V0) :=
      specializes_iff_mem_closure.mp
        ((genericPoint_spec U_V0).specializes (Set.mem_univ y))
    exact closure_minimal (Set.singleton_subset_iff.mpr hgenmem) isClosed_closure hycl
  haveI : IsDominant (iU2 ≫ i1) := hiUdom
  haveI : IsDominant sV0 := hdsV0
  have hdsV' : IsDominant ((iU2 ≫ i1) ≫ sV0) := inferInstance
  haveI : AlgebraicGeometry.IsIntegral H := hHint
  obtain ⟨w, hwW, hwh⟩ :=
    Stacks.AlgebraicGeometry.IsPullback.exists_preimage_scheme hpb xP (genericPoint U_V')
      (hxPh.trans hgenU2.symm)
  have hρw : (iW ≫ ρ0).base w = genericPoint H := by
    rw [Scheme.Hom.comp_apply, hwW]
    exact hxPρ
  have hdρ : IsDominant (iW ≫ ρ0) := by
    refine ⟨fun y => ?_⟩
    have hgenmem : (genericPoint H : H) ∈ closure (Set.range ⇑(iW ≫ ρ0)) :=
      subset_closure ⟨w, hρw⟩
    have hycl : y ∈ closure ({(genericPoint H : H)} : Set H) :=
      specializes_iff_mem_closure.mp
        ((genericPoint_spec H).specializes (Set.mem_univ y))
    exact closure_minimal (Set.singleton_subset_iff.mpr hgenmem) isClosed_closure hycl
  exact ⟨U_W, U_V', h, iW ≫ ρ0, (iU2 ≫ i1) ≫ sV0, aV', hWred, hintU', hUne, hfin, hdom,
    hdρ, hdsV', haV', hcart, hcoarse'', hpos', hgen', ⟨w, hwh⟩⟩

end HodgeAtoms.Stack
