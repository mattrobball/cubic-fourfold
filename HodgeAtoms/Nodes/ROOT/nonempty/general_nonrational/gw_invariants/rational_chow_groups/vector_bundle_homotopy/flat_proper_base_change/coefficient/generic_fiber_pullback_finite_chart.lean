module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_chart_pullback_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_coarse_restrict_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.finite_neighborhood_scheme_packaging
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_restriction_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_fibre_finite_of_etale_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_rank_open_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_rank_pos_iso_precomp
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Finite pullback chart near the generic point: for a proper dense-image
`q : W ⟶ V` of equal-dimensional integral closed substacks and an étale chart
`aV : U_V ⟶ V` whose generic point maps to the generic point of `V`, if the
scheme fibre of `q` over the generic field point `rV` is finite, then after
shrinking `U_V` around its generic point the 2-fibre product
`W ×_V U_V` is a reduced scheme finite and dominant over `U_V`. The generic
fibre over `Spec K(U_V)` is finite by transfer along a common field with
`rV` (`finitePointFiberDegree_common_field` and its representation variants);
properness of the base change spreads finiteness to a neighbourhood of the
generic point (scheme-level form:
`exists_finite_neighborhood_of_genericFiber_finite`,
`isFinite_restrict_of_locallyQuasiFinite_of_genericFiber_finite`). The
open immersion `jB` makes the generic fibre of `sV` over `B` finite
(`genericFibreFiniteOfEtaleChart`), as required to transfer positive
generic rank to the restricted chart. Step of
`genericFibreCompatibleDiagram_generic_exists`. -/
@[blueprint "generic_fiber_pullback_finite_chart"]
theorem genericFiberPullbackFiniteChart_exists {K : Type u} [Field K]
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
    (B : Scheme.{u}) (hB : IsIntegral B)
    (jB : yoneda.obj B ⟶ (selectedCoarseDenseAffineOpen X V).1.left.obj)
    (hjB : (@IsOpenImmersion).presheaf jB)
    (U_V : Scheme.{u}) (hUV : IsIntegral U_V) (hUVne : Nonempty U_V)
    (sV : U_V ⟶ B) (hdsV : IsDominant sV)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (haV : IsRepresentableWith (HoldsViaSome @Etale) aV)
    (hcoarseV : Nonempty (Pseudofunctor.StrongTrans.Modification
      (aV.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV ≫ jB))))
    (hposV : 0 < @Module.finrank B.functionField
          ↥((Limits.pullback sV (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) _ _
          (@Algebra.toModule _ _ _ _
            (((Scheme.ΓSpecIso B.functionField).inv ≫
              (Limits.pullback.snd sV (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra)))
    (hgenU : closure {StackPoints.ofScheme aV (genericPoint U_V)} = Set.univ)
    (F : Type u) [Field F]
    (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V.W.toStack)
    (hgen : closure {StackPoints.ofScheme rV (IsLocalRing.closedPoint F)} = Set.univ)
    (hrep : ∃ (R : SpaceRep q.left rV) (T : Scheme.{u})
        (e : yoneda.obj T ≅ R.space),
        IsFinite (yoneda.preimage (e.hom ≫ R.toBase))) :
    ∃ (U_W U_V' : Scheme.{u}) (h : U_W ⟶ U_V') (sV' : U_V' ⟶ B)
      (aW : StackInGroupoids.Hom (schemeStack U_W) W.W.toStack)
      (aV' : StackInGroupoids.Hom (schemeStack U_V') V.W.toStack)
      (_ : IsReduced U_W) (_ : IsIntegral U_V'),
      Nonempty U_V' ∧ IsDominant h ∧ IsFinite h ∧ IsDominant sV' ∧
      IsRepresentableWith (HoldsViaSome @Etale) aV' ∧
      IsTwoCartesian aW (HodgeAtoms.schemeStackMap h) q.left aV' ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (aV'.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV' ≫ jB))) ∧
      0 < (letI : Algebra B.functionField
              ((Limits.pullback (sV') (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) :=
              ((Scheme.ΓSpecIso B.functionField).inv ≫
                (Limits.pullback.snd (sV') (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra;
        Module.finrank B.functionField
          ((Limits.pullback (sV') (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤))) ∧
      closure {StackPoints.ofScheme aV' (genericPoint U_V')} = Set.univ := by
  obtain ⟨U1, hint1, i1, P, h0, aW0, aV1, hi1, _hne1, hgen1map, haV1eq, haV1rep, hgen1,
    hPred, h0lft, h0qs, h0qc, hcart0, hgf0, hne0⟩ :=
    genericChartPullbackScheme W V q hq hdense U_V hUV hUVne aV haV hgenU F rV hgen hrep
  haveI : IsIntegral U_V := hUV
  haveI : IsIntegral U1 := hint1
  haveI : IsOpenImmersion i1 := hi1
  haveI : IsReduced P := hPred
  haveI : LocallyOfFiniteType h0 := h0lft
  haveI : QuasiSeparated h0 := h0qs
  haveI : QuasiCompact h0 := h0qc
  obtain ⟨U_W, U_V', hintU', h, iW, iU2, hWred, hUne, hfin, hdom, hiW, hiU2, _hcompat,
    hpb, hgenU2⟩ := finiteNeighborhoodSchemePackaging h0 hgf0 ⟨⊤, trivial, inferInstance⟩ hne0
  haveI : IsIntegral U_V' := hintU'
  haveI : IsOpenImmersion iW := hiW
  haveI : IsOpenImmersion iU2 := hiU2
  have hcoarse1 : Nonempty (Pseudofunctor.StrongTrans.Modification
      (aV1.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (i1 ≫ sV) ≫ jB))) := by
    rw [haV1eq]
    exact genericChartCoarseRestrictMap V B jB U_V aV sV hcoarseV U1 i1
  obtain ⟨aW, aV', haV', hcart, hcoarse', hgen'⟩ :=
    chartRestrictionTwoCartesian W V q B jB U1 hint1 (i1 ≫ sV) aV1 haV1rep hcoarse1 hgen1
      P h0 aW0 hcart0 U_W U_V' h iW iU2 hpb hgenU2
  have hcoarse'' : Nonempty (Pseudofunctor.StrongTrans.Modification
      (aV'.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ((iU2 ≫ i1) ≫ sV) ≫ jB))) := by
    rw [CategoryTheory.Category.assoc iU2 i1 sV]
    exact hcoarse'
  have hgenfinal : (iU2 ≫ i1).base (genericPoint U_V') = genericPoint U_V := by
    have hcomp : (iU2 ≫ i1).base (genericPoint U_V') =
        i1.base (iU2.base (genericPoint U_V')) := rfl
    rw [hcomp, hgenU2, hgen1map]
  haveI : IsIntegral B := hB
  have hfinV : IsFinite (Limits.pullback.snd sV (B.fromSpecStalk (genericPoint B))) :=
    genericFibreFiniteOfEtaleChart V B hB jB hjB U_V hUV aV sV haV hcoarseV
  -- Positive generic rank of `(iU2 ≫ i1) ≫ sV`, directly from the two
  -- providers (formerly the retired wrapper `generic_rank_pos_open_restriction`):
  -- identify `U_V'` with its open image `Ω` in `U_V`, apply
  -- `genericRankOpenRestrict` to `Ω`, and transport along `U_V' ≅ Ω`.
  have hgenmemΩ : genericPoint U_V ∈ (iU2 ≫ i1).opensRange := by
    have hmem : genericPoint U_V ∈ Set.range ⇑(iU2 ≫ i1) :=
      ⟨genericPoint U_V', hgenfinal⟩
    rwa [← Scheme.Hom.coe_opensRange] at hmem
  haveI : Nonempty (iU2 ≫ i1).opensRange.toScheme := ⟨⟨genericPoint U_V, hgenmemΩ⟩⟩
  have hintΩ : IsIntegral (iU2 ≫ i1).opensRange.toScheme :=
    isIntegral_of_isOpenImmersion (iU2 ≫ i1).opensRange.ι
  have hposΩ := (genericRankOpenRestrict (K := B.functionField) B hB U_V hUV sV hdsV
    hfinV hposV (iU2 ≫ i1).opensRange hgenmemΩ hintΩ
    ((iU2 ≫ i1).opensRange.ι ≫ sV) rfl).2
  have hpos' := genericRankPosIsoPrecomp ((iU2 ≫ i1).opensRange.ι ≫ sV)
    (iU2 ≫ i1).isoOpensRange hposΩ
  have heq : (iU2 ≫ i1).isoOpensRange.hom ≫ ((iU2 ≫ i1).opensRange.ι ≫ sV) =
      (iU2 ≫ i1) ≫ sV := by
    rw [← Category.assoc, Scheme.Hom.isoOpensRange_hom_ι]
  rw [heq] at hpos'
  have hiUdom : IsDominant (iU2 ≫ i1) := by
    refine ⟨fun y => ?_⟩
    have hgenmem : (genericPoint U_V : U_V) ∈ closure (Set.range ⇑(iU2 ≫ i1)) :=
      subset_closure ⟨genericPoint U_V', hgenfinal⟩
    have hycl : y ∈ closure ({(genericPoint U_V : U_V)} : Set U_V) :=
      specializes_iff_mem_closure.mp
        ((genericPoint_spec U_V).specializes (Set.mem_univ y))
    exact closure_minimal (Set.singleton_subset_iff.mpr hgenmem) isClosed_closure hycl
  haveI : IsDominant (iU2 ≫ i1) := hiUdom
  haveI : IsDominant sV := hdsV
  have hdsV' : IsDominant ((iU2 ≫ i1) ≫ sV) := inferInstance
  exact ⟨U_W, U_V', h, (iU2 ≫ i1) ≫ sV, aW, aV', hWred, hintU', hUne, hdom, hfin, hdsV',
    haV', hcart, hcoarse'', hpos', hgen'⟩

end HodgeAtoms.Stack
