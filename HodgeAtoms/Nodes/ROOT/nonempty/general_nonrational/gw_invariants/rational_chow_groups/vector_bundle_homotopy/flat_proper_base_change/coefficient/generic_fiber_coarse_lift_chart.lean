module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.finite_coarse_shrink_opens
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.finite_chart_two_cartesian_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.coarse_chart_factor_through_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.restricted_chart_generic_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_rank_open_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_fibre_finite_of_etale_chart

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Coarse lift of a finite pullback chart: given a finite dominant
`h : U_W ⟶ U_V` with `U_W` the 2-fibre product of `q` and the étale chart
`aV`, and the coarse compatibility data of `HasCoarseDegree` (dense
`f : M_W ⟶ M_V` with `π_W ≫ f ≅ q ≫ π_V`, open immersions `jA`, `jB` with
`jB ∘ g = f ∘ jA`), shrink `U_V` to the open complementing the finite image
of the complement of the preimage of `A` in `U_W` (and `U_W` to its
preimage). The shrunk square is still 2-Cartesian, `h` is still finite and
dominant, `sV` restricted still has positive generic rank, and now
`aW` followed by `π_W` factors through `jA`, giving a dominant
`sW : U_W ⟶ A` with `h ≫ sV = sW ≫ g`. Step of
`genericFibreCompatibleDiagram_generic_exists`. -/
@[blueprint "generic_fiber_coarse_lift_chart"]
theorem genericFiberCoarseLiftChart_exists {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hdense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
    (U_W U_V A B : Scheme.{u})
    (h : U_W ⟶ U_V) (sV : U_V ⟶ B) (g : A ⟶ B)
    (hUW : IsReduced U_W) (hUV : IsIntegral U_V) (hUVne : Nonempty U_V)
    (hA : IsIntegral A) (hB : IsIntegral B)
    (hdh : IsDominant h) (hdsV : IsDominant sV) (hdg : IsDominant g)
    (hfinite : IsFinite h)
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
    (aW : StackInGroupoids.Hom (schemeStack U_W) W.W.toStack)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (haV : IsRepresentableWith (HoldsViaSome @Etale) aV)
    (hcart : IsTwoCartesian aW (HodgeAtoms.schemeStackMap h) q.left aV)
    (hcoarseV : Nonempty (Pseudofunctor.StrongTrans.Modification
      (aV.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV ≫ jB))))
    (hposV : 0 < @Module.finrank B.functionField
          ↥((Limits.pullback sV (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) _ _
          (@Algebra.toModule _ _ _ _
            (((Scheme.ΓSpecIso B.functionField).inv ≫
              (Limits.pullback.snd sV (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra)))
    (hgenU : closure {StackPoints.ofScheme aV (genericPoint U_V)} = Set.univ) :
    ∃ (U_W' U_V' : Scheme.{u}) (h' : U_W' ⟶ U_V') (sV' : U_V' ⟶ B) (sW : U_W' ⟶ A)
      (aW' : StackInGroupoids.Hom (schemeStack U_W') W.W.toStack)
      (aV' : StackInGroupoids.Hom (schemeStack U_V') V.W.toStack)
      (_ : IsReduced U_W') (_ : IsReduced U_V') (_ : IsIntegral U_V'),
      Nonempty U_V' ∧ IsDominant h' ∧ IsFinite h' ∧ IsDominant sV' ∧ IsDominant sW ∧
      h' ≫ sV' = sW ≫ g ∧
      IsRepresentableWith (HoldsViaSome @Etale) aV' ∧
      IsTwoCartesian aW' (HodgeAtoms.schemeStackMap h') q.left aV' ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (aV'.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV' ≫ jB))) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (aW'.vcomp (selectedCoarseDenseAffineOpen S W).2.1.left)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sW ≫ jA))) ∧
      0 < (letI : Algebra B.functionField
              ((Limits.pullback (sV') (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) :=
              ((Scheme.ΓSpecIso B.functionField).inv ≫
                (Limits.pullback.snd (sV') (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra;
        Module.finrank B.functionField
          ((Limits.pullback (sV') (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤))) := by
  obtain ⟨ΩW, ΩV, h', hgenmem, hfact, hΩW, hfin', hdom', hredW, hredV, hintV, hneV, hland⟩ :=
    finiteCoarseShrinkOpens_exists W V q hdense U_W U_V A B h sV g hUW hUV hUVne
      hA hB hdh hdsV hdg hfinite f jA jB hπf hjA hjB hjAdense hgcomm aW aV haV
      hcart hcoarseV hposV hgenU
  obtain ⟨hcart', haV', hcoarseV'⟩ :=
    finiteChartTwoCartesianRestrict W V q U_W U_V B h sV jB ΩW ΩV h' hfact hΩW aW aV
      haV hcart ((schemeStackMap ΩW.ι).vcomp aW) ((schemeStackMap ΩV.ι).vcomp aV)
      rfl rfl (ΩV.ι ≫ sV) rfl hcoarseV
  obtain ⟨sW, hdomW, hcomm, hcoarseW⟩ :=
    coarseChartFactorThroughOpen_exists W V q U_W U_V A B h sV g f jA jB hjA hjB
      hjAdense hπf hgcomm ΩW ΩV h' hfact (ΩV.ι ≫ sV) rfl
      ((schemeStackMap ΩW.ι).vcomp aW) ((schemeStackMap ΩV.ι).vcomp aV) hcart'
      hcoarseV' hland
      (restrictedChartGenericPoint_exists W V q U_W U_V h ΩW ΩV h' hfact aW aV haV
        hcart hdom' hneV)
  -- The generic fibre of `sV` is finite: it is the base change of the
  -- étale chart `aV` to the generic field point of `V` (see
  -- `genericFibreFiniteOfEtaleChart`), which is the finiteness hypothesis
  -- `genericRankOpenRestrict` needs.
  have hfinV : IsFinite (Limits.pullback.snd sV (B.fromSpecStalk (genericPoint B))) :=
    genericFibreFiniteOfEtaleChart V B hB jB hjB U_V hUV aV sV haV hcoarseV
  obtain ⟨hdomV', hposV'⟩ :=
    genericRankOpenRestrict (K := K) B hB U_V hUV sV hdsV hfinV hposV ΩV hgenmem hintV
      (ΩV.ι ≫ sV) rfl
  exact ⟨ΩW.toScheme, ΩV.toScheme, h', ΩV.ι ≫ sV, sW,
    (schemeStackMap ΩW.ι).vcomp aW, (schemeStackMap ΩV.ι).vcomp aV, hredW, hredV,
    hintV, hneV, hdom', hfin', hdomV', hdomW, hcomm, haV', hcart', hcoarseV',
    hcoarseW, hposV'⟩

end HodgeAtoms.Stack

