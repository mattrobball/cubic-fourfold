module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_fiber_chart_coarse_factorisation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_fiber_pullback_finite_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_fiber_coarse_lift_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_coarse_degree_finite

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Generic-point-only compatible diagram: the same conclusion as
`genericFibreCompatibleDiagram_exists`, but finite representability of `q` after
every scheme base change is replaced by finiteness of the single scheme fibre
over the generic field point `rV`. Properness, equal dimensions and dense image
make `q` generically finite, so charts may be shrunk to a dense open where the
pulled-back map is finite. Tested on the blow-up of `A^2` at `0` (`q` the
blow-up, `g = id`: the generic fibre is `Spec k(Y)`, finite, while `q` is not
finite representable). -/
@[blueprint "generic_fiber_compatible_diagram_generic"]
theorem genericFibreCompatibleDiagram_generic_exists {K : Type u} [Field K]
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
    (d : ℕ) (hd : HasCoarseDegree W V q d)
    (F : Type u) [Field F]
    (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V.W.toStack)
    (hgen : closure {StackPoints.ofScheme rV (IsLocalRing.closedPoint F)} = Set.univ)
    (hrep : ∃ (R : SpaceRep q.left rV) (T : Scheme.{u})
        (e : yoneda.obj T ≅ R.space),
        IsFinite (yoneda.preimage (e.hom ≫ R.toBase))) :
    ∃ (U_W U_V A B : Scheme.{u})
      (h : U_W ⟶ U_V) (sW : U_W ⟶ A) (sV : U_V ⟶ B) (g : A ⟶ B)
      (_ : AlgebraicGeometry.IsReduced U_W) (_ : AlgebraicGeometry.IsReduced U_V) (_ : AlgebraicGeometry.IsIntegral A) (_ : AlgebraicGeometry.IsIntegral B)
      (_ : IsDominant h) (_ : IsDominant sW) (_ : IsDominant sV) (_ : IsDominant g),
      h ≫ sV = sW ≫ g ∧ IsFinite h ∧
      (letI : Algebra B.functionField A.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra;
        Module.Finite B.functionField A.functionField) ∧
      0 < (letI : Algebra B.functionField
              ((Limits.pullback (sV) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) :=
              ((Scheme.ΓSpecIso B.functionField).inv ≫
                (Limits.pullback.snd (sV) (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra;
        Module.finrank B.functionField
          ((Limits.pullback (sV) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤))) ∧
      ∃ (T : Scheme.{u}) (R : SpaceRep q.left rV)
      (eT : yoneda.obj T ≅ R.space) (p : T ⟶ Spec (CommRingCat.of F))
      (_ : yoneda.map p = eT.hom ≫ R.toBase)
      (_ : IsFinite (yoneda.preimage (eT.hom ≫ R.toBase)))
      (f : (selectedCoarseDenseAffineOpen S W).1 ⟶
        (selectedCoarseDenseAffineOpen X V).1)
      (jA : yoneda.obj A ⟶ (selectedCoarseDenseAffineOpen S W).1.left.obj)
      (jB : yoneda.obj B ⟶ (selectedCoarseDenseAffineOpen X V).1.left.obj),
      (DenseRange (Points.map f.left.hom) ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((selectedCoarseDenseAffineOpen S W).2.1.left.vcomp
            (HodgeAtoms.Stack.ofPresheafHom f.left.hom))
          (q.left.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)) ∧
        IsAffine A ∧ Nonempty A ∧ IsAffine B ∧ Nonempty B ∧
        (@IsOpenImmersion).presheaf jA ∧ DenseRange (Points.map jA) ∧
        (@IsOpenImmersion).presheaf jB ∧ DenseRange (Points.map jB) ∧
        yoneda.map g ≫ jB = jA ≫ f.left.hom ∧
        (letI : Algebra B.functionField A.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra;
          Module.finrank B.functionField A.functionField = d)) ∧
      ∃ (aW : StackInGroupoids.Hom (schemeStack U_W) W.W.toStack)
        (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack),
        IsRepresentableWith (HoldsViaSome @Etale) aV ∧
        IsTwoCartesian aW (HodgeAtoms.schemeStackMap h) q.left aV ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (aW.vcomp (selectedCoarseDenseAffineOpen S W).2.1.left)
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sW ≫ jA))) ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (aV.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV ≫ jB))) := by
  obtain ⟨A, B, g, hA, hB, hg, f, jA, jB, hfdense, hπf, hAaff, hAne, hBaff, hBne,
    hjA, hjAdense, hjB, hjBdense, hgcomm, hdeq⟩ := hd
  obtain ⟨R0, T0, e0, hfin0⟩ := hrep
  obtain ⟨U_V, sV, aV, hUV, hUVne, hdsV, haV, hcoarseV, hposV, hgenU⟩ :=
    genericFiberChartCoarseFactorisation_exists V B hB jB hjB hjBdense
  obtain ⟨U_W2, U_V2, h2, sV2, aW2, aV2, hUW2red, hUV2int, hUV2ne, hdh2, hfinite2,
    hdsV2, haV2, hcart2, hcoarseV2, hposV2, hgenU2⟩ :=
    genericFiberPullbackFiniteChart_exists W V q hq hdense hdim B hB jB hjB U_V hUV hUVne
      sV hdsV aV haV hcoarseV hposV hgenU F rV hgen ⟨R0, T0, e0, hfin0⟩
  obtain ⟨U_W', U_V', h', sV', sW, aW, aV', hUWred, hUVred, hUVint, hUVne', hdh',
    hfinite', hdsV', hdsW, hcomm, haV', hcart', hcoarseV', hcoarseW, hposV'⟩ :=
    genericFiberCoarseLiftChart_exists W V q hdense U_W2 U_V2 A B h2 sV2 g hUW2red
      hUV2int hUV2ne hA hB hdh2 hdsV2 hg hfinite2 f jA jB hπf hjA hjB hjAdense hgcomm
      aW2 aV2 haV2 hcart2 hcoarseV2 hposV2 hgenU2
  have hfinAB := genericCoarseDegreeFinite W V q hq hdense hdim A B g hA hB hg f jA jB
    hfdense hπf hjA hjB hgcomm d hdeq F rV hgen ⟨R0, T0, e0, hfin0⟩
  refine ⟨U_W', U_V', A, B, h', sW, sV', g, hUWred, hUVred, hA, hB, hdh', hdsW, hdsV',
    hg, hcomm, hfinite', hfinAB, hposV', ⟨T0, R0, e0,
    yoneda.preimage (e0.hom ≫ R0.toBase), yoneda.map_preimage _, hfin0, f, jA, jB,
    ⟨hfdense, hπf, hAaff, hAne, hBaff, hBne, hjA, hjAdense, hjB, hjBdense, hgcomm,
      hdeq⟩, aW, aV', haV', hcart', hcoarseW, hcoarseV'⟩⟩

end HodgeAtoms.Stack
