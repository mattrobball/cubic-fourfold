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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_fiber_chart_coarse_factorisation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_finite_flat_pullback_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_chart_degree_rank
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- Atlas form of `flatProperFiniteFlatChartOverImage`: a proper
dense-image morphism of equal-dimensional integral closed substacks whose
composite with a representable étale atlas of the source has finite scheme
fibre over a generic field-valued point of the target admits a finite flat
scheme chart over a dense open neighbourhood of the generic point of the
target. The chart square commutes up to isomorphism over `q`; it is not
asserted 2-Cartesian (that would force representability of `q`). The
constant finite fibre degrees `e` of the `W`-chart and `eV` of the
`V`-chart at generic field-valued points and the coarse degree `d`
determine the generic finrank of the chart morphism by
`e * d * stab(V) / (eV * stab(W))`, accounting separately for the relative
generic stabilizers. The source chart is the full base change of an
étale scheme cover of generic degree `m` over `W` along the target chart.
Thus the degree over `W` of the resulting chart is `m * eV`. -/
@[blueprint "stack_flat_proper_finite_flat_atlas_chart_over_image"]
theorem flatProperFiniteFlatAtlasChartOverImage {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (W : IntegralClosedSubstack X) (V : IntegralClosedSubstack Y)
    (q : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y))
    (hq : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties X W)
      (closedSubstack_inherits_stack_properties Y V) q)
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
    (U : Scheme.{u}) (_hU : IsIntegral U)
    (aU : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (haU : IsRepresentableWith (HoldsViaSome @Etale) aU)
    (hgenU : ∃ η : U, η ∈ genericPoints U ∧
      IsSubstackGenericPointImage X.X W.W
        (dmFiniteTypeProperStacks.pointOfScheme X.X U
          (aU.vcomp (W.W.inclusionOver X).left) η))
    (hrepU : ∃ (R : SpaceRep (aU.vcomp q.left) rV) (T : Scheme.{u})
      (e : yoneda.obj T ≅ R.space),
      IsFinite (yoneda.preimage (e.hom ≫ R.toBase)))
    (hdegU : finitePointFiberDegree (aU.vcomp q.left) rV ≠ 0) :
    ∃ (U_W U_V : Scheme.{u}) (h : U_W ⟶ U_V) (_ : IsFinite h) (_ : Flat h)
      (e eV : ℕ)
      (aW : StackInGroupoids.Hom (schemeStack U_W) W.W.toStack)
      (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
      (_ : IsReduced U_W) (_ : IsIntegral U_V),
      0 < e ∧ 0 < eV ∧
      (∀ η : U_V, η ∈ genericPoints U_V →
        IsSubstackGenericPointImage Y.X V.W
          (dmFiniteTypeProperStacks.pointOfScheme Y.X U_V
            (aV.vcomp (V.W.inclusionOver Y).left) η)) ∧
      (∀ η : U_W, η ∈ genericPoints U_W → h η ∈ genericPoints U_V →
        IsSubstackGenericPointImage X.X W.W
          (dmFiniteTypeProperStacks.pointOfScheme X.X U_W
            (aW.vcomp (W.W.inclusionOver X).left) η)) ∧
      IsRepresentableWith (HoldsViaSome @Etale) aV ∧
      IsRepresentableWith (HoldsViaSome @Etale) aW ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack U_W).toSchPseudofunctor)
        (G := V.W.toStack.toSchPseudofunctor))
        (aW.vcomp q.left)
        ((HodgeAtoms.schemeStackMap h).vcomp aV)) ∧
      (∀ (F' : Type u) [Field F']
        (t : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F'))) W.W.toStack),
        closure {StackPoints.ofScheme t (IsLocalRing.closedPoint F')} = Set.univ →
        finitePointFiberDegree aW t = e) ∧
      (∀ (F' : Type u) [Field F']
        (t : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F'))) V.W.toStack),
        closure {StackPoints.ofScheme t (IsLocalRing.closedPoint F')} = Set.univ →
        finitePointFiberDegree aV t = eV) ∧
      (∀ η : U_V, η ∈ genericPoints U_V →
        (h.finrank η : ℚ) = (e : ℚ) * (d : ℚ) * (genericStabilizerOrder Y V : ℚ) /
          ((eV : ℚ) * (genericStabilizerOrder X W : ℚ))) ∧
      ∃ (H : Scheme.{u}) (aH : StackInGroupoids.Hom (schemeStack H) W.W.toStack)
        (ρ : U_W ⟶ H) (m : ℕ),
        0 < m ∧ e = m * eV ∧
        IsRepresentableWith (HoldsViaSome @Etale) aH ∧
        (∀ (F' : Type u) [Field F']
          (t : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F'))) W.W.toStack),
          closure {StackPoints.ofScheme t (IsLocalRing.closedPoint F')} = Set.univ →
          finitePointFiberDegree aH t = m) ∧
        Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack U_W).toSchPseudofunctor)
          (G := W.W.toStack.toSchPseudofunctor))
          aW ((HodgeAtoms.schemeStackMap ρ).vcomp aH)) ∧
        IsTwoCartesian (HodgeAtoms.schemeStackMap ρ) (HodgeAtoms.schemeStackMap h)
          (aH.vcomp q.left) aV := by
  classical
  obtain ⟨A, B, g, hA, hB, hg, f, jA, jB, _hfdense, hπf, _hAaff, _hAne, _hBaff, _hBne,
    hjA, hjAdense, hjB, hjBdense, hgcomm, hdeq⟩ := hd
  obtain ⟨U_V0, sV0, aV0, hUV0, hUV0ne, hdsV0, haV0, hcoarseV0, hposV0, hgenU0⟩ :=
    genericFiberChartCoarseFactorisation_exists V B hB jB hjB hjBdense
  obtain ⟨H, U_W, U_V, h, ρ, sU, sW, sV, aV, aH, hHint, hredUW, hintUV,
    hdρ, hdh, hdsU, hdsW, hdsV, _hUVne, hf, hfl, hcomm, hρsU, hfinAB, hfinAH,
    haH, haV, haW, hcart, hcoarseV, hcoarseW, hcoarseH, hposV, hgenV, hgenW⟩ :=
    atlasFiniteFlatPullbackChart_exists W V q hq hdense hdim A B g hA hB hg f jA jB hπf
      hjA hjB hjAdense hgcomm U_V0 hUV0 hUV0ne sV0 hdsV0 aV0 haV0 hcoarseV0 hposV0 hgenU0
      F rV hgen U _hU aU haU hgenU hrepU hdegU
  haveI := hf
  haveI := hfl
  obtain ⟨e, eV, m, he0, heV0, hm0, heq, hdegW, hdegV, hfinrank, hdegH⟩ :=
    atlasChartDegreeRank W V q A B g hA hB hg jA jB hjA hjB hjAdense hjBdense d hdeq hfinAB
      H U_W U_V h ρ sU sW sV aH aV hHint hredUW hintUV hdρ hdh hdsU hdsW hdsV hfinAH
      hcomm hρsU haH haV haW hcart hcoarseH hcoarseW hcoarseV hposV hgenV hgenW
  obtain ⟨Q, hapex, hfst, hsnd⟩ := hcart
  have hcommiso : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack U_W).toSchPseudofunctor)
        (G := V.W.toStack.toSchPseudofunctor))
        (((HodgeAtoms.schemeStackMap ρ).vcomp aH).vcomp q.left)
        ((HodgeAtoms.schemeStackMap h).vcomp aV)) :=
    ⟨Pseudofunctor.StrongTrans.associator _ _ _ ≪≫
      (TwoCartesianSquareAt.mk Q hapex hfst hsnd).comm⟩
  exact ⟨U_W, U_V, h, hf, hfl, e, eV,
    (HodgeAtoms.schemeStackMap ρ).vcomp aH, aV, hredUW, hintUV,
    he0, heV0, hgenV, hgenW, haV, haW, hcommiso, hdegW, hdegV, hfinrank,
    H, aH, ρ, m, hm0, heq, haH, hdegH, ⟨Iso.refl _⟩, ⟨Q, hapex, hfst, hsnd⟩⟩

end HodgeAtoms.Stack
