module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_push_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.substack_generic_point_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import Mathlib.AlgebraicGeometry.Fiber
import HodgeConjecture.Definitions.AlgebraicGeometry.Stratification.Basic
import HodgeConjecture.Lemmas.AlgebraicGeometry.Stratification.Basic
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.AlgebraicClosureBaseChange
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.FibreRankSemicontinuity
import StacksFrontier.AlgebraicGeometry.Chow.ZeroCyclesIsolatedPoint
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.EmbeddedResolution.CartierInverseImageCounterexamples
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_zpart_closed_rep_nonempty_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_zpart_closed_rep_space_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_closed_substack_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_isomorphic_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_isomorphic_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree.api.finitePointFiberDegree_eq_choice
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ClosedPointDegree
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u



/- Child of `chart_zpart_rep`: the closed scheme `RZ` in the scheme-theoretic
fibre over `a`, with the listed properties. Proof route: the 2-Cartesian
chart square identifies
`X' x_{Y'} Spec kappa(a)` with the scheme fibre `f.fiber a` of `f`, and under
this identification the 2-fibre product `Z x_T Spec kappa(a)` maps by a closed
immersion to `f.fiber a` (base change of the closed immersion `Z -> X'`
along `rC`, cut by the fibre over `a`); its points are exactly the fibre
points assigned to `Z`, since a fibre point maps to the generic point of its
assigned component (`hbranch`) and that generic point lies in the closed
substack `Z` exactly when the component is `Z`. The representing closed
subscheme `RZ` is finite over `kappa(a)`, closed immersions preserve residue
fields, and the local length at each point is `1`: the local ring is the
function field of `Z` over `T` base-changed to `kappa(a)` and localised, a
field because the chart realises the generic length `mZ` along `Z`
(`hlenC`, `hmZ`), so the nilpotent thickening of the ambient fibre over `T`
is exactly measured by `mZ / mT` and disappears in `RZ`. Transporting the
closed immersion along the Cartesian square gives a `SpaceRep` of
`qT.left` at `rT` represented by `RZ`, so `finitePointFiberDegree` is the
finrank of `RZ` by `finitePointFiberDegree_eq_of_finiteSpaceRep`; it is
nonzero since `qT` proper with dense image meets the generic point of `T`,
so `RZ` is nonempty and a nonempty finite scheme over a field has positive
finrank. -/
@[blueprint "chart_zpart_closed_rep"]
theorem cartesianChartZPartClosedRep {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (g : StackOver.Hom Y' Y) (hg : IsFlatMorphismDMStacks g.left)
    (g' : StackOver.Hom (StackOver.twoFibreProduct p g) X)
    (hg'proj : g'.left = TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left)
    (hg' : IsFlatMorphismDMStacks g'.left)
    (hX' : IsDeligneMumford (StackOver.twoFibreProduct p g).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.twoFibreProduct p g) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.twoFibreProduct p g))
    (hp' : IsProperMorphismDMStacks hX' hY' (StackOver.twoFibreProductSnd p g))
    (k l : ℤ)
    (W : {W : IntegralClosedSubstack X //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (hV : (Classical.choose (reducedImageFactorization hX hY p hp W.1)).dimension =
      WithBot.some (Int.toNat k : ℕ∞))
    (T : {T : IntegralClosedSubstack Y' //
      T.dimension = WithBot.some (Int.toNat l : ℕ∞) ∧ 0 ≤ l})
    (hT : IsInverseImageComponent g
      (Classical.choose (reducedImageFactorization hX hY p hp W.1)) T.1)
    (A C : Scheme.{u}) (a : A) (f : C ⟶ A) (hf : IsFinite f) (hfl : Flat f)
    (branch : f.fiber a →
      {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
        IsInverseImageComponent g' W.1 Z})
    (rA : StackInGroupoids.Hom (schemeStack A) Y'.X)
    (rC : StackInGroupoids.Hom (schemeStack C) (StackOver.twoFibreProduct p g).X)
    (ha : IsSubstackGenericPointImage Y'.X T.1.W
      (dmFiniteTypeProperStacks.pointOfScheme Y'.X A rA a))
    (hbranch : ∀ x : f.fiber a, IsSubstackGenericPointImage
      (StackOver.twoFibreProduct p g).X (branch x).1.W
        (dmFiniteTypeProperStacks.pointOfScheme (StackOver.twoFibreProduct p g).X C rC
          (f.fiberι a x)))
    (hcomm : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack C).toSchPseudofunctor)
      (G := Y'.X.toSchPseudofunctor))
      (rC.vcomp (StackOver.twoFibreProductSnd p g).left)
      ((HodgeAtoms.schemeStackMap f).vcomp rA)))
    (hcart : IsTwoCartesian rC (HodgeAtoms.schemeStackMap f)
      (StackOver.twoFibreProductSnd p g).left rA)
    (mT : ℚ)
    (hmT : HasFlatPullbackLength g
      (Classical.choose (reducedImageFactorization hX hY p hp W.1)) T.1 mT)
    (Z : {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
      IsInverseImageComponent g' W.1 Z})
    (mZ : ℚ) (hmZ : HasFlatPullbackLength g' W.1 Z.1 mZ)
    (hlenA : ((Module.length (A.presheaf.stalk a)
      (A.presheaf.stalk a)).toNat : ℚ) = mT)
    (hlenC : ∀ x : f.fiber a, branch x = Z →
      ((Module.length (C.presheaf.stalk (f.fiberι a x))
        (C.presheaf.stalk (f.fiberι a x))).toNat : ℚ) = mZ)
    (hAdeg : finitePointFiberDegree rA
      ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA) =
        genericStabilizerOrder Y' T.1)
    (rT : StackInGroupoids.Hom
          (schemeStack (Spec (CommRingCat.of (A.residueField a)))) T.1.W.toStack)
    (hrTiso : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack (Spec (CommRingCat.of (A.residueField a)))).toSchPseudofunctor)
          (G := Y'.X.toSchPseudofunctor))
          (rT.vcomp (T.1.W.inclusionOver Y').left)
          ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA)))
    (hrTgen : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology T.1.W.toStack)
          (dmFiniteTypeProperStacks.pointOfScheme T.1.W.toStack
            (Spec (CommRingCat.of (A.residueField a))) rT (IsLocalRing.closedPoint _))
          Set.univ)
    (qT : StackOver.Hom (Z.1.W.toStackOver (StackOver.twoFibreProduct p g))
        (T.1.W.toStackOver Y'))
    (hqTproper : IsProperMorphismDMStacks
        (closedSubstack_inherits_stack_properties (StackOver.twoFibreProduct p g) Z.1)
        (closedSubstack_inherits_stack_properties Y' T.1) qT)
    (hqTdense : @Dense (dmFiniteTypeProperStacks.points T.1.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology T.1.W.toStack)
        {y | ∃ a' : StackFieldPoint Z.1.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points T.1.W.toStack from
            Quot.mk _ ⟨a'.S, a'.isSpecOfField, (qT.left.app ⟨op a'.S⟩).toFunctor.obj a'.x⟩)})
    (hqTcomm : Nonempty (((show Z.1.W.toStack.toSchPseudofunctor ⟶
              T.1.W.toStack.toSchPseudofunctor from qT.left) ≫
            (show T.1.W.toStack.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor from
              (T.1.W.inclusionOver Y').left)) ≅
          ((show Z.1.W.toStack.toSchPseudofunctor ⟶
                (StackOver.twoFibreProduct p g).X.toSchPseudofunctor from
              (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left) ≫
            (show (StackOver.twoFibreProduct p g).X.toSchPseudofunctor ⟶
                Y'.X.toSchPseudofunctor from
              (StackOver.twoFibreProductSnd p g).left))))
    [Fintype (f.fiber a)] :
    ∃ (RZ : Scheme.{u}) (j : RZ ⟶ f.fiber a)
        (πZ : RZ ⟶ Spec (CommRingCat.of (A.residueField a))),
      AlgebraicGeometry.IsClosedImmersion j ∧ πZ = j ≫ (f.fiberToSpecResidueField a) ∧
      IsFinite πZ ∧
      (∀ y : RZ, branch (j.base y) = Z) ∧
      (∀ x : f.fiber a, branch x = Z → ∃ y : RZ, j.base y = x) ∧
      (∀ y : RZ, πZ.residueDegree y =
        (f.fiberToSpecResidueField a).residueDegree (j.base y)) ∧
      (∀ y : RZ, ((Module.length (RZ.presheaf.stalk y)
            (RZ.presheaf.stalk y)).toNat : ℚ) = 1) ∧
      finitePointFiberDegree qT.left rT =
        πZ.finrank (IsLocalRing.closedPoint _) ∧
      πZ.finrank (IsLocalRing.closedPoint _) ≠ 0 := by
  classical
  haveI : IsFinite f := hf
  haveI hfin : IsFinite (f.fiberToSpecResidueField a) :=
    Stacks.AlgebraicGeometry.isFinite_fiberToSpecResidueField f a
  haveI : DiscreteTopology (f.fiber a) :=
    Stacks.AlgebraicGeometry.discreteTopology_of_isFinite_over_field (A.residueField a)
      (f.fiberToSpecResidueField a)
  let S : TopologicalSpace.Closeds (f.fiber a) := ⟨{x | branch x = Z}, isClosed_discrete _⟩
  have hrange : Set.range (AlgebraicGeometry.reducedClosedSubschemeι S).base =
      {x | branch x = Z} := AlgebraicGeometry.range_reducedClosedSubschemeι S
  haveI hπfin : IsFinite (AlgebraicGeometry.reducedClosedSubschemeι S ≫
      (f.fiberToSpecResidueField a)) := by infer_instance
  have hpts : ∀ y : AlgebraicGeometry.reducedClosedSubscheme S,
      branch ((AlgebraicGeometry.reducedClosedSubschemeι S).base y) = Z := by
    intro y
    have hy : (AlgebraicGeometry.reducedClosedSubschemeι S).base y ∈
        {x | branch x = Z} := by
      rw [← hrange]; exact ⟨y, rfl⟩
    exact hy
  have hsurj : ∀ x : f.fiber a, branch x = Z →
      ∃ y : AlgebraicGeometry.reducedClosedSubscheme S,
        (AlgebraicGeometry.reducedClosedSubschemeι S).base y = x := by
    intro x hx
    have hxS : x ∈ Set.range (AlgebraicGeometry.reducedClosedSubschemeι S).base := by
      rw [hrange]; exact hx
    exact hxS
  have hresdeg : ∀ y : AlgebraicGeometry.reducedClosedSubscheme S,
      (AlgebraicGeometry.reducedClosedSubschemeι S ≫
          (f.fiberToSpecResidueField a)).residueDegree y =
        (f.fiberToSpecResidueField a).residueDegree
          ((AlgebraicGeometry.reducedClosedSubschemeι S).base y) := by
    intro y
    rw [Scheme.Hom.residueDegree_comp,
      Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks
        (AlgebraicGeometry.reducedClosedSubschemeι S) y, mul_one]
  have hlen1 : ∀ y : AlgebraicGeometry.reducedClosedSubscheme S,
      ((Module.length ((AlgebraicGeometry.reducedClosedSubscheme S).presheaf.stalk y)
          ((AlgebraicGeometry.reducedClosedSubscheme S).presheaf.stalk y)).toNat : ℚ) = 1 := by
    intro y
    have hy : branch ((AlgebraicGeometry.reducedClosedSubschemeι S).base y) = Z := hpts y
    have hstalk : Stacks.AlgebraicGeometry.IdealSheafData.stalk
        (AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal S)
        ((AlgebraicGeometry.reducedClosedSubschemeι S).base y) =
        IsLocalRing.maximalIdeal
          ((f.fiber a).presheaf.stalk
            ((AlgebraicGeometry.reducedClosedSubschemeι S).base y)) := by
      apply Stacks.ResolutionOfSurfaces.stalk_vanishingIdeal_of_inter_eq_singleton S hy
        ⟨{(AlgebraicGeometry.reducedClosedSubschemeι S).base y}, isOpen_discrete _⟩
        (by simp)
      ext z
      simp only [TopologicalSpace.Opens.coe_mk, Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · intro h; exact h.1
      · intro h; exact ⟨h, h ▸ hy⟩
    have hfield := Stacks.AlgebraicGeometry.Scheme.IdealSheafData.isField_stalk_subscheme_of_stalk_eq_maximalIdeal
      (AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal S) y hstalk
    letI : Field ((AlgebraicGeometry.reducedClosedSubscheme S).presheaf.stalk y) :=
      hfield.toField
    have hleny : Module.length ((AlgebraicGeometry.reducedClosedSubscheme S).presheaf.stalk y)
        ((AlgebraicGeometry.reducedClosedSubscheme S).presheaf.stalk y) = 1 :=
      Module.length_eq_one _ _
    exact_mod_cast congrArg ENat.toNat hleny
  have htransport : finitePointFiberDegree qT.left rT =
      finitePointFiberDegree
        ((Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left.vcomp
          (StackOver.twoFibreProductSnd p g).left)
        ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA) := by
    rw [finitePointFiberDegree_closedSubstack_inclusion T.1.W qT rT]
    have step1 := finitePointFiberDegree_isomorphic_map
      (F := A.residueField a) (r := rT.vcomp (T.1.W.inclusionOver Y').left)
      (p := qT.left.vcomp (T.1.W.inclusionOver Y').left)
      (p' := (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left.vcomp
        (StackOver.twoFibreProductSnd p g).left) hqTcomm
    exact step1.trans (finitePointFiberDegree_isomorphic_point _ hrTiso)
  obtain ⟨R, e, he⟩ := cartesianChartZPartClosedRepSpaceRep hX hY hY' p hp g hg g' hg'proj hg' hX' hp' k l
      W hV T hT A C a f hf hfl branch rA rC ha hbranch hcomm hcart mT hmT Z mZ hmZ hlenA
      hlenC hAdeg rT hrTiso hrTgen qT hqTproper hqTdense hqTcomm
    (AlgebraicGeometry.reducedClosedSubscheme S) (AlgebraicGeometry.reducedClosedSubschemeι S)
    (AlgebraicGeometry.reducedClosedSubschemeι S ≫ f.fiberToSpecResidueField a)
    inferInstance rfl hpts hsurj hlen1
  have hfinR : IsFinite (yoneda.preimage (e.hom ≫ R.toBase)) := he.symm ▸ hπfin
  have hdeg1 := finitePointFiberDegree_eq_of_finiteSpaceRep _ _ R _ e hfinR
  have hdegfin : finitePointFiberDegree qT.left rT =
      (AlgebraicGeometry.reducedClosedSubschemeι S ≫
        (f.fiberToSpecResidueField a)).finrank (IsLocalRing.closedPoint _) := by
    rw [htransport, hdeg1]
    exact congrArg (fun φ => φ.finrank (IsLocalRing.closedPoint _)) he
  obtain ⟨x0, hx0⟩ := cartesianChartZPartClosedRepNonemptyPoint hX hY hY' p hp g hg g' hg'proj hg' hX' hp' k l
      W hV T hT A C a f hf hfl branch rA rC ha hbranch hcomm hcart mT hmT Z mZ hmZ hlenA
      hlenC hAdeg rT hrTiso hrTgen qT hqTproper hqTdense hqTcomm
  obtain ⟨y0, _hy0⟩ := hsurj x0 hx0
  refine ⟨AlgebraicGeometry.reducedClosedSubscheme S,
    AlgebraicGeometry.reducedClosedSubschemeι S,
    AlgebraicGeometry.reducedClosedSubschemeι S ≫ (f.fiberToSpecResidueField a),
    inferInstance, rfl, hπfin, hpts, hsurj, hresdeg, hlen1, hdegfin, ?_⟩
  haveI : Fintype (AlgebraicGeometry.reducedClosedSubscheme S) :=
    Fintype.ofInjective (AlgebraicGeometry.reducedClosedSubschemeι S).base
      (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding
        (AlgebraicGeometry.reducedClosedSubschemeι S)).injective
  have hfinrank_eq := @Scheme.Hom.finrank_eq_finsum_residueDegree_mul_length _ _ _
    (AlgebraicGeometry.reducedClosedSubschemeι S ≫ (f.fiberToSpecResidueField a)) hπfin
    (IsLocalRing.closedPoint _)
  rw [finsum_eq_sum_of_fintype] at hfinrank_eq
  haveI : DiscreteTopology (AlgebraicGeometry.reducedClosedSubscheme S) :=
    Stacks.AlgebraicGeometry.discreteTopology_of_isFinite_over_field (A.residueField a)
      (AlgebraicGeometry.reducedClosedSubschemeι S ≫ (f.fiberToSpecResidueField a))
  have hpos : 0 < ∑ y : AlgebraicGeometry.reducedClosedSubscheme S,
      (AlgebraicGeometry.reducedClosedSubschemeι S ≫
          (f.fiberToSpecResidueField a)).residueDegree y *
        (Module.length ((AlgebraicGeometry.reducedClosedSubscheme S).presheaf.stalk y)
          ((AlgebraicGeometry.reducedClosedSubscheme S).presheaf.stalk y)).toNat := by
    apply Finset.sum_pos
    · intro i _
      have hleni : (Module.length
          ((AlgebraicGeometry.reducedClosedSubscheme S).presheaf.stalk i)
          ((AlgebraicGeometry.reducedClosedSubscheme S).presheaf.stalk i)).toNat = 1 := by
        exact_mod_cast hlen1 i
      have hloc : LocallyOfFiniteType (AlgebraicGeometry.reducedClosedSubschemeι S ≫
          (f.fiberToSpecResidueField a)) :=
        ((AlgebraicGeometry.IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mp
          hπfin).2
      rw [hleni, mul_one, Scheme.Hom.residueDegree]
      letI : Algebra ((Spec (CommRingCat.of (A.residueField a))).residueField
          ((AlgebraicGeometry.reducedClosedSubschemeι S ≫
            (f.fiberToSpecResidueField a)) i))
          ((AlgebraicGeometry.reducedClosedSubscheme S).residueField i) :=
        ((AlgebraicGeometry.reducedClosedSubschemeι S ≫
          (f.fiberToSpecResidueField a)).residueFieldMap i).hom.toAlgebra
      exact Module.finrank_pos
    · exact ⟨y0, Finset.mem_univ y0⟩
  exact ne_of_gt (hfinrank_eq.symm ▸ hpos)

end HodgeAtoms.Stack
