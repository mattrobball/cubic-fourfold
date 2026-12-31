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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_branch_reduced_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_fibre_length_ratio
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_weighted_generic_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_fibre_degree_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_zpart_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree.api.finitePointFiberDegree_eq_choice

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- The chart square is the one formed by `rC` (top, `C ⟶ X'`), the
scheme-stack map of `f` (left, `C ⟶ A`), the second projection
`StackOver.twoFibreProductSnd p g` (right, `X' ⟶ Y'`) and `rA` (bottom,
`A ⟶ Y'`): `hcomm` is the 2-isomorphism `rC` followed by the second
projection isomorphic to `f` followed by `rA`, and `hcart` is
`IsTwoCartesian rC (schemeStackMap f) snd rA` with exactly these four
arrows. Since `A` and `C` are schemes, the base change of the second
projection along `rA` is represented by `C` over `A`; this is what excludes
a non-scheme apex such as `B G -> Spec k` (with `A = Spec k` there is no
scheme `C` making the square Cartesian), so representability below is
obtained through the chart, not assumed for an arbitrary `qT`.
Here `l` is introduced by `T`: `T` has dimension `l` with `0 <= l`
(`hV` likewise for `k` and `W`). The assignment `branch` is exactly the
one induced by the generic images of chart points: `hbranch` says that
for every fibre point `x`, the image in `X'` of the corresponding point
of `C` under `rC` is a scheme-witnessed generic point of `branch x`.

For a point `x` of the scheme fibre assigned to `Z`, the reduced image
of `Z` under the second projection is `T` and `Z` has dimension `l`
(`cartesianChartBranch_reducedImage`). Provided the chart itself realises
the generic flat-pullback lengths — the local length at `a` is `mT` and the
local length at the chart point over `Z` is `mZ` — the local length of the
scheme fibre at `x` times `mT` equals `mZ` (`cartesianChartFibre_length_ratio`,
the flat length formula for `f`), and for every compatible proper
dense-image factorisation `qT : Z ⟶ T` and the generic residue-field lift
`rT` of `a` to `T`, the weighted residue sum over the fibre points assigned
to `Z`, times `mT`, equals the finite point fibre degree of `qT` at `rT`,
times `mZ`, and that degree is nonzero
(`cartesianChartFibre_degree_eq`); moreover the fibre of `qT` at `rT` is
represented by a scheme finite over `kappa(a)` (the `SpaceRep`
existential in the conclusion, which follows since the degree is nonzero
and is zero when no finite scheme representation exists), and the `Z`-part
`FZ` of the chart fibre is an open finite flat part over `Spec kappa(a)`
whose points are exactly the fibre points assigned to `Z`, with the same
local lengths and residue degrees, and whose finrank times `mT` equals
that degree times `mZ` (`cartesianChartZPartRep`). This finrank identity
is the identification between the reduced-component fibre (represented
scheme, degree of `qT`) and the chart fibre: they differ exactly by the
factor `mZ / mT`. The factor `mZ / mT` is retained: the
chart fibre is the scheme fibre of the ambient fibre product, which need
not be reduced along `Z`, whereas `qT` is a factorisation of the reduced
component `Z`. The realisation hypotheses are essential in characteristic
`p`: with `t = x^p`, `g` given by `t = s^p` and identity charts, the chart
fibre has length `p` over the generic point while `qT` is the identity of
the reduced component, of degree `1`, with `mT = 1` and `mZ = p`; and with
`g = id` and the chart `A^1_s → Y` given by `t = s^p`, the chart fibre has
local length `p` while `mT = mZ = 1`, because inseparable chart base change
creates local length present in neither generic length. Both examples are
excluded here: the first by the retained factor `mZ / mT` in the weighted
identity, the second by the realisation hypotheses `hlenA` and `hlenC`.
The individual identifications `len(O_A, a) = mT` and `len(O_C, c) = mZ`
are therefore assumed, not deduced: they fail for the thickened chart
`Y' = B mu_2`, `T = Z = Y'`, `p = g = id`, `A = C = Spec k[eps]/(eps^2)`
through `Spec k`, where both lengths are `2` but `mT = mZ = 1`. -/
@[blueprint "cartesian_chart_fibre_generic"]
theorem cartesianChartFibre_generic {K : Type u} [Field K]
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
    [Fintype (f.fiber a)] :
    (∀ x : f.fiber a, branch x = Z →
      Classical.choose (reducedImageFactorization hX' hY'
          (StackOver.twoFibreProductSnd p g) hp' Z.1) = T.1 ∧
        Z.1.dimension = WithBot.some (Int.toNat l : ℕ∞)) ∧
    (∀ x : f.fiber a, branch x = Z →
      ((Module.length ((f.fiber a).presheaf.stalk x)
        ((f.fiber a).presheaf.stalk x)).toNat : ℚ) * mT = mZ) ∧
    (∀ (qT : StackOver.Hom (Z.1.W.toStackOver (StackOver.twoFibreProduct p g))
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
      ,
      ∃ rT : StackInGroupoids.Hom
          (schemeStack (Spec (CommRingCat.of (A.residueField a)))) T.1.W.toStack,
        Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack (Spec (CommRingCat.of (A.residueField a)))).toSchPseudofunctor)
          (G := Y'.X.toSchPseudofunctor))
          (rT.vcomp (T.1.W.inclusionOver Y').left)
          ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA)) ∧
        @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology T.1.W.toStack)
          (dmFiniteTypeProperStacks.pointOfScheme T.1.W.toStack
            (Spec (CommRingCat.of (A.residueField a))) rT (IsLocalRing.closedPoint _))
          Set.univ ∧
        ((∑ x : f.fiber a, if branch x = Z then
            ((Module.length ((f.fiber a).presheaf.stalk x)
              ((f.fiber a).presheaf.stalk x)).toNat : ℚ) *
            ((f.fiberToSpecResidueField a).residueDegree x : ℚ) else 0) * mT =
          (finitePointFiberDegree qT.left rT : ℚ) * mZ) ∧
        finitePointFiberDegree qT.left rT ≠ 0 ∧
        (∃ (R : SpaceRep qT.left rT) (S : Scheme.{u})
            (e : yoneda.obj S ≅ R.space),
          IsFinite (yoneda.preimage (e.hom ≫ R.toBase))) ∧
        ∃ (FZ : Scheme.{u}) (ι : FZ ⟶ f.fiber a)
            (π : FZ ⟶ Spec (CommRingCat.of (A.residueField a))),
          IsOpenImmersion ι ∧ π = ι ≫ (f.fiberToSpecResidueField a) ∧
          IsFinite π ∧ Flat π ∧ Function.Injective ι.base ∧
          (∀ y : FZ, branch (ι.base y) = Z) ∧
          (∀ x : f.fiber a, branch x = Z → ∃ y : FZ, ι.base y = x) ∧
          (∀ y : FZ, ((Module.length (FZ.presheaf.stalk y)
                (FZ.presheaf.stalk y)).toNat : ℚ) =
              ((Module.length ((f.fiber a).presheaf.stalk (ι.base y))
                ((f.fiber a).presheaf.stalk (ι.base y))).toNat : ℚ)) ∧
          (∀ y : FZ, π.residueDegree y =
            (f.fiberToSpecResidueField a).residueDegree (ι.base y)) ∧
          (π.finrank (IsLocalRing.closedPoint _) : ℚ) * mT =
            (finitePointFiberDegree qT.left rT : ℚ) * mZ ∧
          finitePointFiberDegree qT.left rT ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · exact cartesianChartBranch_reducedImage hX hY hY' p hp g hg g' hg'proj hg' hX' hp'
      k l W hV T hT A C a f hf hfl branch rA rC ha hbranch hcomm hcart mT hmT Z mZ hmZ
  · exact cartesianChartFibre_length_ratio hX hY hY' p hp g hg g' hg'proj hg' hX' hp'
      k l W hV T hT A C a f hf hfl branch rA rC ha hbranch hcomm hcart mT hmT Z mZ hmZ
      hlenA hlenC hAdeg
  · intro qT hqTproper hqTdense hqTcomm
    obtain ⟨rT, hrTiso, hrTgen⟩ := atlasWeightedGenericLift T.1 A a rA ha
    obtain ⟨hweighted, hdegne⟩ := cartesianChartFibre_degree_eq hX hY hY' p hp g hg g' hg'proj
      hg' hX' hp' k l W hV T hT A C a f hf hfl branch rA rC ha hbranch hcomm hcart mT hmT Z mZ
      hmZ hlenA hlenC hAdeg rT hrTiso hrTgen qT hqTproper hqTdense hqTcomm
    have hrep : ∃ (R : SpaceRep qT.left rT) (S : Scheme.{u})
        (e : yoneda.obj S ≅ R.space),
        IsFinite (yoneda.preimage (e.hom ≫ R.toBase)) := by
      by_contra hnot
      have hdeg0 : finitePointFiberDegree qT.left rT = 0 :=
        (finitePointFiberDegree_eq_choice qT.left rT).trans (dite_eq_right hnot)
      exact hdegne hdeg0
    refine ⟨rT, hrTiso, hrTgen, hweighted, hdegne, hrep, ?_⟩
    exact cartesianChartZPartRep hX hY hY' p hp g hg g' hg'proj hg' hX' hp'
      k l W hV T hT A C a f hf hfl branch rA rC ha hbranch hcomm hcart mT hmT Z mZ hmZ
      hlenA hlenC hAdeg rT hrTiso hrTgen qT hqTproper hqTdense hqTcomm

end HodgeAtoms.Stack
