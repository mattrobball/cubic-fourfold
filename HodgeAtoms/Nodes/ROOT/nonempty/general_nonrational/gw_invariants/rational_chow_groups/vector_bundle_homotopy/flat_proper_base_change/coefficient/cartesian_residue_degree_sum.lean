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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.cartesian_e_eq_stabilizer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_fiber_degree_stabilizer_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_push_coefficient_eq_coarse_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.cartesian_chart_fibre_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.has_flat_pullback_length_ne_zero
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.generic_stabilizer_order_pos

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- The residue-degree sum over the fibre points assigned to one inverse-image
component, for a chart whose square over the target is 2-Cartesian and which
itself realises the generic flat-pullback lengths `mT` along the target
component and `mZ` along the component (the local lengths at `a` and at the
chart points over the component): the finite point fibre degree of the chart
map to the fibre product at each fibre point is the common positive integer
`e`, and the finite point fibre degree of the chart map from the base scheme
is the generic stabilizer order of the target component. Every fibre point
maps to the generic point of its assigned component (`hbranch`), and every
inverse-image component whose reduced image is the target component is
assigned to at least one fibre point (`hcover`), as in the parent node
`stack_flat_proper_generic_chart_degree_identities_cartesian`. The degree
`e` is along the chart to the ambient fibre product, whereas the chart
pushforward coefficient is the degree over the reduced component; the two
are related by the weighted length identity, in which the generic lengths
cancel. The unweighted residue sum is `e` times the chart pushforward
coefficient divided by that stabilizer order. The former factor `mT / mZ`
was false under inseparable base change (residue sum `1` against `1 / p`),
because the coefficient is already the reduced-component degree. The
nonreduced example `Spec K[t]/(t²)` (ambient local length `2` against
generic length `1` along the reduced component) is excluded by `hlenC`:
the chart must itself realise the generic length along `Z`. This is
Vistoli's degree computation (Definition 1.15, Lemmas 1.16 and 2.4)
transported through the 2-Cartesian chart square. -/
@[blueprint "stack_flat_proper_cartesian_residue_degree_sum"]
theorem cartesianResidueDegreeSum {K : Type u} [Field K]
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
    (e : ℕ) (branch : f.fiber a →
      {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
        IsInverseImageComponent g' W.1 Z})
    (hF : Finite (f.fiber a))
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
    (hdegree : ∀ x : f.fiber a,
      finitePointFiberDegree rC
        ((HodgeAtoms.schemeStackMap (C.fromSpecResidueField (f.fiberι a x))).vcomp rC) = e)
    (hAdeg : finitePointFiberDegree rA
      ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA) =
        genericStabilizerOrder Y' T.1)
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
    (hcover : ∀ Zc : {Zc : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
        IsInverseImageComponent g' W.1 Zc},
      Classical.choose (reducedImageFactorization hX' hY'
        (StackOver.twoFibreProductSnd p g) hp' Zc.1) = T.1 → ∃ x, branch x = Zc)
    [Fintype (f.fiber a)] :
    (∑ x : f.fiber a, if branch x = Z then
      ((f.fiberToSpecResidueField a).residueDegree x : ℚ) else 0) =
      (e : ℚ) * chartPushCoefficient hX' hY' (StackOver.twoFibreProductSnd p g) hp' l
        Z.1 T.1 / (genericStabilizerOrder Y' T.1 : ℚ) := by
  classical
  have hstabT : (genericStabilizerOrder Y' T.1 : ℚ) ≠ 0 := by
    exact_mod_cast (genericStabilizerOrder_pos Y' T.1).ne'
  have hstabZ : (genericStabilizerOrder (StackOver.twoFibreProduct p g) Z.1 : ℚ) ≠ 0 := by
    exact_mod_cast (genericStabilizerOrder_pos (StackOver.twoFibreProduct p g) Z.1).ne'
  have hmZ0 : mZ ≠ 0 := hasFlatPullbackLength_ne_zero g' W.1 Z.1 hmZ
  obtain ⟨d, _hcoarseZ, hgood, hbad⟩ :=
    chartPushCoefficient_eq_coarseDegree hX' hY' (StackOver.twoFibreProductSnd p g) hp' l Z.1 T
  obtain ⟨h4img, h4len, h4rep⟩ := cartesianChartFibre_generic hX hY hY' p hp g hg g' hg'proj hg'
    hX' hp' k l W hV T hT A C a f hf hfl branch rA rC ha hbranch hcomm hcart mT hmT Z mZ hmZ
    hlenA hlenC hAdeg
  by_cases hcond : Classical.choose (reducedImageFactorization hX' hY'
        (StackOver.twoFibreProductSnd p g) hp' Z.1) = T.1 ∧
      Z.1.dimension = WithBot.some (Int.toNat l : ℕ∞) ∧ 0 ≤ l
  · obtain ⟨qT, hcoarseT, hproperT, hdenseT, hcommT, hcoeff⟩ := hgood hcond
    obtain ⟨rT, _hrTcomm, hrTgen, hweighted, hdegne, _hrep, _hFZ⟩ :=
      h4rep qT hproperT hdenseT hcommT
    have hdim : Z.1.dimension = T.1.dimension := by rw [hcond.2.1, T.2.1]
    have hformula := genericFiberDegree_mul_stabilizer_at_genericPoint Z.1 T.1 qT hproperT
      hdenseT hdim d hcoarseT (↥(A.residueField a)) rT hrTgen hdegne
    have hdegQ : (finitePointFiberDegree qT.left rT : ℚ) *
        (genericStabilizerOrder (StackOver.twoFibreProduct p g) Z.1 : ℚ) =
        (d : ℚ) * (genericStabilizerOrder Y' T.1 : ℚ) := by exact_mod_cast hformula
    have hex : ∃ x, branch x = Z := hcover Z hcond.1
    obtain ⟨x0, _hx0⟩ := hex
    have he : e = genericStabilizerOrder Y' T.1 :=
      cartesianChart_e_eq_stabilizer p g T.1 A C a f e x0 rA rC hcart (hdegree x0) hAdeg
    have hsum_mZ : (∑ x : f.fiber a, if branch x = Z then
          ((f.fiberToSpecResidueField a).residueDegree x : ℚ) else 0) * mZ =
        (finitePointFiberDegree qT.left rT : ℚ) * mZ := by
      rw [← hweighted, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : branch x = Z
      · rw [if_pos hx, if_pos hx, ← h4len x hx]; ring
      · rw [if_neg hx, if_neg hx]; simp
    have hsum_eq : (∑ x : f.fiber a, if branch x = Z then
          ((f.fiberToSpecResidueField a).residueDegree x : ℚ) else 0) =
        (finitePointFiberDegree qT.left rT : ℚ) :=
      mul_right_cancel₀ hmZ0 hsum_mZ
    have hdeg_eq : (finitePointFiberDegree qT.left rT : ℚ) =
        (d : ℚ) * (genericStabilizerOrder Y' T.1 : ℚ) /
          (genericStabilizerOrder (StackOver.twoFibreProduct p g) Z.1 : ℚ) := by
      rw [eq_div_iff hstabZ]; exact hdegQ
    rw [hsum_eq, hdeg_eq, hcoeff, he]
    field_simp [hstabT, hstabZ, hmZ0]
  · rw [hbad hcond]
    simp only [mul_zero, zero_mul, zero_div]
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg (fun hx => hcond ⟨(h4img x hx).1, (h4img x hx).2, T.2.2⟩)]

end HodgeAtoms.Stack

