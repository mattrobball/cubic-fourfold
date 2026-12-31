module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.compatible_theory_termwise
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.fibre_product_lift_etale
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.matching_witnesses

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Over a representable flat 2-Cartesian base change, an obstruction theory `E` with constant
ranks has a marked cone witness and a compatible theory `F` on the pulled-back morphism, with a
marked cone witness of the same ranks, such that the presenting bundle of the second is the
2-Cartesian pullback of the presenting bundle of the first and its marked cone is the inverse
image of the first marked cone. -/
@[blueprint "bf_cone_flat_base_change_witness"]
theorem bfConeFlatBaseChangeWitness
    {K : Type} [Field K]
    {X X' B B' : StackOver (Spec (CommRingCat.of K))} {b b' : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hX' : IsSeparatedDMFiniteType X')
    (hB : SmoothAlgebraicStackOfDimension B b) (hB' : SmoothAlgebraicStackOfDimension B' b')
    (p : StackOver.Hom X B) (p' : StackOver.Hom X' B')
    (g : StackOver.Hom X' X) (i : StackOver.Hom B' B)
    (e : (g.left ≫ p.left : X'.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ p'.left ≫ i.left)
    (square : TwoCartesianSquare p.left i.left)
    (apex : square.apex = X'.X.toSchPseudofunctor)
    (first : HEq square.fst g.left) (second : HEq square.snd p'.left)
    (comm : HEq square.comm e)
    (baseFlat : IsRepresentableWith (HoldsViaSome @Flat) i.left)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (geometry : E.ConeHypotheses hX hB p r₁ r₀)
    (A' : RelativeDmCotangentPresentation p'.left) :
    ∃ (hE : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀)
      (F : RelativePerfectObstructionTheory p'.left hX'.1 hB'.1)
      (hF : BehrendFantechiConeWitness (E := F) hX' hB' p' r₁ r₀)
      (k : StackOver.Hom hF.presentation.bundle hE.presentation.bundle),
      F.presentation = A' ∧
      E.IsBaseChangeCompatible F g.left i.left e ∧
      IsTwoCartesian k.left hF.presentation.projection.left hE.presentation.projection.left
        g.left ∧
      hF.presentation.cone.subcone.inverseImage hF.presentation.quotient.left =
        (hE.presentation.cone.subcone.inverseImage
          hE.presentation.quotient.left).inverseImage k.left := by
  obtain ⟨F, hFA, compatible, hranks, termwise⟩ :=
    RelativePerfectObstructionTheory.exists_compatibleBaseChange_termwise (hX' := hX'.1)
      (hB' := hB'.1) E g.left i.left e square apex first second comm A'
  obtain ⟨hE, hF, k, hcart, hcone⟩ := bfConeWitnesses_matching hX hX' hB hB' p p' g i e
    (isRepresentableEtale_lift_of_square p.left i.left g.left p'.left e square apex first second
      comm) baseFlat E geometry F compatible (hranks r₁ r₀ geometry.ranks) termwise
  exact ⟨hE, F, hF, k, hFA, compatible, hcart, hcone⟩

end HodgeAtoms.Stack
