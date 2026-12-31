module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_hypotheses_of_ranks
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.fibre_product_lift_etale
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.relativeBehrendFantechiConePresentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.etale_base_change
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- A cell whose comparison with the fibre product is an equivalence on every scheme is the cell of a
2-cartesian square. -/
theorem exists_square_of_lift_isEquivalence {A B C D : StackInGroupoids.{0}}
    (top : StackInGroupoids.Hom A B) (left : StackInGroupoids.Hom A C)
    (right : StackInGroupoids.Hom B D) (bottom : StackInGroupoids.Hom C D)
    (cell : Cell(A, D; top.vcomp right, left.vcomp bottom))
    (h : ∀ b : Scheme.{0}ᵒᵖ, ((TauCeti.Stack.twoFiberProduct.lift.{1, 0}
      right bottom top left cell).app ⟨b⟩).toFunctor.IsEquivalence) :
    ∃ sq : TwoCartesianSquare right bottom, sq.apex = A.toSchPseudofunctor ∧ HEq sq.fst top ∧
      HEq sq.snd left ∧ HEq sq.comm cell := by
  refine ⟨{ isGroupoidValued_source := B.isGroupoid
            isGroupoidValued_target := D.isGroupoid
            isGroupoidValued_base := C.isGroupoid
            apex := A.toSchPseudofunctor
            fst := top
            snd := left
            comm := cell
            isEquivalence := fun b => ?_ }, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  have hi : Pseudofunctor.StrongTrans.isoApp cell ⟨b⟩ =
      Iso.mk (cell.hom.as.app ⟨b⟩) (cell.inv.as.app ⟨b⟩)
        (congrArg (fun m => m.as.app ⟨b⟩) cell.hom_inv_id)
        (congrArg (fun m => m.as.app ⟨b⟩) cell.inv_hom_id) := by
    apply Iso.ext
    exact Pseudofunctor.StrongTrans.isoApp_hom _ _
  rw [hi]
  exact h b

/-- **The virtual class of a flat base change.** Let `p' : X' ⟶ B'` be the base change of `p : X ⟶ B` along a
representable flat map of smooth stacks. An obstruction theory on `p` pulls back to one on `p'`, and the
virtual class of `X'` is the flat pullback of the virtual class of `X`. -/
theorem exists_flatBaseChange_class {K : Type} [Field K]
    {X X' B B' : StackOver (Spec (CommRingCat.of K))} {b b' : ℤ} {r₁ r₀ s : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hX' : IsSeparatedDMFiniteType X')
    (hB : SmoothAlgebraicStackOfDimension B b) (hB' : SmoothAlgebraicStackOfDimension B' b')
    (p : StackOver.Hom X B) (p' : StackOver.Hom X' B') (g : StackOver.Hom X' X) (i : StackOver.Hom B' B)
    (cart : IsTwoCartesian g.left p'.left p.left i.left) (hi : IsRepresentableWith (HoldsViaSome @Flat) i.left)
    (flat : IsFlatMorphismDMStacks g.left) (pure : IsPureRelativeDimensionDMStacks g.left s) (hb : b + s = b')
    (E : RelativePerfectObstructionTheory (X := X.X) (Y := B.X) p.left hX.1 hB.1)
    (hE : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀) :
    ∃ (e : Cell(X'.X, B.X; g.left.vcomp p.left, p'.left.vcomp i.left))
      (E' : RelativePerfectObstructionTheory (X := X'.X) (Y := B'.X) p'.left hX'.1 hB'.1)
      (_ : E.IsBaseChangeCompatible E' g.left i.left e)
      (hE' : BehrendFantechiConeWitness (E := E') hX' hB' p' r₁ r₀)
      (hd : b + (r₀ : ℤ) - r₁ + (s : ℤ) = b' + (r₀ : ℤ) - r₁),
      rationalChowReindex hd (rationalChowFlatPullback hX' hX g flat s pure _
        (behrendFantechiVirtualClass hX hB p E hE)) = behrendFantechiVirtualClass hX' hB' p' E' hE' := by
  obtain ⟨e, he⟩ := cart.exists_lift_isEquivalence
  have het : IsRepresentableWith (HoldsViaSome @Etale)
      (show X'.X.toSchPseudofunctor ⟶ (twoFibreProductStack p.left i.left).toSchPseudofunctor from
        twoFibreProductLift.{0, 1} p.left i.left g.left p'.left e) :=
    isRepresentableEtale_of_isFiberwiseEquiv (X := X'.X) (Y := twoFibreProductStack p.left i.left) _
      ((StackInGroupoids.Hom.isFiberwiseEquiv_iff _).2 fun T => he (Opposite.op T))
  obtain ⟨at₀⟩ : Nonempty (SmoothAtlas B'.X.toSchPseudofunctor) := hB'.1.2
  obtain ⟨E', -, compE, ranks⟩ := E.exists_etaleBaseChange hX'.1 hB'.1 g.left i.left e het
    (.ofSmoothAtlas hX'.1 hB'.1 at₀)
  obtain ⟨W'⟩ := relativeBehrendFantechiConePresentation hX' hB' p' E'
    (RelativePerfectObstructionTheory.coneHypotheses_of_hasRanks hX' hB' p' E'
      (ranks r₁ r₀ hE.geometry.ranks))
  obtain ⟨sq, ha, hf, hs, hc⟩ := exists_square_of_lift_isEquivalence g.left p'.left p.left i.left e he
  exact ⟨e, E', compE, W', by omega,
    behrendFantechiVirtualClass_flatBaseChange hX hX' hB hB' p p' g i e sq ha hf hs hc hi flat pure hb
      E E' compE hE W'⟩

end HodgeAtoms.Stack
