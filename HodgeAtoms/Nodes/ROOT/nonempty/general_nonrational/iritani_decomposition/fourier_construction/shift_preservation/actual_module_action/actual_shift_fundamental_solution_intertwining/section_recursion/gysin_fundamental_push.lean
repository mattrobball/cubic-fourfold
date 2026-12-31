module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.virtual_nodal_grr.section_gysin_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.gysin_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.Concepts.stack_flat_pullback_fundamental_class_from_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.refinement_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Along an equivalence of stacks the fundamental class is sent to the fundamental class. -/
theorem chowProperPushforward_fundamental_of_equiv {X Y : StackOver (Spec (CommRingCat.of ℂ))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y) (e : StackOver.Hom X Y)
    (he : e.left.IsFiberwiseEquiv) (hp : IsProperMorphismDMStacks hX hY e) (k : ℤ) :
    chowProperPushforward ℂ k hX hY e hp
        (closedSubstackFundamentalChowClass X hX (ClosedSubstack.top _) k) =
      closedSubstackFundamentalChowClass Y hY (ClosedSubstack.top _) k := by
  obtain ⟨-, hf, hd⟩ := equiv_isProper_flat_pureDimensionZero hX hY e he
  have h1 := chowProperPushforward_flatPullback_of_equiv hX hY e he hp hf hd k
    (closedSubstackFundamentalChowClass Y hY (ClosedSubstack.top _) k)
  have h2 := (rationalChowFlatPullback_closedSubstackFundamentalChowClass (d := k) hX hY e hf hd
    (ClosedSubstack.top _)).trans (congrArg
      (fun V => closedSubstackFundamentalChowClass X hX V (k + ((0 : ℕ) : ℤ)))
      (closedSubstack_top_inverseImage_eq e.left))
  have h3 := closedSubstackFundamentalChowClass_reindex hX (ClosedSubstack.top X.X)
    (Int.add_zero k)
  exact (congrArg (chowProperPushforward ℂ k hX hY e hp)
    ((congrArg (rationalChowReindex (Int.add_zero k)) h2).trans h3)).symm.trans h1

/-- Let `j : S ⟶ Q` be a regular closed immersion of codimension `c` into a stack of pure dimension `n`. The image
in `Q` of the refined intersection of the fundamental class of `Q` with `j` is the image of the fundamental class
of `S`. -/
theorem push_refinedGysin_id_fundamental {S Q : StackOver (Spec (CommRingCat.of ℂ))}
    (hS : IsSeparatedDMFiniteType S) (hQ : IsSeparatedDMFiniteType Q) (j : StackOver.Hom S Q) (c : ℕ)
    (hj : IsStackRegularClosedImmersionOfCodimension c j.left)
    (n : ℤ) (hn : 0 ≤ n) (hdim : ∀ x : GeometricPoint Q.X, HasDimensionAt Q x n)
    (hp : IsProperMorphismDMStacks hS hQ j)
    (hq : IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType hS hQ hQ j (𝟙 Q.toOver)) hQ
      (StackOver.twoFibreProductFst (𝟙 Q.toOver) j)) :
    chowProperPushforward ℂ (n - (c : ℤ)) (twoFibreProduct_dmFiniteType hS hQ hQ j (𝟙 Q.toOver)) hQ
        (StackOver.twoFibreProductFst (𝟙 Q.toOver) j) hq
        (refinedGysin hS hQ hQ j (𝟙 Q.toOver) c hj n
          (closedSubstackFundamentalChowClass Q hQ (ClosedSubstack.top _) n)) =
      chowProperPushforward ℂ (n - (c : ℤ)) hS hQ j hp
        (closedSubstackFundamentalChowClass S hS (ClosedSubstack.top _) (n - (c : ℤ))) := by
  have hW := twoFibreProduct_dmFiniteType hS hQ hQ j (𝟙 Q.toOver)
  have hc := twoFibreProduct_cartesian (𝟙 Q.toOver) j
  have he : (StackOver.twoFibreProductSnd (𝟙 Q.toOver) j).left.IsFiberwiseEquiv :=
    isFiberwiseEquiv_top_of_isTwoCartesian_of_bottom (isTwoCartesian_swap hc)
      (StackInGroupoids.Hom.isFiberwiseEquiv_id _)
  obtain ⟨hs, -, -⟩ := equiv_isProper_flat_pureDimensionZero hW hS _ he
  obtain ⟨cell⟩ := nonempty_iso_of_isTwoCartesian hc
  have hcomp := chowProperPushforward_comp_eq_of_iso hW hS hQ
    (StackOver.twoFibreProductSnd (𝟙 Q.toOver) j) j (StackOver.twoFibreProductFst (𝟙 Q.toOver) j)
    hs hp hq ⟨cell.symm.trans (Bicategory.rightUnitor
      (show (StackOver.twoFibreProduct (𝟙 Q.toOver) j).X.toSchPseudofunctor ⟶
          Q.X.toSchPseudofunctor from
        (StackOver.twoFibreProductFst (𝟙 Q.toOver) j).left))⟩ (n - (c : ℤ))
  refine (congrArg _ (refinedGysin_id_fundamentalClass hS hQ j c hj n hn hdim)).trans ?_
  exact (LinearMap.congr_fun hcomp _).trans
    ((LinearMap.comp_apply _ _ _).trans (congrArg (chowProperPushforward ℂ (n - (c : ℤ)) hS hQ j hp)
      (chowProperPushforward_fundamental_of_equiv hW hS _ he hs (n - (c : ℤ)))))

end HodgeAtoms.Stack
