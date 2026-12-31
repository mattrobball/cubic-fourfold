module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_psi_power_total
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.degree_transport
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_psi_power_total.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_ofTrans.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.first_chern_chow_operation_iter_iso_congr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.chern_flat_pullback
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total_commute
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total.api
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_polynomial_operation.api
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.api
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_character_total_commute
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.twist_iter
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.chern_operations
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.rank_one
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.total_chow_group
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.isInvertible_rationalSectionPullbackTarget
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation_step
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)

local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
set_option quotPrecheck false in
local notation "pf(" j "," β ")" =>
  IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β

/-- For a module of rank one, the degree-one Chern character operation is the degree-one Chern
operation. -/
theorem dmStackChernCharacter_one_eq {Y : StackOver (Spec (CommRingCat.of ℂ))}
    (hY : IsSeparatedDMFiniteType Y) (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ x t, (F.pullback x).rank t = 1) (m : ℤ) (γ : rationalChowGroup Y.X m) :
    (dmStackChernCharacter Y hY).1 F 1 hF 1 m γ =
      chernOperationsDMStacks Y hY F 1 hF 1 m γ := by
  haveI : IsMulCommutative (Algebra.adjoin ℚ
      (Set.range fun i : Fin 1 => chernOperationTotal Y hY F 1 hF (i + 1))) := by
    apply Algebra.isMulCommutative_adjoin ℚ
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    exact (chernOperationTotal_commute Y hY F F 1 1 hF hF (a + 1) (b + 1)).eq
  rw [(dmStackChernCharacter_def Y hY).1 F 1 hF 1 m]
  rw [TauCeti.chernCharacterPolynomial_one_right]
  rw [chernPolynomialOperation_apply]
  simp only [MvPolynomial.aeval_X]
  change DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - ((1 : ℕ) : ℤ))
    (chernOperationTotal Y hY F 1 hF 1
      (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ)) =
    chernOperationsDMStacks Y hY F 1 hF 1 m γ
  rw [chernOperationTotal_lof, DirectSum.component.lof_self]

/-- Transport along an equality of degrees commutes with a degree-shifting family of linear
maps. -/
theorem cast_map_comm {A B : ℤ → Type*} [∀ k, AddCommGroup (A k)] [∀ k, AddCommGroup (B k)]
    [∀ k, Module ℚ (A k)] [∀ k, Module ℚ (B k)] {σ : ℤ → ℤ}
    (F : ∀ k, A k →ₗ[ℚ] B (σ k)) {a b : ℤ} (h : a = b) (y : A a) :
    F b (cast (congrArg A h) y) = cast (congrArg B (congrArg σ h)) (F a y) := by
  subst h
  rfl

/-- Transport along a composite equality of degrees is the composite of the transports. -/
theorem cast_congrArg_trans {A : ℤ → Type*} {a b c : ℤ} (h₁ : a = b) (h₂ : b = c)
    (x : A a) :
    cast (congrArg A h₂) (cast (congrArg A h₁) x) = cast (congrArg A (h₁.trans h₂)) x := by
  subst h₁
  subst h₂
  rfl

/-- Transport along an equality of a degree with itself is the identity. -/
theorem cast_congrArg_self {A : ℤ → Type*} {a : ℤ} (h : a = a) (x : A a) :
    cast (congrArg A h) x = x := by
  cases h
  rfl

/-- The Chern character operators at the node commute with the Chern character
operator of the pulled-back cotangent line. -/
theorem qrrFlowGRRNodeTerm_middle_commute {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over} {n : ℕ} {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n + 1} {I : Finset (Fin n)} {d₁ d₂ : H₂(A)} (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂) (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ) (hr : ∀ x t, (E.pullback x).rank t = r) (l a c : ℕ) (G : StackFiniteLocallyFreeModule (stableMapDMRealization F (n + 1) β).X) (hG : ∀ x t, (G.pullback x).rank t = 1)  : Commute
    (qrrFlowGRRCharacterTotal
        (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
          (stableMapDMRealization_dm F (n + 2) β) D.node D.post)
        (stackFiniteLocallyFree_pullback D.nodeValue E) r
        (stackFiniteLocallyFree_pullback_rank D.nodeValue E r hr) l *
      (qrrFlowGRRCharacterTotal
          (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
            (stableMapDMRealization_dm F (n + 2) β) D.node D.post)
          (stackFiniteLocallyFree_pullback
            ((StackOver.twoFibreProductSnd D.post D.node).left ≫ D.left.left) D.lineLeft)
          1 (stackFiniteLocallyFree_pullback_rank
            ((StackOver.twoFibreProductSnd D.post D.node).left ≫ D.left.left) D.lineLeft 1
            (QrrFlowGRRNodeDatum.isLineLeft_rank D)) 1 ^ a *
        qrrFlowGRRCharacterTotal
          (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
            (stableMapDMRealization_dm F (n + 2) β) D.node D.post)
          (stackFiniteLocallyFree_pullback
            ((StackOver.twoFibreProductSnd D.post D.node).left ≫ D.right.left) D.lineRight)
          1 (stackFiniteLocallyFree_pullback_rank
            ((StackOver.twoFibreProductSnd D.post D.node).left ≫ D.right.left) D.lineRight 1
            (QrrFlowGRRNodeDatum.isLineRight_rank D)) 1 ^ c))
    (qrrFlowGRRCharacterTotal
        (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
          (stableMapDMRealization_dm F (n + 2) β) D.node D.post)
        (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst D.post D.node).left
          (stackFiniteLocallyFree_pullback
            (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G))
        1 (stackFiniteLocallyFree_pullback_rank (StackOver.twoFibreProductFst D.post D.node).left
          (stackFiniteLocallyFree_pullback
            (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G) 1
          (stackFiniteLocallyFree_pullback_rank
            (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G 1 hG)) 1) := by
  apply Commute.mul_left
  · exact dmStackChernCharacter_total_commute (StackOver.twoFibreProduct D.post D.node)
      (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
        (stableMapDMRealization_dm F (n + 2) β) D.node D.post)
      (stackFiniteLocallyFree_pullback D.nodeValue E)
      (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst D.post D.node).left
        (stackFiniteLocallyFree_pullback
          (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G))
      r 1 (stackFiniteLocallyFree_pullback_rank D.nodeValue E r hr)
      (stackFiniteLocallyFree_pullback_rank (StackOver.twoFibreProductFst D.post D.node).left
        (stackFiniteLocallyFree_pullback
          (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G) 1
        (stackFiniteLocallyFree_pullback_rank
          (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G 1 hG))
      l 1 _ _
      (fun m γ => qrrFlowGRRCharacterTotal_lof
        (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
          (stableMapDMRealization_dm F (n + 2) β) D.node D.post)
        (stackFiniteLocallyFree_pullback D.nodeValue E) r
        (stackFiniteLocallyFree_pullback_rank D.nodeValue E r hr) l m γ)
      (fun m γ => qrrFlowGRRCharacterTotal_lof
        (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
          (stableMapDMRealization_dm F (n + 2) β) D.node D.post)
        (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst D.post D.node).left
          (stackFiniteLocallyFree_pullback
            (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G))
        1 (stackFiniteLocallyFree_pullback_rank (StackOver.twoFibreProductFst D.post D.node).left
          (stackFiniteLocallyFree_pullback
            (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G) 1
          (stackFiniteLocallyFree_pullback_rank
            (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G 1 hG)) 1 m γ)
  · apply Commute.mul_left
    · exact (dmStackChernCharacter_total_commute (StackOver.twoFibreProduct D.post D.node)
        (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
          (stableMapDMRealization_dm F (n + 2) β) D.node D.post)
        (stackFiniteLocallyFree_pullback
          ((StackOver.twoFibreProductSnd D.post D.node).left ≫ D.left.left) D.lineLeft)
        (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst D.post D.node).left
          (stackFiniteLocallyFree_pullback
            (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G))
        1 1 (stackFiniteLocallyFree_pullback_rank
          ((StackOver.twoFibreProductSnd D.post D.node).left ≫ D.left.left) D.lineLeft 1
          (QrrFlowGRRNodeDatum.isLineLeft_rank D))
        (stackFiniteLocallyFree_pullback_rank (StackOver.twoFibreProductFst D.post D.node).left
          (stackFiniteLocallyFree_pullback
            (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G) 1
          (stackFiniteLocallyFree_pullback_rank
            (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G 1 hG))
        1 1 _ _
        (fun m γ => qrrFlowGRRCharacterTotal_lof
          (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
            (stableMapDMRealization_dm F (n + 2) β) D.node D.post)
          (stackFiniteLocallyFree_pullback
            ((StackOver.twoFibreProductSnd D.post D.node).left ≫ D.left.left) D.lineLeft)
          1 (stackFiniteLocallyFree_pullback_rank
            ((StackOver.twoFibreProductSnd D.post D.node).left ≫ D.left.left) D.lineLeft 1
            (QrrFlowGRRNodeDatum.isLineLeft_rank D)) 1 m γ)
        (fun m γ => qrrFlowGRRCharacterTotal_lof
          (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
            (stableMapDMRealization_dm F (n + 2) β) D.node D.post)
          (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst D.post D.node).left
            (stackFiniteLocallyFree_pullback
              (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G))
          1 (stackFiniteLocallyFree_pullback_rank (StackOver.twoFibreProductFst D.post D.node).left
            (stackFiniteLocallyFree_pullback
              (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G) 1
            (stackFiniteLocallyFree_pullback_rank
              (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G 1 hG)) 1 m γ)).pow_left a
    · exact (dmStackChernCharacter_total_commute (StackOver.twoFibreProduct D.post D.node)
        (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
          (stableMapDMRealization_dm F (n + 2) β) D.node D.post)
        (stackFiniteLocallyFree_pullback
          ((StackOver.twoFibreProductSnd D.post D.node).left ≫ D.right.left) D.lineRight)
        (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst D.post D.node).left
          (stackFiniteLocallyFree_pullback
            (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G))
        1 1 (stackFiniteLocallyFree_pullback_rank
          ((StackOver.twoFibreProductSnd D.post D.node).left ≫ D.right.left) D.lineRight 1
          (QrrFlowGRRNodeDatum.isLineRight_rank D))
        (stackFiniteLocallyFree_pullback_rank (StackOver.twoFibreProductFst D.post D.node).left
          (stackFiniteLocallyFree_pullback
            (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G) 1
          (stackFiniteLocallyFree_pullback_rank
            (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G 1 hG))
        1 1 _ _
        (fun m γ => qrrFlowGRRCharacterTotal_lof
          (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
            (stableMapDMRealization_dm F (n + 2) β) D.node D.post)
          (stackFiniteLocallyFree_pullback
            ((StackOver.twoFibreProductSnd D.post D.node).left ≫ D.right.left) D.lineRight)
          1 (stackFiniteLocallyFree_pullback_rank
            ((StackOver.twoFibreProductSnd D.post D.node).left ≫ D.right.left) D.lineRight 1
            (QrrFlowGRRNodeDatum.isLineRight_rank D)) 1 m γ)
        (fun m γ => qrrFlowGRRCharacterTotal_lof
          (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
            (stableMapDMRealization_dm F (n + 2) β) D.node D.post)
          (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst D.post D.node).left
            (stackFiniteLocallyFree_pullback
              (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G))
          1 (stackFiniteLocallyFree_pullback_rank (StackOver.twoFibreProductFst D.post D.node).left
            (stackFiniteLocallyFree_pullback
              (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G) 1
            (stackFiniteLocallyFree_pullback_rank
              (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G 1 hG)) 1 m γ)).pow_left c

/-- Graded form of the Gysin commutation: the refined Gysin map after the flat pullback sends
the first Chern character operation of the cotangent line to the Chern operation of its pullback. -/
theorem qrrFlowGRRNodeTerm_gysin_graded {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over} {n : ℕ} {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n + 1} {I : Finset (Fin n)} {d₁ d₂ : H₂(A)} (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂) (flat : IsFlatMorphismDMStacks (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left) (pure : IsPureRelativeDimensionDMStacks (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left 1) (G : StackFiniteLocallyFreeModule (stableMapDMRealization F (n + 1) β).X) (hG : ∀ x t, (G.pullback x).rank t = 1) :
    ∀ (m : ℤ) (γ : rationalChowGroup (stableMapDMRealization F (n + 1) β).X m),
      refinedGysin D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂)) (stableMapDMRealization_dm F (n + 2) β) D.node D.post 2 D.regular ((m - ((1 : ℕ) : ℤ)) + ((1 : ℕ) : ℤ))
        (rationalChowFlatPullback (stableMapDMRealization_dm F (n + 2) β) (stableMapDMRealization_dm F (n + 1) β) (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1 flat 1 pure (m - ((1 : ℕ) : ℤ)) ((dmStackChernCharacter (stableMapDMRealization F (n + 1) β) (stableMapDMRealization_dm F (n + 1) β)).1 G 1 hG 1 m γ)) =
      cast (congrArg (rationalChowGroup (StackOver.twoFibreProduct D.post D.node).X)
        (show ((m + ((1 : ℕ) : ℤ)) - ((2 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) = ((m - ((1 : ℕ) : ℤ)) + ((1 : ℕ) : ℤ)) - ((2 : ℕ) : ℤ) by omega))
        (chernOperationsDMStacks (StackOver.twoFibreProduct D.post D.node) (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂)) (stableMapDMRealization_dm F (n + 2) β) D.node D.post) (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst D.post D.node).left (stackFiniteLocallyFree_pullback (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G)) 1 (stackFiniteLocallyFree_pullback_rank (StackOver.twoFibreProductFst D.post D.node).left (stackFiniteLocallyFree_pullback (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G) 1 (stackFiniteLocallyFree_pullback_rank (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G 1 hG)) 1 ((m + ((1 : ℕ) : ℤ)) - ((2 : ℕ) : ℤ))
          (refinedGysin D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂)) (stableMapDMRealization_dm F (n + 2) β) D.node D.post 2 D.regular (m + ((1 : ℕ) : ℤ)) (rationalChowFlatPullback (stableMapDMRealization_dm F (n + 2) β) (stableMapDMRealization_dm F (n + 1) β) (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1 flat 1 pure m γ))) := by
  intro m γ
  rw [dmStackChernCharacter_one_eq (stableMapDMRealization_dm F (n + 1) β) G hG]
  have h' : (m - ((1 : ℕ) : ℤ)) + ((1 : ℕ) : ℤ) =
      (m + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) := by omega
  have h₄ : (m + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) =
      (m - ((1 : ℕ) : ℤ)) + ((1 : ℕ) : ℤ) := by omega
  have eF : cast (congrArg (rationalChowGroup (stableMapDMRealization F (n + 2) β).X) h')
      (rationalChowFlatPullback (stableMapDMRealization_dm F (n + 2) β)
        (stableMapDMRealization_dm F (n + 1) β)
        (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1 flat 1 pure
        (m - ((1 : ℕ) : ℤ))
        (chernOperationsDMStacks (stableMapDMRealization F (n + 1) β)
          (stableMapDMRealization_dm F (n + 1) β) G 1 hG 1 m γ)) =
      chernOperationsDMStacks (stableMapDMRealization F (n + 2) β)
        (stableMapDMRealization_dm F (n + 2) β)
        (stackFiniteLocallyFree_pullback
          (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G)
        1 (stackFiniteLocallyFree_pullback_rank
          (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G 1 hG)
        1 (m + ((1 : ℕ) : ℤ))
        (rationalChowFlatPullback (stableMapDMRealization_dm F (n + 2) β)
          (stableMapDMRealization_dm F (n + 1) β)
          (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1 flat 1 pure m γ) :=
    chernOperationsDMStacks_flatPullback (stableMapDMRealization F (n + 1) β)
      (stableMapDMRealization F (n + 2) β) (stableMapDMRealization_dm F (n + 1) β)
      (stableMapDMRealization_dm F (n + 2) β)
      (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1 1 flat pure G 1 hG
      (stackFiniteLocallyFree_pullback_rank
        (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G 1 hG) m 1 γ
  have hflat : rationalChowFlatPullback (stableMapDMRealization_dm F (n + 2) β)
        (stableMapDMRealization_dm F (n + 1) β)
        (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1 flat 1 pure
        (m - ((1 : ℕ) : ℤ))
        (chernOperationsDMStacks (stableMapDMRealization F (n + 1) β)
          (stableMapDMRealization_dm F (n + 1) β) G 1 hG 1 m γ) =
      cast (congrArg (rationalChowGroup (stableMapDMRealization F (n + 2) β).X) h₄)
        (chernOperationsDMStacks (stableMapDMRealization F (n + 2) β)
          (stableMapDMRealization_dm F (n + 2) β)
          (stackFiniteLocallyFree_pullback
            (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G)
          1 (stackFiniteLocallyFree_pullback_rank
            (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G 1 hG)
          1 (m + ((1 : ℕ) : ℤ))
          (rationalChowFlatPullback (stableMapDMRealization_dm F (n + 2) β)
            (stableMapDMRealization_dm F (n + 1) β)
            (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1 flat 1 pure
            m γ)) := by
    rw [← eF]
    exact (cast_congrArg_self (h'.trans h₄) _).symm.trans (cast_congrArg_trans h' h₄ _).symm
  rw [hflat]
  have hcast : refinedGysin D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
        (stableMapDMRealization_dm F (n + 2) β) D.node D.post 2 D.regular
        ((m - ((1 : ℕ) : ℤ)) + ((1 : ℕ) : ℤ))
        (cast (congrArg (rationalChowGroup (stableMapDMRealization F (n + 2) β).X) h₄)
          (chernOperationsDMStacks (stableMapDMRealization F (n + 2) β)
            (stableMapDMRealization_dm F (n + 2) β)
            (stackFiniteLocallyFree_pullback
              (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G)
            1 (stackFiniteLocallyFree_pullback_rank
              (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G 1 hG)
            1 (m + ((1 : ℕ) : ℤ))
            (rationalChowFlatPullback (stableMapDMRealization_dm F (n + 2) β)
              (stableMapDMRealization_dm F (n + 1) β)
              (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1 flat 1 pure
              m γ))) =
      cast (congrArg (rationalChowGroup (StackOver.twoFibreProduct D.post D.node).X)
        (show ((m + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ)) - ((2 : ℕ) : ℤ) =
          ((m - ((1 : ℕ) : ℤ)) + ((1 : ℕ) : ℤ)) - ((2 : ℕ) : ℤ) by omega))
        (refinedGysin D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
          (stableMapDMRealization_dm F (n + 2) β) D.node D.post 2 D.regular
          ((m + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ))
          (chernOperationsDMStacks (stableMapDMRealization F (n + 2) β)
            (stableMapDMRealization_dm F (n + 2) β)
            (stackFiniteLocallyFree_pullback
              (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G)
            1 (stackFiniteLocallyFree_pullback_rank
              (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G 1 hG)
            1 (m + ((1 : ℕ) : ℤ))
            (rationalChowFlatPullback (stableMapDMRealization_dm F (n + 2) β)
              (stableMapDMRealization_dm F (n + 1) β)
              (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1 flat 1 pure
              m γ))) :=
    cast_map_comm (fun k => refinedGysin D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
      (stableMapDMRealization_dm F (n + 2) β) D.node D.post 2 D.regular k) h₄ _
  rw [hcast]
  have hRG : rationalChowReindex
        (show (m + ((1 : ℕ) : ℤ)) - ((2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) =
          (m + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) by omega)
        (chernOperationsDMStacks (StackOver.twoFibreProduct D.post D.node)
          (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
            (stableMapDMRealization_dm F (n + 2) β) D.node D.post)
          (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst D.post D.node).left
            (stackFiniteLocallyFree_pullback
              (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G))
          1 (stackFiniteLocallyFree_pullback_rank
            (StackOver.twoFibreProductFst D.post D.node).left
            (stackFiniteLocallyFree_pullback
              (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G) 1
            (stackFiniteLocallyFree_pullback_rank
              (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G 1 hG))
          1 ((m + ((1 : ℕ) : ℤ)) - ((2 : ℕ) : ℤ))
          (refinedGysin D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
            (stableMapDMRealization_dm F (n + 2) β) D.node D.post 2 D.regular
            (m + ((1 : ℕ) : ℤ))
            (rationalChowFlatPullback (stableMapDMRealization_dm F (n + 2) β)
              (stableMapDMRealization_dm F (n + 1) β)
              (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1 flat 1 pure
              m γ))) =
      refinedGysin D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
        (stableMapDMRealization_dm F (n + 2) β) D.node D.post 2 D.regular
        ((m + ((1 : ℕ) : ℤ)) - ((1 : ℕ) : ℤ))
        (chernOperationsDMStacks (stableMapDMRealization F (n + 2) β)
          (stableMapDMRealization_dm F (n + 2) β)
          (stackFiniteLocallyFree_pullback
            (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G)
          1 (stackFiniteLocallyFree_pullback_rank
            (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G 1 hG)
          1 (m + ((1 : ℕ) : ℤ))
          (rationalChowFlatPullback (stableMapDMRealization_dm F (n + 2) β)
            (stableMapDMRealization_dm F (n + 1) β)
            (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1 flat 1 pure
            m γ)) :=
    LinearMap.congr_fun (refinedGysin_chernOperations D.hU
      (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
      (stableMapDMRealization_dm F (n + 2) β) D.node D.post 2 D.regular
      (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
        (stableMapDMRealization_dm F (n + 2) β) D.node D.post)
      (stackFiniteLocallyFree_pullback
        (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G)
      1 (stackFiniteLocallyFree_pullback_rank
        (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G 1 hG)
      (stackFiniteLocallyFree_pullback_rank (StackOver.twoFibreProductFst D.post D.node).left
        (stackFiniteLocallyFree_pullback
          (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G) 1
        (stackFiniteLocallyFree_pullback_rank
          (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G 1 hG))
      1 (m + ((1 : ℕ) : ℤ)) (by omega))
      (rationalChowFlatPullback (stableMapDMRealization_dm F (n + 2) β)
        (stableMapDMRealization_dm F (n + 1) β)
        (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1 flat 1 pure m γ)
  rw [← hRG, cast_eq_rationalChowReindex, rationalChowReindex_trans, ← cast_eq_rationalChowReindex]
  omega

theorem qrrFlowGRRNodeTerm_gysin_commute {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over} {n : ℕ} {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n + 1} {I : Finset (Fin n)} {d₁ d₂ : H₂(A)} (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂) (flat : IsFlatMorphismDMStacks (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left) (pure : IsPureRelativeDimensionDMStacks (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left 1) (G : StackFiniteLocallyFreeModule (stableMapDMRealization F (n + 1) β).X) (hG : ∀ x t, (G.pullback x).rank t = 1)  : ∀ x, (DirectSum.toModule ℚ ℤ _ fun m => (DirectSum.lof ℚ ℤ _ _).comp ((refinedGysin D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂)) (stableMapDMRealization_dm F (n + 2) β) D.node D.post 2 D.regular _).comp (rationalChowFlatPullback (stableMapDMRealization_dm F (n + 2) β) (stableMapDMRealization_dm F (n + 1) β) (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1 flat 1 pure m))) ((qrrFlowGRRCharacterTotal (stableMapDMRealization_dm F (n + 1) β) G 1 hG 1) x) =
    (qrrFlowGRRCharacterTotal
        (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
          (stableMapDMRealization_dm F (n + 2) β) D.node D.post)
        (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst D.post D.node).left
          (stackFiniteLocallyFree_pullback
            (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G))
        1 (stackFiniteLocallyFree_pullback_rank (StackOver.twoFibreProductFst D.post D.node).left
          (stackFiniteLocallyFree_pullback
            (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G) 1
          (stackFiniteLocallyFree_pullback_rank
            (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G 1 hG)) 1)
      ((DirectSum.toModule ℚ ℤ _ fun m => (DirectSum.lof ℚ ℤ _ _).comp ((refinedGysin D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂)) (stableMapDMRealization_dm F (n + 2) β) D.node D.post 2 D.regular _).comp (rationalChowFlatPullback (stableMapDMRealization_dm F (n + 2) β) (stableMapDMRealization_dm F (n + 1) β) (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1 flat 1 pure m))) x) := by
  have hop : (DirectSum.toModule ℚ ℤ _ fun m => (DirectSum.lof ℚ ℤ _ _).comp ((refinedGysin D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂)) (stableMapDMRealization_dm F (n + 2) β) D.node D.post 2 D.regular _).comp (rationalChowFlatPullback (stableMapDMRealization_dm F (n + 2) β) (stableMapDMRealization_dm F (n + 1) β) (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1 flat 1 pure m))) ∘ₗ (qrrFlowGRRCharacterTotal (stableMapDMRealization_dm F (n + 1) β) G 1 hG 1) =
      (qrrFlowGRRCharacterTotal
        (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
          (stableMapDMRealization_dm F (n + 2) β) D.node D.post)
        (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst D.post D.node).left
          (stackFiniteLocallyFree_pullback
            (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G))
        1 (stackFiniteLocallyFree_pullback_rank (StackOver.twoFibreProductFst D.post D.node).left
          (stackFiniteLocallyFree_pullback
            (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G) 1
          (stackFiniteLocallyFree_pullback_rank
            (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G 1 hG)) 1) ∘ₗ
      (DirectSum.toModule ℚ ℤ _ fun m => (DirectSum.lof ℚ ℤ _ _).comp ((refinedGysin D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂)) (stableMapDMRealization_dm F (n + 2) β) D.node D.post 2 D.regular _).comp (rationalChowFlatPullback (stableMapDMRealization_dm F (n + 2) β) (stableMapDMRealization_dm F (n + 1) β) (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1 flat 1 pure m))) := by
    apply DirectSum.linearMap_ext
    intro m
    apply LinearMap.ext
    intro γ
    simp only [LinearMap.comp_apply]
    rw [qrrFlowGRRCharacterTotal_lof]
    simp only [DirectSum.toModule_lof, LinearMap.comp_apply]
    rw [qrrFlowGRRCharacterTotal_lof]
    rw [qrrFlowGRRNodeTerm_gysin_graded D flat pure G hG m γ, directSum_lof_cast]
    rw [dmStackChernCharacter_one_eq
      (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
        (stableMapDMRealization_dm F (n + 2) β) D.node D.post)
      (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst D.post D.node).left
        (stackFiniteLocallyFree_pullback
          (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G))
      (stackFiniteLocallyFree_pullback_rank (StackOver.twoFibreProductFst D.post D.node).left
        (stackFiniteLocallyFree_pullback
          (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G) 1
        (stackFiniteLocallyFree_pullback_rank
          (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G 1 hG))]
    omega
  exact fun x => LinearMap.congr_fun hop x

/-- Three isomorphisms in a category compose. -/
def iso_trans_three {C : Type*} [Category C] {A B D E : C} (e1 : A ≅ B) (e2 : B ≅ D)
    (e3 : D ≅ E) : A ≅ E :=
  e1.trans (e2.trans e3)

/-- The étale module of the twice pulled-back cotangent line is the rational section
pullback target of the cotangent line along the proper map from the node. -/
theorem qrrFlowGRRNodeTerm_pushforward_iso {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over} {n : ℕ} {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n + 1} {I : Finset (Fin n)} {d₁ d₂ : H₂(A)} (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂) (G : StackFiniteLocallyFreeModule (stableMapDMRealization F (n + 1) β).X) (hG : ∀ x t, (G.pullback x).rank t = 1) :
    Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst D.post D.node).left (stackFiniteLocallyFree_pullback (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G)) ≅
      @rationalSectionPullbackTarget (StackOver.twoFibreProduct D.post D.node).X (stableMapDMRealization F (n + 1) β).X ((StackOver.twoFibreProductFst D.post D.node).left ≫ (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left) (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂)) (stableMapDMRealization_dm F (n + 2) β) D.node D.post).1 (stableMapDMRealization_dm F (n + 1) β).1 (stackFiniteLocallyFree_toEtale G)) := by
  obtain ⟨e2⟩ := @stackFiniteLocallyFree_toEtale_pullback_iso (stableMapDMRealization F (n + 2) β).X (stableMapDMRealization F (n + 1) β).X
    (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left
    (stableMapDMRealization_dm F (n + 1) β).1 (stableMapDMRealization_dm F (n + 2) β).1 G
  obtain ⟨e1⟩ := @stackFiniteLocallyFree_toEtale_pullback_iso (StackOver.twoFibreProduct D.post D.node).X (stableMapDMRealization F (n + 2) β).X
    (StackOver.twoFibreProductFst D.post D.node).left
    (stableMapDMRealization_dm F (n + 2) β).1
    (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
      (stableMapDMRealization_dm F (n + 2) β) D.node D.post).1
    (stackFiniteLocallyFree_pullback
      (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G)
  obtain ⟨ec⟩ := rationalSectionPullbackTarget_pullback_comp_iso
    (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
      (stableMapDMRealization_dm F (n + 2) β) D.node D.post)
    (stableMapDMRealization_dm F (n + 2) β) (stableMapDMRealization_dm F (n + 1) β)
    (StackOver.twoFibreProductFst D.post D.node).left
    (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left
    ((StackOver.twoFibreProductFst D.post D.node).left ≫ (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left) ⟨Iso.refl _⟩ G
  have step3 : @rationalSectionPullbackTarget (StackOver.twoFibreProduct D.post D.node).X (stableMapDMRealization F (n + 2) β).X
        (StackOver.twoFibreProductFst D.post D.node).left
        (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
          (stableMapDMRealization_dm F (n + 2) β) D.node D.post).1
        (stableMapDMRealization_dm F (n + 2) β).1
        (@rationalSectionPullbackTarget (stableMapDMRealization F (n + 2) β).X (stableMapDMRealization F (n + 1) β).X
          (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left
          (stableMapDMRealization_dm F (n + 2) β).1 (stableMapDMRealization_dm F (n + 1) β).1
          (stackFiniteLocallyFree_toEtale G)) ≅
      @rationalSectionPullbackTarget (StackOver.twoFibreProduct D.post D.node).X (stableMapDMRealization F (n + 1) β).X
        ((StackOver.twoFibreProductFst D.post D.node).left ≫ (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left)
        (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
          (stableMapDMRealization_dm F (n + 2) β) D.node D.post).1
        (stableMapDMRealization_dm F (n + 1) β).1 (stackFiniteLocallyFree_toEtale G) := by
    with_reducible exact ec
  exact ⟨@iso_trans_three _ _ _ _
    (@rationalSectionPullbackTarget (StackOver.twoFibreProduct D.post D.node).X (stableMapDMRealization F (n + 2) β).X
      (StackOver.twoFibreProductFst D.post D.node).left
      (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
        (stableMapDMRealization_dm F (n + 2) β) D.node D.post).1
      (stableMapDMRealization_dm F (n + 2) β).1
      (@rationalSectionPullbackTarget (stableMapDMRealization F (n + 2) β).X (stableMapDMRealization F (n + 1) β).X
        (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left
        (stableMapDMRealization_dm F (n + 2) β).1 (stableMapDMRealization_dm F (n + 1) β).1
        (stackFiniteLocallyFree_toEtale G)))
    (@rationalSectionPullbackTarget (StackOver.twoFibreProduct D.post D.node).X (stableMapDMRealization F (n + 1) β).X
      ((StackOver.twoFibreProductFst D.post D.node).left ≫ (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left)
      (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
        (stableMapDMRealization_dm F (n + 2) β) D.node D.post).1
      (stableMapDMRealization_dm F (n + 1) β).1 (stackFiniteLocallyFree_toEtale G))
    e1.symm (@rationalSectionPullbackTarget_mapIso (StackOver.twoFibreProduct D.post D.node).X (stableMapDMRealization F (n + 2) β).X
      (StackOver.twoFibreProductFst D.post D.node).left
      (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
        (stableMapDMRealization_dm F (n + 2) β) D.node D.post).1
      (stableMapDMRealization_dm F (n + 2) β).1 _ _ e2.symm) step3⟩

/-- Graded projection formula for the first Chern operation of the cotangent line at an
old marking along the proper map from the node. -/
theorem qrrFlowGRRNodeTerm_pushforward_graded {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over} {n : ℕ} {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n + 1} {I : Finset (Fin n)} {d₁ d₂ : H₂(A)} (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂) (G : StackFiniteLocallyFreeModule (stableMapDMRealization F (n + 1) β).X) (hG : ∀ x t, (G.pullback x).rank t = 1) [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf (stableMapDMRealization F (n + 1) β).X.toSchPseudofunctor) (stackFiniteLocallyFree_toEtale G)] :
    ∀ (m : ℤ) (γ : rationalChowGroup (StackOver.twoFibreProduct D.post D.node).X m),
      chowProperPushforward ℂ (m - ((1 : ℕ) : ℤ)) (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂)) (stableMapDMRealization_dm F (n + 2) β) D.node D.post) (stableMapDMRealization_dm F (n + 1) β)
        _ D.proper
        (chernOperationsDMStacks (StackOver.twoFibreProduct D.post D.node) (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂)) (stableMapDMRealization_dm F (n + 2) β) D.node D.post) (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst D.post D.node).left (stackFiniteLocallyFree_pullback (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G)) 1 (stackFiniteLocallyFree_pullback_rank (StackOver.twoFibreProductFst D.post D.node).left (stackFiniteLocallyFree_pullback (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G) 1 (stackFiniteLocallyFree_pullback_rank (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G 1 hG)) 1 m γ) =
      chernOperationsDMStacks (stableMapDMRealization F (n + 1) β) (stableMapDMRealization_dm F (n + 1) β) G 1 hG 1 m
        (chowProperPushforward ℂ m (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂)) (stableMapDMRealization_dm F (n + 2) β) D.node D.post) (stableMapDMRealization_dm F (n + 1) β)
          _ D.proper γ) := by
  intro m γ
  obtain ⟨eGZ⟩ := qrrFlowGRRNodeTerm_pushforward_iso D G hG
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (StackOver.twoFibreProduct D.post D.node).X.toSchPseudofunctor)
      (@rationalSectionPullbackTarget (StackOver.twoFibreProduct D.post D.node).X (stableMapDMRealization F (n + 1) β).X
        ((StackOver.twoFibreProductFst D.post D.node).left ≫ (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left)
        (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
          (stableMapDMRealization_dm F (n + 2) β) D.node D.post).1
        (stableMapDMRealization_dm F (n + 1) β).1 (stackFiniteLocallyFree_toEtale G)) :=
    isInvertible_rationalSectionPullbackTarget _ _ _ _ inferInstance
  calc chowProperPushforward ℂ (m - ((1 : ℕ) : ℤ))
        (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
          (stableMapDMRealization_dm F (n + 2) β) D.node D.post) (stableMapDMRealization_dm F (n + 1) β)
        _ D.proper
        (chernOperationsDMStacks (StackOver.twoFibreProduct D.post D.node)
          (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
            (stableMapDMRealization_dm F (n + 2) β) D.node D.post)
          (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst D.post D.node).left
            (stackFiniteLocallyFree_pullback
              (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G))
          1 (stackFiniteLocallyFree_pullback_rank (StackOver.twoFibreProductFst D.post D.node).left
            (stackFiniteLocallyFree_pullback
              (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G) 1
            (stackFiniteLocallyFree_pullback_rank
              (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G 1 hG))
          1 m γ)
      = chowProperPushforward ℂ (m - ((1 : ℕ) : ℤ))
          (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
            (stableMapDMRealization_dm F (n + 2) β) D.node D.post) (stableMapDMRealization_dm F (n + 1) β)
          _ D.proper
          (firstChernChowOperation (StackOver.twoFibreProduct D.post D.node)
            (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
              (stableMapDMRealization_dm F (n + 2) β) D.node D.post)
            (@rationalSectionPullbackTarget (StackOver.twoFibreProduct D.post D.node).X (stableMapDMRealization F (n + 1) β).X
              ((StackOver.twoFibreProductFst D.post D.node).left ≫ (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left)
              (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
                (stableMapDMRealization_dm F (n + 2) β) D.node D.post).1
              (stableMapDMRealization_dm F (n + 1) β).1 (stackFiniteLocallyFree_toEtale G))
            m γ) :=
        congrArg _ (chernOperationsDMStacks_rank_one (StackOver.twoFibreProduct D.post D.node)
          (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
            (stableMapDMRealization_dm F (n + 2) β) D.node D.post)
          (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst D.post D.node).left
            (stackFiniteLocallyFree_pullback
              (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G))
          (stackFiniteLocallyFree_pullback_rank (StackOver.twoFibreProductFst D.post D.node).left
            (stackFiniteLocallyFree_pullback
              (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G) 1
            (stackFiniteLocallyFree_pullback_rank
              (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G 1 hG))
          (@rationalSectionPullbackTarget (StackOver.twoFibreProduct D.post D.node).X (stableMapDMRealization F (n + 1) β).X
            ((StackOver.twoFibreProductFst D.post D.node).left ≫ (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left)
            (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
              (stableMapDMRealization_dm F (n + 2) β) D.node D.post).1
            (stableMapDMRealization_dm F (n + 1) β).1 (stackFiniteLocallyFree_toEtale G))
          eGZ m γ).1
    _ = firstChernChowOperation (stableMapDMRealization F (n + 1) β)
          (stableMapDMRealization_dm F (n + 1) β) (stackFiniteLocallyFree_toEtale G) m
          (chowProperPushforward ℂ m
            (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
              (stableMapDMRealization_dm F (n + 2) β) D.node D.post) (stableMapDMRealization_dm F (n + 1) β)
            _ D.proper γ) :=
        (firstChernChowOperation_chowProperPushforward
          (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
            (stableMapDMRealization_dm F (n + 2) β) D.node D.post)
          (stableMapDMRealization_dm F (n + 1) β)
          _ D.proper (stackFiniteLocallyFree_toEtale G) m γ).symm
    _ = chernOperationsDMStacks (stableMapDMRealization F (n + 1) β)
          (stableMapDMRealization_dm F (n + 1) β) G 1 hG 1 m
          (chowProperPushforward ℂ m
            (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
              (stableMapDMRealization_dm F (n + 2) β) D.node D.post) (stableMapDMRealization_dm F (n + 1) β)
            _ D.proper γ) :=
        ((chernOperationsDMStacks_rank_one (stableMapDMRealization F (n + 1) β)
          (stableMapDMRealization_dm F (n + 1) β) G hG (stackFiniteLocallyFree_toEtale G)
          (Iso.refl _) m _).1).symm

theorem qrrFlowGRRNodeTerm_pushforward_commute {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over} {n : ℕ} {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n + 1} {I : Finset (Fin n)} {d₁ d₂ : H₂(A)} (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂) (G : StackFiniteLocallyFreeModule (stableMapDMRealization F (n + 1) β).X) (hG : ∀ x t, (G.pullback x).rank t = 1) [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf (stableMapDMRealization F (n + 1) β).X.toSchPseudofunctor) (stackFiniteLocallyFree_toEtale G)]  : ∀ y, (DirectSum.toModule ℚ ℤ _ fun m => (DirectSum.lof ℚ ℤ _ m).comp (chowProperPushforward ℂ m (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂)) (stableMapDMRealization_dm F (n + 2) β) D.node D.post) (stableMapDMRealization_dm F (n + 1) β) _ D.proper))
      ((qrrFlowGRRCharacterTotal
        (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
          (stableMapDMRealization_dm F (n + 2) β) D.node D.post)
        (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst D.post D.node).left
          (stackFiniteLocallyFree_pullback
            (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G))
        1 (stackFiniteLocallyFree_pullback_rank (StackOver.twoFibreProductFst D.post D.node).left
          (stackFiniteLocallyFree_pullback
            (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G) 1
          (stackFiniteLocallyFree_pullback_rank
            (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G 1 hG)) 1) y) =
    (qrrFlowGRRCharacterTotal (stableMapDMRealization_dm F (n + 1) β) G 1 hG 1)
      ((DirectSum.toModule ℚ ℤ _ fun m => (DirectSum.lof ℚ ℤ _ m).comp (chowProperPushforward ℂ m (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂)) (stableMapDMRealization_dm F (n + 2) β) D.node D.post) (stableMapDMRealization_dm F (n + 1) β) _ D.proper)) y) := by
  have hop : (DirectSum.toModule ℚ ℤ _ fun m => (DirectSum.lof ℚ ℤ _ m).comp (chowProperPushforward ℂ m (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂)) (stableMapDMRealization_dm F (n + 2) β) D.node D.post) (stableMapDMRealization_dm F (n + 1) β) _ D.proper)) ∘ₗ
      (qrrFlowGRRCharacterTotal
        (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
          (stableMapDMRealization_dm F (n + 2) β) D.node D.post)
        (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst D.post D.node).left
          (stackFiniteLocallyFree_pullback
            (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G))
        1 (stackFiniteLocallyFree_pullback_rank (StackOver.twoFibreProductFst D.post D.node).left
          (stackFiniteLocallyFree_pullback
            (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G) 1
          (stackFiniteLocallyFree_pullback_rank
            (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G 1 hG)) 1) =
      (qrrFlowGRRCharacterTotal (stableMapDMRealization_dm F (n + 1) β) G 1 hG 1) ∘ₗ
      (DirectSum.toModule ℚ ℤ _ fun m => (DirectSum.lof ℚ ℤ _ m).comp (chowProperPushforward ℂ m (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂)) (stableMapDMRealization_dm F (n + 2) β) D.node D.post) (stableMapDMRealization_dm F (n + 1) β) _ D.proper)) := by
    apply DirectSum.linearMap_ext
    intro m
    apply LinearMap.ext
    intro γ
    simp only [LinearMap.comp_apply]
    simp only [DirectSum.toModule_lof, LinearMap.comp_apply, qrrFlowGRRCharacterTotal_lof]
    congr 1
    rw [dmStackChernCharacter_one_eq
      (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
        (stableMapDMRealization_dm F (n + 2) β) D.node D.post)
      (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst D.post D.node).left
        (stackFiniteLocallyFree_pullback
          (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G))
      (stackFiniteLocallyFree_pullback_rank (StackOver.twoFibreProductFst D.post D.node).left
        (stackFiniteLocallyFree_pullback
          (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G) 1
        (stackFiniteLocallyFree_pullback_rank
          (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G 1 hG))]
    rw [dmStackChernCharacter_one_eq (stableMapDMRealization_dm F (n + 1) β) G hG]
    exact qrrFlowGRRNodeTerm_pushforward_graded D G hG m γ
  exact fun x => LinearMap.congr_fun hop x
/-- The contribution of the nodes of one splitting type commutes with the cotangent classes at the
old markings. -/
theorem qrrFlowGRRNodeTerm_commute {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over}
    {n : ℕ} {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n + 1} {I : Finset (Fin n)} {d₁ d₂ : H₂(A)}
    (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r)
    (flat : IsFlatMorphismDMStacks (actualStabilizationStableRange F (n+1) β stable).2.val.2.1.left)
    (pure : IsPureRelativeDimensionDMStacks
      (actualStabilizationStableRange F (n+1) β stable).2.val.2.1.left 1)
    (l a c : ℕ) (i : Fin (n+1)) (e : ℕ) :
    Commute (D.term E r hr flat pure l a c) (stableMapPsiPowerTotal F (n+1) β i e) := by
  classical
  let L := stableMapPsiPowerCotangentModule F (n + 1) β
    (stableMapDMRealization_dm F (n + 1) β).1
    (chosenStableMapMarkedCotangentPresentation F (n + 1) β
      (stableMapDMRealization_dm F (n + 1) β).1) i
  let : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (stableMapDMRealization F (n + 1) β).X.toSchPseudofunctor) L :=
    stableMapPsiPowerCotangentModule_isInvertible F (n + 1) β
      (stableMapDMRealization_dm F (n + 1) β).1
      (chosenStableMapMarkedCotangentPresentation F (n + 1) β
        (stableMapDMRealization_dm F (n + 1) β).1) i
  obtain ⟨G, hG, ⟨u⟩⟩ := stackFiniteLocallyFree_ofEtale_rank_one
    (stableMapDMRealization_dm F (n + 1) β).1 L
  let : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (stableMapDMRealization F (n + 1) β).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale G) :=
    TauCeti.SheafOfModules.IsInvertible.of_iso.{1, 1, 1} u.symm
  have hSG : qrrFlowGRRCharacterTotal (stableMapDMRealization_dm F (n + 1) β) G 1 hG 1 =
      chernOperationTotal (stableMapDMRealization F (n + 1) β)
        (stableMapDMRealization_dm F (n + 1) β) G 1 hG 1 := by
    apply DirectSum.linearMap_ext
    intro m
    apply LinearMap.ext
    intro γ
    simp only [LinearMap.comp_apply]
    rw [qrrFlowGRRCharacterTotal_lof, chernOperationTotal_lof, dmStackChernCharacter_one_eq]
  have hpsi : stableMapPsiPowerTotal F (n + 1) β i e =
      (qrrFlowGRRCharacterTotal (stableMapDMRealization_dm F (n + 1) β) G 1 hG 1) ^ e := by
    rw [hSG]
    apply DirectSum.linearMap_ext
    intro m
    apply LinearMap.ext
    intro γ
    simp only [LinearMap.comp_apply]
    rw [stableMapPsiPowerTotal_lof, chernOperationTotal_pow_apply]
    congr 1
    exact (LinearMap.congr_fun
      (stableMapPsiPower_eq.{0, 0} F (n + 1) β (stableMapDMRealization_dm F (n + 1) β).1 i e m)
        γ).trans
      (LinearMap.congr_fun
        (firstChernChowOperationIter_iso_congr (stableMapDMRealization F (n + 1) β)
          (stableMapDMRealization_dm F (n + 1) β) L (stackFiniteLocallyFree_toEtale G) u.symm e m)
        γ)
  have hCcomm := qrrFlowGRRNodeTerm_middle_commute D E r hr l a c G hG
  have hcomm : Commute (D.term E r hr flat pure l a c)
      (qrrFlowGRRCharacterTotal (stableMapDMRealization_dm F (n + 1) β) G 1 hG 1) := by
    show D.term E r hr flat pure l a c *
        (qrrFlowGRRCharacterTotal (stableMapDMRealization_dm F (n + 1) β) G 1 hG 1) =
      (qrrFlowGRRCharacterTotal (stableMapDMRealization_dm F (n + 1) β) G 1 hG 1) *
        D.term E r hr flat pure l a c
    apply LinearMap.ext
    intro x
    simp only [mul_apply_eq_comp, LinearMap.comp_apply]
    rw [QrrFlowGRRNodeDatum.term_eq]
    simp only [LinearMap.comp_apply]
    rw [qrrFlowGRRNodeTerm_gysin_commute D flat pure G hG]
    have hCS : ∀ y, (qrrFlowGRRCharacterTotal
          (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
            (stableMapDMRealization_dm F (n + 2) β) D.node D.post)
          (stackFiniteLocallyFree_pullback D.nodeValue E) r
          (stackFiniteLocallyFree_pullback_rank D.nodeValue E r hr) l *
        (qrrFlowGRRCharacterTotal
            (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
              (stableMapDMRealization_dm F (n + 2) β) D.node D.post)
            (stackFiniteLocallyFree_pullback
              ((StackOver.twoFibreProductSnd D.post D.node).left ≫ D.left.left) D.lineLeft)
            1 (stackFiniteLocallyFree_pullback_rank
              ((StackOver.twoFibreProductSnd D.post D.node).left ≫ D.left.left) D.lineLeft 1
              (QrrFlowGRRNodeDatum.isLineLeft_rank D)) 1 ^ a *
          qrrFlowGRRCharacterTotal
            (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
              (stableMapDMRealization_dm F (n + 2) β) D.node D.post)
            (stackFiniteLocallyFree_pullback
              ((StackOver.twoFibreProductSnd D.post D.node).left ≫ D.right.left) D.lineRight)
            1 (stackFiniteLocallyFree_pullback_rank
              ((StackOver.twoFibreProductSnd D.post D.node).left ≫ D.right.left) D.lineRight 1
              (QrrFlowGRRNodeDatum.isLineRight_rank D)) 1 ^ c))
        ((qrrFlowGRRCharacterTotal
          (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
            (stableMapDMRealization_dm F (n + 2) β) D.node D.post)
          (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst D.post D.node).left
            (stackFiniteLocallyFree_pullback
              (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G))
          1 (stackFiniteLocallyFree_pullback_rank (StackOver.twoFibreProductFst D.post D.node).left
            (stackFiniteLocallyFree_pullback
              (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G) 1
            (stackFiniteLocallyFree_pullback_rank
              (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G 1 hG)) 1) y) =
        (qrrFlowGRRCharacterTotal
          (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
            (stableMapDMRealization_dm F (n + 2) β) D.node D.post)
          (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst D.post D.node).left
            (stackFiniteLocallyFree_pullback
              (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G))
          1 (stackFiniteLocallyFree_pullback_rank (StackOver.twoFibreProductFst D.post D.node).left
            (stackFiniteLocallyFree_pullback
              (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G) 1
            (stackFiniteLocallyFree_pullback_rank
              (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left G 1 hG)) 1)
        ((qrrFlowGRRCharacterTotal
          (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
            (stableMapDMRealization_dm F (n + 2) β) D.node D.post)
          (stackFiniteLocallyFree_pullback D.nodeValue E) r
          (stackFiniteLocallyFree_pullback_rank D.nodeValue E r hr) l *
        (qrrFlowGRRCharacterTotal
            (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
              (stableMapDMRealization_dm F (n + 2) β) D.node D.post)
            (stackFiniteLocallyFree_pullback
              ((StackOver.twoFibreProductSnd D.post D.node).left ≫ D.left.left) D.lineLeft)
            1 (stackFiniteLocallyFree_pullback_rank
              ((StackOver.twoFibreProductSnd D.post D.node).left ≫ D.left.left) D.lineLeft 1
              (QrrFlowGRRNodeDatum.isLineLeft_rank D)) 1 ^ a *
          qrrFlowGRRCharacterTotal
            (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
              (stableMapDMRealization_dm F (n + 2) β) D.node D.post)
            (stackFiniteLocallyFree_pullback
              ((StackOver.twoFibreProductSnd D.post D.node).left ≫ D.right.left) D.lineRight)
            1 (stackFiniteLocallyFree_pullback_rank
              ((StackOver.twoFibreProductSnd D.post D.node).left ≫ D.right.left) D.lineRight 1
              (QrrFlowGRRNodeDatum.isLineRight_rank D)) 1 ^ c)) y) := by
      intro y
      have h := LinearMap.congr_fun hCcomm.eq y
      simpa only [mul_apply_eq_comp, LinearMap.comp_apply] using h
    rw [hCS, qrrFlowGRRNodeTerm_pushforward_commute D G hG]
  rw [hpsi]
  exact hcomm.pow_right e

end HodgeAtoms
