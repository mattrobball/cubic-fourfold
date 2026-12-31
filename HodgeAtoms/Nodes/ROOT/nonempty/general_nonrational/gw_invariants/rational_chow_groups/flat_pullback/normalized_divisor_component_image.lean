module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_component_image_dichotomy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_component_image_dimension_ge
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.source_dimension_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.integral_substack_dimension_eq_natCast
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Image classification for one divisor on the normalization of a reduced inverse-image
component: under the lift `g` to the target normalization, the divisor is either not
contained in the inverse image of any proper closed substack of the target normalization
source, or it is contained in the inverse image of a unique minimal divisor there. -/
@[blueprint "flat_pullback_normalized_divisor_component_image"]
theorem flat_pullback_normalized_divisor_component_image
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (hk : 0 ≤ k) (W : IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum Y W)
    (Z : IntegralClosedSubstack X)
    (hZ : IsInverseImageComponent f W Z)
    (N : normalizationDatum X Z)
    (hd : Z.dimension = if 0 ≤ k + (n : ℤ) + 1 then ((k + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥)
    (g : StackOver.Hom N.source (ν.sourceWhole.W.toStackOver ν.source))
    (hg : Nonempty
      ((g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left ≫ ν.nu.left ≫ (ClosedSubstack.inclusionOver Y W.W).left :
          N.source.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
        N.nu.left ≫ (ClosedSubstack.inclusionOver X Z.W).left ≫ f.left))
    (E : IntegralClosedSubstack N.source)
    (hE : E.dimension = if 0 ≤ k + (n : ℤ) then ((k + (n : ℤ)).toNat : WithBot ℕ∞) else ⊥) :
    (∀ V : ClosedSubstack ν.source.X, V.objects.prop ≠ ⊤ →
      ¬ IsContainedInInverseImage
        ((ClosedSubstack.inclusionOver N.source E.W).left ≫ g.left ≫
          (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) V
        (ClosedSubstack.top (ClosedSubstack.toStackOver N.source E.W).X)) ∨
    (∃ (D : IntegralClosedSubstack ν.source)
        (hD : D.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥),
      IsContainedInInverseImage
        ((ClosedSubstack.inclusionOver N.source E.W).left ≫ g.left ≫
          (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) D.W
        (ClosedSubstack.top (ClosedSubstack.toStackOver N.source E.W).X) ∧
      ∀ V : ClosedSubstack ν.source.X, V ≤ D.W → V ≠ D.W →
        ¬ IsContainedInInverseImage
          ((ClosedSubstack.inclusionOver N.source E.W).left ≫ g.left ≫
            (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) V
          (ClosedSubstack.top (ClosedSubstack.toStackOver N.source E.W).X)) := by
  classical
  rcases flat_pullback_normalized_divisor_component_image_dichotomy (S := N.source)
      (T := ν.source) K
      ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated, ν.sourceWhole.isFiniteType⟩
      E ν.sourceWhole ν.source_is_whole
      ((ClosedSubstack.inclusionOver N.source E.W).left ≫ g.left ≫
        (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) with
    hleft | ⟨D, hcont, hmin⟩
  · exact Or.inl hleft
  · by_cases htop : D.W.objects.prop = ⊤
    · refine Or.inl fun V hVne => ?_
      have hle : V ≤ D.W := by
        rw [ClosedSubstack.le_iff]
        intro T x _
        rw [htop]
        trivial
      have hne : V ≠ D.W := by
        intro hVD
        apply hVne
        have hobj := congrArg (fun C : ClosedSubstack ν.source.X => C.objects.prop) hVD
        rw [htop] at hobj
        exact hobj
      exact hmin V hle hne
    · have hge := flat_pullback_normalized_divisor_component_image_dimension_ge K hX hY f hf n hn
        k hk W hW ν Z hZ N hd g hg E hE D hcont hmin htop
      have hle : D.W ≤ ν.sourceWhole.W := by
        rw [ClosedSubstack.le_iff]
        intro T x _
        rw [ν.source_is_whole]
        trivial
      have hk1 : (k + 1).toNat = k.toNat + 1 := by
        rw [Int.toNat_add hk (show (0 : ℤ) ≤ 1 by norm_num)]
        rfl
      have hsrcdim : ν.sourceWhole.dimension = ((k + 1).toNat : WithBot ℕ∞) := by
        have h1 := IntegralSubstack.source_dimension_eq Y W ν
        rw [hW, if_pos (show 0 ≤ k + 1 by omega)] at h1
        exact h1
      have hlt : D.dimension < ν.sourceWhole.dimension := by
        by_contra hnot
        have hnot' : ν.sourceWhole.dimension ≤ D.dimension := le_of_not_gt hnot
        have hfin : ν.sourceWhole.dimension < ⊤ := by
          rw [hsrcdim]
          have h1 : (((k + 1).toNat : ℕ∞)) < ⊤ :=
            lt_top_iff_ne_top.mpr (ENat.natCast_ne_top _)
          have h2 : ((k + 1).toNat : WithBot ℕ∞) =
              ((((k + 1).toNat : ℕ∞)) : WithBot ℕ∞) := by norm_cast
          rw [h2, ← WithBot.coe_top]
          exact_mod_cast h1
        have heq := closedSubstack_eq_of_le_of_dimension_le D ν.sourceWhole hle hfin hnot'
        apply htop
        have hW2 := congrArg IntegralClosedSubstack.W heq
        have hobj := congrArg (fun C : ClosedSubstack ν.source.X => C.objects.prop) hW2
        rw [ν.source_is_whole] at hobj
        exact hobj
      obtain ⟨d, hdD⟩ := integralClosedSubstack_dimension_eq_natCast D
      have h1 : k.toNat ≤ d := by
        have h := hge
        rw [hdD] at h
        exact_mod_cast h
      have h2 : d < k.toNat + 1 := by
        have h := hlt
        rw [hdD, hsrcdim, hk1] at h
        exact_mod_cast h
      have hd_eq : d = k.toNat := by omega
      exact Or.inr ⟨D, by rw [hdD, hd_eq, if_pos hk], hcont, hmin⟩

end HodgeAtoms.Stack
