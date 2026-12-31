module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_disjoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_curve_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_divisors_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_retraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.section_divisor_descent
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
import StacksFrontier.AlgebraicGeometry.Duality.RightAdjointLemmas.AffineLineExample

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The sections `σ_i` of the first-marking forgetful morphism `q` are proper, regular closed
immersions of codimension one with `q ∘ σ_i ≅ id`, and their images `D_i` are pairwise disjoint:
for `i ≠ j` no family over a nonempty scheme lies on both. -/
@[blueprint "forgetting_section_divisors"]
theorem forgettingSectionDivisors
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n)
    (s : ∀ i : Fin n, ForgettingMarkedSection Y n β hStable i) :
    let M := stableMapDMRealization Y n β
    let M' := stableMapDMRealization Y (n + 1) β
    let q := (actualStabilizationStableRange Y n β hStable).2.val.2.1
    let σ := fun i => (s i).hom
    ∀ (hM : IsSeparatedDMFiniteType M) (hM' : IsSeparatedDMFiniteType M'),
      (∀ i, IsProperMorphismDMStacks hM hM' (σ i)) ∧
      (∀ i, IsStackRegularClosedImmersionOfCodimension 1 (σ i).left) ∧
      (∀ i,
        let σ' : M.X.toSchPseudofunctor ⟶ M'.X.toSchPseudofunctor := (σ i).left
        let q' : M'.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor := q.left
        Nonempty (σ' ≫ q' ≅ 𝟙 M.X.toSchPseudofunctor)) ∧
      ∀ i j, i ≠ j → ∀ (S : Scheme.{0}) [Nonempty S] (x y : M.X.toSchPseudofunctor.obj ⟨op S⟩),
        IsEmpty (((σ i).left.app ⟨op S⟩).toFunctor.obj x ≅
          ((σ j).left.app ⟨op S⟩).toFunctor.obj y) := by
  intro M M' q σ hM hM'
  have hret : ∀ i,
      let σ' : M.X.toSchPseudofunctor ⟶ M'.X.toSchPseudofunctor := (σ i).left
      let q' : M'.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor := q.left
      Nonempty (σ' ≫ q' ≅ 𝟙 M.X.toSchPseudofunctor) :=
    fun i => forgettingSection_retraction_iso Y n β hStable i (s i)
  have hreg : ∀ i, IsStackRegularClosedImmersionOfCodimension 1 (σ i).left := by
    intro i
    obtain ⟨b⟩ := hM.1.isAlgebraicStack.nonempty_smoothAtlas
    let _ := degreeStableMapProperty_isClosed Y n β
    let Mn := (degreeStableMapProperty Y n β).fullsubcategory
    let a : (sliceExtension Mn).obj ⟨op b.U⟩ :=
      (b.map.app ⟨op b.U⟩).toFunctor.obj ⟨⟨𝟙 b.U⟩⟩
    let g := SliceExtension.g a
    let ξ : Mn.obj ⟨op (Over.mk g)⟩ := (SliceExtension.base_eq a).symm ▸ a.1.fiber
    let P := ξ.obj.of.obj.curve
    obtain ⟨c, hbot, ⟨α⟩⟩ := forgettingSection_curveAtlas_square Y n β hStable i (s i) b
    let A : SmoothAtlas M'.X.toSchPseudofunctor :=
      ⟨P.total, c, isRepresentableWith_fst_of_isTwoCartesian hbot b.isSmooth,
        isRepresentableWith_fst_of_isTwoCartesian hbot b.isSurjective⟩
    obtain ⟨ε⟩ := hret i
    have htop : IsTwoCartesian b.map (schemeStackMap (P.marking i)) (σ i).left A.map :=
      isTwoCartesian_section_of_retraction_square (σ := (σ i).left) hbot ε
        (P.marking_comp_toBase i) α
    have hcart := isLocallyRegular_one_of_isEffectiveCartier (P.marking i).ker
      ((Scheme.IdealSheafData.isRelativeEffectiveCartier_iff _ P.toBase).mp
        (P.isRelativeEffectiveCartier_ker_marking i)).1
    let _ : IsLocallyNoetherian (Spec (.of ℂ)) :=
      Stacks.AlgebraicGeometry.isLocallyNoetherian_Spec_of_field ℂ
    exact isStackRegularClosedImmersionOfCodimension_of_smoothAtlas_square A (P.marking i)
      b.map htop hcart (isLocallyNoetherian_smoothAtlas_of_isFiniteTypeStack (X := M') hM'.2.2)
  exact ⟨fun i => isProperMorphismDMStacks_of_isStackRegularClosedImmersion hM hM' (σ i) 1
    (hreg i), hreg, hret, fun i j hij =>
      forgettingSection_disjoint Y n β hStable i j hij (s i) (s j)⟩

end HodgeAtoms.Stack
