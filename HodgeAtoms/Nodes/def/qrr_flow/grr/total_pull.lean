module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators.lof.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.flat_proper_base_change_square
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_flat_pullback
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.total_chow_group
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)

variable {X Y Z W : StackOver B₀} (hX : IsSeparatedDMFiniteType X)
  (hY : IsSeparatedDMFiniteType Y) (hZ : IsSeparatedDMFiniteType Z)
  (hW : IsSeparatedDMFiniteType W)
  {top : StackOver.Hom W X} {left : StackOver.Hom W Z}
  {right : StackOver.Hom X Y} {bottom : StackOver.Hom Z Y}
  (sq : IsTwoCartesian top.left left.left right.left bottom.left)

include sq in
/-- The upper arrow of a Cartesian square is flat of the relative dimension of the lower one. -/
theorem qrrFlowGRRSquare_flat {d : ℕ} (flat : IsFlatMorphismDMStacks bottom.left)
    (pure : IsPureRelativeDimensionDMStacks bottom.left d) :
    IsFlatMorphismDMStacks top.left ∧ IsPureRelativeDimensionDMStacks top.left d := by
  obtain ⟨hf, hd⟩ := isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap sq) flat pure
  exact ⟨hf, hd⟩

include sq in
/-- Flat pullback commutes with proper pushforward in a Cartesian square. -/
theorem qrrFlowGRRPull_push {d : ℕ} (flat : IsFlatMorphismDMStacks bottom.left)
    (pure : IsPureRelativeDimensionDMStacks bottom.left d)
    (flat' : IsFlatMorphismDMStacks top.left) (pure' : IsPureRelativeDimensionDMStacks top.left d)
    (hr : IsProperMorphismDMStacks hX hY right) (hl : IsProperMorphismDMStacks hW hZ left)
    (x : CH[X]) :
    qrrFlowGRRPull hZ hY bottom flat d pure (qrrFlowGRRPush hX hY right hr x) =
      qrrFlowGRRPush hW hZ left hl (qrrFlowGRRPull hW hX top flat' d pure' x) := by
  have h : qrrFlowGRRPull hZ hY bottom flat d pure ∘ₗ qrrFlowGRRPush hX hY right hr =
      qrrFlowGRRPush hW hZ left hl ∘ₗ qrrFlowGRRPull hW hX top flat' d pure' := by
    refine DirectSum.linearMap_ext ℚ fun m => LinearMap.ext fun γ => ?_
    simp only [LinearMap.comp_apply]
    rw [qrrFlowGRRPush_lof, qrrFlowGRRPull_lof, qrrFlowGRRPull_lof, qrrFlowGRRPush_lof]
    exact congrArg _ (LinearMap.congr_fun (chowProperPushforward_flatPullback_of_isTwoCartesian
      hX hY hZ hW right hr bottom flat d pure top flat' pure' left hl sq m) γ)
  exact LinearMap.congr_fun h x

include sq in
/-- Flat pullbacks around a Cartesian square agree. -/
theorem qrrFlowGRRPull_pull {d e : ℕ} (flat : IsFlatMorphismDMStacks bottom.left)
    (pure : IsPureRelativeDimensionDMStacks bottom.left d)
    (flat' : IsFlatMorphismDMStacks top.left) (pure' : IsPureRelativeDimensionDMStacks top.left d)
    (flatr : IsFlatMorphismDMStacks right.left)
    (purer : IsPureRelativeDimensionDMStacks right.left e)
    (flatl : IsFlatMorphismDMStacks left.left)
    (purel : IsPureRelativeDimensionDMStacks left.left e) (y : CH[Y]) :
    qrrFlowGRRPull hW hX top flat' d pure' (qrrFlowGRRPull hX hY right flatr e purer y) =
      qrrFlowGRRPull hW hZ left flatl e purel (qrrFlowGRRPull hZ hY bottom flat d pure y) := by
  obtain ⟨cell, -⟩ := sq.exists_lift_isEquivalence
  have h : qrrFlowGRRPull hW hX top flat' d pure' ∘ₗ qrrFlowGRRPull hX hY right flatr e purer =
      qrrFlowGRRPull hW hZ left flatl e purel ∘ₗ qrrFlowGRRPull hZ hY bottom flat d pure := by
    refine DirectSum.linearMap_ext ℚ fun m => LinearMap.ext fun γ => ?_
    simp only [LinearMap.comp_apply]
    rw [qrrFlowGRRPull_lof, qrrFlowGRRPull_lof, qrrFlowGRRPull_lof, qrrFlowGRRPull_lof,
      rationalChowFlatPullback_square_comm hW hX hZ hY top left right bottom cell d e flat' pure'
        flatr purer flatl purel flat pure m γ]
    exact directSum_of_rationalChowReindex _ _
  exact LinearMap.congr_fun h y

/-- Flat pullback takes powers of the first Chern class of a line bundle to those of the pulled back
line bundle. -/
theorem qrrFlowGRRPull_line (f : StackOver.Hom X Y) (flat : IsFlatMorphismDMStacks f.left) (d : ℕ)
    (pure : IsPureRelativeDimensionDMStacks f.left d)
    (L : SheafOfModules.{1} (structureSheaf Y.X.toSchPseudofunctor))
    (hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L)
    (hL' : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor)
      (rationalSectionPullbackTarget f.left hX.1 hY.1 L)) (k : ℕ) (y : CH[Y]) :
    qrrFlowGRRPull hX hY f flat d pure ((qrrFlowGRRLineTotal hY L hL ^ k) y) =
      (qrrFlowGRRLineTotal hX (rationalSectionPullbackTarget f.left hX.1 hY.1 L) hL' ^ k)
        (qrrFlowGRRPull hX hY f flat d pure y) := by
  have h : qrrFlowGRRPull hX hY f flat d pure ∘ₗ qrrFlowGRRLineTotal hY L hL =
      qrrFlowGRRLineTotal hX (rationalSectionPullbackTarget f.left hX.1 hY.1 L) hL' ∘ₗ
        qrrFlowGRRPull hX hY f flat d pure := by
    refine DirectSum.linearMap_ext ℚ fun m => LinearMap.ext fun γ => ?_
    simp only [LinearMap.comp_apply]
    rw [qrrFlowGRRLineTotal_lof, qrrFlowGRRPull_lof, qrrFlowGRRPull_lof, qrrFlowGRRLineTotal_lof]
    exact ((congrArg _ (firstChow_flatPullback hX hY f flat d pure L (hL := hL) m γ)).trans
      (directSum_lof_cast (A := fun d => rationalChowGroup X.X d) (by omega) _)).symm
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (ih _).trans (congrArg _ (LinearMap.congr_fun h y))

end HodgeAtoms
