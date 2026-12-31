module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_character_affine_line.api
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_trivial_point
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle_torus
import HodgeAtoms.Nodes.«def».chow.torus_character_line.action
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.character_twist
import StacksFrontier.AlgebraicGeometry.Quot.LinearEquationsRepresentableScheme
import Mathlib.AlgebraicGeometry.AffineSpace

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "S" => Spec (CommRingCat.of k)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- The zero section of the character affine line, as an equivariant map from the
equivariant point, with composite to the point isomorphic to the identity. -/
theorem equivariantChowCharacterAffineLine_zero_exists
    (χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) :
    ∃ z : (equivariantChowPoint (k := k) r).action.action ⟶
        (equivariantChowCharacterAffineLine (k := k) χ).action.action,
      Nonempty (z ≫ equivariantChowToPoint (equivariantChowCharacterAffineLine (k := k) χ) ≅
        𝟙 (equivariantChowPoint (k := k) r).action.action) := by
  letI : ModObj (Tgrp).X (Over.mk (𝟙 S)) := ModObj.trivialAction _ _
  letI : ModObj (Tgrp).X (Over.mk ((AffineSpace (ULift (Fin 1)) S) ↘ S)) :=
    characterAct ((splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm) χ
  let z0 : Over.mk (𝟙 S) ⟶ Over.mk ((AffineSpace (ULift (Fin 1)) S) ↘ S) :=
    Over.homMk (Stacks.AlgebraicGeometry.zeroSec S 1) (by
      simp [Stacks.AlgebraicGeometry.zeroSec])
  have hz0coord : z0.left.appTop (AffineSpace.coord S ⟨0⟩) = 0 := by
    simp [z0, Stacks.AlgebraicGeometry.zeroSec]
  letI : IsModHom (Tgrp).X z0 := ⟨by
    apply Over.OverMorphism.ext
    have key : ∀ i : ULift (Fin 1),
        AffineSpace.homOverEquiv S
            ⟨((@CategoryTheory.ModObj.smul (Over S) _ _ (Over S) _ _ (Tgrp).X _ (Over.mk (𝟙 S)) (ModObj.trivialAction _ _)) ≫ z0).left, ⟨((@CategoryTheory.ModObj.smul (Over S) _ _ (Over S) _ _ (Tgrp).X _ (Over.mk (𝟙 S)) (ModObj.trivialAction _ _)) ≫ z0).w⟩⟩ i =
          AffineSpace.homOverEquiv S
            ⟨(CategoryTheory.MonoidalCategory.MonoidalLeftActionStruct.actionHomRight (Tgrp).X z0 ≫
              γ[(Over.mk ((AffineSpace (ULift (Fin 1)) S) ↘ S))]).left,
              ⟨(CategoryTheory.MonoidalCategory.MonoidalLeftActionStruct.actionHomRight (Tgrp).X z0 ≫
                γ[(Over.mk ((AffineSpace (ULift (Fin 1)) S) ↘ S))]).w⟩⟩ i := by
      intro i
      obtain rfl : i = ⟨0⟩ := Subsingleton.elim _ _
      have hγ : (Over.Hom.left (@CategoryTheory.ModObj.smul (Over S) _ _ (Over S) _ _
          (Tgrp).X _ (Over.mk ((AffineSpace (ULift (Fin 1)) S) ↘ S))
          (characterAct ((splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm) χ))).appTop
            (AffineSpace.coord S ⟨0⟩) =
          (charUnit ((splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm) χ
            (SemiCartesianMonoidalCategory.fst (Tgrp).X
              (Over.mk ((AffineSpace (ULift (Fin 1)) S) ↘ S)))).val *
            (SemiCartesianMonoidalCategory.snd (Tgrp).X
              (Over.mk ((AffineSpace (ULift (Fin 1)) S) ↘ S))).left.appTop
              (AffineSpace.coord S ⟨0⟩) := by
        have h := characterAct_coord ((splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm) χ
          (SemiCartesianMonoidalCategory.fst (Tgrp).X
            (Over.mk ((AffineSpace (ULift (Fin 1)) S) ↘ S)))
          (SemiCartesianMonoidalCategory.snd (Tgrp).X
            (Over.mk ((AffineSpace (ULift (Fin 1)) S) ↘ S)))
        rw [CartesianMonoidalCategory.lift_fst_snd, Category.id_comp] at h
        simp only [AffineSpace.homOverEquiv_apply] at h
        exact h
      have h2 : (CategoryTheory.MonoidalCategory.MonoidalLeftActionStruct.actionHomRight (Tgrp).X z0).left.appTop
          ((SemiCartesianMonoidalCategory.snd (Tgrp).X
            (Over.mk ((AffineSpace (ULift (Fin 1)) S) ↘ S))).left.appTop
            (AffineSpace.coord S ⟨0⟩)) = 0 := by
        rw [← HodgeAtoms.schemeAppTopCompApply]
        have hcomp : (CategoryTheory.MonoidalCategory.MonoidalLeftActionStruct.actionHomRight
              (Tgrp).X z0).left ≫
              (SemiCartesianMonoidalCategory.snd (Tgrp).X
                (Over.mk ((AffineSpace (ULift (Fin 1)) S) ↘ S))).left =
            (SemiCartesianMonoidalCategory.snd (Tgrp).X (Over.mk (𝟙 S))).left ≫ z0.left :=
          CategoryTheory.Over.tensorHom_left_snd (Tgrp).X.hom
            ((AffineSpace (ULift (Fin 1)) S) ↘ S) (𝟙 (Tgrp).X) z0
        rw [hcomp, HodgeAtoms.schemeAppTopCompApply, hz0coord, map_zero]
      have hL : AffineSpace.homOverEquiv S
            ⟨((@CategoryTheory.ModObj.smul (Over S) _ _ (Over S) _ _ (Tgrp).X _ (Over.mk (𝟙 S)) (ModObj.trivialAction _ _)) ≫ z0).left, ⟨((@CategoryTheory.ModObj.smul (Over S) _ _ (Over S) _ _ (Tgrp).X _ (Over.mk (𝟙 S)) (ModObj.trivialAction _ _)) ≫ z0).w⟩⟩ ⟨0⟩ = 0 := by
        simp only [AffineSpace.homOverEquiv_apply, Over.comp_left,
          HodgeAtoms.schemeAppTopCompApply, hz0coord, map_zero]
      have hR : AffineSpace.homOverEquiv S
            ⟨(CategoryTheory.MonoidalCategory.MonoidalLeftActionStruct.actionHomRight
                (Tgrp).X z0 ≫ γ[(Over.mk ((AffineSpace (ULift (Fin 1)) S) ↘ S))]).left,
              ⟨(CategoryTheory.MonoidalCategory.MonoidalLeftActionStruct.actionHomRight
                (Tgrp).X z0 ≫ γ[(Over.mk ((AffineSpace (ULift (Fin 1)) S) ↘ S))]).w⟩⟩ ⟨0⟩ = 0 := by
        simp only [AffineSpace.homOverEquiv_apply, Over.comp_left,
          HodgeAtoms.schemeAppTopCompApply, hγ, map_mul, h2, mul_zero]
      rw [hL, hR]
    exact congrArg Subtype.val ((AffineSpace.homOverEquiv S).injective (funext key))⟩
  have hPt : (equivariantChowPoint (k := k) r).action.action =
      (schemeActionPoints Tgrp (Over.mk (𝟙 S)) ⋙ discreteCat.{u, u + 1}).toPseudofunctor' :=
    (Classical.choose_spec (equivariantChowPoint_exists (k := k) r)).2.1
  have hA1 := equivariantChowCharacterAffineLine_action_action (k := k) χ
  refine ⟨Eq.mpr ?_ (schemeActionMapStrongTrans Tgrp z0), ?_⟩
  · rw [hPt, hA1]
  · obtain ⟨f₀, hf₀⟩ := (Classical.choose_spec
      (equivariantChowPoint_exists (k := k) r)).2.2 (equivariantChowPoint (k := k) r)
    exact ⟨(hf₀ _).some.symm ≪≫ (hf₀ _).some⟩

end HodgeAtoms.Stack

