module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.torsor_compat
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_flat_pullback_public.equivariantChowFlatPullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.cartesian_finite
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.torsor_comparison
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.cartesian_helpers
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.flat_stack_hom_descent
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_quotient_square
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {r : ℕ}

local notation "S" => Spec (CommRingCat.of k)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
set_option quotPrecheck false in
local notation "Q" W:max => stackActionQuotient Tgrp (W).stack (W).action
set_option quotPrecheck false in
local notation "qMap" W:max => stackActionQuotientForget Tgrp (W).stack (W).action

/-- The comparison of mixed tests lifts to the common stage by base change.
The lift preserves the flatness and relative dimension of the original test. -/
theorem flatTorsorComp_lift_exists (X : AffineEquivariantDMStack k r) (i : ℤ)
    (a : EdidinGrahamStablePair (K := k) r i X.toStackOver.chowDimension)
    (W : AffineEquivariantDMStack k r) (π : W.action.action ⟶ X.action.action)
    {Z : StackOver S} (e : StackOver.Hom (Q W) Z)
    (he : ∀ U : Scheme.{u}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence)
    (f : StackOver.Hom Z (a.mixed (qMap X)))
    (tri : Nonempty ((e.left ≫ f.left ≫ (a.toQuotient (qMap X)).left :
        (Q W).X.toSchPseudofunctor ⟶ (Q X).X.toSchPseudofunctor) ≅ equivariantQuotientMap W X π))
    (b : EdidinGrahamStablePair (K := k) r i X.toStackOver.chowDimension) (j : ℤ)
    (hbW0 : W.toStackOver.chowDimension - j < (b.codim : ℤ))
    (s : ℕ) (hf : IsFlatMorphismDMStacks f.left) (df : IsPureRelativeDimensionDMStacks f.left s) :
    let bW : EdidinGrahamStablePair (K := k) r j W.toStackOver.chowDimension :=
      ⟨b.codim, hbW0, b.pair, b.classifying, b.classifies⟩
    let P := bW.mixed (qMap W)
    let p : StackOver.Hom P Z := Over.homMk ((bW.toQuotient (qMap W)).left ≫ e.left)
      (by rw [Category.assoc, Over.w e, Over.w (bW.toQuotient (qMap W))])
    let m := stackActionMixedQuotientMapAlong Tgrp W.stack W.action b.classifying X.stack X.action π
    ∃ lift : StackOver.Hom P (a.common b (qMap X)),
      Nonempty ((show P.X.toSchPseudofunctor ⟶ (a.mixed (qMap X)).X.toSchPseudofunctor from
        p.left.vcomp f.left) ≅ lift.left.vcomp (a.commonFst b (qMap X)).left) ∧
      Nonempty ((show P.X.toSchPseudofunctor ⟶ (b.mixed (qMap X)).X.toSchPseudofunctor from
        lift.left.vcomp (a.commonSnd b (qMap X)).left) ≅ m.left) ∧
      IsFlatMorphismDMStacks lift.left ∧ IsPureRelativeDimensionDMStacks lift.left s := by
  intro bW P p m
  have hsq : IsTwoCartesian (bW.toQuotient (qMap W)).left m.left
      (equivariantQuotientMap W X π) (b.toQuotient (qMap X)).left :=
    mixedQuotientMap_isTwoCartesian W X π bW
  obtain ⟨τ⟩ := tri
  have h₁ := isTwoCartesian_of_iso_bottom τ.symm (isTwoCartesian_swap hsq)
  have h₂ := isTwoCartesian_postcomp_left_of_equiv (e := e.left)
    (bot' := f.left.vcomp (a.toQuotient (qMap X)).left) h₁ (fun V => he V.as) rfl
  have hc : IsTwoCartesian (a.commonFst b (qMap X)).left (a.commonSnd b (qMap X)).left
      (a.toQuotient (qMap X)).left (b.toQuotient (qMap X)).left :=
    stackTwoFibreProductCartesianCell_isTwoCartesian _ _
  obtain ⟨l, hl, ⟨el⟩⟩ := exists_isTwoCartesian_of_paste (isTwoCartesian_swap hc)
    (t := f.left) (Iso.refl _) h₂
  obtain ⟨lift, rfl⟩ := exists_stackOver_hom_of_iso l (a.commonSnd b (qMap X)) m el
  obtain ⟨θ, -⟩ := hl.exists_lift_isEquivalence
  exact ⟨lift, ⟨θ.symm⟩, ⟨el⟩, isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap hl) hf df⟩

end HodgeAtoms.Stack
