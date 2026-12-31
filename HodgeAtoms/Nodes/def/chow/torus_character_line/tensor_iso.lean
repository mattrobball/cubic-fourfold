module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.torus_character_line
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.«def».chow.torus_character_line.cocycle_tensor
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_scheme_point
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api

/-! # Character lines and tensor products -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti TauCeti.AlgebraicGeometry MonoidalCategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {S : Scheme.{u}} {σ : Type u} [Finite σ] {Tgrp : Grp (Over S)}
variable [IsAffineHom Tgrp.X.hom] [Flat Tgrp.X.hom] [LocallyOfFinitePresentation Tgrp.X.hom]

local notation "T" => Grp.X Tgrp
local notation "BT" => quotientStackOver T (Over.mk (𝟙 S))
local notation "BG" => quotientSlice T (Over.mk (𝟙 S))
local notation "Ω" => sliceExtensionTotalComparison (quotientSlice T (Over.mk (𝟙 S)))

/-- At every test object of BT the tensor product of two character lines is the character line
of the sum. -/
theorem torusCharacterLine_pullback_tensor_iso (split : Tgrp ≅ splitTorusOver S σ)
    (χ ψ : σ →₀ ℤ) (y : (sliceExtension BG).CoGrothendieck) :
    Nonempty ((torusCharacterLine split χ).pullback y ⊗ (torusCharacterLine split ψ).pullback y ≅
      (torusCharacterLine split (χ + ψ)).pullback y) := by
  obtain ⟨D₁, ⟨e₁⟩⟩ := torusCharacterLine_cocycleLine split χ y
  obtain ⟨D₂, ⟨e₂⟩⟩ := torusCharacterLine_cocycleLine split ψ y
  obtain ⟨D₃, ⟨e₃⟩⟩ := torusCharacterLine_cocycleLine split (χ + ψ) y
  let P : QuotientStackObj T (Over.mk (𝟙 S)) ((Ω).obj y).base := ((Ω).obj y).fiber
  letI : ModObj T P.E := P.act
  letI : IsFppfGTorsor (G := T) P.π := P.isTorsor
  obtain ⟨e⟩ := torsorCocycleLine_tensor_iso P.π ((sliceExtensionTotalComparisonProjection BG).app y)
    split χ ψ D₁ D₂ D₃
  exact ⟨ObjectProperty.isoMk _ (tensorIso e₁ e₂ ≪≫ e ≪≫ e₃.symm)⟩

/-- On a scheme stack over BT the tensor product of the pullbacks of two character lines is the
pullback of the character line of the sum. -/
theorem torusCharacterLine_scheme_tensor_carrierIso (split : Tgrp ≅ splitTorusOver S σ)
    (χ ψ : σ →₀ ℤ) {B : Scheme.{u}} (c : StackInGroupoids.Hom (schemeStack B) (BT).X) :
    Nonempty ((stackFiniteLocallyFree_tensor
        (stackFiniteLocallyFree_pullback c (torusCharacterLine split χ))
        (stackFiniteLocallyFree_pullback c (torusCharacterLine split ψ))).carrier ≅
      (stackFiniteLocallyFree_pullback c (torusCharacterLine split (χ + ψ))).carrier) := by
  let z : (schemeStack B).toSchPseudofunctor.CoGrothendieck :=
    ⟨B, show ULift.{u + 1} (Discrete (B ⟶ B)) from ⟨⟨𝟙 B⟩⟩⟩
  have h : ∀ χ' : σ →₀ ℤ,
      (stackFiniteLocallyFree_pullback c (torusCharacterLine split χ')).pullback z =
        (torusCharacterLine split χ').pullback ((Pseudofunctor.CoGrothendieck.map c).obj z) :=
    fun χ' => by rw [stackFiniteLocallyFree_pullback_pullback]
  obtain ⟨e⟩ := torusCharacterLine_pullback_tensor_iso split χ ψ
    ((Pseudofunctor.CoGrothendieck.map c).obj z)
  exact schemeStack_carrierIso_of_identity _ _
    (tensorIso (eqToIso (h χ)) (eqToIso (h ψ)) ≪≫ e ≪≫ eqToIso (h (χ + ψ)).symm)

end HodgeAtoms.Stack
