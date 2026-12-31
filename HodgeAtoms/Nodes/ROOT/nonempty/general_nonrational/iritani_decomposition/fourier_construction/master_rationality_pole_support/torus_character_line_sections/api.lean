module

public import HodgeAtoms.Nodes.«def».chow.torus_character_line
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.torsorTotalSpace
import all HodgeAtoms.Nodes.«def».chow.torus_character_line
import HodgeAtoms.Nodes.«def».chow.torus_character_line.line

/-! # Equivariant-map description of sections of `torusCharacterLine` -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {S : Scheme.{u}} {σ : Type u} [Finite σ] {Tgrp : Grp (Over S)}
variable [IsAffineHom Tgrp.X.hom] [Flat Tgrp.X.hom] [LocallyOfFinitePresentation Tgrp.X.hom]

local notation "T" => Grp.X Tgrp
local notation "A1" => Over.mk ((AffineSpace (ULift (Fin 1)) S) ↘ S)
local notation "BG" => quotientSlice (Grp.X Tgrp) (Over.mk (𝟙 S))
local notation "Ω" => sliceExtensionTotalComparison (quotientSlice (Grp.X Tgrp) (Over.mk (𝟙 S)))

/-- The sections of `torusCharacterLine split χ` over every test object of `BT` naturally
identify with the `T`-equivariant maps from the torsor of that test object to the affine line
with the `χ`-action. -/
theorem torusCharacterLine_sections_equiv (split : Tgrp ≅ splitTorusOver S σ) (χ : σ →₀ ℤ) :
    letI := characterAct split χ
    let Sec := (torusCharacterLine split χ).carrier.val.presheaf ⋙ forget AddCommGrpCat
    ∃ ε : ∀ y : (sliceExtension BG).CoGrothendieck, Sec.obj (op y) →
        ((torsorTotalSpace Tgrp).obj ((Ω).obj y) ⟶
          ({ X := A1, mod := inferInstance } : Mod (Over S) T)),
      (∀ y, Function.Bijective (ε y)) ∧
      ∀ {y' y : (sliceExtension BG).CoGrothendieck} (f : y' ⟶ y) (s : Sec.obj (op y)),
        ε y' (Sec.map f.op s) = (torsorTotalSpace Tgrp).map ((Ω).map f) ≫ ε y s :=
  characterLineModule_sections_equiv split χ

end HodgeAtoms.Stack
