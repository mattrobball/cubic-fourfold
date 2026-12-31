module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.torus_character_line
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_character_affine_line
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
import all HodgeAtoms.Nodes.«def».chow.torus_character_line
import HodgeAtoms.Nodes.«def».chow.torus_character_line.line
import HodgeAtoms.Nodes.«def».chow.torus_character_line.quotient_elements
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_character_affine_line.api
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle_torus
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.torsorTotalSpace

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "S" => Spec (CommRingCat.of k)

/-- The total category of the quotient of the character affine line is equivalent to the
category of sections of the character line over the classifying stack. -/
theorem torusCharacterLine_quotient_elements
    (χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) :
    let split := (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm
    let A1 := equivariantChowCharacterAffineLine (k := k) χ
    let Sec := (torusCharacterLine split χ).carrier.val.presheaf ⋙ forget AddCommGrpCat
    ∃ e : (stackActionQuotient (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) A1.stack
A1.action).X.toSchPseudofunctor.CoGrothendieckᵒᵖ ≌
        Sec.Elements,
      e.functor ⋙ Functor.Elements.π Sec =
        (Pseudofunctor.CoGrothendieck.map (stackActionQuotientForget
          (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) A1.stack
A1.action).left).op := by
  intro split A1 Sec
  letI := characterAct split χ
  letI := splitTorus_isAffineHom (K := k) r
  letI := splitTorus_flat (K := k) r
  letI := splitTorus_locallyOfFinitePresentation (K := k) r
  obtain ⟨ε, hε, hnat⟩ := characterLineModule_sections_equiv split χ
  have hA : A1.action.action =
      (schemeActionPoints (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))
        (Over.mk ((AffineSpace (ULift (Fin 1)) S) ↘ S)) ⋙
          discreteCat.{u, u + 1}).toPseudofunctor' :=
    equivariantChowCharacterAffineLine_action_action χ
  exact exists_quotient_elements_equivalence
    (Tgrp := TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))
    (P := Over.mk ((AffineSpace (ULift (Fin 1)) S) ↘ S))
    A1.stack A1.action hA Sec ε hε hnat

end HodgeAtoms.Stack
