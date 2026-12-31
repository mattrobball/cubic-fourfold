module

public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_character_affine_line
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.action
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.discreteCat
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_character_affine_line
import HodgeAtoms.Nodes.«def».chow.scheme_action_equivariant_chow_stack.api
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle_torus
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.locallyDiscrete_pseudofunctor_ext
import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- Precomposition with the identity functor does not change a pseudofunctor. -/
theorem toPseudofunctor_id_comp_eq {C : Type*} [Category C]
    (F : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1}) :
    ((𝟭 C).toPseudofunctor).comp F = F := by
  refine HodgeAtoms.locallyDiscrete_pseudofunctor_ext (funext fun _ => rfl)
    (fun _ => HEq.rfl)
    (fun a => heq_of_eq (congrArg Iso.hom
      (Pseudofunctor.toPseudofunctor_id_comp_mapId _ a)))
    (fun f g => heq_of_eq (congrArg Iso.hom
      (Pseudofunctor.toPseudofunctor_id_comp_mapComp _ f g)))

/-- The action pseudofunctor of the character affine line stack is the
scheme-action-points pseudofunctor for the character action. -/
theorem equivariantChowCharacterAffineLine_action_action
    (χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) :
    letI := characterAct ((splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm) χ
    (equivariantChowCharacterAffineLine (k := k) χ).action.action =
      (schemeActionPoints (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r)))
        (Over.mk ((AffineSpace (ULift (Fin 1)) (Spec (CommRingCat.of k))) ↘
          (Spec (CommRingCat.of k)))) ⋙ discreteCat.{u, u + 1}).toPseudofunctor' := by
  letI := characterAct ((splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm) χ
  letI := splitTorus_isAffineHom (K := k) r
  letI := splitTorus_flat (K := k) r
  letI := splitTorus_locallyOfFinitePresentation (K := k) r
  letI : IsSeparated (Over.mk ((AffineSpace (ULift (Fin 1)) (Spec (CommRingCat.of k))) ↘
      (Spec (CommRingCat.of k)))).hom :=
    inferInstanceAs (IsSeparated ((AffineSpace (ULift (Fin 1)) (Spec (CommRingCat.of k))) ↘
      (Spec (CommRingCat.of k))))
  letI : LocallyOfFiniteType (Over.mk ((AffineSpace (ULift (Fin 1)) (Spec (CommRingCat.of k))) ↘
      (Spec (CommRingCat.of k)))).hom :=
    inferInstanceAs (LocallyOfFiniteType ((AffineSpace (ULift (Fin 1)) (Spec (CommRingCat.of k))) ↘
      (Spec (CommRingCat.of k))))
  letI : QuasiCompact (Over.mk ((AffineSpace (ULift (Fin 1)) (Spec (CommRingCat.of k))) ↘
      (Spec (CommRingCat.of k)))).hom :=
    inferInstanceAs (QuasiCompact ((AffineSpace (ULift (Fin 1)) (Spec (CommRingCat.of k))) ↘
      (Spec (CommRingCat.of k))))
  have hdef : equivariantChowCharacterAffineLine (k := k) χ =
      schemeActionEquivariantChowStack (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r)))
        (Over.mk ((AffineSpace (ULift (Fin 1)) (Spec (CommRingCat.of k))) ↘
          (Spec (CommRingCat.of k)))) (𝟙 _) := rfl
  rw [hdef, schemeActionEquivariantChowStack_action_action]
  simp
  rw [Grothendieck.map_id_eq]
  exact toPseudofunctor_id_comp_eq _

end HodgeAtoms.Stack
