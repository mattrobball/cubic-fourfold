module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.line_classes
public import HodgeAtoms.Nodes.«def».scheme_grr.self_intersection
import HodgeAtoms.Nodes.«def».scheme_grr.character_iso
import HodgeAtoms.Nodes.«def».scheme_grr.self_intersection.commute
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Rank

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFree IsFiniteLocallyFreeOfRank)
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

variable (C : ChowSituation.{u}) {X : Scheme.{u}} (sX : X ⟶ C.S) [LocallyOfFiniteType sX]

/-- The first Chern class of a line bundle is the degree one part of its Chern character. -/
@[blueprint "scheme_grr.line_first_character"]
theorem lineCap_eq_chernCharacter (L : X.Modules) [IsFiniteLocallyFree.{u, u, u} L]
    [IsFiniteLocallyFreeOfRank.{u, u, u} L 1] :
    lineCap C sX L = rationalChowCap C (gysinSystemOfInvertible C) sX (1 : ℕ)
      (chernCharacterOfFiniteLocallyFree C sX L 1) := by
  rw [chernCharacter_line, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one]

/-- The first Chern class of a trivial line bundle is zero. -/
@[blueprint "scheme_grr.line_trivial"]
theorem lineCap_of_iso_unit (L : X.Modules) [IsFiniteLocallyFree.{u, u, u} L]
    [IsFiniteLocallyFreeOfRank.{u, u, u} L 1]
    (e : L ≅ (SheafOfModules.unit X.ringCatSheaf : X.Modules)) : lineCap C sX L = 0 := by
  have hr := Stacks.AlgebraicGeometry.SheafOfModules.isFiniteLocallyFreeOfRank_unit X
  have : IsFiniteLocallyFree.{u, u, u} (SheafOfModules.unit X.ringCatSheaf : X.Modules) :=
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ 1
  rw [lineCap_eq_chernCharacter, chernCharacter_iso C sX L _ e, chernCharacter_unit,
    ite_eq_right one_ne_zero]

/-- The first Chern class of a line bundle which is trivial on the source of a proper morphism
kills the image of the pushforward. -/
@[blueprint "scheme_grr.line_push_zero"]
theorem lineCap_comp_push {Z : Scheme.{u}} (sZ : Z ⟶ C.S) [LocallyOfFiniteType sZ] (f : Z ⟶ X)
    [IsProper f] (hf : f ≫ sX = sZ) (L : X.Modules) [IsFiniteLocallyFree.{u, u, u} L]
    [IsFiniteLocallyFreeOfRank.{u, u, u} L 1]
    (e : (Scheme.Modules.pullback f).obj L ≅
      (SheafOfModules.unit Z.ringCatSheaf : Z.Modules)) :
    lineCap C sX L ∘ₗ rationalProperChowPushforward C sZ sX (f := f) hf = 0 := by
  have hr := isFiniteLocallyFreeOfRank_pullback_obj f L 1
  have : IsFiniteLocallyFree.{u, u, u} ((Scheme.Modules.pullback f).obj L) :=
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ 1
  rw [lineCap_eq_chernCharacter, push_chernCharacter C sZ sX f hf L 1,
    ← lineCap_eq_chernCharacter, lineCap_of_iso_unit C sZ _ e, LinearMap.comp_zero]

/-- The Gysin map of a regular closed immersion kills the first Chern class of a line bundle which
is trivial over the immersion. -/
@[blueprint "scheme_grr.gysin_line_zero"]
theorem regularGysinAlong_comp_lineCap {Z V : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    {r : ℕ} (hreg : IsRegularClosedImmersionOfCodim i r) (g : V ⟶ X) [LocallyOfFiniteType g]
    (L : V.Modules) [IsFiniteLocallyFree.{u, u, u} L] [IsFiniteLocallyFreeOfRank.{u, u, u} L 1]
    (e : (Scheme.Modules.pullback (pullback.snd i g)).obj L ≅
      (SheafOfModules.unit (pullback i g).ringCatSheaf : (pullback i g).Modules)) :
    regularGysinAlong C sX i hreg g ∘ₗ lineCap C (g ≫ sX) L = 0 := by
  have hr := isFiniteLocallyFreeOfRank_pullback_obj (pullback.snd i g) L 1
  have : IsFiniteLocallyFree.{u, u, u} ((Scheme.Modules.pullback (pullback.snd i g)).obj L) :=
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ 1
  rw [lineCap_eq_chernCharacter, regularGysinAlong_chernCharacter C sX i hreg g L 1,
    ← lineCap_eq_chernCharacter, lineCap_of_iso_unit C _ _ e, LinearMap.zero_comp]

end HodgeAtoms.SchemeGRR
