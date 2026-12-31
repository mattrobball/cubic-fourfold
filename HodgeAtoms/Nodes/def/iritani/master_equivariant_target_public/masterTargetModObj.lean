module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Models
public import TauCeti.CategoryTheory.Discrete.Basic

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "W[" X "," I "]" => masterBlowup X I

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]


variable {X I}
  (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

/-- The lifted algebraic torus action on the master blowup `W = Bl_{Z × {0}}(X × ℙ¹)`,
transported from the torus `T` indexed by `Fin 1` to the lifted torus `T'` indexed by
`ULift (Fin 1)`. The degeneration geometry `g` (with the scaling model
`projectiveLineChartAction` at `Fin 1`, the standard scaling `a·[u:v] = [u:a v]`)
supplies the lifted action `g.action` on `W`, equivariant for the blowdown. The transport
homomorphism `T' → T` is the character of `Finsupp.single ⟨0⟩ 1` (exponent `+1` at the
sole lifted index) followed by the cocharacter given by evaluation at `0 : Fin 1`; this is
the canonical identification of `⟨0⟩ : ULift (Fin 1)` with `0 : Fin 1`. -/
abbrev masterTargetModObj : ModObj (T').X (masterEquivariantTarget X I).over :=
  letI : ModObj (T).X W[X.over,I] := g.action
  let character := TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
    (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ))
  let cocharacter := TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
    (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
      (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)
  let transport : T' ⟶ T := character ≫ cocharacter
  show ModObj (T').X W[X.over,I] from
    Mod.scalarRestriction transport.hom.hom W[X.over,I]




end HodgeAtoms
