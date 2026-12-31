module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetModObj

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- An action of the rank-one torus indexed by `Fin 1`, read as an action of the same torus
indexed by `ULift (Fin 1)`, along the identification of the two index sets. -/
@[blueprint "lifted_torus_action"]
def liftedTorusModObj (Y : Over S) [ModObj (T).X Y] : ModObj (T').X Y :=
  let character := TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
    (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ))
  let cocharacter := TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
    (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
      (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)
  let transport : T' ⟶ T := character ≫ cocharacter
  Mod.scalarRestriction transport.hom.hom Y

end HodgeAtoms
