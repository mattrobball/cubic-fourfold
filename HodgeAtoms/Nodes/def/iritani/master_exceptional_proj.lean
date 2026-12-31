module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.Transform.Defs

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry BigOperators

namespace HodgeAtoms

set_option quotPrecheck false

local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "D[" X "," I "]" =>
  Over.mk ((I).exceptionalDivisor.subschemeι ≫ (Bl[X,I]).hom)

/-- The projection morphism `π : D → Z` from the exceptional divisor to the blowup center,
as a morphism over an arbitrary base scheme `B`. -/
def masterExceptionalProj {B : Scheme} (X : Over B) (I : X.left.IdealSheafData) :
    D[X,I] ⟶ Z[X,I] :=
  Over.homMk (((I).comapIso (I).blowUpπ).hom ≫ pullback.snd (I).blowUpπ (I).subschemeι) (by
    change (((I).comapIso (I).blowUpπ).hom ≫ pullback.snd (I).blowUpπ (I).subschemeι) ≫
        (I.subschemeι ≫ X.hom) =
      I.exceptionalDivisor.subschemeι ≫ (I.blowUpπ ≫ X.hom)
    rw [← Category.assoc, Category.assoc ((I).comapIso (I).blowUpπ).hom,
      ← pullback.condition, ← Category.assoc]
    have hcomp : ((I).comapIso (I).blowUpπ).hom ≫ pullback.fst (I).blowUpπ (I).subschemeι =
        (I.comap I.blowUpπ).subschemeι :=
      Scheme.IdealSheafData.comapIso_hom_fst I I.blowUpπ
    change (((I).comapIso (I).blowUpπ).hom ≫ pullback.fst (I).blowUpπ (I).subschemeι) ≫
        I.blowUpπ ≫ X.hom = (I.comap I.blowUpπ).subschemeι ≫ I.blowUpπ ≫ X.hom
    rw [hcomp])

end HodgeAtoms
