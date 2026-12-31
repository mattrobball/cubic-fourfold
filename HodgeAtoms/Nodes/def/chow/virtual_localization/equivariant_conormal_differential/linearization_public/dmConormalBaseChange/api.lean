module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalBaseChange
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalBaseChange

/-! # The linearization of the conormal module in terms of the two base-change maps -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

variable {S : Scheme.{u}} {G : Over S} [GrpObj G]
  {F X : StackInGroupoids.{u}}
  {toBaseF : StackInGroupoids.Hom F (schemeStack S)}
  {toBaseX : StackInGroupoids.Hom X (schemeStack S)}
  {i : StackInGroupoids.Hom F X}
  {actionF : DmStackGroupAction (G := G) F toBaseF}
  {actionX : DmStackGroupAction (G := G) X toBaseX}

local notation "pr" => groupSchemeActionProjectionPseudofunctor (S := S) G

/-- The linearization of the conormal module carries the base-change map of the action square to that
of the projection square, and its inverse goes the other way. -/
theorem equivariantConormalLin_comp_baseChange [Flat G.hom]
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hProdF : IsDeligneMumford (groupSchemeActionProduct G ⟨F, toBaseF⟩).X)
    (hProdX : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBaseX⟩).X)
    (e : EquivariantDmStackMorphism F X toBaseF toBaseX i actionF actionX)
    (hi : IsClosedImmersion i) :
    (equivariantConormalLin hF hX hProdF hProdX e hi).hom ≫
        dmConormalBaseChange hF hX hProdF hProdX i actionX.smul actionF.smul
          e.onProduct (eqToIso e.smul_hom) =
      dmConormalBaseChange hF hX hProdF hProdX i (pr ⟨X, toBaseX⟩) (pr ⟨F, toBaseF⟩)
        e.onProduct (eqToIso e.onProduct_snd.symm) ∧
    (equivariantConormalLin hF hX hProdF hProdX e hi).inv ≫
        dmConormalBaseChange hF hX hProdF hProdX i (pr ⟨X, toBaseX⟩) (pr ⟨F, toBaseF⟩)
          e.onProduct (eqToIso e.onProduct_snd.symm) =
      dmConormalBaseChange hF hX hProdF hProdX i actionX.smul actionF.smul
        e.onProduct (eqToIso e.smul_hom) := by
  have h₁ : ∀ {A B C : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing (groupSchemeActionProduct G ⟨F, toBaseF⟩).X.toSchPseudofunctor))}
      (a : A ≅ C) (b : B ≅ C), (a ≪≫ b.symm).hom ≫ b.hom = a.hom ∧
        (a ≪≫ b.symm).inv ≫ a.hom = b.hom := fun a b => by simp
  unfold equivariantConormalLin
  exact h₁ _ _

end HodgeAtoms
