module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetModObj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "tr" =>
  ((TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
      (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ))) ≫
    (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
      (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
        (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom))).hom.hom

/-- An equivariant map stays equivariant when both actions of the rank-one torus are transported
to the copy of the torus used for equivariant Gromov-Witten theory. -/
@[blueprint "lifted_torus_action_equivariant_map"]
theorem liftedTorusAction_isModHom {W V : Over S} (aW : ModObj (T).X W) (aV : ModObj (T).X V)
    (f : W ⟶ V) (hf : IsModHom (T).X f) :
    letI : ModObj (T').X W := Mod.scalarRestriction tr W
    letI : ModObj (T').X V := Mod.scalarRestriction tr V
    IsModHom (T').X f := by
  letI : ModObj (T').X W := Mod.scalarRestriction tr W
  letI : ModObj (T').X V := Mod.scalarRestriction tr V
  have h : aW.smul ≫ f = ((T).X ◁ f) ≫ aV.smul := hf.smul_hom
  refine ⟨?_⟩
  change ((tr ▷ W) ≫ aW.smul) ≫ f = ((T').X ◁ f) ≫ (tr ▷ V) ≫ aV.smul
  rw [Category.assoc, h, whisker_exchange_assoc]

/-- The transported algebraic action and the original action of `ℂˣ` agree on complex points. -/
@[blueprint "lifted_torus_action_coordinates"]
theorem liftedTorusAction_coordinates {V : Over S} (aV : ModObj (T).X V) :
    letI : ModObj (T').X V := Mod.scalarRestriction tr V
    letI : MulAction ℂˣ (ComplexPoint V) :=
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint V) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : MulAction (𝟙_ (Over S) ⟶ (T').X) (ComplexPoint V) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    ∀ (h : 𝟙_ (Over S) ⟶ (T').X) (x : ComplexPoint V),
      (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
        (ClosedPointAction.baseIso.hom ≫ h) ⟨0⟩) • x = h • x := by
  intro h x
  letI : ModObj (T').X V := Mod.scalarRestriction tr V
  letI : MulAction (𝟙_ (Over S) ⟶ (T').X) (ComplexPoint V) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let character := TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
    (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ))
  let psi := (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
    (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)
  let cocharacter := TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1) psi
  let q : 𝟙_ (Over S) ⟶ (T).X := h ≫ character.hom.hom ≫ cocharacter.hom.hom
  have hcoord : TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := Fin 1)
      (ClosedPointAction.baseIso.hom ≫ q) 0 =
      TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
        (ClosedPointAction.baseIso.hom ≫ h) ⟨0⟩ := by
    change TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := Fin 1)
      ((ClosedPointAction.baseIso.hom ≫ h ≫ character.hom.hom) ≫ cocharacter.hom.hom) 0 = _
    dsimp only [character, cocharacter]
    rw [TauCeti.SplitTorus.schemePointsMulEquiv_cocharacterGroupSchemeMap]
    rw [← Category.assoc (ClosedPointAction.baseIso.hom) h,
      TauCeti.SplitTorus.multiplicativeGroupSchemePointsMulEquiv_characterGroupSchemeMap]
    simp [psi, TauCeti.SplitTorus.cocharEquiv_apply]
  have hq : ClosedPointAction.pointsEquiv.symm
      (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
        (ClosedPointAction.baseIso.hom ≫ h) ⟨0⟩) = q := by
    apply (cancel_epi (ClosedPointAction.baseIso (R := ℂ)).hom).mp
    apply (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := Fin 1)).injective
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp only [ClosedPointAction.schemePointsMulEquiv_baseIso_pointsEquiv_symm]
    exact hcoord.symm
  have ha : letI : ModObj (T).X V := aV
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint V) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      q • x = h • x := by
    change lift q x ≫ (letI : ModObj (T).X V := aV
      ModObj.smul (M := (T).X) (X := V)) = lift h x ≫ ((character ≫ cocharacter).hom.hom ▷
        V ≫
        (letI : ModObj (T).X V := aV; ModObj.smul (M := (T).X) (X := V)))
    simp only [Category.assoc, lift_whiskerRight_assoc]
    rfl
  change (letI : ModObj (T).X V := aV
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint V) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    (ClosedPointAction.pointsEquiv.symm
      (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
        (ClosedPointAction.baseIso.hom ≫ h) ⟨0⟩)) • x) = h • x
  rw [hq]
  exact ha

end HodgeAtoms
