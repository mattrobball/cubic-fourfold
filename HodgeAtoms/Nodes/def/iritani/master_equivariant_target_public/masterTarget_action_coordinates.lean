module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetModObj
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api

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

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]


variable {X I}
  (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)




/-- The analytic and algebraic torus actions on the master blowup agree on complex points. -/
@[blueprint "master_target_action_coordinates"]
theorem masterTarget_action_coordinates :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI : MulAction (𝟙_ (Over S) ⟶ (T').X)
        (ComplexPoint (masterEquivariantTarget X I).over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    ∀ (h : 𝟙_ (Over S) ⟶ (T').X) (x : ComplexPoint (masterEquivariantTarget X I).over),
      (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
        (ClosedPointAction.baseIso.hom ≫ h) ⟨0⟩) • x = h • x := by
  intro h x
  letI : ModObj (T').X (masterEquivariantTarget X I).over := masterTargetModObj g
  letI : MulAction (𝟙_ (Over S) ⟶ (T').X) (ComplexPoint (masterEquivariantTarget X I).over) :=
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
  have ha : letI : ModObj (T).X (masterEquivariantTarget X I).over := g.action
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint (masterEquivariantTarget X I).over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      q • x = h • x := by
    change lift q x ≫ (letI : ModObj (T).X (masterEquivariantTarget X I).over := g.action
      ModObj.smul (M := (T).X) (X := (masterEquivariantTarget X I).over)) = lift h x ≫ ((character ≫ cocharacter).hom.hom ▷
        (masterEquivariantTarget X I).over ≫
        (letI : ModObj (T).X (masterEquivariantTarget X I).over := g.action; ModObj.smul (M := (T).X) (X := (masterEquivariantTarget X I).over)))
    simp only [Category.assoc, lift_whiskerRight_assoc]
    rfl
  change (letI : ModObj (T).X (masterEquivariantTarget X I).over := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint (masterEquivariantTarget X I).over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    (ClosedPointAction.pointsEquiv.symm
      (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
        (ClosedPointAction.baseIso.hom ≫ h) ⟨0⟩)) • x) = h • x
  rw [hq]
  exact ha

end HodgeAtoms
