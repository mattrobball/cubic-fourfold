module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmEtaleDiagonalHomologyIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.diagonal_square_cells

/-!
# The square of relative diagonals given by a square of stacks
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option hygiene false in
set_option quotPrecheck false in
local notation "StackDiagonal" p:max => relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) p
set_option hygiene false in
set_option quotPrecheck false in
local notation "Fst" q:max => TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q
set_option hygiene false in
set_option quotPrecheck false in
local notation "Snd" q:max => TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q

set_option hygiene false in
set_option quotPrecheck false in
/-- The universal data of the diagonal. -/
local notation "DiagonalData" W:max V:max q:max =>
  (twoFibreProduct_universal.{u, u + 1, u, u + 1} (C := Scheme.{u})
    (F := StackInGroupoids.toSchPseudofunctor W) (G := StackInGroupoids.toSchPseudofunctor V)
    (H := StackInGroupoids.toSchPseudofunctor W) q q (StackInGroupoids.toSchPseudofunctor W)).1
      (𝟙 (StackInGroupoids.toSchPseudofunctor W)) (𝟙 (StackInGroupoids.toSchPseudofunctor W))
        (Iso.refl (𝟙 (StackInGroupoids.toSchPseudofunctor W) ≫ q))

set_option hygiene false in
set_option quotPrecheck false in
/-- The 2-cell of the diagonal with the first projection. -/
local notation "CellFst" W:max V:max q:max => Exists.choose (Exists.choose_spec (DiagonalData W V q))

set_option hygiene false in
set_option quotPrecheck false in
/-- The 2-cell of the diagonal with the second projection. -/
local notation "CellSnd" W:max V:max q:max =>
  Exists.choose (Exists.choose_spec (Exists.choose_spec (DiagonalData W V q)))

variable {W₁ V₁ W₂ V₂ : StackInGroupoids.{u}}

/-- The equation of the two projections of the relative diagonal. -/
private theorem diagonalData_eq (q₁ : W₁.toSchPseudofunctor ⟶ V₁.toSchPseudofunctor) :
    (CellFst W₁ V₁ q₁).hom ▷ q₁ =
      (α_ (StackDiagonal q₁) (Fst q₁) q₁).hom ≫ (StackDiagonal q₁) ◁ (twoFibreProductComm.{u, u + 1} q₁ q₁).hom ≫
        (α_ (StackDiagonal q₁) (Snd q₁) q₁).inv ≫ (CellSnd W₁ V₁ q₁).hom ▷ q₁ :=
  (Category.comp_id _).symm.trans (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (DiagonalData W₁ V₁ q₁))))

/-- A 2-commutative square of stacks induces a map of the self fibre products, with its cells to the two
projections, and a cell comparing the two relative diagonals. -/
theorem exists_relativeDiagonalSquare (q₁ : W₁.toSchPseudofunctor ⟶ V₁.toSchPseudofunctor)
    (q₂ : W₂.toSchPseudofunctor ⟶ V₂.toSchPseudofunctor) (m : W₂.toSchPseudofunctor ⟶ W₁.toSchPseudofunctor)
    (v : V₂.toSchPseudofunctor ⟶ V₁.toSchPseudofunctor) (e : m ≫ q₁ ≅ q₂ ≫ v) :
    ∃ (n : (twoFibreProductStack q₂ q₂).toSchPseudofunctor ⟶ (twoFibreProductStack q₁ q₁).toSchPseudofunctor)
      (c : n ≫ (Fst q₁) ≅ (Fst q₂) ≫ m) (c' : n ≫ (Snd q₁) ≅ (Snd q₂) ≫ m)
      (θ : m ≫ StackDiagonal q₁ ≅ StackDiagonal q₂ ≫ n),
      (Pseudofunctor.StrongTrans.associator m (StackDiagonal q₁) (Fst q₁) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) m (CellFst W₁ V₁ q₁) ≪≫
          Pseudofunctor.StrongTrans.rightUnitor m ≪≫
            ((Pseudofunctor.StrongTrans.leftUnitor m).symm ≪≫
              Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (Iso.symm (CellFst W₂ V₂ q₂)) m ≪≫
                Pseudofunctor.StrongTrans.associator (StackDiagonal q₂) (Fst q₂) m) =
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) θ (Fst q₁) ≪≫
        Pseudofunctor.StrongTrans.associator (StackDiagonal q₂) n (Fst q₁) ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (StackDiagonal q₂) c) ∧
      (Pseudofunctor.StrongTrans.associator m (StackDiagonal q₁) (Snd q₁) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) m (CellSnd W₁ V₁ q₁) ≪≫
          Pseudofunctor.StrongTrans.rightUnitor m ≪≫
            ((Pseudofunctor.StrongTrans.leftUnitor m).symm ≪≫
              Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (Iso.symm (CellSnd W₂ V₂ q₂)) m ≪≫
                Pseudofunctor.StrongTrans.associator (StackDiagonal q₂) (Snd q₂) m) =
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) θ (Snd q₁) ≪≫
        Pseudofunctor.StrongTrans.associator (StackDiagonal q₂) n (Snd q₁) ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (StackDiagonal q₂) c') := by
  obtain ⟨n, c, c', θ, -, H, H'⟩ := exists_diagonalSquare (𝓑 := SchPseudofunctor.{u}) e
    (D₁ := (twoFibreProductStack q₁ q₁).toSchPseudofunctor) (D₂ := (twoFibreProductStack q₂ q₂).toSchPseudofunctor)
    (f₁ := Fst q₁) (s₁ := Snd q₁) (k₁ := twoFibreProductComm.{u, u + 1} q₁ q₁)
    (f₂ := Fst q₂) (s₂ := Snd q₂) (k₂ := twoFibreProductComm.{u, u + 1} q₂ q₂)
    (δ₁ := StackDiagonal q₁) (δ₂ := StackDiagonal q₂)
    (twoFibreProduct_universal.{u, u + 1, u, u + 1} (C := Scheme.{u}) q₁ q₁
      (twoFibreProductStack q₂ q₂).toSchPseudofunctor).1
    (twoFibreProduct_universal.{u, u + 1, u, u + 1} (C := Scheme.{u}) q₁ q₁ W₂.toSchPseudofunctor).2
    (diagonalData_eq q₁) (diagonalData_eq q₂)
  exact ⟨n, c, c', θ, H, H'⟩

end HodgeAtoms.Stack
