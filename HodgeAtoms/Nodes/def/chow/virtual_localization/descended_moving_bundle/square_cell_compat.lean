module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
import StacksFrontier.CategoryTheory.Sites.Simplicial.TotalContinuousMorphism

/-!
# Moving an identity of cells from an action to a projection
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option autoImplicit false

/-- The component of the cell of a square of stacks on the total category is the inclusion of its
component in the fibre. -/
theorem squareCellComponent_eq_ι_map {W F Z X : StackInGroupoids.{u}}
    (p : W.toSchPseudofunctor ⟶ F.toSchPseudofunctor) (f : F.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (a : W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor) (t : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (cell : p ≫ f ≅ a ≫ t) (V : Scheme.{u}) (z : W.toSchPseudofunctor.obj ⟨op V⟩) :
    squareCellComponent p f a t cell ⟨V, z⟩ = (ι X.toSchPseudofunctor V).map (cellAt cell.hom ⟨op V⟩ z) :=
  (Category.id_comp _).trans ((Category.comp_id _).trans (totalModificationComponent_hom cell ⟨V, z⟩))

local notation "F(" a ", " V "; " y ")" => (Pseudofunctor.StrongTrans.app a ⟨op V⟩).toFunctor.obj y
local notation "Mp(" a ", " V "; " k ")" => (Pseudofunctor.StrongTrans.app a ⟨op V⟩).toFunctor.map k
local notation "Cp(" m ", " V "; " z ")" => ((m).hom.as.app ⟨op V⟩).toNatTrans.app z

/-- An identity of the components of cells between a projection and an action, where the projection is
identified with the action on the source by `c`, stated for the projection. -/
theorem squareCell_compat_of_translate {W W' F X Q Q' : StackInGroupoids.{u}}
    {pr act : W.toSchPseudofunctor ⟶ F.toSchPseudofunctor}
    {t : F.toSchPseudofunctor ⟶ Q.toSchPseudofunctor} {f : Q.toSchPseudofunctor ⟶ Q'.toSchPseudofunctor}
    {i : F.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {t' : X.toSchPseudofunctor ⟶ Q'.toSchPseudofunctor}
    {j : W.toSchPseudofunctor ⟶ W'.toSchPseudofunctor}
    {pr' act' : W'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (w₀ : pr ≫ t ≅ pr ≫ t) (c : pr ≅ act) (κ : t ≫ f ≅ i ≫ t') (cell : act ≫ i ≅ j ≫ act')
    (H : pr ≫ i ≅ j ≫ pr') (m : pr' ≫ t' ≅ act' ≫ t')
    (h : ∀ (V : Scheme.{u}) (z : W.toSchPseudofunctor.obj ⟨op V⟩),
      Mp(f, V; show F(t, V; F(pr, V; z)) ⟶ F(t, V; F(act, V; z)) from Cp((w₀ ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c t), V; z)) ≫
        (show F(f, V; F(t, V; F(act, V; z))) ⟶ F(t', V; F(i, V; F(act, V; z))) from Cp(κ, V; F(act, V; z))) ≫
        Mp(t', V; show F(i, V; F(act, V; z)) ⟶ F(act', V; F(j, V; z)) from Cp(cell, V; z)) =
      (show F(f, V; F(t, V; F(pr, V; z))) ⟶ F(t', V; F(i, V; F(pr, V; z))) from Cp(κ, V; F(pr, V; z))) ≫
        Mp(t', V; show F(i, V; F(pr, V; z)) ⟶ F(pr', V; F(j, V; z)) from Cp(H, V; z)) ≫
        (show F(t', V; F(pr', V; F(j, V; z))) ⟶ F(t', V; F(act', V; F(j, V; z))) from Cp(m, V; F(j, V; z))))
    (z : W.toSchPseudofunctor.CoGrothendieck) :
    (map f).map (squareCellComponent pr t pr t w₀ z) ≫
        squareCellComponent t f i t' κ ((map pr).obj z) ≫
          (map t').map (squareCellComponent pr i j act'
            (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c i ≪≫ cell) z) =
      squareCellComponent t f i t' κ ((map pr).obj z) ≫
        (map t').map (squareCellComponent pr i j pr' H z) ≫
          squareCellComponent pr' t' act' t' m ((map j).obj z) := by
  obtain ⟨V, z⟩ := z
  let I := ι Q'.toSchPseudofunctor V
  let fV := (f.app ⟨op V⟩).toFunctor
  let tV := (t.app ⟨op V⟩).toFunctor
  let tV' := (t'.app ⟨op V⟩).toFunctor
  let iV := (i.app ⟨op V⟩).toFunctor
  have hκ : fV.map (tV.map (cellAt c.hom ⟨op V⟩ z)) ≫ cellAt κ.hom ⟨op V⟩ F(act, V; z) =
      cellAt κ.hom ⟨op V⟩ F(pr, V; z) ≫ tV'.map (iV.map (cellAt c.hom ⟨op V⟩ z)) :=
    (κ.hom.as.app ⟨op V⟩).toNatTrans.naturality (cellAt c.hom ⟨op V⟩ z)
  have key : fV.map (cellAt w₀.hom ⟨op V⟩ z ≫ tV.map (cellAt c.hom ⟨op V⟩ z)) ≫
        cellAt κ.hom ⟨op V⟩ F(act, V; z) ≫ tV'.map (cellAt cell.hom ⟨op V⟩ z) =
      fV.map (cellAt w₀.hom ⟨op V⟩ z) ≫ cellAt κ.hom ⟨op V⟩ F(pr, V; z) ≫
        tV'.map (iV.map (cellAt c.hom ⟨op V⟩ z) ≫ cellAt cell.hom ⟨op V⟩ z) := by
    rw [fV.map_comp, tV'.map_comp, Category.assoc, reassoc_of% hκ]
  have hf {x y : Q.toSchPseudofunctor.obj ⟨op V⟩} (k : x ⟶ y) :
      (map f).map ((ι Q.toSchPseudofunctor V).map k) = I.map (fV.map k) :=
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι _ _ _
  have ht {x y : X.toSchPseudofunctor.obj ⟨op V⟩} (k : x ⟶ y) :
      (map t').map ((ι X.toSchPseudofunctor V).map k) = I.map (tV'.map k) :=
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι _ _ _
  have e₁ := squareCellComponent_eq_ι_map pr t pr t w₀ V z
  have e₂ := squareCellComponent_eq_ι_map t f i t' κ V F(pr, V; z)
  have e₃ := squareCellComponent_eq_ι_map pr i j act'
    (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c i ≪≫ cell) V z
  have e₄ := squareCellComponent_eq_ι_map pr i j pr' H V z
  have e₅ := squareCellComponent_eq_ι_map pr' t' act' t' m V F(j, V; z)
  have h₁ : (map f).map (squareCellComponent pr t pr t w₀ ⟨V, z⟩) ≫
      squareCellComponent t f i t' κ ((map pr).obj ⟨V, z⟩) ≫
        (map t').map (squareCellComponent pr i j act'
          (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c i ≪≫ cell) ⟨V, z⟩) =
      I.map (fV.map (cellAt w₀.hom ⟨op V⟩ z) ≫ cellAt κ.hom ⟨op V⟩ F(pr, V; z) ≫
        tV'.map (iV.map (cellAt c.hom ⟨op V⟩ z) ≫ cellAt cell.hom ⟨op V⟩ z)) :=
    (congrArg₂ (fun k l => k ≫ l) ((congrArg (map f).map e₁).trans (hf _))
      (congrArg₂ (fun k l => k ≫ l) e₂ ((congrArg (map t').map e₃).trans (ht _)))).trans
        ((congrArg (fun k => _ ≫ k) (I.map_comp _ _).symm).trans (I.map_comp _ _).symm)
  have h₂ : squareCellComponent t f i t' κ ((map pr).obj ⟨V, z⟩) ≫
      (map t').map (squareCellComponent pr i j pr' H ⟨V, z⟩) ≫
        squareCellComponent pr' t' act' t' m ((map j).obj ⟨V, z⟩) =
      I.map (cellAt κ.hom ⟨op V⟩ F(pr, V; z) ≫ tV'.map (cellAt H.hom ⟨op V⟩ z) ≫
        cellAt m.hom ⟨op V⟩ F(j, V; z)) :=
    (congrArg₂ (fun k l => k ≫ l) e₂ (congrArg₂ (fun k l => k ≫ l)
      ((congrArg (map t').map e₄).trans (ht _)) e₅)).trans
        ((congrArg (fun k => _ ≫ k) (I.map_comp _ _).symm).trans (I.map_comp _ _).symm)
  exact h₁.trans ((congrArg I.map (key.symm.trans (h V z))).trans h₂.symm)

end HodgeAtoms.Stack
