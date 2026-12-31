module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.invariant_trace
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.invariant_trace
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells

public section
open CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p
local notation "Cell[" Y "," X ";" f "," g "]" =>
  @Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

open AlgebraicGeometry
/-- The two pasting paths agree precisely when their components agree on
every object of the outer curve. -/
theorem isNodalSquarePaste_iff_cellAt
    {X S₀ Y T Z W : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S₀}
    {k : StackInGroupoids.Hom Y X} {g : StackInGroupoids.Hom T S₀}
    {q : StackInGroupoids.Hom Y T}
    {i : StackInGroupoids.Hom Z Y} {j : StackInGroupoids.Hom W T}
    {r : StackInGroupoids.Hom Z W}
    {kOuter : StackInGroupoids.Hom Z X} {gOuter : StackInGroupoids.Hom W S₀}
    (sq₁ : Square[Y.toSchPseudofunctor; k, q; f, g])
    (sq₂ : Square[Z.toSchPseudofunctor; i, r; q, j])
    (outer : Square[Z.toSchPseudofunctor; kOuter, r; f, gOuter])
    (curveCell : Cell[Z,X;i.vcomp k,kOuter])
    (baseCell : Cell[W,S₀;j.vcomp g,gOuter])
    : IsNodalSquarePaste sq₁ sq₂ outer curveCell baseCell ↔
    ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : Z.toSchPseudofunctor.obj V),
      (f.app V).toFunctor.map (cellAt curveCell.hom V x) ≫ cellAt (cartesianSquareCell outer).hom V x =
      cellAt (cartesianSquareCell sq₁).hom V ((i.app V).toFunctor.obj x) ≫
        (g.app V).toFunctor.map (cellAt (cartesianSquareCell sq₂).hom V x) ≫
          cellAt baseCell.hom V ((r.app V).toFunctor.obj x) := by
  unfold IsNodalSquarePaste
  constructor
  · intro h V x
    have hv := congrArg (fun c => cellAt c.hom V x) h
    change _ = (𝟙 _ ≫ cellAt (cartesianSquareCell sq₁).hom V ((i.app V).toFunctor.obj x) ≫
      𝟙 _ ≫ (g.app V).toFunctor.map (cellAt (cartesianSquareCell sq₂).hom V x) ≫ 𝟙 _) ≫
      cellAt baseCell.hom V ((r.app V).toFunctor.obj x) at hv
    erw [Category.id_comp, Category.id_comp, Category.comp_id, Category.assoc] at hv
    exact hv
  · intro h
    ext V x
    change _ = (𝟙 _ ≫ cellAt (cartesianSquareCell sq₁).hom V ((i.app V).toFunctor.obj x) ≫
      𝟙 _ ≫ (g.app V).toFunctor.map (cellAt (cartesianSquareCell sq₂).hom V x) ≫ 𝟙 _) ≫
      cellAt baseCell.hom V ((r.app V).toFunctor.obj x)
    erw [Category.id_comp, Category.id_comp, Category.comp_id, Category.assoc]
    exact h V x

end HodgeAtoms
