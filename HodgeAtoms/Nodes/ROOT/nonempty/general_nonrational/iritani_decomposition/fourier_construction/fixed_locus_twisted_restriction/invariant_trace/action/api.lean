module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.trace_translation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.paste_cancel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.invariant_trace
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.invariant_trace
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.comm_eq_of_square_eq.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api
import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.fibrewise_equiv.comparison
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
public section

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

namespace HodgeAtoms

local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p
local notation "Cell[" Y "," X ";" f "," g "]" =>
  @Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

open AlgebraicGeometry
open Stacks.CategoryTheory.Limits.CategoricalPullback
set_option backward.isDefEq.respectTransparency false

/-- Replacing the projection by the action in a pasted square
amounts to composing the curve cell with the marked translation. -/
theorem bigJFixed_paste_action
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
    (h : IsNodalSquarePaste sq₁ sq₂ outer curveCell baseCell)
    {k₂ : StackInGroupoids.Hom Y X} {g₂ : StackInGroupoids.Hom T S₀}
    (sq₃ : Square[Y.toSchPseudofunctor; k₂, q; f, g₂])
    (baseCell₂ : Cell[W,S₀;j.vcomp g₂,gOuter])
    (e : Cell[Z,X;i.vcomp k₂,i.vcomp k])
    (he : (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) e f).hom ≫ ((Pseudofunctor.StrongTrans.associator i k f ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i (cartesianSquareCell sq₁) ≪≫
        (Pseudofunctor.StrongTrans.associator i q g).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (cartesianSquareCell sq₂) g ≪≫
        Pseudofunctor.StrongTrans.associator r j g) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r baseCell).hom =
      ((Pseudofunctor.StrongTrans.associator i k₂ f ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i (cartesianSquareCell sq₃) ≪≫
        (Pseudofunctor.StrongTrans.associator i q g₂).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (cartesianSquareCell sq₂) g₂ ≪≫
        Pseudofunctor.StrongTrans.associator r j g₂) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r baseCell₂).hom) :
    IsNodalSquarePaste sq₃ sq₂ outer (e ≪≫ curveCell) baseCell₂ := by
  unfold IsNodalSquarePaste at h ⊢
  apply Iso.ext
  rw [← h] at he
  rw [← he]
  simp only [Iso.trans_hom, Bicategory.whiskerRightIso_hom, Bicategory.comp_whiskerRight, Category.assoc]

end HodgeAtoms
