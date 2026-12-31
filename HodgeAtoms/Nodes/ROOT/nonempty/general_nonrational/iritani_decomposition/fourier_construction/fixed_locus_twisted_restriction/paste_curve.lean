module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.invariant_trace.paste_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.paste_outer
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
/-- Paste two cartesian squares over chosen identifications of the
composite maps on both the curve and the base. -/
theorem bigJFixed_paste_curve
    {X S₀ Y T Z W : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S₀}
    {k : StackInGroupoids.Hom Y X} {g : StackInGroupoids.Hom T S₀}
    {q : StackInGroupoids.Hom Y T}
    {i : StackInGroupoids.Hom Z Y} {j : StackInGroupoids.Hom W T}
    {r : StackInGroupoids.Hom Z W}
    {kOuter : StackInGroupoids.Hom Z X} {gOuter : StackInGroupoids.Hom W S₀}
    (sq₁ : Square[Y.toSchPseudofunctor; k, q; f, g])
    (sq₂ : Square[Z.toSchPseudofunctor; i, r; q, j])
    (curveCell : Cell[Z,X;i.vcomp k,kOuter])
    (baseCell : Cell[W,S₀;j.vcomp g,gOuter]) :
    ∃ outer : Square[Z.toSchPseudofunctor; kOuter, r; f, gOuter],
      IsNodalSquarePaste sq₁ sq₂ outer curveCell baseCell := by
  let α := (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) curveCell f).symm ≪≫
    (Pseudofunctor.StrongTrans.associator i k f ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i (cartesianSquareCell sq₁) ≪≫
      (Pseudofunctor.StrongTrans.associator i q g).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (cartesianSquareCell sq₂) g ≪≫
      Pseudofunctor.StrongTrans.associator r j g) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r baseCell
  have hh (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : Z.toSchPseudofunctor.obj V) :
      (f.app V).toFunctor.map (cellAt curveCell.hom V x) ≫ cellAt α.hom V x =
      cellAt (cartesianSquareCell sq₁).hom V ((i.app V).toFunctor.obj x) ≫
        (g.app V).toFunctor.map (cellAt (cartesianSquareCell sq₂).hom V x) ≫
          cellAt baseCell.hom V ((r.app V).toFunctor.obj x) := by
    have he : cellAt curveCell.hom V x ≫ cellAt curveCell.inv V x = 𝟙 _ :=
      congrArg (fun m => (m.as.app V).toNatTrans.app x) curveCell.hom_inv_id
    change _ ≫ (f.app V).toFunctor.map (cellAt curveCell.inv V x) ≫
      (𝟙 _ ≫ cellAt (cartesianSquareCell sq₁).hom V ((i.app V).toFunctor.obj x) ≫
        𝟙 _ ≫ (g.app V).toFunctor.map (cellAt (cartesianSquareCell sq₂).hom V x) ≫ 𝟙 _) ≫
        cellAt baseCell.hom V ((r.app V).toFunctor.obj x) = _
    erw [← Category.assoc, ← Functor.map_comp, he, CategoryTheory.Functor.map_id, Category.id_comp,
      Category.id_comp, Category.id_comp, Category.comp_id, Category.assoc]
    rfl
  let sq : TwoCartesianSquare f gOuter := {
    isGroupoidValued_source := X.isGroupoid
    isGroupoidValued_target := S₀.isGroupoid
    isGroupoidValued_base := W.isGroupoid
    apex := Z.toSchPseudofunctor
    fst := kOuter
    snd := r
    comm := α
    isEquivalence := fun b => by
      let V := LocallyDiscrete.mk b
      exact bigJFixed_paste_outer (i.app V).toFunctor (r.app V).toFunctor (q.app V).toFunctor
        (j.app V).toFunctor (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (cartesianSquareCell sq₂) V))
        (k.app V).toFunctor (f.app V).toFunctor (g.app V).toFunctor
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (cartesianSquareCell sq₁) V))
        (kOuter.app V).toFunctor (gOuter.app V).toFunctor
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α V))
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp curveCell V))
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp baseCell V))
        (isEquivalence_of_twoCartesianSquareAt _ sq₁ (cartesianSquareCell_eq_comm sq₁).symm b)
        (isEquivalence_of_twoCartesianSquareAt _ sq₂ (cartesianSquareCell_eq_comm sq₂).symm b) (by
          intro x
          repeat' erw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
          exact hh V x) }
  refine ⟨TwoCartesianSquareAt.mk sq rfl HEq.rfl HEq.rfl, (isNodalSquarePaste_iff_cellAt ..).mpr ?_⟩
  rw [cartesianSquareCell_eq_comm (sq := ((TwoCartesianSquareAt.mk sq rfl HEq.rfl HEq.rfl) :
    Square[Z.toSchPseudofunctor; kOuter, r; f, gOuter])), TwoCartesianSquareAt.comm_mk_self]
  exact hh
end HodgeAtoms
