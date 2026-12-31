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

/-- Lift the outer curve into a given cartesian square over the chosen
base cell. The new square has the exact cell making the paste commute. -/
theorem bigJFixed_paste_lift
    {X S₀ Y T Z W : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S₀}
    {k : StackInGroupoids.Hom Y X} {g : StackInGroupoids.Hom T S₀}
    {q : StackInGroupoids.Hom Y T}
    {j : StackInGroupoids.Hom W T}
    {r : StackInGroupoids.Hom Z W}
    {kOuter : StackInGroupoids.Hom Z X} {gOuter : StackInGroupoids.Hom W S₀}
    (sq₁ : Square[Y.toSchPseudofunctor; k, q; f, g])
    (outer : Square[Z.toSchPseudofunctor; kOuter, r; f, gOuter])
    (baseCell : Cell[W,S₀;j.vcomp g,gOuter]) :
    ∃ (i : StackInGroupoids.Hom Z Y)
      (sq₂ : Square[Z.toSchPseudofunctor; i, r; q, j])
      (curveCell : Cell[Z,X;i.vcomp k,kOuter]),
      IsNodalSquarePaste sq₁ sq₂ outer curveCell baseCell := by
  let θ := cartesianSquareCell outer ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r baseCell.symm ≪≫
    (Pseudofunctor.StrongTrans.associator r j g).symm
  have h : IsTwoCartesianWithCell (F := X) (X := S₀) (F' := Y) (X' := T)
      f g k q (cartesianSquareCell sq₁) := by
    rw [cartesianSquareCell_eq_comm]
    exact IsTwoCartesianWithCell.of_square sq₁.square sq₁.apex_eq sq₁.fst_heq sq₁.snd_heq sq₁.comm_heq.symm
  obtain ⟨i,e,α,hα⟩ := exists_lift_of_withCell h kOuter (r.vcomp j) θ
  have hh (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : Z.toSchPseudofunctor.obj V) :
      (f.app V).toFunctor.map (cellAt e.hom V x) ≫ cellAt (cartesianSquareCell outer).hom V x =
      cellAt (cartesianSquareCell sq₁).hom V ((i.app V).toFunctor.obj x) ≫
        (g.app V).toFunctor.map (cellAt α.hom V x) ≫
          cellAt baseCell.hom V ((r.app V).toFunctor.obj x) := by
    have hx := hα V x
    change _ ≫ (cellAt (cartesianSquareCell outer).hom V x ≫
      cellAt baseCell.inv V ((r.app V).toFunctor.obj x) ≫ 𝟙 _) = _ at hx
    have hi : cellAt baseCell.inv V ((r.app V).toFunctor.obj x) ≫
        cellAt baseCell.hom V ((r.app V).toFunctor.obj x) = 𝟙 _ :=
      congrArg (fun m => (m.as.app V).toNatTrans.app ((r.app V).toFunctor.obj x)) baseCell.inv_hom_id
    erw [Category.comp_id] at hx
    erw [← Category.assoc, ← hx, Category.assoc, Category.assoc, hi, Category.comp_id]
  let sq₂ : TwoCartesianSquare q j := {
    isGroupoidValued_source := Y.isGroupoid
    isGroupoidValued_target := T.isGroupoid
    isGroupoidValued_base := W.isGroupoid
    apex := Z.toSchPseudofunctor
    fst := i
    snd := r
    comm := α
    isEquivalence := fun b => by
      let V := LocallyDiscrete.mk b
      exact bigJFixed_paste_cancel (i.app V).toFunctor (r.app V).toFunctor (q.app V).toFunctor
        (j.app V).toFunctor (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α V))
        (k.app V).toFunctor (f.app V).toFunctor (g.app V).toFunctor
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (cartesianSquareCell sq₁) V))
        (kOuter.app V).toFunctor (gOuter.app V).toFunctor
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (cartesianSquareCell outer) V))
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e V))
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp baseCell V))
        (isEquivalence_of_twoCartesianSquareAt _ sq₁ (cartesianSquareCell_eq_comm sq₁).symm b) (isEquivalence_of_twoCartesianSquareAt _ outer (cartesianSquareCell_eq_comm outer).symm b) (by
          intro x
          repeat' erw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
          exact hh V x) }
  refine ⟨i,(TwoCartesianSquareAt.mk sq₂ rfl HEq.rfl HEq.rfl),e,?_⟩
  unfold IsNodalSquarePaste
  rw [cartesianSquareCell_eq_comm (sq := ((TwoCartesianSquareAt.mk sq₂ rfl HEq.rfl HEq.rfl) :
    Square[Z.toSchPseudofunctor; i, r; q, j])), TwoCartesianSquareAt.comm_mk_self]
  ext V x
  change _ = (𝟙 _ ≫ cellAt (cartesianSquareCell sq₁).hom V ((i.app V).toFunctor.obj x) ≫
    𝟙 _ ≫ (g.app V).toFunctor.map (cellAt α.hom V x) ≫ 𝟙 _) ≫
    cellAt baseCell.hom V ((r.app V).toFunctor.obj x)
  erw [Category.id_comp,Category.id_comp,Category.comp_id,Category.assoc]
  exact hh V x

end HodgeAtoms
