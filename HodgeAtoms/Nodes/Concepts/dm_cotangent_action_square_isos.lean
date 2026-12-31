module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.EquivariantDmStackMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell
import HodgeAtoms.Nodes.Concepts.dm_action_cartesian_squares_exist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change.comparison_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {X Y : StackOver S}
variable {f : StackInGroupoids.Hom X.X Y.X}
variable {actX : DmStackGroupAction (S := S) (G := G) X.X X.toBase}
variable {actY : DmStackGroupAction (S := S) (G := G) Y.X Y.toBase}
variable (m : EquivariantDmStackMorphism X.X Y.X X.toBase Y.toBase f actX actY)
variable (hX : IsDeligneMumford X.X) (hY : IsAlgebraicStack Y.X)
variable (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
variable (hGY : IsAlgebraicStack (groupSchemeActionProduct G Y).X)
variable (A : RelativeDmCotangentPresentation f) (B : RelativeDmCotangentPresentation m.onProduct)

set_option quotPrecheck false in
local notation "cProjection" => (RelativeDmCotangentDescent hX hGX hY hGY f m.onProduct
  (groupSchemeActionProjectionPseudofunctor G X) (groupSchemeActionProjectionPseudofunctor G Y)
  (eqToIso m.onProduct_snd.symm) A B).val
set_option quotPrecheck false in
local notation "cAction" => (RelativeDmCotangentDescent hX hGX hY hGY f m.onProduct
  actX.smul actY.smul (eqToIso m.smul_hom) A B).val

/-- On a 2-Cartesian square packaged with its boundary, the comparison functor to the
categorical pullback of the fibres, formed with the cell of the square, is an equivalence. -/
private theorem isEquivalence_of_squareAt_mk
    {F K H Z : SchPseudofunctor.{u}} {f : F ⟶ K} {g : H ⟶ K} {k : Z ⟶ F} {p : Z ⟶ H}
    (Q : TwoCartesianSquare f g) (e1 : Q.apex = Z) (e2 : HEq Q.fst k) (e3 : HEq Q.snd p)
    (c : k ≫ f ≅ p ≫ g) (hc : (TwoCartesianSquareAt.mk Q e1 e2 e3).comm = c)
    (b : Scheme.{u}ᵒᵖ) :
    ((Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
      (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor (Z.obj ⟨b⟩)).obj
      ({ fst := (k.app ⟨b⟩).toFunctor
         snd := (p.app ⟨b⟩).toFunctor
         iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c ⟨b⟩) } :
        Limits.CategoricalPullback.CatCommSqOver (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor
          (Z.obj ⟨b⟩))).IsEquivalence := by
  subst e1
  cases eq_of_heq e2
  cases eq_of_heq e3
  rw [TwoCartesianSquareAt.comm_mk_self] at hc
  subst hc
  exact Q.isEquivalence b

/-- The flat base-change theorem for relative cotangent comparisons, read on a
2-Cartesian square with prescribed boundary and prescribed commutation cell. -/
@[blueprint "dm_cotangent_descent_cartesian_square_iso"]
theorem isIso_cotangentDescent_of_cartesianSquareAt
    {X S X' S' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor)
    (h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (h' : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (hflat : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) h)
    (sq : TwoCartesianSquareAt f h h' f')
    (comm : h' ≫ f ≅ f' ≫ h) (hcomm : cartesianSquareCell sq = comm)
    (A : RelativeDmCotangentPresentation f) (A' : RelativeDmCotangentPresentation f') :
    IsIso (RelativeDmCotangentDescent hX hX' hS hS' f f' h' h comm A A').val := by
  subst hcomm
  refine stackCotangentFlatBaseChange_comparison_iso hX hX' hS hS' f f' h
    ⟨hflat.1, hflat.2.1, fun T t => (hflat.2.2 T t).imp fun _ _ => trivial⟩ h'
    (cartesianSquareCell sq) (Or.inr hflat) (fun T => ?_) A A' _ _
  have hiso : Pseudofunctor.StrongTrans.isoApp (cartesianSquareCell sq) ⟨Opposite.op T⟩ =
      { hom := (cartesianSquareCell sq).hom.as.app ⟨Opposite.op T⟩
        inv := (cartesianSquareCell sq).inv.as.app ⟨Opposite.op T⟩
        hom_inv_id := congrArg (fun m => m.as.app ⟨Opposite.op T⟩)
          (cartesianSquareCell sq).hom_inv_id
        inv_hom_id := congrArg (fun m => m.as.app ⟨Opposite.op T⟩)
          (cartesianSquareCell sq).inv_hom_id } :=
    Iso.ext (Pseudofunctor.StrongTrans.isoApp_hom _ _)
  rw [← hiso]
  exact isEquivalence_of_squareAt_mk sq.square sq.apex_eq sq.fst_heq sq.snd_heq _
    ((congrArg TwoCartesianSquareAt.comm sq.mk_eq).trans (cartesianSquareCell_eq_comm sq).symm)
    (Opposite.op T)

/-- Both equivariant squares have the canonical flat base-change isomorphism
as their descended relative cotangent comparison. -/
@[blueprint "dm_cotangent_action_square_isos"]
theorem dmCotangentActionSquareIsos (hFlat : Flat G.hom) :
    IsIso cProjection ∧ IsIso cAction := by
  obtain ⟨Q⟩ := dmActionCartesianSquaresExist m
  have hG : IsRepresentableWith (HoldsViaSome @Flat) (groupToBase (G := G)) :=
    schemeStackMap_representableFlat G.hom
  exact ⟨isIso_cotangentDescent_of_cartesianSquareAt hX hGX hY hGY f m.onProduct _ _
      (twoFibreProductSnd_isRepresentableWith (schemeOverStack G).toBase Y.toBase hG)
      Q.projection _ Q.projection_cell A B,
    isIso_cotangentDescent_of_cartesianSquareAt hX hGX hY hGY f m.onProduct _ _
      (isRepresentableWith_fst_of_isTwoCartesian
        (isTwoCartesian_groupSchemeAction actY) hG)
      Q.action _ Q.action_cell A B⟩

end HodgeAtoms
