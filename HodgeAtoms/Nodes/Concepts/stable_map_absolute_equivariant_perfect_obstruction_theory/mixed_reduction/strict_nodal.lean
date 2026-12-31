module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.image_overlap
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.image_overlap.IsNodalPasting.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.pasted_square_at
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.pasted_cell
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_comodule_action_2cells
import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.fibrewise_equiv.comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api
import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonPaste

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open Stacks.CategoryTheory.Limits.CategoricalPullback

universe u
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local infixr:80 " ≫ₛ " => @CategoryStruct.comp SchPseudofunctor _ _ _ _
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p
local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)
local notation "cell[" e "," b "]" => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e b)

/-- The strict projection face is Cartesian by cancellation, with the same outer
square and canonical comparison cells for both factorizations. -/
theorem strictNodalProjectionPaste
    {D R V P C X W B : StackInGroupoids.{u}}
    {g : StackInGroupoids.Hom C X} {p : StackInGroupoids.Hom P X}
    {l : StackInGroupoids.Hom V C} {u : StackInGroupoids.Hom V P}
    {i : StackInGroupoids.Hom D V} {a : StackInGroupoids.Hom R P}
    {r : StackInGroupoids.Hom D R} {t : StackInGroupoids.Hom D W}
    {pr : StackInGroupoids.Hom W C} {v : StackInGroupoids.Hom W B}
    {s : StackInGroupoids.Hom B X} {d : StackInGroupoids.Hom R B}
    (sqC : Square[V.toSchPseudofunctor; l, u; g, p])
    (sa : Square[D.toSchPseudofunctor; i, r; u, a])
    (sqPr : Square[W.toSchPseudofunctor; pr, v; g, s])
    (eC : l ≫ₛ g = u ≫ₛ p) (ea : i ≫ₛ u = r ≫ₛ a) (ep : pr ≫ₛ g = v ≫ₛ s)
    (hC : cartesianSquareCell sqC = eqToIso eC)
    (ha : cartesianSquareCell sa = eqToIso ea)
    (hp : cartesianSquareCell sqPr = eqToIso ep)
    (e0 : i ≫ₛ l = t ≫ₛ pr) (e1 : a ≫ₛ p = d ≫ₛ s) (et : t ≫ₛ v = r ≫ₛ d) :
    ∃ (st : Square[D.toSchPseudofunctor; t, r; v, d])
      (M : Square[D.toSchPseudofunctor; t.vcomp pr, r; g, d.vcomp s]),
      cartesianSquareCell st = eqToIso et ∧
      IsNodalPasting sqC sa M (eqToIso e0) (eqToIso e1) ∧
      IsNodalPasting sqPr st M (Iso.refl _) (Iso.refl _) := by
  have E : (t ≫ₛ pr) ≫ₛ g = r ≫ₛ d ≫ₛ s := by
    rw [sch_comp_assoc, ep, ← sch_comp_assoc, et, sch_comp_assoc]
  -- First paste and transport the rectangle along the two equalities of legs.
  have outer : ∃ M : Square[D.toSchPseudofunctor; t ≫ₛ pr, r; g, d ≫ₛ s],
      cartesianSquareCell M = eqToIso E := by
    obtain ⟨A, hA⟩ := exists_pastedSquareAt sqC sa
    revert E
    rw [← e0, ← e1]
    intro E
    refine ⟨A, ?_⟩
    rw [hA, hC, ha]
    exact pastedCell_eqToIso eC ea E
  obtain ⟨M, hM⟩ := outer
  -- On every fibre the comparison of this rectangle factors through that of sqPr.
  let Q : TwoCartesianSquare v d := {
    isGroupoidValued_source := W.isGroupoid
    isGroupoidValued_target := B.isGroupoid
    isGroupoidValued_base := R.isGroupoid
    apex := D.toSchPseudofunctor
    fst := t
    snd := r
    comm := eqToIso et
    isEquivalence := fun b => by
      let T := LocallyDiscrete.mk b
      let α : fib[t,T] ⋙ fib[v,T] ≅ fib[r,T] ⋙ fib[d,T] := cell[eqToIso et,T]
      let β : fib[pr,T] ⋙ fib[g,T] ≅ fib[v,T] ⋙ fib[s,T] := cell[eqToIso ep,T]
      let γ : (fib[t,T] ⋙ fib[pr,T]) ⋙ fib[g,T] ≅ fib[r,T] ⋙ (fib[d,T] ⋙ fib[s,T]) :=
        cell[eqToIso E,T]
      have : (squareComparison fib[pr,T] fib[v,T] fib[g,T] fib[s,T] β).IsEquivalence :=
        isEquivalence_of_twoCartesianSquareAt _ sqPr
          ((cartesianSquareCell_eq_comm sqPr).symm.trans hp) b
      have hγ : pasteFiller fib[t,T] fib[r,T] fib[v,T] fib[d,T] α
          fib[pr,T] fib[g,T] fib[s,T] β = γ := by
        ext x
        simp only [pasteFiller_hom_app, α, β, γ, Cat.Hom.toNatIso_hom,
          Pseudofunctor.StrongTrans.isoApp_hom, eqToIso.hom, eqToHom_strongTrans_app,
          eqToHom_map, eqToHom_trans]
      apply (isEquivalence_squareComparison_paste_iff fib[t,T] fib[r,T] fib[v,T] fib[d,T] α
        fib[pr,T] fib[g,T] fib[s,T] β).mp
      rw [hγ]
      exact isEquivalence_of_twoCartesianSquareAt _ M
        ((cartesianSquareCell_eq_comm M).symm.trans hM) b }
  let st := TwoCartesianSquareAt.mk Q rfl HEq.rfl HEq.rfl
  have ht : cartesianSquareCell st = eqToIso et := by
    rw [cartesianSquareCell_eq_comm, TwoCartesianSquareAt.comm_mk_self]
  refine ⟨st, M, ht, ?_, ?_⟩
  · have F : (i ≫ₛ l) ≫ₛ g = r ≫ₛ a ≫ₛ p := by rw [e0, e1, E]
    apply isNodalPasting_of_eq
    rw [hM, hC, ha]
    have H := pastedCell_eqToIso eC ea F
    erw [H, whiskerRightIso_eqToIso e0 g, whiskerLeftIso_eqToIso r e1]
    apply Iso.ext
    simp only [Iso.trans_hom, eqToIso.hom, eqToHom_trans]
  · apply isNodalPasting_of_eq
    rw [hM, hp, ht]
    erw [pastedCell_eqToIso ep et E]
    erw [whiskerRightIso_eqToIso (rfl : t ≫ₛ pr = t ≫ₛ pr) g,
      whiskerLeftIso_eqToIso r (rfl : d ≫ₛ s = d ≫ₛ s)]
    apply Iso.ext
    simp only [Iso.trans_hom, eqToIso.hom, eqToHom_trans]

end HodgeAtoms
