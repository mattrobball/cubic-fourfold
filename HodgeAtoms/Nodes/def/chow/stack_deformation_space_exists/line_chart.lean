module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.AffineSpace
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste_cancel_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Let `Z ⟶ h_B` be a stack over a scheme, `b' : B' ⟶ B` a morphism of schemes and `t : h_T ⟶ Z` a
chart over `b : T ⟶ B`. If `T' = T ×_B B'`, then `h_{T'}` is the base change of `t` to
`Z ×_B B'`, compatibly with the maps to `B'`. -/
theorem exists_baseChange_chart {Z : StackInGroupoids.{u}} {B B' T T' : Scheme.{u}}
    (z : StackInGroupoids.Hom Z (schemeStack B)) (b' : B' ⟶ B) (b : T ⟶ B)
    (t : StackInGroupoids.Hom (schemeStack T) Z) (ht : t.vcomp z = schemeStackMap b)
    {c : T' ⟶ B'} {d : T' ⟶ T} (sq : IsPullback c d b' b) :
    ∃ τ : StackInGroupoids.Hom (schemeStack T') (twoFibreProductStack z (schemeStackMap b')),
      IsTwoCartesian τ (schemeStackMap d)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} z (schemeStackMap b')) t ∧
      τ.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} z (schemeStackMap b')) =
        schemeStackMap c := by
  have hd : (schemeStackMap d).vcomp (t.vcomp z) = (schemeStackMap c).vcomp (schemeStackMap b') := by
    rw [ht, ← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq, sq.w]
  let f : Z.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor := z
  let g : (schemeStack B').toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor :=
    schemeStackMap b'
  let t' : (schemeStack T).toSchPseudofunctor ⟶ Z.toSchPseudofunctor := t
  let p : (schemeStack T').toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor :=
    schemeStackMap d
  let q : (schemeStack T').toSchPseudofunctor ⟶ (schemeStack B').toSchPseudofunctor :=
    schemeStackMap c
  have hd' : p ≫ t' ≫ f = q ≫ g := hd
  let e : (p ≫ t') ≫ f ≅ q ≫ g := (α_ p t' f) ≪≫ eqToIso hd'
  let τ : StackInGroupoids.Hom (schemeStack T') (twoFibreProductStack z (schemeStackMap b')) :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f g (p ≫ t') q e
  have h2 : τ.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} z (schemeStackMap b')) =
      schemeStackMap c :=
    hom_schemeStack_eq_of_iso (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f g (p ≫ t') q e)
  refine ⟨τ, ?_, h2⟩
  exact isTwoCartesian_paste_cancel_scheme B h2.symm ht.symm
    (isTwoCartesian_swap (stackTwoFibreProductCartesianCell_isTwoCartesian z (schemeStackMap b')))
    (schemePullbackIsTwoCartesian sq)
    (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f g (p ≫ t') q e)

end HodgeAtoms.Stack
