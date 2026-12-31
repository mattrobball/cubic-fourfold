module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.chosen_target
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_fst
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_snd
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq.action_product_hom_ext
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open MonoidalCategory CartesianMonoidalCategory
open scoped Pseudofunctor.StrongTrans Bicategory MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- A pair consisting of a group element and a target point defines a map to
the action product. Translating there gives the ordinary scheme action. -/
theorem associatedTargetActionLift {S : Scheme.{0}} (T : Grp (Over S)) (X : Over S)
    [ModObj T.X X] {Z : Over S} (g : Z ⟶ T.X) (x : Z ⟶ X) :
    let M : StackOver S := ⟨schemeStack X.left, schemeStackMap X.hom⟩
    ∃ t : StackInGroupoids.Hom (schemeStack Z.left) (groupSchemeActionProduct T.X M).X,
      t.vcomp (actFst (G := T.X) M.toBase) = schemeStackMap g.left ∧
      t.vcomp (groupSchemeActionProjectionPseudofunctor T.X M) = schemeStackMap x.left ∧
      t.vcomp (schemeTargetAction T X).choose.smul = schemeStackMap (g • x).left := by
  intro M
  have w : (schemeStackMap g.left).vcomp (schemeStackMap T.X.hom) =
      (schemeStackMap x.left).vcomp (schemeStackMap X.hom) := by
    rw [← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq, g.w, x.w]
  let t : StackInGroupoids.Hom (schemeStack Z.left) (groupSchemeActionProduct T.X M).X :=
    schemeStackPullbackPair (f := schemeStackMap T.X.hom) (g := schemeStackMap X.hom)
      (schemeStackMap g.left) (schemeStackMap x.left) w
  have h₁ : t.vcomp (actFst (G := T.X) M.toBase) = schemeStackMap g.left :=
    schemeStackPullbackPair_fst _ _ w
  have h₂ : t.vcomp (groupSchemeActionProjectionPseudofunctor T.X M) = schemeStackMap x.left :=
    schemeStackPullbackPair_snd _ _ w
  refine ⟨t,h₁,h₂,?_⟩
  apply strongTrans_eq_of_pt (P := yoneda.obj X.left)
  intro V z
  let v : Over.mk (z.down.as ≫ Z.hom) ⟶ Z := Over.homMk z.down.as rfl
  have e₁ := congrArg (fun j : StackInGroupoids.Hom (schemeStack Z.left)
      (schemeStack T.X.left) => ((j.app ⟨op V⟩).toFunctor.obj z).down.as) h₁
  have e₂ := congrArg (fun j : StackInGroupoids.Hom (schemeStack Z.left)
      (schemeStack X.left) => ((j.app ⟨op V⟩).toFunctor.obj z).down.as) h₂
  have he := (schemeTargetAction T X).choose_spec V ((t.app ⟨op V⟩).toFunctor.obj z)
    (v ≫ g) (v ≫ x) e₁ e₂
  change _ = (v ≫ lift g x ≫ γ[T.X,X]).left
  rw [← Category.assoc, comp_lift]
  exact he

end HodgeAtoms
