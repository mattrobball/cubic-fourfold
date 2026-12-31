module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_base
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.cartesian_finite
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.torsor_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_equiv.open_complement_hom_P1

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Rep(" U ")" => (StackOver.mk (schemeStack (Over.left U)) (schemeStackMap (Over.hom U)) : StackOver S)

/-- From a Cartesian square over `G` and the scheme stack of `B`, and a scheme
map from `B` to projective space, get a Cartesian map from the apex to the
two-fibre product of projective space and `G` over the base, whose composite
to `G` is the given map. -/
theorem bigJFixed_prod_compare {M G : StackOver S} (B : Over S) (n : ℕ)
    (g : B ⟶ Over.mk (AlgebraicGeometry.ProjectiveSpace.toSpec n ℂ))
    (ρ : StackOver.Hom M G) (b : StackOver.Hom M Rep(B))
    (hs : IsTwoCartesian ρ.left b.left G.toBase Rep(B).toBase) :
    let P := StackOver.twoFibreProduct (toBaseHomL (projStack ℂ n)) (toBaseHomL G)
    let p := StackOver.twoFibreProductFst (toBaseHomL (projStack ℂ n)) (toBaseHomL G)
    let q := StackOver.twoFibreProductSnd (toBaseHomL (projStack ℂ n)) (toBaseHomL G)
    ∃ f : StackOver.Hom M P,
      IsTwoCartesian b.left f.left (schemeStackMap g.left) p.left ∧
      Nonempty ((show M.X.toSchPseudofunctor ⟶ G.X.toSchPseudofunctor from ρ.left) ≅ f.left.vcomp q.left) := by
  intro P p q
  have hprod : IsTwoCartesian q.left p.left (toBaseHomL G).left
      (toBaseHomL (projStack ℂ n)).left :=
    isTwoCartesian_swap (stackTwoFibreProductCartesianCell_isTwoCartesian
      (toBaseHomL (projStack ℂ n)).left (toBaseHomL G).left)
  have hs' : IsTwoCartesian ρ.left b.left (toBaseHomL G).left Rep(B).toBase := by
    rw [toBaseHomL_left]
    exact hs
  have hg : g.left ≫ AlgebraicGeometry.ProjectiveSpace.toSpec n ℂ = B.hom := Over.w g
  have hcell : (schemeStackMap g.left).vcomp (toBaseHomL (projStack ℂ n)).left = Rep(B).toBase := by
    rw [projStack_toBaseHomL_left]
    have h1 := schemeStackMap_comp_eq g.left (AlgebraicGeometry.ProjectiveSpace.toSpec n ℂ)
    rw [hg] at h1
    exact h1.symm
  obtain ⟨w, hw, ⟨eq⟩⟩ := exists_isTwoCartesian_of_paste hprod (eqToIso hcell) hs'
  obtain ⟨f, rfl⟩ := exists_stackOver_hom_of_iso w q ρ eq
  exact ⟨f, isTwoCartesian_swap hw, ⟨eq.symm⟩⟩

end HodgeAtoms
