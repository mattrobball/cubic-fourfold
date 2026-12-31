module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.piecewise_bf_gluing
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.flat_proper_base_change_square
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_fst_flat_pure_dim

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A class pushed forward along a proper map `p : P ⟶ X` restricts to zero on an open substack
`g : U ⟶ X` if no field-valued points of `P` and `U` have isomorphic images in `X`. -/
theorem openChowRestriction_push_eq_zero_of_disjoint {K : Type u} [Field K]
    {X U P : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hU : IsSeparatedDMFiniteType U)
    (hP : IsSeparatedDMFiniteType P) (g : StackOver.Hom U X) (p : StackOver.Hom P X)
    (hg : representableOpenImmersion X.X.toSchPseudofunctor U.X.toSchPseudofunctor g.left)
    (hp : IsProperMorphismDMStacks hP hX p)
    (hd : ∀ (Ω : Type u) [Field Ω]
      (y : P.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of Ω))⟩)
      (z : U.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of Ω))⟩),
      ¬ Nonempty ((p.left.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj y ≅
        (g.left.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj z))
    (a : ℤ) (x : rationalChowGroup P.X a) :
    openChowRestriction hU hX g hg a (chowProperPushforward K a hP hX p hp x) = 0 := by
  obtain ⟨hgf, hgd⟩ := representableOpenImmersion_flat_pure_zero g.left hg
  obtain ⟨hf, hfd⟩ := twoFibreProductFst_flat_pureDimension_of_isTwoCartesian hX hU hP g p hgf 0 hgd
  obtain ⟨hQ, hq, h⟩ := flatProperBaseChange hP hX hU p hp g hgf 0 hgd hf hfd a
  have hempty : ¬ Nonempty (GeometricPoint (StackOver.twoFibreProduct p g).X) := by
    rintro ⟨pt⟩
    let v := (pt.point.app ⟨op (Spec (CommRingCat.of pt.K))⟩).toFunctor.obj
      ⟨⟨𝟙 (Spec (CommRingCat.of pt.K))⟩⟩
    exact hd pt.K v.fst v.snd ⟨v.iso⟩
  have := stackPoints_isEmpty_of_not_nonempty_geometricPoint _ hempty
  have := rationalChowGroup_subsingleton_of_isEmpty (StackOver.twoFibreProduct p g).X
    (a + ((0 : ℕ) : ℤ))
  rw [openChowRestriction_apply]
  refine (congrArg (rationalChowReindex (Int.add_zero a)) (LinearMap.congr_fun h x)).trans ?_
  refine (congrArg (fun y => rationalChowReindex (Int.add_zero a)
    (chowProperPushforward K _ hQ hU _ hq y)) (Subsingleton.elim _ 0)).trans ?_
  exact (congrArg _ (map_zero _)).trans (map_zero _)

end HodgeAtoms.Stack
