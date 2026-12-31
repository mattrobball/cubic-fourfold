module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.algebraic_space_stack_map
import all HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.algebraic_space_stack_map
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

set_option backward.isDefEq.respectTransparency false in
/-- A pullback of spaces is two-cartesian with any specified comparison cell,
also when the two projections are replaced by isomorphic maps. -/
theorem traceKernel_twoCartesian_of_pullback
    {A B C D : AlgSpace.{u}} {j : A ⟶ C} {π : A ⟶ B} {π' : C ⟶ D} {i : B ⟶ D}
    (sq : IsPullback j π π' i)
    (t : StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace B))
    (v : StackInGroupoids.Hom (ofAlgSpace C) (ofAlgSpace D))
    (e : Cell(ofAlgSpace A, ofAlgSpace B; t, algebraicSpaceStackMap π))
    (e' : Cell(ofAlgSpace C, ofAlgSpace D; v, algebraicSpaceStackMap π'))
    (δ : Cell(ofAlgSpace A, ofAlgSpace D;
      t.vcomp (algebraicSpaceStackMap i), (algebraicSpaceStackMap j).vcomp v)) :
    IsTwoCartesianWithCell (algebraicSpaceStackMap i) v t (algebraicSpaceStackMap j) δ := by
  apply isTwoCartesianWithCell_iff_points.mpr
  refine ⟨fun _ _ _ _ _ _ _ => Subsingleton.elim _ _, ?_, ?_⟩
  · intro V x y a b _
    let W := V.as.unop
    have ht := (e.hom.as.app V).toNatTrans
    have hπ : π.hom.app V.as x.down.as = π.hom.app V.as y.down.as :=
      Discrete.eq_of_hom (inv (ht.app x) ≫ a ≫ ht.app y)
    have hj : j.hom.app V.as x.down.as = j.hom.app V.as y.down.as :=
      Discrete.eq_of_hom b
    have he : (AlgSpace.homFromSchemeEquiv W A).symm x.down.as =
        (AlgSpace.homFromSchemeEquiv W A).symm y.down.as := by
      apply sq.hom_ext
      · apply (AlgSpace.homFromSchemeEquiv W C).injective
        simpa only [AlgSpace.homFromSchemeEquiv_postcomp, Equiv.apply_symm_apply] using hj
      · apply (AlgSpace.homFromSchemeEquiv W B).injective
        simpa only [AlgSpace.homFromSchemeEquiv_postcomp, Equiv.apply_symm_apply] using hπ
    have hxy : x = y := ULift.ext (Discrete.ext ((AlgSpace.homFromSchemeEquiv W A).symm.injective he))
    exact ⟨eqToHom hxy, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · intro V a b θ
    let W := V.as.unop
    let x := (AlgSpace.homFromSchemeEquiv W B).symm a.down.as
    let y := (AlgSpace.homFromSchemeEquiv W C).symm b.down.as
    have h : y ≫ π' = x ≫ i := by
      apply (AlgSpace.homFromSchemeEquiv W D).injective
      simp only [x, y, AlgSpace.homFromSchemeEquiv_postcomp, Equiv.apply_symm_apply]
      exact (Discrete.eq_of_hom (θ ≫ (e'.hom.as.app V).toNatTrans.app b)).symm
    let z := sq.lift y x h
    let u := AlgSpace.homFromSchemeEquiv W A z
    have hj : j.hom.app V.as u = b.down.as := by
      rw [show j.hom.app V.as u = AlgSpace.homFromSchemeEquiv W C (z ≫ j) from
          (AlgSpace.homFromSchemeEquiv_postcomp W z j).symm,
        show z ≫ j = y from sq.lift_fst _ _ _]
      exact (AlgSpace.homFromSchemeEquiv W C).apply_symm_apply _
    have hπ : π.hom.app V.as u = a.down.as := by
      rw [show π.hom.app V.as u = AlgSpace.homFromSchemeEquiv W B (z ≫ π) from
          (AlgSpace.homFromSchemeEquiv_postcomp W z π).symm,
        show z ≫ π = x from sq.lift_snd _ _ _]
      exact (AlgSpace.homFromSchemeEquiv W B).apply_symm_apply _
    let l : (ofAlgSpace A).toSchPseudofunctor.obj V := ⟨⟨u⟩⟩
    have hl : ((algebraicSpaceStackMap π).app V).toFunctor.obj l = a :=
      ULift.ext (Discrete.ext hπ)
    have hr : ((algebraicSpaceStackMap j).app V).toFunctor.obj l = b :=
      ULift.ext (Discrete.ext hj)
    exact ⟨l, (e.hom.as.app V).toNatTrans.app l ≫ eqToHom hl, eqToHom hr, Subsingleton.elim _ _⟩

end HodgeAtoms.Stack
