module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_map
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_refinement_base_change.isTwoCartesianWithCell_identity

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Pull back a section, retaining the Cartesian square of the two sections. -/
theorem exists_section_of_twoCartesian
    {W V U M : StackInGroupoids.{u}}
    {f : W.toSchPseudofunctor ⟶ V.toSchPseudofunctor}
    {g : W.toSchPseudofunctor ⟶ U.toSchPseudofunctor}
    {q : V.toSchPseudofunctor ⟶ M.toSchPseudofunctor}
    {p : U.toSchPseudofunctor ⟶ M.toSchPseudofunctor}
    (h : IsTwoCartesian (A := W) (B := V) (C := U) (D := M) f g q p)
    (s : M.toSchPseudofunctor ⟶ U.toSchPseudofunctor) (ε : s ≫ p ≅ 𝟙 _) :
    ∃ z : V.toSchPseudofunctor ⟶ W.toSchPseudofunctor,
      Nonempty (z ≫ f ≅ 𝟙 _) ∧ Nonempty (z ≫ g ≅ q ≫ s) ∧
      IsTwoCartesian (A := V) (B := M) (C := W) (D := U) q z s g := by
  obtain ⟨δ, hδ⟩ := exists_twoCartesianCell h
  let ρ : q ≫ 𝟙 _ ≅ 𝟙 _ ≫ q := ((λ_ q) ≪≫ (ρ_ q).symm).symm
  let θ : (q ≫ s) ≫ p ≅ 𝟙 _ ≫ q :=
    (α_ q s p) ≪≫ Bicategory.whiskerLeftIso q ε ≪≫ ρ
  obtain ⟨z, α, β, hz⟩ := exists_lift_of_withCell (withCell_symm hδ) (q ≫ s) (𝟙 _) θ
  refine ⟨z, ⟨β⟩, ⟨α⟩, ?_⟩
  have hρ := withCell_symm (isTwoCartesianWithCell_identity (X := V) (S := M) q)
  apply isTwoCartesian_of_withCell
    (withCell_cancel (withCell_symm hδ) hρ (e := s) (e₁ := z) ε.hom β.hom α.symm ?_)
  intro T x
  have hi : cellAt α.inv T x ≫ cellAt α.hom T x = 𝟙 _ :=
    congrArg (fun m => cellAt m T x) α.inv_hom_id
  have ht : cellAt θ.hom T x =
      cellAt ε.hom T ((q.app T).toFunctor.obj x) ≫ cellAt ρ.hom T x := by
    change 𝟙 _ ≫ _ = _
    exact Category.id_comp _
  change (p.app T).toFunctor.map (cellAt α.inv T x) ≫ _ = _
  rw [← hz T x, ← Category.assoc, ← Functor.map_comp, hi, (p.app T).toFunctor.map_id]
  exact (Category.id_comp _).trans ht

end HodgeAtoms.Stack
