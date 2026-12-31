module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_map
public section
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open SimplicialSpaceEtaleSite
theorem bigJFixed_base_heq {U V W : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{0}}
      {x : V ⟶ U} {y : W ⟶ V} {z : W ⟶ U} (ha : V = U) (hb : W = V)
      (hx : HEq x (𝟙 U)) (hy : HEq y (𝟙 V)) (hh : z = y ≫ x) : HEq z (𝟙 U) := by
    subst W V
    rw [hh, eq_of_heq hx, eq_of_heq hy, Category.id_comp]
end HodgeAtoms.Stack
