module
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.monomial_action
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.monomial_pair.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction.homology
import TauCeti.CategoryTheory.Monoidal.Preadditive
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.reynolds_data
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.monomial_pullback
public section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Equal monomial values on the two torus points give equal
endomorphisms of the unit on any test stack over the base. -/
theorem bigJFixed_point_reindex {S : Scheme.{0}} {Q : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom Q (schemeStack S))
    (t z : Over.mk (𝟙 S) ⟶ (splitTorusOver S (ULift.{0} (Fin 1))).X)
    (χ ψ : Fin 1 → ℤ)
    (h : (Scheme.Γ.map t.left.op) (splitTorusMonomial S χ) =
      (Scheme.Γ.map z.left.op) (splitTorusMonomial S ψ)) :
    dmMonomialEndo (p.vcomp (schemeStackMap t.left)) χ =
      dmMonomialEndo (p.vcomp (schemeStackMap z.left)) ψ := by
  let f := p.vcomp (schemeStackMap t.left)
  have hid : dmMonomialEndo f (0 : Fin 1 → ℤ) = 𝟙 _ := by
    apply dmMonomialEndo_eq_one_of_pullback
    intro U j
    rw [splitTorusMonomial_zero, map_one]
  refine (Category.comp_id _).symm.trans ?_
  rw [← hid]
  apply dmMonomialEndo_comp_of_pullback
  intro U j
  rw [splitTorusMonomial_zero, map_one, mul_one]
  let x := (U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2))
  let y := (p.app ⟨j.1⟩).toFunctor.obj x
  change (Scheme.Γ.map (((schemeStackMap z.left).app ⟨j.1⟩).toFunctor.obj y).down.as.op)
      (splitTorusMonomial S ψ) =
    (Scheme.Γ.map (((schemeStackMap t.left).app ⟨j.1⟩).toFunctor.obj y).down.as.op)
      (splitTorusMonomial S χ)
  rw [schemeStackMap_point_down_as, schemeStackMap_point_down_as, op_comp, op_comp,
    Functor.map_comp, Functor.map_comp]
  exact congrArg (fun v => (Scheme.Γ.map y.down.as.op) v) h.symm

end HodgeAtoms.Stack
