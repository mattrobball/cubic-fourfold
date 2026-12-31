module
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.monomial_action
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.monomial_pair.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction.homology
import TauCeti.CategoryTheory.Monoidal.Preadditive
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The derived actions of two characters at a separating point
have invertible difference on every object. -/
theorem bigJFixed_point_scalar {S : Scheme.{0}} (M : StackOver S) (_hM : IsDeligneMumford M.X)
    (t : Over.mk (𝟙 S) ⟶ (splitTorusOver S (ULift.{0} (Fin 1))).X)
    (χ ψ : Fin 1 → ℤ)
    (ht : IsUnit ((Scheme.Γ.map t.left.op) (splitTorusMonomial S χ) -
      (Scheme.Γ.map t.left.op) (splitTorusMonomial S ψ)))
    (X : DerivedCategory (DifferentialStackModules M.X)) :
    let f := M.toBase.vcomp (schemeStackMap t.left)
    IsIso (derivedUnitAction (Z := M.X) (dmMonomialEndo f χ) X -
      derivedUnitAction (Z := M.X) (dmMonomialEndo f ψ) X) := by
  intro f
  let a := dmMonomialEndo f χ
  let b := dmMonomialEndo f ψ
  have hu : IsIso (a - b) := by
    apply bigJFixed_monomial_pair
    intro U j
    unfold f
    let x := (U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2))
    let z := (M.toBase.app ⟨j.1⟩).toFunctor.obj x
    have hobj :
        (((M.toBase.vcomp (schemeStackMap t.left)).app ⟨j.1⟩).toFunctor.obj x) =
          ((schemeStackMap t.left).app ⟨j.1⟩).toFunctor.obj z := rfl
    rw [hobj,schemeStackMap_point_down_as,op_comp,Functor.map_comp]
    have H := ht.map (Scheme.Γ.map z.down.as.op).hom
    rw [map_sub] at H
    exact H
  apply (DerivedCategory.isIso_iff _ _).mpr
  intro n
  let Y := (DerivedCategory.homologyFunctor (DifferentialStackModules M.X) n).obj X
  have eq : (λ_ Y).inv ≫ ((a - b) ▷ Y) ≫ (λ_ Y).hom =
      ((λ_ Y).inv ≫ (a ▷ Y) ≫ (λ_ Y).hom) - ((λ_ Y).inv ≫ (b ▷ Y) ≫ (λ_ Y).hom) := by
    erw [sub_whiskerRight,Preadditive.sub_comp,Preadditive.comp_sub]
  erw [Functor.map_sub,homologyFunctor_map_derivedUnitAction,homologyFunctor_map_derivedUnitAction,← eq]
  infer_instance
end HodgeAtoms.Stack
