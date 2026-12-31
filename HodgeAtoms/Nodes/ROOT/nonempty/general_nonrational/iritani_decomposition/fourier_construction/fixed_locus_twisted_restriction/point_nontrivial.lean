module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_scalar
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.reynolds_data
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.monomial_pullback
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction
public import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.Hom
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
public section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
/-- The trivial character acts by the identity, on every test stack. -/
theorem bigJFixed_point_trivial {S : Scheme.{0}} {Q : StackInGroupoids.{0}}
    (g : StackInGroupoids.Hom Q (schemeStack (splitTorusOver S (ULift.{0} (Fin 1))).X.left))
    (A : DerivedCategory (DifferentialStackModules Q)) :
    derivedUnitAction (Z := Q) (dmMonomialEndo g (0 : Fin 1 → ℤ)) A = 𝟙 A := by
  have h : dmMonomialEndo g (0 : Fin 1 → ℤ) = 𝟙 _ := by
    apply dmMonomialEndo_eq_one_of_pullback
    intro U j
    rw [splitTorusMonomial_zero,map_one]
  rw [h,derivedUnitAction_id]

/-- Evaluate at the separating point through the actual comparison map.
A nontrivial character differs invertibly from the identity, also on a
proper substack or an empty test stack. -/
theorem bigJFixed_point_nontrivial {S : Scheme.{0}} {Q F : StackOver S}
    (hQ : IsDeligneMumford Q.X) (w : StackOver.Hom Q F)
    (t : Over.mk (𝟙 S) ⟶ (splitTorusOver S (ULift.{0} (Fin 1))).X)
    (χ : Fin 1 → ℤ)
    (ht : IsUnit ((Scheme.Γ.map t.left.op) (splitTorusMonomial S χ) - 1))
    (A : DerivedCategory (DifferentialStackModules Q.X)) :
    let g := w.left.vcomp (F.toBase.vcomp (schemeStackMap t.left))
    IsIso (𝟙 A - derivedUnitAction (Z := Q.X) (dmMonomialEndo g χ) A) := by
  intro g
  let g' := Q.toBase.vcomp (schemeStackMap t.left)
  have he : g = g' := by
    let k := (w.left.vcomp F.toBase).vcomp (schemeStackMap t.left)
    have e : g = k := strongTrans_eq_of_pt (P := yoneda.obj _) (η := g) (θ := k) (fun _ _ => rfl)
    exact e.trans (congrArg (fun p => Pseudofunctor.StrongTrans.vcomp p (schemeStackMap t.left))
      (show w.left.vcomp F.toBase = Q.toBase from Over.w w))
  refine Eq.subst (motive := fun a => IsIso (𝟙 A -
    derivedUnitAction (Z := Q.X) (dmMonomialEndo a χ) A)) he.symm ?_
  refine Eq.subst (motive := fun a => IsIso (a -
    derivedUnitAction (Z := Q.X) (dmMonomialEndo g' χ) A)) (bigJFixed_point_trivial g' A) ?_
  refine bigJFixed_point_scalar Q hQ t (0 : Fin 1 → ℤ) χ ?_ A
  rw [splitTorusMonomial_zero,map_one,← neg_sub]
  exact ht.neg

end HodgeAtoms.Stack
