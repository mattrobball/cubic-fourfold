module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Chart.spaceRep_bicategoricalEquivalence_fiberwise.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.two_fibre_product_space_base_change

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- A map out of an algebraic-space model whose underlying strong transformation is the
forward bicategorical equivalence of a space representation is a fiberwise equivalence. -/
theorem isFiberwiseEquiv_of_spaceRep_equivalence
    {E Base : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom E Base)
    {T : Scheme.{u}}
    (g : StackInGroupoids.Hom (schemeStack T) Base)
    (R : SpaceRep f g) (X : AlgSpace.{u})
    (hX : X = ⟨R.space, R.isAlgebraicSpace⟩)
    (r : StackInGroupoids.Hom (ofAlgSpace X) (twoFibreProductStack f g))
    (hr : r = (by
      have h : (ofAlgSpace X).toSchPseudofunctor =
          CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space := by
        cases hX
        rfl
      exact Eq.ndrec (motive := fun F₀ : SchPseudofunctor.{u} =>
        Pseudofunctor.StrongTrans F₀ (TauCeti.Stack.twoFiberProduct f g))
        R.bicategoricalEquivalence.hom h.symm)) :
    r.IsFiberwiseEquiv := by
  cases hX
  rw [TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  intro S
  rw [hr]
  exact SpaceRep.bicategoricalEquivalence_hom_isFiberwiseEquiv R S

end HodgeAtoms.Stack
