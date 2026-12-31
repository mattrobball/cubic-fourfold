module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Cones
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- Transport an equivariant inclusion along identification of the ambient stack
and its projection, while retaining the original underlying inclusion. -/
theorem equivariantInclusion_of_ambientEq {B : Scheme.{0}} {X C N M : StackInGroupoids.{0}}
    {πX : StackInGroupoids.Hom X (schemeStack B)} {πC : StackInGroupoids.Hom C X}
    {πN : StackInGroupoids.Hom N X} {πM : StackInGroupoids.Hom M X}
    {A : PointedContractingA1Action X C πC πX} {D : PointedContractingA1Action X M πM πX}
    (e : N = M) (h : (e ▸ πN : StackInGroupoids.Hom M X) = πM)
    (i : StackInGroupoids.Hom C N) (j : EquivariantMorphism A D)
    (hj : j.φ = (e ▸ i : StackInGroupoids.Hom C M)) :
    ∃ eq : (⟨N, πN⟩ : Σ V : StackInGroupoids.{0}, StackInGroupoids.Hom V X) = ⟨M, πM⟩,
      ∃ k : EquivariantMorphism A
        (cast (congrArg (fun V => PointedContractingA1Action X V.1 V.2 πX) eq.symm) D),
        k.φ = i := by
  subst M
  cases h
  exact ⟨rfl, j, hj⟩

end HodgeAtoms
