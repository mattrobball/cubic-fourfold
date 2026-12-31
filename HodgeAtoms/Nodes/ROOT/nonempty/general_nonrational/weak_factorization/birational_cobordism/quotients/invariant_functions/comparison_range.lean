module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.invariant_functions

/-!
# Pullbacks from the quotient are sections of the sheaf of invariant functions
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

/-- The pullback of a function along an invariant morphism is in the image of the sheaf of invariant
functions. -/
theorem app_mem_range_invariantFunctions {S : Scheme.{u}} {G : Over S} [MonObj G]
    {W Q : Scheme.{u}} (w : W ⟶ S) (q : Q ⟶ S) (act : ModObj G (Over.mk w))
    (pi : Over.mk w ⟶ Over.mk q)
    (invariant : letI := act; γ[G, Over.mk w] ≫ pi = snd G (Over.mk w) ≫ pi) (U : Q.Opens)
    (g : Γ(Q, U)) :
    pi.left.app U g ∈
      Set.range ((invariantFunctions w q act pi invariant).2.2.1.hom.app (.op U)) :=
  ⟨(invariantFunctions w q act pi invariant).2.1.hom.app (.op U) g,
    congrArg (fun k => k.hom.app (.op U) g) (invariantFunctions w q act pi invariant).2.2.2.1⟩

end HodgeAtoms
