module
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_summand_perfect
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory
open scoped MonObj Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory

/-- **The complex of an equivariant perfect obstruction theory is perfect.** Its derived object
has perfect amplitude in degrees -1 and 0. -/
theorem bigJFixed_equivariant_obstruction_perfect {S : Scheme.{0}} {G : Over S} [GrpObj G]
    {X Y : StackOver S} {f : StackInGroupoids.Hom X.X Y.X}
    {actX : DmStackGroupAction (S := S) (G := G) X.X X.toBase}
    {actY : DmStackGroupAction (S := S) (G := G) Y.X Y.toBase}
    {m : EquivariantDmStackMorphism X.X Y.X X.toBase Y.toBase f actX actY}
    {hX : IsDeligneMumford X.X} {hY : IsAlgebraicStack Y.X}
    {hGX : IsDeligneMumford (groupSchemeActionProduct G X).X}
    {hGY : IsAlgebraicStack (groupSchemeActionProduct G Y).X} {hFlat : Flat G.hom}
    (pot : EquivariantPerfectObstructionTheory m hX hY hGX hGY hFlat) :
    PerfectAmplitudeComplex X.X hX pot.E := by
  rw [EquivariantPerfectObstructionTheory.E_eq]
  exact bigJFixed_obstruction_perfect pot.underlying

end HodgeAtoms.Stack
