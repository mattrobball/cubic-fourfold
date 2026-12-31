module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_domain
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.perfect_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.sum_mapped_boundary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dm_stack_derived_pullback_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le
import Mathlib.CategoryTheory.Triangulated.Functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_factor

public section
namespace HodgeAtoms.Stack
open AlgebraicGeometry CategoryTheory Limits Pretriangulated DerivedCategory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X



/-- Rotate the cotangent triangle back to start at change of base. -/
theorem bigJFixed_transitivity_distinguished {X B S : StackInGroupoids.{0}}
    {p : St X ⟶ St B} {h : St B ⟶ St S}
    {hX : IsDeligneMumford X} {hB : IsAlgebraicStack B} {hS : IsAlgebraicStack S}
    {P : RelativeDmCotangentPresentation p} {F : RelativeDmCotangentPresentation (p ≫ h)}
    (T : StackCotangentTransitivityForComposite p h hX hB hS P F) :
    Triangle.mk (relativeDmCotangentChangeBaseMap h _ T.chartComparison hX hB hS)
      T.transitivity T.middle ∈ distTriang _ := by
  apply (rotate_distinguished_triangle _).mpr
  have h₀ := T.distinguished
  rw [T.boundary_eq] at h₀
  exact h₀

/-- The pulled cotangent triangle has the transported middle map as its third arrow. -/
theorem bigJFixed_mapped_transitivity {X B S : StackInGroupoids.{0}}
    {p : St X ⟶ St B} {h : St B ⟶ St S}
    {hX : IsDeligneMumford X} {hB : IsAlgebraicStack B} {hS : IsAlgebraicStack S}
    {P : RelativeDmCotangentPresentation p} {F : RelativeDmCotangentPresentation (p ≫ h)}
    (T : StackCotangentTransitivityForComposite p h hX hB hS P F)
    {W : StackInGroupoids.{0}} (hW : IsDeligneMumford W) (x : St W ⟶ St X) :
    let R := dmStackDerivedPullback x hX hW
    ∃ _cx : R.CommShift ℤ, R.IsTriangulated ∧
      Triangle.mk (R.map (relativeDmCotangentChangeBaseMap h _ T.chartComparison hX hB hS))
        (R.map T.transitivity) (R.map T.middle ≫ (R.commShiftIso 1).hom.app _) ∈ distTriang _ := by
  intro R
  obtain ⟨⟨cx,tx⟩,_⟩ := dmStackDerivedPullback_isTriangulated_isLE x hX hW
  exact ⟨cx,tx,R.map_distinguished _ (bigJFixed_transitivity_distinguished T)⟩

end HodgeAtoms.Stack
