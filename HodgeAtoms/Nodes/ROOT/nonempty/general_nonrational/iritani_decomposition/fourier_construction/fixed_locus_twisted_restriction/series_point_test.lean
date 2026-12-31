module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_cotangent_zero
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.fundamental
import Mathlib.Analysis.Complex.Polynomial.Basic
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory

local notation "base" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "pt" => (⟨schemeStack base, schemeStackMap (𝟙 base)⟩ : StackOver base)

/-- **The complex point as a test stack.** The stack of the complex point over itself is a
separated Deligne-Mumford stack of finite type, it has a geometric point, every presentation of
its cotangent complex over the point gives a zero object, and it maps over the base to every
separated Deligne-Mumford stack of finite type that has a geometric point. -/
theorem bigJFixed_series_point_test :
    IsSeparatedDMFiniteType pt ∧ Nonempty (GeometricPoint (pt).X) ∧
    (∀ (O : RelativeDmCotangentPresentation (pt).toBase) (hX : IsDeligneMumford (pt).X)
      (hS : IsAlgebraicStack (schemeStack base)), IsZero (O.cotangentObject hX hS)) ∧
    ∀ (G : StackOver base) (_ : IsSeparatedDMFiniteType G) (_ : GeometricPoint G.X),
      Nonempty (StackOver.Hom pt G) := by
  have : IsSeparated (Over.mk (𝟙 base)).hom := inferInstanceAs (IsSeparated (𝟙 base))
  have : QuasiCompact (Over.mk (𝟙 base)).hom := inferInstanceAs (QuasiCompact (𝟙 base))
  have : LocallyOfFiniteType (Over.mk (𝟙 base)).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 base))
  refine ⟨?_, ⟨GeometricPoint.mk ℂ (𝟙 (schemeStack base))⟩,
    fun O hX hS => bigJFixed_point_cotangent_zero base rfl O hX hS,
    fun G hG p => bigJFixed_series_point G hG p⟩
  exact schemeStackSeparatedDMFiniteType (Over.mk (𝟙 base))

end HodgeAtoms.Stack
