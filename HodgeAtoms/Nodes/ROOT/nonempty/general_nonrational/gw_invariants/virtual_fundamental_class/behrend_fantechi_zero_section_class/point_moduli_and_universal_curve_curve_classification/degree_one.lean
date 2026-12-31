module
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import StacksFrontier.AlgebraicGeometry.Variety.Curve.PullbackDegree
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Curves.SecondCohomologyPullbackDegree
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Curves.Genus.Zero
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
universe u
namespace HodgeAtoms

/-- A morphism of finite flat finite presentation to a connected scheme, whose base change along
one point of the target is an isomorphism, is an isomorphism. -/
theorem isIso_of_isPullback_isIso {P X Y Z : Scheme.{u}} {a : P ⟶ X} {b : P ⟶ Z} {g : X ⟶ Y}
    {z : Z ⟶ Y} (h : IsPullback a b g z) [IsIso b] [Nonempty Z] [IsFinite g] [Flat g]
    [LocallyOfFinitePresentation g] [PreconnectedSpace Y] : IsIso g := by
  rw [Scheme.Hom.isIso_iff_finrank_eq]
  obtain ⟨o⟩ := ‹Nonempty Z›
  have h1 : g.finrank (z o) = 1 := by
    rw [← Scheme.Hom.finrank_of_isPullback a b g z h o, Scheme.Hom.finrank_eq_one_of_isIso b]
    rfl
  funext y
  rw [Pi.one_apply, ← h1]
  exact g.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace _ _

/-- A morphism from a smooth proper integral curve to the projective line over an algebraically
closed field, whose fibre over the origin of a chart is one reduced point and which is not
constant, is an isomorphism. -/
theorem isIso_of_isPullback_origin {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) [IsProper f] [SmoothOfRelativeDimension 1 f] [IsIntegral X]
    (g : X ⟶ projectiveLine K) (hg : g ≫ (projectiveLine K ↘ Spec (.of K)) = f)
    {x : Spec (.of K) ⟶ X} {b : Spec (.of K) ⟶ Spec (.of K)} [IsIso b]
    (z : Spec (.of K) ⟶ projectiveLine K) (h : IsPullback x b g z)
    (hnc : ¬ ∃ y, ∀ p : X, g p = y) : IsIso g := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have hP : SmoothOfRelativeDimension 1 (projectiveLine K ↘ Spec (.of K)) :=
    have : (Iso.refl (projectiveLine K)).hom.IsOver (Spec (.of K)) := ⟨Category.id_comp _⟩
    CategoryTheory.Iso.smoothOfRelativeDimension_one_of_projectiveLine
      (Iso.refl (projectiveLine K))
  have : Smooth (projectiveLine K ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  have : Stacks.AlgebraicGeometry.IsCurve K f :=
    { topologicalKrullDim_eq_one := by
        exact_mod_cast topologicalKrullDim_eq_of_smoothOfRelativeDimension f }
  have : Stacks.AlgebraicGeometry.IsCurve K (projectiveLine K ↘ Spec (.of K)) :=
    { topologicalKrullDim_eq_one := by
        exact_mod_cast topologicalKrullDim_eq_of_smoothOfRelativeDimension
          (projectiveLine K ↘ Spec (.of K)) }
  have : IsFinite g :=
    Stacks.AlgebraicGeometry.isFinite_of_not_constant K f _ g hg hnc
  have : Flat g := Stacks.EtaleCohomology.flat_of_not_constant f _ g hg hnc
  have : IsLocallyNoetherian (projectiveLine K) :=
    LocallyOfFiniteType.isLocallyNoetherian (projectiveLine K ↘ Spec (.of K))
  have : LocallyOfFinitePresentation g := inferInstance
  have : Nonempty (Spec (.of K)) := ⟨(⊥ : PrimeSpectrum K)⟩
  exact isIso_of_isPullback_isIso h
end HodgeAtoms
