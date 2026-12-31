module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.canonical_poincare_pairing
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear_public.BilinearShiftsDegree
import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.bulk_coefficient_public.BulkIndex
public import Hironaka.AnalyticSpace.KSpace
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.LinearAlgebra.FreeModule.PID
public import TauCeti.Algebra.Category.ModuleCat.Algebra
import TauCeti.GroupTheory.Finiteness
import TauCeti.RingTheory.GradedAlgebra.FiniteType
public import TauCeti.RingTheory.LocalRing.Basic
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicTopology.Cohomology.Basic

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

open FormalLoop

/-- The graded pieces of `H^*(F; ℂ)`. -/
abbrev OrdinaryPiece (F : Type) [TopologicalSpace F] (j : ℕ) : Type :=
  (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j

/-- The canonical comparison of the cohomology groups of the ring `H^*(F; ℂ)` with the groups on
which the Poincaré pairing is defined. -/
@[no_expose] def ordinaryCohomologyComparison (F : Type) [TopologicalSpace F] :
    (⨁ j, OrdinaryPiece F j) ≃ₗ[ℂ] ⨁ j, Singular.Cohomology ℂ (TopCat.of F) j :=
  DirectSum.congrLinearEquiv fun j =>
    (((Iso.refl _).trans
      ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) j).mapIso
        (Classical.choose (betti_hc_cochain_comparison ℂ) (TopCat.of F)))).toLinearEquiv :
      OrdinaryPiece F j ≃ₗ[ℂ] Singular.Cohomology ℂ (TopCat.of F) j)

/-- The Poincaré pairing `∫ α ∪ β` on the cohomology ring `H^*(Y; ℂ)`. -/
@[blueprint "ordinary_poincare_pairing", no_expose]
def ordinaryPoincarePairing (Y : SmoothProjectiveComplexVariety) :
    LinearMap.BilinForm ℂ (⨁ j, OrdinaryPiece (ComplexPoint Y.over) j) :=
  LinearMap.BilinForm.congr (ordinaryCohomologyComparison (ComplexPoint Y.over)).symm
    (canonicalPoincarePairing Y).1

/-- The Poincaré pairing on `H^*(Y; ℂ)` is nondegenerate. -/
theorem ordinaryPoincarePairing_nondegenerate (Y : SmoothProjectiveComplexVariety) :
    (ordinaryPoincarePairing Y).Nondegenerate :=
  (LinearMap.BilinForm.nondegenerate_congr_iff _).2 (canonicalPoincarePairing Y).2

/-- The graded pieces of `ℂ` in degree zero: `ℂ` for `j = 0` and zero otherwise. -/
def ScalarPiece : ℕ → Type
  | 0 => ℂ
  | _ + 1 => PUnit

/-- The additive group structure of the graded pieces of `ℂ`. -/
instance scalarPieceAddCommGroup : ∀ j, AddCommGroup (ScalarPiece j)
  | 0 => inferInstanceAs (AddCommGroup ℂ)
  | _ + 1 => inferInstanceAs (AddCommGroup PUnit)

/-- The complex vector space structure of the graded pieces of `ℂ`. -/
instance scalarPieceModule : ∀ j, Module ℂ (ScalarPiece j)
  | 0 => inferInstanceAs (Module ℂ ℂ)
  | _ + 1 => inferInstanceAs (Module ℂ PUnit)

/-- The inclusion of `ℂ` as the degree-zero piece. -/
@[no_expose] def scalarInclusion : ℂ →ₗ[ℂ] ⨁ j, ScalarPiece j :=
  DirectSum.lof ℂ ℕ ScalarPiece 0

/-- The Poincaré pairing on `H^*(Y; ℂ)` with values in `ℂ` placed in degree zero. -/
@[no_expose] def ordinaryGradedPairing (Y : SmoothProjectiveComplexVariety) :
    (⨁ j, OrdinaryPiece (ComplexPoint Y.over) j) →ₗ[ℂ]
      (⨁ j, OrdinaryPiece (ComplexPoint Y.over) j) →ₗ[ℂ] ⨁ j, ScalarPiece j :=
  (ordinaryPoincarePairing Y).compr₂ scalarInclusion

/-- The Poincaré pairing vanishes unless the degrees add up to the real dimension. -/
theorem ordinaryGradedPairing_shiftsDegree (Y : SmoothProjectiveComplexVariety) :
    EquivariantLoop.BilinearShiftsDegree (ordinaryGradedPairing Y)
      (-(2 * (TopologicalSpace.dim Y.over.left : ℤ))) := by
  intro u v x y
  by_cases h : u + v = 2 * TopologicalSpace.dim Y.over.left
  · exact Or.inr ⟨0, by push_cast; omega, _, rfl⟩
  · have hz : ordinaryPoincarePairing Y
        (DirectSum.lof ℂ ℕ (OrdinaryPiece (ComplexPoint Y.over)) u x)
        (DirectSum.lof ℂ ℕ (OrdinaryPiece (ComplexPoint Y.over)) v y) = 0 := by
      rw [ordinaryPoincarePairing, LinearMap.BilinForm.congr_apply, LinearEquiv.symm_symm]
      have hmap : ∀ (j : ℕ) (a : OrdinaryPiece (ComplexPoint Y.over) j),
          ∃ b, ordinaryCohomologyComparison (ComplexPoint Y.over)
            (DirectSum.lof ℂ ℕ (OrdinaryPiece (ComplexPoint Y.over)) j a) =
              DirectSum.of (fun j => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) j)
                j b := by
        intro j a
        rw [ordinaryCohomologyComparison, DirectSum.coe_congrLinearEquiv, DirectSum.lmap_lof]
        exact ⟨_, rfl⟩
      obtain ⟨x', hx'⟩ := hmap u x
      obtain ⟨y', hy'⟩ := hmap v y
      rw [hx', hy']
      let : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom :=
        inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
          Y.over.hom)
      exact (poincare_pairing (TopologicalSpace.dim Y.over.left) Y.over).choose_spec.2.2.1 u v
        x' y' h
    refine Or.inl ?_
    change scalarInclusion _ = 0
    rw [hz, map_zero]

end HodgeAtoms
