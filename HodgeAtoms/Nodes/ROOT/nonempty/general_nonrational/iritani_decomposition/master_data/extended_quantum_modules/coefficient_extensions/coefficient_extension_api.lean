module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped BigOperators Classical TensorProduct

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

local notation "Base" => Spec (CommRingCat.of ℂ)

/-- A linear functional lies in the interior of the dual of `C` when it lies in the
interior of the functionals nonnegative on `C`, for the topology induced from the
pointwise function topology. `abbrev` because this is that interior membership. -/
abbrev coefficientInteriorDual {Λ : Type*} [AddCommGroup Λ]
    (C : AddSubmonoid Λ) (ℓ : Λ →+ ℝ) : Prop :=
  ℓ ∈ @interior (Λ →+ ℝ)
    (TopologicalSpace.induced (fun f : Λ →+ ℝ => (f : Λ → ℝ)) inferInstance)
    {f | ∀ c : C, 0 ≤ f c.val}

/-- Nonnegativity on a cone of a functional that is strictly positive off zero. -/
theorem coefficientWeightNonneg {Λ : Type*} [AddCommGroup Λ]
    {C : AddSubmonoid Λ} {ℓ : Λ →+ ℝ}
    (hℓ : ∀ x ∈ C, x ≠ 0 → 0 < ℓ x) (x : C) :
    0 ≤ ℓ x.val := by
  by_cases h : x.val = 0
  · rw [h, map_zero]
  · exact (hℓ x.val x.property h).le

/-- The equivariant curve lattice of the degeneration, with the standard projective-line
scaling action. `abbrev` because this is that lattice, named for the coefficient API. -/
noncomputable abbrev coefficientCurveLattice
    (X : SmoothProjectiveComplexVariety)
    (I : X.over.left.IdealSheafData) [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I) :=
  equivariantCurveLattice ℂ X.over I r hr hcodim (standardProjectiveLineScalingAction Base) g

/-- The coefficient lattice `N₁(X) × ℤ³`. `abbrev` because this is a pure renaming of
that product. -/
abbrev coefficientLatticeType (X : SmoothProjectiveComplexVariety) :=
  (oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) × (Fin 3 → ℤ)

/-- The effective cone of the base in the coefficient lattice. `abbrev` because this is
the base cone projection of `coefficientCurveLattice`. -/
noncomputable abbrev coefficientConeX
    (X : SmoothProjectiveComplexVariety)
    (I : X.over.left.IdealSheafData) [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I) :
    AddSubmonoid (coefficientLatticeType X) :=
  (coefficientCurveLattice X I r hr hcodim g).2.1.2.1

/-- The effective cone of the blowup in the coefficient lattice. `abbrev` because this is
the blowup cone projection of `coefficientCurveLattice`. -/
noncomputable abbrev coefficientConeXt
    (X : SmoothProjectiveComplexVariety)
    (I : X.over.left.IdealSheafData) [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I) :
    AddSubmonoid (coefficientLatticeType X) :=
  (coefficientCurveLattice X I r hr hcodim g).2.1.2.2

end HodgeAtoms
