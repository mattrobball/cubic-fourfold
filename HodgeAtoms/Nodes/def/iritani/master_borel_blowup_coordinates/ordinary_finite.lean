module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Basic
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_cohomology.rational_complex_finrank_of_isManifold
import TauCeti.Geometry.Manifold.Morse.CWModel
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)

/-- The ordinary complex singular cohomology of the complex points of a smooth
projective integral variety over `ℂ` is finite-dimensional in every degree. -/
theorem moduleFinite_singularCohomology_complexPoint (Y : Over S)
    [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (m : ℕ) :
    Module.Finite ℂ ((TopCat.of (ComplexPoint Y)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) m) := by
  obtain ⟨d, hd⟩ := Smooth.exists_smoothOfRelativeDimension (f := Y.hom)
  haveI : SmoothOfRelativeDimension d Y.hom := hd
  have hC : IsManifold (modelWithCornersSelf ℂ (Fin d → ℂ)) ⊤ (ComplexPoint Y) :=
    ComplexPoint.isManifold_omega Y d
  haveI : IsManifold (modelWithCornersSelf ℂ (Fin d → ℂ)) ⊤ (ComplexPoint Y) := hC
  haveI : CompactSpace (ComplexPoint Y) := IsProjective.complexPoint_compactSpace (X := Y)
  haveI : T2Space (ComplexPoint Y) := IsProjective.complexPoint_t2Space (X := Y)
  have hR : IsManifold (modelWithCornersSelf ℝ (Fin d → ℂ)) ⊤ (ComplexPoint Y) :=
    IsManifold.restrictScalars_of_ne_zero ⊤ (by simp) hC
  haveI hR' : IsManifold (modelWithCornersSelf ℝ (Fin d → ℂ)) ⊤ (ComplexPoint Y) := hR
  haveI : TauCeti.FiniteCWType (ComplexPoint Y) :=
    TauCeti.FiniteCWType.of_isManifold (ComplexPoint Y)
      (modelWithCornersSelf ℝ (Fin d → ℂ))
  have hhom : FiniteDimensional ℂ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℂ) m).obj
        (ModuleCat.of ℂ ℂ)).obj (TopCat.of (ComplexPoint Y))) := by
    show FiniteDimensional ℂ
      (((TauCeti.singularChains ℂ).obj (TopCat.of (ComplexPoint Y))).homology m)
    infer_instance
  haveI : FiniteDimensional ℂ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℂ) m).obj
        (ModuleCat.of ℂ ℂ)).obj (TopCat.of (ComplexPoint Y))) := hhom
  exact Module.Finite.equiv
    ((TopCat.of (ComplexPoint Y)).singularCohomologyDualEquiv m).symm

/-- For a smooth projective integral variety over `ℂ`, the rational and complex
finranks of the ordinary singular cohomology of its complex points agree in
every degree. -/
theorem finrank_rat_eq_complex_complexPoint (Y : Over S)
    [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (m : ℕ) :
    Module.finrank ℚ ((TopCat.of (ComplexPoint Y)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) m) =
      Module.finrank ℂ ((TopCat.of (ComplexPoint Y)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) m) := by
  obtain ⟨d, hd⟩ := Smooth.exists_smoothOfRelativeDimension (f := Y.hom)
  haveI : SmoothOfRelativeDimension d Y.hom := hd
  have hC : IsManifold (modelWithCornersSelf ℂ (Fin d → ℂ)) ⊤ (ComplexPoint Y) :=
    ComplexPoint.isManifold_omega Y d
  haveI : IsManifold (modelWithCornersSelf ℂ (Fin d → ℂ)) ⊤ (ComplexPoint Y) := hC
  haveI : CompactSpace (ComplexPoint Y) := IsProjective.complexPoint_compactSpace (X := Y)
  haveI : T2Space (ComplexPoint Y) := IsProjective.complexPoint_t2Space (X := Y)
  have hR : IsManifold (modelWithCornersSelf ℝ (Fin d → ℂ)) ⊤ (ComplexPoint Y) :=
    IsManifold.restrictScalars_of_ne_zero ⊤ (by simp) hC
  haveI : IsManifold (modelWithCornersSelf ℝ (Fin d → ℂ)) ⊤ (ComplexPoint Y) := hR
  exact singularCohomology_finrank_rat_eq_complex_of_isManifold
    (modelWithCornersSelf ℝ (Fin d → ℂ)) (ComplexPoint Y) m

/-- The ordinary complex singular cohomology of the complex points of a
projective variety of given smooth relative dimension is finite-dimensional
in every degree. -/
theorem moduleFinite_singularCohomology_complexPoint_of_dim (W : Over S) (d : ℕ)
    [SmoothOfRelativeDimension d W.hom] [IsProjective W.hom] (j : ℕ) :
    Module.Finite ℂ ((TopCat.of (ComplexPoint W)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j) := by
  have hC : IsManifold (modelWithCornersSelf ℂ (Fin d → ℂ)) ⊤ (ComplexPoint W) :=
    ComplexPoint.isManifold_omega W d
  haveI : IsManifold (modelWithCornersSelf ℂ (Fin d → ℂ)) ⊤ (ComplexPoint W) := hC
  haveI : CompactSpace (ComplexPoint W) := IsProjective.complexPoint_compactSpace (X := W)
  haveI : T2Space (ComplexPoint W) := IsProjective.complexPoint_t2Space (X := W)
  have hR : IsManifold (modelWithCornersSelf ℝ (Fin d → ℂ)) ⊤ (ComplexPoint W) :=
    IsManifold.restrictScalars_of_ne_zero ⊤ (by simp) hC
  haveI : IsManifold (modelWithCornersSelf ℝ (Fin d → ℂ)) ⊤ (ComplexPoint W) := hR
  haveI : TauCeti.FiniteCWType (ComplexPoint W) :=
    TauCeti.FiniteCWType.of_isManifold (ComplexPoint W)
      (modelWithCornersSelf ℝ (Fin d → ℂ))
  have hhom : FiniteDimensional ℂ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℂ) j).obj
        (ModuleCat.of ℂ ℂ)).obj (TopCat.of (ComplexPoint W))) := by
    show FiniteDimensional ℂ
      (((TauCeti.singularChains ℂ).obj (TopCat.of (ComplexPoint W))).homology j)
    infer_instance
  haveI : FiniteDimensional ℂ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℂ) j).obj
        (ModuleCat.of ℂ ℂ)).obj (TopCat.of (ComplexPoint W))) := hhom
  exact Module.Finite.equiv
    ((TopCat.of (ComplexPoint W)).singularCohomologyDualEquiv j).symm

end HodgeAtoms
