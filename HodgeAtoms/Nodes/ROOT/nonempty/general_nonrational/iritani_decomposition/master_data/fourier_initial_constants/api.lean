module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_vector_bundle_first_chern_class.api

public section

open CategoryTheory AlgebraicGeometry

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Zover[" X "," I "]" =>
  (Over.mk (Scheme.IdealSheafData.subschemeι I ≫ Over.hom X) : Over S)

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

/-- The geometric Fourier triple has the first scalar of the native Fourier pair. -/
theorem fourierInitialConstants_fst
    (X : Over S) [Smooth X.hom] [IsProjective X.hom] [AlgebraicGeometry.IsIntegral X.left]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme]
    (d r j : ℕ) (hr : 2 ≤ r)
    (hXdim : TauCeti.IsPureDimensional (d + r) X.left)
    (hZdim : TauCeti.IsPureDimensional d I.subscheme)
    [SmoothOfRelativeDimension d (Zover[X,I]).hom]
    [T2Space (ComplexPoint Zover[X,I])]
    [SecondCountableTopology (ComplexPoint Zover[X,I])] :
    (fourierInitialConstants X I d r j hr hXdim hZdim).1 =
      (fourierInitialScalars r j hr
        (HodgeAtoms.BlowupCoefficientRings.laurentGradedCompletion ℂ 2
          (by norm_num) (if Even (r : ℤ) then -2 else -1)
          (by split_ifs <;> norm_num))).1 := by
  rw [fourierInitialConstants.eq_def]

/-- The third component of the geometric Fourier triple is a complex scalar multiple of
the complex integral first Chern class of an algebraic line bundle on the center: the
determinant line bundle of the normal bundle. -/
theorem fourierInitialConstants_snd_exists_lineBundle
    (X : Over S) [Smooth X.hom] [IsProjective X.hom] [AlgebraicGeometry.IsIntegral X.left]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme]
    (d r j : ℕ) (hr : 2 ≤ r)
    (hXdim : TauCeti.IsPureDimensional (d + r) X.left)
    (hZdim : TauCeti.IsPureDimensional d I.subscheme)
    [SmoothOfRelativeDimension d (Zover[X,I]).hom]
    [T2Space (ComplexPoint Zover[X,I])]
    [SecondCountableTopology (ComplexPoint Zover[X,I])] :
    ∃ (c : ℂ) (L : TauCeti.AlgebraicGeometry.InvertibleSheaf (Zover[X,I]).left),
      (fourierInitialConstants X I d r j hr hXdim hZdim).2.2 =
        c • HodgeAtoms.complexIntegralClass (TopCat.of (ComplexPoint Zover[X,I])) 2
          (HodgeAtoms.algebraicLineBundleFirstChernClass Zover[X,I] d L) := by
  rw [fourierInitialConstants.eq_def]
  dsimp only []
  rw [HodgeAtoms.algebraicVectorBundleFirstChernClass_def]
  exact ⟨hScalar r j, _, rfl⟩

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
