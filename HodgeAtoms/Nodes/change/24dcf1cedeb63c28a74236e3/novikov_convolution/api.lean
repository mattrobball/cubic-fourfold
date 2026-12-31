module

public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».novikov_convolution
import all HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».novikov_convolution

public section
namespace HodgeAtoms.EquivariantLoop

variable {Y₁ Y₂ Y₃ : Type} [TopologicalSpace Y₁] [MulAction ℂˣ Y₁] [ContinuousSMul ℂˣ Y₁]
  [TopologicalSpace Y₂] [MulAction ℂˣ Y₂] [ContinuousSMul ℂˣ Y₂]
  [TopologicalSpace Y₃] [MulAction ℂˣ Y₃] [ContinuousSMul ℂˣ Y₃]
  {d : {a : ℕ // 0 < a} → ℕ} {M : Type} [AddCommMonoid M]

/-- Convolution of Laurent Novikov monomials adds their exponents. -/
theorem laurentNovikovConvolution_single
    (b : borelBulkCompletion Y₁ d →ₗ[ℂ] borelBulkCompletion Y₂ d →ₗ[ℂ] borelBulkCompletion Y₃ d)
    (m m' : M) (i j : ℤ) (x : borelBulkCompletion Y₁ d) (y : borelBulkCompletion Y₂ d) :
    laurentNovikovConvolution b (Finsupp.single m (HahnSeries.single i x))
      (Finsupp.single m' (HahnSeries.single j y)) =
        Finsupp.single (m+m') (HahnSeries.single (i+j) (b x y)) := by
  simp only [laurentNovikovConvolution, finsuppConvolution_single, LinearMap.compl₁₂_apply,
    LinearEquiv.coe_coe, HahnModule.ofLinearEquiv_apply, HahnModule.convolution_single_single]

/-- Convolution of single Novikov classes with arbitrary Laurent series. -/
theorem laurentNovikovConvolution_single_series
    (b : borelBulkCompletion Y₁ d →ₗ[ℂ] borelBulkCompletion Y₂ d →ₗ[ℂ] borelBulkCompletion Y₃ d)
    (m m' : M) (x : LaurentSeries (borelBulkCompletion Y₁ d))
    (y : LaurentSeries (borelBulkCompletion Y₂ d)) :
    laurentNovikovConvolution b (Finsupp.single m x) (Finsupp.single m' y) =
      Finsupp.single (m + m') (HahnModule.convolution ℤ b (HahnModule.of ℂ x)
        (HahnModule.of ℂ y)) := by
  simp only [laurentNovikovConvolution, finsuppConvolution_single, LinearMap.compl₁₂_apply,
    LinearEquiv.coe_coe, HahnModule.ofLinearEquiv_apply]

/-- Convolution of polynomial Novikov monomials adds their exponents. -/
theorem novikovConvolution_single
    {ι₁ ι₂ ι₃ : Type} (op : ι₁ → ι₂ → ι₃)
    (b : borelBulkCompletion Y₁ d →ₗ[ℂ] borelBulkCompletion Y₂ d →ₗ[ℂ] borelBulkCompletion Y₃ d)
    (m m' : M) (i : ι₁) (j : ι₂) (x : borelBulkCompletion Y₁ d) (y : borelBulkCompletion Y₂ d) :
    novikovConvolution op b (Finsupp.single m (Finsupp.single i x))
      (Finsupp.single m' (Finsupp.single j y)) =
        Finsupp.single (m+m') (Finsupp.single (op i j) (b x y)) := by
  simp only [novikovConvolution, finsuppConvolution_single]


open NativeFilteredGradedModuleCompletion

variable (degM : M →+ ℤ) (energy : M →+ ℝ)
  {ι₁ ι₂ ι₃ : Type} (deg₁ : ι₁ → ℤ) (deg₂ : ι₂ → ℤ) (deg₃ : ι₃ → ℤ)

theorem completedLaurentNovikovConvolution_eq_map (he : ∀ m, 0 ≤ energy m)
    (b : borelBulkCompletion Y₁ d →ₗ[ℂ] borelBulkCompletion Y₂ d →ₗ[ℂ]
      borelBulkCompletion Y₃ d)
    (c : ℤ) (hb : ∀ u v x y, x ∈ coefficientPiece Y₁ d u → y ∈ coefficientPiece Y₂ d v →
      b x y ∈ coefficientPiece Y₃ d (u + v + c)) :
    completedLaurentNovikovConvolution degM energy he b c hb =
    bilinearMap
    (laurentNovikovDegreePiece Y₁ d degM)
      (laurentNovikovEnergyFiltration Y₁ d energy)
      (laurentNovikovEnergyFiltration_antitone Y₁ d energy)
    (laurentNovikovDegreePiece Y₂ d degM)
      (laurentNovikovEnergyFiltration Y₂ d energy)
      (laurentNovikovEnergyFiltration_antitone Y₂ d energy)
    (laurentNovikovDegreePiece Y₃ d degM)
      (laurentNovikovEnergyFiltration Y₃ d energy)
      (laurentNovikovEnergyFiltration_antitone Y₃ d energy)
    (laurentNovikovConvolution b) c
    (laurentNovikovConvolution_mem degM b c hb)
    (laurentNovikovConvolution_filtration_left energy he b)
    (laurentNovikovConvolution_filtration_right energy he b) := by rfl

theorem completedNovikovConvolution_eq_map (he : ∀ m, 0 ≤ energy m) (op : ι₁ → ι₂ → ι₃)
    (hop : ∀ i j, deg₃ (op i j) = deg₁ i + deg₂ j)
    (b : borelBulkCompletion Y₁ d →ₗ[ℂ] borelBulkCompletion Y₂ d →ₗ[ℂ] borelBulkCompletion Y₃ d)
    (c : ℤ) (hb : ∀ u v x y, x ∈ coefficientPiece Y₁ d u → y ∈ coefficientPiece Y₂ d v →
      b x y ∈ coefficientPiece Y₃ d (u + v + c)) :
    completedNovikovConvolution degM energy deg₁ deg₂ deg₃ he op hop b c hb =
    bilinearMap
    (FormalLoop.loopDegreePiece (NativeFilteredGradedModuleCompletion.piece (borelBulkDegreePiece Y₁ d) (borelBulkFiltration Y₁ d) (borelBulkFiltration_antitone Y₁ d)) degM deg₁) (novikovEnergyFiltration Y₁ d energy ι₁)
    (novikovEnergyFiltration_antitone Y₁ d energy)
    (FormalLoop.loopDegreePiece (NativeFilteredGradedModuleCompletion.piece (borelBulkDegreePiece Y₂ d) (borelBulkFiltration Y₂ d) (borelBulkFiltration_antitone Y₂ d)) degM deg₂) (novikovEnergyFiltration Y₂ d energy ι₂)
    (novikovEnergyFiltration_antitone Y₂ d energy)
    (FormalLoop.loopDegreePiece (NativeFilteredGradedModuleCompletion.piece (borelBulkDegreePiece Y₃ d) (borelBulkFiltration Y₃ d) (borelBulkFiltration_antitone Y₃ d)) degM deg₃) (novikovEnergyFiltration Y₃ d energy ι₃)
    (novikovEnergyFiltration_antitone Y₃ d energy)
    (novikovConvolution op b) c
    (novikovConvolution_mem degM deg₁ deg₂ deg₃ op hop b c hb)
    (novikovConvolution_filtration_left energy he op b)
    (novikovConvolution_filtration_right energy he op b) := by rfl

end HodgeAtoms.EquivariantLoop
