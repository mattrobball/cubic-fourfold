module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.graded_novikov_completion
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import TauCeti.Algebra.Category.ModuleCat.Algebra

public noncomputable section

open CategoryTheory
open scoped DirectSum

namespace HodgeAtoms.EquivariantLoop

open NativeFilteredGradedModuleCompletion

variable (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
  (d : {a : ℕ // 0 < a} → ℕ)
  {M : Type} [AddCommMonoid M] (degM : M →+ ℤ) (energy : M →+ ℝ)
  {ι : Type} (degι : ι → ℤ)

/-- The coefficient of `Q^m` of an element of the graded Novikov completion, read off in each
total degree from the truncation at an energy level above that of `m`. -/
@[blueprint "novikov_coefficient"]
def novikovCoefficient (m : M) :
    gradedNovikovCompletion Y d degM energy degι →ₗ[ℂ] (ι →₀ borelBulkCompletion Y d) :=
  (DirectSum.toModule ℂ ℤ _ fun w =>
    (Submodule.liftQ _
      ((Finsupp.lapply m : FormalLoop.LoopPolynomials (borelBulkCompletion Y d) M ι →ₗ[ℂ] (ι →₀ borelBulkCompletion Y d)) ∘ₗ
        (FormalLoop.loopDegreePiece (NativeFilteredGradedModuleCompletion.piece (borelBulkDegreePiece Y d) (borelBulkFiltration Y d) (borelBulkFiltration_antitone Y d)) degM degι w).subtype)
      (by
        intro f hf
        by_contra hne
        have hm : ((⌊energy m⌋₊ + 1 : ℕ) : ℝ) ≤ energy m :=
          hf (Finsupp.mem_support_iff.2 hne)
        have h' := Nat.lt_floor_add_one (energy m)
        push_cast at hm
        linarith)) ∘ₗ
    limitProj (FormalLoop.loopDegreePiece (NativeFilteredGradedModuleCompletion.piece (borelBulkDegreePiece Y d) (borelBulkFiltration Y d) (borelBulkFiltration_antitone Y d)) degM degι) (novikovEnergyFiltration Y d energy ι)
      (novikovEnergyFiltration_antitone Y d energy) w (⌊energy m⌋₊ + 1)) ∘ₗ
  (equiv (FormalLoop.loopDegreePiece (NativeFilteredGradedModuleCompletion.piece (borelBulkDegreePiece Y d) (borelBulkFiltration Y d) (borelBulkFiltration_antitone Y d)) degM degι) (novikovEnergyFiltration Y d energy ι)
    (novikovEnergyFiltration_antitone Y d energy)).toLinearMap

/-- The coefficient of `Q^m` in the completed Laurent Novikov module, as an actual Laurent series. -/
@[blueprint "laurent_novikov_coefficient"]
def laurentNovikovCoefficient (m : M) :
    gradedLaurentNovikovCompletion Y d degM energy →ₗ[ℂ]
      LaurentSeries (borelBulkCompletion Y d) :=
  (DirectSum.toModule ℂ ℤ _ fun w =>
    (Submodule.liftQ _
      ((Finsupp.lapply m :
          LaurentNovikovModule M (borelBulkCompletion Y d) →ₗ[ℂ] LaurentSeries (borelBulkCompletion Y d)) ∘ₗ
        (laurentNovikovDegreePiece Y d degM w).subtype)
      (by
        intro f hf
        by_contra hne
        have hm : ((⌊energy m⌋₊ + 1 : ℕ) : ℝ) ≤ energy m :=
          hf (Finsupp.mem_support_iff.2 hne)
        have h' := Nat.lt_floor_add_one (energy m)
        push_cast at hm
        linarith)) ∘ₗ
    limitProj (laurentNovikovDegreePiece Y d degM)
      (laurentNovikovEnergyFiltration Y d energy)
      (laurentNovikovEnergyFiltration_antitone Y d energy) w (⌊energy m⌋₊ + 1)) ∘ₗ
  (equiv (laurentNovikovDegreePiece Y d degM)
    (laurentNovikovEnergyFiltration Y d energy)
    (laurentNovikovEnergyFiltration_antitone Y d energy)).toLinearMap

/-- The coefficient of `Q^m` in the completed strictly negative Laurent half. -/
@[blueprint "negative_laurent_novikov_coefficient"]
def negativeLaurentNovikovCoefficient (m : M) :
    gradedNegativeLaurentNovikovCompletion Y d degM energy →ₗ[ℂ]
      HahnSeries ℕ (borelBulkCompletion Y d) :=
  (DirectSum.toModule ℂ ℤ _ fun w =>
    (Submodule.liftQ _
      ((Finsupp.lapply m :
          NegativeLaurentNovikovModule M (borelBulkCompletion Y d) →ₗ[ℂ]
            HahnSeries ℕ (borelBulkCompletion Y d)) ∘ₗ
        (negativeLaurentNovikovDegreePiece Y d degM w).subtype)
      (by
        intro f hf
        by_contra hne
        have hm : ((⌊energy m⌋₊ + 1 : ℕ) : ℝ) ≤ energy m :=
          hf (Finsupp.mem_support_iff.2 hne)
        have h' := Nat.lt_floor_add_one (energy m)
        push_cast at hm
        linarith)) ∘ₗ
    limitProj (negativeLaurentNovikovDegreePiece Y d degM)
      (negativeLaurentNovikovEnergyFiltration Y d energy)
      (negativeLaurentNovikovEnergyFiltration_antitone Y d energy) w
      (⌊energy m⌋₊ + 1)) ∘ₗ
  (equiv (negativeLaurentNovikovDegreePiece Y d degM)
    (negativeLaurentNovikovEnergyFiltration Y d energy)
    (negativeLaurentNovikovEnergyFiltration_antitone Y d energy)).toLinearMap

end HodgeAtoms.EquivariantLoop
