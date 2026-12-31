module

public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
import all HodgeAtoms.Nodes.«def».chern_operations_dm_stacks

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
universe u

/-- A unit presentation of the total Segre series computes every Chern coefficient. -/
theorem chernOperationsDMStacks_coeff_of_unit
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (u : (PowerSeries (Module.End ℚ
      (DirectSum ℤ (fun d => rationalChowGroup Y.X d))))ˣ)
    (hu : (u : PowerSeries (Module.End ℚ
        (DirectSum ℤ (fun d => rationalChowGroup Y.X d)))) =
      PowerSeries.mk (fun i => DirectSum.toModule ℚ ℤ _ (fun m =>
        (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (i : ℤ))).comp
          ((segreOperationsDMStacks Y hY F r hF).2 i m))))
    (j : ℕ) (m : ℤ) :
    chernOperationsDMStacks Y hY F r hF j m =
      (DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (j : ℤ))).comp
        ((PowerSeries.coeff j (↑u⁻¹ : PowerSeries (Module.End ℚ
          (DirectSum ℤ (fun d => rationalChowGroup Y.X d))))).comp
          (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m)) := by
  have hinv (h : IsUnit (u : PowerSeries (Module.End ℚ
      (DirectSum ℤ (fun d => rationalChowGroup Y.X d))))) :
      (↑h.unit⁻¹ : PowerSeries (Module.End ℚ
        (DirectSum ℤ (fun d => rationalChowGroup Y.X d)))) = ↑u⁻¹ := by
    exact congrArg (fun v : (PowerSeries (Module.End ℚ
      (DirectSum ℤ (fun d => rationalChowGroup Y.X d))))ˣ =>
        (↑v⁻¹ : PowerSeries (Module.End ℚ
          (DirectSum ℤ (fun d => rationalChowGroup Y.X d)))))
      (Units.ext h.unit_spec)
  unfold chernOperationsDMStacks
  simp only [← hu, hinv]

end HodgeAtoms.Stack
