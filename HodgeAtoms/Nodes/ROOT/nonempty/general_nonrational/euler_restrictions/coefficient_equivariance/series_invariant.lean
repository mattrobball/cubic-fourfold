module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product_value
import HodgeAtoms.Blueprint.Attr

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- A linear automorphism of total complex cohomology that fixes the bulk insertions and degree
zero, and preserves all numerical genus-zero primary correlators, preserves the restricted
correlator series. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.series_invariant"]
theorem restrictedCorrelatorSeries_invariant
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (s m : ℕ)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1)
    (g : (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) ≃ₗ[ℂ]
      ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)
    (hbulk : ∀ j, g (restrictedBulkInsertion Y s φ j) = restrictedBulkInsertion Y s φ j)
    (hzero : ∀ w : Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) 0,
      g (DirectSum.of (fun r => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) r) 0 w) =
        DirectSum.of (fun r => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) r) 0 w)
    (hcor : ∀ (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap)
      (v : Fin n → ⨁ r : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) r),
      numericalPrimaryCorrelator Y n d (fun i => complexBettiToTauCeti _ (g (v i))) =
        numericalPrimaryCorrelator Y n d (fun i => complexBettiToTauCeti _ (v i)))
    (x y z : ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) :
    restrictedCorrelatorSeries Y A hA s m φ (g x) (g y) (g z) =
      restrictedCorrelatorSeries Y A hA s m φ x y z := by
  let T : TopCat := TopCat.of (ComplexPoint Y.over)
  let HC : ℕ → Type := fun r =>
    ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)
  let toHC := complexBettiToTauCeti T
  refine TauCeti.NovikovSeries.ext fun d => MvPowerSeries.ext fun ex => ?_
  let vars : List {i : Fin (s + 1) // m < i.val} :=
    (Finset.univ : Finset {i : Fin (s + 1) // m < i.val}).sort (· ≤ ·)
  let unit : ⨁ r : ℕ, HC r := DirectSum.of HC 0 (T.singularCohomologyZeroOne (k := ℂ))
  let φH : Fin (s + 1) → ⨁ r : ℕ, HC r := fun j => toHC (restrictedBulkInsertion Y s φ j)
  let blocks : List (⨁ r : ℕ, HC r) :=
    List.replicate (ex none) unit ++
      vars.flatMap (fun i => List.replicate (ex (some i)) (φH i.val))
  have hblocks (b : ⨁ r : ℕ, HC r) (hb : b ∈ blocks) : toHC (g (toHC.symm b)) = b := by
    simp only [blocks, List.mem_append, List.mem_replicate, List.mem_flatMap] at hb
    rcases hb with ⟨_, rfl⟩ | ⟨i, _, _, rfl⟩
    · have hu : toHC (DirectSum.of (fun r => Singular.Cohomology ℂ T r) 0
          (complexBettiCompare T 0 (T.singularCohomologyZeroOne (k := ℂ)))) = unit := by
        refine (DFinsupp.mapRange_single
          (hf := fun r => (complexBettiCompare T r).symm.map_zero)).trans ?_
        exact congrArg (DirectSum.of HC 0) ((complexBettiCompare T 0).symm_apply_apply _)
      rw [← hu, toHC.symm_apply_apply]
      exact congrArg toHC (hzero _)
    · simp only [φH]
      rw [toHC.symm_apply_apply]
      exact congrArg toHC (hbulk _)
  have happ (a b c : ⨁ n : ℕ, Singular.Cohomology ℂ T n) :
      (fun t => toHC (Fin.append ![a, b, c] (fun i => toHC.symm (blocks.get i)) t)) =
        Fin.append ![toHC a, toHC b, toHC c] blocks.get := by
    funext t
    refine Fin.addCases (fun l => ?_) (fun l => ?_) t
    · rw [Fin.append_left, Fin.append_left]
      fin_cases l <;> rfl
    · rw [Fin.append_right, Fin.append_right, toHC.apply_symm_apply]
  have happg (a b c : ⨁ n : ℕ, Singular.Cohomology ℂ T n) :
      (fun t => toHC (g (Fin.append ![a, b, c] (fun i => toHC.symm (blocks.get i)) t))) =
        Fin.append ![toHC (g a), toHC (g b), toHC (g c)] blocks.get := by
    funext t
    refine Fin.addCases (fun l => ?_) (fun l => ?_) t
    · rw [Fin.append_left, Fin.append_left]
      fin_cases l <;> rfl
    · rw [Fin.append_right, Fin.append_right]
      exact hblocks _ (List.get_mem _ _)
  have key := hcor (3 + blocks.length) d
    (Fin.append ![x, y, z] (fun i => toHC.symm (blocks.get i)))
  change numericalPrimaryCorrelator Y (3 + blocks.length) d
        (Fin.append ![toHC (g x), toHC (g y), toHC (g z)] blocks.get) /
      ((ex.prod fun _ n => n.factorial : ℕ) : ℂ) =
    numericalPrimaryCorrelator Y (3 + blocks.length) d
        (Fin.append ![toHC x, toHC y, toHC z] blocks.get) /
      ((ex.prod fun _ n => n.factorial : ℕ) : ℂ)
  rw [← happg x y z, ← happ x y z]
  exact congrArg (· / ((ex.prod fun _ n => n.factorial : ℕ) : ℂ)) key

end HodgeAtoms
