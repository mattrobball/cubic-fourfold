module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology
import HodgeAtoms.Nodes.«def».iritani.borel_finrank_le.stage_bound
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability_public.borelCohomology_stability_bijective

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

/-- Borel cohomology in degree `k` is finite-dimensional when the ordinary
cohomology of `Y` is finite-dimensional in every degree. -/
theorem finiteDimensional_borelCohomology_of_finite (Y : Type)
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (hfin : ∀ k, Module.Finite ℂ
      ((TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k))
    (k : ℕ) :
    FiniteDimensional ℂ (borelCohomology (ModuleCat.of ℂ ℂ) Y k) := by
  induction k using Nat.strong_induction_on with
  | _ k IH =>
    have hprev : ∀ m : ℕ, m + 2 = k → FiniteDimensional ℂ
        ((borelApproximation Y k).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) m) := by
      intro m hm
      have hmk : m < k := by omega
      haveI hfinm : FiniteDimensional ℂ
          ((borelApproximation Y m).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
            (ModuleCat.of ℂ ℂ) m) := IH m hmk
      have hbij := borelCohomology_stability_bijective (ModuleCat.of ℂ ℂ) Y m k
        (le_of_lt hmk)
      exact Module.Finite.equiv (LinearEquiv.ofBijective _ hbij).symm
    have hpair := finiteDimensional_and_finrank_pullbackWeightOneThomPair Y k k hprev
    obtain ⟨hstagefin, -⟩ := finrank_borelApproximation_le Y k k (by omega) (hfin k)
      hpair.1
    exact hstagefin

/-- For a space `Y` with a continuous `ℂˣ`-action and finite-dimensional
ordinary cohomology in each degree, the finrank of the degree-`k` Borel
cohomology is at most the sum of the finranks of the ordinary cohomology of
`Y` in degrees `k, k - 2, k - 4, …`. -/
@[blueprint "borel_finrank_le"]
theorem borel_finrank_le (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y]
    (hfin : ∀ k, Module.Finite ℂ
      ((TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k))
    (k : ℕ) :
    Module.finrank ℂ (borelCohomology (ModuleCat.of ℂ ℂ) Y k) ≤
      ∑ j ∈ Finset.range (k / 2 + 1),
        Module.finrank ℂ
          ((TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
            (ModuleCat.of ℂ ℂ) (k - 2 * j)) := by
  induction k using Nat.strong_induction_on with
  | _ k IH =>
    have hprev : ∀ m : ℕ, m + 2 = k → FiniteDimensional ℂ
        ((borelApproximation Y k).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) m) := by
      intro m hm
      have hmk : m < k := by omega
      haveI hfinm : FiniteDimensional ℂ
          ((borelApproximation Y m).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
            (ModuleCat.of ℂ ℂ) m) :=
        finiteDimensional_borelCohomology_of_finite Y hfin m
      have hbij := borelCohomology_stability_bijective (ModuleCat.of ℂ ℂ) Y m k
        (le_of_lt hmk)
      exact Module.Finite.equiv (LinearEquiv.ofBijective _ hbij).symm
    have hpair := finiteDimensional_and_finrank_pullbackWeightOneThomPair Y k k hprev
    obtain ⟨-, hstagele⟩ := finrank_borelApproximation_le Y k k (by omega) (hfin k)
      hpair.1
    by_cases hk2 : 2 ≤ k
    · have hpairfin : Module.finrank ℂ
          ((TauCeti.thomPair ℂ
            (⇑(finiteModelProjectiveProjection Y k) *ᵖ (weightOneLineBundle k).Fiber)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) =
          Module.finrank ℂ (borelCohomology (ModuleCat.of ℂ ℂ) Y (k - 2)) := by
        rw [hpair.2, if_pos hk2]
        exact (LinearEquiv.ofBijective _
          (borelCohomology_stability_bijective (ModuleCat.of ℂ ℂ) Y (k - 2) k
            (by omega))).finrank_eq
      have hIH := IH (k - 2) (by omega)
      have hterm : ∀ j ∈ Finset.range ((k - 2) / 2 + 1),
          Module.finrank ℂ
              ((TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
                (ModuleCat.of ℂ ℂ) (k - 2 * (j + 1))) =
            Module.finrank ℂ
              ((TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
                (ModuleCat.of ℂ ℂ) ((k - 2) - 2 * j)) := by
        intro j hj
        have hj' : j < (k - 2) / 2 + 1 := Finset.mem_range.mp hj
        have hidx : k - 2 * (j + 1) = (k - 2) - 2 * j := by omega
        rw [hidx]
      calc Module.finrank ℂ (borelCohomology (ModuleCat.of ℂ ℂ) Y k)
          ≤ Module.finrank ℂ
              ((TauCeti.thomPair ℂ
                (⇑(finiteModelProjectiveProjection Y k) *ᵖ (weightOneLineBundle k).Fiber)).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) +
              Module.finrank ℂ
                ((TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
                  (ModuleCat.of ℂ ℂ) k) := hstagele
        _ = Module.finrank ℂ
              ((TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
                (ModuleCat.of ℂ ℂ) k) +
              Module.finrank ℂ (borelCohomology (ModuleCat.of ℂ ℂ) Y (k - 2)) := by
            rw [hpairfin, add_comm]
        _ ≤ Module.finrank ℂ
              ((TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
                (ModuleCat.of ℂ ℂ) k) +
              ∑ j ∈ Finset.range ((k - 2) / 2 + 1),
                Module.finrank ℂ
                  ((TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
                    (ModuleCat.of ℂ ℂ) ((k - 2) - 2 * j)) :=
            add_le_add le_rfl hIH
        _ = ∑ j ∈ Finset.range (k / 2 + 1),
              Module.finrank ℂ
                ((TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
                  (ModuleCat.of ℂ ℂ) (k - 2 * j)) := by
            rw [show k / 2 + 1 = ((k - 2) / 2 + 1) + 1 by omega]
            nth_rewrite 2 [Finset.sum_range_succ']
            rw [Finset.sum_congr rfl hterm, add_comm]
            rfl
    · have hk01 : k / 2 = 0 := by omega
      rw [hk01, Finset.sum_range_one]
      have hpair0 : Module.finrank ℂ
          ((TauCeti.thomPair ℂ
            (⇑(finiteModelProjectiveProjection Y k) *ᵖ (weightOneLineBundle k).Fiber)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) = 0 := by
        rw [hpair.2, if_neg hk2]
      calc Module.finrank ℂ (borelCohomology (ModuleCat.of ℂ ℂ) Y k)
          ≤ Module.finrank ℂ
              ((TauCeti.thomPair ℂ
                (⇑(finiteModelProjectiveProjection Y k) *ᵖ (weightOneLineBundle k).Fiber)).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) +
              Module.finrank ℂ
                ((TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
                  (ModuleCat.of ℂ ℂ) k) := hstagele
        _ = Module.finrank ℂ
              ((TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
                (ModuleCat.of ℂ ℂ) k) := by rw [hpair0, zero_add]

end HodgeAtoms
