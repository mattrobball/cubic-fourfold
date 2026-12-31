module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_series_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution_public.bulkLinearSubstitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Matrix.Mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_series_linear_subst.bulk_free_ext_abstract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_unique_actual_t2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.substitution_chain_rule.bulk_free_coordinates_dense.continuous_operations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.value_coord
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.value_conj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.beta
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.generator_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.linear_swap

public section

namespace HodgeAtoms
open CategoryTheory BlowupCoefficientRings

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "𝒮(" p "," e "," T ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id T T)) _ e

/-- Under the canonical cone presentation, the formal transformation laws
of the reconstructed series imply transformation of the evaluated coordinates
and of the columns with their row signs removed. -/
theorem reconstructed_values_under_substitution
    (r : ℕ)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (d : {k : ℕ // 0 < k} → ℕ)
    (data : ConeBulkCompletionData ℂ (blowupLaurent ℂ (r : ℤ)).1
      (blowupLaurent ℂ (r : ℤ)).2.2.2.1 C degC wt d)
    {A : AlgCat.{0} ℂ} (hA : A = coneBulkCompletedAlgebra data)
    [τ : TopologicalSpace A] {z a : A} {Q : C → A} {b : {k : ℕ // 0 < k} → A}
    (hcoords : LaurentConeBulkCoordinatesOn (if Even (r : ℤ) then -2 else -1)
      (blowupLaurent ℂ (r : ℤ)) C degC wt d data A τ z a Q b)
    (ops : LaurentConeBulkOperators A C d z a Q b)
    {K D : Type} [Fintype K] [LinearOrder K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ) (curve : D → C)
    {L : ℕ} (j : Fin (L + 1) → {k : ℕ // 0 < k}) (hj : Function.Injective j)
    (M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ) (σ : A →ₐ[ℂ] A)
    (hσ : IsBulkFreeSubstitution ops σ (bulkLinearSubstitution b j M))
    (B : Matrix K (Fin (L + 1)) ℂ) (U : Matrix K K ℂ)
    (hB : ∀ i α, B i α ≠ 0 → p i = (d (j α) : ZMod 2))
    (hb : B * M = U * B) (hU : ∀ i j, U i j ≠ 0 → p i = p j)
    (x : K → 𝒮(p,e,LaurentSeries ℂ))
    (Ψ : Matrix K K 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)))
    (t : K → A) (P : K → K → A) :
    let lc (c : C) (k ζ : ℤ) (y : A) := if 0 ≤ ζ then
      (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 ζ.toNat k
        (coneBulkCoefficient data c (0, ∅) ((eqToIso hA).toAlgEquiv y)) else 0
    let β (i : K) := ∑ α, B i α • b (j α)
    let scalar (x : LaurentSeries ℂ) : 𝒮(p,e,LaurentSeries ℂ) := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ x)
    let gen (i : K) : 𝒮(p,e,LaurentSeries ℂ) :=
      TauCeti.NovikovSeries.single 0 (TauCeti.SuperMvPowerSeries.X p _ i)
    let lin (i : K) := ∑ j, scalar (HahnSeries.C (U i j)) * gen j
    let lift (w : ℂ) : 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)) :=
      TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.C w)))
    (∀ i, IsBulkSeriesValue ops lc curve β
      (fun d m k ζ => if ζ = 0 then (((x i).coeff d).coeff m).coeff k else 0) (t i)) →
    (∀ i j, IsBulkSeriesValue ops lc curve β
      (fun d m k ζ => (-1 : ℂ) ^ (TauCeti.oddDegree p m * (p i).val) *
        ((((Ψ i j).coeff d).coeff m).coeff k).coeff ζ) (P i j)) →
    (∀ i, NovikovSuperSubstitution p e lin (x i)
      (∑ j, scalar (HahnSeries.C (U i j)) * x j)) →
    (∀ i j, IsLoopBulkSubstitution p e lin (Ψ i j)
      ((U.map lift * Ψ * (Ring.inverse U).map lift) i j)) →
    (∀ i, σ (t i) = ∑ j, U i j • t j) ∧
    ∀ i j, σ (P i j) = ∑ l, Ring.inverse U l j • ∑ r, U i r • P r l := by
  intro lc β scalar gen lin lift ht hP hx hΨ
  have : T2Space A := bulkFreeSubstitutionActualT2 (T := A) data.quotData hcoords.1 hcoords.2.1
  obtain ⟨hadd, hsmul⟩ :=
    degreewiseCompletionContinuousOperations (T := A) data.quotData hcoords.1 hcoords.2.1
  have hlc : ∀ c k ζ, IsLinearMap ℂ (lc c k ζ) :=
    blowupLc_isLinearMap r data (eqToIso hA).toAlgEquiv
  have hext := bulkFree_eq_of_laurentConeBulkCoordinatesOn r C degC wt d data hA hcoords ops
  have hβ := hσ.reconstructed_generators hj B U hb
  have hgen (α γ : Fin (L+1)) : b (j α) * b (j γ) =
      (if (d (j α) : ZMod 2) = 1 ∧ (d (j γ) : ZMod 2) = 1 then (-1 : ℂ) else 1) •
        (b (j γ) * b (j α)) := by
    simpa only [ZMod.natCast_eq_one_iff_odd] using
      LaurentConeBulkCoordinatesOn.generator_supercommute hA hcoords (j α) (j γ)
  obtain ⟨hcomm, hsq⟩ := reconstructed_linear_supercommute p (fun α => d (j α))
    (fun α => b (j α)) hgen B hB
  refine ⟨IsBulkSeriesValue.coordinate_action hlc hext hcomm hsq U hσ hσ.1.1 hβ x t ht hx, ?_⟩
  exact IsBulkSeriesValue.matrix_action hlc hext hcomm hsq U hσ hσ.1.1 hβ hU
    (Ring.inverse U) (fun i n => (-1 : ℂ) ^ (n * (p i).val))
    (fun i j hij => by rw [hU i j hij]) Ψ P hP hΨ

end HodgeAtoms
