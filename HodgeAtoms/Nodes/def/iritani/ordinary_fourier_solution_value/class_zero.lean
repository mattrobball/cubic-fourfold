module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.class_zero_sum
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.monotone.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.blowup_map_taylor.exceptional_ray.linear_value
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_link
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_relations
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_data
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
import Mathlib.Data.Finsupp.WellFounded

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical DirectSum

namespace HodgeAtoms

/-- In curve class zero, the first inverse loop power of the fundamental solution of the unit at a
single letter is the corresponding basis vector. -/
private theorem basisSolution_unit_letter (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom] {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) (deg : Fin N → ℕ)
    (hb : ∀ a, ∃ x, b a = DirectSum.of _ (deg a) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor) (u : Fin N) (hu : b u = 1) (hdu : deg u = 0)
    (i : Fin N) : basisSolution Y B cor b deg u (0, Finsupp.single i 1) 1 = b i := by
  have h := basisSolution_unit_derivative Y b deg hb B cor hIn u hu hdu i 0 0 0
    fun _ _ => Nat.zero_le _
  dsimp only at h
  rw [fourierLeftBulkCoefficient_zero, Int.cast_one, one_smul, zero_add, zero_add,
    basisSolution_zero, ite_eq_left ⟨rfl, rfl⟩] at h
  exact h

/-- In curve class zero, the first inverse loop power of the fundamental solution of the unit
vanishes at every monomial which is neither trivial nor a single letter. -/
private theorem basisSolution_unit_class_zero (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom] {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) (deg : Fin N → ℕ)
    (hb : ∀ a, ∃ x, b a = DirectSum.of _ (deg a) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor) (u : Fin N) (hu : b u = 1) (hdu : deg u = 0)
    (P : Fin N →₀ ℕ) (hP : P ≠ 0) (hs : ∀ i, P ≠ Finsupp.single i 1) :
    basisSolution Y B cor b deg u (0, P) 1 = 0 := by
  by_cases hr : ∃ i, decide (deg i % 2 = 1) = true ∧ 1 < P i
  · exact basisSolution_of_repeated Y b deg B cor u 0 P hr 1
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hP
  have hle : Finsupp.single i 1 ≤ P := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
  obtain ⟨Q, rfl⟩ : ∃ Q, P = Q + Finsupp.single i 1 :=
    ⟨P - Finsupp.single i 1, (tsub_add_cancel_of_le hle).symm⟩
  have hQ : Q ≠ 0 := by
    rintro rfl
    exact hs i (zero_add _)
  have hQ1 : ∀ l, decide (deg l % 2 = 1) = true → Q l ≤ 1 := by
    intro l hl
    by_contra hlt
    refine hr ⟨l, hl, ?_⟩
    rw [Finsupp.add_apply]
    omega
  have h := basisSolution_unit_derivative Y b deg hb B cor hIn u hu hdu i 0 Q 0 hQ1
  rw [basisSolution_zero, ite_eq_right fun h' => hQ h'.2] at h
  refine (smul_eq_zero.mp h).resolve_left (Int.cast_ne_zero.mpr ?_)
  rw [fourierLeftBulkCoefficient_of_not_repeated]
  · exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)
  · rintro ⟨l, hl, hlt⟩
    refine hr ⟨l, ?_, hlt⟩
    by_contra hne
    rw [ite_eq_right hne] at hl
    exact absurd hl (by decide)

/-- If the value of an ordinary fundamental solution at the trivial exponent has no nonnegative
loop power except the unit at the trivial monomial, then its regular factor there is the unit and
its parameter is the coefficient at loop exponent `-1`. -/
@[blueprint "ordinary_fourier_solution_class_zero"]
theorem ordinaryFourierSolution_class_zero (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommMonoid L] [LinearOrder J] (bulkDegree : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hVal : OrdinaryFourierSolutionValue Y bulkDegree exponent character τ v out)
    (C : AddSubmonoid L) (hC : ∀ a ∈ C, ∀ c ∈ C, a + c = 0 → a = 0 ∧ c = 0)
    (hexC : ∀ d, exponent d ∈ C) (hex0 : ∀ d, exponent d = 0 → d = 0)
    (hex00 : exponent 0 = 0) (hchar : character 0 = 1)
    (hsupp : ∀ (l : L) (m : J →₀ ℕ), (l ∉ C ∨ ∃ a, Odd (bulkDegree a) ∧ 1 < m a) →
      τ l m = 0 ∧ v l m = 0)
    (hτ0 : τ 0 0 = 0)
    (hnn : ∀ m, ∀ z : ℤ, 0 ≤ z → out 0 m z = if m = 0 ∧ z = 0 then 1 else 0) (m : J →₀ ℕ) :
    v 0 m = (if m = 0 then 1 else 0) ∧ τ 0 m = out 0 m (-1) := by
  have : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  obtain ⟨B, cor, hIn, hall⟩ := (ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree
    exponent character τ v out).mp hVal
  obtain ⟨N, b, deg, u, hdeg, hu, hdu⟩ := exists_homogeneous_basis_with_unit Y
  induction m using WellFoundedLT.induction with
  | _ m ih =>
    by_cases hrep : ∃ a, Odd (bulkDegree a) ∧ 1 < m a
    · have hm : m ≠ 0 := by
        rintro rfl
        obtain ⟨a, -, ha⟩ := hrep
        exact absurd ha (Nat.not_lt_zero 1)
      refine ⟨(hsupp 0 m (Or.inr hrep)).2.trans (ite_eq_right hm).symm,
        (hsupp 0 m (Or.inr hrep)).1.trans ?_⟩
      rw [(hall N b deg hdeg 0 m (-1)).2]
      refine (finsum_eq_zero_of_forall_eq_zero fun t => ?_).symm
      rw [ordinaryFourierSolutionRawTerm_def]
      exact ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr hrep))))
    · let σ : L × (J →₀ ℕ) → List (L × (J →₀ ℕ)) → ℂ := fun w G =>
        ((bulkKoszulSign bulkDegree
          ((w :: G).flatMap fun x => x.2.toMultiset.sort).get : ℤ) : ℂ)
      have hσ : ∀ l : List J, l = m.toMultiset.sort →
          ((bulkKoszulSign bulkDegree l.get : ℤ) : ℂ) = 1 := by
        rintro l rfl
        rw [bulkKoszulSign_of_monotone bulkDegree
          ((m.toMultiset.sort (fun a b => a ≤ b)).get)
          (List.pairwise_iff_get.mp
            (Multiset.pairwise_sort m.toMultiset (fun a b => a ≤ b))),
          Int.cast_one]
      have key : ∀ z : ℤ, -1 ≤ z →
          out 0 m z = if 0 ≤ z then (v 0 m).coeff z.toNat else τ 0 m := by
        intro z hz
        rw [(hall N b deg hdeg 0 m z).2]
        refine finsum_class_zero_unit exponent character b u hu
          (fun a d P p => basisSolution Y B cor b deg a (d, P) p)
          (fun a d P => (basisSolution_zero Y b deg B cor a d P).trans (by congr))
          (fun a j => (basisSolution_zero_zero Y b deg B cor a (j + 1)).trans
            (ite_eq_right (Nat.succ_ne_zero j)))
          (fun i => basisSolution_unit_letter Y b deg hdeg B cor hIn u hu hdu i)
          (fun P hP hs => basisSolution_unit_class_zero Y b deg hdeg B cor hIn u hu hdu P hP hs)
          C hC hexC hex0 hex00 hchar τ v (fun l m' hl => hsupp l m' (Or.inl hl)) hτ0 m
          (fun m' hm' => (ih m' hm').1.trans (by congr)) σ ?_ ?_ z hz _ ?_
        · exact hσ _ (by simp)
        · exact hσ _ (by simp)
        · intro d k a w F
          rw [ordinaryFourierSolutionRawTerm_def, basisSolution_def]
          dsimp only
          rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.map_map,
            List.map_map]
          simp only [eq_false hrep, or_false]
          first
            | exact @if_congr _ _ _ (_) (_) _ _ _ _ Iff.rfl rfl rfl
            | (congr 1; done)
            | congr!
      refine ⟨Polynomial.ext fun n => ?_, ?_⟩
      · have h := key n (by omega)
        rw [hnn m n (Int.natCast_nonneg n), ite_eq_left (Int.natCast_nonneg n),
          Int.toNat_natCast] at h
        rw [← h]
        by_cases hm : m = 0
        · simp only [hm, true_and, if_true, Polynomial.coeff_one, Nat.cast_eq_zero]
        · simp only [hm, false_and, if_false, Polynomial.coeff_zero]
      · have h := key (-1) le_rfl
        rw [ite_eq_right (by omega)] at h
        exact h.symm

end HodgeAtoms
