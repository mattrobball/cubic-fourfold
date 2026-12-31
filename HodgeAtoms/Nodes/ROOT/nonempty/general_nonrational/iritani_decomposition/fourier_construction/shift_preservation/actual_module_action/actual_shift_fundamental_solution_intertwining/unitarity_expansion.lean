module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.pairing_abstract
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.unitarity_antidiagonal

public section
namespace HodgeAtoms

local notation "Idx" => {n : ℕ // 0 < n}
local notation "BI[" d "]" => (({a : Idx // Even (d a)} →₀ ℕ) × Finset {a : Idx // Odd (d a)})

/-- Pass coefficientwise vanishing to the localized pairing. Each unsigned
pairing is expanded separately, so its denominator can depend on both splits. -/
theorem bulkPairingConvolution_zero_of_expansions
    {A L : Type} [CommRing A] [AddCommGroup L] [Module A L] [Module ℂ L]
    {M : Type} [AddCommMonoid M] [Finset.HasAntidiagonal M]
    (d : Idx → ℕ) (Q : L →ₗ[A] L →ₗ[A] A) (par flip : L →ₗ[ℂ] L)
    (f g : M → (Idx →₀ ℕ) → L) (q : M) (m : BI[d])
    {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (test : A →+ LocalizedBorelLoopCohomology Y ℂ) (htest : Function.Injective test)
    (c : M × M → ((Idx →₀ ℕ) × (Idx →₀ ℕ)) → ℕ → BorelCohomologyRing Y ℂ)
    (hexp : ∀ e ∈ Finset.antidiagonal q,
      ∀ u ∈ Finset.antidiagonal (bulkIndexExponent (d := d) m),
      BorelLoopExpansionAtInfinity Y ℂ
        (test (Q ((par ^ (u.2.toMultiset.toList.countP fun i => decide (Odd (d i))))
          (f e.1 u.1)) (flip (g e.2 u.2))))
        (fun k => if k ≤ 0 then c e u (-k).toNat else 0))
    (hcoeff : ∀ N : ℕ, (∑ e ∈ Finset.antidiagonal q,
      ∑ u ∈ Finset.antidiagonal (bulkIndexExponent (d := d) m),
        bulkKoszulSign (fun i => if decide (Odd (d i)) then 1 else 0)
          ((u.1.toMultiset.sort (· ≤ ·) ++ u.2.toMultiset.sort (· ≤ ·)).get) •
        c e u N) = 0) :
    bulkPairingConvolution d Q par flip
      (fun e a => f e (bulkIndexExponent (d := d) a))
      (fun e a => g e (bulkIndexExponent (d := d) a)) q m = 0 := by
  classical
  let U := Finset.antidiagonal (bulkIndexExponent (d := d) m)
  let E := Finset.antidiagonal q
  let sign := fun u : (Idx →₀ ℕ) × (Idx →₀ ℕ) =>
    bulkKoszulSign (fun i => if decide (Odd (d i)) then 1 else 0)
      ((u.1.toMultiset.sort (· ≤ ·) ++ u.2.toMultiset.sort (· ≤ ·)).get)
  let a := fun e u (k : ℤ) => sign u • (if k ≤ 0 then c e u (-k).toNat else 0)
  have hz : (fun k => ∑ e ∈ E, ∑ u ∈ U, a e u k) = (fun _ : ℤ => 0) := by
    funext k
    by_cases hk : k ≤ 0
    · simp only [a, ite_eq_left hk]
      exact hcoeff (-k).toNat
    · simp [a, hk]
  apply htest
  rw [bulkPairingConvolution_antidiagonal, map_zero]
  simp only [map_sum, map_zsmul]
  refine borelLoopExpansionAtInfinity_eq_of_same Y ℂ (a := fun k => ∑ e ∈ E, ∑ u ∈ U, a e u k)
    ?_ (hz.symm ▸ borelLoopExpansionAtInfinity_zero Y ℂ)
  refine borelLoopExpansionAtInfinity_sum Y ℂ E _ (fun e k => ∑ u ∈ U, a e u k) ?_
  intro e he
  refine borelLoopExpansionAtInfinity_sum Y ℂ U _ (a e) ?_
  intro u hu
  exact borelLoopExpansionAtInfinity_zsmul Y ℂ (sign u) (hexp e he u hu)

end HodgeAtoms
