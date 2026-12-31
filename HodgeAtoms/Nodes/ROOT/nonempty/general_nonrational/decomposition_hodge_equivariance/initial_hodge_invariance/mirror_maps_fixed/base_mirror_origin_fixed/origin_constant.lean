module

public import HodgeAtoms.Nodes.«def».iritani.fourier_chart_factors
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.cone_existence
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_link
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_basis_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist

public noncomputable section

open scoped Classical
open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- On a chamber with positive proper energy and even lattice grading,
every constant cohomology input admits an ordinary solution. -/
theorem baseOrigin_constant_solution (X : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommGroup L] [LinearOrder J] (j : J)
    (C : AddSubmonoid L) (ρ : L →+ ℝ)
    (hp : ∀ l ∈ C, l ≠ 0 → 0 < ρ l)
    (hf : ∀ B : ℝ, {l | l ∈ C ∧ ρ l ≤ B}.Finite)
    (w : L → ℤ) (hw : ∀ l, Even (w l)) (θ : J → ℤ)
    (ex : effectiveNumericalCurveClasses X.structureMap → L)
    (hi : Function.Injective ex) (hm : ∀ d, ex d ∈ C)
    (P : FourierChartFactors (ComplexPoint X.over) L J C w θ)
    (ht : P.primary 0 0 = 0)
    (a : OrdinaryCohomologyRing (ComplexPoint X.over) ℂ) :
    ∃ out, OrdinaryFourierSolutionValue X θ ex (fun _ => 1) P.primary
      (fun d m => if d = 0 ∧ m = 0 then Polynomial.C a else 0) out := by
  obtain ⟨B, cor, hIn⟩ := ordinaryFSInputsExist X
  obtain ⟨N, b, deg, _, _, _, hb⟩ := exists_homogeneousBasis_with_one X
  have hC := finite_decompositions_of_energy C (ρ.comp C.subtype)
    (fun x hx => hp x.val x.property (fun h => hx (Subtype.ext h)))
    (fun R => ((hf R).preimage ((Subtype.val_injective : Function.Injective (fun x : C => x.val)).injOn)).subset
      (fun x hx => ⟨x.property, le_of_lt hx⟩))
  let A := C.prod (⊤ : AddSubmonoid (J →₀ ℕ))
  have hA := finite_decompositions_prod C (⊤ : AddSubmonoid (J →₀ ℕ))
    hC (fun m _ => finite_decompositions_finsupp m)
  have hpar (l : L) (m : J →₀ ℕ) (n : ℕ) (hn : (P.primary l m) n ≠ 0) :
      Odd n ↔ Odd (m.sum fun i k => (k : ℤ) * θ i) := by
    have hd := P.primary_degree l m n hn
    obtain ⟨s, hs⟩ := hw l
    rw [Nat.odd_iff, Int.odd_iff]
    omega
  have hsol := ordinaryFourierSolutionValue_familyValue X B cor b deg θ ex (fun _ => 1) A hA
    (fun l => (Set.finite_singleton l).preimage hi.injOn)
    (fun d => ⟨hm d, trivial⟩) P.primary
    (fun d m => if d = 0 ∧ m = 0 then Polynomial.C a else 0)
    (fun d m hd => (P.support d m (Or.inl (fun h => hd ⟨h, trivial⟩))).1) ht
    (by
      intro d m hd
      have hne : ¬(d = 0 ∧ m = 0) := fun h =>
        hd ⟨h.1.symm ▸ C.zero_mem, trivial⟩
      exact ite_eq_right hne)
    hpar j ⟨C.zero_mem, trivial⟩ hIn hb
  exact ⟨_, hsol⟩

end HodgeAtoms
