module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_phi_chern_todd
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total.api
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.chern_operation_total_zero
public import TauCeti.RingTheory.PowerSeries.ChernCharacter
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry PowerSeries
open scoped IsMulCommutative
namespace HodgeAtoms
open Stack

/-- A Chern operation of order i on a homogeneous lift selects the component
of degree m-j-i in the rescaled Chern series, even for inhomogeneous inputs. -/
theorem bigJFixed_central_lower {k : Type} [Field k] {Y : StackOver (Spec (CommRingCat.of k))}
    (hY : IsSeparatedDMFiniteType Y) (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
    (hF : ∀ z x, (F.pullback z).rank x = r)
    (B : Subalgebra ℚ (Module.End ℚ (DirectSum ℤ fun d => rationalChowGroup Y.X d)))
    [IsMulCommutative B] (c : Fin r → B)
    (hc : ∀ i, (c i).val = chernOperationTotal Y hY F r hF (i.val+1))
    {K M : Type*} [CommRing K] [Algebra ℚ K] [AddCommGroup M] [Module K M]
    [Module ℚ M] [IsScalarTower ℚ K M] (u : K) (q : ℚ)
    (L : ∀ d, rationalChowGroup Y.X d →ₗ[ℚ] M) (D : ℕ → Module.End K M)
    (hD : ∀ i, i ≤ r → ∀ d x, D i (L d x) =
      L (d - (i : ℤ)) (chernOperationsDMStacks Y hY F r hF i d x))
    (m : ℤ) (i : ℕ) (hi : i < r+1) (j : ℕ)
    (x : DirectSum ℤ fun d => rationalChowGroup Y.X d) :
    let T := fun j : ℕ => fun x => u^j • L (m - (j : ℤ))
      (DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (j : ℤ)) x)
    ((algebraMap ℚ K q * u)^i • D i : Module.End K M) (T j x) =
      T (i+j) ((coeff i (rescale (algebraMap ℚ B q) (TauCeti.chernSeries c))).val x) := by
  intro T
  have hcoeff : (coeff i (TauCeti.chernSeries c)).val = chernOperationTotal Y hY F r hF i := by
    rw [TauCeti.coeff_chernSeries]
    cases i with
    | zero => simp [chernOperationTotal_zero_dm_stacks]
    | succ i =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, dite_eq_left (show i < r by omega)]
      exact hc ⟨i,by omega⟩
  let A := fun d => rationalChowGroup Y.X d
  let d := m - (j : ℤ)
  have step (y : DirectSum ℤ A) :
      D i (L d (DirectSum.component ℚ ℤ A d y)) =
      L (d-i) (DirectSum.component ℚ ℤ A (d-i) (chernOperationTotal Y hY F r hF i y)) := by
    induction y using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | of a z =>
      change D i (L d (DirectSum.component ℚ ℤ A d (DirectSum.lof ℚ ℤ A a z))) =
        L _ (DirectSum.component ℚ ℤ A _ (chernOperationTotal Y hY F r hF i (DirectSum.lof ℚ ℤ A a z)))
      rw [chernOperationTotal_lof]
      by_cases h : a = d
      · subst a
        rw [DirectSum.component.lof_self, DirectSum.component.lof_self, hD i (by omega)]
      · rw [DirectSum.component.of, DirectSum.component.of, dite_eq_right h, dite_eq_right (by omega)]
        simp
  rw [coeff_rescale, ← map_pow, ← Algebra.smul_def (q^i)]
  change _ = T (i+j) ((q^i • (coeff i (TauCeti.chernSeries c)).val : Module.End ℚ _) x)
  rw [hcoeff]
  unfold T
  rw [LinearMap.smul_apply, map_smul, step, LinearMap.smul_apply, map_smul, map_smul,
    ← IsScalarTower.algebraMap_smul K (q^i), show m - ((i+j : ℕ) : ℤ) = d - i by omega,
    smul_smul, smul_smul, map_pow, mul_pow, pow_add]
  congr 1
  ring
end HodgeAtoms
