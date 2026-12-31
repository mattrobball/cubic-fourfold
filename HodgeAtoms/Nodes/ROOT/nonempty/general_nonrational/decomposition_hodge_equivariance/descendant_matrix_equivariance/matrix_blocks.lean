module

public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.RingTheory.NovikovSeries.Multiplication
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.loop_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.block_conj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_transport
import TauCeti.Algebra.Ring.Invertible

public section
open TauCeti

namespace HodgeAtoms

set_option quotPrecheck false

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Entrywise covariance of the direct sum follows from covariance of its
base block and of each center block, with the same linear substitution. -/
theorem loop_substitution_of_degree_blocks
    {X J D : Type} {Z : ℕ → Type} [Fintype X] [Fintype J]
    [Fintype (Σ q, Z q)] [Fintype (X ⊕ (Σ q, J × Z q))]
    [DecidableEq X] [DecidableEq J] [DecidableEq (Σ q, Z q)]
    [LinearOrder (X ⊕ (Σ q, J × Z q))] [AddCommMonoid D]
    (p : (X ⊕ (Σ q, J × Z q)) → ZMod 2) (e : D →+ ℝ)
    (hpos : ∀ d, d ≠ 0 → 0 < e d) (hfin : ∀ C : ℝ, {d | e d < C}.Finite)
    (UX : Matrix X X ℂ) (UZ : Matrix (Σ q, Z q) (Σ q, Z q) ℂ)
    (hx : IsUnit UX) (hz : IsUnit UZ) :
    let K := X ⊕ (Σ q, J × Z q)
    ∀ U : Matrix K K ℂ, (∀ i j, U i j = match i, j with
      | .inl a, .inl b => UX a b
      | .inr ⟨q,l,a⟩, .inr ⟨t,k,b⟩ => if l = k then UZ ⟨q,a⟩ ⟨t,b⟩ else 0
      | _, _ => 0) →
    let R := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
    let lift (x : ℂ) : R := NovikovSeries.single 0
      (SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.C x)))
    let gen (i : K) : 𝒮(p,e,LaurentSeries ℂ) :=
      NovikovSeries.single 0 (SuperMvPowerSeries.X p _ i)
    let lin (i : K) := ∑ j, NovikovSeries.single 0
      (SuperMvPowerSeries.C p _ (HahnSeries.C (U i j))) * gen j
    IsUnit U → ∀ (A : Matrix X X R) (B : J → Matrix (Σ q, Z q) (Σ q, Z q) R) (M : Matrix K K R),
    (∀ i j, M i j = match i, j with
      | .inl a, .inl b => A a b
      | .inr ⟨q,l,a⟩, .inr ⟨t,k,b⟩ => if l = k then B l ⟨q,a⟩ ⟨t,b⟩ else 0
      | _, _ => 0) →
    (∀ i j, IsLoopBulkSubstitution p e lin (A i j)
      ((UX.map lift * A * (Ring.inverse UX).map lift) i j)) →
    (∀ l i j, IsLoopBulkSubstitution p e lin (B l i j)
      ((UZ.map lift * B l * (Ring.inverse UZ).map lift) i j)) →
    ∀ i j, IsLoopBulkSubstitution p e lin (M i j)
      ((U.map lift * M * (Ring.inverse U).map lift) i j) := by
  intro K U hblock R lift gen lin hu A B M hM hA hB
  have hzero (i : K) : ((lin i).coeff 0).coeff 0 = 0 := by
    unfold lin gen
    rw [NovikovSeries.coeff_sum, superCoeff_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [NovikovSeries.single_mul_single, zero_add, NovikovSeries.coeff_single_same,
      SuperMvPowerSeries.coeff_C_mul, SuperMvPowerSeries.coeff_X_ne, mul_zero]
    exact Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
  have h00 : IsLoopBulkSubstitution p e lin 0 0 := by
    rw [loopBulkSubstitution_iff_rowSum p e hpos hfin lin hzero]
    intro d m
    simp only [NovikovSeries.coeff_zero, SuperMvPowerSeries.coeff_zero, mul_zero,
      Finset.sum_const_zero]
  have hl : lift = ⇑(loopConstR p e) := (funext (loopConstR_apply p e)).symm
  rw [hl] at hA hB ⊢
  refine conjugation_of_degree_blocks (IsLoopBulkSubstitution p e lin) h00
    (UX.map (loopConstR p e)) ((Ring.inverse UX).map (loopConstR p e)) A
    (UZ.map (loopConstR p e)) ((Ring.inverse UZ).map (loopConstR p e)) B
    (U.map (loopConstR p e)) ((Ring.inverse U).map (loopConstR p e)) M
    ?_ (Matrix.ext hM) ?_ ?_ ?_ hA hB
  · refine Matrix.ext fun i j => ?_
    rw [Matrix.map_apply, hblock]
    rcases i with i | ⟨q,l,i⟩ <;> rcases j with j | ⟨t,k,j⟩
    · rfl
    · exact map_zero (loopConstR p e)
    · exact map_zero (loopConstR p e)
    · by_cases h : l = k <;> simp [h]
  · rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul,
      Ring.mul_inverse_cancel U hu, map_one]
  · rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul,
      Ring.inverse_mul_cancel UX hx, map_one]
  · rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul,
      Ring.inverse_mul_cancel UZ hz, map_one]

end HodgeAtoms
