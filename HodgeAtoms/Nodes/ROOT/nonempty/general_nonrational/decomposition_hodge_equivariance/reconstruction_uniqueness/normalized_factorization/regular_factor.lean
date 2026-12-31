module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.GroupWithZero.Units.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_substitution_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_substitution_origin_matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.origin_matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.origin_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_nonneg

public noncomputable section

open TauCeti
namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => NovikovSeries
  (SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Substituting a centered family of the correct parity into a regular comparison
matrix transports its inverse. The inverse stays regular if the inverse at the origin
is regular, and the product with the normalized fundamental matrix has identity origin. -/
theorem loopRegularFactor
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (F : K → 𝒮(p,e,LaurentSeries ℂ))
    (hF0 : ∀ i, ((F i).coeff 0).coeff 0 = 0)
    (hpar : ∀ i d m, ((F i).coeff d).coeff m ≠ 0 → (oddDegree p m : ZMod 2) = p i)
    (Ψ M : Matrix K K 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))) :
    let R := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
    let origin (a : R) : R := NovikovSeries.single 0
      (SuperMvPowerSeries.C p _ ((a.coeff 0).coeff 0))
    let pos (A : Matrix K K R) := ∀ i j d m k (z : ℤ), z < 0 →
      ((((A i j).coeff d).coeff m).coeff k).coeff z = 0
    let init := Ψ.map origin
    let G := Ring.inverse init * M
    M.map origin = 1 → IsUnit init → pos Ψ → pos (Ring.inverse init) →
    ∃ ΨF : Matrix K K R,
    (∀ i j, IsLoopBulkSubstitution p e F (Ψ i j) (ΨF i j)) ∧
    let N := G * ΨF
    let Ppos := Ring.inverse ΨF
    IsUnit ΨF ∧ pos ΨF ∧ pos Ppos ∧ ΨF.map origin = init ∧
    Ppos.map origin = Ring.inverse init ∧ IsUnit N ∧ N.map origin = 1 ∧
    G = N * Ppos ∧
    (∀ i j, IsLoopBulkSubstitution p e F ((Ring.inverse Ψ) i j) (Ppos i j)) := by
  intro R origin pos init G hM hi hΨ hpos
  obtain ⟨σ, hσ⟩ := loopBulkSubstitution_ringHom p e hp hfin F hF0 hpar
  let ΨF := Ψ.map σ
  have hs : ∀ i j, IsLoopBulkSubstitution p e F (Ψ i j) (ΨF i j) :=
    fun i j => hσ (Ψ i j)
  have h0 : ΨF.map origin = init :=
    loopBulkSubstitution_matrix_origin p e hp F hF0 Ψ ΨF hs
  have ho := origin_ringHom_matrix (A := LaurentSeries (LaurentPolynomial ℂ)) p e hp
  have hfix : init.map origin = init :=
    Matrix.ext fun i j => ho.1 (Ψ i j)
  have hi0 : (Ring.inverse init).map origin = Ring.inverse init :=
    (ho.2.2.2 init hi).2.trans (congrArg Ring.inverse hfix)
  have unitOfOrigin (B : Matrix K K R) (hB : B.map origin = init) : IsUnit B := by
    have hu : IsUnit (Ring.inverse init * B) := by
      apply originUnitMatrix_isUnit p e hp hfin
      change (Ring.inverse init * B).map origin = 1
      rw [ho.2.1, hi0, hB, Ring.inverse_mul_cancel init hi]
    have hu' := hi.mul hu
    rwa [Ring.mul_inverse_cancel_left init B hi] at hu'
  have hu := unitOfOrigin ΨF h0
  have hreg : pos ΨF := fun i j => loopNonneg_subst p e F _ _ (hs i j) (hΨ i j)
  have hinv : pos (Ring.inverse ΨF) := by
    apply loopNonneg_inverse p e hp hfin ΨF hu hreg
    · exact h0.symm ▸ hi
    · change pos (Ring.inverse (ΨF.map origin))
      rwa [h0]
  have hN : (G * ΨF).map origin = 1 := by
    change (Ring.inverse init * M * ΨF).map origin = 1
    rw [ho.2.1, ho.2.1, hi0, hM, h0, mul_one, Ring.inverse_mul_cancel init hi]
  refine ⟨ΨF, hs, hu, hreg, hinv, h0,
    (ho.2.2.2 ΨF hu).2.trans (congrArg Ring.inverse h0),
    originUnitMatrix_isUnit p e hp hfin _ hN, hN, ?_, ?_⟩
  · rw [mul_assoc, Ring.mul_inverse_cancel ΨF hu, mul_one]
  · have heq : (Ring.inverse Ψ).map σ = Ring.inverse ΨF :=
      originMatrix_map_inverse p e σ (map_zero σ) (map_add σ) (map_mul σ) (map_one σ)
        Ψ (unitOfOrigin Ψ rfl)
    intro i j
    rw [← heq]
    exact hσ (Ring.inverse Ψ i j)

end HodgeAtoms
