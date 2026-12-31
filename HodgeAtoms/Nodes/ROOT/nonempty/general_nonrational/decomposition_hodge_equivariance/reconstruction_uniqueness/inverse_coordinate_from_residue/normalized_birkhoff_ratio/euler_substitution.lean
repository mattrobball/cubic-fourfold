module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.loop_embedded_mul
import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution.unique_output
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.graded
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.operator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.loop_weight_matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.loop_weight_slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.loop_slice_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.loop_substitution_constant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.loop_chain_slices
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.euler_weight_op.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.loop_bulk_partial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.loop_z_shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.euler_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_substitution_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_matrix_homogeneous_gen

public noncomputable section

namespace HodgeAtoms

open TauCeti
open scoped BigOperators

set_option autoImplicit false

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Chain rule for a matrix equation under a change of bulk coordinates. If `Ψ` satisfies a divisor
equation and all bulk equations with connection matrices the derivatives of `B` and of `T`, then its
substitution `Θ` satisfies the equation in the Euler direction, with the substituted `C` and `T₁`. -/
theorem eulerEquation_substitution
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hpos : ∀ d, d ≠ 0 → 0 < e d) (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (f F : K → 𝒮(p,e,LaurentSeries ℂ)) (hF : IsAdmissibleCoordinateInverse p e f F)
    (hf0 : ∀ i, ((f i).coeff 0).coeff 0 = 0)
    (hfpar : ∀ i d m, ((f i).coeff d).coeff m ≠ 0 → (TauCeti.oddDegree p m : ZMod 2) = p i)
    (hFpar : ∀ i d m, ((F i).coeff d).coeff m ≠ 0 → (TauCeti.oddDegree p m : ZMod 2) = p i)
    (Ψ Θ B C T T₁ : Matrix K K (𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))))
    (P Q : Matrix K K ℂ)
    (hΘ : ∀ i j, IsLoopBulkSubstitution p e F (Ψ i j) (Θ i j))
    (hC : ∀ i j, IsLoopBulkSubstitution p e F (B i j) (C i j))
    (hT : ∀ i j, IsLoopBulkSubstitution p e f (T₁ i j) (T i j)) :
    let R := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
    let coef (a : R) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    let constMatrix (H : Matrix K K ℂ) : Matrix K K R := Matrix.of fun i j =>
      TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.C (H i j))))
    let energyD (U V : Matrix K K R) := ∀ i j d m k z,
      coef (V i j) d m k z = (e d : ℂ) * coef (U i j) d m k z
    let bulkD (a : K) (U V : Matrix K K R) := ∀ i j d,
      (V i j).coeff d = TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id _ _) a ((U i j).coeff d)
    let euler (d : D) (m : K →₀ ℕ) : ℂ := (e d : ℂ) + ((Finsupp.degree m : ℕ) : ℂ)
    let eulerD (U V : Matrix K K R) := ∀ i j d m k z,
      coef (V i j) d m k z = euler d m * coef (U i j) d m k z
    (∀ B' T' : Matrix K K R, energyD B B' → energyD T T' → ∀ i j d m k z,
      (e d : ℂ) * coef (Ψ i j) d m k z =
        coef ((Ψ * (constMatrix P + B') - (constMatrix Q + T') * Ψ) i j) d m k (z + 1)) →
    (∀ a, ∀ Ψ' B' G : Matrix K K R, bulkD a Ψ Ψ' → bulkD a B B' → bulkD a (T * Ψ) G →
      ∀ i j d m k z, coef (Ψ' i j) d m k z =
        coef ((Ψ * B' - (G - T * Ψ')) i j) d m k (z + 1)) →
    ∀ C' T' : Matrix K K R, eulerD C C' → eulerD T₁ T' → ∀ i j d m k z,
      euler d m * coef (Θ i j) d m k z =
        coef ((Θ * (constMatrix P + C') - (constMatrix Q + T') * Θ) i j) d m k (z + 1) := by
  intro R coef constMatrix energyD bulkD euler eulerD hd hb C' T' hC' hT'
  have hi := (isAdmissibleCoordinateInverse_iff p e f F).mp hF
  have h0 := fun i => (hi i).1
  obtain ⟨s, hs⟩ := loopBulkSubstitution_ringHom p e hpos hfin F h0 hFpar
  let S : Matrix K K R →+* Matrix K K R := s.mapMatrix
  have output {X Y : Matrix K K R} (h : ∀ i j, IsLoopBulkSubstitution p e F (X i j) (Y i j)) :
      S X = Y := Matrix.ext fun i j =>
    IsLoopBulkSubstitution_unique_output p e F _ _ _ (hs (X i j)) (h i j)
  have hΨ := output hΘ
  have hB := output hC
  have hi' : IsAdmissibleCoordinateInverse p e F f :=
    (isAdmissibleCoordinateInverse_iff p e F f).mpr fun i => ⟨hf0 i, (hi i).2.2, (hi i).2.1⟩
  have hTT : S T = T₁ := output fun i j =>
    (loopBulkSubstitution_orderedInverse p e hpos hfin F f h0 hi' hfpar).1 _ _ (hT i j)
  have hconst (H : Matrix K K ℂ) : S (constMatrix H) = constMatrix H := by
    refine Matrix.ext fun i j => loopBulkSubstitution_fix_C p e hpos hfin F h0
      _ _ (H i j) (hs (constMatrix H i j)) (loopConstR_apply p e (H i j)).symm
  let ι := (HahnSeries.C : LaurentPolynomial ℂ →+* LaurentSeries (LaurentPolynomial ℂ)).comp
    (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
  let L := eulerWeightOp p e ι
  let w := eulerWeightHom (K := K) e
  let v := eulerEnergyHom (K := K) e
  let De := fun X : Matrix K K R => X.map (L v)
  let E := fun X : Matrix K K R => X.map (L w)
  have weighted (u : (D × (K →₀ ℕ)) →+ ℂ) (x : R) d m k z :
      coef (L u x) d m k z = u (d,m) * coef x d m k z := by
    change ((((L u x).coeff d).coeff m).coeff k).coeff z = _
    rw [← loopCoeffHom_coeff, loopEulerWeight_coeff, eulerWeightOp_coeff,
      HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, loopCoeffHom_coeff]
  have hDe (X : Matrix K K R) : energyD X (De X) := by
    intro i j d m k z
    exact (weighted v (X i j) d m k z).trans (by rw [show v (d,m) = _ from eulerEnergyHom_apply e d m])
  have hE (X : Matrix K K R) : eulerD X (E X) := by
    intro i j d m k z
    exact (weighted w (X i j) d m k z).trans (by rw [show w (d,m) = _ from eulerWeightHom_apply e d m])
  obtain ⟨U, hU⟩ := exists_loopBulkPartial p e
  let Bk := fun a (X : Matrix K K R) => X.map (U a)
  have hBk (a : K) (X : Matrix K K R) : bulkD a X (Bk a X) :=
    fun i j => (hU a (X i j)).1
  obtain ⟨Z, hz⟩ := exists_loopZShift p e
  let Zm := Matrix.diagonal (fun _ : K => Z)
  have hZ : s Z = Z := by
    apply loopCoeffHom_ext p e
    intro z
    have h2 : ∀ a : LaurentSeries ℂ, a + a = 0 → a = 0 := fun a ha =>
      HahnSeries.ext (funext fun k => by
        have h := congrArg (fun x : LaurentSeries ℂ => x.coeff k) ha
        exact add_self_eq_zero.mp (HahnSeries.coeff_add.symm.trans h))
    obtain ⟨hr,hq⟩ := novikovSuper_relations_of_parity hpos hfin h2 hFpar
    obtain ⟨σ,hσ,-⟩ := novikovSuperSubstitution_ringHom hpos hfin F h0 hr hq
    have comp (x : R) := (isLoopBulkSubstitution_iff_loopCoeffHom p e F σ hσ x (s x)).mp (hs x)
    have h := hz 1 z
    rw [mul_one] at h
    rw [← comp Z, h, comp, map_one]
  have hZm : S Zm = Zm := by
    apply Matrix.ext; intro i j
    change s (Matrix.diagonal (fun _ : K => Z) i j) = Matrix.diagonal (fun _ : K => Z) i j
    by_cases hij : i = j
    · subst j
      simpa using hZ
    simp [hij]
  have shift (X : Matrix K K R) (i j : K) (d : D) (m : K →₀ ℕ) (k z : ℤ) :
      coef ((Zm * X) i j) d m k z = coef (X i j) d m k (z+1) := by
    dsimp only [Zm, coef]
    rw [Matrix.diagonal_mul, ← loopCoeffHom_coeff, hz, loopCoeffHom_coeff]
  choose V hV using fun a => loopCoeffHom_mul_embedded p e hpos hfin
    (eulerWeightOp p e (HahnSeries.C : ℂ →+* LaurentSeries ℂ) w (F a))
  let Vm := fun a => Matrix.diagonal (fun _ : K => V a)
  have chain (X : Matrix K K R) : E (S X) = S (De X) + ∑ a, S (Bk a X) * Vm a := by
    apply Matrix.ext
    intro i j
    rw [Matrix.add_apply, Matrix.sum_apply]
    simp only [Vm, Matrix.mul_diagonal]
    apply loopCoeffHom_ext p e
    intro z
    exact loopEuler_chain_of_slices p e hpos hfin F h0 hFpar s hs L U V z
      (fun u x => loopEulerWeight_coeff p e u x z) (fun a x => (hU a x).2 z)
      (fun a x => hV a x z) (X i j)
  have hmain := eulerEquation_transport S De E Bk Vm Zm Ψ B T (constMatrix P) (constMatrix Q)
    hZm (hconst P) (hconst Q) (loopEulerWeight_matrix_mul p e ι v T Ψ)
    (loopEulerWeight_matrix_mul p e ι w (S T) (S Ψ)) chain
    (by
      apply loopMatrix_ext_gen p e
      intro i j d m k z
      exact (hDe Ψ i j d m k z).trans ((hd _ _ (hDe B) (hDe T) i j d m k z).trans
        (shift _ i j d m k z).symm))
    (by
      intro a
      apply loopMatrix_ext_gen p e
      intro i j d m k z
      exact (hb a _ _ _ (hBk a Ψ) (hBk a B) (hBk a (T * Ψ)) i j d m k z).trans
        (shift _ i j d m k z).symm)
  have uniq (X Y : Matrix K K R) (h : eulerD X Y) : E X = Y :=
    loopMatrix_ext_gen p e fun i j d m k z => (hE X i j d m k z).trans (h i j d m k z).symm
  rw [hΨ, hB, hTT, uniq C C' hC', uniq T₁ T' hT'] at hmain
  intro i j d m k z
  rw [← hE Θ i j d m k z, hmain, shift]

end HodgeAtoms
