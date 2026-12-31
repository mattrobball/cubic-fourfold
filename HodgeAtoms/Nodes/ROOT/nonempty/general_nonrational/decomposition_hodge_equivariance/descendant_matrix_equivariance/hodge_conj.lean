module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.descendant_matrix_evaluation
import HodgeAtoms.Nodes.«def».iritani.descendant_matrix_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.descendant_coefficient_family.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.graded_basis_coordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.columns
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.signed_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.conj_coeff

public noncomputable section
open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

local notation "H(" Y ")" => OrdinaryCohomologyRing (ComplexPoint (SmoothProjectiveComplexVariety.over Y)) ℂ

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e
local notation "T(" p "," e ")" => 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))

theorem isDescendantMatrixEvaluation_hodge_conj
    {J K Λ : Type} [Fintype J] [LinearOrder K] [AddCommGroup Λ]
    (Y : SmoothProjectiveComplexVariety) (b : Module.Basis J ℂ H(Y))
    (degree : K → ℤ) (p : K → ZMod 2) (D : AddSubmonoid Λ) (e : D →+ ℝ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (B : H(Y) ≃ₗ[ℂ] Module.Dual ℂ H(Y))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H(Y) → Module.Dual ℂ H(Y))
    (hin : OrdinaryFundamentalSolutionInputs Y B cor)
    (g : H(Y) ≃ₗ[ℂ] H(Y)) (hB : ∀ x y, B (g x) (g y) = B x y)
    (hc : ∀ d k w y, cor d k (w.map g) (g y) = cor d k w y)
    (hdeg : ∀ (n : ℕ) (x : H(Y)), (∃ c, x = DirectSum.of _ n c) →
      ∃ c, g.symm x = DirectSum.of _ n c)
    (hforward : ∀ (n : ℕ) (x : H(Y)), (∃ c, x = DirectSum.of _ n c) →
      ∃ c, g x = DirectSum.of _ n c)
    (U : Matrix J J ℂ) (hu : IsUnit U) (hU : ∀ j, g (b j) = ∑ i, U i j • b i)
    (u : J → 𝒮(p,e,LaurentSeries ℂ)) (M : Matrix J J (T(p,e)))
    (hM : IsDescendantMatrixEvaluation Y b degree p D e exponent character u M) :
    let lift : ℂ → T(p,e) := fun a => TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p (AlgHom.id _ _) (HahnSeries.C (LaurentPolynomial.C a)))
    let u' : J → 𝒮(p,e,LaurentSeries ℂ) := fun i => ∑ j, TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p (AlgHom.id _ _) (HahnSeries.C (U i j))) * u j
    IsDescendantMatrixEvaluation Y b degree p D e exponent character u'
      (U.map lift * M * (Ring.inverse U).map lift) := by
  intro lift u'
  rw [isDescendantMatrixEvaluation_iff, isDescendantCoefficientFamily_iff] at hM ⊢
  obtain ⟨δ, hb, hcols⟩ := hM
  have hcompat (i j : J) (h : U i j ≠ 0) : δ i = δ j := by
    by_contra hn
    obtain ⟨x, hx⟩ := hforward _ _ (hb j)
    have hz := gradedBasis_repr_of_ne b δ hb (δ j) x i hn
    rw [← hx, hU] at hz
    apply h
    simpa [Finsupp.single_apply] using hz
  have act (c : J → ℂ) :
      g (∑ j, c j • b j) = ∑ i, (∑ j, U i j * c j) • b i := by
    simpa only [one_mul] using
      descendantMatrix_signed_action b g U hU (fun _ => 1) (fun _ _ _ => rfl) c
  let V := Ring.inverse U
  have hinv (j : J) : g (∑ l, V l j • b l) = b j := by
    rw [act]
    have hv : U * V = 1 := Ring.mul_inverse_cancel U hu
    have hij (i : J) : (∑ l, U i l * V l j) = (1 : Matrix J J ℂ) i j :=
      congrArg (fun A : Matrix J J ℂ => A i j) hv
    simp [hij, Matrix.one_apply, ite_smul]
  let τ (l : Λ × ℤ) (m : K →₀ ℕ) : H(Y) :=
    if h : l.1 ∈ D then ∑ a, ((((u a).coeff ⟨l.1, h⟩).coeff m).coeff l.2) • b a else 0
  have hτ : (fun l m => g (τ l m)) = (fun (l : Λ × ℤ) (m : K →₀ ℕ) =>
      if h : l.1 ∈ D then ∑ a, ((((u' a).coeff ⟨l.1, h⟩).coeff m).coeff l.2) • b a else 0) := by
    funext l m
    dsimp only [τ]
    split
    · rename_i h
      rw [act]
      let F : 𝒮(p,e,LaurentSeries ℂ) →+ ℂ :=
        { toFun := fun x => ((x.coeff ⟨l.1, h⟩).coeff m).coeff l.2
          map_add' := fun _ _ => rfl
          map_zero' := rfl }
      refine Finset.sum_congr rfl fun i _ => ?_
      change (∑ j, U i j * F (u j)) • b i = F (u' i) • b i
      dsimp only [u']
      rw [map_sum]
      apply congrArg (· • b i)
      exact Finset.sum_congr rfl fun j _ =>
        (descendantSeries_scalar_mul (U i j) (u j) ⟨l.1, h⟩ m l.2).1.symm
    · exact map_zero g
  refine ⟨δ, hb, fun j => ?_⟩
  let v (a : J) (l : Λ × ℤ) (m : K →₀ ℕ) : Polynomial H(Y) :=
    if l = 0 ∧ m = 0 then Polynomial.C (b a) else 0
  let out (a : J) (l : Λ × ℤ) (m : K →₀ ℕ) (z : ℤ) : H(Y) :=
    if h : l.1 ∈ D then ∑ i, ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
      ((((M i a).coeff ⟨l.1, h⟩).coeff m).coeff l.2).coeff z) • b i else 0
  have hcol := ordinaryFourierSolutionValue_linearCombination Y degree exponent character
    τ Finset.univ (fun a => V a j) v out hcols
  have hv (l : Λ × ℤ) (m : K →₀ ℕ) (n : ℕ) :
      (v j l m).coeff n = g (((∑ a, V a j • v a) l m).coeff n) := by
    simp only [Finset.sum_apply, Pi.smul_apply, v]
    split
    · simp only [Polynomial.smul_C, ← map_sum, Polynomial.coeff_C]
      split
      · exact (hinv j).symm
      · exact (map_zero g).symm
    · simp
  have hval := ordinaryFourierSolutionValue_map_isometry Y degree exponent character B cor hin
    g hB hc hdeg τ _ (v j) hv _ hcol
  rw [hτ] at hval
  refine Eq.mp (congrArg (OrdinaryFourierSolutionValue Y degree exponent character _ (v j)) ?_) hval
  funext l m z
  simp only [Finset.sum_apply, Pi.smul_apply, out]
  split
  · rename_i h
    let s (i : J) : ℂ := (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i)
    have hs (i r : J) (h : U i r ≠ 0) : s i = s r := by
      dsimp only [s]
      rw [hcompat i r h]
    let C (r a : J) := ((((M r a).coeff ⟨l.1, h⟩).coeff m).coeff l.2).coeff z
    have hact (a : J) := descendantMatrix_signed_action b g U hU s hs (fun r => C r a)
    change g (∑ a, V a j • ∑ r, (s r * C r a) • b r) =
      ∑ i, (s i * (((((U.map lift * M * V.map lift) i j).coeff ⟨l.1, h⟩).coeff m).coeff l.2).coeff z) • b i
    rw [map_sum]
    simp only [map_smul, hact]
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [descendantMatrix_conj_coeff U V M i j ⟨l.1, h⟩ m l.2 z, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_smul, mul_left_comm]
  · simp

end HodgeAtoms
