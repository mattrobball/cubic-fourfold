module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.descendant_matrix_evaluation
public import HodgeAtoms.Nodes.def.iritani.loop_bulk_substitution
import HodgeAtoms.Nodes.def.iritani.loop_bulk_substitution.api
import HodgeAtoms.Nodes.def.iritani.novikov_super_substitution.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.loop_substitution_constant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.normalized_euler_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.normalized_loop_first
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.translated_descendant_first
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.descendant_matrix_column_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.normalized_factorization.descendant_neg
public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e


/-- Substitution in a left-normalized translated block computes the first
inverse-loop coefficient at the new point with its Laurent origin removed. -/
theorem normalized_translated_first
    {J K Λ : Type} [Fintype J] [DecidableEq J] [Fintype K] [LinearOrder K] [AddCommGroup Λ]
    (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap]
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex))]
    (b : Module.Basis J ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (δ : J → ℕ) (hb : ∀ a, ∃ x, b a = DirectSum.of _ (δ a) x)
    (degree : K → ℤ) (p : K → ZMod 2) (hp : ∀ i, Odd (degree i) ↔ p i = 1)
    (D : AddSubmonoid Λ) (e : D →+ ℝ)
    (hpos : ∀ d, d ≠ 0 → 0 < e d) (hfin : ∀ C : ℝ, {d | e d < C}.Finite)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (hexpD : ∀ d, (exponent d).1 ∈ D)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (ι : J → K) (hι : Function.Injective ι)
    (hδ : ∀ a, (δ a : ZMod 2) = p (ι a))
    (c : J → LaurentSeries ℂ)
    (f : K → 𝒮(p,e,LaurentSeries ℂ))
    (hf0 : ∀ a, ((f a).coeff 0).coeff 0 = 0)
    (hfpar : ∀ a d m, ((f a).coeff d).coeff m ≠ 0 → (TauCeti.oddDegree p m : ZMod 2) = p a)
    (M M' : Matrix J J (𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))))
    (hM : IsDescendantMatrixEvaluation Y b degree p D e exponent character
      (fun a =>
        TauCeti.NovikovSeries.single 0
          (TauCeti.SuperMvPowerSeries.X p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) (ι a)) +
        TauCeti.NovikovSeries.single 0
          (TauCeti.SuperMvPowerSeries.C p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) (c a))) M)
    (hM' : IsDescendantMatrixEvaluation Y b degree p D e exponent character
      (fun a =>
        f (ι a) +
        TauCeti.NovikovSeries.single 0
          (TauCeti.SuperMvPowerSeries.C p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) (c a))) M')
    (hex : exponent 0 = 0) (hch : character 0 = 1) :
    let R := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
    let origin (a : R) : R := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ ((a.coeff 0).coeff 0))
    let coef (a : R) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    IsUnit (M.map origin) →
    (∀ i j k z, 0 < z → coef (Ring.inverse (M.map origin) i j) 0 0 k z = 0) →
    (∀ i j k, coef (Ring.inverse (M.map origin) i j) 0 0 k 0 =
      if i = j ∧ k = 0 then (1 : ℂ) else 0) →
    ∀ (i j : J) (x y : R),
    (∀ d m k, coef x d m k 0 = coef ((Ring.inverse (M.map origin) * M) i j) d m k (-1)) →
    IsLoopBulkSubstitution p e f x y →
    ∀ d m k, coef y d m k 0 =
      if d = 0 ∧ m = 0 then 0 else coef (M' i j) d m k (-1) := by
  intro R origin coef hu hv hz i j x y hx hsub
  obtain ⟨az,bz,hcoeff,hs⟩ := (isLoopBulkSubstitution_iff ..).mp hsub 0
  have h0 := (descendantMatrix_column_data Y b degree p D e exponent character _ M hM hex hch δ hb).2.1
  have hneg := descendantMatrix_neg Y b degree p D e exponent character _ M hM
  have hn := normalized_loop_first p e hpos M h0 hneg hv hz hu i j
  have horig (a : R) (d : D) (m : K →₀ ℕ) (k : ℤ) :
      coef a d m k (-1) - coef (origin a) d m k (-1) =
        if d = 0 ∧ m = 0 then 0 else coef a d m k (-1) := by
    by_cases h : d = 0 ∧ m = 0
    · obtain ⟨rfl,rfl⟩ := h
      simp [coef,origin]
    · have he : coef (origin a) d m k (-1) = 0 :=
        (origin_map_facts p e hpos).2.2.2.2.2 a d m k (-1) (not_and_or.mp h)
      rw [he,sub_zero,ite_eq_right h]
  let z := loopCoeffHom p e (-1) (M' i j - origin (M' i j))
  have hz' (d m k) : ((z.coeff d).coeff m).coeff k =
      if d = 0 ∧ m = 0 then 0 else coef (M' i j) d m k (-1) := by
    unfold z
    rw [loopCoeffHom_coeff, TauCeti.NovikovSeries.coeff_sub,
      TauCeti.SuperMvPowerSeries.coeff_sub, HahnSeries.coeff_sub,
      AddMonoidAlgebra.coeff_sub_apply]
    exact horig _ _ _ _
  have haz (d m k) : ((az.coeff d).coeff m).coeff k =
      if d = 0 ∧ m = 0 then 0 else coef (M i j) d m k (-1) :=
    (hcoeff d m k).1.trans ((hx d m k).trans ((hn d m k).trans (horig _ _ _ _)))
  have hs' := translatedDescendant_firstCoefficient Y b δ hb degree p hp D e hpos hfin
    exponent hexpD character ι hι hδ c f hf0 hfpar M M' hM hM' i j az z haz hz'
  have heq := NovikovSuperSubstitution_unique_output p e f az bz z hs hs'
  intro d m k
  exact (hcoeff d m k).2.symm.trans (heq.symm ▸ hz' d m k)
end HodgeAtoms
