module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.localization_map_public.gradedNovikovBulkToLocalization
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.localization_map_public.gradedNovikovBulkToLocalization.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion.api
import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.localization

public noncomputable section

set_option linter.style.haveILetI false

open scoped TensorProduct

namespace HodgeAtoms

variable (R : Type) [CommRing R] (H : Type) [AddCommGroup H] [Module R H]
  (GH : TauCeti.InternalGrading R H ℤ) (M : Type) [AddCommMonoid M] [IsCancelAdd M]
  (degM : M →+ ℤ) (wt : M →+ ℝ) (hwt : ∀ m, 0 ≤ wt m) (d : {a : ℕ // 0 < a} → ℕ)

local notation "BulkIndex[" d "]" => (({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
  Finset {a : {n : ℕ // 0 < n} // Odd (d a)})

/-- Every Novikov monomial acts injectively on a graded Novikov and bulk completion:
multiplication by `Q^m` shifts the Novikov degree of every coefficient by `m`, and
the coefficients determine an element. -/
theorem gradedNovikovBulkSingle_injective (m : M) (z : gradedNovikovBulkCompletion R H GH M degM wt d)
    (hz : letI := gradedNovikovBulkModule R H GH M degM wt d hwt;
      AddMonoidAlgebra.single m (1 : R) • z = 0) : z = 0 := by
  classical
  letI := gradedNovikovBulkModule R H GH M degM wt d hwt
  have hsub : ∀ δ q : M, Subsingleton {p : M // p + δ = q} := fun δ q =>
    ⟨fun a b => Subtype.ext (add_right_cancel (a.2.trans b.2.symm))⟩
  have hfin : ∀ (q₀ q : M) (h₀ : q₀ + m = q) (f : M → H),
      ∑ᶠ p : {p : M // p + m = q}, f p.val = f q₀ := by
    intro q₀ q h₀ f
    haveI := hsub m q
    haveI : Unique {p : M // p + m = q} := uniqueOfSubsingleton ⟨q₀, h₀⟩
    rw [finsum_unique]
    exact congrArg f (congrArg Subtype.val (Subsingleton.elim _ ⟨q₀, h₀⟩))
  have hspec := (Exists.choose_spec
    (gradedNovikovBulkMonomialAction_existsUnique R H GH M degM wt d hwt)).1
  have hsmul : AddMonoidAlgebra.single m (1 : R) • z =
      (gradedNovikovBulkMonomialAction_existsUnique R H GH M degM wt d hwt).choose
        (Multiplicative.ofAdd m) z := by
    show (AddMonoidAlgebra.lift R
        (Module.End R (gradedNovikovBulkCompletion R H GH M degM wt d)) M
        (gradedNovikovBulkMonomialAction_existsUnique R H GH M degM wt d hwt).choose)
        (AddMonoidAlgebra.single m (1 : R)) z = _
    rw [AddMonoidAlgebra.lift_single]
    simp
  refine gradedNovikovBulkCoeff_ext R H GH M degM wt d (y := 0) fun q mb => ?_
  rw [map_zero]
  have hzero : gradedNovikovBulkCoeff R H GH M degM wt d (q + m) mb
      ((gradedNovikovBulkMonomialAction_existsUnique R H GH M degM wt d hwt).choose
        (Multiplicative.ofAdd m) z) = 0 := by
    rw [← hsmul, hz]
    exact map_zero _
  have hcoeff := hspec m z (q + m) mb
  rw [hzero] at hcoeff
  rw [hfin q (q + m) rfl (fun p => gradedNovikovBulkCoeff R H GH M degM wt d p mb z)] at hcoeff
  exact hcoeff.symm

/-- The canonical map from a graded Novikov and bulk completion to its Novikov localization is
injective: a fraction `x / Q^m` that vanishes has `x = 0`. -/
@[blueprint "graded_novikov_bulk_to_localization_injective"]
theorem gradedNovikovBulkToLocalization_injective :
    letI := gradedNovikovBulkModule R H GH M degM wt d hwt
    Function.Injective (gradedNovikovBulkToLocalization R H GH M degM wt hwt d) := by
  classical
  letI := gradedNovikovBulkModule R H GH M degM wt d hwt
  intro a b hab
  rw [gradedNovikovBulkToLocalization_apply R H GH M degM wt hwt d a,
    gradedNovikovBulkToLocalization_apply R H GH M degM wt hwt d b] at hab
  obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.mp hab
  obtain ⟨m, hm⟩ : ∃ m : M, AddMonoidAlgebra.of R M m = u.1 := u.2
  simp only [Submonoid.smul_def, one_smul] at hu
  rw [← hm] at hu
  have hof : AddMonoidAlgebra.of R M m = AddMonoidAlgebra.single m (1 : R) := rfl
  rw [hof] at hu
  have hsub : AddMonoidAlgebra.single m (1 : R) • (a - b) = 0 := by
    rw [smul_sub, sub_eq_zero]
    exact hu
  have := gradedNovikovBulkSingle_injective R H GH M degM wt hwt d m (a - b) hsub
  exact sub_eq_zero.mp this

end HodgeAtoms
