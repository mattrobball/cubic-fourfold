module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion
public import Mathlib.Algebra.MvPolynomial.Division
import HodgeAtoms.Nodes.def.iritani.graded_novikov_bulk.localization.single_shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion.api

@[expose] public noncomputable section

namespace HodgeAtoms

section

variable (R : Type) [CommRing R] (H : Type) [AddCommGroup H] [Module R H]
  (GH : TauCeti.InternalGrading R H ℤ) (M : Type) [AddCommMonoid M]
  (degM : M →+ ℤ) (wt : M →+ ℝ) (d : {a : ℕ // 0 < a} → ℕ)

/-- Multiplication by Novikov monomials on a graded Novikov and bulk completion: there is a unique
action of the monoid which shifts the Novikov degree of every coefficient. -/
@[blueprint "graded_novikov_bulk_monomial_action_exists_unique"]
theorem gradedNovikovBulkMonomialAction_existsUnique [IsCancelAdd M] (hwt : ∀ m, 0 ≤ wt m) :
    ∃! Φ : Multiplicative M →* Module.End R (gradedNovikovBulkCompletion R H GH M degM wt d),
      ∀ (δ : M) (x : gradedNovikovBulkCompletion R H GH M degM wt d) (q : M)
        (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
          Finset {a : {n : ℕ // 0 < n} // Odd (d a)}),
        gradedNovikovBulkCoeff R H GH M degM wt d q mb (Φ (Multiplicative.ofAdd δ) x) =
          ∑ᶠ p : {p : M // p + δ = q}, gradedNovikovBulkCoeff R H GH M degM wt d p.val mb x := by
  classical
  choose φ hφ using gradedNovikovBulkMonomialShift_exists R H GH M degM wt d hwt
  have hsub : ∀ δ q : M, Subsingleton {p : M // p + δ = q} := fun δ q =>
    ⟨fun a b => Subtype.ext (add_right_cancel (a.2.trans b.2.symm))⟩
  have hfin : ∀ (δ q p₀ : M) (h₀ : p₀ + δ = q) (f : M → H),
      ∑ᶠ p : {p : M // p + δ = q}, f p.val = f p₀ := by
    intro δ q p₀ h₀ f
    haveI := hsub δ q
    haveI : Unique {p : M // p + δ = q} := uniqueOfSubsingleton ⟨p₀, h₀⟩
    rw [finsum_unique]
    exact congrArg f (congrArg Subtype.val (Subsingleton.elim _ (⟨p₀, h₀⟩ : {p : M // p + δ = q})))
  have hempty : ∀ (δ q : M) (h : ∀ p : M, p + δ ≠ q) (f : M → H),
      ∑ᶠ p : {p : M // p + δ = q}, f p.val = (0 : H) := by
    intro δ q h f
    haveI : IsEmpty {p : M // p + δ = q} := ⟨fun p => h p.1 p.2⟩
    exact finsum_of_isEmpty _
  have hzero : φ 0 = 1 := by
    refine LinearMap.ext fun x => gradedNovikovBulkCoeff_ext R H GH M degM wt d fun q mb => ?_
    rw [hφ, hfin 0 q q (add_zero q) (fun p => gradedNovikovBulkCoeff R H GH M degM wt d p mb x), Module.End.one_apply]
  have hmul : ∀ δ δ' : M, φ (δ + δ') = φ δ * φ δ' := by
    intro δ δ'
    refine LinearMap.ext fun x => gradedNovikovBulkCoeff_ext R H GH M degM wt d fun q mb => ?_
    rw [Module.End.mul_apply, hφ, hφ]
    by_cases hex : ∃ p₀ : M, p₀ + (δ + δ') = q
    · obtain ⟨p₀, h₀⟩ := hex
      have h₁ : (p₀ + δ') + δ = q := by rw [add_assoc, add_comm δ' δ, h₀]
      rw [hfin _ q p₀ h₀ (fun p => gradedNovikovBulkCoeff R H GH M degM wt d p mb x), hfin δ q (p₀ + δ') h₁ (fun p => gradedNovikovBulkCoeff R H GH M degM wt d p mb (φ δ' x)), hφ,
        hfin δ' _ p₀ rfl (fun p => gradedNovikovBulkCoeff R H GH M degM wt d p mb x)]
    · push_neg at hex
      rw [hempty _ q hex (fun p => gradedNovikovBulkCoeff R H GH M degM wt d p mb x)]
      symm
      refine (finsum_congr fun p => ?_).trans (finsum_zero)
      rw [hφ]
      refine hempty δ' p.val (fun p' hp' => hex p' ?_) (fun p => gradedNovikovBulkCoeff R H GH M degM wt d p mb x)
      rw [← p.2, ← hp', add_assoc, add_comm δ' δ]
  let Φ : Multiplicative M →* Module.End R (gradedNovikovBulkCompletion R H GH M degM wt d) :=
    { toFun := fun m => φ (Multiplicative.toAdd m)
      map_one' := hzero
      map_mul' := fun a b => hmul (Multiplicative.toAdd a) (Multiplicative.toAdd b) }
  refine ⟨Φ, fun δ x q mb => hφ δ x q mb, fun Ψ hΨ => ?_⟩
  refine MonoidHom.ext fun m => LinearMap.ext fun x =>
    gradedNovikovBulkCoeff_ext R H GH M degM wt d fun q mb => ?_
  have h1 := hΨ (Multiplicative.toAdd m) x q mb
  rw [ofAdd_toAdd] at h1
  rw [h1]
  exact (hφ (Multiplicative.toAdd m) x q mb).symm

/-- A graded Novikov and bulk completion as a module over the monoid algebra of the Novikov
monomials. -/
@[blueprint "graded_novikov_bulk_module"]
abbrev gradedNovikovBulkModule [IsCancelAdd M] (hwt : ∀ m, 0 ≤ wt m) :
    Module (AddMonoidAlgebra R M) (gradedNovikovBulkCompletion R H GH M degM wt d) :=
  Module.compHom _ (AddMonoidAlgebra.lift R
    (Module.End R (gradedNovikovBulkCompletion R H GH M degM wt d)) M
    (gradedNovikovBulkMonomialAction_existsUnique R H GH M degM wt d hwt).choose).toRingHom

/-- The multiplicative set of Novikov monomials in a monoid algebra. -/
def novikovMonomials : Submonoid (AddMonoidAlgebra R M) :=
  MonoidHom.mrange (AddMonoidAlgebra.of R M)

/-- The localization of a graded Novikov and bulk completion at the Novikov monomials. -/
@[blueprint "graded_novikov_bulk_localization"]
def gradedNovikovBulkLocalization [IsCancelAdd M] (hwt : ∀ m, 0 ≤ wt m) : Type :=
  letI := gradedNovikovBulkModule R H GH M degM wt d hwt
  LocalizedModule (novikovMonomials R M) (gradedNovikovBulkCompletion R H GH M degM wt d)

end

end HodgeAtoms
