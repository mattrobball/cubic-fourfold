module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.map
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.localization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion.api

@[expose] public noncomputable section

namespace HodgeAtoms

variable (R : Type) [CommRing R] (H : Type) [AddCommGroup H] [Module R H]
  (GH : TauCeti.InternalGrading R H ℤ) (M : Type) [AddCommMonoid M] [IsCancelAdd M]
  (degM : M →+ ℤ) (wt : M →+ ℝ) (hwt : ∀ m, 0 ≤ wt m) (d : {a : ℕ // 0 < a} → ℕ)




variable {H} {H' : Type} [AddCommGroup H'] [Module R H'] (GH' : TauCeti.InternalGrading R H' ℤ)

/-- The coefficientwise extension of a degree-preserving map commutes with Novikov monomials. -/
@[blueprint "graded_novikov_bulk_map_smul"]
theorem gradedNovikovBulkMap_smul (f : H →ₗ[R] H')
    (hf : ∀ w, GH.piece w ≤ (GH'.piece w).comap f) (a : AddMonoidAlgebra R M)
    (x : gradedNovikovBulkCompletion R H GH M degM wt d) :
    letI := gradedNovikovBulkModule R H GH M degM wt d hwt
    letI := gradedNovikovBulkModule R H' GH' M degM wt d hwt
    gradedNovikovBulkMap GH GH' M degM wt d f hf (a • x) =
      a • gradedNovikovBulkMap GH GH' M degM wt d f hf x := by
  let _ := gradedNovikovBulkModule R H GH M degM wt d hwt
  let _ := gradedNovikovBulkModule R H' GH' M degM wt d hwt
  set Φ := (gradedNovikovBulkMonomialAction_existsUnique R H GH M degM wt d hwt).choose
  set Φ' := (gradedNovikovBulkMonomialAction_existsUnique R H' GH' M degM wt d hwt).choose
  have hΦ := (gradedNovikovBulkMonomialAction_existsUnique R H GH M degM wt d hwt).choose_spec.1
  have hΦ' := (gradedNovikovBulkMonomialAction_existsUnique R H' GH' M degM wt d hwt).choose_spec.1
  set F := gradedNovikovBulkMap GH GH' M degM wt d f hf
  have key : ∀ (δ : M) (y : gradedNovikovBulkCompletion R H GH M degM wt d),
      F (Φ (Multiplicative.ofAdd δ) y) = Φ' (Multiplicative.ofAdd δ) (F y) := by
    intro δ y
    refine gradedNovikovBulkCoeff_ext R H' GH' M degM wt d fun q mb => ?_
    have : Subsingleton {p : M // p + δ = q} :=
      ⟨fun a b => Subtype.ext (add_right_cancel (a.2.trans b.2.symm))⟩
    rw [gradedNovikovBulkMap_coeff, hΦ, hΦ']
    simp_rw [F, gradedNovikovBulkMap_coeff]
    exact map_finsum f (Set.toFinite _)
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => rw [zero_smul, map_zero, zero_smul]
  | add a b ha hb => rw [add_smul, map_add, ha, hb, add_smul]
  | single δ r =>
    change F ((AddMonoidAlgebra.lift R _ M Φ) (AddMonoidAlgebra.single δ r) x) =
      (AddMonoidAlgebra.lift R _ M Φ') (AddMonoidAlgebra.single δ r) (F x)
    rw [AddMonoidAlgebra.lift_single, AddMonoidAlgebra.lift_single, LinearMap.smul_apply,
      LinearMap.smul_apply, map_smul, key]


end HodgeAtoms
