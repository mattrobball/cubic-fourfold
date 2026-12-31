module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.localization_map_public.gradedNovikovBulkToLocalization
import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.localization_map_public.gradedNovikovBulkToLocalization.injective
import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.localization_single

public section

namespace HodgeAtoms

local notation "BulkIndex[" d "]" => (({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
  Finset {a : {n : ℕ // 0 < n} // Odd (d a)})

/-- Divide an additive family of completed series by one monomial. For any other
clearing exponent the new coefficients are obtained by translation, with zero
outside the translated monoid. -/
theorem gradedNovikovBulk_localize_numerator
    (R : Type) [CommRing R] (H : Type) [AddCommGroup H] [Module R H]
    (GH : TauCeti.InternalGrading R H ℤ) (M : Type) [AddCommMonoid M] [IsCancelAdd M]
    (degM : M →+ ℤ) (wt : M →+ ℝ) (hwt : ∀ m, 0 ≤ wt m) (d : {a : ℕ // 0 < a} → ℕ)
    {X : Type*} [AddZeroClass X] (Δ : M)
    (Z : X →+ gradedNovikovBulkCompletion R H GH M degM wt d) :
    letI := gradedNovikovBulkModule R H GH M degM wt d hwt
    ∃ F : X →+ gradedNovikovBulkLocalization R H GH M degM wt d hwt,
      (∀ x, AddMonoidAlgebra.single Δ (1 : R) • F x =
        gradedNovikovBulkToLocalization R H GH M degM wt hwt d (Z x)) ∧
      ∀ x δ y, AddMonoidAlgebra.single δ (1 : R) • F x =
        gradedNovikovBulkToLocalization R H GH M degM wt hwt d y →
        ∀ q (mb : BulkIndex[d]), gradedNovikovBulkCoeff R H GH M degM wt d q mb y =
          ∑ᶠ p : {p : M // p + δ = q + Δ},
            gradedNovikovBulkCoeff R H GH M degM wt d p.val mb (Z x) := by
  classical
  let := gradedNovikovBulkModule R H GH M degM wt d hwt
  let j := gradedNovikovBulkToLocalization R H GH M degM wt hwt d
  let Q (t : M) := AddMonoidAlgebra.single t (1 : R)
  have bij : Function.Bijective (fun z : gradedNovikovBulkLocalization R H GH M degM wt d hwt =>
      Q Δ • z) := by
    have hm : Q Δ ∈ novikovMonomials R M := ⟨Multiplicative.ofAdd Δ, rfl⟩
    exact (Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units
      (LocalizedModule.mkLinearMap (novikovMonomials R M)
        (↥(gradedNovikovBulkCompletion R H GH M degM wt d))) ⟨Q Δ, hm⟩)
  choose F hF using fun x => bij.2 (j (Z x))
  change ∀ x, Q Δ • F x = j (Z x) at hF
  have hadd (x y) : F (x + y) = F x + F y := by
    apply bij.1
    change Q Δ • F (x + y) = Q Δ • (F x + F y)
    rw [smul_add, hF, hF, hF, map_add, map_add]
  refine ⟨AddMonoidHom.mk' F hadd, hF, ?_⟩
  intro x δ y hy q mb
  change Q δ • F x = j y at hy
  have cross : Q Δ • y = Q δ • Z x := by
    apply gradedNovikovBulkToLocalization_injective R H GH M degM wt hwt d
    change j (Q Δ • y) = j (Q δ • Z x)
    rw [j.map_smul, j.map_smul, ← hy, ← hF x, smul_comm]
  have tr (t : M) (z : gradedNovikovBulkCompletion R H GH M degM wt d) :
      gradedNovikovBulkCoeff R H GH M degM wt d (q + Δ) mb (Q t • z) =
        ∑ᶠ p : {p : M // p + t = q + Δ},
          gradedNovikovBulkCoeff R H GH M degM wt d p.val mb z := by
    obtain ⟨φ, hφ, hQ⟩ := gradedNovikovBulkModule_single R H GH M degM wt d hwt t
    unfold Q
    rw [hQ, one_smul, hφ]
  rw [← tr, ← cross, tr]
  let : Subsingleton {p : M // p + Δ = q + Δ} :=
    ⟨fun a b => Subtype.ext (add_right_cancel (a.2.trans b.2.symm))⟩
  let : Unique {p : M // p + Δ = q + Δ} := uniqueOfSubsingleton ⟨q, rfl⟩
  rw [finsum_unique] <;> rfl

end HodgeAtoms
