module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.sigma_chain_rule
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.restricted_pairing_sign_commute
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.sigma_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.transfer
public section
open CategoryTheory
namespace HodgeAtoms
open HodgeAtoms.BlowupCoefficientRings
local notation "Pos" => {n : ℕ // 0 < n}

theorem finiteSlice_transport_operators
    {Λ : Type} [AddCommGroup Λ] {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du) {d : Pos → ℕ} :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (p q : Σ (D : AddSubmonoid Λ) (deg : D →+ ℤ) (wt : D →+ ℝ),
        ConeBulkCompletionData ℂ laur.1 laur.2.2.2.1 D deg wt d),
    p = q →
    ∀ (A : AlgCat.{0} ℂ) (hp : A = coneBulkCompletedAlgebra p.2.2.2)
      (hq : A = coneBulkCompletedAlgebra q.2.2.2)
      (gr : ℤ × ZMod 2 → Submodule ℂ A) (U : ZMod 2 → Submodule ℂ A) (F : ℕ → Ideal A),
      IsActualConeBulkStructure p.2.2.2 (eqToIso hp).toAlgEquiv gr U F →
      ∀ (τ : TopologicalSpace A) (z a : A) (Q : p.1 → A) (b : Pos → A),
        LaurentConeBulkCoordinatesOn du laur p.1 p.2.1 p.2.2.1 d p.2.2.2 A τ z a Q b →
        ∀ (L : LaurentConeBulkOperators A p.1 d z a Q b),
        IsActualConeBulkStructure q.2.2.2 (eqToIso hq).toAlgEquiv gr U F ∧
        ∃ (Q' : q.1 → A) (N : LaurentConeBulkOperators A q.1 d z a Q' b),
          LaurentConeBulkCoordinatesOn du laur q.1 q.2.1 q.2.2.1 d q.2.2.2 A τ z a Q' b ∧
          L.parity = N.parity ∧ L.bulkDerivative = N.bulkDerivative ∧
          ∀ (χ : Λ →+ ℂ) w, L.curveDerivation (χ.comp p.1.subtype) w =
            N.curveDerivation (χ.comp q.1.subtype) w := by
  intro p q he
  subst q
  intro A hp hq gr U F ha τ z a Q b hc L
  exact ⟨ha, Q, L, hc, rfl, rfl, fun _ _ => rfl⟩

end HodgeAtoms
