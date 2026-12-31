module
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».bulk_monomial_parity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_super_parity

public noncomputable section

namespace HodgeAtoms
open scoped TensorProduct

variable (R : Type) [CommRing R] {ι : Type} [LinearOrder ι]
  (d : ι → ℕ) (p : ZMod 2) (x : NatBulkSuperPolynomialAlgebra R d)

/-- On the parity-`p` subspace of the native bulk superpolynomial algebra, the parity involution
acts by its sign. -/
theorem natBulkSuperParityMap_homogeneous
    (hx : x ∈ ⨆ w : ℤ, CountableSuperPolynomialAlgebra.homogeneousComponent R d (w, p)) :
    natBulkSuperParityMap R d x = if p = 1 then -x else x := by
  classical
  refine Submodule.iSup_induction
    (p := fun w : ℤ => CountableSuperPolynomialAlgebra.homogeneousComponent R d (w, p))
    (motive := fun a => natBulkSuperParityMap R d a = if p = 1 then -a else a)
    hx ?_ ?_ ?_
  · intro w a ha
    rw [CountableSuperPolynomialAlgebra.homogeneousComponent_def] at ha
    refine Submodule.span_induction
      (p := fun b _ => natBulkSuperParityMap R d b = if p = 1 then -b else b)
      ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨s, hs, rfl⟩
      have hp : (s.2.card : ZMod 2) = p := congrArg Prod.snd hs
      rw [Module.Basis.tensorProduct_apply', natBulkSuperParityMap_tmul,
        TauCeti.ExteriorAlgebra.involute_basis, TensorProduct.tmul_smul]
      by_cases h : p = 1
      · have ho : Odd s.2.card := ZMod.natCast_eq_one_iff_odd.mp (hp.trans h)
        simp only [ite_eq_left h, ho.neg_one_pow]
        let a := (MvPolynomial.basisMonomials {a : ι // Even (d a)} R) s.1
        let b := (Finsupp.basisSingleOne (R := R) (ι := {a : ι // Odd (d a)})).ExteriorAlgebra s.2
        change (-1 : R) • (a ⊗ₜ[R] b) = -(a ⊗ₜ[R] b)
        exact neg_one_smul R (a ⊗ₜ[R] b)
      · have he : Even s.2.card :=
          Nat.not_odd_iff_even.mp (fun ho => h (hp.symm.trans ho.natCast_zmod_two))
        simp [h, he.neg_one_pow]
    · simp
    · intro b c hb hc h₁ h₂
      by_cases h : p = 1 <;> simp [h, map_add, h₁, h₂, add_comm]
    · intro c b hb h₁
      by_cases h : p = 1 <;> simp [h, map_smul, h₁]
  · simp
  · intro a b h₁ h₂
    by_cases h : p = 1 <;> simp [h, map_add, h₁, h₂, add_comm]

end HodgeAtoms
