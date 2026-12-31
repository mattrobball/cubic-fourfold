module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_super_parity_public.coneBulkSuperParityMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator.api

@[expose] public section

open scoped TensorProduct

namespace HodgeAtoms

/-- The raw odd-coordinate parity algebra endomorphism over a general coefficient algebra `S`:
it is the identity on the coefficient and curve factors, the exterior grade involution on the
bulk factor, agrees with the linear raw parity map, and sends each bulk generator `b_k` to
`(-1)^(d k) • b_k`. -/
@[blueprint "cone_bulk_parity_raw_map_general"]
theorem coneBulkParityRawMap_general_exists
    (R : Type) [CommRing R] (S : Type) [CommRing S] [Algebra R S]
    (M : Type) [AddCommMonoid M] (d : {a : ℕ // 0 < a} → ℕ) :
    ∃ π : (TensorProduct R (TensorProduct R S (AddMonoidAlgebra R M))
        (NatBulkSuperPolynomialAlgebra R d)) →ₐ[R]
        (TensorProduct R (TensorProduct R S (AddMonoidAlgebra R M))
        (NatBulkSuperPolynomialAlgebra R d)),
      (∀ (sm : TensorProduct R S (AddMonoidAlgebra R M))
        (b : NatBulkSuperPolynomialAlgebra R d),
        π (sm ⊗ₜ[R] b) = sm ⊗ₜ[R]
          ((Algebra.TensorProduct.map (AlgHom.id R
            (MvPolynomial {j : {a : ℕ // 0 < a} // Even (d j)} R))
            CliffordAlgebra.involute) b)) ∧
      (∀ x, π x = LinearMap.lTensor _ (natBulkSuperParityMap R d) x) ∧
      (∀ k : {k : ℕ // 0 < k},
        π (((1 : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] natBulkGenerator R d k) =
          (-1 : R) ^ d k •
            (((1 : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R]
              natBulkGenerator R d k)) := by
  classical
  let πs : NatBulkSuperPolynomialAlgebra R d →ₐ[R] NatBulkSuperPolynomialAlgebra R d :=
    Algebra.TensorProduct.map (AlgHom.id R _) CliffordAlgebra.involute
  let π : (TensorProduct R (TensorProduct R S (AddMonoidAlgebra R M))
      (NatBulkSuperPolynomialAlgebra R d)) →ₐ[R]
      (TensorProduct R (TensorProduct R S (AddMonoidAlgebra R M))
      (NatBulkSuperPolynomialAlgebra R d)) :=
    Algebra.TensorProduct.map (AlgHom.id R _) πs
  have hπs_tmul : ∀ (a : MvPolynomial {j : {a : ℕ // 0 < a} // Even (d j)} R)
      (e : ExteriorAlgebra R ({j : {a : ℕ // 0 < a} // Odd (d j)} →₀ R)),
      πs (a ⊗ₜ[R] e) = a ⊗ₜ[R] CliffordAlgebra.involute e := by
    intro a e
    exact Algebra.TensorProduct.map_tmul (AlgHom.id R _) CliffordAlgebra.involute a e
  have hπ_tmul : ∀ (sm : TensorProduct R S (AddMonoidAlgebra R M))
      (b : NatBulkSuperPolynomialAlgebra R d),
      π (sm ⊗ₜ[R] b) = sm ⊗ₜ[R] πs b := by
    intro sm b
    exact Algebra.TensorProduct.map_tmul (AlgHom.id R _) πs sm b
  have hlin : ∀ x, π x = LinearMap.lTensor _ (natBulkSuperParityMap R d) x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul sm b =>
      induction sm using TensorProduct.induction_on with
      | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero]
      | tmul s m =>
        induction b using TensorProduct.induction_on with
        | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
        | tmul a e =>
          rw [LinearMap.lTensor_tmul, natBulkSuperParityMap_tmul, hπ_tmul, hπs_tmul]
        | add b₁ b₂ hb₁ hb₂ => simp only [TensorProduct.tmul_add, map_add, hb₁, hb₂]
      | add sm₁ sm₂ hsm₁ hsm₂ => simp only [TensorProduct.add_tmul, map_add, hsm₁, hsm₂]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hπs_gen : ∀ k : {k : ℕ // 0 < k},
      πs (natBulkGenerator R d k) = (-1 : R) ^ d k • natBulkGenerator R d k := by
    intro k
    by_cases hk : Even (d k)
    · rw [natBulkGenerator_of_even R d k hk, hπs_tmul, map_one CliffordAlgebra.involute,
        hk.neg_one_pow, one_smul]
    · have hodd : Odd (d k) := Nat.not_even_iff_odd.mp hk
      rw [natBulkGenerator_of_odd R d k hodd, hπs_tmul, CliffordAlgebra.involute_ι,
        hodd.neg_one_pow, TensorProduct.tmul_neg]
      rw [show (CliffordAlgebra.ι (0 : QuadraticForm R
            ({j : {a : ℕ // 0 < a} // Odd (d j)} →₀ R)))
          (Finsupp.single (⟨k, hodd⟩ : {j : {a : ℕ // 0 < a} // Odd (d j)}) (1 : R)) =
        ExteriorAlgebra.ι R
          (Finsupp.single (⟨k, hodd⟩ : {j : {a : ℕ // 0 < a} // Odd (d j)}) (1 : R)) from rfl]
      module
  refine ⟨π, ?_, hlin, ?_⟩
  · intro sm b
    exact hπ_tmul sm b
  · intro k
    rw [hπ_tmul, hπs_gen, TensorProduct.tmul_smul]

end HodgeAtoms
