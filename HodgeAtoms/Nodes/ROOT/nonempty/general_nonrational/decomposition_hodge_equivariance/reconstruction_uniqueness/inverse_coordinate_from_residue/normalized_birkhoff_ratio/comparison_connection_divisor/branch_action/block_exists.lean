module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_divisor.block_mul_chain
public section
namespace HodgeAtoms
open scoped BigOperators

/-- One choice of simultaneous assembly works for all block operators, all
columns, and all diagonal row weights over a fixed ring endomorphism. -/
@[blueprint "HodgeAtoms.exists_comparison_block_mul_chain"]
theorem exists_comparison_block_mul_chain {RW IX : Type} [Ring RW] {ιZ : ℕ → Type}
    {r nX nZ : ℕ} [Fintype (IX ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    [DecidableEq (IX ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    (eX : IX ≃ Fin nX) (eZ : (Σ q, ιZ q) ≃ Fin nZ) (σ : RW →+* RW) :
    let IZ := Σ q, ιZ q
    let K := IX ⊕ (Σ q, Fin (r - 1) × ιZ q)
    let X := Matrix (Fin nX) (Fin nX) RW
    let Z := Matrix (Fin nZ) (Fin nZ) RW
    ∃ blockMat : X → (Fin (r - 1) → Z) → Matrix K K RW,
    (∀ (AX : X) (AZ : Fin (r - 1) → Z) (U : Matrix K K RW) (i : IX) (j : K),
      (blockMat AX AZ * U) (.inl i) j =
        (AX * (show Matrix (Fin nX) K RW from fun k j' => U (.inl (eX.symm k)) j')) (eX i) j) ∧
    (∀ (AX : X) (AZ : Fin (r - 1) → Z) (U : Matrix K K RW)
        (t : Fin (r - 1)) (i : IZ) (j : K),
      (blockMat AX AZ * U) (.inr ⟨i.1, t, i.2⟩) j =
        (AZ t * (show Matrix (Fin nZ) K RW from fun k j' =>
          U (.inr ⟨(eZ.symm k).1, t, (eZ.symm k).2⟩) j')) (eZ i) j) ∧
    ∀ (AX BX : X) (AZ BZ : Fin (r-1) → Z) (MX : K → X) (MZ : Fin (r-1) → K → Z)
      (cX : K → IX → RW) (cZ : K → IZ → RW),
      AX.map σ + ∑ a, Matrix.diagonal (fun o => cX a (eX.symm o)) * (MX a).map σ = BX →
      (∀ t, (AZ t).map σ + ∑ a, Matrix.diagonal (fun o => cZ a (eZ.symm o)) * (MZ t a).map σ = BZ t) →
      (blockMat AX AZ).map σ + ∑ a,
        Matrix.diagonal (Sum.elim (cX a) (fun i => cZ a ⟨i.1,i.2.2⟩)) *
          (blockMat (MX a) (fun t => MZ t a)).map σ = blockMat BX BZ := by
  intro IZ K X Z
  let blockMat (AX : Matrix (Fin nX) (Fin nX) RW) (AZ : Fin (r - 1) → Matrix (Fin nZ) (Fin nZ) RW) :
      Matrix K K RW := fun i j =>
    match i, j with
    | .inl ix, .inl jx => AX (eX ix) (eX jx)
    | .inr ⟨q1, t1, i1⟩, .inr ⟨q2, t2, i2⟩ =>
      if t1 = t2 then AZ t1 (eZ ⟨q1, i1⟩) (eZ ⟨q2, i2⟩) else 0
    | _, _ => 0
  exact ⟨blockMat, comparison_block_mul_chain (r := r) eX eZ σ⟩

end HodgeAtoms
