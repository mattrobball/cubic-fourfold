module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.first_chern_class_additiveChild1
public import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.first_chern_class_additive.isomorphism_invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.first_chern_class_additive.tensor_additivity

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace HodgeAtoms

/-- Isomorphism invariance, tensor additivity, and the positive tensor-power formula for the
canonical rational exponential-sequence first Chern class on an arbitrary smooth separated
finite-type complex scheme. The definition is assembled over the finite clopen pieces on which
the relative dimension is constant, so no common relative dimension is assumed for `Y`. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.first_chern_class_additive"]
theorem first_chern_class_additive
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.Smooth Y.hom]
    [AlgebraicGeometry.LocallyOfFiniteType Y.hom]
    [AlgebraicGeometry.QuasiCompact Y.hom]
    (hSeparated : Scheme.IsSeparated Y.left)
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    (N N' L M : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left) :
    (∀ (e : N ≅ N'),
      rationalAlgebraicLineBundleFirstChernClass Y hSeparated N =
        rationalAlgebraicLineBundleFirstChernClass Y hSeparated N') ∧
    (rationalAlgebraicLineBundleFirstChernClass Y hSeparated
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L M) =
      rationalAlgebraicLineBundleFirstChernClass Y hSeparated L +
        rationalAlgebraicLineBundleFirstChernClass Y hSeparated M) ∧
    (∀ (n : ℤ) (hn : 1 ≤ n),
      rationalAlgebraicLineBundleFirstChernClass Y hSeparated
          (Nat.rec (motive := fun _ => TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left) L
            (fun _ P => TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct P L)
            (n.toNat - 1)) =
        n • rationalAlgebraicLineBundleFirstChernClass Y hSeparated L) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e
    exact rationalAlgebraicLineBundleFirstChernClass_isomorphism_invariance
      Y hSeparated N N' e
  · exact rationalAlgebraicLineBundleFirstChernClass_tensor_additivity Y hSeparated L M
  · intro n hn
    let c := rationalAlgebraicLineBundleFirstChernClass Y hSeparated L
    let power : ℕ → TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left :=
      Nat.rec (motive := fun _ => TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left) L
        (fun _ P => TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct P L)
    have hpower : ∀ k : ℕ,
        rationalAlgebraicLineBundleFirstChernClass Y hSeparated (power k) =
          ((k : ℤ) + 1) • c := by
      intro k
      induction k with
      | zero => simp [power, c]
      | succ k ih =>
          change rationalAlgebraicLineBundleFirstChernClass Y hSeparated
              (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct (power k) L) = _
          rw [rationalAlgebraicLineBundleFirstChernClass_tensor_additivity,
            ih]
          simp [c, Int.natCast_succ, add_smul]
    have hn0 : 0 ≤ n := by omega
    have hcast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn0
    have hnNat : 1 ≤ n.toNat := by
      have hn' : (1 : ℤ) ≤ (n.toNat : ℤ) := by rw [hcast]; exact hn
      exact_mod_cast hn'
    have hcastIndex : ((n.toNat - 1 : ℕ) : ℤ) + 1 = n := by
      rw [Nat.cast_sub hnNat, hcast]
      omega
    simpa [power, c, hcastIndex] using hpower (n.toNat - 1)

end HodgeAtoms

