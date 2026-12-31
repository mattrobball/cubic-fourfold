module

public import Mathlib.RingTheory.MvPolynomial.Ideal
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.normal_cone_functorial_map.graded_polynomial

public section
open MvPolynomial
open scoped TensorProduct
namespace HodgeAtoms.Stack

/-- Stabilize the upper cone using a basis over the original quotient ring. -/
theorem regularSpecialization_upperPolynomialEquiv {R : Type} [CommRing R]
    (J : Ideal R) {Q : Type} [CommRing Q] [Algebra Q J.AssociatedGraded]
    {B : Type} [AddCommGroup B] [Module Q B] {n : ℕ}
    (e : Module.Basis (Fin n) Q B) (K : Ideal (MvPolynomial (Fin n) R))
    (hK : K = J.map C ⊔ idealOfVars (Fin n) R) (hJK : J ≤ K.comap C)
    (hX : ∀ i : Fin n, X i ∈ K ^ 1) :
    ∃ E : (SymmetricAlgebra Q B ⊗[Q] J.AssociatedGraded) ≃+* K.AssociatedGraded,
      (∀ i, E (SymmetricAlgebra.ι Q B (e i) ⊗ₜ[Q] (1 : J.AssociatedGraded)) =
        Ideal.AssociatedGraded.mk K 1 ⟨X i, hX i⟩) ∧
      (∀ z, E ((1 : SymmetricAlgebra Q B) ⊗ₜ[Q] z) =
        Ideal.AssociatedGraded.map C hJK z) := by
  let φ : MvPolynomial (Fin n) J.AssociatedGraded →+* K.AssociatedGraded :=
    eval₂Hom (Ideal.AssociatedGraded.map C hJK) (fun i => Ideal.AssociatedGraded.mk K 1 ⟨X i, hX i⟩)
  have hc (z) : φ (C z) = Ideal.AssociatedGraded.map C hJK z := eval₂Hom_C _ _ _
  have hx (i) : φ (X i) = Ideal.AssociatedGraded.mk K 1 ⟨X i, hX i⟩ := eval₂Hom_X' _ _ _
  have bij := SmoothAmbientConeGeometry.mvPolynomial_associatedGraded_bijective J K hK hJK hX φ hc hx
  let a := Algebra.TensorProduct.comm Q (SymmetricAlgebra Q B) J.AssociatedGraded
  let b := Algebra.TensorProduct.congr (AlgEquiv.refl (R := Q) (A₁ := J.AssociatedGraded))
    (SymmetricAlgebra.equivMvPolynomial e)
  let c := algebraTensorAlgEquiv (σ := Fin n) Q J.AssociatedGraded
  let E := a.toRingEquiv.trans (b.toRingEquiv.trans (c.toRingEquiv.trans (RingEquiv.ofBijective φ bij)))
  have ht (u : SymmetricAlgebra Q B) (z : J.AssociatedGraded) :
      E (u ⊗ₜ[Q] z) = φ (z • MvPolynomial.map (algebraMap Q J.AssociatedGraded)
        (SymmetricAlgebra.equivMvPolynomial e u)) := by
    change φ (c (z ⊗ₜ[Q] SymmetricAlgebra.equivMvPolynomial e u)) = _
    rw [show c = algebraTensorAlgEquiv (σ := Fin n) Q J.AssociatedGraded from rfl,
      algebraTensorAlgEquiv_tmul]
  have hz (z) : E ((1 : SymmetricAlgebra Q B) ⊗ₜ[Q] z) =
      Ideal.AssociatedGraded.map C hJK z := by
    rw [ht, map_one, map_one, smul_eq_C_mul, mul_one, hc]
  refine ⟨E, fun i => ?_, hz⟩
  rw [ht, SymmetricAlgebra.equivMvPolynomial_ι_apply, map_X, one_smul, hx]

end HodgeAtoms.Stack
