module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Ideal.CotangentBaseChange
public import TauCeti.Algebra.Bialgebra.SymmetricAlgebra.BaseChange
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The conormal algebra of a regular closed immersion

Mathlib has no symmetric algebra or graded algebra of a sheaf of modules on a scheme and no regular
immersions.  The sheaves `Sym_{𝒪_Z}(C_{Z/X})` and `C_{Z/X,*} = ⊕ₙ Iⁿ/Iⁿ⁺¹` are quasi-coherent, and
over the affine open `Z ∩ U = Spec (A / I)` of `Z`, where `U = Spec A` is an affine open of `X` and
`I = I_Z(U)`, their sections are `Sym_{A/I}(I/I²)` and `⊕ₙ Iⁿ/Iⁿ⁺¹`.  So the sheaf statement is
stated through `A / I`, `I / I² = Ideal.Cotangent I`, `SymmetricAlgebra (A / I)` and the
degree-graded `A/I`-algebra `(A / I) ⊗[A] reesAlgebra I = reesAlgebra I / I • reesAlgebra I`,
whose degree-`n` part is `Iⁿ / Iⁿ⁺¹`.  The canonical graded map is the unique `A/I`-algebra map
sending `x mod I²` to the degree-one class of `x`.
-/

open AlgebraicGeometry CategoryTheory Polynomial TensorProduct

universe u

@[expose] public section

/-- For an ideal `I` of a commutative ring `A`, the canonical graded `A/I`-algebra map
`Sym_{A/I}(I/I²) ⟶ ⊕ₙ Iⁿ/Iⁿ⁺¹` is an isomorphism.  Here `⊕ₙ Iⁿ/Iⁿ⁺¹` is the conormal algebra
`(A/I) ⊗_A R(I) = R(I)/I·R(I)` of the Rees algebra `R(I) = ⊕ₙ Iⁿ ⊆ A[X]`, since `I·R(I) = ⊕ₙ Iⁿ⁺¹`,
with `x ∈ I` giving the degree-one class `1 ⊗ x X`.  The canonical map is the unique `A/I`-algebra
map sending the class of `x` in `I/I²` to `1 ⊗ x X`; it is graded, so it is an isomorphism of
graded algebras exactly when there is an `A/I`-algebra isomorphism `φ` with this value on `I/I²`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra.conormal_comparison_iso"]
def HodgeAtoms.ConormalComparisonIso {A : Type*} [CommRing A] (I : Ideal A) : Prop :=
  ∃ φ : SymmetricAlgebra (A ⧸ I) I.Cotangent ≃ₐ[A ⧸ I] (A ⧸ I) ⊗[A] reesAlgebra I,
    ∀ x : I, φ (SymmetricAlgebra.ι (A ⧸ I) I.Cotangent (Ideal.toCotangent I x)) =
      1 ⊗ₜ[A] (⟨monomial 1 (x : A), reesAlgebra.monomial_mem.2 (by simp)⟩ : reesAlgebra I)









