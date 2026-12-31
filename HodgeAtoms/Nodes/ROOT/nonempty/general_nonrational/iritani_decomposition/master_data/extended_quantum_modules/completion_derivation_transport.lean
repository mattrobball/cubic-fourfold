module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.AlgCat.Basic
public import Mathlib.Topology.Defs.Basic

public section

namespace HodgeAtoms

@[blueprint "completion_derivation_transport"]
theorem completionDerivation_transport
    {R : Type} [CommRing R]
    {C A : AlgCat R} (hA : A = C)
    (topC : TopologicalSpace C)
    (Z_C : C →ₗ[R] C)
    (hcont : @Continuous C C topC topC Z_C)
    (h1 : Z_C 1 = 0)
    (hleib : ∀ x y, Z_C (x * y) = Z_C x * y + x * Z_C y)
    {I J : Type} (z : C) (Q : I → C) (b : J → C)
    (hz : Z_C z = z)
    (hQ : ∀ i, Z_C (Q i) = 0)
    (hb : ∀ j, Z_C (b j) = 0) :
    let lift : C → A :=
      (congrArg (fun B : AlgCat R => (B : Type)) hA).symm.mp
    letI : TopologicalSpace A :=
      (congrArg (fun B : AlgCat R => TopologicalSpace B) hA).symm.mp topC
    ∃ (Z_A : A →ₗ[R] A),
      Continuous Z_A ∧ Z_A 1 = 0 ∧
      (∀ x y, Z_A (x * y) = Z_A x * y + x * Z_A y) ∧
      (∀ y, Z_A (lift y) = lift (Z_C y)) ∧
      Z_A (lift z) = lift z ∧
      (∀ i, Z_A (lift (Q i)) = 0) ∧
      (∀ j, Z_A (lift (b j)) = 0) := by
  subst A
  refine ⟨Z_C, hcont, h1, hleib, ?_, ?_, ?_, ?_⟩
  · intro y
    rfl
  · exact hz
  · exact hQ
  · exact hb

end HodgeAtoms
