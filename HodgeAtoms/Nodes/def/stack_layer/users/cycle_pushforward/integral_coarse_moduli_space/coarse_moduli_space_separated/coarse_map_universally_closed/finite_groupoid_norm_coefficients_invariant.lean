module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid
public import TauCeti.LinearAlgebra.Charpoly.Projective
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_groupoid_tensor_shear
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_groupoid_tensor_shear_charpoly

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For an affine scheme groupoid, the coefficients of the reversed characteristic polynomial
of multiplication by the target pullback of a function are invariant under the source and target
maps, provided the arrow algebra is finite projective over the object algebra. -/
@[blueprint "finite_groupoid_norm_coefficients_invariant"]
theorem finite_groupoid_norm_coefficients_invariant
    {V R : Scheme.{u}} [IsAffine V] [IsAffine R]
    (G : AffineSchemeGroupoid V R) :
    let A := Γ(V, ⊤)
    let B := Γ(R, ⊤)
    letI : Algebra A B := G.source.appTop.hom.toAlgebra
    ∀ [Module.Finite A B] [Module.Projective A B] (f : A) (i : ℕ),
      (LinearMap.projectiveCharpolyRev
        (Algebra.lmul A B (G.target.appTop.hom f))).coeff i ∈
          G.source.appTop.hom.eqLocus G.target.appTop.hom := by
  dsimp only
  let A := Γ(V, ⊤)
  let B := Γ(R, ⊤)
  letI : Algebra A B := G.source.appTop.hom.toAlgebra
  intro hfin hproj f i
  obtain ⟨σ, hσ_inv, hσ, hσ_target, φ, hφ_mul, hφ⟩ :=
    finite_groupoid_tensor_shear G
  letI : RingHomInvPair (σ : B →+* B) (σ.symm : B →+* B) :=
    ⟨by ext b; simp, by ext b; simp⟩
  letI : RingHomInvPair (σ.symm : B →+* B) (σ : B →+* B) :=
    ⟨by ext b; simp, by ext b; simp⟩
  exact finite_groupoid_tensor_shear_charpoly (t := G.target.appTop.hom) (σ := σ)
    (hσ := by intro a; simpa only [RingHom.algebraMap_toAlgebra] using hσ a)
    (φ := φ) (hφ_mul := hφ_mul) (hφ := hφ.1) f i

end HodgeAtoms.Stack
