module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.substitution_equivariant_of_matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.rebase
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.block_image
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause_public.IsSubstitutionEquivariant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Defs

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- A reconstruction given in the Kirwan basis yields the substitution identities in
the original bases, provided all three basis transitions intertwine the group actions. -/
theorem isSubstitutionEquivariant_of_reconstructed
    {R T : Type*} [CommRing R] [Ring T] [Algebra R T]
    {V VX VZ : Type*} [AddCommGroup V] [Module R V] [AddCommGroup VX] [Module R VX]
    [AddCommGroup VZ] [Module R VZ]
    {J JX JZ : Type*} [Fintype J] [DecidableEq J] [Fintype JX] [DecidableEq JX]
    [Fintype JZ] [DecidableEq JZ] {m : ℕ}
    (c : Module.Basis J R V) (cX : Module.Basis JX R VX) (cZ : Module.Basis JZ R VZ)
    (σ : T →ₐ[R] T) (M : Matrix J J R) (MX : Matrix JX JX R) (MZ : Matrix JZ JZ R)
    (τc : JX → T) (ςc : Fin m → JZ → T)
    (Ψ : V ⊗[R] T ≃ₗ[R] (VX ⊗[R] T) × (Fin m → VZ ⊗[R] T))
    (hleft : ∀ (f : T) (y : V ⊗[R] T),
      Ψ (LinearMap.lTensor V (LinearMap.mulLeft R f) y) =
        (LinearMap.lTensor VX (LinearMap.mulLeft R f) (Ψ y).1,
          fun j => LinearMap.lTensor VZ (LinearMap.mulLeft R f) ((Ψ y).2 j)))
    {K I D : Type*} [Fintype K] [DecidableEq K] [Fintype I] [Fintype D]
    (U : Matrix K K R) (hu : IsUnit U) (A : Matrix I I R) (Z : Matrix D D R)
    (ι : I → K) (κ : Fin m → D → K)
    (hι : ∀ i (x : K → T), ∑ k, U (ι i) k • x k = ∑ s, A i s • x (ι s))
    (hκ : ∀ j i (x : K → T), ∑ k, U (κ j i) k • x k = ∑ s, Z i s • x (κ j s))
    (v : K → V) (w : I → VX) (u : D → VZ) (C : Matrix K J R)
    (hc : ∀ a, c a = ∑ b, C b a • v b) (hc' : C * M = U * C)
    (t : K → T) (P : K → K → T)
    (ht : ∀ i, σ (t i) = ∑ j, U i j • t j)
    (hp : ∀ i j, σ (P i j) = ∑ l, Ring.inverse U l j • ∑ r, U i r • P r l) :
    let B : Matrix JX I R := Matrix.of fun i s => cX.repr (w s) i
    let G : Matrix JZ D R := Matrix.of fun i s => cZ.repr (u s) i
    B * A = MX * B → G * Z = MZ * G →
    (∀ i, τc i = ∑ s, B i s • t (ι s)) →
    (∀ j i, ςc j i = ∑ s, G i s • t (κ j s)) →
    (∀ a, Ψ (v a ⊗ₜ[R] 1) =
      (∑ s, w s ⊗ₜ[R] P (ι s) a, fun j => ∑ s, u s ⊗ₜ[R] P (κ j s) a)) →
    IsSubstitutionEquivariant c cX cZ σ M MX MZ τc ςc Ψ := by
  intro B G hb hg hτ hς hΨ
  have hx := reconstructed_block_change_of_basis σ U hu A M MX ι hι B C hb hc' t P ht hp
  have hz (j : Fin m) := reconstructed_block_change_of_basis σ U hu Z M MZ (κ j) (hκ j)
    G C hg hc' t P ht hp
  refine isSubstitutionEquivariant_of_matrix c cX cZ σ M MX MZ τc ςc Ψ hleft ?_ ?_
    (fun i a => ∑ b, C b a • ∑ s, B i s • P (ι s) b)
    (fun j i a => ∑ b, C b a • ∑ s, G i s • P (κ j s) b)
    ?_ ?_ hx.2 (fun j => (hz j).2)
  · intro i
    simp only [hτ]
    exact hx.1 i
  · intro j i
    simp only [hς]
    exact (hz j).1 i
  · intro a
    let F := (LinearMap.fst R (VX ⊗[R] T) (Fin m → VZ ⊗[R] T)).comp Ψ.toLinearMap
    refine reconstructed_block_tensor_image F v w c cX B C (fun s => (cX.sum_repr (w s)).symm)
      hc (fun s b => P (ι s) b) ?_ a
    exact fun b => congrArg Prod.fst (hΨ b)
  · intro a j
    let F := (LinearMap.proj j).comp
      ((LinearMap.snd R (VX ⊗[R] T) (Fin m → VZ ⊗[R] T)).comp Ψ.toLinearMap)
    refine reconstructed_block_tensor_image F v u c cZ G C (fun s => (cZ.sum_repr (u s)).symm)
      hc (fun s b => P (κ j s) b) ?_ a
    exact fun b => congrArg (fun x => x.2 j) (hΨ b)

end HodgeAtoms
