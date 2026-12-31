module

public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.unique
public import Mathlib.LinearAlgebra.Dual.Basis

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Duality with a restricted basis gives a spanning family even when the
source acts through a different presentation of the ring of functions. -/
theorem coneSpecialization_outerSpan {X : StackInGroupoids.{0}}
    (B : StackFiniteLocallyFreeModule X)
    {z t : X.toSchPseudofunctor.CoGrothendieck} [IsAffine z.base] [IsAffine t.base]
    (f : z ⟶ t) {n : ℕ} (b : Module.Basis (Fin n) Γ(t.base, ⊤) (B.carrier.val.obj (op t)))
    {A : Type} [CommRing A] (ρ : A ≃+* Γ(z.base, ⊤))
    {D : Type*} [AddCommGroup D] [Module A D] [Module Γ(z.base, ⊤) D]
    (hρ : ∀ (a : A) (x : D), a • x = ρ a • x)
    (l : D ≃ₗ[Γ(z.base, ⊤)] Module.Dual Γ(z.base, ⊤) (B.carrier.val.obj (op z)))
    (s : Fin n → D)
    (hs : ∀ i j, l (s i) (B.carrier.val.map f.op (b j)) = if i = j then 1 else 0) :
    Submodule.span A (Set.range s) = ⊤ := by
  obtain ⟨c, hc⟩ := stackFiniteLocallyFree_affineBasis B f b
  have h : ∀ i, l (s i) = c.dualBasis i := by
    intro i
    apply c.ext
    intro j
    rw [Module.Basis.dualBasis_apply, Module.Basis.repr_self, hc, hs, Finsupp.single_apply]
    simp [eq_comm]
  apply top_unique
  intro x _
  have eq : ∑ i, ρ.symm (c.dualBasis.repr (l x) i) • s i = x := by
    apply l.injective
    rw [map_sum]
    refine Eq.trans ?_ (c.dualBasis.sum_repr (l x))
    apply Finset.sum_congr rfl
    intro i _
    rw [hρ, map_smul, h, ρ.apply_symm_apply]
  rw [← eq]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self i))

end HodgeAtoms.Stack
