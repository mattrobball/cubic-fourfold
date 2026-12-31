module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_principal_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_nfd_independent_normalization.normalization_stack_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_nfd_independent_normalization.equiv_integral_substacks_and_fiber_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_nfd_independent_normalization.equiv_principal_divisor

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open _root_.HodgeAtoms.Stack.IntegralSubstack

universe u

open Classical in
/-- The fibre-degree weighted sum of a principal divisor does not depend on
the chosen normalization. -/
@[blueprint "stack_nfd_independent_normalization"]
theorem stack_nfd_independent_normalization {K F : Type u} [Field K] [Field F]
    (X : StackOver (Spec (CommRingCat.of K)))
    (k : ℤ) (hk : 0 ≤ k) (W : IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν₁ ν₂ : normalizationDatum X W) (f : (substackFunctionField X W)ˣ)
    (r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) X.X) :
    (let p₁ : ν₁.source.toOver ⟶ X.toOver := ν₁.nu ≫ ClosedSubstack.inclusionOver X W.W
     let z₁ := principalDivisor K X k W hW ν₁ f
     ∑ D ∈ z₁.support, (finitePointFiberDegree
       ((ClosedSubstack.inclusionOver ν₁.source D.1.W).left.vcomp p₁.left) r : ℚ) * z₁ D) =
    (let p₂ : ν₂.source.toOver ⟶ X.toOver := ν₂.nu ≫ ClosedSubstack.inclusionOver X W.W
     let z₂ := principalDivisor K X k W hW ν₂ f
     ∑ D ∈ z₂.support, (finitePointFiberDegree
       ((ClosedSubstack.inclusionOver ν₂.source D.1.W).left.vcomp p₂.left) r : ℚ) * z₂ D) := by
  dsimp only
  obtain ⟨Φ, Ψ, hΦΨ, hΨΦ, hΦν, hΨν⟩ := normalization_stack_equiv X W ν₁ ν₂
  obtain ⟨e, he, hdeg⟩ := equiv_integral_substacks_and_fiber_degree X k hk W ν₁ ν₂
    Φ Ψ hΦΨ hΨΦ hΦν hΨν r
  have hcoeff : ∀ D, principalDivisor K X k W hW ν₁ f D =
      principalDivisor K X k W hW ν₂ f (e D) := fun D =>
    equiv_principal_divisor X k hk W hW ν₁ ν₂ f Φ Ψ hΦΨ hΨΦ hΦν hΨν D (e D) (he D)
  refine Finset.sum_equiv e (fun D => ?_) (fun D _ => ?_)
  · simp only [Finsupp.mem_support_iff, ne_eq, hcoeff D]
  · rw [hdeg D, hcoeff D]

end HodgeAtoms.Stack
