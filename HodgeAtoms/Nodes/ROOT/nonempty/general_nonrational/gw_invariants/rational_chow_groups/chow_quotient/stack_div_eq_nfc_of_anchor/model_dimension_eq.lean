module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.model_height_witness
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

@[blueprint "stack_div_anchor_model_dimension_eq"]
theorem stackDivAnchorModelDimensionEq {K K' : Type u} [Field K] [Field K']
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (k : ℤ) (hk : -1 ≤ k) (W : IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (U₀ : Scheme.{u}) (t₀ : StackInGroupoids.Hom (schemeStack U₀) W.W.toStack)
    (ht₀ : IsRepresentableWith (HoldsViaSome @Etale) t₀)
    (hts₀ : IsRepresentableWith (HoldsViaSome @Surjective) t₀)
    (ξ : StackPoints X.X)
    (hξ : closure {ξ} = Set.range (StackPoints.ofScheme
      (t₀.vcomp (ClosedSubstack.inclusionOver X W.W).left)))
    (Y : StackOver (Spec (CommRingCat.of K'))) (ζ : StackPoints Y.X)
    (hY : (⟨Y.X, ζ⟩ : Σ Z : StackInGroupoids.{u}, StackPoints Z) = ⟨X.X, ξ⟩)
    (k' : ℤ) (hk' : -1 ≤ k') (W' : IntegralClosedSubstack Y)
    (hW' : W'.dimension = if 0 ≤ k' + 1 then ((k' + 1).toNat : WithBot ℕ∞) else ⊥)
    (U' : Scheme.{u}) (t' : StackInGroupoids.Hom (schemeStack U') W'.W.toStack)
    (ht' : IsRepresentableWith (HoldsViaSome @Etale) t')
    (hts' : IsRepresentableWith (HoldsViaSome @Surjective) t')
    (hζ : closure {ζ} = Set.range (StackPoints.ofScheme
      (t'.vcomp (ClosedSubstack.inclusionOver Y W'.W).left))) :
    W'.dimension = W.dimension ∧ k' = k := by
  have hξdim := stackDivAnchorHeightWitness X hX k W hW U₀ t₀ ht₀ hts₀ ξ hξ
  have hY' : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y :=
    ⟨W'.isDeligneMumford, W'.isSeparated, W'.isFiniteType⟩
  have hζdim := stackDivAnchorHeightWitness Y hY' k' W' hW' U' t' ht' hts' ζ hζ
  have hheight : @height _ (specializationPreorder (StackPoints Y.X)) ζ =
      @height _ (specializationPreorder (StackPoints X.X)) ξ :=
    congrArg (fun p : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
      @height _ (specializationPreorder (StackPoints p.1)) p.2) hY
  rcases hξdim with ⟨m, hm, hmk⟩
  rcases hζdim with ⟨n, hn, hnk⟩
  have hnm : n = m := by exact_mod_cast hn.symm.trans (hheight.trans hm)
  have hkk : k' = k := by omega
  constructor
  · rw [hW', hW, hkk]
  · exact hkk

end HodgeAtoms.Stack
