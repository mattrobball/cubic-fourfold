module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_div
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_nfc_eq_weighted
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_chart_field_rep
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_exists

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

open Classical in
/-- At the anchor presentation (surjective étale atlas `t₀` of `W` whose image
is the closure of `ξ`), the anchor normalization `ν₀`, and a field-valued
representative `r₀` of a dimension-`k` point `η`, the stack divisor coefficient
`div (a f) η` — with `a` the canonical function-field isomorphism of
`stack_coarse_generic_function_field` and `div` the stack divisor of
`def.chow.stack_div` — equals the finite point fibre degree weighted sum of the
principal divisor of `f` on `ν₀` over `r₀`. -/
@[blueprint "stack_div_eq_nfd_of_anchor"]
theorem stack_div_eq_nfd_of_anchor {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (k : ℤ) (hk : 0 ≤ k) (W : IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (U₀ : Scheme.{u}) (t₀ : StackInGroupoids.Hom (schemeStack U₀) W.W.toStack)
    (ht₀ : IsRepresentableWith (HoldsViaSome @Etale) t₀)
    (hts₀ : IsRepresentableWith (HoldsViaSome @Surjective) t₀)
    (ξ : StackPoints X.X)
    (hξ : closure {ξ} = Set.range (StackPoints.ofScheme
      (t₀.vcomp (ClosedSubstack.inclusionOver X W.W).left)))
    (f : (substackFunctionField X W)ˣ) (η : StackPoints X.X)
    (hη : ∃ m : ℕ, @height _ (specializationPreorder (StackPoints X.X)) η = m ∧
      (m : ℤ) = k) :
    ∃ (F : Type u) (hF : Field F),
      letI := hF
      ∃ r₀ : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) X.X,
        StackPoints.ofScheme r₀ (IsLocalRing.closedPoint F) = η ∧
        (div X.X ξ (Units.map
          ((coarseGenericFunctionField X W ξ ⟨U₀, t₀, ht₀, hts₀, hξ⟩).exists.choose).toMonoidHom
          f) η : ℚ) =
        (let p : (Classical.choice (dmStackNormalization_exists K X W)).source.toOver ⟶ X.toOver :=
          (Classical.choice (dmStackNormalization_exists K X W)).nu ≫
            ClosedSubstack.inclusionOver X W.W
         let z := principalDivisor K X k W hW (Classical.choice (dmStackNormalization_exists K X W)) f
         ∑ D ∈ z.support, (finitePointFiberDegree
           ((ClosedSubstack.inclusionOver
             (Classical.choice (dmStackNormalization_exists K X W)).source D.1.W).left.vcomp
             p.left) r₀ : ℚ) * z D) := by
  classical
  obtain ⟨F₀, hF₀, r₀, hr₀⟩ := stack_chart_field_rep X hX η
  refine ⟨F₀, hF₀, r₀, hr₀, ?_⟩
  have h1 := stack_div_eq_nfc_of_anchor X hX k hk W hW U₀ t₀ ht₀ hts₀ ξ hξ f η hη (F := F₀) r₀ hr₀
  have h2 := stack_div_nfc_eq_weighted (X := X) (k := k) (hk := hk) (W := W) (hW := hW)
    (ν := Classical.choice (dmStackNormalization_exists K X W)) (f := f) (r₀ := r₀)
  have hcast : ((div X.X ξ (Units.map
      ((coarseGenericFunctionField X W ξ ⟨U₀, t₀, ht₀, hts₀, hξ⟩).exists.choose).toMonoidHom
      f) η : ℤ) : ℚ) =
    (normalizationFiberCoefficient X k W hW (Classical.choice (dmStackNormalization_exists K X W)) f r₀ : ℚ) := by
    rw [h1]
  rw [hcast, h2]

end HodgeAtoms.Stack
