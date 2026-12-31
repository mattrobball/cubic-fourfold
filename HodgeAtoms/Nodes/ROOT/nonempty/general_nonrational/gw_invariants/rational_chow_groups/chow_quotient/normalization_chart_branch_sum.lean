module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_div
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_chart_field_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_chart_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_nfd_independent_normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_nfd_independent_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_nfc_eq_weighted
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfd_of_anchor

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

open Classical in
/-- A finite normalization reads the principal coefficient using the full fibre
ranks of its reduced divisors at a field representative. The function-field
comparison is the canonical evaluation-compatible one of
`stack_coarse_generic_function_field`, chosen as displayed. -/
@[blueprint "stack_normalization_chart_branch_sum"]
theorem normalizationField_branchSum {K : Type u} [Field K]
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
      (t₀.vcomp (ClosedSubstack.inclusionOver X W.W).left))) :
    ∃ a : substackFunctionField X W ≃+* functionField X.X ξ,
      a = (coarseGenericFunctionField X W ξ ⟨U₀, t₀, ht₀, hts₀, hξ⟩).exists.choose ∧
      (∀ η : StackPoints X.X, ∃ (F : Type u) (hF : Field F),
        letI := hF
        ∃ r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) X.X,
          StackPoints.ofScheme r (IsLocalRing.closedPoint F) = η) ∧
      ∀ (ν : normalizationDatum X W) (f : (substackFunctionField X W)ˣ),
        let p : ν.source.toOver ⟶ X.toOver := ν.nu ≫ ClosedSubstack.inclusionOver X W.W
        let z := principalDivisor K X k W hW ν f
        IsRepresentableWith
          (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
            ∃ (V : Scheme.{u}) (e : yoneda.obj V ≅ Z), IsFinite (yoneda.preimage (e.hom ≫ q)))
          p.left ∧
        ∀ (F : Type u) [Field F]
          (r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) X.X),
          let η := StackPoints.ofScheme r (IsLocalRing.closedPoint F)
          (∃ m : ℕ, @height _ (specializationPreorder (StackPoints X.X)) η = m ∧
            (m : ℤ) = k) →
          (div X.X ξ (Units.map a.toMonoidHom f) η : ℚ) =
            ∑ D ∈ z.support, (finitePointFiberDegree
              ((ClosedSubstack.inclusionOver ν.source D.1.W).left.vcomp p.left) r : ℚ) * z D := by
  classical
  refine ⟨(coarseGenericFunctionField X W ξ ⟨U₀, t₀, ht₀, hts₀, hξ⟩).exists.choose,
    rfl, stack_chart_field_rep X hX, ?_⟩
  intro ν f
  refine ⟨stack_chart_finite X W ν, ?_⟩
  intro F _ r η hη
  obtain ⟨F₀, hF₀, r₀, hr₀, hdiv⟩ := stack_div_eq_nfd_of_anchor X hX k hk W hW U₀ t₀ ht₀ hts₀ ξ hξ f
    η hη
  have hrr : StackPoints.ofScheme r₀ (IsLocalRing.closedPoint F₀) =
      StackPoints.ofScheme r (IsLocalRing.closedPoint F) := hr₀
  rw [hdiv]
  refine (stack_nfd_independent_normalization X k hk W hW
    (Classical.choice (dmStackNormalization_exists K X W)) ν f r₀).trans ?_
  rw [← stack_div_nfc_eq_weighted X k hk W hW ν f r₀,
    ← stack_div_nfc_eq_weighted X k hk W hW ν f r,
    stack_nfd_independent_rep X k hk W hW ν f r₀ r hrr]

end HodgeAtoms.Stack
