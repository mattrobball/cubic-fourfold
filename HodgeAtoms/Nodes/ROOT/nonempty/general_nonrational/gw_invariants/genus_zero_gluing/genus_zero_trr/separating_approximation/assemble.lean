module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.pull_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_fst_flat_pure_dim
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_negative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.scheme_approximation.api
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X Z))
  Pseudofunctor.StrongTrans.homCategory f g)

/-- A scheme open meeting every fibre gives smooth scheme approximations detecting all Chow degrees after a specified base change. -/
theorem schemeApproximation_of_hasSchemeOpen {B : StackOver S₀} (hB : IsSeparatedDMFiniteType B) {b : ℤ}
    (smooth : SmoothAlgebraicStackOfDimension B b) (h : HasSchemeOpen B hB 1) :
    ∀ (M : StackOver S₀) (hM : IsSeparatedDMFiniteType M)
      (g : StackOver.Hom M B),
      ∃ (P : Over S₀) (n : ℕ) (q : StackOver.Hom (schemeOverStack P) B),
        (Smooth P.hom ∧ IsSeparated P.hom ∧ QuasiCompact P.hom) ∧
        (IsFlatMorphismDMStacks q.left ∧ IsPureRelativeDimensionDMStacks q.left n) ∧
        IsRepresentableWith (HoldsViaSome @Smooth) q.left ∧
        ∃ (hM' : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g q))
          (flat : IsFlatMorphismDMStacks (StackOver.twoFibreProductFst g q).left)
          (rel : IsPureRelativeDimensionDMStacks (StackOver.twoFibreProductFst g q).left n),
          ∀ d : ℤ, Function.Injective
            (rationalChowFlatPullback hM' hM (StackOver.twoFibreProductFst g q) flat n rel d) := by
  intro M hM g
  obtain ⟨D, hD⟩ := exists_dimension_bound hM
  obtain ⟨w, n, hn, E, V, Z, dim, U, e, he⟩ := (hasSchemeOpen_iff _ _ _).mp (h.all (D + 1))
  obtain ⟨sm, prop, hU, flat, rel⟩ := schemePart_properties hB smooth V Z U e he
  obtain ⟨E', V', Z', dim', e', he', ⟨cell⟩⟩ := exists_pullback_open hB hM g V Z dim U e he
  obtain ⟨flat', rel'⟩ := twoFibreProductFst_flat_pureDimension_of_isTwoCartesian hB hU hM _ g flat w rel
  refine ⟨U, w, _, prop, ⟨flat, rel⟩, sm, twoFibreProduct_dmFiniteType hU hB hM _ g, flat', rel', ?_⟩
  intro d
  by_cases hd : d < 0
  · have := rationalChowGroup_subsingleton_of_neg M.X d hd
    exact Function.injective_of_subsingleton _
  · refine bundleOpenComplement_flatPullback_injective _ hM _ flat' w rel' d E' V' Z' ?_ e' he' cell
    intro W hW _
    have hle := hD _ _ n dim' W
    rw [hW] at hle
    have h1 : ((Int.toNat (d + (w : ℤ)) : ℕ) : ℕ∞) ≤ ((D + n : ℕ) : ℕ∞) := WithBot.coe_le_coe.mp hle
    have h2 : Int.toNat (d + (w : ℤ)) ≤ D + n := by exact_mod_cast h1
    omega

end HodgeAtoms.Stack
