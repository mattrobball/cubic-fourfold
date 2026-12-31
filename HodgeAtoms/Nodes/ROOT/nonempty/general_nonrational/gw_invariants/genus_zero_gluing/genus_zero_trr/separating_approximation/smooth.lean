module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.assemble
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.stable_frame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.frame_open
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

set_option quotPrecheck false in
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))

/-- A smooth scheme over a smooth stable-map stack detects every rational Chow class after base change to the given test stack. -/
theorem stableMap_schemeApproximation {Y : SmoothProjectiveComplexVariety} {k : ℕ} {β : H₂(Y)} {b : ℤ}
    (hB : IsSeparatedDMFiniteType M(Y,k,β)) (smooth : SmoothAlgebraicStackOfDimension M(Y,k,β) b) :
    ∀ (M : StackOver S₀) (hM : IsSeparatedDMFiniteType M)
      (g : StackOver.Hom M M(Y,k,β)),
      ∃ (P : Over S₀) (n : ℕ) (q : StackOver.Hom (schemeOverStack P) M(Y,k,β)),
        (Smooth P.hom ∧ IsSeparated P.hom ∧ QuasiCompact P.hom) ∧
        (IsFlatMorphismDMStacks q.left ∧ IsPureRelativeDimensionDMStacks q.left n) ∧
        IsRepresentableWith (HoldsViaSome @Smooth) q.left ∧
        ∃ (hM' : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g q))
          (flat : IsFlatMorphismDMStacks (StackOver.twoFibreProductFst g q).left)
          (rel : IsPureRelativeDimensionDMStacks (StackOver.twoFibreProductFst g q).left n),
          ∀ d : ℤ, Function.Injective
            (rationalChowFlatPullback hM' hM (StackOver.twoFibreProductFst g q) flat n rel d) := by
  obtain ⟨E, r, hr, rk, R, x₀, frames⟩ := exists_frameScheme_stableMaps Y k β
  exact schemeApproximation_of_hasSchemeOpen hB smooth
    (hasSchemeOpen_one_of_frames hB E hr rk R x₀ frames)

end HodgeAtoms.Stack
