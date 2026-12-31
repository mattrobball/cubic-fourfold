module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_virtual_fundamental_class
public import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] {M B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
  {hM : IsSeparatedDMFiniteType M} {hB : SmoothAlgebraicStackOfDimension B b}
  {p : StackOver.Hom M B} {E : RelativePerfectObstructionTheory p.left hM.1 hB.1}
  {r₁ r₀ : ℕ} (H : BehrendFantechiConeWitness hM hB p E r₁ r₀)

/-- For an extra finite locally free module `N` of constant rank `s` on `M`, the class
`y` in rational Chow degree `b + r₀ - r₁ - s` obtained by pushing the marked cone into
the zero section of the extra bundle direction, then applying the ordinary Gysin map
of the direct sum. -/
@[blueprint "ordinary_excess_cone_gysin"]
def OrdinaryExcessConeGysin (N : StackFiniteLocallyFreeModule M.X) (s : ℕ)
    (_hrank : ∀ (x : Pseudofunctor.CoGrothendieck M.X.toSchPseudofunctor) (pt : x.base),
      (N.pullback x).rank pt = s)
    (y : rationalChowGroup M.X (b + (r₀ : ℤ) - r₁ - s)) : Prop :=
  let V := bundleTotalSpace hM.1 H.V₁
  let π := bundleProj hM.1 H.V₁
  let cone : ClosedSubstack V.X := cast (congrArg (fun Y => ClosedSubstack (StackOver.X Y))
    H.bundleEq) (H.presentation.cone.subcone.inverseImage H.presentation.quotient.left)
  let v := b + (r₀ : ℤ) - r₁
  let sum := stackFiniteLocallyFree_biprod H.M₁ N
  ∃ (hV : IsSeparatedDMFiniteType V) (hπ : IsFlatMorphismDMStacks π.left)
    (dπ : IsPureRelativeDimensionDMStacks π.left r₁)
    (VN : AlgebraicVectorBundleTotalSpaceZeroSection M.X hM.1 s N)
    (VS : AlgebraicVectorBundleTotalSpaceZeroSection M.X hM.1 (r₁+s) sum),
    let W := bundleTotalSpace hM.1 VS
    let U := bundleTotalSpace hM.1 VN
    let πW := bundleProj hM.1 VS
    let πU := bundleProj hM.1 VN
    ∃ (hU : IsSeparatedDMFiniteType U) (hπU : IsFlatMorphismDMStacks πU.left)
      (dπU : IsPureRelativeDimensionDMStacks πU.left s)
      (hW : IsSeparatedDMFiniteType W) (hπW : IsFlatMorphismDMStacks πW.left)
      (dπW : IsPureRelativeDimensionDMStacks πW.left (r₁+s))
      (pr₁ : StackOver.Hom W V) (pr₂ : StackOver.Hom W U) (zero : StackOver.Hom V W)
      (proper : IsProperMorphismDMStacks hV hW zero),
      IsTwoCartesian pr₁.left pr₂.left π.left πU.left ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory (F := W.X.toSchPseudofunctor) (G := M.X.toSchPseudofunctor)) (pr₁.left.vcomp π.left) (πW.left)) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory (F := V.X.toSchPseudofunctor) (G := V.X.toSchPseudofunctor)) (zero.left.vcomp pr₁.left) (𝟙 V.X.toSchPseudofunctor)) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory (F := V.X.toSchPseudofunctor) (G := U.X.toSchPseudofunctor)) (zero.left.vcomp pr₂.left) (π.left.vcomp VN.zero)) ∧
      let c := closedSubstackFundamentalChowClass V hV cone (v + r₁)
      let lifted := chowProperPushforward k (v + r₁) hV hW zero proper c
      let g := rationalChowZeroSectionGysin M hM (r₁+s) sum VS hW hπW dπW (v-s)
      y = g (rationalChowReindex (by omega : v + (r₁ : ℤ) = v - s + (↑(r₁+s) : ℤ)) lifted) ∧
      rationalChowZeroSectionGysin M hM r₁ H.M₁ H.V₁ hV hπ dπ v c =
        behrendFantechiVirtualClass hM hB p E H

end HodgeAtoms
