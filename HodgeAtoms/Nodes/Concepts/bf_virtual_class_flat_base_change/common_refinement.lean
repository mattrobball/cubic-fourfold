module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.witness_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.rank_change

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Compare two virtual classes on a common flat cover using one bundle on which
the pulled-back cones agree. The smooth bases may have different dimensions. -/
theorem behrendFantechiVirtualClass_common_refinement
    {K : Type} [Field K] {X Y Z B D : StackOver (Spec (CommRingCat.of K))}
    {b d : ℤ} {r₁ r₀ t₁ t₀ s u m l j : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (hZ : IsSeparatedDMFiniteType Z)
    (hB : SmoothAlgebraicStackOfDimension B b) (hD : SmoothAlgebraicStackOfDimension D d)
    (p : StackOver.Hom X B) (q : StackOver.Hom Y D)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (F : RelativePerfectObstructionTheory q.left hY.1 hD.1)
    (H : BehrendFantechiConeWitness hX hB p E r₁ r₀)
    (J : BehrendFantechiConeWitness hY hD q F t₁ t₀)
    (f : StackOver.Hom Z X) (g : StackOver.Hom Z Y)
    (hf : IsFlatMorphismDMStacks f.left) (hs : IsPureRelativeDimensionDMStacks f.left s)
    (hg : IsFlatMorphismDMStacks g.left) (hu : IsPureRelativeDimensionDMStacks g.left u)
    (M : StackFiniteLocallyFreeModule Z.X)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection Z.X hZ.1 m M) :
    let W : StackOver (Spec (CommRingCat.of K)) := ⟨V.total, V.proj.vcomp Z.toBase⟩
    let π : StackOver.Hom W Z := Over.homMk V.proj rfl
    let A : StackOver (Spec (CommRingCat.of K)) := ⟨H.V₁.total, H.V₁.proj.vcomp X.toBase⟩
    let A' : StackOver (Spec (CommRingCat.of K)) := ⟨J.V₁.total, J.V₁.proj.vcomp Y.toBase⟩
    let C := cast (congrArg (fun T : StackOver (Spec (CommRingCat.of K)) => ClosedSubstack T.X)
      H.bundleEq) (H.presentation.cone.subcone.inverseImage H.presentation.quotient.left)
    let C' := cast (congrArg (fun T : StackOver (Spec (CommRingCat.of K)) => ClosedSubstack T.X)
      J.bundleEq) (J.presentation.cone.subcone.inverseImage J.presentation.quotient.left)
    ∀ (_ : IsSeparatedDMFiniteType W) (_ : IsFlatMorphismDMStacks π.left)
      (_ : IsPureRelativeDimensionDMStacks π.left m)
      (a : StackOver.Hom W A) (a' : StackOver.Hom W A')
      (_ : (a.left ≫ H.V₁.proj : V.total.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅
        V.proj ≫ f.left)
      (_ : (a'.left ≫ J.V₁.proj : V.total.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
        V.proj ≫ g.left)
      (_ : IsFlatMorphismDMStacks a.left) (_ : IsPureRelativeDimensionDMStacks a.left l)
      (_ : IsFlatMorphismDMStacks a'.left) (_ : IsPureRelativeDimensionDMStacks a'.left j)
      (_ : s + m = r₁ + l) (_ : u + m = t₁ + j)
      (_ : C.inverseImage a.left = C'.inverseImage a'.left)
      (k : ℤ) (hk : b + (r₀ : ℤ) - r₁ + s = k) (hk' : d + (t₀ : ℤ) - t₁ + u = k),
      rationalChowReindex (X := Z.X) hk (rationalChowFlatPullback hZ hX f hf s hs _
        (behrendFantechiVirtualClass hX hB p E H)) =
      rationalChowReindex (X := Z.X) hk' (rationalChowFlatPullback hZ hY g hg u hu _
        (behrendFantechiVirtualClass hY hD q F J)) := by
  intro W π A A' C C' hW hπ hm a a' e e' ha hl ha' hj bal bal' heq k hk hk'
  obtain ⟨hA,hp,hr,-⟩ := BehrendFantechiConeWitness.bundle_geometry hX hB p E H
  obtain ⟨hA',hq,ht,-⟩ := BehrendFantechiConeWitness.bundle_geometry hY hD q F J
  rw [behrendFantechiVirtualClass_eq_coneChart hX hB p E H hA hp hr,
    behrendFantechiVirtualClass_eq_coneChart hY hD q F J hA' hq ht]
  refine (rationalChowFlatPullback_coneChartZeroSectionClass_of_rank_balance
    hX hZ f hf hs H.M₁ M H.V₁ V hA hW hp hr hπ hm a e ha hl C _ k hk bal).trans ?_
  refine (congrArg (fun T => coneChartZeroSectionClass Z hZ m M V hW hπ hm T k) heq).trans ?_
  exact (rationalChowFlatPullback_coneChartZeroSectionClass_of_rank_balance
    hY hZ g hg hu J.M₁ M J.V₁ V hA' hW hq ht hπ hm a' e' ha' hj C' _ k hk' bal').symm

end HodgeAtoms.Stack
