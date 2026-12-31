module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
import HodgeAtoms.Nodes.«def».chow.deformation_specialization.api
import HodgeAtoms.Nodes.Concepts.stack_flat_pullback_fundamental_class_from_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.refinement_classes
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.principalCartierChowIntersection_existsUnique
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_closed_substack

public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
import HodgeAtoms.Nodes.«def».chow.vector_bundle_homotopy
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.Concepts.normal_cone_bundle_virtual_pullback.flat_pullback_bundleProj

public section

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A pure flat extension of the open pullback computes specialization by its zero fibre. -/
theorem stackDeformationSpecialization_closedSubstack_of_flat {K : Type u} [Field K]
    {W Z : StackOver (Spec (CommRingCat.of K))}
    {w : StackOver.Hom W Z} (D : StackDeformationSpace w)
    (hZ : IsSeparatedDMFiniteType Z) (hD : IsSeparatedDMFiniteType D.total)
    (hC : IsSeparatedDMFiniteType (D.zero.toStackOver D.total))
    (ht : IsFlatMorphismDMStacks D.parameter)
    (hp : IsFlatMorphismDMStacks D.openProjection.left)
    (hpdim : IsPureRelativeDimensionDMStacks D.openProjection.left 1)
    (a : ℤ) (ha : 0 ≤ a) (V : ClosedSubstack Z.X) (F : ClosedSubstack D.total.X)
    (hopen : F.inverseImage (D.zero.openComplement D.total).2.left =
      V.inverseImage D.openProjection.left)
    (hdim : ∀ A : IntegralSubstack.IntegralClosedSubstack D.total, A.W ≤ F →
      (∀ B : IntegralSubstack.IntegralClosedSubstack D.total, B.W ≤ F → A.W ≤ B.W → B.W ≤ A.W) →
      A.dimension = WithBot.some (Int.toNat (a + 1) : ℕ∞))
    (hflat : IsFlatMorphismDMStacks ((F.inclusionOver D.total).left.vcomp D.parameter)) :
    stackDeformationSpecialization D hZ hD ht hp hpdim a
        (closedSubstackFundamentalChowClass Z hZ V a) =
      closedSubstackFundamentalChowClass (D.zero.toStackOver D.total) hC
        (F.inverseImage (D.zero.inclusionOver D.total).left) a := by
  obtain ⟨_, hU, hi, hj, hjdim, hSpec⟩ :=
    stackDeformationSpecialization_spec D hZ hD ht hp hpdim a
  have hchoose := (principalCartierChowIntersection_existsUnique hD D.zero hC hi D.parameter ht
    ⟨(D.zero.toStackOver D.total).toBase, D.zero_isFibre⟩ a).exists.choose_spec
  refine (hSpec _ (closedSubstackFundamentalChowClass D.total hD F (a + 1)) ?_).trans ?_
  · have hcast0 : (a + 1) + ((0 : ℕ) : ℤ) = a + 1 := Int.add_zero (a + 1)
    rw [rationalChowFlatPullback_closedSubstackFundamentalChowClass hU hD _ hj hjdim F,
        closedSubstackFundamentalChowClass_reindex hU
          (F.inverseImage (D.zero.openComplement D.total).2.left) hcast0,
        rationalChowFlatPullback_closedSubstackFundamentalChowClass hU hZ _ hp hpdim V]
    exact (congrArg (fun s => closedSubstackFundamentalChowClass
      (D.zero.openComplement D.total).fst hU s (a + 1)) hopen).trans rfl
  · exact principalCartierChowIntersection_closedSubstack_of_flat hD D.zero hC D.parameter
      ⟨(D.zero.toStackOver D.total).toBase, D.zero_isFibre⟩ a ha _ hchoose.2 F hdim hflat

/-- A flat extension reduces the Gysin comparison to an equality in the normal bundle. -/
theorem RefinedGysinGeometry.gysin_eq_fundamental_iff_of_flat
    {K : Type u} [Field K] {Y' Y Z : StackOver (Spec (CommRingCat.of K))}
    {i : StackOver.Hom Y' Y} {g : StackOver.Hom Z Y} {c : ℕ}
    {hW : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i)}
    (G : RefinedGysinGeometry i g c hW) (hZ : IsSeparatedDMFiniteType Z)
    (a : ℤ) (ha : 0 ≤ a) (V : ClosedSubstack Z.X)
    (R : ClosedSubstack (StackOver.twoFibreProduct g i).X) :
    let D := G.deformation
    let N := bundleTotalSpace hW.1 G.bundle
    let π := bundleProj hW.1 G.bundle
    ∀ (F : ClosedSubstack D.total.X),
      F.inverseImage (D.zero.openComplement D.total).2.left =
        V.inverseImage D.openProjection.left →
      (∀ A : IntegralSubstack.IntegralClosedSubstack D.total, A.W ≤ F →
        (∀ B : IntegralSubstack.IntegralClosedSubstack D.total, B.W ≤ F → A.W ≤ B.W → B.W ≤ A.W) →
        A.dimension = WithBot.some (Int.toNat (a + 1) : ℕ∞)) →
      IsFlatMorphismDMStacks ((F.inclusionOver D.total).left.vcomp D.parameter) →
      (G.gysin hZ a (closedSubstackFundamentalChowClass Z hZ V a) =
          closedSubstackFundamentalChowClass (StackOver.twoFibreProduct g i) hW R (a - c) ↔
       chowProperPushforward K a G.coneFinite G.normalFinite G.embed G.embedProper
         (closedSubstackFundamentalChowClass (D.zero.toStackOver D.total) G.coneFinite
           (F.inverseImage (D.zero.inclusionOver D.total).left) a) =
         closedSubstackFundamentalChowClass N G.normalFinite (R.inverseImage π.left) a) := by
  intro D N π F hopen hdim hflat
  have hspec := stackDeformationSpecialization_closedSubstack_of_flat D hZ
    G.deformationFinite G.coneFinite G.parameterFlat G.openFlat G.openDim a ha V F hopen hdim hflat
  have hleft := rationalChowReindex_flatPullback_gysin G hZ a
    (closedSubstackFundamentalChowClass Z hZ V a)
  rw [hspec] at hleft
  let e := Int.sub_add_cancel a (c : ℤ)
  let pull := rationalChowFlatPullback G.normalFinite hW π G.normalFlat c G.normalDim (a - c)
  have hright :
      rationalChowReindex (X := N.X) e
        (pull (closedSubstackFundamentalChowClass (StackOver.twoFibreProduct g i) hW R (a - c))) =
      closedSubstackFundamentalChowClass N G.normalFinite (R.inverseImage π.left) a := by
    unfold pull
    rw [rationalChowFlatPullback_closedSubstackFundamentalChowClass G.normalFinite hW
      π G.normalFlat G.normalDim R]
    exact closedSubstackFundamentalChowClass_reindex G.normalFinite _ e
  have hinj : Function.Injective pull :=
    (rationalChowVectorBundleHomotopy (StackOver.twoFibreProduct g i) hW c G.normalModule
      G.bundle G.normalFinite G.normalFlat G.normalDim (a - c)).1
  have hundo : ∀ x : rationalChowGroup N.X (a - c + c),
      rationalChowReindex (X := N.X) e.symm (rationalChowReindex (X := N.X) e x) = x := by
    intro x
    rw [rationalChowReindex_trans_apply]
    exact rationalChowReindex_rfl x
  rw [← hleft, ← hright]
  constructor
  · intro heq
    rw [heq]
  · intro heq
    apply hinj
    have h := congrArg (rationalChowReindex (X := N.X) e.symm) heq
    rw [hundo, hundo] at h
    exact h

end HodgeAtoms.Stack
