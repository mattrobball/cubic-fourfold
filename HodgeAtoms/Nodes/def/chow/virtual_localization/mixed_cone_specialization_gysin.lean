module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_virtual_fundamental_class
public import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod

public import HodgeAtoms.Nodes.Concepts.normal_cone_bundle_virtual_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] {M B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
  {hM : IsSeparatedDMFiniteType M} {hB : SmoothAlgebraicStackOfDimension B b}
  {p : StackOver.Hom M B} {E : RelativePerfectObstructionTheory p.left hM.1 hB.1}
  {r₁ r₀ : ℕ} (H : BehrendFantechiConeWitness hM hB p E r₁ r₀)
  {F : StackOver (Spec (CommRingCat.of k))} {hF : IsSeparatedDMFiniteType F}
  {w : StackOver.Hom F M} {s : ℕ} {N : StackFiniteLocallyFreeModule F.X}
  (G : NormalConeEmbeddingInBundle w hF s N)
  (y : rationalChowGroup F.X (b + (r₀ : ℤ) - r₁ - s))

/-- For a marked relative obstruction cone in the degree-one bundle over a separated finite-type DM stack over a field, and a closed immersion of such stacks with its normal cone embedded in a rank s bundle, take the inverse image of the marked cone along the zero section over the centre. Specialize its ambient cone cycle by deforming this inverse image inside the marked cone. Push the special fibre cycle by the Cartesian deformation map to the cone of the composite zero-section immersion and then into the sum of the restricted degree-one and rank s bundles, over the given embedding in the second direction. The specified class is the ordinary Gysin image of this pushforward. -/
@[blueprint "mixed_cone_specialization_gysin"]
def MixedConeSpecializationGysin : Prop :=
  let V := bundleTotalSpace hM.1 H.V₁
  let π := bundleProj hM.1 H.V₁
  let cone : ClosedSubstack V.X := cast (congrArg (fun Y => ClosedSubstack (StackOver.X Y))
    H.bundleEq) (H.presentation.cone.subcone.inverseImage H.presentation.quotient.left)
  let v := b + (r₀ : ℤ) - r₁
  let C := cone.toStackOver V
  let j := cone.inclusionOver V
  let total := stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_pullback w.left H.M₁) N
  ∃ (z : StackOver.Hom F V) (hV : IsSeparatedDMFiniteType V)
    (hC : IsSeparatedDMFiniteType C) (pj : IsProperMorphismDMStacks hC hV j),
    z.left = w.left.vcomp H.V₁.zero ∧
    let Z := cone.inverseImage z.left
    ∃ (u : StackOver.Hom (Z.toStackOver F) C) (D : StackDeformationSpace u)
      (L : NormalConeEmbeddingInBundle z hF (r₁+s) total)
      (hD : IsSeparatedDMFiniteType D.total) (ht : IsFlatMorphismDMStacks D.parameter)
      (ho : IsFlatMorphismDMStacks D.openProjection.left)
      (hd : IsPureRelativeDimensionDMStacks D.openProjection.left 1)
      (h₀ : IsSeparatedDMFiniteType (D.zero.toStackOver D.total))
      (m : StackOver.Hom D.total L.deformation.total)
      (m₀ : StackOver.Hom (D.zero.toStackOver D.total)
        (L.deformation.zero.toStackOver L.deformation.total))
      (pm : IsProperMorphismDMStacks h₀ L.coneFinite m₀)
      (n : StackOver.Hom L.deformation.total G.deformation.total)
      (n₀ : StackOver.Hom (L.deformation.zero.toStackOver L.deformation.total)
        (G.deformation.zero.toStackOver G.deformation.total))
      (pr : StackOver.Hom (bundleTotalSpace hF.1 L.bundle) (bundleTotalSpace hF.1 G.bundle)),
      IsTwoCartesian (Z.inclusionOver F).left u.left z.left j.left ∧
      m.left.vcomp L.deformation.parameter = D.parameter ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory (F := D.total.X.toSchPseudofunctor) (G := V.X.toSchPseudofunctor)) (m.left.vcomp L.deformation.projection.left) (D.projection.left.vcomp j.left)) ∧
      IsTwoCartesian m₀.left (D.zero.inclusionOver D.total).left
        (L.deformation.zero.inclusionOver L.deformation.total).left m.left ∧
      Stack.IsClosedImmersion m₀.left ∧
      n.left.vcomp G.deformation.parameter = L.deformation.parameter ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory (F := L.deformation.total.X.toSchPseudofunctor) (G := M.X.toSchPseudofunctor)) (n.left.vcomp G.deformation.projection.left) (L.deformation.projection.left.vcomp π.left)) ∧
      IsTwoCartesian n₀.left (L.deformation.zero.inclusionOver L.deformation.total).left
        (G.deformation.zero.inclusionOver G.deformation.total).left n.left ∧
      IsTwoCartesian n₀.left L.embed.left G.embed.left pr.left ∧
      let dim := v + r₁
      ∃ c : rationalChowGroup C.X dim,
        chowProperPushforward k dim hC hV j pj c = closedSubstackFundamentalChowClass V hV cone dim ∧
        let σ := stackDeformationSpecialization D hC hD ht ho hd dim c
        let push := chowProperPushforward k dim L.coneFinite L.bundleFinite L.embed L.embedProper
          (chowProperPushforward k dim h₀ L.coneFinite m₀ pm σ)
        y = rationalChowZeroSectionGysin F hF (r₁+s) total L.bundle L.bundleFinite
          L.bundleFlat L.bundleDim (v-s)
          (rationalChowReindex (by omega : dim = v - s + (↑(r₁+s) : ℤ)) push)

end HodgeAtoms
