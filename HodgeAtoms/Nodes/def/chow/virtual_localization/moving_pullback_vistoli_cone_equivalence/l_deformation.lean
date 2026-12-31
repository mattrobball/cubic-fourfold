module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.mixed_cone_specialization_gysin.api
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.total_finite
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.parameter_flat
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.open_flat_dim
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.complement_product
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.closed_substack_finite
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_virtual_fundamental_class

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {M B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
  {hM : IsSeparatedDMFiniteType M} {hB : SmoothAlgebraicStackOfDimension B b}
  {p : StackOver.Hom M B} {E : RelativePerfectObstructionTheory p.left hM.1 hB.1}
  {r₁ r₀ : ℕ} {F : StackOver (Spec (CommRingCat.of k))} {hF : IsSeparatedDMFiniteType F}
  {w : StackOver.Hom F M} {s : ℕ} {N : StackFiniteLocallyFreeModule F.X}

/-- The deformation-to-the-normal-cone of the zero-section composite `z : F → V` has a
separated Deligne–Mumford finite-type total space, flat parameter, product open part of
relative dimension one, and separated finite-type zero fibre. These are exactly the
deformation-side fields (`deformation`, `deformationFinite`, `parameterFlat`, `openProduct`,
`openFlat`, `openDim`, `coneFinite`) of the expected `NormalConeEmbeddingInBundle z hF
(r₁ + s) (stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_pullback w.left H.M₁) N)`,
where `V` is the total space of `H.V₁`. The bundle-side fields are supplied by
`mixedConeSpecializationGysin_biprodBundle`. -/
theorem mixedConeSpecializationGysin_ldeformation
    {H : BehrendFantechiConeWitness hM hB p E r₁ r₀}
    (z : StackOver.Hom F (bundleTotalSpace hM.1 H.V₁))
    (hV : IsSeparatedDMFiniteType (bundleTotalSpace hM.1 H.V₁))
    (hzClosed : IsClosedImmersion z.left) :
    ∃ Def : StackDeformationSpace z,
      IsSeparatedDMFiniteType Def.total ∧
      IsFlatMorphismDMStacks Def.parameter ∧
      (let B := Spec (CommRingCat.of k)
       let G' := (𝔸(PUnit.{1}; B)).basicOpen (AffineSpace.coord B PUnit.unit)
       let U := (Def.zero.openComplement Def.total).1
       let j := (Def.zero.openComplement Def.total).2
       ∃ b : StackInGroupoids.Hom U.X (schemeStack G'.toScheme),
         b.vcomp (schemeStackMap G'.ι) = j.left.vcomp Def.parameter ∧
         IsTwoCartesian Def.openProjection.left b (bundleTotalSpace hM.1 H.V₁).toBase
           (schemeStackMap (G'.ι ≫ (𝔸(PUnit.{1}; B) ↘ B)))) ∧
      IsFlatMorphismDMStacks Def.openProjection.left ∧
      IsPureRelativeDimensionDMStacks Def.openProjection.left 1 ∧
      IsSeparatedDMFiniteType (Def.zero.toStackOver Def.total) := by
  classical
  obtain ⟨Def⟩ := stackDeformationSpace_nonempty z hzClosed hV.1
  have hDef : IsSeparatedDMFiniteType Def.total :=
    isSeparatedDMFiniteType_deformationTotal z hV Def
  have ht : IsFlatMorphismDMStacks Def.parameter :=
    isFlatMorphismDMStacks_deformationParameter z hV Def
  obtain ⟨b0, hb0, hcartOpen⟩ := exists_isTwoCartesian_openPart z hV Def
  have hflatdim := openProjection_flat_pureRelativeDimension Def b0 hcartOpen
  have hzero : IsSeparatedDMFiniteType (Def.zero.toStackOver Def.total) :=
    isSeparatedDMFiniteType_closedSubstack Def.total hDef Def.zero
  exact ⟨Def, hDef, ht, ⟨b0, hb0, hcartOpen⟩, hflatdim.1, hflatdim.2, hzero⟩

end HodgeAtoms
