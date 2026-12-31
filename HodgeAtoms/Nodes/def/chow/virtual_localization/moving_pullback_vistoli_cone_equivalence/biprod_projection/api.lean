module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_vistoli_cone_equivalence.biprod_projection
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_bundle_stack_splitting.section_product_projections
import all HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_vistoli_cone_equivalence.biprod_projection
import all HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_bundle_stack_splitting.section_product_projections
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {M B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
  {hM : IsSeparatedDMFiniteType M} {hB : SmoothAlgebraicStackOfDimension B b}
  {p : StackOver.Hom M B} {E : RelativePerfectObstructionTheory p.left hM.1 hB.1}
  {r₁ r₀ : ℕ} (H : BehrendFantechiConeWitness hM hB p E r₁ r₀)
  {F : StackOver (Spec (CommRingCat.of k))} {hF : IsSeparatedDMFiniteType F}
  {w : StackOver.Hom F M} {s : ℕ} {N : StackFiniteLocallyFreeModule F.X}
  (G : NormalConeEmbeddingInBundle w hF s N)

@[blueprint "HodgeAtoms.coneSpecialization_towerProjection_eq"]
theorem coneSpecialization_towerProjection_eq
    (L : AlgebraicVectorBundleTotalSpaceZeroSection F.X hF.1 (r₁ + s)
      (stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_pullback w.left H.M₁) N)) :
    (mixedConeSpecializationGysin_bundleProjection (H := H) G L).left =
      (sectionProductSnd (V₂ := G.bundle) (V₁₂ := L) hF).left := by
  rfl

end HodgeAtoms
