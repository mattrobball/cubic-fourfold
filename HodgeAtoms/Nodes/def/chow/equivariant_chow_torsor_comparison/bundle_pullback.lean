module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».stack_layer.stack_vector_bundle_projection
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_fields
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
import HodgeAtoms.Nodes.«def».section_elements_precomp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_total_space_exists

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Pullback of a stack vector bundle projection along a morphism of stacks: the total space
of the pulled-back module, with a map to the original total space forming a 2-cartesian
square on every test scheme. -/
@[blueprint "HodgeAtoms.Stack.bundlePullback_exists"]
theorem bundlePullback_exists {SS : Scheme.{u}} {V Q Y : StackOver SS}
    (p : StackOver.Hom V Q) (r : ℕ)
    (hp : IsStackVectorBundleProjection p.left r)
    (hY : IsDeligneMumford Y.X) (ψ : StackOver.Hom Y Q) :
    ∃ (ℳ : StackFiniteLocallyFreeModule Y.X)
      (bundle : AlgebraicVectorBundleTotalSpaceZeroSection Y.X hY r ℳ)
      (φ : StackInGroupoids.Hom bundle.total V.X)
      (θ : @Iso (bundle.total.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (φ.vcomp p.left) (bundle.proj.vcomp ψ.left)),
      ∀ U : Scheme.{u},
        ((twoFibreProductLift.{u, u + 1} p.left ψ.left φ bundle.proj θ).app
          ⟨op U⟩).toFunctor.IsEquivalence := by
  obtain ⟨E, hrank, univ, hrepr⟩ :=
    exists_fields_of_vectorBundleProjection p.left r hp
  let fields : BundleTotalGeographyFields Q.X E :=
    ⟨V.X, p.left, univ, hrepr⟩
  have hrY : ∀ (x : Pseudofunctor.CoGrothendieck Y.X.toSchPseudofunctor) (pt : x.base),
      ((stackFiniteLocallyFree_pullback ψ.left E).pullback x).rank pt = r := by
    intro x pt
    exact hrank ((Pseudofunctor.CoGrothendieck.map ψ.left).obj x) pt
  obtain ⟨bundle⟩ := bundleGeometry_totalSpaceExists Y.X hY r
    (stackFiniteLocallyFree_pullback ψ.left E) hrY
  obtain ⟨φ, θ, hcart⟩ := fields_baseChange_twoCartesian ψ.left fields
    ⟨bundle.total, bundle.proj, bundle.universal,
      (Eq.mp (congrArg CategoryTheory.Functor.IsEquivalence
        (sectionElementsPrecomp_def _ _ bundle.universal)) bundle.represents)⟩
  exact ⟨stackFiniteLocallyFree_pullback ψ.left E, bundle, φ, θ, hcart⟩

end HodgeAtoms.Stack
