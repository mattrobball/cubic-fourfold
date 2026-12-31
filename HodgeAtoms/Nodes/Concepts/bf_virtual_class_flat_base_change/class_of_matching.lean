module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class_presentation_independence
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.witness_bundle
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.bundle_transport
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.zero_section_class_flat_pullback
import HodgeAtoms.Nodes.Concepts.dm_cotangent_comparison_change_target
import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso_self
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Let `E` and `E'` be compatible obstruction theories over a 2-commutative square whose upper map
`g` is flat of pure relative dimension `s`. Suppose that `E` and some theory `F` compatible with it
have marked cone witnesses such that the presenting bundle of the second is the 2-Cartesian
pullback of the presenting bundle of the first and its marked cone is the inverse image of the
first marked cone. Then flat pullback along `g` takes the class of `E` to the class of `E'`. -/
theorem behrendFantechiVirtualClass_pullback_of_matching
    {K : Type} [Field K]
    {X X' B B' : StackOver (Spec (CommRingCat.of K))} {b b' : ℤ} {r₁ r₀ s : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hX' : IsSeparatedDMFiniteType X')
    (hB : SmoothAlgebraicStackOfDimension B b) (hB' : SmoothAlgebraicStackOfDimension B' b')
    (p : StackOver.Hom X B) (p' : StackOver.Hom X' B')
    (g : StackOver.Hom X' X) (i : StackOver.Hom B' B)
    (e : (g.left ≫ p.left : X'.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ p'.left ≫ i.left)
    (flat : IsFlatMorphismDMStacks g.left) (pure : IsPureRelativeDimensionDMStacks g.left s)
    (degree : b + s = b')
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (E' : RelativePerfectObstructionTheory p'.left hX'.1 hB'.1)
    (compatible : E.IsBaseChangeCompatible E' g.left i.left e)
    (hE : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀) (hE' : BehrendFantechiConeWitness (E := E') hX' hB' p' r₁ r₀)
    (hE₀ : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀)
    (F : RelativePerfectObstructionTheory p'.left hX'.1 hB'.1)
    (compatibleF : E.IsBaseChangeCompatible F g.left i.left e)
    (hF : BehrendFantechiConeWitness (E := F) hX' hB' p' r₁ r₀)
    (k : StackOver.Hom hF.presentation.bundle hE₀.presentation.bundle)
    (cartesian₀ : IsTwoCartesian k.left hF.presentation.projection.left
      hE₀.presentation.projection.left g.left)
    (coneEq₀ : hF.presentation.cone.subcone.inverseImage hF.presentation.quotient.left =
      (hE₀.presentation.cone.subcone.inverseImage
        hE₀.presentation.quotient.left).inverseImage k.left) :
    rationalChowReindex (X := X'.X) (show b + (r₀ : ℤ) - r₁ + s = b' + r₀ - r₁ by omega)
      (rationalChowFlatPullback hX' hX g flat s pure _ (behrendFantechiVirtualClass hX hB p E hE)) =
      behrendFantechiVirtualClass hX' hB' p' E' hE' := by
  -- the classes of `E` for the two witnesses agree
  have hClassE : behrendFantechiVirtualClass hX hB p E hE =
      behrendFantechiVirtualClass hX hB p E hE₀ :=
    behrendFantechiVirtualClass_presentationIndependence hX hB p E E hE hE₀ (Iso.refl _)
      (by
        have hid := dmCotangentIdentitySquareIso_self hX.1 hB.1 p.left E.presentation
        exact (Category.id_comp _).trans
          ((congrArg (E.morphism ≫ ·) hid).trans (Category.comp_id _)).symm) rfl
  -- the theories `F` and `E'` have the same obstruction arrow, hence the same class
  have hj : ∃ j : DerivedCategory.Q.obj F.resolution ≅ DerivedCategory.Q.obj E'.resolution,
      j.hom ≫ E'.morphism =
        F.morphism ≫
          (dmCotangentIdentitySquareIso hX'.1 hB'.1 p'.left
            F.presentation E'.presentation).hom := by
    obtain ⟨cF, hcF⟩ := compatibleF
    obtain ⟨cE, hcE⟩ := compatible
    refine ⟨cF.symm ≪≫ cE, ?_⟩
    refine (Category.assoc _ _ _).trans ((Iso.inv_comp_eq cF).mpr ?_)
    refine hcE.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine Eq.trans ?_ (congrArg (· ≫ _) hcF).symm
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact congrArg (_ ≫ ·) (dmCotangentComparisonChangeTarget (hX := hX.1) (hX' := hX'.1)
      (hS := hB.1) (hS' := hB'.1) (g := g.left) (h := i.left) (e := e)
      (A := E.presentation) (B := F.presentation) (C := E'.presentation)).symm
  obtain ⟨j, hj⟩ := hj
  have hClassF : behrendFantechiVirtualClass hX' hB' p' F hF =
      behrendFantechiVirtualClass hX' hB' p' E' hE' :=
    behrendFantechiVirtualClass_presentationIndependence hX' hB' p' F E' hF hE' j hj rfl
  rw [hClassE, ← hClassF]
  -- read the matching on the total spaces of the two bundles
  obtain ⟨gV, cartesian, coneEq⟩ := exists_matching_map_of_heq g
    hE₀.presentation.projection (Over.homMk hE₀.V₁.proj rfl : StackOver.Hom
      (⟨hE₀.V₁.total, hE₀.V₁.proj.vcomp X.toBase⟩ : StackOver (Spec (CommRingCat.of K))) X)
    hF.presentation.projection (Over.homMk hF.V₁.proj rfl : StackOver.Hom
      (⟨hF.V₁.total, hF.V₁.proj.vcomp X'.toBase⟩ : StackOver (Spec (CommRingCat.of K))) X')
    _ (cast (congrArg (fun Y : StackOver (Spec (CommRingCat.of K)) => ClosedSubstack Y.X)
      hE₀.bundleEq) (hE₀.presentation.cone.subcone.inverseImage hE₀.presentation.quotient.left))
    _ (cast (congrArg (fun Y : StackOver (Spec (CommRingCat.of K)) => ClosedSubstack Y.X)
      hF.bundleEq) (hF.presentation.cone.subcone.inverseImage hF.presentation.quotient.left))
    hE₀.bundleEq hF.bundleEq (heq_of_eqRec_hom_eq hE₀.bundleEq _ _ hE₀.projectionEq)
    (heq_of_eqRec_hom_eq hF.bundleEq _ _ hF.projectionEq) (cast_heq _ _).symm (cast_heq _ _).symm
    k cartesian₀ coneEq₀
  -- both classes are zero-section classes of cones in vector bundles
  obtain ⟨hV, hVf, hVr, hCdim⟩ := hE₀.bundle_geometry hX hB p E
  obtain ⟨hV', hVf', hVr', -⟩ := hF.bundle_geometry hX' hB' p' F
  rw [behrendFantechiVirtualClass_eq_coneChart hX hB p E hE₀ hV hVf hVr,
    behrendFantechiVirtualClass_eq_coneChart hX' hB' p' F hF hV' hVf' hVr', coneEq]
  -- the map of bundles is flat, being a base change of `g`
  have hgV := isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap cartesian) flat pure
  obtain ⟨eV⟩ := cartesian.twoCell
  exact rationalChowFlatPullback_coneChartZeroSectionClass hX hX' g flat pure hE₀.M₁ hF.M₁
    hE₀.V₁ hF.V₁ hV hV' hVf hVr hVf' hVr' gV eV hgV.1 hgV.2 _ _ _ _ (by
      have hdeg : b + (r₀ : ℤ) - r₁ + (r₁ : ℤ) = b + (r₀ : ℤ) := by omega
      rw [hdeg]
      exact hCdim)

end HodgeAtoms.Stack
