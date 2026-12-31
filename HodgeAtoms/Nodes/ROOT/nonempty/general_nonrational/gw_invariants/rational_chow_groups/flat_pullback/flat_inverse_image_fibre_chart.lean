module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.flat_inverse_image_fibre_chart_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.flat_inverse_image_fibre_chart_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.flat_inverse_image_fibre_chart_flat_at
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.flat_inverse_image_fibre_chart_restrict
import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.PointwiseOpenLocus

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Etale atlas of the fibre product `Z ×_V U_V`, restricted to its flat locus so that its
projection `g` is flat: second step of `dm_stack_flat_inverse_image_chart_generic_point`.
The prescribed chart `p_V` is required to meet the generic point of `V` (generic flatness
for `Z → V` then gives flatness near the generic point), and the resulting chart `p_Z` is
required to meet the generic point of `Z`. -/
@[blueprint "dm_stack_flat_inverse_image_fibre_chart"]
theorem flat_inverse_image_fibre_chart
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (V : IntegralClosedSubstack Y)
    (hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞)) (hk : 0 ≤ k)
    (Z : IntegralClosedSubstack X) (hZ : IsInverseImageComponent f V Z)
    (U_V : Scheme.{u}) (p_V : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (sV : U_V ⟶ Spec (CommRingCat.of K))
    (hpV : IsRepresentableWith (HoldsViaSome @Etale) p_V)
    (hsV : LocallyOfFiniteType sV)
    (hVgen : ∃ y : U_V,
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme V.W.toStack U_V p_V y) Set.univ) :
    ∃ (U_Z : Scheme.{u}) (p_Z : StackInGroupoids.Hom (schemeStack U_Z) Z.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) p_Z ∧
      ∃ (sZ : U_Z ⟶ Spec (CommRingCat.of K)), LocallyOfFiniteType sZ ∧
      ∃ (r : StackInGroupoids.Hom (schemeStack U_Z)
          (twoFibreProductStack
            (ClosedSubstack.liftOver Z.W V.W f (by
              intro T w
              exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left p_V))
        (g : U_Z ⟶ U_V),
          IsRepresentableWith (HoldsViaSome @Etale) r ∧
          (∃ (_eZ : r ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            (ClosedSubstack.liftOver Z.W V.W f (by
              intro T w
              exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left p_V ≅ p_Z)
            (_eV : r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (ClosedSubstack.liftOver Z.W V.W f (by
              intro T w
              exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left p_V ≅ schemeStackMap g),
            Flat g ∧ g ≫ sV = sZ ∧
            ∃ x : U_Z,
              @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
                (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack U_Z p_Z x) Set.univ) := by
  obtain ⟨U_Z, p_Z, hpZ, hUnoeth, sZ, hsZ, r, g, hr, hrSurj, ⟨eZ, eV, heq⟩, hgLFT, hgLFP⟩ :=
    flat_inverse_image_fibre_chart_atlas K f V Z hZ U_V p_V sV hpV hsV
  obtain ⟨x, hxZ, hxV⟩ :=
    flat_inverse_image_fibre_chart_generic K hX hY f hf n hn k V hV hk Z hZ U_V p_V sV hpV hsV
      hVgen U_Z p_Z hpZ hUnoeth sZ hsZ r g hr hrSurj eZ eV heq hgLFT hgLFP
  have hFlatAt :=
    flat_inverse_image_fibre_chart_flat_at K hX hY f hf n hn k V hV hk Z hZ U_V p_V sV hpV hsV
      hVgen U_Z p_Z hpZ hUnoeth sZ hsZ r g hr hrSurj eZ eV heq hgLFT hgLFP x hxZ hxV
  haveI : LocallyOfFinitePresentation g := hgLFP
  obtain ⟨Wopen, hxW, hFlatW⟩ :=
    Stacks.AlgebraicGeometry.exists_isOpen_flat_of_isFlatAt g x hFlatAt
  exact flat_inverse_image_fibre_chart_restrict K hX hY f hf n hn k V hV hk Z hZ U_V p_V sV hpV hsV
    hVgen U_Z p_Z hpZ hUnoeth sZ hsZ r g hr hrSurj eZ eV heq hgLFT hgLFP Wopen x hxW hFlatW hxZ

end HodgeAtoms.Stack
