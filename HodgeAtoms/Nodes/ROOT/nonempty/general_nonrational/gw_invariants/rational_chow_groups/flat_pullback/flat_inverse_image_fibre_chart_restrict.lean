module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Restricting the fibre-product atlas to an open subscheme on which `g` is flat preserves
all the chart data and the generic point: fourth step of
`dm_stack_flat_inverse_image_fibre_chart`. -/
@[blueprint "dm_stack_flat_inverse_image_fibre_chart_restrict"]
theorem flat_inverse_image_fibre_chart_restrict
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
        (dmFiniteTypeProperStacks.pointOfScheme V.W.toStack U_V p_V y) Set.univ)
    (U_Z : Scheme.{u}) (p_Z : StackInGroupoids.Hom (schemeStack U_Z) Z.W.toStack)
    (hpZ : IsRepresentableWith (HoldsViaSome @Etale) p_Z)
    (hUnoeth : IsLocallyNoetherian U_Z)
    (sZ : U_Z ⟶ Spec (CommRingCat.of K)) (hsZ : LocallyOfFiniteType sZ)
    (r : StackInGroupoids.Hom (schemeStack U_Z)
      (twoFibreProductStack
        (ClosedSubstack.liftOver Z.W V.W f (by
          intro T w
          exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left p_V))
    (g : U_Z ⟶ U_V)
    (hr : IsRepresentableWith (HoldsViaSome @Etale) r)
    (hrSurj : IsRepresentableWith (HoldsViaSome @Surjective) r)
    (_eZ : r ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      (ClosedSubstack.liftOver Z.W V.W f (by
        intro T w
        exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left p_V ≅ p_Z)
    (_eV : r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (ClosedSubstack.liftOver Z.W V.W f (by
        intro T w
        exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left p_V ≅ schemeStackMap g)
    (heq : g ≫ sV = sZ)
    (hgLFT : LocallyOfFiniteType g) (hgLFP : LocallyOfFinitePresentation g)
    (Wopen : U_Z.Opens) (x : U_Z) (hxW : x ∈ Wopen)
    (hFlatW : Flat (Wopen.ι ≫ g))
    (hxZ : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
      (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack U_Z p_Z x) Set.univ) :
    ∃ (U_W : Scheme.{u}) (p_W : StackInGroupoids.Hom (schemeStack U_W) Z.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) p_W ∧
      ∃ (sW : U_W ⟶ Spec (CommRingCat.of K)), LocallyOfFiniteType sW ∧
      ∃ (rW : StackInGroupoids.Hom (schemeStack U_W)
          (twoFibreProductStack
            (ClosedSubstack.liftOver Z.W V.W f (by
              intro T w
              exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left p_V))
        (gW : U_W ⟶ U_V),
          IsRepresentableWith (HoldsViaSome @Etale) rW ∧
          (∃ (_eZW : rW ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            (ClosedSubstack.liftOver Z.W V.W f (by
              intro T w
              exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left p_V ≅ p_W)
            (_eVW : rW ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (ClosedSubstack.liftOver Z.W V.W f (by
              intro T w
              exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left p_V ≅ schemeStackMap gW),
            Flat gW ∧ gW ≫ sV = sW ∧
            ∃ xW : U_W,
              @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
                (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack U_W p_W xW) Set.univ) := by
  classical
  have hι : IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap Wopen.ι) :=
    schemeMap_isRepresentableWith Wopen.ι inferInstance
  refine ⟨Wopen.toScheme, (schemeStackMap Wopen.ι).vcomp p_Z, ?_, Wopen.ι ≫ sZ, ?_,
    (schemeStackMap Wopen.ι).vcomp r, Wopen.ι ≫ g, ?_,
    ⟨?_, ?_,
      hFlatW, by rw [Category.assoc, heq], ⟨⟨x, hxW⟩, ?_⟩⟩⟩
  · exact compositionRepresentableEtale _ _ hι hpZ
  · exact @AlgebraicGeometry.locallyOfFiniteType_comp _ _ _ Wopen.ι sZ inferInstance hsZ
  · exact compositionRepresentableEtale _ _ hι hr
  · refine (CategoryTheory.Bicategory.associator _ _ _).trans ?_
    exact CategoryTheory.Bicategory.whiskerLeftIso _ _eZ
  · refine (CategoryTheory.Bicategory.associator _ _ _).trans ?_
    refine (CategoryTheory.Bicategory.whiskerLeftIso _ _eV).trans ?_
    exact eqToIso (schemeStackMap_comp_eq Wopen.ι g).symm
  · have h2 := StackPoints.ofScheme_precomp p_Z Wopen.ι ⟨x, hxW⟩
    rw [dmFiniteTypeProperStacks_pointOfScheme] at hxZ
    show @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
      (StackPoints.ofScheme ((schemeStackMap Wopen.ι).vcomp p_Z) ⟨x, hxW⟩) Set.univ
    rw [show StackPoints.ofScheme ((schemeStackMap Wopen.ι).vcomp p_Z) ⟨x, hxW⟩ =
        StackPoints.ofScheme p_Z x from h2]
    exact hxZ

end HodgeAtoms.Stack
