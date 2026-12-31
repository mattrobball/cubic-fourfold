module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.stack_deformation_space.geometry.closed_substack_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_flat
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.etale_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

/-!
# Flatness of a closed substack over a base scheme from one flat chart

If `W ⊆ X` is a closed substack, `p : X ⟶ h_L` is a morphism to a scheme, and a
representable étale surjective chart `a : h_A ⟶ X` has `a ≫ p` induced by a scheme
morphism `f : A ⟶ L`, then `W ⟶ h_L` is flat provided the scheme-theoretic inverse image
of `W` in `A` is flat over `L`.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Flatness of the restriction of a morphism to a closed substack can be checked on the
inverse image closed subscheme of one representable étale surjective chart. -/
theorem isFlatMorphismDMStacks_closedSubstack_of_chart_flat
    {B : Scheme.{u}} {X : StackOver B} {L : Scheme.{u}}
    {p : StackInGroupoids.Hom X.X (schemeStack L)}
    {W : ClosedSubstack X.X}
    {A : Scheme.{u}} {a : StackInGroupoids.Hom (schemeStack A) X.X}
    (haE : IsRepresentableWith (HoldsViaSome @Etale) a)
    (haS : IsRepresentableWith (HoldsViaSome @Surjective) a)
    {f : A ⟶ L} (hpar : a.vcomp p = schemeStackMap f)
    (hflat : ∀ (J : Scheme.{u}) (ιJ : J ⟶ A)
        (rJ : StackInGroupoids.Hom (schemeStack J) W.toStack),
      AlgebraicGeometry.IsClosedImmersion ιJ →
      IsTwoCartesian rJ (schemeStackMap ιJ) (W.inclusionOver X).left a →
      Flat (ιJ ≫ f)) :
    IsFlatMorphismDMStacks ((W.inclusionOver X).left.vcomp p) := by
  obtain ⟨J, ιJ, rJ, hi, hcart, hrE, hrS⟩ :=
    closedSubstackInverseImageSchemeRep_atlas W A a haE haS
  have hJflat : Flat (ιJ ≫ f) := hflat J ιJ rJ hi hcart
  let incl := (W.inclusionOver X).left
  obtain ⟨e1⟩ := hcart.twoCell
  letI : Category ((schemeStack J).toSchPseudofunctor ⟶
      (schemeStack L).toSchPseudofunctor) := Pseudofunctor.StrongTrans.homCategory
  let e2 : rJ.vcomp (incl.vcomp p) ≅ schemeStackMap (ιJ ≫ f) :=
    eqToIso (strongTrans_vcomp_assoc rJ incl p).symm ≪≫
      @Bicategory.whiskerRightIso SchPseudofunctor _
        (schemeStack J).toSchPseudofunctor X.X.toSchPseudofunctor
        (schemeStack L).toSchPseudofunctor
        (rJ.vcomp incl) ((schemeStackMap ιJ).vcomp a) e1 p ≪≫
      eqToIso (strongTrans_vcomp_assoc (schemeStackMap ιJ) a p) ≪≫
      eqToIso (congrArg (fun g => (schemeStackMap ιJ).vcomp g) hpar) ≪≫
      eqToIso (schemeStackMap_comp_eq ιJ f).symm
  have hpre := preimage_homOfStrongTrans_eq_of_iso e2
  refine isFlatMorphismDMStacks_of_atlas ((W.inclusionOver X).left.vcomp p) rJ hrE hrS ?_
  change Flat (yoneda.preimage (homOfStrongTrans (rJ.vcomp (incl.vcomp p))))
  have hscheme : yoneda.preimage (homOfStrongTrans (schemeStackMap (ιJ ≫ f))) = ιJ ≫ f := by
    rw [schemeStackMap_def]
    change yoneda.preimage (yoneda.map (ιJ ≫ f)) = ιJ ≫ f
    exact yoneda.preimage_map _
  have hflatRHS : Flat (yoneda.preimage (homOfStrongTrans (schemeStackMap (ιJ ≫ f)))) := by
    rw [hscheme]
    exact hJflat
  exact (congrArg Flat hpre.symm).mp hflatRHS

end HodgeAtoms.Stack

