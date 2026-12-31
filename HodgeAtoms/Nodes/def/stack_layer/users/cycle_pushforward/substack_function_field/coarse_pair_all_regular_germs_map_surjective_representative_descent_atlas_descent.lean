module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairPointPreimage_open_dense
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairSectionToRationalGerm
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs_map_surjective_representative_descent_atlas_descent_invariant_component
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs_map_surjective_representative_descent_atlas_descent_invariant_descent

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Descent on an atlas chart: in the coarse-pair setting, for the étale atlas chart
over the coarse preimage of a nonempty affine open `U` of `V` (an étale surjective
atlas of `W` pulled back to `U`, with its compatible morphism to `h_U`), the component
of a representative `r` of a rational section of `O_W` whose domain contains that
preimage is the sheafified pullback of a global function on `U`. The component on the
atlas is invariant under the atlas relation, and the coarse universal property
(the structure-sheaf comparison for the coarse space, read through the affine line)
descends it to `U`. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs.map_surjective.representative_descent.atlas_descent"]
theorem coarsePair_allRegularGerms_mapSurjective_representativeDescent_atlasDescent {B : Scheme.{u}}
    (X : StackOver B)
    (W : IntegralClosedSubstack X) (M : AlgSpace.{u})
    (hDM : IsDeligneMumford W.W.toStack)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver X))
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver X))
    (π : StackInGroupoids.Hom W.W.toStack (ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack (W.W.toStackOver X) hDM hSep hFT M π)
    (V : Scheme.{u}) (hV : IsAffine V ∧ Nonempty V ∧ IsIntegral V)
    (j : yoneda.obj V ⟶ M.obj) (hj : (@IsOpenImmersion).presheaf j)
    (hd : DenseRange (Points.map j)) [IsIntegral V]
    (r : rationalSectionRepresentative W.W.toStack
      (SheafOfModules.unit (structureSheaf W.W.toStack.toSchPseudofunctor)))
    (U : { U : Scheme.{u} // IsAffine U ∧ Nonempty U })
    (i : U.1 ⟶ V) [IsOpenImmersion i]
    (hsub : coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j) ⊆ r.1.1)
    (T0 D : Scheme.{u})
    (p0 : StackInGroupoids.Hom (schemeStack T0) W.W.toStack)
    (hEt0 : IsRepresentableWith (HoldsViaSome @Etale) p0)
    (hSurj0 : IsRepresentableWith (HoldsViaSome @Surjective) p0)
    (ι : D ⟶ T0) (hι : IsOpenImmersion ι) (q : D ⟶ U.1)
    (φ0 : (atlasOpenChart T0 p0 hEt0 D ι hι).V.obj ⟶ yoneda.obj U.1)
    (hpb : IsPullback (yoneda.map q) (yoneda.map ι)
      (yoneda.map i ≫ j)
      (homOfStrongTrans (X := yoneda.obj T0) (Y := M.obj) (p0.vcomp π)))
    (hφ0 : φ0 ≫ (yoneda.map i ≫ j) =
      homOfStrongTrans (X := (atlasOpenChart T0 p0 hEt0 D ι hι).V.obj)
        (Y := M.obj) ((atlasOpenChart T0 p0 hEt0 D ι hι).v.vcomp π))
    (hpts : ∀ (T : Scheme.{u})
      (g : AlgSpace.ofScheme.obj T ⟶ (atlasOpenChart T0 p0 hEt0 D ι hι).V) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
          (Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.Stack.ofPresheafHom g.hom)
            (atlasOpenChart T0 p0 hEt0 D ι hι).v) t ∈
        coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j)) :
    ∃ s : globalFunctions (yoneda.obj U.1),
      r.2.1 (op ⟨atlasOpenChart T0 p0 hEt0 D ι hι, fun T g t => hsub (hpts T g t)⟩) =
        (toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
          (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat)).app
            (op (atlasOpenChart T0 p0 hEt0 D ι hι)) (globalFunctionsMap φ0 s) := by
  haveI : Mono j :=
    MorphismProperty.presheaf_mono_of_le (by intro X Y f hf; infer_instance) hj
  have hφ : φ0 = eqToHom (show (atlasOpenChart T0 p0 hEt0 D ι hι).V.obj = yoneda.obj D from by
        rw [atlasOpenChart_V T0 p0 hEt0 D ι hι]
        exact AlgSpace.ofScheme_obj_obj D) ≫ yoneda.map q := by
    apply (cancel_mono (yoneda.map i ≫ j)).mp
    calc φ0 ≫ (yoneda.map i ≫ j)
        = homOfStrongTrans ((atlasOpenChart T0 p0 hEt0 D ι hι).v.vcomp π) := hφ0
      _ = eqToHom (show (atlasOpenChart T0 p0 hEt0 D ι hι).V.obj = yoneda.obj D from by
          rw [atlasOpenChart_V T0 p0 hEt0 D ι hι]
          exact AlgSpace.ofScheme_obj_obj D) ≫ yoneda.map ι ≫
            homOfStrongTrans (p0.vcomp π) :=
          atlasOpenChart_homOfStrongTrans_vcomp T0 p0 hEt0 D ι hι π
      _ = eqToHom (show (atlasOpenChart T0 p0 hEt0 D ι hι).V.obj = yoneda.obj D from by
          rw [atlasOpenChart_V T0 p0 hEt0 D ι hι]
          exact AlgSpace.ofScheme_obj_obj D) ≫
            (yoneda.map q ≫ (yoneda.map i ≫ j)) := by
          congr 1
          exact hpb.w.symm
      _ = (eqToHom (show (atlasOpenChart T0 p0 hEt0 D ι hι).V.obj = yoneda.obj D from by
          rw [atlasOpenChart_V T0 p0 hEt0 D ι hι]
          exact AlgSpace.ofScheme_obj_obj D) ≫ yoneda.map q) ≫
            (yoneda.map i ≫ j) := by aesop_cat
  obtain ⟨f, hinv, hf⟩ :=
    coarsePair_allRegularGerms_mapSurjective_representativeDescent_atlasDescent_invariantComponent
      X W r T0 D p0 hEt0 ι hι (fun T g t => hsub (hpts T g t))
  obtain ⟨s, hs⟩ :=
    coarsePair_allRegularGerms_mapSurjective_representativeDescent_atlasDescent_invariantDescent
      X W M hDM hSep hFT π hc V hV j hj U i T0 D p0 hEt0 hSurj0 ι hι q hpb f hinv
  refine ⟨s, ?_⟩
  rw [hf, hφ]
  congr 1
  rw [← hs]
  exact globalFunctionsMap_comp_apply _ _ _

end HodgeAtoms.Stack
