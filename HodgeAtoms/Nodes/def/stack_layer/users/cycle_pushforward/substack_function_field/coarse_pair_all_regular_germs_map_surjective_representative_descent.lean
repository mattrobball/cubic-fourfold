module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairPointPreimage_open_dense
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairSectionToRationalGerm
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs_map_surjective_representative_descent_atlas_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs_map_surjective_representative_descent_atlas_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs_map_surjective_representative_descent_chart_transfer

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Descent of a regular representative to the coarse chart, on the nose over the shrunk
chart: in the coarse-pair setting, if the coarse point preimage of a nonempty affine open
`U` of `V` is contained in the domain of a representative `r` of a rational section of
`O_W`, then the section of `r` over the étale objects lying over that preimage is the
pullback of a global function on `U`, along every morphism to `h_U` compatible with the
coarse map. This is the structure-sheaf comparison `O_M ≅ π_* O_W` for the coarse moduli
space of a separated Deligne-Mumford stack, restricted to the chart. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs.map_surjective.representative_descent"]
theorem coarsePair_allRegularGerms_mapSurjective_representativeDescent {B : Scheme.{u}}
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
    (hsub : coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j) ⊆ r.1.1) :
    ∃ s : globalFunctions (yoneda.obj U.1),
      (letI : Category (denseOpenEtaleSubcategory W.W.toStack r.1) :=
          ObjectProperty.FullSubcategory.category _
       ∀ (S : denseOpenEtaleSubcategory W.W.toStack
            ⟨coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j),
              coarsePairPointPreimage_open_dense X W M hDM hSep hFT π hc V hV j hj hd U i⟩)
          (φ : S.1.V.obj ⟶ yoneda.obj U.1),
          φ ≫ (yoneda.map i ≫ j) =
            homOfStrongTrans (X := S.1.V.obj) (Y := M.obj) (S.1.v.vcomp π) →
          r.2.1 (op ⟨S.1, fun T g t => hsub (S.2 T g t)⟩) =
            (toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
              (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
                forget₂ CommRingCat RingCat)).app (op S.1) (globalFunctionsMap φ s)) := by
  obtain ⟨T0, D, p0, hEt0, hSurj0, ι, hι, q, φ0, hpb, hφ0, hpts⟩ :=
    coarsePair_allRegularGerms_mapSurjective_representativeDescent_atlasChart
      X W M hDM hSep hFT π V hV j hj U i
  obtain ⟨s, hs⟩ :=
    coarsePair_allRegularGerms_mapSurjective_representativeDescent_atlasDescent
      X W M hDM hSep hFT π hc V hV j hj hd r U i hsub T0 D p0 hEt0 hSurj0 ι hι q φ0
      hpb hφ0 hpts
  exact ⟨s, coarsePair_allRegularGerms_mapSurjective_representativeDescent_chartTransfer
    X W M hDM hSep hFT π hc V hV j hj hd r U i hsub
    T0 D p0 hEt0 hSurj0 ι hι q φ0 hpb hφ0 hpts s hs⟩

end HodgeAtoms.Stack
