module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The étale chart of a stack in groupoids `Y` along a representable étale morphism
`p₀ : h_{U₀} ⟶ Y` (not assumed surjective) cut out by an open immersion `ι : D ⟶ U₀`. -/
@[blueprint "def.locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart"]
def atlasOpenChart {Y : StackInGroupoids.{u}} (U₀ : Scheme.{u})
    (p₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (hEt₀ : IsRepresentableWith (HoldsViaSome @Etale) p₀)
    (D : Scheme.{u}) (ι : D ⟶ U₀) (hι : IsOpenImmersion ι) :
    AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
  ⟨TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj D,
    (ofPresheafHom (yoneda.map ι)).vcomp
      (show (ofAlgSpace (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj U₀)).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor from p₀),
    by
      have hpre : MorphismProperty.presheaf @Etale (yoneda.map ι) :=
        MorphismProperty.relative_map (P := @Etale) (F := yoneda) inferInstance
      exact compositionRepresentableEtale (ofPresheafHom (yoneda.map ι))
        (show (ofAlgSpace (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj U₀)).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor from p₀)
        (isRepresentableEtale_of_presheaf
          (W := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj U₀) (yoneda.map ι) hpre) hEt₀⟩

end HodgeAtoms.Stack
