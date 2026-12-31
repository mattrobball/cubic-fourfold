module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_object_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.dense_open_chart_reduced
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.integral_affine_open_of_reduced_etale_chart

/-!
# An integral affine scheme chart mapping to a given étale site object

Refinement step of `generic_nonzero_rational_section`: every object `W` of the small étale site
of an integral Deligne–Mumford stack `X` that has a point receives a site arrow from the object
given by a nonempty integral affine scheme with a representable étale chart to `X`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Let `X` be an integral stack over `B` (every object in its integral closed substack) and `W`
an object of the small étale site of `X` with a point. Then there is a nonempty integral affine
scheme `U` with a representable étale chart `t : h_U → X` and a site arrow from the object
`(U, t)` to `W`. -/
@[blueprint "def.stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.integral_affine_chart_hom"]
theorem exists_integralAffineChart_hom {B : Scheme.{u}} (X : StackOver B)
    (hX : IntegralSubstack.IntegralClosedSubstack X)
    (_hall : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : X.X.toSchPseudofunctor.obj T),
      hX.W.objects.prop T x)
    (W : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor) (x : Points W.V.obj) :
    ∃ (U : Scheme.{u}) (_ : IsAffine U) (_ : IsIntegral U) (_ : Nonempty U)
      (t : StackInGroupoids.Hom (schemeStack U) X.X)
      (ht : IsRepresentableWith (HoldsViaSome @Etale) t),
      Nonempty ((⟨AlgSpace.ofScheme.obj U, t, ht⟩ :
        AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor) ⟶ W) := by
  classical
  obtain ⟨S, a, ha⟩ := W.V.property.exists_etaleAtlas
  obtain ⟨i, y, -⟩ := exists_affineCover_point_lift ha x
  have hpre : MorphismProperty.presheaf @Etale (yoneda.map (S.affineCover.f i) ≫ a) := by
    have hc : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
      ⟨fun _ _ hf hg => by
        have := hf
        have := hg
        infer_instance⟩
    have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition (P := @Etale.{u}) (F := yoneda)
    exact MorphismProperty.comp_mem _ _ _
      (MorphismProperty.relative_map (P := @Etale) (F := yoneda) inferInstance) ha.etale
  let φ : AlgSpace.ofScheme.obj (S.affineCover.X i) ⟶ W.V :=
    ObjectProperty.homMk (yoneda.map (S.affineCover.f i) ≫ a)
  have hφ : IsEtaleSpaceHom φ :=
    (isEtaleSpaceHom_iff _).2 (isRepresentableEtale_of_presheaf _ hpre)
  let tD : StackInGroupoids.Hom (schemeStack (S.affineCover.X i)) X.X :=
    (CategoryTheory.Pseudofunctor.ofPresheafMap φ.hom ≫
      (W.v : (ofAlgSpace W.V).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) :
        (ofAlgSpace (AlgSpace.ofScheme.obj (S.affineCover.X i))).toSchPseudofunctor ⟶
          X.X.toSchPseudofunctor)
  have htD : IsRepresentableWith (HoldsViaSome @Etale) tD :=
    compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff _).1 hφ) W.isEtale
  let YD : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj (S.affineCover.X i), tD, htD⟩
  let gD : YD ⟶ W := (⟨φ, Iso.refl _⟩ : EtaleSiteHom YD W)
  have : Nonempty (S.affineCover.X i) := by
    obtain ⟨ξ, -⟩ := Points.exists_rep y
    obtain ⟨K, hK, ⟨e⟩⟩ := id ξ.isSpecOfField
    let : Field K := hK.toField
    obtain ⟨s₀⟩ : Nonempty (Spec K) := inferInstanceAs (Nonempty (PrimeSpectrum K))
    exact ⟨ξ.x.base (e.inv.base s₀)⟩
  have : IsReduced (S.affineCover.X i) :=
    etaleChart_isReduced_of_integralClosedSubstack X hX _hall tD htD
  obtain ⟨V, hVaff, hVne, hVint⟩ :=
    exists_integral_affine_open_of_reduced_etale_chart hX _hall tD htD
  let t : StackInGroupoids.Hom (schemeStack V.toScheme) X.X :=
    (CategoryTheory.Pseudofunctor.ofPresheafMap (AlgSpace.ofScheme.map V.ι).hom ≫
      (tD : (ofAlgSpace (AlgSpace.ofScheme.obj (S.affineCover.X i))).toSchPseudofunctor ⟶
        X.X.toSchPseudofunctor) :
        (ofAlgSpace (AlgSpace.ofScheme.obj V.toScheme)).toSchPseudofunctor ⟶
          X.X.toSchPseudofunctor)
  have ht : IsRepresentableWith (HoldsViaSome @Etale) t :=
    openRestriction_isEtale X.X.toSchPseudofunctor (S.affineCover.X i) tD htD V
  let gV : (⟨AlgSpace.ofScheme.obj V.toScheme, t, ht⟩ :
      AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor) ⟶ YD :=
    (⟨AlgSpace.ofScheme.map V.ι, Iso.refl _⟩ : EtaleSiteHom _ YD)
  obtain ⟨v, hv⟩ := hVne
  exact ⟨V.toScheme, hVaff, hVint, ⟨⟨v, hv⟩⟩, t, ht, ⟨gV ≫ gD⟩⟩

end HodgeAtoms.Stack
