module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_regular_rep_open_restriction.open_subset
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_regular_rep_open_restriction.factor_through
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_regular_rep_open_restriction.scheme_map
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_stack_map_open_immersion_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.coarse_open_point_map_scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.coarse_open_atlas_generic_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.points_agreement_coarse_open_point_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.points_map_injective_open_immersion_presheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_point_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.representable_open_immersion_of_presheaf_hom
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.modification_symm_of_presheaf_codomain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import TauCeti.CategoryTheory.Sites.Descent.Discrete
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Restricting an affine étale atlas to a dense open of the coarse space:
given the atlas `p : U₀ ⟶ V` (representable étale and surjective) of an
integral closed substack `V` over a field and a dense open immersion
`jB : B ⟶ M_V` into the selected coarse space, the preimage open subscheme
`U₁ ⟶ U₀` of the coarse map composed with `p` carries the restricted chart,
which is still representable étale, its coarse composite factors through
`jB` via a scheme map `s₁ : U₁ ⟶ B`, and some point `x` of `U₁` lies over the
generic point of `B` and maps to the generic point of `V`. Step of
`genericFiberChartCoarseFactorisation_exists`; the restriction and
factorisation steps are `chartRegularRep_openRestriction_openSubset` and
`chartRegularRep_openRestriction_factorThrough` together with
`compositionRepresentableEtale`, and the point over the generic point comes
from surjectivity of the atlas composed with density of `jB`. -/
@[blueprint "generic_chart_coarse_open_atlas_restrict"]
theorem genericChartCoarseOpenAtlasRestrict_exists {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    (V : IntegralClosedSubstack X)
    (B : Scheme.{u}) (hB : IsIntegral B)
    (jB : yoneda.obj B ⟶ (selectedCoarseDenseAffineOpen X V).1.left.obj)
    (hjB : (@IsOpenImmersion).presheaf jB)
    (hjBdense : DenseRange (Points.map jB))
    (U₀ : Scheme.{u})
    (p : StackInGroupoids.Hom (schemeStack U₀) V.W.toStack)
    (hpEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpSurj : IsRepresentableWith (HoldsViaSome @Surjective) p) :
    ∃ (U₁ : Scheme.{u}) (i : U₁ ⟶ U₀) (s₁ : U₁ ⟶ B) (x : U₁),
      IsOpenImmersion i ∧ Nonempty U₁ ∧ IsReduced U₁ ∧
      s₁ x = genericPoint B ∧
      closure {StackPoints.ofScheme ((schemeStackMap i).vcomp p) x} = Set.univ ∧
      IsRepresentableWith (HoldsViaSome @Etale) ((schemeStackMap i).vcomp p) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (((schemeStackMap i).vcomp p).vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map s₁ ≫ jB))) := by
  classical
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points
      (ofAlgSpace (selectedCoarseDenseAffineOpen X V).1.left)) :=
    dmFiniteTypeProperStacks.pointsTopology _
  set π : StackInGroupoids.Hom V.W.toStack
      (ofAlgSpace (selectedCoarseDenseAffineOpen X V).1.left) :=
    (selectedCoarseDenseAffineOpen X V).2.1.left with hπdef
  set φ : StackInGroupoids.Hom (schemeStack B)
      (ofAlgSpace (selectedCoarseDenseAffineOpen X V).1.left) :=
    ofPresheafHom jB with hφdef
  have hφ : representableOpenImmersion
      (ofAlgSpace (selectedCoarseDenseAffineOpen X V).1.left).toSchPseudofunctor
      (schemeStack B).toSchPseudofunctor φ :=
    representableOpenImmersion_ofPresheafHom hjB
  set f : dmFiniteTypeProperStacks.points (schemeStack B) →
      dmFiniteTypeProperStacks.points
        (ofAlgSpace (selectedCoarseDenseAffineOpen X V).1.left) :=
    stackPointsMap φ with hfdef
  have hf : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (schemeStack B)) (s : T),
      f (dmFiniteTypeProperStacks.pointOfScheme (schemeStack B) T t s) =
        dmFiniteTypeProperStacks.pointOfScheme
          (ofAlgSpace (selectedCoarseDenseAffineOpen X V).1.left) T (t.vcomp φ) s := by
    intro T t s
    rw [dmFiniteTypeProperStacks_pointOfScheme, dmFiniteTypeProperStacks_pointOfScheme]
    exact stackPointsMap_ofScheme_comp t φ s
  obtain ⟨O, hO⟩ :=
    chartRegularRep_openRestriction_openSubset φ hφ f hf U₀
      (p.vcomp π)
  obtain ⟨tO, hmod1⟩ :=
    chartRegularRep_openRestriction_factorThrough φ hφ f hf U₀
      (p.vcomp π) O hO
  obtain ⟨s₁, hmod2⟩ := chartRegularRep_openRestriction_schemeMap tO
  obtain ⟨u₀, hgen, hcoarse⟩ :=
    coarseOpenAtlasGenericPoint_exists V B hB jB hjB hjBdense U₀ p hpEt hpSurj
  obtain ⟨e, he⟩ := pointsAgreement_coarseOpenPointMap
    (selectedCoarseDenseAffineOpen X V).1.left
  have hu0 : u₀ ∈ (O : Set U₀) := by
    rw [hO]
    refine ⟨StackPoints.ofScheme (schemeStackMap (𝟙 B)) (genericPoint B), ?_⟩
    rw [dmFiniteTypeProperStacks_pointOfScheme, hfdef,
      ← he φ (StackPoints.ofScheme (schemeStackMap (𝟙 B)) (genericPoint B)), hφdef,
      coarseOpenPointMap_schemeStackMap_ofPresheafHom jB (𝟙 B) (genericPoint B)]
    show e (Points.map jB (schemePoint B (genericPoint B))) = _
    rw [← hcoarse]
    show e (coarseOpenPointMap π (StackPoints.ofScheme p u₀)) = _
    rw [he π (StackPoints.ofScheme p u₀), stackPointsMap_ofScheme_comp p π u₀]
  set x : O.toScheme := ⟨u₀, hu0⟩ with hxdef
  have hxval : O.ι x = u₀ := rfl
  have hsx : s₁ x = genericPoint B := by
    apply schemePoint_injective B
    apply pointsMap_injective_of_presheaf_isOpenImmersion hjB
    rw [← coarseOpenPointMap_schemeStackMap_ofPresheafHom jB s₁ x, ← hcoarse]
    refine e.toEquiv.injective ?_
    show e (coarseOpenPointMap φ (StackPoints.ofScheme (schemeStackMap s₁) x)) =
      e (coarseOpenPointMap π
        (StackPoints.ofScheme p u₀))
    rw [he φ, he π (StackPoints.ofScheme p u₀)]
    obtain ⟨hm2⟩ := hmod2
    have h1 : StackPoints.ofScheme tO x = StackPoints.ofScheme (schemeStackMap s₁) x :=
      StackPoints.ofScheme_eq_of_modification hm2 x
    rw [← h1, stackPointsMap_ofScheme_comp tO φ x]
    obtain ⟨hm1⟩ := hmod1
    rw [StackPoints.ofScheme_eq_of_modification hm1 x]
    have h2 := StackPoints.ofScheme_precomp
      (p.vcomp π) O.ι x
    rw [hxval] at h2
    rw [show StackPoints.ofScheme
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map O.ι)).vcomp
          (p.vcomp π)) x =
        StackPoints.ofScheme
          (p.vcomp π) u₀ from h2,
      stackPointsMap_ofScheme_comp p π u₀]
  have hcoarseMod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (((schemeStackMap O.ι).vcomp p).vcomp
        π)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map s₁ ≫ jB))) := by
    obtain ⟨hm1⟩ := hmod1
    obtain ⟨hm2⟩ := hmod2
    have hassoc := (Pseudofunctor.StrongTrans.associator (schemeStackMap O.ι) p
      π).hom.as
    have hwhisk : Pseudofunctor.StrongTrans.Modification (tO.vcomp φ)
        ((Pseudofunctor.ofPresheafMap (yoneda.map s₁)).vcomp φ) :=
      (Pseudofunctor.StrongTrans.whiskerRight ⟨hm2⟩ φ).as
    obtain ⟨hsymm⟩ := strongTransModification_symm_ofPresheaf
      (B := (ofAlgSpace (selectedCoarseDenseAffineOpen X V).1.left).toSchPseudofunctor)
      (P := (selectedCoarseDenseAffineOpen X V).1.left.obj) hm1
    exact ⟨hassoc.vcomp (hsymm.vcomp (hwhisk.vcomp
      (Pseudofunctor.ofPresheafMapComp (yoneda.map s₁) jB).inv.as))⟩
  refine ⟨O.toScheme, O.ι, s₁, x, inferInstance, ⟨x⟩, ?_, hsx, ?_, ?_, hcoarseMod⟩
  · haveI : IsReduced U₀ := V.etaleAtlases_reduced U₀ p hpEt hpSurj
    infer_instance
  · have h2 := StackPoints.ofScheme_precomp p O.ι x
    rw [hxval] at h2
    rw [show StackPoints.ofScheme ((schemeStackMap O.ι).vcomp p) x =
        StackPoints.ofScheme p u₀ from h2]
    exact hgen
  · exact compositionRepresentableEtale _ _
      (schemeStackMap_openImmersion_representableEtale O.ι) hpEt

end HodgeAtoms.Stack
