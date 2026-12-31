module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarseOpenPointPreimage
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
public import Mathlib.RingTheory.HopkinsLevitzki

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- For an open immersion the induced stack map is representable by algebraic
spaces with étale projections tested on some étale presentation. We use the
scheme pullback itself to present each fibre product. -/
@[blueprint "scheme_stack_map_open_immersion_etale"]
theorem schemeStackMap_openImmersion_representableEtale {S T : Scheme.{u}} (i : S ⟶ T)
    [IsOpenImmersion i] :
    IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap i) := by
  apply (isRepresentableWith_iff _).mpr
  refine ⟨(schemeStack S).isGroupoid, (schemeStack T).isGroupoid, fun Q t => ?_⟩
  let g : Q ⟶ T := yoneda.preimage (homOfStrongTrans t)
  have hg : yoneda.map g = homOfStrongTrans t := yoneda.map_preimage _
  have hi : homOfStrongTrans (schemeStackMap i) = yoneda.map i := by
    rw [schemeStackMap_def]
    ext b x
    let e := mapNatTransHomOfStrongTransIso (Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map i))
    exact Pseudofunctor.ofPresheaf.eq_of_hom ((e.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x⟩⟩)
  have hp : IsPullback (yoneda.map (Limits.pullback.fst i g))
      (yoneda.map (Limits.pullback.snd i g))
      (homOfStrongTrans (schemeStackMap i)) (homOfStrongTrans t) := by
    rw [hi, ← hg]
    exact (IsPullback.of_hasPullback i g).map yoneda
  obtain ⟨R, he, hq⟩ := exists_spaceRep_toBase_eq
    (X := AlgSpace.ofScheme.obj S) (Y := AlgSpace.ofScheme.obj T)
    (m := schemeStackMap i) (t := t)
    (IsAlgebraicSpace.yoneda_obj (Limits.pullback i g)) hp
  let e : yoneda.obj (Limits.pullback i g) ≅ R.space := (eqToIso he).symm
  have hcomp : e.hom ≫ R.toBase = yoneda.map (Limits.pullback.snd i g) := by
    rw [hq]
    simp [e]
  have hEt : Etale (Limits.pullback.snd i g) := inferInstance
  let π : EtalePresentation R.space :=
    ⟨Limits.pullback i g, e.hom, (EtaleAtlas.of_isIso (𝟙 _)).comp_iso e⟩
  refine ⟨R, (holdsViaSome_iff_exists _).mpr ⟨π, ?_⟩⟩
  show Etale (yoneda.preimage (e.hom ≫ R.toBase))
  rw [hcomp, yoneda.preimage_map]
  exact hEt

end HodgeAtoms.Stack
