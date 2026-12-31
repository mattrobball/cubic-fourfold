module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarseOpenPointPreimage
public import Mathlib.RingTheory.HopkinsLevitzki

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.two_cartesian_etale_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_isOpenMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_stack_map_open_immersion_etale
import HodgeAtoms.Nodes.«def».chow.stack_points_quasi_sober
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- A point of the restricted `W`-chart over the generic point of `W`: the
restricted `W`-chart is representable étale (the 2-Cartesian square makes
`aW` the base change of the representable étale `aV` along `q`, restricted
along the open `ΩW`), and `ΩW` is nonempty since `h'` is dominant onto the
nonempty `ΩV`; a representable étale map is open on points, so its image is
a nonempty open of the points of the integral substack `W` and contains a
generic point. Step of `genericFiberCoarseLiftChart_exists`; supplies the
`hgenW` hypothesis of `coarseChartFactorThroughOpen_exists`. -/
@[blueprint "restricted_chart_generic_point"]
theorem restrictedChartGenericPoint_exists {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (U_W U_V : Scheme.{u}) (h : U_W ⟶ U_V)
    (ΩW : U_W.Opens) (ΩV : U_V.Opens) (h' : ΩW.toScheme ⟶ ΩV.toScheme)
    (hfact : ΩW.ι ≫ h = h' ≫ ΩV.ι)
    (aW : StackInGroupoids.Hom (schemeStack U_W) W.W.toStack)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (haV : IsRepresentableWith (HoldsViaSome @Etale) aV)
    (hcart : IsTwoCartesian aW (HodgeAtoms.schemeStackMap h) q.left aV)
    (hdom' : IsDominant h') (hneV : Nonempty ΩV.toScheme) :
    ∃ y : ΩW.toScheme,
      closure {StackPoints.ofScheme ((schemeStackMap ΩW.ι).vcomp aW) y} =
        Set.univ := by
  haveI : IrreducibleSpace (StackPoints W.W.toStack) := W.irreducible
  haveI : QuasiSober (StackPoints W.W.toStack) :=
    stackPoints_quasiSober (W.W.toStackOver S)
      ⟨(selectedCoarseDenseAffineOpen S W).2.2.2.2.1,
        (selectedCoarseDenseAffineOpen S W).2.2.2.2.2.1,
        (selectedCoarseDenseAffineOpen S W).2.2.2.2.2.2.1⟩
  haveI : Nonempty ΩV.toScheme := hneV
  haveI : IsDominant h' := hdom'
  obtain ⟨y⟩ := h'.denseRange.nonempty
  have haW := isRepresentableWith_etale_of_twoCartesian h q.left aW aV haV hcart
  have hres := compositionRepresentableEtale (schemeStackMap ΩW.ι) aW
    (schemeStackMap_openImmersion_representableEtale ΩW.ι) haW
  let a := (schemeStackMap ΩW.ι).vcomp aW
  have hopen : IsOpen (Set.range (StackPoints.ofScheme a)) := by
    simpa only [Set.image_univ] using etaleChart_isOpenMap a hres Set.univ isOpen_univ
  have hη : genericPoint (StackPoints W.W.toStack) ∈ Set.range (StackPoints.ofScheme a) :=
    (genericPoint_specializes (StackPoints.ofScheme a y)).mem_open hopen ⟨y, rfl⟩
  obtain ⟨z, hz⟩ := hη
  refine ⟨z, ?_⟩
  change closure {StackPoints.ofScheme a z} = Set.univ
  rw [hz]
  exact genericPoint_closure _

end HodgeAtoms.Stack
