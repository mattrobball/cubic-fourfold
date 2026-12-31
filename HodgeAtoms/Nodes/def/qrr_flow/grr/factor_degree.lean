module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.api
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.iff.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial

public import HodgeAtoms.Nodes.«def».qrr_flow.grr.postcomp_slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.connected_degree
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "D(" Y "," n "," β ")" => (degreeStableMapProperty Y n β).fullsubcategory

variable {Y A : SmoothProjectiveComplexVariety} {β : H₂(Y)} {δ : H₂(A)}
  {n : ℕ} {j : Y.over ⟶ A.over}

local notation "pf(" j "," β ")" =>
  IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β

variable [AlgebraicGeometry.IsClosedImmersion j.left] (T : Over B₀)
    (ξ : MarkedMapObject Y.structureMap T.hom n)
    (η : MarkedMapObject A.structureMap T.hom n)
    (hη : (degreeStableMapProperty A n δ).prop ⟨op T⟩ η)
    (e : η.of.obj ≅ ξ.of.obj.postcomp (qrrPostcompTarget Y A j T) (qrrPostcompTarget_snd Y A j T))

include hη e in
/-- If a stable map factors through a closed target on a connected test scheme, the factored family is stable of some homology degree. -/
theorem qrrFactorStable [ConnectedSpace T.left] :
    ∃ β : H₂(Y), (degreeStableMapProperty Y n β).prop ⟨op T⟩ ξ := by
  obtain ⟨b,hb,_⟩ := qrrConnectedDegree Y n T ξ
  refine ⟨b,degreeStableMapProperty_intro hb (stableMapObjectProperty_prop_iff.mpr ?_)⟩
  exact PrestableMap.IsStableMap.of_postcomp _ _ (PrestableMap.IsStableMap.of_iso e
    (stableMapObjectProperty_prop_iff.mp (degreeStableMapProperty_stable hη)))

include hη e in
/-- The degree of the ambient stable map on a connected base is the pushforward of the homology degree of the factored map. -/
theorem qrrFactorDegree [ConnectedSpace T.left]
    (hξ : (degreeStableMapProperty Y n β).prop ⟨op T⟩ ξ) : pf(j,β) = δ := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed A n pf(j,β)
  obtain ⟨p,hp⟩ := qrrFlowGRRPostcomp_exists Y A j n β
  obtain ⟨ζ,_,⟨a⟩⟩ := qrrSlicePostcomp hp T ⟨ξ,hξ⟩
  let u : ζ.obj ≅ η := Core.isoMk (ObjectProperty.isoMk _ (a ≪≫ e.symm))
  have cl := ((arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{0} A n).1 δ).choose_spec.1.isClosedUnderIsomorphisms ⟨op T⟩
  exact (qrrConnectedDegree A n T ζ.obj).unique
    (degreeStableMapProperty_degree (Y := A) (n := n) (β := pf(j,β)) ζ.property)
    (ObjectProperty.prop_of_iso _ u.symm (degreeStableMapProperty_degree hη))

include hη e in
/-- A lifted stable map over the same base maps back to the original family under any postcomposition realizing the closed target embedding. -/
theorem qrrFactorImage 
    (hξ : (degreeStableMapProperty Y n β).prop ⟨op T⟩ ξ)
    {p : StackOver.Hom M(Y,n,β) M(A,n,δ)} (hp : QrrFlowGRRPostcomp j p) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed A n δ
    Nonempty ((p.left.app ⟨op T.left⟩).toFunctor.obj
      (SliceExtension.mk (F := D(Y,n,β)) T.hom ⟨ξ,hξ⟩) ≅
      SliceExtension.mk (F := D(A,n,δ)) T.hom ⟨η,hη⟩) := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed A n δ
  obtain ⟨ζ,hζ,⟨a⟩⟩ := qrrSlicePostcomp hp T ⟨ξ,hξ⟩
  let u : ζ.obj ≅ η := Core.isoMk (ObjectProperty.isoMk _ (a ≪≫ e.symm))
  let v : ζ ≅ (⟨η,hη⟩ : D(A,n,δ).obj ⟨op T⟩) := ObjectProperty.isoMk _ u
  exact ⟨eqToIso hζ ≪≫ (inclFibre (F := D(A,n,δ)) T.left T.hom).mapIso v⟩

end HodgeAtoms
