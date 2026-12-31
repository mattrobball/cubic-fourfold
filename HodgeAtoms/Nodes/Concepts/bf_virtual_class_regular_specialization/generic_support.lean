module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.flat_specialization
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.transported_cone

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.atlas_orders

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.pulled_frames
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.change_flat

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.normalized_point
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.length_boundary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_fibre_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_isOpenMap
import StacksFrontier.Topology.Sober.Generization
import HodgeConjecture.Lemmas.AlgebraicGeometry.Stratification.Basic
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open _root_.AlgebraicGeometry HodgeAtoms.Chow.FirstChernCapCommute
open IntegralSubstack Order Opposite

attribute [local instance] smallEtaleHasDerivedCategory

/-- The generic points of the reduced support over a stack point lie over that point. -/
theorem regularSpecialization_genericSupport {K : Type} [Field K]
    (X : StackOver (Spec (.of K))) (hX : IsSeparatedDMFiniteType X)
    (ξ : StackPoints X.X) {U : Scheme.{0}} [IsNoetherian U]
    (t : StackInGroupoids.Hom (schemeStack U) X.X)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (_hts : IsRepresentableWith (HoldsViaSome @Surjective) t)
    (y : genericPoints (reducedClosedSubscheme (ordAtlasSupport ξ t))) :
    StackPoints.ofScheme t (reducedClosedSubschemeι (ordAtlasSupport ξ t) y.val) = ξ := by
  let V := reducedClosedSubscheme (ordAtlasSupport ξ t)
  let i : V ⟶ U := reducedClosedSubschemeι (ordAtlasSupport ξ t)
  let E := StackPoints.ofScheme t ⁻¹' ({ξ} : Set (StackPoints X.X))
  have hf : E.Finite := by
    apply (etaleAtlas_fibre_inter_finite X hX t ht ⊤ isCompact_univ ξ).subset
    intro x hx
    exact ⟨Set.mem_univ _, hx⟩
  have hc : Continuous (StackPoints.ofScheme t) :=
    ⟨fun _ hs => (StackPoints.isOpen_iff_ofScheme.mp hs) U t⟩
  have hr : Set.range i = closure E := by
    unfold i
    rw [range_reducedClosedSubschemeι]
    exact (etaleChart_isOpenMap t ht).preimage_closure_eq_closure_preimage hc {ξ}
  have hy : i y.val ∈ closure E := hr ▸ Set.mem_range_self y.val
  have he : closure E = ⋃ x ∈ E, closure ({x} : Set U) := by
    rw [← hf.closure_biUnion (fun x => {x})]
    simp
  rw [he, Set.mem_iUnion₂] at hy
  obtain ⟨x, hx, hxy⟩ := hy
  obtain ⟨z, rfl⟩ : x ∈ Set.range i := hr.symm ▸ subset_closure hx
  have hz := i.isClosedEmbedding.specializes_iff.mp (specializes_iff_mem_closure.mpr hxy)
  have eq : z = y.val := Stacks.TopologicalSpace.forall_specializes_eq_of_mem_genericPoints y.property _ hz
  subst z
  exact hx

end HodgeAtoms.Stack
