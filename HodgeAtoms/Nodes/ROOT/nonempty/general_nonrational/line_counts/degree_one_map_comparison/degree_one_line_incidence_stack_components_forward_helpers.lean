module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.«def».concept.gw.finite_type_homological_degree_open
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_degree_locus.api.mem_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.homdeg_base_closure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.stable_degree_property.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

public section

namespace HodgeAtoms

/-- On a locally finite-type base, the degree-γ locus contains the connected component of each
of its points, so membership is constant on components. -/
theorem markedMapDegreeLocus_mem_of_connectedComponent
    (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) (n : ℕ)
    (S : Over (Spec (.of ℂ))) [LocallyOfFiniteType S.hom]
    (ξ : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op S)))
    (γ : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (ComplexPoint (Over.mk sY)))
    {t t' : S.left}
    (h : t ∈ markedMapDegreeLocus Y sY n S (inferInstance : LocallyOfFiniteType S.hom) ξ γ)
    (ht : t' ∈ connectedComponent t) :
    t' ∈ markedMapDegreeLocus Y sY n S (inferInstance : LocallyOfFiniteType S.hom) ξ γ := by
  rw [mem_markedMapDegreeLocus_iff] at h ⊢
  obtain ⟨Z, ⟨z, rfl⟩, htZ, hZ⟩ := h
  have htz : connectedComponent z = connectedComponent t := connectedComponent_eq htZ
  refine ⟨connectedComponent z, ⟨z, rfl⟩, ?_, hZ⟩
  rw [htz]
  exact ht

/-- Degree-locus membership is constant on connected components. -/
theorem markedMapDegreeLocus_iff_of_connectedComponent
    (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) (n : ℕ)
    (S : Over (Spec (.of ℂ))) [LocallyOfFiniteType S.hom]
    (ξ : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op S)))
    (γ : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (ComplexPoint (Over.mk sY)))
    {t t' : S.left} (ht : t' ∈ connectedComponent t) :
    t' ∈ markedMapDegreeLocus Y sY n S (inferInstance : LocallyOfFiniteType S.hom) ξ γ ↔
      t ∈ markedMapDegreeLocus Y sY n S (inferInstance : LocallyOfFiniteType S.hom) ξ γ := by
  constructor
  · intro h
    have htc : connectedComponent t = connectedComponent t' := connectedComponent_eq ht
    have h' := markedMapDegreeLocus_mem_of_connectedComponent Y sY n S ξ γ h
      (t' := t) (show t ∈ connectedComponent t' from by rw [← htc]; exact mem_connectedComponent)
    exact h'
  · intro h
    exact markedMapDegreeLocus_mem_of_connectedComponent Y sY n S ξ γ h ht

/-- If every complex point of a connected component of a locally finite-type base has fibre class γ,
the component lies in the degree-γ locus. -/
theorem markedMapDegreeLocus_mem_of_fibreDegree
    (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) (n : ℕ)
    (S : Over (Spec (.of ℂ))) [LocallyOfFiniteType S.hom]
    (ξ : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op S)))
    (γ : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (ComplexPoint (Over.mk sY)))
    (t : S.left)
    (h : ∀ s : ComplexPoint S, s.underlying ∈ connectedComponent t →
      markedMapFibreDegree Y sY n
        (((markedMapSlicePseudofunctor sY n).map s.op.toLoc).toFunctor.obj ξ) = γ) :
    ∀ t' ∈ connectedComponent t,
      t' ∈ markedMapDegreeLocus Y sY n S (inferInstance : LocallyOfFiniteType S.hom) ξ γ := by
  intro t' ht'
  rw [mem_markedMapDegreeLocus_iff]
  exact ⟨connectedComponent t, ⟨t, rfl⟩, ht', h⟩

/-- For a locally finite-type base, the underlying set of the degree-γ open is the whole base exactly
when every point lies in the degree-γ locus. -/
theorem markedMapDegreeLocus_eq_univ_iff
    (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) (n : ℕ)
    (S : Over (Spec (.of ℂ))) [LocallyOfFiniteType S.hom]
    (ξ : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op S)))
    (γ : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (ComplexPoint (Over.mk sY))) :
    (finiteTypeHomologicalDegreeOpen Y sY n S ξ γ = ⊤) ↔
      ∀ t : S.left, t ∈ finiteTypeHomologicalDegreeOpen Y sY n S ξ γ := by
  constructor
  · intro h t
    rw [h]; trivial
  · intro h
    apply le_antisymm le_top
    intro t _
    exact h t

/-- A marked map over a complex scheme which is stable and has degree locus top for β gives an
object of the slice extension `K` defining `stableMapDMRealization`. -/
theorem stableMapDMRealization_obj_of_degree
    (V : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over))
    (T : Scheme.{0}) (sT : T ⟶ Spec (.of ℂ))
    (ξ : MarkedMapObject V.structureMap sT 2)
    (hdeg : markedMapDescendedDegreeOpen V.structureMap 2 (Over.mk sT) ξ β = ⊤)
    (hstab : (stableMapObjectProperty V.structureMap 2).prop (LocallyDiscrete.mk (op (Over.mk sT))) ξ) :
    Nonempty ((stableMapDMRealization V 2 β).X.toSchPseudofunctor.obj (LocallyDiscrete.mk (op T))) := by
  obtain ⟨_, _, _, hstable⟩ := homdeg_base_closure V 2 β
  have : (markedStableMapDegreeObjectProperty V.structureMap 2 β).IsClosedUnderMapObj := hstable
  rw [stableMapDMRealization_eq]
  refine ⟨SliceExtension.mk (F := (markedStableMapDegreeObjectProperty V.structureMap 2 β).fullsubcategory) sT ?_⟩
  exact ⟨ξ, markedStableMapDegreeObjectProperty_prop_iff.mpr ⟨hdeg, hstab⟩⟩

end HodgeAtoms
