module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import StacksFrontier.AlgebraicGeometry.ComponentIntersectionDimensionOne.Basic
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.Reduced
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Noetherian
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.genus_zero_intersection_subsingleton
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.genus_zero_of_h1_subsingleton

/-!
# A component meets a connected union of other components in at most one point
-/

public section

open CategoryTheory TopologicalSpace AlgebraicGeometry
open Stacks.Topology.Irreducible

set_option linter.style.haveILetI false

universe u

namespace HodgeAtoms.Stack

/-- A component of a proper genus-zero curve of dimension at most one over an algebraically
closed field meets a connected nonempty union of other components in at most one point. -/
@[blueprint "def.stack_layer.users.dm_realization.valuative_uniqueness.component_inter_connected_union"]
theorem subsingleton_inter_sUnion_irreducibleComponents_of_isPreconnected
    {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
    (hdim : topologicalKrullDim ↥X ≤ 1)
    (hH1 : Subsingleton
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (SheafOfModules.unit X.ringCatSheaf) 1))
    {E : Set ↥X} (hE : E ∈ irreducibleComponents ↥X)
    {S : Set (Set ↥X)}
    (hS : ∀ C ∈ S, C ∈ irreducibleComponents ↥X) (hES : E ∉ S)
    (hAconn : _root_.IsPreconnected (⋃₀ S)) (hAne : (⋃₀ S).Nonempty)
    (hAclosed : IsClosed (⋃₀ S)) :
    (E ∩ ⋃₀ S).Subsingleton := by
  have hgenus : Stacks.AlgebraicGeometry.genus f = 0 := genus_eq_zero_of_h1_subsingleton f hH1
  set ZE : Closeds ↥X := ⟨E, isClosed_of_mem_irreducibleComponents E hE⟩ with hZE
  set ZA : Closeds ↥X := ⟨⋃₀ S, hAclosed⟩ with hZA
  set I : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal ZE with hIdef
  set J : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal ZA with hJdef
  have hIsupp : (I.support : Set ↥X) = E := by
    rw [hIdef, AlgebraicGeometry.Scheme.IdealSheafData.support_vanishingIdeal]
    rfl
  have hJsupp : (J.support : Set ↥X) = ⋃₀ S := by
    rw [hJdef, AlgebraicGeometry.Scheme.IdealSheafData.support_vanishingIdeal]
    rfl
  have hIJ : I ⊓ J = Scheme.IdealSheafData.vanishingIdeal (ZE ⊔ ZA) := by
    rw [hIdef, hJdef, Scheme.IdealSheafData.vanishingIdeal_sup]
  haveI : GeometricallyReduced ((I ⊓ J).subschemeι ≫ f) := by
    rw [hIJ]
    exact Stacks.AlgebraicGeometry.geometricallyReduced_of_isReduced _
  have hEconn : _root_.IsPreconnected E := hE.1.isPreirreducible.isPreconnected
  have hEne : E.Nonempty := hE.1.nonempty
  haveI : AlgebraicGeometry.IsNoetherian X := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType f
  have hfin : (E ∩ ⋃₀ S).Finite := by
    apply Set.Finite.subset
      (Stacks.StacksTag09NX.finite_compl_disjointLocus_irreducibleComponents X hdim)
    intro x hx
    obtain ⟨C, hCS, hxC⟩ := Set.mem_sUnion.mp hx.2
    have hCE : C ≠ E := fun h => hES (h ▸ hCS)
    have hne : (⟨E, hE⟩ : irreducibleComponents ↥X) ≠ ⟨C, hS C hCS⟩ :=
      fun h => hCE (Subtype.ext_iff.mp h.symm)
    rw [Set.mem_compl_iff, Stacks.Topology.Irreducible.mem_disjointLocus]
    push Not
    exact ⟨⟨E, hE⟩, ⟨C, hS C hCS⟩, hne, hx.1, hxC⟩
  have h := subsingleton_support_inter_of_genus_eq_zero f hdim hgenus I J
    (hIsupp ▸ hEconn) (hJsupp ▸ hAconn) (hIsupp ▸ hEne) (hJsupp ▸ hAne)
    (by rw [hIsupp, hJsupp]; exact hfin)
  rwa [hIsupp, hJsupp] at h

end HodgeAtoms.Stack
