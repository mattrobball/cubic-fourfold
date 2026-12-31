module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.toroidal_boundary_complex
public import Mathlib.Topology.NoetherianSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.toroidal_boundary_complex.api
import TauCeti.Topology.NoetherianSpace.ConnectedComponents

/-!
# Finiteness of the boundary incidence data of a Noetherian space

For an open subset `U` of a Noetherian topological space, the boundary incidence
data `toroidalBoundaryComplex` has finitely many rays (irreducible components of
the closed complement `Uᶜ`) and finitely many cells (connected components of the
finitely many level loci).
-/

public section

open TopologicalSpace

namespace HodgeAtoms

open HodgeAtoms.toroidalBoundaryComplex

universe u

/-- The boundary incidence data of an open subset of a Noetherian space is finite. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.boundary_complex_finite"]
theorem toroidalBoundaryComplex_finite {T : Type u} [TopologicalSpace T]
    [NoetherianSpace T] {U : Set T} (hU : IsOpen U) :
    Finite (toroidalBoundaryComplex T U).Cell ∧
      Finite (toroidalBoundaryComplex T U).Ray := by
  have hfinRay : Finite (toroidalBoundaryComplex T U).Ray := by
    obtain ⟨S, hSfin, hSclosed, hSirr, hSeq⟩ :=
      NoetherianSpace.exists_finite_set_isClosed_irreducible (s := Uᶜ) hU.isClosed_compl
    have hrange : Set.range
        (fun r : (toroidalBoundaryComplex T U).Ray => (component r : Set T)) ⊆ S := by
      rintro _ ⟨r, rfl⟩
      have hDcover : (component r : Set T) ⊆ ⋃₀ ↑hSfin.toFinset := by
        rw [Set.Finite.coe_toFinset, ← hSeq]
        exact component_subset_compl r
      obtain ⟨t, htfin, hDt⟩ := (isIrreducible_iff_sUnion_isClosed.mp
        (component r).isIrreducible) hSfin.toFinset
        (fun z hz => hSclosed z (hSfin.mem_toFinset.mp hz)) hDcover
      have htS : t ∈ S := hSfin.mem_toFinset.mp htfin
      have htU : t ⊆ Uᶜ := by
        rw [hSeq]
        exact Set.subset_sUnion_of_mem htS
      have hle : component r ≤
          (⟨t, hSirr t htS, hSclosed t htS⟩ : TopologicalSpace.IrreducibleCloseds T) := hDt
      have hge : (⟨t, hSirr t htS, hSclosed t htS⟩ : TopologicalSpace.IrreducibleCloseds T) ≤
          component r :=
        le_component_of_subset htU hDt
      have hteq : (component r : Set T) = t :=
        congrArg (fun s : TopologicalSpace.IrreducibleCloseds T => (s : Set T))
          (le_antisymm hle hge)
      show (component r : Set T) ∈ S
      rw [hteq]
      exact htS
    haveI := hSfin.subset hrange |>.fintype
    refine Finite.of_injective
      (fun r : (toroidalBoundaryComplex T U).Ray =>
        (⟨(component r : Set T), ⟨r, rfl⟩⟩ :
          Set.range (fun r => (component r : Set T)))) ?_
    intro r₁ r₂ h
    apply component_injective
    apply SetLike.coe_injective
    exact congrArg Subtype.val h
  refine ⟨?_, hfinRay⟩
  haveI := hfinRay
  have hfiber : ∀ S : Set (toroidalBoundaryComplex T U).Ray,
      Finite {c : (toroidalBoundaryComplex T U).Cell //
        (toroidalBoundaryComplex T U).rays c = S} := by
    intro S
    have key : ∀ c : {c : (toroidalBoundaryComplex T U).Cell //
        (toroidalBoundaryComplex T U).rays c = S}, ∃ x : T, x ∈ carrier c.1 :=
      fun c => carrier_nonempty c.1
    choose pt hpt using key
    have hptlvl : ∀ c : {c : (toroidalBoundaryComplex T U).Cell //
        (toroidalBoundaryComplex T U).rays c = S},
        pt c ∈ {y | ∀ r, y ∈ component r ↔ r ∈ S} := by
      intro c r
      rw [← c.2]
      exact (mem_rays_iff_of_mem_carrier c.1 (hpt c) r).symm
    have hcar : ∀ c : {c : (toroidalBoundaryComplex T U).Cell //
        (toroidalBoundaryComplex T U).rays c = S},
        carrier c.1 = Subtype.val '' connectedComponent
          (⟨pt c, hptlvl c⟩ : {y | ∀ r, y ∈ component r ↔ r ∈ S}) := by
      intro c
      have hlvlEq : {y | ∀ r, y ∈ component r ↔
            r ∈ (toroidalBoundaryComplex T U).rays c.1} =
          {y | ∀ r, y ∈ component r ↔ r ∈ S} := by
        rw [c.2]
      rw [carrier_eq_connectedComponentIn c.1 (hpt c), hlvlEq,
        connectedComponentIn_eq_image (hptlvl c)]
    refine Finite.of_injective
      (fun c => ConnectedComponents.mk
        (⟨pt c, hptlvl c⟩ : {y | ∀ r, y ∈ component r ↔ r ∈ S})) ?_
    intro c₁ c₂ hmk
    have hmem := ConnectedComponents.coe_eq_coe'.mp hmk
    have hcompEq : connectedComponent (⟨pt c₁, hptlvl c₁⟩ :
        {y | ∀ r, y ∈ component r ↔ r ∈ S}) =
        connectedComponent (⟨pt c₂, hptlvl c₂⟩ :
          {y | ∀ r, y ∈ component r ↔ r ∈ S}) :=
      connectedComponent_eq_iff_mem.mpr hmem
    apply Subtype.ext
    apply carrier_injective
    rw [hcar c₁, hcar c₂, hcompEq]
  haveI := hfiber
  exact (Equiv.sigmaFiberEquiv (toroidalBoundaryComplex T U).rays).symm.finite_iff.mpr
    inferInstance

end HodgeAtoms
