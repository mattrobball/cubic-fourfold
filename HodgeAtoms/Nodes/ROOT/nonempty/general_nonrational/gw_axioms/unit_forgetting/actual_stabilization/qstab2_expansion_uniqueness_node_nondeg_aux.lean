module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_mark_relation
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace HodgeAtoms

universe u

variable {S G : Scheme.{u}} (π : G ⟶ S) (δ : S ⟶ G) {V : G.Opens}

/-- The structure map of the functions on `δ⁻¹ V` into those of `V` carries the prime of `s`
into the prime of `δ s`, and conversely. -/
theorem structure_map_mem_prime_iff (hδ : δ ≫ π = 𝟙 S) (hV : IsAffineOpen V) (hT : IsAffineOpen (δ ⁻¹ᵁ V))
    (hVT : V ≤ π ⁻¹ᵁ (δ ⁻¹ᵁ V)) (s : S) (hy : δ s ∈ V) (x : Γ(S, δ ⁻¹ᵁ V)) :
    (π.appLE (δ ⁻¹ᵁ V) V hVT).hom x ∈ (hV.primeIdealOf ⟨δ s, hy⟩).asIdeal ↔
      x ∈ (hT.primeIdealOf ⟨s, hy⟩).asIdeal := by
  have hπδ : π (δ s) = s := congrArg (fun φ => φ s) hδ
  rw [← not_iff_not, ← mem_basicOpen_iff_notMem_prime hV (δ s) hy,
    ← mem_basicOpen_iff_notMem_prime hT s hy]
  rw [Scheme.basicOpen_appLE]
  constructor
  · rintro ⟨-, h⟩
    change π (δ s) ∈ S.basicOpen x at h
    rwa [hπδ] at h
  · intro h
    refine ⟨hy, ?_⟩
    change π (δ s) ∈ S.basicOpen x
    rwa [hπδ]

/-- The section carries the prime of `δ s` into the prime of `s`, and conversely. -/
theorem section_mem_prime_iff (hV : IsAffineOpen V) (hT : IsAffineOpen (δ ⁻¹ᵁ V)) (s : S)
    (hy : δ s ∈ V) (x : Γ(G, V)) :
    (δ.app V).hom x ∈ (hT.primeIdealOf ⟨s, hy⟩).asIdeal ↔
      x ∈ (hV.primeIdealOf ⟨δ s, hy⟩).asIdeal := by
  rw [← not_iff_not, ← mem_basicOpen_iff_notMem_prime hV (δ s) hy,
    ← mem_basicOpen_iff_notMem_prime hT s hy, ← Scheme.preimage_basicOpen]
  rfl

/-- A function killed by the section vanishes at the point of the section. -/
theorem mem_prime_of_section_eq_zero (hV : IsAffineOpen V) (s : S) (hy : δ s ∈ V)
    (x : Γ(G, V)) (hx : (δ.app V).hom x = 0) : x ∈ (hV.primeIdealOf ⟨δ s, hy⟩).asIdeal := by
  by_contra h
  exact notMem_basicOpen_of_app_eq_zero δ x hx s
    ((mem_basicOpen_iff_notMem_prime hV (δ s) hy x).mpr h)

/-- A point of an affine open which is not on a closed section is not a zero of the ideal of the
section. -/
theorem exists_mem_ker_notMem_prime [IsClosedImmersion δ] (hV : IsAffineOpen V) (x : G)
    (hx : x ∈ V) (hxr : x ∉ Set.range δ) :
    ∃ f ∈ δ.ker.ideal ⟨V, hV⟩, f ∉ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
  by_contra h
  have hle : δ.ker.ideal ⟨V, hV⟩ ≤ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := fun f hf => by
    by_contra hf'
    exact h ⟨f, hf, hf'⟩
  have h1 := (Scheme.IdealSheafData.mem_support_iff_ideal_le_primeIdealOf δ.ker ⟨V, hV⟩ hx).mpr hle
  have h1' : x ∈ (δ.ker.support : Set G) := h1
  rw [Scheme.Hom.support_ker] at h1'
  have hcl : IsClosed (Set.range δ) := δ.isClosedEmbedding.isClosed_range
  rw [hcl.closure_eq] at h1'
  exact hxr h1'

end HodgeAtoms
