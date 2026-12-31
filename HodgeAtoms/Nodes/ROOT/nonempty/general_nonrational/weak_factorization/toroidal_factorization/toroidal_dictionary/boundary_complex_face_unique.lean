module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.is_toroidal_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.toroidal_boundary_complex.api
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.boundary_complex_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.boundary_complex_local_snc
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Composition

/-!
# Strata with the same ray set have disjoint closures

For a nonsingular toroidal embedding, distinct boundary strata with the same
ray set have disjoint closures: their closures are distinct components of the
smooth intersection of the corresponding boundary components (KKMS, Toroidal
Embeddings I, Ch. II, Section 1).
-/

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- A point lies in the closures of at most one stratum with a given ray set. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.boundary_complex_face_unique"]
theorem toroidalBoundaryComplex_eq_of_mem_closure_of_rays_eq
    (W : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral W.left] [IsSeparated W.hom] [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
    [Smooth W.hom]
    (U : W.left.Opens) (hU : IsToroidalEmbedding W U) :
    ∀ (x : W.left)
      (d₁ d₂ : (toroidalBoundaryComplex W.left (U : Set W.left)).Cell),
      (toroidalBoundaryComplex W.left (U : Set W.left)).rays d₁ =
        (toroidalBoundaryComplex W.left (U : Set W.left)).rays d₂ →
      x ∈ closure (toroidalBoundaryComplex.carrier d₁) →
      x ∈ closure (toroidalBoundaryComplex.carrier d₂) → d₁ = d₂ := by
  classical
  intro x d₁ d₂ hrays hx₁ hx₂
  haveI : TopologicalSpace.NoetherianSpace W.left :=
    Stacks.AlgebraicGeometry.noetherianSpace_of_locallyOfFiniteType W.hom
  haveI hfinRay : Finite (toroidalBoundaryComplex W.left (U : Set W.left)).Ray :=
    (toroidalBoundaryComplex_finite U.isOpen).2
  -- A closed point in the common closure locus.
  have hCclosed : IsClosed (closure ({x} : Set W.left) ∩
      closure (toroidalBoundaryComplex.carrier d₁) ∩
      closure (toroidalBoundaryComplex.carrier d₂)) :=
    (isClosed_closure.inter isClosed_closure).inter isClosed_closure
  obtain ⟨p, hpC, hpclosed⟩ := hCclosed.exists_closed_singleton
    ⟨x, ⟨⟨subset_closure (Set.mem_singleton x), hx₁⟩, hx₂⟩⟩
  have hpcl : p ∈ closure ({x} : Set W.left) := hpC.1.1
  have hpd₁' : p ∈ closure (toroidalBoundaryComplex.carrier d₁) :=
    closure_minimal (Set.singleton_subset_iff.mpr hx₁) isClosed_closure hpcl
  have hpd₂' : p ∈ closure (toroidalBoundaryComplex.carrier d₂) :=
    closure_minimal (Set.singleton_subset_iff.mpr hx₂) isClosed_closure hpcl
  have hpD : ∀ r ∈ (toroidalBoundaryComplex W.left (U : Set W.left)).rays d₁,
      p ∈ toroidalBoundaryComplex.component r := by
    intro r hr
    have hsub : toroidalBoundaryComplex.carrier d₁ ⊆
        (toroidalBoundaryComplex.component r : Set W.left) :=
      (toroidalBoundaryComplex.mem_rays_iff d₁ r).mp hr
    exact closure_minimal hsub (toroidalBoundaryComplex.component r).isClosed hpd₁'
  obtain ⟨n, w, ι, hw, hι, hinjι, hsurj, hirr⟩ :=
    toroidalBoundaryComplex_localSncAt_closed W U hU p hpclosed
  set Sfin : Finset (toroidalBoundaryComplex W.left (U : Set W.left)).Ray :=
    (Set.toFinite ((toroidalBoundaryComplex W.left (U : Set W.left)).rays d₁)).toFinset
    with hSfindef
  have hmemSfin : ∀ r, r ∈ Sfin ↔
      r ∈ (toroidalBoundaryComplex W.left (U : Set W.left)).rays d₁ :=
    fun r => Set.Finite.mem_toFinset _
  obtain ⟨V, hpV, hirrV⟩ := hirr Sfin (fun r hr => hpD r ((hmemSfin r).mp hr))
  obtain ⟨y₁, hy₁V, hyd₁⟩ := mem_closure_iff.mp hpd₁' (V : Set W.left) V.isOpen hpV
  obtain ⟨y₂, hy₂V, hyd₂⟩ := mem_closure_iff.mp hpd₂' (V : Set W.left) V.isOpen hpV
  -- The level locus in the chart neighbourhood is preirreducible.
  set L : Set W.left := {y | ∀ r : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray,
    y ∈ toroidalBoundaryComplex.component r ↔
      r ∈ (toroidalBoundaryComplex W.left (U : Set W.left)).rays d₁} with hLdef
  have hy₁L : y₁ ∈ L := fun r =>
    (toroidalBoundaryComplex.mem_rays_iff_of_mem_carrier d₁ hyd₁ r).symm
  have hy₂L : y₂ ∈ L := by
    intro r
    rw [hrays]
    exact (toroidalBoundaryComplex.mem_rays_iff_of_mem_carrier d₂ hyd₂ r).symm
  have hOclosed : IsClosed (⋃ r ∉ (toroidalBoundaryComplex W.left
      (U : Set W.left)).rays d₁, (toroidalBoundaryComplex.component r : Set W.left)) :=
    (Set.toFinite {r | r ∉ (toroidalBoundaryComplex W.left (U : Set W.left)).rays d₁}).isClosed_biUnion
      (fun r _ => (toroidalBoundaryComplex.component r).isClosed)
  have hLVeq : L ∩ (V : Set W.left) =
      ((⋂ r ∈ Sfin, (toroidalBoundaryComplex.component r : Set W.left)) ∩
        (V : Set W.left)) ∩
      (⋃ r ∉ (toroidalBoundaryComplex W.left (U : Set W.left)).rays d₁,
        (toroidalBoundaryComplex.component r : Set W.left))ᶜ := by
    ext y
    simp only [hLdef, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iInter₂,
      Set.mem_iUnion, Set.mem_compl_iff, not_exists, not_and]
    constructor
    · rintro ⟨hyL, hyV⟩
      refine ⟨⟨fun r hr => (hyL r).mpr ((hmemSfin r).mp hr), hyV⟩, ?_⟩
      intro r hr hrD
      exact hr ((hyL r).mp hrD)
    · rintro ⟨⟨hyZ, hyV⟩, hyO⟩
      refine ⟨fun r => ⟨fun hrD => ?_, fun hr => ?_⟩, hyV⟩
      · by_contra hr
        exact hyO r hr hrD
      · exact hyZ r ((hmemSfin r).mpr hr)
  have hpre : IsPreirreducible (L ∩ (V : Set W.left)) := by
    rw [hLVeq]
    intro u₁ u₂ hu₁ hu₂ h₁ h₂
    obtain ⟨a, ha⟩ := h₁
    obtain ⟨b, hb⟩ := h₂
    have haZ : a ∈ ⋂ r ∈ Sfin, (toroidalBoundaryComplex.component r : Set W.left) :=
      ha.1.1.1
    have haV' : a ∈ (V : Set W.left) := ha.1.1.2
    have haO : a ∈ (⋃ r ∉ (toroidalBoundaryComplex W.left (U : Set W.left)).rays d₁,
        (toroidalBoundaryComplex.component r : Set W.left))ᶜ := ha.1.2
    have haU : a ∈ u₁ := ha.2
    have hbZ : b ∈ ⋂ r ∈ Sfin, (toroidalBoundaryComplex.component r : Set W.left) :=
      hb.1.1.1
    have hbV' : b ∈ (V : Set W.left) := hb.1.1.2
    have hbO : b ∈ (⋃ r ∉ (toroidalBoundaryComplex W.left (U : Set W.left)).rays d₁,
        (toroidalBoundaryComplex.component r : Set W.left))ᶜ := hb.1.2
    have hbU : b ∈ u₂ := hb.2
    obtain ⟨z, hz⟩ := hirrV.isPreirreducible
      (u₁ ∩ (⋃ r ∉ (toroidalBoundaryComplex W.left (U : Set W.left)).rays d₁,
        (toroidalBoundaryComplex.component r : Set W.left))ᶜ)
      (u₂ ∩ (⋃ r ∉ (toroidalBoundaryComplex W.left (U : Set W.left)).rays d₁,
        (toroidalBoundaryComplex.component r : Set W.left))ᶜ)
      (hu₁.inter hOclosed.isOpen_compl) (hu₂.inter hOclosed.isOpen_compl)
      ⟨a, ⟨haZ, haV'⟩, haU, haO⟩ ⟨b, ⟨hbZ, hbV'⟩, hbU, hbO⟩
    exact ⟨z, ⟨⟨hz.1, hz.2.1.2⟩, ⟨hz.2.1.1, hz.2.2.1⟩⟩⟩
  have hcompEq : connectedComponentIn L y₁ = connectedComponentIn L y₂ := by
    have hmem : y₂ ∈ connectedComponentIn (L ∩ (V : Set W.left)) y₁ := by
      rw [hpre.isPreconnected.connectedComponentIn ⟨hy₁L, hy₁V⟩]
      exact ⟨hy₂L, hy₂V⟩
    exact connectedComponentIn_eq
      (connectedComponentIn_mono y₁ Set.inter_subset_left hmem)
  apply toroidalBoundaryComplex.carrier_injective
  have e₁ : toroidalBoundaryComplex.carrier d₁ = connectedComponentIn L y₁ :=
    toroidalBoundaryComplex.carrier_eq_connectedComponentIn d₁ hyd₁
  have e₂ : toroidalBoundaryComplex.carrier d₂ = connectedComponentIn L y₂ := by
    rw [toroidalBoundaryComplex.carrier_eq_connectedComponentIn d₂ hyd₂, ← hrays]
  rw [e₁, e₂, hcompEq]

end HodgeAtoms
