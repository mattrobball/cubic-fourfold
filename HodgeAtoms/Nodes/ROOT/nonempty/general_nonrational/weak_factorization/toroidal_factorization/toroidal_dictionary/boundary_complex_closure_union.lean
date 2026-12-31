module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.is_toroidal_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.toroidal_boundary_complex.api
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.boundary_complex_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.boundary_complex_local_snc
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Composition
import StacksFrontier.Topology.Constructible.NoetherianNeighbourhood

/-!
# Closures of strata are unions of strata

For a nonsingular toroidal embedding, the closure of every boundary stratum is
a union of boundary strata (KKMS, Toroidal Embeddings I, Ch. II, Section 1).
-/

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- If a stratum meets the closure of another, every ray of the latter is a ray of the
former: boundary components are closed, so membership passes to the closure. -/
theorem toroidalBoundaryComplex.rays_subset_of_nonempty_inter_closure
    {T : Type*} [TopologicalSpace T] {U : Set T}
    (d c : (toroidalBoundaryComplex T U).Cell)
    {x : T}
    (hxc : x ∈ toroidalBoundaryComplex.carrier c)
    (hxcl : x ∈ closure (toroidalBoundaryComplex.carrier d)) :
    (toroidalBoundaryComplex T U).rays d ⊆ (toroidalBoundaryComplex T U).rays c := by
  intro r hr
  have hsub : toroidalBoundaryComplex.carrier d ⊆
      (toroidalBoundaryComplex.component r : Set T) :=
    (toroidalBoundaryComplex.mem_rays_iff d r).mp hr
  have hcl : closure (toroidalBoundaryComplex.carrier d) ⊆
      (toroidalBoundaryComplex.component r : Set T) :=
    closure_minimal hsub (toroidalBoundaryComplex.component r).isClosed
  exact (toroidalBoundaryComplex.mem_rays_iff_of_mem_carrier c hxc r).mpr (hcl hxcl)

/-- The closure of a stratum is a union of strata. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.boundary_complex_closure_union"]
theorem toroidalBoundaryComplex_faceLE_of_nonempty_inter_closure
    (W : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral W.left] [IsSeparated W.hom] [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
    [Smooth W.hom]
    (U : W.left.Opens) (hU : IsToroidalEmbedding W U) :
    ∀ (d c : (toroidalBoundaryComplex W.left (U : Set W.left)).Cell),
      (toroidalBoundaryComplex.carrier c ∩
        closure (toroidalBoundaryComplex.carrier d)).Nonempty →
      (toroidalBoundaryComplex W.left (U : Set W.left)).faceLE d c := by
  intro d c hmeet
  rw [toroidalBoundaryComplex.faceLE_iff]
  -- Goal: carrier c ⊆ closure (carrier d).
  obtain ⟨x, hxc, hxcl⟩ := hmeet
  have hrays :
      (toroidalBoundaryComplex W.left (U : Set W.left)).rays d ⊆
        (toroidalBoundaryComplex W.left (U : Set W.left)).rays c :=
    toroidalBoundaryComplex.rays_subset_of_nonempty_inter_closure d c hxc hxcl
  -- KKMS II.1 via toroidal charts: a stratum meeting the closure of another is
  -- contained in it. Skeleton: reduce to local orbit-closure on a chart at a
  -- closed point of the meeting locus, then glue by étaleness.
  have hsub : toroidalBoundaryComplex.carrier c ⊆
      closure (toroidalBoundaryComplex.carrier d) := by
    classical
    haveI : TopologicalSpace.NoetherianSpace W.left :=
      Stacks.AlgebraicGeometry.noetherianSpace_of_locallyOfFiniteType W.hom
    haveI hfinRay : Finite (toroidalBoundaryComplex W.left (U : Set W.left)).Ray :=
      (toroidalBoundaryComplex_finite U.isOpen).2
    -- The trace of `closure (carrier d)` on the stratum `carrier c` is clopen.
    set A : Set (toroidalBoundaryComplex.carrier c) :=
      Subtype.val ⁻¹' closure (toroidalBoundaryComplex.carrier d) with hAdef
    have hAclosed : IsClosed A := isClosed_closure.preimage continuous_subtypeVal
    have hAopen : IsOpen A := by
      rw [isOpen_iff_mem_nhds]
      intro z₀ hz₀A
      have hz₀cl : z₀.1 ∈ closure (toroidalBoundaryComplex.carrier d) := hz₀A
      obtain ⟨p, hpcl, hpclosed⟩ := isClosed_closure.exists_closed_singleton
        ⟨z₀.1, subset_closure (Set.mem_singleton z₀.1)⟩
      have hpcld : p ∈ closure (toroidalBoundaryComplex.carrier d) :=
        closure_minimal (Set.singleton_subset_iff.mpr hz₀cl) isClosed_closure hpcl
      have hz₀spec : z₀.1 ⤳ p := specializes_iff_mem_closure.mpr hpcl
      obtain ⟨n, w, ι, hw, hι, hinjι, hsurj, hirr⟩ :=
        toroidalBoundaryComplex_localSncAt_closed W U hU p hpclosed
      set Sfin : Finset (toroidalBoundaryComplex W.left (U : Set W.left)).Ray :=
        (Set.toFinite ((toroidalBoundaryComplex W.left (U : Set W.left)).rays d)).toFinset
        with hSfindef
      have hmemSfin : ∀ r, r ∈ Sfin ↔
          r ∈ (toroidalBoundaryComplex W.left (U : Set W.left)).rays d :=
        fun r => Set.Finite.mem_toFinset _
      have hpD : ∀ r ∈ Sfin, p ∈ toroidalBoundaryComplex.component r := by
        intro r hr
        have hr' : r ∈ (toroidalBoundaryComplex W.left (U : Set W.left)).rays d :=
          (hmemSfin r).mp hr
        have hsubr : toroidalBoundaryComplex.carrier d ⊆
            (toroidalBoundaryComplex.component r : Set W.left) :=
          (toroidalBoundaryComplex.mem_rays_iff d r).mp hr'
        exact closure_minimal hsubr (toroidalBoundaryComplex.component r).isClosed hpcld
      obtain ⟨V, hpV, hirrV⟩ := hirr Sfin hpD
      have hz₀V : z₀.1 ∈ (V : Set W.left) := hz₀spec.mem_open V.isOpen hpV
      obtain ⟨y₀, hy₀V, hyd₀⟩ := mem_closure_iff.mp hpcld (V : Set W.left) V.isOpen hpV
      set Ld : Set W.left := {y | ∀ r : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray,
        y ∈ toroidalBoundaryComplex.component r ↔
          r ∈ (toroidalBoundaryComplex W.left (U : Set W.left)).rays d} with hLddef
      have hOclosed : IsClosed (⋃ r ∉ (toroidalBoundaryComplex W.left
          (U : Set W.left)).rays d, (toroidalBoundaryComplex.component r : Set W.left)) :=
        (Set.toFinite {r | r ∉ (toroidalBoundaryComplex W.left
          (U : Set W.left)).rays d}).isClosed_biUnion
          (fun r _ => (toroidalBoundaryComplex.component r).isClosed)
      set E : Set W.left :=
        ((⋂ r ∈ Sfin, (toroidalBoundaryComplex.component r : Set W.left)) ∩
          (V : Set W.left)) ∩
        (⋃ r ∉ (toroidalBoundaryComplex W.left (U : Set W.left)).rays d,
          (toroidalBoundaryComplex.component r : Set W.left))ᶜ with hEdef
      have hpatd : ∀ {y : W.left}, y ∈ toroidalBoundaryComplex.carrier d →
          ∀ r, y ∈ toroidalBoundaryComplex.component r ↔
            r ∈ (toroidalBoundaryComplex W.left (U : Set W.left)).rays d :=
        fun hy r => (toroidalBoundaryComplex.mem_rays_iff_of_mem_carrier d hy r).symm
      have hELd : E ⊆ Ld := by
        intro y hy
        intro r
        constructor
        · intro hrD
          by_contra hr
          exact hy.2 (Set.mem_iUnion₂.mpr ⟨r, hr, hrD⟩)
        · intro hr
          exact Set.mem_iInter₂.mp hy.1.1 r ((hmemSfin r).mpr hr)
      have hy₀E : y₀ ∈ E := by
        refine ⟨⟨?_, hy₀V⟩, ?_⟩
        · exact Set.mem_iInter₂.mpr
            (fun r hr => (hpatd hyd₀ r).mpr ((hmemSfin r).mp hr))
        · intro hmem
          obtain ⟨r, hr, hrD⟩ := Set.mem_iUnion₂.mp hmem
          exact hr ((hpatd hyd₀ r).mp hrD)
      have hEpre : IsPreirreducible E := by
        intro u₁ u₂ hu₁ hu₂ h₁ h₂
        obtain ⟨a, ha⟩ := h₁
        obtain ⟨b, hb⟩ := h₂
        obtain ⟨z, hz⟩ := hirrV.isPreirreducible
          (u₁ ∩ (⋃ r ∉ (toroidalBoundaryComplex W.left (U : Set W.left)).rays d,
            (toroidalBoundaryComplex.component r : Set W.left))ᶜ)
          (u₂ ∩ (⋃ r ∉ (toroidalBoundaryComplex W.left (U : Set W.left)).rays d,
            (toroidalBoundaryComplex.component r : Set W.left))ᶜ)
          (hu₁.inter hOclosed.isOpen_compl) (hu₂.inter hOclosed.isOpen_compl)
          ⟨a, ha.1.1, ha.2, ha.1.2⟩ ⟨b, hb.1.1, hb.2, hb.1.2⟩
        exact ⟨z, ⟨⟨hz.1, hz.2.1.2⟩, ⟨hz.2.1.1, hz.2.2.1⟩⟩⟩
      have hEsub : E ⊆ toroidalBoundaryComplex.carrier d := by
        intro y hyE
        rw [toroidalBoundaryComplex.carrier_eq_connectedComponentIn d hyd₀]
        have hmem : y ∈ connectedComponentIn E y₀ := by
          rw [hEpre.isPreconnected.connectedComponentIn hy₀E]
          exact hyE
        exact connectedComponentIn_mono y₀ hELd hmem
      have hZVZsub : ((⋂ r ∈ Sfin, (toroidalBoundaryComplex.component r : Set W.left)) ∩
          (V : Set W.left)) ⊆ closure (toroidalBoundaryComplex.carrier d) := by
        have hsub := Stacks.Topology.subset_closure_inter_of_isIrreducible hirrV
          hOclosed.isOpen_compl ⟨y₀, hy₀E.2, hy₀E.1⟩
        have hcomm : (⋃ r ∉ (toroidalBoundaryComplex W.left (U : Set W.left)).rays d,
            (toroidalBoundaryComplex.component r : Set W.left))ᶜ ∩
            ((⋂ r ∈ Sfin, (toroidalBoundaryComplex.component r : Set W.left)) ∩
              (V : Set W.left)) =
            ((⋂ r ∈ Sfin, (toroidalBoundaryComplex.component r : Set W.left)) ∩
              (V : Set W.left)) ∩
            (⋃ r ∉ (toroidalBoundaryComplex W.left (U : Set W.left)).rays d,
              (toroidalBoundaryComplex.component r : Set W.left))ᶜ :=
          Set.inter_comm _ _
        exact (hcomm ▸ hsub).trans (closure_mono hEsub)
      rw [mem_nhds_iff]
      refine ⟨Subtype.val ⁻¹' (V : Set W.left), ?_, V.isOpen.preimage continuous_subtypeVal,
        hz₀V⟩
      intro z hz
      have hzZ : z.1 ∈ ⋂ r ∈ Sfin, (toroidalBoundaryComplex.component r : Set W.left) := by
        refine Set.mem_iInter₂.mpr (fun r hr => ?_)
        have hr' : r ∈ (toroidalBoundaryComplex W.left (U : Set W.left)).rays d :=
          (hmemSfin r).mp hr
        have hsubr : toroidalBoundaryComplex.carrier c ⊆
            (toroidalBoundaryComplex.component r : Set W.left) :=
          (toroidalBoundaryComplex.mem_rays_iff c r).mp (hrays hr')
        exact hsubr z.2
      exact hZVZsub ⟨hzZ, hz⟩
    haveI : PreconnectedSpace (toroidalBoundaryComplex.carrier c) := by
      apply Subtype.preconnectedSpace
      rw [toroidalBoundaryComplex.carrier_eq_connectedComponentIn c hxc]
      exact isPreconnected_connectedComponentIn
    have hAeq : A = Set.univ :=
      IsClopen.eq_univ ⟨hAclosed, hAopen⟩ ⟨⟨x, hxc⟩, hxcl⟩
    intro z hz
    have hzA : (⟨z, hz⟩ : toroidalBoundaryComplex.carrier c) ∈ A := by
      rw [hAeq]
      exact Set.mem_univ _
    exact hzA
  exact hsub

end HodgeAtoms
