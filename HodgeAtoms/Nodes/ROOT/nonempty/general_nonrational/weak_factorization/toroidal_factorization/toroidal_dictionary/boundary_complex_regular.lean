module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.is_toroidal_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.toroidal_boundary_complex
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.toroidal_boundary_complex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.boundary_complex_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.boundary_complex_generalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.boundary_complex_closure_union
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.boundary_complex_face_unique
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Composition

/-!
# The boundary complex of a nonsingular toroidal embedding is a regular cone complex

Finiteness is purely topological (Noetherian space). Reflexivity, transitivity,
antisymmetry and monotonicity of the face relation are formal consequences of
the definitions. The face correspondence uses the toroidal generalization,
closure-union and disjointness facts for strata (KKMS II.1), and each ray
labels a unique cell because the points lying on exactly one boundary
component form a dense open locus of that component.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The boundary cone complex of a nonsingular toroidal embedding is regular. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.boundary_complex_regular"]
theorem toroidalBoundaryComplex_isRegular
    (W : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral W.left] [IsSeparated W.hom] [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
    [Smooth W.hom]
    (U : W.left.Opens) (hU : IsToroidalEmbedding W U) :
    (toroidalBoundaryComplex W.left (U : Set W.left)).IsRegular := by
  haveI : TopologicalSpace.NoetherianSpace W.left :=
    Stacks.AlgebraicGeometry.noetherianSpace_of_locallyOfFiniteType W.hom
  obtain ⟨hfinCell, hfinRay⟩ :=
    toroidalBoundaryComplex_finite (U := (U : Set W.left)) U.isOpen
  haveI := hfinRay
  have hmono : ∀ (c d : (toroidalBoundaryComplex W.left (U : Set W.left)).Cell),
      (toroidalBoundaryComplex W.left (U : Set W.left)).faceLE d c →
      (toroidalBoundaryComplex W.left (U : Set W.left)).rays d ⊆
        (toroidalBoundaryComplex W.left (U : Set W.left)).rays c := by
    intro c d hdc r hr
    rw [toroidalBoundaryComplex.mem_rays_iff] at hr ⊢
    exact ((toroidalBoundaryComplex.faceLE_iff d c).mp hdc).trans
      (closure_minimal hr (toroidalBoundaryComplex.component r).isClosed)
  rw [PreConeComplex.isRegular_iff]
  refine ⟨hfinCell, hfinRay, ?_, ?_, ?_, hmono, ?_, ?_⟩
  · intro c
    rw [toroidalBoundaryComplex.faceLE_iff]
    exact subset_closure
  · intro a b c hab hbc
    rw [toroidalBoundaryComplex.faceLE_iff] at hab hbc ⊢
    have h := closure_mono hab
    rw [closure_closure] at h
    exact hbc.trans h
  · intro c d hcd hdc
    have hrays : (toroidalBoundaryComplex W.left (U : Set W.left)).rays c =
        (toroidalBoundaryComplex W.left (U : Set W.left)).rays d :=
      le_antisymm (hmono d c hcd) (hmono c d hdc)
    have hcl : closure (toroidalBoundaryComplex.carrier c) =
        closure (toroidalBoundaryComplex.carrier d) := by
      apply le_antisymm
      · have h := closure_mono ((toroidalBoundaryComplex.faceLE_iff d c).mp hdc)
        rwa [closure_closure] at h
      · have h := closure_mono ((toroidalBoundaryComplex.faceLE_iff c d).mp hcd)
        rwa [closure_closure] at h
    have e1 := toroidalBoundaryComplex.carrier_eq_closure_inter_level c
    have e2 := toroidalBoundaryComplex.carrier_eq_closure_inter_level d
    rw [hcl, hrays] at e1
    exact toroidalBoundaryComplex.carrier_injective (e1.trans e2.symm)
  · intro c S hS
    obtain ⟨x, hx⟩ := toroidalBoundaryComplex.carrier_nonempty c
    obtain ⟨y, hypat, hycl⟩ :=
      toroidalBoundaryComplex_exists_generalization W U hU c x hx S hS
    obtain ⟨d, hyd⟩ := toroidalBoundaryComplex.exists_mem_carrier y
    have hraysd : (toroidalBoundaryComplex W.left (U : Set W.left)).rays d = S := by
      ext r
      rw [toroidalBoundaryComplex.mem_rays_iff_of_mem_carrier d hyd r]
      exact hypat r
    have hxcl : x ∈ closure (toroidalBoundaryComplex.carrier d) :=
      closure_mono (Set.singleton_subset_iff.mpr hyd) hycl
    have hface : (toroidalBoundaryComplex W.left (U : Set W.left)).faceLE d c :=
      toroidalBoundaryComplex_faceLE_of_nonempty_inter_closure W U hU d c ⟨x, hx, hxcl⟩
    refine ⟨d, ⟨hface, hraysd⟩, ?_⟩
    intro d' hd'
    apply toroidalBoundaryComplex_eq_of_mem_closure_of_rays_eq W U hU x d' d
    · rw [hd'.2, hraysd]
    · exact (toroidalBoundaryComplex.faceLE_iff d' c).mp hd'.1 hx
    · exact hxcl
  · intro r
    obtain ⟨y, hy⟩ := toroidalBoundaryComplex.exists_mem_level_singleton r
    obtain ⟨c, hyc⟩ := toroidalBoundaryComplex.exists_mem_carrier y
    have hraysc : (toroidalBoundaryComplex W.left (U : Set W.left)).rays c = {r} := by
      ext r'
      rw [toroidalBoundaryComplex.mem_rays_iff_of_mem_carrier c hyc r']
      simp only [Set.mem_singleton_iff]
      exact hy r'
    have hpre : _root_.IsPreconnected
        {z : W.left | ∀ r', z ∈ toroidalBoundaryComplex.component r' ↔ r' = r} :=
      (toroidalBoundaryComplex.isPreirreducible_level_singleton r).isPreconnected
    have hcar : ∀ (e : (toroidalBoundaryComplex W.left (U : Set W.left)).Cell)
        (he : (toroidalBoundaryComplex W.left (U : Set W.left)).rays e = {r})
        (z : W.left), z ∈ toroidalBoundaryComplex.carrier e →
        toroidalBoundaryComplex.carrier e =
          {z : W.left | ∀ r', z ∈ toroidalBoundaryComplex.component r' ↔ r' = r} := by
      intro e he z hz
      have hzpat : ∀ r', z ∈ toroidalBoundaryComplex.component r' ↔ r' = r := by
        intro r'
        rw [← toroidalBoundaryComplex.mem_rays_iff_of_mem_carrier e hz r', he]
        simp only [Set.mem_singleton_iff]
      have hlvlEq : {z : W.left | ∀ r', z ∈ toroidalBoundaryComplex.component r' ↔
            r' ∈ (toroidalBoundaryComplex W.left (U : Set W.left)).rays e} =
          {z : W.left | ∀ r', z ∈ toroidalBoundaryComplex.component r' ↔ r' = r} := by
        rw [he]
        ext z
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      rw [toroidalBoundaryComplex.carrier_eq_connectedComponentIn e hz, hlvlEq]
      exact hpre.connectedComponentIn hzpat
    refine ⟨c, hraysc, ?_⟩
    intro c' hc'
    obtain ⟨x, hx⟩ := toroidalBoundaryComplex.carrier_nonempty c'
    apply toroidalBoundaryComplex.carrier_injective
    rw [hcar c' hc' x hx, hcar c hraysc y hyc]

end HodgeAtoms
