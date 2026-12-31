module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.is_toroidal_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.toroidal_boundary_complex.api
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.boundary_complex_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.boundary_complex_local_snc
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Composition
import Hironaka.Scheme.Snc.ParameterSubset
import Hironaka.Resolution.Algebraic.Wlo05.ChainIdealColonRegular
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.KeyFormulaProof.Reading

/-!
# Generalizations in the boundary complex of a toroidal embedding

Every point of a stratum of a nonsingular toroidal embedding is a specialization
of a point lying on exactly any prescribed subset of the boundary components
through it (KKMS, Toroidal Embeddings I, Ch. II, Section 1).
-/

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Every point generalizes to a point on exactly a prescribed subset of its
boundary components. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.boundary_complex_generalization"]
theorem toroidalBoundaryComplex_exists_generalization
    (W : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral W.left] [IsSeparated W.hom] [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
    [Smooth W.hom]
    (U : W.left.Opens) (hU : IsToroidalEmbedding W U) :
    ∀ (c : (toroidalBoundaryComplex W.left (U : Set W.left)).Cell) (x : W.left),
      x ∈ toroidalBoundaryComplex.carrier c →
      ∀ S ⊆ (toroidalBoundaryComplex W.left (U : Set W.left)).rays c,
        ∃ y : W.left,
          (∀ r : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray,
            y ∈ toroidalBoundaryComplex.component r ↔ r ∈ S) ∧
          x ∈ closure {y} := by
  classical
  intro c x hx S hS
  haveI : TopologicalSpace.NoetherianSpace W.left :=
    Stacks.AlgebraicGeometry.noetherianSpace_of_locallyOfFiniteType W.hom
  haveI hfinRay : Finite (toroidalBoundaryComplex W.left (U : Set W.left)).Ray :=
    (toroidalBoundaryComplex_finite U.isOpen).2
  obtain ⟨p, hpcl, hpclosed⟩ := isClosed_closure.exists_closed_singleton
    ⟨x, subset_closure (Set.mem_singleton x)⟩
  have hxspec : x ⤳ p := specializes_iff_mem_closure.mpr hpcl
  have hpD : ∀ r ∈ (toroidalBoundaryComplex W.left (U : Set W.left)).rays c,
      p ∈ toroidalBoundaryComplex.component r := by
    intro r hr
    have hxD : x ∈ toroidalBoundaryComplex.component r :=
      (toroidalBoundaryComplex.mem_rays_iff_of_mem_carrier c hx r).mp hr
    exact closure_minimal (Set.singleton_subset_iff.mpr hxD)
      (toroidalBoundaryComplex.component r).isClosed hpcl
  obtain ⟨n, w, ι, hw, hι, hinjι, hsurj, hirr⟩ :=
    toroidalBoundaryComplex_localSncAt_closed W U hU p hpclosed
  haveI hregp : IsRegularLocalRing (W.left.presheaf.stalk p) :=
    AlgebraicGeometry.isRegularLocalRing_stalk (k := ℂ) W.hom p
  haveI : Fintype {r : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray //
      p ∈ toroidalBoundaryComplex.component r} := Fintype.ofFinite _
  set T : Finset (Fin n) := Finset.univ.filter
    (fun i => ∃ r : {r : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray //
      p ∈ toroidalBoundaryComplex.component r}, r.1 ∈ S ∧ ι r = i) with hTdef
  have hmemT : ∀ r : {r : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray //
        p ∈ toroidalBoundaryComplex.component r}, r.1 ∈ S → ι r ∈ T :=
    fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r, hr, rfl⟩⟩
  have hTmem : ∀ i ∈ T, ∃ r : {r : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray //
        p ∈ toroidalBoundaryComplex.component r}, r.1 ∈ S ∧ ι r = i :=
    fun i hi => (Finset.mem_filter.mp hi).2
  set P : Ideal (W.left.presheaf.stalk p) := Ideal.span (w '' ↑T) with hPdef
  have hPprime : P.IsPrime :=
    Hironaka.Resolution.isPrime_span_image_finset hw.1.symm hw.2 T
  set y : W.left := W.left.fromSpecStalk p ⟨P, hPprime⟩ with hydef
  have hyspec : y ⤳ p := Stacks.Chow.specializes_fromSpecStalk p ⟨P, hPprime⟩
  have hprime_y : Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes hyspec = P := by
    have hinj := Stacks.Chow.fromSpecStalk_injective p
      (show W.left.fromSpecStalk p
          ⟨Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes hyspec, inferInstance⟩ =
        W.left.fromSpecStalk p ⟨P, hPprime⟩ from
        Stacks.AlgebraicGeometry.Scheme.fromSpecStalk_primeOfSpecializes hyspec)
    exact congrArg PrimeSpectrum.asIdeal hinj
  have hgen_of : ∀ (r : {r : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray //
        p ∈ toroidalBoundaryComplex.component r})
      (h : (toroidalBoundaryComplex.component r.1).isIrreducible'.genericPoint ⤳ p),
      Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes h =
        Ideal.span {w (ι r)} := hι
  have hgenr_of : ∀ (r : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray),
      IsGenericPoint (toroidalBoundaryComplex.component r).isIrreducible'.genericPoint
        (toroidalBoundaryComplex.component r : Set W.left) :=
    fun r => (toroidalBoundaryComplex.component r).isIrreducible'.isGenericPoint_genericPoint
      (toroidalBoundaryComplex.component r).isClosed
  refine ⟨y, ?_, ?_⟩
  · intro r
    constructor
    · intro hrD
      have hpDr : p ∈ toroidalBoundaryComplex.component r :=
        closure_minimal (Set.singleton_subset_iff.mpr hrD)
          (toroidalBoundaryComplex.component r).isClosed
          (specializes_iff_mem_closure.mp hyspec)
      set r' : {r : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray //
          p ∈ toroidalBoundaryComplex.component r} := ⟨r, hpDr⟩ with hr'def
      have hspec_gen_y : (toroidalBoundaryComplex.component r).isIrreducible'.genericPoint ⤳ y :=
        (hgenr_of r).specializes hrD
      have hle : Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes
          (hspec_gen_y.trans hyspec) ≤ P := by
        rw [← hprime_y]
        exact primeOfSpecializes_le_of_trans hspec_gen_y hyspec
      have hle2 : Ideal.span {w (ι r')} ≤ P := by
        rw [← hgen_of r' (hspec_gen_y.trans hyspec)]
        exact hle
      have hιT : ι r' ∈ T := by
        by_contra hnot
        have hnotmem : w (ι r') ∉ Ideal.span (w '' ↑T) :=
          AlgebraicGeometry.notMem_span_image_of_notMem hw.1.symm hw.2 hnot
        exact hnotmem (hle2 (Ideal.mem_span_singleton_self _))
      obtain ⟨r'', hr''S, hr''ι⟩ := hTmem (ι r') hιT
      have : r''.1 = r := hinjι r'' r' hr''ι
      rwa [this] at hr''S
    · intro hrS
      have hpDr : p ∈ toroidalBoundaryComplex.component r := hpD r (hS hrS)
      set r' : {r : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray //
          p ∈ toroidalBoundaryComplex.component r} := ⟨r, hpDr⟩ with hr'def
      have hle : Ideal.span {w (ι r')} ≤ P := by
        apply Ideal.span_le.mpr
        apply Set.singleton_subset_iff.mpr
        exact Ideal.subset_span ⟨ι r', hmemT r' hrS, rfl⟩
      have hspecP : (⟨Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes
            ((hgenr_of r).specializes hpDr), inferInstance⟩ :
          PrimeSpectrum (W.left.presheaf.stalk p)) ⤳ ⟨P, hPprime⟩ := by
        rw [← PrimeSpectrum.le_iff_specializes]
        refine (PrimeSpectrum.asIdeal_le_asIdeal _ _).mp ?_
        show Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes
          ((hgenr_of r).specializes hpDr) ≤ P
        rw [hgen_of r' ((hgenr_of r).specializes hpDr)]
        exact hle
      have hle2 := (W.left.fromSpecStalk p).isEmbedding.isInducing.specializes_iff.mpr hspecP
      rw [Stacks.AlgebraicGeometry.Scheme.fromSpecStalk_primeOfSpecializes] at hle2
      have hmem : y ∈ closure
          ({(toroidalBoundaryComplex.component r).isIrreducible'.genericPoint} : Set W.left) :=
        specializes_iff_mem_closure.mp hle2
      rwa [show closure
          ({(toroidalBoundaryComplex.component r).isIrreducible'.genericPoint} : Set W.left) =
          (toroidalBoundaryComplex.component r : Set W.left) from hgenr_of r] at hmem
  · have hleP : P ≤ Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes hxspec := by
      apply Ideal.span_le.mpr
      apply Set.image_subset_iff.mpr
      intro i hi
      obtain ⟨r', hr'S, hr'ι⟩ := hTmem i hi
      have hxD : x ∈ toroidalBoundaryComplex.component r'.1 :=
        (toroidalBoundaryComplex.mem_rays_iff_of_mem_carrier c hx r'.1).mp (hS hr'S)
      have hle1 : Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes
          ((hgenr_of r'.1).specializes r'.2) ≤
          Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes hxspec :=
        primeOfSpecializes_le_of_trans ((hgenr_of r'.1).specializes hxD) hxspec
      rw [hgen_of r' ((hgenr_of r'.1).specializes r'.2), hr'ι] at hle1
      exact hle1 (Ideal.mem_span_singleton_self _)
    have hspecP : (⟨P, hPprime⟩ : PrimeSpectrum (W.left.presheaf.stalk p)) ⤳
        ⟨Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes hxspec, inferInstance⟩ := by
      rw [← PrimeSpectrum.le_iff_specializes]
      exact (PrimeSpectrum.asIdeal_le_asIdeal _ _).mp hleP
    have hle2 := (W.left.fromSpecStalk p).isEmbedding.isInducing.specializes_iff.mpr hspecP
    rw [Stacks.AlgebraicGeometry.Scheme.fromSpecStalk_primeOfSpecializes] at hle2
    exact specializes_iff_mem_closure.mp hle2

end HodgeAtoms
