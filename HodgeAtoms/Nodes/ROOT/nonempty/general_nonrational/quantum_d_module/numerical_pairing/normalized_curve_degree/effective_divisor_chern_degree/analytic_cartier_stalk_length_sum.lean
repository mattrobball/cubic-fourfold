module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Length
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Rank
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.DimensionFormula
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Finite
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.divisor_finite
public import Hironaka.Scheme.BlowUp.BlowUpAlong.Defs
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Order.Lattice

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The global sections of a finite effective Cartier subscheme of a smooth
projective complex curve have dimension equal to the sum of the stalk quotient
lengths at any finite set containing their support. -/
@[blueprint "analytic_cartier_stalk_length_sum"]
theorem analyticCartierStalkLengthSum
    (C : Over (Spec ↧ℂ)) [SmoothOfRelativeDimension 1 C.hom]
    [IsProjective C.hom] [ConnectedSpace C.left]
    (I : C.left.IdealSheafData) (hI : I.IsEffectiveCartierIdeal) :
    letI : Algebra ℂ Γ(I.subscheme, ⊤) :=
      (((Scheme.ΓSpecIso (.of ℂ)).inv ≫
        (I.subschemeι ≫ C.hom).appTop).hom).toAlgebra
    ∀ (S : Finset (ComplexPoint C)),
      (∀ p : ComplexPoint C,
        (Module.length (C.left.presheaf.stalk p.underlying)
          (C.left.presheaf.stalk p.underlying ⧸
            (Scheme.IdealSheafData.stalkIdeal I.subschemeι.ker) p.underlying)).toNat ≠ 0 → p ∈ S) →
      (∑ p ∈ S,
        ((Module.length (C.left.presheaf.stalk p.underlying)
          (C.left.presheaf.stalk p.underlying ⧸
            (Scheme.IdealSheafData.stalkIdeal I.subschemeι.ker) p.underlying)).toNat : ℤ)) =
        (Module.finrank ℂ Γ(I.subscheme, ⊤) : ℤ) := by
  intro S hS
  letI : Algebra ℂ Γ(I.subscheme, ⊤) :=
    (((Scheme.ΓSpecIso (.of ℂ)).inv ≫
      (I.subschemeι ≫ C.hom).appTop).hom).toAlgebra
  have hdim : topologicalKrullDim C.left ≤ 1 := by
    rw [TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (f := C.hom) (n := 1)]
    norm_num
  haveI : IsProper (C.left ↘ Spec ↧ℂ) := by
    change IsProper C.hom
    infer_instance
  have hfinite : IsFinite (I.subschemeι ≫ C.hom) :=
    (HodgeAtoms.divisor_finite C.left hdim I hI).1
  haveI : IsLocallyNoetherian C.left :=
    LocallyOfFiniteType.isLocallyNoetherian (C.left ↘ Spec ↧ℂ)
  have hEff : I.IsEffectiveCartier := by
    rw [I.isEffectiveCartier_iff]
    intro x
    obtain ⟨U, hxU, g, hg, hgen⟩ := hI x
    refine ⟨U, hxU, g, ?_, hgen⟩
    rw [isSMulRegular_iff_mem_nonZeroSMulDivisors, mem_nonZeroSMulDivisors_iff]
    intro m hm
    have hm' : g * m = 0 := by simpa [smul_eq_mul] using hm
    exact (mem_nonZeroDivisors_iff.mp hg).1 m hm'
  have hArt : IsLocallyArtinian I.subscheme :=
    AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.isLocallyArtinian_subscheme
      hdim hEff
  letI : IsLocallyArtinian I.subscheme := hArt
  have hclosed (y : C.left)
      (hy : (Module.length (C.left.presheaf.stalk y)
        (C.left.presheaf.stalk y ⧸ (Scheme.IdealSheafData.stalkIdeal I.subschemeι.ker) y)).toNat ≠ 0) :
      y ∈ closedPoints C.left := by
    have hyRange : y ∈ Set.range I.subschemeι := by
      by_contra hnot
      have htop := I.subschemeι.stalkIdeal_ker_eq_top_of_notMem_range hnot
      apply hy
      have hzero : Module.length (C.left.presheaf.stalk y)
          (C.left.presheaf.stalk y ⧸ (⊤ : Ideal (C.left.presheaf.stalk y))) = 0 := by
        apply Module.length_eq_zero_iff.mpr
        infer_instance
      rw [htop, hzero]
      rfl
    obtain ⟨x, hxy⟩ := hyRange
    have hxClosed : IsClosed ({x} : Set I.subscheme) := by
      exact isClosed_discrete _
    have himageClosed : IsClosed (I.subschemeι '' ({x} : Set I.subscheme)) :=
      I.subschemeι.isClosedEmbedding.isClosedMap _ hxClosed
    simpa [hxy] using himageClosed
  let pointEquiv := AlgebraicGeometry.pointEquivClosedPoint C.hom
  let rawPoint (p : ComplexPoint C) :
      {q : Spec ↧ℂ ⟶ C.left // q ≫ C.hom = 𝟙 _} :=
    ⟨p.left, by simpa using p.w⟩
  let underlying : ComplexPoint C → C.left := fun p => p.underlying
  have hUnderlyingInjective : Function.Injective underlying := by
    intro p q hpq
    have heq : pointEquiv (rawPoint p) = pointEquiv (rawPoint q) := by
      apply Subtype.ext
      change p.left (IsLocalRing.closedPoint ℂ) = q.left (IsLocalRing.closedPoint ℂ)
      calc
        p.left (IsLocalRing.closedPoint ℂ) = p.underlying := rfl
        _ = q.underlying := hpq
        _ = q.left (IsLocalRing.closedPoint ℂ) := rfl
    ext
    exact congrArg Subtype.val (pointEquiv.injective heq)
  have hclosedInRange (y : C.left) (hy : y ∈ closedPoints C.left) :
      y ∈ Set.range underlying := by
    let q := pointEquiv.symm ⟨y, hy⟩
    let p : ComplexPoint C := Over.homMk q.1 q.2
    refine ⟨p, ?_⟩
    have hyC : IsClosed ({y} : Set C.left) := by
      simpa only [closedPoints, Set.mem_ofPred_eq] using hy
    change (AlgebraicGeometry.pointOfClosedPoint C.hom y hyC)
      (IsLocalRing.closedPoint ℂ) = y
    exact AlgebraicGeometry.pointOfClosedPoint_apply C.hom y hyC _
  let stalkLength (y : C.left) : ℕ :=
    (Module.length (C.left.presheaf.stalk y)
      (C.left.presheaf.stalk y ⧸ (Scheme.IdealSheafData.stalkIdeal I.subschemeι.ker) y)).toNat
  let pointLength (p : ComplexPoint C) : ℕ := stalkLength (underlying p)
  let weight (y : C.left) : ℕ := C.hom.residueDegree y * stalkLength y
  have hweightZero (y : C.left) (hy : y ∉ Set.range underlying) : weight y = 0 := by
    by_contra hne
    have hlen : stalkLength y ≠ 0 := by
      intro hz
      apply hne
      simp [weight, hz]
    have hclosedY : y ∈ closedPoints C.left := by
      apply hclosed y
      simpa [stalkLength] using hlen
    exact hy (hclosedInRange y hclosedY)
  have hschemeToPoint :
      (∑ᶠ p : ComplexPoint C, weight (underlying p)) = ∑ᶠ y : C.left, weight y :=
    TauCeti.finsum_comp_eq_of_injective hUnderlyingInjective weight hweightZero
  have hpointWeight (p : ComplexPoint C) : weight (underlying p) = pointLength p := by
    have hpsection : p.left ≫ C.hom = 𝟙 _ := by simpa using p.w
    have hdegree : C.hom.residueDegree (underlying p) = 1 := by
      exact TauCeti.AlgebraicGeometry.residueDegree_eq_one_of_section hpsection
        (IsLocalRing.closedPoint ℂ)
    simp [weight, pointLength, hdegree]
  have hsupportPoint : Function.support pointLength ⊆ (S : Set (ComplexPoint C)) := by
    intro p hp
    apply hS p
    simpa [pointLength, stalkLength, Function.mem_support] using hp
  have hsumPoint :
      (∑ᶠ p : ComplexPoint C, pointLength p) = ∑ p ∈ S, pointLength p :=
    finsum_eq_sum_of_support_subset (f := pointLength) hsupportPoint
  let f := I.subschemeι ≫ C.hom
  letI : IsFinite f := hfinite
  have hrank :
      f.finrank (IsLocalRing.closedPoint ℂ) =
        ∑ᶠ y : C.left, C.hom.residueDegree y *
          (Module.length (C.left.presheaf.stalk y)
            (C.left.presheaf.stalk y ⧸ (Scheme.IdealSheafData.stalkIdeal I.subschemeι.ker) y)).toNat := by
    exact Scheme.Hom.finrank_comp_eq_finsum_of_isClosedImmersion
      I.subschemeι C.hom (IsLocalRing.closedPoint ℂ)
  rw [f.finrank_eq_finrank_of_field rfl (IsLocalRing.closedPoint ℂ)] at hrank
  change Module.finrank ℂ Γ(I.subscheme, ⊤) = ∑ᶠ y : C.left, weight y at hrank
  have hfinrank : Module.finrank ℂ Γ(I.subscheme, ⊤) = ∑ p ∈ S, pointLength p := by
    calc
      Module.finrank ℂ Γ(I.subscheme, ⊤) = ∑ᶠ y : C.left, weight y := hrank
      _ = ∑ᶠ p : ComplexPoint C, weight (underlying p) := hschemeToPoint.symm
      _ = ∑ᶠ p : ComplexPoint C, pointLength p := by
        apply finsum_congr
        intro p
        exact hpointWeight p
      _ = ∑ p ∈ S, pointLength p := hsumPoint
  exact_mod_cast hfinrank.symm

end HodgeAtoms
