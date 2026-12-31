module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.scheme_vanishing_representation
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import Mathlib.RingTheory.Ideal.Cotangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.chart_stalk_ideal
import Hironaka.Algebra.RegularSmooth.QuotientRegular
import Hironaka.Scheme.Smooth.SubschemeStalk
import Hironaka.Algebra.RegularSmooth.SchemeForms
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Scheme.Regular.Locus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_regular.smooth_zero_locus_regular_section.regular_stalk
import StacksFrontier.AlgebraicGeometry.Chow.SectionZeroScheme.Dimension
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Let `X` be smooth of relative dimension `n` over `ℂ`, `E` a vector bundle of rank `r` on `X`
and `σ` a section of `E`. If at every closed point where `σ` vanishes its coordinates in some
frame have linearly independent classes in the cotangent space, then the zero scheme of `σ` is
smooth of relative dimension `n - r` over `ℂ`. -/
theorem zeroScheme_smoothOfRelativeDimension_of_closedPoints
    {X : Scheme} (f : X ⟶ Spec (CommRingCat.of ℂ)) (n r : ℕ) (hnr : r ≤ n)
    (E : X.Modules) (hE : Scheme.Modules.isFiniteLocallyFree X E)
    (hC : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isConstantRank X r ⟨E, hE⟩)
    (σ : SheafOfModules.unit X.ringCatSheaf ⟶ E)
    (hJ : ∀ x : X, IsClosed ({x} : Set X) →
      (∀ (b : Module.Basis (Fin r) (X.presheaf.stalk x) (E.presheaf.stalk x)),
        ∀ i : Fin r, IsLocalRing.residue (X.presheaf.stalk x)
          (b.repr (E.presheaf.germ ⊤ x (by simp)
            ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop E) σ)) i) = 0) →
      ∃ (b : Module.Basis (Fin r) (X.presheaf.stalk x) (E.presheaf.stalk x)),
        ∃ h : ∀ i : Fin r, b.repr (E.presheaf.germ ⊤ x (by simp)
            ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop E) σ)) i ∈
              IsLocalRing.maximalIdeal (X.presheaf.stalk x),
        LinearIndependent (IsLocalRing.ResidueField (X.presheaf.stalk x))
          (fun i => (IsLocalRing.maximalIdeal (X.presheaf.stalk x)).toCotangent
            ⟨b.repr (E.presheaf.germ ⊤ x (by simp)
              ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop E) σ)) i, h i⟩))
    (hX : AlgebraicGeometry.SmoothOfRelativeDimension n f) :
    let Z : X.IdealSheafData :=
      (⟨_, fun rankFour T g =>
        ((Scheme.scheme_vanishing_representation X E hE σ).2 T g).1⟩ :
        { I : X.IdealSheafData //
          TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isConstantRank X r ⟨E, hE⟩ →
            ∀ (T : Scheme.{0}) (g : T ⟶ X),
              (∃ h : T ⟶ I.subscheme, h ≫ I.subschemeι = g) ↔
                (Scheme.Modules.pullback g).map σ = 0 }).1
    AlgebraicGeometry.SmoothOfRelativeDimension (n - r) (Z.subschemeι ≫ f) := by
  intro Z
  have := hX
  have key : ∀ z : Z.subscheme, IsClosed ({z} : Set Z.subscheme) →
      IsRegularLocalRing (Z.subscheme.presheaf.stalk z) ∧
        ringKrullDim (Z.subscheme.presheaf.stalk z) = ((n - r : ℕ) : WithBot ℕ∞) := by
    intro z hz
    have hxclosed : IsClosed ({Z.subschemeι z} : Set X) := by
      have h2 := Scheme.Hom.isClosedMap (Z.subschemeι) _ hz
      simpa using h2
    have hcoord_eq : ∀ (b : Module.Basis (Fin r) (X.presheaf.stalk (Z.subschemeι z))
        (E.presheaf.stalk (Z.subschemeι z))),
        Z.stalkIdeal (Z.subschemeι z) =
          Ideal.span (Set.range fun i => b.repr
            (E.presheaf.germ ⊤ (Z.subschemeι z) (by simp)
              ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop E) σ)) i) :=
      fun b => stalkIdeal_imageIdealSheaf_eq_span_repr E hE σ (Z.subschemeι z) b
    have hcoord_mem : ∀ (b : Module.Basis (Fin r) (X.presheaf.stalk (Z.subschemeι z))
        (E.presheaf.stalk (Z.subschemeι z))) (i : Fin r),
        b.repr (E.presheaf.germ ⊤ (Z.subschemeι z) (by simp)
          ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop E) σ)) i ∈
          IsLocalRing.maximalIdeal (X.presheaf.stalk (Z.subschemeι z)) := by
      intro b i
      have hle : Z.stalkIdeal (Z.subschemeι z) ≤
          IsLocalRing.maximalIdeal (X.presheaf.stalk (Z.subschemeι z)) := by
        rw [← Scheme.IdealSheafData.ker_stalkMap_subschemeι]
        exact Stacks.Chow.SectionZeroScheme.ker_le_maximalIdeal _
      exact hle (by rw [hcoord_eq b]; exact Ideal.subset_span ⟨i, rfl⟩)
    have hv : ∀ (b : Module.Basis (Fin r) (X.presheaf.stalk (Z.subschemeι z))
        (E.presheaf.stalk (Z.subschemeι z))) (i : Fin r),
        IsLocalRing.residue (X.presheaf.stalk (Z.subschemeι z))
          (b.repr (E.presheaf.germ ⊤ (Z.subschemeι z) (by simp)
            ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop E) σ)) i) = 0 :=
      fun b i => (IsLocalRing.residue_eq_zero_iff _).mpr (hcoord_mem b i)
    obtain ⟨b, _, hb⟩ := hJ (Z.subschemeι z) hxclosed hv
    have : IsRegularLocalRing (X.presheaf.stalk (Z.subschemeι z)) :=
      HodgeAtoms.isRegularLocalRing_stalk_of_smooth_complex (n := n) f _
    have hquot := IsRegularLocalRing.quotient_span_range_of_linearIndependent
      (fun i => b.repr (E.presheaf.germ ⊤ (Z.subschemeι z) (by simp)
        ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop E) σ)) i)
      (fun i => hcoord_mem b i) hb
    have e := Scheme.IdealSheafData.stalkQuotientEquiv Z z
    rw [hcoord_eq b] at e
    have hq1 := hquot.1
    refine ⟨IsRegularLocalRing.of_ringEquiv e, ?_⟩
    have hxdim : ringKrullDim (X.presheaf.stalk (Z.subschemeι z)) = (n : WithBot ℕ∞) :=
      Scheme.ringKrullDim_stalk_of_smoothOfRelativeDimension_of_isClosed f n hxclosed
    have hdimq : ringKrullDim (X.presheaf.stalk (Z.subschemeι z) ⧸
        Ideal.span (Set.range fun i => b.repr
          (E.presheaf.germ ⊤ (Z.subschemeι z) (by simp)
            ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop E) σ)) i)) =
        ((n - r : ℕ) : WithBot ℕ∞) := by
      have h1 := hquot.2
      rw [hxdim] at h1
      simp only [Fintype.card_fin] at h1
      have h2 : ((n - r : ℕ) : WithBot ℕ∞) + (r : WithBot ℕ∞) = (n : WithBot ℕ∞) := by
        exact_mod_cast Nat.sub_add_cancel hnr
      exact ENat.WithBot.add_natCast_cancel.mp (h1.trans h2.symm)
    rw [← ringKrullDim_eq_of_ringEquiv e]
    exact hdimq
  have : AlgebraicGeometry.LocallyOfFiniteType Z.subschemeι := by infer_instance
  have : AlgebraicGeometry.Smooth f := AlgebraicGeometry.SmoothOfRelativeDimension.smooth n f
  have : AlgebraicGeometry.LocallyOfFiniteType f := by infer_instance
  have : AlgebraicGeometry.LocallyOfFiniteType (Z.subschemeι ≫ f) := by infer_instance
  have hsmooth : AlgebraicGeometry.Smooth (Z.subschemeι ≫ f) := by
    rw [Scheme.Hom.smooth_iff_isRegularLocalRing_closedPoints]
    intro z hz
    exact (key z hz).1
  exact (TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq
    (Z.subschemeι ≫ f) (n - r)).mpr ⟨hsmooth, fun z hz => (key z hz).2⟩

end HodgeAtoms
