module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.RegularSectionVectorBundle
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.Modules.Sections
import HodgeAtoms.Nodes.Concepts.RegularSectionVectorBundle.api.stalkwise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_regular.smooth_zero_locus_regular_section.coordinate_ideal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_regular.smooth_zero_locus_regular_section.dimension_drop
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_regular.smooth_zero_locus_regular_section.regular_sequence_of_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_regular.smooth_zero_locus_regular_section.regular_stalk
import Mathlib.RingTheory.KrullDimension.Basic

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite Ideal IsLocalRing

set_option linter.style.haveILetI false

namespace HodgeAtoms

/-- A section of a rank-`r` vector bundle on a smooth complex scheme is regular if its
scheme-theoretic zero locus is smooth of relative dimension `d - r`. -/
@[blueprint "ROOT.nonempty.general_nonrational.line_counts.line_space.fano_regular.smooth_zero_locus_regular_section"]
theorem smooth_zero_locus_regular_section
    {X Z : Scheme.{0}} (d r : ℕ) (hr : r ≤ d)
    (E : X.Modules)
    (hE : Scheme.Modules.isFiniteLocallyFree X E)
    (hRank : ∀ x : X,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank ⟨E, hE⟩ x = r)
    (s : SheafOfModules.unit X.ringCatSheaf ⟶ E)
    (i : Z ⟶ X) [IsClosedImmersion i]
    (f : X ⟶ Spec (CommRingCat.of ℂ))
    (hX : SmoothOfRelativeDimension d f)
    (hZ : SmoothOfRelativeDimension (d - r) (i ≫ f))
    (hzero : ∀ (T : Scheme.{0}) (g : T ⟶ X),
      (∃ u : T ⟶ Z, u ≫ i = g) ↔ (Scheme.Modules.pullback g).map s = 0) :
    regularSectionVectorBundle r E hE hRank
      ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop E) s) := by
  rw [regularSectionVectorBundle_iff]
  intro x hx
  obtain ⟨b, z, hxz, ⟨e⟩⟩ :=
    coordinate_quotient_equiv r E hE hRank s i hzero x hx
  haveI := hX
  haveI := hZ
  haveI : IsRegularLocalRing (X.presheaf.stalk x) :=
    isRegularLocalRing_stalk_of_smooth_complex (n := d) f x
  have hstalk :
      ringKrullDim (X.presheaf.stalk (i.base z)) =
        ringKrullDim (X.presheaf.stalk x) :=
    ringKrullDim_eq_of_ringEquiv
      (X.presheaf.stalkCongr (Inseparable.of_eq hxz)).commRingCatIsoToRingEquiv
  have hdim :
      ringKrullDim (X.presheaf.stalk x ⧸ ofList (List.ofFn fun j : Fin r =>
        b.repr (E.presheaf.germ ⊤ x (by simp) ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop E) s)) j)) +
        (r : WithBot ℕ∞) =
      ringKrullDim (X.presheaf.stalk x) := by
    calc
      ringKrullDim (X.presheaf.stalk x ⧸ ofList (List.ofFn fun j : Fin r =>
          b.repr (E.presheaf.germ ⊤ x (by simp) ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop E) s)) j)) +
          (r : WithBot ℕ∞)
        = ringKrullDim (Z.presheaf.stalk z) + (r : WithBot ℕ∞) := by
          rw [ringKrullDim_eq_of_ringEquiv e]
      _ = ringKrullDim (X.presheaf.stalk (i.base z)) :=
        ringKrullDim_stalk_add_of_smooth_closedImmersion d r hr i f z
      _ = ringKrullDim (X.presheaf.stalk x) := hstalk
  have hmem : ∀ j, b.repr (E.presheaf.germ ⊤ x (by simp)
      ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop E) s)) j ∈ maximalIdeal (X.presheaf.stalk x) := by
    intro j
    rw [← residue_eq_zero_iff]
    exact hx b j
  refine ⟨b, ?_⟩
  exact isRegular_of_quotient_ringKrullDim
    (fun j : Fin r => b.repr (E.presheaf.germ ⊤ x (by simp)
      ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop E) s)) j) hmem hdim

end HodgeAtoms
