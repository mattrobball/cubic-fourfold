module

public import TauCeti.AlgebraicGeometry.Morphisms.RegularImmersion
public import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.LocallyProjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.transverse_exceptional_intersection.smooth_pair_etale_coordinates.smooth_closed_pair_regular_immersion
import TauCeti.AlgebraicGeometry.IdealSheaf.Regular

public section

open CategoryTheory Limits AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/-- For a smooth integral projective pair over the complex numbers, the closed immersion
of the center is a regular immersion of the stated codimension. -/
theorem isRegularImmersion_of_smooth_pair
    (X Z : Scheme.{0}) (i : Z ⟶ X) (r : ℕ)
    (fX : X ⟶ Spec (.of ℂ))
    (fZ : Z ⟶ Spec (.of ℂ))
    (hcomp : i ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z]
    [Smooth fX] (hproj : Stacks.AlgebraicGeometry.IsProjective fX) [Smooth fZ]
    [IsClosedImmersion i]
    (hcodim : ∀ z : Z, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (i z)) :
    i.IsRegularImmersion r := by
  classical
  rw [Scheme.Hom.isRegularImmersion_iff_of_isClosedImmersion,
    Scheme.IdealSheafData.isLocallyRegular_iff]
  intro x hx
  have hxrange : x ∈ Set.range i := by
    rw [← SetLike.mem_coe, Scheme.Hom.support_ker,
      i.isClosedEmbedding.isClosed_range.closure_eq] at hx
    exact hx
  obtain ⟨z, rfl⟩ := hxrange
  have : IsProper fX :=
    Stacks.AlgebraicGeometry.IsProjective.isProper hproj
  have : IsProper fZ := by
    rw [← hcomp]
    infer_instance
  obtain ⟨U, hU, hz, s, hrs, hspan⟩ :=
    smooth_closed_pair_regular_immersion X Z i r fX fZ hcomp hcodim z
  refine ⟨⟨U, hU⟩, hz, List.ofFn s, List.length_ofFn, hrs, ?_⟩
  refine hspan.symm.trans ?_
  dsimp [Ideal.ofList]
  congr 1
  ext a
  simp [List.mem_ofFn]
